// Type checking and lowering, in one walk: Saw in, three-address code out.
// Each instruction keeps the source span it came from, and the ones no source
// text asks for (drops, bounds checks) say so in `why`.
(function (root) {
  const node_ = typeof module !== 'undefined';
  const ISA = node_ ? require('./isa.js') : root.ISA;
  const { SawError } = node_ ? require('./parse.js') : root.Parse;

  const INT = { k: 'Int' }, BOOL = { k: 'Bool' }, VOID = { k: 'Void' }, NEVER = { k: 'Never' };
  const FN = {}; ISA.FN.forEach((n, i) => { FN[n] = i; });
  const ZERO = -1;                                   // the operand that is always 0
  const isC = (o) => typeof o === 'object';
  const C = (c) => ({ c });

  function lower(decls, src, opts) {
    const types = new Map(), funcs = new Map(), statics = new Map(), consts = new Map();
    let dataAt = ISA.DATA; const image = [];

    const err = (m, n, h) => { throw new SawError(m, n, h); };
    const show = (t) => t.k === 'ref' ? `&${t.mut ? 'var ' : ''}${show(t.to)}` : t.k === 'array' ? `[${show(t.elem)}; ${t.n}]` : t.name || t.k;
    const same = (a, b) => a === b || (a.k === b.k && (a.k === 'ref' ? a.mut === b.mut && same(a.to, b.to) : a.k === 'array' ? a.n === b.n && same(a.elem, b.elem) : a.name === b.name));
    // An enum is one word, its tag, until a case carries something. Then it is
    // `wide`: the tag, and after it room for the largest case's parts.
    const scalar = (t) => t.k === 'Int' || t.k === 'Bool' || (t.k === 'enum' && !t.wide) || t.k === 'ref';
    const size = (t) => t.k === 'struct' || t.wide ? t.size : t.k === 'array' ? t.n * size(t.elem) : t.k === 'Void' ? 0 : 1;
    const inside = (t) => (t.k === 'struct' ? t.fields : t.wide ? [...t.parts.values()].flat() : t.k === 'array' ? [{ type: t.elem }] : []);
    const noCopy = (t) => !!t.noCopy || inside(t).some((f) => noCopy(f.type));
    const needsDrop = (t) => !!t.deinit || inside(t).some((f) => needsDrop(f.type));
    // `T?` is an enum the language brings along. None is tag 0, so zeroed memory is None.
    const optionals = new Map();
    function optional(of) {
      const name = `${show(of)}?`; if (optionals.has(name)) return optionals.get(name);
      const t = { k: 'enum', name, opt: of, wide: true, cases: new Map([['None', 0], ['Some', 1]]), parts: new Map([['None', []], ['Some', [{ name: 'value', type: of, off: 1 }]]]), size: 1 + size(of), methods: new Map() };
      optionals.set(name, t); return t;
    }
    const text = (n) => src[n.file].slice(n.span[0], n.span[1]);
    const strip = (n) => { while (n.kind === 'paren') n = n.value; return n; };

    // ---- constants ----
    const fit = (v, n) => { if (v > 32767 || v < -32768) err(`${v} does not fit in this machine's 16-bit \`Int\``, n); return v; };
    function constant(e) {                           // -> number, or null
      switch (e.kind) {
        case 'int': return e.value;
        case 'paren': return constant(e.value);
        case 'name': return consts.has(e.name) && !(fnCtx && find(e.name)) ? consts.get(e.name) : null;
        case 'unary': { const v = constant(e.value); return v === null || e.op === 'not' ? null : e.op === '-' ? -v : ~v; }
        case 'member': if (e.base.kind === 'name' && e.base.name === 'Int' && (e.name === 'max' || e.name === 'min')) return e.name === 'max' ? 32767 : -32768; return null;
        case 'binary': {
          const a = constant(e.left), b = constant(e.right); if (a === null || b === null) return null;
          switch (e.op) {
            case '+': return a + b; case '-': return a - b; case '*': return a * b;
            case '/': case '%': if (b === 0) err('division by zero', e); return e.op === '/' ? Math.trunc(a / b) : a % b;
            case '&': return a & b; case '|': return a | b; case '^': return a ^ b;
            case '<<': return (a << b << 16) >> 16; case '>>': return a >> b;
          }
        }
      }
      return null;
    }
    const constInt = (e, what) => { const v = constant(e); if (v === null) err(`${what} must be a compile-time constant`, e); return fit(v, e); };

    // ---- declarations ----
    function resolve(t) {
      switch (t.kind) {
        case 'ref': return { k: 'ref', mut: t.mut, to: resolve(t.to) };
        case 'optional': { const of = resolve(t.of); if (of.k === 'ref' || of.k === 'Void' || of.k === 'Never') err(`there is no optional of \`${show(of)}\``, t); return optional(of); }
        case 'array': { const n = constInt(t.count, 'an array length'); if (n < 0) err('an array length cannot be negative', t.count); return { k: 'array', elem: resolve(t.elem), n }; }
      }
      const known = { Int: INT, Bool: BOOL, Void: VOID, Never: NEVER }[t.name] || types.get(t.name);
      if (!known) err(['UInt', 'UInt8', 'UInt16', 'Int8', 'Int16', 'Int32', 'UInt32', 'Int64', 'UInt64', 'Byte', 'String', 'Float', 'Vector', 'Map', 'Set'].includes(t.name) ? `Crosscut has \`Int\` and \`Bool\`, and no \`${t.name}\` yet` : `there is no type \`${t.name}\``, t);
      if ((known.k === 'struct' || known.wide) && known.size === undefined) layout(known);
      return known;
    }
    function layout(t) {
      if (t.busy) err(`recursive type \`${t.name}\` has infinite size`, t.decl);
      t.busy = true; let at = 0;
      if (t.k === 'enum') {
        for (const c of t.decl.cases) { let off = 1; t.parts.set(c.name, c.payload.map((f) => { const type = resolve(f.type); if (type.k === 'ref') err('a payload may not be a reference', f); const o = { name: f.name, type, off }; off += size(type); return o; })); at = Math.max(at, off); }
        t.size = at; t.busy = false; return;
      }
      t.fields = t.decl.fields.map((f) => { const type = resolve(f.type); if (type.k === 'ref') err('a struct field may not be a reference', f); const o = { name: f.name, type, off: at }; at += size(type); return o; });
      t.size = at; t.busy = false;
    }
    const define = (map, d, v) => { if (map.has(d.name)) err(`\`${d.name}\` is defined more than once`, { span: d.nameSpan, file: d.file }); map.set(d.name, v); };
    let fnCtx = null;

    for (const d of decls) if (d.kind === 'static' && !d.mut && d.type.kind === 'named' && d.type.name === 'Int') { if (!d.value) err('an `Int` static needs a value', d); define(consts, d, constInt(d.value, `the static \`${d.name}\``)); }
    for (const d of decls) {
      if (d.kind === 'struct') define(types, d, { k: 'struct', name: d.name, decl: d, methods: new Map() });
      if (d.kind === 'enum') {
        const cases = new Map(); d.cases.forEach((c, i) => { if (cases.has(c.name)) err(`\`${c.name}\` is a case twice`, c); if (d.backing && !c.value) err('every case of a backed enum states its value', c); cases.set(c.name, c.value ? constInt(c.value, 'a case value') : i); });
        const wide = d.cases.some((c) => c.payload.length); if (wide && d.backing) err('an enum with a backing integer carries no payloads', d);
        define(types, d, { k: 'enum', name: d.name, decl: d, cases, backed: !!d.backing, wide, parts: new Map(d.cases.map((c) => [c.name, []])), methods: new Map() });
      }
    }
    for (const t of types.values()) if ((t.k === 'struct' || t.wide) && t.size === undefined) layout(t);
    for (const d of decls) if (d.kind === 'static' && !consts.has(d.name)) {
      const type = resolve(d.type); let addr;
      if (d.symbol === 'screen') { if (size(type) !== 256) err('the screen is 256 words: `[Int; 256]`', d.type); addr = ISA.SCREEN; } else if (d.symbol === 'keys') addr = ISA.KEYS;
      else { addr = dataAt; dataAt += size(type); if (dataAt > ISA.STACK_TOP - 128) err('the statics do not fit in this machine’s memory', d); }
      if (d.value) init(d.value, type, addr);
      define(statics, d, { name: d.name, type, addr, mut: d.mut });
    }
    function init(e, t, at) {
      e = strip(e); if (t.opt) { if (e.kind === 'name' && e.name === 'None') return; image.push([at, 1]); init(e, t.opt, at + 1); return; }
      if (e.kind === 'member' && t.k === 'enum' && t.cases.has(e.name)) { if (!t.backed) err(`\`${t.name}.${e.name}\` is not a constant: only the case of an enum with a backing integer is`, e); const v = t.cases.get(e.name); if (v) image.push([at, v & 0xffff]); return; }
      if (e.kind === 'bool' && t.k === 'Bool') { if (e.value) image.push([at, 1]); return; }
      if (t.k === 'array' && e.kind === 'repeat') { if (constInt(e.count, 'a repeat count') !== t.n) err(`this has ${constInt(e.count)} elements and the static has ${t.n}`, e); for (let i = 0; i < t.n; i++) init(e.value, t.elem, at + i * size(t.elem)); return; }
      if (t.k === 'array' && e.kind === 'list') { if (e.items.length !== t.n) err(`this has ${e.items.length} elements and the static has ${t.n}`, e); e.items.forEach((x, i) => init(x, t.elem, at + i * size(t.elem))); return; }
      if (t.k === 'struct' && e.kind === 'call' && e.callee.name === t.name) { for (const f of t.fields) { const a = e.args.find((x) => x.label === f.name); if (!a) err(`missing \`${f.name}:\``, e); init(a.value, f.type, at + f.off); } return; }
      if (t.k !== 'Int') err(`a static of type \`${show(t)}\` needs a constant initializer`, e);
      const v = constInt(e, 'a static initializer'); if (v) image.push([at, v & 0xffff]);
    }
    const signature = (d, self) => {
      const f = { decl: d, name: self ? `${self.name}.${d.name}` : d.name, self: null, params: [], ret: d.ret ? resolve(d.ret) : d.init ? self : VOID, extern: !!d.extern, unsafe: d.unsafe, on: self };
      if (d.init && !same(f.ret, self)) err(`an \`init\` returns \`${self.name}\``, d.ret);
      if (f.ret.k === 'ref') err('a return type may not be a reference', d.ret);
      for (const p of d.params) {
        if (p.kind === 'self') { if (!self) err('only a method takes `self`', p); f.self = { k: 'ref', mut: p.mut, to: self }; }
        else f.params.push({ name: p.name, type: resolve(p.type), def: p.def, node: p });
      }
      if (self && !f.self && !d.isStatic && !d.init) err('a method that is not `static` takes a receiver', { span: d.nameSpan, file: d.file }, 'declare `&self` or `&var self` first, or declare the method `static`');
      if (f.self && d.isStatic) err('a `static` method has no receiver', d.params[0]);
      if (f.params.length + (f.self ? 1 : 0) + (scalar(f.ret) || size(f.ret) === 0 ? 0 : 1) > 6) err('Crosscut passes at most six values to a function', d);
      return f;
    };
    const all = [];
    for (const d of decls) {
      if (d.kind === 'func') { if (d.extern && d.name !== 'wait_frame') err('the only thing outside this machine is `wait_frame()`', d); const f = signature(d, null); define(funcs, d, f); all.push(f); }
      if (d.kind === 'extension') {
        const t = types.get(d.on); if (!t) err(`there is no type \`${d.on}\``, d);
        if (d.trait === 'NoCopy') { if (t.k !== 'struct' && !t.wide) err('an enum whose cases carry nothing is copied freely, and Crosscut keeps it so', d); t.noCopy = true; }
        for (const m of d.members) { const f = signature(m, t); if (m.name === 'deinit') { if (d.trait !== 'NoCopy') err('a hand-written `deinit` goes inside the `NoCopy` conformance', m); if (!f.self || !f.self.mut) err('`deinit` takes `&var self`', m); t.deinit = f; } define(t.methods, m, f); all.push(f); }
      }
    }
    for (const t of types.values()) if (t.k === 'struct' && !t.noCopy) { const f = t.fields.find((x) => noCopy(x.type)); if (f) err(`\`${t.name}\` owns \`${f.name}\`, which is NoCopy: declare \`extension ${t.name}: NoCopy {}\``, t.decl); }
    for (const t of types.values()) if (t.wide && !t.noCopy) for (const [c, ps] of t.parts) { const f = ps.find((x) => noCopy(x.type)); if (f) err(`\`${t.name}.${c}\` carries a \`${show(f.type)}\`, which is NoCopy: declare \`extension ${t.name}: NoCopy {}\``, t.decl); }

    // ---- function bodies ----
    let F, code, span, why, asks = false, scopes, loops, dead, moved, loans, held, iffy, zero; const holes = new Map();
    const emit = (op) => { if (!dead) code.push(asks ? { ...op, span, why, asks } : { ...op, span, why }); };
    // What a `match` runs before it settles on an arm. A breakpoint on the arm waits until it has.
    const asking = (fn) => { const was = asks; asks = true; const r = fn(); asks = was; return r; };
    const V = (name, type) => { F.vregs.push({ name, type }); return F.vregs.length - 1; };
    const label = () => `L${F.labels++}`;
    const place = (l) => { dead = false; code.push({ op: 'label', name: l }); };
    const jump = (l) => { emit({ op: 'jmp', to: l }); dead = true; };
    const at = (n, fn, reason) => { const s = span, w = why; span = { file: n.file, a: n.span[0], b: n.span[1] }; if (reason !== undefined) why = reason; const r = fn(); span = s; why = w; return r; };
    const because = (reason, fn) => { const w = why; why = reason; const r = fn(); why = w; return r; };
    const slot = (n) => { F.slots.push(n); return F.slots.length - 1; };
    const mem = (base, off) => ({ k: 'mem', base, off });
    const alu = (fn, a, b, name) => { const d = V(name); emit({ op: 'alu', fn: FN[fn], d, a: reg(a), b }); return d; };
    function reg(o) { if (!isC(o)) return o; if (o.c === 0) return ZERO; const d = V(null); emit({ op: 'alu', fn: 0, d, a: ZERO, b: C(o.c) }); return d; }
    const load = (pl, name) => { if (pl.k === 'reg') return pl.v; const d = V(name); emit({ op: 'lw', d, base: pl.base, off: pl.off, name }); return d; };
    const store = (pl, o, name) => { if (pl.k === 'reg') emit({ op: 'mov', d: pl.v, a: o }); else emit({ op: 'sw', s: reg(o), base: pl.base, off: pl.off, name }); };
    const address = (pl) => { if (pl.base === null) return reg(C(pl.off)); if (pl.base.slot !== undefined) { const d = V(null); emit({ op: 'lea', d, slot: pl.base.slot, off: pl.off }); return d; } if (!pl.off) return pl.base.r; return alu('add', pl.base.r, C(pl.off)); };
    const shift = (pl, off) => mem(pl.base, pl.off + off);
    function copyWords(to, from, n) {
      if (n <= 8) { for (let i = 0; i < n; i++) store(shift(to, i), load(shift(from, i), null)); return; }
      const s = address(from), d = address(to), i = V(null), top = label();
      emit({ op: 'mov', d: i, a: C(0) }); place(top);
      const x = load(mem({ r: alu('add', s, i) }, 0)); store(mem({ r: alu('add', d, i) }, 0), x);
      emit({ op: 'alu', fn: FN.add, d: i, a: i, b: C(1) }); emit({ op: 'br', cc: 1, a: i, b: reg(C(n)), to: top });
    }

    // The tag is the first word of a wide enum and says which case it is.
    const getTag = (pl, t) => because({ tag: 'read', type: t.name }, () => load(pl, 'tag'));
    const setTag = (pl, t, name) => because({ tag: 'set', type: t.name, is: name }, () => store(pl, C(t.cases.get(name)), 'tag'));
    const isTag = (tag, t, name, yes) => { const k = t.cases.get(name); because({ tag: 'test', type: t.name, is: name }, () => emit({ op: 'br', cc: yes.no ? 1 : 0, a: tag, b: k ? reg(C(k)) : ZERO, to: yes.no || yes.yes })); };
    // What an expression would be: it is compiled, and the code thrown away.
    function mark() {
      const n = [code.length, F.vregs.length, F.labels, F.slots.length, loans.length, held.length], m = new Map(moved), d = dead, c = new Set(F.calls), l = loops.map((x) => [x.exits.length, x.backs.length]), z = zero, k = zero ? zero.list.length : 0;
      return () => { code.length = n[0]; F.vregs.length = n[1]; F.labels = n[2]; F.slots.length = n[3]; loans.length = n[4]; held.length = n[5]; moved = new Map(m); dead = d; F.calls = new Set(c); loops.forEach((x, i) => { x.exits.length = l[i][0]; x.backs.length = l[i][1]; }); zero = z; if (z) z.list.length = k; };
    }
    const dry = (fn) => { const back = mark(), r = fn(); back(); return r; };
    const isNone = (e) => { e = strip(e); return e.kind === 'name' && e.name === 'None' && !find('None'); };
    function alone(e) {
      const x = strip(e), c = x.kind === 'call' ? strip(x.callee) : null;
      if (c && c.kind === 'name' && !find(c.name)) { if (funcs.has(c.name)) return funcs.get(c.name).ret; if (types.has(c.name)) return types.get(c.name); }
      return dry(() => value(x)).type;
    }
    // True when `e` is the payload of the optional `t`, and still needs its `Some`.
    function wraps(e, t) {
      const x = strip(e); let p = t.opt; if (x.kind === 'list' || x.kind === 'repeat') return true;
      const a = alone(e); if (a.k === 'Never' || same(a, t)) return false;
      while (p.opt && !same(p, a)) p = p.opt; if (!same(p, a)) err(`expected \`${show(t)}\`, found \`${show(a)}\``, e); return true;
    }

    const find = (name) => { for (let i = scopes.length - 1; i >= 0; i--) if (scopes[i].vars.has(name)) return scopes[i].vars.get(name); return null; };
    const mentions = (e, name) => e && typeof e === 'object' && (Array.isArray(e) ? e.some((x) => mentions(x, name)) : (e.kind === 'name' && e.name === name) || Object.values(e).some((x) => x && typeof x === 'object' && mentions(x, name)));
    function bind(n, name, type, mut, pl, init) {
      if (name === '_') return;
      const old = find(name); if (old && !mentions(init, name)) err(`\`${name}\` is already defined here, and this value does not come from it`, n);
      if (!old && (consts.has(name) || statics.has(name))) err(`\`${name}\` is already a static`, n);
      const v = { name, type, mut, place: pl, node: n }; if (needsDrop(type)) { v.flag = V(null); flag(v, 0); } const s = scopes[scopes.length - 1]; s.vars.set(name, v); s.order.push(v); return v;
    }

    // ---- drops: what runs when a value ends ----
    function drop(pl, t, name) {
      if (!needsDrop(t)) return;
      const w = why; why = { drop: name, type: t.name || show(t) };
      if (t.k === 'array') { for (let i = t.n - 1; i >= 0; i--) drop(shift(pl, i * size(t.elem)), t.elem, name); why = w; return; }
      if (t.deinit) { calls(t.deinit); emit({ op: 'call', fn: t.deinit, args: [address(pl)], d: null }); }
      if (t.wide) {
        // Which parts there are to end depends on the case it is now.
        const owners = [...t.parts].filter(([, ps]) => ps.some((p) => needsDrop(p.type))), end = label(); let tag = null;
        owners.forEach(([c, ps], i) => {
          const next = i === owners.length - 1 ? end : label(), k = t.cases.get(c); why = { drop: name, type: t.name, asks: true }; if (tag === null) tag = load(pl, 'tag');
          if (t.opt) emit({ op: 'br', cc: 0, a: tag, b: ZERO, to: next }); else emit({ op: 'br', cc: 1, a: tag, b: k ? reg(C(k)) : ZERO, to: next }); why = { drop: name, type: t.name };
          dropParts(pl, ps, name, t.opt); if (next !== end) { jump(end); place(next); }
        });
        if (owners.length) place(end); why = w; return;
      }
      for (let i = t.fields.length - 1; i >= 0; i--) drop(shift(pl, t.fields[i].off), t.fields[i].type, `${name}.${t.fields[i].name}`);
      why = w;
    }
    const dropParts = (pl, ps, name, plain) => { for (let i = ps.length - 1; i >= 0; i--) drop(shift(pl, ps[i].off), ps[i].type, plain ? name : `${name}.${ps[i].name}`); };
    // Moved on one path and not on another: a flag remembers which it was.
    const flag = (v, on) => { if (v.flag !== undefined) because({ flag: v.name, on }, () => emit({ op: 'mov', d: v.flag, a: C(on) })); };
    const unless = (f, name, fn) => { const skip = label(); because({ flag: name }, () => emit({ op: 'br', cc: 1, a: f, b: ZERO, to: skip })); fn(); place(skip); };
    // Values with no name, used where they stand, end when their statement does.
    function hold(v, name) {
      if (!needsDrop(v.type)) return; const h = { ...v, name, depth: scopes.length };
      if (iffy) { h.flag = V(null); zero.list.push(h.flag); because({ flag: name, on: 0 }, () => emit({ op: 'mov', d: h.flag, a: C(0) })); } held.push(h);
    }
    const letGo = (h) => { if (h.flag === undefined) drop(h.place, h.type, h.name); else unless(h.flag, h.name, () => drop(h.place, h.type, h.name)); };
    function during(n, fn) {                          // one statement, or one condition
      const from = held.length, was = [iffy, zero]; iffy = 0; zero = null; const r = fn();
      if (!dead) at(n, () => { for (let i = held.length - 1; i >= from; i--) letGo(held[i]); }); held.length = from; [iffy, zero] = was; return r;
    }
    // Code that only some runs reach. Flags for what it holds start out set.
    function perhaps(fn) { if (!iffy) { zero = { op: 'zero', list: [], span, why }; if (!dead) code.push(zero); } iffy++; const r = fn(); iffy--; return r; }
    function dropVar(v) {
      if (v.held) { letGo(v.held); return; } if (v.borrowed || !needsDrop(v.type)) return; const m = moved.get(v);
      if (m && m.maybe) { unless(v.flag, v.name, () => drop(v.place, v.type, v.name)); return; }
      if (!m) drop(v.place, v.type, v.name);
    }
    const dropScopes = (down) => { for (let i = scopes.length - 1; i >= down; i--) { for (let k = held.length - 1; k >= 0; k--) if (held[k].depth === i + 1) letGo(held[k]); for (let j = scopes[i].order.length - 1; j >= 0; j--) dropVar(scopes[i].order[j]); } };
    const closing = (b) => ({ file: b.file, span: b.close || b.span });
    function scoped(b, fn) {
      scopes.push({ vars: new Map(), order: [] }); const r = fn();
      if (!dead) at(closing(b), () => dropScopes(scopes.length - 1));
      scopes.pop(); return r;
    }
    // Two paths meet: what is moved on only one of them is unusable after.
    function meet(paths) {
      const live = paths.filter((p) => !p.dead); if (!live.length) return paths[0].moved;
      const out = new Map(); for (const p of live) for (const [v, m] of p.moved) out.set(v, live.every((q) => q.moved.has(v) && !q.moved.get(v).maybe) ? m : { ...m, maybe: true });
      return out;
    }
    const calls = (f) => F.calls.add(f);

    // ---- loans ----
    // A name bound inside a `match` or `if let` can stand for a value where it
    // lies. Until its last use, nothing may change or take what it stands in.
    function lastUse(l, [a, b]) {
      let hit = null;
      (function walk(n, round) {
        if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach((x) => walk(x, round)); return; }
        if (n.kind === 'name' && n.name === l.name && (round || n.span[0] >= b)) hit = hit || n;
        const again = round || ((n.kind === 'while' || n.kind === 'for') && n.span[0] <= a && n.span[1] >= b);
        for (const k in n) if (k !== 'span' && k !== 'close') walk(n[k], again);
      })(l.body, false); return hit;
    }
    function changes(p, n, e) {
      const r = e && rootOf(e), v = r && find(r), own = v && v.via ? v.via.length : 0;   // through the name itself is fine
      if (p) for (const l of loans) if (l.path.length >= own && overlap(p, l.path)) { const u = lastUse(l, n.span); if (u) err(`\`${l.name}\` still stands for a part of what changes here`, n, `it is used again on line ${lineOf(u)}`); }
    }

    // ---- places ----
    function touchStatic(s, e) {
      if (s.mut && !F.f.unsafe) err(`\`${F.f.decl.name}\` is not declared \`unsafe\`, but its body names the unsafe static \`${s.name}\`: write \`unsafe\` after its parameter list`, e);
    }
    function lookPlace(e) {                          // -> { place, type, mut, root } or null if e is no place
      e = strip(e);
      if (e.kind === 'hole') return holes.get(e);
      if (e.kind === 'force') { const p = lookPlace(e.value); if (!p) return null; unwrap(p.place, p.type, e); return { ...p, place: shift(p.place, 1), type: p.type.opt, part: true }; }
      if (e.kind === 'name') {
        const v = find(e.name);
        if (v) {
          const m = moved.get(v);
          if (m) err(m.maybe ? `\`${v.name}\` may have been moved by here` : `\`${v.name}\` was moved, so it cannot be used here`, e, `the move is on line ${lineOf(m.node)}`);
          if (v.type.k === 'ref') return { place: mem({ r: v.place.v }, 0), type: v.type.to, mut: v.type.mut, root: v, byRef: true };
          return { place: v.place, type: v.type, mut: v.mut, root: v };
        }
        const s = statics.get(e.name); if (s) { touchStatic(s, e); return { place: mem(null, s.addr), type: s.type, mut: s.mut, root: s }; }
        return null;
      }
      if (e.kind === 'member') {
        const b = strip(e.base); if (b.kind === 'name' && !find(b.name) && types.has(b.name)) return null;
        const p = lookPlace(e.base) || (() => { const x = value(e.base); if (scalar(x.type) || !x.place) err(`\`${show(x.type)}\` has no fields`, e.base); if (x.owned) hold(x, 'a passing value'); return { place: x.place, type: x.type, mut: false }; })();
        if (p.type.k === 'array' && e.name === 'len') return null;
        if (p.type.k !== 'struct') err(`\`${show(p.type)}\` has no field \`${e.name}\``, e);
        const f = p.type.fields.find((x) => x.name === e.name); if (!f) { if (p.type.methods.has(e.name)) return null; err(`\`${p.type.name}\` has no field \`${e.name}\``, e); }
        return { ...p, place: shift(p.place, f.off), type: f.type, part: true };
      }
      if (e.kind === 'index') {
        const p = lookPlace(e.base); if (!p) err('Crosscut can index an array that is stored somewhere, and not a passing value', e.base);
        if (p.type.k !== 'array') err(`\`${show(p.type)}\` cannot be indexed`, e.base);
        const n = p.type.n, w = size(p.type.elem), k = constant(e.index);
        if (k !== null) { if (k < 0 || k >= n) err(`index out of range: ${k} (len ${n})`, e.index); return { ...p, place: shift(p.place, k * w), type: p.type.elem, part: true }; }
        const i = reg(value(e.index, INT).op);
        at(e, () => emit({ op: 'alu', fn: FN.chk, d: null, a: i, b: C(n), panic: { kind: 'bounds', len: n } }), { check: 'bounds', len: n });
        const o = w === 1 ? i : timesConst(i, w);
        const r = p.place.base === null ? o : alu('add', address(mem(p.place.base, 0)), o, null);
        return { ...p, place: mem({ r }, p.place.off), type: p.type.elem, part: true };
      }
      return null;
    }
    function unwrap(pl, t, e) {
      if (!t.opt) err(`\`!\` unwraps an optional, and this is \`${show(t)}\``, e);
      at(e, () => { const tag = getTag(pl, t); because({ check: 'none', type: t.name }, () => emit({ op: 'alu', fn: FN.chk, d: null, a: ZERO, b: tag, panic: { kind: 'none' } })); });
    }
    const timesConst = (v, k) => { let out = null; for (let b = 15; b >= 0; b--) { if (out !== null) out = alu('shl', out, C(1)); if ((k >> b) & 1) out = out === null ? alu('add', v, C(0)) : alu('add', out, v); } return out === null ? ZERO : out; };
    const rootOf = (e) => { e = strip(e); return e.kind === 'name' ? e.name : ['member', 'index'].includes(e.kind) ? rootOf(e.base) : e.kind === 'force' ? rootOf(e.value) : null; };
    const lineOf = (n) => src[n.file].slice(0, n.span[0]).split('\n').length;

    // ---- expressions ----
    // A scalar comes back as { type, op }, anything larger as { type, place }.
    function value(e, wanted) {
      if (wanted && wanted.opt && (isNone(e) || ['if', 'match'].includes(strip(e).kind) || wraps(e, wanted))) { const pl = mem({ slot: slot(size(wanted)) }, 0); into(e, pl, wanted); return { type: wanted, place: pl, owned: true }; }
      const r = at(e, () => value_(e, wanted));
      if (wanted && r.type.k !== 'Never' && !same(r.type, wanted)) err(`expected \`${show(wanted)}\`, found \`${show(r.type)}\``, e);
      return r;
    }
    const int = (op) => ({ type: INT, op }), bool = (op) => ({ type: BOOL, op });
    function value_(e, wanted) {
      const k = constant(e); if (k !== null) return int(C(fit(k, e)));
      switch (e.kind) {
        case 'paren': return value(e.value, wanted);
        case 'bool': return bool(C(e.value ? 1 : 0));
        case 'string': err('Crosscut has no strings; `panic("…")` is the one place for text', e); break;
        case 'coalesce': return coalesce(e, null);
        case 'chain': return chain(e, null);
        case 'name': case 'index': case 'member': case 'hole': case 'force': {
          if (isNone(e)) err('`None` has no type here: nothing says what it is a `None` of', e, 'say so on the binding, as in `let x: Int? = None`');
          if (e.kind === 'member') {
            const b = strip(e.base), t = b.kind === 'name' && !find(b.name) && types.get(b.name);
            if (t && t.wide && t.cases.has(e.name)) return build(e, t, e.name, null, null);
            if (t) { if (t.k === 'enum' && t.cases.has(e.name)) return { type: t, op: C(t.cases.get(e.name)) }; err(`\`${t.name}\` has no ${t.k === 'enum' ? 'case' : 'static value'} \`${e.name}\``, e); }
          }
          const p = lookPlace(e);
          if (!p && e.kind === 'force') { const v = value(e.value); unwrap(v.place, v.type, e); const pl = shift(v.place, 1), t = v.type.opt; return scalar(t) ? { type: t, op: load(pl) } : { type: t, place: pl, owned: v.owned }; }
          if (!p) err(e.kind === 'name' ? (funcs.has(e.name) || types.has(e.name) ? `\`${e.name}\` is not a value here` : `there is nothing named \`${e.name}\` here`) : `\`${e.name}\` is a method: call it with \`()\``, e);
          if (scalar(p.type)) return { type: p.type, op: load(p.place, text(e)) };
          if (noCopy(p.type)) err(`this reads a place of type \`${show(p.type)}\`, which is NoCopy, by value`, e, e.kind === 'force' && strip(e.value).kind === 'name' && !p.byRef ? `write \`move ${text(e)}\` to take it` : p.type.opt && p.mut && (p.part || p.byRef) ? `\`${text(e)}.take()\` takes it and leaves \`None\`` : p.part || p.byRef ? 'borrow it instead' : `write \`move ${text(e)}\` to take it`);
          return { type: p.type, place: p.place };
        }
        case 'move': {
          const x = strip(e.value), y = x.kind === 'force' ? strip(x.value) : x, v = y.kind === 'name' && find(y.name);
          if (!v) err('`move` takes a whole local binding', e, x.kind === 'force' ? 'an optional part can be emptied with `take()`' : undefined);
          if (v.type.k === 'ref' || v.borrowed) err(`cannot move out of \`${v.name}\`: it names a place it only borrows`, e);
          const p = lookPlace(x); changes([v.name], e); moved.set(v, { node: e }); flag(v, 1);
          return scalar(p.type) ? { type: p.type, op: load(p.place) } : { type: p.type, place: p.place, owned: true };
        }
        case 'cast': {
          const t = resolve(e.type), x = value(e.value); if (!same(t, INT)) err('Crosscut casts to `Int` only', e.type);
          if (x.type.k === 'enum') { if (!x.type.backed) err(`\`${x.type.name}\` has no backing integer, so it has no number to cast to`, e); return int(x.op); }
          if (x.type.k !== 'Int') err(`\`${show(x.type)}\` does not cast to \`Int\``, e); return x;
        }
        case 'unary': {
          if (e.op === 'not') return bool(alu('xor', value(e.value, BOOL).op, C(1)));
          const x = value(e.value, INT).op;
          if (e.op === '~') return int(alu('xor', x, C(-1)));
          return int(math('sub!', ZERO, x, e));
        }
        case 'binary': return binary(e);
        case 'call': return call(e, null);
        case 'if': case 'match': return branchValue(e, wanted);
        case 'borrow': err('a reference is written as an argument, `f(&x)`, and nowhere else', e); break;
        case 'list': case 'repeat': case 'block': { const t = typeOf(e, wanted); const pl = mem({ slot: slot(size(t)) }, 0); into(e, pl, t); return { type: t, place: pl, owned: true }; }
      }
      err('Crosscut cannot use this as a value', e);
    }
    const math = (fn, a, b, e) => { const d = V(null); emit({ op: 'alu', fn: FN[fn], d, a: reg(a), b, panic: { kind: 'overflow' } }); return d; };
    // `a ?? b`: b runs only when a is None.
    function coalesce(e, dest) {
      apartFrom([e.left, e.right], 'expression');
      const L = isNone(e.left) ? null : alone(e.left), x = strip(e.right); if (!L || !L.opt) err(`\`??\` needs an optional on its left${L ? `, and this is \`${show(L)}\`` : ''}`, e.left);
      const T = !isNone(x) && !['if', 'match', 'list', 'repeat'].includes(x.kind) && same(alone(x), L) ? L : L.opt, l = value(e.left);
      const one = scalar(T), to = one ? { k: 'reg', v: V(null, T) } : dest || mem({ slot: slot(size(T)) }, 0), none = label(), end = label();
      isTag(getTag(l.place, L), L, 'None', { yes: none });
      if (T === L) copyWords(to, l.place, size(L)); else if (one) store(to, load(shift(l.place, 1))); else copyWords(to, shift(l.place, 1), size(T));
      const some = { dead: false, moved: new Map(moved) }; jump(end); place(none); during(e.right, () => into(e.right, to, T)); if (!dead) emit({ op: 'jmp', to: end });
      moved = meet([some, { dead, moved }]); place(end); return one ? { type: T, op: to.v } : { type: T, place: to, owned: true };
    }
    // Walks down `a?.b?.c`, leaving for `none` at the first None, and hands back
    // the last tail, whose hole is now filled.
    function walk(e, none) {
      const p = lookPlace(e.base) || (() => { const v = value(e.base); if (v.owned) hold(v, 'a passing value'); return { place: v.place, type: v.type, mut: true }; })();
      if (!p.type.opt) err(`\`?.\` reads through an optional, and this is \`${show(p.type)}\``, e.base);
      at(e.base, () => isTag(getTag(p.place, p.type), p.type, 'None', { yes: none })); const q = path(e.base);
      holes.set(e.hole, { ...p, place: shift(p.place, 1), type: p.type.opt, part: true, path: q && [...q, '!'] });
      return strip(e.tail).kind === 'chain' ? walk(strip(e.tail), none) : e.tail;
    }
    function chain(e, dest) {
      return perhaps(() => chain_(e, dest)); }
    function chain_(e, dest) {
      const none = label(), end = label(), tail = walk(e, none), some = { dead: false, moved: new Map(moved) }, v = value(tail);
      if (v.type.k === 'Void') { place(none); moved = meet([some, { dead: false, moved }]); return { type: VOID }; }
      const t = v.type.opt ? v.type : optional(v.type), to = dest || mem({ slot: slot(size(t)) }, 0);
      if (v.type.opt) copyWords(to, v.place, size(t)); else { if (scalar(v.type)) store(shift(to, 1), v.op); else copyWords(shift(to, 1), v.place, size(v.type)); setTag(to, t, 'Some'); }
      jump(end); place(none); setTag(to, t, 'None'); place(end); moved = meet([some, { dead: false, moved }]); return { type: t, place: to, owned: true };
    }
    // `==` between optionals: the same case, and the same payload if there is one.
    function sameOptional(e, a) {
      const t = a.type, d = V(null), end = label(), to = { k: 'reg', v: d }; if (!scalar(t.opt)) err(`Crosscut compares optionals of single words, and \`${show(t.opt)}\` is larger`, e);
      const b = value(e.right, t), x = getTag(a.place, t), y = getTag(b.place, t); store(to, C(0)); emit({ op: 'br', cc: 1, a: x, b: y, to: end }); store(to, C(1)); isTag(x, t, 'None', { yes: end });
      store(to, alu('seq', load(shift(a.place, 1)), load(shift(b.place, 1)))); place(end); return bool(e.op === '==' ? d : alu('xor', d, C(1)));
    }
    function againstNone(e) {
      const o = isNone(e.right) ? e.left : e.right; if (isNone(o)) err('two `None`s and nothing to say what they are', e);
      const p = lookPlace(o) || value(o); if (!p.type.opt) err(`only an optional can be \`None\`, and this is \`${show(p.type)}\``, o); if (p.owned) hold(p, 'a passing value');
      const tag = getTag(p.place, p.type); return bool(e.op === '!=' ? tag : alu('xor', tag, C(1)));
    }
    const COMPARE = { '==': 0, '!=': 1, '<': 2, '>=': 3, '>': 2, '<=': 3 };
    const hasBody = (e) => e && typeof e === 'object' && (Array.isArray(e) ? e.some(hasBody) : e.kind === 'if' || e.kind === 'match' || Object.entries(e).some(([k, x]) => k !== 'span' && x && typeof x === 'object' && hasBody(x)));
    function binary(e) {
      apartFrom([e.left, e.right], 'expression');
      if (e.op === '&&' || e.op === '||') { const d = V(null), t = label(), f = label(), end = label(); cond(e, t, f); place(t); emit({ op: 'mov', d, a: C(1) }); jump(end); place(f); emit({ op: 'mov', d, a: C(0) }); place(end); return bool(d); }
      if (e.op === '..' || e.op === '..=') err('a range goes in a `for` head or a pattern', e);
      if ((e.op === '==' || e.op === '!=') && (isNone(e.left) || isNone(e.right))) return againstNone(e);
      let a = value(e.left); const isCmp = e.op in COMPARE; if ((e.op === '==' || e.op === '!=') && a.type.opt) return sameOptional(e, a);
      if (!isC(a.op) && a.op !== undefined && hasBody(e.right)) { const c = V(null); emit({ op: 'mov', d: c, a: a.op }); a = { ...a, op: c }; }
      const b = value(e.right);
      if (a.type.k === 'Never' || b.type.k === 'Never') return { type: NEVER, op: C(0) };
      if (isCmp) {
        comparable(a, b, e);
        const r = e.op === '==' ? alu('seq', a.op, b.op) : e.op === '!=' ? alu('sne', a.op, b.op) : e.op === '<' ? alu('slt', a.op, b.op) : e.op === '>' ? alu('slt', b.op, reg(a.op)) : e.op === '>=' ? alu('xor', alu('slt', a.op, b.op), C(1)) : alu('xor', alu('slt', b.op, reg(a.op)), C(1));
        return bool(r);
      }
      if (a.type.k !== 'Int' || b.type.k !== 'Int') err(a.type.k === 'enum' || b.type.k === 'enum' ? `\`${e.op}\` works on \`Int\`: write \`as Int\` on the enum first` : `\`${e.op}\` needs two \`Int\`s, and these are \`${show(a.type)}\` and \`${show(b.type)}\``, e);
      return int(arith(e.op, a.op, b.op, e));
    }
    function comparable(a, b, e) {
      if (!same(a.type, b.type)) err(`cannot compare \`${show(a.type)}\` with \`${show(b.type)}\``, e);
      if (!scalar(a.type)) err(`Crosscut compares single words, and \`${show(a.type)}\` is larger`, e);
      if (e.op !== '==' && e.op !== '!=' && a.type.k !== 'Int') err(`\`${show(a.type)}\` has no order`, e);
    }
    function arith(op, a, b, e) {
      const flip = isC(a) && !isC(b);
      switch (op) {
        case '+': return flip ? math('add!', b, a, e) : math('add!', a, b, e);
        case '-': return math('sub!', a, b, e);
        case '&+': return flip ? alu('add', b, a) : alu('add', a, b);
        case '&-': return alu('sub', a, b);
        case '&': case '|': case '^': { const f = { '&': 'and', '|': 'or', '^': 'xor' }[op]; return flip ? alu(f, b, a) : alu(f, a, b); }
        case '<<': case '>>': {
          if (isC(b)) { if (b.c < 0 || b.c > 15) err(`a shift by ${b.c} is out of range for a 16-bit \`Int\``, e); } else at(e, () => emit({ op: 'alu', fn: FN.chk, d: null, a: b, b: C(16), panic: { kind: 'shift' } }), { check: 'shift' });
          return alu(op === '<<' ? 'shl' : 'sar', a, b);
        }
        case '*': {
          if (flip) [a, b] = [b, a];
          const k = isC(b) && b.c > 0 && (b.c & (b.c - 1)) === 0 ? Math.log2(b.c) : -1;
          if (k === 0) return a;
          if (k > 0) { const d = alu('shl', a, C(k)); at(e, () => { const back = alu('sar', d, C(k)), ok = alu('seq', back, a); emit({ op: 'alu', fn: FN.chk, d: null, a: ZERO, b: ok, panic: { kind: 'overflow' } }); }, { check: 'overflow' }); return d; }
          return helper('__mul', a, b, e);
        }
        case '/': return helper('__div', a, b, e);
        case '%': return helper('__rem', a, b, e);
        case '&*': err('Crosscut has no wrapping multiply yet', e);
      }
      err(`Crosscut has no \`${op}\``, e);
    }
    function helper(name, a, b, e) { const f = funcs.get(name); calls(f); const d = V(null); emit({ op: 'call', fn: f, args: [a, b], d }); return d; }

    // Branches to t or f. Comparisons become one compare-and-branch.
    function cond(e, t, f) {
      const x = strip(e);
      if (x.kind === 'unary' && x.op === 'not') return cond(x.value, f, t);
      if (x.kind === 'binary' && (x.op === '&&' || x.op === '||' || x.op in COMPARE)) apartFrom([x.left, x.right], 'expression');
      if (x.kind === 'binary' && (x.op === '&&' || x.op === '||')) { const mid = label(); if (x.op === '&&') cond(x.left, mid, f); else cond(x.left, t, mid); place(mid); return decide(x.right, t, f); }
      at(e, () => {
        if (x.kind === 'binary' && x.op in COMPARE && !((x.op === '==' || x.op === '!=') && (isNone(x.left) || isNone(x.right) || alone(x.left).opt))) {
          let a = value(x.left); if (!isC(a.op) && hasBody(x.right)) { const c = V(null); emit({ op: 'mov', d: c, a: a.op }); a = { ...a, op: c }; }
          const b = value(x.right); comparable(a, b, x);
          const swap = x.op === '>' || x.op === '<=', l = reg(swap ? b.op : a.op), r = reg(swap ? a.op : b.op);
          emit({ op: 'br', cc: COMPARE[x.op], a: l, b: r, to: t });
        } else { const v = value(e, BOOL); emit({ op: 'br', cc: 1, a: reg(v.op), b: ZERO, to: t }); }
        jump(f);
      });
    }

    // A condition on its own, or the right side of an `&&` or `||`. What it holds
    // ends before either way is taken.
    function decide(e, t, f) {
      const back = mark(), n = held.length; cond(e, t, f); if (held.length === n) return; back();
      const d = V(null); during(e, () => emit({ op: 'mov', d, a: value(e, BOOL).op })); at(e, () => { emit({ op: 'br', cc: 1, a: d, b: ZERO, to: t }); jump(f); });
    }

    // Puts a value straight into its home, which saves a copy and is where an
    // owned value changes hands.
    function into(e, pl, t) {
      const x = strip(e);
      if (t.opt && isNone(x)) { at(e, () => setTag(pl, t, 'None')); return; }
      if (t.opt && x.kind !== 'if' && x.kind !== 'match' && wraps(e, t)) { into(e, shift(pl, 1), t.opt); at(e, () => setTag(pl, t, 'Some')); return; }
      at(e, () => {
        if (scalar(t)) { store(pl, value(e, t).op, undefined); return; }
        if (x.kind === 'member' && t.wide && isCase(x)) { build(x, types.get(strip(x.base).name), x.name, null, pl); if (types.get(strip(x.base).name) !== t) err(`expected \`${show(t)}\`, found \`${strip(x.base).name}\``, e); return; }
        if (x.kind === 'call' || x.kind === 'coalesce' || x.kind === 'chain') { const r = x.kind === 'call' ? call(x, pl) : x.kind === 'chain' ? chain(x, pl) : coalesce(x, pl); if (!same(r.type, t) && r.type.k !== 'Never') err(`expected \`${show(t)}\`, found \`${show(r.type)}\``, e); return; }
        if (x.kind === 'repeat' && t.k === 'array') {
          if (constInt(x.count, 'a repeat count') !== t.n) err(`expected ${t.n} elements, found ${constInt(x.count)}`, e);
          if (!scalar(t.elem)) { if (noCopy(t.elem)) err('a repeat literal copies its value, and this one is NoCopy', x.value); for (let i = 0; i < t.n; i++) into(x.value, shift(pl, i * size(t.elem)), t.elem); return; }
          const v = reg(value(x.value, t.elem).op);
          if (t.n <= 6) { for (let i = 0; i < t.n; i++) store(shift(pl, i), v); return; }
          const p = V(null), end = V(null), top = label(); emit({ op: 'mov', d: p, a: address(pl) }); emit({ op: 'alu', fn: FN.add, d: end, a: p, b: C(t.n) });
          place(top); emit({ op: 'sw', s: v, base: { r: p }, off: 0 }); emit({ op: 'alu', fn: FN.add, d: p, a: p, b: C(1) }); emit({ op: 'br', cc: 1, a: p, b: end, to: top }); return;
        }
        if (x.kind === 'list' && t.k === 'array') { if (x.items.length !== t.n) err(`expected ${t.n} elements, found ${x.items.length}`, e); x.items.forEach((y, i) => into(y, shift(pl, i * size(t.elem)), t.elem)); return; }
        if (x.kind === 'if' || x.kind === 'match') { branchInto(x, pl, t); return; }
        const v = value(e, t); if (v.type.k !== 'Never') copyWords(pl, v.place, size(t));
      });
    }
    const isCase = (e) => { const b = strip(e.base), t = b.kind === 'name' && !find(b.name) && types.get(b.name); return !!t && t.k === 'enum' && t.cases.has(e.name); };
    // Puts a case together: its parts in the order they are written, then its tag.
    function build(e, t, name, args, dest) {
      const ps = t.parts.get(name), to = dest || mem({ slot: slot(t.size) }, 0), given = new Set(); let n = 0; if (!args && ps.length) err(`\`${t.name}.${name}\` carries a payload: write \`${t.name}.${name}(${ps.map((p) => `${p.name}: …`).join(', ')})\``, e);
      for (const a of args || []) {
        const i = a.label ? ps.findIndex((p) => p.name === a.label) : n; if (i < 0) err(`\`${t.name}.${name}\` has no part \`${a.label}\``, a); if (i >= ps.length) err(`\`${t.name}.${name}\` carries ${ps.length} part${ps.length === 1 ? '' : 's'}`, a); if (given.has(i)) err(`\`${ps[i].name}\` is given twice`, a);
        given.add(i); into(a.value, shift(to, ps[i].off), ps[i].type); n = i + 1;
      }
      const gap = ps.findIndex((p, i) => !given.has(i)); if (gap >= 0) err(`\`${t.name}.${name}(…)\` needs \`${ps[gap].name}:\``, e);
      setTag(to, t, name); return { type: t, place: to, owned: true };
    }
    function typeOf(e, wanted) {
      if (wanted) return wanted; e = strip(e);
      const t = alone(e.kind === 'repeat' ? e.value : e.items[0]);
      return { k: 'array', elem: t, n: e.kind === 'repeat' ? constInt(e.count, 'a repeat count') : e.items.length };
    }

    // ---- calls ----
    // One writer or many readers: a place lent as `&var` may not be named by any
    // other argument of the same call. sawc's borrow checker does far more.
    const path = (e) => { e = strip(e); if (e.kind === 'name') { const v = scopes && find(e.name); return v && v.via ? v.via : [e.name]; } if (e.kind === 'hole') return holes.has(e) ? holes.get(e).path : null; if (e.kind === 'force') { const b = path(e.value); return b && [...b, '!']; } if (e.kind === 'member') { const b = path(e.base); return b && [...b, e.name]; } if (e.kind === 'index') { const b = path(e.base); return b && [...b, '[]']; } return null; };
    const overlap = (a, b) => { for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return false; return true; };
    function touching(e, p) {
      if (!e || typeof e !== 'object') return null; if (Array.isArray(e)) { for (const x of e) { const t = touching(x, p); if (t) return t; } return null; }
      const m = e.kind === 'call' && strip(e.callee); if (m && m.kind === 'member') return touching(m.base, p) || touching(e.args, p);   // `a.b.size()` reads `a.b`
      const q = e.kind && path(e); if (q) { if (overlap(p, q)) return e; if (e.kind === 'index') return touching(e.index, p); return null; }
      for (const [k, x] of Object.entries(e)) if (k !== 'span' && x && typeof x === 'object') { const t = touching(x, p); if (t) return t; } return null;
    }
    function exclusive(args, self) {
      args.forEach((a, i) => {
        const x = strip(a.value); if (x.kind !== 'borrow') return; const p = path(x.value); if (!p) return;
        args.forEach((b, j) => { if (j === i) return; const y = strip(b.value); if (!x.mut && writes(b.value, p)) err(`\`${text(b.value)}\` changes what \`${text(x)}\` is reading for the same call`, b.value); if (!x.mut && !(y.kind === 'borrow' && y.mut)) return; const t = touching(b.value, p); if (t) err(`\`${text(t)}\` is used here while \`${text(x)}\` ${x.mut ? 'holds it exclusively' : 'is reading it'} for the same call`, t); });
      });
      // A borrow written inside an argument lasts for the whole call as well.
      const to = self && path(self); if (to) for (const x of borrows(args)) { const p = x.mut && path(x.value); if (p && overlap(p, to)) err(`\`${text(x.value)}\` is also the receiver of this call`, x); }
      apartFrom(args.map((a) => a.value), 'call');
    }
    // The parts of one call, or of one operator, may not borrow the same place
    // if any of them borrows it exclusively.
    function apartFrom(parts, what) {
      const inner = parts.map(borrows);
      inner.forEach((xs, i) => xs.forEach((x) => { const p = path(x.value); if (p) for (const y of inner.slice(i + 1).flat()) { const q = path(y.value); if (q && (x.mut || y.mut) && overlap(p, q)) err(`\`${text(y)}\` is used here while \`${text(x)}\` ${x.mut ? 'holds it exclusively' : 'is reading it'} for the same ${what}`, y); } }));
    }
    // Whether an argument calls a method that changes the place `p`. The name is
    // enough when every method so called takes `&var self`.
    const changing = (name) => { const all = [...types.values()].map((t) => t.methods && t.methods.get(name)).filter(Boolean); return name === 'take' && !all.length ? true : all.length > 0 && all.every((f) => f.self && f.self.mut); };
    const writes = (e, p) => { if (!e || typeof e !== 'object') return false; if (Array.isArray(e)) return e.some((x) => writes(x, p)); const c = e.kind === 'call' && strip(e.callee), q = c && c.kind === 'member' && changing(c.name) && path(c.base); return !!(q && overlap(q, p)) || Object.entries(e).some(([k, x]) => k !== 'span' && writes(x, p)); };
    const borrows = (e) => (!e || typeof e !== 'object' ? [] : Array.isArray(e) ? e.flatMap(borrows) : [...(e.kind === 'borrow' ? [e] : []), ...Object.entries(e).flatMap(([k, x]) => (k === 'span' ? [] : borrows(x)))]);
    const chained = (e) => { e = strip(e); return e.kind === 'hole' || (['member', 'index'].includes(e.kind) ? chained(e.base) : e.kind === 'force' && chained(e.value)); };

    function call(e, dest) {
      const c = strip(e.callee); let f = null, self = null; exclusive(e.args, c.kind === 'member' ? c.base : null);
      if (c.kind === 'name' && !find(c.name)) {
        if (c.name === 'panic') { const s = e.args[0] && e.args[0].value; if (e.args.length !== 1 || s.kind !== 'string') err('here `panic` takes one plain string', e); emit({ op: 'trap', code: opts.message(s.value), panic: { kind: 'panic', text: s.value } }); dead = true; return { type: NEVER, op: C(0) }; }
        if (c.name === 'assert') { const s = e.args[1] && e.args[1].value; if (e.args.length !== 2 || s.kind !== 'string') err('`assert` takes a condition and a plain string', e); const ok = label(), no = label(); cond(e.args[0].value, ok, no); place(no); emit({ op: 'trap', code: opts.message(s.value), panic: { kind: 'panic', text: s.value } }); dead = true; place(ok); return { type: VOID }; }
        if (c.name === 'print') err('Crosscut has no `print`: this machine’s only output is its screen', e);
        if (types.has(c.name)) return construct(e, types.get(c.name), dest);
        f = funcs.get(c.name); if (!f) err(`there is no function \`${c.name}\``, c);
      } else if (c.kind === 'member') {
        const b = strip(c.base), t = b.kind === 'name' && !find(b.name) && types.get(b.name);
        if (t && t.k === 'enum' && t.cases.has(c.name)) { if (!t.wide) { if (e.args.length) err(`\`${t.name}.${c.name}\` carries nothing`, e); return { type: t, op: C(t.cases.get(c.name)) }; } return build(e, t, c.name, e.args, dest); }
        if (t) { f = t.methods.get(c.name); if (!f || c.name === 'init') err(`\`${t.name}\` has no static method \`${c.name}\``, c); if (f.self) err(`\`${c.name}\` needs a value to act on`, c); }
        else {
          const p = lookPlace(c.base) || (() => { const v = value(c.base); if (v.owned) hold(v, 'a passing value'); if (v.place) return { place: v.place, type: v.type, mut: true }; const s = mem({ slot: slot(1) }, 0); store(s, v.op); return { place: s, type: v.type, mut: false }; })();
          if (p.type.k === 'array' && c.name === 'len') return int(C(p.type.n));
          if (p.type.opt && ['take', 'is_some', 'is_none'].includes(c.name)) {
            if (e.args.length) err(`\`${c.name}\` takes nothing`, e); const t = p.type; if (c.name !== 'take') { const tag = getTag(p.place, t); return bool(c.name === 'is_some' ? tag : alu('xor', tag, C(1))); }
            if (!p.mut) err(`\`take\` leaves \`None\` behind, and \`${text(c.base)}\` cannot be changed here`, c.base, p.root && p.root.node && !p.byRef ? 'declare it `var`' : undefined);
            changes(path(c.base), e, c.base); const to = dest || mem({ slot: slot(size(t)) }, 0); copyWords(to, p.place, size(t)); setTag(p.place, t, 'None'); return { type: t, place: to, owned: true };
          }
          f = p.type.methods && p.type.methods.get(c.name); if (!f) err(`\`${show(p.type)}\` has no method \`${c.name}\``, c);
          if (!f.self) err(`\`${c.name}\` is static: call it as \`${p.type.name}.${c.name}(…)\``, c);
          if (c.name === 'deinit') err('`deinit` runs by itself when a value ends', c);
          if (f.self.mut && !p.mut) err(`\`${c.name}\` takes \`&var self\`, and \`${text(c.base)}\` cannot be changed here`, c.base, p.root && p.root.node ? `declare it \`var\`` : undefined);
          if (f.self.mut && chained(c.base)) { const q = path(c.base), t = q && touching(e.args.map((a) => a.value), q); if (t) err(`\`${text(t)}\` is used here while \`?.\` holds the value exclusively for this call`, t, 'read it into a `let` first'); }
          if (f.self.mut) changes(path(c.base), e, c.base);
          let pl = p.place; if (pl.k === 'reg') { pl = mem({ slot: slot(1) }, 0); store(pl, p.place.v); self = { back: p.place, pl }; }
          self = { ...self, addr: address(pl), pl };
        }
      } else err('Crosscut calls functions by name', c);
      if (f.extern) { if (e.args.length) err('`wait_frame` takes nothing', e); emit({ op: 'wait' }); return { type: VOID }; }

      // Arguments, in the order they are written.
      const given = new Array(f.params.length).fill(null); let n = 0;
      for (const a of e.args) { const i = a.label ? f.params.findIndex((p) => p.name === a.label) : n; if (a.label && i < 0) err(`\`${f.decl.name}\` has no parameter \`${a.label}\``, a); if (i >= f.params.length) err(`\`${f.decl.name}\` takes ${f.params.length} argument${f.params.length === 1 ? '' : 's'}`, a); if (given[i] !== null) err(`\`${f.params[i].name}\` is given twice`, a); given[i] = argument(a.value, f.params[i]); n = i + 1; }
      f.params.forEach((p, i) => { if (given[i] === null) { if (!p.def) err(`\`${f.decl.name}\` needs \`${p.name}: ${show(p.type)}\``, e); given[i] = p.type.k === 'Int' ? C(constInt(p.def, 'a default value')) : argument(p.def, p); } });
      const args = []; let out = null, d = null;
      if (!scalar(f.ret) && size(f.ret)) { out = dest || mem({ slot: slot(size(f.ret)) }, 0); args.push(address(out)); } else if (scalar(f.ret)) d = V(`${f.decl.name}()`);
      if (self) args.push(self.addr); args.push(...given); calls(f);
      emit({ op: 'call', fn: f, args, d });
      if (self && self.back && f.self.mut) store(self.back, load(self.pl));
      if (f.ret.k === 'Never') { emit({ op: 'trap', code: 0 }); dead = true; return { type: NEVER, op: C(0) }; }
      return out ? { type: f.ret, place: out, owned: true } : f.ret.k === 'Void' ? { type: VOID } : { type: f.ret, op: d };
    }
    function argument(e, p) {
      const x = strip(e);
      if (p.type.k === 'ref') {
        if (x.kind !== 'borrow') err(`\`${p.name}\` is a reference: write \`&${p.type.mut ? 'var ' : ''}${text(e)}\``, e);
        if (x.mut !== p.type.mut) err(`\`${p.name}\` expects \`${show(p.type)}\``, e);
        return at(e, () => { const pl = lookPlace(x.value) || (() => { if (x.mut) err('`&var` takes the address of something stored', x.value); const v = value(x.value); if (v.owned) hold(v, 'a passing value'); if (v.place) return { place: v.place, type: v.type }; const c = mem({ slot: slot(1) }, 0); store(c, v.op); return { place: c, type: v.type }; })(); if (!same(pl.type, p.type.to)) err(`expected \`${show(p.type)}\`, found a \`${show(pl.type)}\``, e); if (x.mut && !pl.mut) err(`\`${text(x.value)}\` cannot be changed here, so it cannot be lent as \`&var\``, e); if (x.mut) changes(path(x.value), e, x.value); if (pl.place.k === 'reg') err('Crosscut cannot lend a loop variable: copy it to a `var` first', x.value); return address(pl.place); });
      }
      if (scalar(p.type)) return value(e, p.type).op;
      const v = value(e, p.type), from = x.kind === 'move' && strip(x.value).kind === 'name' && find(strip(x.value).name); if (v.owned) return at(e, () => (from && from.lies ? because(from.lies, () => address(v.place)) : address(v.place)));
      return at(e, () => { const s = mem({ slot: slot(size(p.type)) }, 0); copyWords(s, v.place, size(p.type)); return address(s); });
    }
    function construct(e, t, dest) {
      if (t.k !== 'struct') err(`\`${t.name}\` is an enum: write \`${t.name}.${[...t.cases.keys()][0]}\``, e);
      const init = t.methods.get('init'), labels = e.args.map((a) => a.label);
      const whole = labels.length === t.fields.length && t.fields.every((f) => labels.includes(f.name));
      if (init && !(whole && !(init.params.length === labels.length && init.params.every((p) => labels.includes(p.name)) && F.f !== init))) {
        const g = { ...e, kind: 'call', callee: { kind: 'init', span: e.callee.span, file: e.file } };
        const given = init.params.map((p) => { const a = g.args.find((x) => x.label === p.name); if (!a && !p.def) err(`\`${t.name}(…)\` needs \`${p.name}:\``, e); return a ? argument(a.value, p) : C(constInt(p.def, 'a default value')); });
        const out = dest || mem({ slot: slot(t.size) }, 0); calls(init); emit({ op: 'call', fn: init, args: [address(out), ...given], d: null });
        return { type: t, place: out, owned: true };
      }
      if (!whole) err(`\`${t.name}(…)\` needs ${t.fields.map((f) => `\`${f.name}:\``).join(', ')}`, e, labels.some((l) => !l) ? 'struct initialization requires named arguments' : undefined);
      const out = dest || mem({ slot: slot(t.size) }, 0);
      for (const a of e.args) { const f = t.fields.find((x) => x.name === a.label); into(a.value, shift(out, f.off), f.type); }
      return { type: t, place: out, owned: true };
    }

    // ---- looking inside a value ----
    // What `match`, `if let`, `while let` and `guard let` look into. `mode` is
    //   own:  the value is given up here, so each name takes its part over
    //   copy: every part copies freely, so each name gets its own
    //   lend: the owner keeps the value, and a NoCopy part is seen where it lies
    // `here` marks a stored value reached through a field or a reference, where
    // a `var` in a pattern writes through.
    function look(e, how, body) {
      const x = strip(e), p = ['name', 'member', 'index', 'force'].includes(x.kind) && !isNone(x) && !(x.kind === 'member' && isCase(x)) ? lookPlace(e) : null;
      if (!p) {
        const v = value(e); if (scalar(v.type)) return { type: v.type, op: isC(v.op) ? reg(v.op) : v.op, mode: 'copy', from: e };
        const r = { type: v.type, place: v.place, mode: v.owned ? 'own' : 'copy', from: e };
        if (x.kind === 'move') { const y = strip(x.value), m = find((y.kind === 'force' ? strip(y.value) : y).name); if (m.mut && mentions(body, m.name)) apart(r); }
        return r;
      }
      const whole = x.kind === 'name' && p.root && p.root.type && !p.byRef && !p.root.addr && !p.root.borrowed && find(x.name) === p.root, t = p.type;
      if (scalar(t)) return { type: t, op: load(p.place, text(e)), place: p.place, mode: 'copy', here: !whole && p.place.k === 'mem', mut: p.mut, path: path(x), from: e };
      const r = { type: t, place: p.place, mode: 'copy', here: !whole, mut: p.mut, path: path(x), hold: how === 'match' && !whole, from: e };
      if (!noCopy(t)) return r;
      if (how !== 'match' || !whole) { r.mode = 'lend'; return r; }
      // Matching a NoCopy value that lives here uses it up.
      changes([x.name], e); moved.set(p.root, { node: e }); flag(p.root, 1); r.mode = 'own'; if (p.root.mut && mentions(body, x.name)) apart(r); return r;
    }
    // The arms give the variable a new value while the old one is still being
    // taken apart, so the old one moves out of the way first.
    const apart = (r) => { const pl = mem({ slot: slot(size(r.type)) }, 0); copyWords(pl, r.place, size(r.type)); r.place = pl; };

    const op = (s) => { if (s.op === undefined) s.op = because({ part: s.name, type: s.of, off: s.off }, () => load(s.place, s.name)); return s.op; };
    // Tests one pattern, leaving for `next` if it does not fit. `sure` skips a
    // test that cannot fail. The parts it names, and those it does not, go in `out`.
    function test(p, s, next, out, sure) {
      const t = s.type;
      if (p.kind === 'any') { out.push({ rest: true, s }); return; }
      if (p.kind === 'case' && t.k === 'enum' && t.cases.has(p.name) && !p.mut) {
        const ps = t.parts.get(p.name), k = t.cases.get(p.name);
        if (ps.length && !p.args) err(`\`${p.name}\` carries a payload: name its parts, as in \`${p.name}(${ps.map((q) => q.name).join(', ')})\``, p);
        if (p.args && p.args.length !== ps.length) err(`\`${t.name}.${p.name}\` carries ${ps.length} part${ps.length === 1 ? '' : 's'}, and this pattern names ${p.args.length}`, p);
        if (!sure) at(p, () => { if (t.wide) { if (s.tag === undefined) s.tag = getTag(s.place, t); isTag(s.tag, t, p.name, { no: next }); } else emit({ op: 'br', cc: 1, a: op(s), b: reg(C(k)), to: next }); });
        (p.args || []).forEach((q, i) => test(q, { type: ps[i].type, place: shift(s.place, ps[i].off), name: ps[i].name, of: t.name, off: ps[i].off }, next, out)); return;
      }
      if (p.kind === 'case') { if (p.args || (t.k === 'enum' && /^[A-Z]/.test(p.name))) err(t.k === 'enum' ? `\`${t.name}\` has no case \`${p.name}\`` : `this pattern does not match a \`${show(t)}\``, p); out.push({ p, s }); return; }
      if (p.kind === 'lit') { if (t.k !== (p.bool ? 'Bool' : 'Int')) err(`this pattern does not match a \`${show(t)}\``, p); if (!sure) at(p, () => emit({ op: 'br', cc: 1, a: op(s), b: reg(C(p.value)), to: next })); return; }
      if (t.k !== 'Int') err(`this pattern does not match a \`${show(t)}\``, p); at(p, () => { emit({ op: 'br', cc: 2, a: op(s), b: reg(C(p.lo)), to: next }); emit({ op: 'br', cc: 2, a: reg(C(p.hi)), b: op(s), to: next }); });
    }
    // Gives names to the parts a pattern found. The parts nobody named are held
    // too, and being older than the names, they end after them.
    function names(out, w, body, init) {
      const top = scopes[scopes.length - 1];
      if (w.mode === 'own' && w.type.deinit) err(`\`${w.type.name}\` writes its own \`deinit\`, so it ends whole: look inside it through a reference`, w.from);
      if (w.mode === 'own') for (const { rest, s } of out) if (rest && needsDrop(s.type)) top.order.push({ name: 'what `_` stood for', type: s.type, place: s.place });
      for (const { p, s } of out) if (p) at({ file: p.file, span: p.nameSpan || p.span }, () => name(p, s, w, body, init));
    }
    function name(p, s, w, body, init) {
      const t = s.type, n = { span: p.nameSpan || p.span, file: p.file }; let pl, lent = false;
      if (p.mut && w.here && !init) { if (!w.mut) err(`\`var ${p.name}\` would write into \`${text(w.from)}\`, which cannot be changed here`, p); pl = s.place; lent = true; }
      else if (scalar(t)) { const v = op(s); if (pinned(p.name, body)) { pl = mem({ slot: slot(1) }, 0); store(pl, v, p.name); } else { pl = { k: 'reg', v: V(p.name, t) }; emit({ op: 'mov', d: pl.v, a: v }); } }
      else if (w.mode === 'own') pl = s.place;
      else if (noCopy(t)) {
        if (p.mut) err(`\`var ${p.name}\` needs a \`${show(t)}\` of its own, and \`${text(w.from)}\` keeps this one`, p, w.type.opt ? `\`${text(w.from)}.take()\` hands it over` : undefined); pl = s.place; lent = true;
      } else { pl = mem({ slot: slot(size(t)) }, 0); copyWords(pl, s.place, size(t)); }
      const v = bind(n, p.name, t, p.mut, pl, init); if (!scalar(t) && s.of && pl === s.place) v.lies = { part: p.name, type: s.of, off: s.off, lies: true }; if (lent) { v.borrowed = true; v.via = w.path && [...w.path, '!']; }
      if (w.path && (lent || w.hold)) loans.push({ path: w.path, name: p.name, body });
    }
    // `let x = value` in a head: jumps to `none` when there is nothing there.
    function unwrapping(b, how, body, none) {
      const from = held.length, w = look(b.value, how, body), t = w.type, mine = held.splice(from); if (!t.opt) err(`this unwraps an optional, and \`${text(b.value)}\` is \`${show(t)}\``, b.value);
      if (how === 'guard' && w.mode === 'lend' && b.name !== '_') err(`\`${b.name}\` could only borrow this \`${show(t.opt)}\`, and a \`guard\` would keep the borrow to the end of the scope`, b.value, `look at it for a block with \`if let\`, or take it with \`${text(b.value)}.take()\``);
      // What the head holds ends with the block, or before the way out is taken.
      const no = mine.length ? label() : none, some = label(); at(b, () => { isTag(getTag(w.place, t), t, 'None', { yes: no }); if (mine.length) { jump(some); place(no); for (const h of [...mine].reverse()) letGo(h); jump(none); place(some); } }); const s = { type: t.opt, place: shift(w.place, 1), name: b.name, of: t.name, off: 1 };
      return () => { if (how === 'guard') held.push(...mine); else for (const h of mine) scopes[scopes.length - 1].order.push({ held: h }); names([b.name === '_' ? { rest: true, s } : { p: b, s }], w, body, b.value); };
    }

    // The values no arm so far is sure to take, as patterns; null when all are.
    const ANY = { kind: 'any' };
    function missing(rows, ts) {
      if (!ts.length) return rows.length ? null : [];
      const [t, ...more] = ts, open = (p) => p.kind === 'any' || (p.kind === 'case' && !(t.k === 'enum' && t.cases.has(p.name)));
      const kinds = t.k === 'enum' ? [...t.cases.keys()].map((n) => [n, t.parts.get(n).map((q) => q.type), (p) => p.kind === 'case' && p.name === n]) : t.k === 'Bool' ? [0, 1].map((v) => [v ? 'true' : 'false', [], (p) => p.kind === 'lit' && p.value === v]) : null;
      if (!kinds) { const w = missing(rows.filter(([p]) => open(p)).map(([, ...q]) => q), more); return w && ['_', ...w]; }
      for (const [n, parts, is] of kinds) { const w = missing(rows.flatMap(([p, ...q]) => (open(p) ? [[...parts.map(() => ANY), ...q]] : is(p) ? [[...(p.args || []), ...q]] : [])), [...parts, ...more]); if (w) return [parts.length ? `${n}(${w.slice(0, parts.length).join(', ')})` : n, ...w.slice(parts.length)]; }
      return null;
    }
    // One entry for each case of `t` that can still arrive.
    function left(rows, t) {
      if (t.k !== 'enum') { const w = missing(rows.map((p) => [p]), [t]); return w || []; }
      return [...t.cases.keys()].flatMap((n) => { const parts = t.parts.get(n), w = missing(rows.flatMap((p) => (p.kind === 'case' && t.cases.has(p.name) ? (p.name === n ? [p.args || []] : []) : [parts.map(() => ANY)])), parts.map((q) => q.type)); return w ? [parts.length ? `${n}(${w.join(', ')})` : n] : []; });
    }
    const sameness = (p, t) => { const e = t && t.k === 'enum' && t.cases.has(p.name) && p.kind === 'case'; return e ? `${p.name}(${(p.args || []).map((q, i) => sameness(q, t.parts.get(p.name)[i].type)).join()})` : p.kind === 'lit' ? `=${p.value}` : p.kind === 'range' ? null : '_'; };

    // ---- if and match ----
    // `sink(block)` lowers one arm; the paths then meet.
    function branches(e, sink) {
      const end = label(), paths = []; let start = new Map(moved);
      const arm = (body, enter, idle) => {
        moved = new Map(start); const n = loans.length; scopes.push({ vars: new Map(), order: [] }); if (enter) enter();
        sink(body, idle); if (!dead) at(closing(body), () => dropScopes(scopes.length - 1)); scopes.pop(); loans.length = n;
        paths.push({ dead, moved }); if (!dead) emit({ op: 'jmp', to: end }); dead = true;
      };
      if (e.kind === 'if') {
        const t = label(), f = label(); let enter = null; if (e.bind) enter = unwrapping(e.bind, 'if', e.then, f); else decide(e.cond, t, f); start = new Map(moved);
        if (!e.bind) place(t); arm(e.then, enter); place(f); moved = new Map(start); if (e.other) arm(e.other); else paths.push({ dead: false, moved });
      } else {
        const w = look(e.subject, 'match', e.arms), t = w.type, rows = [], keys = new Set(); start = new Map(moved);
        if (!scalar(t) && !t.wide || t.k === 'ref') err(`Crosscut matches on \`Int\`, \`Bool\`, enums and optionals, and this is \`${show(t)}\``, e.subject);
        for (const a of e.arms) {
          const p = a.pattern, body = { file: a.file, body: a.body, guard: a.guard }, still = left(rows, t), next = label();
          const go = (idle) => {
            const out = []; asking(() => test(p, w, next, out, still.length === 1 && t.k !== 'Int')); const k = a.guard ? null : sameness(p, t); if (k && !k.includes('null')) { if (keys.has(k)) err('this arm repeats an earlier one, so it can never run', p); keys.add(k); }
            arm(a.body, () => { if (!a.guard) return names(out, w, body, null); asking(() => { names(out, w, body, null); const ok = label(), n = moved.size; cond(a.guard, ok, next); if (moved.size !== n) err('a guard only looks: it cannot move anything', a.guard); place(ok); }); }, idle); place(next);
          };
          // Nothing can reach an arm after the last case is taken. It is still checked.
          if (still.length) go(false); else { const n = paths.length; dry(() => go(true)); paths.length = n; }
          if (!a.guard) rows.push(p);
        }
        const gap = left(rows, t); if (gap.length) err(t.k === 'enum' || t.k === 'Bool' ? `this \`match\` misses ${gap.map((n) => `\`${n}\``).join(', ')}` : 'this `match` needs a `case _`', e);
        dead = true;
      }
      place(end); moved = meet(paths); dead = paths.every((p) => p.dead);
    }
    function blockValue(b, take) {                   // runs a block; its last expression goes to `take`
      scoped(b, () => { b.body.forEach((s, i) => { if (i === b.body.length - 1 && take && isExpr(s)) during(s, () => take(s)); else statement(s); }); if (take && !dead && !(b.body.length && isExpr(b.body[b.body.length - 1]))) err('this path produces no value', closing(b)); });
    }
    const isExpr = (s) => !['let', 'while', 'for', 'guard', 'return', 'break', 'continue', 'assign'].includes(s.kind);
    function branchValue(e, wanted) {
      if (e.kind === 'if' && !e.other) { branches(e, (b) => blockValue(b, null)); return { type: VOID }; }
      const d = V(null); let type = wanted || null, home = null; const s = { k: 'reg', v: d };
      branches(e, (b, idle) => blockValue(b, (x) => { const v = value(x, type || undefined); if (idle) return; if (v.type.k === 'Never') return; if (!type) type = v.type; if (v.type.k === 'Void') return; if (!scalar(v.type)) { home = home || mem({ slot: slot(size(v.type)) }, 0); at(x, () => copyWords(home, v.place, size(v.type))); return; } at(x, () => store(s, v.op)); }));
      type = type || NEVER; return type.k === 'Void' ? { type } : home ? { type, place: home, owned: true } : { type, op: d };
    }
    const branchInto = (e, pl, t) => { if (e.kind === 'if' && !e.other) err('an `if` used as a value needs an `else`', e); branches(e, (b) => blockValue(b, (x) => into(x, pl, t))); };

    // ---- statements ----
    const pinned = (name, body) => JSON.stringify(body, (k, x) => (k === 'span' || k === 'close' ? undefined : x)).includes(`"kind":"borrow","file":"${body.file}","mut":true,"value":{"kind":"name","file":"${body.file}","name":"${name}"}`) || JSON.stringify(body, (k, x) => (k === 'span' || k === 'close' ? undefined : x)).includes(`"kind":"borrow","file":"${body.file}","mut":false,"value":{"kind":"name","file":"${body.file}","name":"${name}"}`);
    function statement(s) { at(s, () => { if (dead) err('this can never run', s); during(s, () => statement_(s)); }, null); }
    function statement_(s) {
      switch (s.kind) {
        case 'let': {
          const t = s.type ? resolve(s.type) : null, x = strip(s.value), n = { span: s.nameSpan, file: s.file };
          if (t && t.k === 'ref') err('a reference cannot be bound to a name', s.type);
          if (s.name === '_') { const v = value(s.value, t || undefined); if (v.owned) drop(v.place, v.type, 'a discarded value'); return; }
          const big = t ? !scalar(t) : null; let ty = t, pl;
          if (big || x.kind === 'list' || x.kind === 'repeat') { ty = typeOf(s.value, t); pl = mem({ slot: slot(size(ty)) }, 0); into(s.value, pl, ty); }
          else {
            const v = value(s.value, t || undefined); ty = v.type;
            if (ty.k === 'Void') err('this produces no value to bind', s.value); if (ty.k === 'Never') return;
            if (!scalar(ty)) { const y = x.kind === 'move' && strip(x.value), was = y && find((y.kind === 'force' ? strip(y.value) : y).name); if (v.owned && !(was && was.mut) && v.place.base && v.place.base.slot !== undefined) pl = v.place; else { pl = mem({ slot: slot(size(ty)) }, 0); copyWords(pl, v.place, size(ty)); } }
            else if (pinned(s.name, F.f.decl.body)) { pl = mem({ slot: slot(1) }, 0); store(pl, v.op, s.name); }
            else { pl = { k: 'reg', v: V(s.name, ty) }; emit({ op: 'mov', d: pl.v, a: v.op }); }
          }
          bind(n, s.name, ty, s.mut, pl, s.value); return;
        }
        case 'assign': return assign(s);
        case 'while': {
          if (!s.bind) return loop(s, s.cond ? (t, f) => decide(s.cond, t, f) : null, null);
          let enter; return loop(s, (t, f) => { enter = unwrapping(s.bind, 'while', s.body, f); }, null, () => enter());
        }
        case 'guard': {
          const ok = label(), no = label(); let enter = null; if (s.bind) { enter = unwrapping(s.bind, 'guard', F.f.decl.body, no); jump(ok); } else decide(s.cond, ok, no);
          const before = new Map(moved); place(no); blockValue(s.other, null); if (!dead) err('the `else` of a `guard` has to leave: `return`, `break`, `continue` or `panic`', s.other); moved = before; place(ok);
          if (enter && s.bind.name === '_') { scopes.push({ vars: new Map(), order: [] }); enter(); dropScopes(scopes.length - 1); scopes.pop(); } else if (enter) enter(); return;
        }
        case 'for': {
          let hi;
          scopes.push({ vars: new Map(), order: [] });
          const i = V(s.name === '_' ? null : s.name, INT); during(s, () => { emit({ op: 'mov', d: i, a: value(s.from, INT).op });
          hi = value(s.to, INT).op; if (!isC(hi)) { const h = V(null); emit({ op: 'mov', d: h, a: hi }); hi = h; } });
          bind({ span: s.nameSpan, file: s.file }, s.name, INT, false, { k: 'reg', v: i }, { kind: 'list', items: [s.from, s.to] });
          const head = { span: s.range, file: s.file };
          loop(s, (t, f) => at(head, () => { if (s.inclusive) emit({ op: 'br', cc: 3, a: reg(hi), b: i, to: t }); else emit({ op: 'br', cc: 2, a: i, b: reg(hi), to: t }); jump(f); }), (again) => at(head, () => { if (s.inclusive) emit({ op: 'br', cc: 0, a: i, b: reg(hi), to: again }); emit({ op: 'alu', fn: FN.add, d: i, a: i, b: C(1) }); }));
          scopes.pop(); return;
        }
        case 'return': {
          const t = F.f.ret;
          if (s.value) { if (t.k === 'Void') err('this function returns nothing', s.value); result(s.value); } else if (t.k !== 'Void') err(`this function returns \`${show(t)}\``, s);
          if (!dead) { dropScopes(0); leave(); } dead = true; return;
        }
        case 'break': case 'continue': {
          const l = loops[loops.length - 1]; if (!l) err(`\`${s.kind}\` outside a loop`, s); dropScopes(l.depth);
          if (s.kind === 'break') { l.exits.push({ dead: false, moved: new Map(moved) }); jump(l.end); } else { l.backs.push(new Map(moved)); jump(l.next); } return;
        }
      }
      if (s.kind === 'if' || s.kind === 'match') return branches(s, (b) => blockValue(b, null));
      const v = value(s); if (v.owned) drop(v.place, v.type, 'an unused value');
    }
    const revives = (n, name) => !!n && typeof n === 'object' && (Array.isArray(n) ? n.some((x) => revives(x, name)) : (n.kind === 'assign' && strip(n.target).kind === 'name' && strip(n.target).name === name) || Object.entries(n).some(([k, x]) => k !== 'span' && k !== 'close' && revives(x, name)));
    function loop(s, test, step, enter) {
      const top = label(), body = label(), next = label(), end = label();
      // A variable that is gone on the way in may be back from the second round on.
      for (const [v, m] of moved) if (!m.maybe && v.flag !== undefined && revives(s.body, v.name)) moved.set(v, { ...m, maybe: true });
      const start = new Map(moved); place(top); const l = { end, next, depth: scopes.length, exits: [], backs: [] };
      if (test) { test(body, end); l.exits.push({ dead: false, moved: new Map(moved) }); place(body); }
      loops.push(l); const n = loans.length; if (enter) { scopes.push({ vars: new Map(), order: [] }); enter(); }
      blockValue(s.body, null); if (enter) { if (!dead) at(closing(s.body), () => dropScopes(scopes.length - 1)); scopes.pop(); loans.length = n; } loops.pop(); if (!dead) l.backs.push(new Map(moved));
      for (const b of l.backs) for (const [v, m] of b) if (!start.has(v) && scopes.some((x) => x.order.includes(v))) err(`\`${v.name}\` is moved here, and the loop comes round again`, m.node, 'give it a new value before the end of the loop body');
      if (code[code.length - 1].op === 'label' || !dead || l.backs.length) { place(next); if (step) step(end); jump(top); }
      dead = !l.exits.length; if (l.exits.length) { place(end); moved = meet(l.exits); }
    }
    function assign(s) {
      { const p = path(s.target); if (p) for (const x of borrows(s.value)) { const q = x.mut && path(x.value); if (q && overlap(p, q)) err(`\`${text(s.target)}\` is written here, and the right side borrows \`${text(x.value)}\` exclusively: what it writes would be lost`, x, 'give the right side a `let` of its own first'); } }
      const x = strip(s.target); if (x.kind === 'chain') return assignChain(s, x);
      if (s.op === '=') {
        // The right side runs first, then the place it lands in is found.
        const v0 = x.kind === 'name' && find(x.name);
        if (v0 && !scalar(v0.type) && v0.type.k !== 'ref') {
          if (!v0.mut) err(`\`${v0.name}\` is a \`let\`: it cannot be given a new value`, s.target);
          changes(path(x), s, x); const gone = moved.get(v0);
          if (gone && !gone.maybe && !mentions(s.value, x.name)) { into(s.value, v0.place, v0.type); moved.delete(v0); flag(v0, 0); return; }
          const t = mem({ slot: slot(size(v0.type)) }, 0); into(s.value, t, v0.type); if (dead) return; if (v0.borrowed) drop(v0.place, v0.type, v0.name); else dropVar(v0); copyWords(v0.place, t, size(v0.type)); moved.delete(v0); flag(v0, 0); return;
        }
        const isPlainLocal = v0 && v0.place.k === 'reg' && v0.type.k !== 'ref';
        if (isPlainLocal) { if (!v0.mut) err(`\`${v0.name}\` is a \`let\`: it cannot be given a new value`, s.target); const v = value(s.value, v0.type); store(v0.place, v.op); moved.delete(v0); return; }
        const want = dry(() => target(s.target)).type, v = value(s.value, want); if (v.type.k === 'Never') return;
        changes(path(x), s, x); const p = target(s.target); if (scalar(want)) store(p.place, v.op, text(s.target)); else { drop(p.place, want, text(s.target)); copyWords(p.place, v.place, size(want)); } return;
      }
      const p = target(s.target); if (p.type.k !== 'Int') err(`\`${s.op}\` works on \`Int\``, s.target);
      const old = load(p.place, text(s.target)), r = arith(s.op.slice(0, -1), old, value(s.value, INT).op, s); store(p.place, r, text(s.target));
    }
    // `a?.b = v` works v out first, and writes it only if there is somewhere to.
    function assignChain(s, x) {
      const want = dry(() => target(walk(x, label()))).type, none = label(), end = label();
      if (s.op !== '=' && want.k !== 'Int') err(`\`${s.op}\` works on \`Int\``, s.target);
      let v = value(s.value, want); if (v.type.k === 'Never') return; if (!scalar(want) && !v.owned) { const pl = mem({ slot: slot(size(want)) }, 0); copyWords(pl, v.place, size(want)); v = { type: want, place: pl }; }
      changes(path(x.base), s, x.base); const p = target(walk(x, none)), n = text(s.target);
      if (s.op !== '=') store(p.place, arith(s.op.slice(0, -1), load(p.place, n), v.op, s), n); else if (scalar(want)) store(p.place, v.op, n); else { drop(p.place, want, n); copyWords(p.place, v.place, size(want)); }
      if (needsDrop(want)) { jump(end); place(none); drop(v.place, want, 'a value with nowhere to go'); place(end); } else place(none);
    }
    function target(e) { return at(e, () => { const p = lookPlace(e); if (!p) err('this cannot be assigned to', e); if (!p.mut) { const s = strip(e); err(`\`${text(e)}\` cannot be changed here`, e, p.byRef ? (p.root.name === 'self' ? 'the method takes `&self`; it needs `&var self`' : 'the parameter is `&`; it needs `&var`') : s.kind === 'name' ? 'declare it `var`' : undefined); } return p; }); }
    const leave = () => emit({ op: 'ret', v: F.retv });
    function result(e) { const t = F.f.ret; if (scalar(t)) { const v = value(e, t); if (v.type.k !== 'Never') emit({ op: 'mov', d: F.retv, a: v.op }); } else into(e, F.sret, t); }

    function body(f) {
      holes.clear(); fnCtx = F = { f, name: f.name, vregs: [], labels: 0, slots: [], calls: new Set(), params: [], retv: null, sret: null };
      code = F.code = []; scopes = [{ vars: new Map(), order: [] }]; loops = []; dead = false; moved = new Map(); loans = []; held = []; iffy = 0; zero = null; why = null;
      const d = f.decl, b = d.body; span = { file: d.file, a: d.nameSpan[0], b: d.nameSpan[1] };
      if (!scalar(f.ret) && size(f.ret)) { const r = V('result'); F.params.push(r); F.sret = mem({ r }, 0); } else if (scalar(f.ret)) F.retv = V('result');
      if (f.self) { const r = V('self', f.self); F.params.push(r); bind(d, 'self', f.self, false, { k: 'reg', v: r }); }
      for (const p of f.params) {
        const r = V(p.name, p.type); F.params.push(r);
        let pl = { k: 'reg', v: r }; if (!scalar(p.type)) pl = mem({ r }, 0); else if (p.type.k !== 'ref' && pinned(p.name, b)) { pl = mem({ slot: slot(1) }, 0); store(pl, r, p.name); }
        bind(p.node, p.name, p.type, false, pl);
      }
      const last = b.body[b.body.length - 1];
      scopes.push({ vars: new Map(), order: [] });
      b.body.forEach((s) => { if (s === last && isExpr(s) && f.ret.k !== 'Void') at(s, () => { if (dead) err('this can never run', s); during(s, () => result(s)); }, null); else statement(s); });
      if (!dead) { if (f.ret.k !== 'Void' && !(last && isExpr(last))) err(`\`${d.name}\` returns \`${show(f.ret)}\`, and this path returns nothing`, closing(b)); at(closing(b), () => { dropScopes(0); leave(); }); }
      F.code = code.flatMap((x) => (x.op === 'zero' ? x.list.map((d) => ({ op: 'mov', d, a: C(1), span: x.span, why: x.why })) : [x])); fnCtx = null; return F;
    }
    const bodies = new Map(); for (const f of all) if (!f.extern) bodies.set(f, body(f));
    const main = funcs.get('main'); if (!main) err('a program needs `func main()`', { span: [0, 1], file: decls[0] && decls[0].file });
    if (main.params.length || main.ret.k !== 'Void') err('here `main` takes nothing and returns nothing', main.decl);
    // Only what `main` reaches is built.
    const order = [], seen = new Set(); (function reach(f) { if (seen.has(f)) return; seen.add(f); order.push(bodies.get(f)); for (const g of bodies.get(f).calls) reach(g); })(main);
    // How a wide enum lies in memory, word by word, for the page to draw.
    const words = (t, name, off) => (t.k === 'struct' ? t.fields.flatMap((f) => words(f.type, `${name}.${f.name}`, off + f.off)) : t.k === 'array' ? Array.from({ length: Math.min(t.n, 8) }, (_, i) => words(t.elem, `${name}[${i}]`, off + i * size(t.elem))).flat() : [{ name, off, cases: t.k === 'enum' ? Object.fromEntries([...t.cases].map(([n, v]) => [v, n])) : null }, ...(t.wide ? Array.from({ length: t.size - 1 }, (_, i) => ({ name: `${name}, word ${i + 1}`, off: off + i + 1, cases: null })) : [])]);
    const layouts = {}; for (const t of [...types.values(), ...optionals.values()]) if (t.wide) layouts[t.name] = { size: t.size, optional: !!t.opt, cases: [...t.cases].map(([name, tag]) => ({ name, tag, words: t.parts.get(name).flatMap((q) => words(q.type, t.opt ? show(q.type) : q.name, q.off)) })) };
    return { layouts, functions: order, image, statics: [...statics.values()].map((s) => ({ name: s.name, addr: s.addr, size: size(s.type) })) };
  }

  const api = { lower, ZERO };
  if (typeof module !== 'undefined') module.exports = api; else root.Lower = api;
})(typeof self !== 'undefined' ? self : this);
