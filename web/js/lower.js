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
    const scalar = (t) => t.k === 'Int' || t.k === 'Bool' || t.k === 'enum' || t.k === 'ref';
    const size = (t) => t.k === 'struct' ? t.size : t.k === 'array' ? t.n * size(t.elem) : t.k === 'Void' ? 0 : 1;
    const noCopy = (t) => t.k === 'struct' ? t.noCopy || t.fields.some((f) => noCopy(f.type)) : t.k === 'array' && noCopy(t.elem);
    const needsDrop = (t) => t.k === 'struct' ? !!t.deinit || t.fields.some((f) => needsDrop(f.type)) : t.k === 'array' && needsDrop(t.elem);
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
        case 'array': { const n = constInt(t.count, 'an array length'); if (n < 0) err('an array length cannot be negative', t.count); return { k: 'array', elem: resolve(t.elem), n }; }
      }
      const known = { Int: INT, Bool: BOOL, Void: VOID, Never: NEVER }[t.name] || types.get(t.name);
      if (!known) err(['UInt', 'UInt8', 'UInt16', 'Int8', 'Int16', 'Int32', 'UInt32', 'Int64', 'UInt64', 'Byte', 'String', 'Float', 'Vector', 'Map', 'Set'].includes(t.name) ? `Crosscut has \`Int\` and \`Bool\`, and no \`${t.name}\` yet` : `there is no type \`${t.name}\``, t);
      if (known.k === 'struct' && known.size === undefined) layout(known);
      return known;
    }
    function layout(t) {
      if (t.busy) err(`recursive type \`${t.name}\` has infinite size`, t.decl);
      t.busy = true; let at = 0; t.fields = t.decl.fields.map((f) => { const type = resolve(f.type); if (type.k === 'ref') err('a struct field may not be a reference', f); const o = { name: f.name, type, off: at }; at += size(type); return o; });
      t.size = at; t.busy = false;
    }
    const define = (map, d, v) => { if (map.has(d.name)) err(`\`${d.name}\` is defined more than once`, { span: d.nameSpan, file: d.file }); map.set(d.name, v); };
    let fnCtx = null;

    for (const d of decls) if (d.kind === 'static' && !d.mut && d.type.kind === 'named' && d.type.name === 'Int') { if (!d.value) err('an `Int` static needs a value', d); define(consts, d, constInt(d.value, `the static \`${d.name}\``)); }
    for (const d of decls) {
      if (d.kind === 'struct') define(types, d, { k: 'struct', name: d.name, decl: d, methods: new Map() });
      if (d.kind === 'enum') {
        const cases = new Map(); d.cases.forEach((c, i) => { if (cases.has(c.name)) err(`\`${c.name}\` is a case twice`, c); if (d.backing && !c.value) err('every case of a backed enum states its value', c); cases.set(c.name, c.value ? constInt(c.value, 'a case value') : i); });
        define(types, d, { k: 'enum', name: d.name, decl: d, cases, backed: !!d.backing, methods: new Map() });
      }
    }
    for (const t of types.values()) if (t.k === 'struct' && t.size === undefined) layout(t);
    for (const d of decls) if (d.kind === 'static' && !consts.has(d.name)) {
      const type = resolve(d.type); let addr;
      if (d.symbol === 'screen') { if (size(type) !== 256) err('the screen is 256 words: `[Int; 256]`', d.type); addr = ISA.SCREEN; } else if (d.symbol === 'keys') addr = ISA.KEYS;
      else { addr = dataAt; dataAt += size(type); if (dataAt > ISA.STACK_TOP - 128) err('the statics do not fit in this machine’s memory', d); }
      if (d.value) init(d.value, type, addr);
      define(statics, d, { name: d.name, type, addr, mut: d.mut });
    }
    function init(e, t, at) {
      e = strip(e); if (e.kind === 'member' && t.k === 'enum' && t.cases.has(e.name)) { const v = t.cases.get(e.name); if (v) image.push([at, v & 0xffff]); return; }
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
        if (d.trait === 'NoCopy') { if (t.k !== 'struct') err('Crosscut knows `NoCopy` structs only', d); t.noCopy = true; }
        for (const m of d.members) { const f = signature(m, t); if (m.name === 'deinit') { if (d.trait !== 'NoCopy') err('a hand-written `deinit` goes inside the `NoCopy` conformance', m); if (!f.self || !f.self.mut) err('`deinit` takes `&var self`', m); t.deinit = f; } define(t.methods, m, f); all.push(f); }
      }
    }
    for (const t of types.values()) if (t.k === 'struct' && !t.noCopy) { const f = t.fields.find((x) => noCopy(x.type)); if (f) err(`\`${t.name}\` owns \`${f.name}\`, which is NoCopy: declare \`extension ${t.name}: NoCopy {}\``, t.decl); }

    // ---- function bodies ----
    let F, code, span, why, scopes, loops, dead, moved;
    const emit = (op) => { if (!dead) code.push({ ...op, span, why }); };
    const V = (name, type) => { F.vregs.push({ name, type }); return F.vregs.length - 1; };
    const label = () => `L${F.labels++}`;
    const place = (l) => { dead = false; code.push({ op: 'label', name: l }); };
    const jump = (l) => { emit({ op: 'jmp', to: l }); dead = true; };
    const at = (n, fn, reason) => { const s = span, w = why; span = { file: n.file, a: n.span[0], b: n.span[1] }; if (reason !== undefined) why = reason; const r = fn(); span = s; why = w; return r; };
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

    const find = (name) => { for (let i = scopes.length - 1; i >= 0; i--) if (scopes[i].vars.has(name)) return scopes[i].vars.get(name); return null; };
    const mentions = (e, name) => e && typeof e === 'object' && (Array.isArray(e) ? e.some((x) => mentions(x, name)) : (e.kind === 'name' && e.name === name) || Object.values(e).some((x) => x && typeof x === 'object' && mentions(x, name)));
    function bind(n, name, type, mut, pl, init) {
      if (name === '_') return;
      const old = find(name); if (old && !mentions(init, name)) err(`\`${name}\` is already defined here, and this value does not come from it`, n);
      if (!old && (consts.has(name) || statics.has(name))) err(`\`${name}\` is already a static`, n);
      const v = { name, type, mut, place: pl, node: n }; const s = scopes[scopes.length - 1]; s.vars.set(name, v); s.order.push(v); return v;
    }

    // ---- drops: what runs when a value ends ----
    function drop(pl, t, name) {
      if (!needsDrop(t)) return;
      const w = why; why = { drop: name, type: t.name || show(t) };
      if (t.k === 'array') { for (let i = t.n - 1; i >= 0; i--) drop(shift(pl, i * size(t.elem)), t.elem, name); why = w; return; }
      if (t.deinit) { calls(t.deinit); emit({ op: 'call', fn: t.deinit, args: [address(pl)], d: null }); }
      for (let i = t.fields.length - 1; i >= 0; i--) drop(shift(pl, t.fields[i].off), t.fields[i].type, `${name}.${t.fields[i].name}`);
      why = w;
    }
    function dropVar(v) {
      if (!needsDrop(v.type)) return; const m = moved.get(v);
      if (m && m.maybe) err(`\`${v.name}\` is moved on some paths and not on others, and Crosscut needs one answer by the end of its scope`, m.node);
      if (!m) drop(v.place, v.type, v.name);
    }
    const dropScopes = (down) => { for (let i = scopes.length - 1; i >= down; i--) for (let j = scopes[i].order.length - 1; j >= 0; j--) dropVar(scopes[i].order[j]); };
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

    // ---- places ----
    function touchStatic(s, e) {
      if (s.mut && !F.f.unsafe) err(`\`${F.f.decl.name}\` is not declared \`unsafe\`, but its body names the unsafe static \`${s.name}\`: write \`unsafe\` after its parameter list`, e);
    }
    function lookPlace(e) {                          // -> { place, type, mut, root } or null if e is no place
      e = strip(e);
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
        const p = lookPlace(e.base) || (() => { const x = value(e.base); if (scalar(x.type) || !x.place) err(`\`${show(x.type)}\` has no fields`, e.base); if (needsDrop(x.type)) err('bind this value to a `let` before reading its parts', e.base); return { place: x.place, type: x.type, mut: false }; })();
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
    const timesConst = (v, k) => { let out = null; for (let b = 15; b >= 0; b--) { if (out !== null) out = alu('shl', out, C(1)); if ((k >> b) & 1) out = out === null ? alu('add', v, C(0)) : alu('add', out, v); } return out === null ? ZERO : out; };
    const lineOf = (n) => src[n.file].slice(0, n.span[0]).split('\n').length;

    // ---- expressions ----
    // A scalar comes back as { type, op }, anything larger as { type, place }.
    function value(e, wanted) {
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
        case 'name': case 'index': case 'member': {
          if (e.kind === 'member') {
            const b = strip(e.base), t = b.kind === 'name' && !find(b.name) && types.get(b.name);
            if (t) { if (t.k === 'enum' && t.cases.has(e.name)) return { type: t, op: C(t.cases.get(e.name)) }; err(`\`${t.name}\` has no ${t.k === 'enum' ? 'case' : 'static value'} \`${e.name}\``, e); }
          }
          const p = lookPlace(e);
          if (!p) err(e.kind === 'name' ? (funcs.has(e.name) || types.has(e.name) ? `\`${e.name}\` is not a value here` : `there is nothing named \`${e.name}\` here`) : `\`${e.name}\` is a method: call it with \`()\``, e);
          if (scalar(p.type)) return { type: p.type, op: load(p.place, text(e)) };
          if (noCopy(p.type)) err(`this reads a place of type \`${show(p.type)}\`, which is NoCopy, by value`, e, p.part || p.byRef ? 'borrow it instead' : `write \`move ${text(e)}\` to take it`);
          return { type: p.type, place: p.place };
        }
        case 'move': {
          const x = strip(e.value), v = x.kind === 'name' && find(x.name);
          if (!v) err('`move` takes a whole local binding', e);
          if (v.type.k === 'ref') err(`cannot move out of \`${v.name}\`: it names a place it only borrows`, e);
          const p = lookPlace(x); moved.set(v, { node: e });
          return scalar(v.type) ? { type: v.type, op: load(p.place) } : { type: v.type, place: v.place, owned: true };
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
    const COMPARE = { '==': 0, '!=': 1, '<': 2, '>=': 3, '>': 2, '<=': 3 };
    const hasBody = (e) => e && typeof e === 'object' && (Array.isArray(e) ? e.some(hasBody) : e.kind === 'if' || e.kind === 'match' || Object.entries(e).some(([k, x]) => k !== 'span' && x && typeof x === 'object' && hasBody(x)));
    function binary(e) {
      if (e.op === '&&' || e.op === '||') { const d = V(null), t = label(), f = label(), end = label(); cond(e, t, f); place(t); emit({ op: 'mov', d, a: C(1) }); jump(end); place(f); emit({ op: 'mov', d, a: C(0) }); place(end); return bool(d); }
      if (e.op === '..' || e.op === '..=') err('a range goes in a `for` head or a pattern', e);
      let a = value(e.left); const isCmp = e.op in COMPARE;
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
      if (x.kind === 'binary' && (x.op === '&&' || x.op === '||')) { const mid = label(); if (x.op === '&&') cond(x.left, mid, f); else cond(x.left, t, mid); place(mid); return cond(x.right, t, f); }
      at(e, () => {
        if (x.kind === 'binary' && x.op in COMPARE) {
          let a = value(x.left); if (!isC(a.op) && hasBody(x.right)) { const c = V(null); emit({ op: 'mov', d: c, a: a.op }); a = { ...a, op: c }; }
          const b = value(x.right); comparable(a, b, x);
          const swap = x.op === '>' || x.op === '<=', l = reg(swap ? b.op : a.op), r = reg(swap ? a.op : b.op);
          emit({ op: 'br', cc: COMPARE[x.op], a: l, b: r, to: t });
        } else { const v = value(e, BOOL); emit({ op: 'br', cc: 1, a: reg(v.op), b: ZERO, to: t }); }
        jump(f);
      });
    }

    // Puts a value straight into its home, which saves a copy and is where an
    // owned value changes hands.
    function into(e, pl, t) {
      const x = strip(e);
      at(e, () => {
        if (scalar(t)) { store(pl, value(e, t).op, undefined); return; }
        if (x.kind === 'call') { const r = call(x, pl); if (!same(r.type, t) && r.type.k !== 'Never') err(`expected \`${show(t)}\`, found \`${show(r.type)}\``, e); return; }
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
    function typeOf(e, wanted) {
      if (wanted) return wanted; e = strip(e);
      const elem = strip(e.kind === 'repeat' ? e.value : e.items[0]);
      const t = elem.kind === 'bool' ? BOOL : elem.kind === 'repeat' || elem.kind === 'list' ? typeOf(elem) : elem.kind === 'member' && elem.base.kind === 'name' && types.has(elem.base.name) ? types.get(elem.base.name) : elem.kind === 'call' && elem.callee.kind === 'name' && types.has(elem.callee.name) ? types.get(elem.callee.name) : INT;
      return { k: 'array', elem: t, n: e.kind === 'repeat' ? constInt(e.count, 'a repeat count') : e.items.length };
    }

    // ---- calls ----
    // One writer or many readers: a place lent as `&var` may not be named by any
    // other argument of the same call. sawc's borrow checker does far more.
    const path = (e) => { e = strip(e); if (e.kind === 'name') return [e.name]; if (e.kind === 'member') { const b = path(e.base); return b && [...b, e.name]; } if (e.kind === 'index') { const b = path(e.base); return b && [...b, '[]']; } return null; };
    const overlap = (a, b) => { for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return false; return true; };
    function touching(e, p) {
      if (!e || typeof e !== 'object') return null; if (Array.isArray(e)) { for (const x of e) { const t = touching(x, p); if (t) return t; } return null; }
      const q = e.kind && path(e); if (q) { if (overlap(p, q)) return e; if (e.kind === 'index') return touching(e.index, p); return null; }
      for (const [k, x] of Object.entries(e)) if (k !== 'span' && x && typeof x === 'object') { const t = touching(x, p); if (t) return t; } return null;
    }
    function exclusive(args, self) {
      args.forEach((a, i) => {
        const x = strip(a.value); if (x.kind !== 'borrow') return; const p = path(x.value); if (!p) return;
        args.forEach((b, j) => { if (j === i) return; const y = strip(b.value); if (!x.mut && !(y.kind === 'borrow' && y.mut)) return; const t = touching(b.value, p); if (t) err(`\`${text(t)}\` is used here while \`${text(x)}\` ${x.mut ? 'holds it exclusively' : 'is reading it'} for the same call`, t); });
        if (self && x.mut) { const q = path(self); if (q && overlap(p, q)) err(`\`${text(x.value)}\` is also the receiver of this call`, x); }
      });
    }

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
        if (t) { f = t.methods.get(c.name); if (!f || c.name === 'init') err(`\`${t.name}\` has no static method \`${c.name}\``, c); if (f.self) err(`\`${c.name}\` needs a value to act on`, c); }
        else {
          const p = lookPlace(c.base) || (() => { const v = value(c.base); if (needsDrop(v.type)) err('bind this value to a `let` before calling its methods', c.base); if (v.place) return { place: v.place, type: v.type, mut: true }; const s = mem({ slot: slot(1) }, 0); store(s, v.op); return { place: s, type: v.type, mut: false }; })();
          if (p.type.k === 'array' && c.name === 'len') return int(C(p.type.n));
          f = p.type.methods && p.type.methods.get(c.name); if (!f) err(`\`${show(p.type)}\` has no method \`${c.name}\``, c);
          if (!f.self) err(`\`${c.name}\` is static: call it as \`${p.type.name}.${c.name}(…)\``, c);
          if (c.name === 'deinit') err('`deinit` runs by itself when a value ends', c);
          if (f.self.mut && !p.mut) err(`\`${c.name}\` takes \`&var self\`, and \`${text(c.base)}\` cannot be changed here`, c.base, p.root && p.root.node ? `declare it \`var\`` : undefined);
          let pl = p.place; if (pl.k === 'reg') { pl = mem({ slot: slot(1) }, 0); store(pl, p.place.v); self = { back: p.place, pl }; }
          self = { ...self, addr: address(pl), pl };
        }
      } else err('Crosscut calls functions by name', c);
      if (f.extern) { if (e.args.length) err('`wait_frame` takes nothing', e); emit({ op: 'wait' }); return { type: VOID }; }

      // Arguments, in the order they are written.
      const given = new Array(f.params.length).fill(null); let n = 0;
      for (const a of e.args) { const i = a.label ? f.params.findIndex((p) => p.name === a.label) : n; if (a.label && i < 0) err(`\`${f.decl.name}\` has no parameter \`${a.label}\``, a); if (i >= f.params.length) err(`\`${f.decl.name}\` takes ${f.params.length} argument${f.params.length === 1 ? '' : 's'}`, a); if (given[i] !== null) err(`\`${f.params[i].name}\` is given twice`, a); given[i] = argument(a.value, f.params[i]); n = i + 1; }
      f.params.forEach((p, i) => { if (given[i] === null) { if (!p.def) err(`\`${f.decl.name}\` needs \`${p.name}: ${show(p.type)}\``, e); given[i] = C(constInt(p.def, 'a default value')); } });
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
        return at(e, () => { const pl = lookPlace(x.value); if (!pl) err('`&` takes the address of something stored', x.value); if (!same(pl.type, p.type.to)) err(`expected \`${show(p.type)}\`, found a \`${show(pl.type)}\``, e); if (x.mut && !pl.mut) err(`\`${text(x.value)}\` cannot be changed here, so it cannot be lent as \`&var\``, e); if (pl.place.k === 'reg') err('Crosscut cannot lend a loop variable or a pattern binding: copy it to a `var` first', x.value); return address(pl.place); });
      }
      if (scalar(p.type)) return value(e, p.type).op;
      const v = value(e, p.type); if (v.owned) return at(e, () => address(v.place));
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

    // ---- if and match ----
    // `sink(block)` lowers one arm; the paths then meet.
    function branches(e, sink) {
      const end = label(), paths = []; const start = new Map(moved);
      const arm = (body) => { moved = new Map(start); sink(body); paths.push({ dead, moved }); if (!dead) emit({ op: 'jmp', to: end }); dead = true; };
      if (e.kind === 'if') {
        const t = label(), f = label(); cond(e.cond, t, f); const after = new Map(moved); start.clear(); after.forEach((v, k) => start.set(k, v));
        place(t); arm(e.then); place(f); if (e.other) arm(e.other); else { paths.push({ dead: false, moved: new Map(start) }); }
      } else {
        const s = value(e.subject); if (!scalar(s.type) || s.type.k === 'ref') err('Crosscut matches on `Int`, `Bool` and enums', e.subject);
        const v = isC(s.op) ? reg(s.op) : s.op, seen = new Set(); let open = true; const t = s.type;
        for (const a of e.arms) {
          if (!open) err('nothing reaches this arm', a); const next = label(), p = a.pattern; let binds = null;
          at(p, () => {
            const test = (k) => { if (seen.has(k)) err('this arm repeats an earlier one', p); seen.add(k); if (t.k === 'enum' ? seen.size === t.cases.size : t.k === 'Bool' && seen.size === 2) { open = false; return; } emit({ op: 'br', cc: 1, a: v, b: reg(C(k)), to: next }); };
            if (p.kind === 'any') open = false;
            else if (p.kind === 'case') { if (t.k === 'enum') { if (!t.cases.has(p.name)) err(`\`${t.name}\` has no case \`${p.name}\``, p); test(t.cases.get(p.name)); } else { binds = p; open = false; } }
            else if (p.kind === 'lit') { if ((t.k === 'Bool') !== !!p.bool || t.k === 'enum') err(`this pattern does not match a \`${show(t)}\``, p); test(p.value); }
            else { if (t.k !== 'Int') err(`this pattern does not match a \`${show(t)}\``, p); emit({ op: 'br', cc: 2, a: v, b: reg(C(p.lo)), to: next }); emit({ op: 'br', cc: 2, a: reg(C(p.hi)), b: v, to: next }); }
          });
          scopes.push({ vars: new Map(), order: [] }); if (binds) { const c = V(binds.name); emit({ op: 'mov', d: c, a: v }); bind(binds, binds.name, t, false, { k: 'reg', v: c }, null); } arm(a.body); scopes.pop(); place(next);
        }
        if (open) err(t.k === 'enum' ? `this \`match\` misses ${[...t.cases].filter(([, x]) => !seen.has(x)).map(([n]) => `\`${n}\``).join(', ')}` : 'this `match` needs a `case _`', e);
        dead = true;
      }
      place(end); moved = meet(paths); dead = paths.every((p) => p.dead);
    }
    function blockValue(b, take) {                   // runs a block; its last expression goes to `take`
      scoped(b, () => { b.body.forEach((s, i) => { if (i === b.body.length - 1 && take && isExpr(s)) take(s); else statement(s); }); if (take && !dead && !(b.body.length && isExpr(b.body[b.body.length - 1]))) err('this path produces no value', closing(b)); });
    }
    const isExpr = (s) => !['let', 'while', 'for', 'return', 'break', 'continue', 'assign'].includes(s.kind);
    function branchValue(e, wanted) {
      if (e.kind === 'if' && !e.other) { branches(e, (b) => blockValue(b, null)); return { type: VOID }; }
      const d = V(null); let type = wanted || null, home = null; const s = { k: 'reg', v: d };
      branches(e, (b) => blockValue(b, (x) => { const v = value(x, type || undefined); if (v.type.k === 'Never') return; if (!type) type = v.type; if (v.type.k === 'Void') return; if (!scalar(v.type)) { home = home || mem({ slot: slot(size(v.type)) }, 0); at(x, () => copyWords(home, v.place, size(v.type))); return; } at(x, () => store(s, v.op)); }));
      type = type || NEVER; return type.k === 'Void' ? { type } : home ? { type, place: home, owned: true } : { type, op: d };
    }
    const branchInto = (e, pl, t) => { if (e.kind === 'if' && !e.other) err('an `if` used as a value needs an `else`', e); branches(e, (b) => blockValue(b, (x) => into(x, pl, t))); };

    // ---- statements ----
    const pinned = (name, body) => JSON.stringify(body, (k, x) => (k === 'span' || k === 'close' ? undefined : x)).includes(`"kind":"borrow","file":"${body.file}","mut":true,"value":{"kind":"name","file":"${body.file}","name":"${name}"}`) || JSON.stringify(body, (k, x) => (k === 'span' || k === 'close' ? undefined : x)).includes(`"kind":"borrow","file":"${body.file}","mut":false,"value":{"kind":"name","file":"${body.file}","name":"${name}"}`);
    function statement(s) { at(s, () => { if (dead) err('this can never run', s); statement_(s); }, null); }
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
            if (!scalar(ty)) { if (v.owned && v.place.base && v.place.base.slot !== undefined) pl = v.place; else { pl = mem({ slot: slot(size(ty)) }, 0); copyWords(pl, v.place, size(ty)); } }
            else if (pinned(s.name, F.f.decl.body)) { pl = mem({ slot: slot(1) }, 0); store(pl, v.op, s.name); }
            else { pl = { k: 'reg', v: V(s.name, ty) }; emit({ op: 'mov', d: pl.v, a: v.op }); }
          }
          bind(n, s.name, ty, s.mut, pl, s.value); return;
        }
        case 'assign': return assign(s);
        case 'while': return loop(s, s.cond ? (t, f) => cond(s.cond, t, f) : null, null);
        case 'for': {
          scopes.push({ vars: new Map(), order: [] });
          const i = V(s.name === '_' ? null : s.name, INT); emit({ op: 'mov', d: i, a: value(s.from, INT).op });
          let hi = value(s.to, INT).op; if (!isC(hi)) { const h = V(null); emit({ op: 'mov', d: h, a: hi }); hi = h; }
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
    function loop(s, test, step) {
      const top = label(), body = label(), next = label(), end = label(); const start = new Map(moved);
      place(top); const l = { end, next, depth: scopes.length, exits: [], backs: [] };
      if (test) { test(body, end); l.exits.push({ dead: false, moved: new Map(moved) }); place(body); }
      loops.push(l); blockValue(s.body, null); loops.pop(); if (!dead) l.backs.push(new Map(moved));
      for (const b of l.backs) for (const [v, m] of b) if (!start.has(v) && scopes.some((x) => x.order.includes(v))) err(`\`${v.name}\` is moved here, and the loop comes round again`, m.node, 'give it a new value before the end of the loop body');
      if (code[code.length - 1].op === 'label' || !dead || l.backs.length) { place(next); if (step) step(end); jump(top); }
      dead = !l.exits.length; if (l.exits.length) { place(end); moved = meet(l.exits); }
    }
    function assign(s) {
      const x = strip(s.target);
      if (s.op === '=') {
        // The right side runs first, then the place it lands in is found.
        const v0 = x.kind === 'name' && find(x.name);
        if (v0 && !scalar(v0.type) && v0.type.k !== 'ref') {
          if (!v0.mut) err(`\`${v0.name}\` is a \`let\`: it cannot be given a new value`, s.target);
          const gone = moved.get(v0); if (gone && gone.maybe) err(`\`${v0.name}\` is moved on some paths and not on others here`, s.target);
          if (gone && !mentions(s.value, x.name)) { into(s.value, v0.place, v0.type); moved.delete(v0); return; }
          const t = mem({ slot: slot(size(v0.type)) }, 0); into(s.value, t, v0.type); if (!moved.get(v0)) drop(v0.place, v0.type, v0.name); copyWords(v0.place, t, size(v0.type)); moved.delete(v0); return;
        }
        const isPlainLocal = v0 && v0.place.k === 'reg' && v0.type.k !== 'ref';
        if (isPlainLocal) { if (!v0.mut) err(`\`${v0.name}\` is a \`let\`: it cannot be given a new value`, s.target); const v = value(s.value, v0.type); store(v0.place, v.op); moved.delete(v0); return; }
        // Type first (no code), then value, then place.
        const v = value(s.value); let op = v.op; if (v.type.k === 'Never') return;
        const p = target(s.target); if (!same(p.type, v.type)) err(`expected \`${show(p.type)}\`, found \`${show(v.type)}\``, s.value);
        if (scalar(p.type)) store(p.place, op, text(s.target)); else { drop(p.place, p.type, text(s.target)); copyWords(p.place, v.place, size(p.type)); } return;
      }
      const p = target(s.target); if (p.type.k !== 'Int') err(`\`${s.op}\` works on \`Int\``, s.target);
      const old = load(p.place, text(s.target)), r = arith(s.op.slice(0, -1), old, value(s.value, INT).op, s); store(p.place, r, text(s.target));
    }
    function target(e) { return at(e, () => { const p = lookPlace(e); if (!p) err('this cannot be assigned to', e); if (!p.mut) { const s = strip(e); err(`\`${text(e)}\` cannot be changed here`, e, p.byRef ? (p.root.name === 'self' ? 'the method takes `&self`; it needs `&var self`' : 'the parameter is `&`; it needs `&var`') : s.kind === 'name' ? 'declare it `var`' : undefined); } return p; }); }
    const leave = () => emit({ op: 'ret', v: F.retv });
    function result(e) { const t = F.f.ret; if (scalar(t)) { const v = value(e, t); if (v.type.k !== 'Never') emit({ op: 'mov', d: F.retv, a: v.op }); } else into(e, F.sret, t); }

    function body(f) {
      fnCtx = F = { f, name: f.name, vregs: [], labels: 0, slots: [], calls: new Set(), params: [], retv: null, sret: null };
      code = F.code = []; scopes = [{ vars: new Map(), order: [] }]; loops = []; dead = false; moved = new Map(); why = null;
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
      b.body.forEach((s) => { if (s === last && isExpr(s) && f.ret.k !== 'Void') at(s, () => { if (dead) err('this can never run', s); result(s); }, null); else statement(s); });
      if (!dead) { if (f.ret.k !== 'Void' && !(last && isExpr(last))) err(`\`${d.name}\` returns \`${show(f.ret)}\`, and this path returns nothing`, closing(b)); at(closing(b), () => { dropScopes(0); leave(); }); }
      fnCtx = null; return F;
    }
    const bodies = new Map(); for (const f of all) if (!f.extern) bodies.set(f, body(f));
    const main = funcs.get('main'); if (!main) err('a program needs `func main()`', { span: [0, 1], file: decls[0] && decls[0].file });
    if (main.params.length || main.ret.k !== 'Void') err('here `main` takes nothing and returns nothing', main.decl);
    // Only what `main` reaches is built.
    const order = [], seen = new Set(); (function reach(f) { if (seen.has(f)) return; seen.add(f); order.push(bodies.get(f)); for (const g of bodies.get(f).calls) reach(g); })(main);
    return { functions: order, image, statics: [...statics.values()].map((s) => ({ name: s.name, addr: s.addr, size: size(s.type) })) };
  }

  const api = { lower, ZERO };
  if (typeof module !== 'undefined') module.exports = api; else root.Lower = api;
})(typeof self !== 'undefined' ? self : this);
