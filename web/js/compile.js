// The back end: registers, instructions, and the listing the page shows.
(function (root) {
  const node_ = typeof module !== 'undefined';
  const ISA = node_ ? require('./isa.js') : root.ISA;
  const { parse, SawError } = node_ ? require('./parse.js') : root.Parse;
  const { lower, ZERO } = node_ ? require('./lower.js') : root.Lower;
  const RUNTIME = node_ ? require('./runtime.js') : root.RuntimeSource;
  const { OP, SP, LR, enc } = ISA;
  const isC = (o) => o !== null && typeof o === 'object';
  const SCRATCH = 7, CALLER = [1, 2, 3, 4, 5, 6], CALLEE = [8, 9, 10, 11, 12, 13];
  const INVERT = [1, 0, 3, 2, 5, 4];

  const uses = (i) => {
    const u = []; const add = (x) => { if (x !== undefined && x !== null && !isC(x) && x !== ZERO) u.push(x); };
    switch (i.op) {
      case 'alu': add(i.a); add(i.b); break;
      case 'mov': add(i.a); break;
      case 'lw': if (i.base) add(i.base.r); break;
      case 'sw': add(i.s); if (i.base) add(i.base.r); break;
      case 'br': add(i.a); add(i.b); break;
      case 'call': i.args.forEach(add); break;
      case 'ret': add(i.v); break;
    }
    return u;
  };
  const def = (i) => (i.d === undefined || i.d === null ? -1 : i.d);

  // Drops jumps to the next line, unreachable code, and results nobody reads.
  function tidy(code) {
    for (let again = true; again;) {
      again = false;
      const forward = new Map(); code.forEach((x, k) => { if (x.op === 'label') { let n = k + 1; while (code[n] && code[n].op === 'label') n++; if (code[n] && code[n].op === 'jmp' && code[n].to !== x.name) forward.set(x.name, code[n].to); } });
      for (const x of code) if (x.to && forward.has(x.to)) { let t = x.to, n = 0; while (forward.has(t) && n++ < 50) t = forward.get(t); if (t !== x.to && n < 50) { x.to = t; again = true; } }
      const targets = new Set(code.filter((x) => x.to).map((x) => x.to)), out = []; let dead = false;
      for (let k = 0; k < code.length; k++) {
        const x = code[k];
        if (x.op === 'label') { if (!targets.has(x.name)) { again = true; continue; } dead = false; }
        if (dead) { again = true; continue; }
        const nextIs = (l, from) => { for (let n = from; code[n] && code[n].op === 'label'; n++) if (code[n].name === l) return true; return false; };
        if ((x.op === 'jmp' || x.op === 'br') && nextIs(x.to, k + 1)) { again = true; continue; }
        if (x.op === 'br' && code[k + 1] && code[k + 1].op === 'jmp' && nextIs(x.to, k + 2)) { out.push({ ...x, cc: INVERT[x.cc], to: code[k + 1].to }); k++; again = true; continue; }
        out.push(x); if (x.op === 'jmp' || x.op === 'ret' || x.op === 'trap') dead = true;
      }
      const read = new Set(); for (const x of out) uses(x).forEach((u) => read.add(u));
      code = out.filter((x) => { const d = def(x); if (d >= 0 && !read.has(d) && ['mov', 'lea', 'lw'].includes(x.op) || (x.op === 'alu' && d >= 0 && !read.has(d) && !x.panic)) { again = true; return false; } return true; });
    }
    return code;
  }

  function intervals(code, nv, params) {
    const at = new Map(); code.forEach((x, i) => { if (x.op === 'label') at.set(x.name, i); });
    const n = code.length, liveIn = Array.from({ length: n + 1 }, () => new Set());
    for (let again = true; again;) {
      again = false;
      for (let i = n - 1; i >= 0; i--) {
        const x = code[i], live = new Set(x.op === 'jmp' || x.op === 'ret' || x.op === 'trap' ? [] : liveIn[i + 1]);
        if (x.to) liveIn[at.get(x.to)].forEach((v) => live.add(v));
        live.delete(def(x)); uses(x).forEach((v) => live.add(v));
        if (live.size !== liveIn[i].size) { liveIn[i] = live; again = true; }
      }
    }
    const lo = new Int32Array(nv).fill(1 << 30), hi = new Int32Array(nv).fill(-1); const see = (v, p) => { if (p < lo[v]) lo[v] = p; if (p > hi[v]) hi[v] = p; };
    code.forEach((x, i) => { liveIn[i].forEach((v) => see(v, 2 * i)); if (def(x) >= 0) { see(def(x), 2 * i + 1); see(def(x), 2 * i + 2); } });
    params.forEach((v) => { if (hi[v] >= 0) see(v, -1); });
    return { lo, hi };
  }

  function allocate(F, code) {
    const spilled = new Set();
    for (let round = 0; round < 40; round++) {
      const nv = F.vregs.length, { lo, hi } = intervals(code, nv, F.params);
      const calls = []; code.forEach((x, i) => { if (x.op === 'call') calls.push(2 * i); });
      const hint = new Map(), like = new Map(); const pair = (a, b) => { if (!like.has(a)) like.set(a, []); like.get(a).push(b); };
      F.params.forEach((v, i) => hint.set(v, i + 1));
      for (const x of code) { if (x.op === 'mov' && !isC(x.a) && x.a !== ZERO) { pair(x.d, x.a); pair(x.a, x.d); } if (x.op === 'call') { if (x.d !== null) hint.set(x.d, 1); x.args.forEach((a, i) => { if (!isC(a) && !hint.has(a)) hint.set(a, i + 1); }); } if (x.op === 'ret' && x.v !== null) hint.set(x.v, 1); }
      const order = [...Array(nv).keys()].filter((v) => hi[v] >= 0).sort((a, b) => lo[a] - lo[b] || hi[a] - hi[b]);
      const reg = new Int32Array(nv).fill(-1); let active = [], spill = -1;
      for (const v of order) {
        active = active.filter((a) => hi[a] > lo[v]); const busy = new Set(active.map((a) => reg[a]));
        const crosses = calls.some((c) => lo[v] < c && hi[v] > c + 1 || (lo[v] <= c && hi[v] > c + 1)), pool = crosses ? CALLEE : [...CALLER, ...CALLEE], free = pool.filter((r) => !busy.has(r));
        if (!free.length) { const c = [v, ...active].filter((a) => !F.vregs[a].tiny && pool.includes(a === v ? pool[0] : reg[a])); c.sort((a, b) => hi[b] - hi[a]); spill = c[0]; break; }
        const wants = [...(like.get(v) || []).map((o) => reg[o]), hint.get(v), ...(like.get(v) || []).map((o) => hint.get(o))].find((r) => r > 0 && free.includes(r));
        reg[v] = wants || free[0]; active.push(v);
      }
      if (spill < 0) return { code, reg };
      if (spill === undefined || spilled.has(spill)) throw new Error('out of registers');
      // No register for it, so it lives on the stack and visits a register to be used.
      spilled.add(spill); const home = { slot: F.slots.push(1) - 1 }, name = F.vregs[spill].name, out = [];
      const tiny = () => { F.vregs.push({ name, tiny: true }); return F.vregs.length - 1; };
      const pi = F.params.indexOf(spill); if (pi >= 0) { const t = tiny(); F.params[pi] = t; out.push({ op: 'sw', s: t, base: home, off: 0, span: F.entry, why: { spill: name } }); }
      for (const x of code) {
        let y = x;
        if (uses(x).includes(spill)) { const t = tiny(), sub = (o) => (o === spill ? t : o); out.push({ op: 'lw', d: t, base: home, off: 0, span: x.span, why: { spill: name }, asks: x.asks }); y = { ...x }; for (const k of ['a', 'b', 's', 'v']) if (k in y) y[k] = sub(y[k]); if (y.base && y.base.r !== undefined) y.base = { r: sub(y.base.r) }; if (y.args) y.args = y.args.map(sub); }
        if (def(x) === spill) { const t = tiny(); y = { ...y, d: t }; out.push(y, { op: 'sw', s: t, base: home, off: 0, span: x.span, why: { spill: name }, asks: x.asks }); } else out.push(y);
      }
      code = out;
    }
    throw new Error('out of registers');
  }

  // Values that must all change registers at once.
  function shuffle(moves, put) {
    let left = moves.filter((m) => !isC(m.from) && m.from !== m.to && m.from !== 0);
    while (left.length) {
      const i = left.findIndex((m) => !left.some((o) => o !== m && o.from === m.to));
      if (i >= 0) { const [m] = left.splice(i, 1); put(enc(OP.ALU, 0, m.to, m.from, 0), m); } else { const m = left[0]; put(enc(OP.ALU, 0, SCRATCH, m.from, 0), m); left.forEach((o) => { if (o.from === m.from) o.from = SCRATCH; }); }
    }
    for (const m of moves) { if (isC(m.from)) put(enc(OP.ALUI, 0, m.to, 0, m.from.c), m); else if (m.from === 0) put(enc(OP.ALUI, 0, m.to, 0, 0), m); }
  }

  function emitFunction(F, out) {
    const d = F.f.decl; F.entry = { file: d.file, a: d.nameSpan[0], b: d.nameSpan[1] };
    const done = allocate(F, tidy(F.code)), code = done.code, R = (v) => (v === ZERO ? 0 : done.reg[v]), nameOf = (v) => (v >= 0 && F.vregs[v] ? F.vregs[v].name : null);
    const start = out.length, labels = new Map(), hasCall = code.some((x) => x.op === 'call'), saved = CALLEE.filter((r) => code.some((x) => done.reg[def(x)] === r) || F.params.some((p) => done.reg[p] === r));
    const slots = []; let frame = 0; for (const s of F.slots) { slots.push(frame); frame += s; }
    const keep = [...(hasCall ? [LR] : []), ...saved]; frame += keep.length; const keepAt = (i) => frame - keep.length + i;
    const put = (word, x, more) => out.push({ word, span: x.span || F.entry, why: x.why || null, asks: !!x.asks, fn: F.name, ...more });
    const entry = { span: F.entry, why: { frame: 'enter' } };
    if (frame) put(enc(OP.ALUI, 0, SP, SP, -frame), entry); keep.forEach((r, i) => put(enc(OP.SW, 0, r, SP, keepAt(i)), entry));
    shuffle(F.params.map((p, i) => ({ to: done.reg[p], from: i + 1, name: nameOf(p) })).filter((m) => m.to > 0), (w, m) => put(w, entry, { name: m.name }));
    const base = (b, off) => (b === null || b === undefined ? [0, off] : b.slot !== undefined ? [SP, slots[b.slot] + off] : [R(b.r), off]);
    const lastRet = code.length - 1; let leaves = false;
    code.forEach((x, k) => {
      switch (x.op) {
        case 'label': labels.set(x.name, out.length); break;
        case 'alu': { const more = { name: nameOf(x.d), panic: x.panic }; if (isC(x.b)) put(enc(OP.ALUI, x.fn, x.d === null ? 0 : R(x.d), R(x.a), x.b.c), x, more); else put(enc(OP.ALU, x.fn, x.d === null ? 0 : R(x.d), R(x.a), R(x.b)), x, more); break; }
        case 'mov': { const t = R(x.d); if (isC(x.a)) put(enc(OP.ALUI, 0, t, 0, x.a.c), x, { name: nameOf(x.d) }); else if (R(x.a) !== t) put(enc(OP.ALU, 0, t, R(x.a), 0), x, { name: nameOf(x.d) }); break; }
        case 'lea': put(enc(OP.ALUI, 0, R(x.d), SP, slots[x.slot] + x.off), x, { name: nameOf(x.d) }); break;
        case 'lw': { const [b, o] = base(x.base, x.off); put(enc(OP.LW, 0, R(x.d), b, o), x, { name: x.name || nameOf(x.d) }); break; }
        case 'sw': { const [b, o] = base(x.base, x.off); put(enc(OP.SW, 0, R(x.s), b, o), x, { name: x.name || null, store: true }); break; }
        case 'br': put(enc(OP.BR, x.cc, R(x.b), R(x.a), 0), x, { to: x.to }); break;
        case 'jmp': put(enc(OP.JAL, 0, 0, 0, 0), x, { to: x.to }); break;
        case 'call': shuffle(x.args.map((a, i) => ({ to: i + 1, from: isC(a) ? a : R(a), name: x.fn.params[i - (x.args.length - x.fn.params.length)] ? x.fn.params[i - (x.args.length - x.fn.params.length)].name : null })), (w, m) => put(w, x, { name: m.name })); put(enc(OP.JAL, 0, LR, 0, 0), x, { call: x.fn }); if (x.d !== null && done.reg[x.d] > 0 && done.reg[x.d] !== 1) put(enc(OP.ALU, 0, done.reg[x.d], 1, 0), x, { name: nameOf(x.d) }); break;
        case 'ret': if (x.v !== null && R(x.v) !== 1) put(enc(OP.ALU, 0, 1, R(x.v), 0), x, { name: 'result' }); if (k !== lastRet) { put(enc(OP.JAL, 0, 0, 0, 0), x, { to: '.leave' }); } leaves = true; break;
        case 'wait': put(enc(OP.WAIT, 0, 0, 0, 0), x); break;
        case 'trap': put(enc(OP.TRAP, 0, 0, 0, x.code), x, { panic: x.panic || { kind: 'panic', text: 'unreachable' } }); break;
      }
    });
    if (leaves) {
      labels.set('.leave', out.length); const c = d.body.close, leave = { span: { file: d.file, a: c[0], b: c[1] }, why: { frame: 'leave' } };
      keep.forEach((r, i) => put(enc(OP.LW, 0, r, SP, keepAt(i)), leave)); if (frame) put(enc(OP.ALUI, 0, SP, SP, frame), leave); put(enc(OP.JR, 0, 0, LR, 0), leave);
    }
    for (let i = start; i < out.length; i++) if (out[i].to) { out[i].target = labels.get(out[i].to); out[i].word = (out[i].word | out[i].target) >>> 0; }
    return { name: F.name, start, end: out.length, frame };
  }

  function compile(source, file) {
    const src = { [file]: source, 'runtime.saw': RUNTIME }, messages = ['main returned'];
    try {
      const message = (t) => { const i = messages.indexOf(t); return i > 0 ? i : messages.push(t) - 1; };
      const program = lower([...parse(source, file), ...parse(RUNTIME, 'runtime.saw')], src, { message });
      const code = [], starts = new Map(), main = program.functions[0].f.decl, boot = { span: { file, a: main.nameSpan[0], b: main.nameSpan[1] }, why: { frame: 'boot' }, fn: 'start' };
      code.push({ word: enc(OP.ALUI, 0, SP, 0, ISA.STACK_TOP), ...boot }, { word: enc(OP.JAL, 0, LR, 0, 0), ...boot, call: program.functions[0].f }, { word: enc(OP.TRAP, 0, 0, 0, 0), ...boot, panic: { kind: 'end' } });
      const functions = [{ name: 'start', start: 0, end: 3, frame: 0 }];
      for (const F of program.functions) { starts.set(F.f, code.length); functions.push(emitFunction(F, code)); }
      for (const x of code) if (x.call) { x.target = starts.get(x.call); x.word = (x.word | x.target) >>> 0; x.callee = x.call.name; delete x.call; }
      const lines = {}; for (const f in src) { lines[f] = [0]; for (let i = 0; i < src[f].length; i++) if (src[f][i] === '\n') lines[f].push(i + 1); }
      const lineAt = (f, pos) => { const L = lines[f]; let a = 0, b = L.length; while (b - a > 1) { const m = (a + b) >> 1; if (L[m] <= pos) a = m; else b = m; } return a + 1; };
      const rom = new Uint32Array(65536);
      code.forEach((x, pc) => { x.pc = pc; rom[pc] = x.word; x.file = x.span.file; x.line = lineAt(x.file, x.span.a); x.text = ISA.disasm(x.word); });
      return { ok: true, file, sources: src, rom, code, functions, image: program.image, layouts: program.layouts, statics: program.statics, lines, lineAt, messages };
    } catch (e) {
      if (!(e instanceof SawError)) { if (e.message === 'out of registers') return { ok: false, error: { message: 'this function keeps too many values alive at once for sixteen registers', line: 1, at: 0, end: 0 } }; throw e; }
      const f = e.file || file, pre = src[f].slice(0, e.at);
      return { ok: false, error: { message: e.message, help: e.help, file: f, line: pre.split('\n').length, column: e.at - pre.lastIndexOf('\n'), at: e.at, end: e.end } };
    }
  }

  // What the CPU stopped for, in the words sawc's own panics use.
  function stopped(program, cpu) {
    const x = program.code[cpu.pc]; if (!x) return { text: `the CPU ran off the end of the program at @${ISA.hex4(cpu.pc)}`, line: 0 };
    const p = x.panic, i = ISA.dec(x.word); if (p && p.kind === 'end') return { text: 'main returned', line: x.line, end: true };
    const why = !p ? 'stopped' : p.kind === 'overflow' ? 'integer overflow' : p.kind === 'bounds' ? `array: index out of range: ${ISA.s16(cpu.regs[i.ra])} (len ${p.len})` : p.kind === 'shift' ? 'shift out of range' : p.kind === 'none' ? 'force unwrap of None' : p.text;
    return { text: `panic at ${x.file}:${x.line}: ${why}`, line: x.line, file: x.file };
  }

  const api = { compile, stopped };
  if (typeof module !== 'undefined') module.exports = api; else root.Compile = api;
})(typeof self !== 'undefined' ? self : this);
