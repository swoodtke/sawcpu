// The page: one moment in the machine's life, shown at every layer at once.
(function () {
  const $ = (id) => document.getElementById(id), { OP, REG, dec, s16, hex4, disasm, LR } = ISA, num = (n) => n.toLocaleString('en-US');
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
  const net = Netlist.build(), viewer = new Netlist.GateMachine(net, new Uint32Array(65536), new Uint16Array(ISA.MEM_WORDS));
  let prog, hist, gates, source = SnakeSource, cur = 0, shown = 0, playing = true, agreed = 0, broken = '', stop = null, key = 0, pixel = null, asked = null, picked = null, tour = 0, file = 'snake.saw', heat, last = 0, owed = 0, dirty = true;
  // `story` is what the left panel is telling while time stands still, if not a pixel's.
  let story = null, stops = new Set(), dash = false; const breaks = new Map();
  const FRAME = 1000 / 60, CAP = 40000;

  // ---- building and running ----
  function build(text) {
    const p = Compile.compile(text, 'snake.saw'); if (!p.ok) return p.error;
    prog = p; const to = follows(source, text); source = text; hist = new Emulator.History(p.rom, p.image); const mem = new Uint16Array(ISA.MEM_WORDS); for (const [a, v] of p.image) mem[a] = v;
    gates = new Netlist.GateMachine(net, p.rom, mem); viewer.rom = p.rom; cur = shown = 0; agreed = 0; broken = ''; stop = null; key = 0; pixel = null; picked = null; story = null; dash = false; chip.cone = null; heat = new Float32Array(p.code.length); playing = true; file = 'snake.saw'; owed = 0; { const was = [...breaks.keys()].map((k) => k.split(':')); breaks.clear(); for (const [f, k] of was) { const n = f === 'snake.saw' ? to(+k) : +k, at = n ? entries(f, n) : []; if (at.length) breaks.set(`${f}:${n}`, at); } } stops = new Set([...breaks.values()].flat());
    drawFiles(); drawSource(); $('why').innerHTML = intro(); dirty = true; return null;
  }
  const isDrop = (x) => x && x.why && x.why.drop && x.callee;
  const intro = () => `<h2>Pick a pixel</h2><p>Click one on the screen above. Time stops, and you can follow it down: the line of Saw that drew it, the instructions that line became, and the gates that carried its value.</p>${prog && prog.code.some((x) => isDrop(x) && x.fn === 'Snake.eat') ? '<p>When the snake eats, the apple is moved into <span class="nb">eat</span> and ends there. Its square goes dark for a few cycles, and no line of source asks for that.</p><button id="last-apple">Show me the last apple’s end</button>' : ''}${prog && prog.code.some(chooses) ? '<p>A <span class="nb">match</span> has to find out which case it was given. You can watch it do that.</p><button id="last-match">Show me a match take a value apart</button>' : ''}<p class="hint">To stop somewhere in the program, click a line’s number.</p>`;
  // The last time a value ended by itself and changed the screen on its way out.
  function lastDrop() { for (let n = head(), tries = 0; n > 0 && tries < 20; tries++) { const k = hist.find(n, -1, (pc) => isDrop(prog.code[pc]) && prog.code[pc].fn === 'Snake.eat'); if (k < 0) break; const s = hist.find(k, 1, (pc) => dec(prog.rom[pc]).op === OP.SW && prog.code[pc].store, 400); if (s >= 0) { const c = hist.at(s), i = dec(prog.rom[c.pc]), a = (c.regs[i.ra] + i.imm) & 2047; if (a < 256) return askPixel(a, s + 1); } n = k; } $('why').innerHTML = '<h2>No apple has been eaten yet</h2><p>Let the game run a little longer and ask again.</p>'; }

  // ---- a `match`, from the making of its value to the use of its parts ----
  const layoutOf = (x) => (x && x.why && x.why.type && prog.layouts[x.why.type]) || null;
  // A test that a value is the case it hopes for, where that case carries something.
  const chooses = (x) => { const L = x && x.why && x.why.tag === 'test' && dec(x.word).op === OP.BR ? layoutOf(x) : null; return !!L && !L.optional && L.cases.some((c) => c.name === x.why.is && c.words.length); };
  function lastMatch() {
    let t = -1; for (let n = head(), k = 0; n > 0 && k < 400; k++) { n = hist.find(n, -1, (pc) => chooses(prog.code[pc])); if (n < 0) break; if (n + 1 < head() && hist.at(n + 1).pc === hist.at(n).pc + 1) { t = n; break; } }
    if (t < 0) { story = { k: 'none', title: 'No value has carried anything yet', text: 'Let the game run a little longer and ask again.' }; setPlaying(false); return; }
    const x = prog.code[hist.at(t).pc], type = x.why.type, is = x.why.is, same = (what) => (pc) => { const y = prog.code[pc]; return y && y.why && y.why.type === type && what(y); };
    const read = hist.find(t, -1, same((y) => y.why.tag === 'read'), 4000), made = read < 0 ? -1 : hist.find(read, -1, same((y) => y.why.tag === 'set' && y.store), 40000), use = hist.find(t, 1, same((y) => y.why.part), 400);
    story = { k: 'match', type, is, made, read, test: t, use }; look(t);
  }
  // Goes to a cycle and flies down to the gates that settled it.
  function look(n) {
    pixel = null; $('trace').checked = true; playing = false; cur = shown = n; picked = null; follow = true; dirty = true; chip.goto(chip.L.root, 500);
    clearTimeout(tour); tour = setTimeout(() => { const g = chip.cone ? chip.cone.from[0] - net.G0 : -1; if (g >= 0) chip.goto(net.gateModule[g], 1500); }, 1500);
  }

  // ---- breakpoints ----
  // Where a line begins: the first instruction of each unbroken run of its code.
  // Coming back from a call lands inside a run, so a line stops once each time.
  // An arm of a `match` begins once it is chosen, and not while it is being
  // tested. A run that only jumps away is the end of something, and no beginning.
  function entries(f, n) {
    const at = [], on = (x) => x && x.file === f && x.line === n && !x.asks; let open = -1;
    prog.code.forEach((x, pc) => { if (!on(x) || (open >= 0 && prog.code[open].fn !== x.fn)) open = -1; if (on(x)) { if (open < 0) open = pc; if (!/^jmp /.test(x.text) && at[at.length - 1] !== open) at.push(open); } });
    return at;
  }
  // Where a line went when the program was edited, or 0 if it is gone.
  function follows(before, after) {
    const a = before.split('\n'), b = after.split('\n'), least = Math.min(a.length, b.length); let top = 0, end = 0;
    while (top < least && a[top] === b[top]) top++; while (end < least - top && a[a.length - 1 - end] === b[b.length - 1 - end]) end++;
    return (n) => { if (n <= top) return n; if (n > a.length - end) return n + b.length - a.length; let best = 0; b.forEach((l, i) => { if (l.trim() === a[n - 1].trim() && (!best || Math.abs(i + 1 - n) < Math.abs(best - n))) best = i + 1; }); return best; };
  }
  function toggle(n) {
    let at = []; for (const end = Math.min(lines.length, n + 12); n <= end && !(at = entries(file, n)).length; n++);   // a line with no code: the next one that has some
    if (!at.length) return; const k = `${file}:${n}`; if (breaks.has(k)) breaks.delete(k); else breaks.set(k, at);
    stops = new Set([...breaks.values()].flat()); if (!breaks.size) dash = false; if (story && story.k === 'stop' && !breaks.has(story.key)) story = null; drawBreaks(); dirty = true; keep();
  }
  const drawBreaks = () => { $('source').querySelectorAll('.ln').forEach((el, i) => { el.classList.toggle('bp', breaks.has(`${file}:${i + 1}`)); }); };
  function stopHere() { const x = prog.code[hist.at(cur).pc]; playing = dash = false; shown = cur; pixel = null; picked = null; follow = true; dirty = true; story = { k: 'stop', cycle: cur, key: `${x.file}:${x.line}` }; }
  function lastStop() { const n = hist.find(cur, -1, (pc) => stops.has(pc)); if (n < 0) { story = { ...story, first: true }; dirty = true; return; } cur = n; stopHere(); }

  // One more cycle at the edge of the present, on the gates and the emulator both.
  function live() {
    const c = hist.cpu; if (c.trap) return false;
    if (c.waiting()) { if ($('auto').checked) key = Player.choose(c.mem) || key; if (key) { hist.press(key); gates.mem[ISA.KEYS] = key; } }
    const pc = c.pc; if (gates.read(net.bus.pc) !== pc) broken = `they differ at cycle ${num(hist.cycle)}`;
    gates.tick = 1; gates.settle(); gates.clock(); hist.step(1); if (pc < heat.length) heat[pc] = 1;
    if (gates.trap !== c.trap) broken = `they differ at cycle ${num(hist.cycle)}`;
    if (c.trap) { stop = Compile.stopped(prog, c); return false; }
    const f = c.fx; if ((f.reg > 0 && gates.read(net.bus.regs[f.reg]) !== c.regs[f.reg]) || (f.mem >= 0 && gates.mem[f.mem] !== c.mem[f.mem])) broken = `they differ at cycle ${num(hist.cycle - 1)}`;
    agreed++; return true;
  }
  const head = () => hist.cycle;
  function forward(n) { for (let i = 0; i < n; i++) { if (cur < head()) cur++; else if (!live()) { playing = false; break; } else cur = head(); if (stops.size && stops.has(cur < head() ? hist.at(cur).pc : hist.cpu.pc)) return stopHere(); } shown = cur; }
  function wholeFrame() {
    const from = cur;
    if (cur < head()) {
      const k = hist.frameOf(cur); let to = k < hist.frames.length ? hist.frames[k] : head(); if (to === from) to = head();
      const n = stops.size ? hist.find(cur, 1, (pc) => stops.has(pc), to - cur) : -1; if (n >= 0 && n <= to) { cur = n; return stopHere(); } cur = to; if (cur === head() && stops.has(hist.cpu.pc)) return stopHere();
    } else { live(); for (let i = 0; i < CAP && !stops.has(hist.cpu.pc) && !hist.cpu.waiting() && !hist.cpu.trap; i++) live(); cur = head(); if (hist.cpu.trap) playing = false; else if (stops.has(hist.cpu.pc)) return stopHere(); }
    // At full speed the chip shows one cycle out of each frame, like a strobe.
    shown = playing && cur - from > 1 ? from + 1 + Math.floor(Math.random() * (cur - from - 1)) : cur;
  }
  function go(n, opt = {}) { setPlaying(false); cur = shown = Math.max(0, Math.min(n, head())); if (!opt.keep) picked = null; follow = true; dirty = true; }
  const full = () => dash || $('speed').value === 'full';
  function setPlaying(on) { if (playing && !on) cur = shown; if (on) story = null; else dash = false; playing = on && !(hist.cpu.trap && cur >= head()); if (on) { follow = true; owed = 0; if (full()) { chip.cone = null; picked = null; } } dirty = true; }
  let follow = true;

  // ---- chip ----
  const chip = new Chip.ChipView($('gates'), net, {
    moved() { crumbs(); }, hover: tip,
    click(h) { cancelTour(); if (playing) setPlaying(false); if (h.module !== undefined) { if (h.module !== chip.L.root) { const m = chip.L.mods[h.module]; picked = m.outside ? null : null; chip.goto(m.outside ? chip.L.root : h.module); } else picked = null; } else picked = h; dirty = true; },
  });
  const cancelTour = () => { clearTimeout(tour); tour = 0; }; for (const e of ['pointerdown', 'wheel']) $('gates').addEventListener(e, cancelTour, { passive: true });
  const M = net.mods, names = (id) => chip.L.pathOf(id).map((k) => chip.L.mods[k].label);
  function settle(before, at, tick) {
    if (before) { viewer.mem = before.mem; viewer.load(before.pc, before.regs); viewer.tick = 1; viewer.settle(); chip.p.set(viewer.v); }
    viewer.mem = at.mem; viewer.load(at.pc, at.regs); viewer.tick = tick; viewer.settle(); chip.v.set(viewer.v); if (!before) chip.p.set(viewer.v);
    const R = chip.readouts, b = net.bus, h = (x) => hex4(viewer.read(x)), w = prog.rom[at.pc] >>> 0, i = dec(w); R.clear();
    R.set(M.mPC, h(b.pc)); R.set(M.mDecode, disasm(w).split(' ')[0]); for (let r = 1; r < 16; r++) R.set(M.mReg[r], h(b.regs[r])); R.set(M.mPA, `a = ${h(b.valA)}`); R.set(M.mPB, `b = ${h(b.valB)}`); R.set(M.mBack, h(b.back)); R.set(M.mNext, h(b.next));
    const alu = net.modules[M.mALU].children; R.set(alu[0], h(b.opB)); R.set(alu[1], h(b.sum)); R.set(alu[5], h(b.result)); R.set(chip.L.ROM, `@${h(b.pc)}\n${w.toString(16).padStart(8, '0')}`);
    R.set(chip.L.RAM, i.op === OP.SW ? `write\n@${h(b.memAddr)}\n${h(b.storeData)}` : i.op === OP.LW ? `read\n@${h(b.memAddr)}\n${h(b.memIn)}` : 'idle');
  }
  // The net that best stands for what an instruction did, and where it goes.
  function resultOf(at) {
    const i = dec(prog.rom[at.pc]), v = viewer.v, bit = (bus) => { const k = bus.findIndex((n) => v[n]); return bus[k < 0 ? 0 : k]; };
    if (v[net.sig.trap]) return { net: net.sig.trap }; if (i.op === OP.SW) return { net: bit(net.bus.storeData), to: chip.L.RAM }; if (i.op === OP.BR) return { net: net.sig.taken }; if (i.op === OP.JR || (i.op === OP.JAL && !i.rd)) return { net: bit(net.bus.next) }; if (i.op === OP.WAIT) return { net: net.sig.hold };
    return i.rd ? { net: bit(net.bus.back), to: M.mReg[i.rd] } : { net: net.sig.trap };
  }
  function drawTrace(at) {
    let t = null; if (picked) t = { net: picked.gate !== undefined ? net.G0 + picked.gate : net.dffs[picked.dff].q }; else if ($('trace').checked && !playing) t = resultOf(at);
    if (picked && picked.dff !== undefined) { chip.cone = null; } else if (t) { chip.cone = chip.trace([t.net]); chip.cone.to = t.to; } else chip.cone = null; chip.pick = picked; about(t);
  }
  function about(t) {
    const el = $('about'); if (!picked) { el.hidden = true; return; } const v = chip.v, p = chip.p; let s;
    if (picked.gate !== undefined) { const n = net.G0 + picked.gate, a = v[net.A[picked.gate]], b = v[net.B[picked.gate]], same = net.A[picked.gate] === net.B[picked.gate], ends = [...chip.cone.ends].map(endName), some = [...new Set(ends)];
      s = `<strong>NAND ${num(picked.gate + 1)}</strong> is ${v[n]}${v[n] !== p[n] ? `, and was ${p[n]} a cycle ago` : ''}. ${same ? `Both inputs are the same wire, at ${a}, so it inverts it.` : `Its inputs are ${a} and ${b}. ${v[n] ? 'A NAND gives 1 when either input is 0.' : 'A NAND gives 0 only when both are 1.'}`} Followed back, this value was decided by ${num(chip.cone.gates.size)} gate${chip.cone.gates.size === 1 ? '' : 's'}${some.length ? `, starting from ${esc(some.slice(0, 4).join(', '))}${some.length > 4 ? ` and ${some.length - 4} more` : ''}` : ''}.`;
    } else { const f = net.dffs[picked.dff]; s = `<strong>Flip-flop ${esc(f.name)}</strong> holds ${v[f.q]}, and takes ${v[f.d]} at the end of this cycle. It is one bit of memory. These are the only parts of the chip that are not NAND gates here; a real one is about six of them.`; }
    el.innerHTML = s; el.hidden = false;
  }
  const endName = (n) => { const i = net.inputs.instr.indexOf(n); if (i >= 0) return i < 16 ? 'the instruction’s imm' : i < 20 ? 'the instruction’s ra' : i < 24 ? 'the instruction’s rd' : i < 28 ? 'the instruction’s fn' : 'the instruction’s op'; if (net.inputs.memIn.includes(n)) return 'memory'; if (n === net.inputs.tick[0]) return 'the frame signal'; const d = chip.L.dffOf.get(n); return d === undefined ? '' : net.dffs[d].name.split('.')[0].replace(/^pc\d+$/, 'pc'); };
  function crumbs() {
    const id = chip.here(), path = chip.L.pathOf(id), k = path.join(); if (crumbs.k === k) return; crumbs.k = k;
    $('crumbs').innerHTML = path.map((p) => `<button data-id="${p}">${esc(chip.L.mods[p].label)}</button>`).join('');
  }
  $('crumbs').addEventListener('click', (e) => { const b = e.target.closest('button'); if (b) { cancelTour(); chip.goto(+b.dataset.id); } });
  function tip(h, at) {
    const el = $('tip'); if (!h || (h.module === chip.L.root)) { el.hidden = true; return; } let s;
    if (h.gate !== undefined) { const v = chip.v; s = `NAND: ${v[net.A[h.gate]]}, ${v[net.B[h.gate]]} gives ${v[net.G0 + h.gate]}`; } else if (h.dff !== undefined) s = `Flip-flop ${net.dffs[h.dff].name}: ${chip.v[net.dffs[h.dff].q]}`;
    else { const m = chip.L.mods[h.module]; s = m.outside ? `${m.label}: outside the chip, and not made of gates here` : `${names(h.module).slice(1).join(' / ')}: ${[m.all.length && `${num(m.all.length)} gates`, m.allD.length && `${num(m.allD.length)} flip-flops`].filter(Boolean).join(', ')}; ${num(chip.activity(m))} changed`; }
    el.textContent = s; el.hidden = false; const r = $('chip-wrap').getBoundingClientRect(); el.style.left = Math.min(at[0] + 14, r.width - el.offsetWidth - 8) + 'px'; el.style.top = Math.min(at[1] + 16, r.height - el.offsetHeight - 8) + 'px';
  }

  // ---- the instruction in words ----
  const val = (x) => { const s = s16(x); return Math.abs(s) > 9 && x > 0xff && s > 0 ? `${s}` : `${s}`; };
  const wordAt = (a) => { if (a < 256) return `the pixel at column ${a & 15}, row ${a >> 4}`; if (a === ISA.KEYS) return 'the keys'; const s = prog.statics.find((q) => q.addr >= ISA.DATA && a >= q.addr && a < q.addr + q.size); return s ? s.name + (s.size > 1 ? `[${a - s.addr}]` : '') : `memory word @${hex4(a)}`; };
  function say(at) {
    const x = prog.code[at.pc]; if (!x) return 'There is no program here.'; const i = dec(x.word), R = at.regs, r = (n) => REG[n], b = i.op === OP.ALU ? R[i.rb] : i.imm, bn = i.op === OP.ALU ? `${r(i.rb)} (${val(b)})` : `${val(b)}`, addr = (R[i.ra] + i.imm) & 2047;
    switch (i.op) {
      case OP.ALU: case OP.ALUI: {
        const f = ISA.FN[i.fn], a = `${r(i.ra)} (${val(R[i.ra])})`; if (f === 'add' && i.op === OP.ALUI && !i.ra) return `Put ${val(i.imm)} in ${r(i.rd)}.`; if (f === 'add' && !(i.op === OP.ALU ? i.rb : i.imm)) return `Copy ${a} to ${r(i.rd)}.`;
        const to = ` and put the result in ${r(i.rd)}`, checked = f.endsWith('!') ? ', or stop if it overflows' : '';
        switch (f) { case 'add': case 'add!': return `Add ${bn} to ${a}${to}${checked}.`; case 'sub': case 'sub!': return `Subtract ${bn} from ${a}${to}${checked}.`; case 'and': case 'or': case 'xor': return `Combine ${a} and ${bn} with ${f}${to}.`; case 'shl': case 'shr': case 'sar': return `Shift ${a} ${f === 'shl' ? 'left' : 'right'} by ${bn}${to}.`; case 'chk': return `Stop the program unless ${i.ra ? a : '0'} is below ${bn}.`; case 'slt': case 'sltu': return `Put 1 in ${r(i.rd)} if ${a} is less than ${bn}, or else 0.`; default: return `Put 1 in ${r(i.rd)} if ${a} ${f === 'seq' ? 'equals' : 'differs from'} ${bn}, or else 0.`; }
      }
      case OP.LW: return `Load ${wordAt(addr)}, which holds ${val(at.mem[addr])}, into ${r(i.rd)}.`; case OP.SW: return `Store ${r(i.rd)} (${val(R[i.rd])}) in ${wordAt(addr)}.`;
      case OP.BR: return `Go to @${hex4(i.imm)} if ${r(i.ra)} (${val(R[i.ra])}) ${['equals', 'differs from', 'is less than', 'is at least', 'is below', 'is at least'][i.fn]} ${i.rd ? `${r(i.rd)} (${val(R[i.rd])})` : '0'}: ${viewer.v[net.sig.taken] ? 'it does, so it goes' : 'it does not, so it carries on'}.`.replace(/(is [^:]*): it does, so/, '$1: it is, so').replace(/(is [^:]*): it does not, so/, '$1: it is not, so');
      case OP.JAL: return i.rd ? `Call ${x.callee || '@' + hex4(i.imm)}, and leave the way back in lr.` : `Go to @${hex4(i.imm)}.`; case OP.JR: { const c = prog.code[R[i.ra]]; return `Return to ${c ? c.fn : '@' + hex4(R[i.ra])}.`; } case OP.WAIT: return 'Wait for the screen’s next frame.'; case OP.TRAP: return 'Stop the machine.';
    }
    return '';
  }
  function drawWord(at) {
    const w = prog.rom[at.pc] >>> 0, h = w.toString(16).padStart(8, '0'), parts = [[h[0], 'op'], [h[1], 'fn'], [h[2], 'rd'], [h[3], 'ra'], [h.slice(4), dec(w).op === OP.ALU ? 'rb' : 'imm']];
    $('word').innerHTML = `<div id="fields">${parts.map(([b, s]) => `<div><b>${b}</b><small>${s}</small></div>`).join('')}</div><div id="say"><code>${esc(disasm(w))}</code>${esc(say(at))}</div>`;
  }

  // ---- source ----
  const TOKEN = /(\/\/.*)|("(?:[^"\\]|\\.)*")|\b(let|var|func|struct|enum|extension|static|if|else|while|for|in|match|case|guard|return|break|continue|move|as|not|true|false|unsafe|safe|extern|self|init|None)\b|\b([A-Z][A-Za-z0-9]*[a-z][A-Za-z0-9]*)\b|\b(0x[0-9a-fA-F_]+|\d[\d_]*)\b/g;
  function paintLine(text, a, b) {
    const cls = new Array(text.length).fill(''); let m; TOKEN.lastIndex = 0; while ((m = TOKEN.exec(text))) cls.fill(m[1] ? 'cm' : m[3] ? 'kw' : m[4] ? 'ty' : m[5] ? 'nu' : '', m.index, m.index + m[0].length);
    let out = '', i = 0; while (i < text.length) { let j = i + 1; const on = i >= a && i < b; while (j < text.length && cls[j] === cls[i] && (j >= a && j < b) === on) j++; const t = esc(text.slice(i, j)), c = cls[i] ? `<span class="${cls[i]}">${t}</span>` : t; out += on ? `<mark>${c}</mark>` : c; i = j; } return out;
  }
  let lines = [], litLine = null, asmEl = null;
  function drawFiles() { const used = prog.code.some((x) => x.file === 'runtime.saw'); $('files').innerHTML = ['snake.saw', ...(used ? ['runtime.saw'] : [])].map((f) => `<button role="tab" aria-selected="${f === file}" data-file="${f}">${f}</button>`).join(''); }
  $('files').addEventListener('click', (e) => { const b = e.target.closest('button'); if (b && b.dataset.file !== file) { file = b.dataset.file; follow = false; drawFiles(); drawSource(); dirty = true; } });
  function drawSource() { lines = prog.sources[file].replace(/\n$/, '').split('\n'); const has = new Set(prog.code.filter((x) => x.file === file).map((x) => x.line)); $('source').innerHTML = `<div>${lines.map((l, i) => `<div class="ln${breaks.has(`${file}:${i + 1}`) ? ' bp' : ''}" data-line="${i + 1}"><span${has.has(i + 1) ? ' class="can" title="Stop here"' : ''}>${i + 1}</span><span>${paintLine(l, -1, -1)}</span></div>`).join('')}</div>`; litLine = asmEl = null; markLine.k = ''; }
  const row = (n) => $('source').querySelector(`.ln[data-line="${n}"]`);
  const NOTE = { none: 'This is the <span class="nb">!</span>. It stops the program if there is nothing there.', bounds: 'A bounds check. Saw adds one wherever an index is not a constant.', overflow: 'An overflow check. Saw’s arithmetic stops rather than wraps.', shift: 'A shift check. Saw stops if a shift is wider than the word.' };
  const nb = (t) => `<span class="nb">${esc(t)}</span>`;
  function tagNote(x) {
    const y = x.why, L = layoutOf(x), c = L && L.cases.find((q) => q.name === y.is), opt = L && L.optional;
    if (y.tag === 'read') return opt ? `${nb(y.type)} starts with a tag: 1 if there is a value, 0 for ${nb('None')}. This reads it.` : `Every ${nb(y.type)} starts with a tag, which says which case it is. This reads it.`;
    if (y.tag === 'test') return `Is it ${nb(y.is)}? That is tag ${c.tag}.`; if (y.tag === 'set') return opt ? (c.tag ? 'A tag of 1 says there is a value here.' : `A tag of 0 makes it ${nb('None')}.`) : `Tag ${c.tag} makes it ${nb(y.is)}.`;
    if (y.lies) return `The tag has been checked, so ${nb(y.part)} is known to be there. It is handed on where it lies, and nothing is copied.`;
    return `The tag has been checked, so this word is known to hold ${nb(y.part)}.`;
  }
  function noteFor(x) {
    if (!x.why) return ''; if (x.why.tag || x.why.part) return tagNote(x); if (x.why.asks) return `The compiler put this here. <b>${esc(x.why.drop)}</b> ends here, and only its tag can say if there is anything in it to end.`; if (x.why.flag) return `${nb(x.why.flag)} moves on some paths and not on others, so the compiler keeps a note of which it was.`;
    if (x.why.drop) return `The compiler put this here. ${x.why.type === x.why.drop ? '' : `<b>${esc(x.why.drop)}</b> ends here, so its deinit runs.`} No line of source asks for it.`; if (x.why.check) return NOTE[x.why.check]; if (x.why.frame === 'enter') return `Entering ${esc(x.fn)}: make room on the stack and save what the caller needs kept.`; if (x.why.frame === 'leave') return `Leaving ${esc(x.fn)}: put everything back.`; if (x.why.frame === 'boot') return 'Before main: set up the stack.'; if (x.why.spill !== undefined) return 'There were not enough registers, so this value waits on the stack.'; return '';
  }
  // A value drawn as it lies in memory: its tag, then the words of its case.
  function lies(at) {
    let x = prog.code[at.pc], i = dec(x.word); const L = layoutOf(x), y = x.why; if (!L || !(y.tag || y.part || y.asks)) return ''; let base = -1;
    if (i.op === OP.LW || (i.op === OP.SW && y.tag === 'set')) base = at.regs[i.ra] + i.imm - (y.part ? y.off : 0); else if (y.lies) base = at.regs[i.ra] + (i.op === OP.ALUI ? i.imm : at.regs[i.rb]) - y.off;
    else if (i.op === OP.BR) { const w = at.regW[i.ra], q = w >= 0 && prog.code[hist.at(w).pc], d = q && dec(q.word); if (d && d.op === OP.LW && q.why && q.why.type === y.type) base = hist.at(w).regs[d.ra] + d.imm; }
    if (base < 0) return ''; base &= 2047; const mem = i.op === OP.SW ? hist.at(at.cycle + 1).mem : at.mem; return strip(y.type, base, mem, y.part ? y.off : 0);
  }
  function strip(type, base, mem, lit) {
    const L = prog.layouts[type], tag = mem[base], c = L.cases.find((q) => q.tag === tag); if (!c) return '';
    const cell = (v, label, cls) => `<span class="${cls}"><b>${esc(v)}</b><small>${esc(label)}</small></span>`; let out = cell(tag, c.name, `tag${lit === 0 ? ' lit' : ''}`);
    for (let k = 1; k < Math.min(L.size, 7); k++) { const w = c.words.find((q) => q.off === k), v = mem[(base + k) & 2047]; out += w ? cell(w.cases && w.cases[v] !== undefined ? `${v} ${w.cases[v]}` : val(v), w.name, lit === k ? 'lit' : '') : cell('·', 'not in use', 'off'); }
    return `<div class="lies"><p>${nb(type)} at @${hex4(base)}</p><div>${out}</div></div>`;
  }
  function clearLine() { if (litLine) { const n = +litLine.dataset.line; litLine.classList.remove('now'); litLine.lastChild.innerHTML = paintLine(lines[n - 1], -1, -1); litLine = null; } if (asmEl) { asmEl.remove(); asmEl = null; } markLine.k = ''; }
  function markLine(at) {
    const x = prog.code[at.pc]; if (!x) return clearLine(); if (follow && x.file !== file) { file = x.file; drawFiles(); drawSource(); } if (x.file !== file) return clearLine();
    const k = `${cur}/${at.pc}/${file}`; if (markLine.k === k) return; clearLine(); markLine.k = k;
    const base = prog.lines[file][x.line - 1]; litLine = row(x.line); litLine.classList.add('now'); litLine.lastChild.innerHTML = paintLine(lines[x.line - 1], x.span.a - base, x.span.b - base);
    let a = at.pc, b = at.pc; const mate = (p) => { const y = prog.code[p]; return y && y.fn === x.fn && y.file === x.file && y.line === x.line; }; while (mate(a - 1)) a--; while (mate(b + 1)) b++; a = Math.max(a, at.pc - 12); b = Math.min(b, at.pc + 12);
    let html = ''; for (let p = a; p <= b; p++) { const y = prog.code[p], now = p === at.pc, what = y.callee ? y.callee : y.name ? (y.store ? `to ${y.name}` : y.name) : ''; html += `<button class="in${now ? ' now' : ''}" data-pc="${p}"><span>${hex4(p)}</span><span>${esc(y.text)}</span><span>${esc(what)}</span></button>`; if (now) html += operands(at) + (noteFor(y) ? `<p class="note">${noteFor(y)}</p>` : '') + lies(at); }
    asmEl = document.createElement('div'); asmEl.className = 'asm'; asmEl.innerHTML = html; litLine.after(asmEl);
    if (follow) { const s = $('source'), top = litLine.offsetTop - s.offsetTop, end = asmEl.offsetTop + asmEl.offsetHeight - s.offsetTop; if (top < s.scrollTop + 30 || end > s.scrollTop + s.clientHeight - 20) s.scrollTop = Math.max(0, top - Math.max(40, (s.clientHeight - (end - top)) / 3)); }
  }
  function operands(at) {
    const i = dec(prog.rom[at.pc]), rows = [], seen = new Set();
    for (const [, r] of ISA.reads(prog.rom[at.pc])) { if (!r || seen.has(r)) continue; seen.add(r); const w = at.regW[r]; rows.push(`<span><code>${REG[r]} = ${val(at.regs[r])}</code> ${w >= 0 ? `set at <button data-cycle="${w}">cycle ${num(w)}</button>` : 'never set'}</span>`); }
    if (i.op === OP.LW) { const a = (at.regs[i.ra] + i.imm) & 2047, w = at.memW[a]; rows.push(`<span><code>@${hex4(a)} = ${val(at.mem[a])}</code> ${w >= 0 ? `stored at <button data-cycle="${w}">cycle ${num(w)}</button>` : a === ISA.KEYS ? 'set by the keyboard' : 'never stored'}</span>`); }
    return rows.length ? `<div class="vals">${rows.join('')}</div>` : '';
  }
  $('source').addEventListener('click', (e) => { const c = e.target.closest('[data-cycle]'), p = e.target.closest('[data-pc]'); if (c) return go(+c.dataset.cycle); const g = e.target.closest('.ln > span:first-child'); if (g) return toggle(+g.parentElement.dataset.line); if (p) { const pc = +p.dataset.pc, n = hist.cpu ? nearest(pc) : -1; if (n >= 0) go(n); } });
  function nearest(pc) { if (pc === hist.at(cur).pc) return cur; const f = hist.find(cur, 1, (p) => p === pc, 60000), b = hist.find(cur, -1, (p) => p === pc, 60000); return f < 0 ? b : b < 0 ? f : f - cur <= cur - b ? f : b; }
  function warm() { const h = new Float32Array(lines.length + 2); prog.code.forEach((x, pc) => { if (x.file === file) h[x.line] = Math.max(h[x.line], heat[pc]); heat[pc] *= 0.8; }); $('source').querySelectorAll('.ln').forEach((el, i) => { const v = h[i + 1]; el.style.background = v > 0.05 ? `color-mix(in srgb, var(--flip-wash) ${Math.round(v * 100)}%, transparent)` : ''; }); warm.on = true; }
  const cool = () => { if (warm.on) { $('source').querySelectorAll('.ln').forEach((el) => { el.style.background = ''; }); warm.on = false; } };

  // ---- screen ----
  const sc = $('screen'), sg = sc.getContext('2d'); let pal = [];
  function theme() { const s = getComputedStyle(document.documentElement); pal = ['night', 'tail', 'head', 'apple'].map((k) => s.getPropertyValue('--' + k).trim()); pal.why = s.getPropertyValue('--why').trim(); chip.theme(); dirty = true; }
  const colour = (v) => pal[v] || `hsl(${(v * 47) % 360} 70% 60%)`;
  function drawScreen(mem) {
    const w = Math.round(sc.clientWidth * Math.min(2, devicePixelRatio || 1)); if (!w) return; if (sc.width !== w) { sc.width = w; sc.height = w; } const c = w / 16; sg.fillStyle = pal[0]; sg.fillRect(0, 0, w, w);
    for (let i = 0; i < 256; i++) { const x = (i & 15) * c, y = (i >> 4) * c; if (mem[i]) { sg.fillStyle = colour(mem[i]); sg.fillRect(x + c * 0.05, y + c * 0.05, c * 0.9, c * 0.9); } else { sg.fillStyle = 'rgba(160,200,210,0.10)'; sg.fillRect(x + c * 0.44, y + c * 0.44, c * 0.12, c * 0.12); } }
    if (pixel !== null) { sg.strokeStyle = '#7ea6ff'; sg.lineWidth = Math.max(2, c * 0.14); sg.strokeRect((pixel & 15) * c, (pixel >> 4) * c, c, c); }
  }

  // ---- why this pixel ----
  const shade = (v) => ['dark', 'green', 'pale', 'red'][v] || `colour ${v}`, lineText = (f, n) => prog.sources[f].split('\n')[n - 1].trim().replace(/\s*\/\/.*$/, '');
  const item = (cycle, name, y, extra) => `<li class="${cycle === cur ? 'here' : ''}"><button data-cycle="${cycle}"><small>${num(cycle)}</small><b>${esc(name)}</b>, line ${y.line}<code>${esc(lineText(y.file, y.line))}</code>${extra || ''}</button></li>`;
  const above = (at) => { const out = []; for (let k = at.calls.length - 1; k > 0; k--) { const c = at.calls[k], y = prog.code[c.pc]; out.push(item(c.cycle, y.fn, y, y.why && y.why.drop ? `<span class="made">The compiler put this call here: <span class="nb">${esc(y.why.drop)}</span> ends at this point, so its deinit runs. No line asks for it.</span>` : '')); } return out; };
  function tell() {
    const q = story; if (q.k === 'none') return `<h2>${q.title}</h2><p>${q.text}</p>`;
    if (q.k === 'stop') {
      const at = hist.at(q.cycle, true), x = prog.code[at.pc], up = above(at);
      return `<h2>Stopped at line ${x.line}</h2><p>This line is about to run. Step back to see how it got here${up.length ? ', or go up through the calls' : ''}:</p><ol>${item(q.cycle, x.fn, x)}${up.join('')}</ol><div class="row"><button id="stop-back"${q.first ? ' disabled' : ''}>Previous time</button><button id="stop-next">Next time</button><button id="stop-clear">Clear</button></div>${q.first ? '<p class="hint">There was no time before this.</p>' : ''}`;
    }
    const L = prog.layouts[q.type], c = L.cases.find((z) => z.name === q.is), t = hist.at(q.test, true), rd = prog.code[hist.at(q.read).pc], d = dec(rd.word), base = (hist.at(q.read).regs[d.ra] + d.imm) & 2047, x = (n) => prog.code[hist.at(n).pc], part = (n) => x(n).why.part;
    return `<h2>A match takes a value apart</h2><p>In memory a ${nb(q.type)} is ${L.size} words: a tag, then room for what its largest case carries.</p>${strip(q.type, base, t.mem, -1)}<ol>${q.made >= 0 ? item(q.made, x(q.made).fn, x(q.made), `<span class="made">It is made here. Tag ${c.tag} makes it ${nb(q.is)}.</span>`) : ''}${item(q.read, rd.fn, rd, '<span class="made">The match reads the tag.</span>')}${item(q.test, rd.fn, x(q.test), `<span class="made">Is it ${nb(q.is)}? The gates compare the tag with ${c.tag}, and it is.</span>`)}${q.use >= 0 ? item(q.use, x(q.use).fn, x(q.use), `<span class="made">So ${nb(part(q.use))} is known to be there, and is used.</span>`) : ''}</ol>`;
  }
  function explain() {
    // The answer stays with the write that was asked about while you step around
    // to look at it, until a later write replaces it on the screen.
    const el = $('why'); if (story) { const h = tell(); if (el.dataset.told !== h) { el.innerHTML = h; el.dataset.told = h; } return; } delete el.dataset.told; if (pixel === null) { el.innerHTML = intro(); return; } const upto = Math.min(cur + 1, head()), where = `Column ${pixel & 15}, row ${pixel >> 4}`, latest = hist.at(upto, true).memW[pixel]; if (asked === null || asked < latest) asked = latest; const w = asked;
    if (w < 0) { el.innerHTML = `<h2>${where} is dark</h2><p>Nothing has written to it yet. Memory starts at zero, and zero is dark.</p>`; return; }
    const at = hist.at(w, true), x = prog.code[at.pc], i = dec(x.word), items = [item(w, x.fn, x), ...above(at)], v = hist.at(w + 1).mem[pixel], ahead = cur < w;
    // Where the value first came from: follow it back through plain copies.
    let r = i.rd, n = w, from = -1; for (let hop = 0; hop < 12 && r; hop++) { const c = hist.at(n, true).regW[r]; if (c < 0) break; const y = dec(prog.rom[hist.at(c).pc]); from = c; if (y.op === OP.ALU && y.fn === 0 && !y.rb) { r = y.ra; n = c; } else break; }
    let origin = ''; if (from >= 0) { const y = prog.code[hist.at(from).pc]; origin = `<p>The value ${val(v)} was made at <button class="link" data-cycle="${from}">cycle ${num(from)}</button> by <span class="nb">${esc(y.text)}</span>, for line ${y.line}.</p>`; }
    const life = hist.writesTo(pixel, Math.max(upto, w + 1), 14).reverse(); el.innerHTML = `<h2>${where} ${ahead ? 'turns' : 'is'} ${shade(v)}</h2><p>${ahead ? `That happens at cycle ${num(w)}, ${num(w - cur)} cycle${w - cur === 1 ? "" : "s"} from here.` : `It was stored ${cur === w ? 'in this cycle' : `at cycle ${num(w)}`}.`} Reading up the calls that ${ahead ? 'lead' : 'led'} to it:</p><ol>${items.join('')}</ol>${origin}<h3>Everything this pixel has been</h3><div id="life">${life.map((q) => `<button class="${q.cycle === w ? 'on' : ''}" data-cycle="${q.cycle}" style="background:${colour(q.value)}" aria-label="${shade(q.value)} at cycle ${num(q.cycle)}" title="${shade(q.value)}, cycle ${num(q.cycle)}"></button>`).join('')}</div>`;
  }
  $('why').addEventListener('click', (e) => { const does = { 'last-apple': lastDrop, 'last-match': lastMatch, 'stop-back': lastStop, 'stop-next': () => { dash = true; setPlaying(true); }, 'stop-clear': () => { const [f, n] = story.key.split(':'); if (f !== file) { file = f; drawFiles(); drawSource(); } toggle(+n); } }[e.target.id]; if (does) return does(); const b = e.target.closest('[data-cycle]'); if (b) { cancelTour(); if (b.closest('#life')) asked = +b.dataset.cycle; go(+b.dataset.cycle); } });
  function askPixel(p, upto) {
    cancelTour(); const n = upto !== undefined ? upto : playing && full() ? head() : Math.min(cur + 1, head()); pixel = p; story = null; dash = false; const w = hist.at(n, true).memW[p]; asked = w; $('trace').checked = true; playing = false; cur = shown = w >= 0 ? w : Math.max(0, n - 1); picked = null; follow = true; dirty = true; if (w < 0) return;
    // Down through the layers: the whole path first, then the last gate on it.
    chip.goto(chip.L.root, 500); tour = setTimeout(() => { const g = chip.cone ? chip.cone.from[0] - net.G0 : -1; if (g >= 0) chip.goto(net.gateModule[g], 1500); }, 1500);
  }

  // ---- drawing everything ----
  function render() {
    const running = playing && full(), n = running ? shown : cur, at = hist.at(n, true), before = n > 0 ? hist.at(n - 1) : null;
    settle(before, at, n < head() ? 1 : 0); drawTrace(at); drawWord(at); drawScreen(running ? (cur >= head() ? hist.cpu.mem : hist.at(cur).mem) : hist.at(Math.min(cur + 1, head())).mem);
    if (running) { clearLine(); } else { cool(); markLine(at); }
    if (!playing) explain(); else if (pixel !== null || $('why').dataset.told) { pixel = null; delete $('why').dataset.told; $('why').innerHTML = intro(); }
    const flips = chip.activity(chip.L.mods[chip.L.root]); $('clock').textContent = `Cycle ${num(n)} of ${num(head())}, frame ${num(hist.frameOf(n))}\n${num(flips)} gates changed`;
    $('time').max = Math.max(1, head()); if (document.activeElement !== $('time') || playing) $('time').value = cur; $('now').disabled = cur >= head(); $('back').disabled = cur <= 0;
    // Only when it changes: a browser drops the click if the label is replaced while the button is held down.
    const label = playing ? 'Pause' : 'Run'; if ($('run').textContent !== label) $('run').textContent = label;
    $('proof').textContent = broken ? `Gates and emulator: ${broken}` : `Gates checked against an emulator: ${num(agreed)} cycles, no differences`; $('proof').className = broken ? 'bad' : '';
    const s = $('stopped'); if (stop && cur >= head()) { s.textContent = stop.text; s.hidden = false; } else s.hidden = true; chip.dirty = true; crumbs();
  }
  let warmed = 0;
  function tickPage(now) {
    requestAnimationFrame(tickPage);   // first, so one bad frame cannot stop the page
    const dt = Math.min(100, now - last || 0); last = now;
    if (playing) { const sp = $('speed').value; if (full()) { owed += dt; let n = 0; while (owed >= FRAME - 1 && n++ < 4 && playing) { owed = Math.max(0, owed - FRAME); wholeFrame(); dirty = true; } if (now - warmed > 90) { warm(); warmed = now; } } else { owed += (dt * +sp) / 1000; const n = Math.floor(owed); if (n) { owed -= n; forward(n); dirty = true; } } }
    if (dirty) { dirty = false; render(); } chip.advance(now); if (chip.dirty) chip.draw();
  }

  // ---- controls ----
  function step(dir) {
    const unit = $('unit').value; setPlaying(false); let to = cur + dir;
    if (unit !== 'cycle') {
      const here = prog.code[hist.at(cur).pc], other = (pc) => { const y = prog.code[pc]; return unit === 'frame' ? y && y.text === 'wait' : y && (y.line !== here.line || y.file !== here.file); };
      if (dir > 0) { let n = hist.find(cur, 1, other); while (n < 0 && live()) if (other(hist.cpu.pc)) n = head(); to = n < 0 ? head() : n; } else { const n = hist.find(cur, -1, other); to = n < 0 ? 0 : n; }
    } else if (dir > 0 && cur >= head()) { live(); to = cur + 1; } go(to, { keep: true });
  }
  $('run').onclick = () => { cancelTour(); if (!playing && hist.cpu.trap && cur >= head()) { build(source); return; } setPlaying(!playing); }; $('back').onclick = () => { cancelTour(); step(-1); }; $('forward').onclick = () => { cancelTour(); step(1); }; $('now').onclick = () => { cancelTour(); const on = playing; go(head()); if (on) setPlaying(true); };
  $('time').oninput = (e) => { cancelTour(); asked = null; go(+e.target.value); }; $('speed').onchange = () => { owed = 0; dirty = true; }; $('trace').onchange = () => { if (playing) setPlaying(false); picked = null; dirty = true; };
  $('zoom-in').onclick = () => { cancelTour(); chip.zoom(1.6); }; $('zoom-out').onclick = () => { cancelTour(); chip.zoom(1 / 1.6); }; $('whole').onclick = () => { cancelTour(); chip.goto(chip.L.root); };
  const ARROWS = { ArrowUp: 1, ArrowRight: 2, ArrowDown: 3, ArrowLeft: 4 }; const steer = (k) => { key = k; $('auto').checked = false; if (!playing) setPlaying(true); };
  addEventListener('keydown', (e) => {
    if (e.target.closest('textarea, select, input[type=range]') || e.metaKey || e.ctrlKey || e.altKey) return; const k = ARROWS[e.key];
    if (k && !playing && (k === 2 || k === 4)) { e.preventDefault(); cancelTour(); step(k === 2 ? 1 : -1); } else if (k && playing) { e.preventDefault(); steer(k); } else if (e.key === ' ' && !e.target.closest('button, input')) { e.preventDefault(); $('run').click(); } else if (e.key === 'Escape') { picked = null; dirty = true; }
  });
  { let from = null; sc.addEventListener('pointerdown', (e) => { from = [e.clientX, e.clientY]; sc.setPointerCapture(e.pointerId); }); sc.addEventListener('pointerup', (e) => { if (!from) return; const dx = e.clientX - from[0], dy = e.clientY - from[1]; from = null; if (Math.hypot(dx, dy) > 24) { steer(Math.abs(dx) > Math.abs(dy) ? (dx > 0 ? 2 : 4) : dy > 0 ? 3 : 1); return; } const r = sc.getBoundingClientRect(), x = Math.floor(((e.clientX - r.left) / r.width) * 16), y = Math.floor(((e.clientY - r.top) / r.height) * 16); if (x >= 0 && x < 16 && y >= 0 && y < 16) askPixel(y * 16 + x); }); }

  // ---- editing ----
  function editing(on, text) { $('editor-wrap').hidden = !on; $('source').hidden = on; $('code-bar').hidden = on; $('problem').hidden = true; if (on) { setPlaying(false); $('editor').value = text !== undefined ? text : source; } dirty = true; }
  $('edit').onclick = () => { editing(true); $('editor').focus(); }; $('cancel').onclick = () => editing(false); $('restore').onclick = () => { $('editor').value = SnakeSource; keep(); };
  $('build').onclick = () => { const t = $('editor'), e = build(t.value); if (!e) { editing(false); setPlaying(true); keep(); return; } $('problem').innerHTML = `<b>Line ${e.line}.</b> ${esc(e.message).replace(/`([^`]*)`/g, '<code>$1</code>')}${e.help ? `. ${esc(e.help[0].toUpperCase() + e.help.slice(1)).replace(/`([^`]*)`/g, '<code>$1</code>')}` : ''}`; $('problem').hidden = false; t.focus(); t.setSelectionRange(e.at, Math.max(e.end, e.at + 1)); t.scrollTop = Math.max(0, (e.line - 6) * 19.8); };
  const hot = window.claude && window.claude.hot, keep = () => { if (hot && hot.snapshot) hot.snapshot(() => ({ source: source === SnakeSource ? null : source, draft: $('editor-wrap').hidden ? null : $('editor').value })); }; $('editor').addEventListener('input', keep);

  function start(saved) {
    $('gate-count').textContent = num(net.gates); theme(); new MutationObserver(theme).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] }); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', theme); if (document.fonts) document.fonts.ready.then(() => { dirty = true; });
    if (build((saved && saved.source) || SnakeSource)) build(SnakeSource); if (saved && typeof saved.draft === 'string') editing(true, saved.draft);
    for (let i = 0; i < 420; i++) wholeFrame(); requestAnimationFrame(tickPage);   // open on a game already under way
  }
  window.Crosscut = { ask: askPixel, get state() { return { cur, head: head(), playing, agreed, broken, prog, hist, chip, breaks, story }; }, go, setPlaying, toggle };
  if (hot && hot.ready) hot.ready(start); else start((hot && hot.data) || {});
})();
