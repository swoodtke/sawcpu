// The chip, drawn from its netlist. Every module gets a size from what is in it,
// so area is honest: a block twice as large has about twice the gates. Blocks
// open as you zoom in, and the innermost ones are schematics of real gates.
(function (root) {
  const CELL_W = 4.4, CELL_H = 2.6, GATE_W = 2, GATE_H = 1.7;

  function layout(net) {
    const mods = net.modules.map((m) => ({ ...m, children: m.children.slice() }));
    const gateAt = new Float32Array(net.gates * 2), dffAt = new Float32Array(net.dffs.length * 2);
    const outside = (label, w, h) => { const id = mods.length; mods.push({ id, label, parent: net.chip, children: [], gates: [], dffs: [], ports: [], outside: true, w, h }); mods[net.chip].children.push(id); return id; };
    const ROM = outside('Program', 88, 150), RAM = outside('Memory', 88, 150);
    const driver = new Int32Array(net.nets).fill(-1);          // net -> module
    for (let i = 0; i < net.gates; i++) driver[net.G0 + i] = net.gateModule[i];
    net.dffs.forEach((f) => { driver[f.q] = f.module; });
    net.inputs.instr.forEach((n) => { driver[n] = ROM; }); net.inputs.memIn.forEach((n) => { driver[n] = RAM; });
    const dffOf = new Map(net.dffs.map((f, i) => [f.q, i]));

    // ---- schematics: one small drawing per independent group of gates ----
    function leaf(m) {
      const items = [...m.gates.map((g) => ({ g, out: net.G0 + g, ins: [net.A[g], net.B[g]] })), ...m.dffs.map((d) => ({ d, out: net.dffs[d].q, ins: [net.dffs[d].d] }))];
      const byOut = new Map(items.map((x) => [x.out, x])), fan = new Map();
      items.forEach((x) => new Set(x.ins).forEach((n) => { if (byOut.has(n)) fan.set(n, (fan.get(n) || 0) + 1); }));
      const shared = items.filter((x) => x.g !== undefined && (fan.get(x.out) || 0) > 6), isShared = new Set(shared.map((x) => x.out));
      const up = new Map(items.map((x) => [x, x])); const top = (x) => { while (up.get(x) !== x) x = up.get(x); return x; };
      items.forEach((x) => { if (!isShared.has(x.out)) x.ins.forEach((n) => { const y = byOut.get(n); if (y && !isShared.has(n)) up.set(top(x), top(y)); }); });
      const groups = new Map(); items.forEach((x) => { if (isShared.has(x.out)) return; const t = top(x); if (!groups.has(t)) groups.set(t, []); groups.get(t).push(x); });
      const drawn = [...groups.values()].map((g) => {
        const inG = new Map(g.map((x) => [x.out, x])); g.forEach((x) => { x.col = undefined; });
        const depth = (x) => { if (x.col !== undefined) return x.col; if (x.d !== undefined) { x.col = -1; let c = 0; x.ins.forEach((n) => { const y = inG.get(n); if (y && y !== x) c = Math.max(c, depth(y) + 1); }); return (x.col = c); } let c = 0; x.ins.forEach((n) => { const y = inG.get(n); if (y && y.d === undefined) c = Math.max(c, depth(y) + 1); }); return (x.col = c); };
        g.forEach(depth); const cols = []; g.forEach((x) => (cols[x.col] = cols[x.col] || []).push(x));
        for (let i = 0; i < cols.length; i++) cols[i] = cols[i] || [];
        const tall = Math.max(...cols.map((c) => c.length)); const settle = (c) => { const gap = tall / c.length; c.forEach((x, i) => { x.row = gap * (i + 0.5) - 0.5; }); };
        cols.forEach(settle);
        for (let pass = 0; pass < 6; pass++) {
          const use = new Map(); g.forEach((x) => x.ins.forEach((n) => { if (inG.has(n)) { if (!use.has(n)) use.set(n, []); use.get(n).push(x.row); } }));
          const mean = (a, d) => (a.length ? a.reduce((s, v) => s + v, 0) / a.length : d);
          cols.forEach((c) => { c.forEach((x) => { x.want = pass % 2 ? mean(use.get(x.out) || [], x.row) : mean(x.ins.filter((n) => inG.has(n)).map((n) => inG.get(n).row), x.row); }); c.sort((a, b) => a.want - b.want); settle(c); });
        }
        return { g, w: cols.length * CELL_W, h: tall * CELL_H };
      });
      const area = drawn.reduce((s, d) => s + (d.w + 2) * (d.h + 1.4), 0), wide = Math.max(Math.sqrt(area * 1.5), ...drawn.map((d) => d.w + 2));
      const left = shared.length ? CELL_W + 1.5 : 0; let x = 0, y = 0, rowH = 0, W = 0;
      for (const d of drawn) { if (x > 0 && x + d.w > wide) { x = 0; y += rowH + 1.4; rowH = 0; } d.x = x; d.y = y; x += d.w + 2; W = Math.max(W, x - 2); rowH = Math.max(rowH, d.h); }
      const H = Math.max(y + rowH, shared.length * CELL_H);
      const put = (it, px, py) => { const a = it.g !== undefined ? gateAt : dffAt, i = it.g !== undefined ? it.g : it.d; a[2 * i] = px; a[2 * i + 1] = py; };
      m.local = () => { shared.forEach((s, i) => put(s, m.x + m.pad + 1.2, m.y + m.head + m.pad + (H / shared.length) * (i + 0.5))); drawn.forEach((d) => d.g.forEach((it) => put(it, m.x + m.pad + left + d.x + it.col * CELL_W + 1.2, m.y + m.head + m.pad + d.y + (it.row + 0.5) * CELL_H))); };
      m.pad = 2.6; m.head = Math.max(3, Math.min(9, 0.09 * Math.max(W, H))); m.w = W + left + 2 * m.pad; m.h = H + 2 * m.pad + m.head;
      if (m.id === net.mods.mPC) { m.pad = 14; m.w += 78; m.h += 26; }          // small, but it matters
    }

    // ---- floor plans: rows and columns of blocks ----
    const plan = {
      chip: (c) => ({ row: [c(ROM), { col: [c(net.mods.mPC), c(net.mods.mDecode), c(net.mods.mNext), c(net.mods.mBack)] }, { col: [c(net.mods.mRegs), c(net.mods.mALU)] }, c(RAM)] }),
      regs: (c) => ({ col: [{ row: [c(net.mods.mWsel), c(net.mods.mRF)] }, { row: [c(net.mods.mPA), c(net.mods.mPB)] }] }),
      alu: (c, ch) => ({ col: [{ row: [c(ch[0]), c(ch[1])] }, c(ch[3]), { row: [c(ch[2]), c(ch[4]), c(ch[5])] }] }),
    };
    function size(id) {
      const m = mods[id]; if (m.outside) { m.pad = 3; m.head = 9; return; }
      if (!m.children.length) return leaf(m);
      m.children.forEach(size); const c = (k) => ({ id: k });
      let p; if (plan[m.flow]) p = plan[m.flow](c, m.children);
      else { const n = m.flow === 'row' ? m.children.length : m.cols; const rows = []; for (let i = 0; i < m.children.length; i += n) rows.push({ row: m.children.slice(i, i + n).map(c) }); p = { col: rows }; }
      const top = m.parent < 0 || mods[m.parent].parent < 0 || (m.children.length > 9 && mods[m.parent].parent === net.chip), total = m.children.reduce((s, k) => s + mods[k].w * mods[k].h, 0), gap = m.id === net.chip ? 26 : Math.max(3.5, 0.05 * Math.sqrt(total)); m.gap = gap;
      const measure = (n) => { if (n.id !== undefined) { n.w = mods[n.id].w; n.h = mods[n.id].h; } else { const k = n.row || n.col; k.forEach(measure); const sum = (f) => k.reduce((s, q) => s + q[f], 0) + gap * (k.length - 1), max = (f) => Math.max(...k.map((q) => q[f])); n.w = n.row ? sum('w') : max('w'); n.h = n.row ? max('h') : sum('h'); } };
      measure(p); m.plan = p; m.pad = gap; m.head = Math.max(4, 0.05 * Math.max(p.w, p.h), top ? 17 : 0); m.w = p.w + 2 * m.pad; m.h = p.h + 2 * m.pad + m.head;
    }
    function set(id, x, y) {
      const m = mods[id]; m.x = x; m.y = y; if (m.local) return m.local(); if (m.outside) return;
      const go = (n, px, py) => { if (n.id !== undefined) return set(n.id, px, py); let q = n.row ? px : py; for (const k of n.row || n.col) { if (n.row) { go(k, q, py + (n.h - k.h) / 2); q += k.w + m.gap; } else { go(k, px + (n.w - k.w) / 2, q); q += k.h + m.gap; } } };
      go(m.plan, x + m.pad, y + m.head + m.pad);
    }
    size(net.chip); { const m = mods[net.chip], tall = m.h * 0.42; for (const id of [ROM, RAM]) mods[id].h = tall; } size(net.chip); set(net.chip, 0, 0);

    // ---- connections between blocks, bundled ----
    const depthOf = (id) => { let d = 0; while (mods[id].parent >= 0) { id = mods[id].parent; d++; } return d; };
    const bundles = new Map(); mods.forEach((m) => bundles.set(m.id, new Map()));
    const join = (m, from, to, n) => { const k = from + '>' + to, b = bundles.get(m); if (!b.has(k)) b.set(k, { from, to, nets: new Set() }); b.get(k).nets.add(n); };
    function wire(n, to) {
      let a = driver[n], b = to; if (a < 0 || a === b) return; let da = depthOf(a), db = depthOf(b), ca = null, cb = null;
      const upA = () => { if (ca !== null) join(a, ca, 'out', n); ca = a; a = mods[a].parent; da--; }, upB = () => { if (cb !== null) join(b, 'in', cb, n); cb = b; b = mods[b].parent; db--; };
      while (da > db) upA(); while (db > da) upB(); while (a !== b) { upA(); upB(); }
      if (ca !== null && cb !== null) join(a, ca, cb, n);
    }
    for (let i = 0; i < net.gates; i++) { wire(net.A[i], net.gateModule[i]); wire(net.B[i], net.gateModule[i]); }
    net.dffs.forEach((f) => wire(f.d, f.module)); net.bus.pc.forEach((n) => wire(n, ROM)); [...net.bus.memAddr, ...net.bus.storeData, net.sig.memWrite].forEach((n) => wire(n, RAM));
    for (const m of mods) {
      const list = [...bundles.get(m.id).values()].map((b) => ({ ...b, nets: [...b.nets] })); m.links = list; if (!list.length) continue;
      const mid = (id) => mods[id].y + mods[id].h / 2;
      const spread = (key, other, side) => { const at = new Map(); list.forEach((l) => { const k = l[key]; if (!at.has(k)) at.set(k, []); at.get(k).push(l); }); at.forEach((ls, k) => { const box = typeof k === 'number' ? mods[k] : m; ls.sort((p, q) => (typeof p[other] === 'number' ? mid(p[other]) : m.y + m.h / 2) - (typeof q[other] === 'number' ? mid(q[other]) : m.y + m.h / 2)); ls.forEach((l, i) => { l[side] = [k === 'in' ? m.x : k === 'out' ? m.x + m.w : side === 'p' ? box.x + box.w : box.x, box.y + box.h * (0.2 + (0.6 * (i + 0.5)) / ls.length)]; }); }); };
      spread('from', 'to', 'p'); spread('to', 'from', 'q');
      // A line from the frame meets its block straight on.
      list.forEach((l) => { if (l.from === 'in') l.p[1] = l.q[1]; if (l.to === 'out') l.q[1] = l.p[1]; });
    }
    const names = [['a', 'valA'], ['b', 'valB'], ['operand b', 'opB'], ['sum', 'sum'], ['result', 'result'], ['value', 'back'], ['next', 'next'], ['pc', 'pc'], ['pc + 1', 'inc'], ['loaded', 'memIn']].map(([label, k]) => ({ label, key: k, set: new Set(net.bus[k]) }));
    for (const m of mods) for (const l of m.links) { const hit = names.find((n) => l.nets.filter((x) => n.set.has(x)).length === 16); if (hit) { l.name = hit.label; l.bus = net.bus[hit.key]; } }
    // How many gates each block holds, nested ones included.
    const tally = (id) => { const m = mods[id]; m.all = m.gates.slice(); m.allD = m.dffs.slice(); m.children.forEach((k) => { tally(k); m.all.push(...mods[k].all); m.allD.push(...mods[k].allD); }); }; tally(net.chip);
    const pathOf = (id) => { const p = []; while (id >= 0) { p.unshift(id); id = mods[id].parent; } return p; };
    return { mods, gateAt, dffAt, driver, dffOf, ROM, RAM, pathOf, root: net.chip };
  }

  class ChipView {
    constructor(canvas, net, on) {
      this.c = canvas; this.g = canvas.getContext('2d'); this.net = net; this.on = on; this.L = layout(net);
      this.v = new Uint8Array(net.nets); this.p = new Uint8Array(net.nets); this.cone = null; this.pick = null; this.cam = null; this.fly = null; this.hover = null; this.readouts = new Map(); this.dirty = true; this.colors = {};
      this.listen(); this.resize(); new ResizeObserver(() => this.resize()).observe(canvas);
    }
    theme() { const s = getComputedStyle(this.c); for (const k of ['ground', 'panel', 'raised', 'ink', 'soft', 'faint', 'line', 'flip', 'why', 'mono', 'sans']) this.colors[k] = s.getPropertyValue('--' + k).trim(); this.dirty = true; }
    resize() {
      const r = this.c.getBoundingClientRect(), d = Math.min(2.5, devicePixelRatio || 1); if (!r.width || !r.height) return;
      const first = !this.cam, was = this.W ? this.view() : null; this.W = r.width; this.H = r.height; this.c.width = Math.round(r.width * d); this.c.height = Math.round(r.height * d); this.d = d;
      if (first || this.home) this.cam = this.frame(this.L.root); else if (was) this.cam = { x: this.cam.x, y: this.cam.y, s: this.cam.s }; this.dirty = true;
    }
    view() { return { ...this.cam }; }
    // A camera that shows a block, or a box, with a margin.
    frame(id, fill = 0.95) { const b = typeof id === 'number' ? this.L.mods[id] : id; const foot = 36, s = Math.min(this.W / b.w, (this.H - foot) / b.h) * fill; return { x: b.x + b.w / 2, y: b.y + b.h / 2 + foot / 2 / s, s }; }
    goto(target, ms = 700) { this.home = target === this.L.root; const to = typeof target === 'number' ? this.frame(target) : target; if (!this.cam) return; if (matchMedia('(prefers-reduced-motion: reduce)').matches || !ms) { this.cam = to; this.fly = null; this.dirty = true; this.on.moved(); return; } this.fly = { from: { ...this.cam }, to, t0: performance.now(), ms }; this.dirty = true; }
    advance(now) {
      if (!this.fly) return; const f = this.fly, t = Math.min(1, (now - f.t0) / f.ms), e = t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2, s = f.from.s * Math.pow(f.to.s / f.from.s, e);
      // Pan in proportion to scale, so the target stays in sight all the way.
      const k = Math.abs(f.to.s - f.from.s) < 1e-6 ? e : (1 / s - 1 / f.from.s) / (1 / f.to.s - 1 / f.from.s); this.cam = { x: f.from.x + (f.to.x - f.from.x) * k, y: f.from.y + (f.to.y - f.from.y) * k, s }; this.dirty = true; if (t >= 1) { this.fly = null; this.on.moved(); }
    }
    X(x) { return (x - this.cam.x) * this.cam.s + this.W / 2; } Y(y) { return (y - this.cam.y) * this.cam.s + this.H / 2; }

    // The wires that decided a net: a NAND is 1 because of any input that is 0,
    // and 0 because both inputs are 1. Follow that back to stored bits.
    trace(nets) {
      const { net, L, v } = this, gates = new Set(), wires = [], ends = new Set(), todo = [...nets], seen = new Set(todo);
      while (todo.length && gates.size < 1500) {
        const n = todo.pop(), g = n - net.G0; if (g < 0 || n < 2) { if (n > 1) ends.add(n); continue; }
        gates.add(g); const a = net.A[g], b = net.B[g]; let why = v[n] ? (v[a] ? [b] : v[b] ? [a] : [a]) : a === b ? [a] : [a, b];
        for (const i of why) { wires.push([i, g, i === b && a !== b ? 1 : 0]); if (!seen.has(i)) { seen.add(i); todo.push(i); } }
      }
      return { gates, wires, ends, from: nets.slice() };
    }
    // A wire's name, where it has one of its own: a stored bit or an instruction bit.
    sourceName(n) { if (n < 2) return String(n); const { net, L } = this, d = L.dffOf.get(n); if (d !== undefined) return net.dffs[d].name; const i = net.inputs.instr.indexOf(n); return i < 0 ? (net.inputs.memIn.includes(n) ? 'mem.' + net.inputs.memIn.indexOf(n) : '') : i < 16 ? 'imm.' + i : ['ra', 'rd', 'fn', 'op'][(i - 16) >> 2] + '.' + (i & 3); }
    pin(n) { const { net, L } = this, g = n - net.G0; if (g >= 0) return [L.gateAt[2 * g] + GATE_W + 0.45, L.gateAt[2 * g + 1]]; const d = L.dffOf.get(n); if (d !== undefined) return [L.dffAt[2 * d] + GATE_W, L.dffAt[2 * d + 1]]; const m = L.driver[n] >= 0 ? L.mods[L.driver[n]] : null; if (!m) return null; const list = m.id === L.ROM ? net.inputs.instr : net.inputs.memIn, i = list.indexOf(n), left = m.id === L.RAM; return [left ? m.x : m.x + m.w, m.y + m.h * (0.25 + (0.5 * i) / list.length)]; }

    draw() {
      this.dirty = false; if (!this.cam || !this.W) return; const { g, d } = this; g.setTransform(d, 0, 0, d, 0, 0); g.fillStyle = this.colors.ground; g.fillRect(0, 0, this.W, this.H);
      this.block(this.L.root); if (this.cone) this.drawCone(); this.drawPick();
    }
    activity(m) { let n = 0; const { v, p, net } = this; for (const i of m.all) if (v[net.G0 + i] !== p[net.G0 + i]) n++; for (const i of m.allD) { const q = net.dffs[i].q; if (v[q] !== p[q]) n++; } return n; }
    text(s, x, y, px, color, opt = {}) { const g = this.g; g.font = `${opt.weight || 500} ${px}px ${opt.mono ? this.colors.mono : this.colors.sans}`; g.textAlign = opt.align || 'left'; g.textBaseline = opt.base || 'middle'; g.fillStyle = color; if (opt.max && g.measureText(s).width > opt.max) { if (opt.drop) return false; while (s.length > 1 && g.measureText(s + '…').width > opt.max) s = s.slice(0, -1); s += '…'; } g.fillText(s, x, y); return true; }
    block(id) {
      const m = this.L.mods[id], C = this.colors, g = this.g, x = this.X(m.x), y = this.Y(m.y), w = m.w * this.cam.s, h = m.h * this.cam.s; if (x > this.W || y > this.H || x + w < 0 || y + h < 0) return;
      const isRoot = id === this.L.root, open = isRoot || (!m.outside && Math.min(w, h * 1.6) > (m.children.length ? 105 : 74)), said = this.readouts.get(id);
      if (m.outside) return this.drawOutside(m, x, y, w, h, said);
      if (!open) {
        const heat = Math.min(1, (this.activity(m) / m.all.length || 0) * 2.2); g.fillStyle = C.raised; g.fillRect(x, y, w, h); if (heat > 0) { g.globalAlpha = 0.12 + 0.62 * heat; g.fillStyle = C.flip; g.fillRect(x, y, w, h); g.globalAlpha = 1; } g.strokeStyle = C.line; g.lineWidth = 1; g.strokeRect(x, y, w, h);
        this.label(m.label, said, x, y, w, h); return;
      }
      if (!isRoot) { g.fillStyle = m.children.length ? C.panel : C.raised; g.fillRect(x, y, w, h); g.strokeStyle = C.line; g.lineWidth = m.children.length ? 1.25 : 1; g.strokeRect(x, y, w, h); }
      const px = Math.min(15, m.head * this.cam.s * 0.74); if (px >= 7.5 && !isRoot) { const tx = Math.max(x, 0) + Math.min(8, w * 0.03) + 2, ty = y + (m.head * this.cam.s) / 2 + 1, full = w - 14; g.font = `650 ${px}px ${C.sans}`; const lw = g.measureText(m.label).width; this.text(m.label, tx, ty, px, C.ink, { weight: 650, max: full }); if (said && lw + 12 < full) this.text(said, tx + lw + px * 0.7, ty, px * 0.86, C.soft, { mono: true, max: full - lw - px, drop: true }); }
      this.links(m); if (m.children.length) m.children.forEach((k) => this.block(k)); else this.schematic(m);
    }
    // A name in a closed block: whole words, over as many lines as it needs, and
    // nothing at all where only part of it would fit.
    label(name, said, x, y, w, h) {
      if (w < 14 || h < 11) return; const g = this.g, C = this.colors, short = /^b(it|y) /.test(name) ? name.slice(3) : name;
      const lay = (text, px) => { g.font = `600 ${px}px ${C.sans}`; const fits = (t) => g.measureText(t).width <= w - 5, out = []; for (const word of text.split(' ')) { if (!fits(word)) return null; const k = out.length - 1; if (k >= 0 && fits(out[k] + ' ' + word)) out[k] += ' ' + word; else out.push(word); } return out.length * px * 1.15 <= h - 4 ? out : null; };
      const most = Math.min(13, Math.max(9, h * 0.22)); let px = most, rows = null; for (const text of [name, short]) { for (px = most; px >= 7.5 && !(rows = lay(text, px)); ) px -= 0.5; if (rows) break; } if (!rows) return;
      const step = px * 1.15, two = said && rows.length * step + px * 1.5 < h - 2 && (g.font = `500 ${px * 0.92}px ${C.mono}`, g.measureText(said).width < w - 4), top = y + h / 2 - ((rows.length + (two ? 1.2 : 0)) * step) / 2;
      rows.forEach((t, i) => this.text(t, x + w / 2, top + step * (i + 0.5), px, C.ink, { align: 'center', weight: 600 })); if (two) this.text(said, x + w / 2, top + step * (rows.length + 0.7), px * 0.92, C.ink, { align: 'center', mono: true });
    }
    drawOutside(m, x, y, w, h, said) {
      // Hatched, the way a section drawing marks solid stock: nothing inside is modelled.
      const g = this.g, C = this.colors; g.save(); g.beginPath(); g.rect(x, y, w, h); g.fillStyle = C.panel; g.fill(); g.clip(); g.strokeStyle = C.line; g.lineWidth = 1; g.beginPath(); const s = Math.max(5, Math.min(12, w / 9)), off = 0; for (let k = -h; k < w; k += s) { g.moveTo(x + k + off, y + h); g.lineTo(x + k + h + off, y); } g.stroke(); g.restore(); g.strokeStyle = C.soft; g.lineWidth = 1.25; g.strokeRect(x, y, w, h);
      if (w < 52) { if (w < 13) return; const px = Math.min(12, w * 0.5); g.save(); g.translate(x + w / 2, y + h / 2); g.rotate(-Math.PI / 2); g.font = `650 ${px}px ${C.sans}`; const tw = g.measureText(m.label).width; g.fillStyle = C.panel; g.fillRect(-tw / 2 - 5, -px * 0.75, tw + 10, px * 1.5); this.text(m.label, 0, 0.5, px, C.ink, { align: 'center', weight: 650 }); g.restore(); return; }
      const px = Math.max(9, Math.min(14, w * 0.17)); const lines = [[m.label, 650, false], ...(said ? String(said).split('\n').map((t) => [t, 500, true]) : [])], H = lines.length * px * 1.45 + 8; g.fillStyle = C.panel; g.fillRect(x + 3, y + h / 2 - H / 2, w - 6, H); lines.forEach(([t, wt, mono], i) => this.text(t, x + w / 2, y + h / 2 - H / 2 + 4 + px * 1.45 * (i + 0.5), mono ? px * 0.84 : px, C.ink, { align: 'center', weight: wt, mono, max: w - 6 }));
    }
    links(m) {
      const g = this.g, C = this.colors, s = this.cam.s, { v, p } = this; if (!m.links.length || !m.children.length) return;
      for (const l of m.links) {
        const on = l.nets.some((n) => v[n] !== p[n]), x1 = this.X(l.p[0]), y1 = this.Y(l.p[1]), x2 = this.X(l.q[0]), y2 = this.Y(l.q[1]); g.strokeStyle = on ? C.flip : C.faint; g.globalAlpha = on ? 0.9 : 0.8; g.lineWidth = Math.max(0.7, Math.min(3, s * (l.nets.length > 6 ? 1.5 : 0.5)));
        g.beginPath(); g.moveTo(x1, y1); const back = x2 < x1, b = back ? Math.min(m.pad * s * 1.6, 60) : (x2 - x1) / 2; g.bezierCurveTo(x1 + b, y1, x2 - b, y2, x2, y2); g.stroke(); g.globalAlpha = 1;
        if (l.name && l.from !== 'in' && l.to !== 'out' && !back && x2 - x1 > 70 && s * m.gap > 60) { const t = `${l.name} ${ISA.hex4(this.read(l.bus))}`, px = 11, mx = (x1 + x2) / 2, my = (y1 + y2) / 2; g.font = `500 ${px}px ${C.mono}`; const tw = g.measureText(t).width; if (tw < x2 - x1 - 6) { g.fillStyle = m.id === this.L.root ? C.ground : C.panel; g.fillRect(mx - tw / 2 - 3, my - 8, tw + 6, 16); this.text(t, mx, my, px, C.ink, { align: 'center', mono: true }); } }
      }
    }
    read(bus) { let x = 0; for (let i = 0; i < bus.length; i++) x |= this.v[bus[i]] << i; return x >>> 0; }
    schematic(m) {
      const g = this.g, C = this.colors, s = this.cam.s, { net, L, v, p } = this, gh = GATE_H * s, gw = GATE_W * s;
      if (gh > 3.2) {                               // wires, in two passes so changes sit on top
        for (const hot of [false, true]) {
          g.strokeStyle = hot ? C.flip : C.faint; g.lineWidth = Math.max(0.6, Math.min(2.2, s * 0.13)); g.beginPath();
          const line = (n, tx, ty) => { if ((v[n] !== p[n]) !== hot) return; const here = L.driver[n] === m.id; if (here) { const [px, py] = this.pin(n), x1 = this.X(px), y1 = this.Y(py), mx = tx > x1 ? Math.max(x1 + 2, tx - 0.8 * s) : tx - 0.8 * s; if (tx > x1) { g.moveTo(x1, y1); g.lineTo(mx, y1); g.lineTo(mx, ty); g.lineTo(tx, ty); } else { const yb = Math.max(y1, ty) + 1.15 * s; g.moveTo(x1, y1); g.lineTo(x1 + 0.4 * s, y1); g.lineTo(x1 + 0.4 * s, yb); g.lineTo(mx, yb); g.lineTo(mx, ty); g.lineTo(tx, ty); } } else { g.moveTo(tx - 0.9 * s, ty); g.lineTo(tx, ty); } };
          for (const i of m.gates) { const x = this.X(L.gateAt[2 * i]), y = this.Y(L.gateAt[2 * i + 1]); if (x > this.W + 60 || x < -260 || y > this.H + 200 || y < -200) continue; line(net.A[i], x, y - gh * 0.26); if (net.A[i] !== net.B[i]) line(net.B[i], x, y + gh * 0.26); }
          for (const i of m.dffs) { const x = this.X(L.dffAt[2 * i]), y = this.Y(L.dffAt[2 * i + 1]); line(net.dffs[i].d, x, y); } g.stroke();
        }
      }
      if (gh > 19) {
        const px = Math.max(7.5, Math.min(11, gh * 0.3)), name = (n, x, y) => { const t = this.sourceName(n); if (t && L.driver[n] !== m.id) this.text(t, x - 1.05 * s, y, px, v[n] !== p[n] ? C.flip : C.soft, { align: 'right', mono: true }); };
        for (const i of m.gates) { const x = this.X(L.gateAt[2 * i]), y = this.Y(L.gateAt[2 * i + 1]); if (x > this.W + 60 || x < -20 || y > this.H + 20 || y < -20) continue; if (net.A[i] === net.B[i]) name(net.A[i], x, y - gh * 0.26); else { name(net.A[i], x, y - gh * 0.26); name(net.B[i], x, y + gh * 0.26); } }
      }
      const shape = gh > 5; for (let k = 0; k < 4; k++) {   // steady 0, steady 1, changed to 0, changed to 1
        const one = k & 1, hot = k > 1; g.beginPath();
        for (const i of m.gates) { const n = net.G0 + i; if (v[n] !== one || (v[n] !== p[n]) !== hot) continue; const x = this.X(L.gateAt[2 * i]), y = this.Y(L.gateAt[2 * i + 1]); if (x > this.W + 40 || x + gw < -40 || y > this.H + 40 || y < -40) continue; if (shape) { const r = gh / 2, b = gw - r; g.moveTo(x, y - r); g.lineTo(x + b, y - r); g.arc(x + b, y, r, -Math.PI / 2, Math.PI / 2); g.lineTo(x, y + r); g.closePath(); g.moveTo(x + gw + 0.45 * s, y); g.arc(x + gw + 0.22 * s, y, 0.22 * s, 0, 7); } else g.rect(x, y - gh / 2, gw, gh); }
        for (const i of m.dffs) { const n = net.dffs[i].q; if (v[n] !== one || (v[n] !== p[n]) !== hot) continue; const x = this.X(L.dffAt[2 * i]), y = this.Y(L.dffAt[2 * i + 1]); g.rect(x, y - gh * 0.62, gw, gh * 1.24); if (shape) { g.moveTo(x, y + gh * 0.2); g.lineTo(x + gw * 0.2, y + gh * 0.38); g.lineTo(x, y + gh * 0.56); } }
        const col = hot ? C.flip : C.ink; g.fillStyle = one ? col : C.raised; g.globalAlpha = one && !hot ? 0.8 : 1; g.fill(); g.globalAlpha = 1; g.strokeStyle = hot ? C.flip : C.soft; g.lineWidth = Math.max(0.5, Math.min(1.6, s * 0.09)); if (gh > 2.4) g.stroke();
      }
      if (gh > 15) {
        const px = Math.min(15, gh * 0.55);
        for (const i of m.gates) { const n = net.G0 + i, x = this.X(L.gateAt[2 * i]) + gw * 0.46, y = this.Y(L.gateAt[2 * i + 1]) + 0.5; this.text(String(v[n]), x, y, px, v[n] ? C.raised : C.ink, { align: 'center', mono: true, weight: 600 }); }
        for (const i of m.dffs) { const n = net.dffs[i].q, x = this.X(L.dffAt[2 * i]) + gw * 0.55, y = this.Y(L.dffAt[2 * i + 1]) + 0.5; this.text(String(v[n]), x, y - (gh > 26 ? px * 0.35 : 0), px, v[n] ? C.raised : C.ink, { align: 'center', mono: true, weight: 600 }); if (gh > 26) this.text(net.dffs[i].name, x, y + px * 0.72, px * 0.55, v[n] ? C.raised : C.soft, { align: 'center', mono: true, max: gw - 4 }); }
      }
    }
    drawCone() {
      const g = this.g, { net, L, cone } = this, s = this.cam.s; g.strokeStyle = this.colors.why; g.lineWidth = Math.max(1.3, Math.min(3.4, s * 0.17)); g.lineJoin = 'round'; g.beginPath();
      const run = (a, x2, y2) => { if (!a) return; const x1 = this.X(a[0]), y1 = this.Y(a[1]); g.moveTo(x1, y1); if (x2 > x1) { const m = Math.max(x1, x2 - 0.8 * s); g.lineTo(m, y1); g.lineTo(m, y2); } else { const lane = y1 + 1.28 * s; g.lineTo(x1 + 0.4 * s, y1); g.lineTo(x1 + 0.4 * s, lane); g.lineTo(x2 - 0.8 * s, lane); g.lineTo(x2 - 0.8 * s, y2); } g.lineTo(x2, y2); };
      for (const [n, i, which] of cone.wires) run(this.pin(n), this.X(L.gateAt[2 * i]), this.Y(L.gateAt[2 * i + 1]) + (net.A[i] === net.B[i] ? -1 : which ? 1 : -1) * GATE_H * s * 0.26);
      if (cone.to) { const m = L.mods[cone.to]; for (const n of cone.from) run(this.pin(n), this.X(m.x), this.Y(m.y + m.h * 0.75)); } g.stroke();
      if (GATE_H * s > 3) { g.beginPath(); for (const i of cone.gates) g.rect(this.X(L.gateAt[2 * i]) - 1.5, this.Y(L.gateAt[2 * i + 1]) - (GATE_H * s) / 2 - 1.5, GATE_W * s + 3, GATE_H * s + 3); g.stroke(); }
    }
    drawPick() { const b = this.pick && this.boxOf(this.pick); if (!b) return; const g = this.g, m = this.pick.module !== undefined ? 0 : 4; g.strokeStyle = this.colors.why; g.lineWidth = 2.5; g.strokeRect(this.X(b.x) - m, this.Y(b.y) - m, b.w * this.cam.s + 2 * m, b.h * this.cam.s + 2 * m); }
    boxOf(k) { const L = this.L; if (k.gate !== undefined) return { x: L.gateAt[2 * k.gate], y: L.gateAt[2 * k.gate + 1] - GATE_H / 2, w: GATE_W + 0.45, h: GATE_H }; if (k.dff !== undefined) return { x: L.dffAt[2 * k.dff], y: L.dffAt[2 * k.dff + 1] - GATE_H * 0.62, w: GATE_W, h: GATE_H * 1.24 }; return L.mods[k.module]; }
    hit(px, py) {
      const x = (px - this.W / 2) / this.cam.s + this.cam.x, y = (py - this.H / 2) / this.cam.s + this.cam.y, L = this.L; let id = L.root;
      for (;;) { const m = L.mods[id]; if (id !== L.root && Math.min(m.w, m.h * 1.6) * this.cam.s <= (m.children.length ? 105 : 74)) break; const k = m.children.find((c) => { const b = L.mods[c]; return x >= b.x && y >= b.y && x <= b.x + b.w && y <= b.y + b.h; }); if (k === undefined) break; id = k; }
      const m = L.mods[id]; if (GATE_H * this.cam.s > 4) { for (const i of m.gates) { const b = this.boxOf({ gate: i }); if (x >= b.x - 0.3 && x <= b.x + b.w + 0.3 && y >= b.y - 0.3 && y <= b.y + b.h + 0.3) return { gate: i, in: id }; } for (const i of m.dffs) { const b = this.boxOf({ dff: i }); if (x >= b.x - 0.3 && x <= b.x + b.w + 0.3 && y >= b.y - 0.3 && y <= b.y + b.h + 0.3) return { dff: i, in: id }; } } return { module: id };
    }
    // The block that fills the view, for the "you are here" line.
    here() { let id = this.L.root; if (!this.cam) return id; for (;;) { const m = this.L.mods[id], k = m.children.find((c) => { const b = this.L.mods[c]; return this.cam.x >= b.x && this.cam.y >= b.y && this.cam.x <= b.x + b.w && this.cam.y <= b.y + b.h && Math.max((b.w * this.cam.s) / this.W, (b.h * this.cam.s) / this.H) > 0.55; }); if (k === undefined || this.L.mods[k].outside) return id; id = k; } }
    zoom(f, px = this.W / 2, py = this.H / 2) { if (!this.cam) return; this.fly = null; this.home = false; const c = this.cam, min = this.frame(this.L.root).s * 0.7, s = Math.max(min, Math.min(90, c.s * f)), wx = (px - this.W / 2) / c.s + c.x, wy = (py - this.H / 2) / c.s + c.y; this.cam = { s, x: wx - (px - this.W / 2) / s, y: wy - (py - this.H / 2) / s }; this.dirty = true; this.on.moved(); }
    listen() {
      const c = this.c, pts = new Map(); let moved = 0, pinch = 0; const at = (e) => { const r = c.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
      c.addEventListener('wheel', (e) => { e.preventDefault(); const [x, y] = at(e), k = e.deltaMode ? 24 : 1; this.zoom(Math.exp(-e.deltaY * k * (e.ctrlKey ? 0.011 : 0.0022)), x, y); }, { passive: false });
      c.addEventListener('pointerdown', (e) => { c.setPointerCapture(e.pointerId); pts.set(e.pointerId, at(e)); if (pts.size === 1) moved = 0; this.fly = null; });
      c.addEventListener('pointermove', (e) => {
        const now = at(e), was = pts.get(e.pointerId); if (!was) { if (e.pointerType === 'mouse' && this.cam) this.on.hover(this.hit(...now), now); return; }
        if (pts.size === 2) { const other = [...pts].find(([id]) => id !== e.pointerId)[1], d0 = Math.hypot(was[0] - other[0], was[1] - other[1]), d1 = Math.hypot(now[0] - other[0], now[1] - other[1]); if (d0 > 4) this.zoom(d1 / d0, (now[0] + other[0]) / 2, (now[1] + other[1]) / 2); moved = 99; }
        moved += Math.abs(now[0] - was[0]) + Math.abs(now[1] - was[1]); if (moved > 5) { this.home = false; const k = pts.size === 2 ? 2 : 1; this.cam.x -= (now[0] - was[0]) / this.cam.s / k; this.cam.y -= (now[1] - was[1]) / this.cam.s / k; this.dirty = true; this.on.moved(); } pts.set(e.pointerId, now);
      });
      const up = (e) => { if (pts.has(e.pointerId) && pts.size === 1 && moved <= 5 && e.type === 'pointerup') this.on.click(this.hit(...at(e))); pts.delete(e.pointerId); }; c.addEventListener('pointerup', up); c.addEventListener('pointercancel', up); c.addEventListener('pointerleave', () => this.on.hover(null));
    }
  }
  const api = { ChipView, layout }; if (typeof module !== 'undefined') module.exports = api; else root.Chip = api;
})(typeof self !== 'undefined' ? self : this);
