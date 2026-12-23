// The same CPU written the ordinary way, from the instruction set and not from
// the gates. It checks the gates every cycle, and it is fast enough to replay
// the past, which is how rewinding and "who wrote this?" work.
(function (root) {
  const ISA = typeof module !== 'undefined' ? require('./isa.js') : root.ISA;
  const { OP, MEM_WORDS } = ISA, MASK = MEM_WORDS - 1;

  class Cpu {
    constructor(rom) { this.rom = rom; this.regs = new Uint16Array(16); this.mem = new Uint16Array(MEM_WORDS); this.pc = 0; this.trap = false; this.fx = { reg: -1, mem: -1, old: 0, load: -1 }; }
    waiting() { return (this.rom[this.pc] >>> 28) === OP.WAIT; }
    // Runs one cycle. `fx` says what it touched.
    step(tick) {
      const w = this.rom[this.pc] >>> 0, R = this.regs, op = w >>> 28, fn = (w >>> 24) & 15, rd = (w >>> 20) & 15, ra = (w >>> 16) & 15, imm = w & 0xffff;
      const fx = this.fx; fx.reg = -1; fx.mem = -1; fx.load = -1;
      let pc = (this.pc + 1) & 0xffff, out = 0, wr = false;
      const a = R[ra];
      switch (op) {
        case OP.ALU: case OP.ALUI: {
          const b = op === OP.ALU ? R[w & 15] : imm, sa = (a << 16) >> 16, sb = (b << 16) >> 16;
          wr = true;
          switch (fn) {
            case 0: out = a + b; break;
            case 1: out = a - b; break;
            case 2: out = a & b; break;
            case 3: out = a | b; break;
            case 4: out = a ^ b; break;
            case 5: out = a << (b & 15); break;
            case 6: out = a >>> (b & 15); break;
            case 7: out = sa >> (b & 15); break;
            case 8: out = sa < sb ? 1 : 0; break;
            case 9: out = a < b ? 1 : 0; break;
            case 10: out = a === b ? 1 : 0; break;
            case 11: out = a !== b ? 1 : 0; break;
            case 12: out = sa + sb; if (out > 32767 || out < -32768) { this.trap = true; return; } break;
            case 13: out = sa - sb; if (out > 32767 || out < -32768) { this.trap = true; return; } break;
            case 14: if (a >= b) { this.trap = true; return; } break;
          }
          break;
        }
        case OP.LW: fx.load = (a + imm) & MASK; out = this.mem[fx.load]; wr = true; break;
        case OP.SW: { const at = (a + imm) & MASK; fx.mem = at; fx.old = this.mem[at]; this.mem[at] = R[rd]; break; }
        case OP.BR: {
          const b = R[rd]; let t;
          switch (fn >> 1) { case 0: t = a === b; break; case 1: t = ((a << 16) >> 16) < ((b << 16) >> 16); break; default: t = a < b; }
          if (t !== !!(fn & 1)) pc = imm;
          break;
        }
        case OP.JAL: out = pc; wr = true; pc = imm; break;
        case OP.JR: pc = a; break;
        case OP.WAIT: if (!tick) pc = this.pc; break;
        case OP.TRAP: this.trap = true; return;
      }
      if (wr && rd) { R[rd] = out; fx.reg = rd; }
      this.pc = pc;
    }
    copyFrom(o) { this.regs.set(o.regs); this.mem.set(o.mem); this.pc = o.pc; this.trap = o.trap; }
  }

  const EVERY = 4096;

  // Everything that has happened since reset. Cycle n is the n-th instruction;
  // time spent in `wait` is not counted. State is kept every 4,096 cycles, with
  // the last writer of each register and word, and the rest is replayed.
  class History {
    constructor(rom, image) {
      this.rom = rom; this.cpu = new Cpu(rom);
      for (const [at, value] of image) this.cpu.mem[at] = value;
      this.cycle = 0; this.snaps = []; this.keys = []; this.frames = [];
      this.regW = new Int32Array(16).fill(-1); this.memW = new Int32Array(MEM_WORDS).fill(-1); this.calls = [];
      this.snapshot();
    }
    snapshot() {
      const c = this.cpu;
      this.snaps.push({ cycle: this.cycle, pc: c.pc, trap: c.trap, regs: c.regs.slice(), mem: c.mem.slice(), regW: this.regW.slice(), memW: this.memW.slice(), calls: this.calls.slice() });
    }
    // The outside world: a key goes down, or the screen starts a new frame.
    press(value) {
      if (this.cpu.mem[ISA.KEYS] === value) return;
      this.keys.push({ cycle: this.cycle, value }); this.cpu.mem[ISA.KEYS] = value;
    }
    // Runs one cycle; false if the CPU is waiting for a frame or has stopped.
    step(tick) {
      const c = this.cpu;
      if (c.trap || (!tick && c.waiting())) return false;
      if (c.waiting()) this.frames.push(this.cycle);
      const pc = c.pc;
      c.step(1);
      if (c.trap) return true;
      if (c.fx.reg >= 0) this.regW[c.fx.reg] = this.cycle;
      if (c.fx.mem >= 0) this.memW[c.fx.mem] = this.cycle;
      trackCall(this.calls, this.rom[pc], pc, this.cycle);
      this.cycle++;
      if (this.cycle % EVERY === 0) this.snapshot();
      return true;
    }
    // The state just before cycle n runs. With `track`, also who wrote what.
    // `visit` sees every cycle replayed, which covers `from` onward if given.
    at(n, track, visit, from = n) {
      n = Math.max(0, Math.min(n, this.cycle));
      const s = this.snaps[Math.min(this.snaps.length - 1, Math.floor(Math.max(0, Math.min(from, n)) / EVERY))];
      const c = new Cpu(this.rom); c.copyFrom(s);
      if (track) { c.regW = s.regW.slice(); c.memW = s.memW.slice(); c.calls = s.calls.slice(); }
      let k = lowerBound(this.keys, s.cycle, (e) => e.cycle);
      for (let i = s.cycle; ; i++) {
        while (k < this.keys.length && this.keys[k].cycle <= i) c.mem[ISA.KEYS] = this.keys[k++].value;
        if (i >= n) break;
        const pc = c.pc;
        c.step(1);
        if (track) { if (c.fx.reg >= 0) c.regW[c.fx.reg] = i; if (c.fx.mem >= 0) c.memW[c.fx.mem] = i; trackCall(c.calls, this.rom[pc], pc, i); }
        if (visit) visit(i, pc, c);
      }
      c.cycle = n;
      return c;
    }
    // Which cycle before n last wrote this register or word; -1 if none did.
    writerOfReg(r, n) { return r === 0 ? -1 : this.at(n, true).regW[r]; }
    writerOfMem(a, n) { return this.at(n, true).memW[a]; }
    // Every write to a word before cycle n, newest first, up to `limit`.
    writesTo(a, n, limit) {
      const out = []; let w = this.writerOfMem(a, n);
      while (w >= 0 && out.length < limit) {
        const before = this.at(w, true); const { ra, rd, imm } = ISA.dec(this.rom[before.pc]);
        out.push({ cycle: w, pc: before.pc, value: before.regs[rd], at: (before.regs[ra] + imm) & MASK });
        w = before.memW[a];
      }
      return out;
    }
    // The next or previous cycle that satisfies `test(pc)`.
    find(n, dir, test, limit = 400000) {
      if (dir > 0) {
        for (let base = n + 1; base < this.cycle && base < n + limit; base += EVERY) {
          let hit = -1; const end = Math.min(this.cycle, base + EVERY);
          this.at(end, false, (i, pc) => { if (hit < 0 && i >= base && test(pc)) hit = i; }, base);
          if (hit >= 0) return hit;
        }
      } else {
        for (let end = n; end > 0 && end > n - limit; ) {
          const start = Math.floor((end - 1) / EVERY) * EVERY; let hit = -1;
          this.at(end, false, (i, pc) => { if (test(pc)) hit = i; }, start);
          if (hit >= 0) return hit;
          end = start;
        }
      }
      return -1;
    }
    // Which screen frame cycle n belongs to.
    frameOf(n) { return lowerBound(this.frames, n + 1, (x) => x); }
  }

  // The calls in progress, outermost first.
  function trackCall(calls, w, pc, cycle) {
    const op = w >>> 28;
    if (op === OP.JAL && ((w >>> 20) & 15) === ISA.LR) { if (calls.length < 4000) calls.push({ pc, cycle }); }
    else if (op === OP.JR && ((w >>> 16) & 15) === ISA.LR) calls.pop();
  }

  function lowerBound(xs, v, key) { let lo = 0, hi = xs.length; while (lo < hi) { const m = (lo + hi) >> 1; if (key(xs[m]) < v) lo = m + 1; else hi = m; } return lo; }

  const api = { Cpu, History, EVERY };
  if (typeof module !== 'undefined') module.exports = api; else root.Emulator = api;
})(typeof self !== 'undefined' ? self : this);
