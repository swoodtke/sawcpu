// The CPU, as gates. Every combinational gate is a two-input NAND. A flip-flop is
// a primitive: it holds one bit and takes a new one at the end of each cycle.
// The program ROM and the RAM are outside the chip and are plain arrays.
//
// Gates are created in the order signals flow, so one pass over them in order
// settles the whole chip.
(function (root) {
  const ISA = typeof module !== 'undefined' ? require('./isa.js') : root.ISA;

  function build() {
    const A = [], B = [], gateModule = [];
    const modules = [];
    const dffs = [];                       // { q, d, module, name }
    const inputs = {};                     // name -> nets
    const sourceModule = new Map();        // a source net -> its module
    let nets = 2, sealed = false, cur = -1, G0 = 0, split = 0;
    const ZERO = 0, ONE = 1;

    const source = () => { if (sealed) throw new Error('sources come before gates'); return nets++; };
    function module_(label, opts, fn) {
      if (typeof opts === 'function') { fn = opts; opts = {}; }
      const id = modules.length;
      modules.push({ id, label, parent: cur, children: [], gates: [], dffs: [], ports: [], ...opts });
      if (cur >= 0) modules[cur].children.push(id);
      if (fn) inside(id, fn);
      return id;
    }
    function inside(id, fn) { const was = cur; cur = id; const r = fn(); cur = was; return r; }
    // Names a bus as it enters or leaves a module, for labels and readouts.
    const port = (dir, name, bus) => { modules[cur].ports.push({ dir, name, nets: Array.isArray(bus) ? bus : [bus] }); return bus; };

    function nand(a, b) {
      if (!sealed) { sealed = true; G0 = nets; }
      A.push(a); B.push(b); gateModule.push(cur);
      modules[cur].gates.push(A.length - 1);
      return nets++;
    }
    const not = (a) => nand(a, a);
    const and = (a, b) => not(nand(a, b));
    const or = (a, b) => nand(not(a), not(b));
    const xor = (a, b) => { const n = nand(a, b); return nand(nand(a, n), nand(b, n)); };
    const mux = (s, ns, a, b) => nand(nand(a, ns), nand(b, s));       // s ? b : a
    const andAll = (xs) => { while (xs.length > 1) { const o = []; for (let i = 0; i < xs.length; i += 2) o.push(i + 1 < xs.length ? and(xs[i], xs[i + 1]) : xs[i]); xs = o; } return xs[0]; };
    const orAll = (xs) => { while (xs.length > 1) { const o = []; for (let i = 0; i < xs.length; i += 2) o.push(i + 1 < xs.length ? or(xs[i], xs[i + 1]) : xs[i]); xs = o; } return xs[0]; };
    const range = (n) => Array.from({ length: n }, (_, i) => i);

    // ---- the floor plan, and everything that holds or brings in a value ----
    let mPC, mDecode, mRegs, mALU, mBack, mNext, regs = [], mReg = [];
    const chip = module_('CPU', { flow: 'chip' });
    inside(chip, () => {
      mPC = module_('Program counter');
      mDecode = module_('Decoder', { flow: 'grid', cols: 2 });
      mRegs = module_('Registers', { flow: 'regs' });
      mALU = module_('Arithmetic and logic', { flow: 'alu' });
      mBack = module_('Write back');
      mNext = module_('Next instruction', { flow: 'grid', cols: 1 });
    });
    const flop = (module, name) => { const q = source(); const f = { q, d: 0, module, name }; dffs.push(f); modules[module].dffs.push(dffs.length - 1); sourceModule.set(q, module); return f; };
    const pcF = range(16).map((i) => flop(mPC, 'pc' + i));
    let mWsel, mRF, mPA, mPB;
    inside(mRegs, () => {
      mWsel = module_('Write select');
      mRF = module_('Register file', { flow: 'grid', cols: 5 });
      mPA = module_('Read port A', { flow: 'grid', cols: 5 });
      mPB = module_('Read port B', { flow: 'grid', cols: 5 });
    });
    inside(mRF, () => {
      for (let r = 1; r < 16; r++) {
        mReg[r] = module_(ISA.REG[r]);
        regs[r] = range(16).map((i) => flop(mReg[r], ISA.REG[r] + '.' + i));
      }
    });
    const input = (name, n) => (inputs[name] = range(n).map(source));
    const instr = input('instr', 32), memIn = input('memIn', 16), tick = input('tick', 1)[0];

    const pc = pcF.map((f) => f.q);
    const imm = instr.slice(0, 16), ra = instr.slice(16, 20), rd = instr.slice(20, 24), fn = instr.slice(24, 28), op = instr.slice(28, 32), rb = instr.slice(0, 4);

    // ---- decoder ----
    let isRR, isALU, isLW, isSW, isBR, isJAL, isJR, isWAIT, isTRAP, F, sub, useB, storeOrBranch, regWrite;
    inside(mDecode, () => {
      port('in', 'instruction', instr);
      module_('Operation', () => {
        const n = op.map(not);
        const lo = [and(n[1], n[0]), and(n[1], op[0]), and(op[1], n[0]), and(op[1], op[0])];
        const hi = [and(n[3], n[2]), and(n[3], op[2]), and(op[3], n[2])];
        isRR = and(hi[0], lo[0]);
        isALU = and(hi[0], n[1]);
        isLW = and(hi[0], lo[2]); isSW = and(hi[0], lo[3]);
        isBR = and(hi[1], lo[0]); isJAL = and(hi[1], lo[1]); isJR = and(hi[1], lo[2]); isWAIT = and(hi[1], lo[3]);
        isTRAP = and(hi[2], lo[0]);
        useB = or(isRR, isBR);
        storeOrBranch = or(isSW, isBR);
        regWrite = orAll([isALU, isLW, isJAL]);
      });
      module_('Function', () => {
        const n = fn.map(not);
        const lo = [and(n[1], n[0]), and(n[1], fn[0]), and(fn[1], n[0]), and(fn[1], fn[0])];
        const hi = [and(n[3], n[2]), and(n[3], fn[2]), and(fn[3], n[2]), and(fn[3], fn[2])].map((h) => and(h, isALU));
        F = range(15).map((i) => and(hi[i >> 2], lo[i & 3]));
        // Everything that compares also subtracts.
        sub = orAll([F[1], F[13], F[14], hi[2], isBR]);
      });
    });

    // ---- registers, reading ----
    const readPort = (m, addr, name) => inside(m, () => {
      port('in', 'register', addr);
      let n;
      module_('select', () => { n = addr.map(not); });
      const out = range(16).map((bit) => {
        let o;
        module_('bit ' + bit, () => {
          let row = range(16).map((r) => (r ? regs[r][bit].q : ZERO));
          for (let k = 0; k < 4; k++) row = range(row.length / 2).map((i) => mux(addr[k], n[k], row[2 * i], row[2 * i + 1]));
          o = row[0];
        });
        return o;
      });
      return port('out', name, out);
    });
    const valA = readPort(mPA, ra, 'a');
    let bSel;
    inside(mDecode, () => module_('Port B address', () => { const n = not(storeOrBranch); bSel = range(4).map((i) => mux(storeOrBranch, n, rb[i], rd[i])); }));
    const valB = readPort(mPB, bSel, 'b');

    // ---- arithmetic and logic ----
    let opB, sum, carry, over, result, lessU, less, equal, trapMath;
    inside(mALU, () => {
      port('in', 'a', valA);
      module_('Operand B', () => { const n = not(useB); opB = range(16).map((i) => mux(useB, n, imm[i], valB[i])); port('out', 'b', opB); });
      module_('Adder', { flow: 'grid', cols: 4 }, () => {
        let c = sub; sum = []; const cs = [c];
        for (let i = 0; i < 16; i++) module_('bit ' + i, () => {
          const y = xor(opB[i], sub), x = valA[i];
          const n1 = nand(x, y), p = nand(nand(x, n1), nand(y, n1));
          const n2 = nand(p, c);
          sum.push(nand(nand(p, n2), nand(c, n2)));
          c = nand(n1, n2); cs.push(c);
        });
        carry = cs[16]; port('out', 'sum', sum);
        module_('overflow', () => { over = xor(cs[15], cs[16]); });
      });
      let rAnd, rOr, rXor, shOut;
      module_('And, or, xor', () => {
        rAnd = []; rOr = []; rXor = [];
        for (let i = 0; i < 16; i++) {
          const a = valA[i], b = opB[i], n = nand(a, b), p = nand(a, n), q = nand(b, n);
          rAnd.push(not(n)); rXor.push(nand(p, q)); rOr.push(nand(not(a), not(b)));
        }
      });
      module_('Shifter', { flow: 'row' }, () => {
        const left = F[5]; let nl, fill, row;
        module_('flip in', () => { nl = not(left); fill = and(F[7], valA[15]); row = range(16).map((i) => mux(left, nl, valA[i], valA[15 - i])); });
        for (let k = 0; k < 4; k++) module_('by ' + (1 << k), () => {
          const s = opB[k], ns = not(s);
          row = range(16).map((i) => mux(s, ns, row[i], i + (1 << k) < 16 ? row[i + (1 << k)] : fill));
        });
        module_('flip out', () => { shOut = range(16).map((i) => mux(left, nl, row[i], row[15 - i])); });
        port('out', 'shifted', shOut);
      });
      let cmpBit, isShift, isCmp, isSum;
      module_('Compare', () => {
        lessU = not(carry); less = xor(sum[15], over);
        equal = not(orAll(sum.slice()));
        const ordered = nand(nand(F[8], less), nand(F[9], lessU)), same = nand(nand(F[10], equal), nand(F[11], not(equal)));
        cmpBit = or(ordered, same);
        trapMath = or(and(or(F[12], F[13]), over), and(F[14], not(lessU)));
      });
      module_('Result select', () => {
        isShift = orAll([F[5], F[6], F[7]]); isCmp = orAll([F[8], F[9], F[10], F[11]]); isSum = orAll([F[0], F[1], F[12], F[13]]);
        result = range(16).map((i) => {
          const x = nand(nand(sum[i], isSum), nand(shOut[i], isShift));
          const y = nand(nand(rAnd[i], F[2]), nand(rOr[i], F[3]));
          const z = i ? nand(nand(rXor[i], F[4]), ONE) : nand(nand(rXor[i], F[4]), nand(cmpBit, isCmp));
          return nand(and(not(x), not(y)), not(z));
        });
        port('out', 'result', result);
      });
    });
    const memAddr = sum, storeData = valB, memWrite = isSW;

    // ---- the RAM answers here ----
    split = A.length;

    // ---- next instruction ----
    let inc, next, hold, trap, taken;
    inside(mNext, () => {
      module_('Add one', () => { let c = ONE; inc = pc.map((x, i) => { const n = nand(x, c), s = nand(nand(x, n), nand(c, n)); c = i < 15 ? not(n) : c; return s; }); });
      module_('Branch, trap, hold', () => {
        const nf2 = not(fn[2]), nf1 = not(fn[1]);
        const base = orAll([and(equal, and(nf2, nf1)), and(less, and(nf2, fn[1])), and(lessU, fn[2])]);
        taken = or(and(isBR, xor(base, fn[0])), isJAL);
        trap = or(trapMath, isTRAP);
        hold = or(trap, and(isWAIT, not(tick)));
        port('out', 'taken', taken); port('out', 'trap', trap);
      });
      module_('Pick', () => {
        const nt = not(taken), nj = not(isJR), nh = not(hold);
        next = range(16).map((i) => mux(hold, nh, mux(isJR, nj, mux(taken, nt, inc[i], imm[i]), valA[i]), pc[i]));
        port('out', 'next', next);
      });
    });
    inside(mPC, () => { port('out', 'pc', pc); });
    pcF.forEach((f, i) => { f.d = next[i]; });

    // ---- write back ----
    let back;
    inside(mBack, () => {
      const nl = not(isLW), nj = not(isJAL);
      back = range(16).map((i) => mux(isJAL, nj, mux(isLW, nl, result[i], memIn[i]), inc[i]));
      port('out', 'value', back);
    });
    let sel;
    inside(mWsel, () => {
      port('in', 'register', rd);
      const n = rd.map(not), en = and(regWrite, not(trap));
      const lo = [and(n[1], n[0]), and(n[1], rd[0]), and(rd[1], n[0]), and(rd[1], rd[0])];
      const hi = [and(n[3], n[2]), and(n[3], rd[2]), and(rd[3], n[2]), and(rd[3], rd[2])].map((h) => and(h, en));
      sel = range(16).map((r) => (r ? and(hi[r >> 2], lo[r & 3]) : ZERO));
    });
    for (let r = 1; r < 16; r++) inside(mReg[r], () => {
      const ns = not(sel[r]);
      regs[r].forEach((f, i) => { f.d = mux(sel[r], ns, f.q, back[i]); });
      port('out', 'value', regs[r].map((f) => f.q));
    });

    return {
      A: Uint16Array.from(A), B: Uint16Array.from(B), G0, split, nets, gates: A.length,
      dffQ: Uint16Array.from(dffs.map((f) => f.q)), dffD: Uint16Array.from(dffs.map((f) => f.d)),
      dffs, modules, gateModule, sourceModule, inputs,
      bus: { pc, instr, valA, valB, opB, sum, result, memAddr, storeData, memIn, back, next, inc, regs: regs.map((r) => r && r.map((f) => f.q)) },
      sig: { memWrite, trap, hold, taken, isLW, isSW, regWrite, over, less, lessU, equal, sub, tick },
      F, chip, mods: { mPC, mDecode, mRegs, mALU, mBack, mNext, mWsel, mRF, mPA, mPB, mReg },
    };
  }

  // The chip, running. `v` holds the value of every net.
  class GateMachine {
    constructor(net, rom, mem) {
      this.net = net; this.v = new Uint8Array(net.nets); this.v[1] = 1;
      this.rom = rom; this.mem = mem; this.trap = false; this.tick = 0;
      this.latch = new Uint8Array(net.dffQ.length);
    }
    read(bus) { let x = 0; const v = this.v; for (let i = 0; i < bus.length; i++) x |= v[bus[i]] << i; return x >>> 0; }
    drive(bus, x) { const v = this.v; for (let i = 0; i < bus.length; i++) v[bus[i]] = (x >>> i) & 1; }
    load(pc, regs) {
      this.drive(this.net.bus.pc, pc);
      for (let r = 1; r < 16; r++) this.drive(this.net.bus.regs[r], regs[r]);
      this.trap = false;
    }
    // Lets every gate settle for the current cycle.
    settle() {
      const { A, B, G0, split, gates, bus, inputs } = this.net, v = this.v;
      const pc = this.read(bus.pc);
      this.drive(bus.instr, this.rom[pc] || 0);
      v[inputs.tick[0]] = this.tick;
      for (let i = 0; i < split; i++) v[G0 + i] = (v[A[i]] & v[B[i]]) ^ 1;
      this.drive(bus.memIn, this.mem[this.read(bus.memAddr) & (ISA.MEM_WORDS - 1)]);
      for (let i = split; i < gates; i++) v[G0 + i] = (v[A[i]] & v[B[i]]) ^ 1;
    }
    // The clock edge: RAM and flip-flops take their new values.
    clock() {
      const { bus, sig, dffQ, dffD } = this.net, v = this.v, L = this.latch;
      if (v[sig.trap]) { this.trap = true; return; }
      if (v[sig.memWrite]) this.mem[this.read(bus.memAddr) & (ISA.MEM_WORDS - 1)] = this.read(bus.storeData);
      for (let i = 0; i < L.length; i++) L[i] = v[dffD[i]];
      for (let i = 0; i < L.length; i++) v[dffQ[i]] = L[i];
    }
  }

  const api = { build, GateMachine };
  if (typeof module !== 'undefined') module.exports = api; else root.Netlist = api;
})(typeof self !== 'undefined' ? self : this);
