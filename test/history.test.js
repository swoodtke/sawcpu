// Rewinding, against a plain recording of everything that happened.
const fs = require('fs'), path = require('path'), ISA = require('../web/js/isa.js'), { compile } = require('../web/js/compile.js'), { History } = require('../web/js/emulator.js'), { choose } = require('../web/js/player.js');
const p = compile(fs.readFileSync(path.join(__dirname, '../saw/snake.saw'), 'utf8'), 'snake.saw'), h = new History(p.rom, p.image), log = []; let n = 0;
const fail = (m) => { console.error('FAIL ' + m); process.exit(1); }, eq = (a, b, m) => { if (a !== b) fail(`${m}: ${a}, wanted ${b}`); };
while (h.cycle < 30000) { if (h.cpu.waiting()) h.press(choose(h.cpu.mem)); const c = h.cpu, pc = c.pc, regs = c.regs.slice(), sum = c.mem.reduce((s, v, i) => (s * 31 + v * (i + 1)) | 0, 7); h.step(1); log.push({ pc, regs, sum, reg: c.fx.reg, mem: c.fx.mem }); }
const probe = [0, 1, 4095, 4096, 4097, 8191, 8192, 12288, 28671, 28672, 29999]; for (let i = 0; i < 400; i++) probe.push((i * 7919) % 30000);
const lastReg = (r, k) => { for (let i = k - 1; i >= 0; i--) if (log[i].reg === r) return i; return -1; }, lastMem = (a, k) => { for (let i = k - 1; i >= 0; i--) if (log[i].mem === a) return i; return -1; };
for (const k of probe) {
  const s = h.at(k, true), w = log[k]; eq(s.pc, w.pc, `pc at ${k}`); for (let r = 1; r < 16; r++) { eq(s.regs[r], w.regs[r], `${ISA.REG[r]} at ${k}`); if (k % 5 === 0) eq(s.regW[r], lastReg(r, k), `writer of ${ISA.REG[r]} before ${k}`); }
  eq(s.mem.reduce((q, v, i) => (q * 31 + v * (i + 1)) | 0, 7), w.sum, `memory at ${k}`); const a = (k * 13) % 256; eq(s.memW[a], lastMem(a, k), `writer of word ${a} before ${k}`);
  const line = p.code[w.pc].line, other = (pc) => p.code[pc].line !== line; let f = -1, b = -1; for (let i = k + 1; i < log.length; i++) if (other(log[i].pc)) { f = i; break; } for (let i = k - 1; i >= 0; i--) if (other(log[i].pc)) { b = i; break; } eq(h.find(k, 1, other), f, `next line after ${k}`); eq(h.find(k, -1, other), b, `line before ${k}`); n++;
  const rare = p.functions.find((x) => x.name === 'Snake.eat').start, far = (pc) => pc === rare; let ff = -1, bb = -1; for (let i = k + 1; i < log.length; i++) if (log[i].pc === rare) { ff = i; break; } for (let i = k - 1; i >= 0; i--) if (log[i].pc === rare) { bb = i; break; } eq(h.find(k, 1, far), ff, `next apple after ${k}`); eq(h.find(k, -1, far), bb, `apple before ${k}`);
}
console.log(`ok   ${n} moments rewound exactly: state, last writers, and searches both ways`);
