// Gates against emulator: random instructions with random registers, then every
// ALU function at the values most likely to break it.
const ISA = require('../web/js/isa.js'), { build, GateMachine } = require('../web/js/netlist.js'), { Cpu } = require('../web/js/emulator.js');
const net = build(); let seed = 12345; const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) >>> 8;
const edges = [0, 1, 2, 15, 16, 255, 0x7fff, 0x8000, 0x8001, 0xffff, 0xfffe];
const rom = new Uint32Array(65536), mem = new Uint16Array(ISA.MEM_WORDS), g = new GateMachine(net, rom, mem), c = new Cpu(rom);
let n = 0, traps = 0;
function check(word, regs, pc, tick) {
  rom[pc] = word; const at = rnd() & 2047; mem[at] = c.mem[at] = rnd() & 0xffff;
  c.regs.set(regs); c.regs[0] = 0; c.pc = pc; c.trap = false; g.load(pc, c.regs); g.tick = tick;
  g.settle(); g.clock(); c.step(tick); n++;
  const bad = [];
  if (g.trap !== c.trap) bad.push(`trap gates ${g.trap} emulator ${c.trap}`);
  if (g.read(net.bus.pc) !== c.pc) bad.push(`pc gates ${g.read(net.bus.pc)} emulator ${c.pc}`);
  for (let r = 1; r < 16; r++) { const x = g.read(net.bus.regs[r]); if (x !== c.regs[r]) bad.push(`${ISA.REG[r]} gates ${x} emulator ${c.regs[r]}`); }
  if (c.fx.mem >= 0 && !c.trap && mem[c.fx.mem] !== c.mem[c.fx.mem]) bad.push(`mem[${c.fx.mem}]`);
  if (c.trap) traps++;
  if (bad.length) { console.error(`FAIL ${ISA.disasm(word)} (${word.toString(16)}) regs ${[...regs]}: ${bad.join('; ')}`); process.exit(1); }
}
const val = () => (rnd() & 1 ? edges[rnd() % edges.length] : rnd() & 0xffff);
for (let fn = 0; fn < 15; fn++) for (const a of edges) for (const b of edges) {
  const regs = new Uint16Array(16); regs[1] = a; regs[2] = b;
  check(ISA.enc(0, fn, fn === 14 ? 0 : 3, 1, 2), regs, 7, 1); check(ISA.enc(1, fn, fn === 14 ? 0 : 3, 1, b), regs, 7, 1);
  if (fn < 6) check(ISA.enc(4, fn, 2, 1, 900), regs, 7, 1);
}
for (let i = 0; i < 60000; i++) {
  const op = rnd() % 9, fn = op === 4 ? rnd() % 6 : op < 2 ? rnd() % 15 : 0, regs = new Uint16Array(16).map(val);
  check(ISA.enc(op, fn, op < 2 && fn === 14 ? 0 : rnd() & 15, rnd() & 15, val()), regs, rnd() & 0xffff, rnd() & 1);
}
// Read the RAM back whole: nothing may have been written anywhere else.
for (let i = 0; i < mem.length; i++) if (mem[i] !== c.mem[i]) { console.error('FAIL ram differs at', i); process.exit(1); }
console.log(`ok   gates agree with the emulator on ${n.toLocaleString()} instructions (${traps.toLocaleString()} trapped)`);
