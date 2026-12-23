// The same Snake, built by the real sawc and run on a Mac, and built by
// Crosscut and run on simulated gates. Every frame must match.
const fs = require('fs'), path = require('path'), ISA = require('../web/js/isa.js'), { compile } = require('../web/js/compile.js'), { build, GateMachine } = require('../web/js/netlist.js'), { History } = require('../web/js/emulator.js');
const here = (f) => path.join(__dirname, f), p = compile(fs.readFileSync(here('../saw/snake.saw'), 'utf8'), 'snake.saw');
if (!p.ok) { console.error('FAIL', p.error); process.exit(1); }
const net = build(); let total = 0, frames = 0, apples = 0, deaths = 0;
for (const run of [1, 2, 3, 4]) {
  const [n, ...keys] = fs.readFileSync(here(`golden/snake${run}.keys`), 'utf8').trim().split(/\s+/).map(Number), want = new Map(fs.readFileSync(here(`golden/snake${run}.frames`), 'utf8').trim().split('\n').map((l) => l.split(' ')).map(([f, s]) => [+f, s]));
  const mem = new Uint16Array(ISA.MEM_WORDS), g = new GateMachine(net, p.rom, mem), h = new History(p.rom, p.image); for (const [a, v] of p.image) mem[a] = v; g.load(0, new Uint16Array(16));
  let expected = null, frame = 0;
  while (frame <= n) {
    while (!h.cpu.waiting()) {
      g.tick = 1; g.settle(); const pc = g.read(net.bus.pc), before = h.cpu.pc; g.clock(); h.step(0); total++;
      if (h.cpu.trap || g.trap) { console.error(`FAIL run ${run} stopped at @${before.toString(16)} line ${p.code[before].line}`); process.exit(1); }
      if (pc !== before || g.read(net.bus.pc) !== h.cpu.pc) { console.error(`FAIL run ${run}: gates and emulator part at cycle ${h.cycle}`); process.exit(1); }
      const x = p.code[before]; if (x.fn === 'Snake.eat' && before === p.functions.find((f) => f.name === 'Snake.eat').start) apples++; if (x.callee === 'play') deaths++;
    }
    if (want.has(frame)) expected = want.get(frame);
    const got = Array.from(mem.subarray(0, 256), (v) => String.fromCharCode(48 + v)).join('');
    if (got !== expected) { console.error(`FAIL run ${run} frame ${frame}\nsawc     ${expected}\ncrosscut ${got}`); process.exit(1); }
    for (let i = 0; i < mem.length; i++) if (mem[i] !== h.cpu.mem[i]) { console.error(`FAIL run ${run}: RAM differs at ${i}`); process.exit(1); }
    const key = keys[frame] || 0; h.press(key); mem[ISA.KEYS] = key; g.tick = 1; g.settle(); g.clock(); h.step(1); total++; frame++; frames++;
  }
}
console.log(`ok   ${frames.toLocaleString()} frames match sawc; gates matched the emulator for all ${total.toLocaleString()} cycles (${apples} apples eaten, ${deaths} games)`);
