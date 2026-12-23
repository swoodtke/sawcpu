// A key script: how many frames, then the key held in each. Run 3 plays badly on
// purpose (tight circles), so the snake bites itself and games end.
const run = +process.argv[2], n = +process.argv[3]; let s = run * 7919; const rnd = (k) => ((s = (s * 48271) % 2147483647) % k);
const out = []; let key = 0, hold = 0;
if (run === 4) {
  // The page's demo player, chasing apples, so the snake gets long.
  const fs = require('fs'), path = require('path'), { compile } = require('../web/js/compile.js'), { History } = require('../web/js/emulator.js'), { choose } = require('../web/js/player.js');
  const p = compile(fs.readFileSync(path.join(__dirname, '../saw/snake.saw'), 'utf8'), 'snake.saw'), h = new History(p.rom, p.image);
  while (out.length < n) { while (h.step(0)); const k = choose(h.cpu.mem); out.push(k); h.press(k); h.step(1); }
} else for (let i = 0; i < n; i++) { if (hold-- <= 0) { key = 1 + rnd(4); hold = run === 3 ? 6 + rnd(6) : 10 + rnd(90); } out.push(key); }
console.log(n + '\n' + out.join(' '));
