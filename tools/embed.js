// Copies saw/snake.saw into web/js/snake.js, so the page needs no fetch and also
// opens straight from disk. `--check` fails if the copy is stale.
const fs = require('fs'), path = require('path'), at = (f) => path.join(__dirname, '..', f);
const want = `// Generated from saw/snake.saw by tools/embed.js.\nself.SnakeSource = ${JSON.stringify(fs.readFileSync(at('saw/snake.saw'), 'utf8')).replace(/\\n/g, '\\n\\\n')};\n`;
if (process.argv[2] === '--check') { if (fs.readFileSync(at('web/js/snake.js'), 'utf8') !== want) { console.error('FAIL web/js/snake.js is stale: run node tools/embed.js'); process.exit(1); } console.log('ok   the page carries the tested snake.saw'); } else fs.writeFileSync(at('web/js/snake.js'), want);
