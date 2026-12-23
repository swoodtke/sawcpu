// The compiler. With SAWC=/path/to/sawc set, the real compiler also judges every
// snippet here; without it, only Crosscut does.
const fs = require('fs'), os = require('os'), path = require('path'), { execFileSync, spawnSync } = require('child_process');
const ISA = require('../web/js/isa.js'), { compile, stopped } = require('../web/js/compile.js'), { History } = require('../web/js/emulator.js');
const SAWC = process.env.SAWC, tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'xc-')); let bad = 0;
const fail = (m) => { bad++; console.error('FAIL ' + m); };
const HEAD = '@export("screen")\nunsafe static var SCREEN: [Int; 256] = [0; 256]\nextern "C" {\n    func wait_frame() safe\n}\nfunc put(i: Int, v: Int) unsafe { SCREEN[i] = v }\n';
const ACORN = 'struct Nut { id: Int }\nextension Nut: NoCopy {\n    func deinit(&var self) { put(0, self.id) }\n}\nfunc take(n: Nut) {}\n';

function run(source, limit = 3e6) {
  const p = compile(source, 'test.saw'); if (!p.ok) return { error: p.error }; const h = new History(p.rom, p.image), screens = [];
  while (h.cycle < limit) { if (h.cpu.waiting()) { screens.push(Array.from(h.cpu.mem.subarray(0, 256), ISA.s16)); h.step(1); } else { h.step(0); if (h.cpu.trap) return { screens, stop: stopped(p, h.cpu), cycles: h.cycle }; } }
  return { screens, stop: { text: 'still running' } };
}
const sawc = (source) => { const f = path.join(tmp, 'test.saw'); fs.writeFileSync(f, source); return spawnSync(SAWC, ['typecheck', '--check', f], { encoding: 'utf8' }).status === 0 && spawnSync(SAWC, ['borrowck', '--check', f], { encoding: 'utf8' }).status === 0; };

// 1. The broad programs, against what sawc's builds of them printed.
if (SAWC) execFileSync('cc', ['-c', path.join(__dirname, '../host/dump.c'), '-o', path.join(tmp, 'dump.o')]);
for (const name of ['language', 'payloads']) {
  const file = path.join(__dirname, `saw/${name}.saw`), gold = path.join(__dirname, `golden/${name}.txt`), src = fs.readFileSync(file, 'utf8');
  if (SAWC) { execFileSync(SAWC, ['build', file, '--link-object', path.join(tmp, 'dump.o'), '-o', path.join(tmp, name)], { stdio: 'pipe' }); fs.writeFileSync(gold, execFileSync(path.join(tmp, name))); }
  const want = fs.readFileSync(gold, 'utf8').trim(), r = run(src), got = r.error ? JSON.stringify(r.error) : r.screens.map((s) => s.join(' ')).join('\n');
  if (got !== want) { const g = got.split('\n'), k = want.split('\n').findIndex((l, i) => l !== g[i]); fail(`${name}.saw differs from sawc on screen ${k + 1}\n  sawc     ${want.split('\n')[k].replace(/( 0)+$/, '')}\n  Crosscut ${(g[k] || '').replace(/( 0)+$/, '')}`); } else if (r.stop.text !== 'main returned') fail(r.stop.text); else console.log(`ok   ${name}.saw matches sawc on all ${r.screens.length} screens`);
}

// 2. Mistakes. Each must be refused, for the reason given.
const wrong = [
  ['use after move', ACORN + 'func main() { let n = Nut(id: 1); take(move n); take(move n) }', /was moved/],
  ['copying a NoCopy', ACORN + 'func main() { let n = Nut(id: 1); let m = n; take(move m) }', /NoCopy, by value/],
  ['passing a NoCopy without move', ACORN + 'func main() { let n = Nut(id: 1); take(n) }', /NoCopy, by value/],
  ['move in a loop', ACORN + 'func main() { let n = Nut(id: 1); for _ in 0..2 { take(move n) } }', /comes round again/],
  ['move out of a reference', ACORN + 'func f(n: &var Nut) { take(move n) }\nfunc main() { var n = Nut(id: 1); f(&var n) }', /only borrows/],
  ['assigning to a let', 'func main() { let n = 1; n = 2 }', /`let`/],
  ['writing through &self', 'struct P { x: Int }\nextension P { func f(&self) { self.x = 1 } }\nfunc main() { let p = P(x: 0); p.f() }', /cannot be changed/],
  ['&var method on a let', 'struct P { x: Int }\nextension P { func f(&var self) { self.x = 1 } }\nfunc main() { let p = P(x: 0); p.f() }', /cannot be changed/],
  ['two borrows, one exclusive', 'func f(a: &var Int, b: Int) { a = b }\nfunc main() { var n = 1; f(&var n, n) }', /holds it exclusively/],
  ['missing match arm', 'enum E { case A, case B }\nfunc main() { let e = E.A; match e { case A -> {} } }', /misses `B`/],
  // The spec makes this a compile error; sawc still panics at run time (SL-1030).
  ['constant index out of range', 'func main() { let a = [1, 2]; let b = a[2]; put(0, b) }', /out of range/, 'spec'],
  ['undeclared unsafe', 'func f() { SCREEN[0] = 1 }\nfunc main() { f() }', /not declared `unsafe`/],
  ['forgotten receiver', 'struct P { x: Int }\nextension P { func f() -> Int { 1 } }\nfunc main() {}', /takes a receiver/],
  ['Bool and Int', 'func main() { let a = 1; if a { put(0, 1) } }', /expected `Bool`/],
  ['mask binds looser than ==', 'func main() { let a = 1; if a & 1 == 1 { put(0, 1) } }', /`&`/],
  ['no value on a path', 'func f(a: Int) -> Int { if a > 1 { return 2 } }\nfunc main() { put(0, f(1)) }', /./],
  ['a stray semicolon', 'func main() { put(0, 1);\n }', /`;`/],
  ['an optional used as its value', 'func f(o: Int?) -> Int { o + 1 }\nfunc main() { put(0, f(1)) }', /./],
  ['None for a plain Int', 'func main() { let a: Int = None; put(0, a) }', /./],
  ['a match that forgets None', 'func f(o: Int?) -> Int { match o { case Some(k) -> k } }\nfunc main() { put(0, f(1)) }', /misses `None`/],
  ['a match that forgets part of a payload', 'enum M { case Key(k: Int?), case Quit }\nfunc f(m: M) -> Int { match m { case Key(Some(k)) -> k, case Quit -> 0 } }\nfunc main() { put(0, f(M.Quit)) }', /misses `Key\(None\)`/],
  ['a guarded arm does not count', 'func f(o: Int?) -> Int { match o { case Some(k) if k > 1 -> k, case None -> 0 } }\nfunc main() { put(0, f(1)) }', /misses/],
  ['a payload with the wrong label', 'enum M { case Key(k: Int) }\nfunc main() { let m = M.Key(j: 1); match m { case Key(k) -> put(0, k) } }', /./],
  ['using a value after a match took it apart', ACORN + 'enum S { case Full(n: Nut), case Empty }\nextension S: NoCopy {}\nfunc main() { let s = S.Full(n: Nut(id: 1)); match s { case Full(n) -> take(move n), case Empty -> {} }; match s { case _ -> {} } }', /./],
  ['an enum with a NoCopy payload and no policy', ACORN + 'enum S { case Full(n: Nut), case Empty }\nfunc main() { let s = S.Empty; match s { case _ -> {} } }', /NoCopy/],
  ['taking from a let', ACORN + 'func main() { let o: Nut? = Nut(id: 1); let n = o.take(); if let k = n { put(1, k.id) } }', /./],
  ['reading an optional that a chained call holds', ACORN + 'extension Nut { func grow(&var self, by: Int) { self.id += by } }\nfunc main() { var o: Nut? = Nut(id: 1); o?.grow(o?.id ?? 2) }', /holds the value exclusively/],
  ['two exclusive borrows inside two arguments', 'func up(n: &var Int) -> Int { n += 1; n }\nfunc add(a: Int, b: Int) -> Int { a + b }\nfunc main() { var n = 1; put(0, add(up(&var n), up(&var n))) }', /holds it exclusively/],
  ['two exclusive borrows in one sum', 'func up(n: &var Int) -> Int { n += 1; n }\nfunc main() { var n = 1; put(0, up(&var n) + up(&var n)) }', /holds it exclusively/],
  ['a method on what another argument holds', 'struct P { x: Int }\nextension P { func size(&self) -> Int { self.x } }\nfunc f(n: &var Int, k: Int) { n += k }\nfunc main() { var p = P(x: 1); f(&var p.x, p.size()) }', /holds it exclusively/],
  ['changing what another argument reads', 'struct P { x: Int }\nextension P { func up(&var self) -> Int { self.x += 1; self.x } }\nfunc see(p: &P, n: Int) -> Int { p.x + n }\nfunc main() { var p = P(x: 1); put(0, see(&p, p.up())) }', /changes what/],
  ['assigning over what the right side borrows', 'func up(n: &var Int) -> Int { n += 1; n }\nfunc main() { var n = 1; n += up(&var n); put(0, n) }', /would be lost/],
  ['two members on one line', 'struct P { x: Int }\nextension P { func a(&self) -> Int { 1 } func b(&self) -> Int { 2 } }\nfunc main() {}', /own line/],
  // The spec refuses this. sawc is being taught to.
  ['a guard that falls through', 'func f(o: Int?) -> Int { guard let k = o else { put(1, 2) }; k }\nfunc main() { put(0, f(1)) }', /has to leave/, 'spec'],
  ['shadowing with an unrelated value', 'func main() { let a = 1; for _ in 0..2 { let a = 5; put(0, a) }; put(1, a) }', /already defined/],
];
let refused = 0;
for (const [name, body, why, spec] of wrong) {
  const r = compile(HEAD + body, 'test.saw');
  if (r.ok) fail(`${name}: accepted`); else if (!why.test(r.error.message)) fail(`${name}: "${r.error.message}"`); else refused++;
  if (SAWC && !spec && sawc(HEAD + body)) fail(`${name}: sawc accepts this, so Crosscut should not refuse it`);
}
console.log(`ok   ${refused} of ${wrong.length} mistakes refused${SAWC ? ', and sawc refuses them too' : ''}`);

// 3. Panics, in sawc's words.
const stops = [
  ['func main() { var a = 32767; put(0, a); a += 1; put(0, a) }', 'integer overflow'],
  ['func f(i: Int) -> Int { let a = [1, 2, 3, 4]; a[i] }\nfunc main() { put(0, f(7)) }', 'array: index out of range: 7 (len 4)'],
  ['func f(i: Int) -> Int { let a = [1, 2, 3, 4]; a[i] }\nfunc main() { put(0, f(-1)) }', 'array: index out of range: -1 (len 4)'],
  ['func f(i: Int) -> Int { 5 / i }\nfunc main() { put(0, f(0)) }', 'division by zero'],
  ['func f(i: Int) -> Int { i * 16 }\nfunc main() { put(0, f(2048)) }', 'integer overflow'],
  ['func f(i: Int) -> Int { i * 183 }\nfunc main() { put(0, f(183)) }', 'integer overflow'],
  ['func main() { panic("out of apples") }', 'out of apples'],
  ['func f(o: Int?) -> Int { o! }\nfunc main() { put(0, f(None)) }', 'force unwrap of None'],
];
for (const [body, want] of stops) { const r = run(HEAD + body); if (r.error) fail(`${want}: ${r.error.message}`); else if (!r.stop.text.endsWith(': ' + want)) fail(`wanted "${want}", got "${r.stop.text}"`); }
console.log(`ok   ${stops.length} panics`);

// 4. Multiply and divide, against JavaScript.
{
  let s = 99, n = 0; const rnd = () => (s = (s * 48271) % 2147483647), edge = [0, 1, -1, 2, -2, 3, 7, 10, 181, 182, 255, 256, 16384, -16384, 32767, -32767, -32768], num = () => (rnd() % 3 ? edge[rnd() % edge.length] : (rnd() % 65536) - 32768), lit = (v) => (v === -32768 ? 'Int.min' : `${v}`);
  for (let k = 0; k < 1500; k++) {
    const a = num(), b = num(), op = '*/%'[k % 3], want = op === '*' ? a * b : b === 0 ? null : op === '/' ? Math.trunc(a / b) : a % b;
    const r = run(HEAD + `func f(a: Int, b: Int) -> Int { a ${op} b }\nfunc main() { put(0, f(${lit(a)}, ${lit(b)})); wait_frame() }`); n++;
    const exp = want === null ? 'division by zero' : want > 32767 || want < -32768 ? 'integer overflow' : want + 0;
    const got = r.error ? r.error.message : r.screens.length ? r.screens[0][0] : r.stop.text.replace(/^.*?: /, '');
    if (got !== exp && !(op === '%' && a === -32768 && b === -1)) { fail(`${a} ${op} ${b}: wanted ${exp}, got ${got}`); break; }
  }
  console.log(`ok   ${n} products, quotients and remainders`);
}
fs.rmSync(tmp, { recursive: true }); process.exit(bad ? 1 : 0);
