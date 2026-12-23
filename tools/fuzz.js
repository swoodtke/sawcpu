// Random programs full of owned values, optionals and payloads, built by sawc
// and by Crosscut. Both must draw the same numbers, so every value has to end at
// the same moment.   SAWC=/path/to/sawc node tools/fuzz.js [programs] [seed]
const fs = require('fs'), os = require('os'), path = require('path'), { execFileSync, execFile } = require('child_process');
const ISA = require('../web/js/isa.js'), { compile, stopped } = require('../web/js/compile.js'), { History } = require('../web/js/emulator.js');
const SAWC = process.env.SAWC || 'sawc', N = +(process.argv[2] || 100), tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'xf-'));
let s = +(process.argv[3] || 1) * 7919 + 13; const rnd = (n) => (s = (s * 48271) % 2147483647) % n, pick = (a) => a[rnd(a.length)];
const HEAD = `@export("screen")
unsafe static var SCREEN: [Int; 256] = [0; 256]
extern "C" {
    func wait_frame() safe
}
unsafe static var NEXT: Int = 0
func put(v: Int) unsafe { SCREEN[NEXT & 255] = v; NEXT += 1 }
struct Res { id: Int }
extension Res: NoCopy {
    func deinit(&var self) { put(1000 + self.id) }
}
extension Res {
    func twice(&self) -> Int { self.id * 2 }
    func bump(&var self, by: Int) { self.id += by }
}
enum Slot { case Full(r: Res), case Two(a: Res, b: Res), case Empty }
extension Slot: NoCopy {}
enum Msg { case Quit, case Move(x: Int, y: Int), case Key(k: Int?) }
struct Shelf { item: Res?, n: Int?, slot: Slot }
extension Shelf: NoCopy {}
func make(id: Int) -> Res { put(id); Res(id: id) }
func eat(r: Res) { put(500 + r.id) }
func see(r: &Res) -> Int { r.id }
func maybe(n: Int) -> Res? { if n % 3 == 0 { None } else { make(n) } }
func fill(n: Int) -> Slot { match n % 3 { case 0 -> Slot.Empty, case 1 -> Slot.Full(r: make(n)), case _ -> Slot.Two(a: make(n), b: make(n + 1)) } }
func note(n: Int) -> Msg { match n % 3 { case 0 -> Msg.Quit, case 1 -> Msg.Move(x: n, y: 2), case _ -> Msg.Key(k: if n % 2 == 0 { n } else { None }) } }
`;

function body() {
  let names = 0, budget = 9 + rnd(8); const fresh = (p) => `${p}${names++}`, lit = () => `${1 + rnd(9)}`, out = [];
  // scope: a stack of frames; each variable has a type, whether it may be moved, and its state
  let vars = []; const usable = (t, f) => vars.filter((v) => v.t === t && v.st === 'ok' && (!f || f(v)));
  const line = (d, x) => out.push('    '.repeat(d) + x), own = (v) => !v.lent && !v.far && !v.held, loose = (v) => v.mut && !v.held;
  const int = (k = 2) => {
    const c = [lit]; if (k) {
      for (const v of usable('Int')) c.push(() => v.n); for (const v of usable('Res')) c.push(() => `${v.n}.id`, () => `see(&${v.n})`, () => `${v.n}.twice()`);
      for (const v of usable('Int?')) c.push(() => `(${v.n} ?? ${int(k - 1)})`); for (const v of usable('Res?')) c.push(() => `(${v.n}?.id ?? ${int(k - 1)})`, () => `(${v.n}?.twice() ?? ${int(k - 1)})`);
      for (const v of usable('Shelf')) c.push(() => `(${v.n}.n ?? ${int(k - 1)})`, () => `(${v.n}.item?.id ?? ${int(k - 1)})`);
      if (!rnd(3)) c.push(() => `make(${lit()}).id`, () => `(maybe(${lit()})?.id ?? ${int(k - 1)})`); c.push(() => `(${int(k - 1)} + ${int(k - 1)})`);
    } return pick(c)();
  };
  const bool = () => { const c = [() => `${int(1)} ${pick(['<', '>', '==', '!='])} ${int(1)}`]; for (const v of [...usable('Int?'), ...usable('Res?')]) c.push(() => `${v.n}.is_some()`, () => `${v.n} == None`); if (!rnd(3)) c.push(() => `${bool()} && ${bool()}`, () => `(${bool()} || ${bool()})`); return pick(c)(); };
  const gone = (v) => { v.st = 'gone'; return v.n; };
  const make = { Int: () => int(), 'Int?': () => pick([() => 'None', () => int(1), () => { const v = pick([...usable('Int?'), { n: 'None' }]); return v.n; }])(),
    Msg: () => pick([() => 'Msg.Quit', () => `Msg.Move(x: ${int(1)}, y: ${int(1)})`, () => `Msg.Key(k: ${make['Int?']()})`, () => `note(${int(1)})`])(),
    Res: () => { const c = [() => `make(${int(1)})`]; for (const v of usable('Res', own)) c.push(() => `move ${gone(v)}`); return pick(c)(); },
    'Res?': () => { const c = [() => 'None', () => make.Res(), () => `maybe(${int(1)})`]; for (const v of usable('Res?', own)) c.push(() => `move ${gone(v)}`); for (const v of usable('Res?', loose)) c.push(() => `${v.n}.take()`); for (const v of usable('Shelf', loose)) c.push(() => `${v.n}.item.take()`); return pick(c)(); },
    Slot: () => { const c = [() => 'Slot.Empty', () => `Slot.Full(r: ${make.Res()})`, () => `Slot.Two(a: ${make.Res()}, b: ${make.Res()})`, () => `fill(${int(1)})`]; for (const v of usable('Slot', own)) c.push(() => `move ${gone(v)}`); return pick(c)(); },
    Shelf: () => { const c = [() => `Shelf(item: ${make['Res?']()}, n: ${make['Int?']()}, slot: ${make.Slot()})`]; for (const v of usable('Shelf', own)) c.push(() => `move ${gone(v)}`); return pick(c)(); } };
  const inner = (d, more, fn, opt = {}) => {                // one path: what it does to outer variables is handed back
    const before = vars.map((v) => ({ v, st: v.st, held: v.held, far: v.far })), n = vars.length; vars.push(...more); if (opt.loop) for (const { v } of before) v.far = true; if (opt.hold) opt.hold.held = true;
    const left = block(d, fn); const after = vars.slice(0, n).map((v) => v.st); vars.length = n; before.forEach(({ v, st, held, far }) => { v.st = st; v.held = held; v.far = far; }); return left ? null : after;
  };
  const join = (paths) => { const live = paths.filter(Boolean); if (!live.length) return true; vars.forEach((v, i) => { const st = live.map((p) => p[i]); v.st = st.every((x) => x === 'ok') ? 'ok' : st.every((x) => x === 'gone') ? 'gone' : 'maybe'; }); return false; };
  let loops = 0;
  function block(d, fn) { if (fn) fn(d); const n = 1 + rnd(3); for (let i = 0; i < n && budget > 0; i++) if (statement(d)) return true; return false; }
  const V = (t, n, o = {}) => ({ t, n, st: 'ok', mut: false, ...o });
  function arms(d, head, list) { line(d, head); const ps = []; list.forEach(([pat, vs, opt], i) => { line(d + 1, `case ${pat} -> {`); ps.push(inner(d + 2, vs, null, opt)); line(d + 1, `}${i < list.length - 1 ? ',' : ''}`); }); line(d, '}'); return join(ps); }
  function statement(d) {
    budget--; const c = [], add = (w, f) => { for (let i = 0; i < w; i++) c.push(f); };
    add(4, () => { const t = pick(['Res', 'Res?', 'Slot', 'Shelf', 'Int?', 'Msg', 'Int']), m = !!rnd(2), e = make[t](), n = fresh('v'); line(d, `${m ? 'var' : 'let'} ${n}: ${t} = ${e}`); vars.push(V(t, n, { mut: m })); });
    add(2, () => line(d, `put(${int()})`));
    add(2, () => { const vs = vars.filter((v) => v.mut && !v.held && !v.lent && v.t !== 'Int'); if (!vs.length) return line(d, `put(${int()})`); const v = pick(vs), was = v.st; let e = make[v.t](); if (v.st !== was && v.far) e = make[v.t](); line(d, `${v.n} = ${e}`); v.st = 'ok'; });
    add(2, () => { const vs = usable('Res', own); if (vs.length) line(d, `eat(move ${gone(pick(vs))})`); else line(d, `eat(${make.Res()})`); });
    for (const v of usable('Shelf', loose)) add(1, () => pick([() => line(d, `${v.n}.item = ${make['Res?']()}`), () => line(d, `${v.n}.n = ${make['Int?']()}`), () => line(d, `${v.n}.slot = ${make.Slot()}`), () => line(d, `${v.n}.item?.bump(${int(1)})`), () => line(d, `${v.n}.item?.id += ${int(1)}`), () => line(d, `${v.n}.item.take()`)])());
    if (d < 5) {
      add(2, () => { line(d, `if ${bool()} {`); const a = inner(d + 1, []); if (rnd(2)) { line(d, '} else {'); const b = inner(d + 1, []); line(d, '}'); return join([a, b]); } line(d, '}'); return join([a, vars.map((v) => v.st)]); });
      const iflet = (e, more, opt) => { const n = fresh('p'); line(d, `if let ${n} = ${e} {`); const base = vars.map((v) => v.st), a = inner(d + 1, [{ ...more, n }], null, opt); let b = base; if (rnd(2)) { line(d, '} else {'); b = inner(d + 1, []); } line(d, '}'); return join([a, b]); };
      for (const v of usable('Res?')) { add(1, () => iflet(v.n, V('Res', '', { lent: true }), { hold: v })); if (own(v)) add(1, () => { gone(v); return iflet(`move ${v.n}`, V('Res', '')); }); if (loose(v)) add(1, () => iflet(`${v.n}.take()`, V('Res', ''))); }
      add(1, () => iflet(`maybe(${int(1)})`, V('Res', ''))); for (const v of usable('Int?')) add(1, () => iflet(v.n, V('Int', '')));
      for (const v of usable('Shelf')) { add(1, () => iflet(`${v.n}.item`, V('Res', '', { lent: true }), { hold: v })); }
      const slot = (e, lent, hold) => { const a = fresh('q'), b = fresh('q'), r = fresh('q'), o = { hold }, L = { lent }; return arms(d, `match ${e} {`, pick([() => [[`Full(${r})`, [V('Res', r, L)], o], [`Two(${a}, ${b})`, [V('Res', a, L), V('Res', b, L)], o], ['Empty', [], o]], () => [[`Two(_, ${b})`, [V('Res', b, L)], o], ['Full(_)', [], o], ['_', [], o]], () => [[`Two(${a}, _)`, [V('Res', a, L)], o], ['_', [], o]], () => [[`Full(${r}) if ${r}.id > 4`, [V('Res', r, L)], o], [`Full(${r})`, [V('Res', r, L)], o], [`${a}`, [V('Slot', a, L)], o]]])()); };
      for (const v of usable('Slot')) if (own(v)) add(2, () => { gone(v); return slot(v.n, false); }); for (const v of usable('Shelf')) add(1, () => slot(`${v.n}.slot`, true, v)); add(1, () => slot(`fill(${int(1)})`, false));
      add(1, () => { const x = fresh('q'), y = fresh('q'), k = fresh('q'), e = pick([...usable('Msg').map((v) => v.n), `note(${int(1)})`]); return arms(d, `match ${e} {`, [[`Move(${x}, ${y})`, [V('Int', x), V('Int', y)]], [`Key(Some(${k}))`, [V('Int', k)]], ['_', []]]); });
      if (loops < 2) add(1, () => { const i = fresh('i'); loops++; line(d, `for ${i} in 0..${1 + rnd(3)} {`); const a = inner(d + 1, [V('Int', i)], null, { loop: true }); line(d, '}'); loops--; });
      if (loops < 2 && !vars.some((v) => v.held)) for (const v of usable('Shelf', loose).filter((x) => !x.far)) add(1, () => { const n = fresh('w'); loops++; line(d, `while let ${n} = ${v.n}.item.take() {`); inner(d + 1, [V('Res', n)], null, { loop: true, hold: v }); line(d, '}'); loops--; });
      if (loops && !rnd(4)) add(1, () => { line(d, `if ${bool()} { ${pick(['break', 'continue'])} }`); });
      if (!rnd(3)) add(1, () => { line(d, `if ${bool()} { return ${int(1)} }`); }); if (!rnd(3)) add(1, () => { const n = fresh('g'); line(d, `guard let ${n} = maybe(${int(1)}) else { return ${int(1)} }`); vars.push(V('Res', n)); });
    }
    return pick(c)() === true;
  }
  vars.push(V('Res', 'a'), V('Int', 'n'), V('Slot', 'z')); while (budget > 0) if (statement(1)) break; const all = out.join('\n'); return `func t#(a: Res, n: Int, z: Slot) -> Int {\n${all}\n    ${/\S/.test(all) && vars.length ? int(1) : '0'}\n}\n`;
}

const program = (fs_) => HEAD + fs_.map((b, i) => b.replace('t#', `t${i}`)).join('') + `func main() unsafe {\n${fs_.map((_, i) => [1, 2, 5].map((k) => `    put(t${i}(make(${k * 7}), ${k}, fill(${k + i})))`).join('\n') + '\n    wait_frame(); NEXT = 0').join('\n')}\n}\n`;
function ours(src) { const p = compile(src, 'f.saw'); if (!p.ok) return { refused: `line ${p.error.line}: ${p.error.message}`, text: src.split('\n')[p.error.line - 1] }; const h = new History(p.rom, p.image), sc = []; while (h.cycle < 4e6) { if (h.cpu.waiting()) { sc.push(Array.from(h.cpu.mem.subarray(0, 256), ISA.s16).join(' ')); h.step(1); } else { h.step(0); if (h.cpu.trap) break; } } const st = stopped(p, h.cpu); return { screens: sc, err: st.end ? '' : st.text.replace(/^.*?: /, '') }; }
const real = (src, id) => new Promise((ok) => { const f = path.join(tmp, id); fs.writeFileSync(f + '.saw', src); execFile(SAWC, ['build', f + '.saw', '--link-object', path.join(tmp, 'dump.o'), '-o', f], { maxBuffer: 1e8 }, (e, a, b) => { if (e) return ok({ refused: (a + b).replace(/\x1b\[[0-9;]*m/g, '').replace(/\/\S*\.saw/g, '').trim().split('\n').pop() }); execFile(f, { maxBuffer: 1e8, timeout: 20000 }, (e2, x, y) => { ok({ screens: x.trim() ? x.trim().split('\n') : [], err: y.trim().split('\n').pop().replace(/^panic at .*?: /, '').replace(/^.*?: /, '') }); fs.rmSync(f, { force: true }); }); }); });
(async () => {
  execFileSync('cc', ['-c', path.join(__dirname, '../host/dump.c'), '-o', path.join(tmp, 'dump.o')]); const count = { same: 0, both: 0, stricter: 0, looser: 0, wrong: 0 }, notes = {}; let next = 0;
  const judge = async (fns, id) => {
    const src = program(fns), a = await real(src, id); let b; try { b = ours(src); } catch (e) { b = { crash: e.stack.split('\n').slice(0, 3).join(' ') }; }
    if (!b.crash && !a.refused && !b.refused && a.screens.join('/') === b.screens.join('/') && !a.err === !b.err) { count.same += fns.length; return; }
    if (fns.length > 1) { for (let i = 0; i < fns.length; i++) await judge([fns[i]], `${id}-${i}`); return; }
    if (a.refused && b.refused) { count.both++; return; }
    const kind = b.crash || (!a.refused && !b.refused) ? 'wrong' : a.refused ? 'looser' : 'stricter'; count[kind]++; const why = b.crash || (kind === 'looser' ? a.refused.slice(0, 160) : b.refused ? b.refused.replace(/`[^`]*`/g, '`…`').replace(/line \d+: /, '') : 'different screens'), k = `${kind}: ${why}`; (notes[k] = notes[k] || []).push(id); fs.writeFileSync(path.join(process.env.KEEP || tmp, `${kind}-${id}.saw`), src);
  };
  const work = async () => { while (next < N) { const id = `f${next++}`; await judge(jobs[+id.slice(1)], id); } }; const jobs = Array.from({ length: N }, () => Array.from({ length: 5 }, body));
  await Promise.all(Array.from({ length: 8 }, work)); console.log(`${count.same} of ${N * 5} functions behave the same; both refuse ${count.both}; only Crosscut refuses ${count.stricter}; only sawc refuses ${count.looser}; different ${count.wrong}`);
  for (const [k, v] of Object.entries(notes).sort((x, y) => y[1].length - x[1].length).slice(0, 14)) console.log(`${String(v.length).padStart(4)}  ${k}  (${v.slice(0, 3).join(', ')})`); if (!process.env.KEEP) fs.rmSync(tmp, { recursive: true }); process.exit(count.wrong ? 1 : 0);
})();
