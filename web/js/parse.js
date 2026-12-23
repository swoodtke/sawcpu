// Lexer and parser for the subset of Saw that Crosscut compiles. The grammar
// follows GRAMMAR.md: newlines separate statements except inside ( ) and [ ],
// and the bitwise operators sit below comparison.
(function (root) {
  class SawError extends Error {
    constructor(message, node, help) { super(message); this.at = node ? (node.span ? node.span[0] : node.start) : 0; this.end = node ? (node.span ? node.span[1] : node.end) : 0; this.help = help; this.file = node && node.file; }
  }
  const KEYWORDS = new Set(['let', 'var', 'func', 'struct', 'enum', 'extension', 'static', 'if', 'else', 'while', 'for', 'in', 'match', 'case', 'return', 'break', 'continue', 'move', 'as', 'not', 'true', 'false', 'unsafe', 'extern', 'public', 'self', 'init', 'import', 'guard', 'try', 'trait', 'borrow', 'lend']);
  const PUNCT = ['..=', '<<=', '>>=', '&+', '&-', '&*', '->', '..', '==', '!=', '<=', '>=', '<<', '>>', '&&', '||', '??', '?.', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '+', '-', '*', '/', '%', '&', '|', '^', '~', '=', '<', '>', '(', ')', '[', ']', '{', '}', ',', ':', ';', '.', '@', '!', '?', '#'];

  function lex(src, file) {
    const toks = [], nest = []; let i = 0;
    const push = (kind, text, start, end, value) => toks.push({ kind, text, start, end, value, file });
    while (i < src.length) {
      const c = src[i];
      if (c === '\n') { if (nest[nest.length - 1] !== '(' && toks.length && toks[toks.length - 1].kind !== 'nl') push('nl', '\n', i, i + 1); i++; continue; }
      if (c === ' ' || c === '\t' || c === '\r') { i++; continue; }
      if (c === '/' && src[i + 1] === '/') { while (i < src.length && src[i] !== '\n') i++; continue; }
      const start = i;
      if (/[0-9]/.test(c)) {
        const m = /^(0x[0-9a-fA-F_]+|0b[01_]+|[0-9][0-9_]*)/.exec(src.slice(i, i + 80))[0];
        i += m.length;
        if (/[a-zA-Z]/.test(src[i] || '') || (src[i] === '.' && /[0-9]/.test(src[i + 1] || ''))) throw new SawError('Crosscut reads plain integers only: no suffixes and no floats', { start, end: i + 1, file });
        push('int', m, start, i, Number(m.replace(/_/g, ''))); continue;
      }
      if (/[A-Za-z_]/.test(c)) { while (/[A-Za-z0-9_]/.test(src[i] || '')) i++; const t = src.slice(start, i); push(KEYWORDS.has(t) ? t : 'name', t, start, i); continue; }
      if (c === '"') {
        i++; let s = '';
        while (src[i] !== '"') { if (i >= src.length || src[i] === '\n') throw new SawError('this string is not closed', { start, end: i, file }); if (src[i] === '\\') { s += src[i + 1]; i += 2; } else s += src[i++]; }
        i++; push('string', src.slice(start, i), start, i, s); continue;
      }
      const p = PUNCT.find((q) => src.startsWith(q, i));
      if (!p) throw new SawError(`unexpected character \`${c}\``, { start, end: i + 1, file });
      i += p.length;
      if (p === '(' || p === '[') nest.push('('); else if (p === '{') nest.push('{'); else if (p === ')' || p === ']' || p === '}') nest.pop();
      push(p, p, start, i);
    }
    push('nl', '\n', src.length, src.length); push('eof', 'end of file', src.length, src.length);
    return toks;
  }

  const TIERS = [['*', '/', '%', '&*'], ['+', '-', '&+', '&-'], ['<<', '>>'], ['..', '..='], ['==', '!=', '<', '>', '<=', '>='], ['&'], ['^'], ['|'], ['&&'], ['||'], ['??']];
  const TIER = {}; TIERS.forEach((ops, i) => ops.forEach((o) => { TIER[o] = i; }));

  function parse(src, file) {
    const toks = lex(src, file); let p = 0;
    const peek = () => toks[p], next = () => toks[p++], is = (k) => toks[p].kind === k;
    const eat = (k) => (is(k) ? next() : null);
    const show = (t) => (t.kind === 'nl' ? 'the end of the line' : t.kind === 'eof' ? 'the end of the file' : `\`${t.text}\``);
    const want = (k, what) => { if (is(k)) return next(); throw new SawError(`expected ${what || '`' + k + '`'}, found ${show(peek())}`, peek()); };
    const nls = () => { while (is('nl')) p++; };
    const node = (kind, start, rest) => ({ kind, file, span: [start, toks[p - 1].end], ...rest });
    const start = () => peek().start;

    function type() {
      const s = start();
      if (eat('&')) { const mut = !!eat('var'); return node('ref', s, { mut, to: type() }); }
      if (eat('[')) { const elem = type(); want(';'); const count = expr(); want(']'); return marks(node('array', s, { elem, count }), s); }
      const n = want('name', 'a type'); let t;
      if (n.text === 'Optional' && eat('<')) { t = node('optional', s, { of: type() }); want('>'); }
      else if (is('<')) throw new SawError(`Crosscut has no generics yet: \`${n.text}<\``, peek());
      else t = node('named', s, { name: n.text });
      return marks(t, s);
    }
    // Each `?` is one more layer of optional, and `??` is two.
    function marks(t, s) { while (is('?') || is('??')) { const two = next().kind === '??'; t = node('optional', s, { of: t }); if (two) t = node('optional', s, { of: t }); } return t; }

    function expr(min = 10) {
      if (min < 0) return cast();
      const s = start(); let left = expr(min - 1);
      while (TIER[peek().kind] === min) {
        const op = next(); nls();
        if (min === 10) return node('coalesce', s, { left, right: expr(10) });   // `a ?? b ?? 0` groups to the right
        const right = expr(min - 1);
        left = node('binary', s, { op: op.kind, left, right });
        if ((min === 4 || min === 3) && TIER[peek().kind] === min) throw new SawError(`\`${op.text}\` does not chain; add parentheses`, peek());
      }
      return left;
    }
    function cast() { const s = start(); let e = prefix(); while (eat('as')) e = node('cast', s, { value: e, type: type() }); return e; }
    function prefix() {
      const s = start();
      for (const k of ['-', '~', 'not']) if (eat(k)) return node('unary', s, { op: k, value: prefix() });
      if (eat('&')) { const mut = !!eat('var'); return node('borrow', s, { mut, value: prefix() }); }
      if (eat('move')) return node('move', s, { value: prefix() });
      return postfix();
    }
    function args() {
      const out = [];
      while (!is(')')) {
        const s = start(); let label = null;
        if ((is('name') || is('self')) && toks[p + 1].kind === ':') { label = next().text; next(); }
        const value = expr(); out.push({ label, value, span: [s, value.span[1]], file });
        if (!eat(',')) break;
      }
      want(')'); return out;
    }
    // `a?.b.c` is a chain: a base, and a tail that reads from the hole the base's
    // payload fills. The tail runs on to the next `!`, `[` or the end.
    const postfix = () => { const s = start(); return hops(primary(), s, false); };
    function hops(e, s, inChain) {
      for (;;) {
        if (eat('(')) e = node('call', s, { callee: e, args: args() });
        else if (inChain && (is('[') || is('!'))) return e;
        else if (eat('[')) { const index = expr(); want(']'); e = node('index', s, { base: e, index }); }
        else if (eat('.')) { const n = is('init') ? next() : want('name', 'a field or method name'); e = node('member', s, { base: e, name: n.text, nameSpan: [n.start, n.end] }); }
        else if (eat('!')) e = node('force', s, { value: e });
        else if (eat('?.')) { const n = want('name', 'a field or method name'), hole = node('hole', s); e = node('chain', s, { base: e, hole, tail: hops(node('member', s, { base: hole, name: n.text, nameSpan: [n.start, n.end] }), s, true) }); if (inChain) return e; }
        else return e;
      }
    }
    function primary() {
      const s = start(), t = peek();
      switch (t.kind) {
        case 'int': next(); return node('int', s, { value: t.value });
        case 'string': next(); return node('string', s, { value: t.value });
        case 'true': case 'false': next(); return node('bool', s, { value: t.kind === 'true' });
        case 'name': case 'self': next(); return node('name', s, { name: t.text });
        case '(': { next(); const e = expr(); want(')'); return node('paren', s, { value: e }); }
        case '[': {
          next(); const first = expr();
          if (eat(';')) { const count = expr(); want(']'); return node('repeat', s, { value: first, count }); }
          const items = [first]; while (eat(',')) { if (is(']')) break; items.push(expr()); }
          want(']'); return node('list', s, { items });
        }
        case 'if': return ifExpr();
        case 'match': return matchExpr();
      }
      if (t.kind === '.') throw new SawError('Crosscut has no `.Case` shorthand yet: name the enum too, as in `Heading.Up`', t);
      throw new SawError(`expected an expression, found ${show(t)}`, t);
    }
    // `let x = value` in the head of an `if`, `while` or `guard`.
    function binding() {
      const s = start(), mut = next().kind === 'var'; if (is('(')) throw new SawError('Crosscut has no tuples', peek());
      const n = want('name', 'a name'); want('='); return node('bind', s, { mut, name: n.text, nameSpan: [n.start, n.end], value: expr() });
    }
    const head = () => (is('let') || is('var') ? { cond: null, bind: binding() } : { cond: expr(), bind: null });
    function ifExpr() {
      const s = start(); want('if'); const h = head(), then = block(); let other = null;
      const back = p; nls();
      if (eat('else')) other = is('if') ? (() => { const a = start(), e = ifExpr(); return node('block', a, { body: [e], close: e.span }); })() : block();
      else p = back;
      return node('if', s, { ...h, then, other });
    }
    function matchExpr() {
      const s = start(); want('match'); const subject = expr(); want('{'); nls(); const arms = [];
      while (!is('}')) {
        const a = start(); want('case'); const pattern = pat(); const guard = eat('if') ? expr() : null; want('->'); nls();
        const body = is('{') ? block() : (() => { const b = start(), e = statement(); return node('block', b, { body: [e], close: e.span }); })();
        arms.push({ pattern, guard, body, span: [a, toks[p - 1].end], file }); eat(','); nls();
      }
      want('}'); return node('match', s, { subject, arms });
    }
    function pat(inner) {
      const s = start();
      if (inner && eat('var')) return node('case', s, { name: want('name', 'a name').text, args: null, mut: true });
      if (is('(')) throw new SawError('Crosscut has no tuples', peek());
      if (is('name')) {
        const n = next().text; if (is('.')) throw new SawError('a pattern names a case on its own: write `case Up`, not `case Heading.Up`', peek()); if (n === '_') return node('any', s);
        let args = null; if (eat('(')) { args = []; while (!is(')')) { args.push(pat(true)); if (!eat(',')) break; } want(')'); } return node('case', s, { name: n, args, mut: false });
      }
      if (is('true') || is('false')) return node('lit', s, { value: next().kind === 'true' ? 1 : 0, bool: true });
      const num = () => { const neg = eat('-'); const v = want('int', 'a pattern').value; return neg ? -v : v; };
      const lo = num();
      if (is('..') || is('..=')) { const incl = next().kind === '..='; return node('range', s, { lo, hi: num() - (incl ? 0 : 1) }); }
      return node('lit', s, { value: lo });
    }
    function block() {
      const s = start(); want('{'); const body = []; nls();
      while (!is('}')) {
        body.push(statement());
        if (is('}')) break;
        if (eat(';')) { if (is('nl') || is('}')) throw new SawError('a `;` joins two statements on one line; it does not end one: remove it', toks[p - 1]); continue; }
        if (!is('nl')) throw new SawError('two statements on one line need a `;` between them', peek());
        nls();
      }
      const c = want('}'); return node('block', s, { body, close: [c.start, c.end] });
    }
    const ASSIGN = new Set(['=', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<=', '>>=']);
    function statement() {
      const s = start(), t = peek();
      switch (t.kind) {
        case 'let': case 'var': {
          next(); const n = want('name', 'a name'); const ty = eat(':') ? type() : null;
          if (!eat('=')) throw new SawError(`\`${n.text}\` needs a value: write \`= …\``, peek());
          return node('let', s, { mut: t.kind === 'var', name: n.text, nameSpan: [n.start, n.end], type: ty, value: expr() });
        }
        case 'while': {
          next(); const h = is('{') ? { cond: null, bind: null } : head(), body = block();
          if (h.bind && is('else')) throw new SawError('a `while let` has no `else`: it leaves when there is nothing left, so write what follows after it', peek());
          return node('while', s, { ...h, body });
        }
        case 'guard': { next(); const h = head(); nls(); want('else'); return node('guard', s, { ...h, other: block() }); }
        case 'for': {
          next(); const n = want('name', 'a loop variable'); want('in'); const seq = expr();
          if (seq.kind !== 'binary' || (seq.op !== '..' && seq.op !== '..=')) throw new SawError('Crosscut loops over ranges only: `for i in 0..n`', seq);
          return node('for', s, { name: n.text, nameSpan: [n.start, n.end], from: seq.left, to: seq.right, inclusive: seq.op === '..=', range: seq.span, body: block() });
        }
        case 'return': { next(); const v = is('nl') || is('}') || is(';') || is(',') ? null : expr(); return node('return', s, { value: v }); }
        case 'break': case 'continue': next(); if (t.kind === 'break' && !is('nl') && !is('}') && !is(';') && !is(',')) throw new SawError('Crosscut has no `break` with a value', peek()); return node(t.kind, s);
        case '{': throw new SawError('a bare block is not a statement in Saw', t);
      }
      const e = expr();
      if (ASSIGN.has(peek().kind)) { const op = next(); nls(); const value = expr(); return node('assign', s, { target: e, op: op.kind, value }); }
      return e;
    }
    function params() {
      want('('); const out = [];
      while (!is(')')) {
        const s = start();
        if (is('&')) { next(); const mut = !!eat('var'); want('self'); out.push(node('self', s, { mut })); }
        else { const n = want('name', 'a parameter'); want(':'); const ty = type(); const def = eat('=') ? expr() : null; out.push(node('param', s, { name: n.text, type: ty, def })); }
        if (!eat(',')) break;
      }
      want(')'); return out;
    }
    const EFFECTS = new Set(['sync', 'safe', 'consumes', 'blocking']);
    function func(s, extra, bodyless) {
      const n = want('name', 'a function name'), ps = params(), effects = [];
      while (is('unsafe') || (is('name') && EFFECTS.has(peek().text))) effects.push(next().text);
      if (effects.includes('consumes')) throw new SawError('Crosscut has no `consumes` methods yet', toks[p - 1]);
      const ret = eat('->') ? type() : null; let body = null;
      if (!bodyless) body = block();
      return node('func', s, { name: n.text, nameSpan: [n.start, n.end], params: ps, unsafe: effects.includes('unsafe'), safe: effects.includes('safe'), ret, body, ...extra });
    }
    function members(on) {
      want('{'); nls(); const out = [];
      while (!is('}')) {
        const s = start(); eat('public');
        const isStatic = !!eat('static');
        if (is('init')) { const t = next(); t.kind = 'name'; p--; out.push(func(s, { init: true, on })); }
        else { want('func', '`func`, `static func` or `init`'); out.push(func(s, { isStatic, on })); }
        if (!is('nl') && !is('}')) throw new SawError('put each member on its own line', peek()); nls();
      }
      want('}'); return out;
    }
    const decls = []; nls();
    while (!is('eof')) {
      const s = start(); let symbol = null;
      while (eat('@')) { const a = want('name', 'an attribute'); if (a.text !== 'export') throw new SawError(`Crosscut knows \`@export\` and not \`@${a.text}\``, a); want('('); symbol = want('string').value; want(')'); nls(); }
      eat('public'); const unsafe = !!eat('unsafe');
      if (eat('static')) {
        const mut = !!eat('var'), n = want('name', 'a name');
        if (mut !== unsafe) throw new SawError('`unsafe` and `var` come as a pair: write `unsafe static var`', n);
        want(':'); const ty = type(); const value = eat('=') ? expr() : null;
        decls.push(node('static', s, { name: n.text, nameSpan: [n.start, n.end], mut, type: ty, value, symbol }));
      } else if (unsafe) throw new SawError('`unsafe` here goes before `static var`; on a function it goes after the parameters', peek());
      else if (eat('func')) decls.push(func(s, {}));
      else if (eat('extern')) { want('string'); want('{'); nls(); while (!is('}')) { const a = start(); want('func'); decls.push(func(a, { extern: true }, true)); if (!is('nl') && !is('}')) throw new SawError('put each declaration on its own line', peek()); nls(); } want('}'); }
      else if (eat('struct')) {
        const n = want('name', 'a name'); if (is('<')) throw new SawError('Crosscut has no generics yet', peek());
        want('{'); nls(); const fields = [];
        while (!is('}')) { const a = start(); const f = want('name', 'a field'); want(':'); fields.push(node('field', a, { name: f.text, type: type() })); eat(','); nls(); }
        want('}'); decls.push(node('struct', s, { name: n.text, nameSpan: [n.start, n.end], fields }));
      } else if (eat('enum')) {
        const n = want('name', 'a name'); const backing = eat(':') ? type() : null; want('{'); nls(); const cases = [];
        while (!is('}')) { const a = start(); want('case'); const c = want('name', 'a case'), payload = []; if (eat('(')) { while (!is(')')) { const b = start(), f = want('name', 'a name for this part'); want(':'); payload.push(node('field', b, { name: f.text, type: type() })); if (!eat(',')) break; } want(')'); } const value = eat('=') ? expr() : null; cases.push(node('enumcase', a, { name: c.text, payload, value })); eat(','); nls(); }
        want('}'); decls.push(node('enum', s, { name: n.text, nameSpan: [n.start, n.end], backing, cases }));
      } else if (eat('extension')) {
        const n = want('name', 'a type'); const trait = eat(':') ? want('name', 'a trait').text : null;
        if (trait && !['NoCopy', 'ExplicitCopy', 'Copy'].includes(trait)) throw new SawError(`Crosscut knows the copy policies and not \`${trait}\``, toks[p - 1]);
        if (trait === 'ExplicitCopy' || trait === 'Copy') throw new SawError(`Crosscut knows \`NoCopy\` and the automatic copy, and not a written \`${trait}\` yet`, toks[p - 1]);
        decls.push(node('extension', s, { on: n.text, trait, members: members(n.text) }));
      } else if (is('import')) throw new SawError('a Crosscut program is one file with no imports', peek());
      else throw new SawError(`expected a declaration, found ${show(peek())}`, peek());
      if (!is('nl') && !is('eof')) throw new SawError('put each declaration on its own line', peek());
      nls();
    }
    return decls;
  }

  const api = { parse, lex, SawError };
  if (typeof module !== 'undefined') module.exports = api; else root.Parse = api;
})(typeof self !== 'undefined' ? self : this);
