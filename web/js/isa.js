// The instruction set. A word is 32 bits so that every field is whole hex digits:
//
//     op fn rd ra imm(4)         0 0 3 1 0002   add r3, r1, r2
//
// The last digit of imm doubles as rb. r0 always reads zero.
(function (root) {
  const OP = { ALU: 0, ALUI: 1, LW: 2, SW: 3, BR: 4, JAL: 5, JR: 6, WAIT: 7, TRAP: 8 };
  const FN = ['add', 'sub', 'and', 'or', 'xor', 'shl', 'shr', 'sar', 'slt', 'sltu', 'seq', 'sne', 'add!', 'sub!', 'chk', '?'];
  const CC = ['beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu'];
  const REG = ['zero', 'r1', 'r2', 'r3', 'r4', 'r5', 'r6', 'r7', 'r8', 'r9', 'r10', 'r11', 'r12', 'r13', 'sp', 'lr'];
  const SP = 14, LR = 15;

  // The memory map. The screen and the keys are memory like any other.
  const MEM_WORDS = 2048, SCREEN = 0, KEYS = 0x100, DATA = 0x110, STACK_TOP = 0x800;

  const enc = (op, fn, rd, ra, imm) => ((op << 28) | (fn << 24) | (rd << 20) | (ra << 16) | (imm & 0xffff)) >>> 0;
  const dec = (w) => ({ op: w >>> 28, fn: (w >>> 24) & 15, rd: (w >>> 20) & 15, ra: (w >>> 16) & 15, imm: w & 0xffff, rb: w & 15 });
  const s16 = (x) => (x << 16) >> 16;
  const hex4 = (x) => (x & 0xffff).toString(16).padStart(4, '0');

  function disasm(w) {
    const i = dec(w), r = REG, mem = () => `[${r[i.ra]}${i.imm ? (s16(i.imm) < 0 ? s16(i.imm) : '+' + i.imm) : ''}]`;
    switch (i.op) {
      case OP.ALU:
        if (FN[i.fn] === 'chk') return `chk ${r[i.ra]}, ${r[i.rb]}`;
        if (i.fn === 0 && i.rb === 0) return `mov ${r[i.rd]}, ${r[i.ra]}`;
        return `${FN[i.fn]} ${r[i.rd]}, ${r[i.ra]}, ${r[i.rb]}`;
      case OP.ALUI:
        if (FN[i.fn] === 'chk') return `chk ${r[i.ra]}, ${i.imm}`;
        if (i.fn === 0 && i.ra === 0) return `li ${r[i.rd]}, ${s16(i.imm)}`;
        return `${FN[i.fn]} ${r[i.rd]}, ${r[i.ra]}, ${s16(i.imm)}`;
      case OP.LW: return `lw ${r[i.rd]}, ${mem()}`;
      case OP.SW: return `sw ${r[i.rd]}, ${mem()}`;
      case OP.BR: return `${CC[i.fn] || 'b??'} ${r[i.ra]}, ${r[i.rd]}, @${hex4(i.imm)}`;
      case OP.JAL: return i.rd ? `call @${hex4(i.imm)}` : `jmp @${hex4(i.imm)}`;
      case OP.JR: return i.ra === LR ? 'ret' : `jr ${r[i.ra]}`;
      case OP.WAIT: return 'wait';
      case OP.TRAP: return `trap ${i.imm}`;
    }
    return '??';
  }

  // The registers an instruction reads, as [field, register] pairs.
  function reads(w) {
    const i = dec(w);
    switch (i.op) {
      case OP.ALU: return [['ra', i.ra], ['rb', i.rb]];
      case OP.ALUI: case OP.LW: case OP.JR: return [['ra', i.ra]];
      case OP.SW: case OP.BR: return [['ra', i.ra], ['rd', i.rd]];
    }
    return [];
  }

  const api = { OP, FN, CC, REG, SP, LR, MEM_WORDS, SCREEN, KEYS, DATA, STACK_TOP, enc, dec, s16, hex4, disasm, reads };
  if (typeof module !== 'undefined') module.exports = api; else root.ISA = api;
})(typeof self !== 'undefined' ? self : this);
