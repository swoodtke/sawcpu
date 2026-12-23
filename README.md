# Crosscut

A computer you can zoom into. Snake, written in Saw, runs on a processor made of
simulated NAND gates. Click a pixel and follow it down: the line of source, the
instructions, and the gates that carried its value.

Open `web/index.html`. It needs no build step and no server.

| layer | where |
|---|---|
| the program | `saw/snake.saw` (run `node tools/embed.js` after changing it) |
| the compiler, for a subset of Saw | `web/js/parse.js`, `lower.js`, `compile.js`, `runtime.js` |
| the instruction set | `web/js/isa.js` |
| the processor, as 3,740 NANDs and 256 flip-flops | `web/js/netlist.js` |
| the emulator that checks it, and the history | `web/js/emulator.js` |
| the chip drawing, and the page | `web/js/chip.js`, `app.js` |

`test/run.sh` runs every check. With `SAWC=/path/to/sawc` set, the real compiler
judges the language tests too, and `test/record.sh` re-records the frames that
`frames.test.js` compares against.

## What is simplified

- Flip-flops, the program ROM and the RAM are primitives, not gates.
- One instruction takes one cycle. Time spent in `wait` is not counted.
- `Int` is 16 bits, because this machine's word is. `sawc` on a Mac uses 64.
- The subset has functions, structs, methods, enums without payloads, fixed
  arrays, `match`, references, `NoCopy`, `move` and `deinit`. It has no generics,
  optionals, closures, strings, tasks or imports.
- Moves, mutability and `&var` exclusivity within one call are checked. The rest
  of `sawc`'s borrow checker is not here, so a program edited in the page may be
  accepted that `sawc` would refuse.
- A value moved on only some paths to the end of its scope is refused.
- A constant index past the end of an array is a compile error, as the spec
  says. `sawc` still panics at run time there (SL-1030).
