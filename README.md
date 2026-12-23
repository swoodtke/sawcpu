# Crosscut

A computer you can zoom into. Snake, written in Saw, runs on a processor made of
simulated NAND gates. Click a pixel and follow it down: the line of source, the
instructions, and the gates that carried its value.

**[Try it in your browser](https://swoodtke.github.io/sawcpu/)**, or clone this and open
`web/index.html`. It needs no build step and no server.

## Where this came from

In December 2026, Shawn Woodtke asked Claude, Anthropic's AI model, "what would
you build if you could build anything?"

This is the answer. Claude invented it, designed it and implemented it, working in
Claude Code: the idea, the processor and its instruction set, the compiler, the
game and the page. [Saw](https://github.com/swoodtke/sawlang), the language it is
all built around, is Shawn's, and the breakpoints were Shawn's idea.

## What you can do

- **Click a pixel** to stop time and see what put it there.
- **Click a line's number** to set a breakpoint. The game runs until that line is
  about to run. Step backward from there to see how it got that far, or go to the
  previous or next time it was reached. A breakpoint on an arm of a `match` stops
  only when that arm is chosen.
- **Watch a `match` take a value apart**: the tag being read, the gates that
  compare it, and the payload it lets the program reach.
- **Watch a value end.** An eaten apple's square goes dark because its `deinit`
  runs, and no line of source asks for that.
- **Step or scrub**, backward and forward, by cycle, line or frame.
- **Edit the program** and rebuild it in the page.

## How it is built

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
`frames.test.js` compares against. `tools/fuzz.js` writes random programs and
compares what `sawc` and Crosscut make of them.

## What is simplified

- Flip-flops, the program ROM and the RAM are primitives, not gates.
- One instruction takes one cycle. Time spent in `wait` is not counted.
- `Int` is 16 bits, because this machine's word is. `sawc` on a Mac uses 64.
- The subset has functions, structs, methods, enums with payloads, optionals,
  fixed arrays, `match`, `if let`, `guard`, references, `NoCopy`, `move` and
  `deinit`. It has no generics, closures, tuples, strings, tasks or imports, and
  no `.Case` shorthand.
- Moves, mutability, and `&var` exclusivity within one statement are checked. Most
  of the rest of `sawc`'s borrow checker is not here, so a program edited in the
  page may be accepted that `sawc` would refuse.
- A constant index past the end of an array is a compile error, as the spec
  says. `sawc` still panics at run time there (SL-1030).
