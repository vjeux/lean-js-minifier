# A page as a Linux executable, with a proof from React down to the machine code

```
cd server/executable
lake build
lake exe page-to-executable ../../tests/server/one-product.js page
./page
```

`one-product.js` has React, `react-dom/server` and a page of a shop with its data, 310 KB of script. `page` is an executable of 3.6 KB without Node, JavaScript or React. It writes the page's HTML.

**`theorem Executable.make_correct`** ([Executable/Page.lean](Executable/Page.lean)) says of both:

- **The script:** in the engine of each browser it runs to its end and writes these bytes, and nothing else. That's in lean-web's model of JavaScript.
- **The executable:** in every fair run on Linux it writes the same bytes to standard output, does nothing else, and exits with 0. That's in Rattle's model of x86-64 processors and of Linux ([third_party](third_party/README.md)).

It rests on `propext`, `Quot.sound` and `Classical.choice`.

**It isn't a server yet.** The data is in the script, so the HTML is known when the executable is made. It's in the file as it is, and 84 bytes of machine code write it. This is the smallest case in which both halves meet. Next is a page that gets its data when it runs, and puts its HTML together itself ([spec 080](../../specs/080-html-on-a-server/spec.md)).

## What is taken for granted

- **The model of the processor and of Linux.** Its authors have tested it against real ones, and not proved that it fits.
- **How the program is started** (`X86.Demo.Ready`): standard output is open, no filter forbids `write` and `exit_group`, nobody sends a signal, and every write takes at least one byte. The program goes on when Linux takes only a part of a write, and that's in the proof. When a write fails it exits with 1, and that isn't.
- **That the program is never left waiting for ever** (a "fair run").
- **Lean's compiler, and this command,** which runs the functions of the theorem and puts the bytes into the file.

## What it refuses

A script that throws, that writes to the console, that doesn't end, that prints nothing, or that writes other bytes in one engine than in another. There is no executable then.
