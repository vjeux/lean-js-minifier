# Pages as Linux executables, with proofs down to the machine code

An executable here has no Node, no JavaScript and no React in it. Two kinds work today.

## A page whose data is known

```
cd server/executable
lake build
lake exe page-to-executable ../../tests/server/one-product.js page
./page
```

`one-product.js` has React, `react-dom/server` and a page of a shop with its data, 310 KB of script. `page` is an executable of 3.6 KB that writes the page's HTML.

**`theorem Executable.make_correct`** ([Executable/Page.lean](Executable/Page.lean)) says of both:

- **The script:** in the engine of each browser it runs to its end and writes these bytes, and nothing else. That's in lean-web's model of JavaScript.
- **The executable:** in every fair run on Linux it writes the same bytes to standard output, does nothing else, and exits with 0. That's in Rattle's model of x86-64 processors and of Linux ([third_party](third_party/README.md)).

So this one goes from React all the way down. Its data is in the script, so the HTML is known when the executable is made. It's in the file as it is, and 86 bytes of machine code write it.

## A page that reads its data

```
lake exe page-to-executable --around ../../tests/server/hello/before.html ../../tests/server/hello/behind.html hello
printf 'Ada & <Bob>' | ./hello
```

`hello` has 3.5 KB. It reads a name from standard input, and writes the page with that name in it, escaped as React does it: `Hello <b>Ada &amp; &lt;Bob&gt;</b>!`

**`theorem Executable.makeAround_correct`** ([Executable/Greeting.lean](Executable/Greeting.lean)) is about **every input** of less than 1 MiB (2²⁰ bytes): in every fair run it reads all of it, writes what stands before, the escaped input and what stands behind, does nothing else, and exits with 0. Linux can give the input in pieces of any size, and take the output so, too. A longer input gets no page, and the process exits with 1 (`around_refuses`). Escaping bytes is the same as escaping the text, for every character of Unicode (`escaped_text`).

**What isn't proved for this page yet:** that React writes the same for every name. We've tried it: `react-dom/server` 19.3.1 gives the same bytes for 1,504 names, most of them random and full of `<`, `&`, quotes and odd characters. The proof needs React's escape function for a text that nobody knows, and lean-web-facts is working on that.

## How it's made

- **A small language** with `if` and `while`, whose variables are the registers of the processor ([Executable/Block.lean](Executable/Block.lean)). It can read standard input, write standard output, and use the bytes of the file and of a piece of memory. `theorem Block.goes` is about its compiler, for every program in that language: the machine code does what `Block.wp` says.
- **The file:** `theorem Program.correct` ([Executable/File.lean](Executable/File.lean)) takes that to a whole Linux executable, for every program: from the file's header and how Linux loads it to the end of the process.
- **Blocks for pages** ([Executable/Steps.lean](Executable/Steps.lean)): read all of the input, go through its bytes and translate each one, put bytes behind the output, write the output. Each has a theorem of its own, so the next page is put together from them.

All of it rests on `propext`, `Quot.sound` and `Classical.choice`.

## What is taken for granted

- **The model of the processor and of Linux.** Its authors have tested it against real ones, and not proved that it fits.
- **How the program is started** (`Executable.Ready`): standard output is open, and standard input, too, for the second kind. No filter forbids `read`, `write` and `exit_group`, and nobody sends a signal. A write takes at least one byte, and a read gives at least one until the input ends. When Linux takes or gives only a part, the program goes on, and that's in the proof. When a read or a write fails, the process exits with 1, and that isn't.
- **That the program is never left waiting for ever** (a "fair run").
- **Lean's compiler, and this command,** which runs the functions of the theorems and puts the bytes into the file.

## What's next

It isn't a server yet, and a page with lists, conditions and several fields can't be made yet. [Spec 080](../../specs/080-html-on-a-server/spec.md) has the plan: one function in Lean between React and the machine code, for data that come as JSON.

A script that throws, that writes to the console, that doesn't end, that prints nothing, or that writes other bytes in one engine than in another gets no executable.
