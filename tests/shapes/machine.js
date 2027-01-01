// A virtual machine with a small assembler: programs are text, and run on a stack.
const OpCode = Object.freeze({
  PUSH: 0, POP: 1, ADD: 2, SUB: 3, MUL: 4, DIV: 5, DUP: 6, SWAP: 7, LOAD: 8, STORE: 9,
  JUMP: 10, JUMP_IF_ZERO: 11, LESS: 12, CALL: 13, RETURN: 14, PRINT: 15, HALT: 16
});

const TAKES_ARGUMENT = new Set([OpCode.PUSH, OpCode.LOAD, OpCode.STORE, OpCode.JUMP, OpCode.JUMP_IF_ZERO, OpCode.CALL]);

class AssemblerError extends Error {
  constructor(message, lineNumber) {
    super(`line ${lineNumber}: ${message}`);
    this.name = "AssemblerError";
    this.lineNumber = lineNumber;
  }
}

class Assembler {
  #labels = new Map();
  #fixups = [];
  #code = [];

  assemble(source) {
    source.split("\n").forEach((rawLine, index) => this.#assembleLine(rawLine, index + 1));
    for (const { position, label, lineNumber } of this.#fixups) {
      if (!this.#labels.has(label)) {
        throw new AssemblerError(`unknown label ${label}`, lineNumber);
      }
      this.#code[position] = this.#labels.get(label);
    }
    return this.#code;
  }

  #assembleLine(rawLine, lineNumber) {
    const line = rawLine.split(";")[0].trim();
    if (line === "") return;
    if (line.endsWith(":")) {
      this.#labels.set(line.slice(0, -1), this.#code.length);
      return;
    }
    const [mnemonic, argument] = line.split(" ").filter(word => word !== "");
    const opCode = OpCode[mnemonic.toUpperCase()];
    if (opCode === undefined) {
      throw new AssemblerError(`unknown instruction ${mnemonic}`, lineNumber);
    }
    this.#code.push(opCode);
    if (TAKES_ARGUMENT.has(opCode)) {
      if (argument === undefined) throw new AssemblerError(`${mnemonic} needs an argument`, lineNumber);
      const value = Number(argument);
      if (Number.isNaN(value)) this.#fixups.push({ position: this.#code.length, label: argument, lineNumber });
      this.#code.push(value);
    }
  }
}

class VirtualMachine {
  constructor(code, { maxSteps = 10000, onPrint = () => {} } = {}) {
    this.code = code;
    this.maxSteps = maxSteps;
    this.onPrint = onPrint;
    this.stack = [];
    this.callStack = [];
    this.memory = new Array(8).fill(0);
    this.programCounter = 0;
    this.steps = 0;
  }

  get isRunning() {
    return this.programCounter < this.code.length && this.steps < this.maxSteps;
  }

  pop() {
    if (this.stack.length === 0) throw new RangeError(`empty stack at ${this.programCounter}`);
    return this.stack.pop();
  }

  next() {
    return this.code[this.programCounter++];
  }

  binary(operation) {
    const right = this.pop();
    const left = this.pop();
    this.stack.push(operation(left, right));
  }

  step() {
    this.steps++;
    switch (this.next()) {
      case OpCode.PUSH: this.stack.push(this.next()); break;
      case OpCode.POP: this.pop(); break;
      case OpCode.ADD: this.binary((a, b) => a + b); break;
      case OpCode.SUB: this.binary((a, b) => a - b); break;
      case OpCode.MUL: this.binary((a, b) => a * b); break;
      case OpCode.DIV: this.binary((a, b) => Math.trunc(a / b)); break;
      case OpCode.LESS: this.binary((a, b) => (a < b ? 1 : 0)); break;
      case OpCode.DUP: {
        const top = this.pop();
        this.stack.push(top, top);
        break;
      }
      case OpCode.SWAP: {
        const top = this.pop();
        const below = this.pop();
        this.stack.push(top, below);
        break;
      }
      case OpCode.LOAD: this.stack.push(this.memory[this.next()]); break;
      case OpCode.STORE: this.memory[this.next()] = this.pop(); break;
      case OpCode.JUMP: this.programCounter = this.next(); break;
      case OpCode.JUMP_IF_ZERO: {
        const target = this.next();
        if (this.pop() === 0) this.programCounter = target;
        break;
      }
      case OpCode.CALL: {
        const target = this.next();
        this.callStack.push(this.programCounter);
        this.programCounter = target;
        break;
      }
      case OpCode.RETURN: this.programCounter = this.callStack.pop(); break;
      case OpCode.PRINT: this.onPrint(this.pop()); break;
      case OpCode.HALT: this.programCounter = this.code.length; break;
    }
  }

  run() {
    while (this.isRunning) this.step();
    return this.steps;
  }
}

function execute(name, source) {
  const output = [];
  try {
    const code = new Assembler().assemble(source);
    const machine = new VirtualMachine(code, { maxSteps: 2000, onPrint: value => output.push(value) });
    const steps = machine.run();
    print(`${name}: ${output.join(" ")} (${code.length} words, ${steps} steps)`);
  } catch (error) {
    print(`${name}: ${error.name}: ${error.message}`);
  }
}

execute("factorials", `
  push 1
  store 0        ; the number
  push 1
  store 1        ; its factorial
loop:
  load 1
  print
  load 0
  push 1
  add
  dup
  store 0
  load 1
  mul
  store 1
  load 0
  push 11
  less
  jump_if_zero end
  jump loop
end:
  halt
`);

execute("fibonacci", `
  push 0
  push 1
next:
  dup
  print
  dup
  store 2
  add
  load 2
  swap
  dup
  push 500
  less
  jump_if_zero done
  jump next
done:
  halt
`);

execute("average", `
  push 17
  push 4
  call average
  print
  push 100
  push 3
  call average
  print
  halt
average:
  add
  push 2
  div
  return
`);

execute("underflow", "push 1\nadd");
execute("typo", "push 1\npsh 2");
execute("nowhere", "push 1\njump away");
execute("endless", "again:\njump again");
