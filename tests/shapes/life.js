// Conway's game of life on a small torus.
const WIDTH = 12;
const HEIGHT = 8;
const startPattern = ["..#.........", "#.#.........", ".##.........", "............", "......###...", "............", "............", "............"];

let livingCells = startPattern.map(line => Array.from(line, character => character === "#"));

function countNeighbors(cells, x, y) {
  let count = 0;
  for (let dy = -1; dy <= 1; dy++) {
    for (let dx = -1; dx <= 1; dx++) {
      if (dx === 0 && dy === 0) continue;
      if (cells[(y + dy + HEIGHT) % HEIGHT][(x + dx + WIDTH) % WIDTH]) count++;
    }
  }
  return count;
}

function nextGeneration(cells) {
  return cells.map((line, y) => line.map((isAlive, x) => {
    const neighborCount = countNeighbors(cells, x, y);
    return neighborCount === 3 || (isAlive && neighborCount === 2);
  }));
}

function draw(cells) {
  return cells.map(line => line.map(isAlive => (isAlive ? "#" : ".")).join("")).join("\n");
}

for (let generation = 0; generation <= 12; generation++) {
  if (generation % 4 === 0) {
    print("generation " + generation);
    print(draw(livingCells));
  }
  livingCells = nextGeneration(livingCells);
}
