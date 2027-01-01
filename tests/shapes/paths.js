// The shortest ways between some towns.
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
