// How much of a codebase could be compiled today, and what to add next: node coverage.js <folder>…
import { readdirSync, readFileSync } from "node:fs";
import { compileInsides, compilePage } from "./compile.js";

const files = process.argv.slice(2).flatMap((folder) => readdirSync(folder, { recursive: true, withFileTypes: true })
  .filter((f) => f.isFile() && /\.(jsx|tsx)$/.test(f.name) && !/node_modules|\.(test|stories)\./.test(f.parentPath + "/" + f.name)).map((f) => f.parentPath + "/" + f.name));
// A component of another file goes by its name. That's a guess, and good enough to count.
const reasons = new Map(), uses = new Map(), texts = new Map();
let unread = 0;
for (const file of files) {
  const source = readFileSync(file, "utf8");
  try {
    const found = compilePage(source, file, () => true, true);
    texts.set(file, source);
    for (const [name, why] of Object.entries(found.reasons)) { reasons.set(name, why); uses.set(name, found.uses[name] ?? new Set()); }
  } catch (e) { unread++; if (process.env.WHY) console.log(file, String(e.message).split("\n")[0]); }
}
const compiled = new Set([...reasons].filter(([, why]) => why === null).map(([name]) => name));
for (let before = -1; before !== compiled.size; ) { before = compiled.size; for (const name of compiled) if ([...uses.get(name)].some((other) => !compiled.has(other))) compiled.delete(name); }
let all = 0, inTexts = 0;
for (const [file, source] of texts) { const { elements } = compileInsides(source, file, (name) => compiled.has(name)); all += elements.all; inTexts += elements.compiled; }
console.log(`${files.length} files (${unread} can't be read), ${reasons.size} components: ${compiled.size} can be compiled as a whole. ${inTexts} of ${all} JSX elements are in a text.`);
const count = new Map();
for (const [name, why] of reasons) { const what = why?.replace(/^line \d+: /, "") ?? (compiled.has(name) ? null : "uses a component that isn't compiled, or that isn't in these files"); if (what) count.set(what, (count.get(what) ?? 0) + 1); }
for (const [what, n] of [...count].sort((a, b) => b[1] - a[1]).slice(0, 20)) console.log(String(n).padStart(6), what);
