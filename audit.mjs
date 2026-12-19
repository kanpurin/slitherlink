import assert from 'node:assert/strict';
import { generate, model, exact, trace, hint, assist, blank, valid } from './engine.mjs';
import { Slitherlink } from './verified.mjs';

const { solveFlat, certificateFlat, answerFlat, localPatternFlat } = Slitherlink.Verified;
const graphArgs = (m, state) => [m.edges.length, m.vertices, m.clueEdges, m.clueCounts, state.map(v => v + 1)];

// Fixed seed for comparable results across builds.
let seed = 52291;
Math.random = () => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 4294967296;
};
const history = [];
const methods = new Map();
function auditPuzzle(size) {
  const start = performance.now();
  const puzzle = generate(size, history);
  const generationMs = performance.now() - start;
  assert(!history.includes(puzzle.signature));
  history.push(puzzle.signature);
  const m = model(size, size, puzzle.clues);
  const exactStart = performance.now();
  const x = exact(m);
  const exactMs = performance.now() - exactStart;
  assert(!x.fallback, 'proof proposer must generate an accepted certificate');
  assert.equal(x.answers.length, 1);
  assert.deepEqual(x.answers[0], puzzle.solution);
  const log = trace(m);
  assert(log.solved);
  for (const h of log.steps) {
    assert(h.level<=3 && !["連鎖矛盾","背理法（完全探索）"].includes(h.name));
    methods.set(h.name, (methods.get(h.name) || 0) + 1);
    for (const [i, v] of h.changes) assert.equal(v, puzzle.solution[i]);
  }
  const opening = blank(m);
  assist(m, opening, true, true);
  assert(opening.every((v, i) => v === -1 || v === puzzle.solution[i]));
  return { generationMs, exactMs, level: puzzle.level };
}

for (const size of [5, 6, 7]) {
  const runs = Array.from({ length: 8 }, () => auditPuzzle(size));
  const metrics = field => ({
    min: Math.round(Math.min(...runs.map(r => r[field]))),
    max: Math.round(Math.max(...runs.map(r => r[field]))),
    mean: Math.round(runs.reduce((a, r) => a + r[field], 0) / runs.length),
  });
  console.log(size, { generationMs: metrics('generationMs'), exactMs: metrics('exactMs'),
    levels: runs.map(r => r.level) });
}
for (let i = 0; methods.size < 5 && i < 24; i++) auditPuzzle(5 + i % 2);
assert.equal(methods.size, 5, 'all five direct hint methods must occur on generated puzzles');
console.log('Method coverage:', Object.fromEntries(methods));

for (let i = 0; i < 30; i++) {
  const m = model(2, 2, Array.from({ length: 4 }, () => Math.floor(Math.random() * 5) - 1));
  const partial = blank(m).map(() => Math.random() < .18 ? Math.floor(Math.random() * 2) : -1);
  let count = 0;
  for (let mask = 0; mask < 2 ** m.edges.length; mask++) {
    const state = m.edges.map((_, j) => (mask >> j) & 1);
    if (partial.every((v, j) => v === -1 || v === state[j]) && valid(m, state)) count++;
  }
  const expected = Math.min(2, count);
  const r = exact(m, partial);
  assert(!r.fallback);
  assert.equal(r.answers.length, expected);
  const dpll = solveFlat(...graphArgs(m, partial), 2);
  assert.equal(dpll.length, expected);
  for (const answer of dpll) assert(valid(m, answer.map(Number)));
}

// Unique puzzles on which the supported direct methods stall must not receive
// a hidden exhaustive-search or contradiction-chain hint.
const stalled = model(5, 5, [-1,1,2,2,-1,-1,-1,2,-1,-1,2,2,-1,3,2,1,1,-1,-1,-1,-1,0,0,1,1]);
assert.equal(exact(stalled).answers.length, 1);
const partialTrace = trace(stalled);
assert(!partialTrace.solved);
assert.equal(hint(stalled, partialTrace.solution), null);
const impossible = model(1, 1, [0]);
const single = model(1, 1, [-1]);
const multiple = model(2, 2, [-1,-1,-1,-1]);
assert.equal(exact(impossible).answers.length, 0);
assert.equal(exact(single).answers.length, 1);
assert.equal(exact(multiple).answers.length, 2);
const result = exact(single).answers[0].map(Boolean);
const args = graphArgs(single, blank(single));
assert(answerFlat(...args, result));
assert(!answerFlat(...args, [false,false,false,false]));
assert(!certificateFlat(...args, [], [[3]]));
assert(!certificateFlat(...args, [result], []));
assert(!certificateFlat(...args, [result,result], []));
assert(!certificateFlat(...args, [], [[0, 999]]));
assert(localPatternFlat([0,1,2,3], [0], [0,0,0,0], 2, false));
assert(!localPatternFlat([0,1,2,3], [0], [0,0,0,0], 2, true));
console.log('All audits passed, including brute force comparison and forged certificates.');
