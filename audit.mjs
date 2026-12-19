import assert from 'node:assert/strict';
import { generate, model, exact, trace, hint, assist, applyAuto, blank, valid } from './engine.mjs';
import { Slitherlink } from './verified.mjs';
import { specialHint, colorHint, colorCountHint } from './techniques.mjs';
import { sectorHint } from './sectors.mjs';

const { solveFlat, certificateFlat, answerFlat, localPatternFlat, parityFlat, sectorFlat, colorCountFlat } = Slitherlink.Verified;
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
const required = ['隣接する3','斜めの3','隣接する0と3','斜めの0と3','内外の色分け','数字と内外の色分け','2の角の線数','斜めの3・2・3','盤面の角の2','1への進入','2への進入','3への進入'];
for (let i=0; required.some(name=>!methods.has(name))&&i<24;i++) auditPuzzle(5+i%3);
for(const name of required)assert(methods.has(name), name+' must occur on a generated puzzle');console.log('Method coverage:', Object.fromEntries(methods));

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


// Named patterns are checked both by Lean and by testing the opposite edge
// against the complete solver, without relying on a unique puzzle.
function checkNamed(clues,name,setup=()=>{}) {
  const m=model(3,3,clues),state=blank(m);
  setup(m,state);
  const h=specialHint(m,state,true);
  assert(h&&h.name===name,'expected '+name);
  assert(exact(m,state,1).answers.length,'fixture must have a valid completion');
  for(const [i,v] of h.changes){
    const opposite=state.slice();opposite[i]=1-v;
    assert.equal(exact(m,opposite,1).answers.length,0);
  }
}
checkNamed([3,3,-1,-1,-1,-1,-1,-1,-1],'隣接する3');
checkNamed([3,3,-1,-1,-1,-1,-1,-1,1],'隣接する3',(m,s)=>{
  s[m.cells[0][2]]=1;s[m.cells[1][3]]=1;
});
checkNamed([3,-1,-1,-1,3,-1,-1,-1,-1],'斜めの3');
checkNamed([-1,0,-1,-1,3,-1,-1,-1,-1],'隣接する0と3');
checkNamed([0,-1,-1,-1,3,-1,-1,-1,-1],'斜めの0と3');
checkNamed([3,-1,-1,-1,2,-1,-1,-1,3],'斜めの3・2・3');
checkNamed([2,-1,-1,-1,-1,-1,-1,-1,-1],'盤面の角の2');
checkNamed([1,-1,-1,-1,3,-1,-1,-1,-1],'斜めの1と3',(m,s)=>{
  s[m.cells[0][0]]=0;s[m.cells[0][2]]=0;
});
{
  const clues=Array(16).fill(-1);clues[5]=clues[10]=1;
  const m=model(4,4,clues),state=blank(m);
  state[m.cells[5][1]]=0;state[m.cells[5][3]]=0;
  const h=specialHint(m,state,true);
  assert.equal(h?.name,'斜めの1');
  assert(exact(m,state,1).answers.length);
  for(const [i,v] of h.changes){
    const opposite=state.slice();opposite[i]=1-v;
    assert.equal(exact(m,opposite,1).answers.length,0);
  }
}
{
  const clues=Array(36).fill(-1);
  for(const [i,v] of [[7,3],[14,2],[21,2],[28,3]])clues[i]=v;
  const m=model(6,6,clues),state=blank(m),h=sectorHint(m,state,true);
  assert.equal(h?.name,'斜めの2の連鎖');
  assert(h.sectors.length>=4 && h.cases.length>=4);
  const answer=exact(m,state,1).answers[0];
  assert(answer);
  for(const [i,v] of h.changes)assert.equal(v,answer[i]);
}
{
  const m=model(3,3,[-1,-1,-1,-1,1,-1,-1,-1,-1]),state=blank(m);
  state[m.cells[0][1]]=0;state[m.cells[0][3]]=0;
  const h=colorCountHint(m,state,true);
  assert.equal(h?.name,'数字と内外の色分け');
  assert(h.colors.length===9&&h.cases.length);
  const pair=[m.cells[4][0],m.cells[4][2]],cut=[[m.vertices[5]]];
  const clue=m.rules.findIndex(r=>r.kind==='cell'&&r.scope===4);
  assert(colorCountFlat(...graphArgs(m,state),[pair],[false],cut,clue,pair[0],false));
  assert(!colorCountFlat(...graphArgs(m,state),[pair],[true],cut,clue,pair[0],false));
  assert(exact(m,state,1).answers.length);
  for(const [i,v] of h.changes){
    const opposite=state.slice();opposite[i]=1-v;
    assert.equal(exact(m,opposite,1).answers.length,0);
  }
}

{
  // Two adjacent vertices give a six-edge cut through the dual graph.
  const m=model(3,3,Array(9).fill(-1)),chosen=[m.vertices[5],m.vertices[6]];
  const boundary=new Set();
  for(const ids of chosen)for(const e of ids)boundary.has(e)?boundary.delete(e):boundary.add(e);
  const target=[...boundary][0],answer=exact(m).answers[0],state=blank(m);
  for(const e of boundary)if(e!==target)state[e]=answer[e];
  const h=colorHint(m,state,true);
  assert.equal(h?.name,'内外の色分け');
  assert.deepEqual(h.changes,[[target,answer[target]]]);
  assert(h.colors.includes(0)&&h.colors.includes(1));
  assert(parityFlat(m.vertices,chosen,state.map(v=>v+1),target,Boolean(answer[target])));
  assert(!parityFlat(m.vertices,chosen,state.map(v=>v+1),target,!answer[target]));
  assert(!parityFlat(m.vertices,[[999]],state.map(v=>v+1),target,Boolean(answer[target])));
}
const stalled=model(5,5,[-1,1,2,2,-1,-1,-1,2,-1,-1,2,2,-1,3,2,1,1,-1,-1,-1,-1,0,0,1,1]);
assert.equal(exact(stalled).answers.length,1);
const partialTrace=trace(stalled);
assert(!partialTrace.solved);
assert.equal(hint(stalled,partialTrace.solution),null);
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
assert(!sectorFlat(...args,[[0]],[[1]],[[]],[single.rules.length],0,true));
assert(!certificateFlat(...args, [result,result], []));
assert(!certificateFlat(...args, [], [[0, 999]]));
assert(localPatternFlat([0,1,2,3], [0], [0,0,0,0], 2, false));
assert(!localPatternFlat([0,1,2,3], [0], [0,0,0,0], 2, true));

// Color and edge assistants are independent and exchange deductions only
// when enabled. Exterior color is always 0.
{
  const m=model(1,2,[-1,-1]),edges=blank(m),faces=[1,0];
  assert.deepEqual(applyAuto(m,edges,faces),{changed:false,conflict:false});
  assert(edges.every(v=>v===-1));
  assert(applyAuto(m,edges,faces,{edgesFromColors:true}).changed);
  assert.deepEqual(edges,[1,0,1,0,1,1,0]);
  assert.deepEqual(faces,[1,0]);
}
{
  const m=model(1,3,[-1,-1,-1]),edges=blank(m),faces=[-1,-1,-1];
  // Vertical edges: outside → inside → same → outside.
  edges[6]=1;edges[7]=0;edges[8]=1;
  const before=edges.slice();
  assert(applyAuto(m,edges,faces,{colorsFromEdges:true}).changed);
  assert.deepEqual(faces,[1,1,0]);
  assert.deepEqual(edges,before);
  assert(applyAuto(m,edges,faces,{edgesFromColors:true,colorsFromEdges:true}).changed);
  assert.deepEqual(edges,[1,1,0,1,1,0,1,0,1,0]);
}
{
  const m=model(1,2,[0,-1]),edges=blank(m),faces=[-1,-1];
  assert(applyAuto(m,edges,faces,{clue:true,colorsFromEdges:true}).changed);
  assert.deepEqual(faces,[0,0]);
  assert.equal(edges[1],-1); // color → edge is still off
  assert(applyAuto(m,edges,faces,{edgesFromColors:true,colorsFromEdges:true}).changed);
  assert(edges.every(v=>v===0));
}
{
  const m=model(1,1,[-1]),edges=blank(m),faces=[1];
  edges[0]=0; // Explicit outside boundary cross conflicts with manual inside.
  const before=edges.slice();
  assert.deepEqual(applyAuto(m,edges,faces,{edgesFromColors:true,colorsFromEdges:true}),
    {changed:false,conflict:true});
  assert.deepEqual(edges,before);
  assert.deepEqual(faces,[1]);
}
{
  // With neither outside anchor nor a manual color, even a known interior
  // edge cannot identify an absolute color.
  const m=model(2,2,[-1,-1,-1,-1]),edges=blank(m),faces=Array(4).fill(-1);
  edges[2]=1;
  assert(!applyAuto(m,edges,faces,{colorsFromEdges:true}).changed);
  assert(faces.every(v=>v===-1));
}
console.log('All audits passed, including brute force comparison, forged certificates, and color assistants.');
