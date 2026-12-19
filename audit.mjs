import {generate,model,exact,trace,assist,blank,valid} from './engine.mjs';
import assert from 'node:assert/strict';
const history=[];
for(const size of [5,6,7]){
 let min=Infinity,max=0,total=0,levels={};for(let i=0;i<8;i++){const start=performance.now(),p=generate(size,history);const elapsed=performance.now()-start;min=Math.min(min,elapsed);max=Math.max(max,elapsed);total+=elapsed;history.push(p.signature);const m=model(size,size,p.clues),x=exact(m),log=trace(m);assert.equal(x.answers.length,1);assert.deepEqual(x.answers[0],p.solution);assert(log.solved);for(const h of log.steps)for(const [j,v] of h.changes)assert.equal(v,p.solution[j]);const opening=blank(m);assist(m,opening,true,true);assert(opening.every((v,j)=>v===-1||v===p.solution[j]));levels[p.level]=(levels[p.level]||0)+1}console.log(size, {min:Math.round(min),max:Math.round(max),mean:Math.round(total/8),levels})
}
const m=model(1,1,[0]);assert.equal(exact(m).answers.length,0);
assert.equal(exact(model(1,1,[-1])).answers.length,1);
assert.equal(exact(model(2,2,[-1,-1,-1,-1])).answers.length,2);
console.log('All audits passed');
