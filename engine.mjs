import { sectorHint } from './sectors.mjs';
import { specialHint, colorHint, colorCountHint, colorAssist, cellName, vertexName, edgeName } from './techniques.mjs';
import { Slitherlink } from './verified.mjs';
const { solveFlat, certificateFlat, answerFlat, localPatternFlat, localFlat, cutFlat, refuteFlat } = Slitherlink.Verified;
export function model(rows, cols, clues) {
  const edges=[], cells=[], vertices=Array.from({length:(rows+1)*(cols+1)},()=>[]);
  const h=(r,c)=>r*cols+c, v=(r,c)=>(rows+1)*cols+r*(cols+1)+c;
  const vertex=(r,c)=>r*(cols+1)+c;
  function add(a,b,r,c,vertical){const i=edges.length;edges.push({a,b,r,c,vertical});vertices[a].push(i);vertices[b].push(i)}
  for(let r=0;r<=rows;r++)for(let c=0;c<cols;c++)add(vertex(r,c),vertex(r,c+1),r,c,false);
  for(let r=0;r<rows;r++)for(let c=0;c<=cols;c++)add(vertex(r,c),vertex(r+1,c),r,c,true);
  for(let r=0;r<rows;r++)for(let c=0;c<cols;c++)cells.push([h(r,c),h(r+1,c),v(r,c),v(r,c+1)]);
  const rules=vertices.map((ids,i)=>({ids,counts:[0,2],name:'頂点の次数',scope:i,kind:'vertex'}));
  cells.forEach((ids,i)=>{if(clues[i]>=0)rules.push({ids,counts:[clues[i]],name:'数字の周囲',scope:i,kind:'cell'})});
  const pairs=[], neighbors=rules.map(()=>[]);
  for(let a=0;a<rules.length;a++)for(let b=a+1;b<rules.length;b++){
    if(rules[a].ids.some(i=>rules[b].ids.includes(i))){
      pairs.push([rules[a],rules[b]]);
      neighbors[a].push(b);neighbors[b].push(a);
    }
  }
  const triples=[], seen=new Set();
  for(let a=0;a<rules.length;a++)for(const b of neighbors[a])for(const c of neighbors[a]){
    if(b>=c)continue;
    const key=[a,b,c].sort((x,y)=>x-y).join(",");
    if(seen.has(key))continue;
    seen.add(key);triples.push([rules[a],rules[b],rules[c]]);
  }
  const numbered=rules.filter(r=>r.kind==="cell");
  return {rows,cols,clues,edges,cells,vertices,rules,pairs,triples,clueEdges:numbered.map(r=>r.ids),clueCounts:numbered.map(r=>r.counts[0])};
}
export const blank=m=>Array(m.edges.length).fill(-1);
function patterns(rule,s) {
  const unknown=rule.ids.filter(i=>s[i]===-1), fixed=rule.ids.filter(i=>s[i]===1).length;
  const values=[];
  for(let mask=0;mask<1<<unknown.length;mask++){
    let n=fixed;for(let j=0;j<unknown.length;j++)n+=(mask>>j)&1;
    if(rule.counts.includes(n))values.push(mask);
  }
  return {unknown,values};
}
function components(m,s) {
  const seen=new Set(), groups=[];
  for(let i=0;i<s.length;i++)if(s[i]===1&&!seen.has(i)){
    const group=[],stack=[i];seen.add(i);
    while(stack.length){const e=stack.pop();group.push(e);for(const v of [m.edges[e].a,m.edges[e].b])for(const j of m.vertices[v])if(s[j]===1&&!seen.has(j)){seen.add(j);stack.push(j)}}
    groups.push(group);
  }
  return groups;
}
function closed(m,s,g){return g.every(i=>[m.edges[i].a,m.edges[i].b].every(v=>m.vertices[v].filter(j=>s[j]===1).length===2))}
function loopConflict(m,s) {
  const groups=components(m,s);
  if(groups.some(g=>closed(m,s,g)))return groups.length>1 || m.rules.some(r=>r.kind==='cell'&&!r.counts.includes(r.ids.filter(i=>s[i]===1).length));
  if(groups.length===0)return s.every(x=>x===0);
  const seen=new Set(),stack=[groups[0][0]];seen.add(stack[0]);
  while(stack.length){const e=stack.pop();for(const v of [m.edges[e].a,m.edges[e].b])for(const j of m.vertices[v])if(s[j]!==0&&!seen.has(j)){seen.add(j);stack.push(j)}}
  return groups.some(g=>g.some(i=>!seen.has(i)));
}
export function valid(m,s){return s.every(x=>x===0||x===1)&&m.rules.every(r=>r.counts.includes(r.ids.filter(i=>s[i]===1).length))&&components(m,s).length===1&& !loopConflict(m,s)}
function basic(m,s,enabled=()=>true){
  for(const r of m.rules){
    const {unknown,values}=patterns(r,s);if(!values.length)return {conflict:true};
    if(!enabled(r))continue;
    const changes=[];unknown.forEach((i,j)=>{const x=(values[0]>>j)&1;if(values.every(v=>((v>>j)&1)===x))changes.push([i,x])});
    if(changes.length){
      const fixed=r.ids.filter(i=>s[i]===1).length;
      let text;
      if(r.kind==='cell'){
        const remaining=r.counts[0]-fixed;
        text=cellName(m,r.scope)+'の'+r.counts[0]+'は線が'+fixed+'本、未確定が'+unknown.length+'辺です。'+
          (remaining===0?'必要本数に達しているので残る辺はすべて×です。':'あと'+remaining+'本必要で、未確定辺も'+unknown.length+'本なので全部線です。');
      }else{
        text=vertexName(m,r.scope)+'には線が'+fixed+'本あり、未確定の辺は'+unknown.length+'本です。'+
          (fixed===2?'線は2本までなので残りは全部×です。':fixed===1?'線の出口があと1本必要で、残る辺は1本なのでそこに線を引きます。':'1本だけでは線が途切れるので、残る1辺は×です。');
      }
      return {changes,scope:r.ids,level:1,name:r.name,text};
    }
  }
  if(loopConflict(m,s))return {conflict:true};
  return null;
}
const marks = state => state.map(v => v + 1);
const graphArgs = (m,state) => [m.edges.length,m.vertices,m.clueEdges,m.clueCounts,marks(state)];

function possibleSide(m,s,first) {
  const side=Array(s.length).fill(0),stack=[first];
  side[first]=1;
  while(stack.length){
    const edge=m.edges[stack.pop()];
    for(const vertex of [edge.a,edge.b]) for(const i of m.vertices[vertex]) {
      if(s[i]!==0&&!side[i]) {side[i]=1;stack.push(i)}
    }
  }
  return side;
}

// Fast proposer for the verified proof checker. The certificate contains every
// discarded branch, every local force, and every accepted/full assignment.
function propose(m,initial,limit) {
  const answers=[],cert=[];
  let nodes=0;
  function visit(s) {
    if(answers.length>=limit)return;
    nodes++;
    for (;;) {
      let changed=false;
      for(let index=0;index<m.rules.length;index++){
        const {unknown,values}=patterns(m.rules[index],s);
        if(!values.length){cert.push([0,index]);return}
        for(let j=0;j<unknown.length;j++){
          const v=(values[0]>>j)&1;
          if(values.every(mask=>((mask>>j)&1)===v)){
            const i=unknown[j];
            cert.push([1,index,i,v]);s[i]=v;changed=true;
          }
        }
      }
      if(changed)continue;
      const groups=components(m,s);
      if(groups.length){
        const side=possibleSide(m,s,groups[0][0]);
        if(groups.some(group=>group.some(i=>!side[i]))){
          cert.push([4,...side]);return;
        }
        if(side.some((v,i)=>!v&&s[i]===-1)){
          cert.push([5,...side]);
          side.forEach((v,i)=>{if(!v)s[i]=0});
          continue;
        }
      }
      break;
    }
    let edge=-1,best=-1;
    for(let i=0;i<s.length;i++)if(s[i]===-1){
      let score=0;
      for(const r of m.rules)if(r.ids.includes(i))score+=5-r.ids.filter(j=>s[j]===-1).length;
      if(score>best){edge=i;best=score}
    }
    if(edge<0){
      cert.push([3]);
      if(valid(m,s))answers.push(s);
      return;
    }
    cert.push([2,edge]);
    for(const v of [1,0]){
      if(answers.length>=limit)break;
      const next=s.slice();next[edge]=v;visit(next);
    }
  }
  visit(initial.slice());
  return {answers,cert,nodes};
}

export function exact(m,initial=blank(m),limit=2) {
  const {answers,cert,nodes}=propose(m,initial,limit);
  const args=graphArgs(m,initial),bools=answers.map(s=>s.map(Boolean));
  const accepted=limit===1&&answers.length===1
    ? answerFlat(...args,bools[0])
    : certificateFlat(...args,bools,cert);
  if(accepted)return {answers,nodes};
  // The fully verified DPLL implementation is an independent fallback.
  const verified=solveFlat(...args,limit).map(s=>s.map(Number));
  return {answers:verified,nodes,fallback:true};
}

function checkedLocal(m,s,h) {
  if(!h||h.conflict)return h;
  const rule=m.rules.find(r=>r.ids===h.scope);
  if(!rule)return null;
  const encoded=marks(s);
  return h.changes.every(([i,v])=>localPatternFlat(rule.ids,rule.counts,encoded,i,Boolean(v)))?h:null;
}

const bitCount=Array.from({length:1<<10},(_,n)=>{
  let total=0;
  for(;n;n>>=1)total+=n&1;
  return total;
});

function localCases(m,s,group,unknown,cases,changes,scope,level){
  const labels=unknown.map((i,j)=>[i,String.fromCharCode(65+j)]);
  const letter=i=>labels.find(([e])=>e===i)?.[1];
  const constraints=group.map(r=>{
    const known=r.ids.filter(i=>s[i]===1).length;
    const remaining=r.ids.filter(i=>s[i]===-1).map(letter).join('・');
    const counts=r.counts.filter(n=>n>=known&&n<=known+r.ids.filter(i=>s[i]===-1).length).map(n=>n-known);
    return (r.kind==='cell'?cellName(m,r.scope)+'（'+r.counts[0]+'）':vertexName(m,r.scope))+'の '+(remaining||'未確定辺なし')+' に必要な線は'+counts.join(' または ')+'本';
  });
  const conclusions=changes.map(([i,v])=>letter(i)+'（'+edgeName(m,i)+'）は'+(v?'線':'×')).join('、');
  return {name:level===2?'数字・頂点の局所配置':'3条件の局所配置',level,changes,scope,labels,
    cases:cases.map(mask=>labels.map(([_,label],j)=>mask&(1<<j)?label+':線':label+':×').join('　')),
    text:constraints.join('。')+'。下の'+cases.length+'通りがこれらの条件を満たし、どの配置でも'+conclusions+'です。'};
}
// A group is a contiguous set of at most three existing constraints.
// Its candidate table concerns only the edges of those constraints.
function jointHint(m,s,groups,level,verify) {
  for(const group of groups){
    const scope=[...new Set(group.flatMap(r=>r.ids))];
    const unknown=scope.filter(i=>s[i]===-1);
    if(!unknown.length||unknown.length>10)continue;
    const rules=group.map(r=>({
      known:r.ids.filter(i=>s[i]===1).length,
      mask:r.ids.reduce((mask,i)=>{
        const j=unknown.indexOf(i);
        return j<0?mask:mask|(1<<j);
      },0),
      counts:r.counts,
    }));
    let count=0,alwaysOn=(1<<unknown.length)-1,everOn=0;
    const cases=[];
    for(let mask=0;mask<1<<unknown.length;mask++){
      if(!rules.every(r=>r.counts.includes(r.known+bitCount[mask&r.mask])))continue;
      count++;alwaysOn&=mask;everOn|=mask;
      if(cases.length<13)cases.push(mask);
    }
    if(!count)return {conflict:true};
    const changes=[];
    unknown.forEach((i,j)=>{
      if(alwaysOn&(1<<j))changes.push([i,1]);
      else if(!(everOn&(1<<j)))changes.push([i,0]);
    });
    if(!changes.length||count>12)continue;
    if(verify&&!changes.every(([i,v])=>localFlat(s.length,group.map(r=>r.ids),group.map(r=>r.counts),marks(s),i,Boolean(v))))continue;
    return localCases(m,s,group,unknown,cases,changes,scope,level);
  }
  return null;
}

// Connectivity is read from the current board. No hypothetical chain is followed.
function connectivityHint(m,s,verify) {
  const first=s.indexOf(1);
  if(first<0)return null;
  const current=possibleSide(m,s,first);
  const outside=s.map((v,i)=>v===-1&&!current[i]?i:-1).filter(i=>i>=0);
  if(outside.length){
    const side=current.map(Boolean);
    const changes=outside.filter(i=>!verify||cutFlat(s.length,m.vertices,marks(s),side,i,false)).map(i=>[i,0]);
    if(changes.length)return {changes,scope:current.flatMap((v,i)=>v?[i]:[]),level:2,
      name:'単一ループ制約',text:'青い領域と外側は×で分断されています。青い領域に既に線があるため、別の領域には線を引けません。'};
  }
  // Closing an existing open path is forbidden if that loop leaves a
  // numbered cell unsatisfied or another drawn segment outside it.
  for(const group of components(m,s)){
    const endpoints=[...new Set(group.flatMap(i=>[m.edges[i].a,m.edges[i].b]))]
      .filter(v=>m.vertices[v].filter(i=>s[i]===1).length===1);
    if(endpoints.length!==2)continue;
    const closing=m.vertices[endpoints[0]].find(i=>s[i]===-1&&m.vertices[endpoints[1]].includes(i));
    if(closing===undefined)continue;
    const loop=[...group,closing], loopSet=new Set(loop);
    const outsideLine=s.some((v,i)=>v===1&&!loopSet.has(i));
    const unsatisfied=m.rules.findIndex(r=>r.kind==='cell'&&!r.counts.includes(r.ids.filter(i=>loopSet.has(i)).length));
    if(!outsideLine&&unsatisfied<0)continue;
    if(verify){
      const trial=s.slice();trial[closing]=1;
      const cert=[];
      for(const vertex of new Set(loop.flatMap(i=>[m.edges[i].a,m.edges[i].b]))){
        for(const i of m.vertices[vertex])if(trial[i]===-1){
          cert.push([1,vertex,i,0]);trial[i]=0;
        }
      }
      const side=possibleSide(m,trial,closing);
      if(outsideLine)cert.push([4,...side]);
      else cert.push([5,...side],[0,unsatisfied]);
      if(!refuteFlat(...graphArgs(m,s),closing,false,cert))continue;
    }
    const evidence=unsatisfied>=0?m.rules[unsatisfied].ids:[];
    return {changes:[[closing,0]],scope:[...group,...evidence],level:2,name:'単一ループ制約',
      text:outsideLine?'青い経路をここで閉じると、別の線が輪の外に残ります。この辺は×です。':'青い経路をここで閉じると、強調した数字の条件が満たされません。この辺は×です。'};
  }  return null;
}

function logicalHint(m,s,verify) {
  const basicStep=basic(m,s);
  if(basicStep?.conflict)return basicStep;
  const special=specialHint(m,s,verify);if(special)return special;
  if(basicStep)return verify?checkedLocal(m,s,basicStep):basicStep;
  return connectivityHint(m,s,verify) ||
    colorHint(m,s,verify) ||
    colorCountHint(m,s,verify) ||
    sectorHint(m,s,verify) ||
    jointHint(m,s,m.pairs,2,verify) ||
    jointHint(m,s,m.triples,3,verify);
}

export function hint(m,s) {
  return logicalHint(m,s,true);
}

function logicalTrace(m,initial,verify) {
  const s=initial.slice(),steps=[];
  while(s.includes(-1)){
    const h=logicalHint(m,s,verify);
    if(!h||h.conflict)break;
    steps.push(h);
    for(const [i,v]of h.changes)s[i]=v;
  }
  const level=Math.max(1,...steps.map(h=>h.level));
  const score=steps.reduce((sum,h,i)=>sum+[0,1,4,12][h.level]+(i>0&&h.level>steps[i-1].level?2:0),0);
  return {steps,solution:s,solved:valid(m,s),level,score};
}

export function trace(m,initial=blank(m)) {
  return logicalTrace(m,initial,true);
}
export function assist(m,s,clue,vertex){for(;;){const h=checkedLocal(m,s,basic(m,s,r=>r.kind==='cell'?clue:vertex));if(!h||h.conflict)return;for(const [i,v]of h.changes)s[i]=v}}

// Run the independent assistants to a fixed point. A contradiction between
// known colors and edges leaves the pre-assistance board intact.
export function applyAuto(m,edges,faces,{clue=false,vertex=false,edgesFromColors=false,colorsFromEdges=false}={}) {
  const nextEdges=edges.slice(),nextFaces=faces.slice();
  const unknown=()=>nextEdges.filter(v=>v===-1).length+nextFaces.filter(v=>v===-1).length;
  const start=unknown();
  let before;
  do{
    before=unknown();
    if(clue||vertex)assist(m,nextEdges,clue,vertex);
    const result=colorAssist(m,nextEdges,nextFaces,edgesFromColors,colorsFromEdges);
    if(result.conflict)return {changed:false,conflict:true};
  }while(unknown()<before);
  const changed=unknown()<start;
  if(changed){
    nextEdges.forEach((v,i)=>edges[i]=v);
    nextFaces.forEach((v,i)=>faces[i]=v);
  }
  return {changed,conflict:false};
}
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
function oriented(m,s){
  const n=m.rows, maps=[];
  if(n!==m.cols)return [m.clues.join(',')+'|'+s.join('')];
  for(let mirror=0;mirror<2;mirror++)for(let rot=0;rot<4;rot++){
    function point(r,c,k){if(mirror)c=k-c;for(let j=0;j<rot;j++)[r,c]=[c,k-r];return [r,c]}
    const clues=Array(n*n),edges=Array(s.length);
    for(let r=0;r<n;r++)for(let c=0;c<n;c++){const [a,b]=point(r,c,n-1);clues[a*n+b]=m.clues[r*n+c]}
    const ids=new Map(m.edges.map((e,i)=>[[e.a,e.b].sort((a,b)=>a-b).join(','),i]));
    m.edges.forEach((e,i)=>{const a=point(Math.floor(e.a/(n+1)),e.a%(n+1),n),b=point(Math.floor(e.b/(n+1)),e.b%(n+1),n);edges[ids.get([a[0]*(n+1)+a[1],b[0]*(n+1)+b[1]].sort((x,y)=>x-y).join(','))]=s[i]});
    maps.push(clues.join(',')+'|'+edges.join(''))
  }return maps;
}
export function generate(n=6,history=[],requested=0){
  for(;;){
    const full=model(n,n,Array(n*n).fill(-1)),inside=Array(n*n).fill(false);
    const boundary=()=>{const s=blank(full).fill(0);inside.forEach((b,i)=>{if(b)for(const e of full.cells[i])s[e]^=1});return s};
    inside[Math.random()*inside.length|0]=true;
    for(let k=0;k<n*n*7;k++){const i=Math.random()*inside.length|0;inside[i]=!inside[i];if(!valid(full,boundary()))inside[i]=!inside[i]}
    const s=boundary();const clues=full.cells.map(es=>es.reduce((a,e)=>a+s[e],0));if(clues.includes(4)||s.filter(x=>x===1).length<n*3)continue;
    const initial=model(n,n,clues);if(!logicalTrace(initial,blank(initial),false).solved)continue;
    const keep = Math.random()<0.45 ? Math.floor(n*n*(0.45+Math.random()*0.5)) : 0;
    for(const i of shuffle([...clues.keys()])){if(clues.filter(v=>v>=0).length<=keep)break;const old=clues[i];clues[i]=-1;const m=model(n,n,clues);if(!logicalTrace(m,blank(m),false).solved)clues[i]=old}
    const m=model(n,n,clues),verified=exact(m);if(verified.answers.length!==1||verified.answers[0].some((v,i)=>v!==s[i]))continue;const log=trace(m);if(!log.solved||requested&&log.level!==requested)continue;
    const variants=oriented(m,s),signature=variants.slice().sort()[0];
    if(history.some(old=>variants.some(v=>{const [a,b]=v.split('|'),[c,d]=old.split('|');if(b.length!==d.length)return false;return [...b].filter((x,i)=>x!==d[i]).length<Math.max(5,n)||a===c})))continue;
    return {n,clues,solution:s,signature,level:log.level,score:log.score,steps:log.steps};
  }
}
