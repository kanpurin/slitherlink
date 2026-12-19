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
  const pairs=[]; for(let a=0;a<rules.length;a++)for(let b=a+1;b<rules.length;b++)if(rules[a].ids.some(i=>rules[b].ids.includes(i)))pairs.push([rules[a],rules[b]]);
  return {rows,cols,clues,edges,cells,vertices,rules,pairs};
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
    if(changes.length)return {changes,scope:r.ids,level:1,name:r.name,text:r.kind==='cell'?'数字 '+r.counts[0]+' の周りには線が '+r.ids.filter(i=>s[i]===1).length+' 本、未確定の辺が '+unknown.length+' 本あります。条件を満たす組合せで一致する辺が確定します。':'各頂点の線は0本か2本です。現在の線は '+r.ids.filter(i=>s[i]===1).length+' 本、未確定の辺は '+unknown.length+' 本。可能な接続で一致する辺が確定します。'};
  }
  if(loopConflict(m,s))return {conflict:true};
  return null;
}
function propagate(m,s){for(;;){const h=basic(m,s);if(!h)return true;if(h.conflict)return false;for(const [i,v] of h.changes)s[i]=v}}
export function exact(m,initial=blank(m),limit=2){
  const answers=[];let nodes=0;
  function search(s){if(answers.length>=limit)return;nodes++;if(!propagate(m,s))return;
    let edge=-1,best=-1;for(let i=0;i<s.length;i++)if(s[i]===-1){let score=0;for(const r of m.rules)if(r.ids.includes(i))score+=5-r.ids.filter(j=>s[j]===-1).length;if(score>best){edge=i;best=score}}
    if(edge<0){if(valid(m,s))answers.push(s);return}
    for(const v of [1,0]){const t=s.slice();t[edge]=v;search(t)}
  }
  search(initial.slice());return {answers,nodes};
}
export function hint(m,s,deep=true){
  const b=basic(m,s);if(b)return b;
  for(const pair of m.pairs){
    const scope=[...new Set(pair.flatMap(r=>r.ids))], unknown=scope.filter(i=>s[i]===-1);
    if(!unknown.length)continue;
    const candidates=[],t=s.slice();
    for(let mask=0;mask<1<<unknown.length;mask++){
      unknown.forEach((i,j)=>t[i]=(mask>>j)&1);
      if(pair.every(r=>r.counts.includes(r.ids.filter(i=>t[i]===1).length)))candidates.push(mask);
    }
    if(!candidates.length)return {conflict:true};
    const changes=[];unknown.forEach((i,j)=>{const x=(candidates[0]>>j)&1;if(candidates.every(v=>((v>>j)&1)===x))changes.push([i,x])});
    if(changes.length)return {changes,scope,level:2,name:"隣接制約の組合せ",text:"隣接する数字や頂点の条件を同時に満たす線の組合せを調べると、この辺がすべての組合せで一致します。"};
  }
  for(let i=0;i<s.length;i++)if(s[i]===-1){
    for(const v of [1,0]){const t=s.slice();t[i]=v;
      if(loopConflict(m,t))return {changes:[[i,1-v]],scope:[i,...components(m,s).flat()],level:2,name:'単一ループ制約',text:'この辺を仮に '+(v?'線':'×')+' にすると、輪が分断されるか途中で閉じます。反対の状態が確定します。'};
      if(!propagate(m,t))return {changes:[[i,1-v]],scope:[i,...t.map((x,j)=>x!==s[j]&&j!==i?j:-1).filter(j=>j>=0)],level:3,name:'連鎖矛盾',text:'この辺を仮定して数字と頂点の制約を繰り返すと矛盾します。反対の状態が確定します。'};
    }
  }
  if(deep){const {answers}=exact(m,s);if(!answers.length)return {conflict:true};
    for(let i=0;i<s.length;i++)if(s[i]===-1){const v=answers[0][i],t=s.slice();t[i]=1-v;if(!exact(m,t,1).answers.length)return {changes:[[i,v]],scope:[i],level:4,name:'背理法（完全探索）',text:'反対の状態では成立する輪が存在しません。全ての分岐を調べて確定しました。'}}
  }
  return null;
}
export function trace(m,initial=blank(m)){const s=initial.slice(),steps=[];while(s.includes(-1)){const h=hint(m,s);if(!h||h.conflict)break;steps.push(h);for(const [i,v]of h.changes)s[i]=v}const level=Math.max(1,...steps.map(h=>h.level));const score=steps.reduce((sum,h,i)=>sum+[0,1,4,12,32][h.level]+(i>0&&h.level>steps[i-1].level?2:0),0);return {steps,solution:s,solved:valid(m,s),level,score}}
export function assist(m,s,clue,vertex){for(;;){const h=basic(m,s,r=>r.kind==='cell'?clue:vertex);if(!h||h.conflict)return;for(const [i,v]of h.changes)s[i]=v}}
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
    if(exact(model(n,n,clues)).answers.length!==1)continue;
    const keep = Math.random()<0.45 ? Math.floor(n*n*(0.45+Math.random()*0.5)) : 0;
    for(const i of shuffle([...clues.keys()])){if(clues.filter(v=>v>=0).length<=keep)break;const old=clues[i];clues[i]=-1;const m=model(n,n,clues);if(exact(m).answers.length!==1)clues[i]=old}
    const m=model(n,n,clues),log=trace(m);if(!log.solved||requested&&log.level!==requested)continue;
    const variants=oriented(m,s),signature=variants.slice().sort()[0];
    if(history.some(old=>variants.some(v=>{const [a,b]=v.split('|'),[c,d]=old.split('|');if(b.length!==d.length)return false;return [...b].filter((x,i)=>x!==d[i]).length<Math.max(5,n)||a===c})))continue;
    return {n,clues,solution:s,signature,level:log.level,score:log.score,steps:log.steps};
  }
}



