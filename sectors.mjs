import { Slitherlink } from './verified.mjs';
import { cellName, vertexName, edgeName } from './techniques.mjs';
const { sectorFlat } = Slitherlink.Verified;

const geometries = new WeakMap();

function geometry(m) {
  if (geometries.has(m)) return geometries.get(m);
  const nodes=[], byKey=new Map(), links=[], linkKeys=new Set();
  function sector(edges) {
    const ids=edges.slice().sort((a,b)=>a-b), key=ids.join(',');
    if(!byKey.has(key)){byKey.set(key,nodes.length);nodes.push(ids)}
    return byKey.get(key);
  }
  function link(a,b,rule) {
    const key=[Math.min(a,b),Math.max(a,b),rule].join(',');
    if(a!==b&&!linkKeys.has(key)){linkKeys.add(key);links.push({a,b,rule})}
  }
  m.cells.forEach((edges,cell)=>{
    const corners=[[edges[0],edges[2]],[edges[0],edges[3]],[edges[1],edges[2]],[edges[1],edges[3]]];
    const nodesAtCorner=corners.map(sector);
    const ri=m.rules.findIndex(r=>r.kind==='cell'&&r.scope===cell);
    if(ri>=0){link(nodesAtCorner[0],nodesAtCorner[3],ri);link(nodesAtCorner[1],nodesAtCorner[2],ri)}
    for(let k=0;k<4;k++){
      const pair=corners[k],e=m.edges[pair[0]];
      const vertex=[e.a,e.b].find(v=>m.vertices[v].includes(pair[1]));
      const other=m.vertices[vertex].filter(i=>!pair.includes(i));
      link(nodesAtCorner[k],sector(other),vertex);
    }
  });
  const result={nodes,links};
  geometries.set(m,result);
  return result;
}

function initialDomain(ids,s) {
  const on=ids.filter(i=>s[i]===1).length,unknown=ids.filter(i=>s[i]===-1).length;
  return Array.from({length:unknown+1},(_,i)=>on+i);
}
const countText=counts=>counts.join('・')+'本';
const pairText=(m,ids)=>ids.length?ids.map(i=>edgeName(m,i)).join('と'):'盤面外（0本）';

function targetChanges(ids,domain,s) {
  const unknown=ids.filter(i=>s[i]===-1);
  if(!unknown.length)return [];
  const on=ids.filter(i=>s[i]===1).length;
  if(domain.every(v=>v===on))return unknown.map(i=>[i,0]);
  if(domain.every(v=>v===on+unknown.length))return unknown.map(i=>[i,1]);
  return [];
}

// Propagate sets of possible line counts (0, 1 or 2) across clue/vertex
// boundaries. Each update depends on exactly one existing board constraint
// and earlier facts about its two complementary sectors.
export function sectorHint(m,s,verify) {
  const {nodes,links}=geometry(m);
  const base=m.rules.length;
  const domains=nodes.map(ids=>initialDomain(ids,s)), latest=nodes.map(()=>-1), facts=[];
  function narrow(a,b,ri) {
    const before=domains[a],other=domains[b],rule=m.rules[ri];
    const after=before.filter(x=>other.some(y=>rule.counts.includes(x+y)));
    if(after.length===before.length)return false;
    if(!after.length)return 'conflict';
    const dependencies=[ri,latest[a],latest[b]].filter(i=>i>=0);
    const description=(rule.kind==='cell'?cellName(m,rule.scope)+'の'+rule.counts[0]:vertexName(m,rule.scope)+'（次数0または2）')+
      '：'+pairText(m,nodes[b])+'には'+countText(other)+'の可能性。'+pairText(m,nodes[a])+'は従来'+countText(before)+'でしたが、合計本数から'+countText(after)+'に絞られます。';
    facts.push({ids:nodes[a],counts:after,premises:[...new Set(dependencies)],description,rule:ri,other:nodes[b]});
    latest[a]=base+facts.length-1;
    domains[a]=after;
    return true;
  }
  function makeHint(a) {
    const changes=targetChanges(nodes[a],domains[a],s);
    if(!changes.length||latest[a]<base)return null;
    const chosen=[],seen=new Set(),renumber=new Map();
    function collect(index){
      if(index<base||seen.has(index))return;
      seen.add(index);
      const f=facts[index-base];
      for(const p of f.premises)collect(p);
      renumber.set(index,base+chosen.length);
      chosen.push(f);
    }
    collect(latest[a]);
    const premises=chosen.map(f=>f.premises.map(i=>i<base?i:renumber.get(i)));
    const final=[renumber.get(latest[a])];
    if(verify&&!changes.every(([i,v])=>sectorFlat(s.length,m.vertices,m.clueEdges,m.clueCounts,s.map(x=>x+1),
      chosen.map(f=>f.ids),chosen.map(f=>f.counts),premises,final,i,Boolean(v))))return null;
    const twos=new Set(chosen.filter(f=>m.rules[f.rule].kind==='cell'&&m.rules[f.rule].counts[0]===2).map(f=>f.rule));
    const twoCells=[...twos].map(i=>m.rules[i].scope);
    const diagonal=twoCells.some(a=>twoCells.some(b=>Math.abs(Math.floor(a/m.cols)-Math.floor(b/m.cols))===1&&Math.abs(a%m.cols-b%m.cols)===1));
    const name=diagonal?'斜めの2の連鎖':twos.size?'2の角の線数':'角の2辺の線数',
      scope=[...new Set(chosen.flatMap(f=>[...f.ids,...f.other]))];
    const last=new Map();
    for(const f of chosen){if(f.ids.length===2)last.set(f.ids.join(','),{ids:f.ids,counts:f.counts})}
    const firstThree=chosen.find(f=>m.rules[f.rule].kind==='cell'&&m.rules[f.rule].counts[0]===3);
    const endRule=m.rules[chosen[chosen.length-1].rule];
    const startCell=firstThree?m.rules[firstThree.rule].scope:-1;
    const dr=Math.floor(endRule.scope/m.cols)-Math.floor(startCell/m.cols),dc=endRule.scope%m.cols-startCell%m.cols;
    const isThreeChain=diagonal&&firstThree&&endRule.kind==='cell'&&endRule.counts[0]===3&&
      Math.abs(dr)===Math.abs(dc)&&Math.abs(dr)>=3&&
      Array.from({length:Math.abs(dr)-1},(_,k)=>startCell+(k+1)*(Math.sign(dr)*m.cols+Math.sign(dc)))
        .every(cell=>twoCells.includes(cell));
    const explanation=isThreeChain
      ? cellName(m,m.rules[firstThree.rule].scope)+'の3は角で最低1本使います。共有点の反対側の2は最大1本、その2の反対角は最低1本です。斜めの2の列をこの形でたどると、'+cellName(m,endRule.scope)+'の3の接する角は最大1本になります。3なので最低1本も必要で、反対角は2本です。'
      : twos.size?'2の一方の角に入る線が1本なら反対の角も1本です。角の本数が0本・2本の場合も、2の合計本数から反対側が決まります。':'角の2辺をひと組として、数字と頂点の本数から組ごとの可能性を絞ります。';    return {name,level:3,changes,scope,sectors:[...last.values()],
      cases:chosen.map(f=>f.description),
      text:explanation+
        '紫の角の数字は可能な線の本数（0/1なら0本か1本）です。下の順に本数を伝えると、'+pairText(m,nodes[a])+'は'+countText(domains[a])+'です。'+
        changes.map(([i,v])=>edgeName(m,i)+'は'+(v?'線':'×')).join('、')+'になります。'};
  }
  for(;;){
    let changed=false;
    for(const {a,b,rule} of links)for(const [from,to] of [[a,b],[b,a]]){
      const result=narrow(from,to,rule);
      if(result==='conflict')return {conflict:true};
      if(result){changed=true;const h=makeHint(from);if(h)return h}
    }
    if(!changed)return null;
  }
}
