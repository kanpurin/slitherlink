import { Slitherlink } from './verified.mjs';
const { localFlat, refuteFlat, parityFlat, colorCountFlat, colorXor } = Slitherlink.Verified;

const marks = s => s.map(v => v + 1);
const opposite = [1,0,3,2]; // top, bottom, left, right
const cellName = (m,i) => (Math.floor(i/m.cols)+1)+'行'+(i%m.cols+1)+'列';
const vertexName = (m,i) => '上から'+(Math.floor(i/(m.cols+1))+1)+'番目、左から'+(i%(m.cols+1)+1)+'番目の点';
const edgeName = (m,i) => {
  const e=m.edges[i];
  return (e.r+1)+'行'+(e.c+1)+'列の'+(e.vertical?'縦':'横')+'辺';
};
const faceName = (m,i) => i===m.cells.length?'盤面の外側':cellName(m,i)+'のマス';
const at = (m,r,c) => r>=0&&r<m.rows&&c>=0&&c<m.cols?r*m.cols+c:-1;
const ruleFor = (m,i) => m.rules.find(r=>r.kind==='cell'&&r.scope===i);
const touching = (m,i,v) => m.cells[i].filter(e=>m.vertices[v].includes(e));
const away = (m,i,v) => m.cells[i].filter(e=>!m.vertices[v].includes(e));
const graphArgs = (m,s) => [s.length,m.vertices,m.clueEdges,m.clueCounts,marks(s)];

function offer(m,s,verify,group,targets,name,text,level=2) {
  const changes=targets.filter(([i])=>s[i]===-1&&i!==undefined);
  if(!changes.length)return null;
  if(verify&&!changes.every(([i,v])=>localFlat(s.length,group.map(r=>r.ids),group.map(r=>r.counts),marks(s),i,Boolean(v))))return null;
  return {name,text,level,changes,scope:[...new Set(group.flatMap(r=>r.ids))]};
}

function closingTwoThrees(m,s,a,b,edge,verify) {
  if(s[edge]!==-1)return null;
  const ra=ruleFor(m,a), rb=ruleFor(m,b);
  const perimeter=[...new Set([...ra.ids,...rb.ids])].filter(i=>i!==edge);
  if(perimeter.some(i=>s[i]===0))return null;
  const set=new Set(perimeter);
  const anotherLine=s.some((v,i)=>v===1&&!set.has(i));
  const unsatisfied=m.rules.findIndex(r=>r.kind==='cell'&&!r.counts.includes(r.ids.filter(i=>set.has(i)).length));
  if(!anotherLine&&unsatisfied<0)return null;
  if(verify){
    const trial=s.slice();trial[edge]=0;
    const cert=[];
    for(const rule of [ra,rb]){
      const ri=m.rules.indexOf(rule);
      for(const i of rule.ids)if(trial[i]===-1){cert.push([1,ri,i,1]);trial[i]=1}
    }
    for(const v of new Set(perimeter.flatMap(i=>[m.edges[i].a,m.edges[i].b]))){
      if(m.vertices[v].filter(i=>trial[i]===1).length>2){cert.push([0,v]);break}
      for(const i of m.vertices[v])if(trial[i]===-1){cert.push([1,v,i,0]);trial[i]=0}
    }
    if(cert[cert.length-1]?.[0]!==0){
      const side=s.map((_,i)=>set.has(i)?1:0);
      if(anotherLine)cert.push([4,...side]);
      else cert.push([5,...side],[0,unsatisfied]);
    }
    if(!refuteFlat(...graphArgs(m,s),edge,true,cert))return null;
  }
  const evidence=unsatisfied>=0?m.rules[unsatisfied].ids:[];
  const extra=anotherLine?s.flatMap((v,i)=>v===1&&!set.has(i)?[i]:[]):[];
  return {name:'隣接する3',level:2,changes:[[edge,1]],scope:[...perimeter,...evidence,...extra],
    text:cellName(m,a)+'と'+cellName(m,b)+'の3は、共通辺を×にすると外周6辺が全部つながります。'+
      (anotherLine?'それでは別の線が輪の外に残ります。':'それでは'+cellName(m,m.rules[unsatisfied].scope)+'の数字が満たされません。')+
      '共通辺には線が必要です。'};
}

export function specialHint(m,s,verify) {
  for(let a=0;a<m.cells.length;a++){
    const n=m.clues[a];
    if(n<0)continue;
    const r=Math.floor(a/m.cols),c=a%m.cols,ra=ruleFor(m,a);
    for(const [dr,dc] of [[0,1],[1,0],[1,1],[1,-1]]){
      const b=at(m,r+dr,c+dc);
      if(b<0)continue;
      const other=m.clues[b],rb=ruleFor(m,b);
      if(!rb)continue;
      if(n===3&&other===3&&(dr===0||dc===0)){
        const common=ra.ids.find(i=>rb.ids.includes(i));
        const far=[ra.ids[opposite[ra.ids.indexOf(common)]],rb.ids[opposite[rb.ids.indexOf(common)]]];
        const group=[ra,rb,m.rules[m.edges[common].a],m.rules[m.edges[common].b]];
        const h=offer(m,s,verify,group,far.map(i=>[i,1]),'隣接する3',
          cellName(m,a)+'と'+cellName(m,b)+'の3が辺を共有しています。共通辺の両端では線は2本までです。一方の3で、共通辺から最も遠い辺が×だと、その3の残り3辺が線になり、隣の3が必要な3本を確保できません。したがって外側の2辺は線です。');
        if(h)return h;
        const center=closingTwoThrees(m,s,a,b,common,verify);if(center)return center;
      }
      if((n===0&&other===3)||(n===3&&other===0)){
        const zero=n===0?a:b, three=n===3?a:b;
        const common=m.cells[zero].find(i=>m.cells[three].includes(i));
        if(common!==undefined){
          const h=offer(m,s,verify,[ra,rb],[[common,0],...m.cells[three].filter(i=>i!==common).map(i=>[i,1])],
            '隣接する0と3',cellName(m,zero)+'は0なので共通辺は×です。'+cellName(m,three)+'の3は残る3辺すべてが線になります。');
          if(h)return h;
        }else if(dr&&dc){
          const v=(r+1)*(m.cols+1)+c+(dc===1?1:0);
          const h=offer(m,s,verify,[ra,rb,m.rules[v]],touching(m,three,v).map(i=>[i,1]),
            '斜めの0と3',cellName(m,zero)+'の0から共有する角へ線は来ません。'+cellName(m,three)+'の3はその角の2辺を両方×にできず、頂点の次数は0か2なので、角の2辺は両方とも線です。');
          if(h)return h;
        }
      }
      if(dr&&dc&&n===1&&other===1){
        const v=(r+1)*(m.cols+1)+c+(dc===1?1:0);
        for(const [source,target] of [[a,b],[b,a]]){
          if(!touching(m,source,v).every(i=>s[i]===0))continue;
          const h=offer(m,s,verify,[ra,rb,m.rules[v]],touching(m,target,v).map(i=>[i,0]),
            '斜めの1',cellName(m,source)+'の1は共有する角の2辺がどちらも×です。共有点の次数は0本か2本なので、'+
            cellName(m,target)+'の1の角も両方線か両方×です。1は線を2本使えないため、角の2辺とも×になります。');
          if(h)return h;
        }
      }
      if(dr&&dc&&((n===1&&other===3)||(n===3&&other===1))){
        const one=n===1?a:b,three=n===3?a:b;
        const v=(r+1)*(m.cols+1)+c+(dc===1?1:0);
        if(away(m,one,v).every(i=>s[i]===0)){
          const h=offer(m,s,verify,[ra,rb,m.rules[v]],away(m,three,v).map(i=>[i,1]),
            '斜めの1と3',cellName(m,one)+'の1の外側2辺が×なので、共有する角にはちょうど1本の線が来ます。'+
            '共有点には合計2本必要なため、'+cellName(m,three)+'の3側の角も1本です。3の残り2本は共有角と反対側に引きます。');
          if(h)return h;
        }
      }      if(n===3&&other===3&&dr&&dc){
        const v=(r+1)*(m.cols+1)+c+(dc===1?1:0);
        const h=offer(m,s,verify,[ra,rb,m.rules[v]],[...away(m,a,v),...away(m,b,v)].map(i=>[i,1]),
          '斜めの3',cellName(m,a)+'と'+cellName(m,b)+'の3は同じ角に接しています。各3は共有する角の2辺のうち少なくとも1本が線で、点には2本しか集まれません。各3が角で使うのはちょうど1本なので、共有角と反対側の4辺が線です。');
        if(h)return h;
      }
    }
    // 3-2-3 on a diagonal: the middle 2 transfers a single entry to its opposite corner.
    if(n===3)for(const dc of [-1,1]){
      const middle=at(m,r+1,c+dc), b=at(m,r+2,c+2*dc);
      if(middle<0||b<0||m.clues[middle]!==2||m.clues[b]!==3)continue;
      const v1=(r+1)*(m.cols+1)+c+(dc===1?1:0);
      const v2=(r+2)*(m.cols+1)+c+(dc===1?2:-1);
      const group=[ra,ruleFor(m,middle),ruleFor(m,b),m.rules[v1],m.rules[v2]];
      const h=offer(m,s,verify,group,[...away(m,a,v1),...away(m,b,v2)].map(i=>[i,1]),
        '斜めの3・2・3','斜めに並ぶ3・2・3を見ます。両端の3は中央の2に接する角で少なくとも1本の線を使います。各共有角には2本までしか集まれないため、中央の2が各角で使えるのは最大1本です。中央の2は合計2本必要なので、両方の角でちょうど1本ずつ使います。両端の3も共有角では1本ずつとなり、それぞれ外向きの2辺が線です。',3);
      if(h)return h;
    }
    const corners=[r*(m.cols+1)+c,r*(m.cols+1)+c+1,(r+1)*(m.cols+1)+c,(r+1)*(m.cols+1)+c+1];
    for(const v of corners){
      const inner=touching(m,a,v),outer=m.vertices[v].filter(i=>!inner.includes(i));
      const outerKnown=outer.every(i=>s[i]!==-1);
      if(!outerKnown)continue;
      const entering=outer.filter(i=>s[i]===1).length;
      const far=away(m,a,v);
      const boardCorner=m.vertices[v].length===2;
      if(boardCorner&&n===2){
        const endVertices=inner.map(i=>m.edges[i].a===v?m.edges[i].b:m.edges[i].a);
        const external=endVertices.flatMap(j=>m.vertices[j].filter(i=>!ra.ids.includes(i)));
        const boundary=external.filter(i=>m.edges[i].vertical?(m.edges[i].c===0||m.edges[i].c===m.cols):(m.edges[i].r===0||m.edges[i].r===m.rows));
        const h=offer(m,s,verify,[ra,m.rules[v],...endVertices.map(j=>m.rules[j])],boundary.map(i=>[i,1]),
          '盤面の角の2',cellName(m,a)+'の2は盤面の角にあります。角の2辺は両方線か両方×です。両方線なら反対側の2辺は×、両方×なら反対側の2辺は線です。どちらの配置でも、境界上の2つの点では線が1本だけ来ているので、2の外へ続く境界辺が出口になります。');
        if(h)return h;
      }
      if(entering===0&&(n===1||n===3)){
        const h=offer(m,s,verify,[ra,m.rules[v]],inner.map(i=>[i,n===3?1:0]),
          boardCorner?'盤面の角の'+n:n+'の角の折り返し',
          cellName(m,a)+'の'+n+'に接する'+vertexName(m,v)+'には外から線が来ません。角の2辺は両方線か両方×になります。'+(n===1?'1は2本使えないので両方×です。':'3は残り2辺だけでは足りないので両方線です。'));
        if(h)return h;
      }
      if(entering===1){
        const target=n===1?far.map(i=>[i,0]):n===3?far.map(i=>[i,1]):n===2?far.filter(i=>s[i]===-1&&far.some(j=>s[j]!==-1)).map(i=>[i,1-s[far.find(j=>s[j]!==-1)]]):[];
        const h=offer(m,s,verify,[ra,m.rules[v]],target,
          n+'への進入',cellName(m,a)+'の'+n+'の角へ線が1本入っています。その角の2辺のうちちょうど1本を使うので、反対側の2辺には'+(n-1)+'本必要です。'+(n===2?'反対側で既に確定した辺と合わせて、残りの辺が決まります。':''));
        if(h)return h;
      }
    }
  }
  return null;
}

function dual(m) {
  const outside=m.cells.length,faces=m.edges.map(()=>[]);
  m.cells.forEach((ids,i)=>ids.forEach(e=>faces[e].push(i)));
  faces.forEach(f=>{if(f.length===1)f.push(outside)});
  const adjacency=Array.from({length:outside+1},()=>[]);
  faces.forEach(([a,b],i)=>{adjacency[a].push([b,i]);adjacency[b].push([a,i])});
  return {outside,faces,adjacency};
}

function faceColors(m,s,graph) {
  const groups=Array(graph.outside+1).fill(-1),colors=groups.slice();
  for(const start of [graph.outside,...m.cells.keys()]){
    if(groups[start]!==-1)continue;
    const queue=[start];groups[start]=start;colors[start]=0;
    for(let k=0;k<queue.length;k++)for(const [j,e] of graph.adjacency[queue[k]]){
      if(s[e]===-1||groups[j]!==-1)continue;
      groups[j]=start;colors[j]=colors[queue[k]]^s[e];queue.push(j);
    }
  }
  return {groups,colors};
}

function knownPath(graph,s,from,to) {
  const parent=Array(graph.outside+1).fill(null),queue=[from];
  parent[from]=[-1,-1];
  for(let k=0;k<queue.length&&parent[to]===null;k++){
    for(const [j,e] of graph.adjacency[queue[k]]){
      if(s[e]===-1||parent[j]!==null)continue;
      parent[j]=[queue[k],e];queue.push(j);
    }
  }
  if(parent[to]===null)return null;
  const edges=[],faces=[to];
  for(let j=to;j!==from;){const [p,e]=parent[j];edges.push(e);faces.push(p);j=p}
  return {edges,faces};
}

function vertexCut(m,boundary) {
  const side=Array(m.vertices.length).fill(-1),queue=[0];side[0]=0;
  for(let k=0;k<queue.length;k++){
    const v=queue[k];
    for(const i of m.vertices[v]){
      const e=m.edges[i],j=e.a===v?e.b:e.a;
      const next=side[v]^(boundary.has(i)?1:0);
      if(side[j]===-1){side[j]=next;queue.push(j)}
      else if(side[j]!==next)return null;
    }
  }
  return m.vertices.filter((_,i)=>side[i]===1);
}

export function colorHint(m,s,verify) {
  const graph=dual(m),{groups,colors}=faceColors(m,s,graph);
  for(let i=0;i<s.length;i++){
    if(s[i]!==-1)continue;
    const [a,b]=graph.faces[i];
    if(groups[a]!==groups[b])continue;
    const path=knownPath(graph,s,a,b);
    if(!path)continue;
    const v=path.edges.reduce((acc,e)=>acc^s[e],0);
    if(verify){
      const chosen=vertexCut(m,new Set([...path.edges,i]));
      if(!chosen||!parityFlat(m.vertices,chosen,marks(s),i,Boolean(v)))continue;
    }
    const absolute=groups[a]===graph.outside;
    const crosses=path.edges.filter(e=>s[e]===1).length;
    return {name:'内外の色分け',level:3,changes:[[i,v]],scope:path.edges,
      colors:colors.slice(0,m.cells.length).map((color,j)=>groups[j]===groups[a]?color:-1),
      colorLegend:absolute?'青＝外側、橙＝内側':'青・橙＝互いに異なる側（内外はまだ未確定）',
      text:faceName(m,a)+'から'+faceName(m,b)+'へ、青く強調した確定済みの辺をたどります。×を越えても側は同じ、線を越えると側が入れ替わります。この経路は線を'+crosses+'回越えるので、両側は'+(v?'反対の色':'同じ色')+'です。したがって、赤い'+edgeName(m,i)+'は'+(v?'線':'×')+'になります。'};
  }
  return null;
}


// Two already related neighboring faces impose an equality or inequality
// between the two corresponding edges of a numbered cell. Combine these
// fixed color relations with that cell's clue, considering its four edges.
export function colorCountHint(m,s,verify) {
  const graph=dual(m),{groups,colors}=faceColors(m,s,graph);
  for(const clue of m.rules.filter(r=>r.kind==='cell')){
    if(!clue.ids.some(i=>s[i]===-1))continue;
    const neighbors=clue.ids.map(i=>graph.faces[i].find(j=>j!==clue.scope));
    const relationsByGroup=new Map();
    for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
      if(groups[neighbors[a]]!==groups[neighbors[b]])continue;
      const pair=[clue.ids[a],clue.ids[b]];
      if(pair.every(i=>s[i]!==-1))continue;
      const path=knownPath(graph,s,neighbors[a],neighbors[b]);
      if(!path)continue;
      const boundary=new Set();
      for(const i of [...path.edges,...pair])boundary.has(i)?boundary.delete(i):boundary.add(i);
      const cut=vertexCut(m,boundary);
      if(!cut)continue;
      const group=groups[neighbors[a]];
      if(!relationsByGroup.has(group))relationsByGroup.set(group,[]);
      relationsByGroup.get(group).push({pair,bit:colors[neighbors[a]]^colors[neighbors[b]],cut,path:path.edges,
        description:faceName(m,neighbors[a])+'と'+faceName(m,neighbors[b])});
    }
    for(const [group,relations] of relationsByGroup){
      const candidates=[];
      for(let mask=0;mask<16;mask++){
        const values=clue.ids.map((_,j)=>(mask>>j)&1);
        if(values.reduce((a,v)=>a+v,0)!==clue.counts[0])continue;
        if(!clue.ids.every((i,j)=>s[i]===-1||s[i]===values[j]))continue;
        if(relations.every(r=>(values[clue.ids.indexOf(r.pair[0])]^values[clue.ids.indexOf(r.pair[1])])===r.bit))candidates.push(values);
      }
      if(!candidates.length)continue;
      const changes=clue.ids.flatMap((i,j)=>s[i]===-1&&candidates.every(c=>c[j]===candidates[0][j])?[[i,candidates[0][j]]]:[]);
      if(!changes.length)continue;
      if(verify&&!changes.every(([i,v])=>colorCountFlat(...graphArgs(m,s),
        relations.map(r=>r.pair),relations.map(r=>Boolean(r.bit)),relations.map(r=>r.cut),
        m.rules.indexOf(clue),i,Boolean(v))))continue;
      const scope=[...new Set([...clue.ids,...relations.flatMap(r=>r.path)])];
      const descriptions=relations.map(r=>r.description+'は'+(r.bit?'反対側':'同じ側')+'なので、'+
        r.pair.map(i=>edgeName(m,i)).join('と')+'は'+(r.bit?'一方だけ線':'両方線か両方×')+'です。');
      const count=clue.counts[0],relation=relations[0];
      const mainReason=count===1
        ? (relation.bit?'反対色の2辺だけで1本を使います。残り2辺に線は引けません。':'同じ色の2辺に両方線を引くと2本になり、1を超えます。したがって、その2辺は両方×です。')
        : count===3
          ? (relation.bit?'反対色の2辺のうち線は1本です。3にするには残り2辺とも線が必要です。':'同じ色の2辺を両方×にすると残り2辺では3本に届きません。この2辺は両方線です。')
          : 'これらの色の関係と未確定辺の本数を同時に満たす配置を調べると、残りの辺が確定します。';
      const names=['上','下','左','右'];
      const layouts=candidates.map(values=>'配置：'+values.map((v,j)=>names[j]+'＝'+(v?'線':'×')).join('、'));      return {name:'数字と内外の色分け',level:3,changes,scope,
        colors:colors.slice(0,m.cells.length).map((color,j)=>groups[j]===group?color:-1),
        colorLegend:group===graph.outside?'青＝外側、橙＝内側':'青・橙＝互いに異なる側（内外はまだ未確定）',
        cases:[...descriptions,...layouts],
        text:cellName(m,clue.scope)+'の'+clue.counts[0]+'に隣接する色を見ます。'+mainReason+'下の関係も合わせると、'+
          changes.map(([i,v])=>edgeName(m,i)+'は'+(v?'線':'×')).join('、')+'と決まります。'};
    }
  }
  return null;
}

// The outside of the rectangle is always color 0. Each known edge/color
// determines the third member of the relation edge = colorA XOR colorB.
// Existing marks are never overwritten; a conflicting transaction is rejected.
export function colorAssist(m,edges,faces,edgesFromColors,colorsFromEdges) {
  if(!edgesFromColors&&!colorsFromEdges)return {changed:false,conflict:false};
  const graph=dual(m),nextEdges=edges.slice(),nextFaces=faces.slice();
  const read=i=>i===graph.outside?0:nextFaces[i];
  const xor=(a,b)=>Number(colorXor(Boolean(a),Boolean(b)));
  let any=false,changed;
  do{
    changed=false;
    for(let i=0;i<graph.faces.length;i++){
      const [a,b]=graph.faces[i],ca=read(a),cb=read(b),edge=nextEdges[i];
      if(ca!==-1&&cb!==-1){
        const v=xor(ca,cb);
        if(edge!==-1&&edge!==v)return {changed:false,conflict:true};
        if(edgesFromColors&&edge===-1){nextEdges[i]=v;changed=true}
      }else if(colorsFromEdges&&edge!==-1){
        if(ca!==-1&&cb===-1&&b!==graph.outside){
          nextFaces[b]=xor(ca,edge);changed=true;
        }else if(cb!==-1&&ca===-1&&a!==graph.outside){
          nextFaces[a]=xor(cb,edge);changed=true;
        }
      }
    }
    any ||= changed;
  }while(changed);
  if(any){
    nextEdges.forEach((v,i)=>edges[i]=v);
    nextFaces.forEach((v,i)=>faces[i]=v);
  }
  return {changed:any,conflict:false};
}
export { cellName, vertexName, edgeName };
