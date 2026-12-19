import { runPuzzleJob } from './jobs.mjs';
import { edgeName } from './techniques.mjs';
import {model,blank,valid,hint,applyAuto} from './engine.mjs';
const root=document.querySelector('#app'),solver=location.pathname.endsWith('solver.html'),$=id=>document.getElementById(id);
root.innerHTML=`<header><span class="brand">◇</span><h1>スリザーリンク${solver?' ソルバー':''}</h1><span id="difficulty" class="badge">準備中</span></header>
<p class="intro">数字の周りに線を引き、ひとつの輪を作りましょう。</p>
${solver?'<form id="form"><label for="input">盤面を入力</label><p>1行に1段、0〜3は数字、空白マスは . と入力してください。</p><textarea id="input">.2.3\n3.2.\n.1.2\n2.3.</textarea><div class="actions"><button class="primary">解く</button><button type="button" id="cancel">中止</button></div></form><p id="solverStatus" role="status"></p>':''}
<div class="toolbar"><span id="remaining"></span>${solver?'':'<select id="size" aria-label="盤面サイズ"><option value="5">5 × 5</option><option value="6" selected>6 × 6</option><option value="7">7 × 7</option></select>'}<button id="undo">Undo</button><button id="reset">リセット</button></div>
<div id="board" aria-label="盤面"></div><p id="status" role="status"></p>
<div class="mode" aria-label="入力モード"><button id="lineMode" aria-pressed="true">線</button><button id="crossMode" aria-pressed="false">×</button><button id="outsideMode" class="color-mode outside-mode" aria-pressed="false">外側</button><button id="insideMode" class="color-mode inside-mode" aria-pressed="false">内側</button></div>
<div class="actions"><button id="hint" aria-expanded="false" aria-controls="hintPanel">ヒント</button><button id="new" class="primary">${solver?'解答を表示':'新しい問題'}</button></div>
<label class="option"><input type="checkbox" id="auto">数字から確定する辺を自動補助</label>
<label class="option"><input type="checkbox" id="autoVertex">頂点から確定する辺を自動補助</label>
<label class="option"><input type="checkbox" id="autoEdgesFromColors">色分けから線・×を自動確定</label>
<label class="option"><input type="checkbox" id="autoColorsFromEdges">線・×から内外の色を自動確定</label>
<section id="hintPanel" hidden><p id="hintText"></p><p id="hintColors" class="hint-colors" hidden></p><ol id="hintCases" class="hint-cases" hidden></ol><button id="apply">反映する</button> <button id="closeHint">閉じる</button></section>
<details><summary>ルール・操作方法</summary><p>点と点を結ぶ線で一つの閉じた輪を作ります。数字はそのマスを囲む線の本数です。輪は交差・分岐できません。</p><p>辺をタップして線、ダブルタップまたは右クリックで×。ドラッグで連続入力。線・×モードも選択できます。</p><p>内側（橙）・外側（青）モードではマスをタップして色を付けます。同じ色をタップすると消え、ドラッグで連続して塗れます。補助をオンにすると、同じ色の間は×、反対色の間は線として相互に確定できます。</p></details>
<details id="proof"><summary>論理的な推論ログ</summary><ol id="proofList"></ol></details>
<footer><a href="./${solver?'index':'solver'}.html">${solver?'ゲームに戻る':'盤面を入力して解く'}</a> · <a href="https://github.com/kanpurin/slitherlink">GitHub</a> · <a href="./LICENSE">Apache-2.0</a></footer>`;
let m,state=[],faceState=[],colorConflict=false,undo=[],current=null,puzzle=null,mode=1,worker=null,fallbackTimer=null,fallbackMode=false,ready=null,waiting=false,serial=0,drag=null,lastTap=null,answer=null;
let past=[];try{past=JSON.parse(localStorage.getItem('slitherlink-history')||'[]')}catch{}
const labels=['','初級','中級','上級'];
const blankFaces=m=>Array(m.rows*m.cols).fill(-1);
const colorMode=()=>mode==='outside'||mode==='inside';
const colorValue=()=>mode==='inside'?1:0;
function render(){
 if(!m)return;
 const scale=44,pad=12,w=m.cols*scale+pad*2,h=m.rows*scale+pad*2,parts=[];
 const at=(r,c)=>[pad+c*scale,pad+r*scale];
 for(let r=0;r<m.rows;r++)for(let c=0;c<m.cols;c++){
   const i=r*m.cols+c, manual=faceState[i];
   const hinted=current?.colors?.[i];
   const color=hinted===0||hinted===1?hinted:manual;
   const colorLabel=manual===0?'外側':manual===1?'内側':'色なし';
   const role=colorMode()?` role="button" tabindex="0" aria-label="${r+1}行${c+1}列のマス ${colorLabel}"`:'';
   parts.push(`<g class="face-cell" data-face="${i}"${role}><rect class="face-fill ${color===0||color===1?'face-color color-'+color:''} ${hinted===0||hinted===1?'face-hint':'face-manual'}" x="${pad+c*scale+2}" y="${pad+r*scale+2}" width="${scale-4}" height="${scale-4}" rx="4"/></g>`);
   const n=m.clues[i];
   if(n>=0)parts.push(`<text class="clue" x="${pad+(c+.5)*scale}" y="${pad+(r+.5)*scale}">${n}</text>`);
 } m.edges.forEach((e,i)=>{const [x,y]=at(e.r,e.c),x2=x+(e.vertical?0:scale),y2=y+(e.vertical?scale:0),cx=(x+x2)/2,cy=(y+y2)/2;
 const l=(cls)=>`<line class="${cls}" x1="${x}" y1="${y}" x2="${x2}" y2="${y2}"/>`;
 parts.push(`<g data-edge="${i}" class="edge ${current?.changes.some(a=>a[0]===i)?'target':current?.scope.includes(i)?'premise':''}" tabindex="${colorMode()?-1:0}" role="button" aria-label="${e.r+1}行${e.c+1}列 ${e.vertical?'縦':'横'}の辺 ${state[i]===1?'線':state[i]===0?'×':'未確定'}">${l('guide')}${state[i]===1?l('mark'):state[i]===0?`<path class="cross" d="M${cx-5} ${cy-5}l10 10m0 -10l-10 10"/>`:''}${l('hit')}</g>`)});
 if(current?.labels)for(const [i,label] of current.labels){
   const e=m.edges[i],x=pad+e.c*scale+(e.vertical?0:scale/2),y=pad+e.r*scale+(e.vertical?scale/2:0);
   parts.push(`<circle class="edge-label-bg" cx="${x}" cy="${y}" r="8"/><text class="edge-label" x="${x}" y="${y}">${label}</text>`);
 } if(current?.sectors)for(const sector of current.sectors){
   const [a,b]=sector.ids.map(i=>m.edges[i]);
   if(!a||!b)continue;
   const v=[a.a,a.b].find(i=>i===b.a||i===b.b);
   if(v===undefined)continue;
   const point=i=>[i%(m.cols+1),Math.floor(i/(m.cols+1))];
   const [c,r]=point(v),[ca,ra]=point(a.a===v?a.b:a.a),[cb,rb]=point(b.a===v?b.b:b.a);
   const [x,y]=at(r,c),dx=ca+cb-2*c,dy=ra+rb-2*r;
   if(!dx&&!dy)continue;
   const cx=x+dx*11,cy=y+dy*11,label=sector.counts.join('/');
   parts.push(`<path class="sector-arc" d="M${x+(ca-c)*11} ${y+(ra-r)*11}Q${cx} ${cy} ${x+(cb-c)*11} ${y+(rb-r)*11}"/><rect class="sector-badge" x="${cx-label.length*3.3-2}" y="${cy-5.5}" width="${label.length*6.6+4}" height="11" rx="4"/><text class="sector-label" x="${cx}" y="${cy}">${label}</text>`);
 } for(let r=0;r<=m.rows;r++)for(let c=0;c<=m.cols;c++){const [x,y]=at(r,c);parts.push(`<circle class="dot" cx="${x}" cy="${y}" r="3"/>`)}
 $('board').classList.toggle('color-input',colorMode());
 $('board').innerHTML=`<svg viewBox="0 0 ${w} ${h}" aria-label="スリザーリンク盤面">${parts.join('')}</svg>`;
 $('remaining').textContent='線 '+state.filter(x=>x===1).length+' 本';
 const done=valid(m,state.map(v=>v===1?1:0));$('status').textContent=colorConflict?'線・×と内外の色に矛盾があります。':done?'クリア！ おめでとうございます。':colorMode()?'マスをタップ・ドラッグして色分け。同じ色をタップすると消去。':'タップで線、ダブルタップで×';
 $('undo').disabled=!undo.length;$('hint').disabled=done;
}
function close(){current=null;$('hintPanel').hidden=true;$('hint').setAttribute('aria-expanded','false')}
function auto(){
 if(!m)return;
 const result=applyAuto(m,state,faceState,{
   clue:$('auto').checked,vertex:$('autoVertex').checked,
   edgesFromColors:$('autoEdgesFromColors').checked,colorsFromEdges:$('autoColorsFromEdges').checked,
 });
 colorConflict=result.conflict;
}
function save(){
 undo.push({edges:state.slice(),faces:faceState.slice(),colorConflict});
 lastTap=null;
 close();
}
function mark(i,value){state[i]=value;render()}
function paint(i,value){faceState[i]=value;render()}
function finish(){auto();render()}
function setMode(v){
 mode=v;
 lastTap=null;
 const modes={lineMode:1,crossMode:0,outsideMode:'outside',insideMode:'inside'};
 for(const [id,value] of Object.entries(modes))$(id).setAttribute('aria-pressed',v===value);
 render();
}
$('lineMode').onclick=()=>setMode(1);
$('crossMode').onclick=()=>setMode(0);
$('outsideMode').onclick=()=>setMode('outside');
$('insideMode').onclick=()=>setMode('inside');
function edgeAt(x,y){return document.elementFromPoint(x,y)?.closest('[data-edge]')?.dataset.edge}
function faceAt(x,y){return document.elementFromPoint(x,y)?.closest('[data-face]')?.dataset.face}
$('board').addEventListener('pointerdown',e=>{
 if(!m||e.button!==0)return;
 const isFace=colorMode(),i=isFace?faceAt(e.clientX,e.clientY):edgeAt(e.clientX,e.clientY);
 if(i==null)return;
 e.preventDefault();
 const id=+i;
 if(!isFace&&lastTap&&lastTap.i===id&&performance.now()-lastTap.time<320){
   state=lastTap.before.edges.slice();faceState=lastTap.before.faces.slice();lastTap=null;close();
   mark(id,state[id]===0?-1:0);finish();return;
 }
 const before={edges:state.slice(),faces:faceState.slice()};
 save();
 const selected=isFace?colorValue():mode;
 const value=(isFace?faceState:state)[id]===selected?-1:selected;
 drag={id:e.pointerId,kind:isFace?'face':'edge',seen:new Set([id]),value,moved:false,start:id,before};
 $('board').setPointerCapture(e.pointerId);
 if(isFace)paint(id,value);else mark(id,value);
});
$('board').addEventListener('pointermove',e=>{
 if(!drag||drag.id!==e.pointerId)return;
 const isFace=drag.kind==='face';
 const i=isFace?faceAt(e.clientX,e.clientY):edgeAt(e.clientX,e.clientY);
 if(i==null||drag.seen.has(+i))return;
 drag.seen.add(+i);drag.moved=true;
 if(isFace)paint(+i,drag.value);else mark(+i,drag.value);
});
function end(e){
 if(!drag||drag.id!==e.pointerId)return;
 const isFace=drag.kind==='face';
 lastTap=!isFace&&!drag.moved&&e.type==='pointerup'?{i:drag.start,time:performance.now(),before:drag.before}:null;
 drag=null;
 finish();
}
$('board').addEventListener('pointerup',end);
$('board').addEventListener('pointercancel',end);
$('board').addEventListener('contextmenu',e=>{
 e.preventDefault();
 if(!m)return;
 if(colorMode()){
   const i=e.target.closest('[data-face]')?.dataset.face;
   if(i==null||faceState[i]===-1)return;
   save();paint(+i,-1);finish();return;
 }
 const i=e.target.closest('[data-edge]')?.dataset.edge;
 if(i==null)return;
 save();mark(+i,state[i]===0?-1:0);finish();
});
$('board').addEventListener('keydown',e=>{
 if(!['Enter',' '].includes(e.key))return;
 const isFace=colorMode(),attr=isFace?'data-face':'data-edge';
 const i=e.target.closest('['+attr+']')?.getAttribute(attr);
 if(i==null)return;
 e.preventDefault();save();
 if(isFace){const v=colorValue();paint(+i,faceState[i]===v?-1:v);finish()}
 else{const v=e.key==='Enter'?1:0;mark(+i,state[i]===v?-1:v);finish()}
 $('board').querySelector('['+attr+'="'+i+'"]')?.focus();
});
$('undo').onclick=()=>{
 if(!undo.length)return;
 const previous=undo.pop();state=previous.edges;faceState=previous.faces;colorConflict=previous.colorConflict;
 lastTap=null;close();render();
};
$('reset').onclick=()=>{if(!m)return;save();state=blank(m);faceState=blankFaces(m);finish()};for(const id of ['auto','autoVertex','autoEdgesFromColors','autoColorsFromEdges'])$(id).onchange=()=>{if(!m)return;if($(id).checked){save();finish()}else{if(!$('autoEdgesFromColors').checked&&!$('autoColorsFromEdges').checked)colorConflict=false;render()}};
function show(h){
 current=h;
 $('hintText').textContent=h?h.name+' — '+h.text:'現在の盤面から確定できる局所的な一手は見つかりませんでした。';
 const colors=$('hintColors');colors.hidden=!h?.colorLegend;colors.textContent=h?.colorLegend||'';
 const cases=$('hintCases');cases.replaceChildren();cases.hidden=!h?.cases?.length;
 for(const text of h?.cases||[]){const li=document.createElement('li');li.textContent=text;cases.append(li)} $('apply').hidden=!h;
 $('hintPanel').hidden=false;
 $('hint').setAttribute('aria-expanded','true');
 render();
}
$('hint').onclick=()=>{
 if(!m)return;
 if(!$('hintPanel').hidden){close();render();return}
 const h=hint(m,state);
 if(h?.conflict){
   show(null);
   $('hintText').textContent='盤面の数字や線の条件に矛盾があります。';
   return;
 }
 show(h);
};$('apply').onclick=()=>{if(!current)return;const h=current;save();for(const [i,v]of h.changes)state[i]=v;finish()};
$('closeHint').onclick=()=>{close();render()};
function displayLog(steps){
 $('proofList').replaceChildren();
 for(const h of steps){
  const li=document.createElement('li');
  li.textContent=h.name+' — '+h.text+'（'+h.changes.length+'辺）';
  if(h.cases?.length){
   const detail=document.createElement('details'),summary=document.createElement('summary'),list=document.createElement('ol'),legend=document.createElement('p');
   summary.textContent='局所配置';
   legend.textContent=(h.labels||[]).map(([i,label])=>label+'＝'+edgeName(m,i)).join('、');
   for(const text of h.cases){const row=document.createElement('li');row.textContent=text;list.append(row)}
   detail.append(summary,legend,list);li.append(detail);
  }
  $('proofList').append(li);
 }
}function load(p){puzzle=p;m=model(p.n,p.n,p.clues);state=blank(m);faceState=blankFaces(m);colorConflict=false;undo=[];lastTap=null;drag=null;close();auto();$('difficulty').textContent=labels[p.level];$('difficulty').title='推論スコア '+p.score;displayLog(p.steps);render();past.push(p.signature);past=past.slice(-128);try{localStorage.setItem('slitherlink-history',JSON.stringify(past))}catch{}}
function stopJob(){
 serial++;
 worker?.terminate();
 worker=null;
 if(fallbackTimer!==null)clearTimeout(fallbackTimer);
 fallbackTimer=null;
}
function startJob(job,onResult){
 stopJob();
 const id=serial;
 let fellBack=false;
 const complete=data=>{
   if(id!==serial)return;
   worker?.terminate();worker=null;
   fallbackTimer=null;
   onResult(data);
 };
 const onFallback=event=>{
   if(id!==serial||fellBack)return;
   fellBack=true;
   if(event?.preventDefault)event.preventDefault();
   worker?.terminate();worker=null;
   fallbackMode=true;
   // Keep the UI responsive when background workers are unavailable.
   if(job.type==='generate'&&!waiting)return;
   $('status').textContent='互換モードで計算中…';
   fallbackTimer=setTimeout(()=>{
     if(id!==serial)return;
     fallbackTimer=null;
     complete(runPuzzleJob(job));
   },20);
 };
 if(fallbackMode){onFallback();return}
 try{
   worker=typeof __SLITHERLINK_WORKER_URL__!=='undefined'
     ?new Worker(__SLITHERLINK_WORKER_URL__)
     :new Worker('./worker.mjs',{type:'module'});
   worker.onmessage=({data})=>data.error?onFallback():complete(data);
   worker.onerror=onFallback;
   worker.onmessageerror=onFallback;
   worker.postMessage(job);
 }catch(error){onFallback(error)}
}
function request(){
 const n=+$('size').value;
 ready=null;
 startJob({type:'generate',n,history:past,level:0},data=>{
   if(data.error){
     waiting=false;
     $('new').disabled=false;
     $('status').textContent='問題を生成できませんでした。「新しい問題」で再試行できます。';
     return;
   }
   ready=data.puzzle;
   if(waiting){
     waiting=false;
     load(ready);
     $('new').disabled=false;
     request();
   }
 });
}
function next(){
 if(ready){load(ready);request();return}
 waiting=true;
 $('new').disabled=true;
 $('status').textContent='問題を生成中…';
 if(!worker&&fallbackTimer===null)request();
}
if(!solver){
 $('new').onclick=next;
 $('size').onchange=()=>{
   waiting=true;ready=null;
   $('new').disabled=true;
   $('status').textContent='問題を生成中…';
   request();
 };
 $('new').disabled=true;waiting=true;
 $('status').textContent='問題を生成中…';
 request();
}
else {
 $('difficulty').textContent='自由入力';$('new').onclick=()=>{if(!answer)return;save();state=answer.slice();finish()};
 $('cancel').onclick=()=>{stopJob();$('solverStatus').textContent='中止しました。'};
 $('form').onsubmit=e=>{e.preventDefault();const rows=$('input').value.trim().split(/\r?\n/).map(s=>s.replace(/\s/g,''));if(!rows.length||!rows[0].length||rows.some(r=>r.length!==rows[0].length||!/^[.0-3]+$/.test(r))){$('solverStatus').textContent='長方形の盤面を . と 0〜3 で入力してください。';return}
 const clues=rows.flatMap(r=>[...r].map(c=>c==='.'?-1:+c));m=model(rows.length,rows[0].length,clues);state=blank(m);faceState=blankFaces(m);colorConflict=false;undo=[];lastTap=null;drag=null;answer=null;close();auto();render();$('solverStatus').textContent='探索中…';
 startJob({type:'solve',rows:m.rows,cols:m.cols,clues},data=>{
   if(data.error){$('solverStatus').textContent='探索できませんでした。入力を確認して再試行してください。';return}
   const a=data.result.answers;
   $('solverStatus').textContent=['解なし','唯一解','複数解'][a.length];
   answer=a[0];displayLog(data.log.steps);
   if(answer){state=answer.slice();finish()}
 });
 };
}
