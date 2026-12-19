import {generate,model,exact,trace} from './engine.mjs';
self.onmessage=({data:d})=>{
 try{
  if(d.type==='generate')self.postMessage({id:d.id,puzzle:generate(d.n,d.history,d.level)});
  else{const m=model(d.rows,d.cols,d.clues);self.postMessage({id:d.id,result:exact(m),log:trace(m)})}
 }catch(error){self.postMessage({id:d.id,error:String(error)})}
};
