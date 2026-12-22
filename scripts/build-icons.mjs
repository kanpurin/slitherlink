import { mkdirSync, writeFileSync } from 'node:fs';
import { deflateSync } from 'node:zlib';

// Slitherlink icon in the same navy, light grey and gold series palette.
// The loop is the boundary of a diamond-shaped region of a 5×5 grid.
const size=1536;
const navy=[48,74,112],paper=[245,247,251],white=[255,255,255];
const grid=[187,199,213],outline=[83,96,120],gold=[213,154,34];
const glyphs={
  0:['111','101','101','101','111'],
  1:['010','110','010','010','111'],
  2:['111','001','111','100','111'],
  3:['111','001','111','001','111'],
};
function makeMaster(maskable=false){
  const pixels=Buffer.alloc(size*size*3);
  pixels.fill(Buffer.from(navy));
  // The maskable foreground fits inside Android's circular safe area.
  const foreground=maskable ? 0.8 : 1,scale=size/512*foreground;
  const margin=(size-size*foreground)/2;
  const at=value=>Math.round(margin+value*scale);
  function rect(x,y,w,h,color){
    const left=at(x),right=at(x+w),top=at(y),bottom=at(y+h);
    const rgb=Buffer.from(color);
    for(let row=top;row<bottom;row++){
      pixels.fill(rgb,(row*size+left)*3,(row*size+right)*3);
    }
  }
  function panel(x,y,w,h,r,color){
    const left=at(x),right=at(x+w),top=at(y),bottom=at(y+h),radius=r*scale;
    for(let row=top;row<bottom;row++)for(let col=left;col<right;col++){
      const dx=Math.max(left+radius-col,0,col-(right-radius));
      const dy=Math.max(top+radius-row,0,row-(bottom-radius));
      if(dx*dx+dy*dy<=radius*radius){
        const i=(row*size+col)*3;
        pixels[i]=color[0];pixels[i+1]=color[1];pixels[i+2]=color[2];
      }
    }
  }
  function digit(v,cx,cy,color=navy){
    glyphs[v].forEach((row,r)=>[...row].forEach((bit,c)=>{
      if(bit==='1')rect(cx-7.5+5*c,cy-12.5+5*r,5,5,color);
    }));
  }
  panel(80,80,352,352,28,paper);
  const origin=116,cell=56,inside=(r,c)=>Math.abs(r-2)+Math.abs(c-2)<=2;
  rect(origin,origin,cell*5,cell*5,white);
  for(let i=0;i<=5;i++){
    rect(origin+i*cell-1,origin,2,cell*5,grid);
    rect(origin,origin+i*cell-1,cell*5,2,grid);
  }
  const vertices=new Set();
  function edge(r1,c1,r2,c2){
    const x=origin+Math.min(c1,c2)*cell,y=origin+Math.min(r1,r2)*cell;
    rect(x-5,y-5,(c1===c2?0:cell)+10,(r1===r2?0:cell)+10,navy);
    vertices.add(r1+','+c1);vertices.add(r2+','+c2);
  }
  for(let r=0;r<5;r++)for(let c=0;c<5;c++){
    if(!inside(r,c))continue;
    if(!inside(r-1,c))edge(r,c,r,c+1);
    if(!inside(r+1,c))edge(r+1,c,r+1,c+1);
    if(!inside(r,c-1))edge(r,c,r+1,c);
    if(!inside(r,c+1))edge(r,c+1,r+1,c+1);
  }
  for(let r=0;r<=5;r++)for(let c=0;c<=5;c++){
    panel(origin+c*cell-4,origin+r*cell-4,8,8,4,vertices.has(r+','+c)?navy:outline);
  }
  const clueCells=[[0,2],[2,0],[2,4],[4,2],[0,1],[1,4],[3,0],[4,3],[2,2]];
  for(const [r,c] of clueCells){
    const count=[[r-1,c],[r+1,c],[r,c-1],[r,c+1]].filter(([y,x])=>inside(y,x)!==inside(r,c)).length;
    digit(count,origin+(c+.5)*cell,origin+(r+.5)*cell,r===2&&c===2?gold:navy);
  }
  return pixels;
}
function resize(master,width){
  const result=Buffer.alloc(width*width*3);
  for(let y=0;y<width;y++)for(let x=0;x<width;x++){
    const x0=Math.floor(x*size/width),x1=Math.floor((x+1)*size/width);
    const y0=Math.floor(y*size/width),y1=Math.floor((y+1)*size/width);
    const count=(x1-x0)*(y1-y0),sum=[0,0,0];
    for(let yy=y0;yy<y1;yy++)for(let xx=x0;xx<x1;xx++){
      const i=(yy*size+xx)*3;
      for(let c=0;c<3;c++)sum[c]+=master[i+c];
    }
    const i=(y*width+x)*3;
    for(let c=0;c<3;c++)result[i+c]=Math.round(sum[c]/count);
  }
  return result;
}
function crc32(bytes){
  let value=0xffffffff;
  for(const byte of bytes){
    value^=byte;
    for(let i=0;i<8;i++)value=(value>>>1)^((value&1)?0xedb88320:0);
  }
  return (value^0xffffffff)>>>0;
}
function chunk(name,data){
  const type=Buffer.from(name),header=Buffer.alloc(4),crc=Buffer.alloc(4);
  header.writeUInt32BE(data.length);crc.writeUInt32BE(crc32(Buffer.concat([type,data])));
  return Buffer.concat([header,type,data,crc]);
}
function png(pixels,width){
  const header=Buffer.alloc(13);
  header.writeUInt32BE(width,0);header.writeUInt32BE(width,4);header[8]=8;header[9]=2;
  const scanlines=Buffer.alloc(width*(width*3+1));
  for(let y=0;y<width;y++)pixels.copy(scanlines,y*(width*3+1)+1,y*width*3,(y+1)*width*3);
  return Buffer.concat([
    Buffer.from([137,80,78,71,13,10,26,10]),chunk('IHDR',header),
    chunk('IDAT',deflateSync(scanlines,{level:9})),chunk('IEND',Buffer.alloc(0)),
  ]);
}
mkdirSync('icons',{recursive:true});
const master=makeMaster();
for(const [name,width] of [['apple-touch-icon',180],['icon-192',192],['icon-512',512],['favicon-32',32]]){
  writeFileSync('icons/'+name+'.png',png(resize(master,width),width));
}
writeFileSync('icons/icon-maskable-512.png',png(resize(makeMaster(true),512),512));
console.log('Generated home-screen and browser icons.');
