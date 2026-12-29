'use strict';
(() => {
const $=id=>document.getElementById(id), W=448,H=224,N=16,K=127,TAU=Math.PI*2;
function ctx(el=document.createElement('canvas')){
  el.width=W;el.height=H;
  const c=el.getContext('2d',{willReadFrequently:true});
  c.globalCompositeOperation='source-over';c.imageSmoothingEnabled=false;return c
}
const screen=ctx($('screen')),scratch=ctx($('scratch')),cap=ctx();
// All artwork is generated once. Rasterize the original shapes into binary masks.
function maskAt(index){
 const c=ctx(),a=index*TAU/N;
 const white='#fff',ink='#000';
 const ellipse=(x,y,rx,ry,paint=white,ang=0)=>{
   c.beginPath();c.ellipse(x,y,rx,ry,ang,0,TAU);c.fillStyle=paint;c.fill()
 };
 const disk=(x,y,r,paint)=>ellipse(x,y,r,r,paint);
 const path=(svg,paint=white)=>{c.fillStyle=paint;c.fill(new Path2D(svg))};
 const curve=(rx,ry,width,paint,from=0,to=TAU)=>{
   c.beginPath();c.ellipse(0,0,rx,ry,0,from,to);
   c.strokeStyle=paint;c.lineWidth=width;c.stroke()
 };
 const flare=(x,y,r)=>{
   c.save();c.translate(x,y);c.scale(r,r);
   path('M0,-1 Q.1,-.1 1,0 Q.1,.1 0,1 Q-.1,.1 -1,0 Q-.1,-.1 0,-1');c.restore()
 };
 c.fillStyle=ink;c.fillRect(0,0,W,H);
 let seed=23;
 const rnd=()=>((seed=seed*16807%2147483647)/2147483647);
 for(let i=0;i<155;i++){
   const x=rnd()*W,y=rnd()*H;if(Math.hypot(x-224,y-112)<64)continue;
   const r=rnd()*1.05+.38;
   if(i%11===0)flare(x,y,4+2.5*Math.cos(a+i));else disk(x,y,r)
 }
 // Orbit guide and a small crescent.
 for(let j=0;j<90;j++)disk(224+166*Math.cos(TAU*j/90),112+78*Math.sin(TAU*j/90),.96);
 disk(41,43,14);disk(46,38,13,ink);
 flare(60,30,5);flare(390,165,8+Math.sin(a)*2);flare(99,159,7);
 // Saturn. Cut a dark stripe before drawing the near side of its ring.
 c.save();c.translate(224,112);c.rotate(-.32);
 curve(99,19,5,white,Math.PI,TAU);
 disk(0,0,55,ink);disk(0,0,52);
 c.save();c.beginPath();c.arc(0,0,50,0,TAU);c.clip();
 for(const [h,t] of [[-36,2],[-28,5],[-17,2],[30,4],[40,2]]){
   c.beginPath();c.moveTo(-55,h-6);c.quadraticCurveTo(0,h+8,55,h-6);
   c.strokeStyle=ink;c.lineWidth=t;c.stroke()
 }
 const drift=20*Math.sin(a);
 ellipse(-15+drift,-10,11,4,ink);ellipse(-15+drift,-10,6,1.6);
 c.restore();curve(99,19,14,ink,0,Math.PI);curve(99,19,6,white,0,Math.PI);
 curve(110,24,2,white,.05,Math.PI-.05);c.restore();
 // Rocket aligned with the local tangent. Exhaust flickers with the phase.
 c.save();c.translate(224+166*Math.cos(a),112+78*Math.sin(a));
 c.rotate(Math.atan2(78*Math.cos(a),-166*Math.sin(a)));c.scale(1.14,1.14);
 ellipse(-1,0,30,14,ink);
 path('M-15,-6 Q-18,-16 -28,-17 L-22,-6 L-22,6 L-28,17 Q-18,16 -15,6 Z');
 const fire=32+4*Math.cos(5*a);
 path('M-24,-3 L-'+fire+',0 L-24,3 Z');
 path('M-19,-7 Q11,-14 26,0 Q11,14 -19,7 Z');
 c.fillStyle=ink;c.fillRect(-15,-10,3,20);
 disk(6,0,6,ink);disk(6,0,3);
 c.restore();
 const data=c.getImageData(0,0,W,H),p=data.data;
 for(let j=0;j<p.length;j+=4){
   const yes=p[j]>=128;
   p[j]=p[j+1]=p[j+2]=yes?255:0;p[j+3]=Number(yes)
 }
 c.putImageData(data,0,0);return {bitmap:c.canvas,mask:p}
}
const layers=Array.from({length:N},(_,i)=>maskAt(i));
const black=cap.createImageData(W,H);
for(let i=3;i<black.data.length;i+=4)black.data[i]=1;
cap.putImageData(black,0,0);
const M=N*K, TOTAL=M+1, fmt=n=>String(n).padStart(2,'0'), formatNumber=n=>n.toLocaleString('en-US');
const count=(n,word)=>formatNumber(n)+' '+word+(n===1?'':'s');
const sources=Object.freeze(Array.from({length:TOTAL},(_,i)=>i===M?cap.canvas:layers[Math.floor(i/K)].bitmap));
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
function range(lo,hi){
 if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<1||lo>hi||hi>M)throw Error('Invalid range.');
 return Object.freeze({lo,hi})
}
function preset(i){return range(i*K+1,(i+1)*K)}
function presetId(pair){
 if(!pair || pair.hi%K || pair.hi-pair.lo+1!==K)return -1;
 return pair.hi/K-1
}
// Emitted at each real drawImage call. Positive IDs go to the main canvas,
// negative IDs to the isolated buffer. Zero transfers that buffer to the main canvas.
function compose(pair){
 const log=[], main=screen.canvas;
 screen.fillStyle='#7f7f7f';screen.fillRect(0,0,W,H);
 scratch.clearRect(0,0,W,H);
 for(let id=1;id<=TOTAL;id++){
   const isolated=pair && id>=pair.lo && id<=pair.hi;
   const dest=isolated?scratch:screen;
   dest.drawImage(sources[id-1],0,0);
   log.push(dest.canvas===main?id:-id);
   if(pair && id===pair.hi){screen.drawImage(scratch.canvas,0,0);log.push(0)}
 }
 return log
}
function inspect(log){
 let index=0,lo=0,hi=0,transfers=0,ordered=true;
 for(const n of log){
   if(!n){transfers++;ordered &&= hi===index && hi>0 && transfers===1;continue}
   ordered &&= Math.abs(n)===index+1;index++;
   if(n<0){
     if(!lo)lo=index;
     ordered &&= !transfers && (index===lo||index===hi+1);
     hi=index;
   }else if(lo&&!transfers)ordered=false;
 }
 ordered &&= index===TOTAL && transfers===Number(!!lo) && log.at(-1)===TOTAL;
 const inside=lo?hi-lo+1:0;
 return {ordered,index,lo,hi,inside,transfers,main:index-inside+transfers,
         before:lo?lo-1:TOTAL,after:hi?TOTAL-hi:0}
}
// This model never supplies output pixels to either canvas. Each signature
// tells us which of the 16 fixed binary masks cover this pixel.
const signature=new Uint16Array(W*H);
for(let m=0;m<N;m++)for(let i=0;i<signature.length;i++){
 signature[i]|=layers[m].mask[i*4+3]<<m
}
const patterns=[...new Set(signature)], expected=new Uint8Array(65536), opacity=new Uint8Array(65536);
function predict(pair){
 const start=pair?pair.lo-1:0,end=pair?pair.hi:0;
 const weights=layers.map((_,i)=>Math.max(0,Math.min(end,(i+1)*K)-Math.max(start,i*K)));
 const before=(1<<Math.ceil(start/K))-1;
 for(const bits of patterns){
   let hits=0;
   for(let i=0;i<N;i++)if(bits&(1<<i))hits+=weights[i];
   const a=Math.min(128,hits),d=bits&before?128:127;
   opacity[bits]=a;expected[bits]=Math.max(127,a+Math.floor((d*(255-a)+127)/255)-1)
 }
}
function measure(pair){
 predict(pair);
 const p=screen.getImageData(0,0,W,H).data, q=scratch.getImageData(0,0,W,H).data;
 let wrong=0,lights=0,other=0,scratchErrors=0;
 const seen=new Uint8Array(256);
 for(let i=0;i<signature.length;i++){
   const k=i*4,bits=signature[i],goal=expected[bits];
   wrong+=Number(p[k]!==goal||p[k+1]!==goal||p[k+2]!==goal||p[k+3]!==255);
   scratchErrors+=Number(q[k+3]!==opacity[bits]);
   if(p[k]===190)lights++;
   if(p[k]!==127&&p[k]!==190)other++;
   seen[p[k]]=1
 }
 const tones=[];seen.forEach((b,i)=>{if(b)tones.push(i)});
 return {wrong,lights,other,scratchErrors,tones}
}
const buttons=[],lo=$('lo'),hi=$('hi'),rail=$('rail'),band=$('band');
let current=null,last=preset(12),timer=null,latest=null,drag=null;
const span=(a,b)=>a===b?String(a):a+'…'+b;
function fullExpression(log){
 let s='Gray',inGroup=false;
 for(const n of log){
   if(!n){s+=')';inGroup=false;continue}
   s+=' → ';
   if(n<0&&!inGroup){s+='(';inGroup=true}
   s+='L'+Math.abs(n)
 }
 return s
}
function callRows(log){
 const rows=[];
 for(const n of log){
  const id=Math.abs(n),source=id===TOTAL?'Black':!n?'Group':'Mask '+fmt(Math.ceil(id/K));
  const destination=n<0?'Group':'Main',prev=rows.at(-1);
  if(prev && prev.source===source && prev.destination===destination && prev.last+1===id){
    prev.last=id;prev.count++
  }else rows.push({first:id,last:id,source,destination,count:1});
 }
 return rows
}
function showTrace(){
 if(!$('inspect').open)return;
 const {log,stats}=latest;
 $('calls').textContent='drawImage · Main '+formatNumber(stats.main)+' · Group '+formatNumber(stats.inside);
 const fragment=document.createDocumentFragment();
 for(const row of callRows(log)){
   const line=document.createElement('tr');
   if(!row.first||row.destination==='Group')line.className='isolated';
   for(const value of [row.first?span(row.first,row.last):'↳',row.source,row.destination,row.count]){
     const cell=document.createElement('td');cell.textContent=value;line.append(cell)
   }
   fragment.append(line)
 }
 $('rows').replaceChildren(fragment);
 if($('full').open)$('expanded').textContent=fullExpression(log)
}
function render(pair){
 const log=compose(pair), stats=inspect(log),selected=presetId(pair),measured=measure(pair);
 const {inside,ordered,index,before,after,transfers}=stats;
 if(!ordered||stats.lo!==(pair?.lo||0)||stats.hi!==(pair?.hi||0))throw Error('Draw order changed.');
 current=pair;if(pair)last=pair;
 latest={pair,selected,stats,log,measured};
 $('clear').setAttribute('aria-pressed',String(!pair));
 for(const [i,b] of buttons.entries()){
   b.setAttribute('aria-pressed',String(i===selected));
   b.classList.toggle('part',!!pair&&pair.lo<=(i+1)*K&&pair.hi>i*K);
 }
 $('empty').hidden=!!pair;$('restore').hidden=!!pair;
 $('pair').hidden=band.hidden=!pair;
 $('before').textContent=count(before, 'layer');
 $('paste').textContent=count(transfers, 'draw');
 $('after').textContent=count(after, 'layer');
 $('scopeRange').textContent=count(inside, 'layer');
 $('counter').textContent=pair?(selected>=0?'FRAME '+fmt(selected+1):'CUSTOM')+' · '+count(inside, 'layer').toUpperCase():'UNGROUPED';
 $('prefix').textContent=pair?'Gray → '+(before?span(1,before)+' →':''):'Gray → '+span(1,M)+' → '+TOTAL;
 $('suffix').textContent=pair?'→ '+(pair.hi<M?span(pair.hi+1,M)+' → ':'')+TOTAL:'';
 if(pair){
   lo.value=pair.lo;hi.value=pair.hi;
   band.style.left=100*(pair.lo-1)/M+'%';band.style.width=100*inside/M+'%';
   $('open').setAttribute('aria-label','Opening parenthesis, layer '+pair.lo);
   $('close').setAttribute('aria-label','Closing parenthesis, layer '+pair.hi);
 }
 $('back').disabled=!pair||pair.lo===1;$('forward').disabled=!pair||pair.hi===M;
 $('order').textContent='✓ '+formatNumber(index)+' layers in order · 1 → '+TOTAL;
 $('read').textContent=measured.wrong||measured.scratchErrors?
   'Pixels differing from model · Main '+formatNumber(measured.wrong)+' · Group '+formatNumber(measured.scratchErrors):
   '✓ '+formatNumber(W*H)+' pixels match model · '+count(measured.tones.length, 'tone');
 $('read').classList.toggle('fail',!!(measured.wrong||measured.scratchErrors));
 $('error').hidden=true;showTrace();
 return {selected,...measured,stats}
}
function stop(){
 clearInterval(timer);timer=null;$('play').textContent='▶ Play';$('play').setAttribute('aria-pressed','false')
}
function remember(){
 const key=current?current.lo+'-'+current.hi:'flat';
 try{history.replaceState(null,'','#'+key)}catch{}
}
function edit(pair){stop();render(pair);remember()}
function toggle(){
 if(timer!==null){stop();remember();return}
 $('play').textContent='Ⅱ Pause';$('play').setAttribute('aria-pressed','true');
 const next=()=>render(preset(current?Math.ceil(current.lo/K)%N:0));next();timer=setInterval(next,125)
}
for(let i=0;i<N;i++){
 const b=document.createElement('button');b.textContent=fmt(i+1);
 b.title='Layers '+span(i*K+1,(i+1)*K);
 b.setAttribute('aria-label','Frame '+(i+1)+', '+b.title);
 b.onclick=()=>edit(preset(i));$('strip').append(b);buttons.push(b)
}
$('clear').onclick=()=>edit(null);$('play').onclick=toggle;
$('restore').onclick=()=>edit(last);
$('boost').onchange=()=>{$('screen').classList.toggle('boost',$('boost').checked)};
$('mix').onclick=()=>{
 const first=Math.min(N-2,Math.floor(((current||last).lo-1)/K))*K+64;
 edit(range(first,first+K-1))
};
function move(pair,start){
 const width=pair.hi-pair.lo,first=clamp(start,1,M-width);
 return range(first,first+width)
}
$('back').onclick=()=>edit(move(current,current.lo-1));
$('forward').onclick=()=>edit(move(current,current.lo+1));
for(const field of [lo,hi]){
 field.onfocus=()=>{stop();remember()};
 field.oninput=()=>{
   if(!lo.validity.valid||!hi.validity.valid||lo.valueAsNumber>hi.valueAsNumber){
     $('error').textContent='Choose layers 1–2032 in ascending order. Showing the last valid group.';
     $('error').hidden=false;return
   }
   edit(range(lo.valueAsNumber,hi.valueAsNumber))
 };
 const finish=()=>{
   if(current){lo.value=current.lo;hi.value=current.hi}
   $('error').hidden=true
 };
 field.onblur=field.onchange=finish;
 field.onkeydown=e=>{if(e.key==='Enter'||e.key==='Escape'){finish();field.blur()}}
}
function resize(pair,side,value){
 return side==='open'?range(clamp(value,1,pair.hi),pair.hi):range(pair.lo,clamp(value,pair.lo,M))
}
for(const side of ['open','close']){
 $(side).onfocus=stop;
 $(side).onkeydown=e=>{
   const edge=side==='open'?current.lo:current.hi;
   const step=e.shiftKey?K:1;
   const val={ArrowLeft:edge-step,ArrowRight:edge+step,Home:1,End:M}[e.key];
   if(val!==undefined){e.preventDefault();edit(resize(current,side,val))}
 }
}
rail.onpointerdown=e=>{
 if(!e.isPrimary||e.button!==0)return;
 stop();
 const box=rail.getBoundingClientRect(),side=e.target.classList.contains('grip')?e.target.id:'move';
 if(!band.contains(e.target)){
   const center=(e.clientX-box.left)*M/box.width;
   edit(move(last,Math.round(center-(last.hi-last.lo+1)/2)+1))
 }
 drag={id:e.pointerId,side,x:e.clientX,width:box.width,initial:current};
 rail.setPointerCapture(e.pointerId)
};
function dragTarget({side,x,width,initial},clientX){
 const delta=Math.round((clientX-x)*M/width);
 return side==='move'?move(initial,initial.lo+delta):
   resize(initial,side,(side==='open'?initial.lo:initial.hi)+delta)
}
rail.onpointermove=e=>{
 if(!drag||drag.id!==e.pointerId)return;
 const pair=dragTarget(drag,e.clientX);
 if(current.lo!==pair.lo||current.hi!==pair.hi)render(pair)
};
rail.onlostpointercapture=()=>{drag=null;remember()};
$('inspect').ontoggle=()=>{if($('inspect').open){stop();remember();showTrace()}};
$('full').ontoggle=showTrace;
$('download').onclick=()=>{
 stop();
 const {pair,log,measured,stats}=latest;
 const output={width:W,height:H,group:pair,stats,measured,expression:fullExpression(log),
   calls:callRows(log),legend:'Positive = main canvas, negative = group canvas, zero = transfer group to main',drawImage:log};
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(output,null,2)],{type:'application/json'}));
 a.download='draws-'+(pair?pair.lo+'-'+pair.hi:'flat')+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)
};
document.addEventListener('visibilitychange',()=>{if(document.hidden&&timer!==null){stop();remember()}});
function loadState(){
 const key=location.hash.slice(1),m=/^(\d+)-(\d+)$/.exec(key);
 stop();
 if(key==='flat')render(null);
 else if(m&&+m[1]>=1&&+m[1]<=+m[2]&&+m[2]<=M)render(range(+m[1],+m[2]));
 else render(preset(12))
}
window.addEventListener('hashchange',()=>{
 if(location.hash==='#try'||location.hash==='#proof'){stop();return}
 loadState()
});
loadState();
$('film').hidden=false;
$('fallback').hidden=true;
})();
