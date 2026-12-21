'use strict';
const $=id=>document.getElementById(id), cv=$('view'), c=cv.getContext('2d');
const {edges:E,mask:B,ports:P,n:N,h:H,end:R,rings:C}=G, PI=Math.PI, TAU=2*PI;
const white='#f7f5e9', ice='#94bed1',mint='#61dfbd', gold='#ffbf6b', coral='#ff9282',bg='#102b3a',line='#476478';
let tab=0,bit=2,layer='graph',zoom=1,pan=[0,0],drag=null,hover=-1;
const side=()=>+$('side').value, tm=()=>+$('tour').value, name=()=>Math.log2(tm()).toString(2).padStart(2,'0'), leaf=()=>name()[side()];
const steps=[
['Offers','An edge becomes four incidences','Each vertex proposes 1 and 0. Distinct names confirm each other. A dart has two neighbors in this diagram, its tail and its undirected edge. Give each leaf an extra option so every left object has two.','The arrow names a dart by its endpoints. Its color is encoded separately. Colors 0, 1 and 2 have codes 00, 10 and 01. The deleted option is fictitious color 1. Only its disappearance is public.'],
['Selector','One changing predicate','Use the two products F = t(1 − x) and G = a(1 − y). The old state tests G. The new state tests G ⊕ F. Only the third pairing detects the change.','The selector has four six-contact signals and one closing pair. Try the input buttons to change the actual data matching.'],
['Shared read','Why X can lend a signal','The physical table begins Y, X. The visit order begins X, Y. By the time Y changes, X has returned to idle. Split its two junctions only after the command wires have been cut.','The passive y ring restores both junctions through pairs 8–9 and 10–11. This lets the control travel without a fifth read.'],
['Full graph','All 122,216 edges','The two halves are joined at their starts and their hubs. Each outer arc lists the path and ring vertices of one half. The inner arcs carry the wire vertices. Zoom with the wheel and drag to pan. Select a vertex to inspect its actual neighbors.','The two hubs have degree 17,243. All other vertices have degree three. The selection uses the checked cycle for the leaf pair above.'],
['Public site','A hole at position 124','On the path the omitted edges alternate. At the public gap both path edges survive. The tour skips the spoke from position 124 to its wire vertex. The hub now reaches that wire vertex directly.','This detail uses local identifiers in each half. Add 34,992 for the second half. The public test is command 62 counting from one.'],
['Read a ring','Recover the answer','The chord and the entry link stay in the tour. The remaining cycle edges alternate. Keeping local edge 0–1 records one. Omitting it records zero. Select any bit, or compare leaf pairs at the top.','The active vertex field starts at bit 2. Gold underlines mark changes from the supplied tape. The first nonzero half gives the other leaf.']
];
let input=[1,0,1,0];
function L(x,y,u,v,col=ice,w=2,dash=false){c.strokeStyle=col;c.lineWidth=w;c.setLineDash(dash?[6,6]:[]);c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.stroke();c.setLineDash([])}
function dot(x,y,r,col){c.fillStyle=col;c.beginPath();c.arc(x,y,r,0,TAU);c.fill()}
function T(x,y,s,sz=22,col=white,weight=500,align='center'){c.fillStyle=col;c.font=weight+' '+sz+'px system-ui';c.textAlign=align;c.textBaseline='middle';c.fillText(s,x,y)}
function node(x,y,s,col=white,r=32){dot(x,y,r,col);T(x,y,s,21,bg,700)}
function title(s){T(40,40,s,20,ice,650,'left')}
function polar(x,y,r,a){return [x+r*Math.cos(a),y+r*Math.sin(a)]}
const xy=new Float64Array(4*N),key=(u,v)=>Math.min(u,v)*(2*N)+Math.max(u,v),flags=new Map();
for(let i=0;i<B.length;i++)flags.set(key(E[i*2],E[i*2+1]),B[i]);
function used(u,v){return !!(flags.get(key(u+side()*N,v+side()*N))&tm())}
for(let j=0;j<2;j++){
 const off=j*N,x=253+494*j,put=(i,t)=>xy.set(t,2*(off+i)),a=i=>Math.PI*(j?1:0)+(j?-1:1)*(0.13+((i/H)*0.96)*TAU);
 put(H,[x,315]);for(let i=0;i<H;i++)put(i,polar(x,315,220,a(i)));
 for(let i=1;i<P.length;i++)put(H+i,polar(x,315,180,a(P[i])+(i==3?.00015:0)));
}
function picture(){
 c.setTransform(1.6,0,0,1.6,0,0);c.fillStyle=bg;c.fillRect(0,0,1000,625);c.lineCap='round';
 if(tab===0){title('LEAF    /    width 1');L(385,113,615,113,gold,4);node(385,113,'0',mint);node(615,113,'1',mint);T(500,89,'one edge',18,gold);
  for(let i=0;i<4;i++)L(100+200*i,254,300+200*i,254,ice,4);
  ['0','0 → 1','{0,1}','1 → 0','1'].forEach((s,i)=>{node(100+200*i,254,s,i%2?gold:mint,47);T(100+200*i,326,['vertex','color code 00','edge','color code 01','vertex'][i],19,ice)});
  ['Left object','Offers','Delete','Survive'].forEach((s,i)=>T(150+230*i,400,s,18,ice,700));
  [['0','00   10','10','00'],['{0,1}','00   01','—','00   01'],['1','10   01','10','01']].forEach((a,k)=>a.forEach((s,i)=>T(150+230*i,453+k*55,s,24,[white,white,coral,mint][i],650)));
 }else if(tab===1){
  title('DATA MATCHING    /    labels 0–25');const [a,t,x,y]=input,F=t*(1-x),Q=a*(1-y);
  for(let j=0;j<4;j++){
   let val=[t,x,a,y][j],ox=90+j*217,clr=[mint,ice,gold,coral][j];
   T(ox+84,142,['t','x','a','y'][j]+' = '+val,26,clr,650);
   for(let [u,v] of val?[[0,3],[1,4],[2,5]]:[[0,1],[2,3],[4,5]]){
    c.beginPath();c.arc(ox+17*(u+v),288,17*(v-u),PI,2*PI);c.strokeStyle=clr;c.lineWidth=3;c.stroke()}
   for(let k=0;k<6;k++){dot(ox+k*34,288,6,clr);T(ox+k*34,318,1+6*j+k,16)}
  }
  L(45,288,45,367,ice);L(45,367,955,367,ice);L(955,367,955,288,ice);node(45,288,'0',white,20);node(955,288,'25',white,20);
  ['old   G','new   G ⊕ F','third   F'].forEach((s,i)=>{T(190+i*310,453,s,24,ice);T(190+i*310,515,[Q,Q^F,F][i]?'PASS':'FAIL',32,[Q,Q^F,F][i]?mint:coral,700)})
 }else if(tab===2){
  title('TWO JUNCTIONS    /    local contacts in X');T(500,102,'physical order     Y    ·    X',27,white);T(500,148,'visit order     X    →    Y',24,mint);
  for(let j=0;j<2;j++){let x=320+360*j;T(x,238,'contact '+[2,4][j],22,gold);L(x,285,x,510,mint,5);node(x,323,8+2*j,mint,25);node(x,457,9+2*j,mint,25)}
  T(122,323,'data',24);T(122,457,'program',24);T(500,388,'y ring',24,ice);T(500,564,'Y turns while X is idle',29,white,600)
 }else if(tab===3){
  c.save();c.translate(500+pan[0],312+pan[1]);c.scale(zoom,zoom);c.translate(-500,-312);
  let col=[ice,mint,gold,coral];
  for(let pass=0;pass<4;pass++){
   c.beginPath();
   for(let i=0;i<B.length;i++){
    let u=E[2*i],v=E[2*i+1],a=u%N,b=v%N,bridge=u<N&&v>=N,selected=B[i]&tm();
    let k=bridge?3:a===H||b===H?0:a>H||b>H?1:2;
    if(layer==='tour'&&!selected)continue;
    if(layer==='changes'){if(!!(B[i]&1)===!!selected)continue;k=selected?1:3}
    if(k!==pass)continue;
    c.moveTo(xy[u*2],xy[u*2+1]);c.lineTo(xy[v*2],xy[v*2+1])
   }
   c.lineWidth=(layer==="changes"?3:[.55,.5,1,2.4][pass])/zoom;c.globalAlpha=layer==="changes"?1:Math.min(1,[.075,.13,.7,1][pass]*Math.sqrt(zoom));c.strokeStyle=col[pass];c.stroke()
  }
  c.globalAlpha=1;
  if(zoom>9)for(let i=0;i<N*2;i++){
   let x=xy[i*2],y=xy[i*2+1];
   if(Math.abs((x-500)*zoom+pan[0])<=504 && Math.abs((y-312)*zoom+pan[1])<=318)dot(x,y,Math.min(2,zoom*.024)/zoom,white)
  }
  for(let i of [H,H+N,0,N,hover])if(i>=0)dot(xy[i*2],xy[i*2+1],(i===hover?7:5)/zoom,i===hover?white:coral);
  if(hover===C[67][2]&&zoom>16&&layer==='graph'){
   const [,,a,b]=C[67];
   for(let k=a;k<b;k++)dot(xy[2*k],xy[2*k+1],Math.min(3,zoom*.025)/zoom,gold);
   dot(xy[a*2],xy[a*2+1],5/zoom,white)
  }
  c.restore();
  if(hover===C[67][2]&&layer==='graph'&&zoom>16){
   const [,,a,b]=C[67];
   const px=i=>(xy[2*i]-500)*zoom+500+pan[0],py=i=>(xy[2*i+1]-312)*zoom+312+pan[1];
   for(const i of [a,b-1])if(py(i)>77&&py(i)<548&&px(i)>0&&px(i)<802){
    L(px(i)+10,py(i),px(i)+65,py(i),gold,2);
    T(px(i)+78,py(i),i.toLocaleString('en-US'),24,white,700,'left')
   }
   if(px(a)>380&&px(a)<562&&py(a)>72&&py(a)<108){
    T(762,241,'BIT 68     /     y',22,mint,700);
    T(762,309,'114 positions',34,white,650);
    T(762,372,'Marker 84',24,ice)
   }
  }
  if(zoom>1){c.fillStyle=bg;c.fillRect(0,0,1000,66);c.fillRect(0,556,1000,69)}
  title('69,984 VERTICES    /    '+(layer==='graph'?'122,216 EDGES':layer==='tour'?'69,984 TOUR EDGES':name()==='00'?'SUPPLIED TOUR • NO CHANGE':'DIFFERENCES FROM 00'));
  T(500,587,'leaf '+name()[0]+'                         '+zoom.toFixed(1)+'×                         leaf '+name()[1],22,white,600)
 }else if(tab===4){
  title('ROOT PATH    /    either half');for(let i=120;i<=128;i++){
   let x=100+(i-120)*100;if(i<128)L(x,200,x+100,200,used(i,i+1)?mint:line,5,!used(i,i+1));
   node(x,200,i,i===124?gold:white,26)}
  L(500,230,500,400,coral,3,true);node(500,415,'17934',white,47);L(550,415,735,415,mint,5);node(787,415,'17749',mint,50);
  T(500,310,'×',36,coral,700);T(500,502,'wire vertex',21,ice);T(787,502,'hub',21,ice);T(500,565,'123 – 124 – 125     both edges kept',25,gold)
 }else{
  let [_,marker,a,b]=C[bit-1],n=b-a,f=i=>polar(315,325,225,-PI/2+i*TAU/n);
  title('BIT '+bit+'    /    '+n+' RING POSITIONS');for(let i=0;i<n;i++){
   let j=(i+1)%n,keep=used(a+i,a+j);L(...f(i),...f(j),keep?mint:line,keep?5:2);
  }
  L(...f(11),...f(17),gold,4);L(315,100,315,60,gold,4);
  for(let i=0;i<n;i++)dot(...f(i),Math.min(4,520/n),white)
  for(let i of [0,1,11,17])T(...polar(315,325,i===0?151:184,-PI/2+i*TAU/n),i,17,gold,700);
  T(315,325,Number(used(a,a+1)),76,mint,700);T(755,182,'Local edge 0–1',26,ice);T(755,248,used(a,a+1)?'KEPT':'OMITTED',39,used(a,a+1)?mint:gold,700);
  T(755,367,'Marker '+marker,25);T(755,419,'Chord 11–17',24);T(755,477,((n-34)/8)+' extra reads',24,ice)
 }
}
function button(parent,s,on,fn){let b=document.createElement('button');b.textContent=s;b.setAttribute('aria-pressed',on);b.onclick=fn;$(parent).appendChild(b)}
function show(i=tab){
 if(i!==tab){zoom=1;pan=[0,0];hover=-1;$('status').textContent=''}
 tab=i;$('options').replaceChildren();$('tabs').replaceChildren();
 steps.forEach((r,j)=>button('tabs',(j+1)+'  '+r[0],j===i,()=>show(j)));
 let a=steps[i];$('step').textContent='Step '+(i+1)+' of 6';$('title').textContent=a[1];$('guide').textContent=a[2];$('detail').textContent=a[3];
 $('tape').style.display=i===5?'block':'none';$('back').disabled=i===0;$('next').textContent=i===5?'Restart':'Next →';
 $('legend').textContent=['Coral marks the options deleted at the public step. The two deleted options are the leaves.','Change any of the four literals. The third state is the exclusive or of the first two.','The lines show the passive through pairs at the two borrowed junctions.','Blue spokes meet a hub. Green wires join core positions. Gold marks the core edges. Coral marks the two crossing edges.','Mint edges are in the chosen tour. Dashed edges are omitted.','Gold marks the chord and entry link. Green cycle edges are kept. Numbers on the ring are local.'][tab];
 if(i===1)input.forEach((v,j)=>button('options','atxy'[j]+' = '+v,!!v,()=>{input[j]^=1;show()}));
 if(i===3){
  for(let [k,v] of Object.entries({graph:'All edges',tour:'Tour',changes:'Changes from 00'}))button('options',v,k===layer,()=>{layer=k;show()});
  if(layer==='changes')$('legend').textContent='Green edges enter the selected tour. Coral edges leave the supplied tour. '+B.filter(x=>!!(x&tm())!==!!(x&1)).length.toLocaleString('en-US')+' edges change.';
  if(layer==='tour')$('legend').textContent='Each vertex has two selected edges. The two coral crossing edges occur in every tour.';
  button('options','Zoom +',false,()=>scale(2));button('options','Zoom −',false,()=>scale(.5));button('options','Reset',false,()=>{zoom=1;pan=[0,0];hover=-1;$('status').textContent='';picture()});
  button('options','Find the y ring',false,()=>focusY());
  button('options','Open the y ring',false,()=>openY());
 }
 if(i===5){
  $('bits').replaceChildren();let phase=G.phases[leaf()];for(let j=0;j<C.length;j++){let b=document.createElement('button');b.innerText=phase[j];b.title='Bit '+(j+1);b.setAttribute('aria-label',b.title+' = '+phase[j]);b.className=(+phase[j]?'one ':'')+(phase[j]!=G.phases['0'][j]?'diff ':'')+(bit===j+1?'mark':'');b.onclick=()=>{bit=j+1;show()};$('bits').appendChild(b)}
  for(let [j,text] of [[2,'Name · 2'],[65,'A · 65'],[66,'T · 66'],[67,'x · 67'],[68,'y · 68']])button('options',text,bit===j,()=>{bit=j;show()});
  let r=C[bit-1];$('detail').textContent='Bit '+bit+' spans vertices '+(r[2]+side()*N)+'–'+(r[3]-1+side()*N)+'. Gold underlines mark changes from the supplied tape. The vertex field at bits 2 and 3 reads '+phase.slice(1,3)+'. '+(tm()===1?'This is the supplied pair.':'The answer is leaf 1 in the '+(name()[0]==='1'?'first':'second')+' half.');
 }
 picture();
}
function scale(q,x=0,y=0){let z=Math.max(1,Math.min(1000,zoom*q));pan=[x-(x-pan[0])*z/zoom,y-(y-pan[1])*z/zoom];zoom=z;if(z===1)pan=[0,0];picture()}
function point(e){let r=cv.getBoundingClientRect();return [(e.clientX-r.left)*1000/r.width-500,(e.clientY-r.top)*625/r.height-312]}
cv.onwheel=e=>{if(tab===3){e.preventDefault();scale(e.deltaY>0?.7:1.43,...point(e))}};
cv.onpointerdown=e=>{if(tab===3){cv.setPointerCapture(e.pointerId);drag=[...point(e),...pan]}};
cv.onpointermove=e=>{if(drag){let [x,y]=point(e);pan=[drag[2]+x-drag[0],drag[3]+y-drag[1]];picture()}};
cv.onpointerup=e=>{if(!drag)return;let [x,y]=point(e),[dx,dy]=drag;drag=null;if(Math.hypot(x-dx,y-dy)>4)return;
 let d=Infinity;for(let k=0;k<2*N;k++){let z=(xy[2*k]-500-(x-pan[0])/zoom)**2+(xy[2*k+1]-312-(y-pan[1])/zoom)**2;if(z<d){d=z;hover=k}}
 let a=[],t=[];for(let i=0;i<B.length;i++){let u=E[i*2],v=E[i*2+1];if(u===hover||v===hover){let w=u===hover?v:u;a.push(w);if(tm()&B[i])t.push(w)}}
 $('status').textContent='Vertex '+hover+' · degree '+a.length+' · tour neighbors '+t.join(', ')+' · all neighbors '+a.slice(0,8).join(', ')+(a.length>8?' …':'');picture()
};
cv.onpointercancel=()=>drag=null;$('next').onclick=()=>show((tab+1)%6);$('back').onclick=()=>show(tab-1);$('tour').onchange=()=>{$('status').textContent='';show()};$('side').onchange=()=>show();
// Follow the same first-half arc as chapter seven of the worked film.
function openY(){
 $('side').value='0';bit=68;show(5)
}
function focusY(){
 const [,marker,a,b]=C[67],last=b-1;
 const x=(xy[2*a]+xy[2*last])/2, y=(xy[2*a+1]+xy[2*last+1])/2;
 layer='graph';zoom=436/(xy[2*last+1]-xy[2*a+1]);
 pan=[(500-x)*zoom,(312-y)*zoom];hover=a;show(3);
 $('status').textContent='First half · bit 68 (y) · vertices '+a.toLocaleString('en-US')+'–'+last.toLocaleString('en-US')+' · marker '+marker+'. Choose “Open the y ring” to spread these positions into a circle.'
}
function start(){if(location.hash==='#y')openY();else show(0)}
window.addEventListener('hashchange',start);start();
