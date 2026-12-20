'use strict';
const $=id=>document.getElementById(id);
const d=JSON.parse($('data').textContent);
const fmt=n=>n.toLocaleString('en-US');
const ink='#162e3a', teal='#006963', rust='#bc521d', pale='#c6d4d1', gray='#637882';
const titles=['Incidence','Selector','Four ends','Storage','Decode','Rotation'];
const initial={step:0,edge:4,left:4,xy:2,ext:0,extra:0,hole:9,A:0,wires:0,pair:1,half:1,rot:1,ring:0,gap:2,outside:0};
let s={...initial};
$('total').textContent=fmt(d.graph.ordinary_vertices);
function button(k,v,label,on=s[k]===v){
 return `<button data-key="${k}" data-v="${v}" aria-pressed="${on}">${label}</button>`;
}
function row(html){return `<div class="row">${html}</div>`}
function range(k,n,name){
 const i=s[k];
 return row(`<button data-key="${k}" data-v="${i-1}" aria-label="Previous ${name}" ${!i?'disabled':''}>−</button>
 <input type="range" min="0" max="${n-1}" value="${i}" id="${k}" aria-label="${name}">
 <button data-key="${k}" data-v="${i+1}" aria-label="Next ${name}" ${i===n-1?'disabled':''}>+</button>
 <b>${i+1} / ${n}</b>`)
}
function panel(title,head,where,diagram,tools,body){
 if(!body)throw Error('Missing explanation for '+title);
 $('overline').textContent=title;
 $('headline').textContent=head;
 $('where').textContent=where;
 $('diagram').innerHTML=diagram;
 $('tools').innerHTML=tools;
 $('body').innerHTML=body;
}
const svg=(h,descr,x)=>`<svg viewBox="0 0 640 ${h}" role="img" aria-label="${descr}">${x}</svg>`;
const line=([x,y],[u,v],c=ink,w=3,dash='')=>`<line x1="${x}" y1="${y}" x2="${u}" y2="${v}" stroke="${c}" stroke-width="${w}" stroke-linecap="round" stroke-dasharray="${dash}"/>`;
const dot=([x,y],r,c)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>`;
const label=(x,y,a,cl='')=>`<text x="${x}" y="${y}" class="${cl}">${a}</text>`;
const box=(txt,hot=false)=>`<div class="box ${hot?'warm':''}">${txt}</div>`;
const foot=txt=>`<div class="foot">${txt}</div>`;
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join('');
const polar=(x,y,r,i,n)=>[x+r*Math.sin(i*2*Math.PI/n),y-r*Math.cos(i*2*Math.PI/n)];
const table=(headers,rows,sel=-1)=>`<table><thead><tr>${headers.map(t=>`<th>${t}</th>`).join('')}</tr></thead><tbody>${rows.map((r,i)=>`<tr class="${sel===i?'on':''}">${r.map(t=>`<td>${t}</td>`).join('')}</tr>`).join('')}</tbody></table>`;
function path(selected){
 const xy=i=>[40+70*i, i%2?155:66];
 return svg(218,'Positions 0 to 8 along the subdivision. Numbers outside the nodes are colors.',
 seq(8,i=>line(xy(i),xy(i+1),selected.includes(i)&&selected.includes(i+1)?rust:pale,6))+
 seq(9,i=>{
   const [x,y]=xy(i),on=selected.includes(i),c=i%2?ink:teal;
   return (on?dot([x,y],29,'#fae0cc'):'')+
     (i%2?`<rect x="${x-21}" y="${y-21}" width="42" height="42" fill="${c}" rx="5"/>`:dot([x,y],22,c))+
     label(x,y,i,'inverse big')+label(x,y+(i%2?45:-45),d.nodes[i].color,on?'hot big':'muted');
 }));
}
function record(n){
 const bits=n.record, size=n.left?1:3;
 return `<div class="record"><b>${n.left?'Left L':'Right R'} · ${n.position}</b><span class="mono"><span class="head">${bits.slice(0,size)}</span>${seq(n.left?2:3,i=>`<span class="${n.color===i?'live':''}">${bits.slice(size+5*i,size+5*i+5)}</span>`)}</span></div>`;
}
function incidence(){
 const i=s.edge,L=d.nodes[i+i%2],R=d.nodes[i+1-i%2];
 panel(`Incidence ${i+1} of 8  ·  positions ${i}–${i+1}`,'One edge, two descriptions','Sections 2–3  /  Film 05–07',
 path([i,i+1])+foot('Inside · position &nbsp; / &nbsp; Outside · color &nbsp; / &nbsp; Orange · chosen edge')+record(L)+record(R),
 range('edge',8,'incidence'),
 `<p>Both names receive the proposals 1 and 0. Ignoring loops leaves the single edge {0, 1}. Insert seven internal vertices between the two names.</p>`+
 box(`From position <b>${L.position}</b> ask for right color <b>${R.color}</b>.<br>From position <b>${R.position}</b> ask for left color <b>${L.color}</b>.`)+
 `<p>In each record, the orange header selects a five-bit field. Only the outlined field carries a name. All other fields are zero.</p><p>${L.name===R.name?'Here the names agree, but the left and right name spaces are separate.':'The two lookups recover the same incidence from opposite sides.'}</p>`);
}
function selector(){
 const n=d.nodes[s.left],[A,T,D]=n.controls;
 function test(i){
   const x=i%2,y=i>>1,J=A||!x;
   const old=+(J&&A&&!y), selected=+(J&&((A&&!y)^(T&&!x)));
   const after=+(selected&&!(D&&x));
   return [old,selected,after];
 }
 const [o,b,a]=test(s.xy);
 const txt=['00','10','01','11'];
 const to=d.nodes.find(v=>Math.abs(v.position-s.left)===1&&v.color===s.xy);
 const change=b!==a;
 panel('Public event 3  ·  all other right bits zero','Where the leaves appear','Sections 2–3  /  Film 06–10',
 path([s.left,...(to?[to.position]:[])])+
 box(`<b>Position ${s.left}</b> &nbsp; A = ${A} &nbsp; T = ${T} &nbsp; D = ${D}<br>${change?'Formal option removed. This is a public change.':a?'Real incidence with position '+to.position+'. Both sides pass.':'This option fails the selection filter.'}`,change),
 row('Left position '+[0,2,4,6,8].map(i=>button('left',i,i)).join(''))+row('Code <i>xy</i> '+txt.map((v,i)=>button('xy',i,v)).join(''))+row(button('left',0,'Try a leaf',false).replace('data-v','data-leaf="yes" data-v')),
 `<p>Use a valid left tape. The flags A and T allow colors 1 and 2. D marks an original leaf. Every left position has two options after we add color 1 at each leaf.</p>`+
 table(['xy','Choose','Select','Veto'],txt.map((v,i)=>[v,...test(i)]),s.xy)+
 `<p>The columns are truth values after each event. The public test removes a selected pair exactly when <b>D and x</b> hold.</p>`+
 box(`Public change &nbsp; <b>${b} ⊕ ${a} = ${b^a}</b>`,change));
}
function four(){
 if(s.ring)return ringExample();
 const ends=[[56,85],[154,85],[56,200],[154,200]],pairs=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
 const vals=[0,1,2].map(i=>+(i!==s.ext&&!s.extra));
 const names=['Old','New','Third'];
 const drawing=seq(3,i=>{
  function connect(idx,out){
   return pairs[idx].map(([a,b],j)=>{
     const u=ends[a],v=ends[b],c=out?gray:teal;
     if(!out)return (j&&idx===2?line(u,v,'white',12):'')+line(u,v,c,5);
     const bend=[[[105,6],[105,279]],[[-22,143],[232,143]],[[-80,324],[286,324]]][idx][j];
     const p=idx===2?(j?'M154,85 C230,35 200,320 56,200':'M56,85 C0,70 8,283 154,200'):`M${u} Q${bend} ${v}`;
     return `<path d="${p}" stroke="${c}" fill="none" stroke-width="3.5" stroke-dasharray="8 5"/>`;
   }).join('');
  }
  return `<g transform="translate(${i*214},0)">${label(105,20,names[i],'big')}${connect(s.ext,true)}${connect(i,false)}${ends.map(([x,y],j)=>dot([x,y],18,ink)+label(x,y,['0','d','a','b'][j],'inverse')).join('')}${s.extra?`<circle cx="105" cy="270" r="13" stroke="${rust}" stroke-width="4" fill="none"/>`:''}${label(105,315,vals[i]?'1 circuit':(1+(s.ext===i)+s.extra)+' circuits',vals[i]?'cool':'hot')}</g>`;
 });
 panel('A connectivity test  ·  four loose ends','The third pairing reads a change','Section 5  /  Film 12–15',
 svg(350,'Three reconnections compared against the same exterior pairing',drawing)+foot('Dashed · exterior paths &nbsp; / &nbsp; Green · local pairs'),
 row('Exterior '+names.map((n,i)=>button('ext',i,n)).join(''))+row(`<label><input type="checkbox" data-flag="extra" ${s.extra?'checked':''}> Add a detached circuit</label>`)+row(button("ring",1,"Try the ten-position ring →",false)),
 `<p>A command replaces the old pairing by the new one. The ring can also leave a gap. It realizes the third pairing there.</p>`+
 table(['Matching','Pairs','Pass'],['0d · ab','0a · db','0b · da'].map((v,i)=>[names[i],v,vals[i]]),s.ext)+
 box(`Old ⊕ New = Third<br><b>${vals[0]} ⊕ ${vals[1]} = ${vals[2]}</b>`)+
 `<p>${s.extra?'The detached circuit prevents all three choices from being connected.':'Repeating the exterior pairing gives two circuits. Each other pairing joins them. Crossings are not vertices.'}</p>`);
}
// Rebuild the 72-vertex circuit test from Section 8, retaining parallel edges.
function circuits(c,A){
 const pairs=A?[[1,2],[3,5],[4,6]]:[[1,5],[2,6],[3,4]];
 const list=[];
 function add(a,b,kind){list.push([a,b,kind])}
 for(const k of c.keep)add(k+14,(k+1)%58+14,'ring');
 if(!c.omit)add(33,39,'chord');
 const redirect=i=>i===c.hole+14?0:i;
 for(const [a,b] of d.bd)add(redirect(a),redirect(b),'wire');
 for(const [a,b] of [[0,13],...pairs])add(a,b,'ext');
 for(let k=0;k<6;k+=2)add(7+k,7+(k+1+2*A)%6,'ext');
 const adj=Array.from({length:72},()=>[]);
 for(const [a,b] of list){adj[a].push(b);adj[b].push(a)}
 if(adj.some(l=>l.length!==2))throw Error('Bad degree');
 const group=[],sizes=[];
 for(let i=0;i<72;i++){
   if(group[i]!==undefined)continue;
   const todo=[i],g=sizes.length;
   sizes.push(0);
   while(todo.length){
     const v=todo.pop();
     if(group[v]!==undefined)continue;
     sizes[g]++; group[v]=g; todo.push(...adj[v]);
   }
 }
 if(sizes.length!==c.loops[A])throw Error('Trace disagrees with Python');
 return {list,group,sizes};
}
function storage(){
 const c=d.cases[s.hole],v=circuits(c,s.A),colors=[teal,rust,'#4c5fb8','#803765','#a87108','#617400'];
 const point=k=>k<14?polar(281,218,78,k,14):polar(281,218,171,k-14,58);
 const color=k=>colors[v.group[k]%colors.length];
 const draw=v.list.map(([a,b,kind])=>{
  const core=kind==='ring'||kind==='chord';
  if(!core&&!s.wires)return '';
  return line(point(a),point(b),color(a),core?6:2.2,kind==='ext'?'5 4':'');
 }).join('');
 const marked=[0,19,25,c.hole];
 const names=marked.map(k=>{
  const xy=polar(281,218,202,k,58);
  if(k===c.hole && (k===1||k===57))xy[0]+=k===1?24:-24;
  if(k===c.hole && (k===20||k===24)){
    xy[0]+=k===20?36:-36; xy[1]+=k===20?29:-8;
  }
  return line(point(14+k),xy,ink,1.3)+dot(xy,16,k===c.hole?rust:ink)+label(...xy,k,'inverse');
 }).join('');
 const omitted=c.omit?line(point(33),point(39),gray,2,'6 6'):'';
 const plot=svg(442,'Kept ring edges and optional exterior, colored by component',omitted+draw+
 seq(58,i=>dot(point(14+i),5,color(14+i)))+names+
 (s.wires?seq(14,i=>dot(point(i),6,color(i))):label(281,196,'Hole '+c.hole,'big')+label(281,237,'Chord '+(c.omit?'omitted':'kept'),'muted'))+
 label(548,126,'Sizes','muted')+v.sizes.map((n,i)=>dot([524,169+i*34],8,colors[i])+label(565,169+i*34,n)).join(''));
 panel('Selector y  ·  58 ring positions + 14 terminals','Why the selector cannot be an exit','Section 8  /  Film 20–21',
 plot+foot('One color per circuit. Labels mark the entry, chord tips and hole.'),
 range('hole',30,'hole pattern')+row('Exterior '+[0,1].map(i=>button('A',i,'A = '+i)).join('')+button('wires',1-s.wires,s.wires?'Hide wires':'Show wires',!!s.wires)),
 `<p>A hole in the storage ring for <i>y</i> would have to produce a single circuit. Move through every possible pattern of kept edges. The exterior changes with A.</p>`+
 box(`Hole <b>${c.hole}</b> &nbsp; · &nbsp; A = ${s.A}<br><b>${v.sizes.length} circuits</b> on 72 vertices. Disconnected.`,true)+
 table(['Chord','Patterns','Tests','Pass'],[['Kept',27,54,0],['Omitted',3,6,0]],c.omit)+
 `<p>The chord joins 19 and 25. Omitting it permits the extra holes 20, 22 and 24. Each additional read appends 24 positions. The extension lemma rules out new exits.</p>`+
 `<p>${s.wires?'The inner dots are terminals. Dashed inner lines belong to the exterior. Line crossings are not vertices.':'Only the retained ring edges are colored here. Show the wires to see the full test.'}</p>`);
}
function decode(){
 const pair=d.pairs[s.pair],bit=+pair[s.half],t=d.tapes[bit];
 const pos=(i,h)=>[i?442:198,h?196:54];
 const colors=[teal,rust];
 const parts=seq(2,i=>{
  const sign=i?1:-1,x=pos(i,0)[0],color=colors[+pair[i]];
  return `<path d="M${x} 54 c ${sign*177} 0 ${sign*177} 142 0 142" fill="none" stroke="${color}" stroke-width="${i===s.half?10:5}"/>`+
   label(x+sign*56,125,'C'+(pair[i]==='1'?'₁':'₀'),'big')+
   seq(2,h=>dot(pos(i,h),22,ink)+label(...pos(i,h),(h?'s':'h')+(i?'₁':'₀'),'inverse'));
 });
 const diagram=svg(375,'Two paths joined at hubs and starts. Physical storage tape below.',
 seq(2,h=>line(pos(0,h),pos(1,h),ink,5))+parts+label(320,125,'Two-edge cut','muted')+
 label(320,253,`Half ${s.half}  ·  ${t.length} child phases`)+
 seq(t.length,i=>`<rect x="${28+(i%65)*9}" y="${281+16*Math.floor(i/65)}" width="7" height="13" rx="1" fill="${t[i]==='1'?teal:pale}" stroke="${i===1?rust:'none'}" stroke-width="3"/>`));
 panel('Ordinary SMITH  ·  splice at the two hubs and starts','Decode an arbitrary tour','Section 9  /  Film 22–24',diagram+
 foot('Child order · left, x, F, y &nbsp; / &nbsp; Teal · edge (0, 1) kept &nbsp; / &nbsp; Outline · name bit'),
 row('Tour '+d.pairs.map((p,i)=>button('pair',i,p)).join(''))+row('Inspect '+[0,1].map(i=>button('half',i,'Half '+i)).join('')),
 `<p>Delete the marked edge in two copies. Join the hubs and join the starts. Every tour crosses the cut twice, leaving a spanning path in each half.</p>`+
 box(`<b>${pair=== '00'?'Supplied tour. Choose a different pair.':'Answer '+pair+' decodes to leaf 1.'}</b><br>Half ${s.half} has first two phases <span class="mono">${t.slice(0,2)}</span>. The second gives the name ${t[1]}.`,pair==='00')+
 table(['Python example','Count'],[['Root commands',fmt(d.graph.root_commands)],['Public site',fmt(d.public)],['Hub degree',fmt(d.graph.hub_degree)],['Vertices',fmt(d.graph.ordinary_vertices)],['Edges',fmt(d.graph.ordinary_edges)]])+
 `<p>${pair!=='00'&&!bit?'The inspected half is unchanged. Read the other half to get the new leaf.':'Each curved path stands for an entire marked tour with its marked edge removed.'}</p>`);
}
function rotation(){
 const order=[[1,2,3,4],[1,2,4,3],[2,3,4,1],[1,4,3,2],[1,3,2,4]][s.rot];
 const key=(a,b)=>[a,b].sort().join('');
 const edges=order.map((v,i)=>key(v,order[(i+1)%4]));
 const diff=edges.filter(e=>!['12','23','34','14'].includes(e));
 const pts=[null,[167,59],[473,59],[473,307],[167,307]];
 const all=['12','13','14','23','24','34'];
 const plot=svg(370,'Complete graph on four vertices with selected cycle',
 all.map(e=>line(pts[e[0]],pts[e[1]],pale,3)).join('')+
 edges.map(e=>line(pts[e[0]],pts[e[1]],'white',14)+line(pts[e[0]],pts[e[1]],diff.includes(e)?rust:teal,8)).join('')+
 seq(4,i=>dot(pts[i+1],29,ink)+label(...pts[i+1],i+1,'big inverse')));
 panel('Membership in PPA  ·  the complete graph on four vertices','A second cycle through a chosen edge','Section 10  /  Film 01–02',
 plot+foot('Teal · original edges in use &nbsp; / &nbsp; Orange · new edges'),
 row(['Given','Pivot at 2','Shift start','Reverse','Miss 12'].map((n,i)=>button('rot',i,n)).join('')),
 `<p>Fix the initial directed edge 12. The path 1, 2, 3, 4 can rotate at 2 by connecting 2 to 4 and reversing the suffix. Close the new path by 31.</p>`+
 box(`${order.join(' → ')} → ${order[0]}<br><b>${diff.length?'Different undirected edge set':'Same undirected edge set'}</b>`,!diff.length)+
 `<p>In general the number of rotations at an endpoint z is its degree minus 1, minus one more if z is adjacent to the start. For odd degree the count is odd exactly when the path closes.</p><p>For membership we may seek a tour containing 12. For hardness even a tour missing 12 must be handled.</p>`);
}
const pages=[incidence,selector,four,storage,decode,rotation];
function paint(){
 $('steps').innerHTML=titles.map((t,i)=>button('step',i,`<span>0${i+1}</span>${t}`)).join('');
 $('back').disabled=!s.step;
 $('position').textContent=`${s.step+1} of ${pages.length}`;
 $('next').textContent=s.step===5?'Start again ↺':'Next →';
 pages[s.step]();
}
function stage(n){
 s.step=n;
 if(n===1){s.left=s.edge+s.edge%2;s.xy=d.nodes[s.edge+1-s.edge%2].color}
 paint();
 if($('steps').getBoundingClientRect().top<0)$('steps').scrollIntoView({block:'start'});
}
document.addEventListener('click',e=>{
 const t=e.target.closest('button'); if(!t)return;
 if(t.id==='reset'){s={...initial};stage(0);return}
 if(t.id==='next'||t.id==='back'){stage((s.step+(t.id==='next'?1:5))%6);t.focus({preventScroll:true});return}
 const {key,v,leaf}=t.dataset;
 if(key==='step')stage(+v);
 else {s[key]=+v;if(leaf)s.xy=1;if(key==='pair'&&+v)s.half=d.pairs[+v].indexOf('1');paint()}
 const ref=document.querySelector(`[data-key="${key}"][data-v="${v}"]`);
 if(ref&&e.detail===0)ref.focus({preventScroll:true});
});
document.addEventListener('input',e=>{
 const t=e.target;
 if(t.type==='range'){
    // Preserve the active slider while redrawing so drag and keyboard repeat work.
    const key=t.id;
    s[key]=Number(t.value);
    const tools=$('tools');
    const row=t.parentElement;
    const old=tools.id;tools.id='active-tools';
    const detached=document.createElement('div');
    detached.id=old;tools.after(detached);
    pages[s.step]();
    const changed=detached.firstElementChild;
    row.firstElementChild.replaceWith(changed.firstElementChild);
    row.lastElementChild.replaceWith(changed.lastElementChild);
    row.querySelector('button:last-of-type').replaceWith(changed.querySelector('button'));
    detached.remove();tools.id=old;
 }else if(t.dataset.flag){const k=t.dataset.flag;s[k]=+t.checked;paint();document.querySelector('[data-flag]').focus({preventScroll:true})}
});
// Section 5. The gap at 2k+1 compares rows k and min(k+1,4).
function ringExample(){
 const k=s.gap,j=2*k+1,after=Math.min(4,k+1);
 const {wires,commands,results}=d.ring,r=results[s.outside];
 const pos=i=>i<10?polar(221,204,150,i,10):polar(221,204,77,i-10,8);
 const kept=i=>((i<j?i:i-j)%2===0);
 const gapCount=r.gaps[k],beforeBit=+(r.counts[k]===1),afterBit=+(r.counts[after]===1);
 let art=seq(10,i=>line(pos(i),pos((i+1)%10),kept(i)?teal:pale,kept(i)?7:3,kept(i)?'':'6 6'));
 for(const [a,b] of wires){
   if(a===0)continue;
   const subst=x=>x===j?10:x;
   art+=line(pos(subst(a)),pos(subst(b)),a===j||b===j?rust:ink,a===j||b===j?5:3);
 }
 for(const [a,b] of r.outside)art+=line(pos(a+10),pos(b+10),'#6351ad',4,'5 6');
 art+=seq(18,i=>dot(pos(i),i<10?17:14,i===j||i===0?rust:i<10?teal:ink)+label(...pos(i),i<10?i:i-10,'inverse'));
 art+=label(519,81,'Gap at '+j,'big')+label(519,145,'Before  '+beforeBit)+label(519,182,'After  '+afterBit)+label(519,233,'XOR  '+(beforeBit^afterBit),'cool big')+label(519,311,gapCount===1?'1 circuit':gapCount+' circuits',gapCount===1?'cool big':'hot big');
 panel('Ten positions  ·  four commands','A gap tests two consecutive rows','Sections 5 & 7  /  Film 15–19',
 svg(401,'Outer ring with gaps at zero and the chosen odd position. Inner dots are terminals.',art)+foot('Teal · kept edges &nbsp; / &nbsp; Orange · redirection &nbsp; / &nbsp; Purple · exterior'),
 row('Gap '+[1,3,5,7,9].map((g,i)=>button('gap',i,g)).join(''))+
 row(button('outside',0,'Consecutive exterior')+button('outside',1,'Later read'))+row(button('ring',0,'← Four ends',false)),
 `<p>The outer labels are sockets. Inner labels are terminals. Omit the entry at 0, then redirect the wire from socket ${j} to terminal 0. Both gaps keep their two ring edges.</p>`+
 table(['Row','Command','Circuits'],r.counts.map((v,i)=>[i,i===4?'Repeat':commands[i].join(', '),v]),k)+
 box(`<b>Rows ${k} and ${after}</b> give ${beforeBit} ⊕ ${afterBit} = ${beforeBit^afterBit}. ${gapCount===1?'This gap connects.':'No tour here.'}`)+
 `<p>${s.outside?'The Later read uses a different exterior. Every ordinary row passes, so each gap fails.':'The consecutive exterior passes only at row 3. Exactly its two neighboring gaps connect.'}</p>`);
}
paint();
