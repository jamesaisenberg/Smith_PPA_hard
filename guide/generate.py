"""Build linked PDF and Markdown from the actual Lean declaration ranges."""
from load import *
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
import textwrap,collections
from pypdf import PdfReader
for f,file in [('s','lato/Lato-Regular'),('b','lato/Lato-Bold'),('q','dejavu/DejaVuMathTeXGyre'),('m','dejavu/DejaVuSansMono'),('ser','dejavu/DejaVuSerif')]:
 fm.registerFont(TTFont(f,'/usr/share/fonts/truetype/'+file+'.ttf'))
notes={}
for line in (here/'notes.txt').read_text().splitlines():
 name,t=line.split(' ',1); i=byname[name]['id']
 assert i not in notes and t.count('|')==1,name
 notes[i]=t.split('|')
assert set(notes)==set(range(1,len(rows)+1))
assert {x['name'] for x in raw if x['pass']=='frontier'}=={q.split('@')[0] for r in raw if r['pass']=='project' for q in r['external'] if '@CslibFrontier.' in q}
assert len(rows)==781 and nproject==747 and len(byname)==len(rows)
groups=collections.defaultdict(list)
for r in rows:groups[9 if r['pass']=='frontier' else r['depth']].append(r)
assert list(groups)==list(range(10))
def fmt(r):return f"{tag(r['id'])}   {short(r['name'])}"
def label(r):
 return (('CSLib Frontier   /   ' if r['pass']=='frontier' else '')+r['module'].split('.')[-1]+'.lean   '+str(r['lines'][0])+('–'+str(r['lines'][1]) if r['lines'][1]!=r['lines'][0] else ''))
ink='#142f41';soft='#526777';teal='#006c63';rust='#a24126';paper='#edf4f4';rule='#cddbdc'
W,H=A4;l=39;R=W-l;w=R-l
pdf=here/'smith-statement.pdf'
c=Canvas(str(pdf),pagesize=A4,invariant=1)
c.setTitle('Odd-degree SMITH is PPA-complete | A guide to the Lean 4 proof')
c.setAuthor('SMITH formalization guide')
links=[];page=0;missing=set();anchors={}
def txt(x,t,f='s',size=10,color=ink,y0=None,dest=None):
 h=y if y0 is None else y0
 missing.update((f,ch) for ch in t if ord(ch) not in fm.getFont(f).face.charWidths)
 c.setFillColor(HexColor(color));c.setFont(f,size);c.drawString(x,h,t)
 end=x+fm.stringWidth(t,f,size)
 assert end<=W-24 or not t.strip(),(t,x,h,end)
 if dest:
  c.linkRect('',dest,(x,h-2,end,h+size),relative=0,thickness=0);links.append(dest)
 return end
def bar(h):
 c.setLineWidth(.55);c.setStrokeColor(HexColor(rule));c.line(l,h,R,h)
def anchor(k,h):
 assert k not in anchors,k
 anchors[k]=(page,h)
 c.bookmarkPage(k,fit='XYZ',left=0,top=h,zoom=0)
def fresh(name):
 global page,y
 if page:c.showPage()
 page+=1;y=H-41
 txt(l,'SMITH    /    LEAN 4', 'b',9,teal,dest='home')
 txt(R-fm.stringWidth(name,'b',9),name,'b',9,soft)
 bar(y-11);y-=39
 bar(45)
 for offset,title,key in [(0,'Contents','home'),(69,'Statement','scope'),(143,'Hardness','hard'),(211,'Membership','member'),(298,'Catalog','level0'),(368,'CSLib Frontier','appendix'),(450,'Index','index')]:
  txt(l+offset,title,'b',9,teal,26,key)
 txt(R-19,str(page),'b',10,ink,26)
def lines(s,length,f='s',sz=10.4):
 a=[];t=''
 for word in s.split():
  u=(t+' '+word).strip()
  if t and fm.stringWidth(u,f,sz)>length:a.append(t);t=word
  else:t=u
 return a+[t]
def par(s,col=ink):
 global y
 for line in lines(s,w,'s',11.6):txt(l,line,'s',11.6,col);y-=16
 y-=10
def sub(t):
 global y
 txt(l,t,'b',14,teal);y-=21
def heading(t,n):
 global y
 anchor(n,y+32);c.addOutlineEntry(t,n,0);txt(l,t,'ser',19);y-=31
def wrapped(src):
 return [v for line in src.expandtabs().splitlines() for v in textwrap.wrap(line,99,subsequent_indent='    ',replace_whitespace=False,drop_whitespace=True) or ['']]
fields={r['id'] for r in rows if re.match(r"^[\w']+\s*:",r['src'])}
def target(tok,ids,blockers):
 # Restrict matches to the declaration's Lean dependencies.
 parts=tok.strip('.').split('.')
 while parts and parts[-1].isdigit():parts.pop()
 for n in range(len(parts),0,-1):
  for j in range(len(parts)-n+1):
   key='.'.join(parts[j:j+n])
   if key in blockers or key in ('val','prop','property','toFun','mk','fst','snd','ext','rfl','map','filter','theorem','by','def'):continue
   cand=[i for i in ids if rows[i-1]['name']==key or rows[i-1]['name'].endswith('.'+key)]
   if len(cand)!=1:continue
   if not j and n==1 and cand[0] in fields and not tok.startswith('.'):continue
   return tag(cand[0])
 return None
def block(i):
 global y
 r=rows[i-1];ids=refs(r);a=wrapped(r['src'])
 binders=set(re.findall(r"(?<=[({⦃])([\w']+)\s*:",r['src']))
 binders.update(re.findall(r"\b(?:let|fun|intro|have)\s+([\w']+)",r['src']))
 c.setFillColor(HexColor(paper));c.roundRect(l,y-11*len(a)-5,w,11*len(a)+11,3,fill=1,stroke=0)
 y-=7
 for line in a:
  x=l+8
  for tok in re.findall(r"[\w'.]+|[^\w'.]+",line):
   k=target(tok,ids,binders) if re.search(r'\w',tok) else None
   x=txt(x,tok,'q' if '𝒞' in tok else 'm',8.2,teal if k else ink,dest=k)
  y-=11
 y-=16
fence=chr(96)*3
md=['# Odd-degree SMITH is PPA-complete','']
def prose(s):
 global y
 md.append(re.sub(r'\b(D\d{3}|F\d{2})\b',r'[\1](#\1)',s)+'\n')
 for line in lines(s,w,'s',11.5):
  x=l
  for bit in re.split(r'\b(D\d{3}|F\d{2})\b',line):
   k=bit if re.fullmatch(r'D\d{3}|F\d{2}',bit) else None
   x=txt(x,bit,'b' if k else 's',11.5,teal if k else ink,dest=k)
  y-=16
 y-=10
def chapter(title,k,items):
 global y
 md.append('')
 fresh('Reading guide    /    '+str(page+1).zfill(2))
 heading(title,k);md.append(f'<a id="{k}"></a>\n## {title}\n')
 for n,i,ex in items:
  if n:sub(n);md.append('### '+n+'\n')
  if i:block(i);md.append(fence+'lean\n'+rows[i-1]['src']+'\n'+fence+'\n')
  prose(ex)
 assert y>=36,(title,y)
def jump(t,k):
 global y
 txt(l,t,'b',11,teal,dest=k);y-=21
 md.append(f'* [{t}](#{k})')
fresh('A guide to the Lean 4 proof');heading('Odd-degree SMITH is PPA-complete','home')
prose('Given a Hamiltonian cycle in a finite simple graph whose vertices all have odd degree, find a second Hamiltonian cycle. The cycle must change at least one edge. Lean proves PPA-completeness even if every vertex is cubic except for two adjacent vertices of equal odd degree greater than three.')
block(1)
md.extend([fence+'lean\n'+rows[0]['src']+'\n'+fence+'\n'])
prose('This is D001, the theorem with ordinary vertex lists as answers. The first conjunct concerns all odd-degree inputs. The second adds the strict two-hub promise. Neither the names of the hubs nor an upper bound on their degrees are supplied. The cubic case remains open.')
sub('Read the proof in nine steps')
for n,(t,k) in enumerate([
 ('What the statement quantifies over','scope'),('Hardness from LEAF to a second tour','hard'),
 ('Why a leaf changes a calculation','darts'),('How a tour tests a change','hole'),
 ('Why the path test survives in the actual graph','local'),('One edge, four cycles and the graph size','example'),
 ('Membership by rotating a path','member'),('A four-vertex instance, down to its bits','rotate'),
 ('Using the declaration catalog','catalog')],1):jump(str(n).zfill(2)+'     '+t,k)
y-=9;sub('Check the definitions');md.append('')
prose('Teal identifiers lead to the source entries. Start with the 33 results at depth zero, follow the definitions in breadth-first order or use the alphabetical index. The appendix stops at the first layer of CSLib Frontier.')
for j in range(0,9,3):
 for d in range(j,j+3):
  group=groups[d];a,b=tag(group[0]['id']),tag(group[-1]['id'])
  txt(l+173*(d-j),f"Depth {d}     {a}–{b}",'b',10.5,teal,dest='level'+str(d))
  md.append(f'* [Depth {d}   {a}–{b}](#{a})')
 y-=20
jump('Appendix    /    CSLib Frontier    F01–F34','F01')
jump('Alphabetical index    /    All 781 entries','index')
assert y>30,y
chapter('1    Reading the main statement','scope',[
('The input carries the promise',34,'The braces describe a subtype. The underlying data are a graph and a list. In Lean, x.val.1 is the graph and x.val.2 is the supplied tour. A proof certifies that every vertex has odd degree and that the list is a tour. Only the data contribute bits to the input encoding D035.'),
('What makes an answer different?',54,'The list p must enumerate the declared vertices once, contain at least three entries and close up along edges (D052). Comparing edge sets (D055) identifies lists up to starting point and direction. On the same four vertices, [1, 2, 3, 0] and [0, 3, 2, 1] both describe the cycle [0, 1, 2, 3].'),
('Why are there two answer relations?',36,'D036 requires the exact encoding of a replacement list. D040 uses a square array of bits decoded to such a list. F07 decodes a row by counting its ones. D418 encodes a label using its first index in the vertex list. Both conversions take polynomial time. D025 and D026 check the list convention and bound answer length. D002 and D003 give the ordinary and strict results for the array convention.'),
('What does completeness require?',764,'In the last line the calligraphic letter denotes the class. In D001 the class is PPA (F16). Membership includes efficient verification and a polynomial bound on answers. Hardness means every problem in the class reduces to this one (F18). The explicit reduction format is F19. The two directions use the same promised input and answer relation. D023 gives membership and D024 gives hardness. Those are precisely the two components of D002.')])
chapter('2    Hardness from LEAF to SMITH','hard',[
('The direction of a search reduction',7,'The first map takes a LEAF input a to a graph with a known cycle. The second takes a and any other tour and returns a solution for a. D005 gives both maps and their costs together. D006 states the reduction again using elementary list and machine definitions.'),
('A promise that must be earned',50,'Two distinct binary words are neighbors when each proposes the other. Duplicate proposals count once. If zero has even degree, it is already a solution (F24), even at width zero. The builder substitutes a fixed single edge in that branch, and the decoder returns the original zero. Otherwise, zero is a known leaf.'),
('From the known leaf to the supplied tour',47,'D013 and D014 isolate the path computation. In the full graph, D015 classifies every valid state and D016 gives one marked cycle per leaf. The builder deletes the marked edge in each of two copies and connects corresponding endpoints. Its supplied tour uses the known leaf on both sides.'),
('Why every returned tour works',20,'Any cycle spanning both sides must use both crossing edges. Restoring the marks produces an ordered pair of cycles, hence two leaves by D017. A different edge set changes at least one side. D431 selects a changed side and D149 reads the corresponding vertex. D005 bounds the graph by 1,040p vertices and 1,820p edges for p tape cells. It also bounds the decoder’s running time even on malformed lists. Its correctness needs the two hypotheses printed above.')])
chapter('3    Why a leaf changes a calculation','darts',[
('A missing choice singles out the leaves',487,'Each edge u–v gives a five-position path from u through the dart (u, v), the unordered edge, then the dart (v, u) to v. Call the original nonisolated vertices and the edge objects left objects. The darts at each left object have distinct colors among 0, 1 and 2 (D641 and D708). A leaf has only one dart, of color 0 or 2. D487 gives it a fictitious second option of color 1.'),
('The one public deletion',319,'Encode the three colors by 00, 10 and 01. The first test D317 accepts the two options. The new condition removes exactly code 10 at a leaf. Thus the assignments lost in D083 have a direct interpretation. There is one for each leaf. D086 fixes the rest of the public tape, including all unused bits.'),
('Why introduce the darts?',0,'After deletion every surviving option is an incidence. Equivalently, specify a dart and choose its tail or its edge. The two descriptions permit the calculation to switch from pairs grouped by left object to pairs grouped by dart. A fixed incidence determines the gates of both lookups, so there is no extra choice of workspace.'),
('Why store intermediate values?',203,'The schedule first sets up the two options, then deletes the fictitious ones at V. It writes the other record one equation at a time (D454), then unwinds the reverse computation, ending with the choice of a left color. All changes except the public one have a target bit. At such a change no other engaged block reads that target. This isolation is the reason for the schedule.')])
chapter('4    How a tour tests a change','hole',[
('A marked tour makes a single choice',88,'The hub h has a marked edge to the start s. A tour through that edge uses just one more hub edge, to some port. Each wire is a path from one core vertex to another through two ports. The port selected by h loses its ordinary attachment at a. All other wire paths are forced. Suppressing these paths redirects the selected end to s and leaves a hole at a.'),
('Degree two is only half of the test',0,'Every core vertex other than a must omit exactly one core edge. The omitted edges form the matching D190. The surviving graph is a union of cycles. D192 requires all Boolean colorings constant along its connections to be constant on the core. This rules out a second component. Two codes containing the same omitted edges in different orders represent the same state D091.'),
('The three ways to match four ends',0,'Temporarily remove two pairs. A closed component elsewhere makes all three completions fail. Otherwise two paths remain. One pairing closes them separately, while two pairings join them into one circuit. Consequently the third pairing passes precisely when the first two disagree. The before and after states of a command use the first two pairings.'),
('Where the third pairing appears',81,'On a path the missing matching alternates. At the hole both neighboring edges survive, shifting the alternation. Together with the redirected wire this realizes the third pairing. In D077 the path is tested against the data supplied by the tape. Markers occupy private changes, leaving the public change accessible. We still have to justify that the storage rings give exactly those data and introduce no other successful holes.')])
chapter('5    From the path test to the graph','local',[
('A read is a choice of pairing',626,'The four inputs a, t, x, y arrive in order t, x, a, y. Each contributes six terminals. The pair (0, 25) uses the remaining two. The old condition is a AND (NOT y). The new one toggles that value when t AND (NOT x) holds. See D646 and D647.'),
('How Y borrows a read from X',634,'Each cell stores a bit in an alternating phase around a ring. The physical table begins with Y, while the visits begin at X. X has already returned to idle when Y turns. Its first read carries the value Y needs. Three pairs in D724 connect the shared terminals. D361 spells out what these bridges must preserve.'),
('A hole in the parent ring',18,'With the parent phase normalized, connectivity is equivalent to the public opening and an accepted tape. D014 forced path site 124 in the abstract test. D123 and D124 identify the corresponding opening on the board. D362 transfers the test to the actual wires.'),
('A hole in a child ring',0,'A nonconstant two-coloring that agrees along every surviving edge witnesses disconnection. D718 gives this local obstruction for the base ring. D672 extends the chain, D019 supplies the exterior and D354 lifts a witness to the full graph. Such a hole cannot produce a tour. These cases together yield the exact graph classification D015.')])
chapter('6    One edge gives four cycles','example',[
('Start with two one-bit names',0,'Use circuits that propose the constants one and zero. Each vertex names the other and itself. Removing self-proposals leaves one edge. Both endpoints are leaves and zero is the supplied leaf. The incidence path consists of vertex 0, dart (0, 1), the edge, dart (1, 0) and vertex 1.'),
('Locate the public change',124,'Each of the two vertices offers a choice labeled 10, which the public test removes. The public turn is command 61 counting from zero. Its site in D014 is twice 61 plus two, or 124. The corresponding slot in ring zero is 123. D516 adds one to a positive slot.'),
('Count the graph in the companion example',32,'The Python example uses p = 127 tape cells, width d = 2 and 508 nonzero reads. By D033 the command count L is 39 times 127 plus 95 times 2 plus 47, or 5,190. The formula above gives r = 17,749 and f = 17,242. D027 and D028 give 69,984 vertices, 122,216 edges and common hub degree 17,243. D029 proves that this degree is unbounded across inputs.'),
('Which four cycles?',0,'By D017 the ordered pairs are (0, 0), (0, 1), (1, 0) and (1, 1). The first is supplied. For (0, 1) the first side agrees, so the decoder reads the second side and returns 1. In (1, 1) either side works. The equivalence excludes a fifth cycle. The counts use the companion implementation’s tape size. Lean and Python need not assign identical numeric labels.')])
chapter('7    Membership by rotating a path','member',[
('Fix the first oriented edge',8,'We now start with any promised SMITH instance. A port D133 is a spanning path p starting with the same two vertices as the supplied tour Q, together with a legal pivot i. The pivot must be adjacent to the last vertex and must be neither the first vertex nor the last two positions (D071).'),
('One neighbor changes the path',288,'Reverse the part strictly after i. This preserves the first edge and gives a new path. Its pivot still works because the old successor becomes the endpoint. The same reversal restores p. Thus this move pairs up all legal ports without a fixed point.'),
('The other neighbor changes the pivot',265,'Reflect the pivot in the ordered list of legal pivots. When the number of choices is odd, only the middle one stays fixed. This self-proposal gives no edge. The rotation still supplies an edge, so just this port has degree one (D030).'),
('Why the remaining ports represent tours',12,'The endpoint has odd degree. Its predecessor is excluded. Its edge to the first vertex, when present, is excluded too. All other neighbors are pivots. Thus there are oddly many pivots exactly for paths that close into tours. D031 proves that only Q can close using the supplied edge set, since the first edge fixes the direction.')])
chapter('8    A four-vertex membership example','rotate',[
('Take the complete graph on 0, 1, 2, 3',0,'List the vertices in this order and supply Q = [0, 1, 2, 3]. Each degree is three. The first two entries must remain 0, 1. Only index 1 is a legal pivot, so it is its own mirror. Rotating there gives [0, 1, 3, 2]. This path also closes and its last vertex has the same unique pivot.'),
('Which name is zero?',135,'The port (Q, 1) is the origin D164. For four vertex entries, D066 gives 1 + 16 + 4 = 21 bits. All 21 are zero at the origin. A string purporting to give this port its ordinary name fails the re-encoding check D287. Both neighbors fix malformed strings, leaving them isolated.'),
('Name the opposite leaf',264,'For ([0, 1, 3, 2], 1) the bits in groups are 1 / 0000 1000 1110 1100 / 1000. The leading bit marks an ordinary name. The row weights are 0, 1, 3, 2. The first false bit of the final group occurs at index 1. D069 recovers precisely the new path and pivot.'),
('Read the answer back',11,'FourVertices.lean checks this example. The ports propose each other by rotation. Pairing proposes each port to itself, so the two names are leaves. The nonzero one decodes to a cycle using the new edges {1, 3} and {0, 2}. D021 and D022 give the general polynomial costs. D010 reduces to the implicit graph, D008 gives circuit LEAF, and D023 states membership.')])
chapter('9    Using the declaration catalog','catalog',[
('Choose a starting point',0,'Read D001 for the list result, D002 for the square certificate and D005 for the quantitative reduction. D006 strips away the promise types. D009 asserts existence for every promised input. D003 requires two higher degrees, while D004 also allows degree three. A hard class containing cubic graphs does not settle the cubic problem.'),
('Read a declaration as a sentence',0,'In a theorem, read the text after the colon as the claim. In a definition, the expression after the assignment sign gives the meaning. Braces around arguments let Lean infer them. A name can come from the surrounding section. In D014, M is a pair of networks (D045) and z a normalized input (D073). In D012, x is the input instance and p the path.'),
('Follow the links',0,'Each entry gives its source file and line range. Teal names inside Lean point to entries identified among that declaration’s dependencies. See also includes implicit uses and field projections. Headings shorten the SmithOdd and SmithOdd.Short prefixes. A field is printed in the context of its parent structure. The index uses these shortened names.'),
('What the walk includes',0,'Lean starts with 33 declarations and follows types and definition bodies breadth first. It inspects constructor types and skips theorem proofs. Generated auxiliaries and constructors are grouped with their declarations. Further proof lemmas are available in the Lean project. The 747 project entries are followed by the first 34 CSLib Frontier entries. Other library dependencies stop the walk.'),
('What was checked',0,'Lean computed the axiom dependencies of all 33 starting declarations. Only propext, Classical.choice and Quot.sound occur. This check concerns the formal declarations. The prose is a reading aid, and the example calculations are illustrations. The inventory and build instructions accompany this guide.')])
for depth,rr in groups.items():
 name='Appendix   /   CSLib Frontier' if depth==9 else ('The 33 starting declarations' if depth==0 else f'Dependency depth {depth}')
 fresh(name);heading(name,'appendix' if depth==9 else 'level'+str(depth))
 md.append('## '+name+'\n')
 if depth==9:
  intro='Each entry here comes from CSLib Frontier. This appendix includes the directly reached declarations once each. Links between entries stay within that selection. The Lean project pins the library in lake-manifest.json.'
  par(intro);md.append(intro+'\n')
 for r in rr:
  i=r['id'];src=r['src'];ids=refs(r);des=notes[i]
  arr=[lines(z,w-74) for z in des];req=56+11*len(wrapped(src))+sum(14*len(a)+4 for a in arr)+14*((len(ids)+10)//11)+15
  if y-req<43:fresh(name)
  anchor(tag(i),y+17);c.addOutlineEntry(fmt(r),tag(i),1)
  bar(y+13)
  txt(l,tag(i),'b',11,rust);end=txt(l+38,short(r['name']),'b',12)
  lab=label(r);sz=min(9,(R-end-6)/fm.stringWidth(lab,'s',1))
  txt(R-fm.stringWidth(lab,'s',sz),lab,'s',sz,soft)
  assert sz >= 7.25,(i,sz)
  y-=20;block(i)
  for k,a in enumerate(arr):
   txt(l,['Mathematics','Reading Lean'][k],'b',9,teal)
   for ln in a:txt(l+74,ln,'s',10.4);y-=14
   y-=4
  for q in range(0,len(ids),11):
   if not q:txt(l,'See also','b',9,soft)
   for j,link in enumerate(ids[q:q+11]):txt(l+74+38*j,tag(link),'b',9.1,teal,dest=tag(link))
   y-=14
  y-=20
  assert y>12,(i,y)
  md.extend([f'<a id="{tag(i)}"></a>\n### {fmt(r)}\n',lab+'\n',fence+'lean\n'+src+'\n'+fence+'\n','**Mathematics**  '+des[0]+'\n','**Reading Lean**  '+des[1]+'\n','  '.join(f'[{tag(k)}](#{tag(k)})' for k in ids)+'\n'])
md.append('<a id="index"></a>\n## Alphabetical index\n')
indexrows=sorted(rows,key=lambda r:short(r['name']).lower())
for j in range(0,len(rows),90):
 sect=indexrows[j:j+90]
 fresh('Alphabetical index    /    '+str(1+j//90))
 if j==0:heading('Alphabetical index','index')
 else:
  txt(l,'Alphabetical index','ser',19);y-=31
 for idx,r in enumerate(sect):
  kind=tag(r['id']);q=short(r['name'])
  x=l+(idx//45)*262;h=y-14.7*(idx%45)
  txt(x,kind,'b',8.8,teal,h,kind)
  txt(x+30,q,'s',min(9.6,222/fm.stringWidth(q,'s',1)),ink,h,kind)
  md.append(f'* [{kind}   {q}](#{kind})')
c.save();(here/'Guide.md').write_text('\n'.join(md))
print(page,'pages',len(links),'links','missing',missing)
assert not missing,missing
reader=PdfReader(pdf)
assert len(reader.pages)==page
cnt=0
pageids={pg.indirect_reference.idnum:i for i,pg in enumerate(reader.pages,1)}
for pg in reader.pages:
 for obj in pg.get('/Annots',[]):
  t=obj.get_object()
  if t.get('/Subtype')!='/Link':continue
  place=t.get('/Dest')
  dest=links[cnt];expected=anchors[dest]
  assert pageids[place[0].idnum]==expected[0] and abs(place[3]-expected[1])<0.01,(dest,place,expected)
  cnt+=1
assert cnt==len(links)
assert {tag(r['id']) for r in rows} <= set(links)
print('All destinations resolved to their expected pages and positions')
