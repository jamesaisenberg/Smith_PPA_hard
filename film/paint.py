"""Original vector diagrams. Graph geometry uses every exported edge and the checked tour masks."""
from script import *
from math import sin,cos,pi
import cairo,json,functools
g=json.loads((F.parent/'explorer/graph.js').read_text().strip()[8:-1])
N,H=g['n'],g['h']; E=g['edges']; edges=list(zip(E[::2],E[1::2])); keep=dict(zip(edges,g['mask']))
def picked(i,j,t=2,off=0):return bool(keep[off+min(i,j),off+max(i,j)]&t)
white='F8F4E7';ice='B5CFDE';faint='446677';green='63E5C3';gold='FFBF69';red='FF8E82';sky='8EC4FA';bg='102936';panel='153444'
@functools.lru_cache(None)
def rgb(hex):return tuple(bytes.fromhex(hex)[i]/255 for i in range(3))
def color(cl,a=1):c.set_source_rgba(*rgb(cl),a)
def box(x,y,w,h,col=panel,r=13):
 c.new_sub_path()
 for u,v,i in [(x+w-r,y+r,-1),(x+w-r,y+h-r,0),(x+r,y+h-r,1),(x+r,y+r,2)]:c.arc(u,v,r,pi*i/2,pi*(i+1)/2)
 c.close_path();color(col);c.fill()
def line(x,y,u,v,col=ice,w=3,dash=False):
 c.set_line_cap(cairo.LINE_CAP_ROUND);c.set_line_width(w);color(col)
 if dash:c.set_dash([6,7])
 c.move_to(x,y);c.line_to(u,v);c.stroke();c.set_dash([])
def dot(x,y,r=6,col=white):
 color(col);c.arc(x,y,r,0,2*pi);c.fill()
def text(x,y,s,size=26,col=white,bold=False,align=0,maxw=1150,font='DejaVu Sans'):
 s=str(s).replace('c̄','¬c').replace('x̄','¬x').replace('ȳ','¬y').replace('vₘ','vₘ').replace('⨁','⊕')
 c.select_font_face(font,cairo.FONT_SLANT_NORMAL,cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL);c.set_font_size(size)
 ext=c.text_extents(s)
 if ext.width>maxw:c.set_font_size(size*maxw/ext.width);ext=c.text_extents(s)
 x=x-ext.x_bearing-(ext.width*(align+1)/2)
 color(col);c.move_to(x,y-ext.height/2-ext.y_bearing);c.show_text(s)
def node(x,y,s,col=green,r=27):
 dot(x,y,r,col);text(x,y,s,23,bg,True,maxw=r*1.69)
def pt(x,y,r,a):return x+r*cos(a),y+r*sin(a)
def seg(a,b,col=ice,w=3,d=False):line(*a,*b,col,w,d)
def token(x,y,t,col=white,m=310):text(x,y,t,24,col,True,maxw=m)
def caption(x,y,t,col=ice,m=390):text(x,y,t,21,col,maxw=m)
def arrow(x,y,u,v,col=ice):
 line(x,y,u,v,col,3);a=(u-x);b=(v-y);l=max(1,(a*a+b*b)**.5);a,b=a/l,b/l
 for s in [-1,1]:line(u,v,u-13*a+s*7*b,v-13*b-s*7*a,col,3)
def ease(u):u=max(0,min(1,u));return u*u*(3-2*u)
def table(x,y,w,rows,step=56,hi=-1):
 for k,row in enumerate(rows):
  if k==hi:box(x,y+k*step-step*.45,w,step*.9,'274C56',8)
  for i,s in enumerate(row):
   text(x+w*(i+.5)/len(row),y+k*step,s,20 if not k else 26,ice if not k else gold if k==hi else white,k==hi,maxw=w/len(row)-20)
def pivots(q):
 # A node here is a path with one legal pivot. Rotation gives the other
 # incident edge, which leads to a different path with the same pivot.
 text(641,170,'Legal pivots along one closing path',25,white,True)
 xs=[237,438,640,842,1043]
 for k in range(5):
  line(xs[k],342,xs[k],397,faint,3)
  dot(xs[k],397,5,ice)
 for k,height,t in [(0,161,.31),(1,86,.46)]:
  a,b=xs[k],xs[4-k]
  c.move_to(a,313);c.curve_to(a,313-height,b,313-height,b,313)
  color(green if q>t else faint);c.set_line_width(4);c.stroke()
 for k,x in enumerate(xs):node(x,330,'i'+str(k+1).translate(str.maketrans('12345','₁₂₃₄₅')),gold if k==2 and q>.59 else white,27)
 caption(237,433,'rotation',ice)
 if q>.59:
  token(640,443,'one rotation, no partner',gold,780)
  caption(640,502,'This middle pivot gives a leaf in the graph of paths and pivots.',ice,1020)
 else:caption(640,493,'Pair pivots on this path. Rotation leads to a different path.',ice,1000)

def formal(j,q):
 if j==0:
  for k,(name,left,right,detail) in enumerate([
      ('Membership','SMITH','LEAF','Rotate paths and pair pivots'),
      ('Hardness','LEAF','SMITH','Build rings and splice the two halves')]):
   y=243+178*k;col=green if not k else gold
   box(94,y-73,1092,148,panel)
   text(131,y-22,name,27,col,True,-1);text(131,y+26,detail,22,white,False,-1)
   token(727,y,left,white);arrow(815,y,960,y,col);token(1073,y,right,white)
   dot(815+145*ease(q*2-k),y,6,col)
 elif j==1:
  table(108,192,1064,[['Verified in Lean 4','Conclusion'],['One marked half','One tour per leaf'],['Splice','One tour per ordered pair'],['Every other tour','A nonzero leaf in a changed half']],77,1+min(2,int(q*3)))
  caption(640,504,'At most 1,040 p vertices and 1,820 p edges, for p tape bits',green,1010)
 elif j==2:graph(j,q)
 else:
  hubs(3,q)


def tour(j,q,mode):
 if mode=='member':
  if j==3:return pivots(q)
  a=[(145+158*i,310) for i in range(7)]
  for i in range(6):seg(a[i],a[i+1],red if i==2 and j else green,5,i==2 and j)
  c.move_to(*a[2]);c.curve_to(470,140,1093,140,*a[6]);color(gold);c.set_line_width(4);c.stroke()
  for i,p in enumerate(a):node(*p,['v₁','v₂','vᵢ','','','','vₘ'][i],green if i<2 else gold if i in (2,6) else white,25)
  if j==1:
   # Traverse the prefix, the curved rotation edge and the reversed suffix.
   if q<.32:pos=(145+316*q/.32,310)
   elif q<.63:
    t=(q-.32)/.31;u=1-t
    pos=tuple(sum(w*m for w,m in zip((u**3,3*t*u*u,3*u*t*t,t**3),vs)) for vs in [(461,470,1093,1093),(310,140,140,310)])
   else:pos=(1093-474*(q-.63)/.37,310)
   dot(*pos,9,red)
  token(640,430,['Fix the starting edge and its direction','Reverse the suffix   •   keep the starting edge','Open path   −1     •     Closing path   −2'][j],green,950)
  caption(640,488,['A spanning path visits each vertex once.','The gold edge joins the pivot to the old endpoint.','Only a closing path has an odd number of rotations.'][j],ice,1090)
  return
 pts=[pt(390,334,162,-pi/2+i*pi/3) for i in range(6)]
 ring=[0,1,2,3,4,5];alt=[0,1,4,5,2,3]
 for i in range(6):
  for h in range(i):
   if (i-h)%2:seg(pts[i],pts[h],faint,3)
 order=alt if j>=2 else ring
 for i,v in enumerate(order):seg(pts[v],pts[order[(i+1)%6]],green if j<2 else gold,6)
 for i,p in enumerate(pts):node(*p,str(i),white,20)
 i=int(q*6)%6;t=q*6%1;a=pts[order[i]];b=pts[order[(i+1)%6]]
 dot(a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,9,red)
 token(876,242,'A cubic example',green);caption(876,302,'Six vertices   ·   nine edges')
 token(876,374,'0   1   2   3   4   5   0',green)
 token(876,431,'0   1   4   5   2   3   0',gold if j>=2 else faint)
def mint():return green
def darts(j,q,example=False,pairs=False):
 t=ease(q*2) if j==0 else 1
 xs=[150,640-246*t,640,640+246*t,1130];names=['0','0 → 1','{0,1}','1 → 0','1'] if example else ['u','(u,v)','{u,v}','(v,u)','v']
 y=261 if pairs else 305
 if pairs or (example and j>0):t=1;xs=[150,395,640,885,1130]
 for k in range(4):
  x,u=xs[k],xs[k+1];line(x,y,u,y,green if not pairs else [green,gold][k//2],5)
  if not pairs and k==int(q*4)%4 and q<1:dot(x+(u-x)*(q*4%1),y,7,white)
 for i,x in enumerate(xs):
  if i in (0,4) or t>.44:
   node(x,y,names[i],gold if i%2 else green,43);caption(x,y-78,('dart' if i%2 else 'edge' if i==2 else 'vertex'))
 if pairs:
  for i in [0,4]:
   x=xs[i];line(x,y+46,x,y+143,red,3,True);node(x,y+149,'10',red,29)
   if j>=2:line(x-35,y+116,x+35,y+182,white,4)
  token(640,405,'One extra choice at each leaf',red,660);caption(640,468,'Keep the four real incidences',ice,600)
 elif example:token(640,442,'color 0    →    code 00             •             color 2    →    code 01',ice,1000)
 else:token(640,441,'A dart meets its tail and its edge',ice,930)
def offers(j,q):
 table(92,208,1096,[['Left object','A T','Choices  x y','Delete','Genuine'],['0','10','00    10','10','00'],['{0,1}','01','00    01','—','00    01'],['1','11','10    01','10','01']],72,[1,2,3,1][j])
 token(640,501,'Deleted choices   ↔   leaves 0 and 1',red,970)
def calc(j,q,mode):
 if mode=='block':
  for k,(u,v) in enumerate([('Idle','1'),('Old','G'),('New','G ⊕ F')]):
   x=275+365*k;box(x-144,192,288,189);caption(x,237,u);text(x,320,v,50,[ice,green,gold][k],True)
   if k:arrow(x-209,278,x-164,278,gold if j>=2 else ice)
  token(640,460,'G = a · ¬y            F = t · ¬x',white,900)
 elif mode=='encode':
  table(155,202,970,[['color','x y','new test'],['0','00','A ⊕ T'],['1','10','A'],['2','01','T'],['—','11','0']],61,[1,2,3,2][j])
  token(640,506,'Public veto     ¬(D · x)',red,900)
 elif mode=='tape':
  for k,a in enumerate([['c','¬c ℓ','c ℓ','left gates','A','T'],['x','y','z','z r','x r','y r','right gates']]):
   y=232+171*k;caption(104,y,'Left' if not k else 'Right');w=984/len(a)
   for i,s in enumerate(a):
    x=181+w*i;col=green if k==0 else gold;box(x,y-43,w-7,86,'214554',6);token(x+w/2-4,y,s,col,w-19)
  caption(640,507,'Each inactive field is zero. Gate values are forced by the record.',ice,1060)
 else:
  labels=['X','Y','V','write F','swap','erase G','C']
  for k,s in enumerate(labels):
   x=134+k*168;y=316
   if k:arrow(x-97,y,x-71,y,ice)
   col=red if k==2 else green if k<3 else gold;box(x-65,y-38,130,76,'284956',11);token(x,y,s,col,116)
  active=2 if mode=='change' else [0,2,3,5][j]
  x=134+168*active;line(x-59,377,x+59,377,red if active==2 else green,4)
  token(640,199,'One public change',red,920)
  caption(640,457,'false     →     paired choices     →     genuine incidences     →     false',ice,1100)
def lead(j,q):
 if j<2:
  for i,label in enumerate(['1','0']):
   x=420+440*i;box(x-116,179,232,74);token(x,216,'propose '+label,ice)
   arrow(x,258,860-440*i,354,gold)
  line(420,408,860,408,green,5)
  node(420,408,'0',green,41);node(860,408,'1',gold,41)
  caption(640,487,'Known leaf 0                                 Other leaf 1',white,940)
 else:
  for k,s in enumerate(['LEAF','SMITH','other tour','other leaf']):
   x=196+296*k;box(x-111,265,222,108,'224652',10);token(x,319,s,[green,white,gold,green][k],203)
   if k:arrow(x-173,319,x-126,319,ice)
  caption(640,447,'Handle zero separately when its degree is even.',ice,900)
def summary(j,q):
 for k,(name,desc) in enumerate([('01   Calculate','one deletion per leaf'),('02   Mark','a hub picks a hole'),('03   Hide','rings close private exits'),('04   Splice','two marked halves')]):
  x=105+(k%2)*548;y=175+(k//2)*169;box(x,y,520,143,'26535B' if k==j else panel)
  text(x+31,y+44,name,28,gold if k==j else green,True,-1);text(x+31,y+96,desc,24,white,False,-1)
@functools.lru_cache(4)
def graphimage(which):
 global c
 prev=c
 surf=cairo.ImageSurface(cairo.FORMAT_ARGB32,3000,1500);c=cairo.Context(surf);c.scale(3,3)
 pos=[]
 for j in range(2):
  x=252+496*j
  def a(i):return pi*j+(1-2*j)*(.13+.96*i/H*2*pi)
  pos.extend(pt(x,250,227,a(i)) for i in range(H));pos.append((x,250))
  pos.extend(pt(x,250,183,a(p)+(.00015 if i==3 else 0)) for i,p in enumerate(g['ports']) if i)
 assert len(pos)==2*N
 for k,(col,alpha,width) in enumerate([(sky,.13,.6),(green,.25,.53),(gold,.82,1.2),(red,1,2.6)]):
  c.new_path()
  for (u,v),m in zip(edges,g['mask']):
   if which==1 and not m&1:continue
   if which==2 and not m&2:continue
   typ=3 if u<N<=v else 0 if H in (u%N,v%N) else 1 if u%N>H or v%N>H else 2
   if which==3:
    if bool(m&1)==bool(m&2):continue
    typ=3 if m&1 else 1
   if typ==k:
    c.move_to(*pos[u]);c.line_to(*pos[v])
    if which==3:
     xx,yy=pos[u]
     c.move_to(xx+1.9,yy);c.arc(xx,yy,1.9,0,2*pi)
  color(col,1 if which==3 else alpha);c.set_line_width(2.8 if which==3 else width);c.stroke()
 if which!=3:
  for p in (0,H,N,N+H):dot(*pos[p],4.5,red)
 c=prev
 return surf
def graph(j,q,view=0):
 img=graphimage(view)
 c.save();c.rectangle(84,143,1112,365);c.clip()
 c.translate(640,323);c.scale(.76/3,.76/3);c.translate(-1500,-750)
 if view==3:
  c.set_source_surface(graphimage(0),0,0);c.paint_with_alpha(.19)
 c.set_source_surface(img,0,0);c.paint()
 c.restore()
 if view==3:
  box(229,266,331,120,panel)
  text(394,302,'Half 1',22,ice,True)
  text(394,351,'No changes',24,white)
  text(838,310,'Half 2',22,ice,True)
  text(838,356,'881 out    •    881 in',24,gold,True)
 text(640,533,['69,984 vertices     •     122,216 edges','Supplied tour     (0,0)','Alternative tour     (0,1)','1,762 edges change     •     removed in coral, added in mint'][view],22,ice)
def hubs(j,q):
 # A small actual splice. Each wheel has twelve ordinary spokes and
 # a thirteenth at s. Replacing the latter preserves all the degrees.
 splice=(j!=0 and (j!=1 or q>=.34))
 for k,x in enumerate([335,945]):
  h=(x,306);s=(x,448)
  rim=[pt(x,306,142,pi/2+i*2*pi/13) for i in range(13)]
  for i,p in enumerate(rim):
   seg(p,rim[i-1],ice,2.5)
   if i:seg(h,p,faint,2.4)
   elif not splice and (j!=1 or q<.25):seg(h,p,gold,5)
  for pt0 in rim:dot(*pt0,6,ice)
 if splice:
  line(335,306,945,306,gold,5)
  c.move_to(335,448);c.curve_to(466,547,814,547,945,448);color(green);c.set_line_width(5);c.stroke()
 for x in (335,945):
  node(x,306,'h',gold,24);node(x,448,'s',green,22)
 if j==3:
  token(640,170,'Two exceptions',gold,290)
  caption(640,241,'degree 13 here',ice,270)
  caption(640,404,'all others cubic',ice,274)
 else:
  token(640,185,'Both edges forced' if splice else 'Two marked halves',white,330)
  caption(640,408,'A splice preserves degrees' if splice else 'Remove both marks',ice,321)
@functools.lru_cache(1)
def selected_ring():
 # Keep the same vertex IDs at all magnifications. The second half and the
 # hub fan disappear before the camera moves. Only the opening still uses
 # the cached 3,000-pixel overview, shown at 38% of native width.
 bit,marker,a,b=g['rings'][67]
 n=b-a
 assert (bit,marker,n)==(68,84,114)
 assert (marker,a) in keep and (a+11,a+17) in keep
 assert all((min(v,w),max(v,w)) in keep for v,w in
            ((a+i,a+(i+1)%n) for i in range(n)))
 def loc(i,r=227):
  return pt(252,250,r,.13+.96*i/H*2*pi)
 # Fetch actual edges incident to this ring and the adjacent sector.
 # The thin spokes end at the true wire vertices and are viewport-clipped.
 start=a-1600
 pos={i:loc(i) for i in range(start,b)}
 pos[marker]=loc(marker)
 context=[];wires=[]
 for v,w in edges:
  if start<=v<b and H<w<N:
   assert g['ports'][w-H]==v
   pos[w]=loc(v,183)
   wires.append((v,w))
  if start<=v<a and w<a:context.append((v,w))
 return a,b,marker,pos,context,wires

def opacity(strength,fn):
 if strength<=0:return
 if strength>=1:fn();return
 c.push_group();fn();c.pop_group_to_source();c.paint_with_alpha(strength)

def zoom_ring(q):
 # This cue follows the narration. Each moving frame is a new drawing in
 # display coordinates. Keep all strokes and type independent of the zoom.
 a,b,marker,pos,context,wires=selected_ring()
 n=b-a
 def ramp(x,y):return ease((q-x)/(y-x))
 locate=ramp(.103,.156);move=ramp(.224,.445)
 fold=ramp(.734,.843);enter=ramp(.838,.884)
 x0,y0=pos[a];x1,y1=pos[b-1];cx,cy=(x0+x1)/2,(y0+y1)/2
 x=640+.76*(cx-500);y=323+.76*(cy-250)
 x+=(400-x)*move;y+=(340-y)*move
 scale=.76*(330/(.76*(y1-y0)))**move
 def project(i):
  u,v=pos[i];return x+scale*(u-cx),y+scale*(v-cy)
 if q<.224:
  def overview():
   c.save();c.translate(640,323);c.scale(.76/3,.76/3);c.translate(-1500,-750)
   c.set_source_surface(graphimage(0),0,0);c.paint();c.restore()
  opacity((1-ramp(.159,.224))*(1-.61*locate),overview)
  opacity(1-ramp(.183,.224),lambda:caption(640,532,'69,984 vertices     •     122,216 edges',ice,900))
  def aim():
   c.new_path();c.arc(x,y,18,0,2*pi);color(gold);c.set_line_width(2.5);c.stroke()
   line(x-14,y-14,519,205,gold,2)
   box(285,176,242,55,panel)
   token(406,204,'Bit 68    ·    y',gold,216)
  opacity(locate*(1-ramp(.18,.224)),aim)
 c.save();c.rectangle(76,136,1128,411);c.clip()
 def surroundings():
  # Draw each wire separately only where its spacing is resolvable.
  for traces,col,lw in [(wires,faint,.82),(context,ice,1.2),([(marker,a)],green,2.6)]:
   c.new_path()
   for v,w in traces:
    if traces is wires:
     # Thin the fan at low zoom so neighboring spokes do not merge.
     spacing=.96*2*pi*227*scale/H
     stride=1 if spacing>1.8 else 2 if spacing>.9 else 4 if spacing>.45 else 8 if spacing>.225 else 16 if spacing>.11 else 32
     if (v-a)%stride:continue
    c.move_to(*project(v));c.line_to(*project(w))
   c.set_line_width(lw);color(col);c.stroke()
 opacity(ramp(.166,.224)*(1-ramp(.43,.5)),surroundings)
 if fold==0:
  pts=[project(i) for i in range(a,b)]
 else:
  # Spread the same ordered points around an arc of increasing angular span.
  # Normalize its bounding box continuously to stay inside the diagram.
  theta=.13+.96*a/H*2*pi-2*pi
  start=theta+(-pi/2-theta)*fold
  step=2*pi*(.96/H*(1-fold)+fold/n)
  src=[pt(0,0,1,start+i*step) for i in range(n)]
  xx,yy=zip(*src);w=max(xx)-min(xx);h=max(yy)-min(yy)
  ox=(max(xx)+min(xx))*.5;oy=(max(yy)+min(yy))*.5
  r=330/max(w,h)
  pts=[(400+r*(u-ox),340+r*(v-oy)) for u,v in src]
 if q>.102:
  def chain():
   # Before the ring opens, the closing edge projects over the arc.
   # Trace the closing edge as a curve so it stays separately visible.
   width=6-3.8*move
   c.move_to(*pts[0])
   for p in pts[1:]:c.line_to(*p)
   c.set_line_width(width);c.set_line_cap(cairo.LINE_CAP_ROUND);color(gold);c.stroke()
   sx,sy=pts[0];tx,ty=pts[-1]
   bow=62*move*(1-fold)
   c.move_to(sx,sy);c.curve_to(sx-bow,sy+.24*(ty-sy),tx-bow,ty-.24*(ty-sy),tx,ty)
   c.set_line_width(1.8);color(ice,.8);c.stroke()
   if fold>.15:
    seg(pts[11],pts[17],green,3)
   radius=(1.12+1.77*fold)*ramp(.38,.46)
   if radius:
    for p in pts:dot(*p,radius,white)
    for p in [pts[0],pts[-1]]:dot(*p,5.6,gold)
  opacity(locate,chain)
 def endpoints():
  for k,label,t in [(0,'17,635',.46),(-1,'17,748',.565)]:
   u,v=pts[k]
   def callout():
    line(u+10,v,u+70,v,gold,2);text(u+85,v,label,24,white,True,-1)
   opacity(ramp(t,t+.025),callout)
 opacity(1-ramp(.68,.728),endpoints)
 def explain():
  box(688,178,498,323,panel,18)
  text(730,228,'FIRST HALF     /     BIT 68',18,green,True,-1)
  text(730,289,'The ring for y',40,white,True,-1)
  line(730,335,1142,335,faint,1.6)
  text(730,389,'17,635  –  17,748',29,gold,True,-1)
  caption(886,452,'114 consecutive positions',ice,410)
 opacity(ramp(.3,.374)*(1-enter),explain)
 c.restore()
 # End at exactly the pose used for the next cue.
 if enter:
  def local():
   box(133,133,1056,410,bg)
   ring(1,0,68,0)
  opacity(enter,local)

def ring(j,q,bit=2,leaf=1,active=False):
 _,marker,a,b=g['rings'][bit-1];n=b-a;phase=g['phases'][str(leaf)][bit-1]
 def r(i,d=165):return pt(400,340,d,-pi/2+i*2*pi/n)
 for i in range(n):
  k=(i+1)%n;yes=picked(a+i,a+k,1+leaf,N if leaf else 0)
  assert not active
  seg(r(i),r(i+1),green if yes else faint,5 if yes else 2)
 seg(r(11),r(17),gold,4);line(400,175,400,136,gold,4)
 for i in range(n):dot(*r(i),min(3,337/n),white)
 for i in [0,1,11,17]:
  p=r(i,135 if i%2 else 108);text(*p,i,16,ice,True)
 if bit==2:
  seg(r(0),r(1),green if phase=='1' else red,6,phase!='1')
  for k in [0,1]:dot(*r(k),5,white)
  box(709,450,304,53,panel)
  text(861,476,'First field   '+('11' if leaf else '00'),24,white,True)
 if bit==68:
  # The marker is external to this ring. Its link enters at local zero.
  node(400,149,'84',gold,17)
  text(400,400,'phase',18,ice)
  line(420,149,487,149,gold,2);text(500,149,'marker',17,ice,False,-1)
  if q>0:dot(400,170-2*cos(2*pi*q*4),3,white)
 else:dot(*r(q*n),6,gold)
 text(400,343,phase,58,green,True)
 token(861,214,'Ring '+str(bit)+'    •    '+str(n)+' positions',white,560)
 caption(861,278,'Marker '+str(marker)+'     /     chord 11–17',ice,530)
 token(861,355,'Edge 0–1   '+('kept' if phase=='1' else 'omitted'),green if phase=='1' else gold,540)
 caption(861,416,str((n-34)//8)+' additional reads',ice,500)
def hole(j,q):
 for i in range(120,129):
  x=150+(i-120)*123
  if i<128:
   yes=picked(i,i+1);line(x,254,x+123,254,green if yes else faint,6,not yes)
  node(x,254,i,gold if i==124 else white,31)
 line(642,286,642,403,red,3,True);text(642,340,'×',32,red,True)
 line(642,443,931,443,green,5);dot(642+289*q,443,8,white)
 node(642,443,'17934',white,42);node(931,443,'17749',green,42)
 caption(642,513,'wire vertex');caption(931,513,'hub');token(338,422,'62 × 2 = 124',gold,309)
 caption(338,481,'first half',ice)
def switch(j,q):
 for k,pairs in enumerate([[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]):
  x=243+397*k;pts=[(x-79,267),(x+79,267),(x-79,421),(x+79,421)]
  col=[green,sky,gold][k];token(x,180,['Before','After','Third'][k],col,320)
  for a,b in pairs:seg(pts[a],pts[b],col,5)
  for a,s in enumerate('Pdab'):node(*pts[a],s,white,22)
  caption(x,496,['(P,d)   (a,b)','(P,a)   (d,b)','(P,b)   (d,a)'][k],col)
def wires(j,q):
 for k in range(2):
  y=239+184*k
  text(160,y,'Signal '+str(k),26,white,True)
  if j==1:
   for i in [1,3]:line(348+131*i,y,348+131*(i+1),y,white,4)
  for m in range(6):node(348+131*m,y,m+1,[green,gold][k],19)
  for m in range(3):
   a=2*m if not k else m;b=a+(3 if k else 1)
   x=348+131*a;u=348+131*b
   c.move_to(x,y-21);c.curve_to(x,y-117,u,y-117,u,y-21);color([green,gold][k]);c.set_line_width(4);c.stroke()
 caption(640,506,'One bit    •    six contacts    •    two perfect matchings',ice,950)
def shared(j,q):
 token(640,175,'Y is first in space. X goes first in time.',ice,960)
 for x,s in [(412,'X · 2'),(868,'X · 4')]:
  line(x,234,x,481,green,4);node(x,291,8 if x==412 else 10,green)
  node(x,429,9 if x==412 else 11,green);dot(x,327+68*q,7,white);caption(x,515,s)
 caption(224,291,'Data');caption(224,429,'Program')
 token(640,363,'y ring',gold);caption(640,406,'passive',ice)
def tape(j,q):
 if j==1:
  table(124,203,1032,[['Leaf','c','Vertex field','Edge field'],['0','0','00','00'],['1','0','11','00']],89,2)
  token(640,491,'Bit 2 begins the first name field',green,980);return
 if j>=2:
  table(125,185,1030,[['Bit','65','66','67','68'],['Role','A','T','x','y'],['Leaf 0','1','0','1','0'],['Leaf 1','1','1','1','0']],78,2+(j-2))
  token(640,508,'The code 10 disappears on both tapes',red,1000);return
 for l in (0,1):
  k=g['phases'][str(l)]
  y=171+l*182
  caption(145,y+50,'Leaf '+str(l))
  for i,b in enumerate(k):
   x=221+28*(i%32);v=y+34*(i//32)
   box(x,v,23,28,green if b=='1' else faint,4);text(x+11,v+14,b,16,bg if b=='1' else ice,True)
   if k[i]!=g['phases']['0'][i]:line(x+2,v+30,x+21,v+30,gold,2)
 caption(640,527,'127 bits per tape     •     differences underlined',ice,990)
def count(j,q):
 if example:
  table(135,175,1010,[['Quantity','Formula','One edge'],['Commands','39p + 95d + 47','5,190'],['Core positions','2L + 3 + 34p + 8(M−p)','17,749'],['Wire vertices','r + 1 − 4p','17,242'],['One half','r + f + 1','34,992']],73,j+1)
  caption(640,522,'p = 127     •     d = 2     •     M = 508',ice,900)
 else:
  table(135,185,1010,[['What we count','Size'],['Root commands','L = 39p + 95d + 47'],['Free wire ends','f = r + 1 − 4p'],['Hub degree','f + 1'],['Total vertices','2(r + f + 1)']],71,j+1)
  caption(640,528,'r = 2L + 3 + 34p + 8(M − p)',green,900)
def root(j,q):
 for t in range(11):
  x=129+102*t
  if t<10:line(x,229,x+102,229,ice,4)
  dot(x,229,11,gold if t in (2,4,8) else white)
  if t in (2,4,8) and j>0:
   line(x,240,x,322,gold,4)
   p=[pt(x,388,66,-pi/2+i*pi/7) for i in range(14)]
   for i in range(14):seg(p[i-1],p[i],green,3);dot(*p[i],4,white)
   seg(p[3],p[7],gold,3)
 caption(129,172,'s');caption(1149,172,'R')
 if j<2:dot(129+1020*q,229,9,red)
 if j==0:token(640,387,'2L + 3 positions',gold,900)
 else:caption(640,515,'Each private center has a marker and a ring.',ice,1010)
def markedwire(j,q):
 a,b,p,r,h,s=(321,433),(960,433),(501,433),(780,433),(640,224),(318,224)
 for u,v in [(a,p),(p,r),(r,b),(s,h),(h,p),(h,r)]:seg(u,v,faint,4)
 path=[s,h,p,r,b] if j else [a,p,r,b]
 for u,v in zip(path,path[1:]):seg(u,v,green,6)
 for m,name in zip([s,h,p,r,a,b],['s','h','pₐ','pᵦ','a','b']):node(*m,name,gold if name in ('h','a') else white,27)
 if j:line(399,412,422,453,red,4);line(422,412,399,453,red,4)
 caption(640,524,'The marked edge and one additional hub edge are used.' if j else 'The hub meets both middle vertices of every wire.',ice,980)
def base(j,q):
 if j>=2:
  table(139,199,1002,[['Hole','a = 0','a = 1'],['Odd, except 11 and 17','2','2'],['12','3','2'],['14 or 16','2','2']],75,j-1)
  token(640,505,'Number of circuits    ≥    2',red,950);return
 def v(i):return pt(397,338,165,-pi/2+2*pi*i/34)
 for a,b in [(1,10),(3,15),(5,20),(6,31),(7,12),(9,13),(16,29),(18,25),(23,27),(24,33)]:seg(v(a),v(b),faint,3)
 for i in range(34):
  seg(v(i),v(i+1),green if not j or i%2 else faint,4)
  dot(*v(i),5,white)
 seg(v(11),v(17),gold,5);line(397,173,397,140,gold,5);dot(*v(34*q),7,red)
 token(864,223,'The base ring',green);token(864,310,'34 positions',white);caption(864,389,'Chord from 11 to 17',gold);caption(864,456,'10 internal wires',ice)
def phases(j,q):
 if j<2:return ring(j,q,2,j)
 for k in range(2):
  x=357+566*k
  def v(i):return pt(x,332,125,-pi/2+2*pi*i/34)
  for i in range(34):
   gap=[0,5,34] if k==0 else [0,11,14,17,34]
   start=max(z for z in gap if z<=i)
   seg(v(i),v(i+1),green if (i-start)%2==0 else faint,3)
   dot(*v(i),5,gold if i in gap else ice)
  seg(v(11),v(17),gold if not k else red,3,bool(k))
  caption(x,164,['Odd hole 5','Even hole 14'][k],white);caption(x,511,['Chord stays','Chord omitted'][k],gold)
def read_count(q):
 # Positions 34...113 are precisely the ten extensions in the y ring.
 _,_,a,b=g['rings'][67];n=b-a
 def p(i):return pt(368,339,168,-pi/2+i*2*pi/n)
 for i in range(n):
  k=(i+1)%n
  col=green if i<34 else gold if q>.36 and (i-34)//8<min(10,1+int((q-.36)*24)) else faint
  seg(p(i),p(k),col,4)
  dot(*p(i),3.3,white if i<=34 or (i-34)%8==0 else col)
 for i in range(34,n,8):
  c.move_to(*p(i));c.curve_to(*pt(368,339,129,-pi/2+(i+1)*2*pi/n),*pt(368,339,129,-pi/2+(i+6)*2*pi/n),*p(i+7))
  c.set_line_width(2);color(gold if q>.36 and (i-34)//8<min(10,1+int((q-.36)*24)) else faint);c.stroke()
 seg(p(11),p(17),green,3);line(*p(0),368,141,ice,3)
 text(368,325,'114',49,white,True);caption(368,376,'positions',ice)
 token(879,212,'11 reads of y',white,475)
 caption(879,277,'1 at the center  +  10 extra reads',ice,510)
 token(879,364,'34    +    10 × 8    =    114',gold,530)
 caption(879,455,'Base ring in mint, insertions in gold',ice,525)
def extra(j,q):
 for i in range(8):
  x=185+130*i
  if i<7:line(x,268,x+130,268,green if i%2==(j%2) else faint,4)
  if 0<i<7:line(x,292,x,396,ice,3);node(x,418,[0,5,6,3,4,1,2][i],green,21)
  node(x,268,str(i)+'′',gold if i in (0,7) else white)
 c.move_to(185,235);c.curve_to(188,140,1092,140,1095,235);c.set_line_width(4);color(gold);c.stroke()
 caption(640,514,'Six read contacts and two ends of the through path',white,980)
def draw(tag,j,q,i):
 if example:
  if i==1:lead(j if j<2 else 1,q)
  elif i==2:darts(j,q,True)
  elif i==3:offers(j,q) if j<3 else darts(j,q,True,True)
  elif i==4:tape(j,q)
  elif i==5:hole(j,q) if j in (0,2) else offers(j,q) if j==1 else root(2,q)
  elif i==6:count(j,q)
  elif i==7:
   if j==0:zoom_ring(q)
   elif j==2:shared(j,q)
   elif j==3:read_count(q)
   else:ring(j,q,68,0)
  elif i==8:
   if j==1:tape(1,q)
   else:ring(j,q,2,int(j==3 or (j==0 and q>.5)))
  elif i==9:
   if j==3:table(171,196,948,[['Half 1','Half 2','Decodes to'],['0','0','supplied'],['0','1','leaf 1'],['1','0','leaf 1'],['1','1','leaf 1']],73,2)
   else:graph(j,q,3 if j==2 and q>.37 else j)
  elif i==10:
   if j==0:darts(j,q,True,True)
   elif j==1:tape(0,q)
   elif j==2:graph(j,q,2)
   else:ring(j,q,2,1)
  return
 if tag in ('problem','member'):tour(j,q,tag)
 elif tag=='theorem':
  if j<2:graph(j,q)
  else:hubs(3,q)
 elif tag=='leaf':lead(j,q)
 elif tag=='overview':summary(j,q)
 elif tag in ('pairs','darts'):darts(j,q,False,tag=='pairs')
 elif tag=='block' and i>12:
  if j<2:wires(j,q)
  elif j==2:selector()
  else:calc(j,q,'block')
 elif tag in ('block','encode','tape','schedule','change'):calc(j,q,tag)
 elif tag=='commands':switch(j,q)
 elif tag=='sharing':shared(j,q) if j in (1,2) else interface()
 elif tag=='nor':
  table(148,190,984,[['Action','Weights','Net change'],['Free choice','+1   and   −1','0'],['Write','equal weights','0'],['Public deletion','one sign','nonzero']],74,min(3,j+1))
  caption(640,497,'If every private turn had just these forms, the two empty endpoints would disagree.',ice,1090)
 elif tag=='core':root(j,q) if j<2 else markedwire(0,q)
 elif tag=='hole':markedwire(1,q) if j<3 else hole(j,q)
 elif tag=='phase':phases(j,q)
 elif tag=='cuts':hole(j,q) if j==2 else pathcuts(j,q)
 elif tag=='visit':blocks(j,q) if j<2 else framed(j,q)
 elif tag=='target':root(2,q) if j==0 else wires(j,q) if j==1 else blocks(j,q) if j==3 else interface()
 elif tag=='ring':base(j,q)
 elif tag=='reads':extra(j,q)
 elif tag=='finish':ring(j,q,2,1) if j==3 else hole(j,q) if j==2 else root(2,q)
 elif tag=='double':hubs(j+1,q) if j<2 else graph(j,q,j-1)
 elif tag=='size':count(j,q)
 elif tag=='open':formal(j,q)
 else:raise ValueError(tag)
def blocks(j,q):
 for i,s in enumerate(['Y','X','L','C','V']):
  x=222+207*i;box(x-86,199,170,101,'24505B');token(x,248,s,gold if i==0 else green if i==1 else white)
  if i:line(x-122,250,x-86,250,ice,3)
 caption(642,159,'Physical order',ice)
 token(640,376,'X turns     →     X returns to idle     →     Y turns',white,1050)
 token(640,473,'pivot    ·    t    ·    x    ·    a    ·    y    ·    closing contact',green,1060)
def frame(i,j,q,progress):
 global c
 surface=cairo.ImageSurface(cairo.FORMAT_RGB24,1920,1080);c=cairo.Context(surface);c.scale(1.5,1.5);color(bg);c.paint()
 head=scenes[i-1][0];label=scenes[i-1][1+j].split('|')[0]
 text(77,47,'SMITH    /    '+('ONE EDGE' if example else 'THE PROOF')+f'      {i:02d}     ·     {j+1} / 4',17,green,True,-1)
 text(1204,47,'ODD-DEGREE SMITH IS PPA-COMPLETE',16,ice,False,1)
 text(75,100,head,36,white,True,-1,maxw=1115)
 draw(tags[i-1],j,q,i)
 box(73,566,1134,105,'1B3E4C',12);box(73,566,7,105,gold,3)
 text(640,619,label,32,white,True,maxw=1064)
 line(78,698,1203,698,faint,3);line(78,698,78+1125*progress,698,green,4)
 surface.flush()
 return surface

def pathcuts(j,q):
 if j==3:
  table(130,205,1020,[['End','Redirected wire','Result'],['s','return','initial test'],['R','return','loop at s'],['R','pivot','final test']],73,1+int(min(2,q*3)))
  token(640,509,'No endpoint succeeds',red,820);return
 pts=[(173+155*i,293) for i in range(7)]
 for k in range(6):
  col=gold if k==3 else green if k in [0,4] else faint
  seg(pts[k],pts[k+1],col,5)
 for k,s in enumerate(['−3','−2','−1','0','+1','+2','+3']):
  node(*pts[k],['','', 'd','b','a','',''][k],white if k!=3 else gold)
  caption(pts[k][0],209,'2k'+s if k!=3 else '2k',ice)
 token(640,416,'The bridge at 2k connects b to a',gold,900)
 caption(640,489,'With earlier cuts switched, the pivot is at 2k − 1.',ice,900)
def selector():
 for k,(s,v) in enumerate([('t',1),('x',7),('a',13),('y',19)]):
  x=191+k*235
  token(x+87,225,s,[green,sky,gold,red][k])
  for i in range(6):node(x+i*35,318,i+v,[green,sky,gold,red][k],16)
 node(113,318,'0',white,21);node(1150,318,'25',white,21)
 line(113,343,113,425,ice);line(113,425,1150,425,ice);line(1150,425,1150,343,ice)
 caption(640,490,'The closing pair connects 25 back to the pivot at 0.',ice,1010)
def interface():
 table(120,201,1040,[['Control','Pair 1','Pair 2','Pair 3'],['a = 0','1 — 5','2 — 6','3 — 4'],['a = 1','1 — 2','3 — 5','4 — 6']],82,2)
 token(640,460,'Terminal 7 leads to the return.',gold,830)
 caption(640,511,'When t = 1, x = 0 and the other blocks pass',ice,1030)
def framed(j,q):
 for i,t in enumerate(['(e, f)','(b, u)','local word','(e, u)','(1, f)']):
  x=218+211*i
  if i:arrow(x-128,319,x-94,319,ice)
  box(x-86,272,170,94,'27515B');token(x,319,t,gold if int(min(4,q*5))==i else white,157)
 caption(316,220,'Enter',green);caption(950,220,'Restore',green)
 token(640,460,'Local length + 4 commands',white,960)
