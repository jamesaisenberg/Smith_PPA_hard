from pathlib import Path
import re,json,collections
from load import *
assert all(r['src'] and 'sorry' not in r['src'] and 'admit' not in r['src'] for r in rows)
assert all(any(r['name'].startswith(n+'.') for n in byname) for r in raw if grouped(r))
roots=[r['name'] for r in rows if r['depth']==0 and r['pass']=='project']
queue=collections.deque((x,0) for x in roots)
seen=set()
while queue:
 x,d=queue.popleft()
 if x in seen:continue
 seen.add(x)
 assert rn[x]['depth']==d
 queue.extend((other,d+1)for other in rn[x]['project'])
assert seen=={r['name'] for r in raw if r['pass']=='project'}
logged=re.findall('^(\\S+) depends on (.*)$',Path('inventory.log').read_text(),re.M)
assert len(logged)==33 and {n for n,a in logged}==set(roots)
assert all(a=='[propext, Classical.choice, Quot.sound]' for n,a in logged)
t=Path('Guide.md').read_text()
assert set(re.findall(r'\]\(#([^)]+)\)',t)) <= set(re.findall(r'<a id="([^"]+)">',t))
assert all('\n'+r['src']+'\n' in t for r in rows)
print('Checked all 33 axiom reports, 874 project records at shortest dependency distances, 781 source excerpts and Markdown links.')
