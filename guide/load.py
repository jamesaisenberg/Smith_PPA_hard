"""Read the exact source ranges produced by Dependencies.lean."""
from pathlib import Path
from functools import lru_cache
import os,json,re
here=Path(__file__).resolve().parent
project=Path(os.getenv('SMITH_PROJECT',here.parent/'lean')).resolve()
def source(mod):
    p=Path(mod.replace('.','/')+'.lean')
    return (project/'.lake/packages/cslib-frontier' if mod.startswith('CslibFrontier.') else project)/p
@lru_cache(None)
def contents(mod):
    return source(mod).read_text().splitlines()
def read(r):
    i,j=r['lines']
    s='\n'.join(contents(r['module'])[i-1:j]).strip()
    s=re.sub(r'^/[-][\s\S]*?-/\s*','',s).strip()
    if r['kind']=='statement':
        s=re.split(r' := by\b| :=\n| := [^\n]*$',s)[0]
    return s
def grouped(r):
    return not r['lines'] or r['name'].endswith(('.mk','.casesOn','.rec')) or r['name'] in ('SmithOdd.Short.Visits.Action.route','SmithOdd.Short.Visits.Action.center')
def short(n):
    return n.removeprefix('SmithOdd.').removeprefix('Short.')
raw=list(map(json.loads,(here/'dependencies.jsonl').read_text().splitlines()))
rows=[]
for r in raw:
    if not grouped(r):
        r.update(id=len(rows)+1,src=read(r))
        rows.append(r)
byname={r['name']:r for r in rows}
rn={r['name']:r for r in raw}
nproject=sum(r['pass']=='project' for r in rows)
def tag(i):return 'D%03d'%i if i<=nproject else 'F%02d'%(i-nproject)
def refs(r):
    result=set()
    seen={r['name']}
    def add(n):
        if n in seen or n not in rn:return
        seen.add(n)
        if n in byname:result.add(byname[n]['id']);return
        parent=n.rsplit('.',1)[0]
        if parent in byname:result.add(byname[parent]['id'])
        for k in rn[n]['project']+[x.split('@')[0] for x in rn[n]['external']]:add(k)
    for n in r['project']+[x.split('@')[0] for x in r['external']]:add(n)
    if r['name'].rsplit('.',1)[0] in byname:add(r['name'].rsplit('.',1)[0])
    return sorted(result-{r['id']})
if __name__=='__main__':
    for r in rows:print(r['id'],short(r['name']),re.sub(r'\s+',' ',r['src'])[:110])
