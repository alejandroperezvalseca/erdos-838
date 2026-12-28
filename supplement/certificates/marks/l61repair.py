"""Supplementary directed verification for the weak indices that need a further reference.
Use after l59pass.py check PRIMARY has verified every primary group and identified the unresolved ones.
python -I -Bu l61repair.py run PRIMARY NEW
python -I -Bu l61repair.py check PRIMARY NEW
"""
from pathlib import Path
import sys, fcntl, json
from fractions import Fraction
if not __debug__: raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import l59pass as main
from l59pass import sha, enc, put
import numpy as np

def extra(s,den):
    assert (s,den) in [(73,1),(74,1),(75,1)]
    return [(.28,4,14)]

def originals(path,base_hash):
    rows = {}
    for i,d in main.groups():
        tag = main.key(i,d)
        raw = (path/(tag+'.bin')).read_bytes()
        row = json.loads((path/(tag+'.json')).read_bytes())
        m = row['meta']
        assert m['s']==i and m['den']==d and m['t']==main.TT
        assert row['manifest']==base_hash and sha(raw)==row['out']
        y = np.frombuffer(raw,dtype='<f8').reshape(m['shape'])
        assert main.minima(i,main.TT,y)==row['min']
        if row['min']['fail']:
            assert m == main.arguments(i,d)[0]
            rows[tag]=(row,y)
    assert rows
    return rows

def supplement(mode,path,where):
    real = mode=='run'
    assert mode in ('run','continue','check') and where.resolve()!=path.resolve()
    data = enc(main.manifest())
    assert data == (path/'manifest.json').read_bytes()
    base_hash = sha(data)
    original = originals(path,base_hash)
    header = dict(primary=base_hash,driver=sha(Path(__file__).read_bytes()),groups={
        k:dict(arguments=row['meta']['arguments'],out=row['out'],t=row['min']['fail'],
               extra=extra(row['meta']['s'],row['meta']['den']))
        for k,(row,y) in original.items()})
    payload = enc(header)
    mark = sha(payload)
    if real:
        where.mkdir()
        put(where/'manifest.json',payload)
    assert (where/'manifest.json').read_bytes()==payload
    print('primary',base_hash,'supplement',mark,flush=True)
    if mode!='check':
        main.tests.check(main.LIB)
    failures=[]
    low=None
    count=0
    size=0
    for tag,(o,y) in original.items():
        m = o['meta']
        i,d = m['s'],m['den']
        tt = o['min']['fail']
        K,a0,par = main.c.plan(i,d)
        params = K,a0,par+extra(i,d)
        meta,x,w = main.arguments(i,d,tt,option=params)
        bp,jp = (where/(tag+e) for e in ('.bin','.json'))
        if mode=='check' or jp.exists():
            row = json.loads(jp.read_bytes())
            assert row['manifest']==mark and meta==row['meta']
            raw = bp.read_bytes()
            assert sha(raw)==row['out']
            z = np.frombuffer(raw,dtype='<f8').reshape(meta['shape'])
            assert main.minima(i,tt,z)==row['min']
        else:
            assert not bp.exists() and not bp.with_suffix('.bin.tmp').exists()
            assert not jp.with_suffix('.json.tmp').exists()
            z,times = main.compute(meta,x,w)
            raw = z.tobytes()
            row = dict(manifest=mark,meta=meta,out=sha(raw),min=main.minima(i,tt,z),seconds=times)
            put(bp,raw)
            put(jp,enc(row))
        # Old references are retained with the same grid, inputs and clipping.
        prev = y[:,tt,:]
        assert prev.shape == z.shape and (z>=prev).all()
        changed = np.zeros(K+1,dtype=bool)
        for _,l,u in extra(i,d):changed[l:u+1]=True
        assert np.array_equal(prev[:,:,~changed],z[:,:,~changed])
        r = row['min']
        q = Fraction(*r['net'])
        if r['fail']:failures.append((tag,r['fail']))
        if low is None or q<low[0]:low=q,tag,r['where']
        count+=len(tt)
        size+=int(z.size)
        print(tag,tt,'net',q,'%.12g'%float(q),r['where'],'fail',r['fail'],flush=True)
    print('groups',len(original),'profiles',count,'values',size,'worst',low,'failed',failures,flush=True)
    assert data==enc(main.manifest()) and sha(Path(__file__).read_bytes())==header['driver']
    if failures:raise SystemExit(2)
    assert low[0]>0
    print('PASS',mark,flush=True)

if __name__=='__main__':
    mode,src,dst=sys.argv[1:]
    with open(main.__file__,'rb') as guard:
        fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
        supplement(mode,Path(src),Path(dst))
