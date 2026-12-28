"""Directed proof over all pairs. Python -I -Bu l59pass.py run <new directory>.
Same command with check audits the coverage, checksums and minima.
The executable is built by the command in BUILD below, in this directory.
"""
from pathlib import Path
import os,sys,resource,time,json,hashlib,subprocess,platform,fcntl
from fractions import Fraction as Q
import numpy as np
import flint
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
import l58coef as c
import l58test as tests

BUILD='g++ -std=c++20 -march=x86-64-v3 -O3 -shared -fPIC -ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math -ftrapping-math -Wall -Wextra l59proof.cpp -o l59proof_lib.so'
LIB='l59proof_lib.so'
FILES=['l59proof.cpp','l58bound.hpp','l58search.hpp','l58coef.py','l58test.py',
    'trim.py','splinecheck.py','l59pass.py',LIB]
assert (base/FILES[5]).resolve()==Path(c.tr.__file__).resolve()
assert (base/FILES[6]).resolve()==Path(c.tr.sc.__file__).resolve()
assert sys.byteorder=='little' and c.n==95 and c.ctx.prec==182
assert np.dtype('d')==np.dtype('<f8')
TT=list(range(146))
def key(i,d):return 's%03d-g%02d'%(i,d)
def groups():
    first=[69,82,105,110,120,-124,0,1,59,68,70,72,76,77,78,79,80,81,83,84,85,86,87,88,89,90,91,92,93,94,99,100,109,119,121,125,134,-121,-122,-123]
    order=first+[i for i in range(134,-1,-1) if i not in first]
    G=[(abs(i),1 if i>=0 else 40) for i in order]
    assert len(G)==139 and set(G)=={(i,1) for i in range(135)}|{(i,40) for i in range(121,125)}
    return G
def sha(data):return hashlib.sha256(data).hexdigest()
def enc(data):return (json.dumps(data,sort_keys=True,allow_nan=False,separators=(',',':'))+'\n').encode()
def manifest():
    return dict(build=BUILD,hashes={v:sha((base/v).read_bytes())for v in FILES},
        python=sys.version,platform=platform.machine(),flint=flint.__version__,
        numpy=np.__version__,compiler=subprocess.check_output(['g++','--version']).decode().splitlines()[0],
        marks=[-42,52],bits=int(c.ctx.prec),groups=groups(),t=TT,
        required=[634,704,2500,2620],units=1000000,tiny_anchor='0x1p-1000')
def arguments(i,d,tt=TT,option=None,sr=65,it=6):
    K,a0,rows=c.plan(i,d) if option is None else option
    aa=c.controls(i,d)
    assert all(0<=l<=u<=K and int(l)==l and int(u)==u for th,l,u in rows)
    assert set().union(*(set(range(l,u+1)) for th,l,u in rows))==set(range(K+1))
    parts=[c.lattice(),c.strong(i),c.reference(i,a0),c.weak(0,1),*aa,*[c.weak(t,d)for t in tt]]
    n=c.n
    assert parts[0].size==2*n*(8+3*n)
    assert [a.size for a in parts[1:]]==[6*n,2*n,6*n]+[2*n]*len(aa)+[6*n]*len(tt)
    assert all(a.min()>=0 for a in parts[1:])
    data=np.concatenate(parts)
    par=np.array(rows,dtype='d')
    assert np.isfinite(data).all() and np.isfinite(par).all()
    dims=[n,K,len(aa),len(tt),len(rows),sr,it]
    meta=dict(s=i,den=d,dims=dims,t=tt,alpha_ref=a0,refs=par.tolist(),
              input=sha(data.tobytes()),params=sha(par.tobytes()),
              shape=[len(aa),len(tt),K+1])
    meta['arguments']=sha(enc(meta))
    return meta,data,par
def compute(meta,data,par):
    out=np.full(meta['shape'],np.nan)
    tm=np.zeros(3)
    ok=c.library(LIB).cert58(*meta['dims'],*[c.ptr(v)for v in (data,par,out,tm)])
    if ok!=1 or not np.isfinite(out).all():raise ArithmeticError('failed proof calculation')
    assert sha(data.tobytes())==meta['input'] and sha(par.tobytes())==meta['params']
    return out,tm.tolist()
def minima(i,tt,y):
    # For each t an exact rational comparison is needed only for its smallest value.
    assert y.shape[1]==len(tt) and np.isfinite(y).all()
    best=None
    bad=[]
    v=[]
    for j,t in enumerate(tt):
        index=int(y[:,j,:].argmin())
        a,k=divmod(index,y.shape[-1])
        q=float(y[a,j,k])
        debit=c.debit(i,t)
        assert debit==[634,704,2500,2620][2*int(i<=1)+int(t==0)]
        gap=Q(q)-Q(debit,10**6)
        if gap<=0:bad.append(t)
        if best is None or gap<best[0]:best=gap,[a,t,k],debit,q.hex()
        v.append([a,k,q.hex()])
    b,pos,debit,m=best
    return dict(net=[b.numerator,b.denominator],where=pos,debit=debit,lower=m,
                raw=float(y.min()).hex(),fail=bad,minima=v)
def put(path,data):
    if path.exists():raise FileExistsError(path)
    tmp=path.with_suffix(path.suffix+'.tmp')
    with tmp.open('xb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.rename(tmp,path)
def run(mode,folder):
    start=time.monotonic()
    if mode=='run':folder.mkdir()
    with open(__file__,'rb') as guard:
        fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
        manifest_data=enc(manifest())
        target=folder/'manifest.json'
        if mode=='run':put(target,manifest_data)
        assert target.read_bytes()==manifest_data
        mark=sha(manifest_data)
        print('manifest',mark,flush=True)
        if mode!='check':tests.check(LIB)
        count=total=number=0
        low=None
        failures=[]
        errors=[]
        for i,d in groups():
            tag=key(i,d)
            jp=folder/(tag+'.json')
            bp=folder/(tag+'.bin')
            try:
                meta,data,par=arguments(i,d)
                if mode=='check' or jp.exists():
                    row=json.loads(jp.read_bytes())
                    assert row['manifest']==mark and row['meta']==meta
                    raw=bp.read_bytes()
                    assert row['out']==sha(raw)
                    y=np.frombuffer(raw,dtype='<f8').reshape(meta['shape'])
                    m=minima(i,TT,y)
                    assert m==row['min']
                else:
                    if bp.exists() or jp.with_suffix('.json.tmp').exists() or bp.with_suffix('.bin.tmp').exists():
                        raise RuntimeError('unpaired result, inspect first')
                    y,times=compute(meta,data,par)
                    m=minima(i,TT,y)
                    raw=y.tobytes()
                    row=dict(manifest=mark,meta=meta,out=sha(raw),min=m,seconds=times)
                    put(bp,raw)
                    put(jp,enc(row))
                count+=1
                total+=int(y.size)
                number+=int(y.shape[0])
                gap=Q(*m['net'])
                if low is None or gap<low[0]:low=gap,tag,m['where']
                if m['fail']:failures.append((tag,len(m['fail'])))
                print('%3d'%count,tag,'net %.9f'%float(gap),m['where'],'fail',len(m['fail']),
                      'sec %.2f'%sum(row['seconds']),'elapsed %.1f'%(time.monotonic()-start),
                      'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
            except Exception as e:
                errors.append(tag)
                print('ERROR',tag,repr(e),flush=True)
        print('groups',count,'tangents',number,'values',total,'worst',low,'errors',errors,'failed',failures,flush=True)
        assert enc(manifest())==manifest_data
        if errors or (count,number,total)!=(139,493,2621138):raise RuntimeError('incomplete')
        if failures:raise SystemExit(2)
        assert low[0]>0
        print('PASS',mark,flush=True)
if __name__=='__main__':
    mode,path=sys.argv[1:]
    if mode not in ('run','continue','check'):raise ValueError('run, continue, check')
    run(mode,Path(path))
