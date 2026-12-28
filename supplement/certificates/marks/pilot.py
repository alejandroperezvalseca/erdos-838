"""Short checks for the 95-mark calculation. Run through run.py --pilot."""
from pathlib import Path
from fractions import Fraction
import sys
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
import l59pass as main
import l61repair as repair
import l61audit as audit

def negative_checks():
    # Keep the buffers at the right size even for the invalid-dimension case.
    m,x,params=main.arguments(74,1,[50])
    lib=main.c.library(main.LIB)
    n=m['dims'][0]
    offset=2*n*(8+3*n)
    kinds=('dimension','reversed endpoints','nonfinite endpoint','reference mass',
           'tangent','zero profile','reference parameter','missing grid index')
    print('The next eight diagnostics are expected rejections.',flush=True)
    for kind in kinds:
        z=x.copy()
        p=params.copy()
        dims=m['dims'].copy()
        if kind=='dimension':dims[1]=1
        if kind=='reversed endpoints':z[4:6]=[1.,0.]
        if kind=='nonfinite endpoint':z[4]=np.nan
        if kind=='reference mass':z[offset:offset+2*n]=0.
        if kind=='tangent':z[offset+6*n:offset+6*n+2]=-1.
        if kind=='zero profile':z[offset+8*n:offset+8*n+2]=2.
        if kind=='reference parameter':p[0,0]=1.01
        if kind=='missing grid index':p[0,1]=1.
        out=np.full(m['shape'],np.nan)
        times=np.zeros(3)
        ok=lib.cert58(*dims,*[main.c.ptr(a)for a in (z,p,out,times)])
        if ok!=0:raise AssertionError('Accepted malformed case: '+kind)
    print('Rejected',len(kinds),'invalid inputs.',flush=True)

def trial(i,tt,supplement=False):
    option=None
    tag=main.key(i,1)
    if supplement:
        K,alpha,refs=main.c.plan(i,1)
        option=K,alpha,refs+repair.extra(i,1)
        tag+='-supplement'
    m,x,p=main.arguments(i,1,tt,option=option)
    y,times=main.compute(m,x,p)
    a=main.minima(i,tt,y)
    raw=y.tobytes()
    main.put(Path(tag+'.bin'),raw)
    main.put(Path(tag+'.json'),main.enc(dict(meta=m,out=main.sha(raw),min=a,seconds=times)))
    q=Fraction(*a['net'])
    print(tag,'values',y.size,'net',float(q),'fail',a['fail'],flush=True)
    return y,a

def run_pilot():
    audit.verify_grid()
    indices=[0,1,69,76,85,96,108,115,128,145]
    for i in [69,82,105,110,120]:
        y,m=trial(i,indices)
        assert not m['fail'] and Fraction(*m['net'])>0
    tt=audit.RETRY[74,1]
    old,m=trial(74,tt)
    assert m['fail']==tt
    failures={(74,1,tt[j],a,k) for a,j,k in np.ndindex(old.shape)
              if Fraction(float(old[a,j,k]))<=Fraction(audit.need(74,tt[j]),10**6)}
    assert failures=={pos for pos in audit.expected_failures() if pos[0]==74}
    y,m=trial(74,tt,True)
    assert not m['fail'] and Fraction(*m['net'])>0
    assert (y>=old).all() and (y[:,:,:4]==old[:,:,:4]).all() and (y[:,:,15:]==old[:,:,15:]).all()
    print('PILOT PASS (subset only)',flush=True)

if __name__=='__main__':
    main.tests.check(main.LIB)
    negative_checks()
    if sys.argv[1:]==[]:run_pilot()
    elif sys.argv[1:]!=['--tests-only']:raise ValueError('Unknown arguments')
