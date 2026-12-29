"""Small adversarial tests. Read only data files and check.py in this directory."""
from pathlib import Path
from unittest.mock import patch
import json
import runpy
import sys

source = Path(__file__).with_name('check.py')
ns = runpy.run_path(str(source))

def rejects(label,fn):
    try:
        fn()
    except AssertionError:
        print("Rejected",label)
    else:
        raise RuntimeError(label)

def changed(old,new,fn):
    text = source.read_text()
    assert text.count(old)==1
    module = {'__name__':'changed'}
    exec(compile(text.replace(old,new),str(source),'exec'),module)
    rejects(new,module[fn])

changed('384851315781','384851315782','bridge')
changed('134893226985284649639097','134893226985284649639098','bridge')
changed('39504034506101266040','39504034506101266041','bridge')
changed("x>Q('11e-6')","x>Q('12e-6')",'join')
changed('4100*((1+','4200*((1+','quadrature')
changed("u = Q('.000124')","u = Q('.000135')",'transfer')
changed('1148773682907206602322439015979','1148773682907206602322439015980','upper')
if len(sys.argv)>1:
    path = Path(sys.argv[1])
    record = path/'primary'/'s000-g01.json'
    read = Path.read_bytes
    for case in ('digest','wrong minimum','index','rehashed matrix'):
        obj = json.loads(read(record))
        raw = read(record.with_suffix('.bin'))
        if case=='digest':
            obj['out']='0'*64
        if case=='wrong minimum':
            obj['min']['minima'][0][-1]='0x1p-10'
        if case=='index':
            obj['meta']['t'][0]=1
        if case=='rehashed matrix':
            raw=bytes(8)+raw[8:]
            obj['out']=ns['sha256'](raw).hexdigest()
        def fake(p):
            if p==record:
                return json.dumps(obj).encode()
            if p==record.with_suffix('.bin'):
                return raw
            return read(p)
        with patch.object(Path,'read_bytes',fake):
            rejects(case,lambda:ns['tables'](path))
