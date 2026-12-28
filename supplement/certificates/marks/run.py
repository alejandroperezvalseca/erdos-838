"""Build, run and audit the 95-mark verification in a new directory."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys

if not __debug__: raise RuntimeError("Enable assertions")
ROOT=Path(__file__).resolve().parent
SOURCES=('l59proof.cpp','l58bound.hpp','l58search.hpp','l58coef.py','l58test.py',
         'trim.py','splinecheck.py','l59pass.py','l61repair.py','l61audit.py',
         'pilot.py','run.py','requirements.txt')
PYTHON=[sys.executable,'-I','-B','-u']

def execute(log,script,*args,expected=0):
    print('Running',script,*args,flush=True)
    with Path(log).open('xb') as f:
        with subprocess.Popen([*PYTHON,script,*args],stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT) as proc:
            for line in proc.stdout:
                f.write(line)
                f.flush()
                sys.stdout.buffer.write(line)
                sys.stdout.buffer.flush()
        if proc.returncode!=expected:
            raise RuntimeError(f'{script} exited with {proc.returncode}, expected {expected}')
    print('Verified exit code',expected,flush=True)

def primary_check(audit):
    path=Path('primary')
    audit.verify_grid()
    _,key=audit.audit_files(path,audit.GROUPS)
    bad=[]
    total=0
    for group in audit.GROUPS:
        _,errors,_,_,n=audit.scan(path,key,group)
        bad.extend(errors)
        total+=n
    if total!=2621138 or sorted(bad)!=sorted(audit.expected_failures()):
        raise ArithmeticError(f'Unexpected primary coverage or exceptions: {total}, {bad}')
    print('Verified 2,621,138 primary entries and the six expected exceptions.',flush=True)

def hashes():
    return {f:hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in SOURCES}

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true',help='Only run the short tests and pilot groups')
    parser.add_argument('--output',type=Path,help='New directory for the build, arrays and logs')
    args=parser.parse_args()
    folder=args.output or Path('pilot95' if args.pilot else 'evidence95')
    folder.mkdir()
    for name in SOURCES:shutil.copyfile(ROOT/name,folder/name)
    os.chdir(folder)
    sys.path.insert(0,str(Path.cwd()))
    for var in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS']:
        os.environ[var]='1'
    import l59pass as driver
    import l61audit as audit
    sources=hashes()
    Path('source-hashes.json').write_bytes(audit.encode(sources))
    print(driver.BUILD,flush=True)
    subprocess.run(shlex.split(driver.BUILD),check=True)
    manifest=audit.encode(driver.manifest())
    Path('build.json').write_bytes(manifest)
    if args.pilot:
        execute('pilot.log','pilot.py')
    else:
        execute('tests.log','pilot.py','--tests-only')
        execute('primary.log','l59pass.py','run','primary',expected=2)
        execute('primary-check.log','l59pass.py','check','primary',expected=2)
        assert Path('primary/manifest.json').read_bytes()==manifest
        primary_check(audit)
        execute('supplement.log','l61repair.py','run','primary','supplement')
        execute('supplement-check.log','l61repair.py','check','primary','supplement')
        execute('audit.json','l61audit.py','primary','supplement')
        result=json.loads(Path('audit.json').read_bytes())
        assert result['status']=='PASS' and result['combined_worst']['net'][0]>0
    assert sources==hashes() and manifest==audit.encode(driver.manifest())
    print('Finished the pilot only.' if args.pilot else 'PASS: full 95-mark verification.',flush=True)

if __name__=='__main__':run()
