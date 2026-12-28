#!/usr/bin/env python3
"""Check the two equivalent formulas independently of the convergence theorem."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = 'Shear Barrier Vertical Projection Encoding Counting Sampling Extension Peak Minimum Cutoff Equivalent Polynomial Envelope Audit'.split()
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def verify(work):
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    lib = [str(work)]
    for p in os.getenv('LEAN_PATH', '').split(os.pathsep):
        path = Path(p).resolve()
        if 'packages' in path.parts and str(path).endswith('/.lake/build/lib/lean') and path.is_dir():
            lib.append(str(path))
    if not any((Path(p)/'Mathlib').is_dir() for p in lib):
        raise SystemExit('Missing Mathlib. Run from formal/ with lake env, see README.md.')
    env['LEAN_PATH'] = os.pathsep.join(lib)
    bin_dir = Path(subprocess.check_output(['lean','--print-prefix'], text=True).strip())/'bin'

    def execute(program, *args):
        p = subprocess.run([bin_dir/program,*args], cwd=work, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout,flush=True)
            raise SystemExit(f'Failed: {program} {args} ({p.returncode})')
        return p.stdout

    print(execute('lean','--version').strip(),flush=True)
    (work/'Scale').mkdir()
    names=['Upper838'] + ['Scale.'+m for m in MODULES]
    assert set(MODULES) == {s.stem for s in (ROOT/'Scale').glob('*.lean')}
    for name in names:
        path=Path(name.replace('.','/')+'.lean')
        src=(ROOT.parent/'formal/Erdos838.lean' if name=='Upper838' else ROOT/path).read_bytes()
        (work/path).write_bytes(src)
        print(sha256(src).hexdigest(),str(path),sep='  ',flush=True)
        log=execute('lean','-j1','-DwarningAsError=true',str(path),'-o',str(path.with_suffix('.olean')))
        if name=='Scale.Audit':
            print(log.rstrip(),flush=True)
            declarations=re.findall(r'^#print axioms (\S+)',src.decode('utf-8'),re.M)
            assert len(declarations)==21
            for decl in declarations:
                assert f"'{decl}' depends on axioms: {AXIOMS}" in log.splitlines(),decl
    for name in names:
        log=execute('leanchecker','-v',name)
        assert 'replaying '+name in log.splitlines(),name
        print('replaying',name,flush=True)
    print('PASS 16 modules, 21 axiom checks and kernel replay',flush=True)


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='scale838-') as scratch:
        verify(Path(scratch).resolve())
