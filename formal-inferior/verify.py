#!/usr/bin/env python3
"""Check both sides of the interval from source, then replay each module with the kernel."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

import prepare

ROOT = Path(__file__).resolve().parent
FINAL = 'Strips.Audit'
AXIOMS = '[propext, Classical.choice, Quot.sound]'
IMPORT = re.compile(r'^(?:public )?import ((?:JSP694|Grids|Strips|Upper838)[A-Za-z0-9._]*)', re.M)


def topological_order(work):
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = work / (name.replace('.', '/') + '.lean')
        for dep in IMPORT.findall(path.read_text()):
            yield from visit(dep)
        yield name, path.relative_to(work)

    yield from visit('Grids.Check')
    yield from visit(FINAL)


def check(work, checkout):
    # Only import Mathlib packages. Do not rely on any previously built project modules.
    paths = [work]
    for p in os.getenv('LEAN_PATH', '').split(os.pathsep):
        if p and Path(p).is_dir():
            loc = Path(p).resolve()
            if 'packages' in loc.parts and str(loc).endswith('/.lake/build/lib/lean'):
                paths.append(loc)
    if not any((p / 'Mathlib').is_dir() for p in paths):
        raise SystemExit('Missing Mathlib. Run from formal/ with lake env, see README.md.')
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, paths)))
    bin_dir = Path(subprocess.check_output(['lean','--print-prefix'], text=True).strip())/'bin'

    def execute(program, *args):
        p = subprocess.run([bin_dir/program,*args], cwd=work, text=True, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout,flush=True)
            raise SystemExit(f'Failed: {program} {args} ({p.returncode})')
        return p.stdout

    print(execute('lean','--version').strip(),flush=True)
    prepare.prepare(work, checkout, False)
    order = list(topological_order(work))
    for name,path in order:
        src = (work/path).read_bytes()
        print(hashlib.sha256(src).hexdigest(), str(path), sep='  ', flush=True)
        args = ['-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dpp.unicode.fun=true']
        own = not name.startswith('JSP694.') and name not in ('Grids.Selection', 'Strips.Select')
        if own:
            args.append('-DwarningAsError=true')
        log = execute('lean',*args,str(path),'-o',str(path.with_suffix('.olean')))
        if not own and 'warning:' in log:
            print(name, log.count('warning:'), 'upstream warnings',flush=True)
        if name in ('Grids.Check', FINAL):
            print(log.rstrip(),flush=True)
            lines = log.splitlines()
            requested = re.findall(r'^#print axioms (\S+)',src.decode('utf-8'),re.M)
            if len(requested) != 12:
                raise SystemExit('Unexpected number of axiom reports.')
            for decl in requested:
                if f"'{decl}' depends on axioms: {AXIOMS}" not in lines:
                    raise SystemExit(f'Check the dependencies of {decl}.')
    # One explicit target at a time keeps replay memory bounded.
    for name,path in order:
        log = execute('leanchecker','-v',name)
        if 'replaying '+name not in log.splitlines():
            raise SystemExit(f'No replay for {name}.')
        print('replaying',name,flush=True)
    print(f'PASS {len(order)} modules, 24 axiom checks and kernel replay',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkout',type=Path,help='Optional local copy of the pinned JSP694 source.')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='mesh838-') as scratch:
        check(Path(scratch).resolve(), args.checkout)
