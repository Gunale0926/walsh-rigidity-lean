#!/usr/bin/env python3
"""Run inside the isolated directory created by reproduce.sh (Python 3.9+)."""
import os
import re
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

root = Path.cwd()
local, objects, logs = root / 'local', root / 'objects', root / 'logs'
cache = os.environ.get('CACHE_DIR')
external = {'OAI': 'upstream/lean', 'FixedPointTheorems': 'fixed', 'Lemmata': 'lemmata/lean'}
prebuilt = {'Lean', 'Std', 'Init', 'Mathlib', 'Batteries', 'Aesop', 'Qq'}
pattern = re.compile(r'^(?:(?:public|private|meta)\s+)*import[ \t]+([A-Za-z0-9._]+)', re.M)
planning = sys.argv[1:2] == ['--plan']
targets = sys.argv[2 if planning else 1:] or sorted(p.stem for p in local.glob('*.lean'))
deps, sources, cached = {}, {}, set()


def obj(name):
    return objects / (name.replace('.', '/') + '.olean')


def visit(name):
    if name in deps:
        return
    lib = name.split('.')[0]
    if lib in external and (planning or cache):
        if not planning and not obj(name).is_file():
            sys.exit(f'Missing upstream object: {obj(name)}. Retry without CACHE_DIR.')
        cached.add(name)
        return
    folder = root / external[lib] if lib in external else local
    path = folder / (name.replace('.', '/') + '.lean')
    if not path.is_file():
        sys.exit(f'Missing module: {path}')
    sources[name] = path
    deps[name] = set()
    for dep in sorted(set(pattern.findall(path.read_text()))):
        if dep.split('.')[0] not in prebuilt:
            visit(dep)
            if dep not in cached:
                deps[name].add(dep)


for target in targets:
    visit(target)
if planning:
    print('upstream' if cached else 'mathlib')
    sys.exit()

lean = Path('leanpath').read_text().strip()
paths = Path('path.tmp').read_text().strip().split(os.pathsep)
if cache:
    # Never include an old build's local .oleans in the lookup path.
    ml = Path(cache) / 'ml'
    std = Path(lean).parent.parent / 'lib' / 'lean'
    if any(ml not in Path(p).resolve().parents and Path(p).resolve() != std for p in paths):
        sys.exit('Expected only Mathlib packages and the Lean standard library in path.tmp')
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), *paths]))
modules = [name for name, path in sources.items() if path.parent == local]
print(f'Compiling {len(deps)} modules, including {len(modules)} local proofs.')
Path('closure.txt').write_text(''.join(name + '\n' for name in TopologicalSorter(deps).static_order()))


def run(name, replay=False):
    log = logs / (name + ('.replay.log' if replay else '.log'))
    if replay:
        command = [str(Path(lean).with_name('leanchecker')), '-v', name]
        cwd = root
    else:
        obj(name).parent.mkdir(parents=True, exist_ok=True)
        command = [lean, '-j2', '-DautoImplicit=false', '-o', obj(name), sources[name]]
        cwd = local if name in modules else root / external[name.split('.')[0]]
    with log.open('w') as out:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode or name in modules:
        print(log.read_text(), end='')
    if result.returncode:
        sys.exit(f'{name} failed. See {log}')
    if replay:
        if f'replaying {name}' not in log.read_text().splitlines():
            sys.exit(f'Missing replay report for {name}')
        return
    if name not in modules:
        return
    queries = len(re.findall(r'^\s*#print\s+axioms\s+', sources[name].read_text(), re.M))
    if not queries:
        sys.exit(f'Missing axiom queries for {name}')
    reports = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
    expected = {'propext', 'Classical.choice', 'Quot.sound'}
    if len(reports) != queries or any(set(map(str.strip, r.split(','))) != expected for r in reports):
        sys.exit(f'Unexpected axiom report for {name}')


with ThreadPoolExecutor(max_workers=int(os.environ['JOBS'])) as pool:
    graph = TopologicalSorter(deps)
    graph.prepare()
    running = {}
    while graph.is_active():
        for name in graph.get_ready():
            running[pool.submit(run, name)] = name
        for future in wait(running, return_when=FIRST_COMPLETED).done:
            future.result()
            name = running.pop(future)
            graph.done(name)
            print('Compiled', name)
    for future in [pool.submit(run, name, True) for name in modules]:
        future.result()
print(f'Compiled and replayed {len(modules)} local modules.')
