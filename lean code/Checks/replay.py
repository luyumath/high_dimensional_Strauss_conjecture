"""Run the pinned kernel on each module, after lake build."""
import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, default=Path('.lake/joint/replay'))
parser.add_argument('--isolated-all', action='store_true',
                    help='also replay every module in a separate process against just its imports')
args = parser.parse_args()
out = args.output
out.mkdir(parents=True, exist_ok=True)
probe = ("import json, os, shutil; "
         "print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))")
lean, search = json.loads(subprocess.check_output(
    ['lake', 'env', sys.executable, '-c', probe], encoding='utf-8'))
if not lean:
    raise RuntimeError("Lean was not found in the Lake environment")
env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS='1',
           PATH=str(Path(lean).parent) + os.pathsep + os.environ['PATH'])
files = [Path('Strauss.lean'), *Path('Strauss').rglob('*.lean'), *Path('vendor').rglob('*.lean')]
mods = {f.with_suffix('').as_posix().removeprefix('vendor/').replace('/', '.'): f for f in files}
if len(mods) != len(files):
    raise RuntimeError("duplicate module names")


def plan():
    pattern = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
    internal = {}
    external = {"Init"}
    for m in sorted(mods):
        deps = pattern.findall(mods[m].read_text(encoding='utf-8'))
        internal[m] = [n for n in deps if n in mods]
        external.update(n for n in deps if n not in mods)
    unknown = [n for n in external if n.split('.')[0] not in {'Mathlib', 'Lean', 'Init'}]
    if unknown:
        raise ValueError(unknown)
    reachable = set()
    todo = ["Strauss"]
    while todo:
        name = todo.pop()
        if name not in reachable:
            reachable.add(name)
            todo.extend(internal[name])
    if reachable != mods.keys():
        raise ValueError(("outside the joint import graph", mods.keys() - reachable))
    return sorted(external), list(graphlib.TopologicalSorter(internal).static_order())


def snapshot(name):
    b = Path('.lake/build/lib/lean').joinpath(*name.split('.'))
    parts = [b.with_suffix(s) for s in ('.olean', '.olean.server', '.olean.private')]
    if not parts[0].is_file() or not b.with_suffix('.trace').is_file():
        raise FileNotFoundError(f'Build first: {name}')
    return '\t'.join([name, sha(mods[name]), *[sha(o) if o.is_file() else '-' for o in parts]])


def run():
    roots, order = plan()
    roots_file = out / 'base.txt'
    plan_file = out / 'modules.txt'
    for file, rows in [(roots_file, roots), (plan_file, order)]:
        file.write_text(''.join(m + '\n' for m in rows))
    sources = [snapshot(name) for name in order]
    (out / 'records.tsv').unlink(missing_ok=True)
    log = out / 'kernel.log'
    with log.open('w') as stream:
        subprocess.run([lean, '--run', 'Checks/Kernel.lean', roots_file, plan_file],
                       stdout=stream, stderr=subprocess.STDOUT, env=env, check=True)
    records, extra = {}, set()
    rows = log.read_text(encoding='utf-8').splitlines()
    for line in rows:
        if line.startswith('module\t'):
            _, name, added, shared, runtime = line.split('\t')
            if name in records:
                raise RuntimeError(('duplicate module', name))
            records[name] = (added, shared, runtime)
            if int(shared) or int(runtime):
                extra.add(name)
    if list(records) != order or rows[-1] != f'verified\t{len(order)}':
        raise RuntimeError('incomplete kernel replay')
    print('replayed', len(records), 'modules,', len(extra), 'require separate checks', flush=True)
    extra.update({'Strauss', 'Strauss.High.WeakMany', 'Strauss.High.WeightedTheorem',
                  'Strauss.Ten.TenGlobal'})
    extra.update(m for m in order if m.startswith('Strauss.Joint.'))
    if args.isolated_all:
        extra.update(order)
    for name in sorted(extra):
        r = subprocess.run([lean, 'Checks/ReplayOne.lean'],
                           env=dict(env, STRAUSS_REPLAY_CHILD=name),
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
        (out / (name + '.log')).write_text(r.stdout, encoding='utf-8')
        if r.returncode or r.stdout.strip() != 'replaying ' + name:
            raise RuntimeError((name, r.returncode, r.stdout[:1000]))
        print('isolated', name, flush=True)
    if sources != [snapshot(name) for name in order]:
        raise RuntimeError('inputs changed during replay')
    with (out / 'records.tsv').open('w') as stream:
        print('module', 'source', 'olean', 'server', 'private', 'checked', 'shared',
              'runtime', 'isolated', sep='\t', file=stream)
        for name, hashes in zip(order, sources):
            print(hashes, *records[name], int(name in extra), sep='\t', file=stream)
    print('verified', len(records), 'isolated', len(extra), 'records', out / 'records.tsv')


if __name__ == '__main__':
    run()
