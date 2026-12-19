"""Rebuild the entire proof with Lean core in an empty temporary directory."""
import argparse
import concurrent.futures as pool
import graphlib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'proof'
LEAN_COMMIT = '8c9756b28d64dab099da31a4c09229a9e6a2ef35'
CHECKS = ['Independent.all_large', 'Proof1760.uniform', 'Check101a.cutoff',
          'Balanced.cutoff1760', 'Balanced.threeRow1750', 'Private617.Rank.HighDeck.three',
          'Proof1760.rankApplies', 'Private617.Rank.Regions.direct',
          'FixGraph.Front.Inversion.affEnds', 'FixGraph.Front.Replacement.refinedBudget']


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    files = sorted(SRC.iterdir())
    require(len(files) == 513, 'Expected 512 proof modules and Statement.lean')
    require(all(p.suffix == '.lean' and not p.is_symlink() and p.stem.isidentifier()
                for p in files), 'Unexpected input')
    inv = ''.join(f'{digest(p)}  proof/{p.name}\n' for p in files)
    require((ROOT / 'sources.sha256').read_text() == inv, 'Source digest mismatch')
    imports = {}
    for p in files:
        text = p.read_text()
        require(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|run_cmd)\b', text), p)
        imports[p.stem] = set(re.findall(r'^import (\w+)\s*$', text, re.M)) - {'Init'}
    seen = set()

    def visit(name):
        if name not in seen:
            seen.add(name)
            for parent in imports[name]:
                visit(parent)

    visit('LowTry1760Match')
    require(seen == set(imports) - {'Statement'}, 'Unexpected proof closure')
    require(imports['Statement'] == {'LowTry1760Match'}, 'Unexpected statement imports')
    return imports


def run(out, jobs, directory):
    begin = time.monotonic()
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
    env.update(LEAN_PATH=str(directory), LEAN_NUM_THREADS='1')

    def command(*args):
        result = subprocess.run(args, cwd=SRC, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        require(result.returncode == 0 and 'sorryAx' not in result.stdout,
                f'{args[0]} {args[-1]} failed ({result.returncode})\n{result.stdout}')
        return result.stdout

    require(not any(directory.iterdir()), 'Build directory is not empty')
    require(command('lean', '--githash').strip() == LEAN_COMMIT, 'Wrong Lean compiler')
    version = command('lean', '--version').strip()
    imports = sources()
    print(platform.system(), platform.machine(), version, flush=True)
    print('Empty build directory. Checked source manifest', digest(ROOT / 'sources.sha256'), flush=True)
    print('lean -j1 -s65536 -DwarningAsError=true -o <output> <source>', flush=True)
    queue = graphlib.TopologicalSorter(imports)
    queue.prepare()
    objects = {}
    busy = {}
    ready = []

    def build(k):
        obj = directory / (k + '.olean')
        result = command('lean', '-j1', '-s65536', '-DwarningAsError=true',
                         '-o', str(obj), k + '.lean')
        if k == 'Statement':
            for theorem in CHECKS:
                require(f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in result, result)
        return digest(obj), result

    # Avoid simultaneous reductions of the largest rational certificates.
    rows = {}
    plan = (SRC / 'LowTry1760Plan.lean').read_text()
    for idx, group in re.findall(r'^def g(\d+) : List Row := \[(.*?)\]$', plan, re.M):
        rows['LowTry1760Block' + idx] = group.count(',') + 1
    require(len(rows) == 40 and sum(rows.values()) == 279, 'Unexpected schedule')
    with pool.ThreadPoolExecutor(max_workers=jobs) as workers:
        while queue.is_active():
            ready.extend(queue.get_ready())
            ready.sort(key=lambda k: (-rows.get(k, 0), k))
            for k in ready.copy():
                if len(busy) >= jobs:
                    break
                if rows.get(k, 0) + sum(rows.get(v, 0) for v in busy.values()) > 12:
                    continue
                ready.remove(k)
                busy[workers.submit(build, k)] = k
            require(busy, 'No ready module')
            for task in pool.wait(busy, return_when=pool.FIRST_COMPLETED).done:
                name = busy.pop(task)
                objects[name], result = task.result()
                queue.done(name)
                print(f'BUILD {len(objects)}/{len(imports)} {name} {time.monotonic()-begin:.2f}s', flush=True)
                if result:
                    print(result, end='', flush=True)
    require(len(objects) == 513, 'Build incomplete')
    manifest = ''.join(f'{objects[k]}  {k}.olean\n' for k in sorted(objects))
    (out / 'objects.sha256').write_text(manifest)
    print('leanchecker --verbose --fresh Statement', flush=True)
    result = command('leanchecker', '--verbose', '--fresh', 'Statement')
    require('replaying Statement with --fresh' in result, result)
    print(result, end='', flush=True)
    require(sources() == imports, 'Inputs changed')
    receipt = dict(system=platform.system(), arch=platform.machine(), lean=version,
                   compiler=LEAN_COMMIT, root='Statement', proof_modules=512, statement_modules=1,
                   prebuilt_project_modules=0, checked=CHECKS,
                   axioms=['propext', 'Classical.choice', 'Quot.sound'],
                   fresh='leanchecker --verbose --fresh Statement', result='PASS',
                   source_manifest=digest(ROOT / 'sources.sha256'), objects=digest(out / 'objects.sha256'),
                   runner=digest(Path(__file__)), seconds=round(time.monotonic()-begin, 1))
    (out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print('PASS 512 proof modules, statement, 10 axiom reports, fresh replay', flush=True)


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('output', type=Path)
    args.add_argument('--jobs', type=int, choices=(1, 2), default=2)
    cfg = args.parse_args()
    cfg.output.mkdir(parents=True, exist_ok=True)
    require(not (cfg.output / 'receipt.json').exists(), 'Choose a new output directory')
    with tempfile.TemporaryDirectory(prefix='lean1760-') as temp:
        run(cfg.output.resolve(), cfg.jobs, Path(temp))

