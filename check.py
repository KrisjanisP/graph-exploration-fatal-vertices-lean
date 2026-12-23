#!/usr/bin/env python3
"""Build the Lean proofs, check the axioms of the results and write a receipt.

  python3 check.py             build, check the sources and the axioms, write verification.json
  python3 check.py --kernels   the same, and check the results again with the programs that are
                               bundled with Lean for this purpose (needs about 1 GB of memory)
  python3 check.py --receipt   only compare the files with verification.json

With `--paper FILE` the script also checks that the theorems in statement.tex occur in the same form
in this LaTeX file of the paper.
"""
import argparse
import datetime
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MATHLIB = '4dcd48f9a8a6bc61472af7148f179a36c4b47c75'
TOOLCHAIN = 'leanprover/lean4:v4.36.0-rc2'
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
RESULTS = {
    'arrival_strategy': 'Theorem 1.2, the strategy',
    'arrival_optimal': 'Theorem 1.2, the values (a)-(e)',
    'coverage_strategy': 'Theorem 1.3, the strategy',
    'coverage_optimal': 'Theorem 1.3, the values, the bound for every n and the rate',
    'coverage_rewards': 'Section 4.2, rewards',
    'arrival_tree': 'Section 4.1, trees',
    'coverage_tree': 'Corollary 4.1',
    'arrival_convergence': 'Theorem 5.2 for c = 1, and with a weaker base for c >= 2',
    'arrival_numerical_bound': 'Theorem 5.2, the bound for maximum degree 3 and c = 1',
}


def need(condition, message):
    if not condition:
        raise SystemExit(f'FAILED: {message}')


def lean_sources():
    return [ROOT / 'FatalVertices.lean', ROOT / 'Audit.lean',
            *sorted((ROOT / 'FatalVertices').glob('*.lean'))]


def hashes():
    files = [ROOT / n for n in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                                'statement.tex', 'check.py')] + lean_sources()
    return {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
            for f in files}


def packages():
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    need(all(p['type'] == 'git' for p in manifest['packages']), 'a dependency is not pinned')
    revisions = {p['name']: p['rev'] for p in manifest['packages']}
    need(revisions['mathlib'] == MATHLIB, 'another version of Mathlib')
    need((ROOT / 'lean-toolchain').read_text().strip() == TOOLCHAIN, 'another version of Lean')
    return revisions


def check_statement(paper):
    text = paper.read_text()
    for theorem in (ROOT / 'statement.tex').read_text().strip().split('\n\n'):
        need(text.count(theorem) == 1, 'a theorem in statement.tex is not the one of the paper')
    print('The theorems in statement.tex are the ones of the paper.')


def check_sources():
    for f in lean_sources():
        code = re.sub(r'/-.*?-/|--[^\n]*', '', f.read_text(), flags=re.S)
        word = re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|debug\.\w+)\b', code)
        need(not word, f'{f.name} contains {word and word[0]}')


def run(*args, **kwargs):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, **kwargs)
    need(result.returncode == 0, f'{" ".join(args)}\n{result.stdout}')
    return result.stdout


def check_axioms():
    source = 'import FatalVertices\n' + ''.join(
        f'#print axioms FatalVertices.{name}\n' for name in RESULTS)
    report = run('lake', 'env', 'lean', '--stdin', input=source)
    found = {}
    for name in RESULTS:
        m = re.search(rf"^'FatalVertices\.{name}' depends on axioms: \[([^\]]*)\]$", report, re.M)
        need(m, f'no axioms were reported for {name}\n{report}')
        found[name] = sorted(a.strip() for a in m[1].split(','))
        need(set(found[name]) <= set(AXIOMS), f'{name} uses {found[name]}')
    return found


def check_kernels():
    """Export the results with everything that they depend on, and check this file again.

    The programs and their arguments are the ones of `lake check --paranoid`. That command runs them
    in a sandbox, but it exports the whole of Mathlib.
    """
    programs = Path(run('lake', 'env', 'lean', '--print-prefix').strip()) / 'bin'
    accepted = {}
    with tempfile.TemporaryDirectory() as folder:
        file, config = Path(folder) / 'results.ndjson', Path(folder) / 'nanoda.json'
        with file.open('w') as out:
            names = [f'FatalVertices.{name}' for name in RESULTS]
            subprocess.run(['lake', 'env', programs / 'leanexport', 'FatalVertices', '--', *names],
                           cwd=ROOT, stdout=out, check=True)
        config.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(file), permitted_axioms=AXIOMS,
            unpermitted_axiom_hard_error=True, num_threads=4, nat_extension=True,
            string_extension=True)))
        with file.open() as lines:
            theorems = sum(line.startswith('{"thm"') for line in lines)
        print(f'Exported {theorems} theorems')
        for name, *args in [
                ('leanchecker', '--silent', '--from-export', file),
                ('leanchecker-paranoid', '--silent', '--from-export', file),
                ('lean4lean', '--import', file),
                ('nanoda_bin', config),
                ('con-leche', '--jobs=2', file),
                ('con-ron', '--jobs=2', file)]:
            output = run(str(programs / name), *map(str, args),
                         env=dict(os.environ, LEAN_ABORT_ON_PANIC='1')).strip()
            accepted[name] = output.splitlines()[-1] if output else 'accepted'
            print(f'{name}: {accepted[name]}')
    return dict(theorems=theorems, accepted_by=accepted)


def compare(receipt):
    need(receipt['sources_sha256'] == hashes(), 'the files are not the ones in the receipt')
    need(receipt['packages'] == packages(), 'the dependencies are not the ones in the receipt')
    need(set(receipt['results']) == set(RESULTS), 'the list of results is not the same')


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--kernels', action='store_true')
    parser.add_argument('--receipt', action='store_true')
    parser.add_argument('--paper', type=Path)
    args = parser.parse_args()
    if args.paper:
        check_statement(args.paper)
    file = ROOT / 'verification.json'
    if args.receipt:
        compare(json.loads(file.read_text()))
        print('The files are the ones that were checked. Nothing was built.')
        return
    before = hashes()
    revisions = packages()
    check_sources()
    print(run('lake', 'build').strip().splitlines()[-1])
    axioms = check_axioms()
    print(f'{len(axioms)} results, axioms: {", ".join(AXIOMS)}')
    receipt = dict(
        status='kernel_checked',
        checked_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),
        lean=run('lake', 'env', 'lean', '--version').strip(),
        external_kernels=None,
        results={name: dict(paper=RESULTS[name], axioms=axioms[name]) for name in RESULTS},
        packages=revisions,
        sources_sha256=before,
    )
    if args.kernels:
        receipt['external_kernels'] = check_kernels()
    need(before == hashes(), 'a file was changed during the check')
    file.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n')
    print(f'Written: {file.name}')


if __name__ == '__main__':
    main()
