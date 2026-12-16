#!/usr/bin/env python3
"""Reproduce the finite checks in a clean checkout, sequentially and offline."""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from difflib import unified_diff
from hashlib import sha256
from io import StringIO
from pathlib import Path
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT/'code'
CHAPTERS = ('lean', 'switches', 'inverse', 'program', 'solver', 'records', 'peaks', 'oscillations')
sys.dont_write_bytecode = True


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inventory():
    paths = set()
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT/name
        check(path.resolve().is_relative_to(ROOT) and name not in paths, name)
        check(path.is_file() and sha256(path.read_bytes()).hexdigest() == digest,
              f'SHA-256 mismatch for {name}')
        paths.add(name)
    files = {str(p.relative_to(ROOT)) for d in (ROOT/'lean', CODE) for p in d.rglob('*')
             if p.is_file() and '__pycache__' not in p.parts}
    files.update(str(p.relative_to(ROOT)) for p in (ROOT/'paper').rglob('*')
                 if p.suffix in ('.tex', '.bib', '.sh', '.pdf'))
    files.update({'README.md', 'lean-toolchain', '.gitignore'})
    check(paths == files, f'Unlisted or missing files {sorted(files ^ paths)}')
    print(f'[OK] SHA-256 of {len(paths)} files', flush=True)


def compare(text, path):
    expected = path.read_text(encoding='utf-8')
    if text != expected:
        diff = unified_diff(expected.splitlines(), text.splitlines(),
                            fromfile=str(path), tofile='replay', lineterm='')
        raise ValueError('\n'.join(list(diff)[:40]) or f'byte mismatch {path}')


def answers():
    from solve import show
    stream = StringIO()
    with redirect_stdout(stream):
        for e in (30, 210):
            show(10**e+1)
    return stream.getvalue()


def run(chapter, full):
    if chapter == 'lean':
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        subprocess.run([sys.executable, '-B', ROOT/'lean'/'proof_audit.py'], check=True, env=env)
    elif chapter == 'switches':
        from checks import margins, integral
        margins.margins()
        margins.shifts()
        margins.algebra()
        integral.constants()
        integral.run(1)
        integral.run(-1)
        if full:
            from checks import words, central, sections
            words.main()
            central.main()
            sections.sections()
            sections.crossings()
            sections.shifts()
    elif chapter == 'inverse':
        from checks import ray, projection, rigidity, ranges
        ray.localization()
        ray.check()
        projection.main()
        rigidity.main()
        ranges.entry()
        ranges.threshold()
    elif chapter == 'program':
        from checks import ranges, identities, direct
        ranges.parity()
        ranges.balance()
        identities.first()
        identities.second()
        identities.bounds()
        direct.main(full)
        if full:
            from checks import compare as lifts
            lifts.check()
    elif chapter == 'solver':
        from checks import search, tests
        search.isolation()
        search.main_frame()
        search.parity_frame()
        compare(answers(), CODE/'answers.txt')
        print('[OK] exact searches and quadrant counts at 10^30+1 and 10^210+1')
        tests.tiny_lattices(full)
        tests.parity_checks(full)
        tests.literal_checks()
        if full:
            tests.centre_check(10**35+1, 4000)
            tests.centre_check(10**170+3, tests.seventh(10**170)//25)
            tests.progression_checks()
            tests.samples(True)
    elif chapter == 'records':
        from checks import records
        records.test(full)
    elif chapter == 'peaks':
        from checks import transverse, labels, witness
        transverse.verify()
        labels.tests(full)
        labels.enumerate_costs()
        witness.shifts()
        witness.examples(False)
        if full:
            from checks import figures
            witness.examples(True)
            witness.backward()
            compare(figures.source(), ROOT/'paper'/'figures'/'samples.tex')
            print('[OK] exact plotted data for Figures 1 and 2')
    elif chapter == 'oscillations':
        from checks import geometry, caps
        geometry.test()
        caps.test()
    else:
        raise ValueError(chapter)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('fast', 'verify'))
    parser.add_argument('chapters', nargs='*', metavar='chapter',
                        help='any of ' + ', '.join(CHAPTERS) + ' (default all)')
    args = parser.parse_args()
    if set(args.chapters) - set(CHAPTERS):
        parser.error('unknown chapter')
    inventory()
    for name in args.chapters or CHAPTERS:
        start = time.monotonic()
        print(f'[{name}] {args.mode}', flush=True)
        run(name, args.mode == 'verify')
        print(f'[OK] {name} in {time.monotonic()-start:.1f} s', flush=True)
    print('Requested chapters passed.' if args.chapters else 'All chapters passed.')


if __name__ == '__main__':
    main()
