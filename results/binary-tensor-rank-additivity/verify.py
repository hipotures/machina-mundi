"""Replay the numerical inputs to the paper without network access or SAT.
Usage: python3 -IB verify.py. No files in the package are changed.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import difflib

root = Path(__file__).resolve().parent
python=[sys.executable,'-IB']


def compare(actual,expected):
    data=(root/expected).read_bytes()
    if data!=actual:
        diff=difflib.unified_diff(data.decode().splitlines(),actual.decode().splitlines())
        raise RuntimeError(expected+' differs\n'+'\n'.join(list(diff)[:20]))
    print('OK',expected,flush=True)


def run(cmd,cwd=root):
    return subprocess.check_output(cmd,cwd=cwd)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for stem in ('burnside','cover','support','profiles','triangular'):
            compare(run(python+[stem+'.py']),stem+'.txt')
        for stem in ('distinct','lengths'):
            exe=tmp/stem
            run(['g++','-std=c++17','-O3','-fopenmp',stem+'.cpp','-o',exe])
            compare(run([exe]),stem+'.txt')
        print('All computations passed. See the paper for the proof.')


if __name__=='__main__':
    main()
