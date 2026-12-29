"""Write the single-file verifier to stdout. Only data files are compressed."""
from base64 import b64encode
from hashlib import sha256
from pathlib import Path
from textwrap import wrap
from zlib import compress
import sys

HERE = Path(__file__).resolve().parent
SOURCES = ("bounds.py", "finite.py", "schemes.py", "verify.py", "sample.txt", "paper.tex")
DATA = ("projections.json", "ss2-5.json", "ss3-14.json", "ss3-15.json",
        "ss5-56.json", "ss5-63.json")

HEADER = '''#!/usr/bin/env python3
"""SSn, version 1. Standalone numerical checks. Python 3.10+ and its standard library.

Run without arguments for the checks, or with --bounds followed by calculator
arguments. With --data, print the six JSON datasets. The source files are
included verbatim. Only JSON files use compression. Checks run in a private
temporary directory, removed at exit. No network access is needed.
"""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import subprocess
import sys

files = {}
'''
FOOTER = '''
def main(args):
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    for name, digest in digests.items():
        if sha256(files[name]).hexdigest() != digest:
            raise ValueError(f"Embedded file changed: {name}")
    if args == ['--data']:
        print(json.dumps({Path(k).name: json.loads(v) for k,v in files.items()
                          if k.startswith('data/')}, ensure_ascii=True, sort_keys=True))
        return 0
    if args and args[0] != '--bounds':
        sys.exit("Use no arguments, --data, or --bounds followed by calculator arguments.")
    entry = "bounds.py" if args else "verify.py"
    with TemporaryDirectory(prefix="ssn-v1-") as work:
        (Path(work) / 'data').mkdir()
        for name, data in files.items():
            (Path(work) / name).write_bytes(data)
        return subprocess.run([sys.executable, "-IB", entry, *args[1:]], cwd=work).returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
'''


def build():
    pieces = [HEADER]
    digests = {}
    for name in SOURCES:
        raw = (HERE / name).read_bytes()
        source = raw.decode("utf-8")
        if "'''" in source or not source.endswith('\n') or '\r' in source:
            raise ValueError(f"Expected plain LF-terminated text in {name}")
        digests[name] = sha256(raw).hexdigest()
        pieces.append(f"files[{name!r}] = r'''{source}'''.encode('utf-8')\n")
    for item in DATA:
        name = "data/" + item
        raw = (HERE / name).read_bytes()
        digests[name] = sha256(raw).hexdigest()
        lines = wrap(b64encode(compress(raw, 9)).decode("ascii"), width=96)
        pieces.append(f"files[{name!r}] = decompress(b64decode(\n" +
                      "".join(f"    b'{line}'\n" for line in lines) + ", validate=True))\n")
    pieces.extend(["digests = " + repr(digests) + "\n", FOOTER])
    script = "\n".join(pieces)
    compile(script, 'SSn-checks-v1.py', 'exec')
    return script.encode("utf-8")


if __name__ == "__main__":
    sys.stdout.buffer.write(build())
