"""Run all supplementary checks, failing on the first error."""

import subprocess
import sys
from pathlib import Path

CHECKS = ("incidence.py", "circuit.py", "fano.py", "check_global.py", "check_dual.py")


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    folder = Path(__file__).resolve().parent / "checks"
    for name in CHECKS:
        print("\n##", name, flush=True)
        subprocess.run([sys.executable, "-IB", name], cwd=folder, check=True)
    print("\nPASS", len(CHECKS), "scripts")


if __name__ == "__main__":
    main()
