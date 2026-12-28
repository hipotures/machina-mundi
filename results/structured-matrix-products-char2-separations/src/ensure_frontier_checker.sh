#!/usr/bin/env bash
# Build or verify the strict LRAT checker (`lrat-check-frontier`) with
# mandatory empty-clause conflict detection.
#
# Usage:
#   ensure_frontier_checker.sh [OUT_BIN]
#
# Default output path:
#   <repo-root>/work/bin/lrat-check-frontier
# where <repo-root> is resolved from this script's location
# (`results/structured-matrix-products-char2-separations/src/` -> `../../..`),
# independent of the caller's working directory.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"

if [[ $# -gt 1 ]]; then
  echo "Usage: $0 [OUT_BIN]" >&2
  exit 2
fi

if [[ $# -eq 1 ]]; then
  raw_out="$1"
  if [[ "$raw_out" != /* ]]; then
    raw_out="$(pwd)/$raw_out"
  fi
  out_dir="$(dirname "$raw_out")"
  mkdir -p "$out_dir"
  OUT_BIN="$(cd "$out_dir" && pwd)/$(basename "$raw_out")"
else
  OUT_BIN="$REPO_ROOT/work/bin/lrat-check-frontier"
  mkdir -p "$(dirname "$OUT_BIN")"
fi

tmp="$(mktemp -d "${TMPDIR:-/tmp}/check-lrat-XXXXXXXX")"
staged=""
cleanup() {
  rm -rf "$tmp"
  if [[ -n "$staged" && -e "$staged" ]]; then
    rm -f "$staged"
  fi
}
trap cleanup EXIT

printf 'p cnf 1 1\n1 0\n' > "$tmp/sat.cnf"
printf 'p cnf 1 2\n1 0\n-1 0\n' > "$tmp/unsat.cnf"
printf '2 0 1 0\n' > "$tmp/bad.lrat"
printf '3 0 1 2 0\n' > "$tmp/good.lrat"

check_controls() {
  local checker="$1" rc=0
  [[ -x "$checker" ]] || return 1
  "$checker" "$tmp/unsat.cnf" "$tmp/good.lrat" > "$tmp/valid" || return 1
  grep -Ex '[cs] VERIFIED' "$tmp/valid" >/dev/null || return 1
  "$checker" "$tmp/sat.cnf" "$tmp/bad.lrat" > "$tmp/invalid" || rc=$?
  [[ $rc == 1 ]] && grep -Ex '[cs] NOT VERIFIED' "$tmp/invalid" >/dev/null
}

if check_controls "$OUT_BIN"; then
  sha256sum "$OUT_BIN"
  exit 0
fi

echo "Building lrat-check-frontier with mandatory empty-clause conflict detection." >&2
rev=2e3b2dc0ecf938addbd779d42877b6ed69d9a985
digest=bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95
local_src="$REPO_ROOT/work/sat_src/drat-trim/lrat-check.c"

if [[ -f "$local_src" && "$(sha256sum "$local_src" | cut -d' ' -f1)" == "$digest" ]]; then
  cp "$local_src" "$tmp/lrat-check.c"
else
  git init -q "$tmp/upstream"
  git -C "$tmp/upstream" fetch -q --depth 1 https://github.com/marijnheule/drat-trim.git "$rev"
  git -C "$tmp/upstream" show FETCH_HEAD:lrat-check.c > "$tmp/lrat-check.c"
fi

printf '%s  %s\n' "$digest" "$tmp/lrat-check.c" | sha256sum -c - >&2
# Without a pivot the RAT path can vacuously succeed on a satisfiable CNF.
# For the empty clause require a propagation conflict before entering RAT.
sed -i '/if (res == CONFLICT) { return SUCCESS; }/a\  if (size == 0) return FAILED;' "$tmp/lrat-check.c"
gcc -std=gnu99 -DLONGTYPE -O2 "$tmp/lrat-check.c" -o "$tmp/lrat-check"
check_controls "$tmp/lrat-check"

staged="$(mktemp "$(dirname "$OUT_BIN")/.lrat-check-frontier.XXXXXX")"
cp "$tmp/lrat-check" "$staged"
chmod 0755 "$staged"
mv -f "$staged" "$OUT_BIN"
staged=""
sha256sum "$OUT_BIN"
