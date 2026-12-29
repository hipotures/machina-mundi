# Tensor Rank of Structured Matrix Products with and without Division by Two

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](references.bib) · [Reproduction instructions](#reproduce)

The revised preprint is included in [Machina Mundi v1.11.1 on Zenodo](https://doi.org/10.5281/zenodo.25737575)
(29 December 2026). The [LRAT certificates](https://doi.org/10.5281/zenodo.25730204)
are archived separately.

How many multiplications does division by two save? For three cross products
with a common vector ($\mathsf{kg}_3$), the answer is **exactly one**.
The rank is 15 over the integers and 14 over $\mathbb{Z}[1/2]$.
Any rational formula using only odd denominators would reduce modulo two.
Since the binary rank is 15, every optimal rational formula must use an
even denominator in lowest terms (Corollary 2.2).

## Ranks by coefficient domain

Here $D = \mathbb{Z}[1/2]$ and $K$ is any field of characteristic different
from two, including characteristic zero. The intervals give inclusive bounds
proved in the paper. A dash indicates no claim in that column.

For `ss₃`, [Reed's Theorems 1.1–1.3](https://doi.org/10.5281/zenodo.25469924)
give the exact rank **14** over $K$, including 𝔽₃. Reduction modulo three
and the matching length-14 witness give the same rank over $D$. The LRAT
proof of the binary lower bound is independent of Reed's argument.

| Tensor | Operation | ℤ and 𝔽₂ | D | 𝔽₃ | K |
|---|---|---:|---:|---:|---:|
| `kg₃` | Skew-symmetric × general | 15 | 14 | 14 | 14 |
| `ss₃` | Symmetric × symmetric | 15 | 13–14 | 13–14 | 13–14 |
| `sw₃` | Symmetric × skew-diagonal | 15 | 13–14 | 13–14 | 13–14 |
| `ww₃` | Skew-diagonal × skew-diagonal | 15 | 13–15 | 13–15 | 12–15 |
| `st₃` | Upper triangle, symmetric inputs | 11 | 10 | 10 | 10 |
| `wt₃` | Upper triangle, skew-diagonal inputs | 11 | 10–11 | 10–11 | 10–11 |
| `kt₄` | Upper triangle, skew-symmetric inputs | 14–15 | — | — | — |

The first four operations return $AB$. The last three return the upper
triangle of $AB^T$ for independent inputs. Both `k` and `w` denote matrices
that are skew-symmetric off the diagonal. The diagonal is zero for `k` and
arbitrary for `w`, even in characteristic two.
For the first five rows, restricting each factor entry to −1, 0 or 1
preserves the integer rank (Table 1).

## How the results are proved

This is a **Category B** paper. Section 1.3 and Appendices A–C distinguish
three kinds of evidence.

- **Lean 4.36.0 (Category A, without Mathlib).** Over $K$, Lean proves
  rank 14 for `kg₃`, rank 8 for both peeled triangular cores, rank 10 for
  `st₃` and a lower bound of 10 for `wt₃`. Over 𝔽₃ it excludes length 12
  for `ss₃`, `sw₃` and `ww₃`. Lean also checks integral length-15 formulas
  for those three products and scaled length-14 formulas for `ss₃` and `sw₃`.
- **Arguments on paper.** Section 3.4 excludes length 12 for `ss₃` and
  `sw₃` over every $K$. The bounds over $D$ follow by base change and
  division by two in scaled identities. The integral witnesses for `kg₃`,
  `st₃`, `wt₃` and `kt₄` were checked outside Lean.
- **SAT and LRAT.** The binary lower bounds for `st₃` and `wt₃` come from
  group G8 of [v1.9.0](../structured-matrix-products-lower-bounds/).
  The `kt₄` bound uses the unpeeled tensor. The new archives cover 385 roots
  across 13 targets. Eleven establish lower bounds directly or via verified
  predecessors. Two certify conditional closure only.

The [Zenodo dataset](https://doi.org/10.5281/zenodo.25730204) contains 1,399
compressed LRAT proofs (1,236 ordinary and 163 residual) and the campaign
journals, totaling 34.6 GiB.

## Trust boundary (Layer 1 vs. Layer 2) and local-OS threat model

| Layer / Component | Checked by |
|---|---|
| **Layer 1 (Pure Lean 4.36.0 kernel):** `kg3 = 14`, `st3_core = wt3_core = 8`, `st3 = 10`, `wt3 >= 10` (`char ≠ 2`), `ss3, sw3, ww3 >= 13` (`F3`, `Z`), all formalized scaled-$2T$ rank-14/10 and integral rank-15/8 witnesses, peeling, Koszul $\mathcal{K}_1$, Sylvester contraction guards (`f2-v4`, `f3-v2`), and stabilizer `stab-h-v2` mathematical soundness | Lean 4.36.0 kernel (`lean/StructuredMM/LowerBounds/`); axioms contained in `{propext, Classical.choice, Quot.sound}`; zero Mathlib, zero `sorry`, zero `native_decide` (checked outside comments/strings) |
| **Layer 2 (Isolated LRAT strict replay):** Rust CNF/orbit/contraction/`stab-h-v2` regeneration, split-tree closure, acyclic `m0 -> m1` predecessor-chain grounding on identical `core_tensor_sha256`, and v2 `manifest_sha256` verification (`13` archives, `385/385` roots, `1,236` ordinary + `163` residual = `1,399` verified LRAT proofs, `0` failed, `0` missing) | [`src/frontier-orch/`](src/frontier-orch/) (Rust orchestrator/encoder/verifier, zero Python; `cargo test --release --locked`), plus pinned external C binaries below |
| **Pinned external `lrat-check-frontier`:** Built from upstream `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` (`lrat-check.c` SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`) with the mandatory 1-line empty-clause conflict patch (`if (size == 0) return FAILED;`) compiled via `gcc -std=gnu99 -DLONGTYPE -O2` | [`src/ensure_frontier_checker.sh`](src/ensure_frontier_checker.sh) (positive + vacuous-SAT negative controls). Reference host binary SHA-256: `48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3` |
| **Pinned external `/usr/bin/zstd` (v1.5.7):** Decompression only inside a private `0o700` scratch directory after compressed SHA-256 verification, followed by mandatory raw SHA-256 and raw byte-size checks | Reference host binary SHA-256: `bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c` |

**Local single-user OS threat model:** Strict replay confines `.lrat.zst` archive opens to descriptor-relative `openat(..., O_NOFOLLOW | O_CLOEXEC)` snapshots into private `0o700` scratch directories, enforces protected parent directory chains (`verify_protected_dir_chain`, accepting root, owner, sticky directories, or verified sole-member private groups), and writes fresh JSON reports via `O_TMPFILE` + `linkat` (with a private staging and `linkat` / `O_CREAT|O_EXCL|O_NOFOLLOW` fallback where `O_TMPFILE` is unavailable). Metadata files (`state.json`, `verified_*.jsonl`, `recube_trees_*.jsonl`) use ordinary path reads. The threat model explicitly trusts the local user, root, dynamic loader, shared libraries, Linux kernel/filesystem, and stability of the canonical tool paths through execution.

## Contents

- [`paper.pdf`](paper.pdf), [`paper.tex`](paper.tex), [`references.bib`](references.bib) — 25-page preprint, revised 29 December 2026 (v1.11.1).
- [`data/certificates-2026-12-28/`](data/certificates-2026-12-28/) — all `13` curated manifest directories (`strict_closure.json` + `SHA256SUMS.txt`), `11` upper-bound witness files (`witnesses/`), and `README.md` (zero `.lrat.zst` blobs committed in Git).
- [`src/`](src/) — standalone Rust workspace (`Cargo.toml`, `Cargo.lock`, `frontier-orch/`), `ensure_frontier_checker.sh`, and offline manifest consistency checker `check_manifests.py`.

## Building the paper

From the repository root, run the following command with Tectonic (tested with 0.17.0).

```bash
(cd results/structured-matrix-products-char2-separations && tectonic paper.tex)
```

The build uses `references.bib` in the same directory. It requires no proof archives.
Pages 1–16 contain the main text. Appendices A–D cover the Lean declarations, encoding, trusted components and reproduction commands.

## Reproduce

### 1. Layer 1 — Lean 4.36.0 kernel verification

```bash
(cd lean && lake build)
python3 scripts/check_forbidden.py
python3 scripts/check_axioms.py
(cd lean && lake env lean StructuredMM/LowerBounds/AxiomAudit.lean)
```

### 2. Offline Rust unit tests and manifest integrity check (runs in CI)

```bash
(cd results/structured-matrix-products-char2-separations/src && cargo test --release --locked)
python3 results/structured-matrix-products-char2-separations/src/check_manifests.py
```

### 3. Layer 2 — Full isolated LRAT replay & `manifest_sha256` verification

Download all 49 files from [Zenodo](https://doi.org/10.5281/zenodo.25730204)
into one directory. Follow [REASSEMBLY.txt](data/REASSEMBLY.txt) to check
the 15 parts of `kt4_f2_r13_m1` and 19 parts of `ss3_f2_r14_m1`, reconstruct
the two TARs and verify [ZENODO_SHA256SUMS.txt](data/ZENODO_SHA256SUMS.txt).
These checksums refer to the 14 complete TARs and the downloaded Zenodo README.

Extract the TARs as described in the dataset README and set `ARCHIVE_DIR`
to the absolute path of the extraction directory. Run the following from
the repository root. It builds the tools, checks the three archives in
the `ss3_f2_r14_m1` predecessor chain and replays the proofs.

```bash
MM_ROOT="${MM_ROOT:-$(pwd)}"
RES_DIR="$MM_ROOT/results/structured-matrix-products-char2-separations"
FRESH_OUT="/var/tmp/verify_ss3_f2_r14_m1_fresh.json"
(
  set -euo pipefail
  ARCHIVE_DIR="${ARCHIVE_DIR:-/abs/path/to/external-archives}"

  # Build/verify strict LRAT checker (creates $MM_ROOT/work/bin automatically) and Rust verifier
  "$RES_DIR/src/ensure_frontier_checker.sh"
  CHK_SHA=$(sha256sum "$MM_ROOT/work/bin/lrat-check-frontier" | awk '{print $1}')
  ZST_BIN=/usr/bin/zstd; [ -x "$ZST_BIN" ] || ZST_BIN="$(command -v zstd)"
  ZST_SHA=$(sha256sum "$ZST_BIN" | awk '{print $1}')
  cargo build --release --locked --manifest-path "$RES_DIR/src/Cargo.toml" --bin frontier-orch

  # Verify every archive file across the entire predecessor chain against Git-tracked SHA256SUMS.txt
  for T in ss3_f2_r12_m0 ss3_f2_r13_m1 ss3_f2_r14_m1; do
    (cd "$ARCHIVE_DIR/2026-12-28__${T}__certified" \
      && grep -E '[ ]{2}(lrat|run)/' "$RES_DIR/data/certificates-2026-12-28/$T/SHA256SUMS.txt" | sha256sum -c -)
  done

  # Replay 100% of ordinary and residual leaves with freshly regenerated CNFs
  R12="$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified"
  R13="$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified"
  R14="$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified"
  "$RES_DIR/src/target/release/frontier-orch" --repo-root "$MM_ROOT" verify-closure \
    --run-dir "$R14/run" --target ss3_f2_r14_m1 --lrat-dir "$R14/lrat" \
    --tmp-dir /var/tmp/verify_replay_tmp --out "$FRESH_OUT" \
    --workers 16 --pin-mode off --timeout-sec 300 \
    --assume-minimal 1 --stabilizer-c0 1 --require-established \
    --expected-checker-sha256 "$CHK_SHA" --expected-zstd-sha256 "$ZST_SHA" \
    --predecessor "ss3_f2_r12_m0::$R12/run::$R12/lrat::stab=0" \
    --predecessor "ss3_f2_r13_m1::$R13/run::$R13/lrat::stab=1"
)
```

Always supply a fresh, non-existent `--out` path under a protected directory. A local rebuild of `lrat-check-frontier` or a different host `zstd` binary establishes `passed = true` and `lower_bound_established = true` independently; bit-for-bit reproduction of the Git-tracked v2 `manifest_sha256` (`diff -u <(jq -r '.manifest_sha256' "$FRESH_OUT") <(jq -r '.manifest_sha256' "$RES_DIR/data/certificates-2026-12-28/ss3_f2_r14_m1/strict_closure.json")`) holds when both external binary SHA-256 pins match the reference host digests above.

## License and attribution

All original code, Lean 4 proofs, data, and manuscript files are released into the public domain under **CC0 1.0**. Published upper-bound schemes incorporated in `witnesses/` and `lean/StructuredMM/LowerBounds/Certificates.lean` originate from [khoruzhii/flip-cpd](https://github.com/khoruzhii/flip-cpd) (commit `9eeb17f4`, **MIT license**) and retain the verbatim MIT license notice in [`data/certificates-2026-12-28/witnesses/LICENSE-MIT-flip-cpd`](data/certificates-2026-12-28/witnesses/LICENSE-MIT-flip-cpd) and in the header of [`lean/StructuredMM/LowerBounds/Certificates.lean`](../../lean/StructuredMM/LowerBounds/Certificates.lean) alongside the CC0 1.0 release.
