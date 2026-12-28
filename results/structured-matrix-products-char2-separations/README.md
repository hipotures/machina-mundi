# Certified Tensor Rank Lower Bounds, Exact Ranks, and Field Separations for Small Structured Matrix Products

Paper: [`paper.pdf`](paper.pdf) ([TeX](paper.tex), [BibTeX](references.bib)).  
Full compressed LRAT proof archive (`34.6 GiB`, `1,236` ordinary + `163` residual = `1,399` `.lrat.zst` proofs and campaign journals across `385` roots in `13` targets): Zenodo dataset `<PENDING_ZENODO_LRAT_DOI>`.

**Category B** (computer-assisted, with a large **Category A** subset proved end-to-end inside the Lean 4.36.0 kernel without Mathlib, plus a classical general-field proof explicitly separated by provenance in Table 1 of the paper).

> **Main Results.** Across seven headline $3 \times 3$ and $4 \times 4$ structured matrix multiplication tensors ($\mathsf{kg}_3, \mathsf{ss}_3, \mathsf{sw}_3, \mathsf{ww}_3, \mathsf{st}_3, \mathsf{wt}_3, \mathsf{kt}_4$):
> - **Exact characteristic-2 and ring separation for $\mathsf{kg}_3$:** $\operatorname{R}_{\mathbb{F}_2}(\mathsf{kg}_3) = \operatorname{R}_{\mathbb{Z}}(\mathsf{kg}_3) = \operatorname{R}_{\mathbb{Z}_T}(\mathsf{kg}_3) = 15 > 14 = \operatorname{R}_{\mathbb{Z}[1/2]}(\mathsf{kg}_3) = \operatorname{R}_K(\mathsf{kg}_3)$ for every field $K$ with $\operatorname{char}(K) \neq 2$ (exact rank $14$ over fields of $\operatorname{char} \neq 2$ and scaled-$2T$ witness in Lean 4, with $D = \mathbb{Z}[1/2]$ deduced in the paper; $\ge 15$ over $\mathbb{F}_2$ LRAT-certified; integral/ternary rank-$15$ witness verified outside Lean).
> - **Necessary-denominator-$1/2$ separations for $\mathsf{ss}_3, \mathsf{sw}_3$ and exact $\mathbb{F}_2/\mathbb{Z}$ rank for $\mathsf{ww}_3$:** $\operatorname{R}_{\mathbb{Z}[1/2]}(\mathsf{ss}_3) \le 14 < 15 = \operatorname{R}_{\mathbb{Z}}(\mathsf{ss}_3) = \operatorname{R}_{\mathbb{F}_2}(\mathsf{ss}_3)$, identically for $\mathsf{sw}_3$, and $\operatorname{R}_{\mathbb{F}_2}(\mathsf{ww}_3) = \operatorname{R}_{\mathbb{Z}}(\mathsf{ww}_3) = \operatorname{R}_{\mathbb{Z}_T}(\mathsf{ww}_3) = 15$ (LRAT $\ge 15$ over $\mathbb{F}_2$ + Lean-formalized integral rank-$15$ witnesses for all three and scaled-$2T$ rank-$14$ witnesses for $\mathsf{ss}_3$ and $\mathsf{sw}_3$ only).
> - **SAT-free odd-characteristic bounds (Lean 4):** $\operatorname{R}_K(\mathsf{st}_3'') = \operatorname{R}_K(\mathsf{wt}_3'') = 8$, $\operatorname{R}_K(\mathsf{st}_3) = 10$, and $\operatorname{R}_K(\mathsf{wt}_3) \ge 10$ for every field $K$ with $\operatorname{char}(K) \neq 2$ (`TriangularCores.lean`, corroborated over $\mathbb{F}_3$ by unconditional LRAT replay; combined with v1.9.0 group `G8`, $\operatorname{R}_{\mathbb{F}_2}(\mathsf{st}_3) = \operatorname{R}_{\mathbb{F}_2}(\mathsf{wt}_3) = 11$); and $\operatorname{R}_{\mathbb{F}_3}(\mathsf{ss}_3), \operatorname{R}_{\mathbb{F}_3}(\mathsf{sw}_3), \operatorname{R}_{\mathbb{F}_3}(\mathsf{ww}_3) \ge 13$ (hence $\operatorname{R}_{\mathbb{Z}[1/2]} \ge 13$ and $\operatorname{R}_{\mathbb{Z}} \ge 13$, `F3Rank13.lean`).
> - **Classical general-field theorem (Section 3.4 of paper):** $\operatorname{R}_K(\mathsf{ss}_3), \operatorname{R}_K(\mathsf{sw}_3) \ge 13$ for every field $K$ with $\operatorname{char}(K) \neq 2$.
> - **Depth-$0$ certified bound for $\mathsf{kt}_4$:** $\operatorname{R}_{\mathbb{Z}}(\mathsf{kt}_4) \ge \operatorname{R}_{\mathbb{F}_2}(\mathsf{kt}_4) \ge 14$ (zero peeling, bypassing the tested depth-$2$ and depth-$1$ peeling ceilings).

## Trust boundary (Layer 1 vs. Layer 2) and local-OS threat model

| Layer / Component | Checked by |
|---|---|
| **Layer 1 (Pure Lean 4.36.0 kernel):** `kg3 = 14`, `st3_core = wt3_core = 8`, `st3 = 10`, `wt3 >= 10` (`char ≠ 2`), `ss3, sw3, ww3 >= 13` (`F3`, `Z`), all formalized scaled-$2T$ rank-14/10 and integral rank-15/8 witnesses, peeling, Koszul $\mathcal{K}_1$, Sylvester contraction guards (`f2-v4`, `f3-v2`), and stabilizer `stab-h-v2` mathematical soundness | Lean 4.36.0 kernel (`lean/StructuredMM/LowerBounds/`); axioms contained in `{propext, Classical.choice, Quot.sound}`; zero Mathlib, zero `sorry`, zero `native_decide` (checked outside comments/strings) |
| **Layer 2 (Isolated LRAT strict replay):** Rust CNF/orbit/contraction/`stab-h-v2` regeneration, split-tree closure, acyclic `m0 -> m1` predecessor-chain grounding on identical `core_tensor_sha256`, and v2 `manifest_sha256` verification (`13` archives, `385/385` roots, `1,236` ordinary + `163` residual = `1,399` verified LRAT proofs, `0` failed, `0` missing) | [`src/frontier-orch/`](src/frontier-orch/) (Rust orchestrator/encoder/verifier, zero Python; `cargo test --release --locked`), plus pinned external C binaries below |
| **Pinned external `lrat-check-frontier`:** Built from upstream `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` (`lrat-check.c` SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`) with the mandatory 1-line empty-clause conflict patch (`if (size == 0) return FAILED;`) compiled via `gcc -std=gnu99 -DLONGTYPE -O2` | [`src/ensure_frontier_checker.sh`](src/ensure_frontier_checker.sh) (positive + vacuous-SAT negative controls). Reference host binary SHA-256: `48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3` |
| **Pinned external `/usr/bin/zstd` (v1.5.7):** Decompression only inside a private `0o700` scratch directory after compressed SHA-256 verification, followed by mandatory raw SHA-256 and raw byte-size checks | Reference host binary SHA-256: `bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c` |

**Local single-user OS threat model:** Strict replay confines `.lrat.zst` archive opens to descriptor-relative `openat(..., O_NOFOLLOW | O_CLOEXEC)` snapshots into private `0o700` scratch directories, enforces protected parent directory chains (`verify_protected_dir_chain`, accepting root, owner, sticky directories, or verified sole-member private groups), and writes fresh JSON reports via `O_TMPFILE` + `linkat` (with a private staging and `linkat` / `O_CREAT|O_EXCL|O_NOFOLLOW` fallback where `O_TMPFILE` is unavailable). Metadata files (`state.json`, `verified_*.jsonl`, `recube_trees_*.jsonl`) use ordinary path reads. The threat model explicitly trusts the local user, root, dynamic loader, shared libraries, Linux kernel/filesystem, and stability of the canonical tool paths through execution.

## Contents

- [`paper.pdf`](paper.pdf), [`paper.tex`](paper.tex), [`references.bib`](references.bib) — 25-page preprint.
- [`data/certificates-2026-12-28/`](data/certificates-2026-12-28/) — all `13` curated manifest directories (`strict_closure.json` + `SHA256SUMS.txt`), `11` upper-bound witness files (`witnesses/`), and `README.md` (zero `.lrat.zst` blobs committed in Git).
- [`src/`](src/) — standalone Rust workspace (`Cargo.toml`, `Cargo.lock`, `frontier-orch/`), `ensure_frontier_checker.sh`, and offline manifest consistency checker `check_manifests.py`.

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

Download and extract the `34.6 GiB` external archive (`<PENDING_ZENODO_LRAT_DOI>`) to `$ARCHIVE_DIR` (layout `$ARCHIVE_DIR/2026-12-28__<TARGET>__certified/{run,lrat}/`), build `lrat-check-frontier` and `frontier-orch`, verify `SHA256SUMS.txt` on every link in the chain, and replay (example for `ss3_f2_r14_m1` with its full `m0 -> m1` predecessor chain):

```bash
(
  set -euo pipefail
  MM_ROOT="${MM_ROOT:-$(pwd)}"
  RES_DIR="$MM_ROOT/results/structured-matrix-products-char2-separations"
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
      && grep -E '  (lrat|run)/' "$RES_DIR/data/certificates-2026-12-28/$T/SHA256SUMS.txt" | sha256sum -c -)
  done

  # Replay 100% of ordinary and residual leaves with freshly regenerated CNFs
  R12="$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified"
  R13="$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified"
  R14="$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified"
  FRESH_OUT="/var/tmp/verify_ss3_f2_r14_m1_fresh.json"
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
