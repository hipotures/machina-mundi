# Certified Tensor Rank Lower Bounds, Exact Ranks, and Field Separations for Small Structured Matrix Products

Paper: [`paper.pdf`](paper.pdf) ([TeX](paper.tex), [BibTeX](references.bib)).  
Full compressed LRAT proof archive (`34.6 GiB`, `1,399` `.lrat.zst` proofs and campaign journals across `13` targets): Zenodo dataset `<PENDING_ZENODO_LRAT_DOI>`.

**Category B** (computer-assisted, with a large **Category A** subset proved end-to-end inside the Lean 4.36.0 kernel without Mathlib, plus a classical general-field proof explicitly separated by provenance in Table 1 of the paper).

> **Main Results.** Across seven headline $3 \times 3$ and $4 \times 4$ structured matrix multiplication tensors ($\mathsf{kg}_3, \mathsf{ss}_3, \mathsf{sw}_3, \mathsf{ww}_3, \mathsf{st}_3, \mathsf{wt}_3, \mathsf{kt}_4$):
> - **Exact all-ring separation for $\mathsf{kg}_3$:** $\operatorname{R}_{\mathbb{F}_2}(\mathsf{kg}_3) = \operatorname{R}_{\mathbb{Z}}(\mathsf{kg}_3) = \operatorname{R}_{\mathbb{Z}_T}(\mathsf{kg}_3) = 15 > 14 = \operatorname{R}_{\mathbb{Z}[1/2]}(\mathsf{kg}_3) = \operatorname{R}_K(\mathsf{kg}_3)$ for every field $K$ with $\operatorname{char}(K) \neq 2$ (exact rank $14$ in Lean 4; $\ge 15$ over $\mathbb{F}_2$ LRAT-certified).
> - **Necessary-denominator-$1/2$ separations for $\mathsf{ss}_3, \mathsf{sw}_3$ and exact $\mathbb{F}_2/\mathbb{Z}$ rank for $\mathsf{ww}_3$:** $\operatorname{R}_{\mathbb{Z}[1/2]}(\mathsf{ss}_3) \le 14 < 15 = \operatorname{R}_{\mathbb{Z}}(\mathsf{ss}_3) = \operatorname{R}_{\mathbb{F}_2}(\mathsf{ss}_3)$, identically for $\mathsf{sw}_3$, and $\operatorname{R}_{\mathbb{F}_2}(\mathsf{ww}_3) = \operatorname{R}_{\mathbb{Z}}(\mathsf{ww}_3) = \operatorname{R}_{\mathbb{Z}_T}(\mathsf{ww}_3) = 15$.
> - **SAT-free odd-characteristic bounds (Lean 4):** $\operatorname{R}_K(\mathsf{st}_3'') = \operatorname{R}_K(\mathsf{wt}_3'') = 8$, $\operatorname{R}_K(\mathsf{st}_3) = 10$, and $\operatorname{R}_K(\mathsf{wt}_3) \ge 10$ for every field $K$ with $\operatorname{char}(K) \neq 2$ (`TriangularCores.lean`, corroborated over $\mathbb{F}_3$ by unconditional LRAT replay); and $\operatorname{R}_{\mathbb{F}_3}(\mathsf{ss}_3), \operatorname{R}_{\mathbb{F}_3}(\mathsf{sw}_3), \operatorname{R}_{\mathbb{F}_3}(\mathsf{ww}_3) \ge 13$ (hence $\operatorname{R}_{\mathbb{Z}[1/2]} \ge 13$, `F3Rank13.lean`).
> - **Classical general-field theorem (Section 3.4 of paper):** $\operatorname{R}_K(\mathsf{ss}_3), \operatorname{R}_K(\mathsf{sw}_3) \ge 13$ for every field $K$ with $\operatorname{char}(K) \neq 2$.
> - **Depth-$0$ certified bound for $\mathsf{kt}_4$:** $\operatorname{R}_{\mathbb{Z}}(\mathsf{kt}_4) \ge \operatorname{R}_{\mathbb{F}_2}(\mathsf{kt}_4) \ge 14$ (zero peeling, bypassing both the depth-$2$ ceiling $12$ and depth-$1$ ceiling $13$).

## Trust boundary (Layer 1 vs. Layer 2) and local-OS threat model

| Layer / Component | Checked by |
|---|---|
| **Layer 1 (Pure Lean 4.36.0 kernel):** `kg3 = 14`, `st3_core = wt3_core = 8`, `st3 = 10`, `wt3 >= 10` (`char ≠ 2`), `ss3, sw3, ww3 >= 13` (`F3`, `Z[1/2]`, `Z`), all formalized dyadic rank-14/10 and integral rank-15/8 witnesses, peeling, Koszul $\mathcal{K}_1$, Sylvester contraction guards (`f2-v4`, `f3-v2`), and stabilizer `stab-h-v2` mathematical soundness | Lean 4.36.0 kernel (`lean/StructuredMM/LowerBounds/`); axioms strictly within `{propext, Classical.choice, Quot.sound}`; zero Mathlib, zero `sorry`, zero `native_decide` |
| **Layer 2 (Isolated LRAT strict replay):** Pure-Rust CNF/orbit/contraction/`stab-h-v2` regeneration, split-tree closure, acyclic `m0 -> m1` predecessor-chain grounding on identical `core_tensor_sha256`, and v2 `manifest_sha256` verification (`13` archives, `1,399` leaves, `0` failed, `0` missing, `0` residuals) | [`src/frontier-orch/`](src/frontier-orch/) (zero Python; `cargo test --release --locked`), plus pinned external binaries below |
| **Pinned external `lrat-check-frontier`:** Built from upstream `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` (`lrat-check.c` SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`) with the mandatory 1-line empty-clause conflict patch (`if (size == 0) return FAILED;`) compiled via `gcc -std=gnu99 -DLONGTYPE -O2` | [`src/ensure_frontier_checker.sh`](src/ensure_frontier_checker.sh) (positive + vacuous-SAT negative controls). Reference binary SHA-256: `48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3` |
| **Pinned external `/usr/bin/zstd` (v1.5.7):** Decompression only inside a private `0o700` scratch directory after compressed SHA-256 verification, followed by mandatory raw SHA-256 and raw byte-size checks | Reference binary SHA-256: `bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c` |

**Local single-user OS threat model:** Strict replay assumes protected parent directory chains (enforced at runtime via `verify_protected_dir_chain`, rejecting non-owner/non-root or non-sticky world/shared-group-writable ancestors), immutable pinned external binaries (`lrat-check-frontier` and `zstd`), descriptor-relative `openat(..., O_NOFOLLOW | O_CLOEXEC)` archive opens, atomic fresh JSON report creation via `O_TMPFILE` + `linkat`, and the Linux kernel/filesystem.

## Contents

- [`paper.pdf`](paper.pdf), [`paper.tex`](paper.tex), [`references.bib`](references.bib) — 21-page preprint.
- [`data/certificates-2026-12-28/`](data/certificates-2026-12-28/) — all `13` curated manifest directories (`strict_closure.json` + `SHA256SUMS.txt`), `11` upper-bound witness files (`witnesses/`), and `README.md` (zero `.lrat.zst` blobs committed in Git).
- [`src/`](src/) — standalone Rust workspace (`Cargo.toml`, `Cargo.lock`, `frontier-orch/`), `ensure_frontier_checker.sh`, and offline manifest consistency checker `check_manifests.py`.

## Reproduce

### 1. Layer 1 — Lean 4.36.0 kernel verification

```bash
cd lean && lake build StructuredMM.LowerBounds && cd ..
python3 scripts/check_forbidden.py
python3 scripts/check_axioms.py
```

### 2. Offline Rust unit tests and manifest integrity check (runs in CI)

```bash
(cd results/structured-matrix-products-char2-separations/src && cargo test --release --locked)
python3 results/structured-matrix-products-char2-separations/src/check_manifests.py
```

### 3. Layer 2 — Full isolated LRAT replay & one-command `manifest_sha256` diff check

Download and extract the `34.6 GiB` external archive (`<PENDING_ZENODO_LRAT_DOI>`) to `$ARCHIVE_DIR` (layout `$ARCHIVE_DIR/2026-12-28__<TARGET>__certified/{run,lrat}/`), build `lrat-check-frontier` and `frontier-orch`, and replay any target (example for `ss3_f2_r14_m1` with its full `m0 -> m1` predecessor chain):

```bash
export MM_ROOT="$(pwd)"
export RES_DIR="$MM_ROOT/results/structured-matrix-products-char2-separations"
export ARCHIVE_DIR="/abs/path/to/external-archives"
export TARGET="ss3_f2_r14_m1"

# Build strict LRAT checker and Rust verifier
"$RES_DIR/src/ensure_frontier_checker.sh"
CHK_SHA=$(sha256sum work/bin/lrat-check-frontier | awk '{print $1}')
ZST_SHA=$(sha256sum "$(command -v zstd)" | awk '{print $1}')
cargo build --release --locked --manifest-path "$RES_DIR/src/Cargo.toml" --bin frontier-orch

# Verify every archive file against the Git-tracked SHA256SUMS.txt
(cd "$ARCHIVE_DIR/2026-12-28__${TARGET}__certified" \
  && grep -E '  (lrat|run)/' "$RES_DIR/data/certificates-2026-12-28/$TARGET/SHA256SUMS.txt" | sha256sum -c -)

# Replay 100% of leaves with freshly regenerated CNFs and compare manifest_sha256 (v2)
FRESH_OUT="/var/tmp/verify_${TARGET}_fresh.json"
"$RES_DIR/src/target/release/frontier-orch" --repo-root "$MM_ROOT" verify-closure \
  --run-dir "$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified/run" \
  --target ss3_f2_r14_m1 \
  --lrat-dir "$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified/lrat" \
  --tmp-dir /var/tmp/verify_replay_tmp --out "$FRESH_OUT" \
  --workers 16 --pin-mode off --timeout-sec 300 \
  --assume-minimal 1 --stabilizer-c0 1 --require-established \
  --expected-checker-sha256 "$CHK_SHA" --expected-zstd-sha256 "$ZST_SHA" \
  --predecessor "ss3_f2_r12_m0::$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified/run::$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified/lrat::stab=0" \
  --predecessor "ss3_f2_r13_m1::$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified/run::$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified/lrat::stab=1" \
  && diff -u <(jq -r '.manifest_sha256' "$FRESH_OUT") <(jq -r '.manifest_sha256' "$RES_DIR/data/certificates-2026-12-28/$TARGET/strict_closure.json")
```

*(When using the reference tool binaries listed above, `diff -u` exits `0` with identical `manifest_sha256`.)*

## License and attribution

All original code, Lean 4 proofs, data, and manuscript files are released into the public domain under **CC0 1.0**. Published upper-bound schemes incorporated in `witnesses/` and `lean/StructuredMM/LowerBounds/Certificates.lean` originate from [khoruzhii/flip-cpd](https://github.com/khoruzhii/flip-cpd) (commit `9eeb17f4`, **MIT license**) and retain their MIT license notice alongside the CC0 1.0 release.
