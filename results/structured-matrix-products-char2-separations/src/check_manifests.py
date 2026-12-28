#!/usr/bin/env python3
"""Offline integrity & consistency checker for certificates-2026-12-28/.

Validates without external LRAT archives:
1. All 13 expected strict_closure.json manifests exist, parse cleanly, have
   passed=true, tree_closed=true, failed_leaves=0, missing_leaves=0, and exact
   pinned external binary SHA-256 digests (lrat-check-frontier and zstd).
2. Every target's SHA256SUMS.txt entry for strict_closure.json matches the
   committed file byte-for-byte, and witnesses/SHA256SUMS.txt verifies all 11
   witness files.
3. Every grounded m1 manifest has an acyclic predecessor_chain whose links
   exist in certificates-2026-12-28/ with identical core_tensor_sha256,
   matching manifest_sha256, matching pinned binary digests, and strictly
   increasing core_rank starting from an unconditional m0 base.
4. Zero compressed .lrat.zst blobs are committed inside data/.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

EXPECTED_CHECKER_SHA256 = "48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3"
EXPECTED_ZSTD_SHA256 = "bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c"

EXPECTED_TARGETS = {
    "kg3_f2_r13_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 14, 5, 65),
    "kg3_f2_r13_m1": ("CONDITIONAL_TREE_CLOSURE_ONLY", False, None, 5, 85),
    "kg3_f2_r14_m1": ("GROUNDED_M1_LOWER_BOUND", True, 15, 5, 85),
    "kt4_f2_r12_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 13, 63, 63),
    "kt4_f2_r13_m1": ("GROUNDED_M1_LOWER_BOUND", True, 14, 63, 267),
    "ss3_f2_r11": ("CONDITIONAL_TREE_CLOSURE_ONLY", False, None, 37, 37),
    "ss3_f2_r11_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 12, 37, 37),
    "ss3_f2_r12_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 13, 37, 37),
    "ss3_f2_r12_m1": ("GROUNDED_M1_LOWER_BOUND", True, 13, 37, 37),
    "ss3_f2_r13_m1": ("GROUNDED_M1_LOWER_BOUND", True, 14, 37, 37),
    "ss3_f2_r14_m1": ("GROUNDED_M1_LOWER_BOUND", True, 15, 37, 337),
    "st3_pp_f3_r7_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 10, 11, 156),
    "wt3_pp_f3_r7_m0": ("UNCONDITIONAL_LOWER_BOUND", True, 10, 11, 156),
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    cert_dir = Path(__file__).resolve().parent.parent / "data" / "certificates-2026-12-28"
    assert cert_dir.is_dir(), f"Missing certificates dir: {cert_dir}"

    # 1. Confirm zero .lrat* files in Git data/
    lrat_blobs = list(cert_dir.rglob("*.lrat*"))
    assert not lrat_blobs, f"Unexpected LRAT blobs committed in Git: {lrat_blobs}"

    # 2. Load and check all 13 manifests
    manifests = {}
    found_dirs = sorted(p.parent.name for p in cert_dir.glob("*/strict_closure.json"))
    assert found_dirs == sorted(EXPECTED_TARGETS.keys()), (
        f"Manifest directory mismatch: found {found_dirs}, expected {sorted(EXPECTED_TARGETS.keys())}"
    )

    total_leaves = 0
    total_splits = 0
    total_roots = 0
    total_residuals = 0
    for tid, (exp_kind, exp_est, exp_lb, exp_roots, exp_leaves) in EXPECTED_TARGETS.items():
        tdir = cert_dir / tid
        mpath = tdir / "strict_closure.json"
        spath = tdir / "SHA256SUMS.txt"
        assert mpath.is_file() and spath.is_file(), f"Missing manifest/sums in {tdir}"

        # Check strict_closure.json SHA-256 against SHA256SUMS.txt
        sum_lines = [l.strip() for l in spath.read_text().splitlines() if l.strip()]
        sc_entries = [l for l in sum_lines if l.endswith("  strict_closure.json")]
        assert len(sc_entries) == 1, f"{tid}: expected 1 strict_closure.json entry in SHA256SUMS.txt"
        expected_sc_sha = sc_entries[0].split()[0]
        actual_sc_sha = sha256_file(mpath)
        assert actual_sc_sha == expected_sc_sha, (
            f"{tid}: strict_closure.json SHA-256 mismatch ({actual_sc_sha} != {expected_sc_sha})"
        )

        d = json.loads(mpath.read_text())
        ob = d["obligation"]
        assert ob["target_id"] == tid
        assert d["passed"] is True
        assert d["tree_closed"] is True
        assert d["failed_leaves"] == 0
        assert d["missing_leaves"] == 0
        assert d["failures"] == []
        assert d["conclusion_kind"] == exp_kind, f"{tid}: kind {d['conclusion_kind']} != {exp_kind}"
        assert d["lower_bound_established"] is exp_est, f"{tid}: established mismatch"
        assert d["established_full_lower_bound"] == exp_lb, f"{tid}: full lb mismatch"
        assert d["total_roots"] == exp_roots and d["closed_roots"] == exp_roots
        assert d["required_leaves"] == exp_leaves and d["verified_leaves"] == exp_leaves
        assert d["checker_sha256"] == EXPECTED_CHECKER_SHA256
        assert d["zstd_sha256"] == EXPECTED_ZSTD_SHA256
        assert len(d["manifest_sha256"]) == 64

        # Count residual (*_ref.lrat.zst) proofs in SHA256SUMS.txt
        lrat_entries = [l.split()[-1] for l in sum_lines if l.endswith(".lrat.zst")]
        res_entries = [f for f in lrat_entries if f.endswith("_ref.lrat.zst")]
        assert len(lrat_entries) == exp_leaves, f"{tid}: lrat count {len(lrat_entries)} != {exp_leaves}"
        assert len(res_entries) == d["total_splits"], (
            f"{tid}: residual count {len(res_entries)} != total_splits {d['total_splits']}"
        )

        manifests[tid] = d
        total_leaves += d["verified_leaves"]
        total_splits += d["total_splits"]
        total_roots += d["total_roots"]
        total_residuals += len(res_entries)

    # 3. Verify acyclic predecessor chains for all grounded m1 manifests
    grounded_count = 0
    for tid, d in manifests.items():
        chain = d.get("predecessor_chain", [])
        if d["conclusion_kind"] == "GROUNDED_M1_LOWER_BOUND":
            grounded_count += 1
            assert chain, f"{tid}: GROUNDED_M1_LOWER_BOUND missing predecessor_chain"
            target_ob = d["obligation"]
            prev_rank = None
            seen = {tid}
            for idx, link in enumerate(chain):
                pid = link["target_id"]
                assert pid not in seen, f"{tid}: cycle in predecessor_chain at {pid}"
                seen.add(pid)
                assert pid in manifests, f"{tid}: unknown predecessor {pid}"
                pred = manifests[pid]
                assert pred["lower_bound_established"] is True
                assert link["manifest_sha256"] == pred["manifest_sha256"]
                assert link["core_tensor_sha256"] == target_ob["core_tensor_sha256"]
                assert pred["obligation"]["core_tensor_sha256"] == target_ob["core_tensor_sha256"]
                assert link["checker_sha256"] == EXPECTED_CHECKER_SHA256
                assert link["zstd_sha256"] == EXPECTED_ZSTD_SHA256
                if idx == 0:
                    assert link["assume_minimal"] is False, f"{tid}: chain base {pid} must be m0"
                else:
                    assert link["core_rank"] == prev_rank + 1
                prev_rank = link["core_rank"]
            assert target_ob["core_rank"] == prev_rank + 1

    # 4. Verify all 11 witness files against witnesses/SHA256SUMS.txt
    wdir = cert_dir / "witnesses"
    wsums = wdir / "SHA256SUMS.txt"
    w_entries = [l.strip().split(None, 1) for l in wsums.read_text().splitlines() if l.strip()]
    assert len(w_entries) == 11, f"Expected 11 witnesses, got {len(w_entries)}"
    for expected_sha, fname in w_entries:
        fpath = wdir / fname.strip()
        assert fpath.is_file(), f"Missing witness file: {fpath}"
        actual_sha = sha256_file(fpath)
        assert actual_sha == expected_sha, f"Witness SHA-256 mismatch for {fname}"

    assert total_roots == 385, f"Expected 385 total roots, got {total_roots}"
    assert total_residuals == 163 and total_leaves - total_residuals == 1236
    print(
        f"OK: 13/13 manifests valid ({grounded_count} grounded m1 chains, "
        f"{total_roots}/{total_roots} roots, {total_leaves - total_residuals} ordinary + "
        f"{total_residuals} residual = {total_leaves} verified leaves, "
        f"11/11 witnesses verified, 0 LRAT blobs in Git)."
    )


if __name__ == "__main__":
    main()
