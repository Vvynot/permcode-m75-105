# Changelog

Git history and `v1.0.0` are preserved unmodified. All corrections and upgrades are published via new commits and versioned releases.

## [2.1.0] - 2026-12-30
- Hardened `certificates/verify_full_cert.cpp` (682 lines): default verification now strictly requires all `3,479` cases (`n16_inv == 3238`) and exits nonzero (`1`) on any partial archive; partial test archives require passing `--allow-partial` explicitly (and still omit `CERTIFIED THEOREM`).
- Corrected documentation line-count references (`verify_s6_cert.cpp`: 450 lines; `verify_full_cert.cpp`: 682 lines, replacing earlier `~200-line` wording).
- Fixed the `workflow_dispatch` full-verification job in `.github/workflows/verify.yml` to verify `m75_cert.bin.zst` SHA-256 directly, run a strict partial-header rejection test, and verify all 3,479 cases with `g++-14 -O3 -Werror`.
- Updated `AUTHORS.md`, `RESULTS.md`, and `.zenodo.json` to transparently state AI-agent authorship/auditing under human project organization and maintenance (`Haotian Wang`), with no external human mathematician peer review.

## [2.0.1] - 2026-12-30
- Transferred repository from `Vvynot/permcode-m75-105` to `VyMath/permcode-m75-105` (GitHub permanently redirects the original URL; full commit and prior release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, scope boundaries, provenance, and AI-role disclosure) and updated `CITATION.cff` / `README.md` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs, C++ provers/verifiers, or mathematical theorems.

## [2.0.0] - 2026-12-29
### Complete Zero-Search Proof Certificates & Lean 4 Upgrades
- **Added 100% complete zero-search proof certificates (`certificates/`):**
  - `s6_cert.bin.zst` (4.51 MiB, in git): verified in 6.66s by `verify_s6_cert.cpp` proving 100% completeness of all 3 $S_6$ classifications (`12`, `229`, `6,431`) and $M(6, 5) = 18$.
  - `m75_cert.bin.zst` (858 MiB, Release `v2.0.0` asset): verified in 1,198.92s (4 threads) by `verify_full_cert.cpp` with ZERO search across all 3,479 cases (`1,037,787,428` independent-set color checks, `25,177` clique-splitting leaves, `6,431 -> 3,238` inversion witnesses).
- **Upgraded `lean/MathProof/PermCodeM75.lean` (754 → 1,219 lines):** Added pure-kernel lower bound `m75_lower_bound_78 : 78 <= maxPermCodeCard 7 5` and formal clique-splitting lemma `clique_split_slice_upper_bound` (`0 sorry`, `0 native_decide`, standard axioms only).
- **Hardened all 6 C++ provers:** 0 compiler warnings under `-Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 -fopenmp`, explicit runtime bounds checks, dynamic `OMP_NUM_THREADS`, ASan+UBSan verified (0 errors), plus cross-architecture/cross-compiler verification on macOS `arm64` (Apple Clang 21.0.0) and Linux `x86_64` (GCC 11.4 / GCC 14 CI).
- **Corrected overstatements from `v1.0.0`:** Clearly separated Lean structural scope from zero-search certificates and accurately labeled `scripts/verify.py` as a partial spot-check & catalog consistency suite (with optional `ortools`). Superseded `paper/main.tex` draft (preserved in `v1.0.0` git history).
- Added standardized 10-file evidence suite, clean-room logs, and GitHub Actions CI (both push/PR fast verification and manual `workflow_dispatch` full 3,479-case verification).

## [1.0.0] - 2026-12-29 (Historical Initial Release)
- Commit: `9e24d971f1f3ef500024bffd3ccea285699a8da7` (GitHub release published `2026-12-29T14:44:15Z`).
- Known limitations/errata in v1.0.0 (addressed in v2.0.0): `paper/main.tex` Abstract and `scripts/verify.py` footer overstated `verify.py`'s partial spot-check coverage; `PermCodeM75.lean` lacked the `>= 78` lower bound and clique-splitting lemma; no zero-search proof certificates were archived yet.
