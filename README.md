# Improved Upper Bound for Permutation Codes: $78 \le M(7, 5) \le 105$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777466.svg)](https://doi.org/10.5281/zenodo.25777466)

This archive establishes the upper bound
$$78 \le M(7, 5) \le 105$$
for permutation codes in $S_7$ of minimum Hamming distance $5$, improving the standing published upper bound $M(7, 5) \le 122$ of Montemanni, Barta, and Smith (ICIAC-14, 2014) by **17 codewords** (a 38.6% reduction of the open interval $[78, 122]$), together with complete $(S_6 \times S_6)$ and $(S_6 \times S_6) \rtimes C_2$ classifications of all $(6, 5)$-codes in $S_6$ of sizes $18$, $17$, and $16$.

## Clean Separation of Proof Layers (Upgraded in `v2.0.0`)
1. **Lean 4 Pure-Kernel Structural Core + Lower Bound (`lean/MathProof/PermCodeM75.lean`, 1,219 lines, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - Formalizes the full isometry group $(S_n \times S_n) \rtimes C_2$, row/column slice decomposition, isometric tail reduction to $S_6$, non-circular inversion-symmetry reduction (`normalized_inversion_slice_symmetry_reduction`), single-slice compatibility-graph bound (`compat_graph_slice_upper_bound`), **clique-splitting upper bound (`clique_split_slice_upper_bound`)**, and the **explicit lower bound `m75_lower_bound_78 : 78 ≤ maxPermCodeCard 7 5`**.
   - *Explicit boundary:* Lean 4 does **not** formally check the 3,479 finite computational leaves or the $S_6$ classifications; those are verified by zero-search certificates below.
2. **Complete Zero-Search Independently Checkable Proof Certificates (`certificates/`):**
   - **`certificates/s6_cert.bin.zst` (4.51 MiB, committed in git):** Checked in **6.66s** with **ZERO search** by `certificates/verify_s6_cert.cpp`, proving 100% completeness of `all_m65_18.txt` (12), `all_m65_17.txt` (229), `all_m65_16.txt` (6,431), and $M(6, 5) = 18$ (304,756 explicit $(g, h)$ isomorphism witnesses + 4,336,227 independent-set color checks).
   - **`m75_cert.bin.zst` (858 MiB, attached as a `v2.0.0` GitHub Release asset; SHA-256 `d33e76029dd4848272b237a26444b3490e6d405c2d8faa287fd15bcc8e443ff7`):** Checked in **~20 min** (4 threads) with **ZERO search** by `certificates/verify_full_cert.cpp`, deterministically verifying **100% of all 3,479 cases** (12 size-18 + 229 size-17 + 3,238 size-16, including all 6,431 → 3,238 inversion witnesses, all 25,177 clique-splitting leaves, and 1,037,787,428 independent-set color checks).
3. **Hardened Zero-Warning C++ Provers + Sampled Cross-Check (`scripts/`):**
   - All 6 C++ provers and 4 certificate programs compile with **0 warnings** under `-std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 -fopenmp`, passed ASan + UBSan with 0 errors, and `verify_s6_cert` was cross-verified on both Linux `x86_64` (GCC 11 / GCC 14 CI) and macOS `arm64` (Apple Clang 21).
   - `scripts/verify.py` is explicitly documented as a **catalog consistency & sampled independent cross-check** (100% of size-18 single-slice omegas, 5/3,207 sampled non-hard size-16 codes, optional CP-SAT spot checks) — full 3,479-case verification is performed by `certificates/verify_full_cert`.

## Key Documents
- [`RESULTS.md`](RESULTS.md), [`PRIOR_ART.md`](PRIOR_ART.md), [`VERIFICATION.md`](VERIFICATION.md), [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md), [`CHANGELOG.md`](CHANGELOG.md), [`AUTHORS.md`](AUTHORS.md), [`SHA256SUMS`](SHA256SUMS), [`certificates/README.md`](certificates/README.md).
