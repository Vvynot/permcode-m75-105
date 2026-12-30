# Mathematical Results Statement

## Problem
Let $M(n, d)$ denote the maximum cardinality of a permutation code $C \subseteq S_n$ with minimum pairwise Hamming distance $d_H(p, q) = |\{i : p(i) \neq q(i)\}| \ge d$. Determine improved bounds on $M(7, 5)$ and exact classifications of large $(6, 5)$-codes in $S_6$.

## Previous State of Knowledge
- **Upper bound:** $M(7, 5) \le 122$ (R. Montemanni, J. Barta, and D. H. Smith, *ICIAC-14*, Dec 2014, `doi:10.15242/IAE.IAE1214003`; reaffirmed in WorldCIST 2016 and Bereg & Dukes, `arXiv:1902.04153`, 2019). Earlier bounds: $126 = 7 \cdot M(6, 5)$ (Deza–Vanstone 1978), $134$ (Bogaerts–Dukes SDP 2012/2014), $124$ (Barta–Montemanni–Smith ICoICT 2014).
- **Lower bound:** $M(7, 5) \ge 78$ (Smith–Montemanni 2012 / Janiszczak–Lempken–Östergård–Staszewski 2015 / Bereg–Dukes 2019).
- **$S_6$ size-18 classification:** $M(6, 5) = 18$ with $12$ classes under $S_6 \times S_6$ ($7$ with inversion), classified by T. Kløve (*ISITA 2000*, pp. 465–468). No prior published classification of sizes $17$ or $16$ was found.

## Exact Theorems
1. **Theorem 1 — Classification of $(6, 5)$-Codes of Sizes $18$, $17$, and $16$ (`scripts/all_m65_{18,17,16}.txt`, certified complete by `certificates/s6_cert.bin.zst`):**
   - Size $\ge 19$: $0$ classes ($M(6, 5) = 18$).
   - Size $18$: $12$ classes under $S_6 \times S_6$ ($7$ under $(S_6 \times S_6) \rtimes C_2$) — confirms Kløve (2000).
   - Size $17$: $229$ classes under $S_6 \times S_6$ ($117$ with inversion).
   - Size $16$: $6{,}431$ classes under $S_6 \times S_6$ ($3{,}238$ with inversion).
2. **Theorem 2 — Upper Bound $M(7, 5) \le 105$ (structural reduction in `lean/MathProof/PermCodeM75.lean`; all 3,479 computational cases certified with zero search in `m75_cert.bin.zst`):**
   Suppose for contradiction $C \subseteq S_7$ is a $(7, 5)$-code with $|C| > 105$.
   - **Stage 2 (size-18 slices, all 12 $S_6 \times S_6$ classes):** Direct single-slice bounds (9 classes $\le 100$) + exact $15$-clique splitting (3 classes $\le 102$) prove $|C| \le 102 \le 105$. Hence every $(i, v)$-slice has size $\le 17$.
   - **Stage 3 (size-17 slices, all 229 $S_6 \times S_6$ classes):** Direct single-slice bounds (222 classes $\le 105$) + exact $15$-clique splitting (7 classes $\le 101$) prove $|C| \le 105$. Hence every $(i, v)$-slice (row and column) has size $\le 16$.
   - **Stage 4 (size-16 slices, 3,238 $(S_6 \times S_6) \rtimes C_2$ classes):** Non-circular inversion reduction (`normalized_inversion_slice_symmetry_reduction`) reduces 6,431 to 3,238 classes: 3,207 satisfy the direct compatibility-graph bound $\le 105$, and exact clique splitting (`clique_split_slice_upper_bound`) on all 31 remaining classes proves $|C| \le 105$ (peak post-split total $88$).
   - **Stage 5:** Every slice has size $\le 15$, so $|C| = \sum_{v=0}^6 |C_{0, v}| \le 7 \times 15 = 105$, contradiction.
3. **Theorem 3 — Lower Bound $M(7, 5) \ge 78$ (`PermCodeM75.m75_lower_bound_78`, Lean 4 kernel-verified):** Formalizes the known 78-codeword $(7, 5)$-code (`scripts/best_subgroup_m75.txt`).

## Formal Verification Scope vs. Zero-Search Computational Certificates
- **Lean 4 (`lean/MathProof/PermCodeM75.lean`, 1,219 lines, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):** Proves all group-action isometries, slice decomposition, non-circular inversion reduction, single-slice compatibility-graph bound, clique-splitting upper bound (`clique_split_slice_upper_bound`), and `78 ≤ maxPermCodeCard 7 5`. Does **not** verify the 3,479 finite graph bounds inside Lean's kernel.
- **Zero-Search Proof Certificates (`certificates/`):**
  - `s6_cert.bin.zst` (4.51 MiB): 100% completeness of all 3 $S_6$ classifications + $M(6, 5) = 18$, independently checked in 6.66s (`verification/verify_s6_cert.log`) and cross-verified on macOS `arm64` Apple Clang 21.
  - `m75_cert.bin.zst` (858 MiB, attached to Release `v2.0.0`): 100% of all 3,479 upper-bound cases (all 12 + 229 + 3,238, including all 6,431→3,238 inversion witnesses and all 25,177 clique-splitting leaves), independently checked in 1,198.92s with ZERO search (`verification/verify_full_cert.log`).

## Limitations
- Exact value of $M(7, 5) \in [78, 105]$ remains open.
- The 3,479 finite branch-and-bound certificates are verified by an audited 682-line zero-search C++ verifier (`certificates/verify_full_cert.cpp`) rather than inside the Lean 4 kernel.

## References
1. M. Deza and S. A. Vanstone, *Bounds for permutation arrays*, J. Statist. Plann. Inference **2** (1978), 197–209.
2. T. Kløve, *Classification of permutation codes of length 6 and minimum distance 5*, Proc. ISITA 2000, pp. 465–468.
3. J. Barta, R. Montemanni, and D. H. Smith, *A branch and bound approach to the maximum clique problem for permutation Hamming graphs*, ICoICT 2014.
4. R. Montemanni, J. Barta, and D. H. Smith, *Permutation codes: a new upper bound for $M(7, 5)$*, Proc. ICIAC-14 (2014), doi:10.15242/IAE.IAE1214003.
5. S. Bereg and P. Dukes, *Bounds on permutation arrays of length 7*, arXiv:1902.04153 (2019).

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`, commit `9e24d971f1f3ef500024bffd3ccea285699a8da7`): **2026-12-29T14:44:15Z**.
- Audited & zero-search certified release (`v2.0.0`, adding Lean `>= 78` & clique-splitting lemma, zero-warning hardened C++, full 3,479-case & $S_6$ zero-search proof certificates, cross-compiler verification, and corrected documentation): **2026-12-29 UTC**.


## Verifier Strictness & Audit Notes (`v2.1.0`)
- `certificates/verify_s6_cert.cpp` (450 lines) and `certificates/verify_full_cert.cpp` (682 lines) perform zero-search verification.
- By default, `./verify_full_cert` strictly requires all `3,479` cases (`12 + 229 + 3,238`) and exits nonzero (`1`) on any partial archive (`n16_inv != 3238`); testing a partial archive requires passing `--allow-partial` explicitly (which still omits the `CERTIFIED THEOREM` banner).
- An audit up to `2026-12-30 UTC` found no actively maintained public online bound table for Hamming-metric $M(n,d)$ permutation codes (existing 2012/2014 tables are static paper tables). Absence from searched channels does not establish global nonexistence.
- AI-driven research disclosure: algorithm engineering, certificate tooling, Lean 4 formalization, and auditing were primarily performed by AI agents under human project organization and maintenance (`Haotian Wang`); no external human mathematician peer review has occurred.
