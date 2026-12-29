# Zero-Search Proof Certificates for $78 \le M(7, 5) \le 105$

This directory contains self-contained, deterministic, **zero-search** proof certificates and compact standalone verifiers covering **100% of the computational proof** of $78 \le M(7, 5) \le 105$:

1. **`s6_cert.bin.zst`** (`emit_s6_cert.cpp` + `verify_s6_cert.cpp`):
   Certifies **100% completeness** of all three $(6, 5)$-code catalogs in $S_6$:
   - `../scripts/all_m65_18.txt` (12 classes up to $S_6 \times S_6$) and **$M(6, 5) = 18$** (0 extensions to 19),
   - `../scripts/all_m65_17.txt` (229 classes up to $S_6 \times S_6$),
   - `../scripts/all_m65_16.txt` (6,431 classes up to $S_6 \times S_6$).
2. **`m75_cert.bin.zst`** (`emit_m75_cert.cpp` + `verify_full_cert.cpp`):
   Certifies **100% of all 3,479 cases** (plus the 78-codeword lower bound in `../scripts/best_subgroup_m75.txt` and all 6,431 $\to$ 3,238 inversion-symmetry witnesses):
   - **Stage 2:** all 12 size-18 codes $\implies |C| \le 102$ (9 direct + 3 clique-split at $k = 15$),
   - **Stage 3:** all 229 size-17 codes (given $s_{\max} = 17$) $\implies |C| \le 105$ (222 direct + 7 clique-split at $k = 15$),
   - **Stage 4:** all 3,238 inversion-reduced size-16 codes (given $s_{\max} = 16$) $\implies |C| \le 105$ (3,207 direct + 22 single-stage split + 9 two-stage split).

---

## Why Verification Performs ZERO Search

Both verifiers (`verify_s6_cert.cpp` and `verify_full_cert.cpp`) perform **zero backtracking, zero heuristic branching, and zero canonicalization search**:

1. **Explicit symmetry witnesses:**
   - Every clique enumerated during $S_6$ classification carries an explicit witness `(rep_id, g, h)` with $g, h \in S_6$; the verifier directly checks $\{g \cdot x \cdot h : x \in C_{\text{found}}\} = \text{catalog}[\text{rep\_id}]$.
   - Every non-representative code in `all_m65_16.txt` carries an explicit witness `(rep_orig_id, g, h, do_inv)` in $(S_6 \times S_6) \rtimes C_2$; the verifier directly checks the image equals representative `rep_orig_id`.
2. **Compact 0-byte-leaf branch-tree proofs (Option C):**
   - For any graph $G = (V, E)$ (after verifying the supplied vertex bijection `perm`), proving that candidate subset $P \subseteq V$ has no $r$-clique (or enumerating every $r$-clique in $P$) proceeds strictly by certificate instructions:
     - **0-byte leaf:** either $|P| < r$, or `verify_color_lt(P, r - 1)` partitions $P$ into $C_1, \dots, C_{r-1}$ and **explicitly verifies** that every $C_c$ is an independent set ($\forall u \in C_c,\; C_c \cap N(u) = \emptyset$) and $\bigcup_c C_c = P$. By the Pigeonhole Principle, $P$ contains no $r$-clique regardless of how the coloring was constructed.
     - **Branch node:** the certificate supplies an explicit ordered list of branching vertices $v_1, \dots, v_m \in P$ (encoded as LEB128 varint top-down ranks in $P$). Removing $v_1, \dots, v_m$ sequentially leaves $P_i = P \setminus \{v_1, \dots, v_i\}$ and residual $R = P_m$. The verifier explicitly checks `verify_color_lt(R, r - 1)` (proving no $r$-clique lies inside $R$), and recurses on each child $(P_i \cap N(v_i), r - 1)$ (covering every $r$-clique whose first vertex in $\{v_1, \dots, v_m\}$ is $v_i$).
   - Clique-splitting modes (`mode = 1` single-stage, `mode = 2` two-stage) directly instantiate the Lean 4 theorem `PermCodeM75.clique_split_slice_upper_bound` proved in `MathProof/PermCodeM75.lean`.

---

## Reproducing & Verifying

```bash
# 1. Compile verifiers (0 warnings under -Wall -Wextra -Wpedantic -Wshadow -Wconversion)
g++ -std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 verify_s6_cert.cpp -o verify_s6_cert
g++ -std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 -fopenmp verify_full_cert.cpp -o verify_full_cert

# 2. Verify S_6 completeness & M(6, 5) = 18
zstd -dc s6_cert.bin.zst > s6_cert.bin
./verify_s6_cert s6_cert.bin

# 3. Verify all 3,479 cases of 78 <= M(7, 5) <= 105 (streams directly from .zst)
OMP_NUM_THREADS=4 ./verify_full_cert m75_cert.bin.zst

# 4. Check cryptographic digests
sha256sum -c SHA256SUMS
```
