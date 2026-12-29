# New Upper Bound for Permutation Codes: $M(7, 5) \le 105$

This repository contains the complete exact slice-decomposition proof, exhaustive $(6,5)$-code catalogs, independent Python/CP-SAT verification suite, and Lean 4 formalization of the structural symmetry-reduction core establishing

$$78 \le M(7, 5) \le 105,$$

improving the standing upper bound $M(7, 5) \le 122$ of Montemanni, Barta, and Smith (2014) by **17 codewords** (a **38.6%** reduction of the open interval $[78, 122]$).

## Main Results
1. **Complete Classification of Large $(6, 5)$-Codes in $S_6$:**
   - Size $18$: **12** classes under $S_6 \times S_6$ (**7** under $(S_6 \times S_6) \rtimes C_2$), none extending to $19$ ($M(6, 5) = 18$).
   - Size $17$: **229** classes under $S_6 \times S_6$ (**117** with inversion).
   - Size $16$: **6,431** classes under $S_6 \times S_6$ (**3,238** with inversion).
2. **Five-Stage Exact Slice-Decomposition Bound ($M(7, 5) \le 105$):**
   - **Size-18 slices:** Every $(7, 5)$-code with a slice of size $18$ satisfies $|C| \le 102$.
   - **Size-17 slices:** Every $(7, 5)$-code with a slice of size $17$ (and all slices $\le 17$) satisfies $|C| \le 105$ (already implying $M(7, 5) \le 112$).
   - **Size-16 slices:** Assuming $|C| > 105$, every row and column slice has size $\le 16$, justifying exact inversion-symmetry reduction to $3{,}238$ representatives: $3{,}207$ satisfy the direct compatibility-graph bound $\le 105$, and exact clique-splitting on the remaining $31$ hard representatives gives $|C| \le 105$ (peak post-split bound $88$).
   - **Conclusion:** Any code with $|C| > 105$ has all slices $\le 15$, yielding $|C| \le 7 \times 15 = 105$, contradiction.
3. **Lean 4 Structural Formalization (`lean/MathProof/PermCodeM75.lean`, 754 lines):**
   - Pure-kernel Lean `v4.37.1` + Mathlib4 (`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), formally proving the full $(S_n \times S_n) \rtimes C_2$ isometry invariance, row/column slice decomposition, isometric tail reduction to $S_6$, non-circular inversion-symmetry reduction (`normalized_inversion_slice_symmetry_reduction`), compatibility-graph clique bounding (`compat_graph_slice_upper_bound`), and the master reduction (`m75_slice_decomposition_bound`).

## Independent Verification

### 1. Lean 4 Structural Core
```bash
cd lean
lake exe cache get
lake build MathProof.PermCodeM75
```

### 2. Independent Python + OR-Tools CP-SAT Verification Suite
```bash
cd scripts
python3 verify.py
```

### 3. Full Exact C++ Provers (OpenMP)
```bash
cd scripts
g++ -O3 -fopenmp -std=c++17 check_18_and_17_to_105.cpp -o check_18_and_17_to_105
g++ -O3 -fopenmp -std=c++17 classify_m65_17.cpp -o classify_m65_17
g++ -O3 -fopenmp -std=c++17 classify_m65_16.cpp -o classify_m65_16
g++ -O3 -fopenmp -std=c++17 push_17_to_105.cpp -o push_17_to_105
g++ -O3 -fopenmp -std=c++17 bound_all_16_fast.cpp -o bound_all_16_fast
g++ -O3 -fopenmp -std=c++17 finish_m75_105.cpp -o finish_m75_105
./push_17_to_105
./bound_all_16_fast
./finish_m75_105
```
