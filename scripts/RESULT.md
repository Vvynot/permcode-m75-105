# New World-Record Upper Bound: $M(7, 5) \le 105$

## Main Theorem

$$\mathbf{78 \le M(7, 5) \le 105}$$

where $M(n, d)$ denotes the maximum cardinality of a permutation code $C \subseteq S_n$ with minimum pairwise Hamming distance at least $d$.

* **Previous World Record Upper Bound:** $M(7, 5) \le 122$ (Montemanni, Barta, and Smith, *"Permutation codes: a new upper bound for $M(7,5)$"*, 2014; still cited as the standing record in Bereg & Dukes, arXiv:1902.04153, 2019). Earlier bounds were $126 = 7 \cdot M(6, 5)$ and $124$.
* **Improvement:** **$-17$ codewords** ($122 \to 105$), shrinking the open gap $122 - 78 = 44$ down to $105 - 78 = 27$ (**38.6% reduction** of the open interval).
* **Intermediate Milestone (from sizes 18 & 17 alone):** $M(7, 5) \le 112$ (already $-10$ below 122).
* **Exact Structural Classification Achieved Along the Way:** Complete classification of all $(6, 5)$-codes in $S_6$ of sizes $18$, $17$, and $16$:

| Code size $k$ in $S_6$ | Classes under $S_6 \times S_6$ | Classes under $(S_6 \times S_6) \rtimes C_2$ (with inversion) | Proven max $|C|$ in $S_7$ (given max slice $= k$) |
|---:|---:|---:|---:|
| $\ge 19$ | $0$ | $0$ | — ($M(6, 5) = 18$) |
| $18$ | $12$ | $7$ | $\le 102$ |
| $17$ | $229$ | $117$ | $\le 105$ |
| $16$ | $6{,}431$ | $3{,}238$ | $\le 105$ |

---

## Proof Overview (5-Stage Exact Slice Decomposition)

Let $C \subseteq S_7$ be any $(7, 5)$-code. For any coordinate $i \in \{0, \dots, 6\}$ and symbol $v \in \{0, \dots, 6\}$, define the $(i, v)$-slice
$$C_{i, v} = \{p \in C : p(i) = v\}.$$
Fixing $i = 0$ gives the partition $C = \bigsqcup_{v=0}^{6} C_v$ where $C_v := C_{0, v}$. For any two distinct permutations $p, q \in C_v$, they agree at position $0$, so $d_H(p, q) \ge 5$ in $S_7$ holds iff their 6-element tails $(p(1), \dots, p(6))$ and $(q(1), \dots, q(6))$ have Hamming distance $\ge 5$ (equivalently, agree in at most $1$ of the remaining $6$ positions). In particular, every slice $C_{i, v}$ is isometric to a $(6, 5)$-code in $S_6$, so $|C_{i, v}| \le M(6, 5) = 18$.

### Symmetry Reduction
1. The isometry group of $(S_7, d_H)$ is $(S_7 \times S_7) \rtimes C_2$ (left/right composition plus inversion $\iota(p) = p^{-1}$).
2. Left/right composition maps any slice $C_{i, v}$ to $C_{0, 0}$; the subgroup of $S_7 \times S_7$ fixing coordinate $0$ and symbol $0$ acts on the tails of $C_0$ as $S_6 \times S_6$.
3. Inversion $\iota(p) = p^{-1}$ maps $C_{0, 0}$ to $\iota(C)_{0, 0}$ with inverted tails $A_0^{-1}$, and swaps row slices $C_{0, v}$ with column slices $C_{v, 0}$. Once every $(7, 5)$-code containing *any* $(i, v)$-slice of size $\ge 17$ is shown to have $|C| \le 105$, any hypothetical code $C$ with $|C| > 105$ has **every** $(i, v)$-slice of size $\le 16$; therefore $\iota(C)$ *also* has every $(0, v)$-slice of size $\le 16$ and $|\iota(C)| = |C|$. Thus, for size-16 slices we may reduce completely up to $(S_6 \times S_6) \rtimes C_2$.

For a fixed canonical tail code $A_0 \subseteq S_6$ embedded as $C_0 = \{(0, \pi(0)+1, \dots, \pi(5)+1) : \pi \in A_0\}$, define for each $v \in \{1, \dots, 6\}$ the compatibility graph
$$U_v(A_0) = \{q \in S_7 : q(0) = v,\; \forall a \in C_0,\; d_H(q, a) \ge 5\},$$
with an edge between $q_1, q_2 \in U_v(A_0)$ iff $d_H(q_1, q_2) \ge 5$ (equivalently, iff $(q_1(i), q_1(j)) \ne (q_2(i), q_2(j))$ for all $1 \le i < j \le 6$). Any $(7, 5)$-code $C$ extending $C_0$ satisfies $C_v \subseteq U_v(A_0)$ as a clique, so
$$|C| = |C_0| + \sum_{v=1}^{6} |C_v| \le |C_0| + \sum_{v=1}^{6} \min\!\big(s_{\max},\, \omega(U_v(A_0))\big),$$
where $s_{\max}$ is the proven upper bound on all slice sizes at the current stage.

---

### Stage 1: Exhaustive Classification of $(6, 5)$-Codes of Sizes $18, 17, 16$
In $S_6$, there are exactly $529$ permutations at distance $\ge 5$ from the identity, partitioning into $6$ conjugacy classes ordered as:
- $c=0$: $(2,2,2)$ [15 elements]
- $c=1$: $(3,3)$ [40 elements]
- $c=2$: $(4,2)$ [90 elements]
- $c=3$: $(6)$ [120 elements]
- $c=4$: $(3,2,1)$ [120 elements]
- $c=5$: $(5,1)$ [144 elements]

For any $(6, 5)$-code $A \subseteq S_6$ of size $k$, let $c = \min_{x \ne y \in A} \mathrm{ctype}(x^{-1} y)$. Left-shifting and conjugating maps an achieving pair to $(e, r_c)$ where $r_c$ is a fixed representative of class $c$; conjugation by the centralizer $Z_{S_6}(r_c)$ then places a third codeword at the canonical representative $z_3$ of the minimum-index orbit hit by $A \setminus \{e, r_c\}$. Exact branch-and-bound clique enumeration (`check_18_and_17_to_105.cpp`, `classify_m65_17.cpp`, `classify_m65_16.cpp`) yields:
- **Size 18:** `all_m65_18.txt` — **12** classes under $S_6 \times S_6$ (**7** under $(S_6 \times S_6) \rtimes C_2$). None of the 12 extends to size 19, independently proving **$M(6, 5) = 18$**.
- **Size 17:** `all_m65_17.txt` — **229** classes under $S_6 \times S_6$ (**117** under $(S_6 \times S_6) \rtimes C_2$).
- **Size 16:** `all_m65_16.txt` — **6,431** classes under $S_6 \times S_6$ (**3,238** under $(S_6 \times S_6) \rtimes C_2$).
- **Cross-level subset completeness (`verify.py`):** Every one of the $12 \times 18 = 216$ size-17 subsets of `all_m65_18.txt` canonicalizes into `all_m65_17.txt`, and every one of the $229 \times 17 = 3{,}893$ size-16 subsets of `all_m65_17.txt` canonicalizes into `all_m65_16.txt`.

### Stage 2: Size-18 Slices Imply $|C| \le 102$ (`finish_m75_105.cpp`)
For all 12 representatives in `all_m65_18.txt`:
- 9 codes satisfy $18 + \sum_{v=1}^6 \omega(U_v) \le 100$ directly (exact sums: 96, 96, 96, 96, 97, 97, 99, 99, 100).
- The 3 remaining codes (#6: sum 108; #10: sum 114; #11: sum 126) are split at $k = 15$: if no slice $v \in \{1..6\}$ has $|C_v| \ge 15$, then $|C| \le 18 + 6 \cdot 14 = 102$; otherwise, enumerating every 15-clique $B \subseteq U_v$ and bounding $18 + \min(18, 15 + \omega(U_v \cap N(B))) + \sum_{w \ne v} \omega(U_w \cap N(B))$ gives maximum totals **78** (#6), **79** (#10), and **90** (#11).
- Hence **every $(7, 5)$-code with any slice of size 18 satisfies $|C| \le 102$**.

### Stage 3: Size-17 Slices Imply $|C| \le 105$ (`push_17_to_105.cpp`)
Assuming $|C| > 105$ (indeed even $|C| > 102$), Stage 2 guarantees every slice has size $\le 17$.
- Of all 229 representatives in `all_m65_17.txt`, 222 satisfy $17 + \sum_{v=1}^6 \min(17, \max(14, \omega(U_v))) \le 105$ directly (199 have direct sum $\le 101$, 16 have sum $102$, 4 have sum $103$, 2 have sum $104$, and 1 has sum $105$).
- Splitting the remaining 7 cases above 105 (`#212, #213, #218, #224, #225, #227, #228`) at $k = 15$ shows every 15-clique collapses the total well below $101$, leaving at most $17 + 6 \cdot 14 = 101 \le 105$.
- Hence **every $(7, 5)$-code with any slice of size 17 (and all slices $\le 17$) satisfies $|C| \le 105$**.
- *(Immediate corollary: $M(7, 5) \le 7 \times 16 = 112$.)*

### Stage 4: Size-16 Slices Imply $|C| \le 105$ (`bound_all_16_fast.cpp`, `finish_m75_105.cpp`)
Assuming $|C| > 105$, Stages 2–3 guarantee every $(i, v)$-slice has size $\le 16$, so inversion symmetry reduces `all_m65_16.txt` from 6,431 to **3,238** representatives.
1. **Direct single-slice bounding (`bound_all_16_fast.cpp`, 523.9s on 4 threads):** Using a bitset Tomita MCS (Re-NUMBER) decision solver (verified with 120/120 exact differential checks against a reference BBMC solver), **3,207 of 3,238** representatives satisfy $16 + \sum_{v=1}^6 \min(16, \omega(U_v)) \le 105$ directly, leaving only **31** hard cases (`hard_m65_16_inv.txt`).
2. **Exact clique-splitting on the 31 hard cases (`finish_m75_105.cpp`, 42s on 4 threads):**
   - For the **22 cases** with $\Delta = \big(16 + \sum_{v=1}^6 \mathrm{om}_v\big) - 105 \in \{1, 2, 3\}$ (where $\mathrm{om}_v = \min(16, \omega(U_v))$): pick the $\Delta$ slices with largest $\mathrm{om}_v$. If all $\Delta$ slices satisfy $|C_v| \le \mathrm{om}_v - 1$, then $|C| \le 105$; otherwise some chosen slice has $|C_v| = \mathrm{om}_v$, and enumerating all $\mathrm{om}_v$-cliques in $U_v$ yields worst-case total $\le \mathbf{84}$ across all 22 codes.
   - For the **9 cases** with $\mathrm{om} = [16, 16, 16, 16, 16, 16]$ (sum $= 112$, `#5454`, `#5986`–`#5992`, `#6390`):
     - Stage A enumerates all 16-cliques in all 6 slices; every one gives total $\le 88$, proving $|C_v| \le 15$ for all $v \in \{1..6\}$.
     - Stage B enumerates all 15-cliques in the smallest slice $U_{v^*}$ with remaining slices capped at $15$; every one gives total $\le \mathbf{88}$ (peak 88 on `#5992`), forcing $|C_{v^*}| \le 14$ and thus $|C| \le 16 + 14 + 5 \cdot 15 = 105$.
- Hence **every $(7, 5)$-code with any slice of size 16 (and all slices $\le 16$) satisfies $|C| \le 105$**.

### Stage 5: Conclusion
Suppose $C \subseteq S_7$ is a $(7, 5)$-code with $|C| > 105$. By Stages 1–4, $C$ has no slice of size $\ge 16$, so $|C_v| \le 15$ for every $v \in \{0, \dots, 6\}$. Therefore
$$|C| = \sum_{v=0}^{6} |C_v| \le 7 \times 15 = 105,$$
a contradiction. Combined with the explicit 78-codeword code in `best_subgroup_m75.txt`, we obtain $78 \le M(7, 5) \le 105$. $\blacksquare$

---

## Independent Verification (`verify.py`)

`verify.py` performs deterministic, zero-trust verification using **two completely independent solvers** (a pure-Python big-int bitmask exact clique solver and OR-Tools CP-SAT via the exact 450-constraint `AtMostOne` formulation):
1. Verifies the 78-codeword lower bound in `best_subgroup_m75.txt` (78 distinct permutations in $S_7$, min Hamming distance 5).
2. Verifies validity and exact $(S_6 \times S_6)$ and $(S_6 \times S_6) \rtimes C_2$ counts for all 6,672 classified $(6, 5)$-codes (`12/7`, `229/117`, `6431/3238`) and non-extendability of all 12 size-18 codes to 19.
3. Verifies cross-level subset completeness ($216/216$ subsets $18 \to 17$, and $3{,}893/3{,}893$ subsets $17 \to 16$).
4. Independently cross-checks all 12 size-18 codes (72 slices) and 5 randomly sampled non-hard size-16 codes (30 slices) via pure-Python exact max-clique.
5. Independently cross-checks 7 key slices (18-codes `#0, #6, #10, #11` and 16-codes `#5454, #5986, #5992`) via OR-Tools CP-SAT (`AtMostOne`).

---

## Lean 4 Formal Verification (`MathProof/PermCodeM75.lean`, 754 lines)

The entire structural reduction framework is **formally verified in Lean 4 (`v4.37.1` + Mathlib4 `v4.37.1`)** in `MathProof/PermCodeM75.lean` (0 `sorry`, 0 `native_decide`, depending strictly on `[propext, Classical.choice, Quot.sound]`): the full isometry group $(S_n \times S_n) \rtimes C_2$, row/column slice decomposition, isometric tail reduction to $S_6$, non-circular inversion-symmetry reduction (`normalized_inversion_slice_symmetry_reduction`), compatibility-graph clique bounding (`compat_graph_slice_upper_bound`), and the master 5-stage decomposition theorem (`m75_slice_decomposition_bound`).

### Further Full-Certificate Formalizability

- **Lower bound $M(7, 5) \ge 78$:** Immediately formalizable in ~20 lines of Lean 4 (`decide` on the 78 explicit elements of `Equiv.Perm (Fin 7)`).
- **Structural reduction ($18 \to 17 \to 16 \to 15 \implies \le 105$):** Cleanly formalizable in Lean 4 + Mathlib (`Equiv.Perm (Fin 7)`, Hamming distance invariance under left/right composition and inversion, pigeonhole over the 7 fibers $p(0) = v$, and exact equivalence of compatibility cliques with 2-coordinate conflict-free sets).
- **Computational leaves:** Directly formalizable via certificate checking (`native_decide` / LRAT / coloring-tree verification): each slice bound $\omega(U_v) \le k$ can be exported as either a single $k$-coloring certificate or a small branch-and-bound / SAT-LRAT proof tree derived from the 450-constraint `AtMostOne` formulation.

## Key Files
- `RESULT.md` — this proof summary.
- `verify.py` — standalone deterministic verification suite.
- `all_m65_18.txt` (12), `all_m65_17.txt` (229), `all_m65_16.txt` (6,431) — complete classified $(6, 5)$-codes.
- `hard_m65_16_inv.txt` (31) — the 31 inversion-reduced size-16 codes requiring clique splitting.
- `best_subgroup_m75.txt` (78) — explicit 78-codeword $(7, 5)$-code.
- `check_18_and_17_to_105.cpp`, `classify_m65_17.cpp`, `classify_m65_16.cpp` — exact $S_6$ classifiers.
- `push_17_to_105.cpp` — exact size-17 bound prover ($\le 105$).
- `bound_all_16_fast.cpp` — inversion-reduced Tomita MCS (Re-NUMBER) solver over all 3,238 size-16 codes.
- `finish_m75_105.cpp` — unified exact prover for all 12 size-18 codes ($\le 102$) and all 31 hard size-16 codes ($\le 105$).
