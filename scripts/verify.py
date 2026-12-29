#!/usr/bin/env python3
"""
Catalog consistency & sampled independent cross-check suite for:
    Theorem: 78 <= M(7, 5) <= 105
(improving the standing upper bound M(7, 5) <= 122 of Montemanni-Barta-Smith 2014 by 17).

SCOPE (explicitly stated):
This script is a catalog consistency & sampled independent cross-check suite:
  - 100% of the 78-codeword lower bound in best_subgroup_m75.txt
  - 100% catalog validity, symmetry counts, and cross-level subset checks (18 -> 17 -> 16)
  - 100% of size-18 single-slice omegas (72 slices) via pure-Python exact bitmask clique
  - 5/3207 sampled non-hard inversion-reduced size-16 codes (30 slices) via pure-Python
  - 7 key slices via OR-Tools CP-SAT (optional if ortools is not installed)
Full 3,479-case zero-search verification (plus complete S_6 classification certification)
is performed by `certificates/verify_s6_cert` and `certificates/verify_full_cert`.
"""
import itertools
import os
import random
import time
try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    cp_model = None
    HAS_ORTOOLS = False

BASE = os.path.dirname(os.path.abspath(__file__))

P6 = list(itertools.permutations(range(6)))
P6_IDX = {p: i for i, p in enumerate(P6)}
N6 = len(P6)
assert N6 == 720

INV6 = [0] * N6
MUL6 = [[0] * N6 for _ in range(N6)]
DIST6 = [[0] * N6 for _ in range(N6)]
CTYPE6 = [[-1] * N6 for _ in range(N6)]

def cycle_type_id(p):
    vis = [False] * 6
    cyc = []
    for i in range(6):
        if not vis[i]:
            j, L = i, 0
            while not vis[j]:
                vis[j] = True
                j = p[j]
                L += 1
            cyc.append(L)
    cyc.sort(reverse=True)
    return {(2,2,2): 0, (3,3): 1, (4,2): 2, (6,): 3, (3,2,1): 4, (5,1): 5}.get(tuple(cyc), -1)

for i, pi in enumerate(P6):
    invp = [0] * 6
    for k, v in enumerate(pi):
        invp[v] = k
    INV6[i] = P6_IDX[tuple(invp)]

for i, pi in enumerate(P6):
    for j, pj in enumerate(P6):
        MUL6[i][j] = P6_IDX[tuple(pi[pj[k]] for k in range(6))]
        DIST6[i][j] = sum(1 for k in range(6) if pi[k] != pj[k])

CT_FROM_ID = [cycle_type_id(p) for p in P6]
for i in range(N6):
    ii = INV6[i]
    for j in range(N6):
        if i != j:
            CTYPE6[i][j] = CT_FROM_ID[MUL6[ii][j]]

REP_C = [-1] * 6
STAB_C = [[] for _ in range(6)]
for c in range(6):
    for i in range(1, N6):
        if CTYPE6[0][i] == c:
            REP_C[c] = i
            break
    for g in range(N6):
        if MUL6[MUL6[g][REP_C[c]]][INV6[g]] == REP_C[c]:
            STAB_C[c].append(g)

CONJ_TO_REP = [-1] * N6
for z in range(1, N6):
    c = CTYPE6[0][z]
    if c >= 0:
        for g in range(N6):
            if MUL6[MUL6[g][z]][INV6[g]] == REP_C[c]:
                CONJ_TO_REP[z] = g
                break

def canonical_s6(code, allow_inv=False):
    m = len(code)
    def canon_noinv(C):
        cmin = 99
        sigs = [[0]*6 for _ in range(m)]
        for i in range(m):
            ci = C[i]
            for j in range(i + 1, m):
                ct = CTYPE6[ci][C[j]]
                if ct < cmin:
                    cmin = ct
                sigs[i][ct] += 1
                sigs[j][ct] += 1
        sigs_t = [tuple(s) for s in sigs]
        best_ps = None
        cands = []
        for i in range(m):
            for j in range(m):
                if i == j or CTYPE6[C[i]][C[j]] != cmin:
                    continue
                ps = (sigs_t[i], sigs_t[j])
                if best_ps is None or ps < best_ps:
                    best_ps = ps
                    cands = [(i, j)]
                elif ps == best_ps:
                    cands.append((i, j))
        best = None
        for xi, yi in cands:
            ix = INV6[C[xi]]
            shifted = [MUL6[ix][x] for x in C]
            h0 = CONJ_TO_REP[shifted[yi]]
            ih0 = INV6[h0]
            base = [MUL6[MUL6[h0][x]][ih0] for x in shifted]
            for s in STAB_C[cmin]:
                is_ = INV6[s]
                cur = tuple(sorted(MUL6[MUL6[s][x]][is_] for x in base))
                if best is None or cur < best:
                    best = cur
        return best
    c1 = canon_noinv(code)
    if not allow_inv:
        return c1
    c2 = canon_noinv([INV6[x] for x in code])
    return min(c1, c2)

def load_codes(fname, expected_k):
    codes = []
    with open(os.path.join(BASE, fname)) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            c = [int(x) for x in line.split()]
            assert len(c) == expected_k, f"Wrong length {len(c)} in {fname}"
            codes.append(c)
    return codes

def verify_code_s6(C):
    m = len(C)
    assert len(set(C)) == m
    for i in range(m):
        for j in range(i + 1, m):
            assert DIST6[C[i]][C[j]] >= 5

def py_exact_omega(U, init_lb=0):
    """Independent pure-Python big-int bitmask exact max clique solver."""
    nv = len(U)
    if nv <= init_lb:
        return init_lb
    adj_raw = [0] * nv
    for i in range(nv):
        ui = U[i]
        for j in range(i + 1, nv):
            uj = U[j]
            if (ui[0]==uj[0])+(ui[1]==uj[1])+(ui[2]==uj[2])+(ui[3]==uj[3])+(ui[4]==uj[4])+(ui[5]==uj[5])+(ui[6]==uj[6]) <= 2:
                adj_raw[i] |= (1 << j)
                adj_raw[j] |= (1 << i)
    order = sorted(range(nv), key=lambda i: adj_raw[i].bit_count(), reverse=True)
    pos = [0] * nv
    for i, oi in enumerate(order):
        pos[oi] = i
    adj = [0] * nv
    for i, oi in enumerate(order):
        m = adj_raw[oi]
        nm = 0
        while m:
            b = m & -m
            j = b.bit_length() - 1
            nm |= (1 << pos[j])
            m ^= b
        adj[i] = nm

    best = [init_lb]

    def expand(P, cur_sz):
        if cur_sz + P.bit_count() <= best[0]:
            return
        if P == 0:
            if cur_sz > best[0]:
                best[0] = cur_sz
            return
        # Greedy color sort
        rem = P
        verts = []
        cols = []
        c = 0
        while rem:
            c += 1
            avail = rem
            while avail:
                b = avail & -avail
                v = b.bit_length() - 1
                verts.append(v)
                cols.append(c)
                rem ^= b
                avail &= ~b & ~adj[v]
        prefix = P
        for i in range(len(verts) - 1, -1, -1):
            if cur_sz + cols[i] <= best[0]:
                return
            v = verts[i]
            prefix ^= (1 << v)
            nxt = prefix & adj[v]
            if cur_sz + 1 + nxt.bit_count() > best[0]:
                expand(nxt, cur_sz + 1)

    expand((1 << nv) - 1, 0)
    return best[0]

def cpsat_max_clique(U):
    """Completely independent exact max clique solver via OR-Tools CP-SAT (AtMostOne)."""
    nv = len(U)
    if nv == 0:
        return 0
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(nv)]
    buckets = {}
    for idx, u in enumerate(U):
        for i in range(1, 7):
            ui = u[i]
            for j in range(i + 1, 7):
                buckets.setdefault((i, j, ui, u[j]), []).append(x[idx])
    for vs in buckets.values():
        if len(vs) > 1:
            model.AddAtMostOne(vs)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    assert status == cp_model.OPTIMAL, f"CP-SAT status {status}"
    return int(round(solver.ObjectiveValue()))

def main():
    t0 = time.time()
    print("=== [1] VERIFYING LOWER BOUND M(7, 5) >= 78 ===", flush=True)
    lb_code = []
    with open(os.path.join(BASE, "best_subgroup_m75.txt")) as f:
        for line in f:
            line = line.strip()
            if line:
                p = tuple(int(x) for x in line.split())
                assert len(p) == 7 and sorted(p) == list(range(7))
                lb_code.append(p)
    assert len(lb_code) == 78 and len(set(lb_code)) == 78
    min_d = min(sum(1 for k in range(7) if lb_code[i][k] != lb_code[j][k])
                for i in range(78) for j in range(i + 1, 78))
    assert min_d >= 5
    print(f"  PASS: Verified {len(lb_code)} distinct permutations in S_7 with min Hamming distance = {min_d}.", flush=True)

    print("\n=== [2] VERIFYING ALL CLASSIFIED (6, 5)-CODES (SIZES 18, 17, 16) ===", flush=True)
    c18 = load_codes("all_m65_18.txt", 18)
    c17 = load_codes("all_m65_17.txt", 17)
    c16 = load_codes("all_m65_16.txt", 16)
    assert len(c18) == 12 and len(c17) == 229 and len(c16) == 6431
    for C in c18: verify_code_s6(C)
    for C in c17: verify_code_s6(C)
    for C in c16: verify_code_s6(C)
    for idx, C in enumerate(c18):
        for z in range(N6):
            assert any(DIST6[z][x] < 5 for x in C), f"18-code #{idx} extends!"
    set18_inv = {canonical_s6(C, True) for C in c18}
    set17_inv = {canonical_s6(C, True) for C in c17}
    set16_inv = {canonical_s6(C, True) for C in c16}
    assert len(set18_inv) == 7 and len(set17_inv) == 117 and len(set16_inv) == 3238
    print(f"  PASS: Size 18: {len(c18)} (S_6xS_6), {len(set18_inv)} (with inv), 0 extend to 19 => M(6,5)=18.", flush=True)
    print(f"  PASS: Size 17: {len(c17)} (S_6xS_6), {len(set17_inv)} (with inv).", flush=True)
    print(f"  PASS: Size 16: {len(c16)} (S_6xS_6), {len(set16_inv)} (with inv).", flush=True)

    print("\n=== [3] CROSS-LEVEL SUBSET COMPLETENESS (18 -> 17 -> 16) ===", flush=True)
    set17_noinv = {canonical_s6(C, False) for C in c17}
    set16_noinv = {canonical_s6(C, False) for C in c16}
    assert len(set17_noinv) == 229 and len(set16_noinv) == 6431
    for C in c18:
        for i in range(18):
            assert canonical_s6(C[:i] + C[i+1:], False) in set17_noinv
    print("  PASS: All 216 size-17 subsets of all 12 size-18 codes appear in all_m65_17.txt!", flush=True)
    for C in c17:
        for i in range(17):
            assert canonical_s6(C[:i] + C[i+1:], False) in set16_noinv
    print("  PASS: All 3893 size-16 subsets of all 229 size-17 codes appear in all_m65_16.txt!", flush=True)

    print("\n=== [4] INDEPENDENT PURE-PYTHON EXACT CLIQUE CROSS-CHECK ===", flush=True)
    Cv = [[] for _ in range(7)]
    for p in itertools.permutations(range(7)):
        if p[0] >= 1:
            Cv[p[0]].append(p)

    def build_U(code_s6):
        A = [(0,) + tuple(x + 1 for x in P6[id_]) for id_ in code_s6]
        U = [None]
        for v in range(1, 7):
            U.append([q for q in Cv[v] if all(sum(1 for k in range(7) if q[k] == a[k]) <= 2 for a in A)])
        return U

    expected_18 = [
        [14,13,13,14,13,14], [13,13,13,13,13,13], [13,14,13,13,13,13], [13,13,13,13,13,14],
        [13,13,13,13,13,13], [13,13,13,13,13,13], [15,15,15,15,15,15], [15,13,13,15,13,13],
        [13,13,13,13,13,13], [13,13,16,13,13,13], [16,16,16,16,16,16], [18,18,18,18,18,18],
    ]
    for ci, C in enumerate(c18):
        U = build_U(C)
        oms = [py_exact_omega(U[v]) for v in range(1, 7)]
        assert oms == expected_18[ci], f"18-code #{ci} mismatch: py={oms} vs C++={expected_18[ci]}"
    print("  PASS: All 12 size-18 codes (72 slices) MATCH pure-Python exact clique 100%!", flush=True)

    hard_ids = [int(line.strip()) for line in open(os.path.join(BASE, "hard_m65_16_inv.txt")) if line.strip()]
    hard_set = set(hard_ids)
    assert len(hard_ids) == 31
    seen_inv = set()
    inv_rep_ids = []
    for i, C in enumerate(c16):
        k = canonical_s6(C, True)
        if k not in seen_inv:
            seen_inv.add(k)
            inv_rep_ids.append(i)
    assert len(inv_rep_ids) == 3238
    rng = random.Random(20261229)
    sample_ids = rng.sample([i for i in inv_rep_ids if i not in hard_set], 5)
    for ci in sample_ids:
        U = build_U(c16[ci])
        ord_v = sorted(range(1, 7), key=lambda v: len(U[v]))
        ubs = [min(16, py_exact_omega(U[v], init_lb=15)) for v in ord_v]
        tot = 16 + sum(ubs)
        for idx_s, v in enumerate(ord_v):
            if tot <= 105:
                break
            if ubs[idx_s] == 15:
                w = py_exact_omega(U[v], init_lb=14)
                if w <= 14:
                    tot -= (ubs[idx_s] - w)
                    ubs[idx_s] = w
        assert tot <= 105, f"Non-hard 16-code #{ci} has py_exact sum {tot} > 105! ubs={ubs}"
    print("  PASS: 5 randomly sampled non-hard size-16 codes (30 slices) all independently verified <= 105!", flush=True)

    print("\n=== [5] INDEPENDENT OR-TOOLS CP-SAT CROSS-CHECK (7 KEY SLICES) ===", flush=True)
    if not HAS_ORTOOLS:
        print("  SKIP: ortools is not installed (pip install ortools to enable CP-SAT cross-check).", flush=True)
    else:
        cpsat_targets = [
            ("18-code #0", c18[0], 1, 14),
            ("18-code #6", c18[6], 1, 15),
            ("18-code #10", c18[10], 1, 16),
            ("18-code #11", c18[11], 1, 18),
            ("16-code #5454", c16[5454], 1, 16),
            ("16-code #5986", c16[5986], 1, 16),
            ("16-code #5992", c16[5992], 1, 16),
        ]
        for label, code, v, exp_w in cpsat_targets:
            U = build_U(code)
            w = min(18 if len(code) == 18 else 16, cpsat_max_clique(U[v]))
            assert w == exp_w, f"CP-SAT mismatch on {label} v={v}: got {w}, expected {exp_w}"
            print(f"  PASS: {label:14s} (v={v}, |U|={len(U[v])}): CP-SAT exact omega = {w}", flush=True)

    print(f"\nCATALOG CONSISTENCY & SAMPLED INDEPENDENT CROSS-CHECK SUITE PASSED in {time.time() - t0:.1f}s!", flush=True)
    print("  Checked: 78-codeword lower bound, all S_6 catalog invariants & 18->17->16 subsets,", flush=True)
    print("           100% of size-18 single-slice omegas (72 slices), 5/3207 sampled non-hard size-16 codes,", flush=True)
    print("           and 7 CP-SAT slices (" + ("executed" if HAS_ORTOOLS else "skipped: ortools not installed") + ").", flush=True)
    print("  Note: Full 3,479-case zero-search verification is performed by certificates/verify_full_cert", flush=True)
    print("        (and complete S_6 classification verification by certificates/verify_s6_cert).", flush=True)

if __name__ == "__main__":
    main()
