#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N6 = 720;
uint8_t p6[N6][6];
int ctype_mat[N6][N6];
int rep_c[6];
vector<int> stab_c[6];
int conj_to_rep[N6];
int mul_s6[N6][N6];
int inv_s6[N6];

int cycle_type_id6(const uint8_t a[6], const uint8_t b[6]) {
    uint8_t inva[6], p[6];
    for (int i = 0; i < 6; ++i) inva[a[i]] = static_cast<uint8_t>(i);
    for (int i = 0; i < 6; ++i) p[i] = inva[b[i]];
    bool vis[6] = {false};
    int cyc[6], nc = 0;
    for (int i = 0; i < 6; ++i) if (!vis[i]) {
        int len = 0, j = i;
        while (!vis[j]) { vis[j] = true; j = p[j]; len++; }
        cyc[nc++] = len;
    }
    for (int i = 1; i < nc; ++i) { int v = cyc[i], j = i; while (j > 0 && cyc[j - 1] < v) { cyc[j] = cyc[j - 1]; --j; } cyc[j] = v; }
    if (nc == 3 && cyc[0] == 2 && cyc[1] == 2 && cyc[2] == 2) return 0;
    if (nc == 2 && cyc[0] == 3 && cyc[1] == 3) return 1;
    if (nc == 2 && cyc[0] == 4 && cyc[1] == 2) return 2;
    if (nc == 1 && cyc[0] == 6) return 3;
    if (nc == 3 && cyc[0] == 3 && cyc[1] == 2 && cyc[2] == 1) return 4;
    if (nc == 2 && cyc[0] == 5 && cyc[1] == 1) return 5;
    return -1;
}

int lookup_p6(const uint8_t q[6]) {
    static constexpr int fact[6] = {120, 24, 6, 2, 1, 1};
    int code = 0;
    for (int i = 0; i < 6; ++i) {
        int cnt = 0;
        for (int j = i + 1; j < 6; ++j) if (q[j] < q[i]) cnt++;
        code += cnt * fact[i];
    }
    return code;
}

void init_s6() {
    uint8_t p[6] = {0,1,2,3,4,5};
    int idx = 0;
    do { memcpy(p6[idx++], p, 6); } while (next_permutation(p, p + 6));
    for (int i = 0; i < N6; ++i) {
        uint8_t ip[6];
        for (int k = 0; k < 6; ++k) ip[p6[i][k]] = static_cast<uint8_t>(k);
        inv_s6[i] = lookup_p6(ip);
        for (int j = 0; j < N6; ++j) {
            uint8_t prod[6];
            for (int k = 0; k < 6; ++k) prod[k] = p6[i][p6[j][k]];
            mul_s6[i][j] = lookup_p6(prod);
            ctype_mat[i][j] = (i == j) ? -1 : cycle_type_id6(p6[i], p6[j]);
        }
    }
    for (int c = 0; c < 6; ++c) {
        rep_c[c] = -1;
        for (int i = 1; i < N6; ++i) if (ctype_mat[0][i] == c) { rep_c[c] = i; break; }
        for (int g = 0; g < N6; ++g) {
            if (mul_s6[mul_s6[g][rep_c[c]]][inv_s6[g]] == rep_c[c]) stab_c[c].push_back(g);
        }
    }
    fill(conj_to_rep, conj_to_rep + N6, -1);
    for (int z = 1; z < N6; ++z) {
        int c = ctype_mat[0][z];
        if (c < 0) continue;
        for (int g = 0; g < N6; ++g) {
            if (mul_s6[mul_s6[g][z]][inv_s6[g]] == rep_c[c]) { conj_to_rep[z] = g; break; }
        }
        if (conj_to_rep[z] == -1) { cerr << "ERROR: conj_to_rep missing for z=" << z << "\n"; exit(1); }
    }
}

array<int, 16> canonical_16_noinv(const array<int, 16>& C) {
    int cmin = 99;
    array<int, 6> sig[16];
    for (int i = 0; i < 16; ++i) sig[i].fill(0);
    for (int i = 0; i < 16; ++i) {
        for (int j = i + 1; j < 16; ++j) {
            int ct = ctype_mat[C[i]][C[j]];
            if (ct < cmin) cmin = ct;
            sig[i][ct]++; sig[j][ct]++;
        }
    }
    pair<array<int,6>, array<int,6>> best_pair_sig;
    bool has_sig = false;
    vector<pair<int,int>> cand_pairs;
    for (int i = 0; i < 16; ++i) {
        for (int j = 0; j < 16; ++j) {
            if (i == j || ctype_mat[C[i]][C[j]] != cmin) continue;
            auto ps = make_pair(sig[i], sig[j]);
            if (!has_sig || ps < best_pair_sig) {
                has_sig = true; best_pair_sig = ps;
                cand_pairs.clear(); cand_pairs.push_back({i, j});
            } else if (ps == best_pair_sig) {
                cand_pairs.push_back({i, j});
            }
        }
    }
    array<int, 16> best; best[0] = 9999;
    array<int, 16> cur;
    int shifted[16], base[16];
    for (auto [xi, yi] : cand_pairs) {
        int ix = inv_s6[C[xi]];
        for (int k = 0; k < 16; ++k) shifted[k] = mul_s6[ix][C[k]];
        int h0 = conj_to_rep[shifted[yi]], ih0 = inv_s6[h0];
        for (int k = 0; k < 16; ++k) base[k] = mul_s6[mul_s6[h0][shifted[k]]][ih0];
        for (int s : stab_c[cmin]) {
            int is = inv_s6[s];
            for (int k = 0; k < 16; ++k) cur[k] = mul_s6[mul_s6[s][base[k]]][is];
            sort(cur.begin(), cur.end());
            if (best[0] == 9999 || cur < best) best = cur;
        }
    }
    return best;
}

array<int, 16> canonical_16_with_inv(const array<int, 16>& C) {
    array<int, 16> invC;
    for (int i = 0; i < 16; ++i) invC[i] = inv_s6[C[i]];
    auto c1 = canonical_16_noinv(C);
    auto c2 = canonical_16_noinv(invC);
    return min(c1, c2);
}

// Ultra-fast Bitset MCS (Tomita Re-NUMBER) Decision Solver!
// Returns true iff graph U contains a clique of size >= target_k.
struct BitsetMCSDecider {
    static constexpr int MAXV = 320;
    static constexpr int SW = 5;
    int nv, nwords, target;
    uint64_t g[MAXV][SW];
    bool found;

    void init(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size();
        if (nv > MAXV) { cerr << "ERROR: nv=" << nv << " exceeds MAXV=" << MAXV << "\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        vector<array<uint64_t, SW>> tg(nv, array<uint64_t, SW>{});
        vector<int> deg(nv, 0);
        for (int i = 0; i < nv; ++i) {
            for (int j = i + 1; j < nv; ++j) {
                int eq = 0;
                for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
                if (eq <= 2) {
                    tg[i][j >> 6] |= (1ULL << (j & 63));
                    tg[j][i >> 6] |= (1ULL << (i & 63));
                    deg[i]++; deg[j]++;
                }
            }
        }
        // MCS degeneracy initial ordering (Tomita 2010):
        // Repeatedly select min-degree vertex (tie-break by min neighbor-degree sum) and put at back!
        vector<int> perm(nv);
        vector<uint8_t> alive(nv, 1);
        vector<int> rdeg = deg;
        for (int pos = nv - 1; pos >= 0; --pos) {
            int best_v = -1, best_d = 1e9, best_ex = 1e9;
            for (int v = 0; v < nv; ++v) {
                if (!alive[v]) continue;
                if (rdeg[v] < best_d) {
                    best_d = rdeg[v];
                    best_v = v;
                    best_ex = -1;
                } else if (rdeg[v] == best_d) {
                    // compute ex-deg lazily
                    if (best_ex == -1) {
                        best_ex = 0;
                        for (int w = 0; w < nwords; ++w) {
                            uint64_t m = tg[best_v][w];
                            while (m) {
                                int u = (w << 6) | __builtin_ctzll(m);
                                m &= m - 1;
                                if (alive[u]) best_ex += rdeg[u];
                            }
                        }
                    }
                    int ex = 0;
                    for (int w = 0; w < nwords; ++w) {
                        uint64_t m = tg[v][w];
                        while (m) {
                            int u = (w << 6) | __builtin_ctzll(m);
                            m &= m - 1;
                            if (alive[u]) ex += rdeg[u];
                        }
                    }
                    if (ex < best_ex) { best_ex = ex; best_v = v; }
                }
            }
            perm[pos] = best_v;
            alive[best_v] = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = tg[best_v][w];
                while (m) {
                    int u = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (alive[u]) rdeg[u]--;
                }
            }
        }
        for (int i = 0; i < nv; ++i) memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = 0; i < nv; ++i) {
            int oi = perm[i];
            for (int j = i + 1; j < nv; ++j) {
                int oj = perm[j];
                if ((tg[oi][oj >> 6] >> (oj & 63)) & 1ULL) {
                    g[i][j >> 6] |= (1ULL << (j & 63));
                    g[j][i >> 6] |= (1ULL << (i & 63));
                }
            }
        }
    }

    inline bool disjoint(const uint64_t a[SW], const uint64_t b[SW]) const {
        for (int w = 0; w < nwords; ++w) if (a[w] & b[w]) return false;
        return true;
    }

    // Returns single neighbor index if |(a & b)| == 1, else -1
    inline int single_intersection(const uint64_t a[SW], const uint64_t b[SW]) const {
        int found_v = -1;
        for (int w = 0; w < nwords; ++w) {
            uint64_t x = a[w] & b[w];
            if (x) {
                if (found_v != -1 || (x & (x - 1))) return -1;
                found_v = (w << 6) | __builtin_ctzll(x);
            }
        }
        return found_v;
    }

    void expand(const uint64_t P[SW], int p_cnt, int cur_sz) {
        if (found) return;
        int k_min = target - cur_sz;
        if (k_min <= 0) { found = true; return; }
        if (p_cnt < k_min) return;
        if (k_min == 1) { found = true; return; }
        if (k_min == 2) {
            // Check if P has any edge
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = P[w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (!disjoint(P, g[v])) { found = true; return; }
                }
            }
            return;
        }

        // Sequential coloring with Tomita Re-NUMBER for colors >= k_min!
        uint64_t C[64][SW];
        int max_c = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                int c = 1;
                while (c <= max_c && !disjoint(C[c], g[v])) c++;
                if (c >= k_min) {
                    // Attempt Re-NUMBER into colors 1..k_min-1!
                    bool recolored = false;
                    for (int k1 = 1; k1 < k_min; ++k1) {
                        int u = single_intersection(C[k1], g[v]);
                        if (u >= 0) {
                            for (int k2 = 1; k2 < k_min; ++k2) {
                                if (k2 == k1) continue;
                                if (disjoint(C[k2], g[u])) {
                                    // Move u from C[k1] to C[k2], put v in C[k1]!
                                    C[k1][u >> 6] &= ~(1ULL << (u & 63));
                                    C[k2][u >> 6] |= (1ULL << (u & 63));
                                    C[k1][v >> 6] |= (1ULL << (v & 63));
                                    recolored = true;
                                    break;
                                }
                            }
                            if (recolored) break;
                        }
                    }
                    if (recolored) continue;
                }
                if (c > max_c) {
                    max_c = c;
                    if (max_c >= 64) { cerr << "ERROR: max_c=" << max_c << " >= 64\n"; exit(1); }
                    memset(C[max_c], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
                }
                C[c][v >> 6] |= (1ULL << (v & 63));
            }
        }

        if (max_c < k_min) return;

        // prefix holds union of C[1..c-1] (since C[c] is an independent set!)
        uint64_t prefix[SW];
        memcpy(prefix, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int c = max_c; c >= k_min; --c) {
            for (int w = 0; w < nwords; ++w) prefix[w] &= ~C[c][w];
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = C[c][w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    uint64_t nextP[SW];
                    int cnt = 0;
                    for (int w2 = 0; w2 < nwords; ++w2) {
                        nextP[w2] = prefix[w2] & g[v][w2];
                        cnt += __builtin_popcountll(nextP[w2]);
                    }
                    if (cnt >= k_min - 1) {
                        expand(nextP, cnt, cur_sz + 1);
                        if (found) return;
                    }
                }
            }
        }
    }

    bool has_clique(int k) {
        if (nv < k) return false;
        target = k;
        found = false;
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        expand(P, nv, 0);
        return found;
    }
};

// Reference naive BBMC for differential self-test
struct RefBBMC {
    static constexpr int MAXV = 320, SW = 5;
    int nv, nwords, target; uint64_t g[MAXV][SW]; bool found;
    void init(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size();
        if (nv > MAXV) { cerr << "ERROR: nv=" << nv << " exceeds MAXV=" << MAXV << "\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = 0; i < nv; ++i) for (int j = i + 1; j < nv; ++j) {
            int eq = 0; for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
            if (eq <= 2) { g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63)); }
        }
    }
    void expand(const uint64_t P[SW], int p_cnt, int cur_sz) {
        if (found || cur_sz + p_cnt < target) return;
        if (cur_sz == target) { found = true; return; }
        uint64_t rem[SW]; memcpy(rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        int order[MAXV], color[MAXV], k = 0, col = 0;
        while (k < p_cnt) {
            col++; uint64_t avail[SW]; memcpy(avail, rem, sizeof(uint64_t) * static_cast<size_t>(nwords));
            for (int w = 0; w < nwords; ++w) {
                uint64_t a = avail[w];
                while (a) {
                    int bit = __builtin_ctzll(a), v = (w<<6)|bit;
                    order[k] = v; color[k] = col; k++;
                    uint64_t mask = ~(1ULL<<bit); rem[w] &= mask; a &= mask; avail[w] &= mask;
                    for (int w2 = w; w2 < nwords; ++w2) avail[w2] &= ~g[v][w2];
                    a &= avail[w];
                }
            }
        }
        uint64_t prefix[SW]; memcpy(prefix, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = p_cnt - 1; i >= 0; --i) {
            if (cur_sz + color[i] < target) return;
            int v = order[i]; prefix[v>>6] &= ~(1ULL<<(v&63));
            uint64_t nextP[SW]; int cnt = 0;
            for (int w = 0; w < nwords; ++w) { nextP[w] = prefix[w] & g[v][w]; cnt += __builtin_popcountll(nextP[w]); }
            if (cur_sz + 1 + cnt >= target) { expand(nextP, cnt, cur_sz + 1); if (found) return; }
        }
    }
    bool has_clique(int k) {
        if (nv < k) return false;
        target = k;
        found = false;
        uint64_t P[SW] = {0}; for (int i = 0; i < nv; ++i) P[i>>6] |= (1ULL<<(i&63));
        expand(P, nv, 0); return found;
    }
};

int main() {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    init_s6();

    vector<vector<array<uint8_t, 7>>> Cv(7);
    uint8_t p7[7] = {0,1,2,3,4,5,6};
    do {
        if (p7[0] >= 1) { array<uint8_t, 7> a; memcpy(a.data(), p7, 7); Cv[p7[0]].push_back(a); }
    } while (next_permutation(p7, p7 + 7));

    vector<array<int, 16>> raw16;
    ifstream fin("all_m65_16.txt");
    if (!fin.is_open()) { cerr << "ERROR: cannot open all_m65_16.txt\n"; return 1; }
    array<int, 16> arr;
    while (fin >> arr[0]) {
        for (int i = 1; i < 16; ++i) {
            if (!(fin >> arr[i])) { cerr << "ERROR: truncated line in all_m65_16.txt\n"; return 1; }
        }
        for (int i = 0; i < 16; ++i) {
            if (arr[i] < 0 || arr[i] >= N6) { cerr << "ERROR: invalid perm id " << arr[i] << "\n"; return 1; }
        }
        raw16.push_back(arr);
    }
    cout << "Loaded " << raw16.size() << " S_6xS_6 size-16 codes." << endl;

    // Reduce up to inversion (S_6 x S_6) rtimes C_2!
    set<array<int, 16>> uniq_inv;
    vector<pair<int, array<int, 16>>> codes16; // (orig_idx, code)
    for (size_t i = 0; i < raw16.size(); ++i) {
        auto can = canonical_16_with_inv(raw16[i]);
        if (uniq_inv.insert(can).second) {
            codes16.push_back({(int)i, raw16[i]});
        }
    }
    cout << "Reduced to " << codes16.size() << " unique size-16 codes up to (S_6 x S_6) rtimes C_2 (with inversion)." << endl;

    // Differential self-test on first 10 codes (60 slices) for k=15 and k=16!
    {
        double ts0 = omp_get_wtime();
        for (int ci = 0; ci < 10; ++ci) {
            vector<array<uint8_t, 7>> A;
            for (int id : codes16[ci].second) {
                array<uint8_t, 7> a; a[0] = 0;
                for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
                A.push_back(a);
            }
            for (int v = 1; v <= 6; ++v) {
                vector<array<uint8_t, 7>> U;
                for (const auto& q : Cv[v]) {
                    bool ok = true;
                    for (const auto& a : A) {
                        int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                        if (eq > 2) { ok = false; break; }
                    }
                    if (ok) U.push_back(q);
                }
                BitsetMCSDecider fast; fast.init(U);
                RefBBMC ref; ref.init(U);
                for (int k : {16, 15}) {
                    bool f = fast.has_clique(k);
                    bool r = ref.has_clique(k);
                    if (f != r) {
                        cerr << "MISMATCH ci=" << ci << " v=" << v << " k=" << k << " fast=" << f << " ref=" << r << endl;
                        return 1;
                    }
                }
            }
        }
        cout << "Differential self-test PASSED (120 exact checks in "
             << fixed << setprecision(2) << (omp_get_wtime() - ts0) << "s)!" << endl;
    }

    // Main exact bound run: prove 16 + sum_{v=1..6} ub_v <= 105!
    vector<int> hard_orig_ids;
    atomic<int> done_cnt(0);
    double t0 = omp_get_wtime();

    #pragma omp parallel for schedule(dynamic, 8)
    for (size_t ci = 0; ci < codes16.size(); ++ci) {
        vector<array<uint8_t, 7>> A;
        A.reserve(16);
        for (int id : codes16[ci].second) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }

        vector<vector<array<uint8_t, 7>>> U(6);
        for (int v = 1; v <= 6; ++v) {
            U[v-1].reserve(240);
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U[v-1].push_back(q);
            }
        }

        // Sort slices by |U| ascending!
        int ord[6] = {0,1,2,3,4,5};
        sort(ord, ord + 6, [&](int a, int b) { return U[a].size() < U[b].size(); });

        BitsetMCSDecider dec[6];
        for (int i = 0; i < 6; ++i) dec[i].init(U[ord[i]]);

        int ub[6] = {16, 16, 16, 16, 16, 16};
        int sum_ub = 16 + 6 * 16; // 112

        // Phase 1: check has_clique(16) on all 6 slices (fast!)
        for (int i = 0; i < 6; ++i) {
            if (!dec[i].has_clique(16)) {
                ub[i] = 15;
                sum_ub -= 1;
            }
        }
        // Phase 2: if sum_ub > 105, check has_clique(15) on slices with ub[i] == 15 (smallest first!)
        for (int i = 0; i < 6 && sum_ub > 105; ++i) {
            if (ub[i] == 15) {
                if (!dec[i].has_clique(15)) {
                    ub[i] = 14;
                    sum_ub -= 1;
                }
            }
        }
        // Phase 3: if still sum_ub > 105, check has_clique(14) on slices with ub[i] == 14 (smallest first!)
        for (int i = 0; i < 6 && sum_ub > 105; ++i) {
            if (ub[i] == 14) {
                if (!dec[i].has_clique(14)) {
                    ub[i] = 13;
                    sum_ub -= 1;
                }
            }
        }

        if (sum_ub > 105) {
            #pragma omp critical
            {
                hard_orig_ids.push_back(codes16[ci].first);
                if (hard_orig_ids.size() <= 50) {
                    cout << "  Hard 16-code (orig #" << codes16[ci].first << "): ubs=["
                         << ub[0] << "," << ub[1] << "," << ub[2] << ","
                         << ub[3] << "," << ub[4] << "," << ub[5] << "] sum=" << sum_ub << endl;
                }
            }
        }
        int d = ++done_cnt;
        if (d % 250 == 0 || d == (int)codes16.size()) {
            #pragma omp critical
            cout << "  [" << fixed << setprecision(1) << (omp_get_wtime() - t0) << "s] Evaluated "
                 << d << " / " << codes16.size() << " (hard > 105 so far: " << hard_orig_ids.size() << ")" << endl;
        }
    }
    sort(hard_orig_ids.begin(), hard_orig_ids.end());
    cout << "\n=============================================" << endl;
    cout << "ALL " << codes16.size() << " UNIQUE (up to inv) 16-CODES EVALUATED in "
         << fixed << setprecision(1) << (omp_get_wtime() - t0) << "s!" << endl;
    cout << "  Hard 16-codes with sum_ub > 105: " << hard_orig_ids.size() << endl;
    cout << "=============================================" << endl;
    ofstream fhard("hard_m65_16_inv.txt");
    if (!fhard.is_open()) { cerr << "ERROR: cannot open hard_m65_16_inv.txt for writing\n"; return 1; }
    for (int id : hard_orig_ids) fhard << id << "\n";
    return 0;
}
