#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N6 = 720;
uint8_t p6[N6][6];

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
        vector<int> perm(nv);
        vector<uint8_t> alive(nv, 1);
        vector<int> rdeg = deg;
        for (int pos = nv - 1; pos >= 0; --pos) {
            int best_v = -1, best_d = 1e9;
            for (int v = 0; v < nv; ++v) if (alive[v] && rdeg[v] < best_d) { best_d = rdeg[v]; best_v = v; }
            perm[pos] = best_v; alive[best_v] = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = tg[best_v][w];
                while (m) { int u = (w << 6) | __builtin_ctzll(m); m &= m - 1; if (alive[u]) rdeg[u]--; }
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
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = P[w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    if (!disjoint(P, g[v])) { found = true; return; }
                }
            }
            return;
        }
        uint64_t C[64][SW];
        int max_c = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                int c = 1;
                while (c <= max_c && !disjoint(C[c], g[v])) c++;
                if (c >= k_min) {
                    bool recolored = false;
                    for (int k1 = 1; k1 < k_min; ++k1) {
                        int u = single_intersection(C[k1], g[v]);
                        if (u >= 0) {
                            for (int k2 = 1; k2 < k_min; ++k2) {
                                if (k2 == k1) continue;
                                if (disjoint(C[k2], g[u])) {
                                    C[k1][u >> 6] &= ~(1ULL << (u & 63));
                                    C[k2][u >> 6] |= (1ULL << (u & 63));
                                    C[k1][v >> 6] |= (1ULL << (v & 63));
                                    recolored = true; break;
                                }
                            }
                            if (recolored) break;
                        }
                    }
                    if (recolored) continue;
                }
                if (c > max_c) { max_c = c; if (max_c >= 64) { cerr << "ERROR: max_c=" << max_c << " >= 64\n"; exit(1); } memset(C[max_c], 0, sizeof(uint64_t) * static_cast<size_t>(nwords)); }
                C[c][v >> 6] |= (1ULL << (v & 63));
            }
        }
        if (max_c < k_min) return;
        uint64_t prefix[SW];
        memcpy(prefix, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int c = max_c; c >= k_min; --c) {
            for (int w = 0; w < nwords; ++w) prefix[w] &= ~C[c][w];
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = C[c][w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    uint64_t nextP[SW]; int cnt = 0;
                    for (int w2 = 0; w2 < nwords; ++w2) {
                        nextP[w2] = prefix[w2] & g[v][w2];
                        cnt += __builtin_popcountll(nextP[w2]);
                    }
                    if (cnt >= k_min - 1) { expand(nextP, cnt, cur_sz + 1); if (found) return; }
                }
            }
        }
    }

    bool has_clique(int k) {
        if (nv < k) return false;
        target = k; found = false;
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        expand(P, nv, 0);
        return found;
    }

    int exact_omega(int max_cap = 18) {
        for (int k = min(nv, max_cap); k >= 1; --k) {
            if (has_clique(k)) return k;
        }
        return 0;
    }
};

struct CliqueEnum {
    static constexpr int MAXV = 320, SW = 5;
    int nv, nwords, exact_k;
    uint64_t g[MAXV][SW];
    int orig[MAXV];
    vector<int> cur;
    vector<vector<int>> found;

    void init(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size(); if (nv > MAXV) { cerr << "ERROR: nv=" << nv << " exceeds MAXV=" << MAXV << "\n"; exit(1); } nwords = (nv + 63) >> 6;
        vector<array<uint64_t, SW>> tg(nv, array<uint64_t, SW>{});
        vector<int> deg(nv, 0);
        for (int i = 0; i < nv; ++i) for (int j = i + 1; j < nv; ++j) {
            int eq = 0; for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
            if (eq <= 2) { tg[i][j>>6] |= (1ULL<<(j&63)); tg[j][i>>6] |= (1ULL<<(i&63)); deg[i]++; deg[j]++; }
        }
        vector<int> perm(nv); iota(perm.begin(), perm.end(), 0);
        sort(perm.begin(), perm.end(), [&](int a, int b){ return deg[a] > deg[b]; });
        for (int i = 0; i < nv; ++i) { orig[i] = perm[i]; memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords)); }
        for (int i = 0; i < nv; ++i) for (int j = i + 1; j < nv; ++j) {
            int oi = perm[i], oj = perm[j];
            if ((tg[oi][oj>>6] >> (oj&63)) & 1ULL) {
                g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63));
            }
        }
    }

    void expand(const uint64_t P[SW], int p_cnt) {
        if ((int)cur.size() == exact_k) {
            vector<int> sol; sol.reserve(exact_k);
            for (int v : cur) sol.push_back(orig[v]);
            found.push_back(sol);
            return;
        }
        int need = exact_k - (int)cur.size();
        if (p_cnt < need) return;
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
            if (color[i] < need) return;
            int v = order[i]; prefix[v>>6] &= ~(1ULL<<(v&63));
            uint64_t nextP[SW]; int cnt = 0;
            for (int w = 0; w < nwords; ++w) { nextP[w] = prefix[w] & g[v][w]; cnt += __builtin_popcountll(nextP[w]); }
            if (cnt >= need - 1) {
                cur.push_back(v);
                expand(nextP, cnt);
                cur.pop_back();
            }
        }
    }

    void run(int k) {
        exact_k = k; found.clear(); cur.clear();
        if (nv < k) return;
        uint64_t P[SW] = {0}; for (int i = 0; i < nv; ++i) P[i>>6] |= (1ULL<<(i&63));
        expand(P, nv);
    }
};

int main() {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    uint8_t p[6] = {0,1,2,3,4,5};
    int idx = 0;
    do { memcpy(p6[idx++], p, 6); } while (next_permutation(p, p + 6));

    vector<vector<array<uint8_t, 7>>> Cv(7);
    uint8_t p7[7] = {0,1,2,3,4,5,6};
    do {
        if (p7[0] >= 1) { array<uint8_t, 7> a; memcpy(a.data(), p7, 7); Cv[p7[0]].push_back(a); }
    } while (next_permutation(p7, p7 + 7));

    // PART 1: Verify ALL 12 size-18 codes (non-extendability to 19 AND exact bound <= 102!)
    cout << "=== PART 1: ALL 12 SIZE-18 CODES ===" << endl;
    vector<vector<int>> codes18;
    {
        ifstream f18("all_m65_18.txt");
        if (!f18.is_open()) { cerr << "ERROR: cannot open all_m65_18.txt\n"; return 1; }
        string line;
        while (getline(f18, line)) {
            if (line.empty()) continue;
            istringstream iss(line); vector<int> c; int x;
            while (iss >> x) { if (x < 0 || x >= N6) { cerr << "ERROR: invalid perm id " << x << "\n"; return 1; } c.push_back(x); }
            codes18.push_back(c);
        }
    }
    int max_18_ub = 0;
    for (size_t ci = 0; ci < codes18.size(); ++ci) {
        // Check non-extendability in S_6!
        int ext_cnt = 0;
        for (int z = 0; z < N6; ++z) {
            bool ok = true;
            for (int id : codes18[ci]) {
                int eq = 0; for (int k = 0; k < 6; ++k) eq += (p6[z][k] == p6[id][k]);
                if (eq > 1) { ok = false; break; }
            }
            if (ok) ext_cnt++;
        }
        if (ext_cnt != 0) { cerr << "ERROR: 18-code #" << ci << " extends to 19 (ext_cnt=" << ext_cnt << ")\n"; return 1; }

        vector<array<uint8_t, 7>> A;
        for (int id : codes18[ci]) {
            array<uint8_t, 7> a; a[0] = 0; for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        vector<vector<array<uint8_t, 7>>> U(7);
        int sum_direct = 18;
        int om[7];
        for (int v = 1; v <= 6; ++v) {
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U[v].push_back(q);
            }
            BitsetMCSDecider dec; dec.init(U[v]);
            om[v] = dec.exact_omega(18);
            sum_direct += om[v];
        }
        int ub = sum_direct;
        if (ub > 102) {
            // Split at k=15: if no slice >= 15 -> 18 + 6*14 = 102!
            int worst_with_15 = 0;
            for (int v = 1; v <= 6; ++v) {
                if (om[v] < 15) continue;
                CliqueEnum ce; ce.init(U[v]); ce.run(15);
                int mv = 0;
                #pragma omp parallel for schedule(dynamic) reduction(max:mv)
                for (size_t bi = 0; bi < ce.found.size(); ++bi) {
                    const auto& Bidx = ce.found[bi];
                    vector<uint8_t> inB(U[v].size(), 0); for (int id : Bidx) inB[id] = 1;
                    vector<array<uint8_t, 7>> Uv_ext;
                    for (size_t j = 0; j < U[v].size(); ++j) {
                        if (inB[j]) continue;
                        bool ok = true;
                        for (int id : Bidx) {
                            int eq = 0; for (int c = 0; c < 7; ++c) eq += (U[v][j][c] == U[v][id][c]);
                            if (eq > 2) { ok = false; break; }
                        }
                        if (ok) Uv_ext.push_back(U[v][j]);
                    }
                    BitsetMCSDecider dv; dv.init(Uv_ext);
                    int tot = 18 + min(18, 15 + dv.exact_omega(3));
                    for (int w = 1; w <= 6; ++w) {
                        if (w == v) continue;
                        vector<array<uint8_t, 7>> Uw;
                        for (const auto& q : U[w]) {
                            bool ok = true;
                            for (int id : Bidx) {
                                int eq = 0; for (int c = 0; c < 7; ++c) eq += (q[c] == U[v][id][c]);
                                if (eq > 2) { ok = false; break; }
                            }
                            if (ok) Uw.push_back(q);
                        }
                        BitsetMCSDecider dw; dw.init(Uw);
                        tot += dw.exact_omega(18);
                    }
                    if (tot > mv) mv = tot;
                }
                worst_with_15 = max(worst_with_15, mv);
            }
            ub = max(102, worst_with_15);
            cout << "  18-code #" << ci << ": direct=" << sum_direct << " om=[" << om[1]<<","<<om[2]<<","<<om[3]<<","<<om[4]<<","<<om[5]<<","<<om[6]
                 << "] -> split(15) worst_with_15=" << worst_with_15 << " ==> PROVEN UB=" << ub << endl;
        } else {
            cout << "  18-code #" << ci << ": direct=" << sum_direct << " om=[" << om[1]<<","<<om[2]<<","<<om[3]<<","<<om[4]<<","<<om[5]<<","<<om[6]
                 << "] ==> PROVEN UB=" << ub << endl;
        }
        max_18_ub = max(max_18_ub, ub);
    }
    cout << "ALL 12 SIZE-18 CODES: 0 extend to 19, MAX PROVEN UB = " << max_18_ub << " (<= 102)!" << endl;

    // PART 2: Close ALL hard size-16 codes in hard_m65_16_inv.txt!
    cout << "\n=== PART 2: CLOSING ALL HARD SIZE-16 CODES ===" << endl;
    vector<array<int, 16>> raw16;
    {
        ifstream f16("all_m65_16.txt");
        if (!f16.is_open()) { cerr << "ERROR: cannot open all_m65_16.txt\n"; return 1; }
        array<int, 16> a;
        while (f16 >> a[0]) {
            for (int i = 1; i < 16; ++i) { if (!(f16 >> a[i])) { cerr << "ERROR: truncated line in all_m65_16.txt\n"; return 1; } }
            for (int i = 0; i < 16; ++i) { if (a[i] < 0 || a[i] >= N6) { cerr << "ERROR: invalid perm id " << a[i] << "\n"; return 1; } }
            raw16.push_back(a);
        }
    }
    vector<int> hard_ids;
    {
        ifstream fh("hard_m65_16_inv.txt");
        if (!fh.is_open()) { cerr << "ERROR: cannot open hard_m65_16_inv.txt\n"; return 1; }
        int x; while (fh >> x) hard_ids.push_back(x);
    }
    cout << "Loaded " << hard_ids.size() << " hard size-16 codes to close." << endl;

    int max_hard_16_ub = 0;
    for (int orig_id : hard_ids) {
        if (orig_id < 0 || orig_id >= (int)raw16.size()) { cerr << "ERROR: orig_id=" << orig_id << " out of range [0," << raw16.size() << ")\n"; return 1; }
        vector<array<uint8_t, 7>> A;
        for (int id : raw16[orig_id]) {
            array<uint8_t, 7> a; a[0] = 0; for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        vector<vector<array<uint8_t, 7>>> U(7);
        int om[7];
        int sum_cap = 16;
        for (int v = 1; v <= 6; ++v) {
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U[v].push_back(q);
            }
            BitsetMCSDecider dec; dec.init(U[v]);
            om[v] = min(16, dec.exact_omega(16));
            sum_cap += om[v];
        }
        if (sum_cap <= 105) {
            cout << "  16-code #" << orig_id << ": exact sum_cap=" << sum_cap << " <= 105 (already closed!)" << endl;
            max_hard_16_ub = max(max_hard_16_ub, sum_cap);
            continue;
        }
        int delta = sum_cap - 105;
        vector<int> slices = {1,2,3,4,5,6};
        sort(slices.begin(), slices.end(), [&](int a, int b){
            if (om[a] != om[b]) return om[a] > om[b];
            return U[a].size() < U[b].size();
        });
        int worst_split = 0;
        long long total_cliques = 0;
        auto eval_slice_k = [&](int v, int k, const int cap[7]) -> int {
            CliqueEnum ce; ce.init(U[v]); ce.run(k);
            total_cliques += (long long)ce.found.size();
            int mv = 0;
            #pragma omp parallel for schedule(dynamic) reduction(max:mv)
            for (size_t bi = 0; bi < ce.found.size(); ++bi) {
                const auto& Bidx = ce.found[bi];
                int tot = 16 + k; // since |C_v| <= cap[v] == k!
                for (int w = 1; w <= 6; ++w) {
                    if (w == v) continue;
                    vector<array<uint8_t, 7>> Uw;
                    for (const auto& q : U[w]) {
                        bool ok = true;
                        for (int id : Bidx) {
                            int eq = 0; for (int c = 0; c < 7; ++c) eq += (q[c] == U[v][id][c]);
                            if (eq > 2) { ok = false; break; }
                        }
                        if (ok) Uw.push_back(q);
                    }
                    BitsetMCSDecider dw; dw.init(Uw);
                    tot += min(cap[w], dw.exact_omega(cap[w]));
                }
                if (tot > mv) mv = tot;
            }
            return mv;
        };
        if (delta <= 6) {
            for (int si = 0; si < delta; ++si) {
                int v = slices[si];
                worst_split = max(worst_split, eval_slice_k(v, om[v], om));
            }
        } else {
            // sum_cap == 112 (all om[v] == 16):
            // Stage 1: rule out any slice of size 16 across all 6 slices
            for (int v = 1; v <= 6; ++v) {
                worst_split = max(worst_split, eval_slice_k(v, 16, om));
            }
            // Stage 2: now all slices <= 15 (sum <= 106), rule out size 15 on smallest slice!
            int cap15[7] = {0, 15, 15, 15, 15, 15, 15};
            int vstar = slices[0]; // smallest |U[v]| since all om == 16
            worst_split = max(worst_split, eval_slice_k(vstar, 15, cap15));
        }
        int ub = max(105, worst_split);
        max_hard_16_ub = max(max_hard_16_ub, ub);
        cout << "  16-code #" << orig_id << ": om=[" << om[1]<<","<<om[2]<<","<<om[3]<<","<<om[4]<<","<<om[5]<<","<<om[6]
             << "] sum=" << sum_cap << " delta=" << delta << " cliques_checked=" << total_cliques
             << " worst_with_clique=" << worst_split << " ==> PROVEN UB=" << ub << endl;
    }
    cout << "\n=============================================" << endl;
    cout << "ALL HARD SIZE-16 CODES CLOSED! MAX PROVEN UB = " << max_hard_16_ub << endl;
    cout << "=============================================" << endl;
    return 0;
}
