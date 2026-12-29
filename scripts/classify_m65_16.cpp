#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N6 = 720;
uint8_t p6[N6][6];
int ctype_mat[N6][N6];
int rep_c[6];
vector<int> stab_c[6];
int conj_to_rep[N6]; // for any z with ctype(0, z) = c >= 0, an h in S_6 with h z h^{-1} = rep_c[c]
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

// Ultra-fast 100% EXACT canonical form under S_6 x S_6!
// Invariant: pick c_min = min_{i != j} ctype(C[i], C[j]).
// Among all ordered pairs (i, j) with ctype(C[i], C[j]) == c_min, keep only those with minimal (sig[i], sig[j]).
// Map C[i] -> 0, C[j] -> rep_c[c_min], and take lex-min over stab_c[c_min]!
array<int, 16> canonical_16(const int C[16]) {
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
    array<int, 16> best;
    best[0] = 9999;
    array<int, 16> cur;
    int shifted[16];
    for (auto [xi, yi] : cand_pairs) {
        int ix = inv_s6[C[xi]];
        for (int k = 0; k < 16; ++k) shifted[k] = mul_s6[ix][C[k]];
        int h0 = conj_to_rep[shifted[yi]];
        int base[16];
        int ih0 = inv_s6[h0];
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

struct CliqueEnum16 {
    int nv, nwords, exact_k;
    uint64_t g[550][10];
    int orig_id[550];
    int fixed0, fixed1, fixed2;
    vector<int> cur;
    set<array<int, 16>> local_unique;
    long long nodes, raw_found;

    void init(const vector<int>& verts, int min_ct, int f0, int f1, int f2) {
        fixed0 = f0; fixed1 = f1; fixed2 = f2;
        nv = (int)verts.size();
        if (nv > 550) { cerr << "ERROR: nv=" << nv << " exceeds 550\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) { orig_id[i] = verts[i]; memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords)); }
        for (int i = 0; i < nv; ++i) for (int j = i+1; j < nv; ++j)
            if (ctype_mat[orig_id[i]][orig_id[j]] >= min_ct) {
                g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63));
            }
    }

    void expand(const vector<int>& P) {
        nodes++;
        if ((int)cur.size() == exact_k) {
            raw_found++;
            int C[16];
            C[0] = fixed0; C[1] = fixed1; C[2] = fixed2;
            for (int i = 0; i < 13; ++i) C[3 + i] = orig_id[cur[i]];
            local_unique.insert(canonical_16(C));
            return;
        }
        int sz = (int)P.size();
        if ((int)cur.size() + sz < exact_k) return;
        int order[550], color[550];
        uint64_t rem[10] = {0};
        for (int v : P) rem[v>>6] |= (1ULL<<(v&63));
        int k = 0, col = 0;
        while (k < sz) {
            col++;
            uint64_t avail[10]; memcpy(avail, rem, sizeof(uint64_t) * static_cast<size_t>(nwords));
            for (int w = 0; w < nwords; ++w) while (avail[w]) {
                int bit = __builtin_ctzll(avail[w]), v = (w<<6)|bit;
                order[k] = v; color[k] = col; k++;
                rem[w] &= ~(1ULL<<bit); avail[w] &= ~(1ULL<<bit);
                for (int w2 = w; w2 < nwords; ++w2) avail[w2] &= ~g[v][w2];
            }
        }
        for (int i = sz-1; i >= 0; --i) {
            if ((int)cur.size() + color[i] < exact_k) return;
            int v = order[i]; cur.push_back(v);
            vector<int> nextP; nextP.reserve(i);
            for (int j = 0; j < i; ++j) if ((g[v][order[j]>>6]>>(order[j]&63))&1ULL) nextP.push_back(order[j]);
            expand(nextP); cur.pop_back();
        }
    }

    void run(int k) {
        exact_k = k; local_unique.clear(); cur.clear(); nodes = 0; raw_found = 0;
        vector<int> P(nv); iota(P.begin(), P.end(), 0);
        vector<int> deg(nv, 0);
        for (int i = 0; i < nv; ++i) for (int w = 0; w < nwords; ++w) deg[i] += __builtin_popcountll(g[i][w]);
        sort(P.begin(), P.end(), [&](int a, int b){ return deg[a] > deg[b]; });
        expand(P);
    }
};

struct FastThreshMC {
    int nv, nwords, best_sz;
    uint64_t g[320][5];
    vector<int> cur;
    int solve_ge(const vector<array<uint8_t, 7>>& U, int lb) {
        nv = (int)U.size();
        if (nv <= lb) return lb;
        if (nv > 320) { cerr << "ERROR: nv=" << nv << " exceeds 320\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = 0; i < nv; ++i) for (int j = i+1; j < nv; ++j) {
            int eq = 0; for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
            if (eq <= 2) { g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63)); }
        }
        vector<int> P(nv); iota(P.begin(), P.end(), 0);
        vector<int> deg(nv, 0);
        for (int i = 0; i < nv; ++i) for (int w = 0; w < nwords; ++w) deg[i] += __builtin_popcountll(g[i][w]);
        sort(P.begin(), P.end(), [&](int a, int b){ return deg[a] > deg[b]; });
        best_sz = lb; cur.clear(); expand(P); return best_sz;
    }
    void expand(const vector<int>& P) {
        int sz = (int)P.size();
        if ((int)cur.size() + sz <= best_sz) return;
        if (sz == 0) { best_sz = max(best_sz, (int)cur.size()); return; }
        int order[320], color[320];
        uint64_t rem[5] = {0};
        for (int v : P) rem[v>>6] |= (1ULL<<(v&63));
        int k = 0, col = 0;
        while (k < sz) {
            col++;
            uint64_t avail[5]; memcpy(avail, rem, sizeof(uint64_t) * static_cast<size_t>(nwords));
            for (int w = 0; w < nwords; ++w) while (avail[w]) {
                int bit = __builtin_ctzll(avail[w]), v = (w<<6)|bit;
                order[k] = v; color[k] = col; k++;
                rem[w] &= ~(1ULL<<bit); avail[w] &= ~(1ULL<<bit);
                for (int w2 = w; w2 < nwords; ++w2) avail[w2] &= ~g[v][w2];
            }
        }
        for (int i = sz-1; i >= 0; --i) {
            if ((int)cur.size() + color[i] <= best_sz) return;
            int v = order[i]; cur.push_back(v);
            vector<int> nextP; nextP.reserve(i);
            for (int j = 0; j < i; ++j) if ((g[v][order[j]>>6]>>(order[j]&63))&1ULL) nextP.push_back(order[j]);
            expand(nextP); cur.pop_back();
        }
    }
};

int main() {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    init_s6();
    cout << "Enumerating ALL (6,5)-codes of EXACT size 16 in S_6 (up to S_6 x S_6)..." << endl;
    set<array<int, 16>> unique_16;
    long long total_nodes = 0;
    for (int c = 5; c >= 0; --c) {
        int p2 = rep_c[c];
        vector<int> cand;
        for (int z = 1; z < N6; ++z) if (z != p2 && ctype_mat[0][z] >= c && ctype_mat[p2][z] >= c) cand.push_back(z);
        vector<uint8_t> vis(N6, 0);
        vector<vector<int>> orbits;
        for (int z : cand) {
            if (vis[z]) continue;
            vector<int> orb;
            for (int g : stab_c[c]) {
                int zi = mul_s6[mul_s6[g][z]][inv_s6[g]];
                if (!vis[zi]) { vis[zi] = 1; orb.push_back(zi); }
            }
            sort(orb.begin(), orb.end()); orbits.push_back(orb);
        }
        cout << "Class c=" << c << " (|stab|=" << stab_c[c].size() << ", orbits=" << orbits.size() << ")..." << flush;
        long long cnodes = 0, craw = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:cnodes, craw)
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            int z3 = orbits[oi][0];
            vector<int> sub;
            for (size_t oj = oi; oj < orbits.size(); ++oj)
                for (int w : orbits[oj]) if (w != z3 && ctype_mat[z3][w] >= c) sub.push_back(w);
            if ((int)sub.size() < 13) continue;
            CliqueEnum16 ce; ce.init(sub, c, 0, p2, z3); ce.run(13);
            cnodes += ce.nodes;
            craw += ce.raw_found;
            if (!ce.local_unique.empty()) {
                #pragma omp critical
                for (const auto& arr : ce.local_unique) unique_16.insert(arr);
            }
        }
        total_nodes += cnodes;
        cout << " done! nodes=" << cnodes << ", raw=" << craw << ", unique_so_far=" << unique_16.size() << endl;
    }

    cout << "\nTOTAL UNIQUE (6,5)-CODES OF EXACT SIZE 16: " << unique_16.size()
         << " (total nodes=" << total_nodes << ")" << endl;

    ofstream fout("all_m65_16.txt");
    if (!fout.is_open()) { cerr << "ERROR: cannot open all_m65_16.txt for writing\n"; return 1; }
    vector<array<int, 16>> codes16(unique_16.begin(), unique_16.end());
    for (const auto& C : codes16) {
        for (int i = 0; i < 16; ++i) fout << C[i] << (i == 15 ? "\n" : " ");
    }
    fout.close();

    // Now test ALL size-16 codes with lb=14 thresholded 6-slice bound (capped at 16 since 17 & 18 already ruled out <= 102!)
    vector<vector<array<uint8_t, 7>>> Cv(7);
    uint8_t p7[7] = {0,1,2,3,4,5,6};
    do {
        if (p7[0] >= 1) { array<uint8_t, 7> a; memcpy(a.data(), p7, 7); Cv[p7[0]].push_back(a); }
    } while (next_permutation(p7, p7 + 7));

    vector<int> over105;
    atomic<int> done_cnt(0);
    #pragma omp parallel for schedule(dynamic, 32)
    for (size_t ci = 0; ci < codes16.size(); ++ci) {
        vector<array<uint8_t, 7>> A;
        for (int id : codes16[ci]) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        int sum_ub = 16;
        for (int v = 1; v <= 6; ++v) {
            // Early stop if even with remaining slices = 16 we're <= 105!
            if (sum_ub + 16 * (7 - v) <= 105) break;
            vector<array<uint8_t, 7>> U;
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U.push_back(q);
            }
            FastThreshMC mc;
            int w = min(16, mc.solve_ge(U, 14));
            sum_ub += w;
        }
        if (sum_ub > 105) {
            #pragma omp critical
            over105.push_back((int)ci);
        }
        int d = ++done_cnt;
        if (d % 1000 == 0) {
            #pragma omp critical
            cout << "  Evaluated " << d << " / " << codes16.size()
                 << " (over105 so far: " << over105.size() << ")" << endl;
        }
    }
    sort(over105.begin(), over105.end());
    cout << "\n=============================================" << endl;
    cout << "ALL " << codes16.size() << " UNIQUE 16-CODES EVALUATED!" << endl;
    cout << "  Size-16 codes with sum_ub > 105: " << over105.size() << endl;
    cout << "=============================================" << endl;
    ofstream fhard("hard_m65_16.txt");
    if (!fhard.is_open()) { cerr << "ERROR: cannot open hard_m65_16.txt for writing\n"; return 1; }
    for (int id : over105) fhard << id << "\n";
    return 0;
}
