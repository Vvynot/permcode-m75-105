#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N6 = 720;
uint8_t p6[N6][6];
int ctype_mat[N6][N6];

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

// Fast exact canonical form of a code C in S_6 under S_6 x S_6!
// Speedup: pre-filter by minimum distance profile / vertex degree signature?
// Even simpler: compute sorted list of (cycle_type counts from x) for each x in C,
// and ONLY loop over x in C with minimal signature (usually 1..3 vertices instead of 17!),
// and for each g in S_6, abort early if first element > best[1]!
vector<int> canonical_s6_fast(const vector<int>& C) {
    int m = (int)C.size();
    // Compute vertex signature for each x in C: counts of cycle types 0..5 to other vertices in C
    vector<array<int, 6>> sig(m);
    array<int, 6> min_sig = {999,999,999,999,999,999};
    for (int i = 0; i < m; ++i) {
        sig[i].fill(0);
        for (int j = 0; j < m; ++j) if (i != j) sig[i][ctype_mat[C[i]][C[j]]]++;
        if (sig[i] < min_sig) min_sig = sig[i];
    }
    vector<int> best;
    vector<int> cur(m);
    uint8_t invx[6], invg[6], img[6], shifted[20][6];
    for (int xi = 0; xi < m; ++xi) {
        if (sig[xi] != min_sig) continue;
        int x = C[xi];
        for (int i = 0; i < 6; ++i) invx[p6[x][i]] = static_cast<uint8_t>(i);
        for (int k = 0; k < m; ++k)
            for (int i = 0; i < 6; ++i) shifted[k][i] = invx[p6[C[k]][i]];
        for (int g = 0; g < N6; ++g) {
            for (int i = 0; i < 6; ++i) invg[p6[g][i]] = static_cast<uint8_t>(i);
            for (int k = 0; k < m; ++k) {
                for (int i = 0; i < 6; ++i) img[i] = p6[g][shifted[k][invg[i]]];
                cur[k] = lookup_p6(img);
            }
            sort(cur.begin(), cur.end());
            if (best.empty() || cur < best) best = cur;
        }
    }
    return best;
}

// Enumerate ALL cliques of EXACT size `exact_k` (including non-maximal ones!)
struct CliqueEnumExact {
    int nv, nwords, exact_k;
    uint64_t g[550][10];
    int orig_id[550];
    vector<int> cur;
    vector<vector<int>> found;
    long long nodes;

    void init(const vector<int>& verts, int min_ct) {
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
            vector<int> sol; sol.reserve(exact_k);
            for (int idx : cur) sol.push_back(orig_id[idx]);
            found.push_back(sol);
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
        exact_k = k; found.clear(); cur.clear(); nodes = 0;
        vector<int> P(nv); iota(P.begin(), P.end(), 0);
        vector<int> deg(nv, 0);
        for (int i = 0; i < nv; ++i) for (int w = 0; w < nwords; ++w) deg[i] += __builtin_popcountll(g[i][w]);
        sort(P.begin(), P.end(), [&](int a, int b){ return deg[a] > deg[b]; });
        expand(P);
    }
};

struct ExactMC {
    int nv, nwords, best_sz;
    uint64_t g[320][5];
    vector<int> cur;
    int solve(const vector<array<uint8_t, 7>>& U, int lb = 0) {
        nv = (int)U.size(); if (nv == 0) return 0;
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
        best_sz = lb; cur.clear();
        expand(P);
        return best_sz;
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
    uint8_t p[6] = {0,1,2,3,4,5};
    int idx = 0;
    do { memcpy(p6[idx++], p, 6); } while (next_permutation(p, p + 6));
    for (int i = 0; i < N6; ++i) for (int j = 0; j < N6; ++j)
        ctype_mat[i][j] = (i == j) ? -1 : cycle_type_id6(p6[i], p6[j]);

    cout << "Enumerating ALL (6,5)-codes of EXACT size 17 in S_6 (up to S_6 x S_6)..." << endl;
    set<vector<int>> unique_17;
    long long total_nodes = 0;
    for (int c = 0; c < 6; ++c) {
        int p2 = -1;
        for (int i = 1; i < N6; ++i) if (ctype_mat[0][i] == c) { p2 = i; break; }
        vector<int> stab;
        for (int g = 0; g < N6; ++g) {
            uint8_t invg[6], img[6];
            for (int i = 0; i < 6; ++i) invg[p6[g][i]] = static_cast<uint8_t>(i);
            for (int i = 0; i < 6; ++i) img[i] = p6[g][p6[p2][invg[i]]];
            if (memcmp(img, p6[p2], 6) == 0) stab.push_back(g);
        }
        vector<int> cand;
        for (int z = 1; z < N6; ++z) if (z != p2 && ctype_mat[0][z] >= c && ctype_mat[p2][z] >= c) cand.push_back(z);
        vector<uint8_t> vis(N6, 0);
        vector<vector<int>> orbits;
        for (int z : cand) {
            if (vis[z]) continue;
            vector<int> orb;
            for (int g : stab) {
                uint8_t invg[6], img[6];
                for (int i = 0; i < 6; ++i) invg[p6[g][i]] = static_cast<uint8_t>(i);
                for (int i = 0; i < 6; ++i) img[i] = p6[g][p6[z][invg[i]]];
                int zi = lookup_p6(img);
                if (!vis[zi]) { vis[zi] = 1; orb.push_back(zi); }
            }
            sort(orb.begin(), orb.end()); orbits.push_back(orb);
        }
        cout << "Class c=" << c << " (|stab|=" << stab.size() << ", orbits=" << orbits.size() << ")..." << flush;
        long long cnodes = 0;
        long long raw = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:cnodes, raw)
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            int z3 = orbits[oi][0];
            vector<int> sub;
            for (size_t oj = oi; oj < orbits.size(); ++oj)
                for (int w : orbits[oj]) if (w != z3 && ctype_mat[z3][w] >= c) sub.push_back(w);
            if ((int)sub.size() < 14) continue;
            CliqueEnumExact ce; ce.init(sub, c); ce.run(14);
            cnodes += ce.nodes;
            raw += (long long)ce.found.size();
            if (!ce.found.empty()) {
                set<vector<int>> local_set;
                for (auto& sol : ce.found) {
                    vector<int> full = {0, p2, z3};
                    full.insert(full.end(), sol.begin(), sol.end());
                    local_set.insert(canonical_s6_fast(full));
                }
                #pragma omp critical
                for (auto& can : local_set) unique_17.insert(can);
            }
        }
        total_nodes += cnodes;
        cout << " done! nodes=" << cnodes << ", raw=" << raw << ", unique_so_far=" << unique_17.size() << endl;
    }

    cout << "\nTOTAL UNIQUE (6,5)-CODES OF EXACT SIZE 17: " << unique_17.size()
         << " (nodes=" << total_nodes << ")" << endl;

    // Save them to disk so we can inspect/verify/re-use!
    ofstream fout("all_m65_17.txt");
    if (!fout.is_open()) { cerr << "ERROR: cannot open all_m65_17.txt for writing\n"; return 1; }
    vector<vector<int>> codes17(unique_17.begin(), unique_17.end());
    for (const auto& C : codes17) {
        for (size_t i = 0; i < C.size(); ++i) fout << C[i] << (i + 1 == C.size() ? "\n" : " ");
    }
    fout.close();

    // Pre-generate C_1..C_6
    vector<vector<array<uint8_t, 7>>> Cv(7);
    uint8_t p7[7] = {0,1,2,3,4,5,6};
    do {
        if (p7[0] >= 1) {
            array<uint8_t, 7> a; memcpy(a.data(), p7, 7);
            Cv[p7[0]].push_back(a);
        }
    } while (next_permutation(p7, p7 + 7));

    // Compute 6-slice sum bound for EVERY size-17 code!
    // Note: since we already know ANY code with a slice of size 18 has |C| <= 114 (and soon <= 108),
    // we may ALSO cap each other slice at 17 (if we only care about codes with max slice == 17)!
    // Let's print BOTH uncapped sum and capped-at-17 sum!
    int max_uncapped = 0, max_capped17 = 0;
    int count_over_112 = 0;
    vector<pair<int, int>> hard_codes; // (capped_sum, code_idx)

    #pragma omp parallel for schedule(dynamic)
    for (size_t ci = 0; ci < codes17.size(); ++ci) {
        const auto& C = codes17[ci];
        vector<array<uint8_t, 7>> A;
        for (int id : C) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        int sum_unc = 17, sum_cap = 17;
        int ws[7];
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
            ExactMC emc;
            int w = emc.solve(U);
            ws[v] = w;
            sum_unc += w;
            sum_cap += min(w, 17);
        }
        #pragma omp critical
        {
            if (sum_unc > max_uncapped) max_uncapped = sum_unc;
            if (sum_cap > max_capped17) max_capped17 = sum_cap;
            if (sum_cap > 112) {
                count_over_112++;
                hard_codes.push_back({sum_cap, (int)ci});
                cout << "  Hard 17-code #" << ci << ": ws=[" << ws[1] << "," << ws[2] << "," << ws[3]
                     << "," << ws[4] << "," << ws[5] << "," << ws[6] << "] sum_cap=" << sum_cap
                     << " sum_unc=" << sum_unc << endl;
            }
        }
    }
    cout << "\n=============================================" << endl;
    cout << "ALL " << codes17.size() << " UNIQUE 17-CODES EVALUATED!" << endl;
    cout << "  Max uncapped 6-slice sum = " << max_uncapped << endl;
    cout << "  Max capped-at-17 sum     = " << max_capped17 << endl;
    cout << "  Number of 17-codes with sum_cap > 112: " << count_over_112 << endl;
    cout << "=============================================" << endl;
    return 0;
}
