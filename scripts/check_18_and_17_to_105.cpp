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

vector<int> canonical_s6(const vector<int>& C, bool allow_inv) {
    vector<int> best, cur(C.size());
    uint8_t invx[6], invg[6], img[6], shifted[20][6];
    for (int do_inv = 0; do_inv <= (allow_inv ? 1 : 0); ++do_inv) {
        vector<int> Csrc = C;
        if (do_inv) {
            for (int& id : Csrc) {
                uint8_t invp[6];
                for (int i = 0; i < 6; ++i) invp[p6[id][i]] = static_cast<uint8_t>(i);
                id = lookup_p6(invp);
            }
        }
        for (int x : Csrc) {
            for (int i = 0; i < 6; ++i) invx[p6[x][i]] = static_cast<uint8_t>(i);
            for (size_t k = 0; k < Csrc.size(); ++k)
                for (int i = 0; i < 6; ++i) shifted[k][i] = invx[p6[Csrc[k]][i]];
            for (int g = 0; g < N6; ++g) {
                for (int i = 0; i < 6; ++i) invg[p6[g][i]] = static_cast<uint8_t>(i);
                for (size_t k = 0; k < Csrc.size(); ++k) {
                    for (int i = 0; i < 6; ++i) img[i] = p6[g][shifted[k][invg[i]]];
                    cur[k] = lookup_p6(img);
                }
                sort(cur.begin(), cur.end());
                if (best.empty() || cur < best) best = cur;
            }
        }
    }
    return best;
}

struct CliqueEnum {
    int nv, nwords, exact_k;
    uint64_t g[550][10];
    int orig_id[550];
    vector<int> cur;
    vector<vector<int>> found;
    void init_s6(const vector<int>& verts, int min_ct) {
        nv = (int)verts.size();
        if (nv > 550) { cerr << "ERROR: nv=" << nv << " exceeds 550\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) { orig_id[i] = verts[i]; memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords)); }
        for (int i = 0; i < nv; ++i) for (int j = i+1; j < nv; ++j)
            if (ctype_mat[orig_id[i]][orig_id[j]] >= min_ct) {
                g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63));
            }
    }
    void init_u(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size();
        if (nv > 550) { cerr << "ERROR: nv=" << nv << " exceeds 550\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) { orig_id[i] = i; memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords)); }
        for (int i = 0; i < nv; ++i) for (int j = i+1; j < nv; ++j) {
            int eq = 0; for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
            if (eq <= 2) { g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63)); }
        }
    }
    void expand(const vector<int>& P) {
        if ((int)cur.size() == exact_k) {
            vector<int> sol; for (int idx : cur) sol.push_back(orig_id[idx]);
            found.push_back(sol); return;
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
        exact_k = k; found.clear(); cur.clear();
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
    int solve(const vector<array<uint8_t, 7>>& U) {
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
        best_sz = 0; cur.clear(); expand(P); return best_sz;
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
    int perm_idx = 0;
    do { memcpy(p6[perm_idx++], p, 6); } while (next_permutation(p, p + 6));
    for (int i = 0; i < N6; ++i) for (int j = 0; j < N6; ++j)
        ctype_mat[i][j] = (i == j) ? -1 : cycle_type_id6(p6[i], p6[j]);

    // 1. Re-enumerate all 18-codes, save all_m65_18.txt, and check count up to (S_6 x S_6) rtimes C_2!
    set<vector<int>> u18_noinv, u18_inv;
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
        #pragma omp parallel for schedule(dynamic)
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            int z3 = orbits[oi][0];
            vector<int> sub;
            for (size_t oj = oi; oj < orbits.size(); ++oj)
                for (int w : orbits[oj]) if (w != z3 && ctype_mat[z3][w] >= c) sub.push_back(w);
            if ((int)sub.size() < 15) continue;
            CliqueEnum ce; ce.init_s6(sub, c); ce.run(15);
            if (!ce.found.empty()) {
                #pragma omp critical
                for (auto& sol : ce.found) {
                    vector<int> full = {0, p2, z3};
                    full.insert(full.end(), sol.begin(), sol.end());
                    u18_noinv.insert(canonical_s6(full, false));
                    u18_inv.insert(canonical_s6(full, true));
                }
            }
        }
    }
    cout << "Unique M(6,5)=18 codes: up to S_6xS_6 = " << u18_noinv.size()
         << ", up to (S_6xS_6)rtimes C_2 (with inversion) = " << u18_inv.size() << endl;

    vector<vector<int>> codes18(u18_noinv.begin(), u18_noinv.end());
    ofstream f18("all_m65_18.txt");
    if (!f18.is_open()) { cerr << "ERROR: cannot open all_m65_18.txt for writing\n"; return 1; }
    for (const auto& C : codes18) {
        for (size_t i = 0; i < C.size(); ++i) f18 << C[i] << (i+1==C.size()?"\n":" ");
    }
    f18.close();

    // Split Code #10 at k=16 (and Code #6, #10, #11 at k=15!)
    vector<vector<array<uint8_t, 7>>> Cv(7);
    uint8_t p7[7] = {0,1,2,3,4,5,6};
    do {
        if (p7[0] >= 1) { array<uint8_t, 7> a; memcpy(a.data(), p7, 7); Cv[p7[0]].push_back(a); }
    } while (next_permutation(p7, p7 + 7));

    for (size_t cid = 0; cid < codes18.size(); ++cid) {
        vector<array<uint8_t, 7>> A;
        for (int id : codes18[cid]) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        vector<vector<array<uint8_t, 7>>> U(7);
        int sum_direct = 18;
        for (int v = 1; v <= 6; ++v) {
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U[v].push_back(q);
            }
            ExactMC emc_dir;
            sum_direct += emc_dir.solve(U[v]);
        }
        if (sum_direct <= 102) {
            cout << "18-code #" << cid << " direct sum=" << sum_direct << " <= 102" << endl;
            continue;
        }
        for (int k_split : {16, 15}) {
            int worst = 0;
            for (int v = 1; v <= 6; ++v) {
                CliqueEnum ce; ce.init_u(U[v]); ce.run(k_split);
                int mv = 0;
                #pragma omp parallel for schedule(dynamic) reduction(max:mv)
                for (size_t bi = 0; bi < ce.found.size(); ++bi) {
                    const auto& Bidx = ce.found[bi];
                    vector<array<uint8_t, 7>> Uv_ext;
                    vector<uint8_t> inB(U[v].size(), 0);
                    for (int b_idx : Bidx) inB[b_idx] = 1;
                    for (size_t j = 0; j < U[v].size(); ++j) {
                        if (inB[j]) continue;
                        bool ok = true;
                        for (int b_idx : Bidx) {
                            int eq = 0; for (int c = 0; c < 7; ++c) eq += (U[v][j][c] == U[v][b_idx][c]);
                            if (eq > 2) { ok = false; break; }
                        }
                        if (ok) Uv_ext.push_back(U[v][j]);
                    }
                    ExactMC emc_v;
                    int sum_w = 18 + k_split + emc_v.solve(Uv_ext);
                    for (int w = 1; w <= 6; ++w) {
                        if (w == v) continue;
                        vector<array<uint8_t, 7>> Uw;
                        for (const auto& q : U[w]) {
                            bool ok = true;
                            for (int b_idx : Bidx) {
                                int eq = 0; for (int c = 0; c < 7; ++c) eq += (q[c] == U[v][b_idx][c]);
                                if (eq > 2) { ok = false; break; }
                            }
                            if (ok) Uw.push_back(q);
                        }
                        ExactMC emc;
                        sum_w += emc.solve(Uw);
                    }
                    if (sum_w > mv) mv = sum_w;
                }
                worst = max(worst, mv);
            }
            int if_none = 18 + 6 * (k_split - 1);
            cout << "18-code #" << cid << " split k=" << k_split
                 << ": worst_with_k=" << worst << ", if_none=" << if_none
                 << " ==> PROVEN UB = " << max(worst, if_none) << endl;
        }
    }
    return 0;
}
