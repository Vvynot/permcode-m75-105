#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N6 = 720;
uint8_t p6[N6][6];

struct FastThreshMC {
    int nv, nwords, best_sz;
    uint64_t g[320][5];
    vector<int> cur;
    // Returns max(lb, omega(U)). If return == lb, then PROVEN omega(U) <= lb!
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

struct CliqueEnumU {
    int nv, nwords, exact_k;
    uint64_t g[320][5];
    vector<int> cur;
    vector<vector<int>> found;
    void init(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size(); if (nv > 320) { cerr << "ERROR: nv=" << nv << " exceeds 320\n"; exit(1); } nwords = (nv + 63) >> 6;
        for (int i = 0; i < nv; ++i) memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = 0; i < nv; ++i) for (int j = i+1; j < nv; ++j) {
            int eq = 0; for (int k = 0; k < 7; ++k) eq += (U[i][k] == U[j][k]);
            if (eq <= 2) { g[i][j>>6] |= (1ULL<<(j&63)); g[j][i>>6] |= (1ULL<<(i&63)); }
        }
    }
    void expand(const vector<int>& P) {
        if ((int)cur.size() == exact_k) { found.push_back(cur); return; }
        int sz = (int)P.size();
        if ((int)cur.size() + sz < exact_k) return;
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

    vector<vector<int>> codes17;
    ifstream fin("all_m65_17.txt");
    if (!fin.is_open()) { cerr << "ERROR: cannot open all_m65_17.txt\n"; return 1; }
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        vector<int> c; int x;
        while (iss >> x) { if (x < 0 || x >= N6) { cerr << "ERROR: invalid perm id " << x << "\n"; return 1; } c.push_back(x); }
        codes17.push_back(c);
    }

    // Check EVERY size-17 code: can we prove |C| <= 105 (or <= 101)?
    // First compute lb=14 thresholded sum (if all slices <= 14 -> 17 + 6*14 = 101 <= 105!)
    vector<int> over105;
    int worst_unsplit = 0;
    #pragma omp parallel for schedule(dynamic)
    for (size_t ci = 0; ci < codes17.size(); ++ci) {
        vector<array<uint8_t, 7>> A;
        for (int id : codes17[ci]) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        int sum_ub = 17;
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
            FastThreshMC mc;
            int w = min(17, mc.solve_ge(U, 14));
            sum_ub += w;
        }
        if (sum_ub > 105) {
            #pragma omp critical
            over105.push_back((int)ci);
        } else {
            #pragma omp critical
            if (sum_ub > worst_unsplit) worst_unsplit = sum_ub;
        }
    }
    sort(over105.begin(), over105.end());
    cout << "Size-17 codes with lb=14 sum > 105: " << over105.size() << " / " << codes17.size() << endl;

    // For EVERY code in over105, split at k=15! (If none >= 15 -> 17 + 6*14 = 101 <= 105!)
    int worst_after_split = max(101, worst_unsplit);
    for (int ci : over105) {
        vector<array<uint8_t, 7>> A;
        for (int id : codes17[ci]) {
            array<uint8_t, 7> a; a[0] = 0;
            for (int k = 0; k < 6; ++k) a[k+1] = static_cast<uint8_t>(p6[id][k] + 1);
            A.push_back(a);
        }
        vector<vector<array<uint8_t, 7>>> U(7);
        for (int v = 1; v <= 6; ++v)
            for (const auto& q : Cv[v]) {
                bool ok = true;
                for (const auto& a : A) {
                    int eq = 0; for (int k = 0; k < 7; ++k) eq += (q[k] == a[k]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) U[v].push_back(q);
            }
        int worst_ci = 0;
        for (int v = 1; v <= 6; ++v) {
            CliqueEnumU ce; ce.init(U[v]); ce.run(15);
            int mv = 0;
            #pragma omp parallel for schedule(dynamic) reduction(max:mv)
            for (size_t bi = 0; bi < ce.found.size(); ++bi) {
                const auto& Bidx = ce.found[bi];
                vector<array<uint8_t, 7>> Uv_ext;
                vector<uint8_t> inB(U[v].size(), 0);
                for (int i : Bidx) inB[i] = 1;
                for (size_t j = 0; j < U[v].size(); ++j) {
                    if (inB[j]) continue;
                    bool ok = true;
                    for (int i : Bidx) {
                        int eq = 0; for (int c = 0; c < 7; ++c) eq += (U[v][j][c] == U[v][i][c]);
                        if (eq > 2) { ok = false; break; }
                    }
                    if (ok) Uv_ext.push_back(U[v][j]);
                }
                FastThreshMC mcv;
                int sum_w = 17 + min(17, 15 + mcv.solve_ge(Uv_ext, 0));
                for (int w = 1; w <= 6; ++w) {
                    if (w == v) continue;
                    vector<array<uint8_t, 7>> Uw;
                    for (const auto& q : U[w]) {
                        bool ok = true;
                        for (int i : Bidx) {
                            int eq = 0; for (int c = 0; c < 7; ++c) eq += (q[c] == U[v][i][c]);
                            if (eq > 2) { ok = false; break; }
                        }
                        if (ok) Uw.push_back(q);
                    }
                    FastThreshMC mc;
                    sum_w += min(17, mc.solve_ge(Uw, 11));
                }
                if (sum_w > mv) mv = sum_w;
            }
            worst_ci = max(worst_ci, mv);
        }
        int ub_ci = max(worst_ci, 17 + 6 * 14);
        worst_after_split = max(worst_after_split, ub_ci);
        if (ub_ci > 101)
            cout << "  17-code #" << ci << ": worst_with_15=" << worst_ci << " ==> UB=" << ub_ci << endl;
    }
    cout << "ALL 229 SIZE-17 CODES PROVEN <= " << worst_after_split << " !!" << endl;
    return 0;
}
