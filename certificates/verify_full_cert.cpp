// Independent ZERO-SEARCH verifier for the complete 3,479-case M(7, 5) <= 105 certificate.
// Verifies with ZERO backtracking/search:
//   1. Lower bound 78 <= M(7, 5) from ../scripts/best_subgroup_m75.txt.
//   2. Validity of all 3 S_6 catalogs (12, 229, 6431) & 0 extensions of size-18 codes to 19.
//   3. Exact 6,431 -> 3,238 inversion-symmetry reduction via explicit (g, h, inv) witnesses.
//   4. All 3,479 cases (Stage 2: 12 size-18 <= 102; Stage 3: 229 size-17 <= 105;
//      Stage 4: 3,238 inversion-reduced size-16 <= 105) via explicit branch-tree +
//      explicitly checked independent-set colorings (Pigeonhole Principle).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static constexpr int N6 = 720;
static constexpr int MAXV = 320;
static constexpr int SW = 5;

static uint8_t p6[N6][6];
static int inv_s6[N6], mul_s6[N6][N6], dist_s6[N6][N6];
static vector<array<uint8_t, 7>> Cv[7];

static int lookup_p6(const uint8_t q[6]) {
    static constexpr int fact[6] = {120, 24, 6, 2, 1, 1};
    int code = 0;
    for (int i = 0; i < 6; ++i) {
        int cnt = 0;
        for (int j = i + 1; j < 6; ++j) if (q[j] < q[i]) cnt++;
        code += cnt * fact[i];
    }
    return code;
}

static void init_tables() {
    uint8_t p[6] = {0, 1, 2, 3, 4, 5};
    int idx = 0;
    do { memcpy(p6[idx++], p, 6); } while (next_permutation(p, p + 6));
    for (int i = 0; i < N6; ++i) {
        uint8_t ip[6];
        for (int k = 0; k < 6; ++k) ip[p6[i][k]] = static_cast<uint8_t>(k);
        inv_s6[i] = lookup_p6(ip);
        for (int j = 0; j < N6; ++j) {
            uint8_t prod[6];
            int d = 0;
            for (int k = 0; k < 6; ++k) {
                prod[k] = p6[i][p6[j][k]];
                d += (p6[i][k] != p6[j][k]);
            }
            mul_s6[i][j] = lookup_p6(prod);
            dist_s6[i][j] = d;
        }
    }
    uint8_t p7[7] = {0, 1, 2, 3, 4, 5, 6};
    do {
        if (p7[0] >= 1) {
            array<uint8_t, 7> a;
            memcpy(a.data(), p7, 7);
            Cv[p7[0]].push_back(a);
        }
    } while (next_permutation(p7, p7 + 7));
}

static void verify_lower_bound_78(const string& path) {
    ifstream fin(path);
    if (!fin.is_open()) { cerr << "FAIL: cannot open " << path << "\n"; exit(1); }
    vector<array<int, 7>> code;
    set<array<int, 7>> uniq;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        array<int, 7> p;
        for (int i = 0; i < 7; ++i) if (!(iss >> p[static_cast<size_t>(i)])) { cerr << "FAIL: bad LB line\n"; exit(1); }
        array<int, 7> s = p;
        sort(s.begin(), s.end());
        for (int i = 0; i < 7; ++i) if (s[static_cast<size_t>(i)] != i) { cerr << "FAIL: not a perm of 0..6\n"; exit(1); }
        if (!uniq.insert(p).second) { cerr << "FAIL: duplicate in LB code\n"; exit(1); }
        code.push_back(p);
    }
    if (code.size() != 78) { cerr << "FAIL: expected 78 LB codewords\n"; exit(1); }
    for (size_t i = 0; i < code.size(); ++i)
        for (size_t j = i + 1; j < code.size(); ++j) {
            int d = 0;
            for (int k = 0; k < 7; ++k) d += (code[i][static_cast<size_t>(k)] != code[j][static_cast<size_t>(k)]);
            if (d < 5) { cerr << "FAIL: LB distance < 5\n"; exit(1); }
        }
}

static vector<vector<int>> load_and_verify_catalog(const string& path, int k) {
    ifstream fin(path);
    if (!fin.is_open()) { cerr << "FAIL: cannot open " << path << "\n"; exit(1); }
    vector<vector<int>> res;
    set<vector<int>> uniq;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        vector<int> c;
        int x;
        while (iss >> x) {
            if (x < 0 || x >= N6) { cerr << "FAIL: bad perm id in " << path << "\n"; exit(1); }
            c.push_back(x);
        }
        if ((int)c.size() != k) { cerr << "FAIL: bad code len in " << path << "\n"; exit(1); }
        vector<int> sc = c;
        sort(sc.begin(), sc.end());
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                if (dist_s6[sc[static_cast<size_t>(i)]][sc[static_cast<size_t>(j)]] < 5) {
                    cerr << "FAIL: invalid (6,5)-code in " << path << "\n"; exit(1);
                }
        if (!uniq.insert(sc).second) { cerr << "FAIL: duplicate code in " << path << "\n"; exit(1); }
        res.push_back(c);
    }
    return res;
}

struct BufReader {
    const uint8_t* data;
    size_t size, pos;
    uint8_t get_u8() {
        if (pos >= size) { cerr << "FAIL: EOF reading u8\n"; exit(1); }
        return data[pos++];
    }
    uint16_t get_u16() {
        if (pos + 2 > size) { cerr << "FAIL: EOF reading u16\n"; exit(1); }
        uint16_t v = static_cast<uint16_t>(data[pos] | (data[pos + 1] << 8));
        pos += 2;
        return v;
    }
    uint32_t get_var() {
        uint32_t v = 0, shift = 0;
        while (true) {
            if (pos >= size) { cerr << "FAIL: EOF reading varint\n"; exit(1); }
            uint8_t b = data[pos++];
            v |= static_cast<uint32_t>(b & 0x7Fu) << shift;
            if (!(b & 0x80u)) return v;
            shift += 7;
            if (shift > 28) { cerr << "FAIL: corrupt varint\n"; exit(1); }
        }
    }
};

struct GraphVerifier {
    int nv = 0, nwords = 0;
    uint64_t g[MAXV][SW];
    int perm[MAXV];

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

    void init_from_perm(const vector<array<uint8_t, 7>>& U, BufReader& rd) {
        nv = (int)U.size();
        if (nv > MAXV) { cerr << "FAIL: nv > MAXV\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        vector<uint8_t> seen(static_cast<size_t>(nv), 0);
        for (int i = 0; i < nv; ++i) {
            int pi = (nv <= 255) ? static_cast<int>(rd.get_u8()) : static_cast<int>(rd.get_u16());
            if (pi < 0 || pi >= nv || seen[static_cast<size_t>(pi)]) {
                cerr << "FAIL: invalid vertex permutation\n"; exit(1);
            }
            seen[static_cast<size_t>(pi)] = 1;
            perm[i] = pi;
            memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        }
        for (int i = 0; i < nv; ++i) {
            const auto& ui = U[static_cast<size_t>(perm[i])];
            for (int j = i + 1; j < nv; ++j) {
                const auto& uj = U[static_cast<size_t>(perm[j])];
                int eq = 0;
                for (int k = 0; k < 7; ++k) eq += (ui[static_cast<size_t>(k)] == uj[static_cast<size_t>(k)]);
                if (eq <= 2) {
                    g[i][j >> 6] |= (1ULL << (j & 63));
                    g[j][i >> 6] |= (1ULL << (i & 63));
                }
            }
        }
    }

    // Polynomial independent-set coloring check (ZERO search).
    // Returns true ONLY after explicitly verifying every color class is an independent set
    // and their union equals R (Pigeonhole Principle => no (max_colors+1)-clique in R).
    bool verify_color_lt(const uint64_t R[SW], int max_colors, long long& color_checks) const {
        if (max_colors <= 0) {
            for (int w = 0; w < nwords; ++w) if (R[w]) return false;
            return true;
        }
        uint64_t C[64][SW];
        int used = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = R[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                int c = 1;
                while (c <= used && !disjoint(C[c], g[v])) c++;
                if (c > max_colors) {
                    bool recolored = false;
                    for (int k1 = 1; k1 <= max_colors; ++k1) {
                        int u = single_intersection(C[k1], g[v]);
                        if (u >= 0) {
                            for (int k2 = 1; k2 <= max_colors; ++k2) {
                                if (k2 == k1) continue;
                                if (disjoint(C[k2], g[u])) {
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
                    if (!recolored) return false;
                    continue;
                }
                if (c > used) {
                    used = c;
                    memset(C[used], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
                }
                C[c][v >> 6] |= (1ULL << (v & 63));
            }
        }
        uint64_t cov[SW] = {0};
        for (int c = 1; c <= used; ++c) {
            for (int w = 0; w < nwords; ++w) {
                cov[w] |= C[c][w];
                uint64_t m = C[c][w];
                while (m) {
                    int u = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (!disjoint(C[c], g[u])) return false;
                }
            }
        }
        for (int w = 0; w < nwords; ++w) if (cov[w] != R[w]) return false;
        color_checks++;
        return true;
    }

    void verify_refute_node(BufReader& rd, const uint64_t P[SW], int p_cnt, int need,
                            long long& branch_nodes, long long& color_checks) const {
        if (need <= 0) { cerr << "FAIL: refute reached need<=0\n"; exit(1); }
        if (p_cnt < need) return;
        if (need == 1) { cerr << "FAIL: non-empty set cannot refute 1-clique\n"; exit(1); }
        if (verify_color_lt(P, need - 1, color_checks)) return; // 0-byte verified leaf!

        uint32_t m = rd.get_var();
        if (m == 0 || m > static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: invalid branch count\n"; exit(1); }
        branch_nodes++;
        int plist[MAXV], p_pos = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t mask = P[w];
            while (mask) { plist[p_pos++] = (w << 6) | __builtin_ctzll(mask); mask &= mask - 1; }
        }
        vector<int> bverts(m);
        for (uint32_t i = 0; i < m; ++i) {
            uint32_t r = rd.get_var();
            if (r >= static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: branch rank out of range\n"; exit(1); }
            bverts[i] = plist[p_cnt - 1 - static_cast<int>(r)];
        }
        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        vector<array<uint64_t, SW>> P_after(m);
        for (uint32_t i = 0; i < m; ++i) {
            int v = bverts[i];
            if (!((P_rem[v >> 6] >> (v & 63)) & 1ULL)) { cerr << "FAIL: duplicate branch vertex\n"; exit(1); }
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            for (int w = 0; w < nwords; ++w) P_after[i][static_cast<size_t>(w)] = P_rem[w];
        }
        if (!verify_color_lt(P_rem, need - 1, color_checks)) {
            cerr << "FAIL: residual set after branching not (need-1)-colorable!\n"; exit(1);
        }
        for (uint32_t i = 0; i < m; ++i) {
            int v = bverts[i];
            uint64_t nextP[SW];
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) {
                nextP[w] = P_after[i][static_cast<size_t>(w)] & g[v][w];
                cnt += __builtin_popcountll(nextP[w]);
            }
            if (cnt >= need - 1) verify_refute_node(rd, nextP, cnt, need - 1, branch_nodes, color_checks);
        }
    }

    static void verify_refute_graph(const vector<array<uint8_t, 7>>& U, int k, BufReader& rd,
                                    long long& branch_nodes, long long& color_checks) {
        if ((int)U.size() < k) return; // 0-byte trivial refutation!
        GraphVerifier gv;
        gv.init_from_perm(U, rd);
        uint64_t P[SW] = {0};
        for (int i = 0; i < gv.nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        gv.verify_refute_node(rd, P, gv.nv, k, branch_nodes, color_checks);
    }

    void verify_residual_clique(BufReader& rd, const vector<int>& cur,
                                const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                                int t_v, int c0, int s_max, int B,
                                long long& branch_nodes, long long& color_checks, long long& cliques) const {
        cliques++;
        vector<int> Qorig;
        Qorig.reserve(cur.size());
        vector<uint8_t> inQ(U[static_cast<size_t>(v_slice)].size(), 0);
        for (int u : cur) { Qorig.push_back(perm[u]); inQ[static_cast<size_t>(perm[u])] = 1; }
        int rb[7];
        int total = c0;
        for (int w = 1; w <= 6; ++w) {
            rb[w] = static_cast<int>(rd.get_u8());
            total += (w == v_slice) ? min(s_max, t_v + rb[w]) : min(s_max, rb[w]);
        }
        if (total > B) { cerr << "FAIL: residual clique bound " << total << " > B=" << B << "\n"; exit(1); }
        for (int w = 1; w <= 6; ++w) {
            bool need_proof = (w == v_slice) ? (t_v + rb[w] < s_max) : (rb[w] < s_max);
            if (!need_proof) continue;
            vector<array<uint8_t, 7>> Ures;
            const auto& Uw = U[static_cast<size_t>(w)];
            for (size_t j = 0; j < Uw.size(); ++j) {
                if (w == v_slice && inQ[j]) continue;
                bool ok = true;
                for (int oi : Qorig) {
                    int eq = 0;
                    for (int c = 0; c < 7; ++c)
                        eq += (Uw[j][static_cast<size_t>(c)] == U[static_cast<size_t>(v_slice)][static_cast<size_t>(oi)][static_cast<size_t>(c)]);
                    if (eq > 2) { ok = false; break; }
                }
                if (ok) Ures.push_back(Uw[j]);
            }
            verify_refute_graph(Ures, rb[w] + 1, rd, branch_nodes, color_checks);
        }
    }

    void verify_enum_node(BufReader& rd, const uint64_t P[SW], int p_cnt, int need, vector<int>& cur,
                          const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                          int t_v, int c0, int s_max, int B,
                          long long& branch_nodes, long long& color_checks, long long& cliques) const {
        if (need == 0) {
            verify_residual_clique(rd, cur, U, v_slice, t_v, c0, s_max, B, branch_nodes, color_checks, cliques);
            return;
        }
        if (p_cnt < need) return;
        if (need == 1) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = P[w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    cur.push_back(v);
                    verify_residual_clique(rd, cur, U, v_slice, t_v, c0, s_max, B, branch_nodes, color_checks, cliques);
                    cur.pop_back();
                }
            }
            return;
        }
        if (verify_color_lt(P, need - 1, color_checks)) return;

        uint32_t m = rd.get_var();
        if (m == 0 || m > static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: invalid enum branch count\n"; exit(1); }
        branch_nodes++;
        int plist[MAXV], p_pos = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t mask = P[w];
            while (mask) { plist[p_pos++] = (w << 6) | __builtin_ctzll(mask); mask &= mask - 1; }
        }
        vector<int> bverts(m);
        for (uint32_t i = 0; i < m; ++i) {
            uint32_t r = rd.get_var();
            if (r >= static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: enum branch rank out of range\n"; exit(1); }
            bverts[i] = plist[p_cnt - 1 - static_cast<int>(r)];
        }
        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        vector<array<uint64_t, SW>> P_after(m);
        for (uint32_t i = 0; i < m; ++i) {
            int v = bverts[i];
            if (!((P_rem[v >> 6] >> (v & 63)) & 1ULL)) { cerr << "FAIL: duplicate enum branch vertex\n"; exit(1); }
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            for (int w = 0; w < nwords; ++w) P_after[i][static_cast<size_t>(w)] = P_rem[w];
        }
        if (!verify_color_lt(P_rem, need - 1, color_checks)) {
            cerr << "FAIL: enum residual not (need-1)-colorable!\n"; exit(1);
        }
        for (uint32_t i = 0; i < m; ++i) {
            int v = bverts[i];
            uint64_t nextP[SW];
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) {
                nextP[w] = P_after[i][static_cast<size_t>(w)] & g[v][w];
                cnt += __builtin_popcountll(nextP[w]);
            }
            if (cnt >= need - 1) {
                cur.push_back(v);
                verify_enum_node(rd, nextP, cnt, need - 1, cur, U, v_slice, t_v, c0, s_max, B,
                                 branch_nodes, color_checks, cliques);
                cur.pop_back();
            }
        }
    }

    static void verify_enum_split(const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                                  int t_v, int c0, int s_max, int B, BufReader& rd,
                                  long long& branch_nodes, long long& color_checks, long long& cliques) {
        if ((int)U[static_cast<size_t>(v_slice)].size() < t_v) return;
        GraphVerifier gv;
        gv.init_from_perm(U[static_cast<size_t>(v_slice)], rd);
        vector<int> cur;
        uint64_t P[SW] = {0};
        for (int i = 0; i < gv.nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        gv.verify_enum_node(rd, P, gv.nv, t_v, cur, U, v_slice, t_v, c0, s_max, B,
                            branch_nodes, color_checks, cliques);
    }
};

static vector<vector<array<uint8_t, 7>>> build_U(const vector<int>& code) {
    vector<array<uint8_t, 7>> A;
    A.reserve(code.size());
    for (int id : code) {
        array<uint8_t, 7> a;
        a[0] = 0;
        for (int k = 0; k < 6; ++k) a[static_cast<size_t>(k + 1)] = static_cast<uint8_t>(p6[id][k] + 1);
        A.push_back(a);
    }
    vector<vector<array<uint8_t, 7>>> U(7);
    for (int v = 1; v <= 6; ++v) {
        for (const auto& q : Cv[v]) {
            bool ok = true;
            for (const auto& a : A) {
                int eq = 0;
                for (int k = 0; k < 7; ++k) eq += (q[static_cast<size_t>(k)] == a[static_cast<size_t>(k)]);
                if (eq > 2) { ok = false; break; }
            }
            if (ok) U[static_cast<size_t>(v)].push_back(q);
        }
    }
    return U;
}

static void verify_case_proof(const vector<vector<array<uint8_t, 7>>>& U, int c0, int s_max, int B,
                              BufReader& rd, long long& branch_nodes, long long& color_checks,
                              long long& cliques) {
    uint8_t mode = rd.get_u8();
    if (mode == 0) {
        int b[7], sum = c0;
        for (int v = 1; v <= 6; ++v) {
            b[v] = static_cast<int>(rd.get_u8());
            if (b[v] > s_max) { cerr << "FAIL: direct bound exceeds s_max\n"; exit(1); }
            sum += b[v];
        }
        if (sum > B) { cerr << "FAIL: direct sum " << sum << " > B=" << B << "\n"; exit(1); }
        for (int v = 1; v <= 6; ++v)
            if (b[v] < s_max) GraphVerifier::verify_refute_graph(U[static_cast<size_t>(v)], b[v] + 1, rd, branch_nodes, color_checks);
    } else if (mode == 1) {
        int t[7], b[7], fallback = c0;
        for (int v = 1; v <= 6; ++v) t[v] = static_cast<int>(rd.get_u8());
        for (int v = 1; v <= 6; ++v) b[v] = static_cast<int>(rd.get_u8());
        for (int v = 1; v <= 6; ++v) {
            if (t[v] > 0) fallback += (t[v] - 1);
            else {
                if (b[v] > s_max) { cerr << "FAIL: split non-S bound > s_max\n"; exit(1); }
                fallback += b[v];
            }
        }
        if (fallback > B) { cerr << "FAIL: split fallback " << fallback << " > B=" << B << "\n"; exit(1); }
        for (int v = 1; v <= 6; ++v)
            if (t[v] == 0 && b[v] < s_max)
                GraphVerifier::verify_refute_graph(U[static_cast<size_t>(v)], b[v] + 1, rd, branch_nodes, color_checks);
        for (int v = 1; v <= 6; ++v)
            if (t[v] > 0)
                GraphVerifier::verify_enum_split(U, v, t[v], c0, s_max, B, rd, branch_nodes, color_checks, cliques);
    } else if (mode == 2) {
        if (s_max <= 1) { cerr << "FAIL: invalid s_max for two-stage split\n"; exit(1); }
        for (int v = 1; v <= 6; ++v)
            GraphVerifier::verify_enum_split(U, v, s_max, c0, s_max, B, rd, branch_nodes, color_checks, cliques);
        verify_case_proof(U, c0, s_max - 1, B, rd, branch_nodes, color_checks, cliques);
    } else {
        cerr << "FAIL: unknown case mode " << static_cast<int>(mode) << "\n";
        exit(1);
    }
}

static void read_exact(FILE* fp, void* dst, size_t n) {
    if (n == 0) return;
    if (fread(dst, 1, n, fp) != n) { cerr << "FAIL: unexpected EOF reading certificate stream\n"; exit(1); }
}

static uint32_t read_u32(FILE* fp) {
    uint8_t b[4];
    read_exact(fp, b, 4);
    return static_cast<uint32_t>(b[0]) | (static_cast<uint32_t>(b[1]) << 8) |
           (static_cast<uint32_t>(b[2]) << 16) | (static_cast<uint32_t>(b[3]) << 24);
}

int main(int argc, char** argv) {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    bool allow_partial = false;
    string cert_path = "m75_cert.bin.zst";
    bool got_path = false;
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--allow-partial") {
            allow_partial = true;
        } else if (!arg.empty() && arg[0] == '-') {
            cerr << "FAIL: unknown option " << arg << "\n"
                 << "Usage: " << argv[0] << " [--allow-partial] <cert.bin[.zst|.gz]>\n";
            return 1;
        } else if (!got_path) {
            cert_path = arg;
            got_path = true;
        } else {
            cerr << "FAIL: unexpected extra argument " << arg << "\n";
            return 1;
        }
    }
    double t0 = omp_get_wtime();
    init_tables();

    verify_lower_bound_78("../scripts/best_subgroup_m75.txt");
    auto c18 = load_and_verify_catalog("../scripts/all_m65_18.txt", 18);
    auto c17 = load_and_verify_catalog("../scripts/all_m65_17.txt", 17);
    auto c16 = load_and_verify_catalog("../scripts/all_m65_16.txt", 16);
    if (c18.size() != 12 || c17.size() != 229 || c16.size() != 6431) {
        cerr << "FAIL: unexpected catalog sizes\n"; return 1;
    }
    for (size_t ci = 0; ci < c18.size(); ++ci) {
        for (int z = 0; z < N6; ++z) {
            bool ext = true;
            for (int x : c18[ci]) if (dist_s6[z][x] < 5) { ext = false; break; }
            if (ext) { cerr << "FAIL: size-18 code extends to 19\n"; return 1; }
        }
    }
    cout << "[1/5] PASS: Lower bound 78<=M(7,5) verified; all 3 S_6 catalogs valid (12, 229, 6431); M(6,5)=18." << endl;

    bool is_zst = (cert_path.size() >= 4 && cert_path.substr(cert_path.size() - 4) == ".zst");
    bool is_gz = (cert_path.size() >= 3 && cert_path.substr(cert_path.size() - 3) == ".gz");
    FILE* fp = nullptr;
    if (is_zst) fp = popen(("zstd -dc '" + cert_path + "'").c_str(), "r");
    else if (is_gz) fp = popen(("gzip -dc '" + cert_path + "'").c_str(), "r");
    else fp = fopen(cert_path.c_str(), "rb");
    if (!fp) { cerr << "FAIL: cannot open " << cert_path << "\n"; return 1; }

    char magic[8];
    read_exact(fp, magic, 8);
    if (memcmp(magic, "M75C0001", 8) != 0) { cerr << "FAIL: bad magic\n"; return 1; }
    uint32_t n18 = read_u32(fp), n17 = read_u32(fp), n16_all = read_u32(fp), n16_inv = read_u32(fp);
    if (n18 != 12 || n17 != 229 || n16_all != 6431) { cerr << "FAIL: header mismatch\n"; return 1; }
    if (n16_inv == 0 || n16_inv > 3238) {
        cerr << "FAIL: invalid Stage-4 count n16_inv=" << n16_inv << " (must be in 1..3238)\n";
        return 1;
    }
    if (n16_inv != 3238 && !allow_partial) {
        cerr << "FAIL: partial certificate (n16_inv=" << n16_inv
             << " != 3238); default full verification strictly requires all 3,479 cases. "
             << "Pass --allow-partial to test a partial archive explicitly.\n";
        return 1;
    }

    // Section A: Verify 6,431 -> 3,238 inversion-symmetry reduction witnesses (ZERO search!)
    struct InvRow { uint8_t is_rep; uint16_t rep_id, g, h; uint8_t do_inv; };
    vector<InvRow> inv_rows(n16_all);
    vector<int> rep16_ids;
    for (uint32_t i = 0; i < n16_all; ++i) {
        read_exact(fp, &inv_rows[i].is_rep, 1);
        if (inv_rows[i].is_rep == 1) {
            rep16_ids.push_back(static_cast<int>(i));
        } else if (inv_rows[i].is_rep == 0) {
            uint8_t b[7];
            read_exact(fp, b, 7);
            inv_rows[i].rep_id = static_cast<uint16_t>(b[0] | (b[1] << 8));
            inv_rows[i].g = static_cast<uint16_t>(b[2] | (b[3] << 8));
            inv_rows[i].h = static_cast<uint16_t>(b[4] | (b[5] << 8));
            inv_rows[i].do_inv = b[6];
        } else { cerr << "FAIL: bad is_rep byte\n"; return 1; }
    }
    vector<vector<int>> c16_sorted(n16_all);
    for (uint32_t i = 0; i < n16_all; ++i) { c16_sorted[i] = c16[i]; sort(c16_sorted[i].begin(), c16_sorted[i].end()); }
    for (uint32_t i = 0; i < n16_all; ++i) {
        if (inv_rows[i].is_rep) continue;
        const auto& r = inv_rows[i];
        if (r.rep_id >= n16_all || !inv_rows[r.rep_id].is_rep || r.g >= N6 || r.h >= N6 || r.do_inv > 1) {
            cerr << "FAIL: invalid inversion witness for code " << i << "\n"; return 1;
        }
        vector<int> img(16);
        for (int k = 0; k < 16; ++k) {
            int x = c16[i][static_cast<size_t>(k)];
            if (r.do_inv) x = inv_s6[x];
            img[static_cast<size_t>(k)] = mul_s6[mul_s6[r.g][x]][r.h];
        }
        sort(img.begin(), img.end());
        if (img != c16_sorted[r.rep_id]) {
            cerr << "FAIL: inversion witness mismatch for code " << i << " -> " << r.rep_id << "\n"; return 1;
        }
    }
    if (rep16_ids.size() != 3238) { cerr << "FAIL: expected 3238 reps\n"; return 1; }
    cout << "[2/5] PASS: Verified all 6,431 -> 3,238 (S_6 x S_6) rtimes C_2 inversion witnesses (ZERO search)." << endl;

    auto verify_stage = [&](const string& label, int step_idx, const vector<vector<int>>& codes, int s_max, int B) {
        double ts = omp_get_wtime();
        long long total_b = 0, total_c = 0, total_q = 0;
        const size_t BATCH = 64;
        for (size_t base = 0; base < codes.size(); base += BATCH) {
            size_t end = min(codes.size(), base + BATCH);
            size_t bsz = end - base;
            vector<vector<uint8_t>> blobs(bsz);
            for (size_t bi = 0; bi < bsz; ++bi) {
                uint32_t blen = read_u32(fp);
                blobs[bi].resize(blen);
                read_exact(fp, blobs[bi].data(), blen);
            }
            #pragma omp parallel for schedule(dynamic, 1) reduction(+:total_b, total_c, total_q)
            for (size_t bi = 0; bi < bsz; ++bi) {
                auto U = build_U(codes[base + bi]);
                BufReader rd{blobs[bi].data(), blobs[bi].size(), 0};
                long long bn = 0, cc = 0, cq = 0;
                verify_case_proof(U, (int)codes[base + bi].size(), s_max, B, rd, bn, cc, cq);
                if (rd.pos != rd.size) {
                    #pragma omp critical
                    { cerr << "FAIL: unconsumed bytes in " << label << " case " << (base + bi) << "\n"; exit(1); }
                }
                total_b += bn; total_c += cc; total_q += cq;
            }
            if (codes.size() > 250 && (end % 512 == 0 || end == codes.size())) {
                cout << "  [" << label << "] verified " << end << " / " << codes.size()
                     << " (" << fixed << setprecision(1) << (omp_get_wtime() - ts) << "s)" << endl;
            }
        }
        cout << "[" << step_idx << "/5] PASS " << label << " (" << codes.size()
             << " cases, proven <= " << B << "): branch_nodes=" << total_b
             << ", indep_set_color_checks=" << total_c
             << ", split_cliques_checked=" << total_q
             << ", wall=" << fixed << setprecision(2) << (omp_get_wtime() - ts) << "s" << endl;
    };

    verify_stage("Stage2_Size18", 3, c18, 18, 102);
    verify_stage("Stage3_Size17", 4, c17, 17, 105);

    if (n16_inv != 3238) {
        cout << "WARNING: --allow-partial enabled (" << n16_inv
             << " / 3238 Stage-4 cases; NOT a complete M(7,5) <= 105 proof!)" << endl;
    }
    vector<vector<int>> c16_reps;
    c16_reps.reserve(n16_inv);
    for (uint32_t i = 0; i < n16_inv; ++i) c16_reps.push_back(c16[static_cast<size_t>(rep16_ids[i])]);
    verify_stage("Stage4_Size16", 5, c16_reps, 16, 105);

    // Ensure EOF reached cleanly
    uint8_t extra;
    if (fread(&extra, 1, 1, fp) != 0) { cerr << "FAIL: trailing bytes after final case\n"; return 1; }
    int rc = (is_zst || is_gz) ? pclose(fp) : fclose(fp);
    if (rc != 0) { cerr << "FAIL: stream close error rc=" << rc << "\n"; return 1; }

    if (n16_inv == 3238) {
        cout << "\n==========================================================================" << endl;
        cout << "ALL 3,479 CASES (12 + 229 + 3,238) PASSED ZERO-SEARCH VERIFICATION in "
             << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s!" << endl;
        cout << "CERTIFIED THEOREM: 78 <= M(7, 5) <= 105 (0 search, 100% complete)." << endl;
        cout << "==========================================================================" << endl;
    }
    return 0;
}
