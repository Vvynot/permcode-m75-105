#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static constexpr int N6 = 720;
static constexpr int MAXV = 320;
static constexpr int SW = 5; // 5 * 64 = 320

static uint8_t p6[N6][6];
static int inv_s6[N6], mul_s6[N6][N6], ctype_mat[N6][N6];
static int rep_c[6], conj_to_rep[N6];
static vector<int> stab_c[6];
static vector<array<uint8_t, 7>> Cv[7];

static int cycle_type_id6(const uint8_t a[6], const uint8_t b[6]) {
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
            for (int k = 0; k < 6; ++k) prod[k] = p6[i][p6[j][k]];
            mul_s6[i][j] = lookup_p6(prod);
            ctype_mat[i][j] = (i == j) ? -1 : cycle_type_id6(p6[i], p6[j]);
        }
    }
    for (int c = 0; c < 6; ++c) {
        rep_c[c] = -1;
        for (int i = 1; i < N6; ++i) if (ctype_mat[0][i] == c) { rep_c[c] = i; break; }
        for (int g = 0; g < N6; ++g)
            if (mul_s6[mul_s6[g][rep_c[c]]][inv_s6[g]] == rep_c[c]) stab_c[c].push_back(g);
    }
    fill(conj_to_rep, conj_to_rep + N6, -1);
    for (int z = 1; z < N6; ++z) {
        int c = ctype_mat[0][z];
        if (c < 0) continue;
        for (int g = 0; g < N6; ++g)
            if (mul_s6[mul_s6[g][z]][inv_s6[g]] == rep_c[c]) { conj_to_rep[z] = g; break; }
        if (conj_to_rep[z] == -1) { cerr << "ERROR: conj_to_rep missing\n"; exit(1); }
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

struct Canon16W {
    array<int, 16> canon;
    int g, h;
    uint8_t do_inv;
};

static Canon16W canonical_16_noinv_w(const array<int, 16>& C) {
    int cmin = 99;
    array<int, 6> sig[16];
    for (int i = 0; i < 16; ++i) sig[i].fill(0);
    for (int i = 0; i < 16; ++i) {
        for (int j = i + 1; j < 16; ++j) {
            int ct = ctype_mat[C[static_cast<size_t>(i)]][C[static_cast<size_t>(j)]];
            if (ct < cmin) cmin = ct;
            sig[i][static_cast<size_t>(ct)]++;
            sig[j][static_cast<size_t>(ct)]++;
        }
    }
    pair<array<int, 6>, array<int, 6>> best_ps;
    bool has_ps = false;
    vector<pair<int, int>> cands;
    for (int i = 0; i < 16; ++i) {
        for (int j = 0; j < 16; ++j) {
            if (i == j || ctype_mat[C[static_cast<size_t>(i)]][C[static_cast<size_t>(j)]] != cmin) continue;
            auto ps = make_pair(sig[i], sig[j]);
            if (!has_ps || ps < best_ps) {
                has_ps = true; best_ps = ps;
                cands.clear(); cands.push_back({i, j});
            } else if (ps == best_ps) {
                cands.push_back({i, j});
            }
        }
    }
    Canon16W best;
    best.canon[0] = 9999; best.g = 0; best.h = 0; best.do_inv = 0;
    array<int, 16> cur;
    int shifted[16], base[16];
    for (auto [xi, yi] : cands) {
        int ix = inv_s6[C[static_cast<size_t>(xi)]];
        for (int k = 0; k < 16; ++k) shifted[k] = mul_s6[ix][C[static_cast<size_t>(k)]];
        int h0 = conj_to_rep[shifted[yi]], ih0 = inv_s6[h0];
        for (int k = 0; k < 16; ++k) base[k] = mul_s6[mul_s6[h0][shifted[k]]][ih0];
        for (int s : stab_c[cmin]) {
            int is = inv_s6[s];
            for (int k = 0; k < 16; ++k) cur[static_cast<size_t>(k)] = mul_s6[mul_s6[s][base[k]]][is];
            sort(cur.begin(), cur.end());
            if (best.canon[0] == 9999 || cur < best.canon) {
                best.canon = cur;
                best.g = mul_s6[mul_s6[s][h0]][ix];
                best.h = mul_s6[ih0][is];
            }
        }
    }
    return best;
}

static Canon16W canonical_16_with_inv_w(const array<int, 16>& C) {
    auto c1 = canonical_16_noinv_w(C);
    array<int, 16> invC;
    for (int i = 0; i < 16; ++i) invC[static_cast<size_t>(i)] = inv_s6[C[static_cast<size_t>(i)]];
    auto c2 = canonical_16_noinv_w(invC);
    c2.do_inv = 1;
    if (c2.canon < c1.canon) return c2;
    return c1;
}

inline void put_u8(vector<uint8_t>& buf, uint8_t v) { buf.push_back(v); }
inline void put_u16(vector<uint8_t>& buf, uint16_t v) {
    buf.push_back(static_cast<uint8_t>(v & 0xFFu));
    buf.push_back(static_cast<uint8_t>((v >> 8) & 0xFFu));
}
inline void put_u32(vector<uint8_t>& buf, uint32_t v) {
    buf.push_back(static_cast<uint8_t>(v & 0xFFu));
    buf.push_back(static_cast<uint8_t>((v >> 8) & 0xFFu));
    buf.push_back(static_cast<uint8_t>((v >> 16) & 0xFFu));
    buf.push_back(static_cast<uint8_t>((v >> 24) & 0xFFu));
}
inline void put_var(vector<uint8_t>& buf, uint32_t v) {
    while (v >= 0x80u) { buf.push_back(static_cast<uint8_t>((v & 0x7Fu) | 0x80u)); v >>= 7; }
    buf.push_back(static_cast<uint8_t>(v));
}

struct GraphMCS {
    int nv = 0, nwords = 0;
    uint64_t g[MAXV][SW];
    int perm[MAXV];

    void init(const vector<array<uint8_t, 7>>& U) {
        nv = (int)U.size();
        if (nv > MAXV) { cerr << "ERROR: nv=" << nv << " > MAXV\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        if (nv == 0) return;
        vector<array<uint64_t, SW>> tg(static_cast<size_t>(nv), array<uint64_t, SW>{});
        vector<int> deg(static_cast<size_t>(nv), 0);
        for (int i = 0; i < nv; ++i) {
            for (int j = i + 1; j < nv; ++j) {
                int eq = 0;
                for (int k = 0; k < 7; ++k) eq += (U[static_cast<size_t>(i)][static_cast<size_t>(k)] == U[static_cast<size_t>(j)][static_cast<size_t>(k)]);
                if (eq <= 2) {
                    tg[static_cast<size_t>(i)][j >> 6] |= (1ULL << (j & 63));
                    tg[static_cast<size_t>(j)][i >> 6] |= (1ULL << (i & 63));
                    deg[static_cast<size_t>(i)]++;
                    deg[static_cast<size_t>(j)]++;
                }
            }
        }
        // MCS degeneracy ordering with ex-deg tie-breaker
        vector<uint8_t> alive(static_cast<size_t>(nv), 1);
        vector<int> rdeg = deg;
        for (int pos = nv - 1; pos >= 0; --pos) {
            int best_v = -1, best_d = 1000000000, best_ex = 1000000000;
            for (int v = 0; v < nv; ++v) {
                if (!alive[static_cast<size_t>(v)]) continue;
                int dv = rdeg[static_cast<size_t>(v)];
                if (dv < best_d) {
                    best_d = dv; best_v = v; best_ex = -1;
                } else if (dv == best_d) {
                    if (best_ex == -1) {
                        best_ex = 0;
                        for (int w = 0; w < nwords; ++w) {
                            uint64_t m = tg[static_cast<size_t>(best_v)][w];
                            while (m) {
                                int u = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                                if (alive[static_cast<size_t>(u)]) best_ex += rdeg[static_cast<size_t>(u)];
                            }
                        }
                    }
                    int ex = 0;
                    for (int w = 0; w < nwords; ++w) {
                        uint64_t m = tg[static_cast<size_t>(v)][w];
                        while (m) {
                            int u = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                            if (alive[static_cast<size_t>(u)]) ex += rdeg[static_cast<size_t>(u)];
                        }
                    }
                    if (ex < best_ex) { best_ex = ex; best_v = v; }
                }
            }
            perm[pos] = best_v;
            alive[static_cast<size_t>(best_v)] = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = tg[static_cast<size_t>(best_v)][w];
                while (m) {
                    int u = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    if (alive[static_cast<size_t>(u)]) rdeg[static_cast<size_t>(u)]--;
                }
            }
        }
        for (int i = 0; i < nv; ++i) memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int i = 0; i < nv; ++i) {
            int oi = perm[i];
            for (int j = i + 1; j < nv; ++j) {
                int oj = perm[j];
                if ((tg[static_cast<size_t>(oi)][oj >> 6] >> (oj & 63)) & 1ULL) {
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

    void write_perm(vector<uint8_t>& buf) const {
        if (nv <= 255) {
            for (int i = 0; i < nv; ++i) put_u8(buf, static_cast<uint8_t>(perm[i]));
        } else {
            for (int i = 0; i < nv; ++i) put_u16(buf, static_cast<uint16_t>(perm[i]));
        }
    }

    // Attempts to prove omega(G) < k.
    // Returns true iff PROVEN (and writes complete RefuteGraph bytes to out_buf).
    // Returns false if a k-clique exists (out_buf cleared).
    bool try_refute(int k, vector<uint8_t>& out_buf, long long& nodes_out) const {
        out_buf.clear();
        if (nv < k) return true; // 0-byte trivial refutation!
        write_perm(out_buf);
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        if (!refute_node(P, nv, k, out_buf, nodes_out)) {
            out_buf.clear();
            return false;
        }
        return true;
    }

    bool refute_node(const uint64_t P[SW], int p_cnt, int need,
                     vector<uint8_t>& buf, long long& nodes_out) const {
        if (need <= 0) return false;
        if (p_cnt < need) return true;
        if (need == 1) return false; // p_cnt >= 1 => 1-clique exists!

        uint64_t C[64][SW];
        int max_c = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                int c = 1;
                while (c <= max_c && !disjoint(C[c], g[v])) c++;
                if (c >= need) {
                    bool recolored = false;
                    for (int k1 = 1; k1 < need; ++k1) {
                        int u = single_intersection(C[k1], g[v]);
                        if (u >= 0) {
                            for (int k2 = 1; k2 < need; ++k2) {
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
                    if (recolored) continue;
                }
                if (c > max_c) {
                    max_c = c;
                    if (max_c >= 64) { cerr << "ERROR: max_c >= 64\n"; exit(1); }
                    memset(C[max_c], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
                }
                C[c][v >> 6] |= (1ULL << (v & 63));
            }
        }
        if (max_c < need) return true; // 0-byte verified leaf!
        if (need == 2) return false;   // max_c >= 2 => edge exists => 2-clique exists!

        vector<int> bverts;
        for (int c = max_c; c >= need; --c) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = C[c][w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    bverts.push_back(v);
                }
            }
        }
        nodes_out++;
        int rank_of[MAXV];
        int p_pos = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                rank_of[v] = p_pos++;
            }
        }
        put_var(buf, static_cast<uint32_t>(bverts.size()));
        for (int v : bverts) put_var(buf, static_cast<uint32_t>(p_cnt - 1 - rank_of[v]));

        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int v : bverts) {
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            uint64_t nextP[SW];
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) {
                nextP[w] = P_rem[w] & g[v][w];
                cnt += __builtin_popcountll(nextP[w]);
            }
            if (cnt >= need - 1) {
                if (!refute_node(nextP, cnt, need - 1, buf, nodes_out)) return false;
            }
        }
        return true;
    }

    // Enumerates ALL t_v-cliques in U[v] and emits residual refutation for each found clique!
    void emit_enum_split(const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                         int t_v, int c0, int s_max, int B,
                         vector<uint8_t>& buf, long long& nodes_out, long long& cliques_out) const {
        if (nv < t_v) return; // 0-byte trivial empty enumeration!
        write_perm(buf);
        vector<int> cur;
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        enum_node(P, nv, t_v, cur, U, v_slice, t_v, c0, s_max, B, buf, nodes_out, cliques_out);
    }

    void emit_residual_for_clique(const vector<int>& cur,
                                  const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                                  int t_v, int c0, int s_max, int B,
                                  vector<uint8_t>& buf, long long& nodes_out, long long& cliques_out) const {
        cliques_out++;
        vector<int> Qorig;
        Qorig.reserve(cur.size());
        vector<uint8_t> inQ(U[static_cast<size_t>(v_slice)].size(), 0);
        for (int u : cur) {
            int oi = perm[u];
            Qorig.push_back(oi);
            inQ[static_cast<size_t>(oi)] = 1;
        }
        // Build residual compatibility graphs for all 6 slices
        vector<vector<array<uint8_t, 7>>> Ures(7);
        for (int w = 1; w <= 6; ++w) {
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
                if (ok) Ures[static_cast<size_t>(w)].push_back(Uw[j]);
            }
        }

        // Choose minimal-cost residual bounds rb[1..6] with total <= B
        int rb[7];
        int cap[7];
        vector<uint8_t> rbuf[7];
        for (int w = 1; w <= 6; ++w) {
            if (w == v_slice) {
                int max_ext = max(0, s_max - t_v);
                rb[w] = min(max_ext, (int)Ures[static_cast<size_t>(w)].size());
                cap[w] = min(s_max, t_v + rb[w]);
            } else {
                rb[w] = min(s_max, (int)Ures[static_cast<size_t>(w)].size());
                cap[w] = rb[w];
            }
        }
        auto cur_sum = [&]() {
            int s = c0;
            for (int w = 1; w <= 6; ++w) s += cap[w];
            return s;
        };

        if (cur_sum() > B) {
            // Build GraphMCS lazily only for slices that need tightening
            GraphMCS gm[7];
            bool built[7] = {false};
            int ord[6] = {1, 2, 3, 4, 5, 6};
            sort(ord, ord + 6, [&](int a, int b) {
                return Ures[static_cast<size_t>(a)].size() < Ures[static_cast<size_t>(b)].size();
            });
            // Tighten level by level (highest rb down) so proofs stay tiny!
            bool progress = true;
            while (cur_sum() > B && progress) {
                progress = false;
                // Try reducing each slice by 1 (smallest |Ures| first)
                for (int idx = 0; idx < 6 && cur_sum() > B; ++idx) {
                    int w = ord[idx];
                    if (rb[w] == 0) continue;
                    if (!built[w]) { gm[w].init(Ures[static_cast<size_t>(w)]); built[w] = true; }
                    vector<uint8_t> tmp;
                    long long dummy_n = 0;
                    if (gm[w].try_refute(rb[w], tmp, dummy_n)) {
                        rb[w]--;
                        cap[w] = (w == v_slice) ? min(s_max, t_v + rb[w]) : min(s_max, rb[w]);
                        rbuf[w] = std::move(tmp);
                        nodes_out += dummy_n;
                        progress = true;
                    }
                }
            }
        }
        if (cur_sum() > B) {
            cerr << "ERROR: residual clique bound " << cur_sum() << " > B=" << B << "!\n";
            exit(1);
        }
        for (int w = 1; w <= 6; ++w) put_u8(buf, static_cast<uint8_t>(rb[w]));
        for (int w = 1; w <= 6; ++w) {
            bool need_proof = (w == v_slice) ? (t_v + rb[w] < s_max) : (rb[w] < s_max);
            if (!need_proof) continue;
            if ((int)Ures[static_cast<size_t>(w)].size() < rb[w] + 1) continue; // 0-byte trivial!
            if (rbuf[w].empty()) {
                // Happened if Ures.size() >= rb+1 and we didn't refute yet (shouldn't happen)
                GraphMCS gtmp; gtmp.init(Ures[static_cast<size_t>(w)]);
                if (!gtmp.try_refute(rb[w] + 1, rbuf[w], nodes_out)) {
                    cerr << "ERROR: failed residual refutation!\n"; exit(1);
                }
            }
            buf.insert(buf.end(), rbuf[w].begin(), rbuf[w].end());
        }
    }

    void enum_node(const uint64_t P[SW], int p_cnt, int need, vector<int>& cur,
                   const vector<vector<array<uint8_t, 7>>>& U, int v_slice,
                   int t_v, int c0, int s_max, int B,
                   vector<uint8_t>& buf, long long& nodes_out, long long& cliques_out) const {
        if (need == 0) {
            emit_residual_for_clique(cur, U, v_slice, t_v, c0, s_max, B, buf, nodes_out, cliques_out);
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
                    emit_residual_for_clique(cur, U, v_slice, t_v, c0, s_max, B, buf, nodes_out, cliques_out);
                    cur.pop_back();
                }
            }
            return;
        }
        uint64_t C[64][SW];
        int max_c = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                int c = 1;
                while (c <= max_c && !disjoint(C[c], g[v])) c++;
                if (c >= need) {
                    bool recolored = false;
                    for (int k1 = 1; k1 < need; ++k1) {
                        int u = single_intersection(C[k1], g[v]);
                        if (u >= 0) {
                            for (int k2 = 1; k2 < need; ++k2) {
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
                    if (recolored) continue;
                }
                if (c > max_c) {
                    max_c = c;
                    if (max_c >= 64) { cerr << "ERROR: max_c >= 64\n"; exit(1); }
                    memset(C[max_c], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
                }
                C[c][v >> 6] |= (1ULL << (v & 63));
            }
        }
        if (max_c < need) return; // 0-byte verified leaf!

        vector<int> bverts;
        for (int c = max_c; c >= need; --c) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = C[c][w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    bverts.push_back(v);
                }
            }
        }
        nodes_out++;
        int rank_of[MAXV];
        int p_pos = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t m = P[w];
            while (m) {
                int v = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                rank_of[v] = p_pos++;
            }
        }
        put_var(buf, static_cast<uint32_t>(bverts.size()));
        for (int v : bverts) put_var(buf, static_cast<uint32_t>(p_cnt - 1 - rank_of[v]));

        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (int v : bverts) {
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            uint64_t nextP[SW];
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) {
                nextP[w] = P_rem[w] & g[v][w];
                cnt += __builtin_popcountll(nextP[w]);
            }
            if (cnt >= need - 1) {
                cur.push_back(v);
                enum_node(nextP, cnt, need - 1, cur, U, v_slice, t_v, c0, s_max, B, buf, nodes_out, cliques_out);
                cur.pop_back();
            }
        }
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
        U[static_cast<size_t>(v)].reserve(240);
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

static vector<uint8_t> prove_case(const vector<int>& code, int s_max, int B,
                                  long long& nodes_out, long long& cliques_out, int& mode_out) {
    int c0 = (int)code.size();
    auto U = build_U(code);
    int ord[6] = {1, 2, 3, 4, 5, 6};
    sort(ord, ord + 6, [&](int a, int b) {
        return U[static_cast<size_t>(a)].size() < U[static_cast<size_t>(b)].size();
    });

    GraphMCS gm[7];
    for (int v = 1; v <= 6; ++v) gm[v].init(U[static_cast<size_t>(v)]);

    int ub[7];
    vector<uint8_t> rbuf[7];
    int sum_ub = c0;
    for (int v = 1; v <= 6; ++v) {
        ub[v] = min(s_max, (int)U[static_cast<size_t>(v)].size());
        sum_ub += ub[v];
    }

    // Level-by-level refutation (from k = s_max down to 14) until sum_ub <= B!
    int min_try = (c0 == 18) ? 14 : (c0 == 17 ? 15 : 14);
    for (int k_try = s_max; k_try >= min_try && sum_ub > B; --k_try) {
        for (int idx = 0; idx < 6 && sum_ub > B; ++idx) {
            int v = ord[idx];
            if (ub[v] == k_try) {
                vector<uint8_t> tmp;
                long long dn = 0;
                if (gm[v].try_refute(k_try, tmp, dn)) {
                    ub[v] = k_try - 1;
                    sum_ub -= 1;
                    rbuf[v] = std::move(tmp);
                    nodes_out += dn;
                }
            }
        }
    }

    vector<uint8_t> out;
    if (c0 == 16 && sum_ub > B) {
        // On the few hard size-16 codes, check exact omega down to 10 before splitting
        for (int k_try = min_try - 1; k_try >= 10 && sum_ub > B; --k_try) {
            for (int idx = 0; idx < 6 && sum_ub > B; ++idx) {
                int v = ord[idx];
                if (ub[v] == k_try) {
                    vector<uint8_t> tmp;
                    long long dn = 0;
                    if (gm[v].try_refute(k_try, tmp, dn)) {
                        ub[v] = k_try - 1;
                        sum_ub -= 1;
                        rbuf[v] = std::move(tmp);
                        nodes_out += dn;
                    }
                }
            }
        }
    }

    if (sum_ub <= B) {
        // Mode 0: DIRECT
        mode_out = 0;
        put_u8(out, 0);
        for (int v = 1; v <= 6; ++v) put_u8(out, static_cast<uint8_t>(ub[v]));
        for (int v = 1; v <= 6; ++v) {
            if (ub[v] < s_max) out.insert(out.end(), rbuf[v].begin(), rbuf[v].end());
        }
        return out;
    }

    // Clique-splitting needed!
    if (c0 == 18 || c0 == 17) {
        // Split at t_v = 15 on every slice with ub[v] >= 15 (fallback <= 18+6*14=102 or 17+6*14=101 <= B)
        mode_out = 1;
        put_u8(out, 1);
        int t[7] = {0};
        for (int v = 1; v <= 6; ++v) {
            if (ub[v] >= 15) t[v] = 15;
            put_u8(out, static_cast<uint8_t>(t[v]));
        }
        for (int v = 1; v <= 6; ++v) put_u8(out, static_cast<uint8_t>(ub[v]));
        for (int v = 1; v <= 6; ++v) {
            if (t[v] == 0 && ub[v] < s_max) out.insert(out.end(), rbuf[v].begin(), rbuf[v].end());
        }
        for (int v = 1; v <= 6; ++v) {
            if (t[v] > 0) gm[v].emit_enum_split(U, v, t[v], c0, s_max, B, out, nodes_out, cliques_out);
        }
        return out;
    }

    // Size 16 hard code:
    int delta = sum_ub - B;
    if (delta <= 6) {
        // Mode 1: SINGLE_SPLIT on top `delta` slices (largest ub[v], tie-break smallest |U[v]|)
        mode_out = 1;
        vector<int> sl = {1, 2, 3, 4, 5, 6};
        sort(sl.begin(), sl.end(), [&](int a, int b) {
            if (ub[a] != ub[b]) return ub[a] > ub[b];
            return U[static_cast<size_t>(a)].size() < U[static_cast<size_t>(b)].size();
        });
        int t[7] = {0};
        for (int i = 0; i < delta; ++i) {
            int v = sl[static_cast<size_t>(i)];
            t[v] = ub[v];
        }
        put_u8(out, 1);
        for (int v = 1; v <= 6; ++v) put_u8(out, static_cast<uint8_t>(t[v]));
        for (int v = 1; v <= 6; ++v) put_u8(out, static_cast<uint8_t>(ub[v]));
        for (int v = 1; v <= 6; ++v) {
            if (t[v] == 0 && ub[v] < s_max) out.insert(out.end(), rbuf[v].begin(), rbuf[v].end());
        }
        for (int v = 1; v <= 6; ++v) {
            if (t[v] > 0) gm[v].emit_enum_split(U, v, t[v], c0, s_max, B, out, nodes_out, cliques_out);
        }
        return out;
    }

    // Mode 2: TWO_STAGE_SPLIT (all 6 slices have ub == 16, sum == 112)
    mode_out = 2;
    put_u8(out, 2);
    // Stage 1: rule out 16-cliques on all 6 slices
    for (int v = 1; v <= 6; ++v) {
        gm[v].emit_enum_split(U, v, s_max, c0, s_max, B, out, nodes_out, cliques_out);
    }
    // Stage 2: now s_max2 = 15, split smallest slice vstar at t = 15 (fallback: 16 + 14 + 5*15 = 105!)
    int vstar = ord[0];
    put_u8(out, 1); // nested SINGLE_SPLIT with s_max2 = 15
    for (int v = 1; v <= 6; ++v) put_u8(out, static_cast<uint8_t>(v == vstar ? 15 : 0));
    for (int v = 1; v <= 6; ++v) put_u8(out, 15);
    // No non-S refutations needed since b[v] == s_max2 == 15!
    gm[vstar].emit_enum_split(U, vstar, 15, c0, 15, B, out, nodes_out, cliques_out);
    return out;
}

static vector<vector<int>> load_catalog(const string& path, int k) {
    ifstream fin(path);
    if (!fin.is_open()) { cerr << "ERROR: cannot open " << path << "\n"; exit(1); }
    vector<vector<int>> res;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        vector<int> c;
        int x;
        while (iss >> x) c.push_back(x);
        if ((int)c.size() != k) { cerr << "ERROR: wrong length in " << path << "\n"; exit(1); }
        res.push_back(c);
    }
    return res;
}

int main(int argc, char** argv) {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    string out_path = "m75_cert.bin.zst";
    int limit16 = -1; // -1 = all 3,238
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--limit16" && i + 1 < argc) limit16 = atoi(argv[++i]);
        else out_path = arg;
    }

    double t0 = omp_get_wtime();
    init_tables();

    auto c18 = load_catalog("../scripts/all_m65_18.txt", 18);
    auto c17 = load_catalog("../scripts/all_m65_17.txt", 17);
    auto c16 = load_catalog("../scripts/all_m65_16.txt", 16);
    if (c18.size() != 12 || c17.size() != 229 || c16.size() != 6431) {
        cerr << "ERROR: unexpected catalog sizes\n"; return 1;
    }

    // Build exact 6,431 -> 3,238 inversion-reduction witness table!
    struct InvWitness {
        uint8_t is_rep;
        uint16_t rep_orig_id, g, h;
        uint8_t do_inv;
    };
    vector<InvWitness> inv_tbl(c16.size());
    struct RepInfo {
        uint16_t orig_id;
        int inv_g_rep, inv_h_rep;
        uint8_t rep_inv;
    };
    map<array<int, 16>, RepInfo> seen_inv;
    vector<int> rep16_ids;
    for (size_t i = 0; i < c16.size(); ++i) {
        array<int, 16> arr;
        for (int k = 0; k < 16; ++k) arr[static_cast<size_t>(k)] = c16[i][static_cast<size_t>(k)];
        auto cw = canonical_16_with_inv_w(arr);
        auto it = seen_inv.find(cw.canon);
        if (it == seen_inv.end()) {
            seen_inv[cw.canon] = {static_cast<uint16_t>(i), inv_s6[cw.g], inv_s6[cw.h], cw.do_inv};
            inv_tbl[i] = {1, static_cast<uint16_t>(i), 0, 0, 0};
            rep16_ids.push_back((int)i);
        } else {
            // Map c16[i] -> canon via (cw.g, cw.h, cw.do_inv),
            // and map rep -> canon via (g_rep, h_rep, rep_inv).
            // So:
            //   if rep_inv == 0: g_rep * rep * h_rep = cw.g * T_i(c16[i]) * cw.h
            //       => (inv_g_rep * cw.g) * T_i(c16[i]) * (cw.h * inv_h_rep) = rep!
            //   if rep_inv == 1: g_rep * rep^{-1} * h_rep = cw.g * T_i(c16[i]) * cw.h
            //       => rep^{-1} = (inv_g_rep * cw.g) * T_i(c16[i]) * (cw.h * inv_h_rep)
            //       => rep = (inv(cw.h * inv_h_rep)) * (T_i(c16[i]))^{-1} * (inv(inv_g_rep * cw.g))!
            int g1 = mul_s6[it->second.inv_g_rep][cw.g];
            int h1 = mul_s6[cw.h][it->second.inv_h_rep];
            if (it->second.rep_inv == 0) {
                inv_tbl[i] = {0, it->second.orig_id, static_cast<uint16_t>(g1), static_cast<uint16_t>(h1), cw.do_inv};
            } else {
                int g2 = inv_s6[h1];
                int h2 = inv_s6[g1];
                uint8_t dinv = static_cast<uint8_t>(1u - cw.do_inv);
                inv_tbl[i] = {0, it->second.orig_id, static_cast<uint16_t>(g2), static_cast<uint16_t>(h2), dinv};
            }
        }
    }
    if (rep16_ids.size() != 3238) {
        cerr << "ERROR: expected 3238 inversion-reduced reps, got " << rep16_ids.size() << "\n";
        return 1;
    }

    int n16_emit = (limit16 >= 0 && limit16 < (int)rep16_ids.size()) ? limit16 : (int)rep16_ids.size();

    // Open output stream (pipe to zstd -3 -T1 if ending with .zst, else plain binary file)
    bool use_zstd = (out_path.size() >= 4 && out_path.substr(out_path.size() - 4) == ".zst");
    FILE* fout = nullptr;
    if (use_zstd) {
        string cmd = "zstd -6 -T1 -f -q -o '" + out_path + "'";
        fout = popen(cmd.c_str(), "w");
    } else {
        fout = fopen(out_path.c_str(), "wb");
    }
    if (!fout) { cerr << "ERROR: cannot open output " << out_path << "\n"; return 1; }

    uint64_t total_raw_bytes = 0;
    auto write_bytes = [&](const void* ptr, size_t n) {
        if (n == 0) return;
        if (fwrite(ptr, 1, n, fout) != n) { cerr << "ERROR: write failed\n"; exit(1); }
        total_raw_bytes += n;
    };

    // Write Header + Section A
    vector<uint8_t> hdr;
    const char magic[8] = {'M','7','5','C','0','0','0','1'};
    hdr.insert(hdr.end(), magic, magic + 8);
    put_u32(hdr, static_cast<uint32_t>(c18.size()));
    put_u32(hdr, static_cast<uint32_t>(c17.size()));
    put_u32(hdr, static_cast<uint32_t>(c16.size()));
    put_u32(hdr, static_cast<uint32_t>(n16_emit));
    for (const auto& w : inv_tbl) {
        put_u8(hdr, w.is_rep);
        if (!w.is_rep) {
            put_u16(hdr, w.rep_orig_id);
            put_u16(hdr, w.g);
            put_u16(hdr, w.h);
            put_u8(hdr, w.do_inv);
        }
    }
    write_bytes(hdr.data(), hdr.size());

    auto run_stage = [&](const string& label, const vector<vector<int>>& codes, int s_max, int B) {
        double ts = omp_get_wtime();
        uint64_t stage_bytes = 0;
        long long stage_nodes = 0, stage_cliques = 0;
        int mode_cnt[3] = {0, 0, 0};
        const size_t BATCH = 64;
        for (size_t base = 0; base < codes.size(); base += BATCH) {
            size_t end = min(codes.size(), base + BATCH);
            size_t bsz = end - base;
            vector<vector<uint8_t>> blobs(bsz);
            vector<long long> bnodes(bsz, 0), bcliques(bsz, 0);
            vector<int> bmodes(bsz, 0);
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t bi = 0; bi < bsz; ++bi) {
                blobs[bi] = prove_case(codes[base + bi], s_max, B, bnodes[bi], bcliques[bi], bmodes[bi]);
            }
            for (size_t bi = 0; bi < bsz; ++bi) {
                uint32_t blen = static_cast<uint32_t>(blobs[bi].size());
                uint8_t lb[4] = {
                    static_cast<uint8_t>(blen & 0xFFu),
                    static_cast<uint8_t>((blen >> 8) & 0xFFu),
                    static_cast<uint8_t>((blen >> 16) & 0xFFu),
                    static_cast<uint8_t>((blen >> 24) & 0xFFu)
                };
                write_bytes(lb, 4);
                write_bytes(blobs[bi].data(), blobs[bi].size());
                stage_bytes += 4 + blobs[bi].size();
                stage_nodes += bnodes[bi];
                stage_cliques += bcliques[bi];
                mode_cnt[bmodes[bi]]++;
            }
            if (codes.size() > 250 && (end % 256 == 0 || end == codes.size())) {
                cout << "  [" << label << "] " << end << " / " << codes.size()
                     << " (" << fixed << setprecision(1) << (omp_get_wtime() - ts) << "s, raw="
                     << setprecision(2) << (static_cast<double>(stage_bytes) / 1e6) << " MB, nodes="
                     << stage_nodes << ", split_cliques=" << stage_cliques << ")" << endl;
            }
        }
        cout << "Stage " << label << " DONE (" << codes.size() << " cases, modes=["
             << mode_cnt[0] << "," << mode_cnt[1] << "," << mode_cnt[2] << "]): raw="
             << fixed << setprecision(2) << (static_cast<double>(stage_bytes) / 1e6)
             << " MB, branch_nodes=" << stage_nodes << ", split_cliques=" << stage_cliques
             << ", wall=" << setprecision(2) << (omp_get_wtime() - ts) << "s" << endl;
    };

    run_stage("Stage2_Size18", c18, 18, 102);
    run_stage("Stage3_Size17", c17, 17, 105);

    vector<vector<int>> c16_emit;
    c16_emit.reserve(static_cast<size_t>(n16_emit));
    for (int i = 0; i < n16_emit; ++i) c16_emit.push_back(c16[static_cast<size_t>(rep16_ids[static_cast<size_t>(i)])]);
    run_stage("Stage4_Size16", c16_emit, 16, 105);

    int rc = use_zstd ? pclose(fout) : fclose(fout);
    if (rc != 0) { cerr << "ERROR: closing output failed rc=" << rc << "\n"; return 1; }
    cout << "EMIT COMPLETE: " << out_path << " (uncompressed=" << total_raw_bytes
         << " bytes = " << fixed << setprecision(2) << (static_cast<double>(total_raw_bytes) / 1e6)
         << " MB) in " << setprecision(2) << (omp_get_wtime() - t0) << "s!" << endl;
    return 0;
}
