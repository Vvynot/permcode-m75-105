#include <algorithm>
#include <array>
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
static constexpr int MAXV = 550;
static constexpr int SW = 9; // 9 * 64 = 576 >= 550

uint8_t p6[N6][6];
int inv_s6[N6];
int mul_s6[N6][N6];
int ctype_mat[N6][N6];
int rep_c[6];
vector<int> stab_c[6];
int conj_to_rep[N6];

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
        if (conj_to_rep[z] == -1) { cerr << "ERROR: conj_to_rep missing\n"; exit(1); }
    }
}

struct CanonWitness {
    vector<int> canon;
    int g; // g * x * h maps C to canon
    int h;
};

CanonWitness canonical_with_witness(const vector<int>& C) {
    int m = (int)C.size();
    int cmin = 99;
    vector<array<int, 6>> sig(static_cast<size_t>(m));
    for (int i = 0; i < m; ++i) sig[static_cast<size_t>(i)].fill(0);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            int ct = ctype_mat[C[static_cast<size_t>(i)]][C[static_cast<size_t>(j)]];
            if (ct < cmin) cmin = ct;
            sig[static_cast<size_t>(i)][static_cast<size_t>(ct)]++;
            sig[static_cast<size_t>(j)][static_cast<size_t>(ct)]++;
        }
    }
    pair<array<int, 6>, array<int, 6>> best_ps;
    bool has_ps = false;
    vector<pair<int, int>> cands;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (i == j || ctype_mat[C[static_cast<size_t>(i)]][C[static_cast<size_t>(j)]] != cmin) continue;
            auto ps = make_pair(sig[static_cast<size_t>(i)], sig[static_cast<size_t>(j)]);
            if (!has_ps || ps < best_ps) {
                has_ps = true; best_ps = ps;
                cands.clear(); cands.push_back({i, j});
            } else if (ps == best_ps) {
                cands.push_back({i, j});
            }
        }
    }
    CanonWitness best;
    best.g = 0; best.h = 0;
    vector<int> cur(static_cast<size_t>(m));
    vector<int> shifted(static_cast<size_t>(m)), base(static_cast<size_t>(m));
    for (auto [xi, yi] : cands) {
        int ix = inv_s6[C[static_cast<size_t>(xi)]];
        for (int k = 0; k < m; ++k) shifted[static_cast<size_t>(k)] = mul_s6[ix][C[static_cast<size_t>(k)]];
        int h0 = conj_to_rep[shifted[static_cast<size_t>(yi)]];
        int ih0 = inv_s6[h0];
        for (int k = 0; k < m; ++k) base[static_cast<size_t>(k)] = mul_s6[mul_s6[h0][shifted[static_cast<size_t>(k)]]][ih0];
        for (int s : stab_c[cmin]) {
            int is = inv_s6[s];
            for (int k = 0; k < m; ++k) cur[static_cast<size_t>(k)] = mul_s6[mul_s6[s][base[static_cast<size_t>(k)]]][is];
            sort(cur.begin(), cur.end());
            if (best.canon.empty() || cur < best.canon) {
                best.canon = cur;
                // x -> s * h0 * ix * x * ih0 * is
                best.g = mul_s6[mul_s6[s][h0]][ix];
                best.h = mul_s6[ih0][is];
            }
        }
    }
    return best;
}

struct CatalogIndex {
    vector<vector<int>> reps;
    struct Entry {
        uint16_t rep_id;
        int inv_g_rep;
        int inv_h_rep;
    };
    map<vector<int>, Entry> lookup;

    void load(const string& path, int expected_k) {
        ifstream fin(path);
        if (!fin.is_open()) { cerr << "ERROR: cannot open " << path << "\n"; exit(1); }
        string line;
        while (getline(fin, line)) {
            if (line.empty()) continue;
            istringstream iss(line);
            vector<int> c;
            int x;
            while (iss >> x) c.push_back(x);
            if ((int)c.size() != expected_k) { cerr << "ERROR: wrong length in " << path << "\n"; exit(1); }
            sort(c.begin(), c.end());
            uint16_t id = static_cast<uint16_t>(reps.size());
            reps.push_back(c);
            auto cw = canonical_with_witness(c);
            lookup[cw.canon] = {id, inv_s6[cw.g], inv_s6[cw.h]};
        }
    }

    // Returns (rep_id, g, h) such that g * C * h == reps[rep_id]
    array<uint16_t, 3> find_witness(const vector<int>& C) const {
        auto cw = canonical_with_witness(C);
        auto it = lookup.find(cw.canon);
        if (it == lookup.end()) {
            cerr << "ERROR: found clique not in catalog! size=" << C.size() << "\n";
            exit(1);
        }
        int g = mul_s6[it->second.inv_g_rep][cw.g];
        int h = mul_s6[cw.h][it->second.inv_h_rep];
        return {it->second.rep_id, static_cast<uint16_t>(g), static_cast<uint16_t>(h)};
    }
};

inline void put_var(vector<uint8_t>& buf, uint32_t v) {
    while (v >= 0x80u) { buf.push_back(static_cast<uint8_t>((v & 0x7Fu) | 0x80u)); v >>= 7; }
    buf.push_back(static_cast<uint8_t>(v));
}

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

struct OrbitEmitter {
    int nv = 0, nwords = 0;
    uint64_t g[MAXV][SW];
    int orig_id[MAXV];
    int fixed0 = 0, fixed1 = 0, fixed2 = 0;
    const CatalogIndex* cat = nullptr;
    vector<int> cur;
    vector<uint8_t> buf;
    long long branch_nodes = 0;
    long long cliques_emitted = 0;

    void init(const vector<int>& verts, int min_ct, int f0, int f1, int f2, const CatalogIndex* cidx) {
        fixed0 = f0; fixed1 = f1; fixed2 = f2; cat = cidx;
        nv = (int)verts.size();
        if (nv > MAXV) { cerr << "ERROR: nv=" << nv << " > MAXV\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        vector<array<uint64_t, SW>> tg(static_cast<size_t>(nv), array<uint64_t, SW>{});
        vector<int> deg(static_cast<size_t>(nv), 0);
        for (int i = 0; i < nv; ++i) {
            for (int j = i + 1; j < nv; ++j) {
                if (ctype_mat[verts[static_cast<size_t>(i)]][verts[static_cast<size_t>(j)]] >= min_ct) {
                    tg[static_cast<size_t>(i)][j >> 6] |= (1ULL << (j & 63));
                    tg[static_cast<size_t>(j)][i >> 6] |= (1ULL << (i & 63));
                    deg[static_cast<size_t>(i)]++;
                    deg[static_cast<size_t>(j)]++;
                }
            }
        }
        // MCS degeneracy ordering
        vector<int> perm(static_cast<size_t>(nv));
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
                            while (m) { int u = (w << 6) | __builtin_ctzll(m); m &= m - 1; if (alive[static_cast<size_t>(u)]) best_ex += rdeg[static_cast<size_t>(u)]; }
                        }
                    }
                    int ex = 0;
                    for (int w = 0; w < nwords; ++w) {
                        uint64_t m = tg[static_cast<size_t>(v)][w];
                        while (m) { int u = (w << 6) | __builtin_ctzll(m); m &= m - 1; if (alive[static_cast<size_t>(u)]) ex += rdeg[static_cast<size_t>(u)]; }
                    }
                    if (ex < best_ex) { best_ex = ex; best_v = v; }
                }
            }
            perm[static_cast<size_t>(pos)] = best_v;
            alive[static_cast<size_t>(best_v)] = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = tg[static_cast<size_t>(best_v)][w];
                while (m) {
                    int u = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (alive[static_cast<size_t>(u)]) rdeg[static_cast<size_t>(u)]--;
                }
            }
        }
        buf.clear();
        for (int i = 0; i < nv; ++i) put_u16(buf, static_cast<uint16_t>(perm[static_cast<size_t>(i)]));
        for (int i = 0; i < nv; ++i) {
            orig_id[i] = verts[static_cast<size_t>(perm[static_cast<size_t>(i)])];
            memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        }
        for (int i = 0; i < nv; ++i) {
            int oi = perm[static_cast<size_t>(i)];
            for (int j = i + 1; j < nv; ++j) {
                int oj = perm[static_cast<size_t>(j)];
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

    void emit_clique() {
        vector<int> full;
        full.reserve(3 + cur.size());
        full.push_back(fixed0);
        full.push_back(fixed1);
        full.push_back(fixed2);
        for (int v : cur) full.push_back(orig_id[v]);
        auto w = cat->find_witness(full);
        put_u16(buf, w[0]);
        put_u16(buf, w[1]);
        put_u16(buf, w[2]);
        cliques_emitted++;
    }

    void expand(const uint64_t P[SW], int p_cnt, int need) {
        if (need == 0) { emit_clique(); return; }
        if (p_cnt < need) return;
        if (need == 1) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = P[w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    cur.push_back(v);
                    emit_clique();
                    cur.pop_back();
                }
            }
            return;
        }
        // Greedy sequential coloring + Tomita Re-NUMBER for colors >= need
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
        if (max_c < need) return; // 0-byte leaf!

        vector<uint16_t> bverts;
        for (int c = max_c; c >= need; --c) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = C[c][w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    bverts.push_back(static_cast<uint16_t>(v));
                }
            }
        }
        branch_nodes++;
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
        for (uint16_t v : bverts) put_var(buf, static_cast<uint32_t>(p_cnt - 1 - rank_of[v]));

        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        for (uint16_t bv : bverts) {
            int v = bv;
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            uint64_t nextP[SW];
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) {
                nextP[w] = P_rem[w] & g[v][w];
                cnt += __builtin_popcountll(nextP[w]);
            }
            if (cnt >= need - 1) {
                cur.push_back(v);
                expand(nextP, cnt, need - 1);
                cur.pop_back();
            }
        }
    }

    void run(int need) {
        cur.clear();
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        expand(P, nv, need);
    }
};

int main() {
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(min(4, omp_get_max_threads()));
    double t0 = omp_get_wtime();
    init_s6();

    CatalogIndex cat18, cat17, cat16;
    cat18.load("../scripts/all_m65_18.txt", 18);
    cat17.load("../scripts/all_m65_17.txt", 17);
    cat16.load("../scripts/all_m65_16.txt", 16);
    cout << "Loaded catalogs: 18->" << cat18.reps.size()
         << ", 17->" << cat17.reps.size()
         << ", 16->" << cat16.reps.size() << endl;

    vector<uint8_t> out;
    const char magic[8] = {'S','6','C','E','R','T','0','1'};
    out.insert(out.end(), magic, magic + 8);
    put_u32(out, static_cast<uint32_t>(cat18.reps.size()));
    put_u32(out, static_cast<uint32_t>(cat17.reps.size()));
    put_u32(out, static_cast<uint32_t>(cat16.reps.size()));

    const int ks[3] = {18, 17, 16};
    const CatalogIndex* cats[3] = {&cat18, &cat17, &cat16};

    for (int ki = 0; ki < 3; ++ki) {
        int k = ks[ki];
        long long k_nodes = 0, k_cliques = 0;
        size_t start_sz = out.size();
        for (int c = 0; c < 6; ++c) {
            int p2 = rep_c[c];
            vector<int> cand;
            for (int z = 1; z < N6; ++z)
                if (z != p2 && ctype_mat[0][z] >= c && ctype_mat[p2][z] >= c) cand.push_back(z);
            vector<uint8_t> vis(N6, 0);
            vector<vector<int>> orbits;
            for (int z : cand) {
                if (vis[static_cast<size_t>(z)]) continue;
                vector<int> orb;
                for (int g : stab_c[c]) {
                    int zi = mul_s6[mul_s6[g][z]][inv_s6[g]];
                    if (!vis[static_cast<size_t>(zi)]) { vis[static_cast<size_t>(zi)] = 1; orb.push_back(zi); }
                }
                sort(orb.begin(), orb.end());
                orbits.push_back(orb);
            }
            put_u32(out, static_cast<uint32_t>(orbits.size()));

            vector<vector<uint8_t>> orb_bufs(orbits.size());
            vector<int> orb_nv(orbits.size(), 0);
            long long c_nodes = 0, c_cliques = 0;
            #pragma omp parallel for schedule(dynamic) reduction(+:c_nodes, c_cliques)
            for (size_t oi = 0; oi < orbits.size(); ++oi) {
                int z3 = orbits[oi][0];
                vector<int> sub;
                for (size_t oj = oi; oj < orbits.size(); ++oj)
                    for (int w : orbits[oj]) if (w != z3 && ctype_mat[z3][w] >= c) sub.push_back(w);
                sort(sub.begin(), sub.end());
                orb_nv[oi] = (int)sub.size();
                if ((int)sub.size() < k - 3) continue;
                OrbitEmitter em;
                em.init(sub, c, 0, p2, z3, cats[ki]);
                em.run(k - 3);
                orb_bufs[oi] = std::move(em.buf);
                c_nodes += em.branch_nodes;
                c_cliques += em.cliques_emitted;
            }
            for (size_t oi = 0; oi < orbits.size(); ++oi) {
                if (orb_nv[oi] < k - 3) continue;
                put_u32(out, static_cast<uint32_t>(orb_bufs[oi].size()));
                out.insert(out.end(), orb_bufs[oi].begin(), orb_bufs[oi].end());
            }
            k_nodes += c_nodes;
            k_cliques += c_cliques;
        }
        cout << "Emitted k=" << k << ": branch_nodes=" << k_nodes
             << ", cliques_witnessed=" << k_cliques
             << ", bytes=" << (out.size() - start_sz) << endl;
    }

    ofstream fout("s6_cert.bin", ios::binary);
    if (!fout.is_open()) { cerr << "ERROR: cannot open s6_cert.bin for writing\n"; return 1; }
    fout.write(reinterpret_cast<const char*>(out.data()), static_cast<streamsize>(out.size()));
    fout.close();
    cout << "Wrote s6_cert.bin (" << out.size() << " bytes = "
         << fixed << setprecision(3) << (static_cast<double>(out.size()) / 1e6)
         << " MB) in " << setprecision(2) << (omp_get_wtime() - t0) << "s!" << endl;
    return 0;
}
