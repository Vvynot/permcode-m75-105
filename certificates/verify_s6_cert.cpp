// Independent ZERO-SEARCH verifier for S_6 classification certificates (s6_cert.bin).
// Verifies with ZERO backtracking/search:
//   1. Validity & distinctness of all codes in ../scripts/all_m65_18.txt (12),
//      ../scripts/all_m65_17.txt (229), ../scripts/all_m65_16.txt (6,431).
//   2. M(6, 5) = 18 (0 valid extensions of any size-18 code to size 19).
//   3. 100% completeness of all three catalogs via explicit branch-tree +
//      verified independent-set coloring + explicit (g, h) in S_6 x S_6 witnesses.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static constexpr int N6 = 720;
static constexpr int MAXV = 550;
static constexpr int SW = 9;

static uint8_t p6[N6][6];
static int inv_s6[N6], mul_s6[N6][N6], dist_s6[N6][N6], ctype_mat[N6][N6];
static int rep_c[6];
static vector<int> stab_c[6];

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

static void init_s6() {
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
            ctype_mat[i][j] = (i == j) ? -1 : cycle_type_id6(p6[i], p6[j]);
        }
    }
    for (int c = 0; c < 6; ++c) {
        rep_c[c] = -1;
        for (int i = 1; i < N6; ++i) if (ctype_mat[0][i] == c) { rep_c[c] = i; break; }
        for (int g = 0; g < N6; ++g)
            if (mul_s6[mul_s6[g][rep_c[c]]][inv_s6[g]] == rep_c[c]) stab_c[c].push_back(g);
    }
}

static vector<vector<int>> load_and_verify_catalog(const string& path, int k) {
    ifstream fin(path);
    if (!fin.is_open()) { cerr << "FAIL: cannot open " << path << "\n"; exit(1); }
    vector<vector<int>> reps;
    set<vector<int>> uniq;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        vector<int> c;
        int x;
        while (iss >> x) {
            if (x < 0 || x >= N6) { cerr << "FAIL: invalid perm id in " << path << "\n"; exit(1); }
            c.push_back(x);
        }
        if ((int)c.size() != k) { cerr << "FAIL: wrong code length in " << path << "\n"; exit(1); }
        sort(c.begin(), c.end());
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (dist_s6[c[static_cast<size_t>(i)]][c[static_cast<size_t>(j)]] < 5) {
                    cerr << "FAIL: invalid (6,5)-code in " << path << "\n"; exit(1);
                }
            }
        }
        if (!uniq.insert(c).second) { cerr << "FAIL: duplicate code in " << path << "\n"; exit(1); }
        reps.push_back(c);
    }
    return reps;
}

struct Reader {
    const uint8_t* data;
    size_t size, pos;
    uint32_t get_var() {
        uint32_t v = 0, shift = 0;
        while (true) {
            if (pos >= size) { cerr << "FAIL: unexpected EOF reading varint\n"; exit(1); }
            uint8_t b = data[pos++];
            v |= static_cast<uint32_t>(b & 0x7Fu) << shift;
            if (!(b & 0x80u)) return v;
            shift += 7;
            if (shift > 28) { cerr << "FAIL: corrupt varint\n"; exit(1); }
        }
    }
    uint16_t get_u16() {
        if (pos + 2 > size) { cerr << "FAIL: unexpected EOF reading u16\n"; exit(1); }
        uint16_t v = static_cast<uint16_t>(data[pos] | (data[pos + 1] << 8));
        pos += 2;
        return v;
    }
    uint32_t get_u32() {
        if (pos + 4 > size) { cerr << "FAIL: unexpected EOF reading u32\n"; exit(1); }
        uint32_t v = static_cast<uint32_t>(data[pos]) |
                     (static_cast<uint32_t>(data[pos + 1]) << 8) |
                     (static_cast<uint32_t>(data[pos + 2]) << 16) |
                     (static_cast<uint32_t>(data[pos + 3]) << 24);
        pos += 4;
        return v;
    }
};

struct OrbitVerifier {
    int nv = 0, nwords = 0;
    uint64_t g[MAXV][SW];
    int orig_id[MAXV];
    int fixed0 = 0, fixed1 = 0, fixed2 = 0;
    const vector<vector<int>>* catalog = nullptr;
    vector<int> cur;
    long long branch_nodes = 0, color_checks = 0, cliques_verified = 0;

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

    // Polynomial independent-set coloring check (NO search):
    // Returns true ONLY if R is explicitly partitioned into <= max_colors
    // verified independent sets whose union equals R (Pigeonhole Principle).
    bool verify_color_lt(const uint64_t R[SW], int max_colors) {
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
        // Explicit independent-set & exact-coverage check:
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

    void verify_clique_witness(Reader& rd) {
        uint16_t rep_id = rd.get_u16();
        uint16_t g_id = rd.get_u16();
        uint16_t h_id = rd.get_u16();
        if (rep_id >= catalog->size() || g_id >= N6 || h_id >= N6) {
            cerr << "FAIL: invalid clique witness indices\n"; exit(1);
        }
        vector<int> img;
        img.reserve(3 + cur.size());
        auto map_el = [&](int x) { return mul_s6[mul_s6[g_id][x]][h_id]; };
        img.push_back(map_el(fixed0));
        img.push_back(map_el(fixed1));
        img.push_back(map_el(fixed2));
        for (int v : cur) img.push_back(map_el(orig_id[v]));
        sort(img.begin(), img.end());
        if (img != (*catalog)[rep_id]) {
            cerr << "FAIL: (g, h) witness does not map clique to catalog[" << rep_id << "]\n";
            exit(1);
        }
        cliques_verified++;
    }

    void verify_node(Reader& rd, const uint64_t P[SW], int p_cnt, int need) {
        if (need == 0) { verify_clique_witness(rd); return; }
        if (p_cnt < need) return;
        if (need == 1) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t m = P[w];
                while (m) {
                    int v = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    cur.push_back(v);
                    verify_clique_witness(rd);
                    cur.pop_back();
                }
            }
            return;
        }
        if (verify_color_lt(P, need - 1)) return; // 0-byte verified leaf!

        uint32_t m = rd.get_var();
        if (m == 0 || m > static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: invalid branch count\n"; exit(1); }
        branch_nodes++;
        int plist[MAXV];
        int p_pos = 0;
        for (int w = 0; w < nwords; ++w) {
            uint64_t mask = P[w];
            while (mask) {
                plist[p_pos++] = (w << 6) | __builtin_ctzll(mask);
                mask &= mask - 1;
            }
        }
        vector<uint16_t> bverts(m);
        for (uint32_t i = 0; i < m; ++i) {
            uint32_t r = rd.get_var();
            if (r >= static_cast<uint32_t>(p_cnt)) { cerr << "FAIL: branch rank out of range\n"; exit(1); }
            bverts[i] = static_cast<uint16_t>(plist[p_cnt - 1 - static_cast<int>(r)]);
        }

        uint64_t P_rem[SW];
        memcpy(P_rem, P, sizeof(uint64_t) * static_cast<size_t>(nwords));
        vector<array<uint64_t, SW>> P_after(m);
        for (uint32_t i = 0; i < m; ++i) {
            int v = bverts[i];
            if (v < 0 || v >= nv || !((P_rem[v >> 6] >> (v & 63)) & 1ULL)) {
                cerr << "FAIL: branch vertex " << v << " not in remaining candidate set\n";
                exit(1);
            }
            P_rem[v >> 6] &= ~(1ULL << (v & 63));
            for (int w = 0; w < nwords; ++w) P_after[i][static_cast<size_t>(w)] = P_rem[w];
        }
        if (!verify_color_lt(P_rem, need - 1)) {
            cerr << "FAIL: residual set after branching is NOT (need-1)-colorable!\n";
            exit(1);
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
                verify_node(rd, nextP, cnt, need - 1);
                cur.pop_back();
            }
        }
    }

    void verify_orbit(Reader& rd, const vector<int>& verts, int min_ct,
                      int f0, int f1, int f2, int need, const vector<vector<int>>* cat) {
        fixed0 = f0; fixed1 = f1; fixed2 = f2; catalog = cat;
        nv = (int)verts.size();
        if (nv > MAXV) { cerr << "FAIL: nv > MAXV\n"; exit(1); }
        nwords = (nv + 63) >> 6;
        uint32_t blob_len = rd.get_u32();
        size_t blob_end = rd.pos + blob_len;
        if (blob_end > rd.size) { cerr << "FAIL: truncated orbit blob\n"; exit(1); }

        vector<uint8_t> seen(static_cast<size_t>(nv), 0);
        for (int i = 0; i < nv; ++i) {
            uint16_t pi = rd.get_u16();
            if (pi >= nv || seen[pi]) { cerr << "FAIL: invalid vertex permutation\n"; exit(1); }
            seen[pi] = 1;
            orig_id[i] = verts[pi];
            memset(g[i], 0, sizeof(uint64_t) * static_cast<size_t>(nwords));
        }
        for (int i = 0; i < nv; ++i) {
            for (int j = i + 1; j < nv; ++j) {
                if (ctype_mat[orig_id[i]][orig_id[j]] >= min_ct) {
                    g[i][j >> 6] |= (1ULL << (j & 63));
                    g[j][i >> 6] |= (1ULL << (i & 63));
                }
            }
        }
        cur.clear();
        uint64_t P[SW] = {0};
        for (int i = 0; i < nv; ++i) P[i >> 6] |= (1ULL << (i & 63));
        verify_node(rd, P, nv, need);
        if (rd.pos != blob_end) {
            cerr << "FAIL: orbit blob trailing/unconsumed bytes\n"; exit(1);
        }
    }
};

int main(int argc, char** argv) {
    string cert_path = (argc >= 2) ? argv[1] : "s6_cert.bin";
    init_s6();

    auto cat18 = load_and_verify_catalog("../scripts/all_m65_18.txt", 18);
    auto cat17 = load_and_verify_catalog("../scripts/all_m65_17.txt", 17);
    auto cat16 = load_and_verify_catalog("../scripts/all_m65_16.txt", 16);
    if (cat18.size() != 12 || cat17.size() != 229 || cat16.size() != 6431) {
        cerr << "FAIL: unexpected catalog counts\n"; return 1;
    }

    // Verify M(6, 5) = 18: zero extensions of any size-18 code to size 19
    for (size_t ci = 0; ci < cat18.size(); ++ci) {
        for (int z = 0; z < N6; ++z) {
            bool ext = true;
            for (int x : cat18[ci]) if (dist_s6[z][x] < 5) { ext = false; break; }
            if (ext) { cerr << "FAIL: size-18 code #" << ci << " extends to 19!\n"; return 1; }
        }
    }
    cout << "[1/2] PASS: All 3 S_6 catalogs valid (12, 229, 6431), 0 size-18 codes extend to 19." << endl;

    ifstream fcert(cert_path, ios::binary | ios::ate);
    if (!fcert.is_open()) { cerr << "FAIL: cannot open " << cert_path << "\n"; return 1; }
    size_t fsz = static_cast<size_t>(fcert.tellg());
    fcert.seekg(0);
    vector<uint8_t> data(fsz);
    if (!fcert.read(reinterpret_cast<char*>(data.data()), static_cast<streamsize>(fsz))) {
        cerr << "FAIL: failed reading " << cert_path << "\n"; return 1;
    }
    Reader rd{data.data(), data.size(), 0};
    if (fsz < 20 || memcmp(data.data(), "S6CERT01", 8) != 0) {
        cerr << "FAIL: invalid certificate magic\n"; return 1;
    }
    rd.pos = 8;
    if (rd.get_u32() != 12 || rd.get_u32() != 229 || rd.get_u32() != 6431) {
        cerr << "FAIL: header catalog count mismatch\n"; return 1;
    }

    const int ks[3] = {18, 17, 16};
    const vector<vector<int>>* cats[3] = {&cat18, &cat17, &cat16};
    OrbitVerifier ov;

    for (int ki = 0; ki < 3; ++ki) {
        int k = ks[ki];
        long long prev_b = ov.branch_nodes, prev_c = ov.color_checks, prev_q = ov.cliques_verified;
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
            uint32_t cert_orbs = rd.get_u32();
            if (cert_orbs != orbits.size()) { cerr << "FAIL: orbit count mismatch\n"; return 1; }
            for (size_t oi = 0; oi < orbits.size(); ++oi) {
                int z3 = orbits[oi][0];
                vector<int> sub;
                for (size_t oj = oi; oj < orbits.size(); ++oj)
                    for (int w : orbits[oj]) if (w != z3 && ctype_mat[z3][w] >= c) sub.push_back(w);
                sort(sub.begin(), sub.end());
                if ((int)sub.size() < k - 3) continue;
                ov.verify_orbit(rd, sub, c, 0, p2, z3, k - 3, cats[ki]);
            }
        }
        cout << "  PASS k=" << k << " completeness: branch_nodes=" << (ov.branch_nodes - prev_b)
             << ", indep_set_color_checks=" << (ov.color_checks - prev_c)
             << ", cliques_witnessed=" << (ov.cliques_verified - prev_q) << endl;
    }
    if (rd.pos != rd.size) { cerr << "FAIL: trailing bytes in certificate\n"; return 1; }
    cout << "[2/2] ALL S_6 COMPLETENESS CERTIFICATES PASSED (ZERO SEARCH)!" << endl;
    cout << "  PROVEN: M(6,5)=18; all_m65_18.txt (12), all_m65_17.txt (229), all_m65_16.txt (6431) are 100% complete." << endl;
    return 0;
}
