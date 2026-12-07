#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

static inline uint32_t gf_mul(uint32_t a, uint32_t b, uint32_t poly, int deg) {
    uint32_t r = 0, top = 1u << deg;
    while (b) {
        if (b & 1u) r ^= a;
        a <<= 1;
        if (a & top) a ^= poly;
        b >>= 1;
    }
    return r;
}

static inline uint32_t gf_pow(uint32_t a, uint64_t e, uint32_t poly, int deg) {
    uint32_t r = 1;
    while (e) {
        if (e & 1u) r = gf_mul(r, a, poly, deg);
        a = gf_mul(a, a, poly, deg);
        e >>= 1;
    }
    return r;
}

static inline int gf_trace(uint32_t a, uint32_t poly, int deg) {
    uint32_t t = 0, c = a;
    for (int i = 0; i < deg; ++i) {
        t ^= c;
        c = gf_mul(c, c, poly, deg);
    }
    return (int)(t & 1u);
}

static bool verify_sidon_bitset(const std::vector<uint32_t>& M, int n) {
    uint64_t N = 1ULL << n;
    std::vector<uint64_t> el((N + 63) >> 6, 0), df((N + 63) >> 6, 0);
    for (uint32_t x : M) {
        if (x >= N) return false;
        uint64_t bit = 1ULL << (x & 63);
        if (el[x >> 6] & bit) return false;
        el[x >> 6] |= bit;
    }
    const size_t m = M.size();
    for (size_t i = 0; i < m; ++i) {
        uint32_t xi = M[i];
        for (size_t j = i + 1; j < m; ++j) {
            uint32_t d = xi ^ M[j];
            if (d == 0) return false;
            uint64_t bit = 1ULL << (d & 63);
            if (df[d >> 6] & bit) return false;
            df[d >> 6] |= bit;
        }
    }
    return true;
}

static int f2_rank_shifted(const std::vector<uint32_t>& M) {
    if (M.empty()) return 0;
    uint32_t s = M[0];
    uint32_t bas[32];
    int nb = 0;
    for (uint32_t x : M) {
        uint32_t v = x ^ s;
        for (int b = 0; b < nb; ++b)
            if ((v ^ bas[b]) < v) v ^= bas[b];
        if (v) {
            bas[nb++] = v;
            for (int b = nb - 1; b > 0 && bas[b] > bas[b - 1]; --b) std::swap(bas[b], bas[b - 1]);
        }
    }
    return nb;
}

static std::vector<uint32_t> load_set(const std::string& path) {
    std::ifstream in(path);
    std::vector<uint32_t> res;
    std::string line;
    while (std::getline(in, line)) {
        size_t p = line.find_first_not_of(" \t\r\n");
        if (p == std::string::npos || line[p] == '#') continue;
        if (line.find('=') != std::string::npos) continue;
        res.push_back((uint32_t)std::stoul(line.substr(p)));
    }
    return res;
}

static void save_set(const std::string& path, std::vector<uint32_t> M, const std::string& hdr) {
    std::sort(M.begin(), M.end());
    std::ofstream out(path);
    out << "# " << hdr << "\n";
    for (uint32_t x : M) out << x << "\n";
}

// Compute F_2 nullspace basis of masks[0..nm-1] inside F_2^m.
// Returns basis vectors in null_bas[0..dim-1].
static int nullspace_basis(const uint32_t* masks, int nm, int m, uint32_t* null_bas) {
    uint32_t rows[32];
    int r = 0;
    int piv_col[32];
    bool is_piv[32] = {};
    for (int i = 0; i < nm; ++i) {
        uint32_t v = masks[i];
        for (int k = 0; k < r; ++k)
            if ((v >> piv_col[k]) & 1u) v ^= rows[k];
        if (!v) continue;
        int pc = __builtin_ctz(v);
        for (int k = 0; k < r; ++k)
            if ((rows[k] >> pc) & 1u) rows[k] ^= v;
        rows[r] = v;
        piv_col[r] = pc;
        is_piv[pc] = true;
        ++r;
    }
    int dim = 0;
    for (int c = 0; c < m; ++c) {
        if (is_piv[c]) continue;
        uint32_t vec = 1u << c;
        for (int k = 0; k < r; ++k)
            if ((rows[k] >> c) & 1u) vec |= (1u << piv_col[k]);
        null_bas[dim++] = vec;
    }
    return dim;
}

// Precomputed optimal binary Sidon sets S_opt[d] in F_2^d for d = 0..10
static std::vector<uint32_t> S_opt[11];
static const int S_max_known[12] = {1, 2, 3, 4, 6, 7, 9, 12, 18, 24, 34, 48};

static void init_optimal_sidon(const std::string& dir) {
    S_opt[0] = {0};
    S_opt[1] = {0, 1};
    S_opt[2] = {0, 1, 2};
    S_opt[3] = {0, 1, 2, 4};
    // d=4: size 6 (U_5 U {0} in F_16, poly x^4+x+1 = 0x13)
    {
        uint32_t p = 0x13, g = gf_pow(2, 3, p, 4), c = 1;
        S_opt[4] = {0};
        for (int i = 0; i < 5; ++i) { S_opt[4].push_back(c); c = gf_mul(c, g, p, 4); }
    }
    // d=5: size 7 (our theorem k=1!)
    S_opt[5] = {0, 1, 2, 4, 8, 16, 31}; // Wait: verify!
    // d=6: size 9 (U_9 in F_64, poly x^6+x+1 = 0x43)
    {
        uint32_t p = 0x43, g = gf_pow(2, 7, p, 6), c = 1;
        S_opt[6].clear();
        for (int i = 0; i < 9; ++i) { S_opt[6].push_back(c); c = gf_mul(c, g, p, 6); }
    }
    // d=7: size 12 (hyperplane intersection of G_{x^3} on F_16, poly x^4+x+1 = 0x13)
    {
        uint32_t p = 0x13;
        std::vector<uint32_t> G(16);
        for (uint32_t x = 0; x < 16; ++x) G[x] = (x << 4) | (x ? gf_pow(x, 3, p, 4) : 0);
        for (uint32_t a = 1; a < 256; ++a) {
            std::vector<uint32_t> s0, s1;
            for (uint32_t g : G) ((__builtin_popcount(g & a) & 1) ? s1 : s0).push_back(g);
            auto& pick = (s0.size() >= s1.size()) ? s0 : s1;
            if (pick.size() == 12) {
                uint32_t shift = pick[0];
                int drop = __builtin_ctz(a);
                S_opt[7].clear();
                for (uint32_t g : pick) {
                    uint32_t v = g ^ shift;
                    uint32_t lo = v & ((1u << drop) - 1);
                    uint32_t hi = v >> (drop + 1);
                    S_opt[7].push_back((hi << drop) | lo);
                }
                break;
            }
        }
    }
    S_opt[8] = load_set(dir + "/cal_n8_m18.txt");
    S_opt[9] = load_set(dir + "/cal_n9_m24.txt");
    S_opt[10] = load_set(dir + "/cal_n10_m34.txt");
    for (int d = 0; d <= 10; ++d) {
        assert((int)S_opt[d].size() == S_max_known[d]);
        assert(verify_sidon_bitset(S_opt[d], d));
    }
    std::cout << "[INIT] All optimal binary Sidon templates S_opt[0..10] verified!\n" << std::flush;
}

// Map S_opt[d] through a random invertible F_2-linear map into subspace spanned by bas[0..d-1], shifted by rand_off
static inline void random_embed(const uint32_t* bas, int d, std::mt19937_64& rng,
                                std::vector<uint32_t>& out, uint32_t shift) {
    // Generate random invertible d x d binary matrix on bas via random basis draw
    uint32_t img[12];
    uint32_t ech[12];
    for (int i = 0; i < d; ++i) {
        for (;;) {
            uint32_t mask = (uint32_t)(rng() & ((1u << d) - 1));
            if (!mask) continue;
            uint32_t v = mask;
            for (int k = 0; k < i; ++k)
                if ((v ^ ech[k]) < v) v ^= ech[k];
            if (v) {
                ech[i] = v;
                for (int k = i; k > 0 && ech[k] > ech[k - 1]; --k) std::swap(ech[k], ech[k - 1]);
                uint32_t w = 0;
                uint32_t mm = mask;
                while (mm) {
                    int b = __builtin_ctz(mm);
                    w ^= bas[b];
                    mm &= mm - 1;
                }
                img[i] = w;
                break;
            }
        }
    }
    const auto& tmpl = S_opt[d];
    out.resize(tmpl.size());
    for (size_t i = 0; i < tmpl.size(); ++i) {
        uint32_t x = tmpl[i], w = shift;
        while (x) {
            int b = __builtin_ctz(x);
            w ^= img[b];
            x &= x - 1;
        }
        out[i] = w;
    }
}

struct FiberConfig {
    int r;
    int pot;
    int total_dim;
    bool has_quad;
    std::vector<uint32_t> af;
    std::vector<uint32_t> tvec;
    std::vector<int> dims;
    std::vector<std::vector<uint32_t>> bas;
};

static bool solve_tvec(int m, int r, int want_tr, const std::vector<uint32_t>& af,
                       const std::vector<uint32_t>& inv_e, const std::vector<uint32_t>& dual_mask,
                       std::mt19937_64& rng, std::vector<uint32_t>& tvec) {
    tvec.assign(r, 0);
    if (want_tr == 0) return true;
    const int nvars = (r - 1) * m;
    assert(nvars <= 128);
    struct Row { uint64_t lo = 0, hi = 0; int rhs = 0; };
    auto set_bit = [](Row& rw, int bit) {
        if (bit < 64) rw.lo |= (1ULL << bit); else rw.hi |= (1ULL << (bit - 64));
    };
    auto get_bit = [](const Row& rw, int bit) -> int {
        return (bit < 64) ? (int)((rw.lo >> bit) & 1ULL) : (int)((rw.hi >> (bit - 64)) & 1ULL);
    };
    std::vector<Row> rows;
    rows.reserve(r * (r - 1) / 2);
    for (int i = 0; i < r; ++i) {
        for (int j = i + 1; j < r; ++j) {
            uint32_t dm = dual_mask[inv_e[af[i] ^ af[j]]];
            Row rw;
            rw.rhs = 1;
            for (int b = 0; b < m; ++b) if ((dm >> b) & 1u) {
                if (i > 0) set_bit(rw, (i - 1) * m + b);
                if (j > 0) set_bit(rw, (j - 1) * m + b);
            }
            rows.push_back(rw);
        }
    }
    int piv_col[128];
    int pr = 0;
    for (int col = 0; col < nvars && pr < (int)rows.size(); ++col) {
        int sel = -1;
        for (int i = pr; i < (int)rows.size(); ++i) if (get_bit(rows[i], col)) { sel = i; break; }
        if (sel < 0) continue;
        std::swap(rows[pr], rows[sel]);
        for (int i = 0; i < (int)rows.size(); ++i) if (i != pr && get_bit(rows[i], col)) {
            rows[i].lo ^= rows[pr].lo;
            rows[i].hi ^= rows[pr].hi;
            rows[i].rhs ^= rows[pr].rhs;
        }
        piv_col[pr++] = col;
    }
    for (int i = pr; i < (int)rows.size(); ++i) if (rows[i].rhs) return false;
    uint64_t xlo = rng(), xhi = rng();
    for (int i = 0; i < pr; ++i) {
        int pc = piv_col[i];
        if (pc < 64) xlo &= ~(1ULL << pc); else xhi &= ~(1ULL << (pc - 64));
    }
    for (int i = 0; i < pr; ++i) {
        int val = rows[i].rhs ^ ((__builtin_popcountll(rows[i].lo & xlo) + __builtin_popcountll(rows[i].hi & xhi)) & 1);
        int pc = piv_col[i];
        if (val) { if (pc < 64) xlo |= (1ULL << pc); else xhi |= (1ULL << (pc - 64)); }
    }
    for (int i = 1; i < r; ++i) {
        uint32_t v = 0;
        for (int b = 0; b < m; ++b) {
            int bit = (i - 1) * m + b;
            int bv = (bit < 64) ? (int)((xlo >> bit) & 1ULL) : (int)((xhi >> (bit - 64)) & 1ULL);
            if (bv) v |= (1u << b);
        }
        tvec[i] = v;
    }
    return true;
}

static void run_dimension(int m, uint32_t poly, uint32_t exp, int r_min, int r_max,
                          int standing_rec, int target_B_save, double find_sec, double pack_sec,
                          const std::string& label, const std::string& out_dir,
                          bool allow_quad = false) {
    const uint32_t K = 1u << m;
    const uint32_t ord = K - 1;
    const int want_tr = (m & 1) ^ 1;
    const int n_full = 2 * m + 1;

    std::vector<uint8_t> tr_tab(K, 0);
    std::vector<uint32_t> inv_e(K, 0);
    // Exact inverse lookup: inv_e_roots[c] = all u in 1..K-1 with u^{-exp} == c
    std::vector<uint32_t> root_cnt(K, 0);
    std::vector<uint32_t> root_vals(K * 4, 0); // gcd(exp, ord) <= 3 for x^3, x^9 on m<=12 (wait: gcd(9,255)=3, gcd(9,63)=9!)
    uint32_t g_exp = std::gcd(exp, ord);
    std::vector<std::vector<uint32_t>> roots(K);
    for (uint32_t x = 0; x < K; ++x) tr_tab[x] = (uint8_t)gf_trace(x, poly, m);
    for (uint32_t u = 1; u < K; ++u) {
        uint32_t c = gf_pow(u, ord - (exp % ord), poly, m);
        inv_e[u] = c;
        roots[c].push_back(u);
    }
    (void)g_exp; (void)root_cnt; (void)root_vals;

    std::vector<uint32_t> dual_mask(K, 0);
    for (uint32_t c = 0; c < K; ++c) {
        uint32_t mask = 0;
        for (int b = 0; b < m; ++b)
            if (tr_tab[gf_mul(1u << b, c, poly, m)]) mask |= (1u << b);
        dual_mask[c] = mask;
    }

    std::cout << "\n================================================================\n";
    std::cout << "[" << label << "] n=" << n_full << " (m=" << m << ", exp=" << exp
              << ", want_tr=" << want_tr << ", standing_rec=" << standing_rec
              << ", need |B|>" << (standing_rec - (int)K) << ")\n" << std::flush;

    // Phase 1: Discover top high-potential low-rank fiber configurations using EXACT inverse-cube lookup!
    std::vector<FiberConfig> top_cfgs;
    const size_t MAX_KEEP = 80;
    auto t_find = Clock::now();
    std::atomic<uint64_t> f_trials(0);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0xB16B00B512345678ULL ^ (uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL ^ (m * 997 + exp));
        std::vector<uint8_t> in_a(K, 0);
        std::vector<uint32_t> af;
        std::vector<uint32_t> tvec;
        uint64_t lt = 0;
        int min_pot_keep = 0;

        while (std::chrono::duration<double>(Clock::now() - t_find).count() < find_sec) {
            ++lt;
            int r = r_min + (int)(rng() % (r_max - r_min + 1));
            af.clear();
            af.push_back(0);
            in_a[0] = 1;
            int mode = (int)(lt % 4);
            // Fix a_1 = 1 (by multiplicative scaling symmetry of x^exp!)
            af.push_back(1);
            in_a[1] = 1;

            while ((int)af.size() < r) {
                uint32_t cand = 0;
                int cur = (int)af.size();
                if (mode != 3 && cur >= 3) {
                    // Pick an existing anchor fiber p and force (cand ^ af[p])^{-exp} into span of existing!
                    int anchor = (mode == 0) ? 0 : (int)(rng() % cur);
                    for (int tr = 0; tr < 12 && !cand; ++tr) {
                        uint32_t lc = 0;
                        int cnt = 0;
                        for (int j = 0; j < cur; ++j) if (j != anchor && (rng() & 1u)) {
                            lc ^= inv_e[af[anchor] ^ af[j]];
                            ++cnt;
                        }
                        if (cnt >= 2 && lc != 0 && !roots[lc].empty()) {
                            const auto& rv = roots[lc];
                            uint32_t u = rv[rng() % rv.size()];
                            uint32_t x = af[anchor] ^ u;
                            if (!in_a[x]) cand = x;
                        }
                    }
                }
                if (!cand && mode == 2 && cur >= 2) {
                    // Pick x maximizing exact count of fibers whose span already contains inv_e[x ^ af[j]]
                    int best_hits = -1;
                    for (int tr = 0; tr < 16; ++tr) {
                        uint32_t x = 2 + (uint32_t)(rng() % (K - 2));
                        if (in_a[x]) continue;
                        int hits = 0;
                        for (int p = 0; p < cur; ++p) {
                            uint32_t bas[16]; int nb = 0;
                            for (int j = 0; j < cur; ++j) if (j != p) {
                                uint32_t v = inv_e[af[p] ^ af[j]];
                                for (int k = 0; k < nb; ++k) if ((v ^ bas[k]) < v) v ^= bas[k];
                                if (v) { bas[nb++] = v; for (int k = nb - 1; k > 0 && bas[k] > bas[k-1]; --k) std::swap(bas[k], bas[k-1]); }
                            }
                            uint32_t vx = inv_e[af[p] ^ x];
                            for (int k = 0; k < nb; ++k) if ((vx ^ bas[k]) < vx) vx ^= bas[k];
                            if (vx == 0) ++hits;
                        }
                        if (hits > best_hits) { best_hits = hits; cand = x; if (hits >= 2) break; }
                    }
                }
                if (!cand) {
                    do { cand = 2 + (uint32_t)(rng() % (K - 2)); } while (in_a[cand]);
                }
                af.push_back(cand);
                in_a[cand] = 1;
            }
            for (uint32_t x : af) in_a[x] = 0;

            bool has_quad = false;
            for (int i = 0; i < r && !has_quad; ++i)
                for (int j = i + 1; j < r && !has_quad; ++j)
                    for (int p = i + 1; p < r && !has_quad; ++p)
                        for (int q = p + 1; q < r; ++q)
                            if (p != j && q != j && (af[i] ^ af[j]) == (af[p] ^ af[q])) { has_quad = true; break; }
            if (has_quad && !allow_quad) continue;

            // Compute exact dim(W_i) and potential sum BEFORE Gaussian elimination (super fast!)
            int pot = 0, tdim = 0;
            int dims[16];
            for (int i = 0; i < r; ++i) {
                uint32_t bas[16]; int nb = 0;
                for (int j = 0; j < r; ++j) if (j != i) {
                    uint32_t v = inv_e[af[i] ^ af[j]];
                    for (int k = 0; k < nb; ++k) if ((v ^ bas[k]) < v) v ^= bas[k];
                    if (v) { bas[nb++] = v; for (int k = nb - 1; k > 0 && bas[k] > bas[k-1]; --k) std::swap(bas[k], bas[k-1]); }
                }
                int dw = m - nb;
                dims[i] = dw;
                tdim += dw;
                pot += (dw <= 11) ? S_max_known[dw] : 48;
            }
            if (pot < min_pot_keep || pot <= standing_rec - (int)K) continue;

            // Hill-climb on fiber set af[] (try 1-fiber replacements using exact inverse-cube dependencies!)
            if (pot >= min_pot_keep && m >= 8) {
                for (int hc = 0; hc < 6; ++hc) {
                    int drop_i = 2 + (int)(rng() % (r - 2));
                    uint32_t old_a = af[drop_i];
                    int anchor = (int)(rng() % r);
                    if (anchor == drop_i) anchor = 0;
                    uint32_t lc = 0; int cnt = 0;
                    for (int j = 0; j < r; ++j) if (j != drop_i && j != anchor && (rng() & 1u)) {
                        lc ^= inv_e[af[anchor] ^ af[j]];
                        ++cnt;
                    }
                    if (cnt < 2 || !lc || roots[lc].empty()) continue;
                    uint32_t nx = af[anchor] ^ roots[lc][rng() % roots[lc].size()];
                    bool dup = false;
                    for (int j = 0; j < r; ++j) if (j != drop_i && af[j] == nx) { dup = true; break; }
                    if (dup) continue;
                    af[drop_i] = nx;
                    bool hq = false;
                    if (!allow_quad) {
                        for (int i = 0; i < r && !hq; ++i)
                            for (int j = i + 1; j < r && !hq; ++j)
                                for (int p = i + 1; p < r && !hq; ++p)
                                    for (int q = p + 1; q < r; ++q)
                                        if (p != j && q != j && (af[i] ^ af[j]) == (af[p] ^ af[q])) { hq = true; break; }
                    }
                    if (hq) { af[drop_i] = old_a; continue; }
                    int npot = 0, ntdim = 0, ndims[16];
                    for (int i = 0; i < r; ++i) {
                        uint32_t bas[16]; int nb = 0;
                        for (int j = 0; j < r; ++j) if (j != i) {
                            uint32_t v = inv_e[af[i] ^ af[j]];
                            for (int k = 0; k < nb; ++k) if ((v ^ bas[k]) < v) v ^= bas[k];
                            if (v) { bas[nb++] = v; for (int k = nb - 1; k > 0 && bas[k] > bas[k-1]; --k) std::swap(bas[k], bas[k-1]); }
                        }
                        int dw = m - nb;
                        ndims[i] = dw; ntdim += dw;
                        npot += (dw <= 11) ? S_max_known[dw] : 48;
                    }
                    if (npot > pot || (npot == pot && ntdim > tdim)) {
                        pot = npot; tdim = ntdim;
                        for (int i = 0; i < r; ++i) dims[i] = ndims[i];
                    } else {
                        af[drop_i] = old_a;
                    }
                }
            }

            if (!solve_tvec(m, r, want_tr, af, inv_e, dual_mask, rng, tvec)) continue;

            // Compute actual nullspace bases
            std::vector<uint32_t> saf = af;
            std::sort(saf.begin(), saf.end());

            #pragma omp critical
            {
                bool exists = false;
                for (const auto& c : top_cfgs) {
                    if (c.r == r && c.pot == pot) {
                        std::vector<uint32_t> ca = c.af;
                        std::sort(ca.begin(), ca.end());
                        if (ca == saf) { exists = true; break; }
                    }
                }
                if (!exists && (top_cfgs.size() < MAX_KEEP || pot > top_cfgs.back().pot)) {
                    FiberConfig fc;
                    fc.r = r; fc.pot = pot; fc.total_dim = tdim; fc.has_quad = has_quad;
                    fc.af = af; fc.tvec = tvec;
                    fc.dims.assign(dims, dims + r);
                    fc.bas.resize(r);
                    for (int i = 0; i < r; ++i) {
                        uint32_t masks[16]; int nm = 0;
                        for (int j = 0; j < r; ++j) if (j != i) masks[nm++] = dual_mask[inv_e[af[i] ^ af[j]]];
                        uint32_t nb_vec[16];
                        int dw = nullspace_basis(masks, nm, m, nb_vec);
                        assert(dw == dims[i]);
                        fc.bas[i].assign(nb_vec, nb_vec + dw);
                    }
                    top_cfgs.push_back(std::move(fc));
                    std::sort(top_cfgs.begin(), top_cfgs.end(), [](const FiberConfig& a, const FiberConfig& b) {
                        if (a.pot != b.pot) return a.pot > b.pot;
                        if (a.r != b.r) return a.r > b.r; // prefer more fibers -> smaller pairwise overlap!
                        return a.total_dim > b.total_dim;
                    });
                    if (top_cfgs.size() > MAX_KEEP) top_cfgs.pop_back();
                    if (top_cfgs.size() == MAX_KEEP) min_pot_keep = top_cfgs.back().pot;
                }
            }
        }
        f_trials.fetch_add(lt, std::memory_order_relaxed);
    }

    std::cout << "  Phase 1 (" << f_trials.load() << " trials): kept " << top_cfgs.size() << " configs.";
    if (!top_cfgs.empty()) {
        std::cout << " Top 5 pots: ";
        for (size_t i = 0; i < std::min<size_t>(5, top_cfgs.size()); ++i) {
            std::cout << top_cfgs[i].pot << "(r=" << top_cfgs[i].r << ",d=[";
            for (int j = 0; j < top_cfgs[i].r; ++j) std::cout << top_cfgs[i].dims[j] << (j+1<top_cfgs[i].r?",":"");
            std::cout << "]) ";
        }
    }
    std::cout << "\n" << std::flush;
    if (top_cfgs.empty()) return;

    // Build A once for full exact bitset verification on new best
    std::vector<uint32_t> A(K);
    for (uint32_t x = 0; x < K; ++x) A[x] = (x << m) | (x ? gf_pow(x, exp, poly, m) : 0);

    // Phase 2: Pack optimal Sidon sets S_i subset W_i using BOTH:
    //   (A) Random GL(d,2) embedding of S_opt[d] + min-conflict pruning + greedy/1-swap augmentation!
    //   (B) For small d <= 7, exact randomized maximal packing + 1-out-2-in Tabu repair!
    std::atomic<int> best_B(0);
    std::atomic<uint64_t> p_iters(0);
    auto t_pack = Clock::now();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0xCAFEBABE87654321ULL ^ (uint64_t)(tid + 1) * 0x517CC1B727220A95ULL ^ (m * 31337));
        std::vector<uint16_t> dcnt(K, 0);
        std::vector<uint32_t> used_d;
        uint64_t li = 0;

        while (std::chrono::duration<double>(Clock::now() - t_pack).count() < pack_sec) {
            ++li;
            // Bias strongly toward top configs
            size_t ci;
            if ((li & 3u) != 3u) ci = (size_t)(rng() % std::min<size_t>(16, top_cfgs.size()));
            else ci = (size_t)(rng() % top_cfgs.size());
            const FiberConfig& fc = top_cfgs[ci];
            if (fc.pot <= best_B.load(std::memory_order_relaxed)) continue;

            const int r = fc.r;
            // Order fibers (largest dim first OR random)
            int order[16];
            for (int i = 0; i < r; ++i) order[i] = i;
            if (rng() & 1u) {
                std::shuffle(order, order + r, rng);
                std::stable_sort(order, order + r, [&](int a, int b) { return fc.dims[a] > fc.dims[b]; });
            } else {
                std::shuffle(order, order + r, rng);
            }

            std::vector<std::vector<uint32_t>> Si(r);
            used_d.clear();
            int totB = 0;

            // Step A: Embed S_opt[d] for each fiber choosing best of K_emb random GL(d,2) maps!
            int K_emb = (m >= 11) ? 40 : 25;
            std::vector<uint32_t> cand_pts, best_pts;
            for (int oi = 0; oi < r; ++oi) {
                int fi = order[oi];
                int d = fc.dims[fi];
                if (d == 0) { Si[fi] = {0}; ++totB; continue; }
                if (d > 10) d = 10;
                int best_keep = -1;
                int best_conf = 1e9;
                best_pts.clear();
                int tries = (oi == 0) ? 1 : K_emb;
                for (int tr = 0; tr < tries; ++tr) {
                    random_embed(fc.bas[fi].data(), d, rng, cand_pts, 0);
                    // Count conflicts with already placed dcnt[]
                    int sz = (int)cand_pts.size();
                    int deg[40] = {};
                    int tot_c = 0;
                    for (int a = 0; a < sz; ++a) {
                        uint32_t xa = cand_pts[a];
                        for (int b = a + 1; b < sz; ++b) {
                            if (dcnt[xa ^ cand_pts[b]]) {
                                ++deg[a]; ++deg[b]; ++tot_c;
                            }
                        }
                    }
                    if (tot_c == 0) {
                        best_pts = cand_pts;
                        best_keep = sz;
                        best_conf = 0;
                        break;
                    }
                    // Greedy max-degree vertex deletion to make conflict-free
                    bool alive[40];
                    for (int a = 0; a < sz; ++a) alive[a] = true;
                    int kept = sz, rem_c = tot_c;
                    while (rem_c > 0) {
                        int mx = -1, pick = -1;
                        for (int a = 0; a < sz; ++a) if (alive[a] && deg[a] > mx) { mx = deg[a]; pick = a; }
                        alive[pick] = false;
                        --kept;
                        uint32_t xp = cand_pts[pick];
                        for (int b = 0; b < sz; ++b) if (alive[b] && dcnt[xp ^ cand_pts[b]]) {
                            --deg[b]; --rem_c;
                        }
                    }
                    if (kept > best_keep || (kept == best_keep && tot_c < best_conf)) {
                        best_keep = kept; best_conf = tot_c;
                        best_pts.clear();
                        for (int a = 0; a < sz; ++a) if (alive[a]) best_pts.push_back(cand_pts[a]);
                    }
                }
                for (size_t a = 0; a < best_pts.size(); ++a)
                    for (size_t b = a + 1; b < best_pts.size(); ++b) {
                        uint32_t dd = best_pts[a] ^ best_pts[b];
                        if (dcnt[dd] == 0) used_d.push_back(dd);
                        ++dcnt[dd];
                    }
                Si[fi] = best_pts;
                totB += (int)best_pts.size();
            }

            // Step B: Greedy fill any free vector in W_i (for d <= 9, enumerate W_i on the fly via random/full scan)
            auto try_fill = [&](int fi) -> bool {
                int d = fc.dims[fi];
                uint32_t wsz = (d <= 10) ? (1u << d) : 1024u;
                uint32_t scan = (d <= 8) ? wsz : 128u;
                uint32_t st = (uint32_t)(rng() % wsz);
                for (uint32_t s = 0; s < scan; ++s) {
                    uint32_t mask = (d <= 8) ? ((st + s) & (wsz - 1)) : (uint32_t)(rng() & ((1u << d) - 1));
                    uint32_t v = 0, mm = mask;
                    while (mm) { int b = __builtin_ctz(mm); v ^= fc.bas[fi][b]; mm &= mm - 1; }
                    bool ok = true;
                    for (uint32_t u : Si[fi]) {
                        uint32_t dd = v ^ u;
                        if (dd == 0 || dcnt[dd]) { ok = false; break; }
                    }
                    if (ok) {
                        for (uint32_t u : Si[fi]) {
                            uint32_t dd = v ^ u;
                            if (dcnt[dd] == 0) used_d.push_back(dd);
                            ++dcnt[dd];
                        }
                        Si[fi].push_back(v);
                        ++totB;
                        return true;
                    }
                }
                return false;
            };
            bool prog = true;
            while (prog) {
                prog = false;
                for (int i = 0; i < r; ++i) if (try_fill(i)) prog = true;
            }

            // Step C: Soft re-embed local search — if within 6 of best_B (or already exceeding!), try replacing
            // the fiber with the largest gap (S_max[d] - |Si|) using fresh GL(d,2) maps!
            int cur_best = best_B.load(std::memory_order_relaxed);
            if (totB >= cur_best - 3) {
                int rounds = (m >= 11) ? 12 : 20;
                for (int rd = 0; rd < rounds; ++rd) {
                    int fi = (int)(rng() % r);
                    int d = fc.dims[fi];
                    if (d == 0 || d > 10) continue;
                    // Remove Si[fi]
                    auto old_S = Si[fi];
                    for (size_t a = 0; a < old_S.size(); ++a)
                        for (size_t b = a + 1; b < old_S.size(); ++b)
                            --dcnt[old_S[a] ^ old_S[b]];
                    totB -= (int)old_S.size();

                    int best_keep = (int)old_S.size();
                    best_pts = old_S;
                    for (int tr = 0; tr < 32; ++tr) {
                        random_embed(fc.bas[fi].data(), d, rng, cand_pts, 0);
                        int sz = (int)cand_pts.size();
                        int deg[40] = {}; int tot_c = 0;
                        for (int a = 0; a < sz; ++a) {
                            uint32_t xa = cand_pts[a];
                            for (int b = a + 1; b < sz; ++b)
                                if (dcnt[xa ^ cand_pts[b]]) { ++deg[a]; ++deg[b]; ++tot_c; }
                        }
                        if (tot_c == 0) { best_pts = cand_pts; best_keep = sz; break; }
                        bool alive[40]; for (int a = 0; a < sz; ++a) alive[a] = true;
                        int kept = sz, rem_c = tot_c;
                        while (rem_c > 0 && kept > best_keep) {
                            int mx = -1, pick = -1;
                            for (int a = 0; a < sz; ++a) if (alive[a] && deg[a] > mx) { mx = deg[a]; pick = a; }
                            alive[pick] = false; --kept;
                            uint32_t xp = cand_pts[pick];
                            for (int b = 0; b < sz; ++b) if (alive[b] && dcnt[xp ^ cand_pts[b]]) { --deg[b]; --rem_c; }
                        }
                        if (rem_c == 0 && kept >= best_keep) {
                            best_keep = kept;
                            best_pts.clear();
                            for (int a = 0; a < sz; ++a) if (alive[a]) best_pts.push_back(cand_pts[a]);
                            if (kept == sz) break;
                        }
                    }
                    Si[fi] = best_pts;
                    for (size_t a = 0; a < best_pts.size(); ++a)
                        for (size_t b = a + 1; b < best_pts.size(); ++b) {
                            uint32_t dd = best_pts[a] ^ best_pts[b];
                            if (dcnt[dd] == 0) used_d.push_back(dd);
                            ++dcnt[dd];
                        }
                    totB += (int)best_pts.size();
                    while (try_fill(fi)) {}
                }
                // Step D: Cross-fiber 1-out -> fill-any (2-in!)
                for (int sw = 0; sw < 30; ++sw) {
                    int fi = (int)(rng() % r);
                    if (Si[fi].size() <= 1) continue;
                    size_t pi = (size_t)(rng() % Si[fi].size());
                    uint32_t rem_v = Si[fi][pi];
                    Si[fi][pi] = Si[fi].back(); Si[fi].pop_back();
                    for (uint32_t u : Si[fi]) --dcnt[rem_v ^ u];
                    --totB;
                    int gained = 0;
                    std::vector<std::pair<int, uint32_t>> added;
                    for (int fj = 0; fj < r && gained < 2; ++fj) {
                        int d = fc.dims[fj];
                        if (d > 8) continue;
                        uint32_t wsz = 1u << d;
                        uint32_t st = (uint32_t)(rng() % wsz);
                        for (uint32_t s = 0; s < wsz; ++s) {
                            uint32_t mask = (st + s) & (wsz - 1);
                            uint32_t v = 0, mm = mask;
                            while (mm) { int b = __builtin_ctz(mm); v ^= fc.bas[fj][b]; mm &= mm - 1; }
                            if (fj == fi && v == rem_v) continue;
                            bool ok = true;
                            for (uint32_t u : Si[fj]) { uint32_t dd = v ^ u; if (!dd || dcnt[dd]) { ok = false; break; } }
                            if (ok) {
                                for (uint32_t u : Si[fj]) { uint32_t dd = v ^ u; if (!dcnt[dd]) used_d.push_back(dd); ++dcnt[dd]; }
                                Si[fj].push_back(v);
                                added.push_back({fj, v});
                                ++totB; ++gained;
                                if (gained >= 2) break;
                            }
                        }
                    }
                    if (gained == 0) {
                        for (uint32_t u : Si[fi]) ++dcnt[rem_v ^ u];
                        Si[fi].push_back(rem_v);
                        ++totB;
                    }
                }
            }

            for (uint32_t dd : used_d) dcnt[dd] = 0;

            if (totB > best_B.load(std::memory_order_relaxed)) {
                std::vector<uint32_t> M = A;
                M.reserve(K + totB);
                uint32_t hi = 1u << (2 * m);
                for (int i = 0; i < r; ++i)
                    for (uint32_t s : Si[i])
                        M.push_back(hi | (fc.af[i] << m) | (fc.tvec[i] ^ s));
                bool ok = verify_sidon_bitset(M, n_full);
                if (!ok) continue; // safety (only possible if allow_quad)
                int rk = f2_rank_shifted(M);
                #pragma omp critical
                {
                    if (totB > best_B.load()) {
                        best_B.store(totB);
                        int totM = (int)M.size();
                        double el = std::chrono::duration<double>(Clock::now() - t_pack).count();
                        std::cout << "  *** [" << label << "] NEW |B|=" << totB << " -> |M|=" << totM
                                  << " (vs rec " << standing_rec << ", diff=" << (totM - standing_rec >= 0 ? "+" : "")
                                  << (totM - standing_rec) << ", r=" << r << ", pot=" << fc.pot
                                  << ", rank=" << rk << ", sizes=[";
                        for (int i = 0; i < r; ++i) std::cout << Si[i].size() << (i+1<r?",":"");
                        std::cout << "], dims=[";
                        for (int i = 0; i < r; ++i) std::cout << fc.dims[i] << (i+1<r?",":"");
                        std::cout << "], t=" << std::fixed << std::setprecision(2) << el << "s) BITSET-VERIFIED!\n" << std::flush;
                        if (totB >= target_B_save && totM > standing_rec) {
                            std::string fn = out_dir + "/CHAMP_" + label + "_n" + std::to_string(n_full)
                                             + "_m" + std::to_string(totM) + ".txt";
                            save_set(fn, M, "WORLD RECORD binary Sidon set in GF(2)^" + std::to_string(n_full)
                                            + " |M|=" + std::to_string(totM) + " code=[" + std::to_string(totM - 1)
                                            + "," + std::to_string(totM - 1 - rk) + ",>=5]_2");
                        }
                    }
                }
            }
        }
        p_iters.fetch_add(li, std::memory_order_relaxed);
    }
    std::cout << "==> SUMMARY [" << label << " n=" << n_full << "]: pack_iters=" << p_iters.load()
              << " BEST |M|=" << (K + best_B.load()) << " (standing rec=" << standing_rec << ")\n" << std::flush;
}

int main() {
    const std::string OUT = "/home/antigravity/math_sonar/probe_d_a394031";
    init_optimal_sidon(OUT);

    // Primitive polynomials over F_2
    uint32_t p6  = (1u << 6)  | (1u << 1) | 1u;
    uint32_t p8  = (1u << 8)  | (1u << 4) | (1u << 3) | (1u << 2) | 1u;
    uint32_t p9  = (1u << 9)  | (1u << 4) | 1u;
    uint32_t p10 = (1u << 10) | (1u << 3) | 1u;
    uint32_t p11 = (1u << 11) | (1u << 2) | 1u;
    uint32_t p12 = (1u << 12) | (1u << 6) | (1u << 4) | (1u << 1) | 1u;

    // 1) n=13 (m=6, rec=82) — quick check with exact inverse-cube dep search!
    run_dimension(6, p6, 3, 4, 7, 82, 19, 2.0, 2.0, "G6_x3", OUT, false);

    // 2) n=17 (m=8, rec=279, our prev=287) — PUSH TO 292+!
    run_dimension(8, p8, 3, 5, 8, 279, 32, 4.0, 8.0, "G8_x3", OUT, false);
    run_dimension(8, p8, 9, 5, 8, 279, 32, 3.0, 6.0, "G8_x9", OUT, false);

    // 3) n=19 (m=9, rec=552 Dobbertin!) — SMASH PAST 552!
    run_dimension(9, p9, 3, 5, 8, 552, 41, 4.0, 8.0, "G9_x3", OUT, false);
    run_dimension(9, p9, 5, 5, 8, 552, 41, 3.0, 6.0, "G9_x5", OUT, false);

    // 4) n=21 (m=10, rec=1069, our theorem=1087) — see if multi-fiber beats 1087!
    run_dimension(10, p10, 3, 5, 8, 1069, 64, 3.0, 6.0, "G10_x3", OUT, false);

    // 5) n=23 (m=11, rec=2112 classical!) — SMASH PAST 2112!
    run_dimension(11, p11, 3, 4, 7, 2112, 65, 4.0, 10.0, "G11_x3", OUT, false);

    // 6) n=25 (m=12, rec=4187 Thornburgh!) — SMASH PAST 4187!
    run_dimension(12, p12, 3, 4, 7, 4187, 92, 5.0, 12.0, "G12_x3", OUT, false);

    return 0;
}
