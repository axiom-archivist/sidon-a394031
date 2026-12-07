#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

static inline uint32_t gf_mul(uint32_t a, uint32_t b, uint32_t poly, int deg) {
    uint32_t r = 0, top = 1u << deg;
    while (b) { if (b & 1u) r ^= a; a <<= 1; if (a & top) a ^= poly; b >>= 1; }
    return r;
}
static inline uint32_t gf_pow(uint32_t a, uint64_t e, uint32_t poly, int deg) {
    uint32_t r = 1;
    while (e) { if (e & 1u) r = gf_mul(r, a, poly, deg); a = gf_mul(a, a, poly, deg); e >>= 1; }
    return r;
}
static inline int gf_trace(uint32_t a, uint32_t poly, int deg) {
    uint32_t t = 0, c = a;
    for (int i = 0; i < deg; ++i) { t ^= c; c = gf_mul(c, c, poly, deg); }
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
            if (!d) return false;
            uint64_t bit = 1ULL << (d & 63);
            if (df[d >> 6] & bit) return false;
            df[d >> 6] |= bit;
        }
    }
    return true;
}
static int f2_rank_shifted(const std::vector<uint32_t>& M) {
    uint32_t s = M[0], bas[32]; int nb = 0;
    for (uint32_t x : M) {
        uint32_t v = x ^ s;
        for (int b = 0; b < nb; ++b) if ((v ^ bas[b]) < v) v ^= bas[b];
        if (v) { bas[nb++] = v; for (int b = nb - 1; b > 0 && bas[b] > bas[b - 1]; --b) std::swap(bas[b], bas[b - 1]); }
    }
    return nb;
}
static int f2_span_dim(const uint32_t* vecs, int nv) {
    uint32_t bas[32]; int nb = 0;
    for (int i = 0; i < nv; ++i) {
        uint32_t v = vecs[i];
        for (int k = 0; k < nb; ++k) if ((v ^ bas[k]) < v) v ^= bas[k];
        if (v) { bas[nb++] = v; for (int k = nb - 1; k > 0 && bas[k] > bas[k - 1]; --k) std::swap(bas[k], bas[k - 1]); }
    }
    return nb;
}
static int nullspace_basis(const uint32_t* masks, int nm, int m, uint32_t* null_bas) {
    uint32_t rows[32]; int r = 0, piv_col[32]; bool is_piv[32] = {};
    for (int i = 0; i < nm; ++i) {
        uint32_t v = masks[i];
        for (int k = 0; k < r; ++k) if ((v >> piv_col[k]) & 1u) v ^= rows[k];
        if (!v) continue;
        int pc = __builtin_ctz(v);
        for (int k = 0; k < r; ++k) if ((rows[k] >> pc) & 1u) rows[k] ^= v;
        rows[r] = v; piv_col[r] = pc; is_piv[pc] = true; ++r;
    }
    int dim = 0;
    for (int c = 0; c < m; ++c) {
        if (is_piv[c]) continue;
        uint32_t vec = 1u << c;
        for (int k = 0; k < r; ++k) if ((rows[k] >> c) & 1u) vec |= (1u << piv_col[k]);
        null_bas[dim++] = vec;
    }
    return dim;
}
static bool solve_tvec(int m, int r, int want_tr, const std::vector<uint32_t>& af,
                       const std::vector<uint32_t>& inv_e, const std::vector<uint32_t>& dual_mask,
                       std::mt19937_64& rng, std::vector<uint32_t>& tvec) {
    tvec.assign(r, 0);
    if (want_tr == 0) return true;
    const int nvars = (r - 1) * m;
    struct Row { uint64_t w[3] = {0, 0, 0}; int rhs = 0; };
    auto set_bit = [](Row& rw, int bit) { rw.w[bit >> 6] |= (1ULL << (bit & 63)); };
    auto get_bit = [](const Row& rw, int bit) -> int { return (int)((rw.w[bit >> 6] >> (bit & 63)) & 1ULL); };
    std::vector<Row> rows;
    for (int i = 0; i < r; ++i)
        for (int j = i + 1; j < r; ++j) {
            uint32_t dm = dual_mask[inv_e[af[i] ^ af[j]]];
            Row rw; rw.rhs = 1;
            for (int b = 0; b < m; ++b) if ((dm >> b) & 1u) {
                if (i > 0) set_bit(rw, (i - 1) * m + b);
                if (j > 0) set_bit(rw, (j - 1) * m + b);
            }
            rows.push_back(rw);
        }
    int piv_col[192], pr = 0;
    for (int col = 0; col < nvars && pr < (int)rows.size(); ++col) {
        int sel = -1;
        for (int i = pr; i < (int)rows.size(); ++i) if (get_bit(rows[i], col)) { sel = i; break; }
        if (sel < 0) continue;
        std::swap(rows[pr], rows[sel]);
        for (int i = 0; i < (int)rows.size(); ++i) if (i != pr && get_bit(rows[i], col)) {
            rows[i].w[0] ^= rows[pr].w[0]; rows[i].w[1] ^= rows[pr].w[1]; rows[i].w[2] ^= rows[pr].w[2];
            rows[i].rhs ^= rows[pr].rhs;
        }
        piv_col[pr++] = col;
    }
    for (int i = pr; i < (int)rows.size(); ++i) if (rows[i].rhs) return false;
    uint64_t x[3] = {rng(), rng(), rng()};
    for (int i = 0; i < pr; ++i) { int pc = piv_col[i]; x[pc >> 6] &= ~(1ULL << (pc & 63)); }
    for (int i = 0; i < pr; ++i) {
        int val = rows[i].rhs ^ ((__builtin_popcountll(rows[i].w[0] & x[0])
                                + __builtin_popcountll(rows[i].w[1] & x[1])
                                + __builtin_popcountll(rows[i].w[2] & x[2])) & 1);
        int pc = piv_col[i];
        if (val) x[pc >> 6] |= (1ULL << (pc & 63));
    }
    for (int i = 1; i < r; ++i) {
        uint32_t v = 0;
        for (int b = 0; b < m; ++b) {
            int bit = (i - 1) * m + b;
            if ((x[bit >> 6] >> (bit & 63)) & 1ULL) v |= (1u << b);
        }
        tvec[i] = v;
    }
    return true;
}
static void save_set(const std::string& path, std::vector<uint32_t> M, const std::string& hdr) {
    std::sort(M.begin(), M.end());
    std::ofstream out(path);
    out << "# " << hdr << "\n";
    for (uint32_t x : M) out << x << "\n";
}
static std::vector<uint32_t> load_set_file(const std::string& path) {
    std::ifstream in(path); std::vector<uint32_t> res; std::string line;
    while (std::getline(in, line)) {
        size_t p = line.find_first_not_of(" \t\r\n");
        if (p == std::string::npos || line[p] == '#' || line.find('=') != std::string::npos) continue;
        res.push_back((uint32_t)std::stoul(line.substr(p)));
    }
    return res;
}

static std::vector<uint32_t> S_opt[11];
static const int S_max_k[12] = {1, 2, 3, 4, 6, 7, 9, 12, 18, 24, 34, 48};
static void init_opt(const std::string& dir) {
    S_opt[0] = {0}; S_opt[1] = {0, 1}; S_opt[2] = {0, 1, 2}; S_opt[3] = {0, 1, 2, 4};
    { uint32_t p = 0x13, g = gf_pow(2, 3, p, 4), c = 1; S_opt[4] = {0}; for (int i = 0; i < 5; ++i) { S_opt[4].push_back(c); c = gf_mul(c, g, p, 4); } }
    S_opt[5] = {0, 1, 2, 4, 8, 16, 31};
    { uint32_t p = 0x43, g = gf_pow(2, 7, p, 6), c = 1; S_opt[6].clear(); for (int i = 0; i < 9; ++i) { S_opt[6].push_back(c); c = gf_mul(c, g, p, 6); } }
    {
        uint32_t p = 0x13; std::vector<uint32_t> G(16);
        for (uint32_t x = 0; x < 16; ++x) G[x] = (x << 4) | (x ? gf_pow(x, 3, p, 4) : 0);
        for (uint32_t a = 1; a < 256; ++a) {
            std::vector<uint32_t> s0, s1;
            for (uint32_t g : G) ((__builtin_popcount(g & a) & 1) ? s1 : s0).push_back(g);
            auto& pk = (s0.size() >= s1.size()) ? s0 : s1;
            if (pk.size() == 12) {
                uint32_t sh = pk[0]; int dr = __builtin_ctz(a); S_opt[7].clear();
                for (uint32_t g : pk) { uint32_t v = g ^ sh; S_opt[7].push_back(((v >> (dr + 1)) << dr) | (v & ((1u << dr) - 1))); }
                break;
            }
        }
    }
    S_opt[8] = load_set_file(dir + "/cal_n8_m18.txt");
    S_opt[9] = load_set_file(dir + "/cal_n9_m24.txt");
    S_opt[10] = load_set_file(dir + "/cal_n10_m34.txt");
}

static void random_embed(const uint32_t* bas, int d, std::mt19937_64& rng, std::vector<uint32_t>& out) {
    uint32_t img[12], ech[12];
    for (int i = 0; i < d; ++i) {
        for (;;) {
            uint32_t mask = (uint32_t)(rng() & ((1u << d) - 1));
            if (!mask) continue;
            uint32_t v = mask;
            for (int k = 0; k < i; ++k) if ((v ^ ech[k]) < v) v ^= ech[k];
            if (v) {
                ech[i] = v;
                for (int k = i; k > 0 && ech[k] > ech[k - 1]; --k) std::swap(ech[k], ech[k - 1]);
                uint32_t w = 0, mm = mask;
                while (mm) { int b = __builtin_ctz(mm); w ^= bas[b]; mm &= mm - 1; }
                img[i] = w; break;
            }
        }
    }
    const auto& tmpl = S_opt[d];
    out.resize(tmpl.size());
    for (size_t i = 0; i < tmpl.size(); ++i) {
        uint32_t x = tmpl[i], w = 0;
        while (x) { int b = __builtin_ctz(x); w ^= img[b]; x &= x - 1; }
        out[i] = w;
    }
}

// Hybrid: (1) Find r=7 low-overlap high-pot config; (2) GL(d,2) warm-start -> prune to |B|=best+1 ->
// fast SA repair of the few remaining collisions (E ~ 5..20 -> E = 0!!)!
static void hybrid_strike(int m, uint32_t poly, uint32_t exp, int r, int standing_rec,
                          int start_B, double find_sec, double run_sec,
                          const std::string& label, const std::string& out_dir) {
    const uint32_t K = 1u << m, ord = K - 1;
    const int want_tr = (m & 1) ^ 1, n_full = 2 * m + 1;
    std::vector<uint8_t> tr_tab(K);
    std::vector<uint32_t> inv_e(K), dual_mask(K);
    std::vector<std::vector<uint32_t>> roots(K);
    for (uint32_t x = 0; x < K; ++x) tr_tab[x] = (uint8_t)gf_trace(x, poly, m);
    for (uint32_t u = 1; u < K; ++u) { uint32_t c = gf_pow(u, ord - (exp % ord), poly, m); inv_e[u] = c; roots[c].push_back(u); }
    for (uint32_t c = 0; c < K; ++c) {
        uint32_t mk = 0;
        for (int b = 0; b < m; ++b) if (tr_tab[gf_mul(1u << b, c, poly, m)]) mk |= (1u << b);
        dual_mask[c] = mk;
    }
    struct Cfg {
        int pot, sum_ov;
        double sc;
        std::vector<uint32_t> af, tvec;
        std::vector<int> dims;
        std::vector<std::vector<uint32_t>> bas, W;
    };
    std::vector<Cfg> cfgs;
    auto t0 = Clock::now();
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x55AA55AA11223344ULL ^ (uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL ^ (m * 4099 + r * 97));
        std::vector<uint8_t> in_a(K, 0);
        std::vector<uint32_t> af, tvec;
        double min_sc = -1e9;
        while (std::chrono::duration<double>(Clock::now() - t0).count() < find_sec) {
            af.clear(); af.push_back(0); af.push_back(1); in_a[0] = in_a[1] = 1;
            while ((int)af.size() < r) {
                int cur = (int)af.size(); uint32_t cand = 0;
                if (cur >= 3) {
                    int anc = (int)(rng() % cur);
                    for (int tr = 0; tr < 12 && !cand; ++tr) {
                        uint32_t lc = 0; int cnt = 0;
                        for (int j = 0; j < cur; ++j) if (j != anc && (rng() & 1u)) { lc ^= inv_e[af[anc] ^ af[j]]; ++cnt; }
                        if (cnt >= 2 && lc && !roots[lc].empty()) {
                            uint32_t x = af[anc] ^ roots[lc][rng() % roots[lc].size()];
                            if (!in_a[x]) cand = x;
                        }
                    }
                }
                if (!cand) do { cand = 2 + (uint32_t)(rng() % (K - 2)); } while (in_a[cand]);
                af.push_back(cand); in_a[cand] = 1;
            }
            for (uint32_t x : af) in_a[x] = 0;
            bool hq = false;
            for (int i = 0; i < r && !hq; ++i)
                for (int j = i + 1; j < r && !hq; ++j)
                    for (int p = i + 1; p < r && !hq; ++p)
                        for (int q = p + 1; q < r; ++q)
                            if (p != j && q != j && (af[i] ^ af[j]) == (af[p] ^ af[q])) { hq = true; break; }
            if (hq) continue;
            int dims[16], pot = 0;
            for (int i = 0; i < r; ++i) {
                uint32_t vs[16]; int nv = 0;
                for (int j = 0; j < r; ++j) if (j != i) vs[nv++] = inv_e[af[i] ^ af[j]];
                int dw = m - f2_span_dim(vs, nv);
                dims[i] = dw; pot += (dw <= 10) ? S_max_k[dw] : 48;
            }
            if (pot <= start_B + 4) continue;
            uint32_t mks[16][16]; int nm[16];
            for (int i = 0; i < r; ++i) { nm[i] = 0; for (int j = 0; j < r; ++j) if (j != i) mks[i][nm[i]++] = dual_mask[inv_e[af[i] ^ af[j]]]; }
            int sov = 0;
            for (int i = 0; i < r; ++i) for (int j = i + 1; j < r; ++j) {
                uint32_t cb[32]; int nc = 0;
                for (int a = 0; a < nm[i]; ++a) cb[nc++] = mks[i][a];
                for (int a = 0; a < nm[j]; ++a) cb[nc++] = mks[j][a];
                sov += (1 << (m - f2_span_dim(cb, nc))) - 1;
            }
            double sc = (double)pot - 0.006 * (double)sov;
            if (sc < min_sc) continue;
            if (!solve_tvec(m, r, want_tr, af, inv_e, dual_mask, rng, tvec)) continue;
            #pragma omp critical
            {
                if (cfgs.size() < 10 || sc > cfgs.back().sc) {
                    Cfg c; c.pot = pot; c.sum_ov = sov; c.sc = sc; c.af = af; c.tvec = tvec;
                    c.dims.assign(dims, dims + r); c.bas.resize(r); c.W.resize(r);
                    for (int i = 0; i < r; ++i) {
                        uint32_t nb[16]; int dw = nullspace_basis(mks[i], nm[i], m, nb);
                        c.bas[i].assign(nb, nb + dw);
                        uint32_t wsz = 1u << dw; c.W[i].resize(wsz); c.W[i][0] = 0;
                        for (int b = 0; b < dw; ++b) { uint32_t st = 1u << b, bv = nb[b]; for (uint32_t z = 0; z < st; ++z) c.W[i][z + st] = c.W[i][z] ^ bv; }
                    }
                    cfgs.push_back(std::move(c));
                    std::sort(cfgs.begin(), cfgs.end(), [](const Cfg& a, const Cfg& b) { return a.sc > b.sc; });
                    if (cfgs.size() > 10) cfgs.pop_back();
                    if (cfgs.size() == 10) min_sc = cfgs.back().sc;
                }
            }
        }
    }
    if (cfgs.empty()) { std::cout << "[HYB " << label << " r=" << r << "] none\n"; return; }
    std::cout << "[HYB " << label << " n=" << n_full << " r=" << r << "] top pot=" << cfgs[0].pot
              << " sum_ov=" << cfgs[0].sum_ov << " dims=[";
    for (int i = 0; i < r; ++i) std::cout << cfgs[0].dims[i] << (i+1<r?",":"");
    std::cout << "]\n" << std::flush;

    std::atomic<int> best_B(start_B);
    auto trun = Clock::now();
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x11223344AABBCCDDULL ^ (uint64_t)(tid + 1) * 0x517CC1B727220A95ULL ^ (m * 313 + r));
        std::vector<uint16_t> dcnt(K, 0);
        std::vector<uint32_t> dirty;
        int it = 0;
        while (std::chrono::duration<double>(Clock::now() - trun).count() < run_sec) {
            ++it;
            const Cfg& c = cfgs[(it + tid) % std::min<size_t>(5, cfgs.size())];
            int target_B = best_B.load(std::memory_order_relaxed) + 1;
            if (c.pot < target_B) continue;
            dirty.clear();
            std::vector<std::vector<uint32_t>> Si(r);
            int order[16]; for (int i = 0; i < r; ++i) order[i] = i;
            std::shuffle(order, order + r, rng);
            std::vector<uint32_t> cand, best_c;
            for (int oi = 0; oi < r; ++oi) {
                int fi = order[oi], d = std::min(10, c.dims[fi]);
                int tries = (oi == 0) ? 1 : 80, b_cf = 1e9;
                for (int tr = 0; tr < tries; ++tr) {
                    random_embed(c.bas[fi].data(), d, rng, cand);
                    int cf = 0, sz = (int)cand.size();
                    for (int a = 0; a < sz && cf < b_cf; ++a) { uint32_t xa = cand[a]; for (int b = a + 1; b < sz; ++b) cf += dcnt[xa ^ cand[b]]; }
                    if (cf < b_cf) { b_cf = cf; best_c = cand; if (cf == 0) break; }
                }
                Si[fi] = best_c;
                for (size_t a = 0; a < best_c.size(); ++a)
                    for (size_t b = a + 1; b < best_c.size(); ++b) {
                        uint32_t dd = best_c[a] ^ best_c[b]; if (!dcnt[dd]) dirty.push_back(dd); ++dcnt[dd];
                    }
            }
            // 2 sweeps GL(d,2) co-optimization
            for (int sw = 0; sw < 2; ++sw) {
                for (int fi = 0; fi < r; ++fi) {
                    int d = std::min(10, c.dims[fi]);
                    const auto& old = Si[fi]; int old_cf = 0;
                    for (size_t a = 0; a < old.size(); ++a)
                        for (size_t b = a + 1; b < old.size(); ++b) { uint32_t dd = old[a] ^ old[b]; --dcnt[dd]; old_cf += dcnt[dd]; }
                    int b_cf = old_cf; best_c = old;
                    if (b_cf > 0) {
                        for (int tr = 0; tr < 50; ++tr) {
                            random_embed(c.bas[fi].data(), d, rng, cand);
                            int cf = 0, sz = (int)cand.size();
                            for (int a = 0; a < sz && cf < b_cf; ++a) { uint32_t xa = cand[a]; for (int b = a + 1; b < sz; ++b) cf += dcnt[xa ^ cand[b]]; }
                            if (cf < b_cf) { b_cf = cf; best_c = cand; if (cf == 0) break; }
                        }
                    }
                    Si[fi] = best_c;
                    for (size_t a = 0; a < best_c.size(); ++a)
                        for (size_t b = a + 1; b < best_c.size(); ++b) { uint32_t dd = best_c[a] ^ best_c[b]; if (!dcnt[dd]) dirty.push_back(dd); ++dcnt[dd]; }
                }
            }
            // Prune max-conflict vertices DOWN TO target_B (NOT all the way to E=0!)
            int totB = 0; for (int i = 0; i < r; ++i) totB += (int)Si[i].size();
            while (totB > target_B) {
                int mx = -1, bf = -1, bp = -1;
                for (int fi = 0; fi < r; ++fi) {
                    int sz = (int)Si[fi].size();
                    for (int a = 0; a < sz; ++a) {
                        uint32_t xa = Si[fi][a]; int cf = 0;
                        for (int b = 0; b < sz; ++b) if (b != a && dcnt[xa ^ Si[fi][b]] > 1) cf += (dcnt[xa ^ Si[fi][b]] - 1);
                        if (cf > mx) { mx = cf; bf = fi; bp = a; }
                    }
                }
                if (mx <= 0) break; // ALREADY E == 0 WITH totB >= target_B!!
                uint32_t rv = Si[bf][bp]; Si[bf][bp] = Si[bf].back(); Si[bf].pop_back();
                for (uint32_t u : Si[bf]) --dcnt[rv ^ u];
                --totB;
            }
            // Compute exact E
            int64_t E = 0;
            for (uint32_t d : dirty) { uint16_t cc = dcnt[d]; if (cc > 1) E += (int64_t)cc * (cc - 1) / 2; }
            // Fast low-temperature SA polish on WARM-STARTED optimal template configuration!!
            if (E > 0 && E <= 60) {
                // Build fast lookup membership bitset per fiber via unordered check (|Si| <= 34!)
                double T = 0.75, ratio = 0.996;
                for (int st = 0; st < 40000 && E > 0; ++st) {
                    if ((st & 63) == 63) { T *= ratio; if (T < 0.05) T = 0.05; if (best_B.load(std::memory_order_relaxed) >= target_B) break; }
                    // Pick a CONFLICTING point 70% of the time!
                    int fi = (int)(rng() % r), pos = -1;
                    if ((st % 10) < 7) {
                        int startf = fi;
                        for (int df = 0; df < r && pos < 0; ++df) {
                            int f = (startf + df) % r, sz = (int)Si[f].size();
                            for (int a = 0; a < sz; ++a) {
                                uint32_t xa = Si[f][a];
                                for (int b = 0; b < sz; ++b) if (b != a && dcnt[xa ^ Si[f][b]] > 1) { fi = f; pos = a; break; }
                                if (pos >= 0) break;
                            }
                        }
                    }
                    int fsz = (int)Si[fi].size();
                    if (pos < 0) { if (fsz == 0) continue; pos = (int)(rng() % fsz); }
                    bool cross = ((st & 7) == 0);
                    int fj = cross ? (int)(rng() % r) : fi;
                    const auto& Wj = c.W[fj];
                    uint32_t nv = Wj[rng() % Wj.size()];
                    bool dup = false;
                    for (uint32_t u : Si[fj]) if (u == nv) { dup = true; break; }
                    if (dup) continue;
                    uint32_t ov = Si[fi][pos];
                    int64_t dE = 0;
                    for (int k = 0; k < fsz; ++k) if (k != pos) dE -= (--dcnt[ov ^ Si[fi][k]]);
                    for (int k = 0; k < (int)Si[fj].size(); ++k) if (!(fj == fi && k == pos)) dE += dcnt[nv ^ Si[fj][k]];
                    bool acc = (dE <= 0);
                    if (!acc && dE <= 3) {
                        double u01 = (double)(rng() >> 11) * (1.0 / 9007199254740992.0);
                        acc = (u01 < std::exp(-(double)dE / T));
                    }
                    if (acc) {
                        for (int k = 0; k < (int)Si[fj].size(); ++k) if (!(fj == fi && k == pos)) {
                            uint32_t dd = nv ^ Si[fj][k]; if (!dcnt[dd]) dirty.push_back(dd); ++dcnt[dd];
                        }
                        if (fj == fi) { Si[fi][pos] = nv; }
                        else { Si[fi][pos] = Si[fi].back(); Si[fi].pop_back(); Si[fj].push_back(nv); }
                        E += dE;
                    } else {
                        for (int k = 0; k < fsz; ++k) if (k != pos) ++dcnt[ov ^ Si[fi][k]];
                    }
                }
            }
            if (E == 0 && totB > best_B.load(std::memory_order_relaxed)) {
                // Greedy extra fill
                bool prog = true;
                while (prog) {
                    prog = false;
                    for (int fi = 0; fi < r; ++fi) for (uint32_t v : c.W[fi]) {
                        bool ok = true;
                        for (uint32_t u : Si[fi]) { uint32_t d = v ^ u; if (!d || dcnt[d]) { ok = false; break; } }
                        if (ok) { for (uint32_t u : Si[fi]) { uint32_t d = v ^ u; if (!dcnt[d]) dirty.push_back(d); ++dcnt[d]; } Si[fi].push_back(v); ++totB; prog = true; break; }
                    }
                }
                std::vector<uint32_t> M; M.reserve(K + totB);
                for (uint32_t x = 0; x < K; ++x) M.push_back((x << m) | (x ? gf_pow(x, exp, poly, m) : 0));
                uint32_t hi = 1u << (2 * m);
                for (int i = 0; i < r; ++i) for (uint32_t s : Si[i]) M.push_back(hi | (c.af[i] << m) | (c.tvec[i] ^ s));
                assert(verify_sidon_bitset(M, n_full));
                int rk = f2_rank_shifted(M);
                #pragma omp critical
                {
                    if (totB > best_B.load()) {
                        best_B.store(totB);
                        int totM = (int)M.size();
                        double el = std::chrono::duration<double>(Clock::now() - trun).count();
                        std::cout << "  *** [HYB " << label << " r=" << r << "] HIT |B|=" << totB
                                  << " -> |M|=" << totM << " (vs rec " << standing_rec
                                  << ", +" << (totM - standing_rec) << ", rank=" << rk << ", sizes=[";
                        for (int i = 0; i < r; ++i) std::cout << Si[i].size() << (i+1<r?",":"");
                        std::cout << "], t=" << std::fixed << std::setprecision(2) << el << "s) BITSET-VERIFIED!\n" << std::flush;
                        if (totM > standing_rec) {
                            save_set(out_dir + "/HYB_" + label + "_r" + std::to_string(r) + "_n"
                                     + std::to_string(n_full) + "_m" + std::to_string(totM) + ".txt",
                                     M, "WORLD RECORD binary Sidon set in GF(2)^" + std::to_string(n_full)
                                     + " |M|=" + std::to_string(totM) + " code=[" + std::to_string(totM - 1)
                                     + "," + std::to_string(totM - 1 - rk) + ",>=5]_2");
                        }
                    }
                }
            }
            for (uint32_t d : dirty) dcnt[d] = 0;
        }
    }
    std::cout << "==> DONE [HYB " << label << " n=" << n_full << " r=" << r << "] BEST |M|=" << (K + best_B.load()) << "\n" << std::flush;
}

int main() {
    const std::string OUT = "/home/antigravity/math_sonar/probe_d_a394031";
    init_opt(OUT);
    uint32_t p11 = (1u << 11) | (1u << 2) | 1u;
    uint32_t p12 = (1u << 12) | (1u << 6) | (1u << 4) | (1u << 1) | 1u;
    uint32_t p13 = (1u << 13) | (1u << 4) | (1u << 3) | (1u << 1) | 1u;

    hybrid_strike(12, p12, 3, 7, 4187, 91, 4.0, 12.0, "G12_x3", OUT);
    hybrid_strike(13, p13, 3, 7, 8320, 128, 4.0, 12.0, "G13_x3", OUT);
    return 0;
}
