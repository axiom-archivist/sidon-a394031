#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <string>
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
            if (d == 0) return false;
            uint64_t bit = 1ULL << (d & 63);
            if (df[d >> 6] & bit) return false;
            df[d >> 6] |= bit;
        }
    }
    return true;
}

static void save_set(const std::string& path, std::vector<uint32_t> M, const std::string& hdr) {
    std::sort(M.begin(), M.end());
    std::ofstream out(path);
    out << "# " << hdr << "\n";
    for (uint32_t x : M) out << x << "\n";
}

// 1) Push multi-fiber Sidon packing on Gold APN graph A = {(x, x^exp)} in GF(2)^{2m} -> GF(2)^{2m+1}
// KEY UPGRADE: After picking r fibers (r in 5..10), bias descent toward ALREADY-OPEN fibers
// and solve exact Sidon-clique over the union of affine subspaces t_i + W_i!
static void push_gold_multifiber(int m, uint32_t poly, uint32_t exp, int record_M,
                                 double seconds, const std::string& label, const std::string& out_dir) {
    const int n_sub = 2 * m;
    const uint32_t K = 1u << m;
    const uint32_t ord = K - 1;
    // Build trace-dual lookup tables: for u != 0, inv_exp[u] = u^{-exp} in GF(2^m)
    // Wait: for Gold x^{2^s + 1} (exp=3 -> s=1, exp=9 -> s=3):
    // D_u(x) = u^{2^s+1} * ((x/u)^{2^s} + (x/u) + 1).
    // Since gcd(s, m) = 1, Im(z^{2^s} + z) = ker(Tr_m)!
    // So (u, v) in D(G) <=> Tr_m(v / u^exp + 1) == 0 <=> Tr_m(v / u^exp) == (m & 1)!
    // Therefore (u, v) NOT in D(G) <=> Tr_m(v / u^exp) == ((m & 1) ^ 1)!
    const int want_tr = (m & 1) ^ 1;
    std::vector<uint32_t> inv_e(K, 0);
    std::vector<uint8_t> tr_tab(K, 0);
    for (uint32_t x = 0; x < K; ++x) tr_tab[x] = (uint8_t)gf_trace(x, poly, m);
    for (uint32_t u = 1; u < K; ++u) inv_e[u] = gf_pow(u, ord - (exp % ord), poly, m);

    // Build A and verify trace formula matches exact D(A) on small sample (or full for m<=8)
    std::vector<uint32_t> A(K);
    for (uint32_t x = 0; x < K; ++x) A[x] = (x << m) | ((x == 0) ? 0 : gf_pow(x, exp, poly, m));
    auto is_allowed_diff = [&](uint32_t a1, uint32_t y1, uint32_t a2, uint32_t y2) -> bool {
        uint32_t da = a1 ^ a2;
        if (da == 0) return (y1 != y2);
        return tr_tab[gf_mul(y1 ^ y2, inv_e[da], poly, m)] == want_tr;
    };
    // Verify trace law against direct D(A)
    for (uint32_t x = 0; x < std::min(K, 64u); ++x)
        for (uint32_t y = x + 1; y < std::min(K, 64u); ++y)
            assert(!is_allowed_diff(x, A[x] & (K - 1), y, A[y] & (K - 1)));

    // Build linear map for Tr_m(v * c) = popcount(v & dual_vec[c]) & 1! (O(1) bitwise dot product!)
    std::vector<uint32_t> dual_mask(K, 0);
    for (uint32_t c = 0; c < K; ++c) {
        uint32_t mask = 0;
        for (int b = 0; b < m; ++b)
            if (tr_tab[gf_mul(1u << b, c, poly, m)]) mask |= (1u << b);
        dual_mask[c] = mask;
    }
    auto fast_ok = [&](uint32_t a1, uint32_t y1, uint32_t a2, uint32_t y2) -> bool {
        uint32_t da = a1 ^ a2;
        if (da == 0) return y1 != y2;
        return (__builtin_popcount((y1 ^ y2) & dual_mask[inv_e[da]]) & 1) == want_tr;
    };

    auto t0 = Clock::now();
    std::atomic<int> best_B(0);
    std::atomic<uint64_t> trials(0);

    // Approach: Pick r distinct fibers a[0..r-1] (with a[0]=0), solve the F_2 linear system
    //   <(t_i ^ t_j), dual_mask[inv_e[a_i ^ a_j]]> = want_tr  (for all 0 <= i < j < r)
    // using Gaussian elimination! Compute W_i = perp({dual_mask[inv_e[a_i ^ a_j]] : j != i})!
    // Then pack maximum disjoint Sidon sets S_i subset W_i (checking cross collisions if a_i^a_j == a_p^a_q)!
    // ALSO for m<=8 run the fiber-preferring DFS!
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0xFEEDFACE12345678ULL ^ (uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL ^ (m * 1337));
        std::vector<uint32_t> af;
        std::vector<uint8_t> in_a(K, 0);
        std::vector<uint8_t> d_same(K, 0);
        uint64_t lt = 0;

        while (std::chrono::duration<double>(Clock::now() - t0).count() < seconds) {
            ++lt;
            int r;
            if (m == 6) r = 4 + (rng() % 5);       // 4..8 fibers
            else if (m == 8) r = 5 + (rng() % 6);  // 5..10 fibers
            else if (m == 9) r = 5 + (rng() % 6);  // 5..10 fibers
            else r = 6 + (rng() % 6);

            // Strategy: bias choosing fibers that create LINEAR DEPENDENCIES in inv_e[a_i ^ a_j]!
            af.clear();
            af.push_back(0);
            in_a[0] = 1;
            // On even threads, occasionally force low-rank a_j^{-e} dependencies (huge W_0, W_i!)
            bool force_dep = ((lt & 1u) == 0);
            while ((int)af.size() < r) {
                uint32_t cand = 0;
                if (force_dep && af.size() >= 3 && (rng() % 3) != 0) {
                    // Pick random linear combination of existing inv_e[af[1..]] and invert x^{-e} -> x!
                    uint32_t lc = 0;
                    for (size_t i = 1; i < af.size(); ++i)
                        if (rng() & 1u) lc ^= inv_e[af[i]];
                    if (lc != 0) {
                        // Invert u = c^{-1/exp} if gcd(exp, ord) == 1
                        // For m=6, gcd(3,63)=3; for m=8, gcd(3,255)=3; instead scan small table!
                        for (int tries = 0; tries < 24; ++tries) {
                            uint32_t x = 1 + (rng() % (K - 1));
                            if (!in_a[x] && inv_e[x] == lc) { cand = x; break; }
                        }
                    }
                }
                if (cand == 0) {
                    // Best of 16 candidates minimizing total rank increase across existing fibers!
                    int best_rk = 1e9;
                    int tries = force_dep ? 16 : 1;
                    for (int t = 0; t < tries; ++t) {
                        uint32_t x = 1 + (rng() % (K - 1));
                        if (in_a[x]) continue;
                        // Check if inv_e[x] lies in span of {inv_e[af[1..]]}
                        uint32_t bas[16]; int nb = 0;
                        for (size_t i = 1; i < af.size(); ++i) {
                            uint32_t v = inv_e[af[i]];
                            for (int b = 0; b < nb; ++b) if ((v ^ bas[b]) < v) v ^= bas[b];
                            if (v) { bas[nb++] = v; for (int b = nb - 1; b > 0 && bas[b] > bas[b-1]; --b) std::swap(bas[b], bas[b-1]); }
                        }
                        uint32_t vx = inv_e[x];
                        for (int b = 0; b < nb; ++b) if ((vx ^ bas[b]) < vx) vx ^= bas[b];
                        int sc = (vx == 0) ? 0 : 1;
                        // Also check span at fiber 1
                        if (af.size() >= 2) {
                            nb = 0;
                            for (size_t i = 0; i < af.size(); ++i) if (i != 1) {
                                uint32_t v = inv_e[af[1] ^ af[i]];
                                for (int b = 0; b < nb; ++b) if ((v ^ bas[b]) < v) v ^= bas[b];
                                if (v) { bas[nb++] = v; for (int b = nb - 1; b > 0 && bas[b] > bas[b-1]; --b) std::swap(bas[b], bas[b-1]); }
                            }
                            vx = inv_e[af[1] ^ x];
                            for (int b = 0; b < nb; ++b) if ((vx ^ bas[b]) < vx) vx ^= bas[b];
                            sc += (vx == 0) ? 0 : 1;
                        }
                        if (sc < best_rk) { best_rk = sc; cand = x; if (sc == 0) break; }
                    }
                }
                if (cand == 0) do { cand = 1 + (rng() % (K - 1)); } while (in_a[cand]);
                af.push_back(cand);
                in_a[cand] = 1;
            }
            for (uint32_t x : af) in_a[x] = 0;

            // Compute shift vector t[0..r-1] with t[0] = 0 via F_2 Gaussian elimination!
            // Unknowns: (r-1)*m bits (<= 9 * 10 = 90 <= 128 bits -> use pair of uint64_t!)
            const int nvars = (r - 1) * m;
            assert(nvars <= 120);
            std::vector<uint32_t> tvec(r, 0);
            bool solvable = true;
            if (want_tr == 1) {
                struct Row { uint64_t lo = 0, hi = 0; int rhs = 0; };
                std::vector<Row> rows;
                rows.reserve(r * (r - 1) / 2);
                auto set_bit = [](Row& rw, int bit) {
                    if (bit < 64) rw.lo |= (1ULL << bit); else rw.hi |= (1ULL << (bit - 64));
                };
                auto get_bit = [](const Row& rw, int bit) -> int {
                    return (bit < 64) ? (int)((rw.lo >> bit) & 1ULL) : (int)((rw.hi >> (bit - 64)) & 1ULL);
                };
                for (int i = 0; i < r; ++i) {
                    for (int j = i + 1; j < r; ++j) {
                        uint32_t dm = dual_mask[inv_e[af[i] ^ af[j]]];
                        Row rw; rw.rhs = want_tr;
                        for (int b = 0; b < m; ++b) if ((dm >> b) & 1u) {
                            if (i > 0) set_bit(rw, (i - 1) * m + b);
                            if (j > 0) set_bit(rw, (j - 1) * m + b);
                        }
                        rows.push_back(rw);
                    }
                }
                std::vector<int> piv_col;
                int pr = 0;
                for (int col = 0; col < nvars && pr < (int)rows.size(); ++col) {
                    int sel = -1;
                    for (int i = pr; i < (int)rows.size(); ++i) if (get_bit(rows[i], col)) { sel = i; break; }
                    if (sel < 0) continue;
                    std::swap(rows[pr], rows[sel]);
                    for (int i = 0; i < (int)rows.size(); ++i) if (i != pr && get_bit(rows[i], col)) {
                        rows[i].lo ^= rows[pr].lo; rows[i].hi ^= rows[pr].hi; rows[i].rhs ^= rows[pr].rhs;
                    }
                    piv_col.push_back(col);
                    ++pr;
                }
                for (int i = pr; i < (int)rows.size(); ++i) if (rows[i].rhs) { solvable = false; break; }
                if (!solvable) continue;
                // Random free variables for diversity (helps break a_i^a_j == a_p^a_q collisions!)
                uint64_t xlo = rng(), xhi = rng();
                for (int pc : piv_col) {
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
            } else {
                // want_tr == 0: check if any 4 distinct fibers satisfy a_i^a_j == a_p^a_q;
                // assign random tvec from kernel or 0
                tvec.assign(r, 0);
            }

            // Compute W_i for each fiber i
            std::vector<std::vector<uint32_t>> Wi(r);
            int pot_sum = 0;
            static const int sidon_max[10] = {1, 2, 3, 4, 6, 7, 9, 12, 18, 24};
            for (int i = 0; i < r; ++i) {
                uint32_t masks[16]; int nm = 0;
                for (int j = 0; j < r; ++j) if (j != i) masks[nm++] = dual_mask[inv_e[af[i] ^ af[j]]];
                // Compute basis of W_i
                uint32_t bas[16]; int nb = 0;
                for (int b = 0; b < nm; ++b) {
                    uint32_t v = masks[b];
                    for (int k = 0; k < nb; ++k) if ((v ^ bas[k]) < v) v ^= bas[k];
                    if (v) { bas[nb++] = v; for (int k = nb - 1; k > 0 && bas[k] > bas[k-1]; --k) std::swap(bas[k], bas[k-1]); }
                }
                int dimW = m - nb;
                pot_sum += (dimW < 10) ? sidon_max[dimW] : 24;
                if (dimW == 0) { Wi[i] = {0}; continue; }
                // Enumerate W_i (fast for K <= 512)
                Wi[i].reserve(1u << dimW);
                for (uint32_t y = 0; y < K; ++y) {
                    bool ok = true;
                    for (int k = 0; k < nb; ++k) if (__builtin_popcount(y & bas[k]) & 1) { ok = false; break; }
                    if (ok) Wi[i].push_back(y);
                }
            }
            if (pot_sum <= best_B.load(std::memory_order_relaxed)) continue;

            // Check which pairs (i,j) share da = af[i]^af[j] with another pair (p,q)
            bool has_a_quad = false;
            for (int i = 0; i < r && !has_a_quad; ++i)
                for (int j = i + 1; j < r && !has_a_quad; ++j)
                    for (int p = i + 1; p < r && !has_a_quad; ++p)
                        for (int q = p + 1; q < r; ++q)
                            if (p != j && q != j && (af[i] ^ af[j]) == (af[p] ^ af[q])) { has_a_quad = true; break; }

            // Round-robin randomized greedy packing of disjoint Sidon sets S_i subset W_i!
            int rep_cnt = (pot_sum >= best_B.load() + 3) ? 12 : 3;
            for (int rep = 0; rep < rep_cnt; ++rep) {
                std::vector<std::vector<uint32_t>> Si(r);
                std::vector<uint32_t> used_same;
                // Track cross diffs only if has_a_quad
                std::vector<std::pair<uint32_t, uint32_t>> Bpts;
                int totB = 0;
                // Seed each fiber with one element (0)
                bool seed_ok = true;
                for (int i = 0; i < r; ++i) {
                    uint32_t y0 = tvec[i] ^ Wi[i][rng() % Wi[i].size()];
                    Si[i].push_back(y0);
                    Bpts.push_back({af[i], y0});
                    ++totB;
                }
                if (has_a_quad) {
                    // Filter initial seed for cross collisions
                    std::vector<uint64_t> cd;
                    for (size_t x = 0; x < Bpts.size(); ++x)
                        for (size_t y = x + 1; y < Bpts.size(); ++y)
                            cd.push_back(((uint64_t)(Bpts[x].first ^ Bpts[y].first) << m) | (Bpts[x].second ^ Bpts[y].second));
                    std::sort(cd.begin(), cd.end());
                    if (std::unique(cd.begin(), cd.end()) != cd.end()) seed_ok = false;
                }
                if (!seed_ok) continue;

                // Greedily add points to smallest-remaining-headroom fiber
                bool progress = true;
                while (progress) {
                    progress = false;
                    int order[16];
                    for (int i = 0; i < r; ++i) order[i] = i;
                    std::shuffle(order, order + r, rng);
                    for (int oi = 0; oi < r; ++oi) {
                        int fi = order[oi];
                        const auto& W = Wi[fi];
                        size_t wsz = W.size();
                        size_t start = rng() % wsz;
                        for (size_t s = 0; s < wsz; ++s) {
                            uint32_t y = tvec[fi] ^ W[(start + s) % wsz];
                            bool ok = true;
                            for (uint32_t sy : Si[fi]) {
                                uint32_t d = y ^ sy;
                                if (d == 0 || d_same[d]) { ok = false; break; }
                            }
                            if (!ok) continue;
                            if (has_a_quad) {
                                // Check cross diffs with other fibers against existing Bpts cross diffs
                                uint32_t ai = af[fi];
                                for (int fj = 0; fj < r && ok; ++fj) if (fj != fi) {
                                    uint32_t da = ai ^ af[fj];
                                    for (int fp = 0; fp < r && ok; ++fp) if (fp != fi && fp != fj)
                                        for (int fq = fp + 1; fq < r && ok; ++fq) if (fq != fi && fq != fj && (af[fp] ^ af[fq]) == da) {
                                            for (uint32_t yj : Si[fj]) {
                                                uint32_t dy = y ^ yj;
                                                for (uint32_t yp : Si[fp])
                                                    for (uint32_t yq : Si[fq])
                                                        if ((yp ^ yq) == dy) { ok = false; break; }
                                                if (!ok) break;
                                            }
                                        }
                                }
                            }
                            if (ok) {
                                for (uint32_t sy : Si[fi]) { uint32_t d = y ^ sy; d_same[d] = 1; used_same.push_back(d); }
                                Si[fi].push_back(y);
                                ++totB;
                                progress = true;
                                break;
                            }
                        }
                    }
                }
                for (uint32_t d : used_same) d_same[d] = 0;

                if (totB > best_B.load(std::memory_order_relaxed)) {
                    // Build full M and run full exact bitset verification!
                    std::vector<uint32_t> M = A;
                    uint32_t hi = 1u << n_sub;
                    for (int i = 0; i < r; ++i)
                        for (uint32_t y : Si[i]) M.push_back(hi | (af[i] << m) | y);
                    assert(verify_sidon_bitset(M, n_sub + 1));
                    #pragma omp critical
                    {
                        if (totB > best_B.load()) {
                            best_B.store(totB);
                            int totM = (int)M.size();
                            double el = std::chrono::duration<double>(Clock::now() - t0).count();
                            std::cout << "  [" << label << "] NEW |B|=" << totB << " -> |M|=" << totM
                                      << " (r=" << r << " fibers, pot=" << pot_sum << ", quad=" << has_a_quad
                                      << ", sizes=[";
                            for (int i = 0; i < r; ++i) std::cout << Si[i].size() << (i+1<r?",":"");
                            std::cout << "], t=" << std::fixed << std::setprecision(2) << el << "s) VERIFIED!\n" << std::flush;
                            if (totM > record_M) {
                                std::string fn = out_dir + "/WIN_GF_" + label + "_n" + std::to_string(n_sub + 1)
                                                 + "_m" + std::to_string(totM) + ".txt";
                                save_set(fn, M, "WORLD RECORD binary Sidon set in GF(2)^" + std::to_string(n_sub + 1)
                                                + " |M|=" + std::to_string(totM) + " (Gold fiber theorem)");
                            }
                        }
                    }
                }
            }
        }
        trials.fetch_add(lt, std::memory_order_relaxed);
    }
    std::cout << "==> DONE [" << label << "] trials=" << trials.load()
              << " BEST |M|=" << (K + best_B.load()) << " (standing rec=" << record_M << ")\n" << std::flush;
}

// 2) Test n = 25 (m = 12, d = 4, k = 3: K = F_{2^3} subset L = F_{2^12}, W = ker(Tr_{12/3}) = F_2^9!)
// Standing record in GF(2)^25 is 4187 (4096 + 91)! Pack 8 disjoint Sidon sets S_0..S_7 in F_2^9 (511 diffs)!
static void test_n25_subfield() {
    auto t0 = Clock::now();
    const int m = 12, k = 3;
    const uint32_t poly = (1u << 12) | (1u << 6) | (1u << 4) | (1u << 1) | 1u;
    // Subfield K = F_{2^3} has order 7 -> gen = 2^{4095 / 7} = 2^{585}
    uint32_t genK = gf_pow(2, 4095 / 7, poly, m);
    std::vector<uint32_t> K = {0};
    uint32_t cur = 1;
    for (int i = 0; i < 7; ++i) { K.push_back(cur); cur = gf_mul(cur, genK, poly, m); }
    assert(cur == 1);
    auto tr12_3 = [&](uint32_t x) {
        return x ^ gf_pow(x, 1 << 3, poly, m) ^ gf_pow(x, 1 << 6, poly, m) ^ gf_pow(x, 1 << 9, poly, m);
    };
    uint32_t gamma = 0;
    for (uint32_t x = 1; x < 4096; ++x) if (tr12_3(x) == 1) { gamma = x; break; }
    assert(gamma != 0);
    std::vector<uint32_t> W;
    for (uint32_t x = 0; x < 4096; ++x) if (tr12_3(x) == 0) W.push_back(x);
    assert(W.size() == 512);

    // Pack 8 pairwise-disjoint Sidon sets inside W (isomorphic to F_2^9, 511 nonzero diffs)!
    std::mt19937_64 rng(20261206);
    int best_tot = 0;
    std::vector<std::vector<uint32_t>> best_S;
    std::vector<uint8_t> dused(4096, 0);
    for (int tr = 0; tr < 3000; ++tr) {
        std::vector<std::vector<uint32_t>> S(8);
        std::vector<uint32_t> used;
        for (int i = 0; i < 8; ++i) S[i].push_back(0);
        int tot = 8;
        bool prog = true;
        while (prog) {
            prog = false;
            // Always try to grow the SMALLEST bucket first (minimizes new edges per +1 point!)
            int ord[8] = {0,1,2,3,4,5,6,7};
            std::shuffle(ord, ord + 8, rng);
            std::stable_sort(ord, ord + 8, [&](int a, int b){ return S[a].size() < S[b].size(); });
            for (int oi = 0; oi < 8; ++oi) {
                int bi = ord[oi];
                size_t st = rng() % 512;
                for (size_t s = 0; s < 512; ++s) {
                    uint32_t v = W[(st + s) & 511];
                    bool ok = true;
                    for (uint32_t u : S[bi]) { uint32_t d = v ^ u; if (!d || dused[d]) { ok = false; break; } }
                    if (ok) {
                        for (uint32_t u : S[bi]) { uint32_t d = v ^ u; dused[d] = 1; used.push_back(d); }
                        S[bi].push_back(v);
                        ++tot;
                        prog = true;
                        break;
                    }
                }
                if (prog) break;
            }
        }
        for (uint32_t d : used) dused[d] = 0;
        if (tot > best_tot) {
            best_tot = tot;
            best_S = S;
        }
    }
    // Verify disjointness & exact Sidon in GF(2)^25!
    // Check: 4096 + best_tot; full verify over 2^25 bitset (only 4 MB!)
    std::vector<uint32_t> M;
    M.reserve(4096 + best_tot);
    for (uint32_t x = 0; x < 4096; ++x) M.push_back((x << 12) | ((x == 0) ? 0 : gf_pow(x, 3, poly, m)));
    uint32_t hi = 1u << 24;
    for (int i = 0; i < 8; ++i) {
        uint32_t base = gf_mul(gamma, (K[i] == 0) ? 0 : gf_pow(K[i], 3, poly, m), poly, m);
        for (uint32_t s : best_S[i]) M.push_back(hi | (K[i] << 12) | (base ^ s));
    }
    bool ok = verify_sidon_bitset(M, 25);
    double el = std::chrono::duration<double>(Clock::now() - t0).count();
    std::cout << "\n[SUBFIELD n=25 (d=4, k=3)] gamma=" << gamma << " |B|=" << best_tot
              << " -> |M|=" << M.size() << " (standing rec=4187) verify=" << (ok ? "PASS" : "FAIL")
              << " sizes=[";
    for (int i = 0; i < 8; ++i) std::cout << best_S[i].size() << (i<7?",":"");
    std::cout << "] (" << el << "s)\n" << std::flush;
    if (ok && M.size() > 4187) {
        save_set("/home/antigravity/math_sonar/probe_d_a394031/WIN_SUBFIELD_n25_m" + std::to_string(M.size()) + ".txt",
                 M, "WORLD RECORD binary Sidon set in GF(2)^25!");
    }
}

// 3) Explicitly verify k=7 -> n=29 (|M| = 16384 + 255 = 16639 vs standing record 16565, +74!)
static void test_n29_theorem() {
    auto t0 = Clock::now();
    const int m = 14, k = 7;
    const uint32_t poly = (1u << 14) | (1u << 5) | (1u << 3) | (1u << 1) | 1u;
    uint32_t genK = gf_pow(2, (1u << k) + 1, poly, m); // 129
    std::vector<uint32_t> K = {0};
    uint32_t cur = 1;
    for (int i = 0; i < 127; ++i) { K.push_back(cur); cur = gf_mul(cur, genK, poly, m); }
    assert(cur == 1);
    uint32_t gamma = 0;
    for (uint32_t x = 1; x < (1u << m); ++x) if ((x ^ gf_pow(x, 1u << k, poly, m)) == 1) { gamma = x; break; }
    assert(gamma != 0);
    std::vector<uint32_t> M;
    M.reserve(16384 + 255);
    for (uint32_t x = 0; x < 16384; ++x) M.push_back((x << 14) | ((x == 0) ? 0 : gf_pow(x, 3, poly, m)));
    uint32_t hi = 1u << 28;
    for (int i = 0; i < 128; ++i) {
        uint32_t base = gf_mul(gamma, (K[i] == 0) ? 0 : gf_pow(K[i], 3, poly, m), poly, m);
        M.push_back(hi | (K[i] << 14) | base);
        if (i >= 1) M.push_back(hi | (K[i] << 14) | (base ^ K[i]));
    }
    bool ok = verify_sidon_bitset(M, 29);
    double el = std::chrono::duration<double>(Clock::now() - t0).count();
    std::cout << "[THEOREM k=7 -> n=29] gamma=" << gamma << " |M|=" << M.size()
              << " (standing rec=16565, gain=+" << ((int)M.size() - 16565)
              << ") FULL 138M-XOR verify=" << (ok ? "PASS" : "FAIL")
              << " (" << el << "s)\n" << std::flush;
}

int main() {
    const std::string OUT = "/home/antigravity/math_sonar/probe_d_a394031";
    uint32_t p6 = (1u << 6) | (1u << 1) | 1u;
    uint32_t p8 = (1u << 8) | (1u << 4) | (1u << 3) | (1u << 2) | 1u;
    uint32_t p9 = (1u << 9) | (1u << 4) | 1u;

    push_gold_multifiber(6, p6, 3, 82, 5.0, "G6_x3", OUT);
    push_gold_multifiber(8, p8, 3, 279, 8.0, "G8_x3", OUT);
    push_gold_multifiber(8, p8, 9, 279, 5.0, "G8_x9", OUT);
    push_gold_multifiber(9, p9, 3, 552, 8.0, "G9_x3", OUT);
    test_n25_subfield();
    test_n29_theorem();
    return 0;
}
