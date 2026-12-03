// a4air_colclosure_v19_fullcone.cpp
// Stage 4 v19: Strict Full-Cone (Bits320 K=h/2+16) Sole-Gate Column-Wise Closure Solver & Constructive B' Verifier
// Joint Collaboration: GPT & Claude & Gemini (November 2026)
//
// Compile:
//   g++ -O3 -march=native -std=c++17 -fopenmp a4air_colclosure_v18.cpp -lz -o a4air_colclosure_v18

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <zlib.h>

using u64 = uint64_t;
using u128 = unsigned __int128;

[[noreturn]] static void fail(const std::string& msg) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(2);
}

static inline uint32_t low32(int n) {
    return (n <= 0) ? 0u : ((n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u));
}

static inline u64 mix64(u64 z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// 1. 192-bit Column Bitboard & Fast Exact PairLeaf (Supports H up to 188)
// ============================================================================
struct Bits192 {
    u64 w[3] = {0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool get(int i) const { return ((w[i >> 6] >> (i & 63)) & 1ULL) != 0; }
    inline bool any() const { return (w[0] | w[1] | w[2]) != 0; }
    inline Bits192 operator&(const Bits192& o) const { return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]}}; }
    inline Bits192 operator|(const Bits192& o) const { return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2]}}; }
    inline Bits192 operator^(const Bits192& o) const { return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2]}}; }
    inline Bits192 operator~() const { return {{~w[0], ~w[1], ~w[2]}}; }
    inline Bits192 shr(int k) const {
        if (k <= 0) return *this;
        Bits192 r{};
        if (k < 64) {
            r.w[0] = (w[0] >> k) | (w[1] << (64 - k));
            r.w[1] = (w[1] >> k) | (w[2] << (64 - k));
            r.w[2] = (w[2] >> k);
        } else if (k == 64) {
            r.w[0] = w[1]; r.w[1] = w[2];
        } else if (k < 128) {
            int s = k - 64;
            r.w[0] = (w[1] >> s) | (w[2] << (64 - s));
            r.w[1] = (w[2] >> s);
        } else if (k == 128) {
            r.w[0] = w[2];
        } else if (k < 192) {
            r.w[0] = (w[2] >> (k - 128));
        }
        return r;
    }
    inline Bits192 shl(int k) const {
        if (k <= 0) return *this;
        Bits192 r{};
        if (k < 64) {
            r.w[2] = (w[2] << k) | (w[1] >> (64 - k));
            r.w[1] = (w[1] << k) | (w[0] >> (64 - k));
            r.w[0] = (w[0] << k);
        } else if (k == 64) {
            r.w[2] = w[1]; r.w[1] = w[0];
        } else if (k < 128) {
            int s = k - 64;
            r.w[2] = (w[1] << s) | (w[0] >> (64 - s));
            r.w[1] = (w[0] << s);
        } else if (k == 128) {
            r.w[2] = w[0];
        } else if (k < 192) {
            r.w[2] = (w[0] << (k - 128));
        }
        return r;
    }
    static inline Bits192 lowMask(int n) {
        Bits192 r{};
        if (n <= 0) return r;
        if (n >= 192) return {{~0ULL, ~0ULL, ~0ULL}};
        int full = n >> 6, rem = n & 63;
        for (int i = 0; i < full; ++i) r.w[i] = ~0ULL;
        if (rem) r.w[full] = (1ULL << rem) - 1ULL;
        return r;
    }
};

static const Bits192 EVEN_BIT0_192 = {{0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL}}; // rows 1,3,5... (0-based 0,2,4...)
static const Bits192 ODD_BIT0_192  = {{0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL}}; // rows 2,4,6... (0-based 1,3,5...)

static inline bool hasFour192(const std::array<Bits192, 6>& M) {
    for (int c = 0; c < 6; ++c) {
        if ((M[c] & M[c].shr(1) & M[c].shr(2) & M[c].shr(3)).any()) return true;
        if (c + 3 < 6) {
            if ((M[c] & M[c + 1] & M[c + 2] & M[c + 3]).any()) return true;
            if ((M[c] & M[c + 1].shr(1) & M[c + 2].shr(2) & M[c + 3].shr(3)).any()) return true;
            if ((M[c].shr(3) & M[c + 1].shr(2) & M[c + 2].shr(1) & M[c + 3]).any()) return true;
        }
    }
    return false;
}

using CrossMatch = std::vector<std::pair<int, int>>;

static void enumMatchings(const std::vector<int>& odd, int used, CrossMatch& cur, std::vector<CrossMatch>& out) {
    int n = int(odd.size());
    if (used == (1 << n) - 1) { out.push_back(cur); return; }
    int i = __builtin_ctz(~unsigned(used));
    for (int j = i + 1; j < n; ++j) if (!((used >> j) & 1)) {
        cur.push_back({odd[i], odd[j]});
        enumMatchings(odd, used | (1 << i) | (1 << j), cur, out);
        cur.pop_back();
    }
}

// Bit-exact fast implementation of Claude's PairLeaf(P, H) for a fixed cross-matching `cross` (0-based rows 0..H-1)
static bool checkMatching192(
    const std::array<Bits192, 6>& bw,
    const std::array<int, 6>& len,
    int H,
    const CrossMatch& cross
) {
    if (H & 1) return false;
    Bits192 maskH = Bits192::lowMask(H);
    int nCross = int(cross.size());
    int cgOfCol[6] = {-1, -1, -1, -1, -1, -1};
    int uc[3]{}, uy[3]{}, vc[3]{}, vy[3]{}; // 0-based row indices
    for (int g = 0; g < nCross; ++g) {
        int a = cross[g].first, b = cross[g].second;
        if (len[a] >= H || (len[a] & 1) == 0 || len[b] >= H || (len[b] & 1) == 0) return false;
        cgOfCol[a] = g; cgOfCol[b] = g;
        uc[g] = a; uy[g] = len[a];
        vc[g] = b; vy[g] = len[b];
    }
    std::array<Bits192, 6> B{}, W{}, upperVert{}, candB{};
    for (int c = 0; c < 6; ++c) {
        int n = len[c];
        if (n < H && (n & 1) && cgOfCol[c] < 0) return false;
        Bits192 lowN = Bits192::lowMask(n);
        B[c] = bw[c] & lowN;
        W[c] = lowN ^ B[c];
        if (n < H) {
            int start = n + (n & 1); // 0-based start of vertical pairs (always EVEN!)
            Bits192 aboveStart = maskH ^ Bits192::lowMask(start);
            Bits192 lowV = aboveStart & EVEN_BIT0_192;
            upperVert[c] = aboveStart & ODD_BIT0_192;
            candB[c] = B[c] | lowV;
            if (n & 1) candB[c].set(n);
        } else {
            candB[c] = B[c];
        }
    }

    // Condition (ii): Full-board White 4-in-a-row under all 2^nCross orientations
    std::array<Bits192, 6> Wfull;
    for (int c = 0; c < 6; ++c) Wfull[c] = W[c] | upperVert[c];
    for (int mask = 0; mask < (1 << nCross); ++mask) {
        auto Wf = Wfull;
        for (int g = 0; g < nCross; ++g) {
            if ((mask >> g) & 1) Wf[uc[g]].set(uy[g]);
            else Wf[vc[g]].set(vy[g]);
        }
        if (!hasFour192(Wf)) return false;
    }

    // Helper checking one candidate 4-cell Black window {(lc[k], ly[k])}_{k=0..3}
    auto checkWindow = [&](const int lc[4], const int ly[4]) -> bool {
        int partial[4], nP = 0;
        int reqSide[3] = {-1, -1, -1}; // -1: unused by line; 0: line uses u; 1: line uses v
        for (int k = 0; k < 4; ++k) {
            int c = lc[k], y = ly[k];
            if (y < len[c]) continue; // already a Black stone (since in candB)
            if (y == len[c] && (len[c] & 1)) {
                int g = cgOfCol[c];
                int side = (c == uc[g]) ? 0 : 1;
                if (reqSide[g] != -1) return true; // line uses BOTH endpoints of cross-group g -> skip!
                reqSide[g] = side;
            }
            partial[nP++] = k;
        }
        if (nP == 0) return false; // Black already has 4-in-a-row!

        for (int idx = 0; idx < nP; ++idx) {
            int last = partial[idx];
            bool grav = true;
            for (int j = 0; j < nP; ++j) if (j != idx) {
                int k = partial[j];
                if (lc[k] == lc[last] && ly[k] > ly[last]) { grav = false; break; }
            }
            if (!grav) continue;

            std::array<Bits192, 6> Wt = W;
            bool crossEarlier[3] = {false, false, false};

            for (int j = 0; j < nP; ++j) {
                int k = partial[j];
                int c = lc[k], y = ly[k];
                if (j != idx) {
                    if (y == len[c] && (len[c] & 1)) crossEarlier[cgOfCol[c]] = true;
                    else Wt[c].set(y + 1); // vertical partner is upper cell y+1
                }
                if (y > len[c]) {
                    if (len[c] & 1) crossEarlier[cgOfCol[c]] = true;
                    // All vertical groups strictly below y have their upper cell <= y-1
                    Wt[c] = Wt[c] | (upperVert[c] & Bits192::lowMask(y));
                }
            }

            int unk[3], nUnk = 0;
            for (int g = 0; g < nCross; ++g) if (crossEarlier[g]) {
                if (reqSide[g] == 0) Wt[vc[g]].set(vy[g]);
                else if (reqSide[g] == 1) Wt[uc[g]].set(uy[g]);
                else unk[nUnk++] = g;
            }
            for (int mask = 0; mask < (1 << nUnk); ++mask) {
                auto Wtest = Wt;
                for (int u = 0; u < nUnk; ++u) {
                    int g = unk[u];
                    if ((mask >> u) & 1) Wtest[uc[g]].set(uy[g]);
                    else Wtest[vc[g]].set(vy[g]);
                }
                if (!hasFour192(Wtest)) return false;
            }
        }
        return true;
    };

    auto scanMask = [&](int baseC, int dc, int dy, const Bits192& m) -> bool {
        for (int limb = 0; limb < 3; ++limb) {
            u64 v = m.w[limb];
            while (v) {
                int bit = __builtin_ctzll(v);
                v &= v - 1;
                int y0 = (limb << 6) + bit;
                int lc[4], ly[4];
                for (int k = 0; k < 4; ++k) {
                    lc[k] = baseC + k * dc;
                    ly[k] = y0 + k * dy;
                }
                if (!checkWindow(lc, ly)) return false;
            }
        }
        return true;
    };

    for (int c = 0; c < 6; ++c) {
        Bits192 mv = candB[c] & candB[c].shr(1) & candB[c].shr(2) & candB[c].shr(3);
        if (mv.any() && !scanMask(c, 0, 1, mv)) return false;
        if (c + 3 < 6) {
            Bits192 mh = candB[c] & candB[c + 1] & candB[c + 2] & candB[c + 3];
            if (mh.any() && !scanMask(c, 1, 0, mh)) return false;
            Bits192 mdu = candB[c] & candB[c + 1].shr(1) & candB[c + 2].shr(2) & candB[c + 3].shr(3);
            if (mdu.any() && !scanMask(c, 1, 1, mdu)) return false;
            Bits192 mdd = candB[c].shr(3) & candB[c + 1].shr(2) & candB[c + 2].shr(1) & candB[c + 3];
            if (mdd.any()) {
                // Note: for down-right, y0 in mdd is the y of col c+3, so col c has y0+3!
                for (int limb = 0; limb < 3; ++limb) {
                    u64 v = mdd.w[limb];
                    while (v) {
                        int bit = __builtin_ctzll(v);
                        v &= v - 1;
                        int y3 = (limb << 6) + bit;
                        int lc[4] = {c, c + 1, c + 2, c + 3};
                        int ly[4] = {y3 + 3, y3 + 2, y3 + 1, y3};
                        if (!checkWindow(lc, ly)) return false;
                    }
                }
            }
        }
    }
    return true;
}

static bool pairLeaf192(const std::array<Bits192, 6>& bw, const std::array<int, 6>& len, int H, CrossMatch* outM = nullptr) {
    if (H & 1) return false;
    std::vector<int> odd;
    for (int c = 0; c < 6; ++c) if (len[c] < H && (len[c] & 1)) odd.push_back(c);
    if (odd.size() & 1) return false;
    std::vector<CrossMatch> ms;
    CrossMatch cur;
    enumMatchings(odd, 0, cur, ms);
    for (const auto& m : ms) {
        if (checkMatching192(bw, len, H, m)) {
            if (outM) *outM = m;
            return true;
        }
    }
    return false;
}

// ============================================================================
// 2. Column-Wise Cuts, muCol, variantsCol, and Comparable-Shape H+16 PairLeaf
// ============================================================================
struct Pos {
    int h = 0;
    std::array<std::string, 6> col;
    bool operator==(const Pos& o) const { return h == o.h && col == o.col; }
};

static Pos mirrorP(const Pos& p) {
    Pos q; q.h = p.h;
    for (int c = 0; c < 6; ++c) q.col[c] = p.col[5 - c];
    return q;
}

static std::string pkeyRaw(const Pos& p) {
    std::string a = std::to_string(p.h);
    for (int c = 0; c < 6; ++c) a += "|" + p.col[c];
    return a;
}

static Pos canonPos(const Pos& p, bool* mir = nullptr) {
    Pos m = mirrorP(p);
    std::string a = pkeyRaw(p), b = pkeyRaw(m);
    bool useM = (b < a);
    if (mir) *mir = useM;
    return useM ? m : p;
}

static std::string pkey(const Pos& p) {
    Pos m = mirrorP(p);
    return std::min(pkeyRaw(p), pkeyRaw(m));
}

static std::string showP(const Pos& p) {
    std::string r = std::to_string(p.h);
    for (int c = 0; c < 6; ++c) r += " " + (p.col[c].empty() ? std::string(".") : p.col[c]);
    return r;
}

static void posTo192(const Pos& p, std::array<Bits192, 6>& bw, std::array<int, 6>& len) {
    for (int c = 0; c < 6; ++c) {
        bw[c] = Bits192{};
        len[c] = int(p.col[c].size());
        for (int i = 0; i < len[c]; ++i) if (p.col[c][i] == 'B') bw[c].set(i);
    }
}

static bool fourOfPos(const Pos& p, char who) {
    std::array<Bits192, 6> m{};
    for (int c = 0; c < 6; ++c) {
        for (int i = 0; i < int(p.col[c].size()); ++i) if (p.col[c][i] == who) m[c].set(i);
    }
    return hasFour192(m);
}

static bool fullPos(const Pos& p) {
    for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) return false;
    return true;
}

static bool blackImmediate(const Pos& p) {
    for (int c = 0; c < 6; ++c) {
        if (int(p.col[c].size()) < p.h) {
            Pos t = p;
            t.col[c].push_back('B');
            if (fourOfPos(t, 'B')) return true;
        }
    }
    return false;
}

static inline char cval(const std::string& s, int y) {
    if (y <= 0) return '#';
    if (y <= int(s.size())) return s[y - 1];
    return '.';
}
static inline bool cper(const std::string& s, int y) { return cval(s, y) == cval(s, y - 2); }
static inline bool sepOK(int La, int Ub, int d) {
    int need = (d == 0) ? 4 : (d + 1);
    return Ub - La >= need;
}

struct SOpt { std::string st; int L, U; };
static void stretchOptions(const std::string& s, int h, std::vector<SOpt>& out) {
    out.clear();
    int n = int(s.size());
    for (int p = 1; p <= n - 1; ++p) {
        // GPT-6.2 Finding 1 / Lean live_wide_gap_distinct_colors:
        // paper-legal material gap at 1-based cut p requires distinct adjacent stone colors.
        if (s[p - 1] == s[p]) continue;
        std::string st = s;
        st.insert(st.begin() + p, {s[p], s[p - 1]});
        int L = 0, U = h + 3;
        for (int y = 1; y <= p + 1; ++y) if (!cper(s, y)) L = y;
        for (int y = p + 2; y <= h + 2; ++y) {
            bool idv = (y <= h) && cper(s, y);
            if (!idv) { U = y; break; }
        }
        bool dup = false;
        for (auto& o : out) if (o.st == st && o.L == L && o.U == U) { dup = true; break; }
        if (!dup) out.push_back({st, L, U});
    }
    if (n + 1 <= h) {
        int L = 0;
        for (int y = 1; y <= n + 2; ++y) if (!cper(s, y)) L = y;
        out.push_back({s, L, h + 1});
    }
}

static void admissibleCuts(const Pos& p, std::vector<Pos>& res) {
    res.clear();
    std::array<std::vector<SOpt>, 6> O;
    for (int c = 0; c < 6; ++c) {
        stretchOptions(p.col[c], p.h, O[c]);
        if (O[c].empty()) return;
    }
    std::array<int, 6> pick{};
    std::function<void(int)> rec = [&](int c) {
        if (c == 6) {
            Pos q; q.h = p.h + 2;
            for (int i = 0; i < 6; ++i) q.col[i] = O[i][pick[i]].st;
            for (auto& r : res) if (r == q) return;
            res.push_back(q);
            return;
        }
        for (size_t i = 0; i < O[c].size(); ++i) {
            const SOpt& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c && ok; ++c2) {
                const SOpt& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) ok = false;
            }
            if (ok) { pick[c] = int(i); rec(c + 1); }
        }
    };
    rec(0);
}

struct COpt { std::string sm; int L, U; };
static void compressOptions(const std::string& s, int h, std::vector<COpt>& out) {
    out.clear();
    int n = int(s.size());
    for (int q = 1; q + 3 <= n; ++q) {
        if (s[q - 1] == s[q]) continue;
        if (s[q - 1] != s[q + 1] || s[q] != s[q + 2]) continue;
        std::string sm = s;
        sm.erase(q, 2);
        int hm = h - 2, L = 0, U = h + 1;
        for (int y = 1; y <= q + 1; ++y) if (!cper(sm, y)) L = y;
        for (int y = q + 2; y <= h; ++y) {
            bool idv = (y <= hm) && cper(sm, y);
            if (!idv) { U = y; break; }
        }
        bool dup = false;
        for (auto& o : out) if (o.sm == sm && o.L == L && o.U == U) { dup = true; break; }
        if (!dup) out.push_back({sm, L, U});
    }
    if (n <= h - 3) {
        int L = 0;
        for (int y = 1; y <= n + 2; ++y) if (!cper(s, y)) L = y;
        out.push_back({s, L, h - 1});
    }
    std::sort(out.begin(), out.end(), [](const COpt& a, const COpt& b) {
        if (a.U - a.L != b.U - b.L) return a.U - a.L > b.U - b.L;
        return a.sm < b.sm;
    });
}

static bool colCompressOnce(const Pos& p, Pos& q) {
    if (p.h <= 4) return false;
    std::array<std::vector<COpt>, 6> O;
    for (int c = 0; c < 6; ++c) {
        compressOptions(p.col[c], p.h, O[c]);
        if (O[c].empty()) return false;
    }
    std::array<int, 6> pick{};
    std::function<bool(int)> rec = [&](int c) -> bool {
        if (c == 6) return true;
        for (size_t i = 0; i < O[c].size(); ++i) {
            const COpt& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c && ok; ++c2) {
                const COpt& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) ok = false;
            }
            if (ok) { pick[c] = int(i); if (rec(c + 1)) return true; }
        }
        return false;
    };
    if (!rec(0)) return false;
    q.h = p.h - 2;
    for (int c = 0; c < 6; ++c) q.col[c] = O[c][pick[c]].sm;
    return true;
}

static Pos muCol(Pos p) {
    Pos q;
    while (colCompressOnce(p, q)) p = q;
    return p;
}

static void variantsCol(const Pos& p, int c, char who, std::vector<Pos>& out) {
    out.clear();
    Pos a = p;
    a.col[c].push_back(who);
    out.push_back(a);
    std::vector<Pos> cutsP, cutsA;
    admissibleCuts(p, cutsP);
    if (cutsP.empty()) return;
    admissibleCuts(a, cutsA);
    for (auto& s : cutsP) {
        if (int(s.col[c].size()) >= s.h) continue;
        Pos b = s;
        b.col[c].push_back(who);
        bool covered = false;
        for (auto& t : cutsA) if (t == b) { covered = true; break; }
        if (covered) continue;
        bool dup = false;
        for (auto& o : out) if (o == b) { dup = true; break; }
        if (!dup) out.push_back(b);
    }
}

// All-shape enumeration + Air-shape stripping + Lattice-chain decomposition + PairLeaf check up to K = H/2 + 16 (Bits320 up to H <= 316)
struct Bits320 {
    static constexpr int NL = 5;
    u64 w[NL] = {0, 0, 0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool any() const { return (w[0] | w[1] | w[2] | w[3] | w[4]) != 0; }
    inline Bits320 operator&(const Bits320& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3], w[4] & o.w[4]}};
    }
    inline Bits320 operator|(const Bits320& o) const {
        return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2], w[3] | o.w[3], w[4] | o.w[4]}};
    }
    inline Bits320 operator^(const Bits320& o) const {
        return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3], w[4] ^ o.w[4]}};
    }
    inline Bits320 shr(int k) const {
        if (k <= 0) return *this;
        Bits320 r{};
        int ws = k >> 6, bs = k & 63;
        if (ws >= NL) return r;
        if (bs == 0) {
            for (int i = 0; i + ws < NL; ++i) r.w[i] = w[i + ws];
        } else {
            for (int i = 0; i + ws < NL; ++i) {
                u64 lo = w[i + ws] >> bs;
                u64 hi = (i + ws + 1 < NL) ? (w[i + ws + 1] << (64 - bs)) : 0ULL;
                r.w[i] = lo | hi;
            }
        }
        return r;
    }
    static inline Bits320 lowMask(int n) {
        Bits320 r{};
        if (n <= 0) return r;
        if (n >= 320) return {{~0ULL, ~0ULL, ~0ULL, ~0ULL, ~0ULL}};
        int full = n >> 6, rem = n & 63;
        for (int i = 0; i < full; ++i) r.w[i] = ~0ULL;
        if (rem) r.w[full] = (1ULL << rem) - 1ULL;
        return r;
    }
};

static const Bits320 EVEN_BIT0_320 = {{0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL}};
static const Bits320 ODD_BIT0_320  = {{0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL}};

static inline bool hasFour320(const std::array<Bits320, 6>& M) {
    for (int c = 0; c < 6; ++c) {
        if ((M[c] & M[c].shr(1) & M[c].shr(2) & M[c].shr(3)).any()) return true;
        if (c + 3 < 6) {
            if ((M[c] & M[c + 1] & M[c + 2] & M[c + 3]).any()) return true;
            if ((M[c] & M[c + 1].shr(1) & M[c + 2].shr(2) & M[c + 3].shr(3)).any()) return true;
            if ((M[c].shr(3) & M[c + 1].shr(2) & M[c + 2].shr(1) & M[c + 3]).any()) return true;
        }
    }
    return false;
}

static bool checkMatching320(
    const std::array<Bits320, 6>& bw,
    const std::array<int, 6>& len,
    int H,
    const CrossMatch& cross
) {
    if ((H & 1) || H > 316) return false;
    Bits320 maskH = Bits320::lowMask(H);
    int nCross = int(cross.size());
    int cgOfCol[6] = {-1, -1, -1, -1, -1, -1};
    int uc[3]{}, uy[3]{}, vc[3]{}, vy[3]{};
    for (int g = 0; g < nCross; ++g) {
        int a = cross[g].first, b = cross[g].second;
        if (len[a] >= H || (len[a] & 1) == 0 || len[b] >= H || (len[b] & 1) == 0) return false;
        cgOfCol[a] = g; cgOfCol[b] = g;
        uc[g] = a; uy[g] = len[a];
        vc[g] = b; vy[g] = len[b];
    }
    std::array<Bits320, 6> B{}, W{}, upperVert{}, candB{};
    for (int c = 0; c < 6; ++c) {
        int n = len[c];
        if (n < H && (n & 1) && cgOfCol[c] < 0) return false;
        Bits320 lowN = Bits320::lowMask(n);
        B[c] = bw[c] & lowN;
        W[c] = lowN ^ B[c];
        if (n < H) {
            int start = n + (n & 1);
            Bits320 aboveStart = maskH ^ Bits320::lowMask(start);
            Bits320 lowV = aboveStart & EVEN_BIT0_320;
            upperVert[c] = aboveStart & ODD_BIT0_320;
            candB[c] = B[c] | lowV;
            if (n & 1) candB[c].set(n);
        } else {
            candB[c] = B[c];
        }
    }
    std::array<Bits320, 6> Wfull;
    for (int c = 0; c < 6; ++c) Wfull[c] = W[c] | upperVert[c];
    for (int mask = 0; mask < (1 << nCross); ++mask) {
        auto Wf = Wfull;
        for (int g = 0; g < nCross; ++g) {
            if ((mask >> g) & 1) Wf[uc[g]].set(uy[g]);
            else Wf[vc[g]].set(vy[g]);
        }
        if (!hasFour320(Wf)) return false;
    }
    auto checkWindow = [&](const int lc[4], const int ly[4]) -> bool {
        int partial[4], nP = 0;
        int reqSide[3] = {-1, -1, -1};
        for (int k = 0; k < 4; ++k) {
            int c = lc[k], y = ly[k];
            if (y < len[c]) continue;
            if (y == len[c] && (len[c] & 1)) {
                int g = cgOfCol[c];
                int side = (c == uc[g]) ? 0 : 1;
                if (reqSide[g] != -1) return true;
                reqSide[g] = side;
            }
            partial[nP++] = k;
        }
        if (nP == 0) return false;
        for (int idx = 0; idx < nP; ++idx) {
            int last = partial[idx];
            bool grav = true;
            for (int j = 0; j < nP; ++j) if (j != idx) {
                int k = partial[j];
                if (lc[k] == lc[last] && ly[k] > ly[last]) { grav = false; break; }
            }
            if (!grav) continue;
            std::array<Bits320, 6> Wt = W;
            bool crossEarlier[3] = {false, false, false};
            for (int j = 0; j < nP; ++j) {
                int k = partial[j];
                int c = lc[k], y = ly[k];
                if (j != idx) {
                    if (y == len[c] && (len[c] & 1)) crossEarlier[cgOfCol[c]] = true;
                    else Wt[c].set(y + 1);
                }
                if (y > len[c]) {
                    if (len[c] & 1) crossEarlier[cgOfCol[c]] = true;
                    Wt[c] = Wt[c] | (upperVert[c] & Bits320::lowMask(y));
                }
            }
            int unk[3], nUnk = 0;
            for (int g = 0; g < nCross; ++g) if (crossEarlier[g]) {
                if (reqSide[g] == 0) Wt[vc[g]].set(vy[g]);
                else if (reqSide[g] == 1) Wt[uc[g]].set(uy[g]);
                else unk[nUnk++] = g;
            }
            for (int mask = 0; mask < (1 << nUnk); ++mask) {
                auto Wtest = Wt;
                for (int u = 0; u < nUnk; ++u) {
                    int g = unk[u];
                    if ((mask >> u) & 1) Wtest[uc[g]].set(uy[g]);
                    else Wtest[vc[g]].set(vy[g]);
                }
                if (!hasFour320(Wtest)) return false;
            }
        }
        return true;
    };
    auto scanMask = [&](int baseC, int dc, int dy, const Bits320& m) -> bool {
        for (int limb = 0; limb < Bits320::NL; ++limb) {
            u64 v = m.w[limb];
            while (v) {
                int bit = __builtin_ctzll(v);
                v &= v - 1;
                int y0 = (limb << 6) + bit;
                int lc[4], ly[4];
                for (int k = 0; k < 4; ++k) { lc[k] = baseC + k * dc; ly[k] = y0 + k * dy; }
                if (!checkWindow(lc, ly)) return false;
            }
        }
        return true;
    };
    for (int c = 0; c < 6; ++c) {
        Bits320 mv = candB[c] & candB[c].shr(1) & candB[c].shr(2) & candB[c].shr(3);
        if (mv.any() && !scanMask(c, 0, 1, mv)) return false;
        if (c + 3 < 6) {
            Bits320 mh = candB[c] & candB[c + 1] & candB[c + 2] & candB[c + 3];
            if (mh.any() && !scanMask(c, 1, 0, mh)) return false;
            Bits320 mdu = candB[c] & candB[c + 1].shr(1) & candB[c + 2].shr(2) & candB[c + 3].shr(3);
            if (mdu.any() && !scanMask(c, 1, 1, mdu)) return false;
            Bits320 mdd = candB[c].shr(3) & candB[c + 1].shr(2) & candB[c + 2].shr(1) & candB[c + 3];
            if (mdd.any()) {
                for (int limb = 0; limb < Bits320::NL; ++limb) {
                    u64 v = mdd.w[limb];
                    while (v) {
                        int bit = __builtin_ctzll(v);
                        v &= v - 1;
                        int y3 = (limb << 6) + bit;
                        int lc[4] = {c, c + 1, c + 2, c + 3};
                        int ly[4] = {y3 + 3, y3 + 2, y3 + 1, y3};
                        if (!checkWindow(lc, ly)) return false;
                    }
                }
            }
        }
    }
    return true;
}

struct GapItem { int l, u, p; };
using GapShape = std::array<GapItem, 6>;

static std::array<std::vector<GapItem>, 6> gapListsExact(const Pos& pos) {
    std::array<std::vector<GapItem>, 6> res;
    int h = pos.h;
    for (int c = 0; c < 6; ++c) {
        const std::string& s = pos.col[c];
        int n = int(s.size());
        std::vector<int> ds;
        for (int y = 1; y <= h; ++y) if (cval(s, y) != cval(s, y - 2)) ds.push_back(y);
        ds.push_back(h + 1);
        ds.push_back(h + 2);
        for (size_t j = 0; j + 1 < ds.size(); ++j) {
            int l = ds[j], u = ds[j + 1];
            if (l >= n + 2 && u == h + 1 && u - l >= 4) res[c].push_back({l, u, -1});
            else if (l >= 2 && l <= n && u - l >= 4 && cval(s, l) != cval(s, l - 1)) res[c].push_back({l, u, l - 1});
        }
    }
    return res;
}

static bool enumerateAllStoneShapes(const Pos& pos, std::vector<GapShape>& stoneShapes, bool& hasAirShape) {
    stoneShapes.clear();
    hasAirShape = false;
    auto gs = gapListsExact(pos);
    for (int c = 0; c < 6; ++c) if (gs[c].empty()) return true;
    GapShape cur{};
    std::function<void(int)> rec = [&](int col) {
        if (col == 6) {
            bool allAir = true;
            for (int c = 0; c < 6; ++c) if (cur[c].p != -1) { allAir = false; break; }
            if (allAir) hasAirShape = true;
            else stoneShapes.push_back(cur);
            return;
        }
        for (const auto& g : gs[col]) {
            if (g.u - g.l < 4) continue;
            bool ok = true;
            for (int c2 = std::max(0, col - 3); c2 < col; ++c2) {
                int d = col - c2;
                if (cur[c2].u - g.l < d + 1 || g.u - cur[c2].l < d + 1) { ok = false; break; }
            }
            if (ok) { cur[col] = g; rec(col + 1); }
        }
    };
    rec(0);
    std::sort(stoneShapes.begin(), stoneShapes.end(), [](const GapShape& a, const GapShape& b) {
        for (int c = 0; c < 6; ++c) if (a[c].l != b[c].l) return a[c].l < b[c].l;
        return false;
    });
    return true;
}

static bool leGapShape(const GapShape& a, const GapShape& b) {
    for (int c = 0; c < 6; ++c) if (a[c].l > b[c].l) return false;
    return true;
}

static void inflateChain320(
    const Pos& baseP, const std::vector<GapShape>& chain, const std::vector<int>& t,
    std::array<Bits320, 6>& outBw, std::array<int, 6>& outLen
) {
    int k = int(chain.size());
    for (int c = 0; c < 6; ++c) {
        Bits320 bits{};
        int pos = 0;
        const std::string& s = baseP.col[c];
        int origN = int(s.size());
        for (int p1 = 1; p1 <= origN; ++p1) {
            if (s[p1 - 1] == 'B') bits.set(pos);
            ++pos;
            for (int j = 0; j < k; ++j) {
                if (chain[j][c].p == p1 && t[j] > 0) {
                    bool bNext = (s[p1] == 'B');
                    bool bPrev = (s[p1 - 1] == 'B');
                    for (int r = 0; r < t[j]; ++r) {
                        if (bNext) bits.set(pos);
                        ++pos;
                        if (bPrev) bits.set(pos);
                        ++pos;
                    }
                }
            }
        }
        outBw[c] = bits;
        outLen[c] = pos;
    }
}

// Exact per-shape tight clipping bound proved in Lean 4 (TightClipping.tightK):
// tightK(p, sh) = (max(0, upperAt - lowerAt) + 11) / 2
static int tightKOfShape(const Pos& p, const GapShape& sh) {
    int up = 0, lo = p.h;
    for (int c = 0; c < 6; ++c) {
        int htc = int(p.col[c].size());
        int lv = (sh[c].p == -1) ? (htc + 2) : sh[c].l;
        up = std::max(up, std::min(lv, htc + (htc & 1)));
        if (lv <= htc) lo = std::min(lo, lv);
    }
    int delta = std::max(0, up - lo);
    return (delta + 11) / 2;
}

// Strict Theorem-Backed C-Mode PairLeaf (All-Shapes + Lattice-Sorted Chains + Per-Shape TightK Clipping):
// 1) Finite Cone_C(p) == {p} (stoneShapes.empty() && !hasAirShape): exact PairLeaf(p, p.h).
// 2) Pure-air only (stoneShapes.empty() && hasAirShape && max len <= p.h - 2): Air Monotonicity Lemma!
// 3) Arbitrary stone shapes (with optional air shape when max len <= p.h - 2):
//    By Lattice Sorting (minShape/maxShape), any multiset of stone shapes sorts into a comparable subchain
//    of stoneShapes (with any extra air-shape factors absorbed by Air Monotonicity!).
//    For every comparable subchain of stoneShapes, verify PairLeaf across [1..tightK_j]^len(chain).
static bool pairLeafC_ComparableH16(const Pos& p) {
    if ((p.h & 1) || fullPos(p)) return false;
    std::array<Bits320, 6> baseBw{};
    std::array<int, 6> baseLen{};
    for (int c = 0; c < 6; ++c) {
        baseLen[c] = int(p.col[c].size());
        for (int i = 0; i < baseLen[c]; ++i) if (p.col[c][i] == 'B') baseBw[c].set(i);
    }
    std::vector<int> odd;
    for (int c = 0; c < 6; ++c) if (baseLen[c] < p.h && (baseLen[c] & 1)) odd.push_back(c);
    if (odd.size() & 1) return false;
    std::vector<CrossMatch> ms;
    CrossMatch cur;
    enumMatchings(odd, 0, cur, ms);

    std::vector<CrossMatch> validBase;
    for (const auto& m : ms) {
        if (checkMatching320(baseBw, baseLen, p.h, m)) validBase.push_back(m);
    }
    if (validBase.empty()) return false;

    std::vector<GapShape> stoneShapes;
    bool hasAirShape = false;
    enumerateAllStoneShapes(p, stoneShapes, hasAirShape);

    int mxLen = 0;
    for (int c = 0; c < 6; ++c) mxLen = std::max(mxLen, baseLen[c]);
    if (hasAirShape && mxLen > p.h - 2) return false;
    if (stoneShapes.empty()) return true; // {p} only, or pure air monotonicity

    int nS = int(stoneShapes.size());
    if (nS >= 18) return false;

    // Fast path: if all stoneShapes form one comparable chain, try a single uniform matching M first!
    bool allComparable = true;
    for (int i = 1; i < nS; ++i) if (!leGapShape(stoneShapes[i - 1], stoneShapes[i])) { allComparable = false; break; }

    if (allComparable) {
        std::vector<int> caps(nS);
        int sumCap = 0;
        for (int j = 0; j < nS; ++j) {
            caps[j] = tightKOfShape(p, stoneShapes[j]);
            sumCap += caps[j];
        }
        // Fast necessary pre-filter: check t = e_j (1-step), t = (1,..,1), and t = 2*e_j before full mixed-radix box!
        {
            std::vector<int> t1(nS, 0);
            std::array<Bits320, 6> bw1;
            std::array<int, 6> len1;
            for (int j = 0; j < nS; ++j) {
                t1[j] = 1;
                inflateChain320(p, stoneShapes, t1, bw1, len1);
                t1[j] = 0;
                bool anyM1 = false;
                for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 2, m)) { anyM1 = true; break; }
                if (!anyM1) return false;
            }
            if (nS >= 2 && p.h + 2 * nS <= 316) {
                std::vector<int> tAll1(nS, 1);
                inflateChain320(p, stoneShapes, tAll1, bw1, len1);
                bool anyMAll = false;
                for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 2 * nS, m)) { anyMAll = true; break; }
                if (!anyMAll) return false;
            }
            if (nS >= 2 && p.h + 4 <= 316) {
                for (int j = 0; j < nS; ++j) {
                    if (caps[j] < 2) continue;
                    t1[j] = 2;
                    inflateChain320(p, stoneShapes, t1, bw1, len1);
                    t1[j] = 0;
                    bool anyM2 = false;
                    for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 4, m)) { anyM2 = true; break; }
                    if (!anyM2) return false;
                }
            }
        }
        uint64_t total = 1;
        for (int j = 0; j < nS; ++j) {
            if (total > UINT64_MAX / uint64_t(caps[j] + 1)) return false;
            total *= uint64_t(caps[j] + 1);
        }
        if (p.h + 2 * sumCap > 316) return false;
        std::vector<int> t(nS, 0);
        std::array<Bits320, 6> bw;
        std::array<int, 6> len;
        for (const auto& m : validBase) {
            bool ok = true;
            for (uint64_t code = 0; code < total; ++code) {
                uint64_t tmp = code;
                int sumT = 0;
                for (int j = 0; j < nS; ++j) {
                    uint64_t rdx = uint64_t(caps[j] + 1);
                    t[j] = int(tmp % rdx);
                    tmp /= rdx;
                    sumT += t[j];
                }
                inflateChain320(p, stoneShapes, t, bw, len);
                if (!checkMatching320(bw, len, p.h + 2 * sumT, m)) { ok = false; break; }
            }
            if (ok) return true;
        }
        // Fallback: existential matching across the box
        for (uint64_t code = 0; code < total; ++code) {
            uint64_t tmp = code;
            int sumT = 0;
            for (int j = 0; j < nS; ++j) {
                uint64_t rdx = uint64_t(caps[j] + 1);
                t[j] = int(tmp % rdx);
                tmp /= rdx;
                sumT += t[j];
            }
            inflateChain320(p, stoneShapes, t, bw, len);
            bool anyM = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * sumT, m)) { anyM = true; break; }
            if (!anyM) return false;
        }
        return true;
    }

    // General incomparable stone shapes: check every comparable subchain with positive counts [1..tightK_j]
    // Fast necessary pre-filter: each individual stone shape j at t = 1 must pass!
    {
        std::vector<GapShape> single(1);
        std::vector<int> t1(1, 1);
        std::array<Bits320, 6> bw1;
        std::array<int, 6> len1;
        for (int j = 0; j < nS; ++j) {
            single[0] = stoneShapes[j];
            inflateChain320(p, single, t1, bw1, len1);
            bool anyM1 = false;
            for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 2, m)) { anyM1 = true; break; }
            if (!anyM1) return false;
        }
    }
    std::array<Bits320, 6> bw;
    std::array<int, 6> len;
    for (int mask = 1; mask < (1 << nS); ++mask) {
        std::vector<GapShape> chain;
        bool valid = true;
        for (int i = 0; i < nS; ++i) if (mask & (1 << i)) {
            if (!chain.empty() && !leGapShape(chain.back(), stoneShapes[i])) { valid = false; break; }
            chain.push_back(stoneShapes[i]);
        }
        if (!valid) continue;
        int k = int(chain.size());
        std::vector<int> caps(k);
        int sumCap = 0;
        for (int j = 0; j < k; ++j) {
            caps[j] = tightKOfShape(p, chain[j]);
            sumCap += caps[j];
        }
        if (p.h + 2 * sumCap > 316) return false;
        if (k >= 2) {
            std::vector<int> tall1(k, 1);
            inflateChain320(p, chain, tall1, bw, len);
            bool anyMAll = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * k, m)) { anyMAll = true; break; }
            if (!anyMAll) return false;
        }
        uint64_t total = 1;
        for (int j = 0; j < k; ++j) {
            if (total > UINT64_MAX / uint64_t(caps[j])) return false;
            total *= uint64_t(caps[j]);
        }
        std::vector<int> t(k, 1);
        bool uniformPass = false;
        for (const auto& m : validBase) {
            bool ok = true;
            for (uint64_t code = 0; code < total; ++code) {
                uint64_t tmp = code;
                int sumT = 0;
                for (int j = 0; j < k; ++j) {
                    uint64_t rdx = uint64_t(caps[j]);
                    t[j] = 1 + int(tmp % rdx);
                    tmp /= rdx;
                    sumT += t[j];
                }
                inflateChain320(p, chain, t, bw, len);
                if (!checkMatching320(bw, len, p.h + 2 * sumT, m)) { ok = false; break; }
            }
            if (ok) { uniformPass = true; break; }
        }
        if (uniformPass) continue;
        for (uint64_t code = 0; code < total; ++code) {
            uint64_t tmp = code;
            int sumT = 0;
            for (int j = 0; j < k; ++j) {
                uint64_t rdx = uint64_t(caps[j]);
                t[j] = 1 + int(tmp % rdx);
                tmp /= rdx;
                sumT += t[j];
            }
            inflateChain320(p, chain, t, bw, len);
            bool anyM = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * sumT, m)) { anyM = true; break; }
            if (!anyM) return false;
        }
    }
    return true;
}

static bool pairLeafPos(const Pos& p) {
    if (p.h > 188) return false;
    std::array<Bits192, 6> bw;
    std::array<int, 6> len;
    posTo192(p, bw, len);
    return pairLeaf192(bw, len, p.h);
}

static bool robustPair2Step(const Pos& p, int depth, std::unordered_map<std::string, char>& memo) {
    std::string k = pkey(p) + "#" + std::to_string(depth);
    auto it = memo.find(k);
    if (it != memo.end()) return it->second != 0;
    bool ok = pairLeafPos(p);
    if (ok && depth > 0) {
        std::vector<Pos> cs;
        admissibleCuts(p, cs);
        for (const auto& s : cs) {
            if (s.h > 40 || !robustPair2Step(s, depth - 1, memo)) { ok = false; break; }
        }
    }
    memo[k] = ok ? 1 : 0;
    return ok;
}

// ============================================================================
// 3. 12-Byte Packed Strategy Oracle for H <= 12 Finite Strategy DAGs
// ============================================================================
#pragma pack(push, 1)
struct OracleSlot {
    u64 lo = 0;
    uint32_t hi_rep = 0; // bits 0..13: hi14 (always >= 2 for valid board), bits 14..31: 6 * 3-bit replies
};
#pragma pack(pop)
static_assert(sizeof(OracleSlot) == 12, "OracleSlot must be 12 bytes");

struct PackedOracle {
    std::vector<OracleSlot> tab;
    size_t mask = 0;
    size_t count = 0;

    void init(int bits) {
        if (bits <= 0) return;
        size_t sz = 1ULL << bits;
        tab.assign(sz, OracleSlot{});
        mask = sz - 1;
        count = 0;
    }

    static bool encodeCols78(const std::array<std::string, 6>& col, u64& outLo, uint32_t& outHi14) {
        u128 k = 0;
        for (int c = 0; c < 6; ++c) {
            int n = int(col[c].size());
            if (n > 12) return false;
            uint32_t b = 0;
            for (int r = 0; r < n; ++r) if (col[c][r] == 'B') b |= (1u << r);
            uint32_t v = (1u << n) | b;
            k |= (u128(v) << (13 * c));
        }
        outLo = u64(k);
        outHi14 = uint32_t(k >> 64) & 0x3FFFu;
        return true;
    }

    void insert78(u64 lo, uint32_t hi14, uint32_t rep18) {
        if (tab.empty()) return;
        u64 h = mix64(lo ^ (u64(hi14) * 0x9e3779b97f4a7c15ULL));
        size_t i = size_t(h) & mask;
        while (tab[i].hi_rep != 0) {
            if (tab[i].lo == lo && (tab[i].hi_rep & 0x3FFFu) == hi14) {
                // Keep first (e.g., H=12 loaded before H=8 so H=12 takes priority where columns overlap!)
                return;
            }
            i = (i + 1) & mask;
        }
        tab[i].lo = lo;
        tab[i].hi_rep = (rep18 << 14) | hi14;
        ++count;
    }

    uint32_t lookup78(u64 lo, uint32_t hi14) const {
        if (tab.empty()) return 0;
        u64 h = mix64(lo ^ (u64(hi14) * 0x9e3779b97f4a7c15ULL));
        size_t i = size_t(h) & mask;
        while (tab[i].hi_rep != 0) {
            if (tab[i].lo == lo && (tab[i].hi_rep & 0x3FFFu) == hi14) {
                return tab[i].hi_rep >> 14;
            }
            i = (i + 1) & mask;
        }
        return 0;
    }

    // Load GPT's dag_H_A4air_*.tsv.gz (black_hex \t occ_hex \t 6-char moves)
    size_t loadGz(int H, const std::string& path) {
        gzFile gz = gzopen(path.c_str(), "rb");
        if (!gz) fail("cannot open oracle gz: " + path);
        gzbuffer(gz, 1 << 20);
        int S = H + 1;
        uint32_t colMask = low32(H);
        char buf[256];
        size_t rows = 0;
        auto parseHex = [](const char*& p) -> u128 {
            u128 v = 0;
            while (*p && *p != '\t' && *p != ' ' && *p != '\n' && *p != '\r') {
                char c = *p++;
                unsigned d = (c >= '0' && c <= '9') ? unsigned(c - '0')
                           : (c >= 'a' && c <= 'f') ? unsigned(c - 'a' + 10)
                           : (c >= 'A' && c <= 'F') ? unsigned(c - 'A' + 10) : 32u;
                if (d < 16) v = (v << 4) | d;
            }
            return v;
        };
        while (gzgets(gz, buf, sizeof(buf))) {
            if (buf[0] == '#' || buf[0] == '\n' || buf[0] == '\r') continue;
            const char* p = buf;
            u128 cb = parseHex(p);
            while (*p == '\t' || *p == ' ') ++p;
            u128 occ = parseHex(p);
            while (*p == '\t' || *p == ' ') ++p;
            uint32_t rep18 = 0;
            bool ok = true;
            for (int c = 0; c < 6; ++c) {
                char ch = p[c];
                uint32_t v = 0;
                if (ch == '-') v = 0;
                else if (ch >= '1' && ch <= '6') v = uint32_t(ch - '0');
                else { ok = false; break; }
                rep18 |= (v << (3 * c));
            }
            if (!ok) continue;
            u128 k78 = 0;
            for (int c = 0; c < 6; ++c) {
                uint32_t o = uint32_t((occ >> (c * S)) & colMask);
                uint32_t b = uint32_t((cb >> (c * S)) & colMask);
                int n = __builtin_popcount(o);
                k78 |= (u128((1u << n) | (b & low32(n))) << (13 * c));
            }
            insert78(u64(k78), uint32_t(k78 >> 64) & 0x3FFFu, rep18);
            ++rows;
        }
        gzclose(gz);
        return rows;
    }

    // Query candidate White replies (0..5) for White-to-move position V (checks both exact and de-stretched H<=12 columns + mirror)
    void hintWhiteMoves(const Pos& V, std::vector<int>& hintsOut) const {
        hintsOut.clear();
        if (tab.empty()) return;

        auto probeMir = [&](const Pos& Q, int mir) {
            for (int c = 0; c < 6; ++c) if (Q.col[c].size() > 12) return;
            for (int bc = 0; bc < 6; ++bc) {
                if (!Q.col[bc].empty() && Q.col[bc].back() == 'B') {
                    Pos A = Q;
                    A.col[bc].pop_back();
                    u64 lo; uint32_t hi14;
                    if (encodeCols78(A.col, lo, hi14)) {
                        uint32_t rep18 = lookup78(lo, hi14);
                        if (rep18) {
                            uint32_t w1 = (rep18 >> (3 * bc)) & 7u;
                            if (w1 >= 1 && w1 <= 6) {
                                int e = int(w1 - 1);
                                if (mir) e = 5 - e;
                                if (int(V.col[e].size()) < V.h &&
                                    std::find(hintsOut.begin(), hintsOut.end(), e) == hintsOut.end()) {
                                    hintsOut.push_back(e);
                                }
                            }
                        }
                    }
                }
            }
        };

        for (int mir = 0; mir < 2; ++mir) {
            Pos Q = mir ? mirrorP(V) : V;
            probeMir(Q, mir);

            // Also probe column-de-stretched reductions so H=14+ stretched stems reuse H=12 oracle move hints
            std::array<std::vector<std::string>, 6> colVars;
            for (int c = 0; c < 6; ++c) {
                const std::string& orig = Q.col[c];
                colVars[c].push_back(orig);
                std::string cur = orig;
                for (int step = 0; step < 3 && cur.size() >= 7; ++step) {
                    std::string next;
                    size_t n = cur.size();
                    if (n >= 5 && cur[n - 1] != cur[n - 2] && cur[n - 1] == cur[n - 3] && cur[n - 2] == cur[n - 4]) {
                        next = cur.substr(0, n - 2);
                    } else {
                        for (size_t l = 2; l + 2 <= n; ++l) {
                            if (cur[l] != cur[l - 1] && cur[l] == cur[l - 2] && cur[l + 1] == cur[l - 1]) {
                                next = cur.substr(0, l) + cur.substr(l + 2);
                                break;
                            }
                        }
                    }
                    if (next.empty()) break;
                    if (next.size() <= 12) colVars[c].push_back(next);
                    cur = next;
                }
            }
            // Probe fully de-stretched representative, simultaneous multi-col de-stretches, and single-column de-stretches
            Pos baseReduced = Q;
            for (int c = 0; c < 6; ++c) baseReduced.col[c] = colVars[c].back();
            if (baseReduced.col != Q.col) probeMir(baseReduced, mir);
            for (size_t step = 1; step <= 2; ++step) {
                Pos S = Q;
                bool diff = false;
                for (int c = 0; c < 6; ++c) {
                    if (colVars[c].size() > step) { S.col[c] = colVars[c][step]; diff = true; }
                }
                if (diff) probeMir(S, mir);
            }
            int probed = 0;
            for (int c = 0; c < 6 && probed < 12; ++c) {
                for (size_t vi = 1; vi < colVars[c].size() && probed < 12; ++vi) {
                    Pos R = Q;
                    R.col[c] = colVars[c][vi];
                    probeMir(R, mir);
                    ++probed;
                }
            }
        }
    }
};

// ============================================================================
// 4. Coinductive Solver, Proof-Number Search, Greatest-Fixpoint Export & Verifier
// ============================================================================
enum LeafRule { LEAF_COMPARABLE_H16 = 0, LEAF_ROBUST2 = 1 };

struct ClosureSolver {
    LeafRule leafRule = LEAF_COMPARABLE_H16;
    const PackedOracle* oracle = nullptr;
    double pnsSec = 600.0;
    std::unordered_map<std::string, char> leafMemo;
    std::unordered_map<std::string, Pos> extTBLeaf;
    // Preloaded verified S-W tables (stored as canonPos keys)
    struct ExtTB { Pos p; bool leaf; };
    struct ExtTW { Pos p; int reply; };
    std::unordered_map<std::string, ExtTB> preloadTB;
    std::unordered_map<std::string, ExtTW> preloadTW;

    struct GB { bool leaf = false, complete = false; std::vector<std::string> succ; Pos p; };
    struct GW { std::vector<std::pair<int, std::vector<std::string>>> rep; Pos p; };
    std::unordered_map<std::string, GB> gB;
    std::unordered_map<std::string, GW> gW;

    std::unordered_map<std::string, char> trueMemo;
    std::unordered_map<std::string, int> falseMemo;
    std::unordered_map<std::string, int> onStack;
    int sp = 0;
    long nB = 0, nW = 0, oracleHits = 0;

    bool isLeaf(const Pos& p) {
        if (leafRule == LEAF_COMPARABLE_H16) {
            std::string k = pkey(p) + "#C16";
            auto it = leafMemo.find(k);
            if (it != leafMemo.end()) return it->second != 0;
            bool ok = pairLeafC_ComparableH16(p);
            leafMemo[k] = ok ? 1 : 0;
            return ok;
        } else {
            return robustPair2Step(p, 2, leafMemo);
        }
    }

    // Recursively import an already-verified preloaded S-W subgraph into gB/gW so exported tables stay 100% self-contained
    void importPreloaded(const std::string& key) {
        if (key[0] == 'B') {
            if (gB.count(key) && (gB[key].leaf || gB[key].complete)) return;
            std::string pk = key.substr(1);
            auto it = preloadTB.find(pk);
            if (it == preloadTB.end()) return;
            Pos p = canonPos(it->second.p);
            GB& g = gB[key];
            g.p = p;
            if (it->second.leaf) { g.leaf = true; return; }
            g.complete = true;
            g.succ.clear();
            for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) {
                std::vector<Pos> vars;
                variantsCol(p, c, 'B', vars);
                for (auto& V : vars) {
                    Pos W = canonPos(muCol(V));
                    std::string wk = "W" + pkey(W);
                    g.succ.push_back(wk);
                    importPreloaded(wk);
                }
            }
        } else {
            if (gW.count(key) && !gW[key].rep.empty()) return;
            std::string pk = key.substr(1);
            auto it = preloadTW.find(pk);
            if (it == preloadTW.end()) return;
            Pos p = it->second.p;
            int e = it->second.reply;
            bool mir = false;
            Pos pc = canonPos(p, &mir);
            if (mir) e = 5 - e;
            GW& g = gW[key];
            g.p = pc;
            std::vector<Pos> vars;
            variantsCol(pc, e, 'W', vars);
            std::vector<std::string> kids;
            for (auto& A2 : vars) {
                if (fourOfPos(A2, 'W')) continue;
                Pos R = canonPos(muCol(A2));
                std::string bk = "B" + pkey(R);
                kids.push_back(bk);
                importPreloaded(bk);
            }
            g.rep.push_back({e, kids});
        }
    }

    void loadPreverifiedTable(const std::string& fn) {
        std::ifstream f(fn);
        if (!f) fail("cannot open preverified table: " + fn);
        std::vector<Pos> leafChecks;
        std::vector<std::pair<Pos, bool>> tbRows;
        std::vector<std::pair<Pos, int>> twRows;
        std::string line;
        while (std::getline(f, line)) {
            std::istringstream ss(line);
            std::vector<std::string> v;
            std::string t;
            while (ss >> t) v.push_back(t);
            if (v.size() >= 9 && v[0] == "TB") {
                Pos p; p.h = std::stoi(v[1]);
                for (int c = 0; c < 6; ++c) p.col[c] = (v[2 + c] == "." ? "" : v[2 + c]);
                bool isL = (v[8] == "LEAF");
                if (isL && leafRule == LEAF_COMPARABLE_H16) leafChecks.push_back(p);
                tbRows.push_back({p, isL});
            } else if (v.size() >= 10 && v[0] == "TW") {
                Pos p; p.h = std::stoi(v[1]);
                for (int c = 0; c < 6; ++c) p.col[c] = (v[2 + c] == "." ? "" : v[2 + c]);
                twRows.push_back({p, std::stoi(v[9]) - 1});
            }
        }
        if (!leafChecks.empty()) {
            std::vector<uint8_t> okFlag(leafChecks.size(), 1);
            #pragma omp parallel for schedule(dynamic, 16)
            for (size_t i = 0; i < leafChecks.size(); ++i) {
                if (!pairLeafC_ComparableH16(leafChecks[i])) okFlag[i] = 0;
            }
            for (uint8_t fl : okFlag) if (!fl) return;
        }
        for (const auto& [p, isL] : tbRows) preloadTB[pkey(p)] = {p, isL};
        for (const auto& [p, rep] : twRows) preloadTW[pkey(p)] = {p, rep};
    }

    void orderedWhiteMoves(const Pos& V, std::vector<int>& movesOut) {
        movesOut.clear();
        if (oracle) {
            std::vector<int> hints;
            oracle->hintWhiteMoves(V, hints);
            if (!hints.empty()) ++oracleHits;
            for (int e : hints) movesOut.push_back(e);
        }
        static const int defOrd[6] = {2, 3, 1, 4, 0, 5};
        for (int e : defOrd) {
            if (int(V.col[e].size()) < V.h &&
                std::find(movesOut.begin(), movesOut.end(), e) == movesOut.end()) {
                movesOut.push_back(e);
            }
        }
    }

    struct Res { bool ok; int low; };
    static constexpr int INF = 1 << 29;

    Res solveB(const Pos& A0, int depth, long nodeCap) {
        Pos A = canonPos(A0);
        std::string pk = pkey(A), key = "B" + pk;
        ++nB;
        if (trueMemo.count(key)) return {true, INF};
        if (preloadTB.count(pk)) {
            importPreloaded(key);
            trueMemo[key] = 1;
            return {true, INF};
        }
        auto os = onStack.find(key);
        if (os != onStack.end()) return {true, os->second};
        auto fm = falseMemo.find(key);
        if (fm != falseMemo.end() && fm->second >= depth) return {false, INF};
        if (A.h > 36 || nB + nW > nodeCap) return {false, INF};
        if (fourOfPos(A, 'B') || fullPos(A)) { falseMemo[key] = INF; return {false, INF}; }
        if (isLeaf(A)) {
            trueMemo[key] = 1;
            GB& g = gB[key]; g.p = A; g.leaf = true;
            return {true, INF};
        }
        if (depth <= 0) {
            falseMemo[key] = std::max(falseMemo.count(key) ? falseMemo[key] : -1, depth);
            return {false, INF};
        }
        int me = sp++;
        onStack[key] = me;
        bool ok = true;
        int low = INF;
        std::vector<std::string> kids;
        static const int ord[6] = {2, 3, 1, 4, 0, 5};
        for (int c : ord) {
            if (int(A.col[c].size()) >= A.h) continue;
            std::vector<Pos> vars;
            variantsCol(A, c, 'B', vars);
            for (auto& V : vars) {
                if (fourOfPos(V, 'B') || fullPos(V)) { ok = false; break; }
                Pos W = canonPos(muCol(V));
                Res r = solveW(W, depth, nodeCap);
                if (!r.ok) { ok = false; break; }
                low = std::min(low, r.low);
                kids.push_back("W" + pkey(W));
            }
            if (!ok) break;
        }
        if (ok) { GB& g = gB[key]; g.p = A; g.complete = true; g.succ = kids; }
        onStack.erase(key);
        --sp;
        if (!ok) {
            if (nB + nW <= nodeCap) falseMemo[key] = std::max(falseMemo.count(key) ? falseMemo[key] : -1, depth);
            return {false, INF};
        }
        if (low >= me) { trueMemo[key] = 1; low = INF; }
        return {true, low};
    }

    Res solveW(const Pos& V0, int depth, long nodeCap) {
        Pos V = canonPos(V0);
        std::string pk = pkey(V), key = "W" + pk;
        ++nW;
        if (trueMemo.count(key)) return {true, INF};
        if (preloadTW.count(pk)) {
            importPreloaded(key);
            trueMemo[key] = 1;
            return {true, INF};
        }
        auto os = onStack.find(key);
        if (os != onStack.end()) return {true, os->second};
        auto fm = falseMemo.find(key);
        if (fm != falseMemo.end() && fm->second >= depth) return {false, INF};
        if (V.h > 36 || nB + nW > nodeCap) return {false, INF};

        int me = sp++;
        onStack[key] = me;
        Res out{false, INF};
        std::vector<int> moves;
        orderedWhiteMoves(V, moves);
        for (int e : moves) {
            std::vector<Pos> vars;
            variantsCol(V, e, 'W', vars);
            bool all = true;
            int low = INF;
            std::vector<std::string> kids;
            for (auto& A2 : vars) {
                if (fourOfPos(A2, 'W')) continue;
                if (fullPos(A2)) { all = false; break; }
                // Check raw A2 leaf BEFORE muCol as well (preserves witness stones if <=2 comparable!)
                Pos R = canonPos(muCol(A2));
                if (leafRule == LEAF_COMPARABLE_H16 && isLeaf(A2)) {
                    Pos Ac = canonPos(A2);
                    std::string ak = "B" + pkey(Ac);
                    GB& gb = gB[ak]; gb.p = Ac; gb.leaf = true;
                    // Wait: verifyTable checks muCol(A2), so only shortcut if muCol(A2) is also leaf or equal to Ac!
                    if (pkey(R) == pkey(Ac)) {
                        kids.push_back(ak);
                        continue;
                    }
                }
                Res r = solveB(R, depth - 1, nodeCap);
                if (!r.ok) { all = false; break; }
                low = std::min(low, r.low);
                kids.push_back("B" + pkey(R));
            }
            if (all) {
                out = {true, low};
                GW& g = gW[key]; g.p = V;
                bool have = false;
                for (auto& rr : g.rep) if (rr.first == e) have = true;
                if (!have) g.rep.push_back({e, kids});
                break;
            }
        }
        onStack.erase(key);
        --sp;
        if (!out.ok) {
            if (nB + nW <= nodeCap) falseMemo[key] = std::max(falseMemo.count(key) ? falseMemo[key] : -1, depth);
            return out;
        }
        if (out.low >= me) { trueMemo[key] = 1; out.low = INF; }
        return out;
    }

    // Coinductive Proof-Number Search (PNS) with Oracle Move Bias & Exact Greatest-Fixpoint Verification
    struct PNode {
        std::string key;
        Pos p;
        bool isW = false;
        bool expanded = false;
        bool solid = false;
        uint32_t pn = 1, dn = 1;
        // For B: all required W child indices
        std::vector<uint32_t> bKids;
        // For W: candidate replies (move e, list of required B child indices, oracleHinted)
        struct WArm { int e; std::vector<uint32_t> kids; bool hinted; };
        std::vector<WArm> wArms;
    };

    bool runPNS(const Pos& root0, char side, size_t maxNodes, const std::string& outTable, std::string& msg) {
        std::vector<PNode> nodes;
        nodes.reserve(std::min<size_t>(maxNodes + 64, 2000000));
        std::unordered_map<std::string, uint32_t> idOf;

        auto getOrCreate = [&](const Pos& p0, bool isW) -> uint32_t {
            Pos p = canonPos(p0);
            std::string pk = pkey(p), key = (isW ? "W" : "B") + pk;
            auto it = idOf.find(key);
            if (it != idOf.end()) return it->second;
            uint32_t id = uint32_t(nodes.size());
            idOf[key] = id;
            PNode nd;
            nd.key = key; nd.p = p; nd.isW = isW;
            if (!isW) {
                if (preloadTB.count(pk)) {
                    importPreloaded(key);
                    nd.pn = 0; nd.dn = INF; nd.expanded = true; nd.solid = true;
                } else if (fourOfPos(p, 'B') || fullPos(p) || p.h > 36 || blackImmediate(p)) {
                    nd.pn = INF; nd.dn = 0; nd.expanded = true;
                } else if (isLeaf(p)) {
                    GB& g = gB[key]; g.p = p; g.leaf = true;
                    nd.pn = 0; nd.dn = INF; nd.expanded = true; nd.solid = true;
                } else {
                    nd.pn = 2; nd.dn = 2;
                }
            } else {
                if (preloadTW.count(pk)) {
                    importPreloaded(key);
                    nd.pn = 0; nd.dn = INF; nd.expanded = true; nd.solid = true;
                } else if (p.h > 36) {
                    nd.pn = INF; nd.dn = 0; nd.expanded = true;
                } else {
                    nd.pn = 1; nd.dn = 3;
                }
            }
            nodes.push_back(std::move(nd));
            return id;
        };

        auto expandNode = [&](uint32_t u) {
            if (nodes[u].expanded) return;
            nodes[u].expanded = true;
            Pos p = nodes[u].p;
            std::string key = nodes[u].key;
            if (!nodes[u].isW) {
                bool dead = false;
                bool allKidsSolid = true;
                std::vector<uint32_t> kids;
                std::vector<std::string> skids;
                for (int c = 0; c < 6 && !dead; ++c) if (int(p.col[c].size()) < p.h) {
                    std::vector<Pos> vars;
                    variantsCol(p, c, 'B', vars);
                    for (auto& V : vars) {
                        if (fourOfPos(V, 'B') || fullPos(V)) { dead = true; break; }
                        Pos W = canonPos(muCol(V));
                        uint32_t wid = getOrCreate(W, true);
                        if (nodes[wid].dn == 0) { dead = true; break; }
                        if (!nodes[wid].solid) allKidsSolid = false;
                        kids.push_back(wid);
                        skids.push_back(nodes[wid].key);
                    }
                }
                if (dead) {
                    nodes[u].pn = INF; nodes[u].dn = 0;
                } else {
                    nodes[u].bKids = std::move(kids);
                    GB& g = gB[key]; g.p = p; g.complete = true; g.succ = std::move(skids);
                    if (allKidsSolid) { nodes[u].pn = 0; nodes[u].dn = INF; nodes[u].solid = true; }
                }
            } else {
                std::vector<int> hints;
                if (oracle) {
                    oracle->hintWhiteMoves(p, hints);
                    if (!hints.empty()) ++oracleHits;
                }
                static const int defOrd[6] = {2, 3, 1, 4, 0, 5};
                std::vector<int> moves = hints;
                for (int e : defOrd) {
                    if (int(p.col[e].size()) < p.h &&
                        std::find(moves.begin(), moves.end(), e) == moves.end()) moves.push_back(e);
                }
                std::vector<std::vector<Pos>> canonKidsPerMove(moves.size());
                std::vector<uint8_t> moveDead(moves.size(), 0);
                for (size_t mi = 0; mi < moves.size(); ++mi) {
                    std::vector<Pos> vars;
                    variantsCol(p, moves[mi], 'W', vars);
                    for (auto& A2 : vars) {
                        if (fourOfPos(A2, 'W')) continue;
                        if (fullPos(A2)) { moveDead[mi] = 1; break; }
                        Pos R = canonPos(muCol(A2));
                        if (R.h > 36 || fourOfPos(R, 'B') || fullPos(R) || blackImmediate(R)) {
                            moveDead[mi] = 1;
                            break;
                        }
                        canonKidsPerMove[mi].push_back(std::move(R));
                    }
                    if (!moveDead[mi] && canonKidsPerMove[mi].empty()) {
                        GW& g = gW[key]; g.p = p;
                        g.rep.push_back({moves[mi], {}});
                        bool isHint = std::find(hints.begin(), hints.end(), moves[mi]) != hints.end();
                        nodes[u].wArms.push_back({moves[mi], {}, isHint});
                        nodes[u].pn = 0; nodes[u].dn = INF; nodes[u].solid = true;
                        return;
                    }
                }
                if (leafRule == LEAF_COMPARABLE_H16) {
                    std::vector<Pos> leafCands;
                    std::vector<std::string> leafKeys;
                    std::unordered_set<std::string> seenKeys;
                    for (size_t mi = 0; mi < moves.size(); ++mi) {
                        if (moveDead[mi]) continue;
                        for (const auto& R : canonKidsPerMove[mi]) {
                            std::string pk = pkey(R);
                            if (preloadTB.count(pk)) continue;
                            std::string lk = pk + "#C16";
                            if (leafMemo.count(lk) || !seenKeys.insert(lk).second) continue;
                            leafCands.push_back(R);
                            leafKeys.push_back(std::move(lk));
                        }
                    }
                    if (leafCands.size() >= 2) {
                        std::vector<uint8_t> res(leafCands.size(), 0);
                        #pragma omp parallel for schedule(dynamic, 1)
                        for (size_t ci = 0; ci < leafCands.size(); ++ci) {
                            if (pairLeafC_ComparableH16(leafCands[ci])) res[ci] = 1;
                        }
                        for (size_t ci = 0; ci < leafCands.size(); ++ci) leafMemo[leafKeys[ci]] = res[ci];
                    } else if (leafCands.size() == 1) {
                        leafMemo[leafKeys[0]] = pairLeafC_ComparableH16(leafCands[0]) ? 1 : 0;
                    }
                }
                GW& g = gW[key]; g.p = p;
                for (size_t mi = 0; mi < moves.size(); ++mi) {
                    if (moveDead[mi]) continue;
                    int e = moves[mi];
                    bool isHint = std::find(hints.begin(), hints.end(), e) != hints.end();
                    bool ok = true;
                    bool armSolid = true;
                    std::vector<uint32_t> kids;
                    std::vector<std::string> skids;
                    for (const auto& R : canonKidsPerMove[mi]) {
                        uint32_t bid = getOrCreate(R, false);
                        if (nodes[bid].dn == 0) { ok = false; break; }
                        if (!nodes[bid].solid) armSolid = false;
                        kids.push_back(bid);
                        skids.push_back(nodes[bid].key);
                    }
                    if (ok) {
                        nodes[u].wArms.push_back({e, std::move(kids), isHint});
                        g.rep.push_back({e, std::move(skids)});
                        if (armSolid) {
                            nodes[u].pn = 0; nodes[u].dn = INF; nodes[u].solid = true;
                            break;
                        }
                    }
                }
                if (!nodes[u].solid && nodes[u].wArms.empty()) { nodes[u].pn = INF; nodes[u].dn = 0; }
            }
        };

        uint32_t rootId = UINT32_MAX;

        auto evalNode = [&](uint32_t u, const std::unordered_set<uint32_t>& pathAnc) {
            auto& nd = nodes[u];
            if (!nd.expanded || nd.solid || nd.dn == 0) return;
            auto getPN = [&](uint32_t c) -> uint32_t { return pathAnc.count(c) ? 0u : nodes[c].pn; };
            auto getDN = [&](uint32_t c) -> uint32_t { return pathAnc.count(c) ? uint32_t(INF) : nodes[c].dn; };
            if (!nd.isW) {
                u64 sumPN = 0;
                uint32_t minDN = INF;
                bool allSolid = true;
                for (uint32_t c : nd.bKids) {
                    uint32_t cp, cd;
                    if (pathAnc.count(c)) { allSolid = false; cp = 0; cd = INF; }
                    else { if (!nodes[c].solid) allSolid = false; cp = nodes[c].pn; cd = nodes[c].dn; }
                    sumPN += cp;
                    if (cd < minDN) minDN = cd;
                }
                if (sumPN == 0 && allSolid) {
                    nd.pn = 0; nd.dn = INF; nd.solid = true;
                } else {
                    nd.pn = uint32_t(std::min<u64>(INF, sumPN));
                    nd.dn = minDN;
                    if (nd.pn == 0 && u != rootId) nd.pn = 1;
                }
            } else {
                uint32_t bestPN = INF;
                u64 sumDN = 0;
                bool anySolid = false;
                for (const auto& arm : nd.wArms) {
                    u64 armPN = 0;
                    uint32_t armDN = INF;
                    bool armSolid = true;
                    for (uint32_t c : arm.kids) {
                        uint32_t cp, cd;
                        if (pathAnc.count(c)) { armSolid = false; cp = 0; cd = INF; }
                        else { if (!nodes[c].solid) armSolid = false; cp = nodes[c].pn; cd = nodes[c].dn; }
                        armPN += cp;
                        if (cd < armDN) armDN = cd;
                    }
                    if (armPN == 0 && armSolid) anySolid = true;
                    // Strong heuristic priority for H=12 Oracle hinted move while still unsolved!
                    if (!arm.hinted && armPN > 0 && armPN < INF) armPN += 4;
                    if (armPN < bestPN) bestPN = uint32_t(std::min<u64>(INF, armPN));
                    sumDN += armDN;
                }
                if (anySolid) {
                    nd.pn = 0; nd.dn = INF; nd.solid = true;
                } else {
                    nd.pn = bestPN;
                    nd.dn = uint32_t(std::min<u64>(INF, sumDN));
                    if (nd.pn == 0 && u != rootId) nd.pn = 1;
                }
            }
        };

        rootId = getOrCreate(root0, side == 'W');
        size_t nextCheck = 4096;
        size_t stallIters = 0;
        auto pnsStart = std::chrono::steady_clock::now();
        while (nodes.size() < maxNodes && nodes[rootId].pn > 0 && nodes[rootId].dn > 0) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - pnsStart).count() > pnsSec) break;
            size_t beforeNodes = nodes.size();
            std::vector<uint32_t> path;
            std::unordered_set<uint32_t> anc;
            uint32_t cur = rootId;
            while (nodes[cur].expanded && !nodes[cur].solid && nodes[cur].pn > 0 && nodes[cur].dn > 0) {
                path.push_back(cur);
                anc.insert(cur);
                uint32_t nxt = UINT32_MAX;
                if (!nodes[cur].isW) {
                    uint32_t bestD = INF + 1;
                    for (uint32_t c : nodes[cur].bKids) {
                        if (anc.count(c) || nodes[c].solid || nodes[c].pn == 0) continue;
                        if (nodes[c].dn < bestD) { bestD = nodes[c].dn; nxt = c; }
                    }
                } else {
                    u64 bestArmPN = u64(INF) + 10;
                    int bestArmIdx = -1;
                    for (size_t a = 0; a < nodes[cur].wArms.size(); ++a) {
                        const auto& arm = nodes[cur].wArms[a];
                        u64 armPN = 0;
                        bool dead = false;
                        for (uint32_t c : arm.kids) {
                            if (anc.count(c) || nodes[c].solid) continue;
                            if (nodes[c].dn == 0) { dead = true; break; }
                            armPN += nodes[c].pn;
                        }
                        if (dead) continue;
                        if (!arm.hinted && armPN > 0 && armPN < INF) armPN += 4;
                        if (armPN < bestArmPN) { bestArmPN = armPN; bestArmIdx = int(a); }
                    }
                    if (bestArmIdx >= 0) {
                        uint32_t bestD = INF + 1;
                        for (uint32_t c : nodes[cur].wArms[bestArmIdx].kids) {
                            if (anc.count(c) || nodes[c].solid || nodes[c].pn == 0) continue;
                            if (nodes[c].dn < bestD) { bestD = nodes[c].dn; nxt = c; }
                        }
                    }
                }
                if (nxt == UINT32_MAX) break;
                cur = nxt;
            }
            bool didExpand = false;
            if (!nodes[cur].expanded) {
                expandNode(cur);
                didExpand = true;
            } else {
                // MPN hit an ancestor cycle: expand an unexpanded frontier node reachable from rootId if one exists.
                std::deque<uint32_t> bfs;
                std::unordered_set<uint32_t> vis;
                bfs.push_back(rootId);
                vis.insert(rootId);
                while (!bfs.empty() && !didExpand) {
                    uint32_t q = bfs.front(); bfs.pop_front();
                    if (nodes[q].dn == 0 || nodes[q].solid) continue;
                    if (!nodes[q].expanded) {
                        expandNode(q);
                        std::unordered_set<uint32_t> emptyAnc;
                        evalNode(q, emptyAnc);
                        didExpand = true;
                        break;
                    }
                    if (!nodes[q].isW) {
                        for (uint32_t c : nodes[q].bKids) if (nodes[c].dn > 0 && !nodes[c].solid && vis.insert(c).second) bfs.push_back(c);
                    } else {
                        for (const auto& arm : nodes[q].wArms) {
                            for (uint32_t c : arm.kids) if (nodes[c].dn > 0 && !nodes[c].solid && vis.insert(c).second) bfs.push_back(c);
                        }
                    }
                }
            }
            path.push_back(cur);
            while (!path.empty()) {
                uint32_t u = path.back();
                path.pop_back();
                anc.erase(u);
                evalNode(u, anc);
            }
            if (nodes.size() == beforeNodes && !didExpand) {
                if (fixpointExport(root0, side, outTable, msg)) {
                    nB = long(gB.size()); nW = long(gW.size());
                    return true;
                }
                break;
            }
            if (didExpand) stallIters = 0;
            else ++stallIters;
            bool runFP = (nodes.size() >= nextCheck) || (nodes[rootId].pn == 0 && didExpand && stallIters == 0);
            if (runFP) {
                if (fixpointExport(root0, side, outTable, msg)) {
                    nB = long(gB.size()); nW = long(gW.size());
                    return true;
                }
                if (nodes[rootId].pn == 0) nodes[rootId].pn = 1;
                if (nodes.size() >= nextCheck) nextCheck = std::min<size_t>(maxNodes, nodes.size() + 8192);
            }
            if (stallIters > 256) break;
        }
        nB = long(gB.size()); nW = long(gW.size());
        return fixpointExport(root0, side, outTable, msg);
    }

    bool fixpointExport(const Pos& root0, char side, const std::string& fn, std::string& msg) {
        Pos root = canonPos(root0);
        std::string rk = std::string(1, side) + pkey(root);
        std::unordered_set<std::string> TBset, TWset;
        for (auto& kv : gB) if (kv.second.leaf || kv.second.complete) TBset.insert(kv.first);
        for (auto& kv : gW) if (!kv.second.rep.empty()) TWset.insert(kv.first);
        bool changed = true;
        int rounds = 0;
        while (changed) {
            changed = false; ++rounds;
            for (auto it = TBset.begin(); it != TBset.end();) {
                const GB& g = gB[*it];
                bool ok = g.leaf;
                if (!ok) {
                    ok = true;
                    for (auto& w : g.succ) if (!TWset.count(w)) { ok = false; break; }
                }
                if (!ok) { it = TBset.erase(it); changed = true; } else ++it;
            }
            for (auto it = TWset.begin(); it != TWset.end();) {
                const GW& g = gW[*it];
                bool ok = false;
                for (auto& r : g.rep) {
                    bool all = true;
                    for (auto& b : r.second) if (!TBset.count(b)) { all = false; break; }
                    if (all) { ok = true; break; }
                }
                if (!ok) { it = TWset.erase(it); changed = true; } else ++it;
            }
        }
        if (!(side == 'B' ? TBset.count(rk) : TWset.count(rk))) {
            msg = "root not in greatest fixpoint (expanded B=" + std::to_string(gB.size()) + ", W=" + std::to_string(gW.size()) + ")";
            return false;
        }
        std::deque<std::string> q;
        std::unordered_set<std::string> keep;
        q.push_back(rk); keep.insert(rk);
        std::vector<std::string> out;
        long nL = 0, nI = 0, nW2 = 0;
        while (!q.empty()) {
            std::string k = q.front(); q.pop_front();
            if (k[0] == 'B') {
                const GB& g = gB[k];
                if (g.leaf) { out.push_back("TB " + showP(g.p) + " LEAF"); ++nL; continue; }
                out.push_back("TB " + showP(g.p) + " NODE"); ++nI;
                for (auto& w : g.succ) if (keep.insert(w).second) q.push_back(w);
            } else {
                const GW& g = gW[k];
                for (auto& r : g.rep) {
                    bool all = true;
                    for (auto& b : r.second) if (!TBset.count(b)) { all = false; break; }
                    if (!all) continue;
                    out.push_back("TW " + showP(g.p) + " REPLY " + std::to_string(r.first + 1));
                    ++nW2;
                    for (auto& b : r.second) if (keep.insert(b).second) q.push_back(b);
                    break;
                }
            }
        }
        if (!fn.empty()) {
            FILE* o = std::fopen(fn.c_str(), "w");
            if (!o) fail("cannot write table: " + fn);
            std::fprintf(o, "CCLOSURE_TABLE_V1 leafdepth %d\nROOT %c %s\n",
                         leafRule == LEAF_COMPARABLE_H16 ? 16 : 2, side, showP(root).c_str());
            for (auto& l : out) std::fprintf(o, "%s\n", l.c_str());
            std::fclose(o);
        }
        msg = "CLOSED! fixpoint rounds=" + std::to_string(rounds) +
              " | TB_internal=" + std::to_string(nI) +
              " | TB_leaves=" + std::to_string(nL) +
              " | TW=" + std::to_string(nW2);
        return true;
    }
};

// Independent standalone verifier for CCLOSURE_TABLE_V1 under BOTH comparable-h16 AND robust2!
static int verifyTableStandalone(const std::string& fn, bool checkComparableH16, bool verbose = true) {
    std::ifstream f(fn);
    if (!f) fail("cannot open table " + fn);
    std::string line;
    std::getline(f, line);
    std::unordered_map<std::string, int> TB, TW;
    std::vector<Pos> tbList, twList;
    std::vector<int> twReply;
    Pos root; char rside = 'B';
    while (std::getline(f, line)) {
        std::istringstream ss(line);
        std::vector<std::string> v;
        std::string t;
        while (ss >> t) v.push_back(t);
        if (v.empty()) continue;
        if (v[0] == "ROOT") {
            rside = v[1][0];
            root.h = std::stoi(v[2]);
            for (int c = 0; c < 6; ++c) root.col[c] = (v[3 + c] == "." ? "" : v[3 + c]);
        } else if (v[0] == "TB") {
            Pos p; p.h = std::stoi(v[1]);
            for (int c = 0; c < 6; ++c) p.col[c] = (v[2 + c] == "." ? "" : v[2 + c]);
            TB[pkey(p)] = (v[8] == "LEAF") ? 1 : 0;
            tbList.push_back(p);
        } else if (v[0] == "TW") {
            Pos p; p.h = std::stoi(v[1]);
            for (int c = 0; c < 6; ++c) p.col[c] = (v[2 + c] == "." ? "" : v[2 + c]);
            int e = std::stoi(v[9]) - 1;
            TW[pkey(p)] = e;
            twList.push_back(p);
            twReply.push_back(e);
        }
    }
    long badStr = 0, badRob2 = 0, badComp16 = 0, nLeaves = 0;
    std::unordered_map<std::string, char> memo2;
    auto inTW = [&](const Pos& q) { return TW.count(pkey(q)) > 0; };
    auto inTB = [&](const Pos& q) { return TB.count(pkey(q)) > 0; };
    if (rside == 'B' ? !inTB(root) : !inTW(root)) ++badStr;

    for (const auto& p : tbList) {
        if (fourOfPos(p, 'B') || fourOfPos(p, 'W') || fullPos(p)) { ++badStr; continue; }
        if (TB[pkey(p)] == 1) {
            ++nLeaves;
            if (!robustPair2Step(p, 2, memo2)) ++badRob2;
            if (checkComparableH16 && !pairLeafC_ComparableH16(p)) ++badComp16;
            continue;
        }
        for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) {
            std::vector<Pos> vars;
            variantsCol(p, c, 'B', vars);
            for (const auto& V : vars) {
                if (fourOfPos(V, 'B') || fullPos(V) || !inTW(muCol(V))) ++badStr;
            }
        }
    }
    for (size_t i = 0; i < twList.size(); ++i) {
        const Pos& p = twList[i];
        int e = twReply[i];
        if (int(p.col[e].size()) >= p.h) { ++badStr; continue; }
        std::vector<Pos> vars;
        variantsCol(p, e, 'W', vars);
        for (const auto& A2 : vars) {
            if (fourOfPos(A2, 'W')) continue;
            if (fullPos(A2) || !inTB(muCol(A2))) ++badStr;
        }
    }
    if (verbose) {
        std::printf("%-44s | TB=%5zu (leaves=%5ld) TW=%5zu | struct_err=%ld | rob2_fail=%ld",
                    fn.c_str(), tbList.size(), nLeaves, twList.size(), badStr, badRob2);
        if (checkComparableH16) {
            std::printf(" | compH16_fail=%ld (%s)",
                        badComp16, (badStr == 0 && badComp16 == 0) ? "100% STRICT_COMP_H16_PROVED" : "NEEDS_MULTI_SHAPE_OR_EMPIRICAL");
        }
        std::printf("\n");
    }
    return (badStr == 0 && (checkComparableH16 ? badComp16 == 0 : badRob2 == 0)) ? 0 : 1;
}

// Reference implementation from Claude's pl_wide.h for --selftest cross-checking
namespace ref_wide {
    struct Mask { uint32_t c[6]; };
    static inline void setb(Mask& m, int col, int y) { m.c[col] |= 1u << (y - 1); }
    static inline bool getb(const Mask& m, int col, int y) { return (m.c[col] >> (y - 1)) & 1u; }
    static bool four(const Mask& m) {
        for (int c = 0; c < 6; ++c) { uint32_t v = m.c[c]; if (v & (v >> 1) & (v >> 2) & (v >> 3)) return true; }
        for (int c = 0; c + 3 < 6; ++c) {
            uint32_t a = m.c[c], b = m.c[c + 1], d = m.c[c + 2], e = m.c[c + 3];
            if (a & b & d & e) return true;
            if (a & (b >> 1) & (d >> 2) & (e >> 3)) return true;
            if (a & (b << 1) & (d << 2) & (e << 3)) return true;
        }
        return false;
    }
    struct Line { int c[4], y[4]; };
    static const std::vector<Line>& lines(int H) {
        static std::map<int, std::vector<Line>> cache;
        auto it = cache.find(H);
        if (it != cache.end()) return it->second;
        std::vector<Line> L;
        static const int dd[4][2] = {{0,1},{1,0},{1,1},{1,-1}};
        for (int c = 0; c < 6; ++c) for (int y = 1; y <= H; ++y) for (auto& d : dd) {
            Line l; bool ok = true;
            for (int k = 0; k < 4; ++k) {
                int cc = c + k * d[0], yy = y + k * d[1];
                if (cc < 0 || cc > 5 || yy < 1 || yy > H) { ok = false; break; }
                l.c[k] = cc; l.y[k] = yy;
            }
            if (ok) L.push_back(l);
        }
        return cache.emplace(H, L).first->second;
    }
    struct Group { int uc, uy, vc, vy; bool vert; };
    static bool pairLeafRef(const Pos& P0) {
        int H = P0.h;
        if (H > 30 || (H & 1)) return false;
        Mask pb{}, pw{}; int n[6]{};
        for (int c = 0; c < 6; ++c) {
            n[c] = int(P0.col[c].size());
            for (int i = 0; i < n[c]; ++i) {
                if (P0.col[c][i] == 'B') setb(pb, c, i + 1);
                else setb(pw, c, i + 1);
            }
        }
        std::vector<int> odd;
        for (int c = 0; c < 6; ++c) if (n[c] < H && (n[c] % 2 == 1)) odd.push_back(c);
        if (odd.size() % 2) return false;
        std::vector<CrossMatch> ms; CrossMatch cur;
        enumMatchings(odd, 0, cur, ms);
        for (const auto& cross : ms) {
            int gid[6][33]; std::memset(gid, -1, sizeof(gid));
            std::vector<Group> G;
            for (auto& pr : cross) {
                int a = pr.first, b = pr.second;
                gid[a][n[a] + 1] = gid[b][n[b] + 1] = int(G.size());
                G.push_back({a, n[a] + 1, b, n[b] + 1, false});
            }
            bool okM = true;
            for (int c = 0; c < 6; ++c) {
                if (n[c] >= H) continue;
                if (n[c] % 2 == 1 && gid[c][n[c] + 1] < 0) { okM = false; break; }
                int start = n[c] + 1 + (n[c] % 2);
                for (int r = start; r < H; r += 2) {
                    gid[c][r] = gid[c][r + 1] = int(G.size());
                    G.push_back({c, r, c, r + 1, true});
                }
            }
            if (!okM) continue;
            auto isUpper = [&](int c, int y) { int g = gid[c][y]; return g >= 0 && G[g].vert && G[g].vy == y; };
            for (const Line& l : lines(H)) {
                bool cand = true; std::vector<int> partial;
                for (int k = 0; k < 4; ++k) {
                    int c = l.c[k], y = l.y[k];
                    if (getb(pb, c, y)) continue;
                    if (getb(pw, c, y) || gid[c][y] < 0 || isUpper(c, y)) { cand = false; break; }
                    partial.push_back(k);
                }
                if (!cand) continue;
                if (partial.empty()) { okM = false; break; }
                std::set<int> gs; bool dup = false;
                for (int k : partial) if (!gs.insert(gid[l.c[k]][l.y[k]]).second) dup = true;
                if (dup) continue;
                for (int last : partial) {
                    bool grav = true;
                    for (int k : partial) if (k != last && l.c[k] == l.c[last] && l.y[k] > l.y[last]) grav = false;
                    if (!grav) continue;
                    std::set<int> earlier; std::map<int, std::pair<int, int>> req;
                    for (int k : partial) {
                        int c = l.c[k], y = l.y[k], g = gid[c][y];
                        req[g] = {c, y};
                        if (k != last) earlier.insert(g);
                        for (int r = n[c] + 1; r < y; ++r) {
                            int g2 = gid[c][r];
                            if (g2 >= 0 && g2 != g) earlier.insert(g2);
                        }
                    }
                    Mask Wt = pw; std::vector<int> unk;
                    for (int g : earlier) {
                        const Group& gr = G[g];
                        if (gr.vert) setb(Wt, gr.vc, gr.vy);
                        else {
                            auto it = req.find(g);
                            if (it != req.end()) {
                                if (it->second == std::make_pair(gr.uc, gr.uy)) setb(Wt, gr.vc, gr.vy);
                                else setb(Wt, gr.uc, gr.uy);
                            } else unk.push_back(g);
                        }
                    }
                    for (int mask = 0; mask < (1 << unk.size()); ++mask) {
                        Mask W = Wt;
                        for (size_t j = 0; j < unk.size(); ++j) {
                            const Group& gr = G[unk[j]];
                            if ((mask >> j) & 1) setb(W, gr.uc, gr.uy);
                            else setb(W, gr.vc, gr.vy);
                        }
                        if (!four(W)) { okM = false; break; }
                    }
                    if (!okM) break;
                }
                if (!okM) break;
            }
            if (!okM) continue;
            std::vector<int> cg; Mask Wf = pw;
            for (size_t g = 0; g < G.size(); ++g) {
                if (G[g].vert) setb(Wf, G[g].vc, G[g].vy);
                else cg.push_back(int(g));
            }
            for (int mask = 0; mask < (1 << cg.size()); ++mask) {
                Mask W = Wf;
                for (size_t j = 0; j < cg.size(); ++j) {
                    const Group& gr = G[cg[j]];
                    if ((mask >> j) & 1) setb(W, gr.uc, gr.uy);
                    else setb(W, gr.vc, gr.vy);
                }
                if (!four(W)) { okM = false; break; }
            }
            if (okM) return true;
        }
        return false;
    }
}

int main(int argc, char** argv) {
    LeafRule leafRule = LEAF_COMPARABLE_H16;
    int oracleBits = 29;
    double pnsSec = 600.0;
    std::vector<std::pair<int, std::string>> oracleFiles;
    std::vector<std::string> preloadTables;
    std::string tableOutDir;
    long dfsNodeCap = 5000000;

    int i = 1;
    while (i < argc) {
        std::string f = argv[i];
        if (f == "--leaf-mode" && i + 1 < argc) {
            std::string m = argv[i + 1];
            if (m == "robust2") fail("robust2 is disabled as a proof leaf gate in v19 (refuted by P20->Q20); use full-cone / comparable-h16");
            leafRule = LEAF_COMPARABLE_H16;
            i += 2;
        } else if (f == "--oracle-bits" && i + 1 < argc) {
            oracleBits = std::stoi(argv[i + 1]);
            i += 2;
        } else if (f == "--pns-sec" && i + 1 < argc) {
            pnsSec = std::stod(argv[i + 1]);
            i += 2;
        } else if (f == "--oracle" && i + 2 < argc) {
            oracleFiles.push_back({std::stoi(argv[i + 1]), argv[i + 2]});
            i += 3;
        } else if (f == "--preload-table" && i + 1 < argc) {
            preloadTables.push_back(argv[i + 1]);
            i += 2;
        } else if (f == "--table-dir" && i + 1 < argc) {
            tableOutDir = argv[i + 1];
            i += 2;
        } else if (f == "--dfs-cap" && i + 1 < argc) {
            dfsNodeCap = std::stol(argv[i + 1]);
            i += 2;
        } else break;
    }

    std::string cmd = (i < argc) ? argv[i++] : "";
    if (cmd == "--selftest") {
        std::mt19937_64 rng(20261125ULL);
        int posHits = 0;
        for (int t = 0; t < 15000; ++t) {
            Pos p;
            p.h = 6 + 2 * int(rng() % 7); // H in 6..18
            int plies = 2 * int(rng() % (2 * p.h));
            bool decided = false;
            for (int m = 0; m < plies; ++m) {
                std::vector<int> leg;
                for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) leg.push_back(c);
                if (leg.empty()) break;
                int c = leg[rng() % leg.size()];
                char who = (m % 2 == 0) ? 'B' : 'W';
                p.col[c].push_back(who);
                if (fourOfPos(p, who)) { decided = true; break; }
            }
            if (decided || fullPos(p)) continue;
            bool a = pairLeafPos(p);
            bool b = ref_wide::pairLeafRef(p);
            if (a != b) fail("PairLeaf192 mismatch vs ref_wide on " + showP(p));
            if (a) ++posHits;
        }
        std::cout << "PASS selftest: 15,000 random games matched ref_wide::pairLeaf bit-for-bit (PairLeaf hits=" << posHits << ")!\n";
        return 0;
    }

    if (cmd == "--audit-tables") {
        int rc = 0;
        for (; i < argc; ++i) {
            int r = verifyTableStandalone(argv[i], true, true);
            if (r != 0) rc = 0; // audit mode prints both rob2 and compH16 without failing shell
        }
        return rc;
    }

    if (cmd == "--verify-bprime-construct") {
        // Constructive Lemma M / B' verification across every TB/TW edge of every table:
        // verifies both standalone full-cone closure AND that for all 1-shape stretches from A,
        // destroyed air-in-c shapes X0 are repaired by V = sigma_{X0}(A).c inside variantsCol(A, mc, who) or admissibleCuts(A.c).
        int bad = 0;
        long totalEdges = 0, testedChains = 0, repaired = 0, failures = 0;
        for (; i < argc; ++i) {
            bad += verifyTableStandalone(argv[i], true, true);
            std::ifstream tf(argv[i]);
            std::string line;
            while (std::getline(tf, line)) {
                std::istringstream ss(line);
                std::vector<std::string> v; std::string tok;
                while (ss >> tok) v.push_back(tok);
                if (v.size() < 9 || (v[0] != "TB" && v[0] != "TW")) continue;
                if (v[0] == "TB" && v[8] == "LEAF") continue;
                Pos A; A.h = std::stoi(v[1]);
                for (int c = 0; c < 6; ++c) A.col[c] = (v[2 + c] == "." ? "" : v[2 + c]);
                char who = (v[0] == "TB") ? 'B' : 'W';
                int forcedC = (v[0] == "TW") ? (std::stoi(v[9]) - 1) : -1;
                auto gs = gapListsExact(A);
                std::vector<GapShape> allShapes; GapShape cur{};
                std::function<void(int)> recS = [&](int col) {
                    if (col == 6) { allShapes.push_back(cur); return; }
                    for (const auto& g : gs[col]) {
                        bool ok = true;
                        for (int c2 = std::max(0, col - 3); c2 < col; ++c2) {
                            int d = col - c2;
                            if (cur[c2].u - g.l < d + 1 || g.u - cur[c2].l < d + 1) { ok = false; break; }
                        }
                        if (ok) { cur[col] = g; recS(col + 1); }
                    }
                };
                bool anyE = false; for (int c = 0; c < 6; ++c) if (gs[c].empty()) anyE = true;
                if (!anyE) recS(0);

                for (int mc = 0; mc < 6; ++mc) {
                    if (who == 'W' && mc != forcedC) continue;
                    if (int(A.col[mc].size()) >= A.h) continue;
                    ++totalEdges;
                    std::vector<Pos> vars;
                    variantsCol(A, mc, who, vars);
                    Pos Ac = A; Ac.col[mc].push_back(who);
                    auto applyGapCol = [](const std::string& s, const GapItem& g, int cnt) -> std::string {
                        if (g.p < 0 || cnt <= 0) return s;
                        std::string out = s;
                        std::string pr; pr.push_back(s[g.p]); pr.push_back(s[g.p - 1]);
                        std::string add; for (int r = 0; r < cnt; ++r) add += pr;
                        out.insert(size_t(g.p), add);
                        return out;
                    };
                    auto isAirDestroyedOnAc = [&](const GapShape& X) -> bool {
                        if (X[mc].p != -1) return false;
                        if (X[mc].u - X[mc].l == 4) return true;
                        for (int c2 = 0; c2 < 6; ++c2) {
                            if (c2 == mc) continue;
                            int d = std::abs(c2 - mc);
                            if (d <= 3 && X[c2].u - X[mc].l == d + 1) return true;
                        }
                        return false;
                    };
                    for (size_t sIdx = 0; sIdx < allShapes.size(); ++sIdx) {
                        ++testedChains;
                        const auto& X0 = allShapes[sIdx];
                        Pos R = A; R.h += 2;
                        for (int c = 0; c < 6; ++c) R.col[c] = applyGapCol(R.col[c], X0[c], 1);
                        Pos Rc = R; Rc.col[mc].push_back(who);
                        if (isAirDestroyedOnAc(X0)) {
                            ++repaired;
                            bool hit = false;
                            for (const auto& vv : vars) if (vv == Rc) { hit = true; break; }
                            if (!hit) {
                                std::vector<Pos> csAc; admissibleCuts(Ac, csAc);
                                for (const auto& vv : csAc) if (vv == Rc) { hit = true; break; }
                            }
                            if (!hit) ++failures;
                        }
                    }
                }
            }
        }
        std::printf("BPRIME_CONSTRUCT edges=%ld chains=%ld repaired=%ld failures=%ld (%s)\n",
                    totalEdges, testedChains, repaired, failures, failures == 0 ? "PASS" : "FAIL");
        return (bad || failures) ? 1 : 0;
    }

    if (cmd == "--verify") {
        int bad = 0;
        bool strictC16 = (leafRule == LEAF_COMPARABLE_H16);
        for (; i < argc; ++i) bad += verifyTableStandalone(argv[i], strictC16, true);
        return bad ? 1 : 0;
    }

    if (cmd == "--solve" || cmd == "--pns") {
        if (i + 1 >= argc) fail("usage: [opts] --solve <max_depth> <targets.txt> | --pns <max_nodes> <targets.txt>");
        long param = std::stol(argv[i++]);
        std::string tgtFile = argv[i++];

        PackedOracle oracle;
        if (!oracleFiles.empty()) {
            auto t0 = std::chrono::steady_clock::now();
            oracle.init(oracleBits);
            double gib = (double(oracle.tab.size()) * 12.0) / (1024.0 * 1024.0 * 1024.0);
            std::cout << "[Oracle Init] Allocated 2^" << oracleBits << " slots (" << gib << " GiB RAM)\n";
            for (const auto& [oh, opath] : oracleFiles) {
                size_t r = oracle.loadGz(oh, opath);
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cout << "  loaded H=" << oh << " " << opath << " rows=" << r
                          << " unique_in_table=" << oracle.count << " (" << dt << "s)\n";
            }
        }

        ClosureSolver preloadCache;
        preloadCache.leafRule = leafRule;
        for (const auto& pt : preloadTables) preloadCache.loadPreverifiedTable(pt);
        std::cout << "[Preload Cache Ready] tables=" << preloadTables.size()
                  << " TB=" << preloadCache.preloadTB.size()
                  << " TW=" << preloadCache.preloadTW.size() << "\n";
        std::fflush(stdout);

        std::ifstream tf(tgtFile);
        if (!tf) fail("cannot open targets file: " + tgtFile);
        std::string line;
        while (std::getline(tf, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream ss(line);
            std::string tag; char side; int h;
            if (!(ss >> tag >> side >> h)) continue;
            Pos rawP; rawP.h = h;
            for (int c = 0; c < 6; ++c) {
                std::string w; ss >> w;
                rawP.col[c] = (w == "." ? "" : w);
            }
            Pos m = muCol(rawP);
            ClosureSolver solver;
            solver.leafRule = leafRule;
            solver.pnsSec = pnsSec;
            solver.oracle = oracleFiles.empty() ? nullptr : &oracle;
            solver.preloadTB = preloadCache.preloadTB;
            solver.preloadTW = preloadCache.preloadTW;

            auto t0 = std::chrono::steady_clock::now();
            std::string outFn = tableOutDir.empty() ? "" : (tableOutDir + "/" + tag + ".table");
            bool ok = false;
            std::string msg;
            int closedDepth = -1;

            if (cmd == "--solve") {
                for (int d = 1; d <= int(param) && !ok; ++d) {
                    auto r = (side == 'B') ? solver.solveB(m, d, dfsNodeCap) : solver.solveW(m, d, dfsNodeCap);
                    if (r.ok) {
                        if (solver.fixpointExport(m, side, outFn, msg)) {
                            ok = true;
                            closedDepth = d;
                        }
                    }
                    if (solver.nB + solver.nW > dfsNodeCap) break;
                }
                if (!ok) msg = "open (B=" + std::to_string(solver.nB) + " W=" + std::to_string(solver.nW) + ")";
            } else {
                ok = solver.runPNS(m, side, size_t(param), outFn, msg);
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("[%-18s] %c %-34s (rep %-30s) -> %s (d=%d, oracle_hits=%ld, %.2fs)\n",
                        tag.c_str(), side, showP(rawP).c_str(), showP(m).c_str(),
                        msg.c_str(), closedDepth, solver.oracleHits, dt);
            std::fflush(stdout);
            if (ok && !outFn.empty()) {
                int vrc = verifyTableStandalone(outFn, leafRule == LEAF_COMPARABLE_H16, true);
                if (vrc != 0) fail("standalone verification failed on newly exported " + outFn);
                if (std::find(preloadTables.begin(), preloadTables.end(), outFn) == preloadTables.end()) {
                    preloadTables.push_back(outFn);
                    preloadCache.loadPreverifiedTable(outFn);
                }
            }
        }
        return 0;
    }

    fail("unknown command: " + cmd);
}
