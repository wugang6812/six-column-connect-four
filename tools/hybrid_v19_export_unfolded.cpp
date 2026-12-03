// hybrid_v18_pairleaf_g2.cpp
// Stage 4 v18: Unified OpenMP Hybrid (G + C) Verifier with Bits192 PairLeaf (Strict Comparable-H16 & Robust-2),
// Verified S-W Table Ingestion, NO_BANK Local C-Closure Fallback, and GPT Junction-34 B6/Partial-Arms Certificates
// Joint Collaboration: GPT & Claude & Gemini (Stage 4 v18, November 2026)
//
// Compile:
//   g++ -O3 -march=native -std=c++17 -fopenmp hybrid_v18_pairleaf_g2.cpp -lz -o hybrid_v18_pairleaf_g2

#include <algorithm>
#include <atomic>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <zlib.h>
#ifdef _OPENMP
#include <omp.h>
#endif

using U = unsigned __int128;
using Id = std::uint32_t;
static constexpr Id NIL = 0xFFFFFFFFu;

[[noreturn]] static void fail(const std::string& msg) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(2);
}

static inline uint32_t low32(int n) { return (n <= 0) ? 0u : ((n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u)); }

struct FP {
    int h = 0;
    uint8_t len[6] = {0,0,0,0,0,0};
    uint32_t bw[6] = {0,0,0,0,0,0};
    bool operator==(const FP& o) const {
        if (h != o.h) return false;
        for (int c = 0; c < 6; ++c) if (len[c] != o.len[c] || bw[c] != o.bw[c]) return false;
        return true;
    }
};

#pragma pack(push, 1)
struct Key {
    uint64_t lo = 0, hi = 0;
    uint8_t h = 0;
    Key() = default;
    Key(int hh, U u) : lo(uint64_t(u)), hi(uint64_t(u >> 64)), h(uint8_t(hh)) {}
    U num() const { return (U(hi) << 64) | U(lo); }
    bool operator==(const Key& o) const { return h == o.h && hi == o.hi && lo == o.lo; }
    bool operator<(const Key& o) const {
        if (h != o.h) return h < o.h;
        return hi != o.hi ? hi < o.hi : lo < o.lo;
    }
};
#pragma pack(pop)

struct KeyHash {
    size_t operator()(const Key& k) const {
        uint64_t a = k.lo ^ ((k.hi + (uint64_t(k.h) << 8)) * 0x9e3779b97f4a7c15ULL);
        a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
        a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
        return size_t(a ^ (a >> 31));
    }
};

static inline uint64_t mix64(uint64_t a) {
    a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
    a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
    return a ^ (a >> 31);
}

static inline FP mirrorFP(const FP& p) {
    FP q; q.h = p.h;
    for (int c = 0; c < 6; ++c) { q.len[c] = p.len[5 - c]; q.bw[c] = p.bw[5 - c]; }
    return q;
}

static inline Key keyOf(const FP& p) {
    if (p.h < 1 || p.h > 20) fail("packed height out of range 1..20: " + std::to_string(p.h));
    int S = p.h + 1;
    U k = 0;
    for (int c = 0; c < 6; ++c) {
        U colbits = (U(1) << p.len[c]) | U(p.bw[c] & low32(p.len[c]));
        k |= (colbits << (c * S));
    }
    return Key(p.h, k);
}

static inline FP posOf(const Key& K) {
    FP p; p.h = K.h;
    int S = p.h + 1;
    uint32_t m = low32(S);
    U v = K.num();
    for (int c = 0; c < 6; ++c) {
        uint32_t u = uint32_t(v & m);
        v >>= S;
        if (!u) fail("invalid empty sentinel in Key");
        int n = 31 - __builtin_clz(u);
        p.len[c] = uint8_t(n);
        p.bw[c] = u ^ (1u << n);
    }
    return p;
}

static inline Key canon(const FP& p, bool* mir = nullptr) {
    Key a = keyOf(p), b = keyOf(mirrorFP(p));
    bool m = (b < a);
    if (mir) *mir = m;
    return m ? b : a;
}

static inline FP addChip(FP p, int c, bool black) {
    if (c < 0 || c >= 6 || p.len[c] >= p.h) fail("illegal addChip");
    if (black) p.bw[c] |= (1u << p.len[c]);
    else p.bw[c] &= ~(1u << p.len[c]);
    p.len[c]++;
    return p;
}

static inline bool fullFP(const FP& p) {
    for (int c = 0; c < 6; ++c) if (p.len[c] < p.h) return false;
    return true;
}

static inline U stoneMask(const FP& p, bool black) {
    int S = p.h + 1;
    U r = 0;
    for (int c = 0; c < 6; ++c) {
        uint32_t bits = black ? (p.bw[c] & low32(p.len[c])) : (low32(p.len[c]) ^ (p.bw[c] & low32(p.len[c])));
        r |= (U(bits) << (c * S));
    }
    return r;
}

static inline bool hasFour(U b, int h) {
    int S = h + 1;
    for (int d : {1, S, S - 1, S + 1}) {
        U q = b & (b >> d);
        if (q & (q >> (2 * d))) return true;
    }
    return false;
}

static inline bool fourOf(const FP& p, char who) {
    return hasFour(stoneMask(p, who == 'B'), p.h);
}

static inline uint32_t landmarksMask(const FP& p) {
    uint32_t ans = 1u | (1u << p.h);
    for (int c = 0; c < 6; ++c) {
        uint32_t b = p.bw[c], n = p.len[c];
        ans |= (1u << n);
        ans |= (~(b ^ (b << 1))) & low32(int(n)) & ~1u;
    }
    return ans;
}

static inline bool isClearG(const FP& p, uint32_t lm, int r) {
    return r >= 3 && r <= p.h - 3 && !(lm & (31u << (r - 2)));
}

static inline FP stretchAtG(FP p, int r) {
    for (int c = 0; c < 6; ++c) if (p.len[c] > r) {
        uint32_t x = p.bw[c];
        p.bw[c] = (x & low32(r))
                | ((x >> r) << (r + 2))
                | (((x >> r) & 1u) << r)
                | (((x >> (r - 1)) & 1u) << (r + 1));
        p.len[c] = uint8_t(p.len[c] + 2);
    }
    p.h += 2;
    return p;
}

static inline bool compressOnceG(FP& p) {
    uint32_t m = landmarksMask(p);
    int a = __builtin_ctz(m);
    m &= m - 1;
    while (m) {
        int b = __builtin_ctz(m);
        if (b - a >= 8) {
            int r = a + 3;
            for (int c = 0; c < 6; ++c) if (p.len[c] > r) {
                uint32_t x = p.bw[c];
                p.bw[c] = (x & low32(r)) | ((x >> (r + 2)) << r);
                p.len[c] = uint8_t(p.len[c] - 2);
            }
            p.h -= 2;
            return true;
        }
        a = b;
        m &= m - 1;
    }
    return false;
}

static inline FP muG(FP p) {
    while (compressOnceG(p)) {}
    return p;
}

static inline int variantsG(const FP& p, int c, char who, FP out[2]) {
    bool blk = (who == 'B');
    out[0] = addChip(p, c, blk);
    int r = int(p.len[c]) + 3;
    if (r <= p.h - 3) {
        uint32_t lm = landmarksMask(p);
        if (isClearG(p, lm, r) && !isClearG(p, lm, r + 1)) {
            out[1] = addChip(stretchAtG(p, r), c, blk);
            return 2;
        }
    }
    return 1;
}

static inline char cvalCol(uint8_t len, uint32_t bw, int y) {
    if (y <= 0) return '#';
    if (y <= int(len)) return ((bw >> (y - 1)) & 1u) ? 'B' : 'W';
    return '.';
}

static inline bool cperCol(uint8_t len, uint32_t bw, int y) {
    return cvalCol(len, bw, y) == cvalCol(len, bw, y - 2);
}

static inline bool sepOK(int La, int Ub, int d) {
    int need = (d == 0) ? 4 : (d + 1);
    return Ub - La >= need;
}

static inline bool lexLessCol(uint8_t lenA, uint32_t bwA, uint8_t lenB, uint32_t bwB) {
    int m = std::min(int(lenA), int(lenB));
    uint32_t diff = (bwA ^ bwB) & low32(m);
    if (diff) {
        int idx = __builtin_ctz(diff);
        return ((bwA >> idx) & 1u) != 0u;
    }
    return lenA < lenB;
}

struct SOptFast {
    uint32_t bw;
    uint8_t len;
    int8_t L, U;
    bool isStone;
};

static inline int stretchOptionsFast(uint8_t n, uint32_t bw, int h, SOptFast out[24]) {
    int cnt = 0;
    for (int p = 1; p <= int(n) - 1; ++p) {
        uint32_t st_bw = (bw & low32(p))
                       | (((bw >> p) & 1u) << p)
                       | (((bw >> (p - 1)) & 1u) << (p + 1))
                       | ((bw >> p) << (p + 2));
        uint8_t st_len = uint8_t(n + 2);
        int L = 0, U = h + 3;
        for (int y = 1; y <= p + 1; ++y) if (!cperCol(n, bw, y)) L = y;
        for (int y = p + 2; y <= h + 2; ++y) {
            bool idv = (y <= h) && cperCol(n, bw, y);
            if (!idv) { U = y; break; }
        }
        bool dup = false;
        for (int i = 0; i < cnt; ++i) {
            if (out[i].len == st_len && out[i].bw == st_bw && out[i].L == L && out[i].U == U) { dup = true; break; }
        }
        if (!dup) out[cnt++] = SOptFast{st_bw, st_len, int8_t(L), int8_t(U), true};
    }
    if (int(n) + 1 <= h) {
        int L = 0;
        for (int y = 1; y <= int(n) + 2; ++y) if (!cperCol(n, bw, y)) L = y;
        out[cnt++] = SOptFast{bw, n, int8_t(L), int8_t(h + 1), false};
    }
    return cnt;
}

static void admissibleCutsFast(const FP& p, std::vector<FP>& res) {
    res.clear();
    SOptFast O[6][24];
    int nO[6];
    for (int c = 0; c < 6; ++c) {
        nO[c] = stretchOptionsFast(p.len[c], p.bw[c], p.h, O[c]);
        if (nO[c] == 0) return;
    }
    int pick[6];
    auto rec = [&](auto& self, int c) -> void {
        if (c == 6) {
            FP q; q.h = p.h + 2;
            for (int i = 0; i < 6; ++i) {
                q.len[i] = O[i][pick[i]].len;
                q.bw[i]  = O[i][pick[i]].bw;
            }
            for (const auto& r : res) if (r == q) return;
            res.push_back(q);
            return;
        }
        for (int i = 0; i < nO[c]; ++i) {
            const SOptFast& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c; ++c2) {
                const SOptFast& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) { ok = false; break; }
            }
            if (ok) { pick[c] = i; self(self, c + 1); }
        }
    };
    rec(rec, 0);
}

struct COptFast {
    uint32_t bw;
    uint8_t len;
    int8_t L, U;
};

static inline int compressOptionsFast(uint8_t n, uint32_t bw, int h, COptFast out[24]) {
    int cnt = 0;
    int hm = h - 2;
    for (int q = 1; q + 3 <= int(n); ++q) {
        if (((bw >> (q - 1)) & 3u) != ((bw >> (q + 1)) & 3u)) continue;
        uint32_t sm_bw = (bw & low32(q)) | ((bw >> (q + 2)) << q);
        uint8_t sm_len = uint8_t(n - 2);
        int L = 0, U = h + 1;
        for (int y = 1; y <= q + 1; ++y) if (!cperCol(sm_len, sm_bw, y)) L = y;
        for (int y = q + 2; y <= h; ++y) {
            bool idv = (y <= hm) && cperCol(sm_len, sm_bw, y);
            if (!idv) { U = y; break; }
        }
        bool dup = false;
        for (int i = 0; i < cnt; ++i) {
            if (out[i].len == sm_len && out[i].bw == sm_bw && out[i].L == L && out[i].U == U) { dup = true; break; }
        }
        if (!dup) out[cnt++] = COptFast{sm_bw, sm_len, int8_t(L), int8_t(U)};
    }
    if (int(n) <= h - 3) {
        int L = 0;
        for (int y = 1; y <= int(n) + 2; ++y) if (!cperCol(n, bw, y)) L = y;
        out[cnt++] = COptFast{bw, n, int8_t(L), int8_t(h - 1)};
    }
    std::sort(out, out + cnt, [](const COptFast& a, const COptFast& b) {
        int da = int(a.U) - int(a.L), db = int(b.U) - int(b.L);
        if (da != db) return da > db;
        return lexLessCol(a.len, a.bw, b.len, b.bw);
    });
    return cnt;
}

static inline bool colCompressOnceFast(const FP& p, FP& q) {
    if (p.h <= 4) return false;
    COptFast O[6][24];
    int nO[6];
    for (int c = 0; c < 6; ++c) {
        nO[c] = compressOptionsFast(p.len[c], p.bw[c], p.h, O[c]);
        if (nO[c] == 0) return false;
    }
    int pick[6];
    auto rec = [&](auto& self, int c) -> bool {
        if (c == 6) return true;
        for (int i = 0; i < nO[c]; ++i) {
            const COptFast& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c; ++c2) {
                const COptFast& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) { ok = false; break; }
            }
            if (ok) {
                pick[c] = i;
                if (self(self, c + 1)) return true;
            }
        }
        return false;
    };
    if (!rec(rec, 0)) return false;
    q.h = p.h - 2;
    for (int c = 0; c < 6; ++c) {
        q.len[c] = O[c][pick[c]].len;
        q.bw[c]  = O[c][pick[c]].bw;
    }
    return true;
}

static inline FP muCol(FP p) {
    FP q;
    while (colCompressOnceFast(p, q)) p = q;
    return p;
}

static void variantsColFast(const FP& p, int c, char who, std::vector<FP>& out) {
    out.clear();
    bool blk = (who == 'B');
    FP a = addChip(p, c, blk);
    out.push_back(a);
    std::vector<FP> cutsP, cutsA;
    admissibleCutsFast(p, cutsP);
    if (cutsP.empty()) return;
    admissibleCutsFast(a, cutsA);
    for (const auto& s : cutsP) {
        if (s.len[c] >= s.h) continue;
        FP b = addChip(s, c, blk);
        bool covered = false;
        for (const auto& t : cutsA) if (t == b) { covered = true; break; }
        if (covered) continue;
        bool dup = false;
        for (const auto& o : out) if (o == b) { dup = true; break; }
        if (!dup) out.push_back(b);
    }
}

struct Window { U bits = 0; std::array<int, 4> pos{}; bool onFloor = false; };
struct Geometry {
    std::vector<Window> lines;
    std::array<std::vector<unsigned>, 126> at;
    uint32_t odd = 0;
};
static Geometry geos[21];

static void setupGeo() {
    for (int h = 2; h <= 20; ++h) {
        auto& g = geos[h];
        for (int y = 0; y < h; y += 2) g.odd |= (1u << y);
        for (int c = 0; c < 6; ++c) for (int r = 0; r < h; ++r) {
            for (auto [dc, dr] : {std::pair{0,1}, std::pair{1,0}, std::pair{1,1}, std::pair{1,-1}}) {
                int u = c + 3 * dc, v = r + 3 * dr;
                if (u >= 6 || v < 0 || v >= h) continue;
                Window w{};
                w.onFloor = (std::min(r, v) == 0);
                for (int j = 0; j < 4; ++j) {
                    int z = (c + j * dc) * (h + 1) + r + j * dr;
                    w.bits |= (U(1) << z);
                    w.pos[j] = z;
                    g.at[z].push_back(unsigned(g.lines.size()));
                }
                g.lines.push_back(w);
            }
        }
    }
}

static inline U triplePossible(U w, int h) {
    U result = 0;
    for (int d : {1, h + 1, h, h + 2}) {
        U a = w, b = w >> d, c = w >> (2 * d), e = w >> (3 * d);
        result |= (b & c & e) | ((a & c & e) << d) | ((a & b & e) << (2 * d)) | ((a & b & c) << (3 * d));
    }
    return result;
}

static bool zceAny(const FP& p) {
    int h = p.h, s = h + 1;
    const auto& geo = geos[h];
    U a = 0, eligible = 0, w = stoneMask(p, false);
    for (int c = 0; c < 6; ++c) {
        uint32_t n = p.len[c], vac = low32(h) ^ low32(int(n)), exp = (n & 1u) ? (1u << n) : 0u;
        a |= U((p.bw[c] & low32(int(n))) | (vac & geo.odd) | exp) << (c * s);
        eligible |= U((vac & ~geo.odd) & ~exp) << (c * s);
    }
    U cand = eligible & triplePossible(w, h);
    while (cand) {
        uint64_t lo = uint64_t(cand);
        int i = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(uint64_t(cand >> 64)));
        U t = U(1) << i;
        cand ^= t;
        int c = i / s, r = i % s;
        U shave = U(low32(h) ^ low32(r)) << (c * s);
        if (hasFour(a & ~shave, h)) continue;
        for (unsigned j : geo.at[i]) {
            const Window& line = geo.lines[j];
            if ((line.bits & ~t & ~w) == 0) return true;
        }
    }
    return false;
}

static bool plainPair(const FP& p) {
    if ((p.h & 1) || fullFP(p)) return false;
    int h = p.h, s = h + 1;
    const auto& geo = geos[h];
    U a = 0, q = 0;
    for (int c = 0; c < 6; ++c) {
        uint32_t n = p.len[c], vac = low32(h) ^ low32(int(n)), exp = (n & 1u) ? (1u << n) : 0u;
        uint32_t bcol = p.bw[c] & low32(int(n)), wcol = low32(int(n)) ^ bcol;
        a |= U(bcol | (vac & geo.odd) | exp) << (c * s);
        q |= U(wcol | ((vac & ~geo.odd) & ~exp)) << (c * s);
    }
    return !hasFour(a, h) && hasFour(q, h);
}

static bool guardedPairG(const FP& p, bool allowCross) {
    if ((p.h & 1) || fullFP(p)) return false;
    int h = p.h, s = h + 1;
    const auto& geo = geos[h];
    U a = 0, q = 0;
    U oddTopBit[6]{};
    int nOdd = 0;
    for (int c = 0; c < 6; ++c) {
        uint32_t n = p.len[c], vac = low32(h) ^ low32(int(n)), exp = (n & 1u) ? (1u << n) : 0u;
        if (exp) oddTopBit[nOdd++] = U(exp) << (c * s);
        uint32_t bcol = p.bw[c] & low32(int(n)), wcol = low32(int(n)) ^ bcol;
        a |= U(bcol | (vac & geo.odd) | exp) << (c * s);
        q |= U(wcol | ((vac & ~geo.odd) & ~exp)) << (c * s);
    }
    if (!hasFour(q, h)) return false;
    if (!hasFour(a, h)) return true;

    U unguarded[16];
    int nU = 0;
    for (const Window& wnd : geo.lines) {
        if ((wnd.bits & a) == wnd.bits) {
            bool ok = (!wnd.onFloor) && (((wnd.bits >> 1) & q) == (wnd.bits >> 1));
            if (!ok) {
                if (!allowCross) return false;
                if (nU < 16) unguarded[nU++] = wnd.bits;
                else return false;
            }
        }
    }
    if (nU == 0) return true;
    if (nOdd < 2) return false;

    int nPairs = nOdd / 2;
    auto checkM = [&](auto& self, int used, int depth, std::array<U, 3>& cur) -> bool {
        if (used == (1 << nOdd) - 1) {
            for (int u = 0; u < nU; ++u) {
                bool cov = false;
                for (int k = 0; k < nPairs; ++k) if ((unguarded[u] & cur[k]) == cur[k]) { cov = true; break; }
                if (!cov) return false;
            }
            return true;
        }
        int first = __builtin_ctz(~unsigned(used));
        for (int second = first + 1; second < nOdd; ++second) if (!((used >> second) & 1)) {
            cur[depth] = oddTopBit[first] | oddTopBit[second];
            if (self(self, used | (1 << first) | (1 << second), depth + 1, cur)) return true;
        }
        return false;
    };
    std::array<U, 3> cur{};
    return checkM(checkM, 0, 0, cur);
}

static bool guardedPairC_Proved(const FP& p) {
    if (plainPair(p)) return true;
    if (!guardedPairG(p, false)) return false;
    SOptFast O[6][24];
    int nO[6];
    for (int c = 0; c < 6; ++c) {
        nO[c] = stretchOptionsFast(p.len[c], p.bw[c], p.h, O[c]);
        if (nO[c] == 0) return true;
    }
    int pick[6];
    auto rec = [&](auto& self, int c) -> bool {
        if (c == 6) {
            int Ls[6], Uv[6];
            for (int i = 0; i < 6; ++i) {
                const SOptFast& o = O[i][pick[i]];
                Ls[i] = int(o.L) + 1 + (o.isStone ? 0 : int(p.len[i] & 1u));
                Uv[i] = int(o.U);
            }
            for (int i = 0; i < 6; ++i) {
                if (!sepOK(Ls[i], Uv[i], 0)) return false;
                for (int j = std::max(0, i - 3); j <= std::min(5, i + 3); ++j) {
                    if (i == j) continue;
                    if (!sepOK(Ls[i], Uv[j], std::abs(i - j))) return false;
                }
            }
            return true;
        }
        for (int i = 0; i < nO[c]; ++i) {
            const SOptFast& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c; ++c2) {
                const SOptFast& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) { ok = false; break; }
            }
            if (ok) {
                pick[c] = i;
                if (!self(self, c + 1)) return false;
            }
        }
        return true;
    };
    return rec(rec, 0);
}

static const std::vector<std::array<std::pair<int, int>, 4>>& coordLines() {
    static auto ls = []() {
        std::vector<std::array<std::pair<int, int>, 4>> out;
        for (int c = 0; c < 6; ++c) {
            for (auto [d, e] : {std::pair{0,1}, std::pair{1,0}, std::pair{1,1}, std::pair{1,-1}}) {
                if (c + 3 * d >= 6) continue;
                std::array<std::pair<int, int>, 4> a{};
                for (int j = 0; j < 4; ++j) a[j] = {c + d * j, e * j - std::min(0, e * 3)};
                out.push_back(a);
            }
        }
        return out;
    }();
    return ls;
}

static bool coordinateClaimStrings(int h, const std::array<std::string, 6>& col) {
    int limits[6] = {h + 1, h + 1, h + 1, h + 1, h + 1, h + 1};
    const auto& ls = coordLines();
    auto occ = [&](int c, int y) -> char { return y <= int(col[c].size()) ? col[c][y - 1] : ' '; };
    auto inP = [&](int c, int y) -> bool {
        return y <= int(col[c].size()) ? (col[c][y - 1] == 'B') : ((y % 2 == 1) || (y == int(col[c].size()) + 1));
    };
    for (const auto& l : ls) {
        int dmax = 0;
        for (auto [c, d] : l) dmax = std::max(dmax, d);
        for (int y = 1; y + dmax <= h; ++y) {
            bool isFour = true;
            for (auto [c, d] : l) if (!inP(c, y + d)) { isFour = false; break; }
            if (!isFour) continue;
            int mx[6] = {0,0,0,0,0,0};
            for (auto [c, d] : l) mx[c] = std::max(mx[c], y + d);
            bool anyPos = false;
            for (int c = 0; c < 6; ++c) {
                limits[c] = std::min(limits[c], mx[c]);
                if (limits[c] > 0) anyPos = true;
            }
            if (!anyPos) return false;
        }
    }
    for (const auto& l : ls) {
        int m = 0;
        for (auto [j, e] : l) m = std::max(m, e);
        for (int i = 0; i < 4; ++i) {
            auto [c, d] = l[i];
            if (limits[c] < 2) continue;
            for (int y = std::max(1, int(col[c].size()) + 2 - d); y + m <= h && y + d <= limits[c]; ++y) {
                if ((y + d) & 1) continue;
                bool ok = true;
                for (int j = 0; j < 4; ++j) if (j != i && occ(l[j].first, y + l[j].second) != 'W') { ok = false; break; }
                if (ok) return true;
            }
        }
    }
    return false;
}

static bool rigorousClaimC(const FP& p) {
    if (!zceAny(p)) return false;
    std::vector<FP> a;
    admissibleCutsFast(p, a);
    if (a.size() > 1) return false;
    if (a.empty()) return true;
    const FP& q0 = a[0];
    std::array<std::string, 6> pcol, qcol;
    for (int c = 0; c < 6; ++c) {
        for (int r = 0; r < p.len[c]; ++r) pcol[c].push_back(((p.bw[c] >> r) & 1u) ? 'B' : 'W');
        for (int r = 0; r < q0.len[c]; ++r) qcol[c].push_back(((q0.bw[c] >> r) & 1u) ? 'B' : 'W');
    }
    int cut[6];
    for (int c = 0; c < 6; ++c) {
        cut[c] = -1;
        if (qcol[c] == pcol[c]) continue;
        for (int j = 1; j < int(pcol[c].size()); ++j) {
            std::string t = pcol[c];
            t.insert(t.begin() + j, {t[j], t[j - 1]});
            if (t == qcol[c]) { cut[c] = j; break; }
        }
        if (cut[c] < 0) fail("cut witness mismatch in rigorousClaimC");
    }
    for (int n = 1; n <= p.h + 16; ++n) {
        int hh = p.h + 2 * n;
        std::array<std::string, 6> cur = pcol;
        for (int c = 0; c < 6; ++c) if (cut[c] >= 0) {
            int j = cut[c];
            std::string ins;
            ins.reserve(size_t(2 * n));
            for (int i = 0; i < n; ++i) { ins.push_back(pcol[c][j]); ins.push_back(pcol[c][j - 1]); }
            cur[c].insert(size_t(j), ins);
        }
        if (!coordinateClaimStrings(hh, cur)) return false;
    }
    return true;
}

// ============================================================================
// Bits192 Exact Gap-Tuple Enumeration + Comparable-H16 + General PairLeaf
// ============================================================================
struct GapItem { int l, u, p; };
using GapShape = std::array<GapItem, 6>;

struct Bits192 {
    uint64_t w[3] = {0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return ((w[i >> 6] >> (i & 63)) & 1ULL) != 0; }
    inline bool any() const { return (w[0] | w[1] | w[2]) != 0; }
    inline Bits192 operator&(const Bits192& o) const { return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]}}; }
    inline Bits192 operator|(const Bits192& o) const { return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2]}}; }
    inline Bits192 operator^(const Bits192& o) const { return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2]}}; }
    inline Bits192 operator~() const { return {{~w[0], ~w[1], ~w[2]}}; }
    inline bool operator==(const Bits192& o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; }
    inline bool operator!=(const Bits192& o) const { return !(*this == o); }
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

static const Bits192 ODD_192       = {{0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL}}; // 0-based even bits (1-based odd rows)
static const Bits192 EVEN_ROWS_192 = {{0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL, 0xAAAAAAAAAAAAAAAAULL}}; // 0-based odd bits (1-based even rows)

static bool hasFour192(const std::array<Bits192, 6>& M) {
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
    int uc[3]{}, uy[3]{}, vc[3]{}, vy[3]{};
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
            int start = n + (n & 1);
            Bits192 aboveStart = maskH ^ Bits192::lowMask(start);
            Bits192 lowV = aboveStart & ODD_192;
            upperVert[c] = aboveStart & EVEN_ROWS_192;
            candB[c] = B[c] | lowV;
            if (n & 1) candB[c].set(n);
        } else {
            candB[c] = B[c];
        }
    }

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

            std::array<Bits192, 6> Wt = W;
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
            uint64_t v = m.w[limb];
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
                for (int limb = 0; limb < 3; ++limb) {
                    uint64_t v = mdd.w[limb];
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

static bool pairLeaf192(const std::array<Bits192, 6>& bw, const std::array<int, 6>& len, int H) {
    if (H & 1) return false;
    std::vector<int> odd;
    for (int c = 0; c < 6; ++c) if (len[c] < H && (len[c] & 1)) odd.push_back(c);
    if (odd.size() & 1) return false;
    std::vector<CrossMatch> ms;
    CrossMatch cur;
    enumMatchings(odd, 0, cur, ms);
    for (const auto& m : ms) if (checkMatching192(bw, len, H, m)) return true;
    return false;
}

static bool pairLeafFP(const FP& p) {
    if ((p.h & 1) || fullFP(p)) return false;
    std::array<Bits192, 6> bw{};
    std::array<int, 6> len{};
    for (int c = 0; c < 6; ++c) {
        bw[c].w[0] = uint64_t(p.bw[c] & low32(p.len[c]));
        len[c] = int(p.len[c]);
    }
    return pairLeaf192(bw, len, p.h);
}

static std::array<std::vector<GapItem>, 6> gapListsExact(const FP& pos) {
    std::array<std::vector<GapItem>, 6> res;
    int h = pos.h;
    for (int c = 0; c < 6; ++c) {
        int n = int(pos.len[c]);
        uint32_t bw = pos.bw[c];
        auto at = [&](int y) -> char {
            if (y <= 0) return '#';
            if (y > n) return '.';
            return ((bw >> (y - 1)) & 1u) ? 'B' : 'W';
        };
        std::vector<int> ds;
        for (int y = 1; y <= h; ++y) if (at(y) != at(y - 2)) ds.push_back(y);
        ds.push_back(h + 1);
        ds.push_back(h + 2);
        for (size_t j = 0; j + 1 < ds.size(); ++j) {
            int l = ds[j], u = ds[j + 1];
            if (l >= n + 2 && u == h + 1) res[c].push_back({l, u, -1});
            else if (l >= 2 && l <= n && u - l >= 4 && at(l) != at(l - 1)) res[c].push_back({l, u, l - 1});
        }
    }
    return res;
}

static bool enumerateComparableShapesUpTo2(const FP& pos, std::vector<GapShape>& shapesOut) {
    shapesOut.clear();
    auto gs = gapListsExact(pos);
    for (int c = 0; c < 6; ++c) if (gs[c].empty()) return true;
    GapShape cur{};
    bool overflow = false;
    auto rec = [&](auto& self, int col) -> void {
        if (overflow) return;
        if (col == 6) {
            if (shapesOut.size() >= 2) { overflow = true; return; }
            shapesOut.push_back(cur);
            return;
        }
        for (const auto& g : gs[col]) {
            if (g.u - g.l < 4) continue;
            bool ok = true;
            for (int c2 = std::max(0, col - 3); c2 < col; ++c2) {
                int d = col - c2;
                if (cur[c2].u - g.l < d + 1 || g.u - cur[c2].l < d + 1) { ok = false; break; }
            }
            if (ok) {
                cur[col] = g;
                self(self, col + 1);
                if (overflow) return;
            }
        }
    };
    rec(rec, 0);
    if (overflow) return false;
    if (shapesOut.size() == 2) {
        bool s0_le_s1 = true, s1_le_s0 = true;
        for (int c = 0; c < 6; ++c) {
            if (shapesOut[0][c].l > shapesOut[1][c].l) s0_le_s1 = false;
            if (shapesOut[1][c].l > shapesOut[0][c].l) s1_le_s0 = false;
        }
        if (!s0_le_s1 && s1_le_s0) std::swap(shapesOut[0], shapesOut[1]);
        else if (!s0_le_s1) return false;
    }
    return true;
}

static bool pairStatusFast192(const std::array<Bits192, 6>& bw, const std::array<int, 6>& len, int H) {
    Bits192 maskH = Bits192::lowMask(H);
    Bits192 oddMask = ODD_192 & maskH;
    std::array<Bits192, 6> P{}, Q{};
    for (int c = 0; c < 6; ++c) {
        int n = len[c];
        Bits192 lowN = Bits192::lowMask(n);
        Bits192 vac = maskH ^ lowN;
        Bits192 exp{};
        if (n & 1) exp.set(n);
        Bits192 bcol = bw[c] & lowN;
        Bits192 wcol = lowN ^ bcol;
        P[c] = bcol | (vac & oddMask) | exp;
        Q[c] = wcol | ((vac & ~oddMask) & ~exp);
    }
    if (!hasFour192(Q)) return false;
    for (int c = 0; c < 6; ++c) {
        Bits192 pv = P[c] & P[c].shr(1) & P[c].shr(2) & P[c].shr(3);
        if (pv.any()) {
            if (pv.w[0] & 1ULL) return false;
            Bits192 req = pv.shr(1) | pv | pv.shl(1) | pv.shl(2);
            if ((Q[c] & req) != req) return false;
        }
        if (c + 3 < 6) {
            Bits192 ph = P[c] & P[c + 1] & P[c + 2] & P[c + 3];
            if (ph.any()) {
                if (ph.w[0] & 1ULL) return false;
                Bits192 b = ph.shr(1);
                if ((Q[c] & b) != b || (Q[c + 1] & b) != b || (Q[c + 2] & b) != b || (Q[c + 3] & b) != b) return false;
            }
            Bits192 pdu = P[c] & P[c + 1].shr(1) & P[c + 2].shr(2) & P[c + 3].shr(3);
            if (pdu.any()) {
                if (pdu.w[0] & 1ULL) return false;
                Bits192 r0 = pdu.shr(1), r1 = pdu, r2 = pdu.shl(1), r3 = pdu.shl(2);
                if ((Q[c] & r0) != r0 || (Q[c + 1] & r1) != r1 || (Q[c + 2] & r2) != r2 || (Q[c + 3] & r3) != r3) return false;
            }
            Bits192 pdd = P[c].shr(3) & P[c + 1].shr(2) & P[c + 2].shr(1) & P[c + 3];
            if (pdd.any()) {
                if (pdd.w[0] & 1ULL) return false;
                Bits192 r0 = pdd.shl(2), r1 = pdd.shl(1), r2 = pdd, r3 = pdd.shr(1);
                if ((Q[c] & r0) != r0 || (Q[c + 1] & r1) != r1 || (Q[c + 2] & r2) != r2 || (Q[c + 3] & r3) != r3) return false;
            }
        }
    }
    return true;
}

static bool literalClaimFast192(const std::array<Bits192, 6>& bw, const std::array<int, 6>& len, int H) {
    Bits192 maskH = Bits192::lowMask(H);
    Bits192 oddMask = ODD_192 & maskH;
    std::array<Bits192, 6> P{}, W{}, elig{};
    for (int c = 0; c < 6; ++c) {
        int n = len[c];
        Bits192 lowN = Bits192::lowMask(n);
        Bits192 vac = maskH ^ lowN;
        Bits192 exp{};
        if (n & 1) exp.set(n);
        Bits192 bcol = bw[c] & lowN;
        W[c] = lowN ^ bcol;
        P[c] = bcol | (vac & oddMask) | exp;
        elig[c] = (vac & ~oddMask) & ~exp;
    }
    std::array<Bits192, 6> cand{};
    for (int c = 0; c < 6; ++c) {
        cand[c] = cand[c] | (W[c].shl(1) & W[c].shl(2) & W[c].shl(3));
        if (c + 3 < 6) {
            cand[c]     = cand[c]     | (W[c + 1] & W[c + 2] & W[c + 3]);
            cand[c + 1] = cand[c + 1] | (W[c]     & W[c + 2] & W[c + 3]);
            cand[c + 2] = cand[c + 2] | (W[c]     & W[c + 1] & W[c + 3]);
            cand[c + 3] = cand[c + 3] | (W[c]     & W[c + 1] & W[c + 2]);
            Bits192 w0 = W[c], w1 = W[c + 1].shr(1), w2 = W[c + 2].shr(2), w3 = W[c + 3].shr(3);
            cand[c]     = cand[c]     | (w1 & w2 & w3);
            cand[c + 1] = cand[c + 1] | (w0 & w2 & w3).shl(1);
            cand[c + 2] = cand[c + 2] | (w0 & w1 & w3).shl(2);
            cand[c + 3] = cand[c + 3] | (w0 & w1 & w2).shl(3);
            Bits192 d0 = W[c].shr(3), d1 = W[c + 1].shr(2), d2 = W[c + 2].shr(1), d3 = W[c + 3];
            cand[c]     = cand[c]     | (d1 & d2 & d3).shl(3);
            cand[c + 1] = cand[c + 1] | (d0 & d2 & d3).shl(2);
            cand[c + 2] = cand[c + 2] | (d0 & d1 & d3).shl(1);
            cand[c + 3] = cand[c + 3] | (d0 & d1 & d2);
        }
    }
    for (int c = 0; c < 6; ++c) {
        Bits192 hits = cand[c] & elig[c];
        if (!hits.any()) continue;
        int r = -1;
        for (int limb = 0; limb < 3; ++limb) if (hits.w[limb]) {
            r = (limb << 6) + __builtin_ctzll(hits.w[limb]);
            break;
        }
        if (r >= 0) {
            Bits192 saved = P[c];
            P[c] = P[c] & Bits192::lowMask(r);
            bool ok = !hasFour192(P);
            P[c] = saved;
            if (ok) return true;
        }
    }
    return false;
}

static void inflateCols192(
    const FP& baseP, const std::vector<GapShape>& shapes, int n0, int n1,
    std::array<Bits192, 6>& outBw, std::array<int, 6>& outLen
) {
    for (int c = 0; c < 6; ++c) {
        Bits192 bits{};
        int pos = 0;
        int origN = int(baseP.len[c]);
        for (int p1 = 1; p1 <= origN; ++p1) {
            if ((baseP.bw[c] >> (p1 - 1)) & 1u) bits.set(pos);
            ++pos;
            auto repPair = [&](int cnt) {
                if (cnt <= 0) return;
                bool bNext = ((baseP.bw[c] >> p1) & 1u) != 0;
                bool bPrev = ((baseP.bw[c] >> (p1 - 1)) & 1u) != 0;
                for (int r = 0; r < cnt; ++r) {
                    if (bNext) bits.set(pos);
                    ++pos;
                    if (bPrev) bits.set(pos);
                    ++pos;
                }
            };
            if (!shapes.empty() && shapes[0][c].p == p1) repPair(n0);
            if (shapes.size() > 1 && shapes[1][c].p == p1) repPair(n1);
        }
        outBw[c] = bits;
        outLen[c] = pos;
    }
}

static bool guardedPairC_ComparableH16(const FP& p) {
    if ((p.h & 1) || fullFP(p)) return false;
    if (!guardedPairG(p, false)) return false;
    std::vector<GapShape> shapes;
    if (!enumerateComparableShapesUpTo2(p, shapes)) return false;
    if (shapes.empty()) return true;
    int cap = p.h + 16;
    int max0 = cap, max1 = (shapes.size() > 1) ? cap : 0;
    std::array<Bits192, 6> bw;
    std::array<int, 6> len;
    for (int i = 0; i <= max0; ++i) {
        for (int j = 0; j <= max1; ++j) {
            if (i == 0 && j == 0) continue;
            inflateCols192(p, shapes, i, j, bw, len);
            if (!pairStatusFast192(bw, len, p.h + 2 * (i + j))) return false;
        }
    }
    return true;
}

static bool claimC_ComparableH16(const FP& p) {
    if (!zceAny(p)) return false;
    std::vector<GapShape> shapes;
    if (!enumerateComparableShapesUpTo2(p, shapes)) return false;
    if (shapes.empty()) return true;
    int cap = p.h + 16;
    int max0 = cap, max1 = (shapes.size() > 1) ? cap : 0;
    std::array<Bits192, 6> bw;
    std::array<int, 6> len;
    for (int i = 0; i <= max0; ++i) {
        for (int j = 0; j <= max1; ++j) {
            if (i == 0 && j == 0) continue;
            inflateCols192(p, shapes, i, j, bw, len);
            if (!literalClaimFast192(bw, len, p.h + 2 * (i + j))) return false;
        }
    }
    return true;
}

// Strict Theorem-Backed C-Mode PairLeaf (Uniform Matching across [0..H+16]^d + Claude §3 Air Monotonicity)
static bool pairLeafC_ComparableH16(const FP& p) {
    if ((p.h & 1) || fullFP(p)) return false;
    std::array<Bits192, 6> baseBw{};
    std::array<int, 6> baseLen{};
    for (int c = 0; c < 6; ++c) {
        baseBw[c].w[0] = uint64_t(p.bw[c] & low32(p.len[c]));
        baseLen[c] = int(p.len[c]);
    }
    std::vector<int> odd;
    for (int c = 0; c < 6; ++c) if (baseLen[c] < p.h && (baseLen[c] & 1)) odd.push_back(c);
    if (odd.size() & 1) return false;
    std::vector<CrossMatch> ms, validBase;
    CrossMatch cur;
    enumMatchings(odd, 0, cur, ms);
    for (const auto& m : ms) if (checkMatching192(baseBw, baseLen, p.h, m)) validBase.push_back(m);
    if (validBase.empty()) return false;

    std::vector<GapShape> shapes;
    if (!enumerateComparableShapesUpTo2(p, shapes)) return false;
    if (shapes.empty()) return true;
    if (shapes.size() == 1) {
        bool allAir = true;
        int mxLen = 0;
        for (int c = 0; c < 6; ++c) {
            if (shapes[0][c].p != -1) allAir = false;
            mxLen = std::max(mxLen, baseLen[c]);
        }
        if (allAir && mxLen <= p.h - 2) return true;
    }

    int cap = p.h + 16;
    int max0 = cap, max1 = (shapes.size() > 1) ? cap : 0;
    if (p.h + 2 * (max0 + max1) >= 190) return false;
    std::array<Bits192, 6> bw;
    std::array<int, 6> len;
    for (const auto& m : validBase) {
        bool allOk = true;
        for (int i = 0; i <= max0 && allOk; ++i) {
            for (int j = 0; j <= max1; ++j) {
                if (i == 0 && j == 0) continue;
                inflateCols192(p, shapes, i, j, bw, len);
                if (!checkMatching192(bw, len, p.h + 2 * (i + j), m)) { allOk = false; break; }
            }
        }
        if (allOk) return true;
    }
    return false;
}

// String-based 2-step robust PairLeaf (supports stretched heights > 20 smoothly up to H <= 40)
struct StrPos {
    int h = 0;
    std::array<std::string, 6> col;
    bool operator==(const StrPos& o) const { return h == o.h && col == o.col; }
};
static StrPos fpToStrPos(const FP& p) {
    StrPos sp; sp.h = p.h;
    for (int c = 0; c < 6; ++c) {
        for (int r = 0; r < p.len[c]; ++r) sp.col[c].push_back(((p.bw[c] >> r) & 1u) ? 'B' : 'W');
    }
    return sp;
}
static inline char scval(const std::string& s, int y) { return y <= 0 ? '#' : (y <= int(s.size()) ? s[y - 1] : '.'); }
static inline bool scper(const std::string& s, int y) { return scval(s, y) == scval(s, y - 2); }
static void admissibleCutsStr(const StrPos& p, std::vector<StrPos>& res) {
    res.clear();
    struct SO { std::string st; int L, U; };
    std::array<std::vector<SO>, 6> O;
    for (int c = 0; c < 6; ++c) {
        const std::string& s = p.col[c];
        int n = int(s.size());
        for (int pos = 1; pos <= n - 1; ++pos) {
            std::string st = s;
            st.insert(st.begin() + pos, {s[pos], s[pos - 1]});
            int L = 0, U = p.h + 3;
            for (int y = 1; y <= pos + 1; ++y) if (!scper(s, y)) L = y;
            for (int y = pos + 2; y <= p.h + 2; ++y) {
                bool idv = (y <= p.h) && scper(s, y);
                if (!idv) { U = y; break; }
            }
            bool dup = false;
            for (auto& o : O[c]) if (o.st == st && o.L == L && o.U == U) { dup = true; break; }
            if (!dup) O[c].push_back({st, L, U});
        }
        if (n + 1 <= p.h) {
            int L = 0;
            for (int y = 1; y <= n + 2; ++y) if (!scper(s, y)) L = y;
            O[c].push_back({s, L, p.h + 1});
        }
        if (O[c].empty()) return;
    }
    std::array<int, 6> pick{};
    std::function<void(int)> rec = [&](int c) {
        if (c == 6) {
            StrPos q; q.h = p.h + 2;
            for (int i = 0; i < 6; ++i) q.col[i] = O[i][pick[i]].st;
            for (auto& r : res) if (r == q) return;
            res.push_back(q);
            return;
        }
        for (size_t i = 0; i < O[c].size(); ++i) {
            const auto& o = O[c][i];
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c && ok; ++c2) {
                const auto& o2 = O[c2][pick[c2]];
                int d = c - c2;
                if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) ok = false;
            }
            if (ok) { pick[c] = int(i); rec(c + 1); }
        }
    };
    rec(0);
}
static bool pairLeafStrPos(const StrPos& p) {
    if (p.h > 40 || (p.h & 1)) return false;
    std::array<Bits192, 6> bw{};
    std::array<int, 6> len{};
    bool full = true;
    for (int c = 0; c < 6; ++c) {
        len[c] = int(p.col[c].size());
        if (len[c] < p.h) full = false;
        for (int i = 0; i < len[c]; ++i) if (p.col[c][i] == 'B') bw[c].set(i);
    }
    if (full) return false;
    return pairLeaf192(bw, len, p.h);
}
static bool robustPair2StepStr(const StrPos& p, int depth) {
    if (!pairLeafStrPos(p)) return false;
    if (depth <= 0) return true;
    std::vector<StrPos> cs;
    admissibleCutsStr(p, cs);
    for (const auto& s : cs) {
        if (s.h > 40 || !robustPair2StepStr(s, depth - 1)) return false;
    }
    return true;
}
static bool robustPair2StepFP(const FP& p) {
    if ((p.h & 1) || fullFP(p)) return false;
    return robustPair2StepStr(fpToStrPos(p), 2);
}

// ============================================================================
// Verified CCLOSURE_TABLE_V1 Loader (Verifies Theorem S-W on Every Loaded Table)
// ============================================================================
static std::string strKeyRaw(const StrPos& p) {
    std::string a = std::to_string(p.h);
    for (int c = 0; c < 6; ++c) a += "|" + p.col[c];
    return a;
}
static StrPos mirrorStrPos(const StrPos& p) {
    StrPos q; q.h = p.h;
    for (int c = 0; c < 6; ++c) q.col[c] = p.col[5 - c];
    return q;
}
static std::string strKeyCanon(const StrPos& p) {
    return std::min(strKeyRaw(p), strKeyRaw(mirrorStrPos(p)));
}
static bool fourOfStrPos(const StrPos& p, char who) {
    std::array<Bits192, 6> m{};
    for (int c = 0; c < 6; ++c) for (size_t i = 0; i < p.col[c].size(); ++i) if (p.col[c][i] == who) m[c].set(int(i));
    return hasFour192(m);
}
static bool fullStrPos(const StrPos& p) {
    for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) return false;
    return true;
}
static StrPos muColStr(StrPos p) {
    struct CO { std::string sm; int L, U; };
    while (p.h > 4) {
        std::array<std::vector<CO>, 6> O;
        bool emptyAny = false;
        for (int c = 0; c < 6; ++c) {
            const std::string& s = p.col[c];
            int n = int(s.size());
            for (int q = 1; q + 3 <= n; ++q) {
                if (s[q - 1] != s[q + 1] || s[q] != s[q + 2]) continue;
                std::string sm = s; sm.erase(q, 2);
                int hm = p.h - 2, L = 0, U = p.h + 1;
                for (int y = 1; y <= q + 1; ++y) if (!scper(sm, y)) L = y;
                for (int y = q + 2; y <= p.h; ++y) { bool idv = (y <= hm) && scper(sm, y); if (!idv) { U = y; break; } }
                bool dup = false;
                for (auto& o : O[c]) if (o.sm == sm && o.L == L && o.U == U) { dup = true; break; }
                if (!dup) O[c].push_back({sm, L, U});
            }
            if (n <= p.h - 3) {
                int L = 0;
                for (int y = 1; y <= n + 2; ++y) if (!scper(s, y)) L = y;
                O[c].push_back({s, L, p.h - 1});
            }
            std::sort(O[c].begin(), O[c].end(), [](const CO& a, const CO& b) {
                if (a.U - a.L != b.U - b.L) return a.U - a.L > b.U - b.L;
                return a.sm < b.sm;
            });
            if (O[c].empty()) { emptyAny = true; break; }
        }
        if (emptyAny) break;
        std::array<int, 6> pick{};
        std::function<bool(int)> rec = [&](int c) -> bool {
            if (c == 6) return true;
            for (size_t i = 0; i < O[c].size(); ++i) {
                const auto& o = O[c][i];
                if (!sepOK(o.L, o.U, 0)) continue;
                bool ok = true;
                for (int c2 = std::max(0, c - 3); c2 < c && ok; ++c2) {
                    const auto& o2 = O[c2][pick[c2]];
                    int d = c - c2;
                    if (!sepOK(o.L, o2.U, d) || !sepOK(o2.L, o.U, d)) ok = false;
                }
                if (ok) { pick[c] = int(i); if (rec(c + 1)) return true; }
            }
            return false;
        };
        if (!rec(0)) break;
        p.h -= 2;
        for (int c = 0; c < 6; ++c) p.col[c] = O[c][pick[c]].sm;
    }
    return p;
}
static void variantsColStr(const StrPos& p, int c, char who, std::vector<StrPos>& out) {
    out.clear();
    StrPos a = p; a.col[c].push_back(who); out.push_back(a);
    std::vector<StrPos> cutsP, cutsA;
    admissibleCutsStr(p, cutsP);
    if (cutsP.empty()) return;
    admissibleCutsStr(a, cutsA);
    for (const auto& s : cutsP) {
        if (int(s.col[c].size()) >= s.h) continue;
        StrPos b = s; b.col[c].push_back(who);
        bool cov = false;
        for (const auto& t : cutsA) if (t == b) { cov = true; break; }
        if (cov) continue;
        bool dup = false;
        for (const auto& o : out) if (o == b) { dup = true; break; }
        if (!dup) out.push_back(b);
    }
}
// Full-Cone (Bits320, All-Shapes, Lattice-Sorted Chains, Air-Stripped, K=h/2+16) Sole PairLeaf Gate
struct Bits320 {
    static constexpr int NL = 5;
    uint64_t w[NL] = {0, 0, 0, 0, 0};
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
                uint64_t lo = w[i + ws] >> bs;
                uint64_t hi = (i + ws + 1 < NL) ? (w[i + ws + 1] << (64 - bs)) : 0ULL;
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
            uint64_t v = m.w[limb];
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
                    uint64_t v = mdd.w[limb];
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

static bool pairLeafStrFullConeH16(const StrPos& p, uint64_t maxBoxEvals = 0) {
    if ((p.h & 1) || fullStrPos(p) || p.h > 36) return false;
    std::array<Bits320, 6> baseBw{};
    std::array<int, 6> baseLen{};
    for (int c = 0; c < 6; ++c) {
        baseLen[c] = int(p.col[c].size());
        for (int i = 0; i < baseLen[c]; ++i) if (p.col[c][i] == 'B') baseBw[c].set(i);
    }
    std::vector<int> odd;
    for (int c = 0; c < 6; ++c) if (baseLen[c] < p.h && (baseLen[c] & 1)) odd.push_back(c);
    if (odd.size() & 1) return false;
    std::vector<CrossMatch> ms, validBase;
    CrossMatch curM;
    enumMatchings(odd, 0, curM, ms);
    for (const auto& m : ms) if (checkMatching320(baseBw, baseLen, p.h, m)) validBase.push_back(m);
    if (validBase.empty()) return false;

    std::array<std::vector<GapItem>, 6> gs;
    for (int c = 0; c < 6; ++c) {
        const std::string& s = p.col[c];
        int n = int(s.size());
        std::vector<int> ds;
        for (int y = 1; y <= p.h; ++y) if (scval(s, y) != scval(s, y - 2)) ds.push_back(y);
        ds.push_back(p.h + 1);
        ds.push_back(p.h + 2);
        for (size_t j = 0; j + 1 < ds.size(); ++j) {
            int l = ds[j], u = ds[j + 1];
            if (l >= n + 2 && u == p.h + 1 && u - l >= 4) gs[c].push_back({l, u, -1});
            else if (l >= 2 && l <= n && u - l >= 4 && scval(s, l) != scval(s, l - 1)) gs[c].push_back({l, u, l - 1});
        }
        if (gs[c].empty()) return true;
    }
    std::vector<GapShape> stoneShapes;
    bool hasAirShape = false;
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
    int mxLen = 0;
    for (int c = 0; c < 6; ++c) mxLen = std::max(mxLen, baseLen[c]);
    if (hasAirShape && mxLen > p.h - 2) return false;
    if (stoneShapes.empty()) return true;

    std::sort(stoneShapes.begin(), stoneShapes.end(), [](const GapShape& a, const GapShape& b) {
        for (int c = 0; c < 6; ++c) if (a[c].l != b[c].l) return a[c].l < b[c].l;
        return false;
    });
    auto leGS = [](const GapShape& a, const GapShape& b) {
        for (int c = 0; c < 6; ++c) if (a[c].l > b[c].l) return false;
        return true;
    };
    auto inflateStr320 = [&](const std::vector<GapShape>& chain, const std::vector<int>& t,
                             std::array<Bits320, 6>& outBw, std::array<int, 6>& outLen) {
        int k = int(chain.size());
        for (int c = 0; c < 6; ++c) {
            Bits320 bits{}; int pos = 0;
            const std::string& s = p.col[c];
            int origN = int(s.size());
            for (int p1 = 1; p1 <= origN; ++p1) {
                if (s[p1 - 1] == 'B') bits.set(pos);
                ++pos;
                for (int j = 0; j < k; ++j) {
                    if (chain[j][c].p == p1 && t[j] > 0) {
                        bool bNext = (s[p1] == 'B'), bPrev = (s[p1 - 1] == 'B');
                        for (int r = 0; r < t[j]; ++r) {
                            if (bNext) bits.set(pos); ++pos;
                            if (bPrev) bits.set(pos); ++pos;
                        }
                    }
                }
            }
            outBw[c] = bits; outLen[c] = pos;
        }
    };

    int nS = int(stoneShapes.size());
    if (nS >= 18) return false;
    auto tightKOfShape = [&](const GapShape& sh) -> int {
        int up = 0, lo = p.h;
        for (int c = 0; c < 6; ++c) {
            int htc = baseLen[c];
            int lv = (sh[c].p == -1) ? (htc + 2) : sh[c].l;
            up = std::max(up, std::min(lv, htc + (htc & 1)));
            if (lv <= htc) lo = std::min(lo, lv);
        }
        int delta = std::max(0, up - lo);
        return (delta + 11) / 2;
    };

    bool allComparable = true;
    for (int i = 1; i < nS; ++i) if (!leGS(stoneShapes[i - 1], stoneShapes[i])) { allComparable = false; break; }

    if (allComparable) {
        std::vector<int> caps(nS);
        int sumCap = 0;
        for (int j = 0; j < nS; ++j) {
            caps[j] = tightKOfShape(stoneShapes[j]);
            sumCap += caps[j];
        }
        {
            std::vector<int> t1(nS, 0);
            std::array<Bits320, 6> bw1; std::array<int, 6> len1;
            for (int j = 0; j < nS; ++j) {
                t1[j] = 1;
                inflateStr320(stoneShapes, t1, bw1, len1);
                t1[j] = 0;
                bool anyM1 = false;
                for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 2, m)) { anyM1 = true; break; }
                if (!anyM1) return false;
            }
        }
        uint64_t total = 1;
        for (int j = 0; j < nS; ++j) {
            if (total > UINT64_MAX / uint64_t(caps[j] + 1)) return false;
            total *= uint64_t(caps[j] + 1);
        }
        if (maxBoxEvals > 0 && total > maxBoxEvals) return false;
        if (p.h + 2 * sumCap > 316) return false;
        std::vector<int> t(nS, 0);
        std::array<Bits320, 6> bw; std::array<int, 6> len;
        for (const auto& m : validBase) {
            bool ok = true;
            for (uint64_t code = 0; code < total; ++code) {
                uint64_t tmp = code; int sumT = 0;
                for (int j = 0; j < nS; ++j) {
                    uint64_t rdx = uint64_t(caps[j] + 1);
                    t[j] = int(tmp % rdx);
                    tmp /= rdx;
                    sumT += t[j];
                }
                inflateStr320(stoneShapes, t, bw, len);
                if (!checkMatching320(bw, len, p.h + 2 * sumT, m)) { ok = false; break; }
            }
            if (ok) return true;
        }
        for (uint64_t code = 0; code < total; ++code) {
            uint64_t tmp = code; int sumT = 0;
            for (int j = 0; j < nS; ++j) {
                uint64_t rdx = uint64_t(caps[j] + 1);
                t[j] = int(tmp % rdx);
                tmp /= rdx;
                sumT += t[j];
            }
            inflateStr320(stoneShapes, t, bw, len);
            bool anyM = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * sumT, m)) { anyM = true; break; }
            if (!anyM) return false;
        }
        return true;
    }

    {
        std::vector<GapShape> single(1);
        std::vector<int> t1(1, 1);
        std::array<Bits320, 6> bw1; std::array<int, 6> len1;
        for (int j = 0; j < nS; ++j) {
            single[0] = stoneShapes[j];
            inflateStr320(single, t1, bw1, len1);
            bool anyM1 = false;
            for (const auto& m : ms) if (checkMatching320(bw1, len1, p.h + 2, m)) { anyM1 = true; break; }
            if (!anyM1) return false;
        }
    }
    std::array<Bits320, 6> bw; std::array<int, 6> len;
    uint64_t usedEvals = 0;
    for (int mask = 1; mask < (1 << nS); ++mask) {
        std::vector<GapShape> chain;
        bool valid = true;
        for (int i = 0; i < nS; ++i) if (mask & (1 << i)) {
            if (!chain.empty() && !leGS(chain.back(), stoneShapes[i])) { valid = false; break; }
            chain.push_back(stoneShapes[i]);
        }
        if (!valid) continue;
        int k = int(chain.size());
        std::vector<int> caps(k);
        int sumCap = 0;
        for (int j = 0; j < k; ++j) {
            caps[j] = tightKOfShape(chain[j]);
            sumCap += caps[j];
        }
        if (p.h + 2 * sumCap > 316) return false;
        if (k >= 2) {
            std::vector<int> tall1(k, 1);
            inflateStr320(chain, tall1, bw, len);
            bool anyMAll = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * k, m)) { anyMAll = true; break; }
            if (!anyMAll) return false;
        }
        uint64_t total = 1;
        for (int j = 0; j < k; ++j) {
            if (total > UINT64_MAX / uint64_t(caps[j])) return false;
            total *= uint64_t(caps[j]);
        }
        if (maxBoxEvals > 0 && (total > maxBoxEvals || usedEvals + total > maxBoxEvals)) return false;
        usedEvals += total;
        std::vector<int> t(k, 1);
        bool uniformPass = false;
        for (const auto& m : validBase) {
            bool ok = true;
            for (uint64_t code = 0; code < total; ++code) {
                uint64_t tmp = code; int sumT = 0;
                for (int j = 0; j < k; ++j) {
                    uint64_t rdx = uint64_t(caps[j]);
                    t[j] = 1 + int(tmp % rdx);
                    tmp /= rdx;
                    sumT += t[j];
                }
                inflateStr320(chain, t, bw, len);
                if (!checkMatching320(bw, len, p.h + 2 * sumT, m)) { ok = false; break; }
            }
            if (ok) { uniformPass = true; break; }
        }
        if (uniformPass) continue;
        for (uint64_t code = 0; code < total; ++code) {
            uint64_t tmp = code; int sumT = 0;
            for (int j = 0; j < k; ++j) {
                uint64_t rdx = uint64_t(caps[j]);
                t[j] = 1 + int(tmp % rdx);
                tmp /= rdx;
                sumT += t[j];
            }
            inflateStr320(chain, t, bw, len);
            bool anyM = false;
            for (const auto& m : ms) if (checkMatching320(bw, len, p.h + 2 * sumT, m)) { anyM = true; break; }
            if (!anyM) return false;
        }
    }
    return true;
}

static inline bool pairLeafOptPrecheckFP(const FP& p) {
    if (p.h > 20) return true;
    int S = p.h + 1;
    uint32_t maskH = low32(p.h);
    uint32_t oddMask = 0xAAAAAAAAu & maskH;
    U wOpt = 0;
    for (int c = 0; c < 6; ++c) {
        int n = int(p.len[c]);
        uint32_t lowN = low32(n);
        uint32_t wStones = lowN ^ (p.bw[c] & lowN);
        uint32_t upperV = (maskH ^ low32(n + (n & 1))) & oddMask;
        uint32_t crossCell = ((n < p.h) && (n & 1)) ? (1u << n) : 0u;
        wOpt |= U(wStones | upperV | crossCell) << (c * S);
    }
    return hasFour(wOpt, p.h);
}
static bool pairLeafFullConeFP(const FP& p, uint64_t maxBoxEvals = 2048) {
    if ((p.h & 1) || fullFP(p) || !pairLeafOptPrecheckFP(p) || !pairLeafFP(p)) return false;
    return pairLeafStrFullConeH16(fpToStrPos(p), maxBoxEvals);
}
struct SWTableStore {
    std::unordered_set<Key, KeyHash> certTB, certTW;
    std::unordered_map<Key, std::string, KeyHash> srcTB, srcTW;

    static std::string baseName(const std::string& p) {
        size_t s = p.find_last_of("/\\");
        return (s == std::string::npos) ? p : p.substr(s + 1);
    }

    bool loadAndVerify(const std::string& fn, bool requireComparableH16) {
        std::ifstream f(fn);
        if (!f) { std::cerr << "[SW-Table] Cannot open " << fn << "\n"; return false; }
        std::string line;
        std::getline(f, line);
        std::unordered_map<std::string, int> TB, TW;
        std::vector<StrPos> tbList, twList;
        std::vector<uint8_t> tbIsLeaf;
        std::vector<int> twRep;
        StrPos root{}; char rside = 'B';

        auto parseSP = [&](const std::vector<std::string>& v, size_t off, StrPos& out) -> bool {
            int h = std::stoi(v[off]);
            if (h < 2 || h > 36) return false;
            out = StrPos{}; out.h = h;
            for (int c = 0; c < 6; ++c) {
                const std::string& s = v[off + 1 + c];
                out.col[c] = (s == ".") ? "" : s;
                if (int(out.col[c].size()) > h) return false;
            }
            return true;
        };

        while (std::getline(f, line)) {
            std::istringstream ss(line);
            std::vector<std::string> v;
            std::string t;
            while (ss >> t) v.push_back(t);
            if (v.empty()) continue;
            if (v[0] == "ROOT") {
                rside = v[1][0];
                if (!parseSP(v, 2, root)) return false;
            } else if (v[0] == "TB" && v.size() >= 9) {
                StrPos p;
                if (!parseSP(v, 1, p)) return false;
                uint8_t lf = (v[8] == "LEAF") ? 1 : 0;
                TB[strKeyCanon(p)] = int(lf);
                tbList.push_back(p);
                tbIsLeaf.push_back(lf);
            } else if (v[0] == "TW" && v.size() >= 10) {
                StrPos p;
                if (!parseSP(v, 1, p)) return false;
                int e = std::stoi(v[9]) - 1;
                TW[strKeyCanon(p)] = e;
                twList.push_back(p);
                twRep.push_back(e);
            }
        }
        std::atomic<long> bad{0};
        if (rside == 'B' ? !TB.count(strKeyCanon(root)) : !TW.count(strKeyCanon(root))) bad.fetch_add(1, std::memory_order_relaxed);
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t i = 0; i < tbList.size(); ++i) {
            if (bad.load(std::memory_order_relaxed) > 0) continue;
            const StrPos& p = tbList[i];
            if (fourOfStrPos(p, 'B') || fourOfStrPos(p, 'W') || fullStrPos(p)) { bad.fetch_add(1, std::memory_order_relaxed); continue; }
            if (tbIsLeaf[i] == 1) {
                if (requireComparableH16) {
                    if (!pairLeafStrFullConeH16(p, 0)) { bad.fetch_add(1, std::memory_order_relaxed); }
                } else {
                    if (!robustPair2StepStr(p, 2)) { bad.fetch_add(1, std::memory_order_relaxed); }
                }
                continue;
            }
            for (int c = 0; c < 6; ++c) if (int(p.col[c].size()) < p.h) {
                std::vector<StrPos> vars;
                variantsColStr(p, c, 'B', vars);
                for (const auto& V : vars) {
                    if (fourOfStrPos(V, 'B') || fullStrPos(V) || TW.find(strKeyCanon(muColStr(V))) == TW.end()) {
                        bad.fetch_add(1, std::memory_order_relaxed); break;
                    }
                }
                if (bad.load(std::memory_order_relaxed) > 0) break;
            }
        }
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t i = 0; i < twList.size(); ++i) {
            if (bad.load(std::memory_order_relaxed) > 0) continue;
            const StrPos& p = twList[i];
            int e = twRep[i];
            if (int(p.col[e].size()) >= p.h) { bad.fetch_add(1, std::memory_order_relaxed); continue; }
            std::vector<StrPos> vars;
            variantsColStr(p, e, 'W', vars);
            for (const auto& A2 : vars) {
                if (fourOfStrPos(A2, 'W')) continue;
                if (fullStrPos(A2) || TB.find(strKeyCanon(muColStr(A2))) == TB.end()) {
                    bad.fetch_add(1, std::memory_order_relaxed); break;
                }
            }
        }
        if (bad.load() > 0) {
            std::cerr << "[SW-Table Gate] Skipped " << fn << " under "
                      << (requireComparableH16 ? "STRICT_FULLCONE_H16" : "ROBUST_2STEP") << "\n";
            return false;
        }
        auto toFP20 = [](const StrPos& sp, FP& out) -> bool {
            if (sp.h > 20) return false;
            out = FP{}; out.h = sp.h;
            for (int c = 0; c < 6; ++c) {
                out.len[c] = uint8_t(sp.col[c].size());
                for (size_t r = 0; r < sp.col[c].size(); ++r) if (sp.col[c][r] == 'B') out.bw[c] |= (1u << r);
            }
            return true;
        };
        std::string bn = baseName(fn);
        size_t insB = 0, insW = 0;
        for (const auto& sp : tbList) { FP fp; if (toFP20(sp, fp)) { Key k = canon(fp); certTB.insert(k); srcTB.emplace(k, bn); ++insB; } }
        for (const auto& sp : twList) { FP fp; if (toFP20(sp, fp)) { Key k = canon(fp); certTW.insert(k); srcTW.emplace(k, bn); ++insW; } }
        std::cerr << "[SW-Table Gate] ACCEPTED " << fn << " (verified TB=" << tbList.size() << ", TW=" << twList.size()
                  << "; indexed H<=20 TB=" << insB << ", TW=" << insW
                  << ", mode=" << (requireComparableH16 ? "STRICT_FULLCONE_H16" : "ROBUST_2STEP") << ")\n";
        return true;
    }
};

static void parallelUniqueKeys(std::vector<Key>& vec) {
    static constexpr int NB = 256;
    int nt = 1;
    #ifdef _OPENMP
    nt = omp_get_max_threads();
    #endif
    std::vector<std::vector<std::vector<Key>>> bins(nt, std::vector<std::vector<Key>>(NB));
    #pragma omp parallel
    {
        int tid = 0;
        #ifdef _OPENMP
        tid = omp_get_thread_num();
        #endif
        for (int b = 0; b < NB; ++b) bins[tid][b].reserve(vec.size() / size_t(nt * NB) + 64);
        #pragma omp for schedule(static)
        for (size_t i = 0; i < vec.size(); ++i) {
            uint64_t h = mix64(vec[i].lo ^ mix64(vec[i].hi + vec[i].h));
            bins[tid][int(h & (NB - 1))].push_back(vec[i]);
        }
    }
    std::vector<Key>().swap(vec);

    std::vector<std::vector<Key>> out_bins(NB);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int b = 0; b < NB; ++b) {
        size_t sz = 0;
        for (int t = 0; t < nt; ++t) sz += bins[t][b].size();
        std::vector<Key> loc;
        loc.reserve(sz);
        for (int t = 0; t < nt; ++t) {
            loc.insert(loc.end(), bins[t][b].begin(), bins[t][b].end());
            std::vector<Key>().swap(bins[t][b]);
        }
        std::sort(loc.begin(), loc.end());
        loc.erase(std::unique(loc.begin(), loc.end()), loc.end());
        out_bins[b] = std::move(loc);
    }
    size_t tot = 0;
    for (int b = 0; b < NB; ++b) tot += out_bins[b].size();
    vec.reserve(tot);
    for (int b = 0; b < NB; ++b) {
        vec.insert(vec.end(), out_bins[b].begin(), out_bins[b].end());
        std::vector<Key>().swap(out_bins[b]);
    }
    std::sort(vec.begin(), vec.end());
}

static inline long findSortedKey(const std::vector<Key>& bank, const Key& k) {
    size_t lo = 0, hi = bank.size();
    while (lo < hi) {
        size_t md = (lo + hi) >> 1;
        if (bank[md] < k) lo = md + 1;
        else hi = md;
    }
    return (lo < bank.size() && bank[lo] == k) ? long(lo) : -1L;
}

static U unhex(const char* s, size_t len) {
    U u = 0;
    for (size_t i = 0; i < len; ++i) {
        char c = s[i];
        unsigned d = (c >= '0' && c <= '9') ? unsigned(c - '0')
                   : (c >= 'a' && c <= 'f') ? unsigned(c - 'a' + 10)
                   : (c >= 'A' && c <= 'F') ? unsigned(c - 'A' + 10) : 32u;
        if (d < 16) u = (u << 4) | d;
    }
    return u;
}

static inline FP fromMasks(int h, U cb, U m) {
    FP p; p.h = h;
    int S = h + 1;
    uint32_t mask = low32(h);
    for (int c = 0; c < 6; ++c) {
        uint32_t o = uint32_t((m >> (c * S)) & mask);
        uint32_t b = uint32_t((cb >> (c * S)) & mask);
        p.len[c] = uint8_t(__builtin_popcount(o));
        p.bw[c] = b;
    }
    return p;
}

static inline FP fromMoves(int h, const std::string& mv) {
    FP p; p.h = h;
    for (size_t i = 0; i < mv.size(); ++i) p = addChip(p, mv[i] - '1', (i % 2) == 0);
    return p;
}

static std::string formatFP(const FP& p) {
    std::ostringstream os;
    os << p.h;
    for (int c = 0; c < 6; ++c) {
        os << " ";
        if (p.len[c] == 0) os << ".";
        else for (int r = 0; r < p.len[c]; ++r) os << (((p.bw[c] >> r) & 1u) ? 'B' : 'W');
    }
    return os.str();
}


static FP stretchOneColCutFP(const FP& p, const std::array<int, 6>& k) {
    FP r; r.h = p.h + 2;
    for (int c = 0; c < 6; ++c) {
        int a = k[c];
        int n = int(p.len[c]);
        if (a >= n + 1) {
            r.len[c] = p.len[c];
            r.bw[c] = p.bw[c];
        } else {
            uint32_t x = p.bw[c];
            uint32_t ins = (((x >> (a - 2)) & 1u) << a) | (((x >> (a - 1)) & 1u) << (a + 1));
            r.bw[c] = (x & low32(a)) | ins | ((x >> a) << (a + 2));
            r.len[c] = uint8_t(n + 2);
        }
    }
    return r;
}

static bool isAllowedRankFP(const FP& p, const std::array<int, 6>& k) {
    SOptFast O[6][24];
    int nO[6];
    int pick[6];
    for (int c = 0; c < 6; ++c) {
        nO[c] = stretchOptionsFast(p.len[c], p.bw[c], p.h, O[c]);
        int found = -1;
        for (int i = 0; i < nO[c]; ++i) {
            if (O[c][i].L == k[c] && sepOK(O[c][i].L, O[c][i].U, 0)) {
                if (O[c][i].isStone) {
                    // Check Lean's stone requirement: L >= 2 && L < top && read L != read (L - 1)
                    int l = O[c][i].L;
                    if (l >= 2 && l <= int(p.len[c]) && cvalCol(p.len[c], p.bw[c], l) != cvalCol(p.len[c], p.bw[c], l - 1)) {
                        found = i; break;
                    }
                } else {
                    if (int(O[c][i].L) == int(p.len[c]) + 2 && int(O[c][i].U) == p.h + 1) {
                        found = i; break;
                    }
                }
            }
        }
        if (found < 0) return false;
        pick[c] = found;
    }
    for (int i = 0; i < 6; ++i) {
        for (int j = std::max(0, i - 3); j < i; ++j) {
            if (!sepOK(O[i][pick[i]].L, O[j][pick[j]].U, i - j) ||
                !sepOK(O[j][pick[j]].L, O[i][pick[i]].U, i - j)) return false;
        }
    }
    return true;
}

static void findLeanAllowedRank(const FP& nextP, const FP& curP, std::array<int, 6>& outK) {
    SOptFast O[6][24];
    int nO[6];
    for (int c = 0; c < 6; ++c) nO[c] = stretchOptionsFast(nextP.len[c], nextP.bw[c], nextP.h, O[c]);
    int pick[6];
    bool found = false;
    auto rec = [&](auto& self, int c) -> void {
        if (found) return;
        if (c == 6) {
            std::array<int, 6> k{};
            for (int i = 0; i < 6; ++i) k[i] = O[i][pick[i]].L;
            if (isAllowedRankFP(nextP, k)) { outK = k; found = true; }
            return;
        }
        for (int i = 0; i < nO[c]; ++i) {
            const auto& o = O[c][i];
            if (o.len != curP.len[c] || o.bw != curP.bw[c]) continue;
            if (!sepOK(o.L, o.U, 0)) continue;
            bool ok = true;
            for (int c2 = std::max(0, c - 3); c2 < c; ++c2) {
                const auto& o2 = O[c2][pick[c2]];
                if (!sepOK(o.L, o2.U, c - c2) || !sepOK(o2.L, o.U, c - c2)) { ok = false; break; }
            }
            if (ok) { pick[c] = i; self(self, c + 1); }
        }
    };
    rec(rec, 0);
    if (!found) fail("findLeanAllowedRank failed to find valid Lean SW.Allowed rank");
}

static void muGWithWitness(FP q, FP& outReduced, bool& outMir, std::vector<int>& outRS) {
    std::vector<int> rev;
    while (true) {
        uint32_t m = landmarksMask(q);
        int a = __builtin_ctz(m);
        m &= m - 1;
        bool shrunk = false;
        while (m) {
            int b = __builtin_ctz(m);
            if (b - a >= 8) {
                int r = a + 3;
                for (int c = 0; c < 6; ++c) if (q.len[c] > r) {
                    uint32_t x = q.bw[c];
                    q.bw[c] = (x & low32(r)) | ((x >> (r + 2)) << r);
                    q.len[c] = uint8_t(q.len[c] - 2);
                }
                q.h -= 2;
                rev.push_back(r);
                shrunk = true;
                break;
            }
            a = b;
            m &= m - 1;
        }
        if (!shrunk) break;
    }
    outRS.assign(rev.rbegin(), rev.rend());
    Key kc = canon(q, &outMir);
    outReduced = posOf(kc);
    // Self-verify forward G-stretches
    FP chk = outMir ? mirrorFP(outReduced) : outReduced;
    if (!(chk == q)) fail("muGWithWitness reduced mismatch");
    FP cur = chk;
    for (int r : outRS) {
        if (!isClearG(cur, landmarksMask(cur), r)) fail("muGWithWitness non-clear cut");
        cur = stretchAtG(cur, r);
    }
}

static void muColWithWitness(FP q, FP& outReduced, bool& outMir, std::vector<std::array<int, 6>>& outKs) {
    std::vector<std::array<int, 6>> rev;
    FP orig = q;
    FP next;
    while (colCompressOnceFast(q, next)) {
        std::array<int, 6> k{};
        findLeanAllowedRank(next, q, k);
        if (!(stretchOneColCutFP(next, k) == q)) fail("muColWithWitness stretch mismatch");
        rev.push_back(k);
        q = next;
    }
    outKs.assign(rev.rbegin(), rev.rend());
    Key kc = canon(q, &outMir);
    outReduced = posOf(kc);
    FP cur = outMir ? mirrorFP(outReduced) : outReduced;
    for (const auto& k : outKs) {
        if (!isAllowedRankFP(cur, k)) fail("muColWithWitness non-allowed cut");
        cur = stretchOneColCutFP(cur, k);
    }
    if (!(cur == orig)) fail("muColWithWitness full replay mismatch");
}

struct SettledGStore {
    std::vector<uint8_t> bPaired;
    std::vector<Key> twKeys;
    std::vector<int8_t> wBestCol;
};

static void computeSettledG(
    const std::vector<Key>& bankG,
    const SWTableStore& swStore,
    const std::unordered_set<Key, KeyHash>& certExtGB,
    bool guardedMode,
    bool usePairLeaf,
    std::vector<uint8_t>& settledGB,
    SettledGStore& store
) {
    (void)guardedMode;
    auto t0 = std::chrono::steady_clock::now();
    size_t nB = bankG.size();
    settledGB.assign(nB, 1);
    std::vector<uint8_t> bPaired(nB, 0), bDeg(nB, 0);

    int nt = 1;
    #ifdef _OPENMP
    nt = omp_get_max_threads();
    #endif
    std::vector<std::vector<Key>> tlsTW(nt);

    #pragma omp parallel
    {
        int tid = 0;
        #ifdef _OPENMP
        tid = omp_get_thread_num();
        #endif
        tlsTW[tid].reserve((nB / size_t(nt) + 1024) * 4);
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < nB; ++i) {
            FP p = posOf(bankG[i]);
            Key kp = canon(p);
            if (swStore.certTB.count(kp) || certExtGB.count(kp) || (usePairLeaf && pairLeafFullConeFP(p))) {
                bPaired[i] = 1;
                continue;
            }
            FP V1[2];
            for (int c = 0; c < 6; ++c) if (p.len[c] < p.h) {
                int nv = variantsG(p, c, 'B', V1);
                for (int k = 0; k < nv; ++k) {
                    if (fourOf(V1[k], 'B') || fullFP(V1[k])) { settledGB[i] = 0; continue; }
                    tlsTW[tid].push_back(canon(muG(V1[k])));
                }
            }
        }
    }

    std::vector<Key> twKeys;
    size_t rawW = 0;
    for (int t = 0; t < nt; ++t) rawW += tlsTW[t].size();
    twKeys.reserve(rawW);
    for (int t = 0; t < nt; ++t) {
        twKeys.insert(twKeys.end(), tlsTW[t].begin(), tlsTW[t].end());
        std::vector<Key>().swap(tlsTW[t]);
    }
    parallelUniqueKeys(twKeys);
    size_t nW = twKeys.size();

    std::vector<Id> bEdges(nB * 12, NIL);
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t i = 0; i < nB; ++i) {
        if (!settledGB[i] || bPaired[i]) continue;
        FP p = posOf(bankG[i]);
        FP V1[2];
        uint8_t deg = 0;
        for (int c = 0; c < 6; ++c) if (p.len[c] < p.h) {
            int nv = variantsG(p, c, 'B', V1);
            for (int k = 0; k < nv; ++k) {
                long iw = findSortedKey(twKeys, canon(muG(V1[k])));
                if (iw >= 0) bEdges[i * 12 + deg++] = Id(iw);
                else settledGB[i] = 0;
            }
        }
        bDeg[i] = deg;
    }

    std::vector<uint8_t> wValidMask(nW, 0);
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t j = 0; j < nW; ++j) {
        FP p = posOf(twKeys[j]);
        FP V2[2];
        uint8_t vm = 0;
        for (int d = 0; d < 6; ++d) if (p.len[d] < p.h) {
            int nv = variantsG(p, d, 'W', V2);
            bool ok = true;
            for (int k = 0; k < nv; ++k) {
                if (fourOf(V2[k], 'W')) continue;
                if (fullFP(V2[k])) { ok = false; break; }
                Key kvraw = canon(V2[k]);
                if (swStore.certTB.count(kvraw) || certExtGB.count(kvraw)) continue;
                if (usePairLeaf && pairLeafFullConeFP(V2[k])) continue;
                if (findSortedKey(bankG, canon(muG(V2[k]))) < 0) { ok = false; break; }
            }
            if (ok) vm |= uint8_t(1u << d);
        }
        wValidMask[j] = vm;
    }

    std::vector<uint32_t> wSlotStart(nW + 1, 0);
    for (size_t j = 0; j < nW; ++j) wSlotStart[j + 1] = wSlotStart[j] + unsigned(__builtin_popcount(wValidMask[j]));
    std::vector<Id> wDeps(size_t(wSlotStart[nW]) * 2, NIL);

    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t j = 0; j < nW; ++j) {
        uint8_t vm = wValidMask[j];
        if (!vm) continue;
        FP p = posOf(twKeys[j]);
        FP V2[2];
        uint32_t slot = wSlotStart[j];
        for (int d = 0; d < 6; ++d) if ((vm >> d) & 1u) {
            int nv = variantsG(p, d, 'W', V2);
            for (int k = 0; k < nv; ++k) {
                if (fourOf(V2[k], 'W')) continue;
                Key kvraw = canon(V2[k]);
                if (swStore.certTB.count(kvraw) || certExtGB.count(kvraw)) continue;
                if (usePairLeaf && pairLeafFullConeFP(V2[k])) continue;
                long ib = findSortedKey(bankG, canon(muG(V2[k])));
                wDeps[2 * size_t(slot) + k] = (ib >= 0) ? Id(ib) : NIL;
            }
            ++slot;
        }
    }

    std::vector<uint8_t> wAlive(nW, 0);
    for (size_t j = 0; j < nW; ++j) wAlive[j] = (wValidMask[j] != 0) ? 1 : 0;

    bool changed = true;
    int sweeps = 0;
    while (changed) {
        changed = false; ++sweeps;
        #pragma omp parallel for schedule(static) reduction(|:changed)
        for (size_t j = 0; j < nW; ++j) if (wAlive[j]) {
            bool ok = false;
            for (uint32_t s = wSlotStart[j]; s < wSlotStart[j + 1]; ++s) {
                Id a = wDeps[2 * size_t(s)], b = wDeps[2 * size_t(s) + 1];
                if ((a == NIL || settledGB[a]) && (b == NIL || settledGB[b])) { ok = true; break; }
            }
            if (!ok) { wAlive[j] = 0; changed = true; }
        }
        #pragma omp parallel for schedule(static) reduction(|:changed)
        for (size_t i = 0; i < nB; ++i) if (settledGB[i] && !bPaired[i]) {
            uint8_t deg = bDeg[i];
            for (uint8_t k = 0; k < deg; ++k) {
                if (!wAlive[bEdges[i * 12 + k]]) { settledGB[i] = 0; changed = true; break; }
            }
        }
    }
    std::vector<int8_t> wBestCol(nW, -1);
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t j = 0; j < nW; ++j) if (wAlive[j]) {
        uint8_t vm = wValidMask[j];
        uint32_t slot = wSlotStart[j];
        for (int d = 0; d < 6; ++d) if ((vm >> d) & 1u) {
            Id a = wDeps[2 * size_t(slot)], b = wDeps[2 * size_t(slot) + 1];
            if ((a == NIL || settledGB[a]) && (b == NIL || settledGB[b])) {
                wBestCol[j] = int8_t(d);
                break;
            }
            ++slot;
        }
        if (wBestCol[j] < 0) fail("wAlive without valid wBestCol");
    }
    store.bPaired = std::move(bPaired);
    store.twKeys = std::move(twKeys);
    store.wBestCol = std::move(wBestCol);

    size_t surv = 0;
    for (uint8_t x : settledGB) surv += x;
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cerr << "[Pre-Settle G] Certified Settled_G_B = " << surv << " / " << nB
              << " (" << (nB ? 100.0 * surv / nB : 0.0) << "%), sweeps=" << sweeps
              << " (" << dt << "s)\n";
}

struct TypedKey {
    Key k;
    uint8_t m = 0;
    bool operator==(const TypedKey& o) const { return m == o.m && k == o.k; }
};
struct TypedKeyHash {
    size_t operator()(const TypedKey& v) const {
        return size_t(mix64(v.k.lo ^ mix64(v.k.hi + (uint64_t(v.k.h) << 4) + v.m)));
    }
};

enum EndKind : uint8_t {
    NODE = 0,
    NO_BANK = 1,
    NODE_CAP = 2,
    WHITE_FOUR = 3,
    CLAIM = 4,
    PLAIN_PAIR = 5,
    BLACK_FOUR = 6,
    DRAW = 7,
    SETTLED_G = 8,
    GUARDED_PAIR = 9,
    CERTIFIED_LOCAL_W = 10,
    PAIR_LEAF = 11,
    SW_TABLE_CERT = 12,
    LOCAL_C_CLOSURE = 13,
    LOCAL_G_CLOSURE = 14
};
static const char* END_NAMES[] = {
    "NODE", "NO_BANK", "NODE_CAP", "WHITE_FOUR", "CLAIM",
    "PLAIN_PAIR", "BLACK_FOUR", "DRAW", "SETTLED_G", "GUARDED_PAIR", "CERTIFIED_LOCAL_W",
    "PAIR_LEAF", "SW_TABLE_CERT", "LOCAL_C_CLOSURE", "LOCAL_G_CLOSURE"
};

static inline bool isUnconditionalWin(EndKind e) {
    return e == WHITE_FOUR || e == CLAIM || e == PLAIN_PAIR || e == SETTLED_G ||
           e == GUARDED_PAIR || e == CERTIFIED_LOCAL_W || e == PAIR_LEAF ||
           e == SW_TABLE_CERT || e == LOCAL_C_CLOSURE;
}

static Key localWKey(int h, std::array<const char*, 6> cols) {
    FP p; p.h = h;
    for (int c = 0; c < 6; ++c) {
        for (const char* s = cols[c]; *s; ++s) p = addChip(p, c, *s == 'B');
    }
    return canon(p);
}

static bool localWCertified(const Key& k) {
    if (k.h != 12 && k.h != 14) return false;
    static const std::array<Key, 3> certs = {
        localWKey(12, {"BW", "", "BBWBWBW", "W", "BW", "B"}),
        localWKey(12, {"BB", "BW", "WW", "BBWBWBW", "", "BW"}),
        localWKey(14, {"BBWBWBWBWBW", "", "", "WW", "BWBWB", "BBWBWBWBW"})
    };
    return std::find(certs.begin(), certs.end(), k) != certs.end();
}

static bool stem14LocalWCertified(const Key& k) {
    if (k.h != 12 && k.h != 14) return false;
    static const std::array<Key, 10> certs = {
        localWKey(12, {"BBWBWBWBW", "", "", "WW", "BWB", "BBWBWBW"}),
        localWKey(12, {"BBWBWBWBW", "", "", "WW", "BWBWB", "BBWBWBW"}),
        localWKey(14, {"BBWBWBWBWBW", "", "", "WW", "BWBWBW", "BBWBWBWB"}),
        localWKey(14, {"BBWBWBWBWBW", "", "", "WW", "BWBW", "BBWBWBWB"}),
        localWKey(12, {"BBWBWBWBW", "", "", "WW", "BWBW", "BBWBWBWB"}),
        localWKey(12, {"BBWBWBWBWB", "", "", "WW", "BWBW", "BBWBWBW"}),
        localWKey(12, {"BBWBWBWBW", "B", "", "WW", "BWBW", "BBWBWBW"}),
        localWKey(12, {"BBWBWBWBW", "", "B", "WW", "BWBW", "BBWBWBW"}),
        localWKey(12, {"BBWBWBWBW", "B", "", "WW", "BW", "BBWBWBW"}),
        localWKey(14, {"BBWBWBWBWBW", "", "", "WW", "BWBWB", "BBWBWBWBW"})
    };
    return std::find(certs.begin(), certs.end(), k) != certs.end();
}

static bool traceLocalWCertified(const Key& k) {
    if (k.h != 8 && k.h != 10 && k.h != 12) return false;
    static const std::array<Key, 9> keys = {
        localWKey(12, {"BBWBWBWBWBWB", "", "", "WWBWW", "BWBWBWB", "BBWBWBWBWBW"}),
        localWKey(8,  {"B", "", "W", "BW", "BWB", ""}),
        localWKey(10, {"B", "", "W", "BW", "BWBWB", ""}),
        localWKey(8,  {"BB", "", "W", "BW", "BW", ""}),
        localWKey(8,  {"B", "B", "W", "BW", "BW", ""}),
        localWKey(8,  {"B", "", "W", "BW", "BW", "B"}),
        localWKey(10, {"BB", "", "W", "BW", "BWBW", ""}),
        localWKey(10, {"B", "B", "W", "BW", "BWBW", ""}),
        localWKey(10, {"B", "", "W", "BW", "BWBW", "B"})
    };
    return std::find(keys.begin(), keys.end(), k) != keys.end();
}

static bool upstreamLocalW(const Key& k, bool c) {
    static const std::array<Key, 4> C = {
        localWKey(8,  {"B", "", "W", "BWB", "BW", ""}),
        localWKey(10, {"B", "", "W", "BWB", "BWBW", ""}),
        localWKey(8,  {"B", "", "WB", "BW", "BW", ""}),
        localWKey(10, {"B", "", "WB", "BW", "BWBW", ""})
    };
    static const Key G = localWKey(8, {"B", "", "W", "BW", "B", ""});
    return c ? (std::find(C.begin(), C.end(), k) != C.end()) : (G == k);
}

// Exact 13 C-representatives certified by GPT's C4W6_34_Junction_B6_and_Partial_Arms_20261125.zip
static bool junction34B6PartialCertified(const Key& k, bool w, bool c) {
    if (!c || k.h != 8) return false;
    if (w) {
        static const std::array<Key, 12> CW = {
            localWKey(8, {"B", "", "BW", "W", "", "B"}),     // op34_upB8_m6 (entire B6 arm!)
            localWKey(8, {"BB", "B", "W", "BWW", "", ""}),   // arm=1, bc=2
            localWKey(8, {"BB", "", "WB", "BWW", "", ""}),   // arm=1, bc=3
            localWKey(8, {"BB", "", "W", "BWW", "B", ""}),   // arm=1, bc=5
            localWKey(8, {"BB", "", "W", "BWW", "", "B"}),   // arm=1, bc=6
            localWKey(8, {"B", "BWB", "W", "BW", "", ""}),   // arm=2, bc=2
            localWKey(8, {"B", "BW", "W", "BW", "B", ""}),   // arm=2, bc=5
            localWKey(8, {"B", "BW", "W", "BW", "", "B"}),   // arm=2, bc=6
            localWKey(8, {"BB", "", "WBW", "BW", "", ""}),   // arm=3, bc=1
            localWKey(8, {"B", "B", "WBW", "BW", "", ""}),   // arm=3, bc=2
            localWKey(8, {"B", "", "WBW", "BW", "B", ""}),   // arm=3, bc=5
            localWKey(8, {"B", "", "WBW", "BW", "", "B"})    // arm=3, bc=6
        };
        return std::find(CW.begin(), CW.end(), k) != CW.end();
    } else {
        static const Key CB = localWKey(8, {"BW", "B", "WW", "BWB", "", ""}); // arm=4, bc=2, afterW=1
        return k == CB;
    }
}

struct Req { Id a, b; uint8_t move, variant; };
struct Reply { Id lo, hi; uint8_t move; };
struct Vtx { TypedKey key; Id lo = 0, hi = 0; EndKind end = NODE; };

struct LocalCBInfo { bool isLeafC = false; bool isCToG = false; Key gKey{}; };
struct LocalCWInfo { bool isImmLeaf = false; int bestCol = -1; };
struct LocalCEntry {
    std::unordered_map<Key, LocalCBInfo, KeyHash> bNodes;
    std::unordered_map<Key, LocalCWInfo, KeyHash> wNodes;
};
struct LocalGBInfo { bool isLeafG = false; Key cKey{}; };
struct LocalGWInfo { bool isImmLeaf = false; int bestCol = -1; };
struct LocalGEntry {
    std::unordered_map<Key, LocalGBInfo, KeyHash> bNodes;
    std::unordered_map<Key, LocalGWInfo, KeyHash> wNodes;
};
static inline bool isStrictWinKind(EndKind e) {
    return e == WHITE_FOUR || e == SW_TABLE_CERT || e == CERTIFIED_LOCAL_W || e == PAIR_LEAF;
}

struct HybridRunner {
    const std::vector<Key>& bankG;
    const std::vector<Key>& bankC;
    const std::vector<uint8_t>& settledGB;
    const SettledGStore& settledStore;
    const SWTableStore& swStore;
    std::unordered_set<Key, KeyHash> certExtGB, certExtGW;
    bool usePreSettleG = true;
    bool guardedProved = false;
    bool comparableH16 = false;
    bool usePairLeaf = false;
    bool robustPairLeaf2Step = false;
    bool threeLocalW = false, stem14LocalW = false, traceLocalW = false, upstreamLocal = false, junction34Cert = false;
    bool hybridMode = true;
    bool onlinePairLeaf = false;
    bool claimC = true;
    bool pairC = true;
    bool diagonalGate = true;
    bool pruneWinW = true;
    int localCDepth = 0;
    size_t localCCap = 12000;
    size_t cap = 60000000;

    std::vector<Vtx> vs;
    std::vector<Reply> reps;
    std::vector<Req> reqs;
    std::unordered_map<TypedKey, Id, TypedKeyHash> ids;
    mutable std::unordered_map<Key, size_t, KeyHash> localCMemo;
    mutable std::vector<LocalCEntry> localCStore;
    mutable std::unordered_map<Key, size_t, KeyHash> localGMemo;
    mutable std::vector<LocalGEntry> localGStore;
    size_t aliasesGtoC = 0, aliasesCtoG = 0, shortCircuitSettledG = 0, wOneStepWins = 0, localCRescued = 0;

    HybridRunner(
        const std::vector<Key>& bg,
        const std::vector<Key>& bc,
        const std::vector<uint8_t>& sg,
        const SettledGStore& sgs,
        const SWTableStore& sw
    ) : bankG(bg), bankC(bc), settledGB(sg), settledStore(sgs), swStore(sw) {}

    std::string label(const TypedKey& tk) const {
        FP p = posOf(tk.k);
        std::string s;
        s += (tk.m & 2) ? 'C' : 'G';
        s += ' ';
        s += (tk.m & 1) ? 'W' : 'B';
        s += ' ';
        s += formatFP(p);
        return s;
    }

    EndKind evalStrictLeaf(const FP& p, bool w, bool c, const Key& kc, std::string& srcOut) const {
        srcOut.clear();
        if (fourOf(p, 'W')) return WHITE_FOUR;
        if (fourOf(p, 'B')) return BLACK_FOUR;
        if (fullFP(p)) return DRAW;
        if (w && swStore.certTW.count(kc)) {
            auto it = swStore.srcTW.find(kc);
            if (it != swStore.srcTW.end()) srcOut = it->second;
            return SW_TABLE_CERT;
        }
        if (!w && swStore.certTB.count(kc)) {
            auto it = swStore.srcTB.find(kc);
            if (it != swStore.srcTB.end()) srcOut = it->second;
            return SW_TABLE_CERT;
        }
        if (!c && (w ? certExtGW.count(kc) : certExtGB.count(kc))) { srcOut = "certExt"; return CERTIFIED_LOCAL_W; }
        if (!w && usePairLeaf && pairLeafStrFullConeH16(fpToStrPos(p), 0)) return PAIR_LEAF;
        return NODE;
    }

    EndKind evalTerm(const FP& p, bool w, bool c, const Key& kCanon) const {
        if (fourOf(p, 'W')) return WHITE_FOUR;
        if (fourOf(p, 'B')) return BLACK_FOUR;
        if (fullFP(p)) return DRAW;
        if (w && swStore.certTW.count(kCanon)) return SW_TABLE_CERT;
        if (!w && swStore.certTB.count(kCanon)) return SW_TABLE_CERT;
        if (threeLocalW && w && c && localWCertified(kCanon)) return CERTIFIED_LOCAL_W;
        if (stem14LocalW && w && c && stem14LocalWCertified(kCanon)) return CERTIFIED_LOCAL_W;
        if (traceLocalW && w && c && traceLocalWCertified(kCanon)) return CERTIFIED_LOCAL_W;
        if (upstreamLocal && w && upstreamLocalW(kCanon, c)) return CERTIFIED_LOCAL_W;
        if (junction34Cert && junction34B6PartialCertified(kCanon, w, c)) return CERTIFIED_LOCAL_W;
        if (!c && (w ? certExtGW.count(kCanon) : certExtGB.count(kCanon))) return CERTIFIED_LOCAL_W;

        if (!w) {
            if (!c && usePreSettleG) {
                long idx = findSortedKey(bankG, kCanon);
                if (idx >= 0 && settledGB[size_t(idx)]) return SETTLED_G;
            }
            if ((!c || pairC) && plainPair(p)) return PLAIN_PAIR;
            if (guardedProved) {
                if (!c && guardedPairG(p, true)) return GUARDED_PAIR;
                if (c && pairC) {
                    if (guardedPairC_Proved(p)) return GUARDED_PAIR;
                    if (comparableH16 && guardedPairC_ComparableH16(p)) return GUARDED_PAIR;
                }
            }
            if (!c) {
                if (zceAny(p)) return CLAIM;
                if (onlinePairLeaf && usePairLeaf && pairLeafFullConeFP(p, 2048)) return PAIR_LEAF;
            } else {
                if (claimC) {
                    if (rigorousClaimC(p)) return CLAIM;
                    if (comparableH16 && claimC_ComparableH16(p)) return CLAIM;
                }
                if (usePairLeaf) {
                    if (onlinePairLeaf && comparableH16 && pairLeafFullConeFP(p, 2048)) return PAIR_LEAF;
                    if (robustPairLeaf2Step && robustPair2StepFP(p)) return PAIR_LEAF;
                }
            }
        }
        return NODE;
    }

    bool safeCtoGGate(const FP& q) const {
        std::vector<FP> check;
        admissibleCutsFast(q, check);
        if (check.empty()) return true;
        SOptFast O[6][24];
        for (int c = 0; c < 6; ++c) {
            int nO = stretchOptionsFast(q.len[c], q.bw[c], q.h, O[c]);
            for (int i = 0; i < nO; ++i) {
                if (O[c][i].isStone && sepOK(O[c][i].L, O[c][i].U, 0)) {
                    int l = O[c][i].L;
                    if (l >= 2 && l <= int(q.len[c]) &&
                        cvalCol(q.len[c], q.bw[c], l) != cvalCol(q.len[c], q.bw[c], l - 1)) {
                        return false;
                    }
                }
            }
        }
        uint32_t lm = landmarksMask(q);
        int maxL = 0;
        for (int c = 0; c < 6; ++c) maxL = std::max(maxL, int(q.len[c]));
        for (int r = std::max(3, maxL); r <= q.h - 3; ++r) {
            if (isClearG(q, lm, r)) return true;
        }
        return false;
    }

    // Bounded local C-mode coinductive search on NO_BANK C-B leaves (verified via exact greatest fixpoint!)
    bool tryLocalCClosure(const FP& rootB, const Key& kCanon) {
        struct ScopedOPL { bool& r; bool prev; ScopedOPL(bool& x) : r(x), prev(x) { r = true; } ~ScopedOPL() { r = prev; } } _guard(onlinePairLeaf);
        if (localCDepth <= 0 || rootB.h > 20) return false;
        auto mit = localCMemo.find(kCanon);
        if (mit != localCMemo.end()) return mit->second != SIZE_MAX;

        struct LB { bool leaf = false, leafC = false, leafG = false, comp = false; Key gKey{}; std::vector<Key> succ; };
        struct LW { bool immLeaf = false; std::vector<std::pair<int, std::vector<Key>>> rep; };
        std::unordered_map<Key, LB, KeyHash> locB;
        std::unordered_map<Key, LW, KeyHash> locW;
        std::unordered_map<Key, int, KeyHash> fB, fW, stkB, stkW;
        int sp = 0;
        size_t calls = 0;
        static constexpr int INF = 1 << 28;

        auto winBKind = [&](const FP& q, const Key& kq, bool& outC, bool& outG, Key& outGKey) -> bool {
            outC = false; outG = false;
            std::string tmpS;
            if (isStrictWinKind(evalStrictLeaf(q, false, true, kq, tmpS))) { outC = true; return true; }
            if (hybridMode && safeCtoGGate(q)) {
                FP gq = muG(q);
                Key kg = canon(gq);
                bool okSG = false;
                if (usePreSettleG && !settledGB.empty()) {
                    long isg = findSortedKey(bankG, kg);
                    okSG = (isg >= 0 && settledGB[size_t(isg)]);
                }
                if (isStrictWinKind(evalStrictLeaf(posOf(kg), false, false, kg, tmpS)) || okSG) {
                    outG = true; outGKey = kg; return true;
                }
            }
            return false;
        };
        auto isWinB = [&](const FP& q, const Key& kq) -> bool {
            bool c0, g0; Key kg0;
            return winBKind(q, kq, c0, g0, kg0);
        };

        std::function<std::pair<bool, int>(const FP&, int)> dfsB;
        std::function<std::pair<bool, int>(const FP&, int)> dfsW;

        dfsB = [&](const FP& A0, int d) -> std::pair<bool, int> {
            Key kA = canon(A0);
            FP A = posOf(kA);
            if (++calls > localCCap || A.h > 20) return {false, INF};
            if (fourOf(A, 'B') || fullFP(A)) { fB[kA] = INF; return {false, INF}; }
            {
                bool wc, wg; Key wkg;
                if (winBKind(A, kA, wc, wg, wkg)) {
                    auto& g = locB[kA];
                    g.leaf = true; g.leafC = wc; g.leafG = wg; g.gKey = wkg;
                    return {true, INF};
                }
            }
            auto os = stkB.find(kA);
            if (os != stkB.end()) return {true, os->second};
            auto fm = fB.find(kA);
            if (fm != fB.end() && fm->second >= d) return {false, INF};
            if (d <= 0) { fB[kA] = std::max(fB.count(kA) ? fB[kA] : -1, d); return {false, INF}; }

            int me = sp++;
            stkB[kA] = me;
            bool ok = true;
            int low = INF;
            std::vector<Key> kids;
            static const int ord[6] = {2, 3, 1, 4, 0, 5};
            for (int c : ord) if (A.len[c] < A.h) {
                std::vector<FP> vars;
                variantsColFast(A, c, 'B', vars);
                for (const auto& V : vars) {
                    if (fourOf(V, 'B') || fullFP(V) || V.h > 20) { ok = false; break; }
                    FP W = muCol(V);
                    auto [rok, rlow] = dfsW(W, d);
                    if (!rok) { ok = false; break; }
                    low = std::min(low, rlow);
                    kids.push_back(canon(W));
                }
                if (!ok) break;
            }
            stkB.erase(kA); --sp;
            if (!ok) {
                if (calls <= localCCap) fB[kA] = std::max(fB.count(kA) ? fB[kA] : -1, d);
                return {false, INF};
            }
            auto& g = locB[kA]; g.comp = true; g.succ = std::move(kids);
            return {true, low >= me ? INF : low};
        };

        dfsW = [&](const FP& V0, int d) -> std::pair<bool, int> {
            Key kV = canon(V0);
            FP V = posOf(kV);
            if (++calls > localCCap || V.h > 20) return {false, INF};
            std::string tmpS;
            if (isStrictWinKind(evalStrictLeaf(V, true, true, kV, tmpS))) {
                auto& g = locW[kV];
                g.immLeaf = true;
                if (g.rep.empty()) g.rep.push_back({0, {}});
                return {true, INF};
            }
            auto os = stkW.find(kV);
            if (os != stkW.end()) return {true, os->second};
            auto fm = fW.find(kV);
            if (fm != fW.end() && fm->second >= d) return {false, INF};

            int me = sp++;
            stkW[kV] = me;
            bool anyOk = false;
            int outLow = INF;
            static const int ord[6] = {2, 3, 1, 4, 0, 5};
            for (int e : ord) if (V.len[e] < V.h) {
                std::vector<FP> vars;
                variantsColFast(V, e, 'W', vars);
                bool all = true;
                int low = INF;
                std::vector<Key> kids;
                for (const auto& A2 : vars) {
                    if (fourOf(A2, 'W')) continue;
                    if (fullFP(A2) || A2.h > 20) { all = false; break; }
                    Key kRaw = canon(A2);
                    std::string tmpSR;
                    if (isStrictWinKind(evalStrictLeaf(posOf(kRaw), false, true, kRaw, tmpSR))) continue;
                    FP R = muCol(A2);
                    auto [rok, rlow] = dfsB(R, d - 1);
                    if (!rok) { all = false; break; }
                    low = std::min(low, rlow);
                    kids.push_back(canon(R));
                }
                if (all) {
                    anyOk = true; outLow = low;
                    locW[kV].rep.push_back({e, std::move(kids)});
                    break;
                }
            }
            stkW.erase(kV); --sp;
            if (!anyOk) {
                if (calls <= localCCap) fW[kV] = std::max(fW.count(kV) ? fW[kV] : -1, d);
                return {false, INF};
            }
            return {true, outLow >= me ? INF : outLow};
        };

        bool solved = false;
        for (int d = 1; d <= localCDepth && calls <= localCCap; ++d) {
            if (dfsB(rootB, d).first) { solved = true; break; }
        }
        if (!solved) { localCMemo[kCanon] = SIZE_MAX; return false; }

        // Exact greatest-fixpoint verification over locB / locW
        std::unordered_set<Key, KeyHash> tbSet, twSet;
        for (const auto& kv : locB) if (kv.second.leaf || kv.second.comp) tbSet.insert(kv.first);
        for (const auto& kv : locW) if (!kv.second.rep.empty()) twSet.insert(kv.first);
        bool ch = true;
        while (ch) {
            ch = false;
            for (auto it = tbSet.begin(); it != tbSet.end();) {
                const auto& g = locB[*it];
                bool ok = g.leaf;
                if (!ok) {
                    ok = true;
                    for (const auto& wk : g.succ) if (!twSet.count(wk)) { ok = false; break; }
                }
                if (!ok) { it = tbSet.erase(it); ch = true; } else ++it;
            }
            for (auto it = twSet.begin(); it != twSet.end();) {
                const auto& g = locW[*it];
                bool ok = false;
                for (const auto& r : g.rep) {
                    bool all = true;
                    for (const auto& bk : r.second) if (!tbSet.count(bk)) { all = false; break; }
                    if (all) { ok = true; break; }
                }
                if (!ok) { it = twSet.erase(it); ch = true; } else ++it;
            }
        }
        bool verified = tbSet.count(kCanon) > 0;
        if (!verified) {
            localCMemo[kCanon] = SIZE_MAX;
            return false;
        }
        LocalCEntry entry;
        for (const auto& bk : tbSet) {
            const auto& g = locB[bk];
            LocalCBInfo bi;
            if (g.leaf) {
                bi.isLeafC = g.leafC;
                bi.isCToG = !g.leafC && g.leafG;
                bi.gKey = g.gKey;
            }
            entry.bNodes.emplace(bk, bi);
        }
        for (const auto& wk : twSet) {
            const auto& g = locW[wk];
            LocalCWInfo wi;
            if (g.immLeaf) {
                wi.isImmLeaf = true;
            } else {
                for (const auto& r : g.rep) {
                    bool all = true;
                    for (const auto& bk : r.second) if (!tbSet.count(bk)) { all = false; break; }
                    if (all) { wi.bestCol = r.first; break; }
                }
                if (wi.bestCol < 0) fail("twSet surviving node missing bestCol");
            }
            entry.wNodes.emplace(wk, wi);
        }
        size_t eidx = localCStore.size();
        localCStore.push_back(std::move(entry));
        for (const auto& k : tbSet) localCMemo.emplace(k, eidx);
        localCMemo[kCanon] = eidx;
        return true;
    }

    bool tryLocalGClosure(const FP& rootB, const Key& kCanon) {
        struct ScopedOPL { bool& r; bool prev; ScopedOPL(bool& x) : r(x), prev(x) { r = true; } ~ScopedOPL() { r = prev; } } _guard(onlinePairLeaf);
        if (localCDepth <= 0 || rootB.h > 20) return false;
        auto mit = localGMemo.find(kCanon);
        if (mit != localGMemo.end()) return mit->second != SIZE_MAX;

        struct LB { bool leaf = false, comp = false; std::vector<Key> succ; };
        struct LW { bool immLeaf = false; std::vector<std::pair<int, std::vector<Key>>> rep; };
        std::unordered_map<Key, LB, KeyHash> locB;
        std::unordered_map<Key, LW, KeyHash> locW;
        std::unordered_map<Key, int, KeyHash> fB, fW, stkB, stkW;
        int sp = 0;
        size_t calls = 0;
        static constexpr int INF = 1 << 28;

        auto isWinG = [&](const FP& q, const Key& kq) -> bool {
            std::string tmpS;
            if (isStrictWinKind(evalStrictLeaf(q, false, false, kq, tmpS))) return true;
            if (usePreSettleG && !settledGB.empty()) {
                long isg = findSortedKey(bankG, kq);
                if (isg >= 0 && settledGB[size_t(isg)]) return true;
            }
            return false;
        };

        std::function<std::pair<bool, int>(const FP&, int)> dfsB;
        std::function<std::pair<bool, int>(const FP&, int)> dfsW;

        dfsB = [&](const FP& A0, int d) -> std::pair<bool, int> {
            Key kA = canon(A0);
            FP A = posOf(kA);
            if (++calls > localCCap || A.h > 20) return {false, INF};
            if (fourOf(A, 'B') || fullFP(A)) { fB[kA] = INF; return {false, INF}; }
            if (isWinG(A, kA)) {
                locB[kA].leaf = true;
                return {true, INF};
            }
            auto os = stkB.find(kA);
            if (os != stkB.end()) return {true, os->second};
            auto fm = fB.find(kA);
            if (fm != fB.end() && fm->second >= d) return {false, INF};
            if (d <= 0) { fB[kA] = std::max(fB.count(kA) ? fB[kA] : -1, d); return {false, INF}; }

            int me = sp++;
            stkB[kA] = me;
            bool ok = true;
            int low = INF;
            std::vector<Key> kids;
            static const int ord[6] = {2, 3, 1, 4, 0, 5};
            FP tmp[2];
            for (int c : ord) if (A.len[c] < A.h) {
                int nv = variantsG(A, c, 'B', tmp);
                for (int vi = 0; vi < nv; ++vi) {
                    const FP& V = tmp[vi];
                    if (fourOf(V, 'B') || fullFP(V) || V.h > 20) { ok = false; break; }
                    FP W = muG(V);
                    auto [rok, rlow] = dfsW(W, d);
                    if (!rok) { ok = false; break; }
                    low = std::min(low, rlow);
                    kids.push_back(canon(W));
                }
                if (!ok) break;
            }
            stkB.erase(kA); --sp;
            if (!ok) {
                if (calls <= localCCap) fB[kA] = std::max(fB.count(kA) ? fB[kA] : -1, d);
                return {false, INF};
            }
            auto& g = locB[kA]; g.comp = true; g.succ = std::move(kids);
            return {true, low >= me ? INF : low};
        };

        dfsW = [&](const FP& V0, int d) -> std::pair<bool, int> {
            Key kV = canon(V0);
            FP V = posOf(kV);
            if (++calls > localCCap || V.h > 20) return {false, INF};
            std::string tmpS;
            if (isStrictWinKind(evalStrictLeaf(V, true, false, kV, tmpS))) {
                auto& g = locW[kV];
                g.immLeaf = true;
                if (g.rep.empty()) g.rep.push_back({0, {}});
                return {true, INF};
            }
            auto os = stkW.find(kV);
            if (os != stkW.end()) return {true, os->second};
            auto fm = fW.find(kV);
            if (fm != fW.end() && fm->second >= d) return {false, INF};

            int me = sp++;
            stkW[kV] = me;
            bool anyOk = false;
            int outLow = INF;
            static const int ord[6] = {2, 3, 1, 4, 0, 5};
            FP tmp[2];
            for (int e : ord) if (V.len[e] < V.h) {
                int nv = variantsG(V, e, 'W', tmp);
                bool all = true;
                int low = INF;
                std::vector<Key> kids;
                for (int vi = 0; vi < nv; ++vi) {
                    const FP& A2 = tmp[vi];
                    if (fourOf(A2, 'W')) continue;
                    if (fullFP(A2) || A2.h > 20) { all = false; break; }
                    Key kRaw = canon(A2);
                    std::string tmpSR;
                    if (isStrictWinKind(evalStrictLeaf(posOf(kRaw), false, false, kRaw, tmpSR))) continue;
                    FP R = muG(A2);
                    auto [rok, rlow] = dfsB(R, d - 1);
                    if (!rok) { all = false; break; }
                    low = std::min(low, rlow);
                    kids.push_back(canon(R));
                }
                if (all) {
                    anyOk = true; outLow = low;
                    locW[kV].rep.push_back({e, std::move(kids)});
                    break;
                }
            }
            stkW.erase(kV); --sp;
            if (!anyOk) {
                if (calls <= localCCap) fW[kV] = std::max(fW.count(kV) ? fW[kV] : -1, d);
                return {false, INF};
            }
            return {true, outLow >= me ? INF : outLow};
        };

        bool solved = false;
        for (int d = 1; d <= localCDepth && calls <= localCCap; ++d) {
            if (dfsB(rootB, d).first) { solved = true; break; }
        }
        if (!solved) { localGMemo[kCanon] = SIZE_MAX; return false; }

        std::unordered_set<Key, KeyHash> tbSet, twSet;
        for (const auto& kv : locB) if (kv.second.leaf || kv.second.comp) tbSet.insert(kv.first);
        for (const auto& kv : locW) if (!kv.second.rep.empty()) twSet.insert(kv.first);
        bool ch = true;
        while (ch) {
            ch = false;
            for (auto it = tbSet.begin(); it != tbSet.end();) {
                const auto& g = locB[*it];
                bool ok = g.leaf;
                if (!ok) {
                    ok = true;
                    for (const auto& wk : g.succ) if (!twSet.count(wk)) { ok = false; break; }
                }
                if (!ok) { it = tbSet.erase(it); ch = true; } else ++it;
            }
            for (auto it = twSet.begin(); it != twSet.end();) {
                const auto& g = locW[*it];
                bool ok = false;
                for (const auto& r : g.rep) {
                    bool all = true;
                    for (const auto& bk : r.second) if (!tbSet.count(bk)) { all = false; break; }
                    if (all) { ok = true; break; }
                }
                if (!ok) { it = twSet.erase(it); ch = true; } else ++it;
            }
        }
        bool verified = tbSet.count(kCanon) > 0;
        if (!verified) {
            localGMemo[kCanon] = SIZE_MAX;
            return false;
        }
        LocalGEntry entry;
        for (const auto& bk : tbSet) {
            const auto& g = locB[bk];
            LocalGBInfo bi;
            bi.isLeafG = g.leaf;
            entry.bNodes.emplace(bk, bi);
        }
        for (const auto& wk : twSet) {
            const auto& g = locW[wk];
            LocalGWInfo wi;
            if (g.immLeaf) {
                wi.isImmLeaf = true;
            } else {
                for (const auto& r : g.rep) {
                    bool all = true;
                    for (const auto& bk : r.second) if (!tbSet.count(bk)) { all = false; break; }
                    if (all) { wi.bestCol = r.first; break; }
                }
                if (wi.bestCol < 0) fail("twSet surviving node missing bestCol in localG");
            }
            entry.wNodes.emplace(wk, wi);
        }
        size_t eidx = localGStore.size();
        localGStore.push_back(std::move(entry));
        for (const auto& k : tbSet) localGMemo.emplace(k, eidx);
        localGMemo[kCanon] = eidx;
        return true;
    }

    bool isVariantImmediateWinForW(const FP& q, bool c) const {
        if (!c) {
            FP ng = muG(q);
            Key kg = canon(ng);
            if (isUnconditionalWin(evalTerm(posOf(kg), false, false, kg))) return true;
            if (hybridMode) {
                FP nc = muCol(q);
                Key kc = canon(nc);
                if (isUnconditionalWin(evalTerm(posOf(kc), false, true, kc))) return true;
            }
            return false;
        } else {
            if (comparableH16 && q.h <= 20) {
                Key kraw = canon(q);
                if (isUnconditionalWin(evalTerm(posOf(kraw), false, true, kraw))) return true;
            }
            FP nc = muCol(q);
            Key kc = canon(nc);
            if (isUnconditionalWin(evalTerm(posOf(kc), false, true, kc))) return true;
            if (hybridMode && safeCtoGGate(q)) {
                FP ng = muG(q);
                Key kg = canon(ng);
                if (isUnconditionalWin(evalTerm(posOf(kg), false, false, kg))) return true;
            }
            return false;
        }
    }

    Id add(const FP& pNorm, bool w, bool c) {
        Key kc = canon(pNorm);
        TypedKey tk{kc, uint8_t((w ? 1 : 0) + (c ? 2 : 0))};
        auto it = ids.find(tk);
        if (it != ids.end()) return it->second;
        FP pc = posOf(kc);
        EndKind e = evalTerm(pc, w, c, kc);
        if (e == NODE && !w) {
            bool inB = c ? (findSortedKey(bankC, kc) >= 0) : (findSortedKey(bankG, kc) >= 0);
            if (!inB) {
                if (false && c && localCDepth > 0 && tryLocalCClosure(pc, kc)) {
                    e = LOCAL_C_CLOSURE;
                    ++localCRescued;
                } else {
                    e = NO_BANK;
                }
            }
        }
        if (e == NODE && vs.size() >= cap) e = NODE_CAP;
        if (vs.size() + 1 == NIL) fail("vertex ID overflow");
        Id id = Id(vs.size());
        ids.emplace(tk, id);
        vs.push_back(Vtx{tk, 0, 0, e});
        return id;
    }

    void appendReply(const FP& p, bool w, bool c, int move) {
        std::vector<FP> vv;
        if (c) {
            variantsColFast(p, move, w ? 'W' : 'B', vv);
        } else {
            FP tmp[2];
            int nv = variantsG(p, move, w ? 'W' : 'B', tmp);
            vv.assign(tmp, tmp + nv);
        }
        Id lo = Id(reqs.size());
        for (size_t j = 0; j < vv.size(); ++j) {
            const FP& q = vv[j];
            if (!c) {
                Id a = add(muG(q), !w, false);
                Id b = NIL;
                if (hybridMode) {
                    if (usePreSettleG && isUnconditionalWin(vs[a].end)) {
                        ++shortCircuitSettledG;
                    } else {
                        b = add(muCol(q), !w, true);
                        ++aliasesGtoC;
                    }
                }
                reqs.push_back(Req{a, b, uint8_t(move), uint8_t(j)});
            } else {
                if (comparableH16 && w && q.h <= 20) {
                    Key kraw = canon(q);
                    if (isUnconditionalWin(evalTerm(posOf(kraw), false, true, kraw))) {
                        Id aRaw = add(q, false, true);
                        reqs.push_back(Req{aRaw, NIL, uint8_t(move), uint8_t(j)});
                        continue;
                    }
                }
                bool gateOK = hybridMode && safeCtoGGate(q);
                if (gateOK && usePreSettleG) {
                    FP gp = muG(q);
                    Id bTest = add(gp, !w, false);
                    ++aliasesCtoG;
                    if (isUnconditionalWin(vs[bTest].end)) {
                        ++shortCircuitSettledG;
                        reqs.push_back(Req{bTest, NIL, uint8_t(move), uint8_t(j)});
                        continue;
                    }
                    Id a = add(muCol(q), !w, true);
                    reqs.push_back(Req{a, bTest, uint8_t(move), uint8_t(j)});
                } else {
                    Id a = add(muCol(q), !w, true);
                    Id b = NIL;
                    if (gateOK) {
                        b = add(muG(q), !w, false);
                        ++aliasesCtoG;
                    }
                    reqs.push_back(Req{a, b, uint8_t(move), uint8_t(j)});
                }
            }
        }
        reps.push_back(Reply{lo, Id(reqs.size()), uint8_t(move)});
    }

    void expandAll() {
        for (size_t i = 0; i < vs.size(); ++i) {
            if (vs[i].end != NODE) continue;
            TypedKey tk = vs[i].key;
            bool w = (tk.m & 1) != 0, c = (tk.m & 2) != 0;
            FP p = posOf(tk.k);
            Id loRep = Id(reps.size()), loReq = Id(reqs.size());

            int immWinMove = -1;
            if (w && pruneWinW) {
                std::vector<FP> vv;
                for (int m = 0; m < 6; ++m) if (p.len[m] < p.h) {
                    if (c) variantsColFast(p, m, 'W', vv);
                    else { FP tmp[2]; int nv = variantsG(p, m, 'W', tmp); vv.assign(tmp, tmp + nv); }
                    bool allImm = true;
                    for (const auto& q : vv) {
                        if (!isVariantImmediateWinForW(q, c)) { allImm = false; break; }
                    }
                    if (allImm) { immWinMove = m; break; }
                }
            }

            if (immWinMove >= 0) {
                ++wOneStepWins;
                appendReply(p, true, c, immWinMove);
            } else {
                bool any = false;
                for (int m = 0; m < 6; ++m) if (p.len[m] < p.h) {
                    appendReply(p, w, c, m);
                    any = true;
                }
                if (!any && !w) fail("unexpected full live Black vertex");
            }

            if (!w) {
                reps.resize(loRep);
                reps.push_back(Reply{loReq, Id(reqs.size()), 255});
            }
            vs[i].lo = loRep;
            vs[i].hi = Id(reps.size());
            if ((i + 1) % 500000 == 0) {
                std::cerr << "  [Hybrid BFS] expanded " << (i + 1) << " / " << vs.size() << " vertices...\n";
            }
        }
    }
};

struct BankSpec { int h; std::string path; };
struct RawRow { U cb, m; };

static void extractRootConflict(
    const HybridRunner& hr,
    const std::vector<Id>& death,
    Id rootId,
    std::set<Id>& outNoBank,
    std::set<Id>& outNodeCap,
    std::set<Id>& outHardLose
) {
    outNoBank.clear(); outNodeCap.clear(); outHardLose.clear();
    if (rootId == NIL || death[rootId] == NIL) return;
    std::set<Id> vis;
    std::vector<Id> stk = {rootId};
    vis.insert(rootId);
    while (!stk.empty()) {
        Id u = stk.back(); stk.pop_back();
        EndKind e = hr.vs[u].end;
        if (e == NO_BANK) { outNoBank.insert(u); continue; }
        if (e == NODE_CAP) { outNodeCap.insert(u); continue; }
        if (e == BLACK_FOUR || e == DRAW) { outHardLose.insert(u); continue; }
        if (e != NODE) continue;
        const auto& v = hr.vs[u];
        bool isW = (v.key.m & 1) != 0;
        if (!isW) {
            const auto& r = hr.reps[v.lo];
            Req chosen{NIL, NIL, 0, 0};
            bool have = false;
            Id bestRnk = NIL;
            for (Id j = r.lo; j < r.hi; ++j) {
                const auto& a = hr.reqs[j];
                if (death[a.a] >= death[u] || (a.b != NIL && death[a.b] >= death[u])) continue;
                Id rnk = std::max(death[a.a], a.b == NIL ? Id(0) : death[a.b]);
                if (!have || rnk < bestRnk) { chosen = a; have = true; bestRnk = rnk; }
            }
            if (have) {
                if (vis.insert(chosen.a).second) stk.push_back(chosen.a);
                if (chosen.b != NIL && vis.insert(chosen.b).second) stk.push_back(chosen.b);
            }
        } else {
            for (Id x = v.lo; x < v.hi; ++x) {
                const auto& r = hr.reps[x];
                Req chosen{NIL, NIL, 0, 0};
                bool have = false;
                Id bestRnk = NIL;
                for (Id j = r.lo; j < r.hi; ++j) {
                    const auto& a = hr.reqs[j];
                    if (death[a.a] >= death[u] || (a.b != NIL && death[a.b] >= death[u])) continue;
                    Id rnk = std::max(death[a.a], a.b == NIL ? Id(0) : death[a.b]);
                    if (!have || rnk < bestRnk) { chosen = a; have = true; bestRnk = rnk; }
                }
                if (have) {
                    if (vis.insert(chosen.a).second) stk.push_back(chosen.a);
                    if (chosen.b != NIL && vis.insert(chosen.b).second) stk.push_back(chosen.b);
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    setupGeo();
    bool hybridMode = true, witness = false, gainReport = false, focusStdin = false;
    bool usePreSettleG = true, guardedProved = false, comparableH16 = false, usePairLeaf = false, robustPairLeaf2Step = false;
    bool threeLocalW = false, stem14LocalW = false, traceLocalW = false, upstreamLocal = false, junction34Cert = false;
    bool isolateTargets = false, selfTestV18 = false;
    bool noClaimC = false, noPairC = false, singletonOnly = false;
    int rootH = 8, localCDepth = 0;
    size_t localCCap = 12000;
    std::string rootPrefix = "all", stemsFile, supplierFile, witnessFile, witnessDir;
    std::string certExtFile;
    size_t cap = 60000000;
    std::vector<BankSpec> banks;
    std::vector<std::string> swTableFiles;

    for (int i = 1; i < argc;) {
        std::string f = argv[i++];
        if (f == "--global") hybridMode = false;
        else if (f == "--witness") witness = true;
        else if (f == "--witness-out" && i < argc) { witness = true; witnessFile = argv[i++]; }
        else if (f == "--witness-dir" && i < argc) { witness = true; witnessDir = argv[i++]; }
        else if (f == "--gain") gainReport = true;
        else if (f == "--focus-stdin") focusStdin = true;
        else if (f == "--no-pre-settle-g") usePreSettleG = false;
        else if (f == "--guarded-proved") guardedProved = true;
        else if (f == "--comparable-h16") comparableH16 = true;
        else if (f == "--pair-leaf") usePairLeaf = true;
        else if (f == "--robust-pairleaf-2step") fail("robust-pairleaf-2step disabled as proof gate in v19; use --pair-leaf --comparable-h16 (full-cone)");
        else if (f == "--local-c-depth" && i < argc) localCDepth = std::stoi(argv[i++]);
        else if (f == "--local-c-cap" && i < argc) localCCap = std::stoull(argv[i++]);
        else if (f == "--sw-table" && i < argc) swTableFiles.push_back(argv[i++]);
        else if (f == "--sw-table-dir" && i < argc) {
            std::string dir = argv[i++];
            DIR* dp = opendir(dir.c_str());
            if (dp) {
                std::vector<std::string> found;
                while (struct dirent* ep = readdir(dp)) {
                    std::string fn = ep->d_name;
                    if (fn.size() > 6 && fn.substr(fn.size() - 6) == ".table") found.push_back(dir + "/" + fn);
                }
                closedir(dp);
                std::sort(found.begin(), found.end());
                swTableFiles.insert(swTableFiles.end(), found.begin(), found.end());
            }
        }
        else if (f == "--three-local-w") threeLocalW = true;
        else if (f == "--stem14-local-w") stem14LocalW = true;
        else if (f == "--v16-trace-local-w") traceLocalW = true;
        else if (f == "--opening34-upstream") upstreamLocal = true;
        else if (f == "--junction34-b6-partial") junction34Cert = true;
        else if (f == "--all-certified-local-w") {
            threeLocalW = true; stem14LocalW = true; traceLocalW = true; upstreamLocal = true; junction34Cert = true;
        }
        else if (f == "--isolate-targets") isolateTargets = true;
        else if (f == "--selftest-v18" || f == "--selftest-comparable") selfTestV18 = true;
        else if (f == "--no-claim-c") noClaimC = true;
        else if (f == "--no-pair-c") noPairC = true;
        else if (f == "--singleton-only") singletonOnly = true;
        else if (f == "--root-height" && i < argc) rootH = std::stoi(argv[i++]);
        else if (f == "--root" && i < argc) rootPrefix = argv[i++];
        else if (f == "--cap" && i < argc) cap = std::stoull(argv[i++]);
        else if (f == "--stems" && i < argc) stemsFile = argv[i++];
        else if (f == "--suppliers" && i < argc) supplierFile = argv[i++];
        else if (f == "--cert-ext" && i < argc) certExtFile = argv[i++];
        else if (f == "--bank" && i + 1 < argc) {
            int bh = std::stoi(argv[i++]);
            std::string bp = argv[i++];
            banks.push_back({bh, bp});
        } else fail("unknown option: " + f);
    }

    if (selfTestV18) {
        auto mkFP = [](int h, std::array<const char*, 6> cols) {
            FP p; p.h = h;
            for (int c = 0; c < 6; ++c) for (const char* s = cols[c]; *s; ++s) p = addChip(p, c, *s == 'B');
            return p;
        };
        FP w1 = mkFP(12, {"BW", "", "BBWBWBW", "W", "BW", "B"});
        FP w2 = mkFP(12, {"BB", "BW", "WW", "BBWBWBW", "", "BW"});
        FP w3 = mkFP(14, {"BBWBWBWBWBW", "", "", "WW", "BWBWB", "BBWBWBWBW"});
        std::vector<FP> v1, v2, v3;
        variantsColFast(w1, 2, 'W', v1);
        variantsColFast(w2, 3, 'W', v2);
        variantsColFast(w3, 3, 'W', v3);
        if (v1.size() != 2 || v2.size() != 2 || v3.size() != 2) fail("selftest variant count mismatch");
        for (const auto& q : v1) if (!guardedPairC_ComparableH16(q)) fail("selftest w1 child failed");
        for (const auto& q : v2) if (!guardedPairC_ComparableH16(q)) fail("selftest w2 child failed");
        if (!claimC_ComparableH16(v3[0])) fail("selftest w3 H14 child failed");

        // Verify GPT's two vertical-pairing families are subsumed by pairLeafC_ComparableH16!
        FP vp1 = mkFP(12, {"BW", "", "WW", "BWBBWB", "", ""});
        FP vp2 = mkFP(12, {"BB", "", "BW", "WBWBWBWW", "", "BW"});
        if (!pairLeafFullConeFP(vp1)) fail("selftest vp1 failed pairLeafC_ComparableH16");
        if (!pairLeafFullConeFP(vp2)) fail("selftest vp2 failed pairLeafC_ComparableH16");

        // Verify Claude's stem14_up_m3 C-blocker is subsumed by pairLeafC_ComparableH16!
        FP cl1 = mkFP(14, {"BBWBWBWBWBW", "", "BWB", "WW", "BW", "BBWBWBWBWW"});
        if (!pairLeafFullConeFP(cl1)) fail("selftest cl1 failed pairLeafFP");

        std::cout << "PASS selftest-v18: comparable-h16 + GPT vertical-pair families (vp1, vp2) + Claude PairLeaf verified!\n";
        return 0;
    }

    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };

    std::unordered_set<Key, KeyHash> certExtGB, certExtGW;
    if (!certExtFile.empty()) {
        std::ifstream cf(certExtFile);
        if (!cf) fail("cannot open certExt file " + certExtFile);
        std::string line;
        while (std::getline(cf, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream in(line);
            char side; int h;
            if (!(in >> side >> h)) continue;
            FP p; p.h = h;
            for (int c = 0; c < 6; ++c) {
                std::string s; in >> s;
                if (s != ".") {
                    p.len[c] = uint8_t(s.size());
                    for (size_t r = 0; r < s.size(); ++r) if (s[r] == 'B') p.bw[c] |= (1u << r);
                }
            }
            Key kc = canon(muG(p));
            if (side == 'W') certExtGW.insert(kc);
            else certExtGB.insert(kc);
        }
        std::cerr << "[CertExt] loaded B=" << certExtGB.size() << " W=" << certExtGW.size() << "\n";
    }
    SWTableStore swStore;
    bool strictSW = !robustPairLeaf2Step;
    for (const auto& swf : swTableFiles) swStore.loadAndVerify(swf, strictSW);

    std::vector<Key> bankG, bankC;
    size_t nextCompG = 48000000ULL, nextCompC = 48000000ULL;
    static constexpr size_t BATCH = 262144;
    std::vector<RawRow> batch;
    batch.reserve(BATCH);

    for (const auto& bk : banks) {
        gzFile gz = gzopen(bk.path.c_str(), "rb");
        if (!gz) fail("cannot open bank " + bk.path);
        gzbuffer(gz, 1 << 20);
        char b[256];
        size_t nRows = 0;

        auto flush = [&]() {
            if (batch.empty()) return;
            size_t m = batch.size();
            std::vector<Key> locG(m), locC(hybridMode ? m : 0);
            #pragma omp parallel for schedule(dynamic, 1024)
            for (size_t i = 0; i < m; ++i) {
                FP p = fromMasks(bk.h, batch[i].cb, batch[i].m);
                locG[i] = canon(muG(p));
                if (hybridMode) locC[i] = canon(muCol(p));
            }
            bankG.insert(bankG.end(), locG.begin(), locG.end());
            if (bankG.size() >= nextCompG) {
                parallelUniqueKeys(bankG);
                nextCompG = bankG.size() + 48000000ULL;
            }
            if (hybridMode) {
                bankC.insert(bankC.end(), locC.begin(), locC.end());
                if (bankC.size() >= nextCompC) {
                    parallelUniqueKeys(bankC);
                    nextCompC = bankC.size() + 48000000ULL;
                }
            }
            batch.clear();
        };

        while (gzgets(gz, b, sizeof b)) {
            if (b[0] == '#' || b[0] == '\n' || b[0] == '\r') continue;
            const char* t1 = std::strchr(b, '\t'); if (!t1) t1 = std::strchr(b, ' ');
            if (!t1) continue;
            const char* s2 = t1 + 1; while (*s2 == '\t' || *s2 == ' ') ++s2;
            const char* t2 = s2; while (*t2 && *t2 != '\t' && *t2 != ' ') ++t2;
            batch.push_back(RawRow{unhex(b, size_t(t1 - b)), unhex(s2, size_t(t2 - s2))});
            ++nRows;
            if (batch.size() >= BATCH) flush();
        }
        flush();
        gzclose(gz);
        std::cerr << "rows " << bk.h << " " << bk.path << " " << nRows << " (" << elapsed() << "s)\n";
    }

    if (!supplierFile.empty()) {
        std::ifstream sf(supplierFile);
        if (!sf) fail("cannot open supplier file " + supplierFile);
        std::string line;
        std::getline(sf, line);
        size_t nSuppB = 0;
        while (std::getline(sf, line)) {
            if (line.empty()) continue;
            std::istringstream in(line);
            char side; int h, rank; std::string keyHex, reply;
            if (!(in >> side >> h >> keyHex >> reply >> rank)) continue;
            if (side == 'B') {
                FP p = posOf(Key(h, unhex(keyHex.c_str(), keyHex.size())));
                bankG.push_back(canon(muG(p)));
                if (hybridMode) bankC.push_back(canon(muCol(p)));
                ++nSuppB;
            }
        }
        std::cerr << "suppliers " << supplierFile << " B=" << nSuppB << " (" << elapsed() << "s)\n";
    }

    parallelUniqueKeys(bankG);
    if (hybridMode) parallelUniqueKeys(bankC);
    std::cerr << "[Banks Ready] unique bankG=" << bankG.size() << ", unique bankC=" << bankC.size()
              << " (" << elapsed() << "s)\n";

    std::vector<uint8_t> settledGB;
    SettledGStore settledStore;
    if (usePreSettleG && !bankG.empty()) {
        computeSettledG(bankG, swStore, certExtGB, guardedProved, usePairLeaf, settledGB, settledStore);
    } else if (usePreSettleG) {
        usePreSettleG = false;
    }

    struct InputSpec { std::string tag; char side; FP rawP; };
    std::vector<InputSpec> inputs;

    if (focusStdin) {
        char side; int h; size_t k = 0;
        while (std::cin >> side >> h) {
            FP p; p.h = h;
            for (int c = 0; c < 6; ++c) {
                std::string s; std::cin >> s;
                if (s != ".") {
                    p.len[c] = uint8_t(s.size());
                    for (size_t r = 0; r < s.size(); ++r) if (s[r] == 'B') p.bw[c] |= (1u << r);
                }
            }
            inputs.push_back({"stdin_" + std::to_string(k++), side, p});
        }
    } else if (!stemsFile.empty()) {
        std::ifstream sf(stemsFile);
        if (!sf) fail("cannot open stems file " + stemsFile);
        std::string line;
        while (std::getline(sf, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream in(line);
            std::string tag; char side; int h;
            if (!(in >> tag >> side >> h)) continue;
            FP p; p.h = h;
            for (int c = 0; c < 6; ++c) {
                std::string s; in >> s;
                if (s != ".") {
                    p.len[c] = uint8_t(s.size());
                    for (size_t r = 0; r < s.size(); ++r) if (s[r] == 'B') p.bw[c] |= (1u << r);
                }
            }
            inputs.push_back({tag, side, p});
        }
    } else {
        for (std::string r : {"14", "22", "34"}) {
            if (rootPrefix == "all" || rootPrefix == r) {
                inputs.push_back({r, 'B', fromMoves(rootH, r)});
            }
        }
    }

    auto runBatch = [&](const std::vector<InputSpec>& batchInputs, const std::string& batchLabel) {
        auto tb0 = std::chrono::steady_clock::now();
        HybridRunner hr(bankG, bankC, settledGB, settledStore, swStore);
        hr.usePreSettleG       = usePreSettleG;
        hr.guardedProved       = guardedProved;
        hr.comparableH16       = comparableH16;
        hr.usePairLeaf         = usePairLeaf;
        hr.robustPairLeaf2Step = robustPairLeaf2Step;
        hr.threeLocalW         = threeLocalW;
        hr.stem14LocalW        = stem14LocalW;
        hr.traceLocalW         = traceLocalW;
        hr.upstreamLocal       = upstreamLocal;
        hr.junction34Cert      = junction34Cert;
        hr.hybridMode          = hybridMode;
        hr.claimC              = !noClaimC;
        hr.pairC               = !noPairC;
        hr.diagonalGate        = !singletonOnly;
        hr.pruneWinW           = usePreSettleG && !gainReport;
        hr.localCDepth         = localCDepth;
        hr.localCCap           = localCCap;
        hr.cap                 = cap;
        hr.certExtGB           = certExtGB;
        hr.certExtGW           = certExtGW;

        struct RawTarget { std::string name; char side; FP rawP; Id idG, idC; };
        std::vector<RawTarget> stemTargets;
        std::vector<std::pair<std::string, Id>> roots;

        for (size_t idx = 0; idx < batchInputs.size(); ++idx) {
            const auto& inp = batchInputs[idx];
            bool w = (inp.side == 'W');
            Id idG = hr.add(muG(inp.rawP), w, false);
            Id idC = NIL;
            if (focusStdin) {
                roots.push_back({"G" + std::to_string(idx), idG});
                if (hybridMode) { idC = hr.add(muCol(inp.rawP), w, true); roots.push_back({"C" + std::to_string(idx), idC}); }
            } else if (!stemsFile.empty()) {
                roots.push_back({inp.tag + "_G", idG});
                if (hybridMode) { idC = hr.add(muCol(inp.rawP), w, true); roots.push_back({inp.tag + "_C", idC}); }
            } else {
                roots.push_back({inp.tag, idG});
            }
            stemTargets.push_back(RawTarget{inp.tag, inp.side, inp.rawP, idG, idC});
        }

        hr.expandAll();

        size_t nV = hr.vs.size();
        std::vector<Id> death(nV, NIL), beforeRound(nV, NIL);
        Id serial = 0;
        std::map<std::pair<int, int>, size_t> stats;
        for (size_t i = 0; i < nV; ++i) {
            EndKind e = hr.vs[i].end;
            stats[{(hr.vs[i].key.m & 2) ? 1 : 0, int(e)}]++;
            if (e == NO_BANK || e == NODE_CAP || e == DRAW || e == BLACK_FOUR) {
                death[i] = serial++;
                beforeRound[i] = 0;
            }
        }

        auto live = [&](Id j) { return j != NIL && death[j] == NIL; };
        bool delta = true;
        size_t rounds = 0;
        while (delta) {
            delta = false; ++rounds;
            for (size_t i = nV; i-- > 0;) {
                if (!live(Id(i)) || hr.vs[i].end != NODE) continue;
                const auto& v = hr.vs[i];
                bool works = false;
                for (Id x = v.lo; x < v.hi; ++x) {
                    const auto& r = hr.reps[x];
                    bool ok = true;
                    for (Id j = r.lo; j < r.hi; ++j) {
                        if (!live(hr.reqs[j].a) && !live(hr.reqs[j].b)) { ok = false; break; }
                    }
                    if (ok) { works = true; break; }
                }
                if (!works) {
                    death[i] = serial++;
                    beforeRound[i] = Id(rounds);
                    delta = true;
                }
            }
        }

        // Conflict-directed rescue + strict surviving-strategy kernel verifier loop:
        for (int rIter = 0; rIter < 256; ++rIter) {
            std::set<Id> rescueCandidates;
            for (auto [pre, u] : roots) {
                if (live(u)) continue;
                std::set<Id> cNB, cNC, cHL;
                extractRootConflict(hr, death, u, cNB, cNC, cHL);
                rescueCandidates.insert(cNB.begin(), cNB.end());
            }
            size_t newlyRescuedPL = 0, newlyRescuedLC = 0, newlyRescuedLG = 0;
            if (!rescueCandidates.empty()) {
                std::vector<Id> rcVec(rescueCandidates.begin(), rescueCandidates.end());
                std::vector<uint8_t> rcIsPL(rcVec.size(), 0);
                #pragma omp parallel for schedule(dynamic, 1)
                for (size_t ri = 0; ri < rcVec.size(); ++ri) {
                    const auto& tk = hr.vs[rcVec[ri]].key;
                    bool w = (tk.m & 1) != 0;
                    if (!w && pairLeafStrFullConeH16(fpToStrPos(posOf(tk.k)), 0)) {
                        rcIsPL[ri] = 1;
                    }
                }
                for (size_t ri = 0; ri < rcVec.size(); ++ri) {
                    Id nb = rcVec[ri];
                    if (rcIsPL[ri]) {
                        hr.vs[nb].end = PAIR_LEAF;
                        ++newlyRescuedPL;
                        continue;
                    }
                    const auto& tk = hr.vs[nb].key;
                    bool w = (tk.m & 1) != 0;
                    bool c = (tk.m & 2) != 0;
                    FP pc = posOf(tk.k);
                    if (c && !w && hr.localCDepth > 0 && hr.tryLocalCClosure(pc, tk.k)) {
                        hr.vs[nb].end = LOCAL_C_CLOSURE;
                        ++hr.localCRescued;
                        ++newlyRescuedLC;
                    } else if (!c && !w && hr.localCDepth > 0 && hr.tryLocalGClosure(pc, tk.k)) {
                        hr.vs[nb].end = LOCAL_G_CLOSURE;
                        ++newlyRescuedLG;
                    }
                }
                std::cerr << "  [Conflict Rescue r=" << rIter << "] tested=" << rescueCandidates.size()
                          << " rescued_PAIR_LEAF=" << newlyRescuedPL
                          << " rescued_LOCAL_C=" << newlyRescuedLC
                          << " rescued_LOCAL_G=" << newlyRescuedLG << "\n";
            }
            size_t heuristicUpgraded = 0, heuristicKilled = 0;
            if (newlyRescuedPL + newlyRescuedLC + newlyRescuedLG == 0) {
                std::vector<Id> heuristicBad;
                std::unordered_set<Id> seen;
                std::vector<Id> q;
                for (auto [pre, u] : roots) {
                    if (live(u) && seen.insert(u).second) q.push_back(u);
                }
                while (!q.empty()) {
                    Id cur = q.back(); q.pop_back();
                    EndKind e = hr.vs[cur].end;
                    if (e == PLAIN_PAIR || e == GUARDED_PAIR || e == CLAIM) {
                        heuristicBad.push_back(cur);
                        continue;
                    }
                    if (e != NODE) continue;
                    const auto& hv = hr.vs[cur];
                    bool w = (hv.key.m & 1) != 0;
                    for (Id x = hv.lo; x < hv.hi; ++x) {
                        const auto& r = hr.reps[x];
                        bool ok = true;
                        for (Id y = r.lo; y < r.hi; ++y) {
                            if (!live(hr.reqs[y].a) && !live(hr.reqs[y].b)) { ok = false; break; }
                        }
                        if (!ok) continue;
                        for (Id y = r.lo; y < r.hi; ++y) {
                            Id dst = live(hr.reqs[y].a) ? hr.reqs[y].a : hr.reqs[y].b;
                            if (seen.insert(dst).second) q.push_back(dst);
                        }
                        if (w) break;
                    }
                }
                if (!heuristicBad.empty()) {
                    std::vector<uint8_t> hbIsPL(heuristicBad.size(), 0);
                    #pragma omp parallel for schedule(dynamic, 1)
                    for (size_t hi = 0; hi < heuristicBad.size(); ++hi) {
                        const auto& tk = hr.vs[heuristicBad[hi]].key;
                        bool w = (tk.m & 1) != 0;
                        if (!w && pairLeafStrFullConeH16(fpToStrPos(posOf(tk.k)), 0)) {
                            hbIsPL[hi] = 1;
                        }
                    }
                    for (size_t hi = 0; hi < heuristicBad.size(); ++hi) {
                        Id vid = heuristicBad[hi];
                        if (hbIsPL[hi]) {
                            hr.vs[vid].end = PAIR_LEAF;
                            ++heuristicUpgraded;
                            continue;
                        }
                        const auto& tk = hr.vs[vid].key;
                        bool w = (tk.m & 1) != 0;
                        bool c = (tk.m & 2) != 0;
                        FP pc = posOf(tk.k);
                        if (!w && c && hr.localCDepth > 0 && hr.tryLocalCClosure(pc, tk.k)) {
                            hr.vs[vid].end = LOCAL_C_CLOSURE;
                            ++heuristicUpgraded;
                        } else if (!w && !c && hr.localCDepth > 0 && hr.tryLocalGClosure(pc, tk.k)) {
                            hr.vs[vid].end = LOCAL_G_CLOSURE;
                            ++heuristicUpgraded;
                        } else {
                            hr.vs[vid].end = NO_BANK;
                            ++heuristicKilled;
                        }
                    }
                    std::cerr << "  [Strict Verify r=" << rIter << "] heuristic_bad=" << heuristicBad.size()
                              << " upgraded=" << heuristicUpgraded
                              << " killed_to_NO_BANK=" << heuristicKilled << "\n";
                }
            }
            if (newlyRescuedPL + newlyRescuedLC + newlyRescuedLG + heuristicUpgraded + heuristicKilled == 0) break;

            // Recompute backward elimination on updated terminal labels
            std::fill(death.begin(), death.end(), NIL);
            std::fill(beforeRound.begin(), beforeRound.end(), NIL);
            serial = 0;
            stats.clear();
            for (size_t i = 0; i < nV; ++i) {
                EndKind e = hr.vs[i].end;
                stats[{(hr.vs[i].key.m & 2) ? 1 : 0, int(e)}]++;
                if (e == NO_BANK || e == NODE_CAP || e == DRAW || e == BLACK_FOUR) {
                    death[i] = serial++;
                    beforeRound[i] = 0;
                }
            }
            delta = true;
            rounds = 0;
            while (delta) {
                delta = false; ++rounds;
                for (size_t i = nV; i-- > 0;) {
                    if (!live(Id(i)) || hr.vs[i].end != NODE) continue;
                    const auto& v = hr.vs[i];
                    bool works = false;
                    for (Id x = v.lo; x < v.hi; ++x) {
                        const auto& r = hr.reps[x];
                        bool ok = true;
                        for (Id j = r.lo; j < r.hi; ++j) {
                            if (!live(hr.reqs[j].a) && !live(hr.reqs[j].b)) { ok = false; break; }
                        }
                        if (ok) { works = true; break; }
                    }
                    if (!works) {
                        death[i] = serial++;
                        beforeRound[i] = Id(rounds);
                        delta = true;
                    }
                }
            }
        }

        std::vector<uint8_t> optOk(nV, 1);
        for (size_t i = 0; i < nV; ++i) {
            if (hr.vs[i].end == DRAW || hr.vs[i].end == BLACK_FOUR) optOk[i] = 0;
        }
        bool optCh = true; size_t optRounds = 0;
        while (optCh) {
            optCh = false; ++optRounds;
            for (size_t i = nV; i-- > 0;) if (optOk[i] && hr.vs[i].end == NODE) {
                const auto& v = hr.vs[i];
                bool some = false;
                for (Id x = v.lo; x < v.hi; ++x) {
                    const auto& r = hr.reps[x];
                    bool all = true;
                    for (Id j = r.lo; j < r.hi; ++j) {
                        const auto& a = hr.reqs[j];
                        if (!optOk[a.a] && (a.b == NIL || !optOk[a.b])) { all = false; break; }
                    }
                    if (all) { some = true; break; }
                }
                if (!some) { optOk[i] = 0; optCh = true; }
            }
        }

        double bdt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tb0).count();
        if (!batchLabel.empty()) {
            std::cout << "\n====================================================================\n";
            std::cout << ">>> ISOLATED TARGET RUN: [" << batchLabel << "] (run_time=" << bdt << "s)\n";
            std::cout << "====================================================================\n";
        }
        std::cout << "vertices " << nV << " replies " << hr.reps.size() << " variants " << hr.reqs.size()
                  << " rounds " << rounds << " aliases G-to-C " << hr.aliasesGtoC
                  << " C-to-G " << hr.aliasesCtoG << " settledG_shortcircuits " << hr.shortCircuitSettledG
                  << " w_1step_wins " << hr.wOneStepWins << " localC_rescued " << hr.localCRescued
                  << " (" << elapsed() << "s)\n";
        std::array<size_t, 4> surv{};
        for (size_t i = 0; i < nV; ++i) if (live(Id(i))) surv[hr.vs[i].key.m]++;
        std::cout << "survivors G B " << surv[0] << " G W " << surv[1]
                  << " C B " << surv[2] << " C W " << surv[3] << "\n";
        for (auto [k, n] : stats) {
            std::cout << (k.first ? 'C' : 'G') << " " << END_NAMES[k.second] << " " << n << "\n";
        }

        auto tagNodeStatus = [&](Id vid) -> std::string {
            if (vid == NIL) return "NIL";
            if (live(vid)) {
                EndKind e = hr.vs[vid].end;
                return (e == NODE) ? "SURVIVES_IN_GRAPH" : std::string("WIN:") + END_NAMES[e];
            }
            EndKind e = hr.vs[vid].end;
            if (e != NODE) return END_NAMES[e];
            return "ELIMINATED_IN_BANK(r=" + std::to_string(beforeRound[vid]) + ")";
        };

        if (!stemTargets.empty() && !focusStdin) {
            std::cout << "\n--- [STEM LOOKUP & HYBRID CLOSURE SUMMARY] ---\n";
            for (const auto& st : stemTargets) {
                Key kg = hr.vs[st.idG].key.k;
                std::string inBGStr = (st.side == 'B') ? (findSortedKey(bankG, kg) >= 0 ? "1" : "0") : "N/A(W-turn)";
                std::cout << "TARGET [" << st.name << "] RAW " << st.side << " " << formatFP(st.rawP) << "\n";
                std::cout << "  G-rep: " << hr.label(hr.vs[st.idG].key)
                          << " | in_bank(G)=" << inBGStr
                          << " | init_end=" << END_NAMES[hr.vs[st.idG].end]
                          << " | FINAL=" << (live(st.idG) ? "SURVIVES (CLOSED!)" : "ELIMINATED")
                          << " | OPT=" << (optOk[st.idG] ? "SURVIVES" : "ELIMINATED") << "\n";
                if (st.idC != NIL) {
                    Key kc = hr.vs[st.idC].key.k;
                    std::string inBCStr = (st.side == 'B') ? (findSortedKey(bankC, kc) >= 0 ? "1" : "0") : "N/A(W-turn)";
                    std::cout << "  C-rep: " << hr.label(hr.vs[st.idC].key)
                              << " | in_bank(C)=" << inBCStr
                              << " | init_end=" << END_NAMES[hr.vs[st.idC].end]
                              << " | FINAL=" << (live(st.idC) ? "SURVIVES (CLOSED!)" : "ELIMINATED")
                              << " | OPT=" << (optOk[st.idC] ? "SURVIVES" : "ELIMINATED") << "\n";
                }
                if (st.side == 'W') {
                    for (Id rootV : {st.idG, st.idC}) {
                        if (rootV == NIL || hr.vs[rootV].end != NODE) continue;
                        const auto& v = hr.vs[rootV];
                        std::cout << "  [W-Root Full Reply Breakdown] " << hr.label(v.key) << ":\n";
                        for (Id x = v.lo; x < v.hi; ++x) {
                            const auto& r = hr.reps[x];
                            bool repOk = true;
                            for (Id j = r.lo; j < r.hi; ++j) {
                                if (!live(hr.reqs[j].a) && !live(hr.reqs[j].b)) repOk = false;
                            }
                            std::cout << "    Reply col " << int(r.move + 1) << " -> " << (repOk ? "WINNING_REPLY" : "FAILS") << ":\n";
                            for (Id j = r.lo; j < r.hi; ++j) {
                                const auto& q = hr.reqs[j];
                                std::cout << "      var " << int(q.variant) << ": " << hr.label(hr.vs[q.a].key)
                                          << " [" << tagNodeStatus(q.a) << "]";
                                if (q.b != NIL) {
                                    std::cout << " OR " << hr.label(hr.vs[q.b].key) << " [" << tagNodeStatus(q.b) << "]";
                                }
                                std::cout << "\n";
                            }
                        }
                    }
                } else {
                    for (Id rootV : {st.idG, st.idC}) {
                        if (rootV == NIL || hr.vs[rootV].end != NODE) continue;
                        const auto& v = hr.vs[rootV];
                        if (v.lo >= v.hi) continue;
                        const auto& r = hr.reps[v.lo];
                        std::cout << "  [B-Root Full Move Breakdown] " << hr.label(v.key) << ":\n";
                        for (Id j = r.lo; j < r.hi; ++j) {
                            const auto& q = hr.reqs[j];
                            bool varOk = live(q.a) || live(q.b);
                            std::cout << "    B-move col " << int(q.move + 1) << " var " << int(q.variant)
                                      << " -> " << (varOk ? "COVERED" : "FAILS") << ": "
                                      << hr.label(hr.vs[q.a].key) << " [" << tagNodeStatus(q.a) << "]";
                            if (q.b != NIL) {
                                std::cout << " OR " << hr.label(hr.vs[q.b].key) << " [" << tagNodeStatus(q.b) << "]";
                            }
                            std::cout << "\n";
                        }
                    }
                }
            }
            std::cout << "----------------------------------------------\n\n";
        }

        for (auto [pre, u] : roots) {
            std::cout << "ROOT " << rootH << ":" << pre << " "
                      << (live(u) ? "SURVIVES" : "ELIMINATED") << " "
                      << hr.label(hr.vs[u].key) << " round "
                      << (beforeRound[u] == NIL ? -1 : int(beforeRound[u])) << "\n";
            if (live(u)) continue;

            std::set<Id> cNoBank, cNodeCap, cHardLose;
            extractRootConflict(hr, death, u, cNoBank, cNodeCap, cHardLose);
            std::cout << "  [Root-Directed Conflict Summary] NO_BANK=" << cNoBank.size()
                      << " | NODE_CAP=" << cNodeCap.size()
                      << " | HARD_LOSE(B4/DRAW)=" << cHardLose.size() << "\n";
            size_t shown = 0;
            for (Id nb : cNoBank) {
                if (shown++ >= 12) { std::cout << "    ... (" << (cNoBank.size() - 12) << " more NO_BANK leaves in conflict C)\n"; break; }
                std::cout << "    conflict_NO_BANK: " << hr.label(hr.vs[nb].key) << "\n";
            }

            Id cur = u;
            for (int d = 0; d < 18 && cur != NIL && hr.vs[cur].end == NODE; ++d) {
                const auto& v = hr.vs[cur];
                std::cout << "  node " << death[cur] << " (r=" << beforeRound[cur] << ") " << hr.label(v.key) << "\n";
                Id next = NIL;
                for (Id x = v.lo; x < v.hi; ++x) {
                    const auto& r = hr.reps[x];
                    Req chosen{NIL, NIL, 0, 0};
                    bool have = false;
                    Id strength = NIL;
                    for (Id j = r.lo; j < r.hi; ++j) {
                        const auto& a = hr.reqs[j];
                        if (death[a.a] >= death[cur] || (a.b != NIL && death[a.b] >= death[cur])) continue;
                        Id rnk = std::max(death[a.a], a.b == NIL ? Id(0) : death[a.b]);
                        if (!have || rnk < strength) { chosen = a; have = true; strength = rnk; }
                    }
                    if (!have) fail("false failure trace");
                    std::cout << "    col " << int(chosen.move + 1) << " var " << int(chosen.variant) << ": "
                              << hr.label(hr.vs[chosen.a].key) << " [" << tagNodeStatus(chosen.a) << "]";
                    if (chosen.b != NIL) {
                        std::cout << " OR " << hr.label(hr.vs[chosen.b].key) << " [" << tagNodeStatus(chosen.b) << "]";
                    }
                    std::cout << "\n";
                    if (next == NIL || death[chosen.a] > death[next]) next = chosen.a;
                    if (chosen.b != NIL && death[chosen.b] > death[next]) next = chosen.b;
                }
                cur = next;
                if (cur != NIL && hr.vs[cur].end != NODE) {
                    std::cout << "  -> BASE BLOCKER " << death[cur] << ": "
                              << hr.label(hr.vs[cur].key) << " [" << END_NAMES[hr.vs[cur].end] << "]\n";
                }
            }

            // All failing Black-move branch blockers from root u + Frontier W-NO_BANK blockers
            auto traceDeadChain = [&](Id start) -> std::pair<Id, Id> {
                Id cur2 = start, lastW = NIL;
                for (int d = 0; d < 18 && cur2 != NIL && hr.vs[cur2].end == NODE; ++d) {
                    const auto& vv = hr.vs[cur2];
                    if ((vv.key.m & 1) != 0) lastW = cur2;
                    Id nxt = NIL;
                    for (Id x = vv.lo; x < vv.hi; ++x) {
                        const auto& rr = hr.reps[x];
                        Req ch{NIL, NIL, 0, 0};
                        bool hv = false;
                        Id st = NIL;
                        for (Id j = rr.lo; j < rr.hi; ++j) {
                            const auto& a = hr.reqs[j];
                            if (death[a.a] >= death[cur2] || (a.b != NIL && death[a.b] >= death[cur2])) continue;
                            Id rnk = std::max(death[a.a], a.b == NIL ? Id(0) : death[a.b]);
                            if (!hv || rnk < st) { ch = a; hv = true; st = rnk; }
                        }
                        if (!hv) break;
                        if (nxt == NIL || death[ch.a] > death[nxt]) nxt = ch.a;
                        if (ch.b != NIL && death[ch.b] > death[nxt]) nxt = ch.b;
                    }
                    cur2 = nxt;
                }
                return {lastW, cur2};
            };

            if (hr.vs[u].end == NODE && (hr.vs[u].key.m & 1) == 0 && hr.vs[u].lo < hr.vs[u].hi) {
                const auto& r0 = hr.reps[hr.vs[u].lo];
                for (Id j = r0.lo; j < r0.hi; ++j) {
                    const auto& q = hr.reqs[j];
                    if (live(q.a) || (q.b != NIL && live(q.b))) continue;
                    Id startChild = (q.b != NIL && death[q.b] > death[q.a]) ? q.b : q.a;
                    auto [lastW, baseB] = traceDeadChain(startChild);
                    std::cout << "  [Move-Branch Blocker] root-col " << int(q.move + 1)
                              << " var " << int(q.variant)
                              << " -> lastW=" << (lastW == NIL ? std::string("NIL") : hr.label(hr.vs[lastW].key))
                              << " | base=" << (baseB == NIL ? std::string("NIL") : hr.label(hr.vs[baseB].key))
                              << " [" << (baseB == NIL ? "NIL" : END_NAMES[hr.vs[baseB].end]) << "]\n";
                }
            }

            std::set<Id> visDead;
            std::vector<Id> bfsDead;
            std::vector<Id> frontierW;
            if (death[u] != NIL) { bfsDead.push_back(u); visDead.insert(u); }
            for (size_t bi = 0; bi < bfsDead.size() && bfsDead.size() < 200000; ++bi) {
                Id cu = bfsDead[bi];
                if (hr.vs[cu].end != NODE) continue;
                const auto& vv = hr.vs[cu];
                bool isW = (vv.key.m & 1) != 0;
                if (!isW) {
                    if (vv.lo < vv.hi) {
                        const auto& rr = hr.reps[vv.lo];
                        for (Id j = rr.lo; j < rr.hi; ++j) {
                            const auto& q = hr.reqs[j];
                            if (death[q.a] >= death[cu] || (q.b != NIL && death[q.b] >= death[cu])) continue;
                            if (visDead.insert(q.a).second) bfsDead.push_back(q.a);
                            if (q.b != NIL && visDead.insert(q.b).second) bfsDead.push_back(q.b);
                        }
                    }
                } else {
                    bool allRepliesHitNoBank = (vv.lo < vv.hi);
                    for (Id x = vv.lo; x < vv.hi; ++x) {
                        const auto& rr = hr.reps[x];
                        bool replyDirectNB = false;
                        Req ch{NIL, NIL, 0, 0};
                        bool hv = false;
                        Id st = NIL;
                        for (Id j = rr.lo; j < rr.hi; ++j) {
                            const auto& a = hr.reqs[j];
                            if (hr.vs[a.a].end == NO_BANK && (a.b == NIL || hr.vs[a.b].end == NO_BANK)) {
                                replyDirectNB = true;
                            }
                            if (death[a.a] >= death[cu] || (a.b != NIL && death[a.b] >= death[cu])) continue;
                            Id rnk = std::max(death[a.a], a.b == NIL ? Id(0) : death[a.b]);
                            if (!hv || rnk < st) { ch = a; hv = true; st = rnk; }
                        }
                        if (!replyDirectNB) allRepliesHitNoBank = false;
                        if (hv) {
                            if (visDead.insert(ch.a).second) bfsDead.push_back(ch.a);
                            if (ch.b != NIL && visDead.insert(ch.b).second) bfsDead.push_back(ch.b);
                        }
                    }
                    if (allRepliesHitNoBank) frontierW.push_back(cu);
                }
            }
            auto stoneCount = [&](const Key& kk) {
                FP fp = posOf(kk);
                int s = 0; for (int c = 0; c < 6; ++c) s += int(fp.len[c]);
                return std::make_pair(int(fp.h), s);
            };
            std::sort(frontierW.begin(), frontierW.end(), [&](Id a, Id b) {
                return stoneCount(hr.vs[a].key.k) < stoneCount(hr.vs[b].key.k);
            });
            std::cout << "  [All Frontier W-NO_BANK Blockers (" << frontierW.size() << " total, up to 24 shown)]:\n";
            for (size_t fi = 0; fi < frontierW.size() && fi < 24; ++fi) {
                Id wid = frontierW[fi];
                std::cout << "    frontierW: " << hr.label(hr.vs[wid].key) << "\n";
            }
        }

        if (witness) {
            bool anyLiveRoot = false;
            for (auto [name, j] : roots) if (live(j)) anyLiveRoot = true;
            std::string outPath = witnessFile;
            if (!witnessDir.empty() && !batchLabel.empty()) {
                outPath = witnessDir + "/witness_" + batchLabel + ".txt";
            }
            if (anyLiveRoot || !outPath.empty() || focusStdin) {
                std::ofstream wf;
                std::ostream* out = &std::cout;
                if (!outPath.empty()) {
                    if (!anyLiveRoot && !witnessDir.empty()) {
                        // Skip writing empty 0-state files per isolated target unless surviving!
                    } else {
                        wf.open(outPath);
                        if (!wf) fail("cannot open witness output file " + outPath);
                        out = &wf;
                    }
                }
                if (out == &std::cout || wf.is_open()) {
                    // Self-contained unfolded exporter:
                    // Keyed by (mode=(c?2:0)|(w?1:0), canon Key, lcEntryIdx or SIZE_MAX)
                    // Wait: two localCProofs should not share conflicting strategies if we pick a deterministic first localCIdx per Key,
                    // because localCMemo maps Key -> unique verified LocalCEntry index!
                    struct ExpEdge {
                        int chosenMove = -1; // >=0 on W nodes, -1 on B nodes, -2 on CAST_CTOG
                        int move = 0;        // 1..6 (0 for CAST_CTOG)
                        int var = 0;
                        Id dst = NIL;
                        std::string kind;    // RAW_G, MUG, RAW_C, MUCOL, CTOG, CAST_CTOG
                        int mir = 0;
                        std::string witness;
                    };
                    struct ExpNode {
                        Id id = 0;
                        TypedKey tk;
                        EndKind end = NODE;
                        std::string extraSrc;
                        std::vector<ExpEdge> edges;
                    };
                    std::unordered_map<TypedKey, Id, TypedKeyHash> expIds;
                    std::vector<ExpNode> expNodes;
                    std::vector<Id> qTodo;
                    std::map<std::string, size_t> endStats, edgeStats, tableRefs, certExtRefs;
                    size_t upgradedToPairLeaf = 0;

                    auto evalConcreteLeaf = [&](const FP& p, bool w, bool c, const Key& kc, std::string& srcOut) -> EndKind {
                        return hr.evalStrictLeaf(p, w, c, kc, srcOut);
                    };

                    auto getOrCreateExp = [&](const FP& pNorm, bool w, bool c, bool forceConcrete) -> Id {
                        Key kc = canon(pNorm);
                        TypedKey tk{kc, uint8_t((w ? 1 : 0) + (c ? 2 : 0))};
                        auto it = expIds.find(tk);
                        if (it != expIds.end()) return it->second;
                        FP pc = posOf(kc);
                        std::string srcOut;
                        EndKind ek = evalConcreteLeaf(pc, w, c, kc, srcOut);
                        if (ek != NODE) {
                            // Count if original HybridRunner thought it was PLAIN/GUARDED/CLAIM/SETTLED_G
                            if (ek == PAIR_LEAF) {
                                EndKind orig = hr.evalTerm(pc, w, c, kc);
                                if (orig == PLAIN_PAIR || orig == GUARDED_PAIR || orig == CLAIM || orig == SETTLED_G) ++upgradedToPairLeaf;
                            }
                        }
                        if (forceConcrete && ek == NODE) {
                            // Check if this came from SettledGStore or LocalCStore, else remains NODE to be unfolded!
                        }
                        Id nid = Id(expNodes.size());
                        expIds.emplace(tk, nid);
                        expNodes.push_back(ExpNode{nid, tk, ek, srcOut, {}});
                        qTodo.push_back(nid);
                        return nid;
                    };

                    auto fmtRS = [](const std::vector<int>& rs) -> std::string {
                        if (rs.empty()) return "-";
                        std::string s;
                        for (size_t i = 0; i < rs.size(); ++i) {
                            if (i) s += ",";
                            s += std::to_string(rs[i]);
                        }
                        return s;
                    };
                    auto fmtKs = [](const std::vector<std::array<int, 6>>& ks) -> std::string {
                        if (ks.empty()) return "-";
                        std::string s;
                        for (size_t i = 0; i < ks.size(); ++i) {
                            if (i) s += ";";
                            for (int c = 0; c < 6; ++c) {
                                if (c) s += ",";
                                s += std::to_string(ks[i][c]);
                            }
                        }
                        return s;
                    };

                    auto makeGEdge = [&](const FP& q, bool nextW, int chosenMove, int mv, int vr) -> ExpEdge {
                        FP red; bool mir = false; std::vector<int> rs;
                        muGWithWitness(q, red, mir, rs);
                        Id dst = getOrCreateExp(red, nextW, false, false);
                        ExpEdge e;
                        e.chosenMove = chosenMove; e.move = mv; e.var = vr; e.dst = dst;
                        e.kind = rs.empty() ? "RAW_G" : "MUG";
                        e.mir = mir ? 1 : 0;
                        e.witness = fmtRS(rs);
                        return e;
                    };
                    auto makeGRawEdge = [&](const FP& q, bool nextW, int chosenMove, int mv, int vr) -> ExpEdge {
                        bool mir = false;
                        canon(q, &mir);
                        Id dst = getOrCreateExp(q, nextW, false, true);
                        ExpEdge e;
                        e.chosenMove = chosenMove; e.move = mv; e.var = vr; e.dst = dst;
                        e.kind = "RAW_G";
                        e.mir = mir ? 1 : 0;
                        e.witness = "-";
                        return e;
                    };
                    auto makeCEdge = [&](const FP& q, bool nextW, int chosenMove, int mv, int vr, bool forceRaw = false) -> ExpEdge {
                        if (forceRaw) {
                            bool mir = false; canon(q, &mir);
                            Id dst = getOrCreateExp(q, nextW, true, true);
                            ExpEdge e;
                            e.chosenMove = chosenMove; e.move = mv; e.var = vr; e.dst = dst;
                            e.kind = "RAW_C"; e.mir = mir ? 1 : 0; e.witness = "-";
                            return e;
                        }
                        FP red; bool mir = false; std::vector<std::array<int, 6>> ks;
                        muColWithWitness(q, red, mir, ks);
                        Id dst = getOrCreateExp(red, nextW, true, false);
                        ExpEdge e;
                        e.chosenMove = chosenMove; e.move = mv; e.var = vr; e.dst = dst;
                        e.kind = ks.empty() ? "RAW_C" : "MUCOL";
                        e.mir = mir ? 1 : 0;
                        e.witness = fmtKs(ks);
                        return e;
                    };
                    auto makeCToGEdge = [&](const FP& q, bool nextW, int chosenMove, int mv, int vr) -> ExpEdge {
                        if (!hr.safeCtoGGate(q)) fail("makeCToGEdge called when safeCtoGGate is false");
                        FP red; bool mir = false; std::vector<int> rs;
                        muGWithWitness(q, red, mir, rs);
                        Id dst = getOrCreateExp(red, nextW, false, false);
                        ExpEdge e;
                        e.chosenMove = chosenMove; e.move = mv; e.var = vr; e.dst = dst;
                        e.kind = "CTOG";
                        e.mir = mir ? 1 : 0;
                        e.witness = fmtRS(rs);
                        return e;
                    };

                    std::vector<std::pair<std::string, Id>> expRoots;
                    for (auto [name, j] : roots) {
                        if (live(j)) {
                            const auto& origTK = hr.vs[j].key;
                            Id rid = getOrCreateExp(posOf(origTK.k), (origTK.m & 1) != 0, (origTK.m & 2) != 0, false);
                            expRoots.push_back({name, rid});
                        }
                    }

                    for (size_t i = 0; i < qTodo.size(); ++i) {
                        Id eid = qTodo[i];
                        ExpNode nd = expNodes[eid]; // copy since vector may reallocate
                        if (nd.end != NODE) continue;

                        bool w = (nd.tk.m & 1) != 0;
                        bool c = (nd.tk.m & 2) != 0;
                        Key kc = nd.tk.k;
                        FP p = posOf(kc);
                        std::vector<ExpEdge> outEdges;

                        if (!c) {
                            // G-mode node: check if settledGB covers it (preferred or via HybridRunner)
                            auto hrIt = hr.ids.find(nd.tk);
                            bool hrLiveNode = (hrIt != hr.ids.end() && live(hrIt->second) && hr.vs[hrIt->second].end == NODE);
                            if (hrLiveNode) {
                                const auto& hv = hr.vs[hrIt->second];
                                bool foundGroup = false;
                                for (Id x = hv.lo; x < hv.hi; ++x) {
                                    const auto& r = hr.reps[x];
                                    bool ok = true;
                                    for (Id y = r.lo; y < r.hi; ++y) {
                                        if (!live(hr.reqs[y].a) && !live(hr.reqs[y].b)) { ok = false; break; }
                                    }
                                    if (!ok) continue;
                                    int cm = (w ? int(r.move) + 1 : -1);
                                    for (Id y = r.lo; y < r.hi; ++y) {
                                        const auto& a = hr.reqs[y];
                                        FP V[2];
                                        int nv = variantsG(p, int(a.move), w ? 'W' : 'B', V);
                                        if (int(a.variant) >= nv) fail("G variant index out of range");
                                        const FP& q = V[a.variant];
                                        bool choseA = live(a.a);
                                        Id hid = choseA ? a.a : a.b;
                                        bool targetIsC = (hr.vs[hid].key.m & 2) != 0;
                                        if (!targetIsC) outEdges.push_back(makeGEdge(q, !w, cm, int(a.move) + 1, int(a.variant)));
                                        else outEdges.push_back(makeCEdge(q, !w, cm, int(a.move) + 1, int(a.variant)));
                                    }
                                    foundGroup = true;
                                    break;
                                }
                                if (!foundGroup) fail("G hrLiveNode no winning group");
                            } else if (!w) {
                                long idx = findSortedKey(bankG, kc);
                                bool inSettled = (idx >= 0 && settledGB[size_t(idx)]);
                                if (!inSettled) {
                                    auto mit = hr.localGMemo.find(kc);
                                    if (mit == hr.localGMemo.end() || mit->second == SIZE_MAX) fail("unfolded G B node missing from HybridRunner, settledGB & localG");
                                }
                                FP V1[2];
                                for (int mv = 0; mv < 6; ++mv) if (p.len[mv] < p.h) {
                                    int nv = variantsG(p, mv, 'B', V1);
                                    for (int vr = 0; vr < nv; ++vr) {
                                        if (fourOf(V1[vr], 'B') || fullFP(V1[vr])) fail("illegal settledGB/localG child");
                                        outEdges.push_back(makeGEdge(V1[vr], true, -1, mv + 1, vr));
                                    }
                                }
                            } else {
                                long jw = findSortedKey(settledStore.twKeys, kc);
                                int d = -1;
                                if (jw >= 0 && settledStore.wBestCol[size_t(jw)] >= 0) {
                                    d = int(settledStore.wBestCol[size_t(jw)]);
                                } else {
                                    for (const auto& entry : hr.localGStore) {
                                        auto wit = entry.wNodes.find(kc);
                                        if (wit != entry.wNodes.end() && !wit->second.isImmLeaf) {
                                            d = wit->second.bestCol; break;
                                        }
                                    }
                                    if (d < 0) fail("unfolded G W node missing from HybridRunner, twKeys & localGStore");
                                }
                                FP V2[2];
                                int nv = variantsG(p, d, 'W', V2);
                                for (int vr = 0; vr < nv; ++vr) {
                                    const FP& q = V2[vr];
                                    std::string tmpSrc;
                                    bool rawIsLeaf = (evalConcreteLeaf(q, false, false, canon(q), tmpSrc) != NODE);
                                    if (rawIsLeaf && q.h <= 20) {
                                        outEdges.push_back(makeGRawEdge(q, false, d + 1, d + 1, vr));
                                    } else {
                                        Key kgq = canon(muG(q));
                                        long ib = findSortedKey(bankG, kgq);
                                        bool okS = (ib >= 0 && settledGB[size_t(ib)]);
                                        auto mit = hr.localGMemo.find(kgq);
                                        bool okL = (mit != hr.localGMemo.end() && mit->second != SIZE_MAX);
                                        if (!okS && !okL) fail("settledG G W child neither raw leaf, settledGB nor localGStore");
                                        outEdges.push_back(makeGEdge(q, false, d + 1, d + 1, vr));
                                    }
                                }
                            }
                        } else {
                            // C-mode node
                            auto hrIt = hr.ids.find(nd.tk);
                            bool hrLiveNode = (hrIt != hr.ids.end() && live(hrIt->second) && hr.vs[hrIt->second].end == NODE);
                            if (hrLiveNode) {
                                const auto& hv = hr.vs[hrIt->second];
                                bool foundGroup = false;
                                for (Id x = hv.lo; x < hv.hi; ++x) {
                                    const auto& r = hr.reps[x];
                                    bool ok = true;
                                    for (Id y = r.lo; y < r.hi; ++y) {
                                        if (!live(hr.reqs[y].a) && !live(hr.reqs[y].b)) { ok = false; break; }
                                    }
                                    if (!ok) continue;
                                    int cm = (w ? int(r.move) + 1 : -1);
                                    for (Id y = r.lo; y < r.hi; ++y) {
                                        const auto& a = hr.reqs[y];
                                        std::vector<FP> vv;
                                        variantsColFast(p, int(a.move), w ? 'W' : 'B', vv);
                                        if (int(a.variant) >= int(vv.size())) fail("C variant index out of range");
                                        const FP& q = vv[a.variant];
                                        // Check if aRaw fired (see appendReply line 2644)
                                        bool choseA = live(a.a);
                                        Id hid = choseA ? a.a : a.b;
                                        const auto& tkDst = hr.vs[hid].key;
                                        bool targetIsC = (tkDst.m & 2) != 0;
                                        if (!targetIsC) {
                                            outEdges.push_back(makeCToGEdge(q, !w, cm, int(a.move) + 1, int(a.variant)));
                                        } else if (comparableH16 && w && q.h <= 20 && tkDst.k == canon(q)) {
                                            std::string tmpS;
                                            if (evalConcreteLeaf(posOf(canon(q)), false, true, canon(q), tmpS) != NODE ||
                                                hr.vs[hid].end == LOCAL_C_CLOSURE) {
                                                outEdges.push_back(makeCEdge(q, false, cm, int(a.move) + 1, int(a.variant), true));
                                            } else {
                                                outEdges.push_back(makeCEdge(q, !w, cm, int(a.move) + 1, int(a.variant), false));
                                            }
                                        } else {
                                            outEdges.push_back(makeCEdge(q, !w, cm, int(a.move) + 1, int(a.variant), false));
                                        }
                                    }
                                    foundGroup = true;
                                    break;
                                }
                                if (!foundGroup) fail("C hrLiveNode no winning group");
                            } else if (!w) {
                                // Must be in localCProofs
                                auto mit = hr.localCMemo.find(kc);
                                if (mit == hr.localCMemo.end() || mit->second == SIZE_MAX) fail("C B node missing from HybridRunner & localCProofs");
                                const auto& entry = hr.localCStore[mit->second];
                                auto bit = entry.bNodes.find(kc);
                                if (bit == entry.bNodes.end()) fail("C B key missing from LocalCEntry");
                                if (bit->second.isCToG) {
                                    // Zero-move CAST_CTOG reduction to G B canon(muG(p))
                                    FP red; bool mir = false; std::vector<int> rs;
                                    if (!hr.safeCtoGGate(p)) fail("localC CAST_CTOG failed safeCtoGGate");
                                    muGWithWitness(p, red, mir, rs);
                                    Id dst = getOrCreateExp(red, false, false, false);
                                    ExpEdge e;
                                    e.chosenMove = -2; e.move = 0; e.var = 0; e.dst = dst;
                                    e.kind = "CAST_CTOG"; e.mir = mir ? 1 : 0; e.witness = fmtRS(rs);
                                    outEdges.push_back(std::move(e));
                                } else {
                                    for (int mv = 0; mv < 6; ++mv) if (p.len[mv] < p.h) {
                                        std::vector<FP> vv;
                                        variantsColFast(p, mv, 'B', vv);
                                        for (int vr = 0; vr < int(vv.size()); ++vr) {
                                            if (fourOf(vv[vr], 'B') || fullFP(vv[vr])) fail("illegal localC child");
                                            outEdges.push_back(makeCEdge(vv[vr], true, -1, mv + 1, vr, false));
                                        }
                                    }
                                }
                            } else {
                                // C W node from localCStore
                                bool foundW = false;
                                int bestCol = -1;
                                for (const auto& entry : hr.localCStore) {
                                    auto wit = entry.wNodes.find(kc);
                                    if (wit != entry.wNodes.end() && !wit->second.isImmLeaf) {
                                        bestCol = wit->second.bestCol; foundW = true; break;
                                    }
                                }
                                if (!foundW || bestCol < 0) fail("C W node missing from HybridRunner & localCStore");
                                std::vector<FP> vv;
                                variantsColFast(p, bestCol, 'W', vv);
                                for (int vr = 0; vr < int(vv.size()); ++vr) {
                                    const FP& q = vv[vr];
                                    std::string tmpS;
                                    bool immC = (evalConcreteLeaf(q, false, true, canon(q), tmpS) != NODE);
                                    Key kgq = canon(muG(q));
                                    long isg = (!immC && hybridMode && hr.safeCtoGGate(q) && usePreSettleG && !settledGB.empty())
                                        ? findSortedKey(bankG, kgq) : -1L;
                                    bool immG = (!immC && hybridMode && hr.safeCtoGGate(q) &&
                                                 (evalConcreteLeaf(posOf(kgq), false, false, kgq, tmpS) != NODE ||
                                                  (isg >= 0 && settledGB[size_t(isg)])));
                                    if (immC) {
                                        outEdges.push_back(makeCEdge(q, false, bestCol + 1, bestCol + 1, vr, true));
                                    } else if (immG) {
                                        outEdges.push_back(makeCToGEdge(q, false, bestCol + 1, bestCol + 1, vr));
                                    } else {
                                        outEdges.push_back(makeCEdge(q, false, bestCol + 1, bestCol + 1, vr, false));
                                    }
                                }
                            }
                        }
                        expNodes[eid].edges = std::move(outEdges);
                    }

                    for (const auto& rp : expRoots) {
                        (*out) << "PROOF_ROOT " << rp.first << " " << rp.second << "\n";
                    }
                    for (const auto& nd : expNodes) {
                        std::string mstr = (nd.tk.m & 2) ? "C" : "G";
                        std::string wTurn = (nd.tk.m & 1) ? "W" : "B";
                        (*out) << "PROOF_STATE " << nd.id << " " << mstr << " " << wTurn << " "
                               << formatFP(posOf(nd.tk.k)) << " " << END_NAMES[nd.end];
                        if (!nd.extraSrc.empty()) (*out) << " " << nd.extraSrc;
                        (*out) << "\n";
                        endStats[mstr + " " + END_NAMES[nd.end]]++;
                        if (nd.end == SW_TABLE_CERT && !nd.extraSrc.empty()) tableRefs[nd.extraSrc]++;
                        if (nd.end == CERTIFIED_LOCAL_W) certExtRefs[nd.extraSrc.empty() ? "unknown" : nd.extraSrc]++;
                        for (const auto& e : nd.edges) {
                            (*out) << "PROOF_EDGE " << nd.id << " " << e.chosenMove << " " << e.move << " "
                                   << e.var << " " << e.dst << " " << e.kind << " " << e.mir << " " << e.witness << "\n";
                            edgeStats[e.kind]++;
                        }
                    }
                    (*out) << "PROOF_N " << expNodes.size() << "\n";
                    if (!outPath.empty() && wf.is_open()) {
                        std::cout << "exported UNFOLDED proof witness (" << expNodes.size() << " states, upgraded_to_pair_leaf="
                                  << upgradedToPairLeaf << ") to " << outPath << "\n";
                        std::cout << "  [Unfolded EndStats]";
                        for (const auto& kv : endStats) std::cout << " " << kv.first << "=" << kv.second;
                        std::cout << "\n  [Unfolded EdgeStats]";
                        for (const auto& kv : edgeStats) std::cout << " " << kv.first << "=" << kv.second;
                        if (!tableRefs.empty()) {
                            std::cout << "\n  [Referenced SW Tables (" << tableRefs.size() << ")]";
                            for (const auto& kv : tableRefs) std::cout << " " << kv.first << "(" << kv.second << ")";
                        }
                        if (!certExtRefs.empty()) {
                            std::cout << "\n  [Referenced CertExt/LocalW]";
                            for (const auto& kv : certExtRefs) std::cout << " " << kv.first << "(" << kv.second << ")";
                        }
                        std::cout << "\n";
                    }
                }
            }
        }

        for (auto [name, root] : roots) {
            std::cout << "OPTIMISTIC " << rootH << ":" << name << " "
                      << (optOk[root] ? "SURVIVES" : "ELIMINATED") << " rounds " << optRounds << "\n";
        }
    };

    if (isolateTargets && inputs.size() > 1) {
        for (const auto& inp : inputs) {
            runBatch({inp}, inp.tag);
        }
    } else {
        runBatch(inputs, "");
    }
    return 0;
}
