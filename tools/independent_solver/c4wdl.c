/* Independent win/draw/loss solver for gravity Connect Four on a 6-column board.
   Written for the 2026-12-02 review; shares no code with the project's tools.
   Bitboard: each column has H playable bits plus one empty sentinel bit.
   Result is for the player to move first (Black): +1 win, 0 draw, -1 loss. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define W 6
static int H;
static uint64_t BOTTOM, BOARD;
static long long nodes = 0;

static inline uint64_t col_mask(int c) { return ((1ULL << H) - 1) << (c * (H + 1)); }

/* empty cells that would complete a four for the stones in `pos` */
static uint64_t winning_cells(uint64_t pos, uint64_t mask) {
  uint64_t r = (pos << 1) & (pos << 2) & (pos << 3);              /* vertical */
  int sh[3] = {H + 1, H, H + 2};                                   /* horizontal, two diagonals */
  for (int k = 0; k < 3; k++) {
    int s = sh[k];
    uint64_t p = (pos << s) & (pos << (2 * s));
    r |= p & (pos << (3 * s));
    r |= p & (pos >> s);
    p = (pos >> s) & (pos >> (2 * s));
    r |= p & (pos << s);
    r |= p & (pos >> (3 * s));
  }
  return r & (BOARD ^ mask);
}
static inline uint64_t playable(uint64_t mask) { return (mask + BOTTOM) & BOARD; }

/* transposition table: key -> bounds on the value in {-1,0,1} */
#define TT_BITS 25
typedef struct { uint64_t key; int8_t lo, hi; } Entry;
static Entry *tt;
static inline Entry *slot(uint64_t key) { return &tt[(key * 0x9E3779B97F4A7C15ULL) >> (64 - TT_BITS)]; }

static const int order[W] = {2, 3, 1, 4, 0, 5};

/* precondition: the player to move cannot win immediately */
static int negamax(uint64_t cur, uint64_t mask, int moves, int alpha, int beta) {
  nodes++;
  uint64_t opp = cur ^ mask;
  uint64_t poss = playable(mask);
  uint64_t oppWin = winning_cells(opp, mask);
  uint64_t forced = poss & oppWin;
  if (forced) {
    if (forced & (forced - 1)) return -1;          /* two immediate threats */
    poss = forced;
  }
  poss &= ~(oppWin >> 1);                          /* never play directly under an opponent threat */
  if (!poss) return -1;
  if (moves >= W * H - 2) return 0;
  uint64_t key = cur + mask + BOTTOM;
  Entry *e = slot(key);
  if (e->key == key) {
    if (e->lo >= beta) return e->lo;
    if (e->hi <= alpha) return e->hi;
    if (e->lo > alpha) alpha = e->lo;
    if (e->hi < beta) beta = e->hi;
    if (alpha >= beta) return alpha;
  }
  int a0 = alpha;
  /* order: more own threats first, then centre */
  uint64_t mv[W]; int sc[W], n = 0;
  for (int i = 0; i < W; i++) {
    uint64_t m = poss & col_mask(order[i]);
    if (!m) continue;
    int s = __builtin_popcountll(winning_cells(cur | m, mask | m));
    int j = n++;
    while (j > 0 && sc[j - 1] < s) { mv[j] = mv[j - 1]; sc[j] = sc[j - 1]; j--; }
    mv[j] = m; sc[j] = s;
  }
  int best = -2;
  for (int i = 0; i < n; i++) {
    int v = -negamax(opp, mask | mv[i], moves + 1, -beta, -alpha);
    if (v > best) best = v;
    if (v > alpha) alpha = v;
    if (alpha >= beta) break;
  }
  int8_t lo = -1, hi = 1;
  if (best >= beta) lo = best;             /* fail high: lower bound */
  else if (best <= a0) hi = best;          /* fail low: upper bound */
  else lo = hi = best;
  if (e->key != key) { e->key = key; e->lo = lo; e->hi = hi; }
  else { if (lo > e->lo) e->lo = lo; if (hi < e->hi) e->hi = hi; }
  return best;
}

int main(int argc, char **argv) {
  H = atoi(argv[1]);
  if (W * (H + 1) > 64) { fprintf(stderr, "board too tall for 64-bit layout\n"); return 2; }
  BOTTOM = 0;
  for (int c = 0; c < W; c++) BOTTOM |= 1ULL << (c * (H + 1));
  BOARD = BOTTOM * ((1ULL << H) - 1);
  tt = calloc(1ULL << TT_BITS, sizeof(Entry));
  clock_t t0 = clock();
  int v;
  if (winning_cells(0, 0) & playable(0)) v = 1;
  else v = negamax(0, 0, 0, -1, 1);
  printf("6x%d  first player (Black) result: %s   nodes=%lld  cpu=%.1fs\n", H,
         v > 0 ? "WIN" : v < 0 ? "LOSS (second player White wins)" : "DRAW", nodes,
         (double)(clock() - t0) / CLOCKS_PER_SEC);
  return 0;
}
