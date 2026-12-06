// CUBEFALL search core: Kociemba two-phase cube search compiled to
// WebAssembly. Phase 1 drives the cube into the G1 subgroup (all
// orientations solved, slice edges in the slice) guided by exact
// (twist,slice), (flip,slice) and (twist,flip) pattern databases.
// Phase 2 finishes inside G1: a breadth-first ball of exact phase-2
// distances within 8 moves of solved answers most endpoints by table
// lookup, and the rest get an IDA* search guided by (cornerPerm,
// slicePerm) and (edgePerm,slicePerm) pattern databases with results
// memoized per endpoint. Work is counted in search nodes only, never
// the clock, so two runs write the same bytes.
#include <stdint.h>
#include <stddef.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef int8_t i8;
typedef int32_t i32;
typedef uint32_t u32;
typedef uint64_t u64;

static void *memset_(void *d, int v, size_t n) { volatile u8 *p = d; for (size_t i = 0; i < n; i++) p[i] = (u8)v; return d; }
// Compiler runtime helpers (struct copies lower to these under -nostdlib).
void *memcpy(void *d, const void *s, size_t n) { volatile u8 *dp = d; const volatile u8 *sp = s; for (size_t i = 0; i < n; i++) dp[i] = sp[i]; return d; }
void *memmove(void *d, const void *s, size_t n) { volatile u8 *dp = d; const volatile u8 *sp = s; if (dp < sp) { for (size_t i = 0; i < n; i++) dp[i] = sp[i]; } else { for (size_t i = n; i > 0; i--) dp[i - 1] = sp[i - 1]; } return d; }
void *memset(void *d, int v, size_t n) { return memset_(d, v, n); }

// ---------- cubie quarter turns U R F D L B ----------
static const u8 QT_CP[6][8] = {
  {3,0,1,2,4,5,6,7},{4,1,2,0,7,5,6,3},{1,5,2,3,0,4,6,7},
  {0,1,2,3,5,6,7,4},{0,2,6,3,4,1,5,7},{0,1,3,7,4,5,2,6}};
static const u8 QT_CO[6][8] = {
  {0,0,0,0,0,0,0,0},{2,0,0,1,1,0,0,2},{1,2,0,0,2,1,0,0},
  {0,0,0,0,0,0,0,0},{0,1,2,0,0,2,1,0},{0,0,1,2,0,0,2,1}};
static const u8 QT_EP[6][12] = {
  {3,0,1,2,4,5,6,7,8,9,10,11},{8,1,2,3,11,5,6,7,4,9,10,0},{0,9,2,3,4,8,6,7,1,5,10,11},
  {0,1,2,3,5,6,7,4,8,9,10,11},{0,1,10,3,4,5,9,7,8,2,6,11},{0,1,2,11,4,5,6,10,8,9,3,7}};
static const u8 QT_EO[6][12] = {
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},{0,1,0,0,0,1,0,0,1,1,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,1,0,0,0,1,0,0,1,1}};

static u8 MV_CP[18][8], MV_CO[18][8], MV_EP[18][12], MV_EO[18][12];
static const int AXIS[6] = {0, 1, 2, 0, 1, 2};

static const i32 FACT[9] = {1,1,2,6,24,120,720,5040,40320};
static i32 perm_coord(const u8 *p, int n) {
  i32 coord = 0;
  for (int i = 0; i < n; i++) { int smaller = 0; for (int j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++; coord += smaller * FACT[n - 1 - i]; }
  return coord;
}
static void perm_from_coord(i32 coord, int n, u8 *p) {
  u8 avail[8]; for (int i = 0; i < n; i++) avail[i] = (u8)i;
  for (int i = 0; i < n; i++) {
    i32 f = FACT[n - 1 - i]; int k = coord / f; coord -= k * f;
    p[i] = avail[k];
    for (int j = k; j < n - 1; j++) avail[j] = avail[j + 1];
  }
}
static i32 binom(int n, int k) { if (k < 0 || n < k) return 0; i32 r = 1; for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1); return r; }
static i32 twist_coord(const u8 *co) { i32 t = 0; for (int i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
static i32 flip_coord(const u8 *eo) { i32 t = 0; for (int i = 10; i >= 0; i--) t = (t << 1) | eo[i]; return t; }
static i32 slice_coord(const u8 *ep) {
  int pos[4], n = 0;
  for (int i = 0; i < 12; i++) if (ep[i] >= 8) pos[n++] = i;
  return binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4);
}
#define SLICE_G1 494 // slice edges at positions 8,9,10,11

typedef struct {
  u8 cp[8], co[8], ep[12], eo[12];
} Cubie;
static void cubie_apply(Cubie *c, int m) {
  Cubie n;
  for (int i = 0; i < 8; i++) { n.cp[i] = c->cp[MV_CP[m][i]]; n.co[i] = (u8)((c->co[MV_CP[m][i]] + MV_CO[m][i]) % 3); }
  for (int i = 0; i < 12; i++) { n.ep[i] = c->ep[MV_EP[m][i]]; n.eo[i] = (u8)((c->eo[MV_EP[m][i]] + MV_EO[m][i]) & 1); }
  *c = n;
}
static int invert_move(int m) {
  int face = m / 3, power = (m % 3) + 1;
  return face * 3 + (power == 2 ? 1 : (power == 1 ? 2 : 0));
}

// ---------- coordinate move tables ----------
static i32 twistMove[2187 * 18];
static i32 flipMove[2048 * 18];
static i32 sliceMove[495 * 18];
static i32 cornerPermMove18[40320 * 18];
static const int P2_MOVES[10] = {0, 1, 2, 9, 10, 11, 4, 7, 13, 16};
static i32 udEdgePermMove[40320 * 10];
static i32 slicePermMove[24 * 10];

static void build_moves(void) {
  for (int f = 0; f < 6; f++) {
    Cubie c = {{0,1,2,3,4,5,6,7},{0,0,0,0,0,0,0,0},{0,1,2,3,4,5,6,7,8,9,10,11},{0,0,0,0,0,0,0,0,0,0,0,0}};
    for (int p = 0; p < 3; p++) {
      Cubie n;
      for (int i = 0; i < 8; i++) { n.cp[i] = c.cp[QT_CP[f][i]]; n.co[i] = (u8)((c.co[QT_CP[f][i]] + QT_CO[f][i]) % 3); }
      for (int i = 0; i < 12; i++) { n.ep[i] = c.ep[QT_EP[f][i]]; n.eo[i] = (u8)((c.eo[QT_EP[f][i]] + QT_EO[f][i]) & 1); }
      c = n;
      int m = f * 3 + p;
      for (int i = 0; i < 8; i++) { MV_CP[m][i] = c.cp[i]; MV_CO[m][i] = c.co[i]; }
      for (int i = 0; i < 12; i++) { MV_EP[m][i] = c.ep[i]; MV_EO[m][i] = c.eo[i]; }
    }
  }
  for (int t = 0; t < 2187; t++) {
    u8 co[8]; int x = t, sum = 0;
    for (int i = 0; i < 7; i++) { co[i] = (u8)(x % 3); sum += co[i]; x /= 3; }
    co[7] = (u8)((3 - (sum % 3)) % 3);
    for (int m = 0; m < 18; m++) {
      u8 nco[8];
      for (int i = 0; i < 8; i++) nco[i] = (u8)((co[MV_CP[m][i]] + MV_CO[m][i]) % 3);
      twistMove[t * 18 + m] = twist_coord(nco);
    }
  }
  for (int t = 0; t < 2048; t++) {
    u8 eo[12]; int sum = 0;
    for (int i = 0; i < 11; i++) { eo[i] = (u8)((t >> i) & 1); sum += eo[i]; }
    eo[11] = (u8)(sum & 1);
    for (int m = 0; m < 18; m++) {
      u8 neo[12];
      for (int i = 0; i < 12; i++) neo[i] = (u8)((eo[MV_EP[m][i]] + MV_EO[m][i]) & 1);
      flipMove[t * 18 + m] = flip_coord(neo);
    }
  }
  for (int t = 0; t < 495; t++) {
    int pos[4], rank = t;
    for (int k = 4; k >= 1; k--) {
      int p = k - 1;
      while (binom(p + 1, k) <= rank) p++;
      pos[k - 1] = p;
      rank -= binom(p, k);
    }
    u8 ep[12];
    int ui = 0, si = 0;
    for (int i = 0; i < 12; i++) {
      int isSlice = 0;
      for (int k = 0; k < 4; k++) if (pos[k] == i) isSlice = 1;
      ep[i] = isSlice ? (u8)(8 + si++) : (u8)(ui++);
    }
    for (int m = 0; m < 18; m++) {
      u8 nep[12];
      for (int i = 0; i < 12; i++) nep[i] = ep[MV_EP[m][i]];
      sliceMove[t * 18 + m] = slice_coord(nep);
    }
  }
  for (int t = 0; t < 40320; t++) {
    u8 cp[8];
    perm_from_coord(t, 8, cp);
    for (int m = 0; m < 18; m++) {
      u8 ncp[8];
      for (int i = 0; i < 8; i++) ncp[i] = cp[MV_CP[m][i]];
      cornerPermMove18[t * 18 + m] = perm_coord(ncp, 8);
    }
  }
  for (int t = 0; t < 40320; t++) {
    u8 p[8];
    perm_from_coord(t, 8, p);
    u8 ep[12];
    for (int i = 0; i < 8; i++) ep[i] = p[i];
    for (int i = 8; i < 12; i++) ep[i] = (u8)i;
    for (int mi = 0; mi < 10; mi++) {
      int m = P2_MOVES[mi];
      u8 nep[12];
      for (int i = 0; i < 12; i++) nep[i] = ep[MV_EP[m][i]];
      udEdgePermMove[t * 10 + mi] = perm_coord(nep, 8);
    }
  }
  for (int t = 0; t < 24; t++) {
    u8 p[4];
    perm_from_coord(t, 4, p);
    u8 ep[12];
    for (int i = 0; i < 8; i++) ep[i] = (u8)i;
    for (int i = 0; i < 4; i++) ep[8 + i] = (u8)(8 + p[i]);
    for (int mi = 0; mi < 10; mi++) {
      int m = P2_MOVES[mi];
      u8 nep[12];
      for (int i = 0; i < 12; i++) nep[i] = ep[MV_EP[m][i]];
      u8 sp[4];
      for (int i = 0; i < 4; i++) sp[i] = (u8)(nep[8 + i] - 8);
      slicePermMove[t * 10 + mi] = perm_coord(sp, 4);
    }
  }
}

// ---------- pattern databases ----------
static u8 pdbTwistSlice[2187 * 495];
static u8 pdbFlipSlice[2048 * 495];
static u8 pdbTwistFlip[2187 * 2048];
static u8 pdbCornerSlice[40320 * 24];
static u8 pdbEdgeSlice[40320 * 24];
static i32 bfsQueue[4500000];

static void build_pdb_twist_slice(void) {
  memset_(pdbTwistSlice, 255, sizeof(pdbTwistSlice));
  int head = 0, tail = 0;
  pdbTwistSlice[SLICE_G1] = 0;
  bfsQueue[tail++] = SLICE_G1;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = pdbTwistSlice[idx];
    i32 tw = idx / 495, sl = idx - tw * 495;
    for (int m = 0; m < 18; m++) {
      i32 nidx = twistMove[tw * 18 + m] * 495 + sliceMove[sl * 18 + m];
      if (pdbTwistSlice[nidx] == 255) { pdbTwistSlice[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}
static void build_pdb_flip_slice(void) {
  memset_(pdbFlipSlice, 255, sizeof(pdbFlipSlice));
  int head = 0, tail = 0;
  pdbFlipSlice[SLICE_G1] = 0;
  bfsQueue[tail++] = SLICE_G1;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = pdbFlipSlice[idx];
    i32 fl = idx / 495, sl = idx - fl * 495;
    for (int m = 0; m < 18; m++) {
      i32 nidx = flipMove[fl * 18 + m] * 495 + sliceMove[sl * 18 + m];
      if (pdbFlipSlice[nidx] == 255) { pdbFlipSlice[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}
static void build_pdb_twist_flip(void) {
  memset_(pdbTwistFlip, 255, sizeof(pdbTwistFlip));
  int head = 0, tail = 0;
  pdbTwistFlip[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = pdbTwistFlip[idx];
    i32 tw = idx / 2048, fl = idx - tw * 2048;
    for (int m = 0; m < 18; m++) {
      i32 nidx = twistMove[tw * 18 + m] * 2048 + flipMove[fl * 18 + m];
      if (pdbTwistFlip[nidx] == 255) { pdbTwistFlip[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}
static void build_pdb_corner_slice(void) {
  memset_(pdbCornerSlice, 255, sizeof(pdbCornerSlice));
  int head = 0, tail = 0;
  pdbCornerSlice[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = pdbCornerSlice[idx];
    i32 cp = idx / 24, sp = idx - cp * 24;
    for (int mi = 0; mi < 10; mi++) {
      i32 nidx = cornerPermMove18[cp * 18 + P2_MOVES[mi]] * 24 + slicePermMove[sp * 10 + mi];
      if (pdbCornerSlice[nidx] == 255) { pdbCornerSlice[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}
static void build_pdb_edge_slice(void) {
  memset_(pdbEdgeSlice, 255, sizeof(pdbEdgeSlice));
  int head = 0, tail = 0;
  pdbEdgeSlice[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = pdbEdgeSlice[idx];
    i32 ep = idx / 24, sp = idx - ep * 24;
    for (int mi = 0; mi < 10; mi++) {
      i32 nidx = udEdgePermMove[ep * 10 + mi] * 24 + slicePermMove[sp * 10 + mi];
      if (pdbEdgeSlice[nidx] == 255) { pdbEdgeSlice[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}

// Exact distance of the corner permutation under all 18 moves
// (ignoring orientation and edges). By the triangle inequality the
// total solution length is at least used + this value at any node.
static u8 cornerDistAll[40320];
static void build_corner_dist_all(void) {
  memset_(cornerDistAll, 255, sizeof(cornerDistAll));
  int head = 0, tail = 0;
  cornerDistAll[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 cp = bfsQueue[head++];
    int d = cornerDistAll[cp];
    for (int m = 0; m < 18; m++) {
      i32 ncp = cornerPermMove18[cp * 18 + m];
      if (cornerDistAll[ncp] == 255) { cornerDistAll[ncp] = (u8)(d + 1); bfsQueue[tail++] = ncp; }
    }
  }
}

// Exact distance of a 6-edge subset (positions + relative permutation)
// under all 18 moves, ignoring orientation and the other edges. Like
// cornerDistAll it lower-bounds the total solution length from any
// node by the triangle inequality.
#define EDGE6_STATES 665280
static u8 edge6DistA[EDGE6_STATES];
static u8 edge6DistB[EDGE6_STATES];
static const u8 EDGE6_A[6] = {0, 1, 2, 3, 4, 5};
static const u8 EDGE6_B[6] = {2, 3, 4, 5, 6, 7};
static i32 edge6_state(const u8 *ep, const u8 *tracked) {
  int pos[6], val[6], n = 0;
  for (int i = 0; i < 12; i++) {
    for (int k = 0; k < 6; k++) {
      if (ep[i] == tracked[k]) { pos[n] = i; val[n] = k; n++; }
    }
  }
  i32 rank = binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4) + binom(pos[4], 5) + binom(pos[5], 6);
  u8 p[6];
  for (int i = 0; i < 6; i++) p[i] = (u8)val[i];
  return rank * 720 + perm_coord(p, 6);
}
static void build_edge6_dist(const u8 *tracked, u8 *table) {
  memset_(table, 255, EDGE6_STATES);
  int head = 0, tail = 0;
  table[0] = 0;
  bfsQueue[tail++] = 0;
  while (head < tail) {
    i32 idx = bfsQueue[head++];
    int d = table[idx];
    i32 rank = idx / 720, pc = idx - rank * 720;
    int pos[6], r = rank;
    for (int k = 6; k >= 1; k--) {
      int p = k - 1;
      while (binom(p + 1, k) <= r) p++;
      pos[k - 1] = p;
      r -= binom(p, k);
    }
    u8 perm[6];
    perm_from_coord(pc, 6, perm);
    u8 ep[12];
    int isTrackedPos[12];
    for (int i = 0; i < 12; i++) isTrackedPos[i] = 0;
    for (int k = 0; k < 6; k++) { ep[pos[k]] = tracked[perm[k]]; isTrackedPos[pos[k]] = 1; }
    int fill = 0;
    for (int i = 0; i < 12; i++) {
      if (isTrackedPos[i]) continue;
      int used = 0;
      while (!used) {
        used = 1;
        for (int k = 0; k < 6; k++) if (tracked[k] == fill) { fill++; used = 0; }
      }
      ep[i] = (u8)fill++;
    }
    for (int m = 0; m < 18; m++) {
      u8 nep[12];
      for (int i = 0; i < 12; i++) nep[i] = ep[MV_EP[m][i]];
      i32 nidx = edge6_state(nep, tracked);
      if (table[nidx] == 255) { table[nidx] = (u8)(d + 1); bfsQueue[tail++] = nidx; }
    }
  }
}

static inline int heur1(i32 twist, i32 flip, i32 slice) {
  int a = pdbTwistSlice[twist * 495 + slice];
  int b = pdbFlipSlice[flip * 495 + slice];
  int c = pdbTwistFlip[twist * 2048 + flip];
  int h = a > b ? a : b;
  return c > h ? c : h;
}
static inline int heur2(i32 cornerPerm, i32 udEdgePerm, i32 slicePerm) {
  int a = pdbCornerSlice[cornerPerm * 24 + slicePerm];
  int b = pdbEdgeSlice[udEdgePerm * 24 + slicePerm];
  return a > b ? a : b;
}
static inline u32 hash64(u64 x) {
  x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
  return (u32)x;
}

// ---------- phase-2 ball: exact distances within 8 moves of solved ----
// Open-addressing hash keyed by (cornerPerm, udEdgePerm, slicePerm);
// value packs the path from solved (8 moves x 4 bits of move index);
// depth lives in its own byte array.
#define BALL_BITS 23
#define BALL_SIZE (1u << BALL_BITS)
#define BALL_MASK (BALL_SIZE - 1)
#define BALL_DEPTH 8
static u64 ballKeys[BALL_SIZE];
static u32 ballVals[BALL_SIZE];
static u8 ballDepthArr[BALL_SIZE];
static i32 ballCount;
static inline u64 ball_key(i32 cp, i32 udp, i32 sp) {
  return ((u64)(u32)cp << 21) | ((u64)(u32)udp << 5) | (u64)(u32)sp;
}
static int ball_get(u64 key, u32 *pathOut) {
  u32 s = hash64(key) & BALL_MASK;
  for (;;) {
    if (ballKeys[s] == 0) return -1;
    if (ballKeys[s] == key + 1) { *pathOut = ballVals[s]; return ballDepthArr[s]; }
    s = (s + 1) & BALL_MASK;
  }
}
// Arena reused after the ball build as the phase-1 transposition
// table (full 64-bit state hash -> shallowest depth visited).
#define P1TT_BITS 23
#define P1TT_SIZE (1u << P1TT_BITS)
static u64 ballQueueKey[P1TT_SIZE];
static u32 ballQueuePath[P1TT_SIZE];
#define P1TT_MASK (P1TT_SIZE - 1)
static u8 p1ttUsed[P1TT_SIZE];
static inline u64 state_hash(i32 twist, i32 flip, i32 slice, i32 cornerPerm, const u8 *ep, int prevFace) {
  u64 h = (u64)(u32)twist | ((u64)(u32)flip << 12) | ((u64)(u32)slice << 23) | ((u64)(u32)cornerPerm << 32);
  for (int i = 0; i < 12; i++) h = h * 1099511628211ULL ^ (u64)(ep[i] + 1);
  h ^= (u64)(prevFace + 1) * 0x9e3779b97f4a7c15ULL;
  h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33;
  return h;
}
static void build_ball(void) {
  memset_(ballKeys, 0, sizeof(ballKeys));
  ballCount = 0;
  int head = 0, tail = 0;
  u64 rootKey = ball_key(0, 0, 0);
  u32 s = hash64(rootKey) & BALL_MASK;
  ballKeys[s] = rootKey + 1;
  ballVals[s] = 0;
  ballDepthArr[s] = 0;
  ballCount++;
  ballQueueKey[tail] = rootKey;
  ballQueuePath[tail] = 0;
  tail++;
  int levelEnd = tail;
  for (int depth = 0; depth < BALL_DEPTH; depth++) {
    while (head < levelEnd) {
      u64 key = ballQueueKey[head];
      u32 path = ballQueuePath[head];
      head++;
      i32 cp = (i32)(key >> 21);
      i32 udp = (i32)((key >> 5) & 65535);
      i32 sp = (i32)(key & 31);
      for (int mi = 0; mi < 10; mi++) {
        i32 ncp = cornerPermMove18[cp * 18 + P2_MOVES[mi]];
        i32 nud = udEdgePermMove[udp * 10 + mi];
        i32 nsp = slicePermMove[sp * 10 + mi];
        u64 nkey = ball_key(ncp, nud, nsp);
        u32 ns = hash64(nkey) & BALL_MASK;
        int exists = 0;
        for (;;) {
          if (ballKeys[ns] == 0) break;
          if (ballKeys[ns] == nkey + 1) { exists = 1; break; }
          ns = (ns + 1) & BALL_MASK;
        }
        if (exists) continue;
        u32 npath = path | ((u32)mi << (4 * depth));
        ballKeys[ns] = nkey + 1;
        ballVals[ns] = npath;
        ballDepthArr[ns] = (u8)(depth + 1);
        ballCount++;
        ballQueueKey[tail] = nkey;
        ballQueuePath[tail] = npath;
        tail++;
      }
    }
    levelEnd = tail;
  }
}

// ---------- search state ----------
typedef struct {
  Cubie root;
  int lb1;
  int best;
  u8 bestMoves[48];
  u8 path1[24];
  u8 path2[24];
  i32 nodes;
  i32 budget;
  int aborted;
  int phase2Bound;
  int phase1Len;
  int maxPhase1;
} Solver;
static Solver solvers[16];
static Solver *svPtr;
#define sv (*svPtr)
static i32 dbgP1Nodes, dbgP2Nodes, dbgEndpoints, dbgBallHits;

// Phase-2 memo: key (cornerPerm, udEdgePerm, slicePerm) -> value >= 0 is
// a known achievable phase-2 length; value < 0 encodes a proven lower
// bound of -value.
#define MEMO_BITS 19
#define MEMO_SIZE (1u << MEMO_BITS)
#define MEMO_MASK (MEMO_SIZE - 1)
static u64 memoKeys[MEMO_SIZE];
static i8 memoVals[MEMO_SIZE];
static int memo_get(u64 key, int *valOut) {
  u32 s = hash64(key) & MEMO_MASK;
  for (;;) {
    if (memoKeys[s] == 0) return 0;
    if (memoKeys[s] == key + 1) { *valOut = memoVals[s]; return 1; }
    s = (s + 1) & MEMO_MASK;
  }
}
static void memo_put(u64 key, int val) {
  u32 s = hash64(key) & MEMO_MASK;
  for (;;) {
    if (memoKeys[s] == 0 || memoKeys[s] == key + 1) { memoKeys[s] = key + 1; memoVals[s] = (i8)val; return; }
    s = (s + 1) & MEMO_MASK;
  }
}

// Phase-2 transposition table: proven-failure depths per
// (cornerPerm, udEdgePerm, slicePerm, previous face).
#define P2TT_BITS 18
#define P2TT_SIZE (1u << P2TT_BITS)
#define P2TT_MASK (P2TT_SIZE - 1)
static u64 p2ttKeys[P2TT_SIZE];
static u8 p2ttDepth[P2TT_SIZE];
static inline u64 p2tt_key(i32 cp, i32 udp, i32 sp, int prevFace) {
  return (ball_key(cp, udp, sp) << 3) | (u64)(prevFace + 1);
}

static int phase2_dfs(i32 cornerPerm, i32 udEdgePerm, i32 slicePerm, int used, int prevFace) {
  if (++sv.nodes > sv.budget) { sv.aborted = 1; return 0; }
  dbgP2Nodes++;
  int h = heur2(cornerPerm, udEdgePerm, slicePerm);
  if (h == 0) {
    sv.best = sv.phase1Len + used;
    for (int i = 0; i < sv.phase1Len; i++) sv.bestMoves[i] = sv.path1[i];
    for (int i = 0; i < used; i++) sv.bestMoves[sv.phase1Len + i] = sv.path2[i];
    return 1;
  }
  int depthLeft = sv.phase2Bound - used;
  if (h > depthLeft) return 0;
  u64 key = p2tt_key(cornerPerm, udEdgePerm, slicePerm, prevFace);
  u32 slot = hash64(key) & P2TT_MASK;
  if (p2ttKeys[slot] == key + 1 && p2ttDepth[slot] >= depthLeft) return 0;
  int prevAxis = prevFace < 0 ? -1 : AXIS[prevFace];
  int om[10], oh[10], n = 0;
  for (int mi = 0; mi < 10; mi++) {
    int m = P2_MOVES[mi];
    int face = m / 3;
    if (AXIS[face] == prevAxis && face <= prevFace) continue;
    int chh = heur2(cornerPermMove18[cornerPerm * 18 + m], udEdgePermMove[udEdgePerm * 10 + mi], slicePermMove[slicePerm * 10 + mi]);
    if (chh > depthLeft - 1) continue;
    int j = n++;
    while (j > 0 && oh[j - 1] > chh) { oh[j] = oh[j - 1]; om[j] = om[j - 1]; j--; }
    oh[j] = chh; om[j] = mi;
  }
  for (int i = 0; i < n; i++) {
    int mi = om[i];
    sv.path2[used] = (u8)P2_MOVES[mi];
    if (phase2_dfs(cornerPermMove18[cornerPerm * 18 + P2_MOVES[mi]], udEdgePermMove[udEdgePerm * 10 + mi], slicePermMove[slicePerm * 10 + mi], used + 1, P2_MOVES[mi] / 3)) return 1;
    if (sv.aborted) return 0;
  }
  if (!(p2ttKeys[slot] == key + 1 && p2ttDepth[slot] >= depthLeft)) {
    p2ttKeys[slot] = key + 1;
    p2ttDepth[slot] = (u8)depthLeft;
  }
  return 0;
}

// Phase 2 at one endpoint: ball lookup first (exact within 8 moves),
// then IDA* bounded by the incumbent with memoization.
static void phase2_at_endpoint(i32 cornerPerm, i32 udEdgePerm, i32 slicePerm, int depth1) {
  u64 key = ball_key(cornerPerm, udEdgePerm, slicePerm);
  u32 ballPath;
  int d2 = ball_get(key, &ballPath);
  if (d2 >= 0) {
    dbgBallHits++;
    if (depth1 + d2 < sv.best) {
      sv.best = depth1 + d2;
      for (int i = 0; i < depth1; i++) sv.bestMoves[i] = sv.path1[i];
      for (int i = 0; i < d2; i++) {
        int mi = (int)((ballPath >> (4 * (d2 - 1 - i))) & 15);
        sv.bestMoves[depth1 + i] = (u8)invert_move(P2_MOVES[mi]);
      }
    }
    return;
  }
  int bound = sv.best - 1 - depth1;
  if (bound > 24) bound = 24;
  if (bound < 0) return;
  int h2 = heur2(cornerPerm, udEdgePerm, slicePerm);
  if (h2 > bound) return;
  int memoVal;
  int searchBound = bound;
  if (memo_get(key, &memoVal)) {
    if (memoVal >= 0) {
      if (memoVal <= bound) searchBound = memoVal;
    } else {
      if (-memoVal > bound) return;
      if (-memoVal > h2) h2 = -memoVal;
    }
  }
  sv.phase1Len = depth1;
  int found = 0;
  for (int b = h2; b <= searchBound && !sv.aborted; b++) {
    sv.phase2Bound = b;
    if (phase2_dfs(cornerPerm, udEdgePerm, slicePerm, 0, -1)) {
      memo_put(key, b);
      found = 1;
      break;
    }
  }
  if (!found && !sv.aborted) {
    if (!(memo_get(key, &memoVal) && memoVal >= 0)) memo_put(key, -(searchBound + 1));
  }
}

static void endpoint_coords(Cubie *c, i32 *cornerPerm, i32 *udEdgePerm, i32 *slicePerm) {
  *cornerPerm = perm_coord(c->cp, 8);
  *udEdgePerm = perm_coord(c->ep, 8);
  u8 sp[4];
  for (int i = 0; i < 4; i++) sp[i] = (u8)(c->ep[8 + i] - 8);
  *slicePerm = perm_coord(sp, 4);
}

static void phase1_dfs(Cubie *c, i32 twist, i32 flip, i32 slice, i32 cornerPerm, int used, int prevFace) {
  if (++sv.nodes > sv.budget) { sv.aborted = 1; return; }
  dbgP1Nodes++;
  int h = heur1(twist, flip, slice);
  int cd = cornerDistAll[cornerPerm];
  if (cd > h) h = cd;
  if (used + h >= sv.best) return;
  if (twist == 0 && flip == 0 && slice == SLICE_G1) {
    dbgEndpoints++;
    i32 cp2, udEdgePerm, slicePerm;
    endpoint_coords(c, &cp2, &udEdgePerm, &slicePerm);
    phase2_at_endpoint(cp2, udEdgePerm, slicePerm, used);
    if (sv.aborted) return;
  }
  if (used == sv.maxPhase1) return;
  if (used + heur1(twist, flip, slice) > sv.maxPhase1) return;
  int prevAxis = prevFace < 0 ? -1 : AXIS[prevFace];
  int om[18], oh[18], n = 0;
  for (int m = 0; m < 18; m++) {
    int face = m / 3;
    if (AXIS[face] == prevAxis && face <= prevFace) continue;
    i32 ntw = twistMove[twist * 18 + m];
    i32 nfl = flipMove[flip * 18 + m];
    i32 nsl = sliceMove[slice * 18 + m];
    int ch1 = heur1(ntw, nfl, nsl);
    if (used + 1 + ch1 > sv.maxPhase1) continue;
    int chh = ch1;
    int ccd = cornerDistAll[cornerPermMove18[cornerPerm * 18 + m]];
    if (ccd > chh) chh = ccd;
    if (used + 1 + chh >= sv.best) continue;
    int j = n++;
    while (j > 0 && oh[j - 1] > chh) { oh[j] = oh[j - 1]; om[j] = om[j - 1]; j--; }
    oh[j] = chh; om[j] = m;
  }
  for (int i = 0; i < n; i++) {
    int m = om[i];
    Cubie next = *c;
    cubie_apply(&next, m);
    sv.path1[used] = (u8)m;
    phase1_dfs(&next, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cornerPermMove18[cornerPerm * 18 + m], used + 1, m / 3);
    if (sv.aborted) return;
  }
}

// ---------- JS interface ----------
// INBUF layout (bytes): cp[8] @12, ep[12] @20, co[8] @32, eo[12] @40.
// OUTBUF layout: best i32 @0, lb1 i32 @4, aborted i32 @8, moves[32] @12,
// nodes i32 @44, p1Nodes @48, p2Nodes @52, endpoints @56, ballHits @60,
// ballCount @64.
static u8 INBUF[64];
static u8 OUTBUF[96];

__attribute__((export_name("inbuf"))) u8 *inbuf(void) { return INBUF; }
__attribute__((export_name("outbuf"))) u8 *outbuf(void) { return OUTBUF; }

__attribute__((export_name("init_tables"))) void init_tables(void) {
  build_moves();
  build_pdb_twist_slice();
  build_pdb_flip_slice();
  build_pdb_twist_flip();
  build_pdb_corner_slice();
  build_pdb_edge_slice();
  build_corner_dist_all();
  build_ball();
  memset_(p2ttKeys, 0, sizeof(p2ttKeys));
}

__attribute__((export_name("solve_init"))) void solve_init(int slot) {
  svPtr = &solvers[slot];
  for (int i = 0; i < 8; i++) { sv.root.cp[i] = INBUF[12 + i]; sv.root.co[i] = INBUF[32 + i]; }
  for (int i = 0; i < 12; i++) { sv.root.ep[i] = INBUF[20 + i]; sv.root.eo[i] = INBUF[40 + i]; }
  sv.lb1 = heur1(twist_coord(sv.root.co), flip_coord(sv.root.eo), slice_coord(sv.root.ep));
  sv.best = 99;
  sv.nodes = 0; sv.budget = 0; sv.aborted = 0;
  memset_(memoKeys, 0, sizeof(memoKeys));
  i32 *out = (i32 *)OUTBUF;
  out[0] = 99;
  out[1] = sv.lb1;
  out[2] = 0;
}

static void write_out(void) {
  i32 *out = (i32 *)OUTBUF;
  out[0] = sv.best;
  out[1] = sv.lb1;
  out[2] = sv.aborted;
  for (int i = 0; i < 32; i++) OUTBUF[12 + i] = sv.bestMoves[i];
  out[11] = sv.nodes;
  out[12] = dbgP1Nodes;
  out[13] = dbgP2Nodes;
  out[14] = dbgEndpoints;
  out[15] = dbgBallHits;
  out[16] = ballCount;
}

// Two-phase search with phase-1 depth at most maxPhase1. The incumbent
// and phase-2 memo persist across calls, so the driver can deepen
// maxPhase1 in rounds. Returns nodes used.
__attribute__((export_name("solve_run"))) i32 solve_run(int slot, i32 budget, i32 maxPhase1) {
  svPtr = &solvers[slot];
  sv.budget = budget;
  sv.nodes = 0;
  sv.aborted = 0;
  sv.maxPhase1 = maxPhase1;
  dbgP1Nodes = 0; dbgP2Nodes = 0; dbgEndpoints = 0; dbgBallHits = 0;
  memset_(ballQueueKey, 0, P1TT_SIZE * sizeof(u64));
  memset_(p1ttUsed, 255, sizeof(p1ttUsed));
  Cubie root = sv.root;
  phase1_dfs(&root, twist_coord(sv.root.co), flip_coord(sv.root.eo), slice_coord(sv.root.ep), perm_coord(sv.root.cp, 8), 0, -1);
  write_out();
  return sv.nodes;
}
