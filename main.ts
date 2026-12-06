// CUBEFALL — the cube that fights back: a deterministic two-phase (Kociemba)
// solver that keeps searching past its first solution. The search core
// (solver.c, compiled to solver.wasm) drives each cube into the G1 subgroup
// guided by exact pattern databases, answers most phase-2 endpoints from a
// breadth-first ball of exact distances within 8 moves of solved, and
// finishes the rest with memoized IDA*. Every cube is attacked from all 48
// views (every rotation, each with its inverse) and the node budget flows
// to the cubes sitting furthest above their lower bound. Work is counted
// in search nodes only, never the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const HERE = dirname(fileURLToPath(import.meta.url));

// ---------- cubie model (facelet parsing + view transforms) ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const QT = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
function applyCubie(c, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[m.cp[i]]; co[i] = (c.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[m.ep[i]]; eo[i] = (c.eo[m.ep[i]] + m.eo[i]) & 1; }
  return { cp, co, ep, eo };
}
const ID_CUBIE = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = ID_CUBIE;
  for (let p = 0; p < 3; p++) { cur = applyCubie(cur, QT[f]); MOVES.push(cur); }
}
function parseFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const a = s[CF[i][0]], b = s[CF[i][1]], c = s[CF[i][2]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const col = CCOL[k];
      if ((col[0] === a || col[1] === a || col[2] === a) && (col[0] === b || col[1] === b || col[2] === b) && (col[0] === c || col[1] === c || col[2] === c)) { j = k; break; }
    }
    cp[i] = j;
    co[i] = (a === 'U' || a === 'D') ? 0 : ((b === 'U' || b === 'D') ? 1 : 2);
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = -1;
    for (let k = 0; k < 12; k++) {
      const col = ECOL[k];
      if ((col[0] === a && col[1] === b) || (col[0] === b && col[1] === a)) { j = k; break; }
    }
    ep[i] = j;
    eo[i] = (a === ECOL[j][0]) ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
function invertCubie(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------- views (all 24 rotations, each with its inverse) ----------
const NORMALS = { U: [0, 1, 0], D: [0, -1, 0], R: [1, 0, 0], L: [-1, 0, 0], F: [0, 0, 1], B: [0, 0, -1] };
const FACE_OF_NORMAL = { '0,1,0': 0, '1,0,0': 1, '0,0,1': 2, '0,-1,0': 3, '-1,0,0': 4, '0,0,-1': 5 };
function faceletGeom() {
  const pos = [], nor = [];
  const add = (face, rows) => { for (const p of rows) { pos.push(p); nor.push(NORMALS[face]); } };
  add('U', [[-1, 1, -1], [0, 1, -1], [1, 1, -1], [-1, 1, 0], [0, 1, 0], [1, 1, 0], [-1, 1, 1], [0, 1, 1], [1, 1, 1]]);
  add('R', [[1, 1, 1], [1, 1, 0], [1, 1, -1], [1, 0, 1], [1, 0, 0], [1, 0, -1], [1, -1, 1], [1, -1, 0], [1, -1, -1]]);
  add('F', [[-1, 1, 1], [0, 1, 1], [1, 1, 1], [-1, 0, 1], [0, 0, 1], [1, 0, 1], [-1, -1, 1], [0, -1, 1], [1, -1, 1]]);
  add('D', [[-1, -1, 1], [0, -1, 1], [1, -1, 1], [-1, -1, 0], [0, -1, 0], [1, -1, 0], [-1, -1, -1], [0, -1, -1], [1, -1, -1]]);
  add('L', [[-1, 1, -1], [-1, 1, 0], [-1, 1, 1], [-1, 0, -1], [-1, 0, 0], [-1, 0, 1], [-1, -1, -1], [-1, -1, 0], [-1, -1, 1]]);
  add('B', [[1, 1, -1], [0, 1, -1], [-1, 1, -1], [1, 0, -1], [0, 0, -1], [-1, 0, -1], [1, -1, -1], [0, -1, -1], [-1, -1, -1]]);
  return { pos, nor };
}
const GEOM = faceletGeom();
const GEOM_INDEX = new Map();
for (let i = 0; i < 54; i++) GEOM_INDEX.set(GEOM.pos[i].join(',') + '|' + GEOM.nor[i].join(','), i);
function matVec(M, v) { return [M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2], M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2], M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2]]; }
function matInv(M) { return [[M[0][0], M[1][0], M[2][0]], [M[0][1], M[1][1], M[2][1]], [M[0][2], M[1][2], M[2][2]]]; }
function makeView(M) {
  const perm = new Array(54);
  const Minv = matInv(M);
  for (let i = 0; i < 54; i++) {
    const p = matVec(Minv, GEOM.pos[i]);
    const n = matVec(Minv, GEOM.nor[i]);
    perm[i] = GEOM_INDEX.get(p.join(',') + '|' + n.join(','));
  }
  const faceMap = [];
  const normalsByFace = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  for (let f = 0; f < 6; f++) faceMap.push(FACE_OF_NORMAL[matVec(Minv, normalsByFace[f]).join(',')]);
  return { perm, faceMap };
}
function allRotations() {
  const mats = [];
  for (const a of [0, 1, 2]) for (const b of [0, 1, 2]) for (const c of [0, 1, 2]) {
    if (a === b || b === c || a === c) continue;
    for (const sa of [1, -1]) for (const sb of [1, -1]) for (const sc of [1, -1]) {
      const M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
      M[0][a] = sa; M[1][b] = sb; M[2][c] = sc;
      const det = M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
      if (det === 1) mats.push(M);
    }
  }
  return mats;
}
const VIEWS = [];
for (const M of allRotations()) {
  const isIdentity = M[0][0] === 1 && M[1][1] === 1 && M[2][2] === 1;
  const udAxis = Math.abs(M[1][1]) === 1;
  VIEWS.push({ view: isIdentity ? null : makeView(M), inverse: false, udAxis, isIdentity });
  VIEWS.push({ view: isIdentity ? null : makeView(M), inverse: true, udAxis, isIdentity });
}
// Identity first, then rotations that keep the UD axis (they preserve the
// G1 subgroup while reshuffling phase-2 endpoints), then the rest.
VIEWS.sort((a, b) => (b.isIdentity - a.isIdentity) || (b.udAxis - a.udAxis));
function viewCubie(facelets, v) {
  let s = facelets;
  if (v.view) {
    const arr = new Array(54);
    for (let i = 0; i < 54; i++) arr[i] = s[v.view.perm[i]];
    s = arr.join('');
  }
  const c = parseFacelets(s);
  return v.inverse ? invertCubie(c) : c;
}
function unviewMoves(moves, v) {
  let out = moves.slice();
  if (v.inverse) {
    out = out.slice().reverse().map(m => {
      const face = (m / 3) | 0, power = (m % 3) + 1;
      return face * 3 + (power === 2 ? 1 : (power === 1 ? 2 : 0));
    });
  }
  if (v.view) out = out.map(m => v.view.faceMap[(m / 3) | 0] * 3 + (m % 3));
  return out;
}

// ---------- simplification + verification ----------
const AXIS = [0, 1, 2, 0, 1, 2];
function simplify(moves) {
  let arr = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    const out = [];
    for (const m of arr) {
      if (out.length > 0) {
        const last = out[out.length - 1];
        const lf = (last / 3) | 0, mf = (m / 3) | 0;
        if (lf === mf) {
          const power = ((last % 3) + 1 + (m % 3) + 1) % 4;
          out.pop();
          if (power !== 0) out.push(lf * 3 + power - 1);
          changed = true;
          continue;
        }
        if (out.length >= 2) {
          const prev = out[out.length - 2];
          const pf = (prev / 3) | 0;
          if (pf === mf && AXIS[lf] === AXIS[mf]) {
            const power = ((prev % 3) + 1 + (m % 3) + 1) % 4;
            out.splice(out.length - 2, 1);
            if (power !== 0) out.push(mf * 3 + power - 1);
            changed = true;
            continue;
          }
        }
      }
      out.push(m);
    }
    arr = out;
  }
  return arr;
}
function solves(cubie, moves) {
  let c = cubie;
  for (const m of moves) c = applyCubie(c, MOVES[m]);
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
const MOVE_NAMES = [];
for (const f of 'URFDLB') MOVE_NAMES.push(f, f + '2', f + "'");

// ---------- WASM search core ----------
// solver.c exports: inbuf (cp@12, ep@20, co@32, eo@40), outbuf (best@0,
// lb1@4, aborted@8, moves@12), init_tables, solve_init(slot),
// solve_run(slot, nodeBudget, maxPhase1) -> nodes used. The incumbent and
// the phase-2 memo persist across solve_run calls on one slot, so deeper
// maxPhase1 rounds keep improving the same solution.
const wasmBytes = readFileSync(join(HERE, 'solver.wasm'));
const wasm = await WebAssembly.instantiate(wasmBytes, {});
const W = wasm.instance.exports;
W.init_tables();
const INBUF = W.inbuf();
const OUTBUF = W.outbuf();
function wasmSolveInit(slot, cubie) {
  const m = new Uint8Array(W.memory.buffer);
  for (let i = 0; i < 8; i++) { m[INBUF + 12 + i] = cubie.cp[i]; m[INBUF + 32 + i] = cubie.co[i]; }
  for (let i = 0; i < 12; i++) { m[INBUF + 20 + i] = cubie.ep[i]; m[INBUF + 40 + i] = cubie.eo[i]; }
  W.solve_init(slot);
  return new DataView(W.memory.buffer).getInt32(OUTBUF + 4, true);
}
function wasmSolveRun(slot, budget, maxPhase1) {
  const used = W.solve_run(slot, budget, maxPhase1);
  const dv = new DataView(W.memory.buffer);
  const best = dv.getInt32(OUTBUF + 0, true);
  const aborted = dv.getInt32(OUTBUF + 8, true) !== 0;
  const m = new Uint8Array(W.memory.buffer);
  const moves = [];
  if (best < 99) for (let i = 0; i < best; i++) moves.push(m[OUTBUF + 12 + i]);
  return { used, best, aborted, moves };
}

// ---------- per-cube solver ----------
const SLOTS = 16;
class CubeSolver {
  constructor(facelets) {
    this.facelets = facelets;
    this.cubie = parseFacelets(facelets);
    this.best = 99;
    this.bestMoves = null;
    this.used = 0;
    this.lb = 99;
    this.viewStage = new Array(VIEWS.length).fill(0);
    this.viewBest = new Array(VIEWS.length).fill(99);
    this.slotOwner = new Array(SLOTS).fill(-1);
  }
  absorb(vi, res) {
    if (res.best >= 99) return;
    const mapped = unviewMoves(res.moves, VIEWS[vi]);
    if (mapped.length < this.best && solves(this.cubie, mapped)) {
      this.best = mapped.length;
      this.bestMoves = mapped;
    }
  }
  slotFor(vi) {
    const slot = vi % SLOTS;
    if (this.slotOwner[slot] !== vi) {
      const lb = wasmSolveInit(slot, viewCubie(this.facelets, VIEWS[vi]));
      if (lb < this.lb) this.lb = lb;
      this.slotOwner[slot] = vi;
    }
    return slot;
  }
  // Spend up to `budget` nodes: stage 0 = phase-1 depth 12 on every view,
  // stage 1 = depth 13, stage 2 = depth 14 chunks on views still active.
  run(budget) {
    let spent = 0;
    const stages = [
      { maxPhase1: 12, chunk: 2500000, views: 16 },
      { maxPhase1: 13, chunk: 7000000, views: 48 },
      { maxPhase1: 14, chunk: 12000000, views: 48 },
      { maxPhase1: 12, chunk: 2500000, views: 48 },
    ];
    for (let stage = 0; stage < stages.length; stage++) {
      const order = stage === 2
        ? VIEWS.map((_, i) => i).sort((a, b) => this.viewBest[a] - this.viewBest[b]).slice(0, 4)
        : VIEWS.map((_, i) => i).slice(0, stages[stage].views);
      for (const vi of order) {
        if (spent >= budget) break;
        if (this.viewStage[vi] > stage) continue;
        if (this.best <= 16) break;
        if (stage === 1 && this.viewBest[vi] > this.best) continue;
        if (stage === 2 && this.viewBest[vi] > this.best) continue;
        if (stage === 3 && this.viewStage[vi] > 0) continue;
        const slot = this.slotFor(vi);
        const res = wasmSolveRun(slot, Math.min(stages[stage].chunk, budget - spent), stages[stage].maxPhase1);
        spent += res.used;
        if (res.best < this.viewBest[vi]) this.viewBest[vi] = res.best;
        this.absorb(vi, res);
        if (!res.aborted) this.viewStage[vi] = stage + 1;
      }
      if (spent >= budget) break;
    }
    this.used += spent;
    return spent;
  }
  get gap() { return this.bestMoves ? this.best - 16 : 6; }
  finalMoves() {
    if (!this.bestMoves) return null;
    const simple = simplify(this.bestMoves);
    return (simple.length <= this.bestMoves.length && solves(this.cubie, simple)) ? simple : this.bestMoves;
  }
}

// ---------- main ----------
const TOTAL_NODES = 55000000;
const ids = readdirSync(IN).sort();
const solvers = ids.map(id => new CubeSolver(readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim()));
let totalUsed = 0;
const quick = Math.floor(TOTAL_NODES * 0.25 / ids.length);
for (const s of solvers) totalUsed += s.run(quick);
let remaining = TOTAL_NODES - totalUsed;
while (remaining > 0) {
  const active = solvers.filter(s => s.best > 16);
  if (active.length === 0) break;
  const weights = active.map(s => s.gap * s.gap + 1);
  const wsum = weights.reduce((a, b) => a + b, 0);
  let spentRound = 0;
  for (let i = 0; i < active.length; i++) {
    const share = Math.max(1500000, Math.floor(remaining * weights[i] / wsum));
    spentRound += active[i].run(Math.min(share, remaining - spentRound));
    if (spentRound >= remaining) break;
  }
  if (spentRound === 0) break;
  totalUsed += spentRound;
  remaining -= spentRound;
}
for (let i = 0; i < ids.length; i++) {
  let moves = solvers[i].finalMoves();
  if (!moves) {
    wasmSolveInit(0, solvers[i].cubie);
    const res = wasmSolveRun(0, 30000000, 12);
    moves = res.best < 99 ? res.moves : [];
  }
  mkdirSync(join(OUT, ids[i]), { recursive: true });
  const text = moves.length === 0 ? "U U'\n" : moves.map(m => MOVE_NAMES[m]).join(' ') + '\n';
  writeFileSync(join(OUT, ids[i], 'solution.txt'), text);
}
