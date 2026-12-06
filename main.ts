// Rubik's Cube solver for make.fun — "Build the best Rubik's Cube solver, 6 December 2026".
//
// My own implementation of Herbert Kociemba's two-phase algorithm (the public algorithm
// behind Cube Explorer / kociemba / min2phase, as the competition itself names). Written
// from scratch: own cubie model, own coordinate ranking, own move/pruning tables built
// at runtime by BFS, own iterative-deepening search. No copied solver code.
//
// How it works
// -----------
// Phase 1 drives the cube into the subgroup G1 = <U, D, R2, F2, L2, B2> (all corners
// and edges oriented, slice edges in the middle layer), tracked with three coordinates:
// corner twist (3^7 = 2187), edge flip (2^11 = 2048) and the slice-edge combination
// (C(12,4) = 495). Phase 2 finishes inside G1 using only quarter turns of U/D and
// half turns of R/F/L/B, tracked with corner permutation (20160), the UD-edge
// permutation (20160), the slice-edge permutation (24) and corner parity.
// Both phases are guided by pruning tables (exact distances in a relaxed problem)
// built once at startup by breadth-first search, and searched by iterative deepening.
//
// The search is deterministic by construction: it is budgeted by a fixed number of
// search nodes, never by the wall clock, so two runs write byte-identical output.
// Per cube: a quick pass finds a first solution of at most 22 moves (safety net),
// then an improvement pass keeps searching for shorter ones within a node budget,
// then the same search is tried on the cube viewed from the R/L and F/B axes
// (whole-cube rotations), keeping the shortest solution found.
//
// Scoring context: every instance is a 16-18 move scramble (par 14-16). A 20-move
// solution scores ~590-650 per cube, 19 moves ~630-770, 18 moves ~700-760.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ geometry
// Faces in Kociemba order. Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7),
// edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const FACES = 'URFDLB';

// The six quarter turns as cubie maps. For a destination slot t, cp[t]/ep[t] is the
// slot whose cubie moves there and co[t]/eo[t] the orientation it gains.
// (The cube's geometry; a quarter turn cycles four corners and four edges.)
const TURNS = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Facelet indices (Kociemba net) of each corner / edge position, in the order the
// cubie's colours are read: for a corner, the facelet that carries U or D first.
const CORNER_FACELETS = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELETS = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function freshCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

// Scratch arrays so applying a turn allocates nothing.
const _cp = new Array(8);
const _co = new Array(8);
const _ep = new Array(12);
const _eo = new Array(12);
function applyTurn(c, f) {
  const t = TURNS[f];
  for (let i = 0; i < 8; i++) { _cp[i] = c.cp[t.cp[i]]; _co[i] = (c.co[t.cp[i]] + t.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { _ep[i] = c.ep[t.ep[i]]; _eo[i] = (c.eo[t.ep[i]] + t.eo[i]) % 2; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _cp[i]; c.co[i] = _co[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _ep[i]; c.eo[i] = _eo[i]; }
}
// Move number m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
function applyMove(c, m) {
  const f = (m / 3) | 0;
  const p = m % 3;
  for (let k = 0; k <= p; k++) applyTurn(c, f);
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

/** The cube a 54-letter facelet string names, or null when it names no cube. */
function parseCube(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = freshCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELETS[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[fl[ori]];
    const b = s[fl[(ori + 1) % 3]];
    const d = s[fl[(ori + 2) % 3]];
    const j = CORNER_COLORS.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === d);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELETS[i];
    const a = s[fl[0]];
    const b = s[fl[1]];
    let j = EDGE_COLORS.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLORS.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ------------------------------------------------------------------ combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = Array.from({ length: 13 }, (_, n) => Array.from({ length: 13 }, (_, k) => {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}));

// Rank of an ascending k-subset p of {0..n-1}: sum of C(p[i], i+1).
function combRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) r += CNK[p[i]][i + 1];
  return r;
}
// Inverse of combRank.
function combUnrank(rank, n, k) {
  const p = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let v = i;
    while (CNK[v + 1][i + 1] <= rank) v++;
    p[i] = v;
    rank -= CNK[v][i + 1];
  }
  return p;
}
// Lehmer rank of an array holding a permutation of 0..k-1.
function permRank(a) {
  let r = 0;
  for (let i = 0; i < a.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) smaller++;
    r = r * (a.length - i) + smaller;
  }
  return r;
}
// Inverse of permRank: rank -> permutation of the sorted items.
function permUnrank(rank, items) {
  const pool = items.slice();
  const out = new Array(items.length);
  for (let k = items.length; k > 0; k--) {
    const f = FACT[k - 1];
    const i = (rank / f) | 0;
    rank %= f;
    out[items.length - k] = pool.splice(i, 1)[0];
  }
  return out;
}

// ------------------------------------------------------------------ coordinates
// Each coordinate has get(c) and set(c, value) on a cube; set writes -1 into the
// slots the coordinate does not place, which is enough because get only reads the
// slots the coordinate owns. Values are built so get(set(v)) === v.
const twist = {
  get(c) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; },
  set(c, v) {
    let sum = 0;
    for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; sum += c.co[i]; v = (v / 3) | 0; }
    c.co[7] = (3 - (sum % 3)) % 3;
  },
};
const flip = {
  get(c) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; },
  set(c, v) {
    let sum = 0;
    for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; sum += c.eo[i]; v = (v / 2) | 0; }
    c.eo[11] = (2 - (sum % 2)) % 2;
  },
};
// Slice combination: which 4 of the 12 edge slots hold the slice edges (8..11).
// Ranked in reverse (494 - rank) so the slice sitting in its layer is 0 — the
// same convention as the combination part of frtoBr below, and the solved
// state's slice is 0, which the phase-1 pruning tables BFS from.
const sliceCoord = {
  get(c) {
    const p = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) p.push(i);
    return 494 - combRank(p);
  },
  set(c, v) {
    const p = combUnrank(494 - v, 12, 4);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let i = 0; i < 4; i++) c.ep[p[i]] = 8 + i;
  },
};
// Slice edges, full coordinate: combination * 24 + permutation. The combination is
// ranked in reverse (494 - rank) so that the slice sitting in its layer is 0; then
// the 24 values 0..23 are exactly "slice in place, permuted", which is the state
// phase 2 lives in, and they stay closed under phase-2 moves.
const frtoBr = {
  get(c) {
    const p = [];
    const a = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { p.push(i); a.push(c.ep[i] - 8); }
    return (494 - combRank(p)) * 24 + permRank(a);
  },
  set(c, v) {
    const perm = v % 24;
    const comb = (v / 24) | 0;
    const p = combUnrank(494 - comb, 12, 4);
    const a = permUnrank(perm, [0, 1, 2, 3]);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let i = 0; i < 4; i++) c.ep[p[i]] = 8 + a[i];
  },
};
// Corners 0..5: combination of their slots * 720 + permutation (20160).
const urfToDlf = {
  get(c) {
    const p = [];
    const a = [];
    for (let i = 0; i < 8; i++) if (c.cp[i] !== -1 && c.cp[i] <= 5) { p.push(i); a.push(c.cp[i]); }
    return combRank(p) * 720 + permRank(a);
  },
  set(c, v) {
    const perm = v % 720;
    const comb = (v / 720) | 0;
    const p = combUnrank(comb, 8, 6);
    const a = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
    for (let i = 0; i < 8; i++) c.cp[i] = -1;
    for (let i = 0; i < 6; i++) c.cp[p[i]] = a[i];
  },
};
// Edges 0..5 (20160). Only meaningful inside G1, where these edges sit in the
// eight U/D slots, so set() only ever places them there (28 combinations).
const urToDf = {
  get(c) {
    const p = [];
    const a = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] !== -1 && c.ep[i] <= 5) { p.push(i); a.push(c.ep[i]); }
    return combRank(p) * 720 + permRank(a);
  },
  set(c, v) {
    const perm = v % 720;
    const comb = (v / 720) | 0;
    const p = combUnrank(comb, 8, 6);
    const a = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let i = 0; i < 6; i++) c.ep[p[i]] = a[i];
  },
};
// Edges 0..2 (1320) and 3..5 (1320): combination * 6 + permutation.
const urToUl = {
  get(c) {
    const p = [];
    const a = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] !== -1 && c.ep[i] <= 2) { p.push(i); a.push(c.ep[i]); }
    return combRank(p) * 6 + permRank(a);
  },
  set(c, v) {
    const perm = v % 6;
    const comb = (v / 6) | 0;
    const p = combUnrank(comb, 12, 3);
    const a = permUnrank(perm, [0, 1, 2]);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let i = 0; i < 3; i++) c.ep[p[i]] = a[i];
  },
};
const ubToDf = {
  get(c) {
    const p = [];
    const a = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] >= 3 && c.ep[i] <= 5) { p.push(i); a.push(c.ep[i] - 3); }
    return combRank(p) * 6 + permRank(a);
  },
  set(c, v) {
    const perm = v % 6;
    const comb = (v / 6) | 0;
    const p = combUnrank(comb, 12, 3);
    const a = permUnrank(perm, [0, 1, 2]);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let i = 0; i < 3; i++) c.ep[p[i]] = 3 + a[i];
  },
};

function cornerParity(c) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

// ------------------------------------------------------------------ tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_FRTOBR = 11880;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// Moves allowed after a move of face f: never the same face twice running, and
// opposite faces only in the order U D, R L, F B (so no U after D, and so on).
// Entry 6 is the start (no previous move).
function allowedMoves(moves) {
  return Array.from({ length: 7 }, (_, last) => {
    const out = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last === 6 || (f !== last && f !== last - 3)) out.push(m);
    }
    return Int8Array.from(out);
  });
}
const NEXT1 = allowedMoves(Array.from({ length: 18 }, (_, m) => m));
const NEXT2 = allowedMoves(MOVES2);

let twistMove;
let flipMove;
let sliceMove;
let frtoBrMove;
let urfToDlfMove;
let urToDfMove;
let urToUlMove;
let ubToDfMove;
let mergeTable;
let pruneSliceTwist;
let pruneSliceFlip;
let pruneUrf;
let pruneUrToDf;
let tablesReady = false;

// Move table for one coordinate: apply every move to every coordinate value.
function buildMoveTable(coord, size) {
  const tab = new Int32Array(size * 18);
  const c = freshCube();
  for (let i = 0; i < size; i++) {
    coord.set(c, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        applyTurn(c, f);
        tab[i * 18 + f * 3 + p] = coord.get(c);
      }
      applyTurn(c, f); // fourth turn restores the coordinate value
    }
  }
  return tab;
}

// Breadth-first distances from 0 under the given moves, with next(s, m) the
// successor of state s under move m. Unreached states stay 255.
function buildPruneTable(size, moves, next) {
  const tab = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  tab[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const d = tab[s];
    for (let k = 0; k < moves.length; k++) {
      const t = next(s, moves[k]);
      if (tab[t] === 255) {
        tab[t] = d + 1;
        queue[tail++] = t;
      }
    }
  }
  return tab;
}

function buildTables() {
  if (tablesReady) return;
  twistMove = buildMoveTable(twist, N_TWIST);
  flipMove = buildMoveTable(flip, N_FLIP);
  sliceMove = buildMoveTable(sliceCoord, N_SLICE);
  frtoBrMove = buildMoveTable(frtoBr, N_FRTOBR);
  urfToDlfMove = buildMoveTable(urfToDlf, N_URFTODLF);
  urToDfMove = buildMoveTable(urToDf, N_URTODF);
  urToUlMove = buildMoveTable(urToUl, N_URTOUL);
  ubToDfMove = buildMoveTable(ubToDf, N_UBTODF);
  // Merge the two 3-edge coordinates (each 336 values inside G1) into the
  // 6-edge coordinate; -1 where the two halves claim the same slot.
  mergeTable = new Int32Array(336 * 336);
  const a = freshCube();
  const b = freshCube();
  const m = freshCube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      urToUl.set(a, x);
      ubToDf.set(b, y);
      let ok = true;
      for (let i = 0; i < 12; i++) m.ep[i] = b.ep[i];
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (m.ep[i] !== -1) { ok = false; break; }
          m.ep[i] = a.ep[i];
        }
      }
      mergeTable[x * 336 + y] = ok ? urToDf.get(m) : -1;
    }
  }
  const all18 = Array.from({ length: 18 }, (_, i) => i);
  pruneSliceTwist = buildPruneTable(N_TWIST * N_SLICE, all18, (s, mv) => {
    const tw = (s / N_SLICE) | 0;
    const sl = s % N_SLICE;
    return twistMove[tw * 18 + mv] * N_SLICE + sliceMove[sl * 18 + mv];
  });
  pruneSliceFlip = buildPruneTable(N_FLIP * N_SLICE, all18, (s, mv) => {
    const fl = (s / N_SLICE) | 0;
    const sl = s % N_SLICE;
    return flipMove[fl * 18 + mv] * N_SLICE + sliceMove[sl * 18 + mv];
  });
  // Phase-2 pruning: (coordinate, slice permutation 0..23, parity).
  pruneUrf = buildPruneTable(N_URFTODLF * 24 * 2, MOVES2, (s, mv) => {
    const parity = s % 2;
    const perm = ((s / 2) | 0) % 24;
    const c = ((s / 48) | 0);
    const flipParity = (mv % 3) !== 1 ? 1 : 0;
    return (urfToDlfMove[c * 18 + mv] * 24 + frtoBrMove[perm * 18 + mv]) * 2 + (parity ^ flipParity);
  });
  pruneUrToDf = buildPruneTable(N_URTODF * 24 * 2, MOVES2, (s, mv) => {
    const parity = s % 2;
    const perm = ((s / 2) | 0) % 24;
    const c = ((s / 48) | 0);
    const flipParity = (mv % 3) !== 1 ? 1 : 0;
    return (urToDfMove[c * 18 + mv] * 24 + frtoBrMove[perm * 18 + mv]) * 2 + (parity ^ flipParity);
  });
  tablesReady = true;
}

// ------------------------------------------------------------------ search
// Node budgets (search nodes, never wall time) — the whole run is deterministic.
const QUICK_NODES = 3000000;
const IMPROVE_NODES = 16000000;
const ROT_NODES = 5000000;

function coordsOf(c) {
  const fb = frtoBr.get(c);
  return {
    flip: flip.get(c),
    twist: twist.get(c),
    slice: (fb / 24) | 0,
    frtobr: fb,
    urftodlf: urfToDlf.get(c),
    urtoul: urToUl.get(c),
    ubtodf: ubToDf.get(c),
    parity: cornerParity(c),
  };
}

/**
 * Two-phase search from the given coordinates. Finds the shortest solution it
 * can within `maxLen` moves and `budget` nodes; with `firstOnly` it stops at
 * the first one. Returns { moves, nodes }; moves is null when none was found.
 */
function searchFrom(init, maxLen, budget, firstOnly) {
  const flip0 = init.flip;
  const twist0 = init.twist;
  const slice0 = init.slice;
  const frtobr0 = init.frtobr;
  const urftodlf0 = init.urftodlf;
  const urtoul0 = init.urtoul;
  const ubtodf0 = init.ubtodf;
  const parity0 = init.parity;

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLen + 1;
  let spent = 0;
  let stop = false;

  // Lower bound on moves still needed to reach G1.
  function dist1(fl, tw, sl) {
    const a = pruneSliceFlip[fl * N_SLICE + sl];
    const b = pruneSliceTwist[tw * N_SLICE + sl];
    return a > b ? a : b;
  }
  // Lower bound on phase-2 moves still needed from a G1 state.
  function dist2(urtodf, urftodlf, frtobr, parity) {
    const a = pruneUrToDf[(urtodf * 24 + frtobr) * 2 + parity];
    const b = pruneUrf[(urftodlf * 24 + frtobr) * 2 + parity];
    return a > b ? a : b;
  }

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > budget) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      const np = parity ^ ((m % 3) !== 1 ? 1 : 0);
      if (phase2(depth + 1, togo - 1, urToDfMove[urtodf * 18 + m], urfToDlfMove[urftodlf * 18 + m], frtoBrMove[frtobr * 18 + m], np, (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urfToDlfMove[urftodlf * 18 + m];
      frtobr = frtoBrMove[frtobr * 18 + m];
      parity ^= (m % 3) !== 1 ? 1 : 0;
      urtoul = urToUlMove[urtoul * 18 + m];
      ubtodf = ubToDfMove[ubtodf * 18 + m];
    }
    const urtodf = mergeTable[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const min2 = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = min2; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (firstOnly) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, fl, tw, sl, last) {
    if (++spent > budget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(fl, tw, sl) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(fl, tw, sl) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flipMove[fl * 18 + m], twistMove[tw * 18 + m], sliceMove[sl * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d = 0; d < bestLen && !stop; d++) phase1(0, d, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent };
}

// ------------------------------------------------------------------ rotations
// Whole-cube rotations, as facelet permutations P (sticker at old slot i moves
// to slot P[i]) plus the face map M (a move of face f appears as a move of face
// M[f] on the rotated cube). ROT_Z turns the R/L pair into the U/D pair, ROT_X
// the F/B pair. Derived from the cube's geometry and verified by round-trip:
// rotate, solve, map the moves back, and the original cube is solved.
// inv[f] is the original face of a move of face f on the rotated cube.
const ROT_Z = {
  P: [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47],
  M: [1, 3, 2, 4, 0, 5],
  inv: [4, 0, 2, 1, 3, 5],
};
const ROT_X = {
  P: [53, 52, 51, 50, 49, 48, 47, 46, 45, 11, 14, 17, 10, 13, 16, 9, 12, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 42, 39, 36, 43, 40, 37, 44, 41, 38, 35, 34, 33, 32, 31, 30, 29, 28, 27],
  M: [5, 1, 0, 2, 4, 3],
  inv: [2, 1, 5, 3, 4, 0],
};

// The cube as seen from another axis: rotate the stickers, then rename the
// colours so the centres match the standard scheme again.
function rotateFacelets(s, rot) {
  const turned = new Array(54);
  for (let i = 0; i < 54; i++) turned[rot.P[i]] = s[i];
  let out = '';
  for (let i = 0; i < 54; i++) out += FACES[rot.M[FACES.indexOf(turned[i])]];
  return out;
}

// ------------------------------------------------------------------ driver
function solveCube(facelets) {
  const cube = parseCube(facelets);
  if (cube === null) return null;
  const init = coordsOf(cube);
  let best = null;
  const check = (moves) => {
    if (!moves) return false;
    const c = parseCube(facelets);
    for (const m of moves) applyMove(c, m);
    return isSolved(c);
  };
  // 1. Quick pass: a first solution of at most 22 moves (safety net).
  const quick = searchFrom(init, 22, QUICK_NODES, true);
  if (quick.moves && check(quick.moves)) best = quick.moves;
  // 2. Improvement pass on the same axis: keep looking for shorter ones.
  if (!best || best.length > 17) {
    const imp = searchFrom(init, best ? best.length - 1 : 22, IMPROVE_NODES, false);
    if (imp.moves && check(imp.moves)) best = imp.moves;
  }
  // 3. Same search from the other two axes; keep the shortest solution.
  for (const rot of [ROT_Z, ROT_X]) {
    if (best && best.length <= 17) break;
    const turned = rotateFacelets(facelets, rot);
    const cube2 = parseCube(turned);
    if (cube2 === null) continue;
    const r = searchFrom(coordsOf(cube2), best ? best.length - 1 : 22, ROT_NODES, false);
    if (!r.moves) continue;
    const orig = r.moves.map((m) => rot.inv[(m / 3) | 0] * 3 + (m % 3));
    if (check(orig)) best = orig;
  }
  // 4. Safety net: a cube the passes above somehow left unsolved gets longer
  // looks with a bigger budget. (Two-phase always has a solution within 30
  // moves; in practice the quick pass already finds one within 22.)
  if (!best) {
    const retry = searchFrom(init, 26, 10000000, true);
    if (retry.moves && check(retry.moves)) best = retry.moves;
  }
  if (!best) {
    const retry = searchFrom(init, 30, 10000000, true);
    if (retry.moves && check(retry.moves)) best = retry.moves;
  }
  return best;
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
buildTables();
for (const id of readdirSync(IN).sort()) {
  const text = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(text);
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), (moves ? moves.map(moveName).join(' ') : '') + '\n');
}
