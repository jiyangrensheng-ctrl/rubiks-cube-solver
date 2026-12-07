// Rubik's Cube solver for make.fun rubiks-cube-solver-01.
// Kociemba two-phase search written for this entry: phase 1 reaches the subgroup
// <U,D,R2,L2,F2,B2>, phase 2 permutes inside it. Phase-1 prefixes are enumerated by
// increasing length (a prefix may pass through the subgroup and leave again; every
// solution has a split whose phase-1 part ends in the subgroup with a last move outside
// the phase-2 move set), and each prefix's phase 2 is solved by increasing depth, so
// longer searches keep improving the best solution found. The cube, its inverse, and the
// FB and RL axes (whole-cube rotations) are all attempted. Search budgets count nodes,
// never the clock, so two runs write the same bytes. Cube geometry constants follow the
// standard Kociemba facelet order (U,R,F,D,L,B) as used by cubejs (MIT); the search
// code here is original.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
// Corners URF UFL ULB UBR DFR DLF DBL DRB = 0..7; edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
const f = (face: string, n: number) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns as cubie permutations (faces U R F D L B).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const identity = (): Cubie => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });

function multiplyInto(c: Cubie, m: Cubie, out: Cubie): void {
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; out.cp[to] = c.cp[from]; out.co[to] = (c.co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; out.ep[to] = c.ep[from]; out.eo[to] = (c.eo[from] + m.eo[to]) % 2; }
}
function multiply(c: Cubie, m: Cubie): Cubie {
  const out = identity();
  multiplyInto(c, m, out);
  return out;
}

// Move cubies: move m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVE_CUBIE: Cubie[] = [];
for (let face = 0; face < 6; face++) {
  let cur = identity();
  for (let p = 0; p < 3; p++) { cur = multiply(cur, BASIC[face]); MOVE_CUBIE.push(cur); }
}
const isSolved = (c: Cubie) => c.cp.every((v, i) => v === i) && c.co.every((v) => v === 0) && c.ep.every((v, i) => v === i) && c.eo.every((v) => v === 0);

function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = identity();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === s[CORNER_FACELET[i][(ori + 1) % 3]] && cc[2] === s[CORNER_FACELET[i][(ori + 2) % 3]]);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

function inverseCubie(c: Cubie): Cubie {
  const inv = identity();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}

// --- orientations: the two-phase subgroup can sit on the UD, FB or RL axis ---
// Rotating the whole cube and renaming colours so the centres read URFDLB again gives the
// same cube seen with a different axis as UD; solving that and mapping move faces back
// through the inverse rotation solves the original. Facelet positions/normals are derived
// from the corner/edge facelet tables above.
type Vec = [number, number, number];
const FACE_NORM: Vec[] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const FACELET_POS: Vec[] = new Array(54);
const FACELET_NORM: Vec[] = new Array(54);
{
  const sign = (name: string, pos: string, neg: string) => (name.includes(pos) ? 1 : name.includes(neg) ? -1 : 0);
  for (let fc = 0; fc < 6; fc++) { FACELET_POS[9 * fc + 4] = FACE_NORM[fc]; FACELET_NORM[9 * fc + 4] = FACE_NORM[fc]; }
  for (let i = 0; i < 8; i++) {
    const p: Vec = [sign(CORNER_COLOR[i], 'R', 'L'), sign(CORNER_COLOR[i], 'U', 'D'), sign(CORNER_COLOR[i], 'F', 'B')];
    for (let n = 0; n < 3; n++) { const idx = CORNER_FACELET[i][n]; FACELET_POS[idx] = p; FACELET_NORM[idx] = FACE_NORM[Math.floor(idx / 9)]; }
  }
  for (let i = 0; i < 12; i++) {
    const p: Vec = [sign(EDGE_COLOR[i], 'R', 'L'), sign(EDGE_COLOR[i], 'U', 'D'), sign(EDGE_COLOR[i], 'F', 'B')];
    for (let n = 0; n < 2; n++) { const idx = EDGE_FACELET[i][n]; FACELET_POS[idx] = p; FACELET_NORM[idx] = FACE_NORM[Math.floor(idx / 9)]; }
  }
}
const faceletIndex = new Map<string, number>();
for (let i = 0; i < 54; i++) faceletIndex.set([...FACELET_POS[i], ...FACELET_NORM[i]].join(','), i);
const faceOfNormal = (n: Vec) => FACE_NORM.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);

type Orientation = { perm: number[]; backFace: number[] };
function makeOrientation(rot: (v: Vec) => Vec, rotInv: (v: Vec) => Vec): Orientation {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[faceletIndex.get([...rot(FACELET_POS[i]), ...rot(FACELET_NORM[i])].join(','))!] = i;
  return { perm, backFace: FACE_NORM.map((n) => faceOfNormal(rotInv(n))) };
}
const ORIENTATIONS: Orientation[] = [
  makeOrientation((v) => v, (v) => v),
  makeOrientation((v) => [v[0], -v[2], v[1]], (v) => [v[0], v[2], -v[1]]),
  makeOrientation((v) => [-v[1], v[0], v[2]], (v) => [v[1], -v[0], v[2]]),
];
function orientedFacelets(facelets: string, o: Orientation): string {
  const rotated = o.perm.map((src) => facelets[src]).join('');
  const rename: Record<string, string> = {};
  for (let fc = 0; fc < 6; fc++) rename[rotated[9 * fc + 4]] = FACES[fc];
  return rotated.split('').map((ch) => rename[ch]).join('');
}
const mapMovesBack = (moves: number[], o: Orientation) => moves.map((m) => o.backFace[Math.floor(m / 3)] * 3 + (m % 3));

// --- coordinates ---
// twist: corner orientations (2187). flip: edge orientations (2048).
// Tracked-permutation coordinates: a set of k cubies encoded as (positions combination,
// permutation order). frbr: slice edges 8..11 (11880; its combination part is the slice
// coordinate, 495). c6: corners 0..5 (20160). e3a/e3b: edges 0..2 / 3..5 (1320 each).
// e6: edges 0..5 inside the UD positions (20160, phase 2 only). parity: corner parity.
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM: number[][] = Array.from({ length: 13 }, () => new Array(13).fill(0));
for (let n = 0; n < 13; n++) { BINOM[n][0] = BINOM[n][n] = 1; for (let k = 1; k < n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k]; }

const twistOf = (c: Cubie) => { let t = 0; for (let i = 0; i < 7; i++) t += c.co[i] * POW3[i]; return t; };
const flipOf = (c: Cubie) => { let t = 0; for (let i = 0; i < 11; i++) t += c.eo[i] * (1 << i); return t; };
function parityOf(c: Cubie): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}
function permIndex(p: number[]): number {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let cnt = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) cnt++;
    idx = idx * (p.length - i) + cnt;
  }
  return idx;
}
function permFromIndex(idx: number, n: number): number[] {
  const avail = Array.from({ length: n }, (_, i) => i);
  const p: number[] = [];
  for (let i = 0; i < n; i++) {
    const k = Math.floor(idx / FACT[n - 1 - i]);
    idx -= k * FACT[n - 1 - i];
    p.push(avail.splice(k, 1)[0]);
  }
  return p;
}
function combPositions(a: number, k: number): number[] {
  const pos = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let p = i;
    while (BINOM[p + 1][i + 1] <= a) p++;
    pos[i] = p;
    a -= BINOM[p][i + 1];
  }
  return pos;
}
function combIndex(positions: number[]): number {
  let a = 0;
  for (let i = 0; i < positions.length; i++) a += BINOM[positions[i]][i + 1];
  return a;
}
function trackedGet(perm: number[], start: number, k: number): number {
  const positions: number[] = [];
  const values: number[] = [];
  for (let i = 0; i < perm.length; i++) {
    const v = perm[i] - start;
    if (v >= 0 && v < k) { positions.push(i); values.push(v); }
  }
  return combIndex(positions) * FACT[k] + permIndex(values);
}
function trackedSet(perm: number[], start: number, k: number, idx: number): void {
  const positions = combPositions(Math.floor(idx / FACT[k]), k);
  const values = permFromIndex(idx % FACT[k], k);
  const used = new Set(positions);
  positions.forEach((p, i) => { perm[p] = start + values[i]; });
  let next = 0;
  for (let i = 0; i < perm.length; i++) {
    if (used.has(i)) continue;
    while (next >= start && next < start + k) next++;
    perm[i] = next++;
  }
}
const frbrOf = (c: Cubie) => trackedGet(c.ep, 8, 4);
const c6Of = (c: Cubie) => trackedGet(c.cp, 0, 6);
const e3aOf = (c: Cubie) => trackedGet(c.ep, 0, 3);
const e3bOf = (c: Cubie) => trackedGet(c.ep, 3, 3);
const e6Of = (c: Cubie) => trackedGet(c.ep, 0, 6);

// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const FACE_OF = Array.from({ length: 18 }, (_, m) => Math.floor(m / 3));
const P2_INDEX = new Int8Array(18).fill(-1);
P2.forEach((m, k) => { P2_INDEX[m] = k; });
const IN_P2 = new Uint8Array(18);
for (const m of P2) IN_P2[m] = 1;
const PARITY_FLIP = Array.from({ length: 18 }, (_, m) => (m % 3 === 1 ? 0 : 1));
// Moves allowed after a move of face f (index 6 = start): no face twice running, opposite faces only in U D, R L, F B order.
const NEXT1: number[][] = Array.from({ length: 7 }, (_, last) => {
  const out: number[] = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return out;
});
const NEXT2: number[][] = Array.from({ length: 7 }, (_, last) => P2.filter((m) => last === 6 || (FACE_OF[m] !== last && FACE_OF[m] !== last - 3)));

// --- tables ---
let twistMove: Int32Array, flipMove: Int32Array, frbrMove: Int32Array, c6Move: Int32Array;
let e3aMove: Int32Array, e3bMove: Int32Array, e6Move: Int32Array, slicePermMove: Int32Array;
let mergeE6: Int32Array;
let pruneTS: Uint8Array, pruneFS: Uint8Array, pruneTF: Uint8Array, pruneC6P: Uint8Array, pruneE6P: Uint8Array;

let tablesReady = false;

function initTables(): void {
  if (tablesReady) return;
  tablesReady = true;
  const rep = identity();
  const tmp = identity();
  twistMove = new Int32Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    let sum = 0;
    for (let i = 0; i < 7; i++) { rep.co[i] = Math.floor(t / POW3[i]) % 3; sum += rep.co[i]; }
    rep.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) { multiplyInto(rep, MOVE_CUBIE[m], tmp); twistMove[t * 18 + m] = twistOf(tmp); }
  }
  flipMove = new Int32Array(2048 * 18);
  for (let t = 0; t < 2048; t++) {
    let sum = 0;
    for (let i = 0; i < 11; i++) { rep.eo[i] = (t >> i) & 1; sum += rep.eo[i]; }
    rep.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) { multiplyInto(rep, MOVE_CUBIE[m], tmp); flipMove[t * 18 + m] = flipOf(tmp); }
  }
  const trackedTable = (size: number, set: (idx: number) => void, get: (c: Cubie) => number, moves: number[]): Int32Array => {
    const table = new Int32Array(size * moves.length);
    for (let t = 0; t < size; t++) {
      set(t);
      for (let k = 0; k < moves.length; k++) { multiplyInto(rep, MOVE_CUBIE[moves[k]], tmp); table[t * moves.length + k] = get(tmp); }
    }
    return table;
  };
  const allMoves = Array.from({ length: 18 }, (_, m) => m);
  frbrMove = trackedTable(11880, (t) => trackedSet(rep.ep, 8, 4, t), frbrOf, allMoves);
  c6Move = trackedTable(20160, (t) => trackedSet(rep.cp, 0, 6, t), c6Of, allMoves);
  e3aMove = trackedTable(1320, (t) => trackedSet(rep.ep, 0, 3, t), e3aOf, allMoves);
  e3bMove = trackedTable(1320, (t) => trackedSet(rep.ep, 3, 3, t), e3bOf, allMoves);
  e6Move = trackedTable(20160, (t) => trackedSet(rep.ep, 0, 6, t), e6Of, P2);
  slicePermMove = new Int32Array(24 * 10);
  for (let sp = 0; sp < 24; sp++) for (let k = 0; k < 10; k++) slicePermMove[sp * 10 + k] = frbrMove[(494 * 24 + sp) * 18 + P2[k]] % 24;

  mergeE6 = new Int32Array(336 * 336).fill(-1);
  for (let x = 0; x < 336; x++) {
    const posA = combPositions(Math.floor(x / 6), 3);
    const valA = permFromIndex(x % 6, 3);
    for (let y = 0; y < 336; y++) {
      const posB = combPositions(Math.floor(y / 6), 3);
      const valB = permFromIndex(y % 6, 3).map((v) => v + 3);
      const pairs = [...posA.map((p, i) => [p, valA[i]] as const), ...posB.map((p, i) => [p, valB[i]] as const)].sort((a, b) => a[0] - b[0]);
      if (pairs.some((pair, i) => i > 0 && pair[0] === pairs[i - 1][0])) continue;
      mergeE6[x * 336 + y] = combIndex(pairs.map((pair) => pair[0])) * 720 + permIndex(pairs.map((pair) => pair[1]));
    }
  }

  // Pruning tables by BFS from the goal state.
  pruneTS = new Uint8Array(2187 * 495).fill(255);
  {
    const q = new Int32Array(2187 * 495);
    let head = 0, tail = 0;
    pruneTS[494] = 0; q[tail++] = 494;
    while (head < tail) {
      const idx = q[head++], d = pruneTS[idx] + 1;
      const tw = Math.floor(idx / 495), sl = idx % 495;
      for (let m = 0; m < 18; m++) {
        const nidx = twistMove[tw * 18 + m] * 495 + Math.floor(frbrMove[sl * 24 * 18 + m] / 24);
        if (pruneTS[nidx] === 255) { pruneTS[nidx] = d; q[tail++] = nidx; }
      }
    }
  }
  pruneFS = new Uint8Array(2048 * 495).fill(255);
  {
    const q = new Int32Array(2048 * 495);
    let head = 0, tail = 0;
    pruneFS[494] = 0; q[tail++] = 494;
    while (head < tail) {
      const idx = q[head++], d = pruneFS[idx] + 1;
      const fl = Math.floor(idx / 495), sl = idx % 495;
      for (let m = 0; m < 18; m++) {
        const nidx = flipMove[fl * 18 + m] * 495 + Math.floor(frbrMove[sl * 24 * 18 + m] / 24);
        if (pruneFS[nidx] === 255) { pruneFS[nidx] = d; q[tail++] = nidx; }
      }
    }
  }
  pruneTF = new Uint8Array(2187 * 2048).fill(255);
  {
    const q = new Int32Array(2187 * 2048);
    let head = 0, tail = 0;
    pruneTF[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const idx = q[head++], d = pruneTF[idx] + 1;
      const tw = idx >> 11, fl = idx & 2047;
      const baseT = tw * 18, baseF = fl * 18;
      for (let m = 0; m < 18; m++) {
        const nidx = twistMove[baseT + m] * 2048 + flipMove[baseF + m];
        if (pruneTF[nidx] === 255) { pruneTF[nidx] = d; q[tail++] = nidx; }
      }
    }
  }
  pruneC6P = new Uint8Array(20160 * 48).fill(255);
  {
    const q = new Int32Array(20160 * 48);
    let head = 0, tail = 0;
    pruneC6P[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const idx = q[head++], d = pruneC6P[idx] + 1;
      const par = idx % 2, sp = Math.floor(idx / 2) % 24, c6 = Math.floor(idx / 48);
      for (let k = 0; k < 10; k++) {
        const nidx = (c6Move[c6 * 18 + P2[k]] * 24 + slicePermMove[sp * 10 + k]) * 2 + (par ^ PARITY_FLIP[P2[k]]);
        if (pruneC6P[nidx] === 255) { pruneC6P[nidx] = d; q[tail++] = nidx; }
      }
    }
  }
  pruneE6P = new Uint8Array(20160 * 48).fill(255);
  {
    const q = new Int32Array(20160 * 48);
    let head = 0, tail = 0;
    pruneE6P[0] = 0; q[tail++] = 0;
    while (head < tail) {
      const idx = q[head++], d = pruneE6P[idx] + 1;
      const par = idx % 2, sp = Math.floor(idx / 2) % 24, e6 = Math.floor(idx / 48);
      for (let k = 0; k < 10; k++) {
        const nidx = (e6Move[e6 * 10 + k] * 24 + slicePermMove[sp * 10 + k]) * 2 + (par ^ PARITY_FLIP[P2[k]]);
        if (pruneE6P[nidx] === 255) { pruneE6P[nidx] = d; q[tail++] = nidx; }
      }
    }
  }
}

// --- search ---
type Search = { nodes: number; budget: number; aborted: boolean; stop: boolean; first: boolean; ordered: boolean; path: Int8Array; bestLen: number; bestSolution: number[] | null; goalStart: number; goalAborted: boolean };

function mergeMoves(moves: number[]): number[] {
  const stack: { face: number; q: number }[] = [];
  for (const m of moves) {
    const face = Math.floor(m / 3);
    const q = (m % 3) + 1;
    if (stack.length && stack[stack.length - 1].face === face) {
      const total = (stack[stack.length - 1].q + q) % 4;
      stack.pop();
      if (total !== 0) stack.push({ face, q: total });
    } else stack.push({ face, q });
  }
  return stack.map(({ face, q }) => face * 3 + (q - 1));
}

// Per-goal phase-2 node cap: bucket ordering reaches many goals; one goal whose phase-2
// proof is expensive must not eat the whole attempt budget.
const PHASE2_GOAL_CAP = 20_000;

function phase2(s: Search, depth: number, togo: number, e6: number, c6: number, sp: number, par: number, last: number): boolean {
  if (++s.nodes > s.budget) { s.aborted = true; return false; }
  if (s.nodes - s.goalStart > PHASE2_GOAL_CAP) { s.goalAborted = true; return false; }
  const dist = Math.max(pruneE6P[(e6 * 24 + sp) * 2 + par], pruneC6P[(c6 * 24 + sp) * 2 + par]);
  if (togo === 0) return dist === 0;
  if (dist > togo) return false;
  for (const m of NEXT2[last]) {
    const k = P2_INDEX[m];
    s.path[depth] = m;
    if (phase2(s, depth + 1, togo - 1, e6Move[e6 * 10 + k], c6Move[c6 * 18 + m], slicePermMove[sp * 10 + k], par ^ PARITY_FLIP[m], FACE_OF[m])) return true;
    if (s.aborted || s.goalAborted) return false;
  }
  return false;
}

// Exact phase-2 results by state (e6, c6, sp, par): the subproblem is frame-relative,
// so entries stay valid across attempts and cubes. min = exact shortest phase-2 length
// with one optimal move list; provenAbove = largest bound with no solution at or below it.
const phase2Cache = new Map<number, { min: number; moves: number[] | null; provenAbove: number }>();

function startPhase2(s: Search, d1: number, c6: number, e3a: number, e3b: number, frbr: number, par: number): void {
  const e6 = mergeE6[e3a * 336 + e3b];
  if (e6 < 0) return;
  const sp = frbr % 24;
  const key = ((e6 * 20160 + c6) * 24 + sp) * 2 + par;
  const bound = s.bestLen - d1;
  const cached = phase2Cache.get(key);
  if (cached) {
    if (cached.moves) {
      if (cached.min <= bound) {
        const candidate = mergeMoves([...Array.from(s.path.subarray(0, d1)), ...cached.moves]);
        if (candidate.length < s.bestLen) { s.bestLen = candidate.length; s.bestSolution = candidate; }
        if (s.first) s.stop = true;
      }
      return;
    }
    if (cached.provenAbove >= bound) return;
  }
  const d2min = Math.max(pruneE6P[(e6 * 24 + sp) * 2 + par], pruneC6P[(c6 * 24 + sp) * 2 + par], (cached?.provenAbove ?? -1) + 1);
  s.goalStart = s.nodes;
  s.goalAborted = false;
  let provenAbove = cached?.provenAbove ?? -1;
  for (let d2 = d2min; d2 <= bound; d2++) {
    if (phase2(s, d1, d2, e6, c6, sp, par, 6)) {
      const moves = Array.from(s.path.subarray(d1, d1 + d2));
      phase2Cache.set(key, { min: d2, moves, provenAbove });
      const candidate = mergeMoves(Array.from(s.path.subarray(0, d1 + d2)));
      if (candidate.length < s.bestLen) { s.bestLen = candidate.length; s.bestSolution = candidate; }
      if (s.first) s.stop = true;
      return;
    }
    if (s.aborted) return;
    if (s.goalAborted) { phase2Cache.set(key, { min: -1, moves: null, provenAbove }); return; }
    provenAbove = d2;
  }
  phase2Cache.set(key, { min: -1, moves: null, provenAbove });
}

const SLICE_OF_FRBR = new Int16Array(11880);
for (let i = 0; i < 11880; i++) SLICE_OF_FRBR[i] = Math.floor(i / 24);

// Phase 1 tracks only twist/flip/frbr; the phase-2 coordinates are recovered at a goal by
// replaying the prefix moves (goals are rare next to nodes, so this is the cheaper split).
function phase1(s: Search, start: { c6: number; e3a: number; e3b: number; par: number }, depth: number, togo: number, twist: number, flip: number, frbr: number, last: number, distIn: number): void {
  if (++s.nodes > s.budget) { s.aborted = true; return; }
  let dist = distIn;
  if (dist < 0) {
    const slice = SLICE_OF_FRBR[frbr];
    dist = pruneTS[twist * 495 + slice];
    const distF = pruneFS[flip * 495 + slice];
    if (distF > dist) dist = distF;
    const distTF = pruneTF[twist * 2048 + flip];
    if (distTF > dist) dist = distTF;
  }
  if (togo === 0) {
    if (dist === 0 && (depth === 0 || !IN_P2[s.path[depth - 1]])) {
      let c6 = start.c6, e3a = start.e3a, e3b = start.e3b, par = start.par;
      for (let i = 0; i < depth; i++) {
        const m = s.path[i];
        c6 = c6Move[c6 * 18 + m];
        e3a = e3aMove[e3a * 18 + m];
        e3b = e3bMove[e3b * 18 + m];
        par ^= PARITY_FLIP[m];
      }
      startPhase2(s, depth, c6, e3a, e3b, frbr, par);
    }
    return;
  }
  if (dist > togo) return;
  if (!s.ordered) {
    for (const m of NEXT1[last]) {
      s.path[depth] = m;
      phase1(s, start, depth + 1, togo - 1, twistMove[twist * 18 + m], flipMove[flip * 18 + m], frbrMove[frbr * 18 + m], FACE_OF[m], -1);
      if (s.stop || s.aborted) return;
    }
    return;
  }
  // Tight nodes (dist == togo) must progress every move: survivors all share cd == dist-1,
  // so ordering cannot help; just filter (filtered children do not consume node budget).
  if (dist === togo || togo <= 1) {
    for (const m of NEXT1[last]) {
      const ct = twistMove[twist * 18 + m], cf = flipMove[flip * 18 + m], cr = frbrMove[frbr * 18 + m];
      if (pruneTF[ct * 2048 + cf] > togo - 1) continue;
      const csl = SLICE_OF_FRBR[cr];
      if (pruneTS[ct * 495 + csl] > togo - 1) continue;
      if (pruneFS[cf * 495 + csl] > togo - 1) continue;
      s.path[depth] = m;
      phase1(s, start, depth + 1, togo - 1, ct, cf, cr, FACE_OF[m], togo - 1);
      if (s.stop || s.aborted) return;
    }
    return;
  }
  // Children ordered by progress on the full phase-1 distance: reducing first, then
  // neutral, then regressing, so a budget spent mid-enumeration still covers the
  // likeliest goals. Tier via early-exit lookups (any component above dist settles it).
  const base = depth * 18;
  let n = 0;
  for (const m of NEXT1[last]) {
    const ct = twistMove[twist * 18 + m], cf = flipMove[flip * 18 + m], cr = frbrMove[frbr * 18 + m];
    const csl = SLICE_OF_FRBR[cr];
    const tf = pruneTF[ct * 2048 + cf];
    if (tf > togo - 1) continue;
    let tier: number;
    let cdExact = -1;
    if (tf > dist) tier = 2;
    else {
      const ts = pruneTS[ct * 495 + csl];
      if (ts > togo - 1) continue;
      if (ts > dist) tier = 2;
      else {
        const fs = pruneFS[cf * 495 + csl];
        if (fs > togo - 1) continue;
        cdExact = Math.max(tf, ts, fs);
        tier = fs > dist ? 2 : (cdExact < dist ? 0 : 1);
      }
    }
    ordM[base + n] = m; ordD[base + n] = tier; ordDist[base + n] = cdExact; ordT[base + n] = ct; ordF[base + n] = cf; ordR[base + n] = cr; n++;
  }
  for (let tier = 0; tier < 3; tier++) {
    for (let i = 0; i < n; i++) {
      if (ordD[base + i] !== tier) continue;
      const m = ordM[base + i];
      s.path[depth] = m;
      phase1(s, start, depth + 1, togo - 1, ordT[base + i], ordF[base + i], ordR[base + i], FACE_OF[m], ordDist[base + i]);
      if (s.stop || s.aborted) return;
    }
  }
}
const ordM = new Int8Array(18 * 32);
const ordD = new Int8Array(18 * 32);
const ordDist = new Int8Array(18 * 32);
const ordT = new Int32Array(18 * 32);
const ordF = new Int32Array(18 * 32);
const ordR = new Int32Array(18 * 32);

function attemptSolve(cubie: Cubie, bestLen: number, budget: number, first = false, ordered = false): number[] | null {
  const s: Search = { nodes: 0, budget, aborted: false, stop: false, first, ordered, path: new Int8Array(64), bestLen, bestSolution: null, goalStart: 0, goalAborted: false };
  const twist = twistOf(cubie), flip = flipOf(cubie), frbr = frbrOf(cubie);
  const rootSlice = SLICE_OF_FRBR[frbr];
  const rootDist = Math.max(pruneTS[twist * 495 + rootSlice], pruneFS[flip * 495 + rootSlice], pruneTF[twist * 2048 + flip]);
  const start = { c6: c6Of(cubie), e3a: e3aOf(cubie), e3b: e3bOf(cubie), par: parityOf(cubie) };
  if (!ordered) {
    for (let d1 = 0; d1 < s.bestLen && !s.stop && !s.aborted; d1++) {
      phase1(s, start, 0, d1, twist, flip, frbr, 6, rootDist);
    }
    return s.bestSolution;
  }
  // Per-d1 node cap: one huge d1 enumeration must not starve the other split depths.
  const totalBudget = s.budget;
  const perD1Cap = Math.max(200_000, Math.floor(totalBudget / 5));
  let spent = 0;
  for (let d1 = 0; d1 < s.bestLen && !s.stop && spent < totalBudget; d1++) {
    s.nodes = 0;
    s.budget = Math.min(perD1Cap, totalBudget - spent);
    s.aborted = false;
    phase1(s, start, 0, d1, twist, flip, frbr, 6, rootDist);
    spent += s.nodes;
  }
  s.aborted = spent >= totalBudget;
  return s.bestSolution;
}

const invertSequence = (moves: number[]): number[] => moves.slice().reverse().map((m) => Math.floor(m / 3) * 3 + [2, 1, 0][m % 3]);

// Node budgets per attempt (deterministic; tuned so 10 cubes stay well under the 60 s
// wall). Attempts: 3 orientations (UD, FB, RL axes) x {cube, inverse}, plain round first.
export const PLAIN_BUDGET_PER_ATTEMPT = 10_000_000;
export const ORDERED_BUDGET_PER_ATTEMPT = 0;

export function solveCube(facelets: string): number[] | null {
  return solveWithStats(facelets, PLAIN_BUDGET_PER_ATTEMPT, ORDERED_BUDGET_PER_ATTEMPT).moves;
}

export function solveWithStats(facelets: string, plainBudget: number, orderedBudget: number): { moves: number[] | null; greedyLen: number; attemptLens: (number | null)[] } {
  initTables();
  const trimmed = facelets.trim();
  const cubie = fromFacelets(trimmed);
  if (!cubie) return { moves: null, greedyLen: -1, attemptLens: [] };
  if (isSolved(cubie)) return { moves: [], greedyLen: 0, attemptLens: [] };
  let best = attemptSolve(cubie, 100, Number.POSITIVE_INFINITY, true) ?? [];
  let bestLen = best.length;
  const greedyLen = bestLen;
  const attemptLens: (number | null)[] = [];
  // Two rounds over the 6 attempts (3 orientations x {cube, inverse}): a fast plain
  // round, then a progress-ordered round that spends its budget on likelier goals.
  for (const [budget, ordered] of [[plainBudget, false], [orderedBudget, true]] as const) {
    if (budget <= 0) continue;
    for (const o of ORIENTATIONS) {
      const oriented = fromFacelets(orientedFacelets(trimmed, o));
      if (!oriented) { attemptLens.push(null, null); continue; }
      const direct = attemptSolve(oriented, bestLen, budget, false, ordered);
      if (direct) {
        const seq = mergeMoves(mapMovesBack(direct, o));
        attemptLens.push(seq.length);
        if (seq.length < bestLen) { best = seq; bestLen = seq.length; }
      } else attemptLens.push(null);
      const viaInverse = attemptSolve(inverseCubie(oriented), bestLen, budget, false, ordered);
      if (viaInverse) {
        const seq = mergeMoves(mapMovesBack(invertSequence(viaInverse), o));
        attemptLens.push(seq.length);
        if (seq.length < bestLen) { best = seq; bestLen = seq.length; }
      } else attemptLens.push(null);
    }
  }
  return { moves: best, greedyLen, attemptLens };
}

export const moveName = (m: number) => FACES[Math.floor(m / 3)] + ['', '2', "'"][m % 3];

function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  for (const id of readdirSync(I).sort()) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8');
    const moves = solveCube(facelets);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
