// Nonogram solver — fresh implementation.
// Reads puzzles from MAKEFUN_INPUT_DIR, writes solutions to MAKEFUN_OUTPUT_DIR.
// Deterministic: budgets are work counts only (no clock, no randomness).
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split("\n").map((l) => l.trim()).filter((l) => l.length > 0);
  const dims = lines[0].split(/\s+/).map(Number);
  const w = dims[0];
  const h = dims[1];
  const parseClue = (s: string): number[] => {
    const parts = s.split(/\s+/).map(Number);
    if (parts.length === 1 && parts[0] === 0) return [];
    return parts;
  };
  const rows: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(parseClue(lines[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < w; c++) cols.push(parseClue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// ---- exact line solver -------------------------------------------------
// Scratch buffers, sized for n <= 70, k <= 35. Reused across calls.
const MAXN = 70;
const MAXK = 36;
const pref = new Uint8Array((MAXK + 1) * (MAXN + 1));
const suff = new Uint8Array((MAXK + 1) * (MAXN + 1));
const canFill = new Uint8Array(MAXN);
const canEmpty = new Uint8Array(MAXN);
const emptyPref = new Int32Array(MAXN + 1);
const filledPref = new Int32Array(MAXN + 1);
const lineBuf = new Int8Array(MAXN);

// Solves one line in place: `line` has length n with values UNKNOWN/FILLED/EMPTY.
// Returns: 1 = forced cells written into `out` (out[i] = 0 unknown, 1 filled, 2 empty),
//          0 = contradiction, -1 = line already fully determined (no change possible).
// `out` is only written when returning 1. `work` counts this call.
function solveLine(line: Int8Array, n: number, clue: number[], out: Int8Array): number {
  const k = clue.length;
  // prefix sums: emptyPref[i] = #EMPTY in line[0..i)
  emptyPref[0] = 0;
  filledPref[0] = 0;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const blockOk = (s: number, b: number): boolean =>
    emptyPref[s + b] - emptyPref[s] === 0;

  // pref[i][p]: first i blocks fit in line[0..p) with a clean (empty) tail.
  const W = MAXN + 1;
  for (let p = 0; p <= n; p++) pref[p] = filledPref[p] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    pref[i * W + 0] = 0;
    for (let p = 1; p <= n; p++) {
      let v = 0;
      if (pref[i * W + p - 1] === 1 && line[p - 1] !== FILLED) {
        v = 1; // extend empty tail
      } else if (p >= b && blockOk(p - b, b)) {
        if (i === 1) {
          if (pref[p - b] === 1) v = 1; // no filled cells before the block
        } else if (p - b >= 1 && pref[(i - 1) * W + p - b - 1] === 1 && line[p - b - 1] !== FILLED) {
          v = 1; // block ends at p-1, separator at p-b-1
        }
      }
      pref[i * W + p] = v;
    }
  }
  if (pref[k * W + n] === 0) return 0; // contradiction

  // suff[i][p]: last i blocks fit in line[p..n) with a clean (empty) head.
  for (let p = 0; p <= n; p++) suff[p] = filledPref[n] - filledPref[p] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[k - i];
    suff[i * W + n] = 0;
    for (let p = n - 1; p >= 0; p--) {
      let v = 0;
      if (suff[i * W + p + 1] === 1 && line[p] !== FILLED) {
        v = 1; // extend empty head
      } else if (p + b <= n && blockOk(p, b)) {
        if (i === 1) {
          if (suff[p + b] === 1) v = 1; // no filled cells after the block
        } else if (p + b < n && line[p + b] !== FILLED && suff[(i - 1) * W + p + b + 1] === 1) {
          v = 1; // block starts at p, separator at p+b
        }
      }
      suff[i * W + p] = v;
    }
  }

  // canFill[x]: some consistent placement covers x with a block.
  for (let x = 0; x < n; x++) canFill[x] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!blockOk(s, b)) continue;
      // Blocks before this one must end by s-2 (cell s-1 is the separator).
      if (j === 0) {
        if (pref[s] === 0) continue;
      } else {
        if (s < 1 || line[s - 1] === FILLED || pref[j * W + s - 1] === 0) continue;
      }
      if (s + b < n) {
        if (line[s + b] === FILLED) continue; // separator after block
        if (suff[(k - j - 1) * W + s + b + 1] === 0) continue;
      } else if (j !== k - 1) {
        continue; // blocks remain but no cells left after this one
      }
      for (let x = s; x < s + b; x++) canFill[x] = 1;
    }
  }
  // canEmpty[x]: some consistent placement leaves x empty.
  for (let x = 0; x < n; x++) {
    let v = 0;
    if (line[x] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pref[j * W + x] === 1 && (x + 1 > n || suff[(k - j) * W + x + 1] === 1)) {
          v = 1;
          break;
        }
      }
    }
    canEmpty[x] = v;
  }

  let anyForced = false;
  for (let x = 0; x < n; x++) {
    const f = canFill[x];
    const e = canEmpty[x];
    if (f === 0 && e === 0) return 0; // contradiction
    if (f === 1 && e === 0) {
      out[x] = FILLED;
      if (line[x] !== FILLED) anyForced = true;
    } else if (f === 0 && e === 1) {
      out[x] = EMPTY;
      if (line[x] !== EMPTY) anyForced = true;
    } else {
      out[x] = UNKNOWN;
    }
  }
  return anyForced ? 1 : -1;
}

// ---- line placement counting / enumeration ------------------------------
// Count consistent placements of one line, saturating at cap+1. Same
// recurrence as solveLine's DP, but counting instead of forcing cells.
const PLACEMENT_CAP = 2000;
const cnt = new Int32Array((MAXK + 1) * (MAXN + 1));
function countPlacements(line: Int8Array, n: number, clue: number[], cap: number): number {
  const k = clue.length;
  const W = MAXN + 1;
  let filled = 0;
  for (let p = 0; p <= n; p++) {
    if (p > 0 && line[p - 1] === FILLED) filled++;
    cnt[p] = filled === 0 ? 1 : 0;
  }
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    cnt[i * W + 0] = 0;
    for (let p = 1; p <= n; p++) {
      let v = 0;
      if (line[p - 1] !== FILLED) {
        v = cnt[i * W + p - 1];
        if (v > cap) v = cap + 1;
      }
      if (p >= b) {
        let blockOk = true;
        for (let x = p - b; x < p; x++) {
          if (line[x] === EMPTY) { blockOk = false; break; }
        }
        if (blockOk) {
          if (i === 1) {
            v += cnt[p - b];
          } else if (p - b >= 1 && line[p - b - 1] !== FILLED) {
            v += cnt[(i - 1) * W + p - b - 1];
          }
        }
      }
      if (v > cap) v = cap + 1;
      cnt[i * W + p] = v;
    }
  }
  return cnt[k * W + n];
}

// Enumerate all placements of one line consistent with its known cells,
// in lexicographic order of block start positions (ascending), up to cap.
// A placement is a full line: FILLED inside blocks, EMPTY elsewhere.
function enumeratePlacements(line: Int8Array, n: number, clue: number[], cap: number): Int8Array[] {
  const k = clue.length;
  const starts = new Int32Array(MAXK);
  const out: Int8Array[] = [];
  const minLen = new Int32Array(MAXK + 1);
  minLen[k] = 0;
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + 1;
  const rec = (j: number, pos: number): void => {
    if (out.length >= cap) return;
    // Mandatory separator after the previous block; there is none to
    // check when the previous block ended exactly at the line end
    // (pos-1 == n), and line[] beyond n may hold stale data.
    if (j > 0 && pos - 1 < n && line[pos - 1] === FILLED) return;
    if (j === k) {
      for (let x = pos; x < n; x++) if (line[x] === FILLED) return;
      const pl = new Int8Array(n);
      pl.fill(EMPTY);
      for (let t = 0; t < k; t++) {
        const s = starts[t];
        for (let x = s; x < s + clue[t]; x++) pl[x] = FILLED;
      }
      out.push(pl);
      return;
    }
    const b = clue[j];
    const maxStart = n - (minLen[j] - 1);
    for (let s = pos; s <= maxStart; s++) {
      let ok = true;
      for (let x = pos; x < s; x++) {
        if (line[x] === FILLED) { ok = false; break; }
      }
      if (!ok) break; // a larger start keeps the same filled cell in the gap
      for (let x = s; x < s + b; x++) {
        if (line[x] === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      starts[j] = s;
      rec(j + 1, s + b + 1);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// Forward/backward placement-count tables for one line (Float64, saturating).
// F[i][p]: # ways to place the first i blocks in [0,p) with a clean (empty) tail.
// G[i][p]: # ways to place the last i blocks in [p,n) with a clean (empty) head.
// Counts saturate at COUNT_CAP; zero stays exact, so feasibility tests are exact.
const COUNT_CAP = 1e15;
const fwd = new Float64Array((MAXK + 1) * (MAXN + 1));
const bwd = new Float64Array((MAXK + 1) * (MAXN + 1));
function countTables(line: Int8Array, n: number, clue: number[]): number {
  const k = clue.length;
  const W = MAXN + 1;
  let filled = 0;
  for (let p = 0; p <= n; p++) {
    if (p > 0 && line[p - 1] === FILLED) filled++;
    fwd[p] = filled === 0 ? 1 : 0;
  }
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    fwd[i * W + 0] = 0;
    for (let p = 1; p <= n; p++) {
      let v = 0;
      if (line[p - 1] !== FILLED) v = fwd[i * W + p - 1];
      if (p >= b) {
        let blockOk = true;
        for (let x = p - b; x < p; x++) if (line[x] === EMPTY) { blockOk = false; break; }
        if (blockOk) {
          if (i === 1) v += fwd[p - b];
          else if (p - b >= 1 && line[p - b - 1] !== FILLED) v += fwd[(i - 1) * W + p - b - 1];
        }
      }
      if (v > COUNT_CAP) v = COUNT_CAP;
      fwd[i * W + p] = v;
    }
  }
  filled = 0;
  for (let p = n; p >= 0; p--) {
    if (p < n && line[p] === FILLED) filled++;
    bwd[p] = filled === 0 ? 1 : 0;
  }
  for (let i = 1; i <= k; i++) {
    const b = clue[k - i];
    bwd[i * W + n] = 0;
    for (let p = n - 1; p >= 0; p--) {
      let v = 0;
      if (line[p] !== FILLED) v = bwd[i * W + p + 1];
      if (p + b <= n) {
        let blockOk = true;
        for (let x = p; x < p + b; x++) if (line[x] === EMPTY) { blockOk = false; break; }
        if (blockOk) {
          if (i === 1) v += bwd[p + b];
          else if (p + b < n && line[p + b] !== FILLED) v += bwd[(i - 1) * W + p + b + 1];
        }
      }
      if (v > COUNT_CAP) v = COUNT_CAP;
      bwd[i * W + p] = v;
    }
  }
  return fwd[k * W + n];
}

// Feasible start positions for block j of one line, from the tables built
// by countTables for that same line. Call countTables first.
function feasibleStarts(line: Int8Array, n: number, clue: number[], j: number): number[] {
  const k = clue.length;
  const b = clue[j];
  const W = MAXN + 1;
  let minS = 0;
  for (let t = 0; t < j; t++) minS += clue[t] + 1;
  let rest = 0;
  for (let t = j; t < k; t++) rest += clue[t] + 1;
  const maxS = n - rest + 1;
  const out: number[] = [];
  for (let s = minS; s <= maxS; s++) {
    let ok = true;
    for (let x = s; x < s + b; x++) if (line[x] === EMPTY) { ok = false; break; }
    if (!ok) continue;
    if (j === 0) {
      if (fwd[s] === 0) continue;
    } else {
      if (s < 1 || line[s - 1] === FILLED || fwd[j * W + s - 1] === 0) continue;
    }
    if (j === k - 1) {
      if (bwd[s + b] === 0) continue;
    } else {
      if (s + b >= n || line[s + b] === FILLED || bwd[(k - j - 1) * W + s + b + 1] === 0) continue;
    }
    out.push(s);
  }
  return out;
}

// ---- puzzle solver ------------------------------------------------------

class Solver {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array;
  lineSolves = 0;
  nodes = 0;
  trialSolves = 0;
  probeCap = 250000;
  lineSolveCap = 150000;
  // Probing pays only on small/medium puzzles; on large dense puzzles each
  // trial is a full propagation that almost never contradicts, so skip it.
  useProbe: boolean;
  // Uncounted counting work (placement counts / tables), charged in
  // line-solve equivalents so the work budgets bound real time.
  countWork = 0;
  // propagation work stacks
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
  stackIsRow: Uint8Array;
  stackIdx: Int32Array;
  stackTop = 0;

  constructor(p: Puzzle) {
    this.w = p.w;
    this.h = p.h;
    this.rows = p.rows;
    this.cols = p.cols;
    this.useProbe = p.w * p.h <= 2500;
    this.grid = new Int8Array(p.w * p.h);
    this.rowDirty = new Uint8Array(p.h);
    this.colDirty = new Uint8Array(p.w);
    this.stackIsRow = new Uint8Array(p.w + p.h + 4);
    this.stackIdx = new Int32Array(p.w + p.h + 4);
  }

  work(): number {
    return this.lineSolves + this.countWork;
  }

  private pushLine(isRow: boolean, idx: number): void {
    if (isRow) {
      if (this.rowDirty[idx] === 1) return;
      this.rowDirty[idx] = 1;
    } else {
      if (this.colDirty[idx] === 1) return;
      this.colDirty[idx] = 1;
    }
    this.stackIsRow[this.stackTop] = isRow ? 1 : 0;
    this.stackIdx[this.stackTop] = idx;
    this.stackTop++;
  }

  private markAllDirty(): void {
    this.stackTop = 0;
    this.rowDirty.fill(0);
    this.colDirty.fill(0);
    for (let r = 0; r < this.h; r++) this.pushLine(true, r);
    for (let c = 0; c < this.w; c++) this.pushLine(false, c);
  }

  private resetStack(): void {
    this.stackTop = 0;
    this.rowDirty.fill(0);
    this.colDirty.fill(0);
  }

  // Propagate constraints to a fixed point. With full=true every line is
  // (re)solved; otherwise only lines already on the dirty stack are solved.
  // Returns false on contradiction.
  propagate(full: boolean): boolean {
    if (full) this.markAllDirty();
    const out = new Int8Array(MAXN);
    while (this.stackTop > 0) {
      this.stackTop--;
      const isRow = this.stackIsRow[this.stackTop] === 1;
      const idx = this.stackIdx[this.stackTop];
      if (isRow) this.rowDirty[idx] = 0;
      else this.colDirty[idx] = 0;
      const n = isRow ? this.w : this.h;
      const clue = isRow ? this.rows[idx] : this.cols[idx];
      // extract line
      if (isRow) {
        const base = idx * this.w;
        for (let c = 0; c < this.w; c++) lineBuf[c] = this.grid[base + c];
      } else {
        for (let r = 0; r < this.h; r++) lineBuf[r] = this.grid[r * this.w + idx];
      }
      this.lineSolves++;
      const res = solveLine(lineBuf, n, clue, out);
      if (res === 0) return false;
      if (res === 1) {
        // apply forced cells; crossing lines become dirty
        if (isRow) {
          const base = idx * this.w;
          for (let c = 0; c < this.w; c++) {
            if (out[c] !== UNKNOWN && this.grid[base + c] === UNKNOWN) {
              this.grid[base + c] = out[c];
              this.pushLine(false, c);
            }
          }
        } else {
          for (let r = 0; r < this.h; r++) {
            if (out[r] !== UNKNOWN && this.grid[r * this.w + idx] === UNKNOWN) {
              this.grid[r * this.w + idx] = out[r];
              this.pushLine(true, r);
            }
          }
        }
      }
    }
    return true;
  }

  unknownCount(): number {
    let u = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) u++;
    return u;
  }

  isSolved(): boolean {
    return this.unknownCount() === 0;
  }

  // Choose branch line: row/col with fewest unknown cells (>0). Returns
  // {isRow, idx, firstUnknown} or null when no unknowns.
  chooseBranch(): { isRow: boolean; idx: number; cell: number } | null {
    let bestUnknown = 1e9;
    let bestIsRow = true;
    let bestIdx = -1;
    let bestCell = -1;
    for (let r = 0; r < this.h; r++) {
      let u = 0;
      let first = -1;
      const base = r * this.w;
      for (let c = 0; c < this.w; c++) {
        if (this.grid[base + c] === UNKNOWN) {
          if (first < 0) first = c;
          u++;
        }
      }
      if (u > 0 && u < bestUnknown) {
        bestUnknown = u;
        bestIsRow = true;
        bestIdx = r;
        bestCell = first;
      }
    }
    for (let c = 0; c < this.w; c++) {
      let u = 0;
      let first = -1;
      for (let r = 0; r < this.h; r++) {
        if (this.grid[r * this.w + c] === UNKNOWN) {
          if (first < 0) first = r;
          u++;
        }
      }
      if (u > 0 && u < bestUnknown) {
        bestUnknown = u;
        bestIsRow = false;
        bestIdx = c;
        bestCell = first;
      }
    }
    if (bestIdx < 0) return null;
    return { isRow: bestIsRow, idx: bestIdx, cell: bestCell };
  }

  // Choose branch line: the row/column (with unknown cells) having the
  // fewest consistent placements (>= 2). Ties: lowest index, rows first.
  // Returns "contradiction" when a line has 0 placements, "fallback" when
  // every line has more than PLACEMENT_CAP placements, null when no line
  // has >= 2 placements.
  chooseLineBranch(): { isRow: boolean; idx: number; placements: Int8Array[] } | "fallback" | "contradiction" | null {
    let bestCount = PLACEMENT_CAP + 1;
    let bestIsRow = true;
    let bestIdx = -1;
    const line = new Int8Array(MAXN);
    for (let r = 0; r < this.h; r++) {
      let u = 0;
      const base = r * this.w;
      for (let c = 0; c < this.w; c++) {
        line[c] = this.grid[base + c];
        if (this.grid[base + c] === UNKNOWN) u++;
      }
      if (u === 0) continue;
      const c = countPlacements(line, this.w, this.rows[r], PLACEMENT_CAP);
      if (c === 0) return "contradiction";
      if (c >= 2 && c < bestCount) {
        bestCount = c;
        bestIsRow = true;
        bestIdx = r;
      }
    }
    for (let c = 0; c < this.w; c++) {
      let u = 0;
      for (let r = 0; r < this.h; r++) {
        line[r] = this.grid[r * this.w + c];
        if (this.grid[r * this.w + c] === UNKNOWN) u++;
      }
      if (u === 0) continue;
      const n = countPlacements(line, this.h, this.cols[c], PLACEMENT_CAP);
      if (n === 0) return "contradiction";
      if (n >= 2 && n < bestCount) {
        bestCount = n;
        bestIsRow = false;
        bestIdx = c;
      }
    }
    if (bestIdx < 0) return null;
    if (bestCount > PLACEMENT_CAP) return "fallback";
    this.countWork += this.w + this.h; // one line-solve per line counted
    if (bestIsRow) {
      const base = bestIdx * this.w;
      for (let c = 0; c < this.w; c++) line[c] = this.grid[base + c];
      const placements = enumeratePlacements(line, this.w, this.rows[bestIdx], PLACEMENT_CAP);
      if (placements.length === 0) return "contradiction";
      return { isRow: true, idx: bestIdx, placements };
    }
    for (let r = 0; r < this.h; r++) line[r] = this.grid[r * this.w + bestIdx];
    const placements = enumeratePlacements(line, this.h, this.cols[bestIdx], PLACEMENT_CAP);
    if (placements.length === 0) return "contradiction";
    return { isRow: false, idx: bestIdx, placements };
  }

  // Choose a block-position branch: scan lines by fewest unknown cells
  // (rows first on ties); take the first line with a block having >= 2
  // feasible start positions, and its block with the fewest such starts.
  // Returns "contradiction" when a line has a block with 0 feasible starts.
  chooseBlockBranch(): { isRow: boolean; idx: number; block: number; starts: number[] } | "contradiction" | null {
    const order: { isRow: boolean; idx: number; u: number }[] = [];
    for (let r = 0; r < this.h; r++) {
      let u = 0;
      const base = r * this.w;
      for (let c = 0; c < this.w; c++) if (this.grid[base + c] === UNKNOWN) u++;
      if (u > 0) order.push({ isRow: true, idx: r, u });
    }
    for (let c = 0; c < this.w; c++) {
      let u = 0;
      for (let r = 0; r < this.h; r++) if (this.grid[r * this.w + c] === UNKNOWN) u++;
      if (u > 0) order.push({ isRow: false, idx: c, u });
    }
    order.sort((a, b) => a.u - b.u || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    const line = new Int8Array(MAXN);
    for (const ln of order) {
      const n = ln.isRow ? this.w : this.h;
      const clue = ln.isRow ? this.rows[ln.idx] : this.cols[ln.idx];
      if (clue.length === 0) continue;
      if (ln.isRow) {
        const base = ln.idx * this.w;
        for (let c = 0; c < this.w; c++) line[c] = this.grid[base + c];
      } else {
        for (let r = 0; r < this.h; r++) line[r] = this.grid[r * this.w + ln.idx];
      }
      const total = countTables(line, n, clue);
      this.countWork += n; // one line-solve per table built
      if (total === 0) return "contradiction";
      let bestBlock = -1;
      let bestStarts: number[] = [];
      for (let j = 0; j < clue.length; j++) {
        const st = feasibleStarts(line, n, clue, j);
        if (st.length === 0) return "contradiction";
        if (st.length >= 2 && (bestBlock < 0 || st.length < bestStarts.length)) {
          bestBlock = j;
          bestStarts = st;
        }
      }
      if (bestBlock >= 0) return { isRow: ln.isRow, idx: ln.idx, block: bestBlock, starts: bestStarts };
    }
    return null;
  }

  // Trial: set one cell to val on a copy of the grid and propagate.
  // Returns true when consistent. Trial work counts toward lineSolves.
  private tryValue(cellPos: number, row: number, col: number, val: number): boolean {
    const saved = this.grid.slice();
    const before = this.lineSolves;
    this.resetStack();
    this.grid[cellPos] = val;
    this.pushLine(true, row);
    this.pushLine(false, col);
    const ok = this.propagate(false);
    this.trialSolves += this.lineSolves - before;
    this.grid.set(saved);
    this.resetStack();
    return ok;
  }

  // Single-cell probing: for unknown cells of the branch line, try both
  // values; when one contradicts, the other is forced. Repeats until no
  // more probe fix is found (or the trial budget is spent). Returns false
  // on contradiction.
  probe(): boolean {
    while (true) {
      if (this.isSolved()) return true;
      const br = this.chooseBranch();
      if (br === null) return true;
      // unknown cells of the branch line, as grid positions
      let count = 0;
      const cells = new Int32Array(MAXN);
      if (br.isRow) {
        const base = br.idx * this.w;
        for (let c = 0; c < this.w; c++) {
          if (this.grid[base + c] === UNKNOWN) cells[count++] = base + c;
        }
      } else {
        for (let r = 0; r < this.h; r++) {
          if (this.grid[r * this.w + br.idx] === UNKNOWN) cells[count++] = r * this.w + br.idx;
        }
      }
      let fixedPos = -1;
      let fixedVal = -1;
      for (let i = 0; i < count; i++) {
        if (this.trialSolves > this.probeCap) return true; // out of probe budget
        const pos = cells[i];
        const row = Math.floor(pos / this.w);
        const col = pos % this.w;
        if (!this.tryValue(pos, row, col, FILLED)) {
          fixedPos = pos;
          fixedVal = EMPTY;
          break;
        }
        if (!this.tryValue(pos, row, col, EMPTY)) {
          fixedPos = pos;
          fixedVal = FILLED;
          break;
        }
      }
      if (fixedPos < 0) return true; // no probe fix; caller branches
      this.grid[fixedPos] = fixedVal;
      this.resetStack();
      this.pushLine(true, Math.floor(fixedPos / this.w));
      this.pushLine(false, fixedPos % this.w);
      if (!this.propagate(false)) return false;
    }
  }

  // One pass of global probing: scan all unknown cells (row-major); when one
  // value contradicts, fix the other. Returns the number of cells fixed,
  // or -1 on contradiction.
  globalProbeOnePass(): number {
    let fixed = 0;
    for (let pos = 0; pos < this.grid.length; pos++) {
      if (this.grid[pos] !== UNKNOWN) continue;
      if (this.trialSolves > this.probeCap) return fixed;
      const row = Math.floor(pos / this.w);
      const col = pos % this.w;
      if (!this.tryValue(pos, row, col, FILLED)) {
        this.grid[pos] = EMPTY;
        fixed++;
        this.resetStack();
        this.pushLine(true, row);
        this.pushLine(false, col);
        if (!this.propagate(false)) return -1;
        continue;
      }
      if (!this.tryValue(pos, row, col, EMPTY)) {
        this.grid[pos] = FILLED;
        fixed++;
        this.resetStack();
        this.pushLine(true, row);
        this.pushLine(false, col);
        if (!this.propagate(false)) return -1;
      }
    }
    return fixed;
  }

  // Global probing to a fixed point (bounded by probeCap). Returns false on
  // contradiction. Powerful on mid-size random puzzles; run at the root only.
  globalProbe(): boolean {
    while (true) {
      if (this.isSolved()) return true;
      const f = this.globalProbeOnePass();
      if (f < 0) return false;
      if (f === 0) return true;
    }
  }

  // DFS with propagation. nodeBudget counts search nodes for this puzzle.
  // Returns true when solved. On budget exhaustion returns false, leaving
  // the grid in a propagated partial state. Depth is capped so the
  // recursion can never overflow the call stack; a capped path just fails.
  search(nodeBudget: number, globalWork: { lineSolves: number; cap: number }, depth = 0): boolean {
    this.nodes++;
    if (depth > 1200) return false;
    if (this.nodes > nodeBudget) return false;
    if (this.work() > this.lineSolveCap) return false;
    if (this.work() + globalWork.lineSolves > globalWork.cap) return false;
    // First node of a puzzle needs a full pass; deeper nodes only re-solve
    // lines touched by the branch cell (the grid is already propagated).
    if (!this.propagate(this.nodes === 1)) return false;
    if (this.isSolved()) return true;
    if (this.nodes === 1) {
      // Root only: global probing (all cells) to a fixed point.
      if (this.useProbe && !this.globalProbe()) return false;
    } else if (this.useProbe && !this.probe()) {
      return false;
    }
    if (this.isSolved()) return true;
    const lb = this.chooseLineBranch();
    if (lb === "contradiction") return false;
    if (typeof lb === "object" && lb !== null) {
      // Line-placement branching: try each placement of the chosen line.
      const saved = this.grid.slice();
      for (const pl of lb.placements) {
        this.grid.set(saved);
        this.resetStack();
        if (lb.isRow) {
          const base = lb.idx * this.w;
          for (let c = 0; c < this.w; c++) {
            if (this.grid[base + c] !== pl[c]) {
              this.grid[base + c] = pl[c];
              this.pushLine(false, c);
            }
          }
          this.pushLine(true, lb.idx);
        } else {
          for (let r = 0; r < this.h; r++) {
            if (this.grid[r * this.w + lb.idx] !== pl[r]) {
              this.grid[r * this.w + lb.idx] = pl[r];
              this.pushLine(true, r);
            }
          }
          this.pushLine(false, lb.idx);
        }
        if (this.search(nodeBudget, globalWork, depth + 1)) return true;
      }
      this.grid.set(saved);
      this.resetStack();
      return false;
    }
    // Block-position branching: fix one block's start position. Used when
    // every line has too many placements to enumerate whole lines.
    const bb = this.chooseBlockBranch();
    if (bb === "contradiction") return false;
    if (typeof bb === "object" && bb !== null) {
      const clue = bb.isRow ? this.rows[bb.idx] : this.cols[bb.idx];
      const b = clue[bb.block];
      const saved = this.grid.slice();
      for (const s of bb.starts) {
        this.grid.set(saved);
        this.resetStack();
        if (bb.isRow) {
          const base = bb.idx * this.w;
          const put = (c: number, val: number): void => {
            if (this.grid[base + c] === UNKNOWN) {
              this.grid[base + c] = val;
              this.pushLine(false, c);
            }
          };
          if (bb.block === 0) for (let c = 0; c < s; c++) put(c, EMPTY);
          else put(s - 1, EMPTY);
          for (let c = s; c < s + b; c++) put(c, FILLED);
          if (bb.block === clue.length - 1) for (let c = s + b; c < this.w; c++) put(c, EMPTY);
          else put(s + b, EMPTY);
          this.pushLine(true, bb.idx);
        } else {
          const put = (r: number, val: number): void => {
            if (this.grid[r * this.w + bb.idx] === UNKNOWN) {
              this.grid[r * this.w + bb.idx] = val;
              this.pushLine(true, r);
            }
          };
          if (bb.block === 0) for (let r = 0; r < s; r++) put(r, EMPTY);
          else put(s - 1, EMPTY);
          for (let r = s; r < s + b; r++) put(r, FILLED);
          if (bb.block === clue.length - 1) for (let r = s + b; r < this.h; r++) put(r, EMPTY);
          else put(s + b, EMPTY);
          this.pushLine(false, bb.idx);
        }
        if (this.search(nodeBudget, globalWork, depth + 1)) return true;
      }
      this.grid.set(saved);
      this.resetStack();
      return false;
    }
    // Fallback: v1 single-cell branching (every line has >2000 placements,
    // or no line branch was available).
    const br = this.chooseBranch();
    if (br === null) return true;
    const cellPos = br.isRow
      ? br.idx * this.w + br.cell
      : br.cell * this.w + br.idx;
    const cellRow = br.isRow ? br.idx : br.cell;
    const cellCol = br.isRow ? br.cell : br.idx;
    const saved = this.grid.slice();
    for (let v = 0; v < 2; v++) {
      const val = v === 0 ? FILLED : EMPTY;
      this.grid.set(saved);
      this.resetStack();
      this.grid[cellPos] = val;
      this.pushLine(true, cellRow);
      this.pushLine(false, cellCol);
      if (this.search(nodeBudget, globalWork, depth + 1)) return true;
    }
    this.grid.set(saved);
    this.resetStack();
    return false;
  }
}

function lineMatches(line: Int8Array, n: number, clue: number[]): boolean {
  const runs: number[] = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (line[i] === FILLED) run++;
    else {
      if (run > 0) runs.push(run);
      run = 0;
    }
  }
  if (run > 0) runs.push(run);
  if (runs.length !== clue.length) return false;
  for (let i = 0; i < runs.length; i++) if (runs[i] !== clue[i]) return false;
  return true;
}

function verifyGrid(grid: Int8Array, p: Puzzle): boolean {
  for (let r = 0; r < p.h; r++) {
    for (let c = 0; c < p.w; c++) lineBuf[c] = grid[r * p.w + c];
    if (!lineMatches(lineBuf, p.w, p.rows[r])) return false;
  }
  for (let c = 0; c < p.w; c++) {
    for (let r = 0; r < p.h; r++) lineBuf[r] = grid[r * p.w + c];
    if (!lineMatches(lineBuf, p.h, p.cols[c])) return false;
  }
  return true;
}

function solvePuzzle(p: Puzzle, nodeBudget: number, globalWork: { lineSolves: number; cap: number }): { grid: Int8Array; solved: boolean; nodes: number; lineSolves: number; work: number } {
  const solver = new Solver(p);
  // Large dense puzzles show no solving trend at the full cap (search
  // plateaus with most cells unknown), so cap their work lower to keep
  // the whole 10-instance run well inside the 60s budget.
  if (p.w * p.h > 2500) solver.lineSolveCap = 80000;
  const ok = solver.search(nodeBudget, globalWork);
  const solved = ok && solver.isSolved() && verifyGrid(solver.grid, p);
  return { grid: solver.grid, solved, nodes: solver.nodes, lineSolves: solver.lineSolves, work: solver.work() };
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? "/input";
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
  const ids = readdirSync(inputDir).sort();
  // Global work budget (line solves across the whole run) keeps the run
  // inside the 60s wall budget by work, never by clock.
  const globalWork = { lineSolves: 0, cap: 800000 };
  for (const id of ids) {
    const text = readFileSync(join(inputDir, id, "puzzle.txt"), "utf8");
    const p = parsePuzzle(text);
    const cells = p.w * p.h;
    // Node budget scaled with size: big puzzles get fewer nodes each, but
    // propagation usually solves them without much search.
    const nodeBudget = cells <= 600 ? 60000 : cells <= 1500 ? 30000 : 12000;
    const before = globalWork.lineSolves;
    const res = solvePuzzle(p, nodeBudget, globalWork);
    // solvePuzzle returns its own per-puzzle work count; accumulate it.
    globalWork.lineSolves = before + res.work;
    const outDir = join(outputDir, id);
    mkdirSync(outDir, { recursive: true });
    let out = "";
    for (let r = 0; r < p.h; r++) {
      let row = "";
      for (let c = 0; c < p.w; c++) {
        row += res.grid[r * p.w + c] === FILLED ? "#" : ".";
      }
      out += row + "\n";
    }
    writeFileSync(join(outDir, "solution.txt"), out);
  }
}

main();
