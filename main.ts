// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this bounty): exact line solving by
// forward/backward dynamic programming, propagation to a fixed point over
// dirty lines only, probing of the most constrained line at every search
// node, and depth-first search that branches on whole-line placements
// (fewest placements first) and falls back to single cells. All work is
// budgeted by counting line solves, never by the wall clock, so two runs
// on the same set are byte-identical. Standard library only, Node 22.
//
// Usage: node /bot/main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt). MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's starter does.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// propagate() / probe() outcomes
const SOLVED = 0;
const STUCK = 1;
const CONTRADICTION = 2;
const BUDGET = 3;
const CHANGED = 4;
const PROBE_STOP = 5; // probing hit its per-call work cap; grid is still valid

/** Parse puzzle.txt: "<W> <H>", H row clues, then W column clues ("0" = no blocks). */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Line solving: one line against its clue, exactly.
//
// fwd[j][i]: the first j blocks fit inside cells [0, i).
// bwd[j][i]: blocks j..k-1 fit inside cells [i, L).
// A cell is forced filled / forced empty / undecided by weighing every
// placement the known cells still allow. Scratch arrays are reused across
// calls (calls are sequential, never re-entrant).
// ---------------------------------------------------------------------------
const scratch = {
  fwd: new Uint8Array(0),
  bwd: new Uint8Array(0),
  eb: new Int32Array(0),
  fb: new Int32Array(0),
  canEmpty: new Uint8Array(0),
  fillMark: new Int32Array(0),
  out: new Int8Array(0),
  cnt: new Uint32Array(0),
};

function ensureScratch(L, k) {
  if (scratch.fwd.length < (k + 1) * (L + 1)) scratch.fwd = new Uint8Array((k + 1) * (L + 1));
  if (scratch.bwd.length < (k + 1) * (L + 2)) scratch.bwd = new Uint8Array((k + 1) * (L + 2));
  if (scratch.eb.length < L + 1) {
    scratch.eb = new Int32Array(L + 1);
    scratch.fb = new Int32Array(L + 1);
  }
  if (scratch.canEmpty.length < L) scratch.canEmpty = new Uint8Array(L);
  if (scratch.fillMark.length < L + 1) scratch.fillMark = new Int32Array(L + 1);
  if (scratch.out.length < L) scratch.out = new Int8Array(L);
  if (scratch.cnt.length < (k + 1) * (L + 1)) scratch.cnt = new Uint32Array((k + 1) * (L + 1));
}

/** Fill fwd/bwd for `line` (length L) against `clue` (length k). Returns false if no placement fits. */
function computeFB(line, clue, L, k) {
  const { fwd, bwd, eb, fb } = scratch;
  const W1 = L + 1;
  const W2 = L + 2;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => eb[b] - eb[a] === 0;
  for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  // Cells never written by the loops below must be zeroed explicitly: the
  // flat scratch is reused across calls with different strides, so stale
  // values from an earlier line would otherwise leak in.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      if (ok === 0) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fb[L] - fb[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      if (ok === 0) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1 ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  return true;
}

/**
 * Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY, `clue` its block
 * lengths. Writes the deduced line into `out` (same values where already
 * known). Returns false on contradiction.
 */
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const { fwd, bwd, eb, canEmpty, fillMark } = scratch;
  const W1 = L + 1;
  const W2 = L + 2;
  if (!computeFB(line, clue, L, k)) return false;
  canEmpty.fill(0, 0, L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (eb[e] - eb[s] !== 0) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const right =
        j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (line[c] === FILLED) {
      if (!f) return false;
      out[c] = FILLED;
    } else if (line[c] === EMPTY) {
      if (!e) return false;
      out[c] = EMPTY;
    } else {
      if (!f && !e) return false;
      out[c] = f ? (e ? UNKNOWN : FILLED) : EMPTY;
    }
  }
  return true;
}

/** Direct (closure-free) full-line checks, used on every propagation. */
function rowMatches(p, grid, y) {
  const { width: W, rows } = p;
  const clue = rows[y];
  let bi = 0;
  let run = 0;
  for (let x = 0; x < W; x++) {
    if (grid[y * W + x] === FILLED) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}
function colMatches(p, grid, x) {
  const { width: W, height: H, cols } = p;
  const clue = cols[x];
  let bi = 0;
  let run = 0;
  for (let y = 0; y < H; y++) {
    if (grid[y * W + x] === FILLED) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

/** Whether a fully set grid satisfies every clue. */
function verifyGrid(p, grid) {
  const { width: W, height: H } = p;
  for (let y = 0; y < H; y++) if (!rowMatches(p, grid, y)) return false;
  for (let x = 0; x < W; x++) if (!colMatches(p, grid, x)) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Propagation: line solving to a fixed point, dirty lines only.
// B = { work, limit, aborted }: every line solve counts 1 unit of work.
// initRD/initCD optionally restrict the first pass to those lines (used by
// trials, where a single cell changed); otherwise every line is dirty.
// A line that becomes fully set is checked at once, so a contradiction is
// never carried silently into a deeper search.
// ---------------------------------------------------------------------------
function propagate(p, grid, B, initRD, initCD) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = initRD ? initRD.slice() : new Uint8Array(H).fill(1);
  const colDirty = initCD ? initCD.slice() : new Uint8Array(W).fill(1);
  const rowUnk = new Int32Array(H);
  const colUnk = new Int32Array(W);
  let totalUnk = 0;
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    rowUnk[y] = n;
    totalUnk += n;
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    colUnk[x] = n;
  }
  // Lines already fully set must already satisfy their clue.
  for (let y = 0; y < H; y++) {
    if (rowUnk[y] === 0 && !rowMatches(p, grid, y)) return CONTRADICTION;
  }
  for (let x = 0; x < W; x++) {
    if (colUnk[x] === 0 && !colMatches(p, grid, x)) return CONTRADICTION;
  }
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let changed = true; changed; ) {
    changed = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y] || rowUnk[y] === 0) continue;
      rowDirty[y] = 0;
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      if (++B.work > B.limit) {
        B.aborted = true;
        return BUDGET;
      }
      if (!solveLine(rowBuf, rows[y], rowOut)) return CONTRADICTION;
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          rowUnk[y]--;
          colUnk[x]--;
          totalUnk--;
          colDirty[x] = 1;
          changed = true;
        }
      }
      if (rowUnk[y] === 0 && !rowMatches(p, grid, y)) return CONTRADICTION;
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x] || colUnk[x] === 0) continue;
      colDirty[x] = 0;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      if (++B.work > B.limit) {
        B.aborted = true;
        return BUDGET;
      }
      if (!solveLine(colBuf, cols[x], colOut)) return CONTRADICTION;
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          colUnk[x]--;
          rowUnk[y]--;
          totalUnk--;
          rowDirty[y] = 1;
          changed = true;
        }
      }
      if (colUnk[x] === 0 && !colMatches(p, grid, x)) return CONTRADICTION;
    }
  }
  return totalUnk === 0 ? SOLVED : STUCK;
}

// ---------------------------------------------------------------------------
// Placement counting and enumeration for one line (uses the same fwd/bwd
// tables solveLine builds). Counts are capped so a wild line never costs
// more than a bounded amount of work.
// ---------------------------------------------------------------------------

/** Number of placements of `clue` consistent with `line`, capped at `cap`. */
function countPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const { eb, cnt } = scratch;
  const W1 = L + 1;
  for (let i = 0; i < L; i++) eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
  // cnt[0][i]: no block in [0, i) needs no FILLED cell there.
  cnt[0] = 1;
  for (let i = 1; i <= L; i++) cnt[i] = line[i - 1] === FILLED ? 0 : cnt[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 0; i <= L; i++) cnt[base + i] = 0;
    for (let i = 1; i <= L; i++) {
      let n = line[i - 1] === FILLED ? 0 : cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) n += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) n += cnt[prev + s - 1];
      }
      cnt[base + i] = n >= cap ? cap : n;
    }
  }
  return cnt[k * W1 + L];
}

/**
 * Every placement of `clue` consistent with `line`, as full line values
 * (FILLED inside blocks, EMPTY elsewhere), leftmost first. At most `limit`
 * placements; returns null when there are more than `limit`.
 */
function enumeratePlacements(line, clue, limit) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  if (!computeFB(line, clue, L, k)) return [];
  const { fwd, bwd } = scratch;
  const W1 = L + 1;
  const W2 = L + 2;
  const out = [];
  const starts = new Int32Array(k);
  const place = (j, sMin) => {
    if (out.length > limit) return;
    if (j === k) {
      // No FILLED cell may remain after the last block (cells there are
      // empty in the placement; EMPTY or UNKNOWN line cells are fine).
      // sMin can pass L when the last block ends at the line's end.
      const from = sMin > L ? L : sMin;
      if (scratch.fb[L] - scratch.fb[from] !== 0) return;
      const vals = new Int8Array(L).fill(EMPTY);
      for (let t = 0; t < k; t++) for (let c = starts[t]; c < starts[t] + clue[t]; c++) vals[c] = FILLED;
      out.push(vals);
      return;
    }
    const len = clue[j];
    let restMin = 0;
    for (let t = j + 1; t < k; t++) restMin += clue[t] + 1;
    for (let s = sMin; s + len + restMin <= L; s++) {
      const e = s + len;
      if (scratch.eb[e] - scratch.eb[s] !== 0) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const right =
        j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      starts[j] = s;
      place(j + 1, e + 1);
      if (out.length > limit) return;
    }
  };
  place(0, 0);
  return out.length > limit ? null : out;
}

// ---------------------------------------------------------------------------
// Full probing: try both values of EVERY unknown cell, in row-major order,
// repeating passes until a full pass moves nothing. This is what cracks
// puzzles whose lines are individually loose but jointly constrained: one
// pass can collapse thousands of unknowns to a handful. `cap` bounds the
// extra work this call may spend (a deterministic work count, never time);
// hitting it stops probing with the grid still valid.
// ---------------------------------------------------------------------------
function probeAll(p, grid, B, cap) {
  const { width: W, height: H } = p;
  const stopAt = B.work + cap;
  for (let pass = 0; ; pass++) {
    let changedAny = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (B.work > stopAt) return changedAny ? CHANGED : PROBE_STOP;
      const y = (cell / W) | 0;
      const x = cell % W;
      const rd = new Uint8Array(H);
      const cd = new Uint8Array(W);
      rd[y] = 1;
      cd[x] = 1;
      let trialF = null;
      let trialE = null;
      let contraF = false;
      let contraE = false;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const st = propagate(p, g, B, rd, cd);
        if (st === BUDGET) return BUDGET;
        if (st === SOLVED) {
          grid.set(g);
          return SOLVED;
        }
        if (st === CONTRADICTION) {
          if (v === FILLED) contraF = true;
          else contraE = true;
        } else if (v === FILLED) trialF = g;
        else trialE = g;
      }
      if (contraF && contraE) return CONTRADICTION;
      if (contraF) {
        grid.set(trialE);
        changedAny = true;
        continue;
      }
      if (contraE) {
        grid.set(trialF);
        changedAny = true;
        continue;
      }
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trialF[i] !== UNKNOWN && trialF[i] === trialE[i]) {
          grid[i] = trialF[i];
          changedAny = true;
        }
      }
    }
    if (!changedAny) return STUCK;
  }
}

// ---------------------------------------------------------------------------
// Probing: try both values of an unknown cell on a copy, propagating only
// the lines the trial touches; a value that contradicts is ruled out, cells
// both trials agree on are kept.
// ---------------------------------------------------------------------------
function probeLine(p, grid, isRow, idx, B) {
  const { width: W, height: H } = p;
  const cells = [];
  if (isRow) {
    for (let x = 0; x < W && cells.length < 32; x++) if (grid[idx * W + x] === UNKNOWN) cells.push(idx * W + x);
  } else {
    for (let y = 0; y < H && cells.length < 32; y++) if (grid[y * W + idx] === UNKNOWN) cells.push(y * W + idx);
  }
  let changedAny = false;
  for (const cell of cells) {
    if (grid[cell] !== UNKNOWN) continue;
    const y = (cell / W) | 0;
    const x = cell % W;
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    rd[y] = 1;
    cd[x] = 1;
    let trialF = null;
    let trialE = null;
    let contraF = false;
    let contraE = false;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const st = propagate(p, g, B, rd, cd);
      if (st === BUDGET) return BUDGET;
      if (st === SOLVED) {
        grid.set(g);
        return SOLVED;
      }
      if (st === CONTRADICTION) {
        if (v === FILLED) contraF = true;
        else contraE = true;
      } else if (v === FILLED) trialF = g;
      else trialE = g;
    }
    if (contraF && contraE) return CONTRADICTION;
    if (contraF) {
      grid.set(trialE);
      changedAny = true;
      continue;
    }
    if (contraE) {
      grid.set(trialF);
      changedAny = true;
      continue;
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && trialF[i] !== UNKNOWN && trialF[i] === trialE[i]) {
        grid[i] = trialF[i];
        changedAny = true;
      }
    }
  }
  return changedAny ? CHANGED : STUCK;
}

// ---------------------------------------------------------------------------
// Depth-first search: propagate, probe the chosen line when the branch is
// wide, then branch on the line with the fewest placements (whole-line
// placements first, a single cell only when every line is wide).
// ---------------------------------------------------------------------------
function chooseBranch(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  const lineBuf = new Int8Array(Math.max(W, H));
  let best = null;
  let fallback = null; // line with the fewest unknowns, whatever its placements
  const consider = (isRow, idx, clue, len, get) => {
    let unk = 0;
    for (let i = 0; i < len; i++) {
      lineBuf[i] = get(i);
      if (lineBuf[i] === UNKNOWN) unk++;
    }
    if (unk === 0) return;
    if (fallback === null || unk < fallback.unk) fallback = { isRow, idx, unk, count: Infinity };
    // Counting placements is only worth it for fairly constrained lines.
    if (unk > 20) return;
    const count = countPlacements(lineBuf.subarray(0, len), clue, 97);
    if (
      best === null ||
      count < best.count ||
      (count === best.count && unk < best.unk) ||
      (count === best.count && unk === best.unk && isRow && !best.isRow)
    ) {
      best = { isRow, idx, count, unk };
    }
  };
  for (let y = 0; y < H; y++) consider(true, y, rows[y], W, (x) => grid[y * W + x]);
  for (let x = 0; x < W; x++) consider(false, x, cols[x], H, (y) => grid[y * W + x]);
  return best !== null ? best : fallback;
}

function dfs(p, grid, depth, B, initRD, initCD) {
  const st = propagate(p, grid, B, initRD, initCD);
  if (st === SOLVED) return grid;
  if (st === CONTRADICTION || st === BUDGET) return null;
  // Full probing once, at the root of a smaller grid: it collapses puzzles
  // whose lines are individually loose but jointly constrained (practice
  // i005: thousands of unknowns down to a handful). On the biggest grids
  // probing is nearly useless, so it is skipped there and the budget is
  // spent on search instead. Deeper nodes probe one line only.
  if (depth === 0 && p.width * p.height <= 3000) {
    const pr = probeAll(p, grid, B, 100000);
    if (pr === SOLVED) return grid;
    if (pr === CONTRADICTION || pr === BUDGET) return null;
    if (pr === CHANGED) {
      const st2 = propagate(p, grid, B);
      if (st2 === SOLVED) return grid;
      if (st2 === CONTRADICTION || st2 === BUDGET) return null;
    }
  }
  const branch = chooseBranch(p, grid);
  if (branch === null) return verifyGrid(p, grid) ? grid : null;
  const { width: W, height: H } = p;

  // Wide branch on a fairly constrained line: probe the line's cells first.
  // (On loose lines probing finds nothing, so it is skipped.)
  if (branch.count > 48 && branch.unk <= 16) {
    const pr = probeLine(p, grid, branch.isRow, branch.idx, B);
    if (pr === SOLVED) return grid;
    if (pr === CONTRADICTION || pr === BUDGET) return null;
    if (pr === CHANGED) return dfs(p, grid, depth, B);
  }

  // Narrow branch: enumerate the line's placements and try each.
  if (branch.count <= 48) {
    const len = branch.isRow ? W : H;
    const clue = branch.isRow ? p.rows[branch.idx] : p.cols[branch.idx];
    const lineBuf = new Int8Array(len);
    if (branch.isRow) for (let x = 0; x < W; x++) lineBuf[x] = grid[branch.idx * W + x];
    else for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + branch.idx];
    const placements = enumeratePlacements(lineBuf, clue, 48);
    if (placements !== null && placements.length > 0) {
      for (const vals of placements) {
        const g = grid.slice();
        const rd = new Uint8Array(H);
        const cd = new Uint8Array(W);
        if (branch.isRow) {
          rd[branch.idx] = 1;
          for (let x = 0; x < W; x++) {
            if (g[branch.idx * W + x] !== vals[x]) cd[x] = 1;
            g[branch.idx * W + x] = vals[x];
          }
        } else {
          cd[branch.idx] = 1;
          for (let y = 0; y < H; y++) {
            if (g[y * W + branch.idx] !== vals[y]) rd[y] = 1;
            g[y * W + branch.idx] = vals[y];
          }
        }
        const r = dfs(p, g, depth + 1, B, rd, cd);
        if (r !== null) return r;
        if (B.aborted) return null;
      }
      return null;
    }
  }

  // Fallback: branch on one cell of the chosen line.
  let cell = -1;
  if (branch.isRow) {
    for (let x = 0; x < W; x++) if (grid[branch.idx * W + x] === UNKNOWN) { cell = branch.idx * W + x; break; }
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + branch.idx] === UNKNOWN) { cell = y * W + branch.idx; break; }
  }
  if (cell < 0) return null;
  const cy = (cell / W) | 0;
  const cx = cell % W;
  const rd = new Uint8Array(H);
  const cd = new Uint8Array(W);
  rd[cy] = 1;
  cd[cx] = 1;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const r = dfs(p, g, depth + 1, B, rd, cd);
    if (r !== null) return r;
    if (B.aborted) return null;
  }
  return null;
}

/** Solve one puzzle within a deterministic work budget. Returns a full grid (unknowns become EMPTY on failure). */
function solveInstance(p, workLimit) {
  const B = { work: 0, limit: workLimit, aborted: false };
  const grid = new Int8Array(p.width * p.height);
  const solved = dfs(p, grid, 0, B);
  const out = solved !== null ? solved : grid;
  // Any cell still unknown is answered empty: a valid format that scores 0
  // for this instance but keeps the whole set answered.
  const text = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += out[y * p.width + x] === FILLED ? '#' : '.';
    text.push(row);
  }
  return { text: text.join('\n') + '\n', solved: solved !== null, work: B.work, aborted: B.aborted };
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set. The work budget is split across the
// instances in proportion to their size, so the total is bounded no matter
// how hard the set is, and the split never depends on the clock.
// ---------------------------------------------------------------------------
// Work budget per instance, by grid size (line solves; deterministic, no
// clock): small grids solve by propagation alone, mid grids need a full
// probing pass (practice i005: ~73k), big grids get a fixed search ticket
// each. On the practice set this sums to 520k, about 20 s locally.
function workBudget(p) {
  const cells = p.width * p.height;
  if (cells < 1000) return 10000;
  if (cells < 3000) return 120000;
  return 60000;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
for (const { id, p } of puzzles) {
  const r = solveInstance(p, workBudget(p));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), r.text);
}
