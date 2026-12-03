// Nonogram solver: exact line solving by automaton reachability, propagated
// over a work queue of dirty lines; probing of frontier cells (tentatively
// setting a cell both ways and keeping what both outcomes agree on, or the
// survivor when one outcome contradicts); and depth-first branching on the
// most constrained line whenever inference alone stalls.
//
// Determinism: the search never reads the clock. Work is bounded by counters
// shared across the whole set, so two runs on the same input always produce
// byte-identical output.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// ---------------------------------------------------------------------------
// Line automaton.
//
// For one clue list we build a small automaton whose states are "in the gap
// before block j" and "inside block j with t cells placed". Transitions are
// stored flat: for state s, tVal/tNext[tStart[s]..tStart[s+1]) are its moves.
// ---------------------------------------------------------------------------

function buildAutomaton(clue) {
  const k = clue.length;
  const blockOff = [];
  let stateCount = k + 1;
  for (let j = 0; j < k; j++) {
    blockOff.push(stateCount);
    stateCount += clue[j];
  }
  const tStart = new Int32Array(stateCount + 1);
  const countEdge = (s) => {
    tStart[s + 1]++;
  };
  for (let j = 0; j <= k; j++) {
    countEdge(j);
    if (j < k) countEdge(j);
  }
  for (let j = 0; j < k; j++) {
    for (let t = 1; t <= clue[j]; t++) countEdge(blockOff[j] + t - 1);
  }
  for (let s = 0; s < stateCount; s++) tStart[s + 1] += tStart[s];
  const total = tStart[stateCount];
  const tVal = new Int32Array(total);
  const tNext = new Int32Array(total);
  const cursor = Int32Array.from(tStart);
  const emit = (s, v, ns) => {
    tVal[cursor[s]] = v;
    tNext[cursor[s]] = ns;
    cursor[s]++;
  };
  for (let j = 0; j <= k; j++) {
    emit(j, EMPTY, j);
    if (j < k) emit(j, FILLED, blockOff[j]);
  }
  for (let j = 0; j < k; j++) {
    for (let t = 1; t <= clue[j]; t++) {
      const s = blockOff[j] + t - 1;
      if (t < clue[j]) emit(s, FILLED, s + 1);
      else emit(s, EMPTY, j + 1);
    }
  }
  const accepting = new Uint8Array(stateCount);
  accepting[k] = 1;
  if (k > 0) accepting[blockOff[k - 1] + clue[k - 1] - 1] = 1;
  return { tStart, tVal, tNext, accepting, stateCount };
}

const automatonCache = new Map();
function automatonFor(clue) {
  const key = clue.join(',');
  let a = automatonCache.get(key);
  if (!a) {
    a = buildAutomaton(clue);
    automatonCache.set(key, a);
  }
  return a;
}

// ---------------------------------------------------------------------------
// Line refinement. Given a clue and the line's current cells (an Int8Array
// view of UNKNOWN/EMPTY/FILLED), write every forced cell value back into it.
// Returns false when no completion of the line fits the known cells.
// ---------------------------------------------------------------------------

const MAXN = 128;
const MAXS = 512;
const fwdBuf = new Uint8Array((MAXN + 1) * MAXS);
const bwdBuf = new Uint8Array((MAXN + 1) * MAXS);

function refineLine(clue, cells) {
  const n = cells.length;
  const a = automatonFor(clue);
  const S = a.stateCount;
  const { tStart, tVal, tNext, accepting } = a;
  fwdBuf.fill(0, 0, S);
  fwdBuf[0] = 1; // the start state is gap state 0
  for (let i = 0; i < n; i++) {
    const curOff = i * S;
    const nxtOff = (i + 1) * S;
    fwdBuf.fill(0, nxtOff, nxtOff + S);
    const known = cells[i];
    for (let s = 0; s < S; s++) {
      if (!fwdBuf[curOff + s]) continue;
      for (let t = tStart[s]; t < tStart[s + 1]; t++) {
        if (known === UNKNOWN || known === tVal[t]) fwdBuf[nxtOff + tNext[t]] = 1;
      }
    }
  }
  let anyPath = 0;
  for (let s = 0; s < S; s++) if (fwdBuf[n * S + s] && accepting[s]) anyPath = 1;
  if (!anyPath) return false;
  for (let s = 0; s < S; s++) bwdBuf[n * S + s] = accepting[s];
  for (let i = n - 1; i >= 0; i--) {
    const off = i * S;
    const nxtOff = (i + 1) * S;
    bwdBuf.fill(0, off, off + S);
    const known = cells[i];
    for (let s = 0; s < S; s++) {
      for (let t = tStart[s]; t < tStart[s + 1]; t++) {
        if ((known === UNKNOWN || known === tVal[t]) && bwdBuf[nxtOff + tNext[t]]) {
          bwdBuf[off + s] = 1;
          break;
        }
      }
    }
  }
  for (let i = 0; i < n; i++) {
    if (cells[i] !== UNKNOWN) continue;
    const off = i * S;
    const nxtOff = (i + 1) * S;
    let canEmpty = 0;
    let canFill = 0;
    for (let s = 0; s < S; s++) {
      if (!fwdBuf[off + s]) continue;
      for (let t = tStart[s]; t < tStart[s + 1]; t++) {
        if (!bwdBuf[nxtOff + tNext[t]]) continue;
        if (tVal[t] === EMPTY) canEmpty = 1;
        else canFill = 1;
      }
      if (canEmpty && canFill) break;
    }
    if (!canEmpty && !canFill) return false;
    if (canFill && !canEmpty) cells[i] = FILLED;
    else if (canEmpty && !canFill) cells[i] = EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation over a queue of dirty lines. Line ids: rows 0..height-1,
// columns height..height+width-1. `seed` lists the lines to start from (the
// lines through a freshly set cell), or null for every line. A changed cell
// enqueues the line crossing it. Returns false on contradiction.
// ---------------------------------------------------------------------------

function propagate(p, grid, seed) {
  const { width, height, rowClues, colClues } = p;
  const totalLines = height + width;
  const inQueue = new Uint8Array(totalLines);
  const queue = new Int32Array(totalLines * 2);
  let qHead = 0;
  let qTail = 0;
  const push = (line) => {
    if (!inQueue[line]) {
      inQueue[line] = 1;
      queue[qTail++] = line;
    }
  };
  if (seed === null) {
    for (let l = 0; l < totalLines; l++) push(l);
  } else {
    for (const l of seed) push(l);
  }
  const buf = new Int8Array(Math.max(width, height));
  const before = new Int8Array(Math.max(width, height));
  while (qHead < qTail) {
    const line = queue[qHead++];
    inQueue[line] = 0;
    if (line < height) {
      const r = line;
      const base = r * width;
      let unknowns = 0;
      for (let c = 0; c < width; c++) {
        buf[c] = grid[base + c];
        before[c] = buf[c];
        if (buf[c] === UNKNOWN) unknowns++;
      }
      if (unknowns === 0) continue;
      if (!refineLine(rowClues[r], buf.subarray(0, width))) return false;
      for (let c = 0; c < width; c++) {
        if (buf[c] !== before[c]) {
          grid[base + c] = buf[c];
          push(height + c);
        }
      }
    } else {
      const c = line - height;
      let unknowns = 0;
      for (let r = 0; r < height; r++) {
        buf[r] = grid[r * width + c];
        before[r] = buf[r];
        if (buf[r] === UNKNOWN) unknowns++;
      }
      if (unknowns === 0) continue;
      if (!refineLine(colClues[c], buf.subarray(0, height))) return false;
      for (let r = 0; r < height; r++) {
        if (buf[r] !== before[r]) {
          grid[r * width + c] = buf[r];
          push(r);
        }
      }
    }
  }
  return true;
}

// Verify a completed grid against every clue.
function gridSatisfies(p, grid) {
  const { width, height, rowClues, colClues } = p;
  const matches = (vals, n, clue) => {
    let ci = 0;
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (vals[i] === FILLED) run++;
      else if (run > 0) {
        if (clue[ci] !== run) return false;
        ci++;
        run = 0;
      }
    }
    if (run > 0) {
      if (clue[ci] !== run) return false;
      ci++;
    }
    return ci === clue.length;
  };
  const vals = new Int8Array(Math.max(width, height));
  for (let r = 0; r < height; r++) {
    for (let c = 0; c < width; c++) vals[c] = grid[r * width + c];
    if (!matches(vals, width, rowClues[r])) return false;
  }
  for (let c = 0; c < width; c++) {
    for (let r = 0; r < height; r++) vals[r] = grid[r * width + c];
    if (!matches(vals, height, colClues[c])) return false;
  }
  return true;
}

function countUnknowns(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Unknown cells touching a known cell orthogonally: the frontier, where a
// tentative assignment can actually bite.
function frontierCells(p, grid) {
  const { width, height } = p;
  const out = [];
  for (let r = 0; r < height; r++) {
    for (let c = 0; c < width; c++) {
      const idx = r * width + c;
      if (grid[idx] !== UNKNOWN) continue;
      if (
        (r > 0 && grid[idx - width] !== UNKNOWN) ||
        (r + 1 < height && grid[idx + width] !== UNKNOWN) ||
        (c > 0 && grid[idx - 1] !== UNKNOWN) ||
        (c + 1 < width && grid[idx + 1] !== UNKNOWN)
      ) {
        out.push(idx);
      }
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Probing. For each frontier cell in turn, propagate both tentative values
// on copies of the current grid. A value that contradicts is impossible, so
// the other is forced; cells both outcomes agree on are forced too.
// Deductions are applied as they are found and the scan continues over the
// remaining cells against the refined grid (no restart from scratch), until
// a whole pass makes no deduction. Returns -1 when the grid contradicts.
// ---------------------------------------------------------------------------

function probePass(p, grid, budget) {
  const { width, height } = p;
  let changed = false;
  const cells = frontierCells(p, grid);
  for (const idx of cells) {
    if (grid[idx] !== UNKNOWN) continue;
    if (budget.probes <= 1) break;
    const r = Math.floor(idx / width);
    const c = idx - r * width;
    budget.probes -= 2;
    const asFilled = Int8Array.from(grid);
    asFilled[idx] = FILLED;
    const filledOk = propagate(p, asFilled, [r, height + c]);
    const asEmpty = Int8Array.from(grid);
    asEmpty[idx] = EMPTY;
    const emptyOk = propagate(p, asEmpty, [r, height + c]);
    if (!filledOk && !emptyOk) return -1;
    if (!filledOk || !emptyOk) {
      grid[idx] = filledOk ? FILLED : EMPTY;
      if (!propagate(p, grid, [r, height + c])) return -1;
      changed = true;
      continue;
    }
    const seed = new Set();
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && asFilled[i] !== UNKNOWN && asFilled[i] === asEmpty[i]) {
        grid[i] = asFilled[i];
        seed.add(Math.floor(i / width));
        seed.add(height + (i % width));
      }
    }
    if (seed.size > 0) {
      if (!propagate(p, grid, [...seed])) return -1;
      changed = true;
    }
  }
  return changed ? 1 : 0;
}

function probeToFixedPoint(p, grid, budget) {
  for (let pass = 0; pass < 6; pass++) {
    const step = probePass(p, grid, budget);
    if (step <= 0) return step;
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Search: propagate, probe to a fixed point, then branch on the first
// unknown cell of the most constrained line (fewest unknowns).
// ---------------------------------------------------------------------------

function pickBranchCell(p, grid) {
  const { width, height } = p;
  let bestIdx = -1;
  let bestUnknowns = Infinity;
  for (let r = 0; r < height; r++) {
    let unknowns = 0;
    let firstUnknown = -1;
    for (let c = 0; c < width; c++) {
      if (grid[r * width + c] === UNKNOWN) {
        unknowns++;
        if (firstUnknown < 0) firstUnknown = r * width + c;
      }
    }
    if (unknowns > 0 && unknowns < bestUnknowns) {
      bestUnknowns = unknowns;
      bestIdx = firstUnknown;
      if (unknowns === 1) return bestIdx;
    }
  }
  for (let c = 0; c < width; c++) {
    let unknowns = 0;
    let firstUnknown = -1;
    for (let r = 0; r < height; r++) {
      if (grid[r * width + c] === UNKNOWN) {
        unknowns++;
        if (firstUnknown < 0) firstUnknown = r * width + c;
      }
    }
    if (unknowns > 0 && unknowns < bestUnknowns) {
      bestUnknowns = unknowns;
      bestIdx = firstUnknown;
      if (unknowns === 1) return bestIdx;
    }
  }
  return bestIdx;
}

function search(p, grid, budget, seed) {
  if (!propagate(p, grid, seed)) return null;
  if (probeToFixedPoint(p, grid, budget) < 0) return null;
  if (countUnknowns(grid) === 0) return gridSatisfies(p, grid) ? grid : null;
  const idx = pickBranchCell(p, grid);
  if (idx === -1) return gridSatisfies(p, grid) ? grid : null;
  if (budget.nodes <= 0) return null;
  budget.nodes--;
  const { width, height } = p;
  const r = Math.floor(idx / width);
  const c = idx - r * width;
  let need = 0;
  let open = 0;
  for (const b of p.rowClues[r]) need += b;
  for (let cc = 0; cc < width; cc++) {
    const v = grid[r * width + cc];
    if (v === FILLED) need--;
    else if (v === UNKNOWN) open++;
  }
  const order = open > 0 && need * 2 >= open ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const next = Int8Array.from(grid);
    next[idx] = v;
    const solved = search(p, next, budget, [r, height + c]);
    if (solved !== null) return solved;
    if (budget.nodes <= 0) return null;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Profile search. The line automaton is deterministic (each state has at
// most one move per cell value), so a column's whole future is one state.
// We fill the grid row by row: a row pattern is generated cell by cell from
// the row's automaton, keeping only moves every column automaton can take
// and can still finish from (a per-column backward reachability table).
// After each row is committed, full line propagation runs over the rest of
// the grid: the cells it forces below prune later rows hard, and a
// contradiction sends the search back to try the next pattern.
// ---------------------------------------------------------------------------

function dfaOf(clue) {
  const a = automatonFor(clue);
  const dfa = new Int16Array(a.stateCount * 2).fill(-1);
  for (let s = 0; s < a.stateCount; s++) {
    for (let t = a.tStart[s]; t < a.tStart[s + 1]; t++) {
      dfa[s * 2 + a.tVal[t]] = a.tNext[t];
    }
  }
  return { dfa, accepting: a.accepting, stateCount: a.stateCount };
}

// fin[pos * S + s]: from state s about to fill position pos, some completion
// of positions pos..n-1 ends in an accepting state, respecting known cells.
function finishTable(dfaInfo, known) {
  const n = known.length;
  const S = dfaInfo.stateCount;
  const { dfa, accepting } = dfaInfo;
  const fin = new Uint8Array((n + 1) * S);
  for (let s = 0; s < S; s++) fin[n * S + s] = accepting[s];
  for (let pos = n - 1; pos >= 0; pos--) {
    const kv = known[pos];
    for (let s = 0; s < S; s++) {
      let ok = 0;
      for (let v = 0; v <= 1; v++) {
        if (kv !== UNKNOWN && kv !== v) continue;
        const ns = dfa[s * 2 + v];
        if (ns >= 0 && fin[(pos + 1) * S + ns]) {
          ok = 1;
          break;
        }
      }
      fin[pos * S + s] = ok;
    }
  }
  return fin;
}

function solveProfile(p, grid, budget) {
  const { width, height, rowClues, colClues } = p;
  const colInfo = colClues.map(dfaOf);
  const colFin = [];
  const colKnown = new Int8Array(height);
  for (let c = 0; c < width; c++) {
    for (let r = 0; r < height; r++) colKnown[r] = grid[r * width + c];
    colFin.push(finishTable(colInfo[c], colKnown));
  }
  const rowInfo = rowClues.map(dfaOf);
  // Row finish tables depend on the row's known cells, which propagation
  // can extend between visits: cache per row, keyed by the known cells.
  const rowFinCache = new Array(height).fill(null);
  const rowKnownCache = new Array(height).fill(null);
  const colStates = new Int32Array(width);
  const pattern = new Int8Array(width);
  const allColSeeds = [];
  for (let c = 0; c < width; c++) allColSeeds.push(height + c);

  const fillRow = (r) => {
    if (r === height) return true;
    const info = rowInfo[r];
    const S = info.stateCount;
    const rowKnown = new Int8Array(width);
    for (let c = 0; c < width; c++) rowKnown[c] = grid[r * width + c];
    let rowFin = rowFinCache[r];
    if (rowFin === null || !rowKnown.every((v, i) => v === rowKnownCache[r][i])) {
      rowFin = finishTable(info, rowKnown);
      rowFinCache[r] = rowFin;
      rowKnownCache[r] = rowKnown;
    }
    const savedStates = Int32Array.from(colStates);
    const gen = (c, rowState) => {
      if (budget.steps <= 0) return false;
      if (c === width) {
        if (!info.accepting[rowState]) return false;
        // Commit the pattern, propagate the rest of the grid, recurse.
        if (budget.props <= 0) return false;
        budget.props--;
        const snapshot = Int8Array.from(grid);
        for (let cc = 0; cc < width; cc++) grid[r * width + cc] = pattern[cc];
        if (propagate(p, grid, allColSeeds) && fillRow(r + 1)) return true;
        grid.set(snapshot);
        for (let cc = 0; cc < width; cc++) colStates[cc] = savedStates[cc];
        return false;
      }
      budget.steps--;
      const kv = rowKnown[c];
      const ci = colInfo[c];
      const cS = ci.stateCount;
      const cur = colStates[c];
      let need = 0;
      for (let j = c; j < width; j++) if (rowKnown[j] === FILLED) need++;
      const order = need > 0 ? [FILLED, EMPTY] : [EMPTY, FILLED];
      for (const v of order) {
        if (kv !== UNKNOWN && kv !== v) continue;
        const nsRow = info.dfa[rowState * 2 + v];
        if (nsRow < 0) continue;
        if (!rowFin[(c + 1) * S + nsRow]) continue;
        const nsCol = ci.dfa[cur * 2 + v];
        if (nsCol < 0) continue;
        if (!colFin[c][(r + 1) * cS + nsCol]) continue;
        pattern[c] = v;
        colStates[c] = nsCol;
        if (gen(c + 1, nsRow)) return true;
        colStates[c] = cur;
        if (budget.steps <= 0) return false;
      }
      return false;
    };
    return gen(0, 0);
  };
  return fillRow(0);
}

function solvePuzzle(p, budget) {
  const grid = new Int8Array(p.width * p.height).fill(UNKNOWN);
  if (!propagate(p, grid, null)) return grid; // contradictory: cannot happen
  if (countUnknowns(grid) > 0) {
    // First line of attack: probing plus cell branching on the propagated
    // grid (fast on the small and medium tiers).
    const attempt = Int8Array.from(grid);
    const solved = search(p, attempt, budget, null);
    if (solved !== null) return solved;
    // Second line of attack: the row-by-row profile search.
    const profileGrid = Int8Array.from(grid);
    if (solveProfile(p, profileGrid, budget) && gridSatisfies(p, profileGrid)) {
      return profileGrid;
    }
  }
  if (countUnknowns(grid) === 0 && gridSatisfies(p, grid)) return grid;
  // Fallback (not expected on a generated, solvable puzzle whose search fits
  // the budget): emit the propagated partial grid with unknowns left empty,
  // so the instance is at least answered in the stated format.
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) grid[i] = EMPTY;
  return grid;
}

// ---------------------------------------------------------------------------
// Driver: read every instance under the input dir, solve, write solutions.
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(clue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(clue(lines[1 + height + c]));
  return { width, height, rowClues, colClues };
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT_DIR).sort()) {
  const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const p = parsePuzzle(text);
  // A fresh, deterministic work budget per puzzle, sized by its area: the
  // same input always spends it the same way, so runs are reproducible,
  // and the whole set's worst case stays inside the shared wall budget.
  const area = p.width * p.height;
  const budget = {
    nodes: area <= 900 ? 60000 : area <= 2500 ? 60000 : 250,
    probes: area <= 900 ? 250000 : area <= 2500 ? 350000 : 500,
    steps: area <= 900 ? 20000000 : area <= 2500 ? 20000000 : 5000000,
    props: area <= 900 ? 20000 : area <= 2500 ? 20000 : 600,
  };
  const grid = solvePuzzle(p, budget);
  const rows = [];
  for (let r = 0; r < p.height; r++) {
    let line = '';
    for (let c = 0; c < p.width; c++) line += grid[r * p.width + c] === FILLED ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
}
