# Tiny Nonogram Solver

An original nonogram (paint-by-numbers) solver written for the make.fun
bounty "Build the best nonogram solver, 2 December 2026".

![Competition badge](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![Rank badge](https://make.fun/badge/nonogram-solver-01-run-20261202/rank.svg)
![Entry rank badge](https://make.fun/badge/nonogram-solver-01-run-20261202/kupa208/nonogram-solver-entry/rank.svg)
![Entry reward badge](https://make.fun/badge/nonogram-solver-01-run-20261202/kupa208/nonogram-solver-entry/reward.svg)

Bounty page: https://make.fun/bounty/nonogram-solver-01-run-20261202

## How it works

`main.ts` reads every instance under `/input` (or `$MAKEFUN_INPUT_DIR`),
solves each puzzle, and writes `/output/<id>/solution.txt` (or
`$MAKEFUN_OUTPUT_DIR`).

The solver combines three ideas:

1. **Exact line solving.** Each row and column clue is compiled into a small
   deterministic automaton (gap states and in-block states). Forward and
   backward reachability over the automaton yields every cell value that all
   completions of the line agree on; a queue of dirty lines propagates these
   deductions across the grid to a fixed point.
2. **Profile search.** Filling the grid row by row, candidate row patterns
   are generated from the row automaton while every column automaton's state
   is tracked; per-column backward reachability tables prune any move that
   leaves a column unable to finish, and dead column-state vectors are
   memoised per row so failed subtrees are never retried.
3. **Probing plus branching** as a fallback: tentative values are propagated
   both ways to harvest forced cells, then the search branches on the most
   constrained line.

The search never reads the clock. Work is bounded by deterministic counters
shared across the whole set, so repeated runs on the same input produce
byte-identical output.
