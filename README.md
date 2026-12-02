# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/chepster4/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/chepster4/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty, $150 in USDC. One program answers all 10 instances of a set in a single run: exact line solving by forward/backward dynamic programming, propagation to a fixed point over dirty lines only, full probing of every unknown cell at the root, and depth-first search that branches on whole-line placements (fewest placements first) with single-cell fallback. All work is budgeted by counting line solves, never by the wall clock, so two runs on the same set are byte-identical.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice set (kit): **600,000 of 1,000,000** — 6 of 10 instances solved, every instance answered in format, ~12 s of the 60 s wall budget, deterministic across runs. The four 60–70 puzzles are random dense grids where line solving and probing barely move; the search spends its fixed per-instance work ticket on them.

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
