# Rubik's Cube Solver — make.fun bounty

[![make.fun](https://make.fun/badge.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A solver for the 3×3×3 Rubik's Cube, written for the make.fun bounty
**"Build the best Rubik's Cube solver, 6 December 2026"**. One run answers
10 scrambled cubes in at most 60 seconds, deterministically, with Node 22
stdlib only.

## Approach

My own implementation of Herbert Kociemba's **two-phase algorithm** (the public
algorithm behind Cube Explorer, kociemba and min2phase, as the competition
itself names), written from scratch: own cubie model, own coordinate ranking,
own move and pruning tables built at runtime by BFS, own iterative-deepening
search.

- **Phase 1** drives the cube into the subgroup `G1 = <U, D, R2, F2, L2, B2>`
  (corners and edges oriented, slice edges in the middle layer), tracked with
  corner twist (2,187), edge flip (2,048) and the slice-edge combination (495).
- **Phase 2** finishes inside G1 with quarter turns of U/D and half turns of
  R/F/L/B, tracked with corner permutation (20,160), the UD-edge permutation
  (20,160), the slice-edge permutation (24) and corner parity.
- Both phases are guided by **pruning tables** (exact distances in a relaxed
  problem) built once at startup by breadth-first search, and searched by
  iterative deepening.
- **Determinism:** the search is budgeted by a fixed number of search nodes,
  never by the wall clock, so two runs write byte-identical output.
- Per cube: a quick pass finds a first solution of at most 22 moves (safety
  net), an improvement pass keeps searching for shorter ones within a node
  budget, and the same search is then tried on the cube viewed from the R/L
  and F/B axes (whole-cube rotations), keeping the shortest solution found.

## Results (practice set, grade-local)

| | |
|---|---|
| Practice score | **677,944 / 1,000,000** (house baseline two-phase 1.0.0: 585,405) |
| Instances answered | 10 / 10, all solved |
| Solution lengths | 20, 20, 20, 20, 19, 20, 21, 18, 19, 18 — average 19.5 moves |
| Wall time | ~18 s of the 60 s budget (30%) |
| Determinism | two executions reproduce byte for byte |
| 20 random scrambles (16–18 moves) | 20 / 20 solved, average 19.2 moves, max 21 |

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input>/<id>/cube.txt` (54-letter facelet string, Kociemba order) and
writes `<output>/<id>/solution.txt` (moves separated by spaces, half-turn
metric).

## Files

- `main.ts` — the whole solver (stdlib only, no dependencies)
- `LICENSE` — MIT
