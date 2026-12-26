# `singleton_route_blocked`: the "one agent gets a single chore" route is false at ten chores

Identity: `DiscoMath.singleton_route_blocked` (Lean 4.34.0, with Mathlib,
`import Mathlib`, `open scoped BigOperators`). Source: `Sublemma.lean`, reproduced in `Solution.lean.md`.

## Statement

Let agents 0 and 1 have the costs

| agent | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 151 | 225 | 10 | 9 | 167 | 153 | 152 | 226 | 567 |
| 1 | 1 | 302 | 287 | 288 | 2 | 100 | 79 | 80 | 258 | 436 |

For every chore `s`, every assignment of the other nine chores to agents 0 and 1 (ten bits), every
nonnegative cost row of agent 2 and every cost function `c` that agrees with the table on agents 0
and 1, the allocation in which agent 2 gets exactly `s` is not EFX: for some agent `i ∈ {0, 1}`,
some rival `j` and some owned chore `g`, `c_i(A_i \ {g}) > c_i(A_j)`.

Agent 2's bundle is a singleton, so its own row never matters: the statement is "for every third
agent's costs".

## Proof

`pair_blocks` is proved by `decide +kernel` over ten explicit `Fin 2` arguments and `Fin 10`,
using explicit ten-term sums `tot`, `totE` (no `Finset` computation inside the kernel check).
The target's `Finset` sums are rewritten to the ten-term sums by `sum_filter`, `sum_erase`,
`cast_tot`, `cast_totE`, and the contradiction is `omega` on natural numbers.
Axioms: only the standard three (checked by the Lean kernel; no `native_decide`, no external data).

## What it rules out

For this pair of cost functions, no choice of singleton chore works for agent 2. A procedure that can change the recipient is outside the lemma.

## How it was found

`pair_z3.py`: Z3 4.16 over the integers with one clause per (chore, bipartition): 5120 clauses,
18 variables, `sat` in 31 seconds; independent confirmation by the exact numpy enumerator
(0 partitions with a singleton third agent accepted by both rows). The Level-2 problem for this pair
(a third row killing all remaining partitions, margin 20 on a scale of 1000) is `unsat` in 40 s, which only rules out the tested class of third rows and margins.

## Status

Compiles locally with no errors and no warnings (`lean Sublemma.lean`); the kernel check of the
10,240 cases takes several CPU-minutes, so allow about 10 minutes for a cold re-check.
