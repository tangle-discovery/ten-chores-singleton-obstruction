# Floor-4 conjecture: every 3-agent chore instance with m ≥ 5 chores has at least 4 EFX allocations

Identity: `floor-four-conjecture`. Status: **conjecture** (exact search evidence only; no proof).

## Statement

For three agents, `m ≥ 5` indivisible chores, arbitrary nonnegative additive costs, an *EFX
allocation* is a partition `(A₀, A₁, A₂)` of the chores with, for every agent `i` and rival `j`,

`c_i(A_i) − min_{g ∈ A_i} c_i(g) ≤ c_i(A_j)`.

Conjecture: the number of labeled EFX allocations is always at least 4, and 4 is attained for every
`m ≥ 5`. This collection does not include a general attainment proof.

So `min over instances of #EFX = 4` for all `m ≥ 5`.

## Why it settles the target

Floor-4 for `m = 10` gives an EFX allocation for every table, which is exactly the frozen
proposition. It would also reprove the seven-, eight- and nine-chore existence results and settle
the general three-agent chore EFX problem.

## Evidence (exact line search, `ls.cpp` in `tools.md`)

| chores | seeds | best #EFX seen |
| --- | --- | --- |
| 10 | 100→6, 101→4, 102→8, 103→60, 104→14, 200→4, 201→5, 202→31, 203→26, 204→52, 205→52 |
| 9 | 7→10 (cut), 8→7, 9→4, 300→5 (cut), 301→6 (cut) |
| 8 | 7→4, 8→6 (cut) |

In no run at any size did the count reach 0, 1, 2 or 3. The prior program's independent search at
ten chores also stopped at 4.

## Structure of the 4-survivor tables

Each has a chore that is expensive for all three agents, given alone to one agent, and two
bipartitions of the rest that work in both labelings for two of the three pairs of agents
(2 × 2 = 4). The reported searches for a counterexample nearby do not certify that the count cannot decrease.

## Where a proof has to start

The five-chore lower bound counts, for each pair of agents `{I, J}`, at least two splits in which
`I` and `J` get two chores each (or one of them a triple), and uses that among three expensive pairs
on five chores two intersect. For `m > 5` one needs: (a) a family of partitions that is EFX for a
single agent for every `m` (self-EFX partitions exist for every `m`), and (b) a replacement for the
intersection argument on expensive pairs, for example on "cheapest dominating sets".
