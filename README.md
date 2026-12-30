**CONDITIONAL / EXPLICIT** for the extremal classification. **SELF-CONTAINED / EXPLICIT** for the exact distance and diameter formulas, recurrence, minimum and all minimizers.

# Recolouring a clique joined to a tree

Take the join of an n-vertex tree T with an r-clique and use r+3 named colours. Each step may change at most one vertex. The diameter is the least budget that works for every pair of proper colourings.

## Unconditional results

* For n at least two and r positive, every labelled copy of the join has minimum degeneracy r+1. Every pair of proper colourings can be joined in at most (n+r)² steps. The theorem `Cereceda.Verified.labelled` uses the same quantifiers over colourings and the same path definition as the pinned upstream question, restricted to this graph family.
* The three-colour tree distance is the minimum, over integer shifts by multiples of six, of half the sum of the absolute height differences. The proof constructs lifts and realizes every feasible budget.
* `Cereceda.Verified.exact_distance` characterizes every budget for a pair of colourings of the join. Equal clique rows admit no shortcut through other rows. For different rows the first and last clique changes identify two gates. The middle cost is the sum of displaced slot weights plus the minimum weight on each closed nontrivial cycle.
* The contribution of the clique alone has sharp maximum r + floor((r−t)/2) at each feasible one-sided palette difference t. There are explicit witnesses.
* For connected bipartite graphs with an edge, three-colour mixing is equivalent to mixing on the join. Connected.lean includes the lift criterion and distance formula.
* The six-door inequalities, two-colour leaf minimax calculation and arithmetic envelope have proofs for unrestricted sizes.

## Exact diameter for each tree

For any bipartition, let Fₜ be the maximum over the two proper three-colour endpoints of the minimum total cost through the 36 ordered gate pairs. Profiles.lean defines these costs using actual three-colour reachability. Put C(r,t) = r + floor((r−t)/2).

* At r = 1 the diameter is the larger of the tree three-colour diameter and 1 + F₁.
* For r ≥ 2 the diameter is the maximum of C(r,t) + Fₜ over 0 ≤ t ≤ min(3,r).
* For every r ≥ 3 the actual graph diameters satisfy D(r+2) = D(r) + 3.

These are unconditional theorems for all n ≥ 2. Pairing.lean contracts chains of displaced colours, Contraction.lean passes to all endpoints, and Final.lean proves the score and recurrence. The comparator targets are `exact_diameter` and `recurrence_exact`.

## The least diameter

For all n ≥ 5, the least diameter is H + 2n with H = floor((3r−3)/2). For r = 1 the minimizers are the star and the tree obtained by attaching two branches of k leaves each to a common centre, with zero or one additional leaf at the centre. For r ≥ 2 the star is the unique minimizer up to isomorphism. These results are unconditional. The targets are `all_minimizers` and `minimum_exists`.

The proof partitions the tree at a centroid. Outside the two exceptional families, Selection.lean constructs compatible bounded heights, and SixLevels.lean and SixTables.lean calculate their exact profiles. TwinProof.lean treats the equal branches directly. StarProof.lean reduces the star to a two-label optimization.

## Upper bounds and remaining hypotheses

The manuscript's extremal theorem for n at least five is encoded by `ExactExtrema` in Extrema.lean. It includes the existence of minimizers and maximizers and equality in both directions. Shapes.lean defines all families up to graph isomorphism, including the exceptions at orders five through seven.

For M = floor(n²/4), H = floor((3r−3)/2), these are the target values.

| r | Least diameter | Greatest diameter |
|---|---|---|
| 1 | 2n | M + 4, plus 1 if n is even or n = 5 |
| 2 | 2n + 1 | M + floor(n/2) + 4 |
| at least 3 | H + 2n | H + n + M, plus 1 unless n is divisible by 4 |

`conditional_extrema` takes an explicit `UpperProfiles` proof for one orientation of each tree. Median.lean proves the full-exchange upper bound. Rigidity.lean proves that equality requires a path, or a fork when n is divisible by four. The other upper estimates, equality restrictions and attaining profiles still require work. See Bounds.lean and Results.lean for the full types.

The repository makes no claim to the general Cereceda conjecture, priority or a completed proof of the extremal classification. The small-order table and full bipartite extremal classification are outside the proved scope.

## Verification

Use the pinned Lean toolchain, Mathlib cache and the built-in sandbox on Linux with Bubblewrap. The workflow loads the Ubuntu 24.04 AppArmor profile and probes namespaces before invoking the comparator.

```bash
python3 scripts/manifest.py --check
sha256sum -c SHA256SUMS
python3 scripts/verify.py metadata
lake exe cache get $(python3 scripts/verify.py imports)
lake --wfail build
lake env lean Audit.lean
lake env python3 scripts/verify.py leanchecker
lake comparator
```

The reference and solution modules use the same checked development. Comparator checks the named statements, including any hypotheses. It cannot discharge a mathematical hypothesis or assess whether a statement matches a manuscript. Leanchecker separately replays every project module.

## Provenance

[Upstream question](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CerecedaConjecture.lean) and [degeneracy definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean), Copyright 2026 The Formal Conjectures Authors, Apache-2.0. Adapted definitions are identified in Model.lean and Connected.lean. See formalization.yaml for input hashes and the AI-assisted development record.

Copyright 2026 Hirofumi Nakano. Licensed under Apache-2.0.
