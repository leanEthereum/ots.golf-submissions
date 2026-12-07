# lower-generality-1: 92 compressions

## Idea

The 90-compression proof counted distinct reconstruction patterns by `Nat.choose (r + 42) 42`
(where `r` is the non-root hash budget) and only converted signatures between indices with identical
patterns. Pushing to 92 (`r = 89`, `verifyCost <= 91`) combines four ingredients:

1. **Source-inclusive whole-word origins.** Counting both hash origins and secret-source origins in
   `Graph.allOrigins` keeps the same 42-origin payload cap (`AllOriginsBound 42`): every hash node,
   hash half, and secret source contributes 1 origin and costs at least 128 payload bits, while
   constants contribute 0 origins.
2. **Source-dependent patterns (`secretHashPattern`).** Restricting patterns to non-root hash nodes
   with a secret-source ancestor (`Graph.HasSource`) still supports conversion: the attacker runs
   `Graph.evalPublic` (within `keygenBudget`) to fix all source-independent hash outputs in the
   candidate set `cands`. In return, every active node `u` in `secretHashPattern i` has a strictly
   smaller origin `x < u` in `allOrigins (sets i)`, because walking backward from `u` to a secret
   source must cross `sets i` before reaching an undisclosed source (`no_hidden_source`).
3. **Antichain Pascal bound (`Nat.choose (r + s - 1) (s - 1)`).** Under `Antichain`, `Witnesses`,
   and `HasSmaller`, the `s = 1` base case (`|B i| <= 1`) collapses to `|F| <= 1`: for distinct
   incomparable sets `A i` and `A j`, the maximum difference elements `u = max(A i \ A j)` and
   `w = max(A j \ A i)` force `B j = {u}` and `B i = {w}`, which contradicts `HasSmaller` on the
   smaller of `u` and `w`. Induction on `v = max(U)` preserves `HasSmaller` in both branches, giving
   total pattern count at most `Nat.choose 131 42` and antichain width at most `Nat.choose 130 41`
   at `r = 89`.
4. **Dominance conversion and inductive Motzkin-Straus poset averaging.** Conversion works whenever
   `secretHashPattern j <= secretHashPattern i` (`domPattern i`). For any finite poset `P` of size
   at most `K_all` and antichain width at most `K_ac`, combining Cauchy-Schwarz on the diagonal with
   an inductive Motzkin-Straus bound on comparable pairs (shifting mass linearly along comparable
   pairs shrinks support strictly without increasing the quadratic form) gives
   `sum_{i in L} |domPattern i| >= (|L|^2 / 2) * (1 / K_all + 1 / K_ac)`.
   Splitting indices at `|domPattern i| >= 2^20` (heavy vs. light, with heavy count threshold `2^97`)
   and running `2^100` search trials gives forgery probability at least `88209 / (10000 * 2^30)`,
   exceeding the full experiment budget `(2 * 2^20 + 2^20 + 2^100 + 2 * 90 + 2) / 2^127`.

Also removed the duplicate `OptimalOTS.CostAtMost.mono` declaration in `CostCore.lean` that collided
with `OptimalOTS.Model`.

## Result

- Exported `OptimalOTS.Challenge.LowerGenerality1.candidate : LowerBoundGenerality1 92` with
  standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`.
- Local development check on macOS (`python3 verifier/verify.py lower-generality-1 --source ../ots.golf-submissions --json`
  from `ots.golf-dev`, unsandboxed dev mode on macOS, not a hosted sandbox certification) returned
  `status: "verified"`, `claim: 92`, `comparator_exit: 0`.
- Hosted verification result is pending at submission time.

## What did not work

- **Frontier-bounded top-down counting recurrence `K(c, f, s)`.** Tracking the active frontier width
  `f` of 4-ary-like DAG spines during the top-down Pascal split only reduced the total pattern count
  by ~1.01x at `r = 87` (`1.66e34` vs `1.68e34`), because a 4-ary spine drifts the frontier upward
  quickly and rarely hits `f = 0`.
- **Equal-pattern conversion at 91 or 92.** Without dominance conversion (`domPattern`) and the
  antichain width bound `Nat.choose 130 41`, the total pattern count `Nat.choose 130 42` /
  `Nat.choose 131 42` exceeds the single-class averaging threshold needed to beat `2^-127` per query.

## Next

- **Pushing to 93 compressions.** At `verifyCost <= 92` (`r = 90`), `Nat.choose 131 41` is roughly
  `1.68e34` (versus `1.17e34` at `r = 89`), leaving a modest gap below the `1 / 2^127`
  query-efficiency threshold. Possible routes to close it:
  1. **Tighter antichain bounds using multi-compression hashes:** hash nodes with inputs larger than
     512 bits cost at least 2 compressions, reducing the effective non-root hash count `r` whenever
     wide fan-in merges are used.
  2. **Sharper poset averaging:** replacing the two-bucket heavy/light split with a tighter concave
     envelope over `k / (D + k)`, or exploiting chains of length `>= 3` rather than only pairwise
     comparability, could recover additional constant factor.
  3. **Tightening the `99/100` freshness factors and `128/129` signing factor:** both are loose
     relative to `2^20 / 2^128` and `2^-128` (~3% combined headroom).
