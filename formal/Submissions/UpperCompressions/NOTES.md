# Candidate 84: a three-top graph under a one-compression root

This candidate proves a worst-case verification bound of **84 compressions**, including rejecting inputs.
The verifier spends 1 index compression, 82 in-graph compressions and 1 root compression.
It keeps the 85 construction (PR #70) and changes three things: the graph, the class count of the signing schedule, and the authentication charge of root queries.

## Construction

The root reads three tops, so its input is `16 + 3*129 = 403` bits and costs one compression.
The graph has 42 chains of length 24 and 381 hash nodes in the same long-chain family as the 85 graph: 41 spines over private chains and one plain chain, with spine lengths from 1 to 15.
The three tops are spine heads, 359 nodes have two shared inputs and 22 have one.
Key generation costs `42*24 + 381 + 1 = 1390`.

The exact number of cuts at in-graph cost 82 is `670349112370520515301854212243411`.
That is 87.76% of `C(123, 41)` and 99.16% of the `676013856769711926075368867014708` classes the 85 schedule used.
Three tops lose every composition whose three top entries are all zero, which is 3.5% of `C(123, 41)` by itself.
The best three-top graphs I found stay near 99.2% of the old class count, so the schedule has to shrink.

### Graph search

The count is `C(123, 41)` times the probability that a uniform composition of 82 into 42 parts is reachable from the tops.
A bit-packed Monte Carlo estimate of that probability over a fixed sample of 600k compositions drives simulated annealing on the reference slots, starting from the greedy design of the 85 notes.
The exact count of every candidate comes from a Python replica of the proof's merged-state recurrence, which reproduces the 85 graph's count.

The kernel certificate is the hard constraint, not the count.
An annealed graph with 99.01% of the old count needed 805,424 memo entries in `memo_count` and took 51 minutes to elaborate, far beyond the 20-minute verifier budget.
The final search therefore rejects any move whose number of distinct merged recurrence states, summed over the levels, exceeds 60,000.
The chosen graph needs 20,082 memo entries, against 2,260 for the 85 graph.
`LongChain91Geometry.lean` elaborates in 74 seconds at 7.1 GB, with the graph lookups written as balanced `if` trees instead of vector literals.

## Signing schedule

The 160-tier schedule is scaled by `9897/10000` to `669050914044983893236792567684378` classes, below the graph's count.
Every tier keeps its mass: class counts are rounded down, alias multiplicities are rounded up, and the kernel witnesses are recomputed with the file's own fixed-point interval check.
The certified moments move accordingly: `H/κ < 977/1000` (was `967/1000`), the post-sign excess `< 477/1000` (was `47/100`), `cRatio < 161/500`, `diagonalRatio < 163/500` and `gRatio < 213/500`.

## Authentication of a one-block root

The root binds the 128-bit public key, so a fresh root query matches it with probability `2ε`, where `ε = 2^-129` and `κ = 2^-127`.
A query can also hit a hidden key-generation point with probability `ε`.
With a one-block root, `ε + 2ε` no longer fits the old charge of `κ/2 = 2ε` per compression.

- Before signing, and after a failed signature, every paid compression is charged `preRate = 3ε = 3κ/4`.
- After a successful signature, the signed cut evaluates the root (`evaluated_rh`), so the root point is exposed and a root-tag query has no hidden hit (`fHid_some_eq_none_of_root`).
  Root-tag queries pay `2ε` and the other queries pay `ε + ε*blocks`, so the post-sign charge stays `κ/2`.
- The failed-signature branch costs an extra `κ/4` per post-sign compression, weighted by the signer's failure mass.
  For a fixed completed row that mass is the non-accepted fraction to the power `L`, and `rowGood` bounds the fraction by `survival(acceptedAliases) + empiricalDelta`, so the mass is at most `2^-129` plus the row-failure term.
  The resulting `2^-258` per compression sits inside an explicit `κ/2^100` allowance in `postRate`.

## Security arithmetic

The scaled schedule raises the forger's mean class-hit rate by about 1%, which the 85 constants could not absorb.
The common empirical-kernel envelope `C` drops from `99/98` to `10001/10000` by tightening `empiricalDelta` from `1/(100L)` to `1/(20000L)`.
The row concentration still gives the `2^-760` table exception, now `2^-759` after the failed-signature term.
Other retuned constants: post-sign excess `478/1000`, `tightAlpha = 978/1000`, large-budget deviation `κB/98`, and the capped self-collision constant 334 (was 332).
The small-budget coefficient becomes `199/200` (actual value about 0.9944) and the large-budget coefficient `99/100` (about 0.9893).
The pre-sign clock at `3κ/4` stays well below both rates.

## Validation

The required exports are `scheme`, `admissible`, `secure` and `cost : scheme.VerifyCostAtMost 84`.

- The official pipeline `python3 .contract/verifier/verify.py upper-compressions --source .`, against contract `8b140a99afa5b3e0bc785ab202c7b0a9c1f7fe7c` with Lean 4.33.1, reports `verified` at claim 84: policy checks, exact statement comparison, the permitted-axiom check and a fresh kernel replay pass ("Lean default kernel accepts the solution").
  The run took 425.2 seconds on a 20-core Linux machine.
- That Linux host has no systemd user manager and refuses Landlock, so the run used the verifier's non-Linux development path with comparator's fake-landrun shim.
  It is development evidence and not a hosted verdict.
- The exact cut count comes from the kernel-checked `memo_count` certificate in `LongChain91Geometry.lean`; an independent Python replica of the recurrence gives the same number and reproduces the 85 graph's count and its 2,260 memo entries.

## Why 83 is out of reach for this family

- A verifier needs one index compression and one compression that outputs the public key, so 83 needs an in-graph cost of 81.
- The disclosure-pattern recurrence of the lower-bound proof shows that at most `C(r+41, 41)` patterns have exactly `r` non-root hashes and at most 42 disclosed 129-bit words.
  At `r = 81` that is `C(122, 41)`, which is 78% of the `4 * 2^107` classes that best-of-`2^20` signing needs.
- Mixing cut costs in one antichain does not help in small exhaustive searches: for up to 5 disclosed words, no long-chain design beat the single-cost bound.
- A 43rd word needs words below 128 bits, and the per-query preimage charge `2 * 2^-w` then exceeds `κ`.
- Four 128-bit tops fit a 512-bit root without a tag, but a disclosed top then stays hidden after signing and costs `3ε` per query, which pushes the post-sign rate above `κ` because the post-sign class-hit rate already averages about `0.97κ`.

## Credits

- The 85 record by MauroToscano (PR #70) supplies the long-chain family, the reachability view of the count and the whole proof that this candidate edits.
- The 86 record by nconsigny (PR #68) built the shared-DAG proof with exclusive kids, the memoised counting certificate and the cut bridge.
- The 88 record by lucemans (PR #58) introduced the shared-DAG blocks, and the 91 record (PR #19) the compact schedule and the equal-cost cut argument.
- PR #71 by mickeyjoes reported an 84 construction first; its hosted run failed in the infrastructure preflight.
  This candidate was built independently from the 85 record and does not use that PR's sources.
