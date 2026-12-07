# Generality 1/3 lower bound: 92 compressions

Every secure whole-word DAG scheme has worst-case verification cost at least 92 compressions.
`Solution.lean` exports `OptimalOTS.Challenge.LowerGenerality1.candidate` at the claim in
`claim.txt`. The rules are on [ots.golf/rules](https://ots.golf/rules); the proof guide is
[lower-generality-1.md](https://github.com/leanEthereum/ots.golf-dev/blob/main/docs/lower-generality-1.md).

## Idea

1. **Source-inclusive whole-word origins.** Each hash node, hash half, and secret source contributes
   at most one origin and occupies at least 128 bits of payload width (constants have no origin), so
   a 5376-bit payload represents at most 42 hash or secret-source origins (`AllOriginsBound 42`).
2. **Source-dependent patterns and antichain width.** Restricting a cut's reconstruction pattern to
   source-dependent non-root hash nodes (`secretHashPattern`) keeps conversion valid once the
   attacker evaluates public (source-independent) nodes via `Graph.evalPublic` (within `keygenBudget`).
   Because every source-dependent pattern node has a strictly smaller origin in its own disclosure,
   assuming worst-case verification cost at most 91 (at most 89 non-root hashes) bounds the total
   number of distinct patterns by `Nat.choose 131 42` and every inclusion antichain by
   `Nat.choose 130 41`.
3. **Dominance conversion and poset averaging.** A signature at index `i` converts to any index `j`
   with `secretHashPattern j ⊆ secretHashPattern i` (`domPattern i`). Combining Cauchy-Schwarz on
   equal patterns with an inductive Motzkin-Straus bound on comparable pairs gives a quadratic lower
   bound on the sum of dominated-set sizes over any index subset. Splitting indices at threshold
   `2^20` (heavy vs. light) and searching `2^100` fresh nonces yields a fresh-message forgery
   probability of at least `88209 / (10000 * 2^30)` at total cost at most
   `2 * 2^20 + 2^20 + 2^100 + 2 * 90 + 2`, contradicting 127-bit weak security (implied by strong
   security).

Equal oracle inputs share answers throughout; constants, concatenations, and output halves introduce
no labels.

## Files

| File | Content |
|---|---|
| `WeakSecurity.lean` | the weak experiment; strong security implies weak security |
| `Semantics.lean`, `Encoding.lean` | graph records, `HasSource`, `evalPublic`, deterministic evaluation, disclosure round trips |
| `Cache.lean`, `CacheFresh.lean`, `Expectation.lean` | lazy-oracle caches, fresh message prefixes, expectation identities |
| `KeygenSupport.lean` | key-generation outputs satisfy the final cache's node equations |
| `WholeWordOrigins.lean` | 128 times the number of hash/source origins is at most a node's width; `AllOriginsBound 42` |
| `DisclosurePatterns.lean`, `OrderedCounting.lean` | source-inclusive origins, `Nat.choose 131 42` pattern count, and `Nat.choose 130 41` antichain bound |
| `Patterns.lean`, `PatternGoods.lean`, `PatternHelpers.lean` | `secretHashPattern`, `domPattern`, pattern counting, and probability helpers |
| `Conversion.lean` | converting disclosures along `secretHashPattern j ⊆ secretHashPattern i` using `evalPublic` |
| `Index.lean`, `SignFresh.lean`, `AveragedSigning.lean` | the signing loop and its exact fresh-cache law |
| `PatternSearch.lean`, `AveragedSearch.lean` | `2^100`-trial nonce search and per-cut hit rate |
| `CostCore.lean`, `PatternAttack.lean`, `AveragedAttack.lean` | the dominance-conversion attack and its pathwise cost |
| `AveragedCounting.lean`, `AveragedAssembly.lean`, `PatternAssembly.lean` | inductive Motzkin-Straus poset averaging, heavy/light split, and the security contradiction |
| `Solution.lean` | the exported certificate |

## Verify

From the root of this repository:

```sh
python3 .contract/verifier/verify.py lower-generality-1 --source .
```
