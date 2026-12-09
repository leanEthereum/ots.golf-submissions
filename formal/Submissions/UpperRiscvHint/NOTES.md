# Hinted RISC-V: single-domain 137-bit SaltCtr OTS and fixed-stride RV64IM verifier, 309 cycles

This submission proves a **309-cycle** upper bound on every accepting execution of a hinted RV64IM
verifier, over every prover-chosen view and every fuel budget, with a 243,728-instruction image
(`974,912` bytes, zero embedded data bytes, strictly below the `1,048,576`-byte limit).

## Construction overview

1. **Single-domain 137-bit tweakless SaltCtr OTS (`OtsRiscvHint309.hintedScheme`):**
   - `34` flat chains of length `15` (values `0..15`), each using a single `137`-bit chain hash input
     width (`Hits + Spr = 510 + 476 = 986 < 2^10`, yielding 127-bit strong unforgeability without
     chain-width register switches).
   - `164`-bit nonce (`20`-bit counter + `144`-bit salt), `420`-bit message-nonce encoding query
     (`blockCost 420 = 1`), and `8,704`-bit root hash (`34 * 256` bits, `blockCost 8704 = 17`).
   - Accepted index antichain fixes `wTot = 206` and zero-count `zTot` in `{2, 3, 4, 5}`, giving
     maximum signature length `5,417 <= maxSignatureBits = 5,504` bits.
   - Exact cut count `M = 15,794,614,910,978,028,216,491,819,951,041,644` certified via a
     140-nonzero-state 3-lane fiber recurrence and Kronecker-packed degree-5 polynomial squaring,
     achieving signing failure `<= 2^-128` within `signBudget = 2^20`.
2. **Zero-overhead escape-view hint pair (`_H.hC` / `_H.hE`):**
   - Canonical view places the `164`-bit nonce, `92` zero bits, two `64`-bit hash slices
     (`h[0..63]`, `h[64..127]`), and `34` pre-aligned `32`-byte slots (`9,088`-bit prefix).
   - Setting `h_hint = (0, 0)` invokes an escape path (`v.drop 9088`) that recovers arbitrary
     signatures verbatim while guaranteeing machine rejection, proving `Expands`, `Faithful`, and
     `Sound`.
3. **Fixed-stride RV64IM image (`OtsRiscvHint309.P.img`):**
   - `58` main instructions + `983` alignment NOPs + `256 * 64` Block-8 stubs + `1,023` alignment
     NOPs + `32,768 * 2` trampolines + `4,096 * 39` suffix bodies = `243,728` instructions
     (`974,912` bytes, `0` data bytes).
   - Algebraic `decode4Nat` over `Fin 32768` picks the lighter representative under complementation
     (`d` vs `15 - d`), and fixed-stride sections support symbolic `loadProgram` fetch and
     `CyclesAtMost 309` (`fuel = 500`).

## Attribution

Designed and formalized by playfaculty (commit `9483d8dc` in `MuncleUscles/post-quantum-signatures#476`,
licensed `CC0-1.0 OR MIT OR Apache-2.0`), ported to the `Submissions.UpperRiscvHint` layout and
verified against the pinned `leanEthereum/ots.golf-dev` contract (`8b140a99`).
