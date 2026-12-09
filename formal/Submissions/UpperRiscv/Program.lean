import OptimalOTS.Riscv
import Submissions.UpperRiscv.SchemeDef

/-!
# RV64IM verifier image and bit/memory lemmas

Defines the 86-instruction, 24-byte-data (`byteSize = 368 < 1048576`) RV64IM verifier for
`schemeVerify`, proves `image.Valid` and `image.byteSize < 1048576`, and proves the SWAR
nibble-sum identity and bit/memory extraction lemmas used by `Refine.lean`.
-/

namespace Submissions.UpperRiscv

open OptimalOTS OptimalOTS.Riscv RiscvZkvm.Rv64

/-- Working buffer addresses (in Legacy valid memory `[0x20, 0x78000000]`, 8-byte aligned). -/
def idxBufAddr : Word := 0x200040#64
def rootBufAddr : Word := 0x200100#64
def sigWordsBase : Word := 0x400040#64

/-- Fixed cycle claim and fuel witness. -/
def claimCycles : ℕ := 613
def fuelBound : ℕ := 605

/-- Program instruction indices of branch/jump targets. -/
def loopHalfIdx : ℕ := 38
def loopChainIdx : ℕ := 39
def sledBaseIdx : ℕ := 46
def sledEndIdx : ℕ := 61
def rootPhaseIdx : ℕ := 70
def rejectIdx : ℕ := 83

/-- The 86-instruction RV64IM verifier program. -/
def verifierProg : List Instr :=
  -- Phase 1: check σ.length == 5248 (indices 0..2)
  [ .LUI .x8 0x200#20                        -- [0]  s0 := 0x200000 (dataBase)
  , .LD .x6 .x8 0#12                         -- [1]  t1 := 5248
  , .BNE .x13 .x6 (BitVec.ofInt 13 324)      -- [2]  if a3 ≠ 5248 goto [83] (reject)
  -- Phase 2: index hash H(η ++ m) (indices 3..8)
  , .ADDI .x9 .x10 0#12                      -- [3]  s1 := pkBase (0x400000)
  , .ADDI .x10 .x11 0#12                     -- [4]  a0 := messageBase (0x400010)
  , .ADDI .x11 .x0 384#12                    -- [5]  a1 := 384
  , .ADDI .x12 .x8 0x40#12                   -- [6]  a2 := idxBuf (0x200040)
  , .ADDI .x5 .x0 1#12                       -- [7]  t0 := 1 (HASH)
  , .ECALL                                   -- [8]  idxBuf := H(η ++ m)
  -- Phase 3: SWAR nibble sum + check == 160 (indices 9..30)
  , .LD .x19 .x8 0x40#12                     -- [9]  s3 := w0
  , .LD .x20 .x8 0x48#12                     -- [10] s4 := w1
  , .LD .x18 .x8 8#12                        -- [11] s2 := 0x0F0F0F0F0F0F0F0F
  , .AND .x6 .x19 .x18                       -- [12] t1 := w0 & m0f
  , .SRLI .x7 .x19 4#6                       -- [13] t2 := w0 >>> 4
  , .AND .x7 .x7 .x18                        -- [14] t2 := (w0 >>> 4) & m0f
  , .ADD .x6 .x6 .x7                         -- [15] t1 := even(w0) + odd(w0)
  , .AND .x28 .x20 .x18                      -- [16] t3 := w1 & m0f
  , .SRLI .x29 .x20 4#6                      -- [17] t4 := w1 >>> 4
  , .AND .x29 .x29 .x18                      -- [18] t4 := (w1 >>> 4) & m0f
  , .ADD .x28 .x28 .x29                      -- [19] t3 := even(w1) + odd(w1)
  , .ADD .x6 .x6 .x28                        -- [20] t1 := bytewise sum (≤ 60 per byte)
  , .SRLI .x7 .x6 32#6                       -- [21]
  , .ADD .x6 .x6 .x7                         -- [22] low 4 bytes ≤ 120 each
  , .SRLI .x7 .x6 16#6                       -- [23]
  , .ADD .x6 .x6 .x7                         -- [24] low 2 bytes ≤ 240 each
  , .ANDI .x28 .x6 255#12                    -- [25] t3 := byte 0
  , .SRLI .x7 .x6 8#6                        -- [26]
  , .ANDI .x7 .x7 255#12                     -- [27] t2 := byte 1
  , .ADD .x6 .x28 .x7                        -- [28] t1 := nibbleSum idx
  , .ADDI .x7 .x0 160#12                     -- [29] t2 := 160
  , .BNE .x6 .x7 (BitVec.ofInt 13 212)       -- [30] if nibbleSum ≠ 160 goto [83] (reject)
  -- Phase 4: chain loop setup (indices 31..37)
  , .ADDI .x22 .x9 0x40#12                   -- [31] s6 := sigWordsBase (0x400040)
  , .ADDI .x12 .x8 0x100#12                  -- [32] a2 := rootBufAddr (0x200100)
  , .ADDI .x11 .x0 160#12                    -- [33] a1 := 160
  , .LUI .x21 1#20                           -- [34] s5 := codeBase (0x1000)
  , .ADDI .x21 .x21 244#12                   -- [35] s5 := codeBase + 4 * 61 (sledEnd)
  , .ADDI .x24 .x0 1#12                      -- [36] s8 := 1 (half counter)
  , .ADDI .x10 .x22 0#12                     -- [37] a0 := sigWordsBase
  -- Phase 5: 2 × 16 chain loop with 15-ECALL sled (indices 38..69)
  , .ADDI .x23 .x0 16#12                     -- [38] [loopHalf] s7 := 16
  , .ECALL                                   -- [39] [loopChain] first chain hash
  , .ANDI .x6 .x19 15#12                     -- [40] t1 := d = curWord & 15
  , .SRLI .x19 .x19 4#6                      -- [41] s3 := curWord >>> 4
  , .ADDI .x10 .x12 0#12                     -- [42] a0 := rootPtr (in-place hash)
  , .SLLI .x6 .x6 2#6                        -- [43] t1 := 4 * d
  , .SUB .x6 .x21 .x6                        -- [44] t1 := sledEnd - 4 * d
  , .JALR .x0 .x6 0#12                       -- [45] jump to sledEnd - 4 * d
  ] ++ List.replicate 15 .ECALL ++           -- [46..60] 15 consecutive HASH ECALLs
  [ .ADDI .x22 .x22 20#12                    -- [61] [sledEnd] sigPtr += 20
  , .ADDI .x12 .x12 24#12                    -- [62] rootPtr += 24
  , .ADDI .x10 .x22 0#12                     -- [63] a0 := sigPtr
  , .ADDI .x23 .x23 (BitVec.ofInt 12 (-1))   -- [64] rem -= 1
  , .BNE .x23 .x0 (BitVec.ofInt 13 (-104))   -- [65] if rem ≠ 0 goto [39] (loopChain)
  , .BEQ .x24 .x0 (BitVec.ofInt 13 16)       -- [66] if half == 0 goto [70] (rootPhase)
  , .ADDI .x24 .x0 0#12                      -- [67] half := 0
  , .ADDI .x19 .x20 0#12                     -- [68] curWord := w1
  , .JAL .x0 (BitVec.ofInt 21 (-124))        -- [69] goto [38] (loopHalf)
  -- Phase 6: root hash and pk check (indices 70..82)
  , .ADDI .x10 .x8 0x100#12                  -- [70] [rootPhase] a0 := rootBuf (0x200100)
  , .LD .x11 .x8 16#12                       -- [71] a1 := 6144
  , .ADDI .x12 .x8 0x40#12                   -- [72] a2 := idxBuf (0x200040)
  , .ECALL                                   -- [73] idxBuf := H(packRoot tops)
  , .LD .x6 .x8 0x40#12                      -- [74] t1 := rootHash[63:0]
  , .LD .x7 .x9 0#12                         -- [75] t2 := pk[63:0]
  , .BNE .x6 .x7 (BitVec.ofInt 13 28)        -- [76] if low64 ≠ goto [83] (reject)
  , .LD .x6 .x8 0x48#12                      -- [77] t1 := rootHash[127:64]
  , .LD .x7 .x9 8#12                         -- [78] t2 := pk[127:64]
  , .BNE .x6 .x7 (BitVec.ofInt 13 16)        -- [79] if high64 ≠ goto [83] (reject)
  , .ADDI .x5 .x0 0#12                       -- [80] t0 := 0 (HALT)
  , .ADDI .x10 .x0 1#12                      -- [81] a0 := 1 (accept)
  , .ECALL                                   -- [82] HALT(1)
  -- Reject stub (indices 83..85)
  , .ADDI .x5 .x0 0#12                       -- [83] [reject] t0 := 0 (HALT)
  , .ADDI .x10 .x0 0#12                      -- [84] a0 := 0 (reject)
  , .ECALL                                   -- [85] HALT(0)
  ]

/-- Constant data loaded at `dataBase = 0x200000`: `5248`, `0x0F0F0F0F0F0F0F0F`, `6144` (24 bytes LE). -/
def verifierData : List Byte :=
  bytesOfVector (5248#64) ++ bytesOfVector (0x0F0F0F0F0F0F0F0F#64) ++ bytesOfVector (6144#64)

/-- The fixed RV64IM image. -/
def verifierImage : Riscv.Image where
  code := verifierProg
  data := verifierData

theorem verifierProg_length : verifierProg.length = 86 := by decide
theorem verifierData_length : verifierData.length = 24 := by decide
theorem verifierImage_byteSize : verifierImage.byteSize = 368 := by decide
theorem verifierImage_byteSize_lt : verifierImage.byteSize < 1048576 := by decide

theorem verifierImage_valid : verifierImage.Valid := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-! ## SWAR nibble sum correctness -/

def swarNibbleSum (w0 w1 : BitVec 64) : BitVec 64 :=
  let m0f : BitVec 64 := 0x0F0F0F0F0F0F0F0F#64
  let a := (w0 &&& m0f) + ((w0 >>> 4) &&& m0f)
  let b := (w1 &&& m0f) + ((w1 >>> 4) &&& m0f)
  let s1 := a + b
  let s2 := s1 + (s1 >>> 32)
  let s3 := s2 + (s2 >>> 16)
  (s3 &&& 255#64) + ((s3 >>> 8) &&& 255#64)

private theorem bv_byte_val (x : BitVec 64) (j : ℕ) :
    (x.extractLsb' (8 * j) 8).toNat = (x.toNat / 2 ^ (8 * j)) % 256 := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem word_toNat_eq_sum_bytes (x : BitVec 64) :
    x.toNat = ∑ j ∈ Finset.range 8, (x.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j) := by
  have hrec : ∀ k : ℕ, k ≤ 8 →
      x.toNat % 2 ^ (8 * k) =
        ∑ j ∈ Finset.range k, (x.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j) := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), bv_byte_val]
      have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]; norm_num
      rw [hpow, Nat.mod_mul]
      ring
  have h8 := hrec 8 le_rfl
  rw [Nat.mod_eq_of_lt x.isLt] at h8
  exact h8

private theorem byte_sum_unique {a b : ℕ → ℕ}
    (ha : ∀ j < 8, a j < 256) (hb : ∀ j < 8, b j < 256)
    (heq : ∑ j ∈ Finset.range 8, a j * 2 ^ (8 * j) =
           ∑ j ∈ Finset.range 8, b j * 2 ^ (8 * j)) :
    ∀ j < 8, a j = b j := by
  have hlt : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ j < k, f j < 256) →
      ∑ j ∈ Finset.range k, f j * 2 ^ (8 * j) < 2 ^ (8 * k) := by
    intro k f hf
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (fun j hj => hf j (by omega))
      have h2 := hf k (by omega)
      have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]; norm_num
      have h2' : f k * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
      rw [hpow]
      omega
  have hdiv : ∀ (k : ℕ) (f : ℕ → ℕ), k ≤ 8 → (∀ j < 8, f j < 256) →
      (∑ j ∈ Finset.range 8, f j * 2 ^ (8 * j)) / 2 ^ (8 * k) % 256 =
        if k < 8 then f k else 0 := by
    intro k f hk hf
    have hsplit : ∑ j ∈ Finset.range 8, f j * 2 ^ (8 * j) =
        (∑ j ∈ Finset.range k, f j * 2 ^ (8 * j)) +
        ∑ j ∈ Finset.range (8 - k), f (k + j) * 2 ^ (8 * (k + j)) := by
      rw [← Finset.sum_range_add (fun j => f j * 2 ^ (8 * j)) k (8 - k), Nat.add_sub_of_le hk]
    rw [hsplit]
    have hlo : ∑ j ∈ Finset.range k, f j * 2 ^ (8 * j) < 2 ^ (8 * k) :=
      hlt k f (fun j hj => hf j (by omega))
    have hhi : ∑ j ∈ Finset.range (8 - k), f (k + j) * 2 ^ (8 * (k + j)) =
        2 ^ (8 * k) * ∑ j ∈ Finset.range (8 - k), f (k + j) * 2 ^ (8 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.mul_add, pow_add]; ring
    rw [hhi, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    by_cases hlt8 : k < 8
    · rw [if_pos hlt8]
      have hne : 8 - k = (8 - k - 1) + 1 := by omega
      rw [hne, Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one]
      have hmul : ∑ j ∈ Finset.range (8 - k - 1), f (k + (j + 1)) * 2 ^ (8 * (j + 1)) =
          256 * ∑ j ∈ Finset.range (8 - k - 1), f (k + (j + 1)) * 2 ^ (8 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.mul_add, Nat.mul_one, pow_add]; norm_num; ring
      rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf k hlt8)]
    · rw [if_neg hlt8, show 8 - k = 0 by omega]; simp
  intro j hj
  have h1 := hdiv j a (by omega) ha
  have h2 := hdiv j b (by omega) hb
  rw [if_pos hj] at h1 h2
  rw [← h1, heq, h2]

private theorem extractByte_add_of_no_carry (x y : BitVec 64)
    (h : ∀ j < 8, (x.extractLsb' (8 * j) 8).toNat + (y.extractLsb' (8 * j) 8).toNat < 256) :
    ∀ j < 8, ((x + y).extractLsb' (8 * j) 8).toNat =
      (x.extractLsb' (8 * j) 8).toNat + (y.extractLsb' (8 * j) 8).toNat := by
  have hsum_lt : x.toNat + y.toNat < 2 ^ 64 := by
    rw [word_toNat_eq_sum_bytes x, word_toNat_eq_sum_bytes y, ← Finset.sum_add_distrib]
    have hstep : ∀ k ≤ 8,
        ∑ j ∈ Finset.range k, ((x.extractLsb' (8 * j) 8).toNat + (y.extractLsb' (8 * j) 8).toNat) * 2 ^ (8 * j) <
          2 ^ (8 * k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have h1 := ih (by omega)
        have h2 := h k (by omega)
        have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
          rw [Nat.mul_add, Nat.mul_one, pow_add]; norm_num
        have h2' : ((x.extractLsb' (8 * k) 8).toNat + (y.extractLsb' (8 * k) 8).toNat) * 2 ^ (8 * k) ≤
            255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
        rw [hpow]; omega
    have h8 := hstep 8 le_rfl
    have heq : ∑ j ∈ Finset.range 8,
        ((x.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j) + (y.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j)) =
        ∑ j ∈ Finset.range 8,
        ((x.extractLsb' (8 * j) 8).toNat + (y.extractLsb' (8 * j) 8).toNat) * 2 ^ (8 * j) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; simpa using h8
  have heq_sum : ∑ j ∈ Finset.range 8, ((x + y).extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j) =
      ∑ j ∈ Finset.range 8,
        ((x.extractLsb' (8 * j) 8).toNat + (y.extractLsb' (8 * j) 8).toNat) * 2 ^ (8 * j) := by
    rw [← word_toNat_eq_sum_bytes (x + y), BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt,
      word_toNat_eq_sum_bytes x, word_toNat_eq_sum_bytes y, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact byte_sum_unique
    (fun j _ => (BitVec.extractLsb' (8 * j) 8 (x + y)).isLt) h heq_sum

private theorem extractByte_and_m0f (w : BitVec 64) (j : ℕ) (hj : j < 8) :
    ((w &&& 0x0F0F0F0F0F0F0F0F#64).extractLsb' (8 * j) 8).toNat =
      (w.extractLsb' (8 * j) 4).toNat := by
  have hm : ((0x0F0F0F0F0F0F0F0F#64).extractLsb' (8 * j) 8) = 0x0F#8 := by
    revert j; decide
  have h1 : (w &&& 0x0F0F0F0F0F0F0F0F#64).extractLsb' (8 * j) 8 =
      (w.extractLsb' (8 * j) 8) &&& 0x0F#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm' := congrArg (fun b : BitVec 8 => b.getLsbD i) hm
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and] at hm' ⊢
    rw [hm']
  rw [h1]
  have h2 : ((w.extractLsb' (8 * j) 8) &&& 0x0F#8).toNat = (w.extractLsb' (8 * j) 4).toNat := by
    have : ((w.extractLsb' (8 * j) 8) &&& 0x0F#8).toNat = (w.extractLsb' (8 * j) 8).toNat % 16 := by
      have : (0x0F#8).toNat = 2 ^ 4 - 1 := rfl
      rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
    rw [this, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
    simp [Nat.mod_mod_of_dvd]
  exact h2

private theorem bv_getLsbD_of_ge {w : ℕ} (x : BitVec w) {i : ℕ} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem extractByte_shr4_and_m0f (w : BitVec 64) (j : ℕ) (hj : j < 8) :
    (((w >>> 4) &&& 0x0F0F0F0F0F0F0F0F#64).extractLsb' (8 * j) 8).toNat =
      (w.extractLsb' (8 * j + 4) 4).toNat := by
  rw [extractByte_and_m0f _ j hj]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and]
  have : 4 + (8 * j + i) = 8 * j + 4 + i := by omega
  rw [this]

private theorem extractByte_shr_bytes (x : BitVec 64) (s j : ℕ) (hj : j + s < 8) :
    ((x >>> (8 * s)).extractLsb' (8 * j) 8).toNat = (x.extractLsb' (8 * (j + s)) 8).toNat := by
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and]
  have : 8 * s + (8 * j + i) = 8 * (j + s) + i := by omega
  rw [this]

private theorem extractByte_shr_bytes_zero (x : BitVec 64) (s j : ℕ) (hj : 8 ≤ j + s) :
    ((x >>> (8 * s)).extractLsb' (8 * j) 8).toNat = 0 := by
  have : (x >>> (8 * s)).extractLsb' (8 * j) 8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
      decide_eq_true hi, Bool.true_and]
    exact bv_getLsbD_of_ge x (by omega)
  rw [this]; rfl

theorem swarNibbleSum_eq (idx : BitVec 128) :
    swarNibbleSum (idx.extractLsb' 0 64) (idx.extractLsb' 64 64) =
      BitVec.ofNat 64 (nibbleSum idx) := by
  set w0 := idx.extractLsb' 0 64
  set w1 := idx.extractLsb' 64 64
  set m0f : BitVec 64 := 0x0F0F0F0F0F0F0F0F#64
  set a0 := w0 &&& m0f
  set a1 := (w0 >>> 4) &&& m0f
  set a := a0 + a1
  set b0 := w1 &&& m0f
  set b1 := (w1 >>> 4) &&& m0f
  set b := b0 + b1
  set s1 := a + b
  set s2 := s1 + (s1 >>> 32)
  set s3 := s2 + (s2 >>> 16)
  have ha : ∀ j < 8, (a.extractLsb' (8 * j) 8).toNat =
      (w0.extractLsb' (8 * j) 4).toNat + (w0.extractLsb' (8 * j + 4) 4).toNat := by
    intro j hj
    have hnc : ∀ j' < 8, (a0.extractLsb' (8 * j') 8).toNat + (a1.extractLsb' (8 * j') 8).toNat < 256 := by
      intro j' hj'
      rw [extractByte_and_m0f w0 j' hj', extractByte_shr4_and_m0f w0 j' hj']
      have h1 := (w0.extractLsb' (8 * j') 4).isLt
      have h2 := (w0.extractLsb' (8 * j' + 4) 4).isLt
      omega
    rw [extractByte_add_of_no_carry a0 a1 hnc j hj,
      extractByte_and_m0f w0 j hj, extractByte_shr4_and_m0f w0 j hj]
  have hb : ∀ j < 8, (b.extractLsb' (8 * j) 8).toNat =
      (w1.extractLsb' (8 * j) 4).toNat + (w1.extractLsb' (8 * j + 4) 4).toNat := by
    intro j hj
    have hnc : ∀ j' < 8, (b0.extractLsb' (8 * j') 8).toNat + (b1.extractLsb' (8 * j') 8).toNat < 256 := by
      intro j' hj'
      rw [extractByte_and_m0f w1 j' hj', extractByte_shr4_and_m0f w1 j' hj']
      have h1 := (w1.extractLsb' (8 * j') 4).isLt
      have h2 := (w1.extractLsb' (8 * j' + 4) 4).isLt
      omega
    rw [extractByte_add_of_no_carry b0 b1 hnc j hj,
      extractByte_and_m0f w1 j hj, extractByte_shr4_and_m0f w1 j hj]
  have hs1 : ∀ j < 8, (s1.extractLsb' (8 * j) 8).toNat =
      (w0.extractLsb' (8 * j) 4).toNat + (w0.extractLsb' (8 * j + 4) 4).toNat +
      ((w1.extractLsb' (8 * j) 4).toNat + (w1.extractLsb' (8 * j + 4) 4).toNat) := by
    intro j hj
    have hnc : ∀ j' < 8, (a.extractLsb' (8 * j') 8).toNat + (b.extractLsb' (8 * j') 8).toNat < 256 := by
      intro j' hj'; rw [ha j' hj', hb j' hj']
      have := (w0.extractLsb' (8 * j') 4).isLt; have := (w0.extractLsb' (8 * j' + 4) 4).isLt
      have := (w1.extractLsb' (8 * j') 4).isLt; have := (w1.extractLsb' (8 * j' + 4) 4).isLt
      omega
    rw [extractByte_add_of_no_carry a b hnc j hj, ha j hj, hb j hj]
  have hs1_le : ∀ j < 8, (s1.extractLsb' (8 * j) 8).toNat ≤ 60 := by
    intro j hj; rw [hs1 j hj]
    have := (w0.extractLsb' (8 * j) 4).isLt; have := (w0.extractLsb' (8 * j + 4) 4).isLt
    have := (w1.extractLsb' (8 * j) 4).isLt; have := (w1.extractLsb' (8 * j + 4) 4).isLt
    omega
  have hs2_nc : ∀ j < 8, (s1.extractLsb' (8 * j) 8).toNat + ((s1 >>> 32).extractLsb' (8 * j) 8).toNat < 256 := by
    intro j hj
    by_cases hj4 : j < 4
    · have h1 := extractByte_shr_bytes s1 4 j (by omega)
      have h2 := hs1_le j hj; have h3 := hs1_le (j + 4) (by omega)
      simp only [show 8 * 4 = 32 from rfl] at h1; rw [h1]; omega
    · have h1 := extractByte_shr_bytes_zero s1 4 j (by omega)
      have h2 := hs1_le j hj
      simp only [show 8 * 4 = 32 from rfl] at h1; rw [h1]; omega
  have hs2 : ∀ j < 4, (s2.extractLsb' (8 * j) 8).toNat =
      (s1.extractLsb' (8 * j) 8).toNat + (s1.extractLsb' (8 * (j + 4)) 8).toNat := by
    intro j hj
    rw [extractByte_add_of_no_carry s1 (s1 >>> 32) hs2_nc j (by omega)]
    have h1 := extractByte_shr_bytes s1 4 j (by omega)
    simp only [show 8 * 4 = 32 from rfl] at h1; rw [h1]
  have hs2_le : ∀ j < 8, (s2.extractLsb' (8 * j) 8).toNat ≤ 120 := by
    intro j hj
    rw [extractByte_add_of_no_carry s1 (s1 >>> 32) hs2_nc j hj]
    by_cases hj4 : j < 4
    · have h1 := extractByte_shr_bytes s1 4 j (by omega)
      have h2 := hs1_le j hj; have h3 := hs1_le (j + 4) (by omega)
      simp only [show 8 * 4 = 32 from rfl] at h1; rw [h1]; omega
    · have h1 := extractByte_shr_bytes_zero s1 4 j (by omega)
      have h2 := hs1_le j hj
      simp only [show 8 * 4 = 32 from rfl] at h1; rw [h1]; omega
  have hs3_nc : ∀ j < 8, (s2.extractLsb' (8 * j) 8).toNat + ((s2 >>> 16).extractLsb' (8 * j) 8).toNat < 256 := by
    intro j hj
    by_cases hj6 : j < 6
    · have h1 := extractByte_shr_bytes s2 2 j (by omega)
      have h2 := hs2_le j hj; have h3 := hs2_le (j + 2) (by omega)
      simp only [show 8 * 2 = 16 from rfl] at h1; rw [h1]; omega
    · have h1 := extractByte_shr_bytes_zero s2 2 j (by omega)
      have h2 := hs2_le j hj
      simp only [show 8 * 2 = 16 from rfl] at h1; rw [h1]; omega
  have hs3 : ∀ j < 2, (s3.extractLsb' (8 * j) 8).toNat =
      (s2.extractLsb' (8 * j) 8).toNat + (s2.extractLsb' (8 * (j + 2)) 8).toNat := by
    intro j hj
    rw [extractByte_add_of_no_carry s2 (s2 >>> 16) hs3_nc j (by omega)]
    have h1 := extractByte_shr_bytes s2 2 j (by omega)
    simp only [show 8 * 2 = 16 from rfl] at h1; rw [h1]
  have hbyte0 : (s3 &&& 255#64).toNat = (s3.extractLsb' 0 8).toNat := by
    have : (255#64).toNat = 2 ^ 8 - 1 := rfl
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, show (0 : ℕ) = 8 * 0 from rfl,
      bv_byte_val]; simp
  have hbyte1 : ((s3 >>> 8) &&& 255#64).toNat = (s3.extractLsb' 8 8).toNat := by
    have : (255#64).toNat = 2 ^ 8 - 1 := rfl
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, show (8 : ℕ) = 8 * 1 from rfl,
      bv_byte_val]
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnib_w0 : ∀ (k : ℕ) (hk : k < 16), (w0.extractLsb' (4 * k) 4).toNat = nibble idx ⟨k, by omega⟩ := by
    intro k hk
    unfold nibble
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w0, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    have : 4 * k + i < 64 := by omega
    simp [this]
  have hnib_w1 : ∀ (k : ℕ) (hk : k < 16), (w1.extractLsb' (4 * k) 4).toNat = nibble idx ⟨16 + k, by omega⟩ := by
    intro k hk
    unfold nibble
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w1, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    have h1 : 4 * k + i < 64 := by omega
    have h2 : 64 + (4 * k + i) = 4 * (16 + k) + i := by omega
    simp [h1, h2]
  have hsum_eq : (s3 &&& 255#64).toNat + ((s3 >>> 8) &&& 255#64).toNat = nibbleSum idx := by
    rw [hbyte0, hbyte1]
    have h0 := hs3 0 (by omega)
    have h1 := hs3 1 (by omega)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at h0 h1
    rw [h0, h1, hs2 0 (by omega), hs2 1 (by omega), hs2 2 (by omega), hs2 3 (by omega)]
    simp only [hs1 0 (by omega), hs1 1 (by omega), hs1 2 (by omega), hs1 3 (by omega),
      hs1 4 (by omega), hs1 5 (by omega), hs1 6 (by omega), hs1 7 (by omega)]
    have hw : ∀ (j : ℕ) (hj : j < 8),
        (w0.extractLsb' (8 * j) 4).toNat = nibble idx ⟨2 * j, by omega⟩ ∧
        (w0.extractLsb' (8 * j + 4) 4).toNat = nibble idx ⟨2 * j + 1, by omega⟩ ∧
        (w1.extractLsb' (8 * j) 4).toNat = nibble idx ⟨16 + 2 * j, by omega⟩ ∧
        (w1.extractLsb' (8 * j + 4) 4).toNat = nibble idx ⟨16 + (2 * j + 1), by omega⟩ := fun j hj =>
      ⟨by rw [show 8 * j = 4 * (2 * j) by omega]; exact hnib_w0 (2 * j) (by omega),
       by rw [show 8 * j + 4 = 4 * (2 * j + 1) by omega]; exact hnib_w0 (2 * j + 1) (by omega),
       by rw [show 8 * j = 4 * (2 * j) by omega]; exact hnib_w1 (2 * j) (by omega),
       by rw [show 8 * j + 4 = 4 * (2 * j + 1) by omega]; exact hnib_w1 (2 * j + 1) (by omega)⟩
    have hns : nibbleSum idx = ∑ k : Fin 32, nibble idx k := rfl
    rw [hns]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [(hw 0 (by omega)).1, (hw 0 (by omega)).2.1, (hw 0 (by omega)).2.2.1, (hw 0 (by omega)).2.2.2,
      (hw 1 (by omega)).1, (hw 1 (by omega)).2.1, (hw 1 (by omega)).2.2.1, (hw 1 (by omega)).2.2.2,
      (hw 2 (by omega)).1, (hw 2 (by omega)).2.1, (hw 2 (by omega)).2.2.1, (hw 2 (by omega)).2.2.2,
      (hw 3 (by omega)).1, (hw 3 (by omega)).2.1, (hw 3 (by omega)).2.2.1, (hw 3 (by omega)).2.2.2,
      (hw 4 (by omega)).1, (hw 4 (by omega)).2.1, (hw 4 (by omega)).2.2.1, (hw 4 (by omega)).2.2.2,
      (hw 5 (by omega)).1, (hw 5 (by omega)).2.1, (hw 5 (by omega)).2.2.1, (hw 5 (by omega)).2.2.2,
      (hw 6 (by omega)).1, (hw 6 (by omega)).2.1, (hw 6 (by omega)).2.2.1, (hw 6 (by omega)).2.2.2,
      (hw 7 (by omega)).1, (hw 7 (by omega)).2.1, (hw 7 (by omega)).2.2.1, (hw 7 (by omega)).2.2.2]
    simp only [Fin.succ, show (0 : Fin 32) = ⟨0, by decide⟩ from rfl]
    norm_num
    omega
  apply BitVec.eq_of_toNat_eq
  show ((s3 &&& 255#64) + ((s3 >>> 8) &&& 255#64)).toNat = (BitVec.ofNat 64 (nibbleSum idx)).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsum_eq]

/-! ## Bit and memory extraction helpers -/

/-- Read bit `i` starting from byte address `base` (LSB-first within each byte), matching `hashInput`. -/
def readBit (s : MachineState) (base : Word) (i : ℕ) : Bool :=
  (s.getByte (base + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)

theorem hashInput_eq_of_readBit (s : MachineState) {n : ℕ} (v : BitVec n)
    (hn : (s.getReg .x11).toNat = n)
    (hbits : ∀ i < n, readBit s (s.getReg .x10) i = v.getLsbD i) :
    hashInput s = ⟨n, v⟩ := by
  unfold hashInput
  dsimp only
  subst hn
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofBits _ _ hi, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  exact hbits i hi

theorem alignToDword_add_of_aligned {base : Word} (halign : base.toNat % 8 = 0)
    (off : ℕ) (hno : base.toNat + off < 2 ^ 64) :
    alignToDword (base + BitVec.ofNat 64 off) = base + BitVec.ofNat 64 (8 * (off / 8)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hno]
  have h2 : (base + BitVec.ofNat 64 (8 * (off / 8))).toNat = base.toNat + 8 * (off / 8) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (off / 8) < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [h2]
  have h7 : ∀ i < 64, (7#64).getLsbD i = decide (i < 3) := by decide
  have hmask : ∀ x : Word, (alignToDword x).toNat = 8 * (x.toNat / 8) := by
    intro x
    unfold alignToDword
    apply Nat.eq_of_testBit_eq
    intro i
    have hlhs : (x &&& ~~~7#64).toNat.testBit i = (x &&& ~~~7#64).getLsbD i := rfl
    rw [hlhs, BitVec.getLsbD_and]
    have hmul8 : (8 * (x.toNat / 8)).testBit i = if i < 3 then false else x.toNat.testBit i := by
      have : 8 * (x.toNat / 8) = (x.toNat >>> 3) <<< 3 := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; norm_num; ring
      rw [this, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hi3 : i < 3
      · simp [hi3, show ¬ (3 ≤ i) by omega]
      · simp [hi3, show 3 ≤ i by omega, Nat.add_sub_of_le (by omega : 3 ≤ i)]
    rw [hmul8]
    by_cases hi64 : i < 64
    · have hnot7 : (~~~7#64).getLsbD i = decide (3 ≤ i) := by
        rw [BitVec.getLsbD_not, decide_eq_true hi64, Bool.true_and, h7 i hi64]
        cases Decidable.em (i < 3) <;> simp_all <;> omega
      rw [hnot7]
      by_cases hi3 : i < 3
      · simp [hi3, show ¬ (3 ≤ i) by omega]
      · simp [hi3, show 3 ≤ i by omega, BitVec.getLsbD]
    · have hge : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hx : x.getLsbD i = false := bv_getLsbD_of_ge x (by omega)
      simp [hx, hge, show ¬ (i < 3) by omega]
  rw [hmask, h1]; omega

theorem byteOffset_add_of_aligned {base : Word} (halign : base.toNat % 8 = 0)
    (off : ℕ) (hno : base.toNat + off < 2 ^ 64) :
    byteOffset (base + BitVec.ofNat 64 off) = off % 8 := by
  unfold byteOffset
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hno]
  have : (7#64).toNat = 2 ^ 3 - 1 := rfl
  rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, h1]
  omega

theorem readBit_aligned {s : MachineState} {base : Word} (halign : base.toNat % 8 = 0)
    {i : ℕ} (hno : base.toNat + i / 8 < 2 ^ 64) :
    readBit s base i = (s.getMem (base + BitVec.ofNat 64 (8 * (i / 64)))).getLsbD (i % 64) := by
  unfold readBit MachineState.getByte extractByte
  rw [alignToDword_add_of_aligned halign (i / 8) hno,
    byteOffset_add_of_aligned halign (i / 8) hno]
  have hdiv : i / 8 / 8 = i / 64 := by omega
  rw [hdiv]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show i % 8 < 8 by omega, decide_true, Bool.true_and]
  have hidx : i / 8 % 8 * 8 + i % 8 = i % 64 := by omega
  rw [hidx]

theorem readBit_shift_bytes (s : MachineState) (base : Word) (off i : ℕ) :
    readBit s (base + BitVec.ofNat 64 off) i = readBit s base (8 * off + i) := by
  unfold readBit
  have h1 : (8 * off + i) / 8 = off + i / 8 := by omega
  have h2 : (8 * off + i) % 8 = i % 8 := by omega
  rw [h1, h2, BitVec.ofNat_add, BitVec.add_assoc]

theorem getLsbD_bytesToWordLE (bs : List Byte) {i : ℕ} (hi : i < 64) :
    (bytesToWordLE bs).getLsbD i = (bs[i / 8]?.getD 0).getLsbD (i % 8) := by
  unfold bytesToWordLE
  have hshift : ∀ (b : Byte) (k : ℕ), k < 8 →
      ((b.zeroExtend 64) <<< (BitVec.ofNat 64 (8 * k))).getLsbD i =
        if 8 * k ≤ i ∧ i < 8 * (k + 1) then b.getLsbD (i - 8 * k) else false := by
    intro b k hk
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hbv : (b.zeroExtend 64) <<< (BitVec.ofNat 64 (8 * k)) = (b.zeroExtend 64) <<< (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, hsh]
    rw [hbv, BitVec.getLsbD_shiftLeft]
    by_cases hge : 8 * k ≤ i
    · have hnot : ¬ (i < 8 * k) := by omega
      have hsub64 : i - 8 * k < 64 := by omega
      simp only [hnot, decide_false, Bool.not_false, Bool.true_and, decide_eq_true hi]
      have hze : (BitVec.zeroExtend 64 b).getLsbD (i - 8 * k) = b.getLsbD (i - 8 * k) := by
        change (BitVec.setWidth 64 b).getLsbD (i - 8 * k) = b.getLsbD (i - 8 * k)
        simp [BitVec.getLsbD_setWidth, hsub64]
      rw [hze]
      by_cases hlt : i < 8 * (k + 1)
      · rw [if_pos ⟨hge, hlt⟩]
      · rw [if_neg (by omega)]
        exact bv_getLsbD_of_ge b (by omega)
    · rw [if_neg (by omega)]
      simp [show i < 8 * k by omega]
  simp only [BitVec.getLsbD_or]
  have h0 : ((bs[0]?.getD 0).zeroExtend 64).getLsbD i =
      if i < 8 then (bs[0]?.getD 0).getLsbD i else false := by
    have hze : ((bs[0]?.getD 0).zeroExtend 64).getLsbD i = (bs[0]?.getD 0).getLsbD i := by
      change (BitVec.setWidth 64 (bs[0]?.getD 0)).getLsbD i = (bs[0]?.getD 0).getLsbD i
      simp [BitVec.getLsbD_setWidth, hi]
    rw [hze]
    by_cases h : i < 8
    · rw [if_pos h]
    · rw [if_neg h]; exact bv_getLsbD_of_ge _ (by omega)
  rw [h0, show (8 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
    show (16 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
    show (24 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
    show (32 : Word) = BitVec.ofNat 64 (8 * 4) from rfl,
    show (40 : Word) = BitVec.ofNat 64 (8 * 5) from rfl,
    show (48 : Word) = BitVec.ofNat 64 (8 * 6) from rfl,
    show (56 : Word) = BitVec.ofNat 64 (8 * 7) from rfl]
  rw [hshift _ 1 (by omega), hshift _ 2 (by omega), hshift _ 3 (by omega),
    hshift _ 4 (by omega), hshift _ 5 (by omega), hshift _ 6 (by omega), hshift _ 7 (by omega)]
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · simp [show i / 8 = 0 by omega, show i % 8 = i by omega, h, show ¬ (8 ≤ i) by omega,
      show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 1 by omega, show i % 8 = i - 8 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 2 by omega, show i % 8 = i - 16 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 3 by omega, show i % 8 = i - 24 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 4 by omega, show i % 8 = i - 32 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i < 32) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 5 by omega, show i % 8 = i - 40 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i < 32) by omega,
      show ¬ (i < 40) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 6 by omega, show i % 8 = i - 48 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i < 32) by omega,
      show ¬ (i < 40) by omega, show ¬ (i < 48) by omega, show ¬ (56 ≤ i) by omega]
  · simp [show i / 8 = 7 by omega, show i % 8 = i - 56 by omega, h, show ¬ (i < 8) by omega,
      show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i < 32) by omega,
      show ¬ (i < 40) by omega, show ¬ (i < 48) by omega, show ¬ (i < 56) by omega]

private theorem getMem_writeBytesAsWords_outside_aux :
    ∀ (n : ℕ) (s : MachineState) (base : Word) (bs : List Byte),
      bs.length ≤ n →
      base.toNat + 8 * ((bs.length + 7) / 8) < 2 ^ 64 →
      ∀ a : Word, (a.toNat < base.toNat ∨ base.toNat + 8 * ((bs.length + 7) / 8) ≤ a.toNat) →
      (s.writeBytesAsWords base bs).getMem a = s.getMem a
  | 0, s, base, [], _, _, _, _ => by simp [MachineState.writeBytesAsWords]
  | n + 1, s, base, [], _, _, _, _ => by simp [MachineState.writeBytesAsWords]
  | n + 1, s, base, b :: bs', hlen, hno, a, hout => by
    unfold MachineState.writeBytesAsWords
    dsimp only
    have hlt8 : (base + 8#64).toNat = base.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hno ⊢; omega
    have hlen' : ((b :: bs').drop 8).length ≤ n := by simp at hlen ⊢; omega
    have hno' : (base + 8#64).toNat + 8 * ((((b :: bs').drop 8).length + 7) / 8) < 2 ^ 64 := by
      simp at hno ⊢; omega
    have hout' : a.toNat < (base + 8#64).toNat ∨
        (base + 8#64).toNat + 8 * ((((b :: bs').drop 8).length + 7) / 8) ≤ a.toNat := by
      rcases hout with h | h
      · left; omega
      · right; simp at h ⊢; omega
    have hne : a ≠ base := by
      intro h; subst h; simp at hout; omega
    rw [show base + 8 = base + 8#64 from rfl,
      getMem_writeBytesAsWords_outside_aux n _ (base + 8#64) ((b :: bs').drop 8) hlen' hno' a hout',
      MachineState.getMem_setMem_ne hne]

theorem getMem_writeBytesAsWords_outside (s : MachineState) (base : Word) (bs : List Byte)
    (a : Word) (hno : base.toNat + 8 * ((bs.length + 7) / 8) < 2 ^ 64)
    (hout : a.toNat < base.toNat ∨ base.toNat + 8 * ((bs.length + 7) / 8) ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a :=
  getMem_writeBytesAsWords_outside_aux bs.length s base bs le_rfl hno a hout

theorem getMem_writeBytesAsWords_eq (s : MachineState) (base : Word) (bs : List Byte)
    (j : ℕ) (hj : 8 * j < bs.length) (hno : base.toNat + 8 * ((bs.length + 7) / 8) < 2 ^ 64) :
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * j)) =
      bytesToWordLE ((bs.drop (8 * j)).take 8) := by
  induction j generalizing s base bs with
  | zero =>
    cases bs with
    | nil => simp at hj
    | cons b bs' =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      have hbase0 : base + BitVec.ofNat 64 (8 * 0) = base := by simp
      rw [hbase0, show base + 8 = base + 8#64 from rfl]
      have hlt8 : (base + 8#64).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hno ⊢; omega
      have hrec := getMem_writeBytesAsWords_outside
        (s.setMem base (bytesToWordLE ((b :: bs').take 8))) (base + 8#64)
        ((b :: bs').drop 8) base (by simp at hno ⊢; omega) (Or.inl (by omega))
      rw [hrec, MachineState.getMem_setMem_eq]
      simp
  | succ j ih =>
    cases bs with
    | nil => simp at hj
    | cons b bs' =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      have haddr : base + BitVec.ofNat 64 (8 * (j + 1)) =
          (base + 8#64) + BitVec.ofNat 64 (8 * j) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, show base + 8 = base + 8#64 from rfl]
      have hlt8 : (base + 8#64).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hno ⊢; omega
      have hlen : 8 * j < ((b :: bs').drop 8).length := by simp at hj ⊢; omega
      have hno' : (base + 8#64).toNat + 8 * ((((b :: bs').drop 8).length + 7) / 8) < 2 ^ 64 := by
        simp at hno ⊢; omega
      rw [ih _ (base + 8#64) ((b :: bs').drop 8) hlen hno', List.drop_drop,
        show 8 + 8 * j = 8 * (j + 1) by omega]

theorem getLsbD_bytesOfBits (bits : List Bool) (j k : ℕ)
    (hj : j < (bits.length + 7) / 8) (hk : k < 8) :
    ((bytesOfBits bits)[j]?.getD 0).getLsbD k = bits[j * 8 + k]?.getD false := by
  unfold bytesOfBits
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and]
  have hfold : ∀ (m : ℕ), m ≤ 8 →
      ((List.range m).foldl
        (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0).testBit k =
        if k < m then bits[j * 8 + k]?.getD false else false := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range m).foldl
        (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0
      have hacc_lt : acc < 2 ^ m := by
        clear ih
        induction m with
        | zero => simp [acc]
        | succ m' ihm' =>
          have hstep : (List.range (m' + 1)).foldl
              (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0 =
              (List.range m').foldl
              (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0 +
              if bits[j * 8 + m']?.getD false then 2 ^ m' else 0 := by
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := ihm' (by omega)
          dsimp only [acc] at *; rw [hstep]; split_ifs <;> rw [pow_succ] <;> omega
      by_cases hkm : k < m
      · rw [if_pos (by omega : k < m + 1)]
        have hih := ih (by omega)
        rw [if_pos hkm] at hih
        rw [← hih]
        cases hb : bits[j * 8 + m]?.getD false
        · simp
        · simp only [↓reduceIte]
          have hdiv : (acc + 2 ^ m) / 2 ^ k % 2 = acc / 2 ^ k % 2 := by
            have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
            obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
            rw [hq]; omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, hdiv]
      · by_cases hkeq : k = m
        · subst hkeq
          rw [if_pos (by omega : k < k + 1)]
          cases hb : bits[j * 8 + k]?.getD false
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact Nat.testBit_lt_two_pow hacc_lt
          · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.add_div_right _ (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hacc_lt,
              zero_add, Nat.and_one_is_mod, Nat.one_mod]; rfl
        · rw [if_neg (by omega : ¬ k < m + 1)]
          have hlt : acc + (if bits[j * 8 + m]?.getD false then 2 ^ m else 0) < 2 ^ k := by
            have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at h2
            split_ifs <;> omega
          exact Nat.testBit_lt_two_pow hlt
  have h8 := hfold 8 le_rfl
  rwa [if_pos hk] at h8

theorem getMem_writeWords4 (s : MachineState) (base : Word) (w0 w1 w2 w3 : Word)
    (hno : base.toNat + 24 < 2 ^ 64) :
    let s' := s.writeWords base [w0, w1, w2, w3]
    s'.getMem base = w0 ∧
    s'.getMem (base + 8#64) = w1 ∧
    s'.getMem (base + 16#64) = w2 ∧
    s'.getMem (base + 24#64) = w3 ∧
    ∀ a, a ≠ base → a ≠ base + 8#64 → a ≠ base + 16#64 → a ≠ base + 24#64 →
      s'.getMem a = s.getMem a := by
  dsimp only [MachineState.writeWords]
  have h01 : base ≠ base + 8#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have h02 : base ≠ base + 16#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have h03 : base ≠ base + 24#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have h12 : base + 8#64 ≠ base + 16#64 := fun h => by
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have h13 : base + 8#64 ≠ base + 24#64 := fun h => by
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have h23 : base + 16#64 ≠ base + 24#64 := fun h => by
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have ha0 : base + 8 = base + 8#64 := rfl
  have ha1 : base + 8 + 8 = base + 16#64 := by bv_omega
  have ha2 : base + 8 + 8 + 8 = base + 24#64 := by bv_omega
  rw [ha2, ha1, ha0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [MachineState.getMem_setMem_ne, h01, h02, h03]
  · simp [MachineState.getMem_setMem_ne, h12, h13]
  · simp [MachineState.getMem_setMem_ne, h23]
  · simp
  · intro a h0 h1 h2 h3
    simp [MachineState.getMem_setMem_ne, h0, h1, h2, h3]

theorem readBit_writeHash_eq (s : MachineState) (ans : BitVec hashBits)
    (halign : (s.getReg .x12).toNat % 8 = 0)
    (hno : (s.getReg .x12).toNat + 32 < 2 ^ 64)
    {i : ℕ} (hi : i < 256) :
    readBit (writeHash s ans) (s.getReg .x12) i = ans.getLsbD i := by
  unfold writeHash
  rw [readBit_aligned halign (by omega)]
  simp only [MachineState.getMem_setPC]
  obtain ⟨h0, h1, h2, h3, _⟩ := getMem_writeWords4 s (s.getReg .x12)
    (ans.extractLsb' 0 64) (ans.extractLsb' 64 64)
    (ans.extractLsb' 128 64) (ans.extractLsb' 192 64) (by omega)
  have hq : i / 64 < 4 := by omega
  interval_cases hdiv : i / 64
  · rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, h0]
    simp only [BitVec.getLsbD_extractLsb', show i % 64 < 64 by omega, decide_true, Bool.true_and,
      show 0 + i % 64 = i by omega]
  · rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, h1]
    simp only [BitVec.getLsbD_extractLsb', show i % 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 + i % 64 = i by omega]
  · rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl, h2]
    simp only [BitVec.getLsbD_extractLsb', show i % 64 < 64 by omega, decide_true, Bool.true_and,
      show 128 + i % 64 = i by omega]
  · rw [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl, h3]
    simp only [BitVec.getLsbD_extractLsb', show i % 64 < 64 by omega, decide_true, Bool.true_and,
      show 192 + i % 64 = i by omega]

theorem getMem_bytesOfVector_64 (s : MachineState) (base : Word) (v : BitVec 64)
    (hno : base.toNat + 8 < 2 ^ 64) :
    (s.writeBytesAsWords base (bytesOfVector v)).getMem base = v := by
  have hlen : (bytesOfVector v).length = 8 := by simp [bytesOfVector]
  have h0 := getMem_writeBytesAsWords_eq s base (bytesOfVector v) 0 (by omega) (by rw [hlen]; omega)
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] at h0
  rw [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bytesToWordLE _ hi, List.getElem?_take_of_lt (by omega)]
  unfold bytesOfVector
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
    BitVec.getLsbD_extractLsb', decide_eq_true (by omega : i % 8 < 8), Bool.true_and]
  have : 8 * (i / 8) + i % 8 = i := by omega
  rw [this]

end Submissions.UpperRiscv
