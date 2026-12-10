import OptimalOTS.RiscvHint
import Submissions.UpperRiscvHint.Scheme

open OracleSpec OracleComp RiscvZkvm.Rv64 OptimalOTS.Riscv OptimalOTS.RiscvHint

noncomputable section

namespace Submissions.UpperRiscvHint

/-- Length of a valid expanded view in bits: 256 (nonce) + 32 * 256 (padded chain words) = 8448. -/
def viewBits : ℕ := nonceBits + numChains * 256

/-- Pure projection from views to signatures. -/
def wotsCompress (view : View) : OptimalOTS.OracleAlgorithm.Signature :=
  if view.length = viewBits then
    view.take nonceBits ++
      (List.finRange numChains).flatMap fun i =>
        (view.drop (nonceBits + i.val * 256)).take wordBits
  else if view.length < viewBits then
    view
  else
    view.dropLast

/-- Expand a 5248-bit signature into an 8320-bit aligned view. -/
def expandValidSig (σ : OptimalOTS.OracleAlgorithm.Signature) : View :=
  σ.take nonceBits ++
    (List.finRange numChains).flatMap fun i =>
      (σ.drop (nonceBits + i.val * wordBits)).take wordBits ++ List.replicate (256 - wordBits) false

/-- Honest prover's view expansion. -/
def wotsExpand (_pk : OptimalOTS.PublicKey) (_m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) : OracleComp OptimalOTS.Spec View :=
  if σ.length = sigBits then
    pure (expandValidSig σ)
  else if σ.length < viewBits then
    pure σ
  else
    pure (σ ++ [false])

/-- Instructions for one unrolled chain `i` (`0 ≤ i < 32`).
    `reg` is `.x8` (s0) for chains 0..15 and `.x9` (s1) for chains 16..31.
    `posInWord = i % 16`. -/
def chainBlock (i : ℕ) : List Instr :=
  let reg : Reg := if i < 16 then .x8 else .x9
  let pos : ℕ := i % 16
  let extractInstrs : List Instr :=
    if pos = 0 then
      [.ANDI .x6 reg 15, .SLLI .x6 .x6 2, .SRLI reg reg 2]
    else if pos < 15 then
      [.ANDI .x6 reg 60, .SRLI reg reg 4]
    else
      [.ANDI .x6 reg 60]
  let sledInstrs : List Instr :=
    [.ADD .x21 .x21 .x6,
     .AUIPC .x7 0,
     .ADD .x7 .x7 .x6,
     .JALR .x0 .x7 12] ++
    List.replicate 16 .ECALL
  let advanceInstrs : List Instr :=
    if i < 31 then
      [.ADDI .x10 .x10 32, .ADDI .x12 .x12 32]
    else
      []
  extractInstrs ++ sledInstrs ++ advanceInstrs

/-- All 32 unrolled chains. -/
def allChainsCode : List Instr :=
  (List.range numChains).flatMap chainBlock

/-- Prologue: check `a3 = 8448`, hash `m || r`, load digest into `s0`/`s1`, setup chain pointers.
    Length: 14 instructions. -/
def prologueCode (rejectOffsetFromIdx2 : BitVec 13) : List Instr :=
  [ -- 0..2: check a3 == 8448 (2 * 4096 + 256)
    .LUI .x6 2,
    .ADDI .x6 .x6 256,
    .BNE .x13 .x6 rejectOffsetFromIdx2,
    -- 3..8: hash m || r (512 bits at messageBase) into sp - 64
    .ADDI .x18 .x10 0,      -- s2 := publicKeyBase (0x400000)
    .ADDI .x10 .x11 0,      -- a0 := messageBase (0x400010)
    .ADDI .x11 .x0 512,     -- a1 := 512
    .ADDI .x12 .x2 (-64 : BitVec 12), -- a2 := sp - 64 (digestBuf)
    .ADDI .x5 .x0 1,        -- t0 := hashCall (1)
    .ECALL,                 -- hash(m || r)
    -- 9..10: load 128-bit digest into s0 (x8) and s1 (x9)
    .LD .x8 .x12 0,
    .LD .x9 .x12 8,
    -- 11..13: setup chain 0 pointers and hash length (160 bits)
    .ADDI .x10 .x18 0x50,   -- a0 := 0x400050 (chain 0)
    .ADDI .x12 .x10 0,      -- a2 := 0x400050
    .ADDI .x11 .x0 160      -- a1 := 160
  ]

/-- Epilogue: check `s5 = 4 * targetSum = 1260`, hash 8192-bit roots, compare `pk`, accept/reject.
    Length: 18 instructions (indices 0..14 accept path, 15..17 reject block). -/
def epilogueCode : List Instr :=
  [ -- 0..1: check s5 == 1260 (4 * 315); reject is at +14 instrs = +56 bytes from idx 1
    .ADDI .x6 .x0 1260,
    .BNE .x21 .x6 56,
    -- 2..5: hash 8192 bits at 0x400050 into sp - 64
    .ADDI .x10 .x18 0x50,
    .LUI .x11 2,            -- a1 := 8192 (2 << 12)
    .ADDI .x12 .x2 (-64 : BitVec 12),
    .ECALL,
    -- 6..11: compare 128-bit pk at s2 (0x400000) with digest at a2 (sp - 64)
    .LD .x6 .x18 0,
    .LD .x7 .x12 0,
    .BNE .x6 .x7 28,        -- reject is at idx 15; (15 - 8) * 4 = 28
    .LD .x6 .x18 8,
    .LD .x7 .x12 8,
    .BNE .x6 .x7 16,        -- reject is at idx 15; (15 - 11) * 4 = 16
    -- 12..14: accept HALT
    .ADDI .x5 .x0 0,
    .ADDI .x10 .x0 1,
    .ECALL,
    -- 15..17: reject HALT
    .ADDI .x5 .x0 0,
    .ADDI .x10 .x0 0,
    .ECALL
  ]

/-- Byte offset from prologue index 2 (`BNE a3, t1, reject`) to epilogue index 15 (`reject`).
    `allChainsCode.length = 766`, so `4 * (14 - 2 + 766 + 15) = 3172`. -/
def prologueRejectOffset : BitVec 13 := 3172

/-- The complete RV64IM verifier code. -/
def wotsCode : List Instr :=
  prologueCode prologueRejectOffset ++ allChainsCode ++ epilogueCode

/-- The fixed RV64IM image (no embedded data). -/
def wotsImage : Image := ⟨wotsCode, []⟩

theorem chainBlock_length_le (i : ℕ) : (chainBlock i).length ≤ 25 := by
  unfold chainBlock
  dsimp only
  split_ifs <;> simp

theorem allChainsCode_length_le : allChainsCode.length ≤ 800 := by
  unfold allChainsCode
  calc ((List.range numChains).flatMap chainBlock).length
      = ((List.range numChains).map (fun i => (chainBlock i).length)).sum := List.length_flatMap
    _ ≤ ((List.range numChains).map (fun _ => 25)).sum := by
        apply List.sum_le_sum
        intro i _
        exact chainBlock_length_le i
    _ = 800 := by decide

theorem wotsCode_length_le : wotsCode.length ≤ 832 := by
  unfold wotsCode prologueCode epilogueCode
  simp only [List.length_append, List.length_cons, List.length_nil]
  have := allChainsCode_length_le
  omega

theorem chainBlock_admitted (i : ℕ) : ∀ instr ∈ chainBlock i, admittedInstruction instr = true := by
  unfold chainBlock
  intro instr hmem
  simp only [List.mem_append, List.mem_replicate] at hmem
  rcases hmem with ((h | h) | h)
  · split_ifs at h <;> simp at h <;> rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with h | ⟨_, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · rfl
  · split_ifs at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
    · simp at h

theorem wotsImage_valid : wotsImage.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wotsImage; dsimp only; have := wotsCode_length_le; omega
  · simp [wotsImage]
  · intro instr hmem
    unfold wotsImage wotsCode at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with ((h | h) | h)
    · unfold prologueCode at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · unfold allChainsCode at h
      rw [List.mem_flatMap] at h
      rcases h with ⟨i, _, hi⟩
      exact chainBlock_admitted i instr hi
    · unfold epilogueCode at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wotsImage_byteSize : wotsImage.byteSize < 1048576 := by
  unfold Image.byteSize wotsImage
  simp only [List.length_nil, Nat.add_zero]
  have := wotsCode_length_le
  omega

/-- Fuel sufficient for any honest execution (at most 520 instructions). -/
def wotsFuel (_pk : OptimalOTS.PublicKey) (_m : OptimalOTS.Message)
    (_σ : OptimalOTS.OracleAlgorithm.Signature) : ℕ := 1000

/-- The Hinted RISC-V submission. -/
def wotsSubmission : Submission where
  scheme := wotsScheme
  image := wotsImage
  compress := wotsCompress
  expand := wotsExpand
  fuel := wotsFuel

theorem length_expandValidSig {σ : OptimalOTS.OracleAlgorithm.Signature} (h : σ.length = sigBits) :
    (expandValidSig σ).length = viewBits := by
  unfold expandValidSig viewBits
  rw [List.length_append, List.length_take, h]
  have h1 : min nonceBits sigBits = nonceBits := by decide
  rw [h1, List.length_flatMap]
  have hmap : ((List.finRange numChains).map fun i =>
      ((σ.drop (nonceBits + i.val * wordBits)).take wordBits ++
        List.replicate (256 - wordBits) false).length) =
      (List.finRange numChains).map (fun _ => 256) := by
    apply List.map_congr_left
    intro i _
    rw [List.length_append, List.length_take, List.length_drop, List.length_replicate, h]
    have hi : i.val < numChains := i.isLt
    unfold sigBits nonceBits numChains wordBits at *
    omega
  rw [hmap]
  decide

theorem flatMap_finRange_chunks {α : Type} : ∀ (n k : ℕ) (l : List α),
    l.length = n * k →
    ((List.finRange n).flatMap fun i => (l.drop (i.val * k)).take k) = l
  | 0, k, l, h => by
      simp only [Nat.zero_mul, List.length_eq_zero_iff] at h
      subst h; rfl
  | n + 1, k, l, h => by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
      have hdrop : (l.drop k).length = n * k := by
        rw [List.length_drop, h, Nat.add_mul, Nat.one_mul]; omega
      have ih := flatMap_finRange_chunks n k (l.drop k) hdrop
      have hshift : (fun i : Fin n => (l.drop ((i.val + 1) * k)).take k) =
          (fun i : Fin n => ((l.drop k).drop (i.val * k)).take k) := by
        funext i
        rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hshift, ih, List.take_append_drop]

theorem drop_take_flatMap_finRange {α : Type} : ∀ (n m : ℕ) (f : Fin n → List α)
    (_hf : ∀ i, (f i).length = m) (i : Fin n),
    (((List.finRange n).flatMap f).drop (i.val * m)).take m = f i
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, m, f, hf, i => by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          rw [List.take_append_of_le_length (le_of_eq (hf 0).symm), List.take_of_length_le (le_of_eq (hf 0))]
      | succ j =>
          simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_comm (j.val * m) m, ← List.drop_drop,
              List.drop_append_of_le_length (le_of_eq (hf 0).symm),
              List.drop_of_length_le (le_of_eq (hf 0)), List.nil_append]
          exact drop_take_flatMap_finRange n m (fun k => f k.succ) (fun k => hf k.succ) j

theorem wotsCompress_expandValidSig {σ : OptimalOTS.OracleAlgorithm.Signature} (h : σ.length = sigBits) :
    wotsCompress (expandValidSig σ) = σ := by
  unfold wotsCompress
  rw [if_pos (length_expandValidSig h)]
  have h1 : (expandValidSig σ).take nonceBits = σ.take nonceBits := by
    unfold expandValidSig
    have hlen : (σ.take nonceBits).length = nonceBits := by
      rw [List.length_take, h]; decide
    rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  rw [h1]
  have h2 : (List.finRange numChains).flatMap (fun i =>
      ((expandValidSig σ).drop (nonceBits + i.val * 256)).take wordBits) =
      (List.finRange numChains).flatMap (fun i =>
        ((σ.drop nonceBits).drop (i.val * wordBits)).take wordBits) := by
    congr 1
    funext i
    unfold expandValidSig
    have hlen : (σ.take nonceBits).length = nonceBits := by
      rw [List.length_take, h]; decide
    rw [← List.drop_drop, List.drop_append_of_le_length (le_of_eq hlen.symm),
        List.drop_of_length_le (le_of_eq hlen), List.nil_append]
    have hblk : ∀ j : Fin numChains,
        ((σ.drop (nonceBits + j.val * wordBits)).take wordBits ++
          List.replicate (256 - wordBits) false).length = 256 := by
      intro j
      rw [List.length_append, List.length_take, List.length_drop, List.length_replicate, h]
      have hj := j.isLt
      unfold sigBits nonceBits numChains wordBits at *; omega
    have htake256 := drop_take_flatMap_finRange numChains 256
      (fun j => (σ.drop (nonceBits + j.val * wordBits)).take wordBits ++
        List.replicate (256 - wordBits) false) hblk i
    have hle : wordBits ≤ 256 := by decide
    have := congrArg (List.take wordBits) htake256
    rw [List.take_take, Nat.min_eq_left hle] at this
    rw [this]
    have hlenw : ((σ.drop (nonceBits + i.val * wordBits)).take wordBits).length = wordBits := by
      rw [List.length_take, List.length_drop, h]
      have hi := i.isLt
      unfold sigBits nonceBits numChains wordBits at *; omega
    rw [List.take_append_of_le_length (le_of_eq hlenw.symm),
        List.take_of_length_le (le_of_eq hlenw), List.drop_drop, Nat.add_comm]
  rw [h2]
  have hdroplen : (σ.drop nonceBits).length = numChains * wordBits := by
    rw [List.length_drop, h]; unfold sigBits; omega
  rw [flatMap_finRange_chunks numChains wordBits (σ.drop nonceBits) hdroplen, List.take_append_drop]

theorem wotsSubmission_expands : wotsSubmission.Expands := by
  intro pk m σ view hmem
  change view ∈ support (wotsExpand pk m σ) at hmem
  unfold wotsExpand at hmem
  by_cases h1 : σ.length = sigBits
  · rw [if_pos h1, mem_support_pure_iff] at hmem
    subst hmem
    exact wotsCompress_expandValidSig h1
  · rw [if_neg h1] at hmem
    by_cases h2 : σ.length < viewBits
    · rw [if_pos h2, mem_support_pure_iff] at hmem
      subst hmem
      change wotsCompress view = view
      unfold wotsCompress
      rw [if_neg (by omega), if_pos h2]
    · rw [if_neg h2, mem_support_pure_iff] at hmem
      subst hmem
      change wotsCompress (σ ++ [false]) = σ
      unfold wotsCompress
      have hlen : (σ ++ [false]).length = σ.length + 1 := by simp
      rw [if_neg (by omega), if_neg (by omega), List.dropLast_concat]

end Submissions.UpperRiscvHint
