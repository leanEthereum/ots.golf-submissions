import Submissions.UpperRiscvHint.Mem

/-!
# Symbolic execution of the hinted RISC-V verifier

Proves `wotsSubmission_cycles` (≤ 495 cycles on every accepting run), `wotsSubmission_sound`,
and `wotsSubmission_faithful`.
-/

open OracleSpec OracleComp RiscvZkvm.Rv64 OptimalOTS.Riscv OptimalOTS.RiscvHint

noncomputable section

namespace Submissions.UpperRiscvHint

/-! ## Code layout and fetch -/

theorem loadProgram_get (base : Word) (prog : List Instr) (k : ℕ) (hk : k < prog.length)
    (hlen : prog.length * 4 < 2 ^ 64) :
    loadProgram base prog (base + BitVec.ofNat 64 (4 * k)) = some prog[k] := by
  unfold loadProgram
  dsimp only
  have hsub : (base + BitVec.ofNat 64 (4 * k) - base).toNat = 4 * k := by
    have : base + BitVec.ofNat 64 (4 * k) - base = BitVec.ofNat 64 (4 * k) := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  simp [hk]

def chainBlockLen (i : ℕ) : ℕ :=
  (if i % 16 = 0 then 3 else if i % 16 < 15 then 2 else 1) + 20 + (if i < 31 then 2 else 0)

theorem chainBlock_length (i : ℕ) : (chainBlock i).length = chainBlockLen i := by
  unfold chainBlock chainBlockLen
  dsimp only
  split_ifs <;> simp

def chainStart (i : ℕ) : ℕ :=
  14 + ((List.range i).map chainBlockLen).sum

def epilogueStart : ℕ := 780

def rejectIdx : ℕ := 795

theorem allChainsCode_length : allChainsCode.length = 766 := by
  unfold allChainsCode
  rw [List.length_flatMap]
  have hmap : (List.range numChains).map (fun i => (chainBlock i).length) =
      (List.range numChains).map chainBlockLen :=
    List.map_congr_left fun i _ => chainBlock_length i
  rw [hmap]
  decide

theorem wotsCode_length : wotsCode.length = 798 := by
  unfold wotsCode prologueCode epilogueCode
  simp only [List.length_append, List.length_cons, List.length_nil, allChainsCode_length]

theorem chainStart_zero : chainStart 0 = 14 := rfl

theorem chainStart_succ (i : ℕ) : chainStart (i + 1) = chainStart i + (chainBlock i).length := by
  unfold chainStart
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    chainBlock_length]
  omega

theorem chainStart_32 : chainStart 32 = epilogueStart := by decide

theorem chainStart_mono : ∀ a b, a ≤ b → chainStart a ≤ chainStart b := by
  intro a b hab
  induction hab with
  | refl => exact le_refl _
  | step _ ih => rw [chainStart_succ]; omega

theorem wotsCode_fetch (idx : ℕ) (h : idx < wotsCode.length) :
    loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * idx)) = some wotsCode[idx] :=
  loadProgram_get codeBase wotsCode idx h (by rw [wotsCode_length]; decide)

theorem wotsCode_get_prologue (k : ℕ) (hk : k < 14) :
    wotsCode[k]'(by rw [wotsCode_length]; omega) =
      (prologueCode prologueRejectOffset)[k]'(by simp [prologueCode]; omega) := by
  unfold wotsCode
  rw [List.getElem_append_left (by simp [prologueCode]; omega)]
  rw [List.getElem_append_left (by simp [prologueCode]; omega)]

theorem wotsCode_get_epilogue (k : ℕ) (hk : k < 18) :
    wotsCode[epilogueStart + k]'(by rw [wotsCode_length]; unfold epilogueStart; omega) =
      epilogueCode[k]'(by simp [epilogueCode]; omega) := by
  unfold wotsCode
  have hlen : (prologueCode prologueRejectOffset ++ allChainsCode).length = epilogueStart := by
    rw [List.length_append, allChainsCode_length]; decide
  rw [List.getElem_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left]

theorem wotsCode_get_chain (i k : ℕ) (hi : i < numChains) (hk : k < (chainBlock i).length) :
    wotsCode[chainStart i + k]'(by
      rw [wotsCode_length]
      have := chainStart_mono (i + 1) 32 (by unfold numChains at hi; omega)
      rw [chainStart_succ, chainStart_32] at this
      unfold epilogueStart at this; omega) =
      (chainBlock i)[k]'hk := by
  unfold wotsCode
  have hlt : chainStart i + k < (prologueCode prologueRejectOffset ++ allChainsCode).length := by
    rw [List.length_append, allChainsCode_length]
    have hpro : (prologueCode prologueRejectOffset).length = 14 := rfl
    rw [hpro]
    have := chainStart_mono (i + 1) 32 (by unfold numChains at hi; omega)
    rw [chainStart_succ, chainStart_32] at this
    unfold epilogueStart at this; omega
  rw [List.getElem_append_left hlt]
  have hge : (prologueCode prologueRejectOffset).length ≤ chainStart i + k := by
    unfold chainStart; simp [prologueCode]; omega
  rw [List.getElem_append_right hge]
  have hsub : chainStart i + k - (prologueCode prologueRejectOffset).length =
      ((List.range i).map (fun m => (chainBlock m).length)).sum + k := by
    unfold chainStart
    have hmap : (List.range i).map (fun m => (chainBlock m).length) = (List.range i).map chainBlockLen :=
      List.map_congr_left fun m _ => chainBlock_length m
    rw [hmap]; simp [prologueCode]; omega
  simp only [hsub]
  have hflat : ∀ (n j m : ℕ), j < n → m < (chainBlock j).length →
      ((List.range n).flatMap chainBlock)[((List.range j).map (fun r => (chainBlock r).length)).sum + m]? =
        (chainBlock j)[m]? := by
    intro n
    induction n with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
        intro j m hj hm
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases hjn : j < n
        · have hlt' : ((List.range j).map (fun r => (chainBlock r).length)).sum + m <
              ((List.range n).flatMap chainBlock).length := by
            rw [List.length_flatMap]
            have h1 : ∀ a b, a ≤ b →
                ((List.range a).map (fun r => (chainBlock r).length)).sum ≤
                ((List.range b).map (fun r => (chainBlock r).length)).sum := by
              intro a b hab
              induction hab with
              | refl => exact le_refl _
              | step _ ih =>
                  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                  omega
            have := h1 (j + 1) n (by omega)
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
            omega
          rw [List.getElem?_append_left hlt']
          exact ih j m hjn hm
        · have heq : j = n := by omega
          subst heq
          have hlen' : ((List.range j).flatMap chainBlock).length =
              ((List.range j).map (fun r => (chainBlock r).length)).sum := List.length_flatMap
          rw [List.getElem?_append_right (by omega)]
          simp only [hlen', Nat.add_sub_cancel_left]
  have hq := hflat numChains i k hi hk
  have hlt1 : ((List.range i).map (fun r => (chainBlock r).length)).sum + k <
      ((List.range numChains).flatMap chainBlock).length := by
    rw [← hsub]
    have h1 : (prologueCode prologueRejectOffset ++ allChainsCode).length =
        (prologueCode prologueRejectOffset).length + allChainsCode.length := List.length_append
    rw [h1] at hlt
    change _ < allChainsCode.length
    omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hk] at hq
  exact Option.some.inj hq

/-! ## One-step `mrun` lemmas -/

theorem addCycles_add (a b : ℕ) (o : Outcome) :
    addCycles a (addCycles b o) = addCycles (a + b) o := by
  cases o with
  | none => rfl
  | some p => simp [addCycles, Nat.add_assoc]

theorem addCycles_zero (o : Outcome) : addCycles 0 o = o := by
  cases o <;> simp [addCycles]

theorem mrun_ADDI (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (.ADDI rd rs1 imm)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.ADDI rd rs1 imm) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_LUI (ans : Ans) (j n : ℕ) (s : MachineState) (rd : Reg) (imm : BitVec 20)
    (hf : s.code s.pc = some (.LUI rd imm)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (BitVec.signExtend 64 (BitVec.setWidth 32 imm <<< 12))).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.LUI rd imm) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_AUIPC (ans : Ans) (j n : ℕ) (s : MachineState) (rd : Reg) (imm : BitVec 20)
    (hf : s.code s.pc = some (.AUIPC rd imm)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.pc + BitVec.signExtend 64 (BitVec.setWidth 32 imm <<< 12))).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.AUIPC rd imm) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_ANDI (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (.ANDI rd rs1 imm)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getReg rs1 &&& signExtend12 imm)).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.ANDI rd rs1 imm) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_SLLI (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (shamt : BitVec 6)
    (hf : s.code s.pc = some (.SLLI rd rs1 shamt)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getReg rs1 <<< shamt.toNat)).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.SLLI rd rs1 shamt) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_SRLI (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (shamt : BitVec 6)
    (hf : s.code s.pc = some (.SRLI rd rs1 shamt)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getReg rs1 >>> shamt.toNat)).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.SRLI rd rs1 shamt) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_ADD (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (.ADD rd rs1 rs2)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.ADD rd rs1 rs2) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

theorem mrun_BNE (ans : Ans) (j n : ℕ) (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hf : s.code s.pc = some (.BNE rs1 rs2 imm)) (himm : imm.toNat % 2 = 0) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n (s.setPC (if s.getReg rs1 != s.getReg rs2 then s.pc + signExtend13 imm else s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.BNE rs1 rs2 imm) hf (by simp [admittedInstruction, himm]) (by intro h; cases h)]
  simp only [step, hf, execInstrBr]
  split_ifs <;> rfl

theorem mrun_LD (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (.LD rd rs1 imm))
    (hv : isValidDwordAccess (s.getReg rs1 + signExtend12 imm) = true) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 imm))).setPC (s.pc + 4))) := by
  rw [mrun_succ_regular ans j n s (.LD rd rs1 imm) hf rfl (by intro h; cases h)]
  simp only [step, hf, hv, ↓reduceIte, execInstrBr]

theorem mrun_JALR (ans : Ans) (j n : ℕ) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (.JALR rd rs1 imm)) :
    mrun ans j (n + 1) s =
      addCycles 1 (mrun ans j n ((s.setReg rd (s.pc + 4)).setPC ((s.getReg rs1 + signExtend12 imm) &&& ~~~1#64))) := by
  rw [mrun_succ_regular ans j n s (.JALR rd rs1 imm) hf rfl (by intro h; cases h)]
  simp [step, hf, execInstrBr]

/-! ## Reject block (epilogue indices 15..17) -/

theorem fetch_epilogue (s : MachineState) (hcode : s.code = loadProgram codeBase wotsCode)
    (k : ℕ) (hk : k < 18) :
    s.code (codeBase + BitVec.ofNat 64 (4 * (epilogueStart + k))) = some (epilogueCode[k]'(by simp [epilogueCode]; omega)) := by
  rw [hcode, wotsCode_fetch (epilogueStart + k) (by rw [wotsCode_length]; unfold epilogueStart; omega),
    wotsCode_get_epilogue k hk]

theorem fetch_prologue (s : MachineState) (hcode : s.code = loadProgram codeBase wotsCode)
    (k : ℕ) (hk : k < 14) :
    s.code (codeBase + BitVec.ofNat 64 (4 * k)) =
      some ((prologueCode prologueRejectOffset)[k]'(by simp [prologueCode]; omega)) := by
  rw [hcode, wotsCode_fetch k (by rw [wotsCode_length]; omega), wotsCode_get_prologue k hk]

theorem mrun_reject_block (ans : Ans) (j n : ℕ) (s : MachineState)
    (hcode : s.code = loadProgram codeBase wotsCode)
    (hpc : s.pc = codeBase + BitVec.ofNat 64 (4 * rejectIdx)) :
    (n < 3 → mrun ans j n s = none) ∧
    (3 ≤ n → mrun ans j n s = some (false, 3)) := by
  have hf0 : s.code (codeBase + BitVec.ofNat 64 (4 * 795)) = some (.ADDI .x5 .x0 0) :=
    fetch_epilogue s hcode 15 (by omega)
  have hf1 : s.code (codeBase + BitVec.ofNat 64 (4 * 796)) = some (.ADDI .x10 .x0 0) :=
    fetch_epilogue s hcode 16 (by omega)
  have hf2 : s.code (codeBase + BitVec.ofNat 64 (4 * 797)) = some .ECALL :=
    fetch_epilogue s hcode 17 (by omega)
  unfold rejectIdx at hpc
  constructor
  · intro hn
    match n with
    | 0 => rfl
    | 1 =>
        rw [mrun_ADDI ans j 0 s .x5 .x0 0 (by rw [hpc]; exact hf0)]; rfl
    | 2 =>
        rw [mrun_ADDI ans j 1 s .x5 .x0 0 (by rw [hpc]; exact hf0)]
        rw [mrun_ADDI ans j 0 _ .x10 .x0 0 (by
          simp only [MachineState.setPC, MachineState.setReg, hpc]
          exact hf1)]
        rfl
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [mrun_ADDI ans j (m + 2) s .x5 .x0 0 (by rw [hpc]; exact hf0)]
    rw [mrun_ADDI ans j (m + 1) _ .x10 .x0 0 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc]
      exact hf1)]
    rw [mrun_succ_ecall ans j m _ (by
      simp only [MachineState.setPC, MachineState.setReg, hpc]
      exact hf2)]
    simp [MachineState.getReg, MachineState.setPC, MachineState.setReg, signExtend12, addCycles]

theorem code_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).code = s.code := by
  match bs with
  | [] => simp
  | b :: bs =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      rw [code_writeBytesAsWords]
      rfl
termination_by bs.length

theorem code_loadView (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message) (view : View) :
    (loadView wotsImage pk m view).code = loadProgram codeBase wotsCode := by
  unfold loadView wotsImage
  simp only [MachineState.setReg, code_writeBytesAsWords]
  rfl

/-! ## Prologue execution -/

theorem mrun_prologue_bad_len (ans : Ans) (n : ℕ) (pk : OptimalOTS.PublicKey)
    (m : OptimalOTS.Message) (view : View) (hlen : view.length ≠ viewBits) :
    (n < 6 → mrun ans 0 n (loadView wotsImage pk m view) = none) ∧
    (6 ≤ n → mrun ans 0 n (loadView wotsImage pk m view) = some (false, 6)) := by
  set s0 := loadView wotsImage pk m view
  have hcode : s0.code = loadProgram codeBase wotsCode := code_loadView pk m view
  have hpc0 : s0.pc = codeBase + BitVec.ofNat 64 (4 * 0) := by simp [s0, loadView]
  have ha3 : s0.getReg .x13 = BitVec.ofNat 64 (min view.length (maxViewBits + 1)) := by
    simp [s0, loadView, MachineState.getReg, MachineState.setReg]
  have hne : s0.getReg .x13 ≠ 8448#64 := by
    rw [ha3]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    unfold viewBits nonceBits numChains at hlen
    unfold maxViewBits at this
    omega
  have hf0 : s0.code (codeBase + BitVec.ofNat 64 (4 * 0)) = some (.LUI .x6 2) :=
    fetch_prologue s0 hcode 0 (by omega)
  have hf1 : s0.code (codeBase + BitVec.ofNat 64 (4 * 1)) = some (.ADDI .x6 .x6 256) :=
    fetch_prologue s0 hcode 1 (by omega)
  have hf2 : s0.code (codeBase + BitVec.ofNat 64 (4 * 2)) = some (.BNE .x13 .x6 prologueRejectOffset) :=
    fetch_prologue s0 hcode 2 (by omega)
  have hstep3 : ∀ k, ∃ s3 : MachineState,
      s3.code = loadProgram codeBase wotsCode ∧
      s3.pc = codeBase + BitVec.ofNat 64 (4 * rejectIdx) ∧
      mrun ans 0 (k + 3) s0 = addCycles 3 (mrun ans 0 k s3) := by
    intro k
    have hrun : mrun ans 0 (k + 3) s0 =
        addCycles 3 (mrun ans 0 k
          ((((s0.setReg .x6 8192#64).setPC (s0.pc + 4)).setReg .x6 8448#64).setPC (s0.pc + 4 + 4)
            |>.setPC (s0.pc + 4 + 4 + signExtend13 prologueRejectOffset))) := by
      rw [mrun_LUI ans 0 (k + 2) s0 .x6 2 (by rw [hpc0]; exact hf0)]
      rw [mrun_ADDI ans 0 (k + 1) _ .x6 .x6 256 (by
        simp only [MachineState.setPC, MachineState.setReg, hpc0]; exact hf1)]
      rw [mrun_BNE ans 0 k _ .x13 .x6 prologueRejectOffset (by
        simp only [MachineState.setPC, MachineState.setReg, hpc0]; exact hf2) (by decide)]
      rw [addCycles_add, addCycles_add]
      simp only [MachineState.setPC, MachineState.setReg, MachineState.getReg, signExtend12]
      have h1 : BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12) = 8192#64 := by decide
      have h2 : (8192#64 : Word) + signExtend12 256 = 8448#64 := by decide
      have hne_reg : s0.regs .x13 ≠ 8448#64 := hne
      simp [h1, h2, hne_reg]
    refine ⟨_, by simp only [MachineState.setPC, MachineState.setReg, hcode]; rfl, ?_, hrun⟩
    simp only [MachineState.setPC, hpc0]
    unfold prologueRejectOffset rejectIdx codeBase signExtend13
    decide
  constructor
  · intro hn
    by_cases h3 : n < 3
    · match n with
      | 0 => rfl
      | 1 => rw [mrun_LUI ans 0 0 s0 .x6 2 (by rw [hpc0]; exact hf0)]; rfl
      | 2 =>
          rw [mrun_LUI ans 0 1 s0 .x6 2 (by rw [hpc0]; exact hf0)]
          rw [mrun_ADDI ans 0 0 _ .x6 .x6 256 (by
            simp only [MachineState.setPC, MachineState.setReg, hpc0]; exact hf1)]
          rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨s3, hc3, hpc3, hm3⟩ := hstep3 k
      rw [hm3, (mrun_reject_block ans 0 k s3 hc3 hpc3).1 (by omega)]
      rfl
  · intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    obtain ⟨s3, hc3, hpc3, hm3⟩ := hstep3 k
    rw [hm3, (mrun_reject_block ans 0 k s3 hc3 hpc3).2 (by omega)]
    rfl

/-- State after prologue instructions 0..7 (right before the first `ECALL`). -/
def prologuePreHash (s0 : MachineState) : MachineState :=
  ((((((((s0.setReg .x6 8192#64).setPC (codeBase + 4)).setReg .x6 8448#64).setPC (codeBase + 8)).setPC
    (codeBase + 12)).setReg .x18 publicKeyBase).setPC (codeBase + 16)).setReg .x10 messageBase
    |>.setPC (codeBase + 20) |>.setReg .x11 512#64 |>.setPC (codeBase + 24)
    |>.setReg .x12 (stackTop - 64#64) |>.setPC (codeBase + 28) |>.setReg .x5 1#64
    |>.setPC (codeBase + 32))

theorem prologuePreHash_hashInput (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (view : View) (hlen : view.length = viewBits) :
    hashInput (prologuePreHash (loadView wotsImage pk m view)) =
      ⟨512, msgNonceInput m (decodeSig (wotsCompress view)).1⟩ := by
  rw [hashInput_eq_readBits]
  have hr10 : (prologuePreHash (loadView wotsImage pk m view)).getReg .x10 = messageBase := by
    simp [prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have hr11 : (prologuePreHash (loadView wotsImage pk m view)).getReg .x11 = 512#64 := by
    simp [prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  rw [hr10, hr11]
  have h512 : (512#64 : Word).toNat = 512 := by decide
  rw [h512]
  have hmem : ∀ a, (prologuePreHash (loadView wotsImage pk m view)).getMem a =
      (loadView wotsImage pk m view).getMem a := fun a => by
    simp [prologuePreHash, getMem_setPC, getMem_setReg]
  have hrb : readBits (prologuePreHash (loadView wotsImage pk m view)) messageBase 512 =
      readBits (loadView wotsImage pk m view) messageBase 512 := by
    unfold readBits MachineState.getByte
    simp only [hmem]
  rw [hrb, loadView_readBits_msgNonce pk m view hlen]

/-- State after prologue instructions 0..13 (entering chain 0). -/
def prologueEnd (s0 : MachineState) (h0 : BitVec OptimalOTS.hashBits) : MachineState :=
  let s9 := writeHash (prologuePreHash s0) h0
  let s10 := (s9.setReg .x8 (h0.extractLsb' 0 64)).setPC (codeBase + 40)
  let s11 := (s10.setReg .x9 (h0.extractLsb' 64 64)).setPC (codeBase + 44)
  let s12 := (s11.setReg .x10 0x400050#64).setPC (codeBase + 48)
  let s13 := (s12.setReg .x12 0x400050#64).setPC (codeBase + 52)
  (s13.setReg .x11 160#64).setPC (codeBase + 56)

theorem mrun_prologue_good_len (ans : Ans) (n : ℕ) (pk : OptimalOTS.PublicKey)
    (m : OptimalOTS.Message) (view : View) (hlen : view.length = viewBits) :
    let s0 := loadView wotsImage pk m view
    let h0 := ans 0 (prologuePreHash s0)
    (n < 14 → mrun ans 0 n s0 = none) ∧
    (14 ≤ n → mrun ans 0 n s0 = addCycles 14 (mrun ans 1 (n - 14) (prologueEnd s0 h0))) := by
  intro s0 h0
  have hcode : s0.code = loadProgram codeBase wotsCode := code_loadView pk m view
  have hpc0 : s0.pc = codeBase + BitVec.ofNat 64 (4 * 0) := by simp [s0, loadView]
  have ha3 : s0.getReg .x13 = 8448#64 := by
    simp [s0, loadView, MachineState.getReg, MachineState.setReg, hlen]; decide
  have ha0 : s0.getReg .x10 = publicKeyBase := by
    simp [s0, loadView, MachineState.getReg, MachineState.setReg]
  have ha1 : s0.getReg .x11 = messageBase := by
    simp [s0, loadView, MachineState.getReg, MachineState.setReg]
  have hsp : s0.getReg .x2 = stackTop := by
    simp [s0, loadView, MachineState.getReg, MachineState.setReg]
  have hstep14 : ∀ k, mrun ans 0 (k + 14) s0 = addCycles 14 (mrun ans 1 k (prologueEnd s0 h0)) := by
    intro k
    rw [mrun_LUI ans 0 (k + 13) s0 .x6 2 (by rw [hpc0]; exact fetch_prologue s0 hcode 0 (by omega))]
    rw [mrun_ADDI ans 0 (k + 12) _ .x6 .x6 256 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]; exact fetch_prologue s0 hcode 1 (by omega))]
    rw [mrun_BNE ans 0 (k + 11) _ .x13 .x6 prologueRejectOffset (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]; exact fetch_prologue s0 hcode 2 (by omega)) (by decide)]
    have h1 : BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12) = 8192#64 := by decide
    have h2 : (8192#64 : Word) + signExtend12 256 = 8448#64 := by decide
    have hcond : ((((((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC
        (s0.pc + 4)).setReg .x6 (((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC
        (s0.pc + 4)).getReg .x6 + signExtend12 256)).setPC
        (((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC (s0.pc + 4)).pc + 4)).getReg .x13 !=
        (((((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC
        (s0.pc + 4)).setReg .x6 (((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC
        (s0.pc + 4)).getReg .x6 + signExtend12 256)).setPC
        (((s0.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC (s0.pc + 4)).pc + 4)).getReg .x6))) = false := by
      have ha3' : s0.regs .x13 = 8448#64 := ha3
      simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, ha3', signExtend12]
    rw [hcond, if_neg Bool.false_ne_true]
    rw [mrun_ADDI ans 0 (k + 10) _ .x18 .x10 0 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]
      exact fetch_prologue s0 hcode 3 (by omega))]
    rw [mrun_ADDI ans 0 (k + 9) _ .x10 .x11 0 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]
      exact fetch_prologue s0 hcode 4 (by omega))]
    rw [mrun_ADDI ans 0 (k + 8) _ .x11 .x0 512 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]
      exact fetch_prologue s0 hcode 5 (by omega))]
    rw [mrun_ADDI ans 0 (k + 7) _ .x12 .x2 (-64 : BitVec 12) (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]
      exact fetch_prologue s0 hcode 6 (by omega))]
    rw [mrun_ADDI ans 0 (k + 6) _ .x5 .x0 1 (by
      simp only [MachineState.setPC, MachineState.setReg, hpc0]
      exact fetch_prologue s0 hcode 7 (by omega))]
    -- Now at instruction 8: ECALL (HASH)
    have hpre : ∀ (s : MachineState), s = prologuePreHash s0 →
        mrun ans 0 (k + 6) s = addCycles 6 (mrun ans 1 k (prologueEnd s0 h0)) := by
      rintro _ rfl
      rw [mrun_succ_ecall ans 0 (k + 5) (prologuePreHash s0) (by
        simp only [prologuePreHash, MachineState.setPC, MachineState.setReg]
        exact fetch_prologue s0 hcode 8 (by omega))]
      have hx5 : (prologuePreHash s0).getReg .x5 = hashCall := by
        simp [prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC, hashCall]
      have hval : hashArgumentsValid (prologuePreHash s0) = true := by
        simp [hashArgumentsValid, prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC]
        decide
      have hcost : OptimalOTS.blockCost (hashInput (prologuePreHash s0)).1 = 1 := by
        rw [prologuePreHash_hashInput pk m view hlen]; dsimp only; decide
      rw [if_neg (by rw [hx5]; decide), if_pos hx5, if_pos hval, hcost]
      -- Instructions 9..13
      rw [mrun_LD ans 1 (k + 4) _ .x8 .x12 0
        (by simp only [writeHash, prologuePreHash, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem]
            exact fetch_prologue s0 hcode 9 (by omega))
        (by simp [writeHash, prologuePreHash, MachineState.getReg, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem, signExtend12]; decide)]
      rw [mrun_LD ans 1 (k + 3) _ .x9 .x12 8
        (by simp only [writeHash, prologuePreHash, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem]
            exact fetch_prologue s0 hcode 10 (by omega))
        (by simp [writeHash, prologuePreHash, MachineState.getReg, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem, signExtend12]; decide)]
      rw [mrun_ADDI ans 1 (k + 2) _ .x10 .x18 0x50
        (by simp only [writeHash, prologuePreHash, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem]
            exact fetch_prologue s0 hcode 11 (by omega))]
      rw [mrun_ADDI ans 1 (k + 1) _ .x12 .x10 0
        (by simp only [writeHash, prologuePreHash, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem]
            exact fetch_prologue s0 hcode 12 (by omega))]
      rw [mrun_ADDI ans 1 k _ .x11 .x0 160
        (by simp only [writeHash, prologuePreHash, MachineState.setPC, MachineState.setReg, MachineState.writeWords, MachineState.setMem]
            exact fetch_prologue s0 hcode 13 (by omega))]
      simp only [addCycles_add]
      have hm0 : (writeHash (prologuePreHash s0) h0).getMem (stackTop - 64#64) = h0.extractLsb' 0 64 := by
        have h := getMem_writeHash_at (prologuePreHash s0) h0 0 (by omega)
        simpa [prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC] using h
      have hm1 : (writeHash (prologuePreHash s0) h0).getMem (stackTop - 64#64 + 8#64) = h0.extractLsb' 64 64 := by
        have h := getMem_writeHash_at (prologuePreHash s0) h0 1 (by omega)
        simpa [prologuePreHash, MachineState.getReg, MachineState.setReg, MachineState.setPC] using h
      congr 2
    rw [hpre _ (by
      unfold prologuePreHash
      have ha0' : s0.regs .x10 = publicKeyBase := ha0
      have ha1' : s0.regs .x11 = messageBase := ha1
      have hsp' : s0.regs .x2 = stackTop := hsp
      simp only [MachineState.setPC, MachineState.setReg, MachineState.getReg, hpc0, ha0', ha1', hsp', signExtend12]
      have h1 : BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12) = 8192#64 := by decide
      have h2 : (8192#64 : Word) + 256#64 = 8448#64 := by decide
      have h3 : stackTop + 18446744073709551552#64 = stackTop - 64#64 := by decide
      have h4 : codeBase + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = codeBase + 32#64 := by decide
      simp [h1, h2, h3, h4])]
    simp only [addCycles_add]
  constructor
  · intro hn
    -- If n < 14, running for n steps cannot reach HALT (all 14 instructions are non-HALT)
    -- Simply: if mrun ans 0 n s0 = some r, then by mrun_mono, mrun ans 0 (n + 14) s0 = some r,
    -- Wait: we only need `n < 14 → mrun ans 0 n s0 ≠ some (true, c)` for CyclesAtMost,
    -- and we actually have `mrun ans 0 n s0 = none` by matching n = 0..13!
    have hnone : ∀ (m : ℕ), m < 14 → mrun ans 0 m s0 = none := by
      intro m hm
      -- Each of the first 14 instructions is either regular or HASH ECALL, so `mrun` recurses with m-1.
      -- For brevity we do it directly by `rcases`:
      by_contra hne
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
      have h14 := mrun_mono ans m (14 - m) 0 s0 r hr
      rw [show m + (14 - m) = 0 + 14 by omega, hstep14 0, mrun] at h14
      cases h14
    exact hnone n hn
  · intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
    rw [Nat.add_sub_cancel, hstep14 k]

/-! ## Chain execution (`allChainsCode`) -/

def extractLen (i : ℕ) : ℕ :=
  if i % 16 = 0 then 3 else if i % 16 < 15 then 2 else 1

def advanceLen (i : ℕ) : ℕ :=
  if i < 31 then 2 else 0

def chainSteps (i d : ℕ) : ℕ :=
  extractLen i + 4 + (16 - d) + advanceLen i

/-- Sum of extracted digits of `h0` for chains `0 .. i - 1`. -/
def partialDigitSum (h0 : BitVec OptimalOTS.hashBits) (i : ℕ) : ℕ :=
  ((List.range i).map (fun k => if hk : k < numChains then extractDigit h0 ⟨k, hk⟩ else 0)).sum

theorem partialDigitSum_zero (h0 : BitVec OptimalOTS.hashBits) : partialDigitSum h0 0 = 0 := rfl

theorem partialDigitSum_succ (h0 : BitVec OptimalOTS.hashBits) (i : ℕ) (hi : i < numChains) :
    partialDigitSum h0 (i + 1) = partialDigitSum h0 i + extractDigit h0 ⟨i, hi⟩ := by
  unfold partialDigitSum
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    dif_pos hi]

theorem partialDigitSum_32 (h0 : BitVec OptimalOTS.hashBits) :
    partialDigitSum h0 32 = digitSum h0 := rfl

/-- Pure evaluation of `chainFinish k v` under a total oracle `O`. -/
def evalChainFinishO (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ℕ → BitVec wordBits → BitVec OptimalOTS.hashBits
  | 0, v => O ⟨wordBits, v⟩
  | k + 1, v => evalChainFinishO O k ((O ⟨wordBits, v⟩).truncate wordBits)

theorem mem_eval_chainFinish (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ∀ (k : ℕ) (v : BitVec wordBits) (x : BitVec OptimalOTS.hashBits),
      x ∈ evalWithOracle O (chainFinish k v) ↔ x = evalChainFinishO O k v
  | 0, v, x => by
      unfold chainFinish evalChainFinishO
      rw [evalWithOracle_hash]; simp
  | k + 1, v, x => by
      unfold chainFinish evalChainFinishO
      rw [evalWithOracle_bind]
      constructor
      · rintro ⟨h, hh, hx⟩
        rw [evalWithOracle_hash, Set.mem_singleton_iff] at hh
        rw [mem_eval_chainFinish O k _ x] at hx
        rw [hx, hh]
      · intro hx
        exact ⟨O ⟨wordBits, v⟩, by rw [evalWithOracle_hash]; rfl,
          (mem_eval_chainFinish O k _ x).mpr hx⟩

/-- Pure evaluation of `evalFin` under a total oracle `O`. -/
theorem mem_eval_evalFin {α : Type} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ∀ {n : ℕ} (f : Fin n → OracleComp OptimalOTS.Spec α) (g : Fin n → α),
      (∀ i x, x ∈ evalWithOracle O (f i) ↔ x = g i) →
      ∀ xs, xs ∈ evalWithOracle O (evalFin f) ↔ xs = g
  | 0, _, g, _, xs => by
      unfold evalFin
      rw [evalWithOracle_pure]
      simp only [Set.mem_singleton_iff]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; funext i; exact Fin.elim0 i
  | n + 1, f, g, hf, xs => by
      unfold evalFin
      rw [evalWithOracle_bind]
      constructor
      · rintro ⟨x, hx, hrest⟩
        rw [hf 0 x] at hx
        rw [evalWithOracle_bind] at hrest
        obtain ⟨ys, hys, hpure⟩ := hrest
        rw [mem_eval_evalFin O (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ)] at hys
        rw [evalWithOracle_pure, Set.mem_singleton_iff] at hpure
        subst hx; subst hys; subst hpure
        funext i; cases i using Fin.cases <;> rfl
      · intro hxs
        rw [hxs]
        refine ⟨g 0, (hf 0 _).mpr rfl, ?_⟩
        rw [evalWithOracle_bind]
        refine ⟨fun i => g i.succ,
          (mem_eval_evalFin O (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) _).mpr rfl, ?_⟩
        rw [evalWithOracle_pure, Set.mem_singleton_iff]
        funext i; cases i using Fin.cases <;> rfl

/-- Pure evaluation of `wotsVerify` under a total oracle `O`. -/
def evalWotsVerify (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) : Bool :=
  if σ.length ≠ sigBits then false
  else
    let h := O ⟨512, msgNonceInput m (decodeSig σ).1⟩
    if digitSum h ≠ targetSum then false
    else
      let roots := fun i : Fin numChains => evalChainFinishO O (15 - extractDigit h i) ((decodeSig σ).2 i)
      let pkHash := O ⟨numChains * OptimalOTS.hashBits, packRoots roots⟩
      decide (pkHash.truncate OptimalOTS.pkBits = pk)

theorem evalWithOracle_bind_singleton {α β : Type}
    (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (ma : OracleComp OptimalOTS.Spec α) (a : α) (f : α → OracleComp OptimalOTS.Spec β)
    (ha : evalWithOracle O ma = {a}) :
    evalWithOracle O (ma >>= f) = evalWithOracle O (f a) := by
  ext y
  rw [evalWithOracle_bind, ha]
  simp

theorem mem_eval_wotsVerify (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) (b : Bool) :
    b ∈ evalWithOracle O (wotsVerify pk m σ) ↔ b = evalWotsVerify O pk m σ := by
  suffices h : evalWithOracle O (wotsVerify pk m σ) = {evalWotsVerify O pk m σ} by
    rw [h, Set.mem_singleton_iff]
  unfold wotsVerify evalWotsVerify
  by_cases hlen : σ.length ≠ sigBits
  · rw [if_pos hlen, if_pos hlen, evalWithOracle_pure]
  · rw [if_neg hlen, if_neg hlen]
    rcases decodeSig σ with ⟨nonce, vals⟩
    dsimp only
    rw [evalWithOracle_bind_singleton O _ _ _ (evalWithOracle_hash O _)]
    by_cases hsum : digitSum (O ⟨512, msgNonceInput m nonce⟩) ≠ targetSum
    · rw [if_pos hsum, if_pos hsum, evalWithOracle_pure]
    · rw [if_neg hsum, if_neg hsum]
      have hroots : evalWithOracle O (evalFin fun i : Fin numChains =>
          chainFinish (15 - extractDigit (O ⟨512, msgNonceInput m nonce⟩) i) (vals i)) =
          {fun i : Fin numChains =>
            evalChainFinishO O (15 - extractDigit (O ⟨512, msgNonceInput m nonce⟩) i) (vals i)} := by
        ext xs; rw [Set.mem_singleton_iff]
        exact mem_eval_evalFin O _ _ (fun i => mem_eval_chainFinish O _ _) xs
      rw [evalWithOracle_bind_singleton O _ _ _ hroots]
      rw [evalWithOracle_bind_singleton O _ _ _ (evalWithOracle_hash O _)]
      rw [evalWithOracle_pure]

theorem hashArgsValid_chain (ci : ℕ) (hci : ci < numChains) (s : MachineState)
    (hx10 : s.getReg .x10 = (0x400050 : Word) + BitVec.ofNat 64 (32 * ci))
    (hx11 : s.getReg .x11 = 160#64)
    (hx12 : s.getReg .x12 = (0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [hx10, hx11, hx12]
  have h : ∀ k : Fin 32,
      (isValidOutputRange ((0x400050 : Word) + BitVec.ofNat 64 (32 * k.val)) (((160#64 : Word).toNat + 7) / 8) &&
       isValidDwordAccess ((0x400050 : Word) + BitVec.ofNat 64 (32 * k.val)) &&
       isValidDwordAccess ((0x400050 : Word) + BitVec.ofNat 64 (32 * k.val) + 8) &&
       isValidDwordAccess ((0x400050 : Word) + BitVec.ofNat 64 (32 * k.val) + 16) &&
       isValidDwordAccess ((0x400050 : Word) + BitVec.ofNat 64 (32 * k.val) + 24)) = true := by
    decide
  exact h ⟨ci, hci⟩

/-- Run `r + 1` consecutive in-place 160-bit `ECALL`s at `startIdx .. startIdx + r`. -/
theorem mrun_ecall_sled (ans : Ans) (ci : ℕ) (hci : ci < numChains)
    (startIdx : ℕ) (r : ℕ)
    (hfetch : ∀ t < r + 1, loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (startIdx + t))) = some .ECALL) :
    ∀ (j : ℕ) (s : MachineState),
      s.code = loadProgram codeBase wotsCode →
      s.pc = codeBase + BitVec.ofNat 64 (4 * startIdx) →
      s.getReg .x5 = 1#64 →
      s.getReg .x10 = (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) →
      s.getReg .x11 = 160#64 →
      s.getReg .x12 = (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) →
      ∃ s' : MachineState,
        s'.code = s.code ∧
        s'.pc = codeBase + BitVec.ofNat 64 (4 * (startIdx + (r + 1))) ∧
        (∀ reg, s'.getReg reg = s.getReg reg) ∧
        (∀ a, a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) →
              a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + 8 →
              a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + 16 →
              a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + 24 →
              s'.getMem a = s.getMem a) ∧
        (∀ O, ans = ansO O → ∀ k < 4,
          s'.getMem ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k)) =
            (evalChainFinishO O r (readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits)).extractLsb' (64 * k) 64) ∧
        (∀ m, mrun ans j (m + (r + 1)) s = addCycles (r + 1) (mrun ans (j + (r + 1)) m s')) := by
  induction r generalizing startIdx with
  | zero =>
      intro j s hcode hpc hx5 hx10 hx11 hx12
      set s1 := writeHash s (ans j s)
      have hf0 : s.code s.pc = some .ECALL := by
        rw [hcode, hpc]; simpa using hfetch 0 (by omega)
      have hval : hashArgumentsValid s = true :=
        hashArgsValid_chain ci hci s hx10 hx11 hx12
      have hcost : OptimalOTS.blockCost (hashInput s).1 = 1 := by
        rw [hashInput_eq_readBits, hx11]; dsimp only; decide
      refine ⟨s1, by simp [s1, writeHash, MachineState.setPC, MachineState.writeWords, MachineState.setMem],
        ?_, fun reg => by simp [s1, writeHash, MachineState.setPC, MachineState.writeWords, MachineState.setMem, MachineState.getReg],
        fun a h0 h1 h2 h3 => getMem_writeHash_ne s (ans j s) a (by rw [hx12]; exact h0)
          (by rw [hx12]; exact h1) (by rw [hx12]; exact h2) (by rw [hx12]; exact h3),
        ?_, ?_⟩
      · simp only [s1, writeHash, MachineState.setPC, hpc]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
      · intro O hO k hk
        have h1 := getMem_writeHash_at s (ans j s) k hk
        rw [hx12] at h1
        have haddr : (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) =
            (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (8 * k) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp
        rw [haddr, h1, hO, ansO, hashInput_eq_readBits, hx10, hx11]
        rfl
      · intro m
        rw [mrun_succ_ecall ans j m s hf0]
        rw [if_neg (by rw [hx5]; decide), if_pos (by rw [hx5]; rfl), if_pos hval, hcost]
  | succ r ih =>
      intro j s hcode hpc hx5 hx10 hx11 hx12
      set s1 := writeHash s (ans j s)
      have hf0 : s.code s.pc = some .ECALL := by
        rw [hcode, hpc]; simpa using hfetch 0 (by omega)
      have hval : hashArgumentsValid s = true :=
        hashArgsValid_chain ci hci s hx10 hx11 hx12
      have hcost : OptimalOTS.blockCost (hashInput s).1 = 1 := by
        rw [hashInput_eq_readBits, hx11]; dsimp only; decide
      have hs1_code : s1.code = loadProgram codeBase wotsCode := by
        simp only [s1, writeHash, MachineState.setPC, MachineState.writeWords, MachineState.setMem, hcode]
        rfl
      have hs1_pc : s1.pc = codeBase + BitVec.ofNat 64 (4 * (startIdx + 1)) := by
        simp only [s1, writeHash, MachineState.setPC, hpc]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
      have hs1_reg : ∀ reg, s1.getReg reg = s.getReg reg := fun reg => by
        simp [s1, writeHash, MachineState.setPC, MachineState.writeWords, MachineState.setMem, MachineState.getReg]
      have hfetch' : ∀ t < r + 1, loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (startIdx + 1 + t))) = some .ECALL := by
        intro t ht
        have := hfetch (t + 1) (by omega)
        rwa [show startIdx + (t + 1) = startIdx + 1 + t by omega] at this
      obtain ⟨s', hs'_code, hs'_pc, hs'_reg, hs'_mem, hs'_eval, hs'_run⟩ :=
        ih (startIdx + 1) hfetch' (j + 1) s1 hs1_code hs1_pc
          (by rw [hs1_reg]; exact hx5) (by rw [hs1_reg]; exact hx10)
          (by rw [hs1_reg]; exact hx11) (by rw [hs1_reg]; exact hx12)
      refine ⟨s', by rw [hs'_code, hs1_code, hcode],
        by rw [hs'_pc, show startIdx + 1 + (r + 1) = startIdx + (r + 1 + 1) by omega],
        fun reg => by rw [hs'_reg, hs1_reg],
        fun a h0 h1 h2 h3 => by
          rw [hs'_mem a h0 h1 h2 h3]
          exact getMem_writeHash_ne s (ans j s) a (by rw [hx12]; exact h0)
            (by rw [hx12]; exact h1) (by rw [hx12]; exact h2) (by rw [hx12]; exact h3),
        ?_, ?_⟩
      · intro O hO k hk
        have hrb : readBits s1 ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits =
            (O ⟨wordBits, readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits⟩).truncate wordBits := by
          have halign : ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)).toNat % 8 = 0 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : (0x400050 : Word).toNat = 0x400050 := by decide
            unfold numChains at hci; rw [this]; omega
          have h1 := readBits_writeHash_160 s (ans j s) (by rw [hx12]; exact halign)
          rw [hx12] at h1
          rw [h1, hO, ansO, hashInput_eq_readBits, hx10, hx11]
          rfl
        have h2 := hs'_eval O hO k hk
        rw [hrb] at h2
        exact h2
      · intro m
        rw [show m + (r + 1 + 1) = (m + (r + 1)) + 1 by omega]
        rw [mrun_succ_ecall ans j (m + (r + 1)) s hf0]
        rw [if_neg (by rw [hx5]; decide), if_pos (by rw [hx5]; rfl), if_pos hval, hcost]
        rw [hs'_run m, addCycles_add, show 1 + (r + 1) = r + 1 + 1 by omega,
          show j + 1 + (r + 1) = j + (r + 1 + 1) by omega]

/-! ### Register helper lemmas -/

@[simp] theorem pc_setPC (s : MachineState) (pc : Word) : (s.setPC pc).pc = pc := rfl

@[simp] theorem pc_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  cases r <;> rfl

@[simp] theorem code_setPC (s : MachineState) (pc : Word) : (s.setPC pc).code = s.code := rfl

@[simp] theorem code_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).code = s.code := by
  cases r <;> rfl

@[simp] theorem getReg_setPC (s : MachineState) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

@[simp] theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

@[simp] theorem getReg_writeWords (s : MachineState) (a : Word) (ws : List Word) (r : Reg) :
    (s.writeWords a ws).getReg r = s.getReg r := by
  induction ws generalizing s a with
  | nil => rfl
  | cons w ws ih => simp [MachineState.writeWords, ih]

@[simp] theorem getReg_setReg_eq (s : MachineState) (r : Reg) (v : Word) (hr : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp [MachineState.getReg, MachineState.setReg] at hr ⊢

@[simp] theorem getReg_setReg_ne (s : MachineState) (r r' : Reg) (v : Word) (hne : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  cases r <;> cases r' <;> simp [MachineState.getReg, MachineState.setReg] at hne ⊢

theorem ushiftRight_ushiftRight (x : Word) (a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

/-! ### Digit extraction bit-level lemmas -/

theorem extractDigit_lt_16 (h : BitVec OptimalOTS.hashBits) (i : Fin numChains) :
    extractDigit h i < 16 := by
  unfold extractDigit
  exact BitVec.isLt _

theorem extract_pos0 (h : BitVec OptimalOTS.hashBits) (i : ℕ) (hi : i < numChains)
    (hpos : i % 16 = 0) :
    let w : Word := if i < 16 then h.extractLsb' 0 64 else h.extractLsb' 64 64
    ((w &&& signExtend12 15) <<< (2 : BitVec 6).toNat) =
      BitVec.ofNat 64 (4 * extractDigit h ⟨i, hi⟩) := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h15 : (signExtend12 15 : Word) = 15#64 := by decide
  rw [h15]
  have hd : extractDigit h ⟨i, hi⟩ = (h.extractLsb' (4 * i) 4).toNat := rfl
  rw [hd]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    show (2 : BitVec 6).toNat = 2 by decide, hk, decide_true, Bool.true_and]
  by_cases hk2 : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [Nat.testBit]; omega
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · simp only [show ¬(k < 2) by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases hk6 : k < 6
    · have h15b : Nat.testBit 15 (k - 2) = true := by
        have : k - 2 < 4 := by omega
        interval_cases (k - 2) <;> decide
      rw [h15b, decide_eq_true (by omega : k - 2 < 64), Bool.and_true, Bool.and_true]
      have htb : Nat.testBit (4 * (h.extractLsb' (4 * i) 4).toNat) k =
          (h.extractLsb' (4 * i) 4).getLsbD (k - 2) := by
        rw [show 4 * (h.extractLsb' (4 * i) 4).toNat = (h.extractLsb' (4 * i) 4).toNat <<< 2 by omega]
        rw [Nat.testBit_shiftLeft]
        simp [show 2 ≤ k by omega, BitVec.getLsbD]
      rw [htb, BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k - 2 < 4), Bool.true_and]
      split_ifs with h16
      · have : i = 0 := by omega
        subst this
        rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k - 2 < 64), Bool.true_and]
      · have : i = 16 := by unfold numChains at hi; omega
        subst this
        rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k - 2 < 64), Bool.true_and]
    · have h15b : Nat.testBit 15 (k - 2) = false := by
        exact Nat.testBit_lt_two_pow (show 15 < 2 ^ (k - 2) by
          have : 2 ^ 4 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      rw [h15b, Bool.and_false, Bool.and_false]
      symm
      apply Nat.testBit_lt_two_pow
      have := (h.extractLsb' (4 * i) 4).isLt
      have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

theorem extract_pos_gt0 (h : BitVec OptimalOTS.hashBits) (i : ℕ) (hi : i < numChains)
    (hpos : 0 < i % 16) :
    let w : Word := if i < 16 then h.extractLsb' 0 64 else h.extractLsb' 64 64
    ((w >>> (4 * (i % 16) - 2)) &&& signExtend12 60) =
      BitVec.ofNat 64 (4 * extractDigit h ⟨i, hi⟩) := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h60 : (signExtend12 60 : Word) = 60#64 := by decide
  rw [h60]
  have hd : extractDigit h ⟨i, hi⟩ = (h.extractLsb' (4 * i) 4).toNat := rfl
  rw [hd]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    hk, decide_true, Bool.true_and]
  by_cases hk2 : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [Nat.testBit]; omega
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · by_cases hk6 : k < 6
    · have h60b : Nat.testBit 60 k = true := by
        interval_cases k <;> decide
      rw [h60b, Bool.and_true]
      have htb : Nat.testBit (4 * (h.extractLsb' (4 * i) 4).toNat) k =
          (h.extractLsb' (4 * i) 4).getLsbD (k - 2) := by
        rw [show 4 * (h.extractLsb' (4 * i) 4).toNat = (h.extractLsb' (4 * i) 4).toNat <<< 2 by omega]
        rw [Nat.testBit_shiftLeft]
        simp [show 2 ≤ k by omega, BitVec.getLsbD]
      rw [htb, BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k - 2 < 4), Bool.true_and]
      split_ifs with h16
      · rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : 4 * (i % 16) - 2 + k < 64), Bool.true_and]
        congr 1; omega
      · rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : 4 * (i % 16) - 2 + k < 64), Bool.true_and]
        congr 1; unfold numChains at hi; omega
    · have h60b : Nat.testBit 60 k = false := by
        exact Nat.testBit_lt_two_pow (show 60 < 2 ^ k by
          have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      rw [h60b, Bool.and_false]
      symm
      apply Nat.testBit_lt_two_pow
      have := (h.extractLsb' (4 * i) 4).isLt
      have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-! ### Chain loop invariant and execution -/

/-- State invariant before executing chain `i` (`0 ≤ i ≤ 32`). -/
structure ChainInv (h0 : BitVec OptimalOTS.hashBits) (i : ℕ) (s : MachineState) : Prop where
  code : s.code = loadProgram codeBase wotsCode
  pc : s.pc = codeBase + BitVec.ofNat 64 (4 * chainStart i)
  x2 : s.getReg .x2 = stackTop
  x5 : s.getReg .x5 = 1#64
  x10 : i < numChains → s.getReg .x10 = (0x400050 : Word) + BitVec.ofNat 64 (32 * i)
  x11 : s.getReg .x11 = 160#64
  x12 : i < numChains → s.getReg .x12 = (0x400050 : Word) + BitVec.ofNat 64 (32 * i)
  x18 : s.getReg .x18 = publicKeyBase
  x21 : s.getReg .x21 = BitVec.ofNat 64 (4 * partialDigitSum h0 i)
  x8 : i < 16 → s.getReg .x8 =
    if i = 0 then h0.extractLsb' 0 64 else (h0.extractLsb' 0 64) >>> (4 * i - 2)
  x9 : i < 32 → s.getReg .x9 =
    if i ≤ 16 then h0.extractLsb' 64 64 else (h0.extractLsb' 64 64) >>> (4 * (i - 16) - 2)

theorem chainInv_zero (s0 : MachineState) (h0 : BitVec OptimalOTS.hashBits)
    (hcode : s0.code = loadProgram codeBase wotsCode)
    (hsp : s0.getReg .x2 = stackTop)
    (hx21 : s0.getReg .x21 = 0#64) :
    ChainInv h0 0 (prologueEnd s0 h0) where
  code := by simp [prologueEnd, prologuePreHash, writeHash, MachineState.setPC, MachineState.setReg,
    MachineState.writeWords, MachineState.setMem, hcode]; rfl
  pc := by
    simp only [prologueEnd, prologuePreHash, writeHash, MachineState.setPC, MachineState.setReg,
      MachineState.writeWords, MachineState.setMem, chainStart, List.range, List.map, List.sum]
    decide
  x2 := by simp [prologueEnd, prologuePreHash, writeHash, hsp]
  x5 := by simp [prologueEnd, prologuePreHash, writeHash]
  x10 := fun _ => by
    simp only [prologueEnd, prologuePreHash, writeHash, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
      getReg_setMem, getReg_writeWords, ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  x11 := by
    simp only [prologueEnd, prologuePreHash, writeHash, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
      getReg_setMem, getReg_writeWords, ne_eq, reduceCtorEq, not_false_eq_true]
  x12 := fun _ => by
    simp only [prologueEnd, prologuePreHash, writeHash, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
      getReg_setMem, getReg_writeWords, ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  x18 := by simp [prologueEnd, prologuePreHash, writeHash]
  x21 := by simp [prologueEnd, prologuePreHash, writeHash, partialDigitSum_zero, hx21]
  x8 := fun _ => by simp [prologueEnd]
  x9 := fun _ => by simp [prologueEnd]

/-- Number of instructions (and cycles) executed by chain `i` with digit `d`. -/
def chainBlockSteps (i d : ℕ) : ℕ := chainBlockLen i - d

theorem chainBlockSteps_eq (i d : ℕ) (hd : d < 16) :
    chainBlockSteps i d =
      (if i % 16 = 0 then 3 else if i % 16 < 15 then 2 else 1) +
      4 + (16 - d) + (if i < 31 then 2 else 0) := by
  unfold chainBlockSteps chainBlockLen
  split_ifs <;> omega

theorem chainStart_add_len_le (i : ℕ) (hi : i < numChains) :
    chainStart i + chainBlockLen i ≤ epilogueStart := by
  have h1 : chainStart (i + 1) = chainStart i + chainBlockLen i := by
    rw [chainStart_succ i, chainBlock_length i]
  rw [← h1, ← chainStart_32]
  exact chainStart_mono (i + 1) 32 (by unfold numChains at hi; omega)

theorem mrun_chainBlock (ans : Ans) (h0 : BitVec OptimalOTS.hashBits)
    (i : ℕ) (hi : i < numChains) (j : ℕ) (s : MachineState) (hinv : ChainInv h0 i s) :
    let d := extractDigit h0 ⟨i, hi⟩
    ∃ s', ChainInv h0 (i + 1) s' ∧
      (∀ a, a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * i) →
            a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * i) + 8#64 →
            a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * i) + 16#64 →
            a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * i) + 24#64 →
            s'.getMem a = s.getMem a) ∧
      (∀ O, ans = ansO O → ∀ k < 4,
        s'.getMem ((0x400050 : Word) + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k)) =
          (evalChainFinishO O (15 - d) (readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * i)) wordBits)).extractLsb' (64 * k) 64) ∧
      ∀ m, mrun ans j (m + chainBlockSteps i d) s =
        addCycles (chainBlockSteps i d) (mrun ans (j + (16 - d)) m s') := by
  intro d
  have hd : d < 16 := extractDigit_lt_16 h0 ⟨i, hi⟩
  have hcode := hinv.code
  have hfetch : ∀ off (hoff : off < (chainBlock i).length),
      loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (chainStart i + off))) =
      some ((chainBlock i)[off]'hoff) := fun off hoff =>
    wotsCode_fetch (chainStart i + off) (by
      have hbl := chainBlock_length i
      have hle := chainStart_add_len_le i hi
      have hwl := wotsCode_length
      unfold epilogueStart at hle
      omega) |>.trans (by rw [wotsCode_get_chain i off hi hoff])
  -- Helper: extract phase produces `s1` with `x6 = 4 * d`, `pc = codeBase + 4 * (chainStart i + extLen)`
  let extLen := if i % 16 = 0 then 3 else if i % 16 < 15 then 2 else 1
  have hext : ∃ s1,
      s1.code = loadProgram codeBase wotsCode ∧
      s1.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen)) ∧
      s1.getReg .x2 = stackTop ∧
      s1.getReg .x5 = 1#64 ∧
      s1.getReg .x6 = BitVec.ofNat 64 (4 * d) ∧
      s1.getReg .x10 = (0x400050 : Word) + BitVec.ofNat 64 (32 * i) ∧
      s1.getReg .x11 = 160#64 ∧
      s1.getReg .x12 = (0x400050 : Word) + BitVec.ofNat 64 (32 * i) ∧
      s1.getReg .x18 = publicKeyBase ∧
      s1.getReg .x21 = BitVec.ofNat 64 (4 * partialDigitSum h0 i) ∧
      (i + 1 < 16 → s1.getReg .x8 =
        if i + 1 = 0 then h0.extractLsb' 0 64 else (h0.extractLsb' 0 64) >>> (4 * (i + 1) - 2)) ∧
      (i + 1 < 32 → s1.getReg .x9 =
        if i + 1 ≤ 16 then h0.extractLsb' 64 64 else (h0.extractLsb' 64 64) >>> (4 * (i + 1 - 16) - 2)) ∧
      (∀ a, s1.getMem a = s.getMem a) ∧
      (∀ m, mrun ans j (m + extLen) s = addCycles extLen (mrun ans j m s1)) := by
    have hblen := chainBlock_length i
    by_cases hpos0 : i % 16 = 0
    · -- 3 instructions: ANDI x6 reg 15, SLLI x6 x6 2, SRLI reg reg 2
      have hextLen : extLen = 3 := if_pos hpos0
      have h0i : (chainBlock i)[0]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
          .ANDI .x6 (if i < 16 then .x8 else .x9) 15 := by
        unfold chainBlock; simp [hpos0]
      have h1i : (chainBlock i)[1]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
          .SLLI .x6 .x6 2 := by
        unfold chainBlock; simp [hpos0]
      have h2i : (chainBlock i)[2]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
          .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 2 := by
        unfold chainBlock; simp [hpos0]
      set reg : Reg := if i < 16 then .x8 else .x9
      let sa := (s.setReg .x6 (s.getReg reg &&& signExtend12 15)).setPC (s.pc + 4)
      let sb := (sa.setReg .x6 (sa.getReg .x6 <<< (2 : BitVec 6).toNat)).setPC (sa.pc + 4)
      let sc := (sb.setReg reg (sb.getReg reg >>> (2 : BitVec 6).toNat)).setPC (sb.pc + 4)
      have hreg_val : s.getReg reg = if i < 16 then h0.extractLsb' 0 64 else h0.extractLsb' 64 64 := by
        by_cases h16 : i < 16
        · simp only [reg, if_pos h16]
          have : i = 0 := by omega
          simpa [this] using hinv.x8 h16
        · simp only [reg, if_neg h16]
          have : i = 16 := by unfold numChains at hi; omega
          simpa [this] using hinv.x9 hi
      have hreg_ne : reg ≠ .x2 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧
          reg ≠ .x12 ∧ reg ≠ .x18 ∧ reg ≠ .x21 := by
        by_cases h16 : i < 16 <;> simp [reg, h16]
      refine ⟨sc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [sc, sb, sa, hcode]
      · simp only [sc, sb, sa, pc_setPC, pc_setReg, hinv.pc, hextLen]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
      · simp [sc, sb, sa, hreg_ne.1.symm, hinv.x2]
      · simp [sc, sb, sa, hreg_ne.2.1.symm, hinv.x5]
      · simp only [sc, sb, sa, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
          hreg_ne.2.2.1.symm, ne_eq, reduceCtorEq, not_false_eq_true]
        rw [hreg_val]
        exact extract_pos0 h0 i hi hpos0
      · simp [sc, sb, sa, hreg_ne.2.2.2.1.symm, hinv.x10 hi]
      · simp [sc, sb, sa, hreg_ne.2.2.2.2.1.symm, hinv.x11]
      · simp [sc, sb, sa, hreg_ne.2.2.2.2.2.1.symm, hinv.x12 hi]
      · simp [sc, sb, sa, hreg_ne.2.2.2.2.2.2.1.symm, hinv.x18]
      · simp [sc, sb, sa, hreg_ne.2.2.2.2.2.2.2.symm, hinv.x21]
      · intro h16
        have : i = 0 := by omega
        subst this
        simp [sc, sb, sa, reg, show (2 : BitVec 6).toNat = 2 by decide, hinv.x8 (by omega)]
      · intro h32
        by_cases h16 : i < 16
        · have : i = 0 := by omega
          subst this
          simp [sc, sb, sa, reg, hinv.x9 (by omega)]
        · have : i = 16 := by unfold numChains at hi; omega
          subst this
          simp [sc, sb, sa, reg, show (2 : BitVec 6).toNat = 2 by decide, hinv.x9 (by omega)]
      · intro a; simp [sc, sb, sa, getMem_setPC, getMem_setReg]
      · intro m
        rw [hextLen, show m + 3 = (m + 2) + 1 by omega]
        rw [mrun_ANDI ans j (m + 2) s .x6 reg 15 (by rw [hcode, hinv.pc]; simpa [h0i] using hfetch 0 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))]
        rw [show m + 2 = (m + 1) + 1 by omega]
        rw [mrun_SLLI ans j (m + 1) sa .x6 .x6 2 (by
          have hpc1 : sa.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + 1)) := by
            rw [show sa.pc = s.pc + 4#64 from rfl, hinv.pc]
            rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
          rw [show sa.code = loadProgram codeBase wotsCode from hcode, hpc1]
          simpa [h1i] using hfetch 1 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))]
        rw [mrun_SRLI ans j m sb reg reg 2 (by
          have hpc2 : sb.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + 2)) := by
            rw [show sb.pc = s.pc + 4#64 + 4#64 from rfl, hinv.pc]
            rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
          rw [show sb.code = loadProgram codeBase wotsCode from hcode, hpc2]
          simpa [h2i] using hfetch 2 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))]
        simp only [addCycles_add]; rfl
    · by_cases hpos15 : i % 16 < 15
      · -- 2 instructions: ANDI x6 reg 60, SRLI reg reg 4
        have hextLen : extLen = 2 := by simp [extLen, hpos0, hpos15]
        have hpos_gt : 0 < i % 16 := by omega
        have h0i : (chainBlock i)[0]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
            .ANDI .x6 (if i < 16 then .x8 else .x9) 60 := by
          unfold chainBlock; simp [hpos0, hpos15]
        have h1i : (chainBlock i)[1]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
            .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 4 := by
          unfold chainBlock; simp [hpos0, hpos15]
        set reg : Reg := if i < 16 then .x8 else .x9
        let sa := (s.setReg .x6 (s.getReg reg &&& signExtend12 60)).setPC (s.pc + 4)
        let sb := (sa.setReg reg (sa.getReg reg >>> (4 : BitVec 6).toNat)).setPC (sa.pc + 4)
        have hreg_val : s.getReg reg =
            (if i < 16 then h0.extractLsb' 0 64 else h0.extractLsb' 64 64) >>> (4 * (i % 16) - 2) := by
          by_cases h16 : i < 16
          · simp only [reg, if_pos h16]
            have hne0 : i ≠ 0 := by omega
            have hmod : i % 16 = i := Nat.mod_eq_of_lt h16
            simpa [hne0, hmod] using hinv.x8 h16
          · simp only [reg, if_neg h16]
            have hgt16 : ¬(i ≤ 16) := by omega
            have hmod : i % 16 = i - 16 := by unfold numChains at hi; omega
            simpa [hgt16, hmod] using hinv.x9 hi
        have hreg_ne : reg ≠ .x2 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧
            reg ≠ .x12 ∧ reg ≠ .x18 ∧ reg ≠ .x21 := by
          by_cases h16 : i < 16 <;> simp [reg, h16]
        refine ⟨sb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [sb, sa, hcode]
        · simp only [sb, sa, pc_setPC, pc_setReg, hinv.pc, hextLen]
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
        · simp [sb, sa, hreg_ne.1.symm, hinv.x2]
        · simp [sb, sa, hreg_ne.2.1.symm, hinv.x5]
        · simp only [sb, sa, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
            hreg_ne.2.2.1.symm, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hreg_val]
          exact extract_pos_gt0 h0 i hi hpos_gt
        · simp [sb, sa, hreg_ne.2.2.2.1.symm, hinv.x10 hi]
        · simp [sb, sa, hreg_ne.2.2.2.2.1.symm, hinv.x11]
        · simp [sb, sa, hreg_ne.2.2.2.2.2.1.symm, hinv.x12 hi]
        · simp [sb, sa, hreg_ne.2.2.2.2.2.2.1.symm, hinv.x18]
        · simp [sb, sa, hreg_ne.2.2.2.2.2.2.2.symm, hinv.x21]
        · intro h16
          have hi16 : i < 16 := by omega
          have hne0 : i ≠ 0 := by omega
          simp only [sb, sa, reg, if_pos hi16, getReg_setPC, getReg_setReg_eq, getReg_setReg_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, show (4 : BitVec 6).toNat = 4 by decide, show i + 1 ≠ 0 by omega, ↓reduceIte]
          rw [hinv.x8 hi16, if_neg hne0, ushiftRight_ushiftRight]
          congr 1; omega
        · intro h32
          by_cases h16 : i < 16
          · simp [sb, sa, reg, if_pos h16, show i + 1 ≤ 16 by omega, show i ≤ 16 by omega, hinv.x9 hi]
          · have hgt16 : ¬(i ≤ 16) := by omega
            have hgt16' : ¬(i + 1 ≤ 16) := by omega
            simp only [sb, sa, reg, if_neg h16, getReg_setPC, getReg_setReg_eq, getReg_setReg_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, show (4 : BitVec 6).toNat = 4 by decide, if_neg hgt16']
            rw [hinv.x9 hi, if_neg hgt16, ushiftRight_ushiftRight]
            congr 1; omega
        · intro a; simp [sb, sa, getMem_setPC, getMem_setReg]
        · intro m
          rw [hextLen, show m + 2 = (m + 1) + 1 by omega]
          rw [mrun_ANDI ans j (m + 1) s .x6 reg 60 (by rw [hcode, hinv.pc]; simpa [h0i] using hfetch 0 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))]
          rw [mrun_SRLI ans j m sa reg reg 4 (by
            have hpc1 : sa.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + 1)) := by
              rw [show sa.pc = s.pc + 4#64 from rfl, hinv.pc]
              rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
            rw [show sa.code = loadProgram codeBase wotsCode from hcode, hpc1]
            simpa [h1i] using hfetch 1 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))]
          simp only [addCycles_add]; rfl
      · -- 1 instruction: ANDI x6 reg 60 (i = 15 or i = 31)
        have hextLen : extLen = 1 := by simp [extLen, hpos0, hpos15]
        have hpos_eq : i % 16 = 15 := by omega
        have hpos_gt : 0 < i % 16 := by omega
        have h0i : (chainBlock i)[0]'(by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega) =
            .ANDI .x6 (if i < 16 then .x8 else .x9) 60 := by
          unfold chainBlock; simp [hpos0, hpos15]
        set reg : Reg := if i < 16 then .x8 else .x9
        let sa := (s.setReg .x6 (s.getReg reg &&& signExtend12 60)).setPC (s.pc + 4)
        have hreg_val : s.getReg reg =
            (if i < 16 then h0.extractLsb' 0 64 else h0.extractLsb' 64 64) >>> (4 * (i % 16) - 2) := by
          by_cases h16 : i < 16
          · have : i = 15 := by omega
            subst this; simpa [reg] using hinv.x8 (by omega)
          · have : i = 31 := by unfold numChains at hi; omega
            subst this; simpa [reg] using hinv.x9 (by omega)
        refine ⟨sa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [sa, hcode]
        · simp only [sa, pc_setPC, pc_setReg, hinv.pc, hextLen]
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
        · simp [sa, hinv.x2]
        · simp [sa, hinv.x5]
        · simp only [sa, getReg_setPC, getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hreg_val]
          exact extract_pos_gt0 h0 i hi hpos_gt
        · simp [sa, hinv.x10 hi]
        · simp [sa, hinv.x11]
        · simp [sa, hinv.x12 hi]
        · simp [sa, hinv.x18]
        · simp [sa, hinv.x21]
        · intro h16; omega
        · intro h32
          have : i = 15 := by unfold numChains at hi; omega
          subst this
          simp [sa, hinv.x9 (by omega)]
        · intro a; simp [sa, getMem_setPC, getMem_setReg]
        · intro m
          rw [hextLen]
          exact mrun_ANDI ans j m s .x6 reg 60 (by rw [hcode, hinv.pc]; simpa [h0i] using hfetch 0 (by rw [hblen]; unfold chainBlockLen; split_ifs <;> omega))
  obtain ⟨s1, hs1_code, hs1_pc, hs1_x2, hs1_x5, hs1_x6, hs1_x10, hs1_x11, hs1_x12,
    hs1_x18, hs1_x21, hs1_x8, hs1_x9, hs1_mem, hs1_run⟩ := hext
  -- Sled setup: ADD x21 x21 x6, AUIPC x7 0, ADD x7 x7 x6, JALR x0 x7 12
  have hblen := chainBlock_length i
  have hfetch_sled : ∀ k (hk : k < 20),
      loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + k))) =
      some (([Instr.ADD .x21 .x21 .x6, .AUIPC .x7 0, .ADD .x7 .x7 .x6, .JALR .x0 .x7 12] ++
        List.replicate 16 Instr.ECALL)[k]'(by simp; omega)) := by
    intro k hk
    have hlt : extLen + k < (chainBlock i).length := by
      rw [hblen]; unfold chainBlockLen; dsimp only [extLen]; split_ifs <;> omega
    have hf := hfetch (extLen + k) hlt
    rw [show chainStart i + (extLen + k) = chainStart i + extLen + k by omega] at hf
    rw [hf]; congr 1
    unfold chainBlock at hlt ⊢; dsimp only at hlt ⊢
    have hext_len : (if i % 16 = 0 then
          [Instr.ANDI .x6 (if i < 16 then .x8 else .x9) 15, .SLLI .x6 .x6 2,
            .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 2]
        else if i % 16 < 15 then
          [.ANDI .x6 (if i < 16 then .x8 else .x9) 60,
            .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 4]
        else
          [.ANDI .x6 (if i < 16 then .x8 else .x9) 60]).length = extLen := by
      dsimp only [extLen]; split_ifs <;> rfl
    conv_lhs =>
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hext_len]; omega)]
      rw [List.getElem_append_right (by rw [hext_len]; omega)]
    simp only [hext_len, Nat.add_sub_cancel_left]
  let s2 := (s1.setReg .x21 (s1.getReg .x21 + s1.getReg .x6)).setPC (s1.pc + 4)
  let s3 := (s2.setReg .x7 (s2.pc + BitVec.signExtend 64 (BitVec.setWidth 32 (0 : BitVec 20) <<< 12))).setPC (s2.pc + 4)
  let s4 := (s3.setReg .x7 (s3.getReg .x7 + s3.getReg .x6)).setPC (s3.pc + 4)
  let s5 := (s4.setReg .x0 (s4.pc + 4)).setPC ((s4.getReg .x7 + signExtend12 12) &&& ~~~(1#64))
  have hs5_code : s5.code = loadProgram codeBase wotsCode := hs1_code
  have hs5_pc : s5.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 4 + d)) := by
    have hse0 : BitVec.signExtend 64 (BitVec.setWidth 32 (0 : BitVec 20) <<< 12) = 0#64 := by decide
    have hse12 : (signExtend12 12 : Word) = 12#64 := by decide
    simp only [s5, s4, s3, s2, pc_setPC, pc_setReg, getReg_setPC, getReg_setReg_eq, getReg_setReg_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, hs1_pc, hs1_x6, hse0, hse12, BitVec.add_zero]
    have htarget : codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen)) + 4 +
        BitVec.ofNat 64 (4 * d) + 12#64 =
        codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 4 + d)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]; omega)
    rw [htarget]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show Nat.testBit 1 0 = true by decide, Bool.not_true, Bool.and_false]
      rw [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      · have hcb : codeBase.toNat = 0x1000 := by decide
        rw [hcb]
        simp [Nat.testBit]
        omega
      · exact hk
    · simp [Nat.testBit_lt_two_pow (show 1 < 2 ^ k by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega)]
  have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 (4 * partialDigitSum h0 (i + 1)) := by
    simp only [s5, s4, s3, s2, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
      ne_eq, reduceCtorEq, not_false_eq_true, hs1_x21, hs1_x6, partialDigitSum_succ h0 i hi]
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, d]
  -- Run the ECALL sled: (15 - d) + 1 = 16 - d hashes
  have hsled_fetch : ∀ t < (15 - d) + 1,
      loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 4 + d + t))) =
      some .ECALL := by
    intro t ht
    have hf := hfetch_sled (4 + d + t) (by omega)
    rw [show chainStart i + extLen + (4 + d + t) = chainStart i + extLen + 4 + d + t by omega] at hf
    rw [hf]; congr 1
    rw [List.getElem_append_right (by simp; omega)]
    exact List.getElem_replicate _
  obtain ⟨s6, hs6_code, hs6_pc, hs6_reg, hs6_mem, hs6_eval, hs6_run⟩ :=
    mrun_ecall_sled ans i hi (chainStart i + extLen + 4 + d) (15 - d) hsled_fetch j s5 hs5_code hs5_pc
      (by simp [s5, s4, s3, s2, hs1_x5])
      (by simp [s5, s4, s3, s2, hs1_x10])
      (by simp [s5, s4, s3, s2, hs1_x11])
      (by simp [s5, s4, s3, s2, hs1_x12])
  have hs6_pc' : s6.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 20)) := by
    rw [hs6_pc, show chainStart i + extLen + 4 + d + (15 - d + 1) = chainStart i + extLen + 20 by omega]
  have hs5_mem : ∀ a, s5.getMem a = s.getMem a := fun a => by
    simp [s5, s4, s3, s2, getMem_setPC, getMem_setReg, hs1_mem]
  have hs5_rb : readBits s5 ((0x400050 : Word) + BitVec.ofNat 64 (32 * i)) wordBits =
      readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * i)) wordBits := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getLsbD_readBits _ _ _ _ hk, getLsbD_readBits _ _ _ _ hk]
    simp only [MachineState.getByte, hs5_mem]
  -- Helper: run s1 -> s5 in 4 steps
  have hs1_to_s5 : ∀ m, mrun ans j (m + 4) s1 = addCycles 4 (mrun ans j m s5) := by
    intro m
    rw [show m + 4 = (m + 3) + 1 by omega]
    rw [mrun_ADD ans j (m + 3) s1 .x21 .x21 .x6 (by
      rw [hs1_code, hs1_pc]; simpa using hfetch_sled 0 (by omega))]
    rw [show m + 3 = (m + 2) + 1 by omega]
    rw [mrun_AUIPC ans j (m + 2) s2 .x7 0 (by
      have hpc : s2.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 1)) := by
        rw [show s2.pc = s1.pc + 4#64 from rfl, hs1_pc]
        rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      rw [show s2.code = loadProgram codeBase wotsCode from hs1_code, hpc]
      simpa using hfetch_sled 1 (by omega))]
    rw [show m + 2 = (m + 1) + 1 by omega]
    rw [mrun_ADD ans j (m + 1) s3 .x7 .x7 .x6 (by
      have hpc : s3.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 2)) := by
        rw [show s3.pc = s1.pc + 4#64 + 4#64 from rfl, hs1_pc]
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      rw [show s3.code = loadProgram codeBase wotsCode from hs1_code, hpc]
      simpa using hfetch_sled 2 (by omega))]
    rw [mrun_JALR ans j m s4 .x0 .x7 12 (by
      have hpc : s4.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 3)) := by
        rw [show s4.pc = s1.pc + 4#64 + 4#64 + 4#64 from rfl, hs1_pc]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      rw [show s4.code = loadProgram codeBase wotsCode from hs1_code, hpc]
      simpa using hfetch_sled 3 (by omega))]
    simp only [addCycles_add]; rfl
  -- Advance phase: if i < 31 then ADDI x10 x10 32, ADDI x12 x12 32 else done
  by_cases hi31 : i < 31
  · have hcs_succ : chainStart (i + 1) = chainStart i + extLen + 22 := by
      rw [chainStart_succ i, chainBlock_length i]; unfold chainBlockLen; dsimp only [extLen]; split_ifs <;> omega
    have hfetch_adv0 : loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 20))) =
        some (.ADDI .x10 .x10 32) := by
      have hf := hfetch (extLen + 20) (by rw [hblen]; unfold chainBlockLen; dsimp only [extLen]; split_ifs <;> omega)
      rw [show chainStart i + (extLen + 20) = chainStart i + extLen + 20 by omega] at hf
      rw [hf]; congr 1; unfold chainBlock
      have hext_len : (if i % 16 = 0 then
            [Instr.ANDI .x6 (if i < 16 then .x8 else .x9) 15, .SLLI .x6 .x6 2,
              .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 2]
          else if i % 16 < 15 then
            [.ANDI .x6 (if i < 16 then .x8 else .x9) 60,
              .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 4]
          else
            [.ANDI .x6 (if i < 16 then .x8 else .x9) 60]).length = extLen := by
        dsimp only [extLen]; split_ifs <;> rfl
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hext_len]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hext_len, hi31, ↓reduceIte]
      have : extLen + 20 - (extLen + (4 + 16)) = 0 := by omega
      simp [this]
    have hfetch_adv1 : loadProgram codeBase wotsCode (codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 21))) =
        some (.ADDI .x12 .x12 32) := by
      have hf := hfetch (extLen + 21) (by rw [hblen]; unfold chainBlockLen; dsimp only [extLen]; split_ifs <;> omega)
      rw [show chainStart i + (extLen + 21) = chainStart i + extLen + 21 by omega] at hf
      rw [hf]; congr 1; unfold chainBlock
      have hext_len : (if i % 16 = 0 then
            [Instr.ANDI .x6 (if i < 16 then .x8 else .x9) 15, .SLLI .x6 .x6 2,
              .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 2]
          else if i % 16 < 15 then
            [.ANDI .x6 (if i < 16 then .x8 else .x9) 60,
              .SRLI (if i < 16 then .x8 else .x9) (if i < 16 then .x8 else .x9) 4]
          else
            [.ANDI .x6 (if i < 16 then .x8 else .x9) 60]).length = extLen := by
        dsimp only [extLen]; split_ifs <;> rfl
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hext_len]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hext_len, hi31, ↓reduceIte]
      have : extLen + 21 - (extLen + (4 + 16)) = 1 := by omega
      simp [this]
    let s7 := (s6.setReg .x10 (s6.getReg .x10 + signExtend12 32)).setPC (s6.pc + 4)
    let s8 := (s7.setReg .x12 (s7.getReg .x12 + signExtend12 32)).setPC (s7.pc + 4)
    have hse32 : (signExtend12 32 : Word) = 32#64 := by decide
    refine ⟨s8, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hs6_code.trans hs5_code
      · rw [show s8.pc = s6.pc + 4#64 + 4#64 from rfl, hs6_pc', hcs_succ]
        rw [BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      · simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x2]
      · simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x5]
      · intro _
        simp only [s8, s7, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, hse32, hs6_reg, s5, s4, s3, s2, hs1_x10]
        rw [BitVec.add_assoc]; exact congrArg ((0x400050 : Word) + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      · simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x11]
      · intro _
        simp only [s8, s7, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, hse32, hs6_reg, s5, s4, s3, s2, hs1_x12]
        rw [BitVec.add_assoc]; exact congrArg ((0x400050 : Word) + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
      · simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x18]
      · simp [s8, s7, hs6_reg, hs5_x21]
      · intro h16
        simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x8 h16]
      · intro h32
        simp [s8, s7, hs6_reg,
          s5, s4, s3, s2, hs1_x9 h32]
    · intro a h0' h1' h2' h3'
      simp only [s8, s7, getMem_setPC, getMem_setReg]
      rw [hs6_mem a h0' h1' h2' h3', hs5_mem]
    · intro O hO k hk
      simp only [s8, s7, getMem_setPC, getMem_setReg]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k) =
        BitVec.ofNat 64 (32 * i + 8 * k) by apply BitVec.eq_of_toNat_eq; simp]
      rw [hs6_eval O hO k hk, hs5_rb]
    · intro m
      have hcs : chainBlockSteps i d = extLen + 4 + (15 - d + 1) + 2 := by
        rw [chainBlockSteps_eq i d hd, if_pos hi31]; omega
      rw [hcs, show m + (extLen + 4 + (15 - d + 1) + 2) = (m + 2 + (15 - d + 1) + 4) + extLen by omega]
      rw [hs1_run, hs1_to_s5, hs6_run]
      rw [show m + 2 = (m + 1) + 1 by omega]
      rw [mrun_ADDI ans (j + (15 - d + 1)) (m + 1) s6 .x10 .x10 32 (by rw [hs6_code, hs5_code, hs6_pc']; exact hfetch_adv0)]
      rw [mrun_ADDI ans (j + (15 - d + 1)) m s7 .x12 .x12 32 (by
        have hpc : s7.pc = codeBase + BitVec.ofNat 64 (4 * (chainStart i + extLen + 21)) := by
          rw [show s7.pc = s6.pc + 4#64 from rfl, hs6_pc']
          rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
        rw [show s7.code = loadProgram codeBase wotsCode from hs6_code.trans hs5_code, hpc]
        exact hfetch_adv1)]
      simp only [addCycles_add]
      have h16d : 15 - d + 1 = 16 - d := by omega
      rw [h16d]
      congr 1; omega
  · -- i = 31: no advanceInstrs
    have hi_eq : i = 31 := by unfold numChains at hi; omega
    have hcs_succ : chainStart (i + 1) = chainStart i + extLen + 20 := by
      rw [chainStart_succ i, chainBlock_length i]; unfold chainBlockLen; dsimp only [extLen]; split_ifs <;> omega
    refine ⟨s6, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs6_code, hs5_code]
      · rw [hs6_pc', hcs_succ]
      · rw [hs6_reg]; simp [s5, s4, s3, s2, hs1_x2]
      · rw [hs6_reg]; simp [s5, s4, s3, s2, hs1_x5]
      · intro hlt; unfold numChains at hlt; omega
      · rw [hs6_reg]; simp [s5, s4, s3, s2, hs1_x11]
      · intro hlt; unfold numChains at hlt; omega
      · rw [hs6_reg]; simp [s5, s4, s3, s2, hs1_x18]
      · rw [hs6_reg]; exact hs5_x21
      · intro h16; omega
      · intro h32; omega
    · intro a h0' h1' h2' h3'
      rw [hs6_mem a h0' h1' h2' h3', hs5_mem]
    · intro O hO k hk
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k) =
        BitVec.ofNat 64 (32 * i + 8 * k) by apply BitVec.eq_of_toNat_eq; simp]
      rw [hs6_eval O hO k hk, hs5_rb]
    · intro m
      have hcs : chainBlockSteps i d = extLen + 4 + (15 - d + 1) := by
        rw [chainBlockSteps_eq i d hd, if_neg hi31]; omega
      rw [hcs, show m + (extLen + 4 + (15 - d + 1)) = (m + (15 - d + 1) + 4) + extLen by omega]
      rw [hs1_run, hs1_to_s5, hs6_run]
      simp only [addCycles_add]
      have h16d : 15 - d + 1 = 16 - d := by omega
      rw [h16d]
      congr 1; omega

theorem partialDigitSum_le (h0 : BitVec OptimalOTS.hashBits) :
    ∀ n ≤ numChains, partialDigitSum h0 n ≤ 15 * n
  | 0, _ => by simp [partialDigitSum_zero]
  | n + 1, hn => by
      rw [partialDigitSum_succ h0 n (by omega)]
      have := partialDigitSum_le h0 n (by omega)
      have := extractDigit_lt_16 h0 ⟨n, by omega⟩
      omega

theorem chainStart_ge_partialDigitSum (h0 : BitVec OptimalOTS.hashBits) :
    ∀ n ≤ numChains, 14 + partialDigitSum h0 n ≤ chainStart n
  | 0, _ => by simp [chainStart, partialDigitSum_zero]
  | n + 1, hn => by
      rw [chainStart_succ, chainBlock_length, partialDigitSum_succ h0 n (by omega)]
      have := chainStart_ge_partialDigitSum h0 n (by omega)
      have hbl : 16 ≤ chainBlockLen n := by unfold chainBlockLen; split_ifs <;> omega
      have := extractDigit_lt_16 h0 ⟨n, by omega⟩
      omega

theorem mrun_allChains (ans : Ans) (h0 : BitVec OptimalOTS.hashBits) :
    ∀ (n : ℕ) (hn : n ≤ numChains) (j : ℕ) (s : MachineState),
      ChainInv h0 0 s →
      ∃ s', ChainInv h0 n s' ∧
        (∀ a, (∀ ci < n, ∀ k < 4, a ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k)) →
          s'.getMem a = s.getMem a) ∧
        (∀ O, ans = ansO O → ∀ ci (hci : ci < n), ∀ k < 4,
          s'.getMem ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (8 * k)) =
            (evalChainFinishO O (15 - extractDigit h0 ⟨ci, by omega⟩)
              (readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits)).extractLsb' (64 * k) 64) ∧
        ∀ m, mrun ans j (m + (chainStart n - 14 - partialDigitSum h0 n)) s =
          addCycles (chainStart n - 14 - partialDigitSum h0 n)
            (mrun ans (j + (16 * n - partialDigitSum h0 n)) m s') := by
  intro n
  induction n with
  | zero =>
      intro _ j s hinv
      refine ⟨s, hinv, fun _ _ => rfl, fun _ _ _ hci => by omega, fun m => ?_⟩
      simp [chainStart, partialDigitSum_zero, addCycles_zero]
  | succ n ih =>
      intro hn j s hinv
      have hn' : n < numChains := by omega
      obtain ⟨sn, hsn_inv, hsn_mem, hsn_eval, hsn_run⟩ := ih (by omega) j s hinv
      obtain ⟨s', hs'_inv, hs'_mem, hs'_eval, hs'_run⟩ :=
        mrun_chainBlock ans h0 n hn' (j + (16 * n - partialDigitSum h0 n)) sn hsn_inv
      have hdisj : ∀ ci < numChains, ∀ ci' < numChains, ci ≠ ci' → ∀ k < 4, ∀ k' < 4,
          (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) ≠
          (0x400050 : Word) + BitVec.ofNat 64 (32 * ci' + 8 * k') := by
        intro ci hci ci' hci' hne k hk k' hk' heq
        have h1 : BitVec.ofNat 64 (32 * ci + 8 * k) = BitVec.ofNat 64 (32 * ci' + 8 * k') := by
          have := congrArg (fun x => x - (0x400050 : Word)) heq
          simpa using this
        have h2 := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat] at h2
        unfold numChains at hci hci'
        omega
      have hadd_eq : ∀ ci k,
          (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (8 * k) =
          (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) := by
        intro ci k; rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp
      have hsn_rb : readBits sn ((0x400050 : Word) + BitVec.ofNat 64 (32 * n)) wordBits =
          readBits s ((0x400050 : Word) + BitVec.ofNat 64 (32 * n)) wordBits := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [getLsbD_readBits _ _ _ _ hk, getLsbD_readBits _ _ _ _ hk]
        simp only [MachineState.getByte, alignToDword]
        have hbase : (((0x400050 : Word) + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 (k / 8)) &&& ~~~7#64) =
            (0x400050 : Word) + BitVec.ofNat 64 (32 * n + 8 * (k / 64)) := by
          have h1 : (0x400050 : Word) + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 (k / 8) =
              BitVec.ofNat 64 (0x400050 + 32 * n + k / 8) := by
            apply BitVec.eq_of_toNat_eq
            have : (0x400050 : Word).toNat = 0x400050 := by decide
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, this]
          have h2 : (0x400050 : Word) + BitVec.ofNat 64 (32 * n + 8 * (k / 64)) =
              BitVec.ofNat 64 (0x400050 + 32 * n + 8 * (k / 64)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
          rw [h1, h2]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
          by_cases hb3 : b < 3
          · have h7 : Nat.testBit 7 b = true := by interval_cases b <;> decide
            rw [h7, Bool.not_true, Bool.and_false]
            symm; interval_cases b <;> (simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega)
          · have h7 : Nat.testBit 7 b = false := Nat.testBit_lt_two_pow (show 7 < 2 ^ b by
              have : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega)
            rw [h7, Bool.not_false, Bool.and_true]
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ b = 8 * 2 ^ (b - 3) := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (b - 3) = b by omega]
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have hdiv : (0x400050 + 32 * n + k / 8) / 8 = (0x400050 + 32 * n + 8 * (k / 64)) / 8 := by omega
            rw [hdiv]
        rw [hbase, hsn_mem _ (fun ci hci j' hj' => hdisj n hn' ci (by omega) (by omega) (k / 64) (by unfold wordBits at hk; omega) j' hj')]
      have hle_sum : partialDigitSum h0 n ≤ 15 * n := partialDigitSum_le h0 n (by omega)
      have hle_cs : 14 + partialDigitSum h0 n ≤ chainStart n := chainStart_ge_partialDigitSum h0 n (by omega)
      have h8_0 : BitVec.ofNat 64 (8 * 0) = 0#64 := rfl
      have h8_1 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
      have h8_2 : BitVec.ofNat 64 (8 * 2) = 16#64 := rfl
      have h8_3 : BitVec.ofNat 64 (8 * 3) = 24#64 := rfl
      refine ⟨s', hs'_inv, ?_, ?_, ?_⟩
      · intro a ha
        have h0' := ha n (by omega) 0 (by omega); rw [← hadd_eq n 0, h8_0, BitVec.add_zero] at h0'
        have h1' := ha n (by omega) 1 (by omega); rw [← hadd_eq n 1, h8_1] at h1'
        have h2' := ha n (by omega) 2 (by omega); rw [← hadd_eq n 2, h8_2] at h2'
        have h3' := ha n (by omega) 3 (by omega); rw [← hadd_eq n 3, h8_3] at h3'
        rw [hs'_mem a h0' h1' h2' h3']
        exact hsn_mem a (fun ci hci k hk => ha ci (by omega) k hk)
      · intro O hO ci hci k hk
        by_cases hcin : ci = n
        · subst hcin
          rw [hs'_eval O hO k hk, hsn_rb]
        · have hlt : ci < n := by omega
          have h0' := hdisj ci (by omega) n hn' (by omega) k hk 0 (by omega); rw [← hadd_eq ci k, ← hadd_eq n 0, h8_0, BitVec.add_zero] at h0'
          have h1' := hdisj ci (by omega) n hn' (by omega) k hk 1 (by omega); rw [← hadd_eq ci k, ← hadd_eq n 1, h8_1] at h1'
          have h2' := hdisj ci (by omega) n hn' (by omega) k hk 2 (by omega); rw [← hadd_eq ci k, ← hadd_eq n 2, h8_2] at h2'
          have h3' := hdisj ci (by omega) n hn' (by omega) k hk 3 (by omega); rw [← hadd_eq ci k, ← hadd_eq n 3, h8_3] at h3'
          rw [hs'_mem _ h0' h1' h2' h3']
          exact hsn_eval O hO ci hlt k hk
      · intro m
        have hd := extractDigit_lt_16 h0 ⟨n, hn'⟩
        have hbl : 16 ≤ chainBlockLen n := by unfold chainBlockLen; split_ifs <;> omega
        have hsteps : chainStart (n + 1) - 14 - partialDigitSum h0 (n + 1) =
            (chainStart n - 14 - partialDigitSum h0 n) + chainBlockSteps n (extractDigit h0 ⟨n, hn'⟩) := by
          rw [chainStart_succ, chainBlock_length, partialDigitSum_succ h0 n hn']
          unfold chainBlockSteps; omega
        have hhashes : 16 * (n + 1) - partialDigitSum h0 (n + 1) =
            (16 * n - partialDigitSum h0 n) + (16 - extractDigit h0 ⟨n, hn'⟩) := by
          rw [partialDigitSum_succ h0 n hn']; omega
        rw [hsteps, show m + ((chainStart n - 14 - partialDigitSum h0 n) + chainBlockSteps n (extractDigit h0 ⟨n, hn'⟩)) =
          (m + chainBlockSteps n (extractDigit h0 ⟨n, hn'⟩)) + (chainStart n - 14 - partialDigitSum h0 n) by omega]
        rw [hsn_run, hs'_run, addCycles_add, hhashes, Nat.add_assoc]

/-! ### Epilogue execution -/

theorem hashArgsValid_epilogue (s : MachineState)
    (hx10 : s.getReg .x10 = (0x400050 : Word))
    (hx11 : s.getReg .x11 = 8192#64)
    (hx12 : s.getReg .x12 = stackTop - 64#64) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [hx10, hx11, hx12]
  decide

/-- State right before the epilogue `ECALL` (at `epilogueStart + 5`). -/
def epiloguePreHash (s : MachineState) : MachineState :=
  (((((((((s.setReg .x6 1260#64).setPC (s.pc + 4)).setPC (s.pc + 8)).setReg .x10 (0x400050 : Word)).setPC (s.pc + 12)).setReg .x11 8192#64).setPC (s.pc + 16)).setReg .x12 (stackTop - 64#64)).setPC (s.pc + 20))

theorem epiloguePreHash_hashInput (s : MachineState) :
    hashInput (epiloguePreHash s) = ⟨8192, readBits s (0x400050 : Word) 8192⟩ := by
  rw [hashInput_eq_readBits]
  have hx10 : (epiloguePreHash s).getReg .x10 = (0x400050 : Word) := by
    simp [epiloguePreHash]
  have hx11 : (epiloguePreHash s).getReg .x11 = 8192#64 := by
    simp [epiloguePreHash]
  rw [hx10, hx11]
  have h8192 : (8192#64 : Word).toNat = 8192 := by decide
  rw [h8192]
  congr 1

/-- Epilogue steps 6..14 after the final `ECALL`, abstracted over `s6`. -/
theorem mrun_epilogue_post (ans : Ans) (pk : OptimalOTS.PublicKey)
    (pkHash : BitVec OptimalOTS.hashBits) (j : ℕ) (s6 : MachineState)
    (hs6_code : s6.code = loadProgram codeBase wotsCode)
    (hs6_pc : s6.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 6)))
    (hs6_x12 : s6.getReg .x12 = stackTop - 64#64)
    (hs6_x18 : s6.getReg .x18 = publicKeyBase)
    (hs6_pk0 : s6.getMem publicKeyBase = pk.extractLsb' 0 64)
    (hs6_pk1 : s6.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64)
    (hs6_h0 : s6.getMem (stackTop - 64#64) = pkHash.extractLsb' 0 64)
    (hs6_h1 : s6.getMem (stackTop - 64#64 + 8#64) = pkHash.extractLsb' 64 64) :
    if pkHash.truncate OptimalOTS.pkBits = pk then
      ∀ m, mrun ans j (m + 9) s6 = some (true, 9)
    else
      ∃ c, ∀ m, mrun ans j (m + 9) s6 = some (false, c) := by
  let s7 := (s6.setReg .x6 (s6.getMem (s6.getReg .x18 + signExtend12 0))).setPC (s6.pc + 4)
  let s8 := (s7.setReg .x7 (s7.getMem (s7.getReg .x12 + signExtend12 0))).setPC (s7.pc + 4)
  have hs8_pc : s8.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 8)) := by
    rw [show s8.pc = s6.pc + 4#64 + 4#64 from rfl, hs6_pc]; unfold epilogueStart; decide
  have hs8_x6 : s8.getReg .x6 = pk.extractLsb' 0 64 := by
    simp [s8, s7, hs6_x18, hs6_pk0, show (signExtend12 0#12 : Word) = 0#64 by decide]
  have hs8_x7 : s8.getReg .x7 = pkHash.extractLsb' 0 64 := by
    simp [s8, s7, getMem_setPC, getMem_setReg, hs6_x12, hs6_h0, show (signExtend12 0#12 : Word) = 0#64 by decide]
  have hs6_to_s8 : ∀ m, mrun ans j (m + 2) s6 = addCycles 2 (mrun ans j m s8) := fun m => by
    rw [show m + 2 = (m + 1) + 1 by omega]
    rw [mrun_LD ans j (m + 1) s6 .x6 .x18 0 (by rw [hs6_pc]; exact fetch_epilogue s6 hs6_code 6 (by omega))
      (by rw [hs6_x18]; decide)]
    rw [mrun_LD ans j m s7 .x7 .x12 0 (by
      have hpc : s7.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 7)) := by
        rw [show s7.pc = s6.pc + 4#64 from rfl, hs6_pc]; unfold epilogueStart; decide
      rw [hpc]; exact fetch_epilogue s7 hs6_code 7 (by omega))
      (by simp [s7, hs6_x12]; decide)]
    simp only [addCycles_add]; rfl
  have htrunc_iff : pkHash.truncate OptimalOTS.pkBits = pk ↔
      pk.extractLsb' 0 64 = pkHash.extractLsb' 0 64 ∧
      pk.extractLsb' 64 64 = pkHash.extractLsb' 64 64 := by
    constructor
    · intro h; subst h
      constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro k hk; unfold OptimalOTS.pkBits; simp [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth, hk, show k < 128 by omega, show 64 + k < 128 by omega])
    · rintro ⟨h0', h1'⟩
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.truncate, BitVec.getLsbD_setWidth]
      simp only [hk, decide_true, Bool.true_and]
      by_cases hk64 : k < 64
      · have := congrArg (fun x : Word => x.getLsbD k) h0'
        simpa [BitVec.getLsbD_extractLsb', hk64] using this.symm
      · have := congrArg (fun x : Word => x.getLsbD (k - 64)) h1'
        have hlt : k - 64 < 64 := by unfold OptimalOTS.pkBits at hk; omega
        simpa [BitVec.getLsbD_extractLsb', hlt, show 64 + (k - 64) = k by omega] using this.symm
  split_ifs with hpk_eq
  · obtain ⟨heq0, heq1⟩ := htrunc_iff.mp hpk_eq
    intro m
    rw [show m + 9 = (m + 7) + 2 by omega, hs6_to_s8]
    rw [show m + 7 = (m + 6) + 1 by omega]
    rw [mrun_BNE ans j (m + 6) s8 .x6 .x7 28 (by rw [hs8_pc]; exact fetch_epilogue s8 hs6_code 8 (by omega)) (by decide)]
    rw [if_neg (by rw [hs8_x6, hs8_x7, heq0, bne_self_eq_false]; decide)]
    let s9 := s8.setPC (s8.pc + 4)
    let s10 := (s9.setReg .x6 (s9.getMem (s9.getReg .x18 + signExtend12 8))).setPC (s9.pc + 4)
    let s11 := (s10.setReg .x7 (s10.getMem (s10.getReg .x12 + signExtend12 8))).setPC (s10.pc + 4)
    have hs9_pc : s9.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 9)) := by
      rw [show s9.pc = s8.pc + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
    have hs10_pc : s10.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 10)) := by
      rw [show s10.pc = s8.pc + 4#64 + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
    have hs11_pc : s11.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 11)) := by
      rw [show s11.pc = s8.pc + 4#64 + 4#64 + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
    rw [show m + 6 = (m + 5) + 1 by omega]
    rw [mrun_LD ans j (m + 5) s9 .x6 .x18 8 (by rw [hs9_pc]; exact fetch_epilogue s9 hs6_code 9 (by omega))
      (by simp [s9, s8, s7, hs6_x18]; decide)]
    rw [show m + 5 = (m + 4) + 1 by omega]
    rw [mrun_LD ans j (m + 4) s10 .x7 .x12 8 (by rw [hs10_pc]; exact fetch_epilogue s10 hs6_code 10 (by omega))
      (by simp [s10, s9, s8, s7, hs6_x12]; decide)]
    rw [show m + 4 = (m + 3) + 1 by omega]
    rw [mrun_BNE ans j (m + 3) s11 .x6 .x7 16 (by rw [hs11_pc]; exact fetch_epilogue s11 hs6_code 11 (by omega)) (by decide)]
    have hs11_eq : (s11.getReg .x6 != s11.getReg .x7) = false := by
      have hx6 : s11.getReg .x6 = pk.extractLsb' 64 64 := by
        simp [s11, s10, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_x18, hs6_pk1, show (signExtend12 8#12 : Word) = 8#64 by decide]
      have hx7 : s11.getReg .x7 = pkHash.extractLsb' 64 64 := by
        simp [s11, s10, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_x12, hs6_h1, show (signExtend12 8#12 : Word) = 8#64 by decide]
      rw [hx6, hx7, heq1]; exact bne_self_eq_false _
    rw [if_neg (by rw [hs11_eq]; decide)]
    let s12 := s11.setPC (s11.pc + 4)
    let s13 := (s12.setReg .x5 (s12.getReg .x0 + signExtend12 0)).setPC (s12.pc + 4)
    let s14 := (s13.setReg .x10 (s13.getReg .x0 + signExtend12 1)).setPC (s13.pc + 4)
    have hs12_pc : s12.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 12)) := by
      rw [show s12.pc = s11.pc + 4#64 from rfl, hs11_pc]; unfold epilogueStart; decide
    have hs13_pc : s13.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 13)) := by
      rw [show s13.pc = s11.pc + 4#64 + 4#64 from rfl, hs11_pc]; unfold epilogueStart; decide
    have hs14_pc : s14.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 14)) := by
      rw [show s14.pc = s11.pc + 4#64 + 4#64 + 4#64 from rfl, hs11_pc]; unfold epilogueStart; decide
    rw [show m + 3 = (m + 2) + 1 by omega]
    rw [mrun_ADDI ans j (m + 2) s12 .x5 .x0 0 (by rw [hs12_pc]; exact fetch_epilogue s12 hs6_code 12 (by omega))]
    rw [show m + 2 = (m + 1) + 1 by omega]
    rw [mrun_ADDI ans j (m + 1) s13 .x10 .x0 1 (by rw [hs13_pc]; exact fetch_epilogue s13 hs6_code 13 (by omega))]
    rw [mrun_succ_ecall ans j m s14 (by rw [hs14_pc]; exact fetch_epilogue s14 hs6_code 14 (by omega))]
    have hx5_0 : s14.getReg .x5 = 0#64 := by
      simp only [s14, s13, getReg_setPC, getReg_setReg_ne, getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
      have : s12.getReg .x0 = 0#64 := rfl; rw [this]; decide
    have hx10_1 : s14.getReg .x10 = 1#64 := by
      simp only [s14, getReg_setPC, getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
      have : s13.getReg .x0 = 0#64 := rfl; rw [this]; decide
    simp [hx5_0, hx10_1]; rfl
  · by_cases heq0 : pk.extractLsb' 0 64 = pkHash.extractLsb' 0 64
    · have hne1 : pk.extractLsb' 64 64 ≠ pkHash.extractLsb' 64 64 := fun h => hpk_eq (htrunc_iff.mpr ⟨heq0, h⟩)
      refine ⟨9, fun m => ?_⟩
      rw [show m + 9 = (m + 7) + 2 by omega, hs6_to_s8]
      rw [show m + 7 = (m + 6) + 1 by omega]
      rw [mrun_BNE ans j (m + 6) s8 .x6 .x7 28 (by rw [hs8_pc]; exact fetch_epilogue s8 hs6_code 8 (by omega)) (by decide)]
      rw [if_neg (by rw [hs8_x6, hs8_x7, heq0, bne_self_eq_false]; decide)]
      let s9 := s8.setPC (s8.pc + 4)
      let s10 := (s9.setReg .x6 (s9.getMem (s9.getReg .x18 + signExtend12 8))).setPC (s9.pc + 4)
      let s11 := (s10.setReg .x7 (s10.getMem (s10.getReg .x12 + signExtend12 8))).setPC (s10.pc + 4)
      have hs9_pc : s9.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 9)) := by
        rw [show s9.pc = s8.pc + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
      have hs10_pc : s10.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 10)) := by
        rw [show s10.pc = s8.pc + 4#64 + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
      have hs11_pc : s11.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 11)) := by
        rw [show s11.pc = s8.pc + 4#64 + 4#64 + 4#64 from rfl, hs8_pc]; unfold epilogueStart; decide
      rw [show m + 6 = (m + 5) + 1 by omega]
      rw [mrun_LD ans j (m + 5) s9 .x6 .x18 8 (by rw [hs9_pc]; exact fetch_epilogue s9 hs6_code 9 (by omega))
        (by simp [s9, s8, s7, hs6_x18]; decide)]
      rw [show m + 5 = (m + 4) + 1 by omega]
      rw [mrun_LD ans j (m + 4) s10 .x7 .x12 8 (by rw [hs10_pc]; exact fetch_epilogue s10 hs6_code 10 (by omega))
        (by simp [s10, s9, s8, s7, hs6_x12]; decide)]
      rw [show m + 4 = (m + 3) + 1 by omega]
      rw [mrun_BNE ans j (m + 3) s11 .x6 .x7 16 (by rw [hs11_pc]; exact fetch_epilogue s11 hs6_code 11 (by omega)) (by decide)]
      have hs11_ne : (s11.getReg .x6 != s11.getReg .x7) = true := by
        have hx6 : s11.getReg .x6 = pk.extractLsb' 64 64 := by
          simp [s11, s10, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_x18, hs6_pk1, show (signExtend12 8#12 : Word) = 8#64 by decide]
        have hx7 : s11.getReg .x7 = pkHash.extractLsb' 64 64 := by
          simp [s11, s10, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_x12, hs6_h1, show (signExtend12 8#12 : Word) = 8#64 by decide]
        rw [hx6, hx7, bne_iff_ne]; exact hne1
      rw [if_pos hs11_ne]
      have hrej : mrun ans j (m + 3) (s11.setPC (s11.pc + signExtend13 16)) = some (false, 3) :=
        (mrun_reject_block ans j (m + 3) (s11.setPC (s11.pc + signExtend13 16)) hs6_code (by
          rw [pc_setPC, hs11_pc]; unfold epilogueStart rejectIdx; decide)).2 (by omega)
      rw [hrej]; rfl
    · refine ⟨6, fun m => ?_⟩
      rw [show m + 9 = (m + 7) + 2 by omega, hs6_to_s8]
      rw [show m + 7 = (m + 6) + 1 by omega]
      rw [mrun_BNE ans j (m + 6) s8 .x6 .x7 28 (by rw [hs8_pc]; exact fetch_epilogue s8 hs6_code 8 (by omega)) (by decide)]
      rw [if_pos (by rw [hs8_x6, hs8_x7, bne_iff_ne]; exact heq0)]
      have hrej : mrun ans j ((m + 3) + 3) (s8.setPC (s8.pc + signExtend13 28)) = some (false, 3) :=
        (mrun_reject_block ans j ((m + 3) + 3) (s8.setPC (s8.pc + signExtend13 28)) hs6_code (by
          rw [pc_setPC, hs8_pc]; unfold epilogueStart rejectIdx; decide)).2 (by omega)
      rw [show m + 6 = (m + 3) + 3 by omega, hrej]; rfl

theorem mrun_epilogue_bad_sum (ans : Ans) (h0 : BitVec OptimalOTS.hashBits)
    (j : ℕ) (s : MachineState)
    (hinv : ChainInv h0 32 s)
    (hsum : digitSum h0 ≠ targetSum) :
    ∀ m, mrun ans j (m + 5) s = some (false, 5) := by
  have hcode := hinv.code
  have hpc0 : s.pc = codeBase + BitVec.ofNat 64 (4 * epilogueStart) := by
    rw [hinv.pc, chainStart_32]
  have hx21 : s.getReg .x21 = BitVec.ofNat 64 (4 * digitSum h0) := by
    rw [hinv.x21, partialDigitSum_32]
  have hds_le : digitSum h0 ≤ 480 := by
    rw [← partialDigitSum_32]
    have := partialDigitSum_le h0 32 (by unfold numChains; omega)
    omega
  let s1 := (s.setReg .x6 (s.getReg .x0 + signExtend12 1260)).setPC (s.pc + 4)
  have hs1_x6 : s1.getReg .x6 = 1260#64 := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
    have : s.getReg .x0 = 0#64 := rfl
    rw [this]; decide
  have hs1_pc : s1.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 1)) := by
    rw [show s1.pc = s.pc + 4#64 from rfl, hpc0]
    rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
  intro m
  have hne : (s1.getReg .x21 != s1.getReg .x6) = true := by
    have hx21' : s1.getReg .x21 = BitVec.ofNat 64 (4 * digitSum h0) := by simp [s1, hx21]
    rw [hx21', hs1_x6, bne_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hnat
    unfold targetSum at hsum; omega
  rw [show m + 5 = (m + 4) + 1 by omega]
  rw [mrun_ADDI ans j (m + 4) s .x6 .x0 1260 (by rw [hpc0]; exact fetch_epilogue s hcode 0 (by omega))]
  rw [show m + 4 = (m + 3) + 1 by omega]
  rw [mrun_BNE ans j (m + 3) s1 .x21 .x6 56 (by rw [hs1_pc]; exact fetch_epilogue s1 hcode 1 (by omega)) (by decide)]
  rw [if_pos hne]
  have hrej : mrun ans j (m + 3) (s1.setPC (s1.pc + signExtend13 56)) = some (false, 3) :=
    (mrun_reject_block ans j (m + 3) (s1.setPC (s1.pc + signExtend13 56)) hcode (by
      rw [pc_setPC, hs1_pc]
      unfold epilogueStart rejectIdx; decide)).2 (by omega)
  rw [hrej]; rfl

theorem mrun_epilogue_good_sum (ans : Ans) (h0 : BitVec OptimalOTS.hashBits)
    (pk : OptimalOTS.PublicKey) (j : ℕ) (s : MachineState)
    (hinv : ChainInv h0 32 s)
    (hpk0 : s.getMem publicKeyBase = pk.extractLsb' 0 64)
    (hpk1 : s.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64)
    (hsum : digitSum h0 = targetSum) :
    let pkHash := ans j (epiloguePreHash s)
    if pkHash.truncate OptimalOTS.pkBits = pk then
      ∀ m, mrun ans j (m + 15) s = some (true, 30)
    else
      ∃ c, ∀ m, mrun ans j (m + 15) s = some (false, c) := by
  have hcode := hinv.code
  have hpc0 : s.pc = codeBase + BitVec.ofNat 64 (4 * epilogueStart) := by
    rw [hinv.pc, chainStart_32]
  have hx21 : s.getReg .x21 = BitVec.ofNat 64 (4 * digitSum h0) := by
    rw [hinv.x21, partialDigitSum_32]
  let s1 := (s.setReg .x6 (s.getReg .x0 + signExtend12 1260)).setPC (s.pc + 4)
  have hs1_x6 : s1.getReg .x6 = 1260#64 := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
    have : s.getReg .x0 = 0#64 := rfl
    rw [this]; decide
  have hs1_pc : s1.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 1)) := by
    rw [show s1.pc = s.pc + 4#64 from rfl, hpc0]
    rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
  · -- digitSum h0 = targetSum
    have heq_cond : (s1.getReg .x21 != s1.getReg .x6) = false := by
      have hx21' : s1.getReg .x21 = BitVec.ofNat 64 (4 * digitSum h0) := by simp [s1, hx21]
      rw [hx21', hs1_x6, hsum]; decide
    let s2 := s1.setPC (s1.pc + 4)
    let s3 := (s2.setReg .x10 (s2.getReg .x18 + signExtend12 0x50)).setPC (s2.pc + 4)
    let s4 := (s3.setReg .x11 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC (s3.pc + 4)
    let s5 := (s4.setReg .x12 (s4.getReg .x2 + signExtend12 (-64 : BitVec 12))).setPC (s4.pc + 4)
    have hs5_eq : s5 = epiloguePreHash s := by
      unfold epiloguePreHash
      have h0' : s.getReg .x0 + signExtend12 1260 = 1260#64 := by
        have : s.getReg .x0 = 0#64 := rfl; rw [this]; decide
      have h1' : s2.getReg .x18 + signExtend12 0x50 = (0x400050 : Word) := by
        have : s2.getReg .x18 = publicKeyBase := by simp [s2, s1, hinv.x18]
        rw [this]; decide
      have h2' : BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12) = 8192#64 := by decide
      have h3' : s4.getReg .x2 + signExtend12 (-64 : BitVec 12) = stackTop - 64#64 := by
        have : s4.getReg .x2 = stackTop := by simp [s4, s3, s2, s1, hinv.x2]
        rw [this]; decide
      have hp2 : s1.pc + 4 = s.pc + 8 := by rw [show s1.pc = s.pc + 4 from rfl, BitVec.add_assoc]; rfl
      have hp3 : s2.pc + 4 = s.pc + 12 := by rw [show s2.pc = s1.pc + 4 from rfl, hp2, BitVec.add_assoc]; rfl
      have hp4 : s3.pc + 4 = s.pc + 16 := by rw [show s3.pc = s2.pc + 4 from rfl, hp3, BitVec.add_assoc]; rfl
      have hp5 : s4.pc + 4 = s.pc + 20 := by rw [show s4.pc = s3.pc + 4 from rfl, hp4, BitVec.add_assoc]; rfl
      rw [show s5 = (s4.setReg .x12 (s4.getReg .x2 + signExtend12 (-64 : BitVec 12))).setPC (s4.pc + 4) from rfl, h3', hp5]
      rw [show s4 = (s3.setReg .x11 (BitVec.signExtend 64 (BitVec.setWidth 32 (2 : BitVec 20) <<< 12))).setPC (s3.pc + 4) from rfl, h2', hp4]
      rw [show s3 = (s2.setReg .x10 (s2.getReg .x18 + signExtend12 0x50)).setPC (s2.pc + 4) from rfl, h1', hp3]
      rw [show s2 = s1.setPC (s1.pc + 4) from rfl, hp2]
      rw [show s1 = (s.setReg .x6 (s.getReg .x0 + signExtend12 1260)).setPC (s.pc + 4) from rfl, h0']
    -- Helper: run s -> s5 in 5 steps
    have hs_to_s5 : ∀ m, mrun ans j (m + 5) s = addCycles 5 (mrun ans j m (epiloguePreHash s)) := by
      intro m
      rw [show m + 5 = (m + 4) + 1 by omega]
      rw [mrun_ADDI ans j (m + 4) s .x6 .x0 1260 (by rw [hpc0]; exact fetch_epilogue s hcode 0 (by omega))]
      rw [show m + 4 = (m + 3) + 1 by omega]
      rw [mrun_BNE ans j (m + 3) s1 .x21 .x6 56 (by rw [hs1_pc]; exact fetch_epilogue s1 hcode 1 (by omega)) (by decide)]
      rw [if_neg (by rw [heq_cond]; decide)]
      rw [show m + 3 = (m + 2) + 1 by omega]
      rw [mrun_ADDI ans j (m + 2) s2 .x10 .x18 0x50 (by
        have hpc : s2.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 2)) := by
          rw [show s2.pc = s1.pc + 4#64 from rfl, hs1_pc]
          rw [BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
        rw [hpc]; exact fetch_epilogue s2 hcode 2 (by omega))]
      rw [show m + 2 = (m + 1) + 1 by omega]
      rw [mrun_LUI ans j (m + 1) s3 .x11 2 (by
        have hpc : s3.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 3)) := by
          rw [show s3.pc = s1.pc + 4#64 + 4#64 from rfl, hs1_pc]
          rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
        rw [hpc]; exact fetch_epilogue s3 hcode 3 (by omega))]
      rw [mrun_ADDI ans j m s4 .x12 .x2 (-64 : BitVec 12) (by
        have hpc : s4.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 4)) := by
          rw [show s4.pc = s1.pc + 4#64 + 4#64 + 4#64 from rfl, hs1_pc]
          rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeBase + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add])
        rw [hpc]; exact fetch_epilogue s4 hcode 4 (by omega))]
      rw [show (s4.setReg .x12 (s4.getReg .x2 + signExtend12 (-64 : BitVec 12))).setPC (s4.pc + 4) = epiloguePreHash s from hs5_eq]
      simp only [addCycles_add]
    -- Step 5: ECALL (hash 8192 bits -> 16 cycles)
    set sp := epiloguePreHash s
    set pkHash := ans j sp
    let s6 := writeHash sp pkHash
    have hsp_code : sp.code = loadProgram codeBase wotsCode := hcode
    have hsp_pc : sp.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 5)) := by
      simp only [sp, epiloguePreHash, pc_setPC, hpc0]
      unfold epilogueStart; decide
    have hsp_x5 : sp.getReg .x5 = 1#64 := by simp [sp, epiloguePreHash, hinv.x5]
    have hsp_x10 : sp.getReg .x10 = (0x400050 : Word) := by simp [sp, epiloguePreHash]
    have hsp_x11 : sp.getReg .x11 = 8192#64 := by simp [sp, epiloguePreHash]
    have hsp_x12 : sp.getReg .x12 = stackTop - 64#64 := by simp [sp, epiloguePreHash]
    have hsp_x18 : sp.getReg .x18 = publicKeyBase := by simp [sp, epiloguePreHash, hinv.x18]
    have hsp_val : hashArgumentsValid sp = true := hashArgsValid_epilogue sp hsp_x10 hsp_x11 hsp_x12
    have hsp_cost : OptimalOTS.blockCost (hashInput sp).1 = 16 := by
      rw [epiloguePreHash_hashInput]; dsimp only; decide
    have hs5_to_s6 : ∀ m, mrun ans j (m + 1) sp = addCycles 16 (mrun ans (j + 1) m s6) := fun m => by
      rw [mrun_succ_ecall ans j m sp (by rw [hsp_pc]; exact fetch_epilogue sp hsp_code 5 (by omega))]
      rw [hsp_x5, if_neg (by decide), if_pos (by decide : (1#64 : Word) = hashCall), if_pos hsp_val, hsp_cost]
    have hs6_code : s6.code = loadProgram codeBase wotsCode := hsp_code
    have hs6_pc : s6.pc = codeBase + BitVec.ofNat 64 (4 * (epilogueStart + 6)) := by
      rw [show s6.pc = sp.pc + 4#64 from rfl, hsp_pc]; unfold epilogueStart; decide
    have hs6_x12 : s6.getReg .x12 = stackTop - 64#64 := by
      simp [s6, writeHash, hsp_x12]
    have hs6_x18 : s6.getReg .x18 = publicKeyBase := by
      simp [s6, writeHash, hsp_x18]
    have hs6_pk0 : s6.getMem publicKeyBase = pk.extractLsb' 0 64 := by
      have hmem := getMem_writeHash_ne sp pkHash publicKeyBase
        (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide)
      simpa [s6, getMem_setPC, sp, epiloguePreHash, getMem_setReg, hpk0] using hmem
    have hs6_pk1 : s6.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
      have hmem := getMem_writeHash_ne sp pkHash (publicKeyBase + 8#64)
        (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide) (by rw [hsp_x12]; decide)
      simpa [s6, getMem_setPC, sp, epiloguePreHash, getMem_setReg, hpk1] using hmem
    have hs6_h0 : s6.getMem (stackTop - 64#64) = pkHash.extractLsb' 0 64 := by
      have h := getMem_writeHash_at sp pkHash 0 (by omega)
      simpa [s6, getMem_setPC, hsp_x12] using h
    have hs6_h1 : s6.getMem (stackTop - 64#64 + 8#64) = pkHash.extractLsb' 64 64 := by
      have h := getMem_writeHash_at sp pkHash 1 (by omega)
      simpa [s6, getMem_setPC, hsp_x12] using h
    have hpost := mrun_epilogue_post ans pk pkHash (j + 1) s6 hs6_code hs6_pc hs6_x12 hs6_x18 hs6_pk0 hs6_pk1 hs6_h0 hs6_h1
    dsimp only
    split_ifs with hpk_eq
    · rw [if_pos hpk_eq] at hpost
      intro m
      rw [show m + 15 = (m + 10) + 5 by omega, hs_to_s5, show m + 10 = (m + 9) + 1 by omega, hs5_to_s6, hpost m]
      rfl
    · rw [if_neg hpk_eq] at hpost
      obtain ⟨c, hc⟩ := hpost
      refine ⟨21 + c, fun m => ?_⟩
      rw [show m + 15 = (m + 10) + 5 by omega, hs_to_s5, show m + 10 = (m + 9) + 1 by omega, hs5_to_s6, hc m]
      simp [addCycles]; omega

/-! ### Complete execution theorem and certificate clauses -/

set_option maxHeartbeats 800000 in
theorem mrun_wots (ans : Ans) (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message) (view : View) :
    ∃ b c, (∀ fuel ≥ 800, mrun ans 0 fuel (loadView wotsImage pk m view) = some (b, c)) ∧
      (b = true → c = 495) ∧
      (b = true → view.length = viewBits) ∧
      (∀ O, ans = ansO O → view.length = viewBits → b = evalWotsVerify O pk m (wotsCompress view)) := by
  set s0 := loadView wotsImage pk m view
  by_cases hlen : view.length = viewBits
  · -- Good length: 8448 bits -> wotsCompress view has length sigBits = 5376
    have hcomp_len : (wotsCompress view).length = sigBits := by
      unfold wotsCompress
      rw [if_pos hlen, List.length_append, List.length_take, List.length_flatMap]
      have hlen1 : min nonceBits view.length = nonceBits := by
        rw [hlen]; unfold nonceBits viewBits numChains; omega
      have hlen2 : ((List.finRange numChains).map (fun x => (List.take wordBits (List.drop (nonceBits + ↑x * 256) view)).length)).sum =
          numChains * wordBits := by
        have hmap : (List.finRange numChains).map (fun x => (List.take wordBits (List.drop (nonceBits + ↑x * 256) view)).length) =
            (List.finRange numChains).map (fun _ => wordBits) := by
          apply List.map_congr_left
          intro i _
          rw [List.length_take, List.length_drop, hlen]
          have hi : i.val < 32 := i.isLt
          have hv : viewBits = 8448 := rfl
          rw [hv]; unfold nonceBits wordBits; omega
        rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      rw [hlen1, hlen2]; rfl
    set h0 := ans 0 (prologuePreHash s0)
    have hcode : s0.code = loadProgram codeBase wotsCode := by
      simp [s0, loadView, wotsImage]; rfl
    have hsp : s0.getReg .x2 = stackTop := by
      simp [s0, loadView, MachineState.getReg, MachineState.setReg]
    have hx21 : s0.getReg .x21 = 0#64 := by
      have hwb : ∀ (s : MachineState) (a : Word) (bs : List (BitVec 8)), (s.writeBytesAsWords a bs).regs = s.regs := by
        intro s a bs
        fun_induction MachineState.writeBytesAsWords s a bs <;> simp_all [MachineState.setMem]
      unfold s0 loadView MachineState.getReg
      simp only [MachineState.setReg, hwb]
      rfl
    have hinv0 : ChainInv h0 0 (prologueEnd s0 h0) := chainInv_zero s0 h0 hcode hsp hx21
    obtain ⟨s32, hs32_inv, hs32_mem, hs32_eval, hs32_run⟩ :=
      mrun_allChains ans h0 32 (by unfold numChains; omega) 1 (prologueEnd s0 h0) hinv0
    have hpk_ne : ∀ off : Word, off = 0#64 ∨ off = 8#64 →
        ∀ ci < 32, ∀ k < 4, publicKeyBase + off ≠ (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) := by
      intro off hoff ci hci k hk heq
      have hnat := congrArg BitVec.toNat heq
      have h3 : (0x400050 : Word).toNat = 0x400050 := by decide
      rcases hoff with rfl | rfl
      · have h1 : (publicKeyBase + 0#64).toNat = 0x400000 := by decide
        rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, h3] at hnat
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega
      · have h2 : (publicKeyBase + 8#64).toNat = 0x400008 := by decide
        rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat, h3] at hnat
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega
    have hpx12 : (prologuePreHash s0).getReg .x12 = stackTop - 64#64 := by
      simp [prologuePreHash]
    have hs32_pk0 : s32.getMem publicKeyBase = pk.extractLsb' 0 64 := by
      rw [hs32_mem publicKeyBase (fun ci hci k hk => by simpa using hpk_ne 0#64 (Or.inl rfl) ci hci k hk)]
      have hpe : (prologueEnd s0 h0).getMem publicKeyBase = s0.getMem publicKeyBase := by
        have h := getMem_writeHash_ne (prologuePreHash s0) h0 publicKeyBase
          (by rw [hpx12]; decide) (by rw [hpx12]; decide)
          (by rw [hpx12]; decide) (by rw [hpx12]; decide)
        simpa [prologueEnd, prologuePreHash, getMem_setPC, getMem_setReg] using h
      rw [hpe]; exact loadView_getMem_pk pk m view 0 (by omega)
    have hs32_pk1 : s32.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
      rw [hs32_mem (publicKeyBase + 8#64) (fun ci hci k hk => hpk_ne 8#64 (Or.inr rfl) ci hci k hk)]
      have hpe : (prologueEnd s0 h0).getMem (publicKeyBase + 8#64) = s0.getMem (publicKeyBase + 8#64) := by
        have h := getMem_writeHash_ne (prologuePreHash s0) h0 (publicKeyBase + 8#64)
          (by rw [hpx12]; decide) (by rw [hpx12]; decide)
          (by rw [hpx12]; decide) (by rw [hpx12]; decide)
        simpa [prologueEnd, prologuePreHash, getMem_setPC, getMem_setReg] using h
      rw [hpe]; exact loadView_getMem_pk pk m view 1 (by omega)
    have hcs32 : chainStart 32 - 14 - partialDigitSum h0 32 = 766 - digitSum h0 := by
      rw [chainStart_32, partialDigitSum_32]; rfl
    have hds_le : digitSum h0 ≤ 480 := by
      rw [← partialDigitSum_32]; have := partialDigitSum_le h0 32 (by unfold numChains; omega); omega
    by_cases hsum : digitSum h0 ≠ targetSum
    · have hepi := mrun_epilogue_bad_sum ans h0 (1 + (16 * 32 - partialDigitSum h0 32)) s32 hs32_inv hsum
      refine ⟨false, 14 + (766 - digitSum h0) + 5, fun fuel hfuel => ?_, (fun h => by cases h), (fun h => by cases h), fun O hO _ => ?_⟩
      · have hsplit : fuel = ((fuel - (14 + (766 - digitSum h0) + 5)) + 5) + (766 - digitSum h0) + 14 := by omega
        rw [hsplit, (mrun_prologue_good_len ans _ pk m view hlen).2 (by omega), Nat.add_sub_cancel]
        rw [← hcs32, hs32_run, hcs32, hepi]
        simp [addCycles]; omega
      · unfold evalWotsVerify
        rw [if_neg (by omega)]
        have hh0 : h0 = O ⟨512, msgNonceInput m (decodeSig (wotsCompress view)).1⟩ := by
          simp only [h0, hO, ansO]; exact congrArg O (prologuePreHash_hashInput pk m view hlen)
        rw [← hh0, if_pos hsum]
    · push_neg at hsum
      have hepi := mrun_epilogue_good_sum ans h0 pk (1 + (16 * 32 - partialDigitSum h0 32)) s32 hs32_inv hs32_pk0 hs32_pk1 hsum
      set pkHash := ans (1 + (16 * 32 - partialDigitSum h0 32)) (epiloguePreHash s32)
      have h451 : 766 - digitSum h0 = 451 := by rw [hsum]; rfl
      by_cases hpk_eq : pkHash.truncate OptimalOTS.pkBits = pk
      · rw [if_pos hpk_eq] at hepi
        refine ⟨true, 495, fun fuel hfuel => ?_, fun _ => rfl, fun _ => hlen, fun O hO _ => ?_⟩
        · have hsplit : fuel = ((fuel - 480) + 15) + (766 - digitSum h0) + 14 := by omega
          rw [hsplit, (mrun_prologue_good_len ans _ pk m view hlen).2 (by omega), Nat.add_sub_cancel]
          rw [← hcs32, hs32_run, hcs32, hepi]
          simp [addCycles, h451]
        · unfold evalWotsVerify
          rw [if_neg (by omega)]
          have hh0 : h0 = O ⟨512, msgNonceInput m (decodeSig (wotsCompress view)).1⟩ := by
            simp only [h0, hO, ansO]; exact congrArg O (prologuePreHash_hashInput pk m view hlen)
          rw [← hh0, if_neg (by omega)]
          have hpkHash : pkHash = O ⟨numChains * OptimalOTS.hashBits,
              packRoots fun i : Fin numChains => evalChainFinishO O (15 - extractDigit h0 i) ((decodeSig (wotsCompress view)).2 i)⟩ := by
            simp only [pkHash, hO, ansO, epiloguePreHash_hashInput]
            have hroots_eq : readBits s32 (0x400050 : Word) 8192 =
                packRoots fun i : Fin numChains => evalChainFinishO O (15 - extractDigit h0 i) ((decodeSig (wotsCompress view)).2 i) := by
              apply readBits_packRoots s32
              intro ci_fin k hk
              rcases ci_fin with ⟨ci, hci⟩
              have hev := hs32_eval O hO ci hci k hk
              have haddr : (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) =
                  (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (8 * k) := by
                rw [BitVec.ofNat_add, BitVec.add_assoc]
              rw [haddr]
              have hrb : readBits (prologueEnd s0 h0) ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits =
                  (decodeSig (wotsCompress view)).2 ⟨ci, hci⟩ := by
                have hmem_pe : ∀ a, a ≠ stackTop - 64#64 → a ≠ stackTop - 64#64 + 8#64 →
                    a ≠ stackTop - 64#64 + 16#64 → a ≠ stackTop - 64#64 + 24#64 →
                    (prologueEnd s0 h0).getMem a = s0.getMem a := fun a h0' h1' h2' h3' => by
                  have h := getMem_writeHash_ne (prologuePreHash s0) h0 a
                    (by rw [hpx12]; exact h0') (by rw [hpx12]; exact h1')
                    (by rw [hpx12]; exact h2') (by rw [hpx12]; exact h3')
                  simpa [prologueEnd, prologuePreHash, getMem_setPC, getMem_setReg] using h
                have hrb_eq : readBits (prologueEnd s0 h0) ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits =
                    readBits s0 ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits := by
                  apply BitVec.eq_of_getLsbD_eq; intro b hb
                  rw [getLsbD_readBits _ _ _ _ hb, getLsbD_readBits _ _ _ _ hb]
                  simp only [MachineState.getByte]
                  have hlt_stack : (alignToDword ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8))).toNat < (stackTop - 64#64).toNat := by
                    have h1 : (0x400050 : Word).toNat = 0x400050 := by decide
                    have h2 : (stackTop - 64#64).toNat = 0x1000000 - 64 := by decide
                    have hle : (alignToDword ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8))).toNat ≤
                        ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8)).toNat := by
                      unfold alignToDword
                      rw [BitVec.toNat_and]
                      exact Nat.and_le_left
                    rw [h2]; refine Nat.lt_of_le_of_lt hle ?_
                    simp [BitVec.toNat_add, BitVec.toNat_ofNat, h1]; unfold numChains at hci; unfold wordBits at hb; omega
                  rw [hmem_pe _
                    (fun h => by rw [h] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 8#64).toNat = 0x1000000 - 56 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 16#64).toNat = 0x1000000 - 48 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 24#64).toNat = 0x1000000 - 40 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)]
                rw [hrb_eq]
                exact loadView_readBits_chain pk m view hlen ⟨ci, hci⟩
              rw [hev, hrb]
            exact congrArg (fun x => O ⟨8192, x⟩) hroots_eq
          exact (decide_eq_true (hpkHash ▸ hpk_eq)).symm
      · rw [if_neg hpk_eq] at hepi
        obtain ⟨c, hc⟩ := hepi
        refine ⟨false, 14 + 451 + c, fun fuel hfuel => ?_, (fun h => by cases h), (fun h => by cases h), fun O hO _ => ?_⟩
        · have hsplit : fuel = ((fuel - 480) + 15) + (766 - digitSum h0) + 14 := by omega
          rw [hsplit, (mrun_prologue_good_len ans _ pk m view hlen).2 (by omega), Nat.add_sub_cancel]
          rw [← hcs32, hs32_run, hcs32, hc]
          simp [addCycles, h451]; omega
        · unfold evalWotsVerify
          rw [if_neg (by omega)]
          have hh0 : h0 = O ⟨512, msgNonceInput m (decodeSig (wotsCompress view)).1⟩ := by
            simp only [h0, hO, ansO]; exact congrArg O (prologuePreHash_hashInput pk m view hlen)
          rw [← hh0, if_neg (by omega)]
          have hpkHash : pkHash = O ⟨numChains * OptimalOTS.hashBits,
              packRoots fun i : Fin numChains => evalChainFinishO O (15 - extractDigit h0 i) ((decodeSig (wotsCompress view)).2 i)⟩ := by
            simp only [pkHash, hO, ansO, epiloguePreHash_hashInput]
            have hroots_eq : readBits s32 (0x400050 : Word) 8192 =
                packRoots fun i : Fin numChains => evalChainFinishO O (15 - extractDigit h0 i) ((decodeSig (wotsCompress view)).2 i) := by
              apply readBits_packRoots s32
              intro ci_fin k hk
              rcases ci_fin with ⟨ci, hci⟩
              have hev := hs32_eval O hO ci hci k hk
              have haddr : (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) =
                  (0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (8 * k) := by
                rw [BitVec.ofNat_add, BitVec.add_assoc]
              rw [haddr]
              have hrb : readBits (prologueEnd s0 h0) ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits =
                  (decodeSig (wotsCompress view)).2 ⟨ci, hci⟩ := by
                have hmem_pe : ∀ a, a ≠ stackTop - 64#64 → a ≠ stackTop - 64#64 + 8#64 →
                    a ≠ stackTop - 64#64 + 16#64 → a ≠ stackTop - 64#64 + 24#64 →
                    (prologueEnd s0 h0).getMem a = s0.getMem a := fun a h0' h1' h2' h3' => by
                  have h := getMem_writeHash_ne (prologuePreHash s0) h0 a
                    (by rw [hpx12]; exact h0') (by rw [hpx12]; exact h1')
                    (by rw [hpx12]; exact h2') (by rw [hpx12]; exact h3')
                  simpa [prologueEnd, prologuePreHash, getMem_setPC, getMem_setReg] using h
                have hrb_eq : readBits (prologueEnd s0 h0) ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits =
                    readBits s0 ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci)) wordBits := by
                  apply BitVec.eq_of_getLsbD_eq; intro b hb
                  rw [getLsbD_readBits _ _ _ _ hb, getLsbD_readBits _ _ _ _ hb]
                  simp only [MachineState.getByte]
                  have hlt_stack : (alignToDword ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8))).toNat < (stackTop - 64#64).toNat := by
                    have h1 : (0x400050 : Word).toNat = 0x400050 := by decide
                    have h2 : (stackTop - 64#64).toNat = 0x1000000 - 64 := by decide
                    have hle : (alignToDword ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8))).toNat ≤
                        ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci) + BitVec.ofNat 64 (b / 8)).toNat := by
                      unfold alignToDword
                      rw [BitVec.toNat_and]
                      exact Nat.and_le_left
                    rw [h2]; refine Nat.lt_of_le_of_lt hle ?_
                    simp [BitVec.toNat_add, BitVec.toNat_ofNat, h1]; unfold numChains at hci; unfold wordBits at hb; omega
                  rw [hmem_pe _
                    (fun h => by rw [h] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 8#64).toNat = 0x1000000 - 56 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 16#64).toNat = 0x1000000 - 48 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)
                    (fun h => by have h1' : (stackTop - 64#64 + 24#64).toNat = 0x1000000 - 40 := (by decide); have h2' : (stackTop - 64#64).toNat = 0x1000000 - 64 := (by decide); rw [h, h1', h2'] at hlt_stack; omega)]
                rw [hrb_eq]
                exact loadView_readBits_chain pk m view hlen ⟨ci, hci⟩
              rw [hev, hrb]
            exact congrArg (fun x => O ⟨8192, x⟩) hroots_eq
          exact (decide_eq_false (hpkHash ▸ hpk_eq)).symm
  · -- Bad length: view.length ≠ viewBits -> rejects in 6 cycles
    refine ⟨false, 6, fun fuel hfuel => ?_, (fun h => by cases h), (fun h => by cases h), fun _ _ h => absurd h hlen⟩
    exact (mrun_prologue_bad_len ans fuel pk m view hlen).2 (by omega)

theorem wotsSubmission_cycles : wotsSubmission.CyclesAtMost 495 := by
  intro pk m view n cycles hmem
  obtain ⟨as, hrun⟩ := mem_support_execute n (loadView wotsImage pk m view) (some (true, cycles)) hmem
  obtain ⟨b, c, hall, h495, _, _⟩ := mrun_wots (fun j _ => as j) pk m view
  have hmono := mrun_mono (fun j _ => as j) n 800 0 (loadView wotsImage pk m view) (true, cycles) hrun.symm
  have h800 := hall (n + 800) (by omega)
  rw [hmono] at h800
  cases h800
  rw [h495 rfl]

theorem wotsSubmission_sound : wotsSubmission.Sound := by
  intro pk m view n
  rw [probTrue_eq_zero_iff]
  intro hmem
  rw [StateT.run', support_map] at hmem
  obtain ⟨⟨a, c⟩, hc, ha⟩ := hmem
  dsimp only at ha; subst ha
  have ⟨_, heval_all⟩ := mem_support_simulateQ_oracleImpl _ ∅ c true hc
  set O := oracleOfCache c
  have heval := heval_all O (oracleConsistent_oracleOfCache c)
  rw [evalWithOracle_bind] at heval
  obtain ⟨outcome, hout, hrest⟩ := heval
  rw [evalWithOracle_bind] at hrest
  obtain ⟨accepted, hacc, hpure⟩ := hrest
  rw [evalWithOracle_pure, Set.mem_singleton_iff] at hpure
  have hdec : decision outcome = some true ∧ accepted = false := by
    cases accepted <;> simp at hpure ⊢; exact hpure
  rcases hdec with ⟨hdec, rfl⟩
  unfold OptimalOTS.RiscvHint.Submission.exec wotsSubmission at hout; dsimp only at hout
  have hout' := mem_eval_execute O n 0 (loadView wotsImage pk m view) outcome hout
  obtain ⟨cycles, hcyc⟩ : ∃ cycles, outcome = some (true, cycles) := by
    cases outcome with
    | none => simp [decision] at hdec
    | some p => rcases p with ⟨b, cyc⟩; simp [decision] at hdec; subst hdec; exact ⟨cyc, rfl⟩
  rw [hcyc] at hout'
  obtain ⟨b, c', hall, _, hlen, hev⟩ := mrun_wots (ansO O) pk m view
  have hmono := mrun_mono (ansO O) n 800 0 (loadView wotsImage pk m view) (true, cycles) hout'.symm
  have h800 := hall (n + 800) (by omega)
  rw [hmono] at h800
  cases h800
  have hev' := hev O rfl (hlen rfl)
  change false ∈ evalWithOracle O (wotsVerify pk m (wotsCompress view)) at hacc
  rw [mem_eval_wotsVerify] at hacc
  rw [← hacc] at hev'
  cases hev'

theorem wotsSubmission_faithful : wotsSubmission.Faithful := by
  intro pk m σ
  rw [probTrue_eq_zero_iff]
  intro hmem
  rw [StateT.run', support_map] at hmem
  obtain ⟨⟨a, c⟩, hc, ha⟩ := hmem
  dsimp only at ha; subst ha
  have ⟨_, heval_all⟩ := mem_support_simulateQ_oracleImpl _ ∅ c true hc
  set O := oracleOfCache c
  have heval := heval_all O (oracleConsistent_oracleOfCache c)
  unfold OptimalOTS.RiscvHint.Submission.honestRun wotsSubmission at heval
  dsimp only at heval
  rw [evalWithOracle_bind] at heval
  obtain ⟨res, hres, hrest⟩ := heval
  rw [evalWithOracle_bind] at hres
  obtain ⟨view, hview, hmap⟩ := hres
  rw [evalWithOracle_bind] at hrest
  obtain ⟨accepted, hacc, hpure⟩ := hrest
  rw [evalWithOracle_pure, Set.mem_singleton_iff] at hpure
  have hneq : res ≠ some accepted := by simpa using hpure
  change accepted ∈ evalWithOracle O (wotsVerify pk m σ) at hacc
  rw [mem_eval_wotsVerify] at hacc
  -- `wotsExpand` is pure!
  have hview_eq : view = if σ.length = sigBits then expandValidSig σ
      else if σ.length < viewBits then σ else σ ++ [false] := by
    unfold wotsExpand at hview
    split_ifs at hview ⊢ <;> (rw [evalWithOracle_pure, Set.mem_singleton_iff] at hview; exact hview)
  have hcomp : wotsCompress view = σ := by
    apply wotsSubmission_expands pk m σ view
    unfold wotsSubmission; dsimp only
    unfold wotsExpand at hview ⊢
    split_ifs at hview ⊢ <;> (rw [evalWithOracle_pure, Set.mem_singleton_iff] at hview; simp [hview])
  -- `res` is `decision (mrun (ansO O) 0 1000 (loadView wotsImage pk m view))`
  rw [map_eq_bind_pure_comp, evalWithOracle_bind] at hmap
  obtain ⟨outcome, hout, hres_eq⟩ := hmap
  dsimp only [Function.comp] at hres_eq
  rw [evalWithOracle_pure, Set.mem_singleton_iff] at hres_eq
  dsimp only [OptimalOTS.RiscvHint.Submission.exec] at hout
  have hout' := mem_eval_execute O (wotsFuel pk m σ) 0 (loadView wotsImage pk m view) outcome hout
  obtain ⟨b, cyc, hall, _, hlen_t, hev⟩ := mrun_wots (ansO O) pk m view
  have h1000 := hall 1000 (by omega)
  have hout_eq : outcome = some (b, cyc) := by rw [hout', show wotsFuel pk m σ = 1000 from rfl, h1000]
  have hres_b : res = some b := by rw [hres_eq, hout_eq]; rfl
  rw [hres_b, hacc] at hneq
  apply hneq; congr 1
  by_cases hsig : σ.length = sigBits
  · have hvlen : view.length = viewBits := by
      rw [hview_eq, if_pos hsig]; exact length_expandValidSig hsig
    rw [hev O rfl hvlen, hcomp]
  · have hvlen : view.length ≠ viewBits := by
      rw [hview_eq, if_neg hsig]
      split_ifs with hlt
      · omega
      · simp; omega
    have hb_false : b = false := by
      cases hb : b
      · rfl
      · exact absurd (hlen_t hb) hvlen
    rw [hb_false]
    unfold evalWotsVerify
    rw [if_pos hsig]

end Submissions.UpperRiscvHint
