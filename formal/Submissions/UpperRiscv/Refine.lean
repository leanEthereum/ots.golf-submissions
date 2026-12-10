import Submissions.UpperRiscv.Program

/-!
# Exact refinement and cycle bound for the RV64IM verifier

Proves `verifier_implements` and `verifier_cycles_613`: for every `(pk, m, σ)`, running
`execute fuelBound (initialState verifierImage pk m σ)` executes the exact same oracle queries
and returns the exact same decision as `schemeVerify pk m σ`, in at most `613` cycles on every
accepting or rejecting path.
-/

open OracleSpec OracleComp

namespace Submissions.UpperRiscv

open OptimalOTS OptimalOTS.OracleAlgorithm OptimalOTS.Riscv RiscvZkvm.Rv64

/-! ## Local `@[simp]` helpers for `MachineState` -/

@[simp] private theorem pc_setPC (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl
@[simp] private theorem mem_setPC (s : MachineState) (v : Word) : (s.setPC v).mem = s.mem := rfl
@[simp] private theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl
@[simp] private theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl
@[simp] private theorem getReg_setReg_any (s : MachineState) (r₁ r₂ : Reg) (v : Word) :
    (s.setReg r₁ v).getReg r₂ = if r₂ = r₁ ∧ r₁ ≠ .x0 then v else s.getReg r₂ := by
  by_cases h1 : r₁ = .x0
  · subst h1; simp [MachineState.setReg]
  · by_cases h2 : r₂ = r₁
    · subst h2; simp [MachineState.getReg_setReg_eq h1, h1]
    · simp [MachineState.getReg_setReg_ne s r₁ r₂ v (Ne.symm h2), h2]

@[simp] private theorem se12_0 : signExtend12 0#12 = 0#64 := by decide
@[simp] private theorem se12_1 : signExtend12 1#12 = 1#64 := by decide
@[simp] private theorem se12_8 : signExtend12 8#12 = 8#64 := by decide
@[simp] private theorem se12_16 : signExtend12 16#12 = 16#64 := by decide
@[simp] private theorem se12_20 : signExtend12 20#12 = 20#64 := by decide
@[simp] private theorem se12_24 : signExtend12 24#12 = 24#64 := by decide
@[simp] private theorem se12_255 : signExtend12 255#12 = 255#64 := by decide
@[simp] private theorem code_execInstrBr (s : MachineState) (instr : Instr) :
    (execInstrBr s instr).code = s.code := by
  cases instr <;> simp [execInstrBr] <;> try split_ifs <;> rfl

@[simp] private theorem getReg_execInstrBr_bne (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE rs1 rs2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

@[simp] private theorem getReg_execInstrBr_beq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

@[simp] private theorem mem_execInstrBr_bne (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE rs1 rs2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

@[simp] private theorem mem_execInstrBr_beq (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem code_execInstrBr_eq {s : MachineState} {instr : Instr}
    (h : s.code = loadProgram codeBase verifierProg) :
    (execInstrBr s instr).code = loadProgram codeBase verifierProg :=
  (code_execInstrBr s instr).trans h

private theorem getReg_execInstrBr_ne {s : MachineState} {instr : Instr} {r : Reg}
    (h : match instr with
      | .ADDI rd _ _ | .ANDI rd _ _ | .SRLI rd _ _ | .SLLI rd _ _ | .SUB rd _ _
      | .ADD rd _ _ | .AND rd _ _ | .LUI rd _ | .LD rd _ _ | .JALR rd _ _ | .JAL rd _ => r ≠ rd
      | .BNE _ _ _ | .BEQ _ _ _ => True
      | _ => False) :
    (execInstrBr s instr).getReg r = s.getReg r := by
  cases instr <;> simp at h
  all_goals (simp [execInstrBr, h]; try split_ifs <;> rfl)

private theorem mem_execInstrBr_nonstore {s : MachineState} {instr : Instr}
    (h : match instr with
      | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _ | .SLLI _ _ _ | .SUB _ _ _
      | .ADD _ _ _ | .AND _ _ _ | .LUI _ _ | .LD _ _ _ | .JALR _ _ _ | .JAL _ _
      | .BNE _ _ _ | .BEQ _ _ _ => True
      | _ => False) :
    (execInstrBr s instr).mem = s.mem := by
  cases instr <;> simp at h
  all_goals (simp [execInstrBr]; try split_ifs <;> rfl)

/-! ## `RefinesBounded` combinator -/

/-- `oa` refines `spec` (same oracle queries and Bool outcome, no traps/fuel exhaustion) and every
completed run in its support uses at most `C` cycles. -/
def RefinesBounded (oa : OracleComp Spec Outcome) (spec : OracleComp Spec Bool) (C : ℕ) : Prop :=
  Option.map Prod.fst <$> oa = some <$> spec ∧
  ∀ b c, some (b, c) ∈ support oa → c ≤ C

theorem RefinesBounded.mono {oa spec} {C₁ C₂ : ℕ} (h : RefinesBounded oa spec C₁) (hle : C₁ ≤ C₂) :
    RefinesBounded oa spec C₂ :=
  ⟨h.1, fun b c hmem => (h.2 b c hmem).trans hle⟩

theorem RefinesBounded.congr_spec {oa} {spec₁ spec₂ : OracleComp Spec Bool} {C : ℕ}
    (h : RefinesBounded oa spec₁ C) (heq : spec₁ = spec₂) : RefinesBounded oa spec₂ C :=
  heq ▸ h

theorem RefinesBounded.pure_some (b : Bool) (c : ℕ) :
    RefinesBounded (pure (some (b, c))) (pure b) c := by
  refine ⟨by simp, fun b' c' h => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
  omega

theorem RefinesBounded.addCycles_map {oa spec} {k C : ℕ} (h : RefinesBounded oa spec C) :
    RefinesBounded (addCycles k <$> oa) spec (k + C) := by
  constructor
  · have hcomp : (fun a => Option.map Prod.fst (addCycles k a)) = Option.map Prod.fst := by
      funext x; cases x <;> rfl
    rw [Functor.map_map, hcomp, h.1]
  · intro b c hmem
    rw [support_map] at hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    cases x with
    | none => simp [addCycles] at hfx
    | some p =>
      simp only [addCycles, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfx
      obtain ⟨rfl, rfl⟩ := hfx
      exact Nat.add_le_add_left (h.2 p.1 p.2 hx) k

theorem RefinesBounded.bind_cont {α : Type} (ma : OracleComp Spec α)
    (f : α → OracleComp Spec Outcome) (g : α → OracleComp Spec Bool) (C : ℕ)
    (h : ∀ x, RefinesBounded (f x) (g x) C) :
    RefinesBounded (ma >>= f) (ma >>= g) C := by
  constructor
  · rw [map_bind, map_bind]
    congr 1; funext x; exact (h x).1
  · intro b c hmem
    rw [support_bind] at hmem
    obtain ⟨x, _, hfx⟩ := Set.mem_iUnion₂.1 hmem
    exact (h x).2 b c hfx

/-! ## Basic instruction-step lemmas -/

def pcAt (i : ℕ) : Word := codeBase + BitVec.ofNat 64 (4 * i)

theorem pcAt_add_4 (i : ℕ) : pcAt i + 4#64 = pcAt (i + 1) := by
  unfold pcAt
  apply BitVec.eq_of_toNat_eq
  simp [codeBase, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem verifierProg_fetch {i : ℕ} (hi : i < 86) :
    loadProgram codeBase verifierProg (pcAt i) = verifierProg[i]? :=
  loadProgram_programAt (base := codeBase) (prog := verifierProg)
    (by rw [verifierProg_length]; decide) i (by rw [verifierProg_length]; exact hi)

theorem execute_step_non_ecall {fuel : ℕ} {s next : MachineState} {i : ℕ} {instr : Instr}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some instr)
    (hne : instr ≠ .ECALL) (hstep : step s = some next) :
    execute (fuel + 1) s = addCycles 1 <$> execute fuel next := by
  conv_lhs => unfold execute
  rw [hcode, hpc, verifierProg_fetch hi, hinstr]
  dsimp only
  have hadm : admittedInstruction instr = true := by
    have hmem : instr ∈ verifierProg := List.mem_of_getElem? hinstr
    exact verifierImage_valid.2.2 instr hmem
  rw [hadm]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases instr <;> first | exact absurd rfl hne | (simp only [hstep])

/-- Non-memory, non-system instruction step (ALU, shifts, branches, jumps, LUI). -/
def isSimpleInstr : Instr → Bool
  | .LD _ _ _ | .SD _ _ _ | .LW _ _ _ | .LWU _ _ _ | .SW _ _ _
  | .LB _ _ _ | .LBU _ _ _ | .LH _ _ _ | .LHU _ _ _ | .SB _ _ _ | .SH _ _ _
  | .CSRS _ _ | .EBREAK | .ECALL => false
  | _ => true

theorem execute_step_simple {fuel : ℕ} {s : MachineState} {i : ℕ} {instr : Instr}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some instr)
    (hsimple : isSimpleInstr instr = true) :
    execute (fuel + 1) s = addCycles 1 <$> execute fuel (execInstrBr s instr) := by
  have hne : instr ≠ .ECALL := by cases instr <;> simp [isSimpleInstr] at hsimple ⊢
  have hstep : step s = some (execInstrBr s instr) := by
    unfold step
    rw [hcode, hpc, verifierProg_fetch hi, hinstr]
    cases instr <;> simp [isSimpleInstr] at hsimple ⊢
  exact execute_step_non_ecall hcode hpc hi hinstr hne hstep

theorem execute_step_ld {fuel : ℕ} {s : MachineState} {i : ℕ} {rd rs1 : Reg} {imm : BitVec 12}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some (.LD rd rs1 imm))
    (hval : isValidDwordAccess (s.getReg rs1 + signExtend12 imm) = true) :
    execute (fuel + 1) s = addCycles 1 <$> execute fuel (execInstrBr s (.LD rd rs1 imm)) := by
  have hstep : step s = some (execInstrBr s (.LD rd rs1 imm)) := by
    unfold step
    rw [hcode, hpc, verifierProg_fetch hi, hinstr]
    dsimp only
    rw [hval]
    rfl
  exact execute_step_non_ecall hcode hpc hi hinstr (fun h => by cases h) hstep

theorem execute_halt_false {fuel : ℕ} {s : MachineState} {i : ℕ}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some .ECALL)
    (ht0 : s.getReg .x5 = 0#64) (ha0 : s.getReg .x10 = 0#64) :
    execute (fuel + 1) s = pure (some (false, 1)) := by
  conv_lhs => unfold execute
  rw [hcode, hpc, verifierProg_fetch hi, hinstr]
  simp [admittedInstruction, ht0, ha0]

theorem execute_halt_true {fuel : ℕ} {s : MachineState} {i : ℕ}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some .ECALL)
    (ht0 : s.getReg .x5 = 0#64) (ha0 : s.getReg .x10 = 1#64) :
    execute (fuel + 1) s = pure (some (true, 1)) := by
  conv_lhs => unfold execute
  rw [hcode, hpc, verifierProg_fetch hi, hinstr]
  simp [admittedInstruction, ht0, ha0]

theorem execute_hash {fuel : ℕ} {s : MachineState} {i : ℕ} {n : ℕ} {v : BitVec n}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt i) (hi : i < 86) (hinstr : verifierProg[i]? = some .ECALL)
    (ht0 : s.getReg .x5 = 1#64)
    (hvalid : hashArgumentsValid s = true)
    (hinp : hashInput s = ⟨n, v⟩) :
    execute (fuel + 1) s =
      (do
        let answer ← OptimalOTS.hash v
        addCycles (blockCost n) <$> execute fuel (writeHash s answer)) := by
  conv_lhs => unfold execute
  rw [hcode, hpc, verifierProg_fetch hi, hinstr]
  dsimp only
  simp only [admittedInstruction, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ht0, hashCall, hvalid]
  have h10 : ¬ ((1#64 : Word) = 0) := by decide
  have h11 : (1#64 : Word) = 1 := by decide
  rw [if_neg h10, if_pos h11, hinp]

theorem map_addCycles_comp {k₁ k₂ : ℕ} (oa : OracleComp Spec Outcome) :
    addCycles k₁ <$> (addCycles k₂ <$> oa) = addCycles (k₁ + k₂) <$> oa := by
  rw [Functor.map_map]
  congr 1; funext x; cases x with
  | none => rfl
  | some p => simp [addCycles, Nat.add_assoc]

/-! ## Concrete validity checks -/

private theorem valid_dword_data0 : isValidDwordAccess (dataBase + signExtend12 0#12) = true := by decide
private theorem valid_dword_data8 : isValidDwordAccess (dataBase + signExtend12 8#12) = true := by decide
private theorem valid_dword_data16 : isValidDwordAccess (dataBase + signExtend12 16#12) = true := by decide
private theorem valid_dword_idx0 : isValidDwordAccess (dataBase + signExtend12 0x40#12) = true := by decide
private theorem valid_dword_idx8 : isValidDwordAccess (dataBase + signExtend12 0x48#12) = true := by decide
private theorem valid_dword_pk0 : isValidDwordAccess (publicKeyBase + signExtend12 0#12) = true := by decide
private theorem valid_dword_pk8 : isValidDwordAccess (publicKeyBase + signExtend12 8#12) = true := by decide

private theorem valid_hash_enc :
    (isValidOutputRange messageBase ((384 + 7) / 8) &&
     isValidDwordAccess idxBufAddr && isValidDwordAccess (idxBufAddr + 8) &&
     isValidDwordAccess (idxBufAddr + 16) && isValidDwordAccess (idxBufAddr + 24)) = true := by
  decide

private theorem valid_hash_root :
    (isValidOutputRange rootBufAddr ((6144 + 7) / 8) &&
     isValidDwordAccess idxBufAddr && isValidDwordAccess (idxBufAddr + 8) &&
     isValidDwordAccess (idxBufAddr + 16) && isValidDwordAccess (idxBufAddr + 24)) = true := by
  decide

private theorem valid_hash_chain0 :
    ∀ k < 32,
      let sigP := sigWordsBase + BitVec.ofNat 64 (20 * k)
      let rootP := rootBufAddr + BitVec.ofNat 64 (24 * k)
      (isValidOutputRange sigP ((160 + 7) / 8) &&
       isValidDwordAccess rootP && isValidDwordAccess (rootP + 8) &&
       isValidDwordAccess (rootP + 16) && isValidDwordAccess (rootP + 24)) = true := by
  decide

private theorem valid_hash_chain_inplace :
    ∀ k < 32,
      let rootP := rootBufAddr + BitVec.ofNat 64 (24 * k)
      (isValidOutputRange rootP ((160 + 7) / 8) &&
       isValidDwordAccess rootP && isValidDwordAccess (rootP + 8) &&
       isValidDwordAccess (rootP + 16) && isValidDwordAccess (rootP + 24)) = true := by
  decide

/-! ## Initial-state memory facts -/

private theorem bytesOfBits_take_len (σ : List Bool) :
    (bytesOfBits (σ.take maxSignatureBits)).length ≤ 688 := by
  unfold bytesOfBits
  have hle : (σ.take maxSignatureBits).length ≤ 5504 := by
    rw [List.length_take]; simp [maxSignatureBits]
  simp only [List.length_map, List.length_range]
  omega

private theorem initialState_code (pk : PublicKey) (m : Message) (σ : List Bool) :
    (initialState verifierImage pk m σ).code = loadProgram codeBase verifierProg := by
  have hcode_wb : ∀ (s : MachineState) (base : Word) (bs : List Byte),
      (s.writeBytesAsWords base bs).code = s.code := by
    intro s base bs
    have haux : ∀ (n : ℕ) (s : MachineState) (base : Word) (bs : List Byte),
        bs.length ≤ n → (s.writeBytesAsWords base bs).code = s.code := by
      intro n
      induction n with
      | zero =>
        intro s base bs hlen
        cases bs with
        | nil => unfold MachineState.writeBytesAsWords; rfl
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro s base bs hlen
        cases bs with
        | nil => unfold MachineState.writeBytesAsWords; rfl
        | cons b bs' =>
          unfold MachineState.writeBytesAsWords; dsimp only
          rw [ih _ _ _ (by simp at hlen ⊢; omega), MachineState.code_setMem]
    exact haux bs.length s base bs le_rfl
  unfold initialState verifierImage
  dsimp only
  simp only [MachineState.code_setReg]
  rw [hcode_wb, hcode_wb, hcode_wb, hcode_wb]

private theorem data_mem_initial (pk : PublicKey) (m : Message) (σ : List Bool) :
    let s := initialState verifierImage pk m σ
    s.getMem dataBase = 5248#64 ∧
    s.getMem (dataBase + 8#64) = 0x0F0F0F0F0F0F0F0F#64 ∧
    s.getMem (dataBase + 16#64) = 6144#64 := by
  unfold initialState
  dsimp only
  simp only [MachineState.getMem_setReg]
  have hsig_len : (bytesOfBits (σ.take maxSignatureBits)).length ≤ 688 := bytesOfBits_take_len σ
  have hmsg_len : (bytesOfVector m).length = 32 := by simp [bytesOfVector, msgBits]
  have hpk_len : (bytesOfVector pk).length = 16 := by simp [bytesOfVector, pkBits]
  have hout : ∀ a : Word, a.toNat < 0x400000 →
      ((((({ regs := fun _ => 0, mem := fun _ => 0,
             code := loadProgram codeBase verifierImage.code, pc := codeBase } : MachineState).writeBytesAsWords
            dataBase verifierImage.data).writeBytesAsWords
          publicKeyBase (bytesOfVector pk)).writeBytesAsWords
        messageBase (bytesOfVector m)).writeBytesAsWords
      signatureBase (bytesOfBits (σ.take maxSignatureBits))).getMem a =
      (({ regs := fun _ => 0, mem := fun _ => 0,
          code := loadProgram codeBase verifierImage.code, pc := codeBase } : MachineState).writeBytesAsWords
        dataBase verifierImage.data).getMem a := by
    intro a ha
    rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [signatureBase]; omega) (Or.inl (by simp [signatureBase]; omega))]
    rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [messageBase, hmsg_len]) (Or.inl (by simp [messageBase]; omega))]
    rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [publicKeyBase, hpk_len]) (Or.inl (by simp [publicKeyBase]; omega))]
  rw [hout dataBase (by decide), hout (dataBase + 8#64) (by decide), hout (dataBase + 16#64) (by decide)]
  unfold verifierImage verifierData
  dsimp only
  let sBase : MachineState := { regs := fun _ => 0, mem := fun _ => 0, code := loadProgram codeBase verifierProg, pc := codeBase }
  have hlen : (bytesOfVector (5248#64) ++ bytesOfVector (0x0F0F0F0F0F0F0F0F#64) ++
      bytesOfVector (6144#64)).length = 24 := by decide
  have h0 := getMem_writeBytesAsWords_eq sBase dataBase
    (bytesOfVector (5248#64) ++ bytesOfVector (0x0F0F0F0F0F0F0F0F#64) ++ bytesOfVector (6144#64))
    0 (by rw [hlen]; omega) (by rw [hlen]; decide)
  have h1 := getMem_writeBytesAsWords_eq sBase dataBase
    (bytesOfVector (5248#64) ++ bytesOfVector (0x0F0F0F0F0F0F0F0F#64) ++ bytesOfVector (6144#64))
    1 (by rw [hlen]; omega) (by rw [hlen]; decide)
  have h2 := getMem_writeBytesAsWords_eq sBase dataBase
    (bytesOfVector (5248#64) ++ bytesOfVector (0x0F0F0F0F0F0F0F0F#64) ++ bytesOfVector (6144#64))
    2 (by rw [hlen]; omega) (by rw [hlen]; decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [h0, h1, h2]
  refine ⟨by decide, by decide, by decide⟩

private theorem pk_mem_initial (pk : PublicKey) (m : Message) (σ : List Bool) :
    let s := initialState verifierImage pk m σ
    s.getMem publicKeyBase = pk.extractLsb' 0 64 ∧
    s.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
  unfold initialState
  dsimp only
  simp only [MachineState.getMem_setReg]
  have hsig_len : (bytesOfBits (σ.take maxSignatureBits)).length ≤ 688 := bytesOfBits_take_len σ
  have hmsg_len : (bytesOfVector m).length = 32 := by simp [bytesOfVector, msgBits]
  have hpk_len : (bytesOfVector pk).length = 16 := by simp [bytesOfVector, pkBits]
  have hout : ∀ a : Word, a.toNat < 0x400010 →
      ((((({ regs := fun _ => 0, mem := fun _ => 0,
             code := loadProgram codeBase verifierImage.code, pc := codeBase } : MachineState).writeBytesAsWords
            dataBase verifierImage.data).writeBytesAsWords
          publicKeyBase (bytesOfVector pk)).writeBytesAsWords
        messageBase (bytesOfVector m)).writeBytesAsWords
      signatureBase (bytesOfBits (σ.take maxSignatureBits))).getMem a =
      ((({ regs := fun _ => 0, mem := fun _ => 0,
           code := loadProgram codeBase verifierImage.code, pc := codeBase } : MachineState).writeBytesAsWords
          dataBase verifierImage.data).writeBytesAsWords
        publicKeyBase (bytesOfVector pk)).getMem a := by
    intro a ha
    rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [signatureBase]; omega) (Or.inl (by simp [signatureBase]; omega))]
    rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [messageBase, hmsg_len]) (Or.inl (by simp [messageBase]; omega))]
  rw [hout publicKeyBase (by decide), hout (publicKeyBase + 8#64) (by decide)]
  let sData : MachineState := ({ regs := fun _ => 0, mem := fun _ => 0, code := loadProgram codeBase verifierImage.code, pc := codeBase } : MachineState).writeBytesAsWords dataBase verifierImage.data
  have h0 := getMem_writeBytesAsWords_eq sData publicKeyBase (bytesOfVector pk) 0
    (by rw [hpk_len]; omega) (by rw [hpk_len]; decide)
  have h1 := getMem_writeBytesAsWords_eq sData publicKeyBase (bytesOfVector pk) 1
    (by rw [hpk_len]; omega) (by rw [hpk_len]; decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [h0, h1]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_bytesToWordLE _ hi, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    unfold bytesOfVector
    rw [List.getElem?_map, List.getElem?_range (by simp [pkBits]; omega), Option.map_some, Option.getD_some,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega : i % 8 < 8), decide_eq_true hi, Bool.true_and, Bool.true_and]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_bytesToWordLE _ hi, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    unfold bytesOfVector
    rw [List.getElem?_map, List.getElem?_range (by simp [pkBits]; omega), Option.map_some, Option.getD_some,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega : i % 8 < 8), decide_eq_true hi, Bool.true_and, Bool.true_and]
    congr 1; omega

private theorem msg_bits_initial (pk : PublicKey) (m : Message) (σ : List Bool)
    {i : ℕ} (hi : i < 256) :
    readBit (initialState verifierImage pk m σ) messageBase i = m.getLsbD i := by
  have halign : messageBase.toNat % 8 = 0 := by decide
  rw [readBit_aligned halign (by simp [messageBase]; omega)]
  unfold initialState; dsimp only; simp only [MachineState.getMem_setReg]
  have hsig_len : (bytesOfBits (σ.take maxSignatureBits)).length ≤ 688 := bytesOfBits_take_len σ
  have hmsg_len : (bytesOfVector m).length = 32 := by simp [bytesOfVector, msgBits]
  have ha_lt : (messageBase + BitVec.ofNat 64 (8 * (i / 64))).toNat < signatureBase.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp [messageBase, signatureBase]; omega
  rw [getMem_writeBytesAsWords_outside _ _ _ _ (by simp [signatureBase]; omega) (Or.inl ha_lt)]
  rw [getMem_writeBytesAsWords_eq _ messageBase (bytesOfVector m) (i / 64)
    (by rw [hmsg_len]; omega) (by rw [hmsg_len]; decide)]
  rw [getLsbD_bytesToWordLE _ (by omega : i % 64 < 64),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  unfold bytesOfVector
  rw [List.getElem?_map, List.getElem?_range (by simp [msgBits]; omega), Option.map_some, Option.getD_some,
    BitVec.getLsbD_extractLsb', decide_eq_true (by omega : i % 64 % 8 < 8), Bool.true_and]
  congr 1; omega

private theorem sig_bits_initial (pk : PublicKey) (m : Message) (σ : List Bool)
    (hlen : σ.length = sigBits) {i : ℕ} (hi : i < sigBits) :
    readBit (initialState verifierImage pk m σ) signatureBase i = σ.getD i false := by
  have halign : signatureBase.toNat % 8 = 0 := by decide
  rw [readBit_aligned halign (by simp [signatureBase, sigBits] at hi ⊢; omega)]
  unfold initialState; dsimp only; simp only [MachineState.getMem_setReg]
  have htake : σ.take maxSignatureBits = σ := List.take_of_length_le (by rw [hlen, sigBits, maxSignatureBits]; omega)
  rw [htake]
  have hblen : (bytesOfBits σ).length = 656 := by
    simp [bytesOfBits, hlen, sigBits]
  rw [getMem_writeBytesAsWords_eq _ signatureBase (bytesOfBits σ) (i / 64)
    (by rw [hblen]; simp [sigBits] at hi; omega) (by rw [hblen]; decide)]
  rw [getLsbD_bytesToWordLE _ (by omega : i % 64 < 64),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rw [getLsbD_bytesOfBits σ (8 * (i / 64) + i % 64 / 8) (i % 64 % 8)
    (by rw [hlen]; simp [sigBits] at hi ⊢; omega) (by omega)]
  have hidx : (8 * (i / 64) + i % 64 / 8) * 8 + i % 64 % 8 = i := by omega
  rw [hidx, List.getD_eq_getElem?_getD]

private theorem enc_bits_initial (pk : PublicKey) (m : Message) (σ : List Bool)
    (hlen : σ.length = sigBits) {i : ℕ} (hi : i < 384) :
    readBit (initialState verifierImage pk m σ) messageBase i =
      (ofBits 128 (σ.take 128) ++ m).getLsbD i := by
  rw [BitVec.getLsbD_append]
  have hm : msgBits = 256 := rfl
  by_cases hi256 : i < 256
  · have hi' : i < msgBits := by rw [hm]; exact hi256
    rw [if_pos hi']
    exact msg_bits_initial pk m σ hi256
  · have hi' : ¬ i < msgBits := by rw [hm]; exact hi256
    rw [if_neg hi']
    have hshift : messageBase + BitVec.ofNat 64 32 = signatureBase := by decide
    have hrb : readBit (initialState verifierImage pk m σ) messageBase i =
        readBit (initialState verifierImage pk m σ) signatureBase (i - 256) := by
      have := readBit_shift_bytes (initialState verifierImage pk m σ) messageBase 32 (i - 256)
      rw [hshift, show 8 * 32 + (i - 256) = i by omega] at this
      exact this.symm
    rw [hrb, sig_bits_initial pk m σ hlen (by simp [sigBits]; omega),
      getLsbD_ofBits 128 _ (by rw [hm]; omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by rw [hm]; omega), hm]

private theorem sig_word_bits (s : MachineState) (σ : List Bool)
    (hsig : ∀ i < sigBits, readBit s signatureBase i = σ.getD i false)
    (k : ℕ) (hk : k < 32) {i : ℕ} (hi : i < 160) :
    readBit s (sigWordsBase + BitVec.ofNat 64 (20 * k)) i =
      (ofBits 160 ((σ.drop (128 + 160 * k)).take 160)).getLsbD i := by
  have haddr : sigWordsBase + BitVec.ofNat 64 (20 * k) =
      signatureBase + BitVec.ofNat 64 (16 + 20 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [sigWordsBase, signatureBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr, readBit_shift_bytes, hsig (8 * (16 + 20 * k) + i) (by simp [sigBits]; omega),
    getLsbD_ofBits 160 _ hi]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi, List.getElem?_drop]
  congr 2; omega

/-! ## Reject stub `[83..85]` -/

private theorem exec_reject {fuel : ℕ} {s : MachineState}
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt 83) (hfuel : 3 ≤ fuel) :
    execute fuel s = pure (some (false, 3)) := by
  obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 3 := ⟨fuel - 3, by omega⟩
  have h83 := execute_step_simple (fuel := f1 + 2) hcode hpc (by omega)
    (by decide : verifierProg[83]? = some (.ADDI .x5 .x0 0#12)) (by decide)
  rw [h83]
  set s1 := execInstrBr s (.ADDI .x5 .x0 0#12)
  have hc1 : s1.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hcode
  have hp1 : s1.pc = pcAt 84 := by simp [s1, execInstrBr, hpc, pcAt_add_4]
  have h84 := execute_step_simple (fuel := f1 + 1) hc1 hp1 (by omega)
    (by decide : verifierProg[84]? = some (.ADDI .x10 .x0 0#12)) (by decide)
  rw [h84]
  set s2 := execInstrBr s1 (.ADDI .x10 .x0 0#12)
  have hc2 : s2.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc1
  have hp2 : s2.pc = pcAt 85 := by simp [s2, execInstrBr, hp1, pcAt_add_4]
  have ht0 : s2.getReg .x5 = 0#64 := by simp [s2, s1, execInstrBr]
  have ha0 : s2.getReg .x10 = 0#64 := by simp [s2, execInstrBr]
  rw [execute_halt_false (fuel := f1) hc2 hp2 (by omega)
    (by decide : verifierProg[85]? = some .ECALL) ht0 ha0]
  simp [addCycles]

/-! ## `chainTail` and the 15-ECALL sled `[46..60]` -/

/-- Run `n` additional 160-bit chain hashes starting from the 256-bit output `h`. -/
def chainTail : ℕ → BitVec hashBits → OracleComp Spec (BitVec hashBits)
  | 0, h => pure h
  | n + 1, h => do
    let h' ← OptimalOTS.hash (h.setWidth 160)
    chainTail n h'

theorem chainEval_bind (n : ℕ) (x : BitVec 160) (k : BitVec hashBits → OracleComp Spec Bool) :
    (chainEval n x >>= k) = (OptimalOTS.hash x >>= fun ans0 => chainTail n ans0 >>= k) := by
  induction n generalizing x with
  | zero =>
    change (OptimalOTS.hash x >>= k) = (OptimalOTS.hash x >>= fun ans0 => pure ans0 >>= k)
    simp only [pure_bind]
  | succ n ih =>
    have h1 : (chainEval (n + 1) x >>= k) =
        ((OptimalOTS.hash x >>= fun h => chainEval n (h.setWidth 160)) >>= fun y : BitVec 256 => k y) := rfl
    exact h1.trans ((bind_assoc _ _ _).trans (by
      congr 1; funext ans0
      exact (ih (ans0.setWidth 160)).trans (bind_assoc _ _ _).symm))

/-- Write a 256-bit hash answer at `addr` (without modifying `pc` or registers). -/
def memWriteHash (s : MachineState) (addr : Word) (ans : BitVec hashBits) : MachineState :=
  s.writeWords addr
    [ans.extractLsb' 0 64, ans.extractLsb' 64 64,
     ans.extractLsb' 128 64, ans.extractLsb' 192 64]

private theorem rootBufAddr_add_toNat (k : ℕ) (hk : k < 32) :
    (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat = 0x200100 + 24 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hr : rootBufAddr.toNat = 0x200100 := rfl
  rw [hr, Nat.mod_eq_of_lt (by omega : 24 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem writeHash_eq (s : MachineState) (ans : BitVec hashBits) :
    writeHash s ans = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) := rfl

private theorem memWriteHash_regs (s : MachineState) (addr : Word) (ans : BitVec hashBits) (r : Reg) :
    (memWriteHash s addr ans).getReg r = s.getReg r := by
  unfold memWriteHash MachineState.writeWords
  cases r <;> rfl

private theorem memWriteHash_code (s : MachineState) (addr : Word) (ans : BitVec hashBits) :
    (memWriteHash s addr ans).code = s.code := by
  unfold memWriteHash; exact MachineState.code_writeWords

private theorem memWriteHash_memWriteHash (s : MachineState) (addr : Word)
    (ans₁ ans₂ : BitVec hashBits) (hno : addr.toNat + 24 < 2 ^ 64) :
    (memWriteHash (memWriteHash s addr ans₁) addr ans₂).mem = (memWriteHash s addr ans₂).mem := by
  funext a
  have h1 := getMem_writeWords4 (memWriteHash s addr ans₁) addr
    (ans₂.extractLsb' 0 64) (ans₂.extractLsb' 64 64)
    (ans₂.extractLsb' 128 64) (ans₂.extractLsb' 192 64) hno
  have h2 := getMem_writeWords4 s addr
    (ans₂.extractLsb' 0 64) (ans₂.extractLsb' 64 64)
    (ans₂.extractLsb' 128 64) (ans₂.extractLsb' 192 64) hno
  have h0 := getMem_writeWords4 s addr
    (ans₁.extractLsb' 0 64) (ans₁.extractLsb' 64 64)
    (ans₁.extractLsb' 128 64) (ans₁.extractLsb' 192 64) hno
  change (memWriteHash (memWriteHash s addr ans₁) addr ans₂).getMem a = (memWriteHash s addr ans₂).getMem a
  unfold memWriteHash at *
  by_cases ha0 : a = addr
  · subst ha0; rw [h1.1, h2.1]
  by_cases ha1 : a = addr + 8#64
  · subst ha1; rw [h1.2.1, h2.2.1]
  by_cases ha2 : a = addr + 16#64
  · subst ha2; rw [h1.2.2.1, h2.2.2.1]
  by_cases ha3 : a = addr + 24#64
  · subst ha3; rw [h1.2.2.2.1, h2.2.2.2.1]
  rw [h1.2.2.2.2 a ha0 ha1 ha2 ha3, h2.2.2.2.2 a ha0 ha1 ha2 ha3, h0.2.2.2.2 a ha0 ha1 ha2 ha3]

private theorem exec_sled (k : ℕ) (hk : k < 32) :
    ∀ (d : ℕ) (hd : d ≤ 15) (h0 : BitVec hashBits) (s : MachineState) (fuel : ℕ),
      s.code = loadProgram codeBase verifierProg →
      s.pc = pcAt (61 - d) →
      s.getReg .x5 = 1#64 →
      s.getReg .x11 = 160#64 →
      s.getReg .x10 = rootBufAddr + BitVec.ofNat 64 (24 * k) →
      s.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) →
      (∀ i < 160, readBit s (rootBufAddr + BitVec.ofNat 64 (24 * k)) i = h0.getLsbD i) →
      d ≤ fuel →
      execute fuel s =
        chainTail d h0 >>= fun out =>
          addCycles d <$> execute (fuel - d)
            ((if d = 0 then s else memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).setPC (pcAt 61)) := by
  intro d
  induction d with
  | zero =>
    intro _ h0 s fuel _ hpc _ _ _ _ _ _
    simp only [Nat.sub_zero, chainTail, pure_bind, ↓reduceIte]
    have hspc : s.setPC (pcAt 61) = s := by cases s; simp [MachineState.setPC] at hpc ⊢; exact hpc.symm
    rw [hspc]
    have hadd0 : addCycles 0 = id := by funext x; cases x <;> simp [addCycles]
    rw [hadd0, id_map]
  | succ d ih =>
    intro hd h0 s fuel hcode hpc ht0 ha1 ha0 ha2 hmem hfuel
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have hidx_lt : 61 - (d + 1) < 86 := by omega
    have hfetch : verifierProg[61 - (d + 1)]? = some .ECALL := by
      have hi_ge : 46 ≤ 61 - (d + 1) := by omega
      have hi_lt : 61 - (d + 1) < 61 := by omega
      generalize 61 - (d + 1) = idx at hi_ge hi_lt
      interval_cases idx <;> decide
    have hval : hashArgumentsValid s = true := by
      unfold hashArgumentsValid
      rw [ha0, ha1, ha2]
      exact valid_hash_chain_inplace k hk
    have hinp : hashInput s = ⟨160, h0.setWidth 160⟩ := by
      refine hashInput_eq_of_readBit s (h0.setWidth 160) (by rw [ha1]; decide) ?_
      intro i hi
      rw [ha0, hmem i hi, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    rw [execute_hash hcode hpc hidx_lt hfetch ht0 hval hinp]
    have hbc : blockCost 160 = 1 := by simp [blockCost, blockBits]
    rw [hbc]
    simp only [chainTail, bind_assoc]
    congr 1; funext ans
    set s1 := writeHash s ans
    have hc1 : s1.code = loadProgram codeBase verifierProg := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl,
        MachineState.code_setPC, memWriteHash_code, hcode]
    have hp1 : s1.pc = pcAt (61 - d) := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl]
      simp only [MachineState.setPC, hpc, pcAt_add_4]
      congr 1; omega
    have ht0_1 : s1.getReg .x5 = 1#64 := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl,
        MachineState.getReg_setPC, memWriteHash_regs, ht0]
    have ha1_1 : s1.getReg .x11 = 160#64 := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl,
        MachineState.getReg_setPC, memWriteHash_regs, ha1]
    have ha0_1 : s1.getReg .x10 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl,
        MachineState.getReg_setPC, memWriteHash_regs, ha0]
    have ha2_1 : s1.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
      rw [show s1 = (memWriteHash s (s.getReg .x12) ans).setPC (s.pc + 4#64) from rfl,
        MachineState.getReg_setPC, memWriteHash_regs, ha2]
    have hk_nat := rootBufAddr_add_toNat k hk
    have halign : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 := by omega
    have hno : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 32 < 2 ^ 64 := by omega
    have hmem1 : ∀ i < 160, readBit s1 (rootBufAddr + BitVec.ofNat 64 (24 * k)) i = ans.getLsbD i := by
      intro i hi
      have := readBit_writeHash_eq s ans (by rw [ha2]; exact halign) (by rw [ha2]; exact hno) (i := i) (by omega)
      rwa [ha2] at this
    rw [ih (by omega) ans s1 f' hc1 hp1 ht0_1 ha1_1 ha0_1 ha2_1 hmem1 (by omega), map_bind]
    cases d with
    | zero =>
      simp only [chainTail, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [map_addCycles_comp]
      have hpc61 : ((memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans).setPC (s.pc + 4#64)).setPC (pcAt 61) =
          (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans).setPC (pcAt 61) := rfl
      simp only [s1, writeHash_eq, ha2, hpc61]
    | succ d' =>
      congr 1; funext out
      rw [map_addCycles_comp, show 1 + (d' + 1) = d' + 1 + 1 by omega,
        show f' + 1 - (d' + 1 + 1) = f' - (d' + 1) by omega]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hstate : (memWriteHash s1 (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).setPC (pcAt 61) =
          (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).setPC (pcAt 61) := by
        have hmem_eq : (memWriteHash s1 (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem =
            (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
          have hs1_mem : s1.mem = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans).mem := by
            simp [s1, writeHash_eq, ha2]
          have hmw : ∀ s' : MachineState, (memWriteHash s' (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem =
              (memWriteHash { s with mem := s'.mem } (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
            intro s'; rfl
          rw [hmw s1, hs1_mem]
          exact memWriteHash_memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans out (by omega)
        cases s
        simp only [s1, writeHash_eq, ha2, memWriteHash, MachineState.writeWords,
          MachineState.setPC, MachineState.setMem] at hmem_eq ⊢
        congr 1
      rw [hstate]

/-! ## Chain loop invariant and half-loop execution -/

/-- Memory + register invariant at `[39]` (and `[66]` when `rem = 0`) for chain `k`. -/
structure ChainStateInv (pk : PublicKey) (σ : List Bool) (w1 : Word) (half : Word)
    (tops : Fin 32 → BitVec 192) (k rem : ℕ) (curWord : Word) (s : MachineState) : Prop where
  code_eq : s.code = loadProgram codeBase verifierProg
  s0_eq : s.getReg .x8 = dataBase
  s1_eq : s.getReg .x9 = publicKeyBase
  t0_eq : s.getReg .x5 = 1#64
  a1_eq : s.getReg .x11 = 160#64
  s5_eq : s.getReg .x21 = pcAt 61
  s6_eq : s.getReg .x22 = sigWordsBase + BitVec.ofNat 64 (20 * k)
  a0_eq : s.getReg .x10 = sigWordsBase + BitVec.ofNat 64 (20 * k)
  a2_eq : s.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k)
  s7_eq : s.getReg .x23 = BitVec.ofNat 64 rem
  s3_eq : s.getReg .x19 = curWord
  s4_eq : s.getReg .x20 = w1
  s8_eq : s.getReg .x24 = half
  data16 : s.getMem (dataBase + 16#64) = 6144#64
  pk0 : s.getMem publicKeyBase = pk.extractLsb' 0 64
  pk8 : s.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64
  sig_bits : ∀ i < sigBits, readBit s signatureBase i = σ.getD i false
  root_bits : ∀ (j : Fin 32), j.val < k → ∀ i < 192,
    readBit s (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i = (tops j).getLsbD i

private theorem memWriteHash_preserves_outside (s : MachineState) (addr : Word)
    (ans : BitVec hashBits) (a : Word) (hno : addr.toNat + 24 < 2 ^ 64)
    (hout : a.toNat < addr.toNat ∨ addr.toNat + 32 ≤ a.toNat) :
    (memWriteHash s addr ans).getMem a = s.getMem a := by
  have h := getMem_writeWords4 s addr
    (ans.extractLsb' 0 64) (ans.extractLsb' 64 64)
    (ans.extractLsb' 128 64) (ans.extractLsb' 192 64) hno
  refine h.2.2.2.2 a ?_ ?_ ?_ ?_ <;> intro heq <;> subst heq
  · omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hout; simp at hout; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hout; simp at hout; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hout; simp at hout; omega

private theorem readBit_memWriteHash_root_old (s : MachineState) (k : ℕ) (hk : k < 32)
    (ans : BitVec hashBits) (j : Fin 32) (hj : j.val < k) {i : ℕ} (hi : i < 192) :
    readBit (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans)
      (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i =
    readBit s (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i := by
  have hj_nat := rootBufAddr_add_toNat j.val j.isLt
  have hk_nat := rootBufAddr_add_toNat k hk
  have halign : (rootBufAddr + BitVec.ofNat 64 (24 * j.val)).toNat % 8 = 0 := by omega
  have hno_j : (rootBufAddr + BitVec.ofNat 64 (24 * j.val)).toNat + i / 8 < 2 ^ 64 := by omega
  rw [readBit_aligned halign hno_j, readBit_aligned halign hno_j]
  have hno_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 24 < 2 ^ 64 := by omega
  have hlt : ((rootBufAddr + BitVec.ofNat 64 (24 * j.val)) + BitVec.ofNat 64 (8 * (i / 64))).toNat <
      (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat := by
    rw [hk_nat, BitVec.toNat_add, hj_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (i / 64) < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [memWriteHash_preserves_outside s _ ans _ hno_k (Or.inl hlt)]

private theorem readBit_memWriteHash_sig (s : MachineState) (k : ℕ) (hk : k < 32)
    (ans : BitVec hashBits) {i : ℕ} (hi : i < sigBits) :
    readBit (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans) signatureBase i =
    readBit s signatureBase i := by
  have halign : signatureBase.toNat % 8 = 0 := by decide
  have hs_nat : signatureBase.toNat = 0x400030 := rfl
  have hk_nat := rootBufAddr_add_toNat k hk
  have hi_lt : i < 5248 := hi
  have hno_s : signatureBase.toNat + i / 8 < 2 ^ 64 := by omega
  rw [readBit_aligned halign hno_s, readBit_aligned halign hno_s]
  have hno_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 24 < 2 ^ 64 := by omega
  have hge : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 32 ≤
      (signatureBase + BitVec.ofNat 64 (8 * (i / 64))).toNat := by
    rw [hk_nat, BitVec.toNat_add, hs_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (i / 64) < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [memWriteHash_preserves_outside s _ ans _ hno_k (Or.inr hge)]

private theorem readBit_memWriteHash_self (s : MachineState) (addr : Word) (ans : BitVec hashBits)
    (halign : addr.toNat % 8 = 0) (hno : addr.toNat + 32 < 2 ^ 64) {i : ℕ} (hi : i < 256) :
    readBit (memWriteHash s addr ans) addr i = ans.getLsbD i := by
  have h := readBit_writeHash_eq (s.setReg .x12 addr) ans
    (by rw [MachineState.getReg_setReg_eq (by decide)]; exact halign)
    (by rw [MachineState.getReg_setReg_eq (by decide)]; exact hno) hi
  rw [MachineState.getReg_setReg_eq (by decide)] at h
  have hmem : (writeHash (s.setReg .x12 addr) ans).mem = (memWriteHash s addr ans).mem := by
    simp [writeHash, memWriteHash, MachineState.getReg, MachineState.writeWords,
      MachineState.setMem, MachineState.setPC, MachineState.setReg]
  have hrb : ∀ s₁ s₂ : MachineState, s₁.mem = s₂.mem → readBit s₁ addr i = readBit s₂ addr i := by
    intro s₁ s₂ hm; simp [readBit, MachineState.getByte, MachineState.getMem, hm]
  rw [← hrb _ _ hmem]
  exact h

/-- State transition of `[61..65]` (`s61 -> sNext`): PC and `ChainStateInv` update. -/
private theorem chain_tail_state {pk : PublicKey} {σ : List Bool} {w1 half : Word}
    {tops : Fin 32 → BitVec 192} {k rem : ℕ} {curWord : Word}
    {s sSled s61 s62 s63 s64 s65 sNext : MachineState}
    {out : BitVec 256}
    (hk : k < 32) (hrem1 : 1 ≤ rem) (hrem16 : rem ≤ 16)
    (hinv : ChainStateInv pk σ w1 half tops k rem curWord s)
    (hcode_61 : s61.code = loadProgram codeBase verifierProg)
    (hpc_61 : s61.pc = pcAt 61)
    (hreg_61 : ∀ r, s61.getReg r = sSled.getReg r)
    (hsled_reg : ∀ r, r ≠ .x0 → r ≠ .x6 → r ≠ .x10 → r ≠ .x19 → sSled.getReg r = s.getReg r)
    (hs3_sled : sSled.getReg .x19 = curWord >>> 4)
    (hmem_61 : s61.mem = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem)
    (hs62 : s62 = execInstrBr s61 (.ADDI .x22 .x22 20#12))
    (hs63 : s63 = execInstrBr s62 (.ADDI .x12 .x12 24#12))
    (hs64 : s64 = execInstrBr s63 (.ADDI .x10 .x22 0#12))
    (hs65 : s65 = execInstrBr s64 (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1))))
    (hsNext : sNext = execInstrBr s65 (.BNE .x23 .x0 (BitVec.ofInt 13 (-104)))) :
    sNext.pc = (if rem - 1 ≠ 0 then pcAt 39 else pcAt 66) ∧
    ChainStateInv pk σ w1 half (Function.update tops ⟨k, hk⟩ (out.setWidth 192))
      (k + 1) (rem - 1) (curWord >>> 4) sNext := by
  have ht0_sled : sSled.getReg .x5 = 1#64 := by
    rw [hsled_reg .x5 (by decide) (by decide) (by decide) (by decide), hinv.t0_eq]
  have ha1_sled : sSled.getReg .x11 = 160#64 := by
    rw [hsled_reg .x11 (by decide) (by decide) (by decide) (by decide), hinv.a1_eq]
  have ha2_sled : sSled.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
    rw [hsled_reg .x12 (by decide) (by decide) (by decide) (by decide), hinv.a2_eq]
  have halign_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 := by
    rw [rootBufAddr_add_toNat k hk]; omega
  have hno_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 32 < 2 ^ 64 := by
    rw [rootBufAddr_add_toNat k hk]; omega
  have hc62 : s62.code = loadProgram codeBase verifierProg := by rw [hs62]; exact code_execInstrBr_eq hcode_61
  have hp62 : s62.pc = pcAt 62 := by rw [hs62]; simp [execInstrBr, hpc_61, pcAt_add_4]
  have hc63 : s63.code = loadProgram codeBase verifierProg := by rw [hs63]; exact code_execInstrBr_eq hc62
  have hp63 : s63.pc = pcAt 63 := by rw [hs63]; simp [execInstrBr, hp62, pcAt_add_4]
  have hc64 : s64.code = loadProgram codeBase verifierProg := by rw [hs64]; exact code_execInstrBr_eq hc63
  have hp64 : s64.pc = pcAt 64 := by rw [hs64]; simp [execInstrBr, hp63, pcAt_add_4]
  have hc65 : s65.code = loadProgram codeBase verifierProg := by rw [hs65]; exact code_execInstrBr_eq hc64
  have hp65 : s65.pc = pcAt 65 := by rw [hs65]; simp [execInstrBr, hp64, pcAt_add_4]
  have hmem_next : sNext.mem = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
    calc sNext.mem = s65.mem := by rw [hsNext]; exact mem_execInstrBr_bne ..
      _ = s64.mem := by rw [hs65]; exact mem_execInstrBr_nonstore trivial
      _ = s63.mem := by rw [hs64]; exact mem_execInstrBr_nonstore trivial
      _ = s62.mem := by rw [hs63]; exact mem_execInstrBr_nonstore trivial
      _ = s61.mem := by rw [hs62]; exact mem_execInstrBr_nonstore trivial
      _ = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := hmem_61
  have hreg_next : ∀ r, sNext.getReg r = s65.getReg r := fun r => by rw [hsNext]; exact getReg_execInstrBr_bne ..
  have hnext_reg : ∀ r, r ≠ .x22 → r ≠ .x12 → r ≠ .x10 → r ≠ .x23 →
      sNext.getReg r = sSled.getReg r := fun r h22 h12 h10 h23 => by
    calc sNext.getReg r = s65.getReg r := hreg_next r
      _ = s64.getReg r := by rw [hs65]; exact getReg_execInstrBr_ne h23
      _ = s63.getReg r := by rw [hs64]; exact getReg_execInstrBr_ne h10
      _ = s62.getReg r := by rw [hs63]; exact getReg_execInstrBr_ne h12
      _ = s61.getReg r := by rw [hs62]; exact getReg_execInstrBr_ne h22
      _ = sSled.getReg r := hreg_61 r
  have hs7_61 : s61.getReg .x23 = BitVec.ofNat 64 rem := by
    rw [hreg_61, hsled_reg .x23 (by decide) (by decide) (by decide) (by decide), hinv.s7_eq]
  have hs7_65 : s65.getReg .x23 = BitVec.ofNat 64 (rem - 1) := by
    have h64r : s64.getReg .x23 = BitVec.ofNat 64 rem := by
      rw [hs64, getReg_execInstrBr_ne (by decide), hs63, getReg_execInstrBr_ne (by decide),
          hs62, getReg_execInstrBr_ne (by decide), hs7_61]
    have h65r : s65.getReg .x23 = BitVec.ofNat 64 rem + signExtend12 (BitVec.ofInt 12 (-1)) := by
      rw [hs65]; simp [execInstrBr, h64r]
    rw [h65r]
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = 0xFFFFFFFFFFFFFFFF#64 := by decide
    rw [hse, BitVec.toNat_add, show (0xFFFFFFFFFFFFFFFF#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hpc_next : sNext.pc = if rem - 1 ≠ 0 then pcAt 39 else pcAt 66 := by
    rw [hsNext]
    simp only [execInstrBr, hs7_65, getReg_x0, hp65]
    by_cases hr : rem - 1 = 0
    · simp [hr, pcAt_add_4]
    · have hbv : BitVec.ofNat 64 (rem - 1) ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      have hne : (BitVec.ofNat 64 (rem - 1) != 0#64) = true := by simp [hbv]
      simp only [hne, hr, ne_eq, not_false_eq_true, ↓reduceIte, pc_setPC]
      decide
  have hgetMem_next : ∀ a, sNext.getMem a = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).getMem a :=
    fun a => by simp [MachineState.getMem, hmem_next]
  have hrb_next : ∀ base i, readBit sNext base i =
      readBit (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out) base i :=
    fun base i => by simp [readBit, MachineState.getByte, hgetMem_next]
  have hno_k' : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 24 < 2 ^ 64 := by
    rw [rootBufAddr_add_toNat k hk]; omega
  have h61_s6 : s61.getReg .x22 = sigWordsBase + BitVec.ofNat 64 (20 * k) := by
    rw [hreg_61, hsled_reg .x22 (by decide) (by decide) (by decide) (by decide), hinv.s6_eq]
  have h62_s6 : s62.getReg .x22 = sigWordsBase + BitVec.ofNat 64 (20 * (k + 1)) := by
    have h : s62.getReg .x22 = s61.getReg .x22 + signExtend12 20#12 := by rw [hs62]; simp [execInstrBr]
    rw [h, h61_s6, se12_20]
    apply BitVec.eq_of_toNat_eq
    simp [sigWordsBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h63_a2 : s63.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * (k + 1)) := by
    have h62_a2 : s62.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
      rw [hs62, getReg_execInstrBr_ne (by decide), hreg_61, ha2_sled]
    have h : s63.getReg .x12 = s62.getReg .x12 + signExtend12 24#12 := by rw [hs63]; simp [execInstrBr]
    rw [h, h62_a2, se12_24]
    apply BitVec.eq_of_toNat_eq
    simp [rootBufAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨hpc_next,
    { code_eq := by rw [hsNext]; exact code_execInstrBr_eq hc65
    , s0_eq := by
        rw [hnext_reg .x8 (by decide) (by decide) (by decide) (by decide),
            hsled_reg .x8 (by decide) (by decide) (by decide) (by decide), hinv.s0_eq]
    , s1_eq := by
        rw [hnext_reg .x9 (by decide) (by decide) (by decide) (by decide),
            hsled_reg .x9 (by decide) (by decide) (by decide) (by decide), hinv.s1_eq]
    , t0_eq := by
        rw [hnext_reg .x5 (by decide) (by decide) (by decide) (by decide), ht0_sled]
    , a1_eq := by
        rw [hnext_reg .x11 (by decide) (by decide) (by decide) (by decide), ha1_sled]
    , s5_eq := by
        rw [hnext_reg .x21 (by decide) (by decide) (by decide) (by decide),
            hsled_reg .x21 (by decide) (by decide) (by decide) (by decide), hinv.s5_eq]
    , s6_eq := by
        rw [hreg_next, hs65, getReg_execInstrBr_ne (by decide),
            hs64, getReg_execInstrBr_ne (by decide),
            hs63, getReg_execInstrBr_ne (by decide), h62_s6]
    , a0_eq := by
        have h63_s6 : s63.getReg .x22 = sigWordsBase + BitVec.ofNat 64 (20 * (k + 1)) := by
          rw [hs63, getReg_execInstrBr_ne (by decide), h62_s6]
        have h64_a0 : s64.getReg .x10 = sigWordsBase + BitVec.ofNat 64 (20 * (k + 1)) := by
          rw [hs64]; simp [execInstrBr, h63_s6]
        rw [hreg_next, hs65, getReg_execInstrBr_ne (by decide), h64_a0]
    , a2_eq := by
        rw [hreg_next, hs65, getReg_execInstrBr_ne (by decide),
            hs64, getReg_execInstrBr_ne (by decide), h63_a2]
    , s7_eq := by rw [hreg_next, hs7_65]
    , s3_eq := by
        rw [hnext_reg .x19 (by decide) (by decide) (by decide) (by decide), hs3_sled]
    , s4_eq := by
        rw [hnext_reg .x20 (by decide) (by decide) (by decide) (by decide),
            hsled_reg .x20 (by decide) (by decide) (by decide) (by decide), hinv.s4_eq]
    , s8_eq := by
        rw [hnext_reg .x24 (by decide) (by decide) (by decide) (by decide),
            hsled_reg .x24 (by decide) (by decide) (by decide) (by decide), hinv.s8_eq]
    , data16 := by
        rw [hgetMem_next, memWriteHash_preserves_outside s _ out _ hno_k'
          (Or.inl (by rw [rootBufAddr_add_toNat k hk]; simp [dataBase]; omega))]
        exact hinv.data16
    , pk0 := by
        rw [hgetMem_next, memWriteHash_preserves_outside s _ out _ hno_k'
          (Or.inr (by rw [rootBufAddr_add_toNat k hk]; simp [publicKeyBase]; omega))]
        exact hinv.pk0
    , pk8 := by
        rw [hgetMem_next, memWriteHash_preserves_outside s _ out _ hno_k'
          (Or.inr (by rw [rootBufAddr_add_toNat k hk]; simp [publicKeyBase]; omega))]
        exact hinv.pk8
    , sig_bits := fun i hi => by
        rw [hrb_next, readBit_memWriteHash_sig s k hk out hi]
        exact hinv.sig_bits i hi
    , root_bits := fun j hj i hi => by
        rw [hrb_next]
        by_cases hjk : j.val = k
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hjeq
          rw [Function.update_self, readBit_memWriteHash_self s _ out halign_k hno_k (by omega),
            BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
          rfl
        · have hlt : j.val < k := by omega
          have hjne : j ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Fin.val h)
          rw [Function.update_of_ne hjne, readBit_memWriteHash_root_old s k hk out j hlt hi]
          exact hinv.root_bits j hlt i hi }⟩

/-- Execute the loop tail `[61..65]` after the sled finishes for chain `k`. -/
private theorem exec_chain_tail {pk : PublicKey} {σ : List Bool} {w1 half : Word}
    {tops : Fin 32 → BitVec 192} {k rem : ℕ} {curWord : Word} {s sSled s61 : MachineState}
    {out : BitVec 256} {f6 d : ℕ}
    {specCont : BitVec 256 → OracleComp Spec Bool} {Ccont : ℕ}
    (hk : k < 32) (hrem1 : 1 ≤ rem) (hrem16 : rem ≤ 16)
    (hinv : ChainStateInv pk σ w1 half tops k rem curWord s)
    (hf6 : 5 + d ≤ f6)
    (hcode_61 : s61.code = loadProgram codeBase verifierProg)
    (hpc_61 : s61.pc = pcAt 61)
    (hreg_61 : ∀ r, s61.getReg r = sSled.getReg r)
    (hsled_reg : ∀ r, r ≠ .x0 → r ≠ .x6 → r ≠ .x10 → r ≠ .x19 → sSled.getReg r = s.getReg r)
    (hs3_sled : sSled.getReg .x19 = curWord >>> 4)
    (hmem_61 : s61.mem = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem)
    (hcont : ∀ (s' : MachineState),
      s'.pc = (if rem - 1 ≠ 0 then pcAt 39 else pcAt 66) →
      ChainStateInv pk σ w1 half (Function.update tops ⟨k, hk⟩ (out.setWidth 192))
        (k + 1) (rem - 1) (curWord >>> 4) s' →
      RefinesBounded (execute (f6 - d - 5) s') (specCont out) Ccont) :
    RefinesBounded (execute (f6 - d) s61) (specCont out) (5 + Ccont) := by
  obtain ⟨f5, hf5⟩ : ∃ f5, f6 - d = f5 + 5 := ⟨f6 - d - 5, by omega⟩
  have hf5_eq : f5 = f6 - d - 5 := by omega
  rw [hf5]
  have h61 := execute_step_simple (fuel := f5 + 4) hcode_61 hpc_61 (by omega)
    (by decide : verifierProg[61]? = some (.ADDI .x22 .x22 20#12)) (by decide)
  rw [h61]
  generalize hs62 : execInstrBr s61 (.ADDI .x22 .x22 20#12) = s62
  have hs62' : s62 = execInstrBr s61 (.ADDI .x22 .x22 20#12) := hs62.symm
  have hc62 : s62.code = loadProgram codeBase verifierProg := by rw [hs62']; exact code_execInstrBr_eq hcode_61
  have hp62 : s62.pc = pcAt 62 := by rw [hs62']; simp [execInstrBr, hpc_61, pcAt_add_4]
  have h62 := execute_step_simple (fuel := f5 + 3) hc62 hp62 (by omega)
    (by decide : verifierProg[62]? = some (.ADDI .x12 .x12 24#12)) (by decide)
  rw [h62]
  generalize hs63 : execInstrBr s62 (.ADDI .x12 .x12 24#12) = s63
  have hs63' : s63 = execInstrBr s62 (.ADDI .x12 .x12 24#12) := hs63.symm
  have hc63 : s63.code = loadProgram codeBase verifierProg := by rw [hs63']; exact code_execInstrBr_eq hc62
  have hp63 : s63.pc = pcAt 63 := by rw [hs63']; simp [execInstrBr, hp62, pcAt_add_4]
  have h63 := execute_step_simple (fuel := f5 + 2) hc63 hp63 (by omega)
    (by decide : verifierProg[63]? = some (.ADDI .x10 .x22 0#12)) (by decide)
  rw [h63]
  generalize hs64 : execInstrBr s63 (.ADDI .x10 .x22 0#12) = s64
  have hs64' : s64 = execInstrBr s63 (.ADDI .x10 .x22 0#12) := hs64.symm
  have hc64 : s64.code = loadProgram codeBase verifierProg := by rw [hs64']; exact code_execInstrBr_eq hc63
  have hp64 : s64.pc = pcAt 64 := by rw [hs64']; simp [execInstrBr, hp63, pcAt_add_4]
  have h64 := execute_step_simple (fuel := f5 + 1) hc64 hp64 (by omega)
    (by decide : verifierProg[64]? = some (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))) (by decide)
  rw [h64]
  generalize hs65 : execInstrBr s64 (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1))) = s65
  have hs65' : s65 = execInstrBr s64 (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1))) := hs65.symm
  have hc65 : s65.code = loadProgram codeBase verifierProg := by rw [hs65']; exact code_execInstrBr_eq hc64
  have hp65 : s65.pc = pcAt 65 := by rw [hs65']; simp [execInstrBr, hp64, pcAt_add_4]
  have h65 := execute_step_simple (fuel := f5) hc65 hp65 (by omega)
    (by decide : verifierProg[65]? = some (.BNE .x23 .x0 (BitVec.ofInt 13 (-104)))) (by decide)
  rw [h65]
  generalize hsNext : execInstrBr s65 (.BNE .x23 .x0 (BitVec.ofInt 13 (-104))) = sNext
  have hsNext' : sNext = execInstrBr s65 (.BNE .x23 .x0 (BitVec.ofInt 13 (-104))) := hsNext.symm
  rw [show 5 + Ccont = 1 + (1 + (1 + (1 + (1 + Ccont)))) by omega]
  refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map
    (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))))
  obtain ⟨hpc_next, hinv_next⟩ := chain_tail_state hk hrem1 hrem16 hinv hcode_61 hpc_61 hreg_61
    hsled_reg hs3_sled hmem_61 hs62' hs63' hs64' hs65' hsNext'
  rw [hf5_eq]
  exact hcont sNext hpc_next hinv_next

/-- Execute one iteration of `loopChain` (`[39] -> [40..45] -> sled -> [61..65]`), returning a
continuation bound directly. -/
private theorem exec_one_chain {pk : PublicKey} {σ : List Bool} {w1 half : Word}
    {tops : Fin 32 → BitVec 192} {k rem : ℕ} {curWord : Word} {s : MachineState} {fuel : ℕ}
    {specCont : BitVec 256 → OracleComp Spec Bool} {Ccont : ℕ}
    (hk : k < 32) (hrem1 : 1 ≤ rem) (hrem16 : rem ≤ 16)
    (hpc : s.pc = pcAt 39)
    (hinv : ChainStateInv pk σ w1 half tops k rem curWord s)
    (hfuel : 12 + (curWord &&& 15#64).toNat ≤ fuel)
    (hcont : ∀ (out : BitVec 256) (s' : MachineState),
      s'.pc = (if rem - 1 ≠ 0 then pcAt 39 else pcAt 66) →
      ChainStateInv pk σ w1 half (Function.update tops ⟨k, hk⟩ (out.setWidth 192))
        (k + 1) (rem - 1) (curWord >>> 4) s' →
      RefinesBounded (execute (fuel - (12 + (curWord &&& 15#64).toNat)) s') (specCont out) Ccont) :
    RefinesBounded (execute fuel s)
      (chainEval (curWord &&& 15#64).toNat (ofBits 160 ((σ.drop (128 + 160 * k)).take 160)) >>= specCont)
      (12 + (curWord &&& 15#64).toNat + Ccont) := by
  set d := (curWord &&& 15#64).toNat
  set v := ofBits 160 ((σ.drop (128 + 160 * k)).take 160)
  have hd_le : d ≤ 15 := by
    have h15 : (15#64).toNat = 2 ^ 4 - 1 := rfl
    have hmod : d = curWord.toNat % 16 := by
      dsimp only [d]; rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨f0, hf0⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
  rw [hf0]
  have hval39 : hashArgumentsValid s = true := by
    unfold hashArgumentsValid
    rw [hinv.a0_eq, hinv.a1_eq, hinv.a2_eq]
    exact valid_hash_chain0 k hk
  have hinp39 : hashInput s = ⟨160, v⟩ := by
    refine hashInput_eq_of_readBit s v (by rw [hinv.a1_eq]; decide) ?_
    intro i hi
    rw [hinv.a0_eq]
    exact sig_word_bits s σ hinv.sig_bits k hk hi
  rw [execute_hash hinv.code_eq hpc (by omega)
    (by decide : verifierProg[39]? = some .ECALL) hinv.t0_eq hval39 hinp39]
  have hbc : blockCost 160 = 1 := by simp [blockCost, blockBits]
  rw [hbc, chainEval_bind d v specCont]
  refine RefinesBounded.bind_cont (OptimalOTS.hash v) _ _ (12 + d + Ccont) fun ans0 => ?_
  rw [show 12 + d + Ccont = 1 + (11 + d + Ccont) by omega]
  refine RefinesBounded.addCycles_map ?_
  set s40 := writeHash s ans0
  have hc40 : s40.code = loadProgram codeBase verifierProg := by
    rw [show s40 = (memWriteHash s (s.getReg .x12) ans0).setPC (s.pc + 4#64) from rfl,
      MachineState.code_setPC, memWriteHash_code, hinv.code_eq]
  have hp40 : s40.pc = pcAt 40 := by
    rw [show s40 = (memWriteHash s (s.getReg .x12) ans0).setPC (s.pc + 4#64) from rfl]
    simp [MachineState.setPC, hpc, pcAt_add_4]
  have hr40 : ∀ r, s40.getReg r = s.getReg r := fun r => by
    rw [show s40 = (memWriteHash s (s.getReg .x12) ans0).setPC (s.pc + 4#64) from rfl,
      MachineState.getReg_setPC, memWriteHash_regs]
  -- Step [40..45] (6 instructions)
  obtain ⟨f6, hf6⟩ : ∃ f6, f0 = f6 + 6 := ⟨f0 - 6, by omega⟩
  rw [hf6]
  have h40 := execute_step_simple (fuel := f6 + 5) hc40 hp40 (by omega)
    (by decide : verifierProg[40]? = some (.ANDI .x6 .x19 15#12)) (by decide)
  rw [h40]; set s41 := execInstrBr s40 (.ANDI .x6 .x19 15#12)
  have hc41 : s41.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc40
  have hp41 : s41.pc = pcAt 41 := by simp [s41, execInstrBr, hp40, pcAt_add_4]
  have h41 := execute_step_simple (fuel := f6 + 4) hc41 hp41 (by omega)
    (by decide : verifierProg[41]? = some (.SRLI .x19 .x19 4#6)) (by decide)
  rw [h41]; set s42 := execInstrBr s41 (.SRLI .x19 .x19 4#6)
  have hc42 : s42.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc41
  have hp42 : s42.pc = pcAt 42 := by simp [s42, execInstrBr, hp41, pcAt_add_4]
  have h42 := execute_step_simple (fuel := f6 + 3) hc42 hp42 (by omega)
    (by decide : verifierProg[42]? = some (.ADDI .x10 .x12 0#12)) (by decide)
  rw [h42]; set s43 := execInstrBr s42 (.ADDI .x10 .x12 0#12)
  have hc43 : s43.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc42
  have hp43 : s43.pc = pcAt 43 := by simp [s43, execInstrBr, hp42, pcAt_add_4]
  have h43 := execute_step_simple (fuel := f6 + 2) hc43 hp43 (by omega)
    (by decide : verifierProg[43]? = some (.SLLI .x6 .x6 2#6)) (by decide)
  rw [h43]; set s44 := execInstrBr s43 (.SLLI .x6 .x6 2#6)
  have hc44 : s44.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc43
  have hp44 : s44.pc = pcAt 44 := by simp [s44, execInstrBr, hp43, pcAt_add_4]
  have h44 := execute_step_simple (fuel := f6 + 1) hc44 hp44 (by omega)
    (by decide : verifierProg[44]? = some (.SUB .x6 .x21 .x6)) (by decide)
  rw [h44]; set s45 := execInstrBr s44 (.SUB .x6 .x21 .x6)
  have hc45 : s45.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc44
  have hp45 : s45.pc = pcAt 45 := by simp [s45, execInstrBr, hp44, pcAt_add_4]
  have h45 := execute_step_simple (fuel := f6) hc45 hp45 (by omega)
    (by decide : verifierProg[45]? = some (.JALR .x0 .x6 0#12)) (by decide)
  rw [h45]; set sSled := execInstrBr s45 (.JALR .x0 .x6 0#12)
  rw [show 11 + d + Ccont = 1 + (1 + (1 + (1 + (1 + (1 + (d + (5 + Ccont))))))) by omega]
  refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map
    (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_)))))
  -- Check state entering the sled
  have hcode_sled : sSled.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc45
  have hs6_45 : s45.getReg .x6 = pcAt (61 - d) := by
    have ht1_41 : s41.getReg .x6 = curWord &&& 15#64 := by
      simp [s41, execInstrBr, hr40, hinv.s3_eq, signExtend12]
    have ht1_43 : s43.getReg .x6 = curWord &&& 15#64 := by
      rw [getReg_execInstrBr_ne (s := s42) (r := .x6) (by decide),
          getReg_execInstrBr_ne (s := s41) (r := .x6) (by decide), ht1_41]
    have ht1_44 : s44.getReg .x6 = (curWord &&& 15#64) <<< 2 := by
      simp [s44, execInstrBr, ht1_43]
    have hs5_44 : s44.getReg .x21 = pcAt 61 := by
      rw [getReg_execInstrBr_ne (s := s43) (r := .x21) (by decide),
          getReg_execInstrBr_ne (s := s42) (r := .x21) (by decide),
          getReg_execInstrBr_ne (s := s41) (r := .x21) (by decide),
          getReg_execInstrBr_ne (s := s40) (r := .x21) (by decide), hr40, hinv.s5_eq]
    have hsub : s45.getReg .x6 = pcAt 61 - ((curWord &&& 15#64) <<< 2) := by
      simp [s45, execInstrBr, hs5_44, ht1_44]
    rw [hsub]
    apply BitVec.eq_of_toNat_eq
    have hsh : ((curWord &&& 15#64) <<< 2).toNat = 4 * d := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      change (d * 2 ^ 2) % 2 ^ 64 = 4 * d
      omega
    simp only [pcAt, codeBase, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hsh]
    omega
  have hpc_sled : sSled.pc = pcAt (61 - d) := by
    simp only [sSled, execInstrBr, MachineState.setPC, MachineState.setReg, hs6_45,
      se12_0, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    have heven : (pcAt (61 - d)).toNat % 2 = 0 := by
      simp [pcAt, codeBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hbit0 : (pcAt (61 - d)).getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [heven]
    have heq : pcAt (61 - d) &&& ~~~1#64 = pcAt (61 - d) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
      cases i with
      | zero => rw [hbit0]; rfl
      | succ i' =>
        have h1 : (1#64).getLsbD (i' + 1) = false := by
          rw [BitVec.getLsbD, BitVec.toNat_ofNat]; simp [Nat.testBit_succ]
        simp [h1]
    exact congrArg BitVec.toNat heq
  have hsled_reg : ∀ r, r ≠ .x0 → r ≠ .x6 → r ≠ .x10 → r ≠ .x19 →
      sSled.getReg r = s.getReg r := fun r h0 h6 h10 h19 => by
    calc sSled.getReg r = s45.getReg r := getReg_execInstrBr_ne h0
      _ = s44.getReg r := getReg_execInstrBr_ne h6
      _ = s43.getReg r := getReg_execInstrBr_ne h6
      _ = s42.getReg r := getReg_execInstrBr_ne h10
      _ = s41.getReg r := getReg_execInstrBr_ne h19
      _ = s40.getReg r := getReg_execInstrBr_ne h6
      _ = s.getReg r := hr40 r
  have hmem_sled : sSled.mem = s40.mem := by
    calc sSled.mem = s45.mem := mem_execInstrBr_nonstore trivial
      _ = s44.mem := mem_execInstrBr_nonstore trivial
      _ = s43.mem := mem_execInstrBr_nonstore trivial
      _ = s42.mem := mem_execInstrBr_nonstore trivial
      _ = s41.mem := mem_execInstrBr_nonstore trivial
      _ = s40.mem := mem_execInstrBr_nonstore trivial
  have ht0_sled : sSled.getReg .x5 = 1#64 := by
    rw [hsled_reg .x5 (by decide) (by decide) (by decide) (by decide), hinv.t0_eq]
  have ha1_sled : sSled.getReg .x11 = 160#64 := by
    rw [hsled_reg .x11 (by decide) (by decide) (by decide) (by decide), hinv.a1_eq]
  have ha2_sled : sSled.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
    rw [hsled_reg .x12 (by decide) (by decide) (by decide) (by decide), hinv.a2_eq]
  have ha0_sled : sSled.getReg .x10 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
    have ha2_42 : s42.getReg .x12 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
      rw [getReg_execInstrBr_ne (s := s41) (r := .x12) (by decide),
          getReg_execInstrBr_ne (s := s40) (r := .x12) (by decide), hr40, hinv.a2_eq]
    have ha0_43 : s43.getReg .x10 = rootBufAddr + BitVec.ofNat 64 (24 * k) := by
      simp [s43, execInstrBr, ha2_42, signExtend12_0]
    rw [getReg_execInstrBr_ne (s := s45) (r := .x10) (by decide),
        getReg_execInstrBr_ne (s := s44) (r := .x10) (by decide),
        getReg_execInstrBr_ne (s := s43) (r := .x10) (by decide), ha0_43]
  have halign_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 := by
    rw [rootBufAddr_add_toNat k hk]; omega
  have hno_k : (rootBufAddr + BitVec.ofNat 64 (24 * k)).toNat + 32 < 2 ^ 64 := by
    rw [rootBufAddr_add_toNat k hk]; omega
  have hrb_sled : ∀ i < 160, readBit sSled (rootBufAddr + BitVec.ofNat 64 (24 * k)) i = ans0.getLsbD i := by
    intro i hi
    have heq : readBit sSled (rootBufAddr + BitVec.ofNat 64 (24 * k)) i =
        readBit s40 (rootBufAddr + BitVec.ofNat 64 (24 * k)) i := by
      simp [readBit, MachineState.getByte, MachineState.getMem, hmem_sled]
    rw [heq]
    have h := readBit_writeHash_eq s ans0 (by rw [hinv.a2_eq]; exact halign_k)
      (by rw [hinv.a2_eq]; exact hno_k) (i := i) (by change i < 256; omega)
    rwa [hinv.a2_eq] at h
  -- Run the sled!
  rw [exec_sled k hk d hd_le ans0 sSled f6 hcode_sled hpc_sled ht0_sled ha1_sled ha0_sled ha2_sled
    hrb_sled (by omega)]
  have hs3_sled : sSled.getReg .x19 = curWord >>> 4 := by
    have h41_19 : s41.getReg .x19 = curWord := by
      rw [getReg_execInstrBr_ne (s := s40) (r := .x19) (by decide), hr40, hinv.s3_eq]
    have h42_19 : s42.getReg .x19 = curWord >>> 4 := by
      simp [s42, execInstrBr, h41_19]
    rw [getReg_execInstrBr_ne (s := s45) (r := .x19) (by decide),
        getReg_execInstrBr_ne (s := s44) (r := .x19) (by decide),
        getReg_execInstrBr_ne (s := s43) (r := .x19) (by decide),
        getReg_execInstrBr_ne (s := s42) (r := .x19) (by decide), h42_19]
  have hmem_base : sSled.mem = (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans0).mem := by
    rw [hmem_sled]
    simp [s40, writeHash_eq, hinv.a2_eq, MachineState.setPC]
  have hfuel_eq : f6 - d - 5 = fuel - (12 + d) := by omega
  by_cases hd0 : d = 0
  · have hstep := exec_chain_tail (s := s) (sSled := sSled) (s61 := sSled.setPC (pcAt 61))
      (out := ans0) (f6 := f6) (d := d) (specCont := specCont) (Ccont := Ccont)
      hk hrem1 hrem16 hinv (by omega)
      (by rw [MachineState.code_setPC, hcode_sled]) rfl
      (fun r => by simp [MachineState.getReg_setPC]) hsled_reg hs3_sled
      (by simpa [MachineState.setPC] using hmem_base)
      (fun s' hpc' hinv' => by rw [hfuel_eq]; exact hcont ans0 s' hpc' hinv')
    rw [hd0] at hstep ⊢
    simp only [chainTail, pure_bind, ↓reduceIte]
    exact RefinesBounded.addCycles_map hstep
  · refine RefinesBounded.bind_cont (chainTail d ans0) _ _ (d + (5 + Ccont)) fun out => ?_
    refine RefinesBounded.addCycles_map ?_
    simp only [hd0, ↓reduceIte]
    have hmem_mw : ((memWriteHash sSled (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).setPC (pcAt 61)).mem =
        (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
      have h1 : (memWriteHash sSled (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem =
          (memWriteHash (memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans0)
            (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
        have hmw : ∀ s₁ s₂ : MachineState, s₁.mem = s₂.mem →
            (memWriteHash s₁ (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem =
            (memWriteHash s₂ (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).mem := by
          intro s₁ s₂ hm; simp [memWriteHash, MachineState.writeWords, MachineState.setMem, hm]
        exact hmw _ _ hmem_base
      simpa [MachineState.setPC] using h1.trans
        (memWriteHash_memWriteHash s (rootBufAddr + BitVec.ofNat 64 (24 * k)) ans0 out (by omega))
    exact exec_chain_tail (s := s) (sSled := sSled)
      (s61 := (memWriteHash sSled (rootBufAddr + BitVec.ofNat 64 (24 * k)) out).setPC (pcAt 61))
      (out := out) (f6 := f6) (d := d) (specCont := specCont) (Ccont := Ccont)
      hk hrem1 hrem16 hinv (by omega)
      (by rw [MachineState.code_setPC, memWriteHash_code, hcode_sled]) rfl
      (fun r => by simp [MachineState.getReg_setPC, memWriteHash_regs]) hsled_reg hs3_sled
      hmem_mw (fun s' hpc' hinv' => by rw [hfuel_eq]; exact hcont out s' hpc' hinv')

/-! ## `verifyChainsRange` and half-loop induction -/

def verifyChainsRange (idx : BitVec 128) (σ : List Bool) :
    (k : ℕ) → (rem : ℕ) → (Fin 32 → BitVec 192) → OracleComp Spec (Fin 32 → BitVec 192)
  | _, 0, acc => pure acc
  | k, rem + 1, acc =>
    if hk : k < 32 then do
      let v := ofBits 160 ((σ.drop (128 + 160 * k)).take 160)
      let out ← chainEval (nibble idx ⟨k, hk⟩) v
      verifyChainsRange idx σ (k + 1) rem (Function.update acc ⟨k, hk⟩ (out.setWidth 192))
    else pure acc

private theorem verifyChainsFrom_eq_range (idx : BitVec 128) (σ : List Bool) :
    ∀ (rem : ℕ), rem ≤ 32 → ∀ acc,
      verifyChainsFrom idx σ rem acc = verifyChainsRange idx σ (32 - rem) rem acc
  | 0, _, _ => rfl
  | rem + 1, hrem, acc => by
    unfold verifyChainsFrom verifyChainsRange
    have hkeq : 31 - rem = 32 - (rem + 1) := by omega
    rw [hkeq]
    have hk : 32 - (rem + 1) < 32 := by omega
    rw [dif_pos hk, dif_pos hk]
    dsimp only
    congr 1; funext out
    rw [verifyChainsFrom_eq_range idx σ rem (by omega), show 32 - (rem + 1) + 1 = 32 - rem by omega]

private theorem verifyChainsRange_add (idx : BitVec 128) (σ : List Bool) (r₁ r₂ : ℕ) :
    ∀ k acc, verifyChainsRange idx σ k (r₁ + r₂) acc =
      verifyChainsRange idx σ k r₁ acc >>= verifyChainsRange idx σ (k + r₁) r₂ := by
  induction r₁ with
  | zero => intro k acc; simp [verifyChainsRange]
  | succ r₁ ih =>
    intro k acc
    rw [show r₁ + 1 + r₂ = (r₁ + r₂) + 1 by omega]
    unfold verifyChainsRange
    by_cases hk : k < 32
    · rw [dif_pos hk, dif_pos hk]
      dsimp only
      rw [bind_assoc]
      congr 1; funext out
      rw [ih (k + 1), show k + 1 + r₁ = k + (r₁ + 1) by omega]
    · rw [dif_neg hk, dif_neg hk, pure_bind]
      cases r₂ with
      | zero => rfl
      | succ r₂' =>
        unfold verifyChainsRange; rw [dif_neg (by omega)]

private theorem nibble_from_shift (idx : BitVec 128) (baseK step : ℕ)
    (hbaseK : baseK = 0 ∨ baseK = 16) (hstep : step < 16) :
    (((idx.extractLsb' (4 * baseK) 64) >>> (4 * step)) &&& 15#64).toNat =
      nibble idx ⟨baseK + step, by omega⟩ := by
  have h15 : (15#64).toNat = 2 ^ 4 - 1 := rfl
  rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]
  unfold nibble
  have hbv : (((idx.extractLsb' (4 * baseK) 64) >>> (4 * step)).setWidth 4) =
      idx.extractLsb' (4 * (baseK + step)) 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      decide_eq_true hi, Bool.true_and]
    have hlt64 : 4 * step + i < 64 := by omega
    have hadd : 4 * baseK + (4 * step + i) = 4 * (baseK + step) + i := by omega
    simp [hlt64, hadd]
  have hto : (((idx.extractLsb' (4 * baseK) 64) >>> (4 * step)).setWidth 4).toNat =
      ((idx.extractLsb' (4 * baseK) 64) >>> (4 * step)).toNat % 16 := by
    rw [BitVec.toNat_setWidth]
  rw [← hto, hbv]

private theorem exec_half (idx : BitVec 128) (pk : PublicKey) (σ : List Bool) (w1 half : Word)
    (baseK : ℕ) (hbaseK : baseK = 0 ∨ baseK = 16)
    (specCont : (Fin 32 → BitVec 192) → OracleComp Spec Bool)
    (Ccont fuelCont : ℕ)
    (hcont : ∀ (tops : Fin 32 → BitVec 192) (s : MachineState) (fuel : ℕ),
      s.pc = pcAt 66 → fuelCont ≤ fuel →
      ChainStateInv pk σ w1 half tops (baseK + 16) 0
        (((idx.extractLsb' (4 * baseK) 64) >>> 60) >>> 4) s →
      RefinesBounded (execute fuel s) (specCont tops) Ccont) :
    ∀ (rem : ℕ) (hrem1 : 1 ≤ rem) (hrem16 : rem ≤ 16)
      (tops : Fin 32 → BitVec 192) (s : MachineState) (fuel : ℕ),
      s.pc = pcAt 39 →
      (∑ j : Fin rem, (12 + nibble idx ⟨baseK + (16 - rem) + j.val, by omega⟩)) + fuelCont ≤ fuel →
      ChainStateInv pk σ w1 half tops (baseK + (16 - rem)) rem
        ((idx.extractLsb' (4 * baseK) 64) >>> (4 * (16 - rem))) s →
      RefinesBounded (execute fuel s)
        (verifyChainsRange idx σ (baseK + (16 - rem)) rem tops >>= specCont)
        ((∑ j : Fin rem, (12 + nibble idx ⟨baseK + (16 - rem) + j.val, by omega⟩)) + Ccont) := by
  intro rem
  induction rem with
  | zero => intro hrem1; omega
  | succ r ih =>
    intro hrem1 hrem16 tops s fuel hpc hfuel hinv
    set k := baseK + (16 - (r + 1))
    set curWord := (idx.extractLsb' (4 * baseK) 64) >>> (4 * (16 - (r + 1)))
    have hk : k < 32 := by omega
    have hd : (curWord &&& 15#64).toNat = nibble idx ⟨k, hk⟩ :=
      nibble_from_shift idx baseK (16 - (r + 1)) hbaseK (by omega)
    have hcyc_split : (∑ j : Fin (r + 1), (12 + nibble idx ⟨k + j.val, by omega⟩)) =
        (12 + nibble idx ⟨k, hk⟩) +
          ∑ j : Fin r, (12 + nibble idx ⟨(k + 1) + j.val, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ext; dsimp; omega
    have hshift_next : curWord >>> 4 =
        if r = 0 then ((idx.extractLsb' (4 * baseK) 64) >>> 60) >>> 4
        else (idx.extractLsb' (4 * baseK) 64) >>> (4 * (16 - r)) := by
      by_cases hr0 : r = 0
      · subst hr0; simp [curWord]
      · rw [if_neg hr0]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [curWord, BitVec.getLsbD_ushiftRight]
        congr 1; omega
    have hgoal_eq : RefinesBounded (execute fuel s)
        (verifyChainsRange idx σ (baseK + (16 - (r + 1))) (r + 1) tops >>= specCont)
        ((∑ j : Fin (r + 1), (12 + nibble idx ⟨baseK + (16 - (r + 1)) + j.val, by omega⟩)) + Ccont) ↔
        RefinesBounded (execute fuel s)
        (verifyChainsRange idx σ k (r + 1) tops >>= specCont)
        ((∑ j : Fin (r + 1), (12 + nibble idx ⟨k + j.val, by omega⟩)) + Ccont) := Iff.rfl
    rw [hgoal_eq]
    unfold verifyChainsRange
    rw [dif_pos hk]
    dsimp only
    rw [bind_assoc, hcyc_split, Nat.add_assoc (12 + nibble idx ⟨k, hk⟩), ← hd]
    refine exec_one_chain hk hrem1 hrem16 hpc hinv (by rw [hcyc_split, ← hd] at hfuel; omega) ?_
    intro out s' hpc' hinv'
    cases r with
    | zero =>
      simp only [Nat.sub_self, ne_eq, not_true_eq_false, ↓reduceIte, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add] at hpc' hinv' ⊢
      simp only [verifyChainsRange, pure_bind]
      rw [show k + 1 = baseK + 16 by omega] at hinv'
      rw [hshift_next, if_pos rfl] at hinv'
      exact hcont (Function.update tops ⟨k, hk⟩ (out.setWidth 192)) s' _ hpc'
        (by rw [hcyc_split, ← hd] at hfuel; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hfuel; omega) hinv'
    | succ r' =>
      have hne : r' + 1 ≠ 0 := by omega
      simp only [Nat.add_sub_cancel, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hpc' hinv'
      rw [hshift_next, if_neg hne] at hinv'
      have hk1 : k + 1 = baseK + (16 - (r' + 1)) := by omega
      have hinv'' : ChainStateInv pk σ w1 half (Function.update tops ⟨k, hk⟩ (out.setWidth 192))
          (baseK + (16 - (r' + 1))) (r' + 1)
          ((idx.extractLsb' (4 * baseK) 64) >>> (4 * (16 - (r' + 1)))) s' := by
        rwa [hk1] at hinv'
      have hsum_eq : (∑ j : Fin (r' + 1), (12 + nibble idx ⟨k + 1 + j.val, by omega⟩)) =
          ∑ j : Fin (r' + 1), (12 + nibble idx ⟨baseK + (16 - (r' + 1)) + j.val, by omega⟩) :=
        Finset.sum_congr rfl fun j _ => by congr 2; ext; dsimp; omega
      have hres := ih (by omega) (by omega) (Function.update tops ⟨k, hk⟩ (out.setWidth 192))
        s' (fuel - (12 + (curWord &&& 15#64).toNat)) hpc'
        (by rw [hcyc_split, ← hd] at hfuel; omega) hinv''
      have hspec_eq : verifyChainsRange idx σ (k + 1) (r' + 1)
            (Function.update tops ⟨k, hk⟩ (out.setWidth 192)) =
          verifyChainsRange idx σ (baseK + (16 - (r' + 1))) (r' + 1)
            (Function.update tops ⟨k, hk⟩ (out.setWidth 192)) := by
        rw [hk1]
      rw [hspec_eq, hsum_eq]
      exact hres

/-! ## Phase 6: root hash and PK comparison `[70..82]` -/

private theorem exec_phase6 (pk : PublicKey) (tops : Fin 32 → BitVec 192)
    (s : MachineState) (fuel : ℕ)
    (hcode : s.code = loadProgram codeBase verifierProg)
    (hpc : s.pc = pcAt 70)
    (hs0 : s.getReg .x8 = dataBase)
    (hs1 : s.getReg .x9 = publicKeyBase)
    (ht0 : s.getReg .x5 = 1#64)
    (hdata16 : s.getMem (dataBase + 16#64) = 6144#64)
    (hpk0 : s.getMem publicKeyBase = pk.extractLsb' 0 64)
    (hpk8 : s.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64)
    (hroot : ∀ (j : Fin 32), ∀ i < 192,
      readBit s (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i = (tops j).getLsbD i)
    (hfuel : 13 ≤ fuel) :
    RefinesBounded (execute fuel s)
      (do let rh ← OptimalOTS.hash (packRoot tops); pure (decide (rh.setWidth pkBits = pk))) 24 := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 4 := ⟨fuel - 4, by omega⟩
  have h70 := execute_step_simple (fuel := f0 + 3) hcode hpc (by omega)
    (by decide : verifierProg[70]? = some (.ADDI .x10 .x8 0x100#12)) (by decide)
  rw [h70]; set s71 := execInstrBr s (.ADDI .x10 .x8 0x100#12)
  have hc71 : s71.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hcode
  have hp71 : s71.pc = pcAt 71 := by simp [s71, execInstrBr, hpc, pcAt_add_4]
  have hs0_71 : s71.getReg .x8 = dataBase := by simp [s71, execInstrBr, hs0]
  have h71 := execute_step_ld (fuel := f0 + 2) hc71 hp71 (by omega)
    (by decide : verifierProg[71]? = some (.LD .x11 .x8 16#12))
    (by rw [hs0_71]; exact valid_dword_data16)
  rw [h71]; set s72 := execInstrBr s71 (.LD .x11 .x8 16#12)
  have hc72 : s72.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc71
  have hp72 : s72.pc = pcAt 72 := by simp [s72, execInstrBr, hp71, pcAt_add_4]
  have h72 := execute_step_simple (fuel := f0 + 1) hc72 hp72 (by omega)
    (by decide : verifierProg[72]? = some (.ADDI .x12 .x8 0x40#12)) (by decide)
  rw [h72]; set s73 := execInstrBr s72 (.ADDI .x12 .x8 0x40#12)
  have hc73 : s73.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc72
  have hp73 : s73.pc = pcAt 73 := by simp [s73, execInstrBr, hp72, pcAt_add_4]
  rw [show (24 : ℕ) = 1 + (1 + (1 + 21)) by omega]
  refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))
  have ha0_73 : s73.getReg .x10 = rootBufAddr := by
    simp [s73, s72, s71, execInstrBr, hs0]; decide
  have ha1_73 : s73.getReg .x11 = 6144#64 := by
    simp [s73, s72, s71, execInstrBr, hs0, signExtend12_16, hdata16]
  have ha2_73 : s73.getReg .x12 = idxBufAddr := by
    simp [s73, s72, s71, execInstrBr, hs0]; decide
  have ht0_73 : s73.getReg .x5 = 1#64 := by simp [s73, s72, s71, execInstrBr, ht0]
  have hs0_73 : s73.getReg .x8 = dataBase := by simp [s73, s72, s71, execInstrBr, hs0]
  have hs1_73 : s73.getReg .x9 = publicKeyBase := by simp [s73, s72, s71, execInstrBr, hs1]
  have hmem73 : s73.mem = s.mem := by simp [s73, s72, s71, execInstrBr]
  have hval73 : hashArgumentsValid s73 = true := by
    unfold hashArgumentsValid
    rw [ha0_73, ha1_73, ha2_73]
    exact valid_hash_root
  have hinp73 : hashInput s73 = ⟨6144, packRoot tops⟩ := by
    refine hashInput_eq_of_readBit s73 (packRoot tops) (by rw [ha1_73]; decide) ?_
    intro i hi
    rw [ha0_73, getLsbD_packRoot tops hi]
    have hshift : readBit s73 rootBufAddr i =
        readBit s73 (rootBufAddr + BitVec.ofNat 64 (24 * (i / 192))) (i % 192) := by
      rw [readBit_shift_bytes]; congr 1; omega
    rw [hshift]
    have hrb : readBit s73 (rootBufAddr + BitVec.ofNat 64 (24 * (i / 192))) (i % 192) =
        readBit s (rootBufAddr + BitVec.ofNat 64 (24 * (i / 192))) (i % 192) := by
      simp [readBit, MachineState.getByte, MachineState.getMem, hmem73]
    rw [hrb]
    exact hroot ⟨i / 192, by omega⟩ (i % 192) (by omega)
  rw [execute_hash hc73 hp73 (by omega)
    (by decide : verifierProg[73]? = some .ECALL) ht0_73 hval73 hinp73]
  have hbc : blockCost 6144 = 12 := by simp [blockCost, blockBits]
  rw [hbc]
  refine RefinesBounded.bind_cont (OptimalOTS.hash (packRoot tops)) _ _ 21 fun rh => ?_
  rw [show (21 : ℕ) = 12 + 9 by omega]
  refine RefinesBounded.addCycles_map ?_
  set s74 := writeHash s73 rh
  have hc74 : s74.code = loadProgram codeBase verifierProg := by
    rw [show s74 = (memWriteHash s73 (s73.getReg .x12) rh).setPC (s73.pc + 4#64) from rfl,
      MachineState.code_setPC, memWriteHash_code, hc73]
  have hp74 : s74.pc = pcAt 74 := by
    rw [show s74 = (memWriteHash s73 (s73.getReg .x12) rh).setPC (s73.pc + 4#64) from rfl]
    simp [MachineState.setPC, hp73, pcAt_add_4]
  have hr74 : ∀ r, s74.getReg r = s73.getReg r := fun r => by
    rw [show s74 = (memWriteHash s73 (s73.getReg .x12) rh).setPC (s73.pc + 4#64) from rfl,
      MachineState.getReg_setPC, memWriteHash_regs]
  have hno_idx : idxBufAddr.toNat + 24 < 2 ^ 64 := by decide
  have hw4 := getMem_writeWords4 s73 idxBufAddr
    (rh.extractLsb' 0 64) (rh.extractLsb' 64 64) (rh.extractLsb' 128 64) (rh.extractLsb' 192 64) hno_idx
  have hrh0 : s74.getMem idxBufAddr = rh.extractLsb' 0 64 := by
    simpa [s74, writeHash, ha2_73] using hw4.1
  have hrh8 : s74.getMem (idxBufAddr + 8#64) = rh.extractLsb' 64 64 := by
    simpa [s74, writeHash, ha2_73] using hw4.2.1
  have hpk0_74 : s74.getMem publicKeyBase = pk.extractLsb' 0 64 := by
    have h := memWriteHash_preserves_outside s73 idxBufAddr rh publicKeyBase hno_idx (Or.inr (by decide))
    have h73pk : s73.getMem publicKeyBase = pk.extractLsb' 0 64 := by
      simpa [MachineState.getMem, hmem73] using hpk0
    simpa [s74, writeHash_eq, ha2_73, h73pk] using h
  have hpk8_74 : s74.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
    have h := memWriteHash_preserves_outside s73 idxBufAddr rh (publicKeyBase + 8#64) hno_idx (Or.inr (by decide))
    have h73pk : s73.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
      simpa [MachineState.getMem, hmem73] using hpk8
    simpa [s74, writeHash_eq, ha2_73, h73pk] using h
  obtain ⟨f9, hf9⟩ : ∃ f9, f0 = f9 + 9 := ⟨f0 - 9, by omega⟩
  rw [hf9]
  -- [74..76]
  have h74 := execute_step_ld (fuel := f9 + 8) hc74 hp74 (by omega)
    (by decide : verifierProg[74]? = some (.LD .x6 .x8 0x40#12))
    (by rw [hr74, hs0_73]; exact valid_dword_idx0)
  rw [h74]; set s75 := execInstrBr s74 (.LD .x6 .x8 0x40#12)
  have hc75 : s75.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc74
  have hp75 : s75.pc = pcAt 75 := by simp [s75, execInstrBr, hp74, pcAt_add_4]
  have hs1_75 : s75.getReg .x9 = publicKeyBase := by
    simp [s75, execInstrBr, hr74, hs1_73]
  have h75 := execute_step_ld (fuel := f9 + 7) hc75 hp75 (by omega)
    (by decide : verifierProg[75]? = some (.LD .x7 .x9 0#12))
    (by rw [hs1_75]; exact valid_dword_pk0)
  rw [h75]; set s76 := execInstrBr s75 (.LD .x7 .x9 0#12)
  have hc76 : s76.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc75
  have hp76 : s76.pc = pcAt 76 := by simp [s76, execInstrBr, hp75, pcAt_add_4]
  have h76 := execute_step_simple (fuel := f9 + 6) hc76 hp76 (by omega)
    (by decide : verifierProg[76]? = some (.BNE .x6 .x7 (BitVec.ofInt 13 28))) (by decide)
  rw [h76]; set s77 := execInstrBr s76 (.BNE .x6 .x7 (BitVec.ofInt 13 28))
  rw [show (9 : ℕ) = 1 + (1 + (1 + 6)) by omega]
  refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))
  have hlo_t1 : s76.getReg .x6 = rh.extractLsb' 0 64 := by
    rw [getReg_execInstrBr_ne (s := s75) (r := .x6) (by decide)]
    simp [s75, execInstrBr, hr74, hs0_73, show dataBase + signExtend12 0x40#12 = idxBufAddr by decide, hrh0]
  have hlo_t2 : s76.getReg .x7 = pk.extractLsb' 0 64 := by
    have hmem75 : s75.mem = s74.mem := mem_execInstrBr_nonstore trivial
    simp [s76, execInstrBr, hs1_75]
    simpa [MachineState.getMem, hmem75] using hpk0_74
  have hsplit_eq : (rh.setWidth pkBits = pk) ↔
      (rh.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ rh.extractLsb' 64 64 = pk.extractLsb' 64 64) := by
    constructor
    · intro h
      have h1 : ∀ i < 128, rh.getLsbD i = pk.getLsbD i := fun i hi => by
        have := congrArg (fun x : BitVec pkBits => x.getLsbD i) h
        simpa [BitVec.getLsbD_setWidth, pkBits, hi] using this
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
        simpa using h1 i (by omega)
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
        exact h1 (64 + i) (by omega)
    · rintro ⟨h0, h1⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
      by_cases hi64 : i < 64
      · have := congrArg (fun x : BitVec 64 => x.getLsbD i) h0
        simpa [BitVec.getLsbD_extractLsb', hi64] using this
      · have := congrArg (fun x : BitVec 64 => x.getLsbD (i - 64)) h1
        have hlt : i - 64 < 64 := by simp [pkBits] at hi; omega
        have hadd : 64 + (i - 64) = i := by omega
        simpa [BitVec.getLsbD_extractLsb', hlt, hadd] using this
  by_cases hlo : rh.extractLsb' 0 64 = pk.extractLsb' 0 64
  · have hpc77 : s77.pc = pcAt 77 := by
      simp [s77, execInstrBr, hlo_t1, hlo_t2, hlo, hp76, pcAt_add_4]
    have hc77 : s77.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc76
    have hs0_77 : s77.getReg .x8 = dataBase := by
      rw [getReg_execInstrBr_bne, getReg_execInstrBr_ne (s := s75) (by decide),
          getReg_execInstrBr_ne (s := s74) (by decide), hr74, hs0_73]
    have h77 := execute_step_ld (fuel := f9 + 5) hc77 hpc77 (by omega)
      (by decide : verifierProg[77]? = some (.LD .x6 .x8 0x48#12))
      (by rw [hs0_77]; exact valid_dword_idx8)
    rw [h77]; set s78 := execInstrBr s77 (.LD .x6 .x8 0x48#12)
    have hc78 : s78.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc77
    have hp78 : s78.pc = pcAt 78 := by simp [s78, execInstrBr, hpc77, pcAt_add_4]
    have hs1_78 : s78.getReg .x9 = publicKeyBase := by
      rw [getReg_execInstrBr_ne (s := s77) (by decide), getReg_execInstrBr_bne,
          getReg_execInstrBr_ne (s := s75) (by decide), hs1_75]
    have h78 := execute_step_ld (fuel := f9 + 4) hc78 hp78 (by omega)
      (by decide : verifierProg[78]? = some (.LD .x7 .x9 8#12))
      (by rw [hs1_78]; exact valid_dword_pk8)
    rw [h78]; set s79 := execInstrBr s78 (.LD .x7 .x9 8#12)
    have hc79 : s79.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc78
    have hp79 : s79.pc = pcAt 79 := by simp [s79, execInstrBr, hp78, pcAt_add_4]
    have h79 := execute_step_simple (fuel := f9 + 3) hc79 hp79 (by omega)
      (by decide : verifierProg[79]? = some (.BNE .x6 .x7 (BitVec.ofInt 13 16))) (by decide)
    rw [h79]; set s80 := execInstrBr s79 (.BNE .x6 .x7 (BitVec.ofInt 13 16))
    rw [show (6 : ℕ) = 1 + (1 + (1 + 3)) by omega]
    refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))
    have hmem77 : s77.mem = s74.mem := by
      rw [mem_execInstrBr_bne, mem_execInstrBr_nonstore (s := s75) trivial,
          mem_execInstrBr_nonstore (s := s74) trivial]
    have hhi_t1 : s79.getReg .x6 = rh.extractLsb' 64 64 := by
      have hm : s77.getMem (idxBufAddr + 8#64) = rh.extractLsb' 64 64 := by
        simpa [MachineState.getMem, hmem77] using hrh8
      rw [getReg_execInstrBr_ne (s := s78) (r := .x6) (by decide)]
      simp [s78, execInstrBr, hs0_77, show dataBase + signExtend12 0x48#12 = idxBufAddr + 8#64 by decide, hm]
    have hhi_t2 : s79.getReg .x7 = pk.extractLsb' 64 64 := by
      have hmem78 : s78.mem = s74.mem := by
        rw [mem_execInstrBr_nonstore (s := s77) trivial, hmem77]
      simp [s79, execInstrBr, hs1_78]
      simpa [MachineState.getMem, hmem78] using hpk8_74
    by_cases hhi : rh.extractLsb' 64 64 = pk.extractLsb' 64 64
    · have hdec : decide (rh.setWidth pkBits = pk) = true := by
        rw [decide_eq_true_iff]; exact hsplit_eq.2 ⟨hlo, hhi⟩
      rw [hdec]
      have hpc80 : s80.pc = pcAt 80 := by
        simp [s80, execInstrBr, hhi_t1, hhi_t2, hhi, hp79, pcAt_add_4]
      have hc80 : s80.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc79
      have h80 := execute_step_simple (fuel := f9 + 2) hc80 hpc80 (by omega)
        (by decide : verifierProg[80]? = some (.ADDI .x5 .x0 0#12)) (by decide)
      rw [h80]; set s81 := execInstrBr s80 (.ADDI .x5 .x0 0#12)
      have hc81 : s81.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc80
      have hp81 : s81.pc = pcAt 81 := by simp [s81, execInstrBr, hpc80, pcAt_add_4]
      have h81 := execute_step_simple (fuel := f9 + 1) hc81 hp81 (by omega)
        (by decide : verifierProg[81]? = some (.ADDI .x10 .x0 1#12)) (by decide)
      rw [h81]; set s82 := execInstrBr s81 (.ADDI .x10 .x0 1#12)
      have hc82 : s82.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc81
      have hp82 : s82.pc = pcAt 82 := by simp [s82, execInstrBr, hp81, pcAt_add_4]
      have ht0_82 : s82.getReg .x5 = 0#64 := by
        simp [s82, s81, execInstrBr, signExtend12_0]
      have ha0_82 : s82.getReg .x10 = 1#64 := by
        simp [s82, execInstrBr, signExtend12_1]
      rw [execute_halt_true hc82 hp82 (by omega)
        (by decide : verifierProg[82]? = some .ECALL) ht0_82 ha0_82]
      rw [show (3 : ℕ) = 1 + (1 + 1) by omega]
      exact RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.pure_some true 1))
    · have hdec : decide (rh.setWidth pkBits = pk) = false := by
        rw [decide_eq_false_iff_not]; intro h; exact hhi (hsplit_eq.1 h).2
      rw [hdec]
      have hpc80 : s80.pc = pcAt 83 := by
        simp only [s80, execInstrBr, hhi_t1, hhi_t2, bne_iff_ne, ne_eq, hhi, not_false_eq_true,
          ↓reduceIte, MachineState.setPC, hp79]
        decide
      have hc80 : s80.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc79
      rw [exec_reject hc80 hpc80 (by omega)]
      exact RefinesBounded.pure_some false 3
  · have hdec : decide (rh.setWidth pkBits = pk) = false := by
      rw [decide_eq_false_iff_not]; intro h; exact hlo (hsplit_eq.1 h).1
    rw [hdec]
    have hpc77 : s77.pc = pcAt 83 := by
      simp only [s77, execInstrBr, hlo_t1, hlo_t2, bne_iff_ne, ne_eq, hlo, not_false_eq_true,
        ↓reduceIte, MachineState.setPC, hp76]
      decide
    have hc77 : s77.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc76
    rw [exec_reject hc77 hpc77 (by omega)]
    exact (RefinesBounded.pure_some false 3).mono (by omega)

/-! ## Main theorem: full execution of Phases 1–6 -/

theorem execute_refines_bounded (pk : PublicKey) (m : Message) (σ : List Bool) :
    RefinesBounded (execute fuelBound (initialState verifierImage pk m σ))
      (schemeVerify pk m σ) claimCycles := by
  set s0 := initialState verifierImage pk m σ
  have hc0 : s0.code = loadProgram codeBase verifierProg := initialState_code pk m σ
  have hp0 : s0.pc = pcAt 0 := by
    have hpc_wb : ∀ (s : MachineState) (base : Word) (bs : List Byte),
        (s.writeBytesAsWords base bs).pc = s.pc := by
      intro s base bs
      have haux : ∀ (n : ℕ) (s : MachineState) (base : Word) (bs : List Byte),
          bs.length ≤ n → (s.writeBytesAsWords base bs).pc = s.pc := by
        intro n; induction n with
        | zero => intro s b bs hl; cases bs with | nil => unfold MachineState.writeBytesAsWords; rfl | cons _ _ => simp at hl
        | succ n ih =>
          intro s b bs hl; cases bs with
          | nil => unfold MachineState.writeBytesAsWords; rfl
          | cons b0 bs0 =>
            unfold MachineState.writeBytesAsWords; dsimp only
            rw [ih _ _ _ (by simp at hl ⊢; omega), MachineState.pc_setMem]
      exact haux bs.length s base bs le_rfl
    unfold s0 initialState pcAt
    dsimp only
    simp only [MachineState.pc_setReg]
    rw [hpc_wb, hpc_wb, hpc_wb, hpc_wb]
    decide
  have ⟨hd0, hd8, hd16⟩ := data_mem_initial pk m σ
  have ⟨hpk0, hpk8⟩ := pk_mem_initial pk m σ
  have ha0_0 : s0.getReg .x10 = publicKeyBase := by
    simp [s0, initialState, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]
  have ha1_0 : s0.getReg .x11 = messageBase := by
    simp [s0, initialState, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]
  have ha3_0 : s0.getReg .x13 = BitVec.ofNat 64 (min σ.length (maxSignatureBits + 1)) := by
    simp [s0, initialState, MachineState.getReg_setReg_eq]
  -- Phase 1: [0..2]
  rw [show fuelBound = 602 + 3 from rfl]
  have h0 := execute_step_simple (fuel := 604) hc0 hp0 (by omega)
    (by decide : verifierProg[0]? = some (.LUI .x8 0x200#20)) (by decide)
  rw [h0]; set s1 := execInstrBr s0 (.LUI .x8 0x200#20)
  have hc1 : s1.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc0
  have hp1 : s1.pc = pcAt 1 := by simp [s1, execInstrBr, hp0, pcAt_add_4]
  have hs0_1 : s1.getReg .x8 = dataBase := by
    simp [s1, execInstrBr]; decide
  have h1 := execute_step_ld (fuel := 603) hc1 hp1 (by omega)
    (by decide : verifierProg[1]? = some (.LD .x6 .x8 0#12))
    (by rw [hs0_1]; exact valid_dword_data0)
  rw [h1]; set s2 := execInstrBr s1 (.LD .x6 .x8 0#12)
  have hc2 : s2.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc1
  have hp2 : s2.pc = pcAt 2 := by simp [s2, execInstrBr, hp1, pcAt_add_4]
  have h2 := execute_step_simple (fuel := 602) hc2 hp2 (by omega)
    (by decide : verifierProg[2]? = some (.BNE .x13 .x6 (BitVec.ofInt 13 324))) (by decide)
  rw [h2]; set s3 := execInstrBr s2 (.BNE .x13 .x6 (BitVec.ofInt 13 324))
  rw [show claimCycles = 1 + (1 + (1 + 610)) from rfl]
  refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))
  have ht1_2 : s2.getReg .x6 = 5248#64 := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq,
      MachineState.getMem_setPC, MachineState.getMem_setReg, signExtend12_0, BitVec.add_zero]
    rw [show (BitVec.signExtend 64 (BitVec.zeroExtend 32 (0x200#20) <<< 12)) = dataBase by decide]
    exact hd0
  have ha3_2 : s2.getReg .x13 = BitVec.ofNat 64 (min σ.length (maxSignatureBits + 1)) := by
    simp [s2, s1, execInstrBr, ha3_0]
  have hlen_iff : (BitVec.ofNat 64 (min σ.length (maxSignatureBits + 1)) = 5248#64) ↔ σ.length = sigBits := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at this
      simp only [maxSignatureBits, sigBits] at this ⊢
      have hmin : min σ.length 5505 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hmin] at this
      have : (5248#64).toNat = 5248 := rfl
      omega
    · intro h
      rw [h, sigBits, maxSignatureBits]
      decide
  unfold schemeVerify
  by_cases hlen : σ.length = sigBits
  · have hneq_false : (σ.length != sigBits) = false := by simp [hlen]
    rw [hneq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    have heq2 : s2.getReg .x13 = s2.getReg .x6 := by rw [ha3_2, ht1_2]; exact hlen_iff.2 hlen
    have hp3 : s3.pc = pcAt 3 := by simp [s3, execInstrBr, heq2, hp2, pcAt_add_4]
    have hc3 : s3.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc2
    have hmem3 : s3.mem = s0.mem := by
      rw [mem_execInstrBr_bne, mem_execInstrBr_nonstore (s := s1) trivial,
          mem_execInstrBr_nonstore (s := s0) trivial]
    have hs0_3 : s3.getReg .x8 = dataBase := by
      rw [getReg_execInstrBr_bne, getReg_execInstrBr_ne (s := s1) (by decide), hs0_1]
    have ha0_3 : s3.getReg .x10 = publicKeyBase := by
      rw [getReg_execInstrBr_bne, getReg_execInstrBr_ne (s := s1) (by decide),
          getReg_execInstrBr_ne (s := s0) (by decide), ha0_0]
    have ha1_3 : s3.getReg .x11 = messageBase := by
      rw [getReg_execInstrBr_bne, getReg_execInstrBr_ne (s := s1) (by decide),
          getReg_execInstrBr_ne (s := s0) (by decide), ha1_0]
    -- Phase 2: [3..8]
    have h3 := execute_step_simple (fuel := 601) hc3 hp3 (by omega)
      (by decide : verifierProg[3]? = some (.ADDI .x9 .x10 0#12)) (by decide)
    rw [h3]; set s4 := execInstrBr s3 (.ADDI .x9 .x10 0#12)
    have hc4 : s4.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc3
    have hp4 : s4.pc = pcAt 4 := by simp [s4, execInstrBr, hp3, pcAt_add_4]
    have h4 := execute_step_simple (fuel := 600) hc4 hp4 (by omega)
      (by decide : verifierProg[4]? = some (.ADDI .x10 .x11 0#12)) (by decide)
    rw [h4]; set s5 := execInstrBr s4 (.ADDI .x10 .x11 0#12)
    have hc5 : s5.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc4
    have hp5 : s5.pc = pcAt 5 := by simp [s5, execInstrBr, hp4, pcAt_add_4]
    have h5 := execute_step_simple (fuel := 599) hc5 hp5 (by omega)
      (by decide : verifierProg[5]? = some (.ADDI .x11 .x0 384#12)) (by decide)
    rw [h5]; set s6 := execInstrBr s5 (.ADDI .x11 .x0 384#12)
    have hc6 : s6.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc5
    have hp6 : s6.pc = pcAt 6 := by simp [s6, execInstrBr, hp5, pcAt_add_4]
    have h6 := execute_step_simple (fuel := 598) hc6 hp6 (by omega)
      (by decide : verifierProg[6]? = some (.ADDI .x12 .x8 0x40#12)) (by decide)
    rw [h6]; set s7 := execInstrBr s6 (.ADDI .x12 .x8 0x40#12)
    have hc7 : s7.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc6
    have hp7 : s7.pc = pcAt 7 := by simp [s7, execInstrBr, hp6, pcAt_add_4]
    have h7 := execute_step_simple (fuel := 597) hc7 hp7 (by omega)
      (by decide : verifierProg[7]? = some (.ADDI .x5 .x0 1#12)) (by decide)
    rw [h7]; set s8 := execInstrBr s7 (.ADDI .x5 .x0 1#12)
    have hc8 : s8.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc7
    have hp8 : s8.pc = pcAt 8 := by simp [s8, execInstrBr, hp7, pcAt_add_4]
    rw [show (610 : ℕ) = 1 + (1 + (1 + (1 + (1 + 605)))) by omega]
    refine RefinesBounded.addCycles_map (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map
      (RefinesBounded.addCycles_map (RefinesBounded.addCycles_map ?_))))
    have ha0_8 : s8.getReg .x10 = messageBase := by
      simp [s8, s7, s6, s5, s4, execInstrBr, ha1_3, signExtend12_0]
    have ha1_8 : s8.getReg .x11 = 384#64 := by
      simp [s8, s7, s6, execInstrBr]; decide
    have ha2_8 : s8.getReg .x12 = idxBufAddr := by
      simp [s8, s7, s6, s5, s4, execInstrBr, hs0_3]; decide
    have ht0_8 : s8.getReg .x5 = 1#64 := by
      simp [s8, execInstrBr, signExtend12_1]
    have hs0_8 : s8.getReg .x8 = dataBase := by
      simp [s8, s7, s6, s5, s4, execInstrBr, hs0_3]
    have hs1_8 : s8.getReg .x9 = publicKeyBase := by
      simp [s8, s7, s6, s5, s4, execInstrBr, ha0_3, signExtend12_0]
    have hmem8 : s8.mem = s0.mem := by
      simp [s8, s7, s6, s5, s4, execInstrBr, hmem3]
    have hval8 : hashArgumentsValid s8 = true := by
      unfold hashArgumentsValid; rw [ha0_8, ha1_8, ha2_8]; exact valid_hash_enc
    have hinp8 : hashInput s8 = ⟨384, ofBits 128 (σ.take 128) ++ m⟩ := by
      refine hashInput_eq_of_readBit s8 _ (by rw [ha1_8]; decide) ?_
      intro i hi
      rw [ha0_8]
      have hrb : readBit s8 messageBase i = readBit s0 messageBase i := by
        simp [readBit, MachineState.getByte, MachineState.getMem, hmem8]
      rw [hrb]
      exact enc_bits_initial pk m σ hlen hi
    rw [execute_hash hc8 hp8 (by omega)
      (by decide : verifierProg[8]? = some .ECALL) ht0_8 hval8 hinp8]
    have hbc384 : blockCost 384 = 1 := by simp [blockCost, blockBits]
    rw [hbc384]
    refine RefinesBounded.bind_cont (OptimalOTS.hash (ofBits 128 (σ.take 128) ++ m)) _ _ 605 fun idxHash => ?_
    rw [show (605 : ℕ) = 1 + 604 by omega]
    refine RefinesBounded.addCycles_map ?_
    set s9 := writeHash s8 idxHash
    have hc9 : s9.code = loadProgram codeBase verifierProg := by
      rw [show s9 = (memWriteHash s8 (s8.getReg .x12) idxHash).setPC (s8.pc + 4#64) from rfl,
        MachineState.code_setPC, memWriteHash_code, hc8]
    have hp9 : s9.pc = pcAt 9 := by
      rw [show s9 = (memWriteHash s8 (s8.getReg .x12) idxHash).setPC (s8.pc + 4#64) from rfl]
      simp [MachineState.setPC, hp8, pcAt_add_4]
    have hr9 : ∀ r, s9.getReg r = s8.getReg r := fun r => by
      rw [show s9 = (memWriteHash s8 (s8.getReg .x12) idxHash).setPC (s8.pc + 4#64) from rfl,
        MachineState.getReg_setPC, memWriteHash_regs]
    have hno_idx : idxBufAddr.toNat + 24 < 2 ^ 64 := by decide
    have hw4 := getMem_writeWords4 s8 idxBufAddr
      (idxHash.extractLsb' 0 64) (idxHash.extractLsb' 64 64)
      (idxHash.extractLsb' 128 64) (idxHash.extractLsb' 192 64) hno_idx
    have hw0_mem : s9.getMem idxBufAddr = idxHash.extractLsb' 0 64 := by
      simpa [s9, writeHash, ha2_8] using hw4.1
    have hw1_mem : s9.getMem (idxBufAddr + 8#64) = idxHash.extractLsb' 64 64 := by
      simpa [s9, writeHash, ha2_8] using hw4.2.1
    have hd8_9 : s9.getMem (dataBase + 8#64) = 0x0F0F0F0F0F0F0F0F#64 := by
      have h := memWriteHash_preserves_outside s8 idxBufAddr idxHash (dataBase + 8#64) hno_idx (Or.inl (by decide))
      have h8m : s8.getMem (dataBase + 8#64) = 0x0F0F0F0F0F0F0F0F#64 := by
        simpa [MachineState.getMem, hmem8] using hd8
      simpa [s9, writeHash_eq, ha2_8, h8m] using h
    have hd16_9 : s9.getMem (dataBase + 16#64) = 6144#64 := by
      have h := memWriteHash_preserves_outside s8 idxBufAddr idxHash (dataBase + 16#64) hno_idx (Or.inl (by decide))
      have h8m : s8.getMem (dataBase + 16#64) = 6144#64 := by
        simpa [MachineState.getMem, hmem8] using hd16
      simpa [s9, writeHash_eq, ha2_8, h8m] using h
    have hpk0_9 : s9.getMem publicKeyBase = pk.extractLsb' 0 64 := by
      have h := memWriteHash_preserves_outside s8 idxBufAddr idxHash publicKeyBase hno_idx (Or.inr (by decide))
      have h8m : s8.getMem publicKeyBase = pk.extractLsb' 0 64 := by
        simpa [MachineState.getMem, hmem8] using hpk0
      simpa [s9, writeHash_eq, ha2_8, h8m] using h
    have hpk8_9 : s9.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
      have h := memWriteHash_preserves_outside s8 idxBufAddr idxHash (publicKeyBase + 8#64) hno_idx (Or.inr (by decide))
      have h8m : s8.getMem (publicKeyBase + 8#64) = pk.extractLsb' 64 64 := by
        simpa [MachineState.getMem, hmem8] using hpk8
      simpa [s9, writeHash_eq, ha2_8, h8m] using h
    have hsig_9 : ∀ i < sigBits, readBit s9 signatureBase i = σ.getD i false := by
      intro i hi
      have halign : signatureBase.toNat % 8 = 0 := by decide
      have hno_s : signatureBase.toNat + i / 8 < 2 ^ 64 := by simp [signatureBase, sigBits] at hi ⊢; omega
      rw [readBit_aligned halign hno_s]
      have hge : idxBufAddr.toNat + 32 ≤ (signatureBase + BitVec.ofNat 64 (8 * (i / 64))).toNat := by
        simp [idxBufAddr, signatureBase, BitVec.toNat_add, BitVec.toNat_ofNat, sigBits] at hi ⊢; omega
      have h := memWriteHash_preserves_outside s8 idxBufAddr idxHash
        (signatureBase + BitVec.ofNat 64 (8 * (i / 64))) hno_idx (Or.inr hge)
      have h9m : s9.getMem (signatureBase + BitVec.ofNat 64 (8 * (i / 64))) =
          s0.getMem (signatureBase + BitVec.ofNat 64 (8 * (i / 64))) := by
        simpa [s9, writeHash_eq, ha2_8, MachineState.getMem, hmem8] using h
      rw [h9m, ← readBit_aligned halign hno_s]
      exact sig_bits_initial pk m σ hlen hi
    -- Phase 3: [9..30] (22 instructions)
    have h9 := execute_step_ld (fuel := 595) hc9 hp9 (by omega)
      (by decide : verifierProg[9]? = some (.LD .x19 .x8 0x40#12))
      (by rw [hr9, hs0_8]; exact valid_dword_idx0)
    rw [h9]; set s10 := execInstrBr s9 (.LD .x19 .x8 0x40#12)
    have hc10 : s10.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc9
    have hp10 : s10.pc = pcAt 10 := by simp [s10, execInstrBr, hp9, pcAt_add_4]
    have hs0_10 : s10.getReg .x8 = dataBase := by simp [s10, execInstrBr, hr9, hs0_8]
    have h10 := execute_step_ld (fuel := 594) hc10 hp10 (by omega)
      (by decide : verifierProg[10]? = some (.LD .x20 .x8 0x48#12))
      (by rw [hs0_10]; exact valid_dword_idx8)
    rw [h10]; set s11 := execInstrBr s10 (.LD .x20 .x8 0x48#12)
    have hc11 : s11.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc10
    have hp11 : s11.pc = pcAt 11 := by simp [s11, execInstrBr, hp10, pcAt_add_4]
    have hs0_11 : s11.getReg .x8 = dataBase := by simp [s11, execInstrBr, hs0_10]
    have h11 := execute_step_ld (fuel := 593) hc11 hp11 (by omega)
      (by decide : verifierProg[11]? = some (.LD .x18 .x8 8#12))
      (by rw [hs0_11]; exact valid_dword_data8)
    rw [h11]; set s12 := execInstrBr s11 (.LD .x18 .x8 8#12)
    have hc12 : s12.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc11
    have hp12 : s12.pc = pcAt 12 := by simp [s12, execInstrBr, hp11, pcAt_add_4]
    -- [12..29] are all pure ALU instructions (18 steps)
    have hpure : ∀ (i : ℕ) (instr : Instr) (sA : MachineState) (f : ℕ),
        sA.code = loadProgram codeBase verifierProg → sA.pc = pcAt i → i < 86 →
        verifierProg[i]? = some instr →
        (match instr with
          | .AND _ _ _ | .SRLI _ _ _ | .ADD _ _ _ | .ANDI _ _ _ | .ADDI _ _ _ => True
          | _ => False) →
        execute (f + 1) sA = addCycles 1 <$> execute f (execInstrBr sA instr) ∧
        (execInstrBr sA instr).code = loadProgram codeBase verifierProg ∧
        (execInstrBr sA instr).pc = pcAt (i + 1) := by
      intro i instr sA f hc hp hi hf hkind
      cases instr <;> simp at hkind
      all_goals
        refine ⟨execute_step_simple hc hp hi hf rfl,
          code_execInstrBr_eq hc, by simp [execInstrBr, hp, pcAt_add_4]⟩
    have ⟨h12, hc13, hp13⟩ := hpure 12 (.AND .x6 .x19 .x18) s12 592 hc12 hp12 (by omega) (by decide) trivial
    rw [h12]; set s13 := execInstrBr s12 (.AND .x6 .x19 .x18)
    have ⟨h13, hc14, hp14⟩ := hpure 13 (.SRLI .x7 .x19 4#6) s13 591 hc13 hp13 (by omega) (by decide) trivial
    rw [h13]; set s14 := execInstrBr s13 (.SRLI .x7 .x19 4#6)
    have ⟨h14, hc15, hp15⟩ := hpure 14 (.AND .x7 .x7 .x18) s14 590 hc14 hp14 (by omega) (by decide) trivial
    rw [h14]; set s15 := execInstrBr s14 (.AND .x7 .x7 .x18)
    have ⟨h15, hc16, hp16⟩ := hpure 15 (.ADD .x6 .x6 .x7) s15 589 hc15 hp15 (by omega) (by decide) trivial
    rw [h15]; set s16 := execInstrBr s15 (.ADD .x6 .x6 .x7)
    have ⟨h16, hc17, hp17⟩ := hpure 16 (.AND .x28 .x20 .x18) s16 588 hc16 hp16 (by omega) (by decide) trivial
    rw [h16]; set s17 := execInstrBr s16 (.AND .x28 .x20 .x18)
    have ⟨h17, hc18, hp18⟩ := hpure 17 (.SRLI .x29 .x20 4#6) s17 587 hc17 hp17 (by omega) (by decide) trivial
    rw [h17]; set s18 := execInstrBr s17 (.SRLI .x29 .x20 4#6)
    have ⟨h18, hc19, hp19⟩ := hpure 18 (.AND .x29 .x29 .x18) s18 586 hc18 hp18 (by omega) (by decide) trivial
    rw [h18]; set s19 := execInstrBr s18 (.AND .x29 .x29 .x18)
    have ⟨h19, hc20, hp20⟩ := hpure 19 (.ADD .x28 .x28 .x29) s19 585 hc19 hp19 (by omega) (by decide) trivial
    rw [h19]; set s20 := execInstrBr s19 (.ADD .x28 .x28 .x29)
    have ⟨h20, hc21, hp21⟩ := hpure 20 (.ADD .x6 .x6 .x28) s20 584 hc20 hp20 (by omega) (by decide) trivial
    rw [h20]; set s21 := execInstrBr s20 (.ADD .x6 .x6 .x28)
    have ⟨h21, hc22, hp22⟩ := hpure 21 (.SRLI .x7 .x6 32#6) s21 583 hc21 hp21 (by omega) (by decide) trivial
    rw [h21]; set s22 := execInstrBr s21 (.SRLI .x7 .x6 32#6)
    have ⟨h22, hc23, hp23⟩ := hpure 22 (.ADD .x6 .x6 .x7) s22 582 hc22 hp22 (by omega) (by decide) trivial
    rw [h22]; set s23 := execInstrBr s22 (.ADD .x6 .x6 .x7)
    have ⟨h23, hc24, hp24⟩ := hpure 23 (.SRLI .x7 .x6 16#6) s23 581 hc23 hp23 (by omega) (by decide) trivial
    rw [h23]; set s24 := execInstrBr s23 (.SRLI .x7 .x6 16#6)
    have ⟨h24, hc25, hp25⟩ := hpure 24 (.ADD .x6 .x6 .x7) s24 580 hc24 hp24 (by omega) (by decide) trivial
    rw [h24]; set s25 := execInstrBr s24 (.ADD .x6 .x6 .x7)
    have ⟨h25, hc26, hp26⟩ := hpure 25 (.ANDI .x28 .x6 255#12) s25 579 hc25 hp25 (by omega) (by decide) trivial
    rw [h25]; set s26 := execInstrBr s25 (.ANDI .x28 .x6 255#12)
    have ⟨h26, hc27, hp27⟩ := hpure 26 (.SRLI .x7 .x6 8#6) s26 578 hc26 hp26 (by omega) (by decide) trivial
    rw [h26]; set s27 := execInstrBr s26 (.SRLI .x7 .x6 8#6)
    have ⟨h27, hc28, hp28⟩ := hpure 27 (.ANDI .x7 .x7 255#12) s27 577 hc27 hp27 (by omega) (by decide) trivial
    rw [h27]; set s28 := execInstrBr s27 (.ANDI .x7 .x7 255#12)
    have ⟨h28, hc29, hp29⟩ := hpure 28 (.ADD .x6 .x28 .x7) s28 576 hc28 hp28 (by omega) (by decide) trivial
    rw [h28]; set s29 := execInstrBr s28 (.ADD .x6 .x28 .x7)
    have ⟨h29, hc30, hp30⟩ := hpure 29 (.ADDI .x7 .x0 160#12) s29 575 hc29 hp29 (by omega) (by decide) trivial
    rw [h29]; set s30 := execInstrBr s29 (.ADDI .x7 .x0 160#12)
    have h30 := execute_step_simple (fuel := 574) hc30 hp30 (by omega)
      (by decide : verifierProg[30]? = some (.BNE .x6 .x7 (BitVec.ofInt 13 212))) (by decide)
    rw [h30]; set s31 := execInstrBr s30 (.BNE .x6 .x7 (BitVec.ofInt 13 212))
    rw [show (604 : ℕ) = 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+582))))))))))))))))))))) by omega]
    iterate 22 refine RefinesBounded.addCycles_map ?_
    -- Compute s30's x6 (= swarNibbleSum w0 w1) and x7 (= 160)
    set idx : BitVec 128 := idxHash.setWidth 128
    have hw0_eq : idxHash.extractLsb' 0 64 = idx.extractLsb' 0 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [idx, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 128 by omega]
    have hw1_eq : idxHash.extractLsb' 64 64 = idx.extractLsb' 64 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [idx, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show 64 + i < 128 by omega]
    have hs3_12 : s12.getReg .x19 = idx.extractLsb' 0 64 := by
      rw [getReg_execInstrBr_ne (s := s11) (by decide), getReg_execInstrBr_ne (s := s10) (by decide)]
      simp [s10, execInstrBr, hr9, hs0_8, show dataBase + signExtend12 0x40#12 = idxBufAddr by decide,
        hw0_mem, hw0_eq]
    have hs4_12 : s12.getReg .x20 = idx.extractLsb' 64 64 := by
      have hmem10 : s10.mem = s9.mem := mem_execInstrBr_nonstore trivial
      rw [getReg_execInstrBr_ne (s := s11) (by decide)]
      simp [s11, execInstrBr, hs0_10, show dataBase + signExtend12 0x48#12 = idxBufAddr + 8#64 by decide]
      simpa [MachineState.getMem, hmem10, hw1_eq] using hw1_mem
    have hs2_12 : s12.getReg .x18 = 0x0F0F0F0F0F0F0F0F#64 := by
      have hmem11 : s11.mem = s9.mem := by
        rw [mem_execInstrBr_nonstore (s := s10) trivial, mem_execInstrBr_nonstore (s := s9) trivial]
      simp [s12, execInstrBr, hs0_11]
      simpa [MachineState.getMem, hmem11] using hd8_9
    have hswar_step : ∀ (sA : MachineState) (instr : Instr),
        (match instr with
          | .AND rd _ _ | .SRLI rd _ _ | .ADD rd _ _ | .ANDI rd _ _ | .ADDI rd _ _ =>
            rd = .x6 ∨ rd = .x7 ∨ rd = .x28 ∨ rd = .x29
          | _ => False) →
        (execInstrBr sA instr).mem = sA.mem ∧
        ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
          (execInstrBr sA instr).getReg r = sA.getReg r := by
      intro sA instr h
      cases instr <;> simp at h
      all_goals
        refine ⟨by simp [execInstrBr], fun r h6 h7 h28 h29 => ?_⟩
        rcases h with rfl | rfl | rfl | rfl <;> simp [execInstrBr, h6, h7, h28, h29]
    have hswar_mem : s30.mem = s12.mem := by
      calc s30.mem = s29.mem := (hswar_step _ _ (by simp)).1
        _ = s28.mem := (hswar_step _ _ (by simp)).1
        _ = s27.mem := (hswar_step _ _ (by simp)).1
        _ = s26.mem := (hswar_step _ _ (by simp)).1
        _ = s25.mem := (hswar_step _ _ (by simp)).1
        _ = s24.mem := (hswar_step _ _ (by simp)).1
        _ = s23.mem := (hswar_step _ _ (by simp)).1
        _ = s22.mem := (hswar_step _ _ (by simp)).1
        _ = s21.mem := (hswar_step _ _ (by simp)).1
        _ = s20.mem := (hswar_step _ _ (by simp)).1
        _ = s19.mem := (hswar_step _ _ (by simp)).1
        _ = s18.mem := (hswar_step _ _ (by simp)).1
        _ = s17.mem := (hswar_step _ _ (by simp)).1
        _ = s16.mem := (hswar_step _ _ (by simp)).1
        _ = s15.mem := (hswar_step _ _ (by simp)).1
        _ = s14.mem := (hswar_step _ _ (by simp)).1
        _ = s13.mem := (hswar_step _ _ (by simp)).1
        _ = s12.mem := (hswar_step _ _ (by simp)).1
    have hswar_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
        s30.getReg r = s12.getReg r := fun r h6 h7 h28 h29 => by
      calc s30.getReg r = s29.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s28.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s27.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s26.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s25.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s24.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s23.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s22.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s21.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s20.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s19.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s18.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s17.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s16.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s15.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s14.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s13.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
        _ = s12.getReg r := (hswar_step _ _ (by simp)).2 r h6 h7 h28 h29
    have ht1_30 : s30.getReg .x6 = BitVec.ofNat 64 (nibbleSum idx) := by
      rw [← swarNibbleSum_eq idx]
      unfold swarNibbleSum
      set w0 := idx.extractLsb' 0 64
      set w1 := idx.extractLsb' 64 64
      set mask := (0x0F0F0F0F0F0F0F0F#64 : Word)
      have ha13 : s13.getReg .x6 = w0 &&& mask := by simp [s13, execInstrBr, hs3_12, hs2_12]
      have ha14 : s14.getReg .x7 = w0 >>> 4 := by
        have hw0_13 : s13.getReg .x19 = w0 := by
          rw [(hswar_step s12 (.AND .x6 .x19 .x18) (by simp)).2 .x19 (by decide) (by decide) (by decide) (by decide), hs3_12]
        simp [s14, execInstrBr, hw0_13]
      have ha14_6 : s14.getReg .x6 = w0 &&& mask := by simp [s14, execInstrBr, ha13]
      have ha15 : s15.getReg .x7 = (w0 >>> 4) &&& mask := by
        have hm14 : s14.getReg .x18 = mask := by
          rw [(hswar_step _ _ (by simp)).2 .x18 (by decide) (by decide) (by decide) (by decide),
              (hswar_step _ _ (by simp)).2 .x18 (by decide) (by decide) (by decide) (by decide), hs2_12]
        simp [s15, execInstrBr, ha14, hm14]
      have ha15_6 : s15.getReg .x6 = w0 &&& mask := by simp [s15, execInstrBr, ha14_6]
      have ha16 : s16.getReg .x6 = (w0 &&& mask) + ((w0 >>> 4) &&& mask) := by
        simp [s16, execInstrBr, ha15_6, ha15]
      have hm16 : s16.getReg .x18 = mask := by
        iterate 4 rw [(hswar_step _ _ (by simp)).2 .x18 (by decide) (by decide) (by decide) (by decide)]
        exact hs2_12
      have hw1_16 : s16.getReg .x20 = w1 := by
        iterate 4 rw [(hswar_step _ _ (by simp)).2 .x20 (by decide) (by decide) (by decide) (by decide)]
        exact hs4_12
      have ha17 : s17.getReg .x28 = w1 &&& mask := by simp [s17, execInstrBr, hw1_16, hm16]
      have ha17_6 : s17.getReg .x6 = (w0 &&& mask) + ((w0 >>> 4) &&& mask) := by simp [s17, execInstrBr, ha16]
      have ha18 : s18.getReg .x29 = w1 >>> 4 := by
        have hw1_17 : s17.getReg .x20 = w1 := by
          rw [(hswar_step _ _ (by simp)).2 .x20 (by decide) (by decide) (by decide) (by decide), hw1_16]
        simp [s18, execInstrBr, hw1_17]
      have ha18_28 : s18.getReg .x28 = w1 &&& mask := by simp [s18, execInstrBr, ha17]
      have ha18_6 : s18.getReg .x6 = (w0 &&& mask) + ((w0 >>> 4) &&& mask) := by simp [s18, execInstrBr, ha17_6]
      have ha19 : s19.getReg .x29 = (w1 >>> 4) &&& mask := by
        have hm18 : s18.getReg .x18 = mask := by
          iterate 2 rw [(hswar_step _ _ (by simp)).2 .x18 (by decide) (by decide) (by decide) (by decide)]
          exact hm16
        simp [s19, execInstrBr, ha18, hm18]
      have ha19_28 : s19.getReg .x28 = w1 &&& mask := by simp [s19, execInstrBr, ha18_28]
      have ha19_6 : s19.getReg .x6 = (w0 &&& mask) + ((w0 >>> 4) &&& mask) := by simp [s19, execInstrBr, ha18_6]
      have ha20 : s20.getReg .x28 = (w1 &&& mask) + ((w1 >>> 4) &&& mask) := by
        simp [s20, execInstrBr, ha19_28, ha19]
      have ha20_6 : s20.getReg .x6 = (w0 &&& mask) + ((w0 >>> 4) &&& mask) := by simp [s20, execInstrBr, ha19_6]
      set b0 := (w0 &&& mask) + ((w0 >>> 4) &&& mask)
      set b1 := (w1 &&& mask) + ((w1 >>> 4) &&& mask)
      have ha21 : s21.getReg .x6 = b0 + b1 := by simp [s21, execInstrBr, ha20_6, ha20]
      set t1 := b0 + b1
      have ha22 : s22.getReg .x7 = t1 >>> 32 := by simp [s22, execInstrBr, ha21]
      have ha22_6 : s22.getReg .x6 = t1 := by simp [s22, execInstrBr, ha21]
      have ha23 : s23.getReg .x6 = t1 + (t1 >>> 32) := by simp [s23, execInstrBr, ha22_6, ha22]
      set t2 := t1 + (t1 >>> 32)
      have ha24 : s24.getReg .x7 = t2 >>> 16 := by simp [s24, execInstrBr, ha23]
      have ha24_6 : s24.getReg .x6 = t2 := by simp [s24, execInstrBr, ha23]
      have ha25 : s25.getReg .x6 = t2 + (t2 >>> 16) := by simp [s25, execInstrBr, ha24_6, ha24]
      set t3 := t2 + (t2 >>> 16)
      have ha26 : s26.getReg .x28 = t3 &&& 0xFF#64 := by
        simp [s26, execInstrBr, ha25, signExtend12_255]
      have ha26_6 : s26.getReg .x6 = t3 := by simp [s26, execInstrBr, ha25]
      have ha27 : s27.getReg .x7 = t3 >>> 8 := by simp [s27, execInstrBr, ha26_6]
      have ha27_28 : s27.getReg .x28 = t3 &&& 0xFF#64 := by simp [s27, execInstrBr, ha26]
      have ha28 : s28.getReg .x7 = (t3 >>> 8) &&& 0xFF#64 := by
        simp [s28, execInstrBr, ha27, signExtend12_255]
      have ha28_28 : s28.getReg .x28 = t3 &&& 0xFF#64 := by simp [s28, execInstrBr, ha27_28]
      have ha29 : s29.getReg .x6 = (t3 &&& 0xFF#64) + ((t3 >>> 8) &&& 0xFF#64) := by
        simp [s29, execInstrBr, ha28_28, ha28]
      simp [s30, execInstrBr, ha29]; rfl
    have ht2_30 : s30.getReg .x7 = 160#64 := by
      simp [s30, execInstrBr]; decide
    have hns_iff : (BitVec.ofNat 64 (nibbleSum idx) = 160#64) ↔ nibbleSum idx = targetSum := by
      have hle : nibbleSum idx ≤ 480 := by
        have hns : nibbleSum idx = ∑ k : Fin 32, nibble idx k := rfl
        rw [hns]
        calc ∑ k : Fin 32, nibble idx k ≤ ∑ _k : Fin 32, 15 :=
              Finset.sum_le_sum fun k _ => by have := nibble_lt idx k; omega
          _ = 480 := by simp
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have h160 : (160#64).toNat = 160 := rfl
        rw [h160] at this; exact this
      · intro h; rw [h]; rfl
    by_cases hsum : nibbleSum idx = targetSum
    · have hneq_s : (nibbleSum idx != targetSum) = false := by simp [hsum]
      rw [hneq_s]; simp only [Bool.false_eq_true, ↓reduceIte]
      have heq30 : s30.getReg .x6 = s30.getReg .x7 := by rw [ht1_30, ht2_30]; exact hns_iff.2 hsum
      have hp31 : s31.pc = pcAt 31 := by simp [s31, execInstrBr, heq30, hp30, pcAt_add_4]
      have hc31 : s31.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc30
      have hmem31 : s31.mem = s9.mem := by
        rw [show s31.mem = s30.mem from mem_execInstrBr_bne .., hswar_mem]
        simp [s12, s11, s10, execInstrBr]
      have hs0_31 : s31.getReg .x8 = dataBase := by
        rw [show s31.getReg .x8 = s30.getReg .x8 from getReg_execInstrBr_bne ..,
          hswar_reg .x8 (by decide) (by decide) (by decide) (by decide)]
        simp [s12, execInstrBr, hs0_11]
      have hs1_31 : s31.getReg .x9 = publicKeyBase := by
        rw [show s31.getReg .x9 = s30.getReg .x9 from getReg_execInstrBr_bne ..,
          hswar_reg .x9 (by decide) (by decide) (by decide) (by decide),
          getReg_execInstrBr_ne (s := s11) (by decide),
          getReg_execInstrBr_ne (s := s10) (by decide),
          getReg_execInstrBr_ne (s := s9) (by decide), hr9, hs1_8]
      have ht0_31 : s31.getReg .x5 = 1#64 := by
        rw [show s31.getReg .x5 = s30.getReg .x5 from getReg_execInstrBr_bne ..,
          hswar_reg .x5 (by decide) (by decide) (by decide) (by decide),
          getReg_execInstrBr_ne (s := s11) (by decide),
          getReg_execInstrBr_ne (s := s10) (by decide),
          getReg_execInstrBr_ne (s := s9) (by decide), hr9, ht0_8]
      have hs3_31 : s31.getReg .x19 = idx.extractLsb' 0 64 := by
        rw [show s31.getReg .x19 = s30.getReg .x19 from getReg_execInstrBr_bne ..,
          hswar_reg .x19 (by decide) (by decide) (by decide) (by decide), hs3_12]
      have hs4_31 : s31.getReg .x20 = idx.extractLsb' 64 64 := by
        rw [show s31.getReg .x20 = s30.getReg .x20 from getReg_execInstrBr_bne ..,
          hswar_reg .x20 (by decide) (by decide) (by decide) (by decide), hs4_12]
      -- Phase 4: [31..37] + [38] (8 steps)
      have ⟨h31, hc32, hp32⟩ := hpure 31 (.ADDI .x22 .x9 0x40#12) s31 573 hc31 hp31 (by omega) (by decide) trivial
      rw [h31]; set s32 := execInstrBr s31 (.ADDI .x22 .x9 0x40#12)
      have ⟨h32, hc33, hp33⟩ := hpure 32 (.ADDI .x12 .x8 0x100#12) s32 572 hc32 hp32 (by omega) (by decide) trivial
      rw [h32]; set s33 := execInstrBr s32 (.ADDI .x12 .x8 0x100#12)
      have ⟨h33, hc34, hp34⟩ := hpure 33 (.ADDI .x11 .x0 160#12) s33 571 hc33 hp33 (by omega) (by decide) trivial
      rw [h33]; set s34 := execInstrBr s33 (.ADDI .x11 .x0 160#12)
      have h34 := execute_step_simple (fuel := 570) hc34 hp34 (by omega)
        (by decide : verifierProg[34]? = some (.LUI .x21 1#20)) (by decide)
      rw [h34]; set s35 := execInstrBr s34 (.LUI .x21 1#20)
      have hc35 : s35.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc34
      have hp35 : s35.pc = pcAt 35 := by simp [s35, execInstrBr, hp34, pcAt_add_4]
      have ⟨h35, hc36, hp36⟩ := hpure 35 (.ADDI .x21 .x21 244#12) s35 569 hc35 hp35 (by omega) (by decide) trivial
      rw [h35]; set s36 := execInstrBr s35 (.ADDI .x21 .x21 244#12)
      have ⟨h36, hc37, hp37⟩ := hpure 36 (.ADDI .x24 .x0 1#12) s36 568 hc36 hp36 (by omega) (by decide) trivial
      rw [h36]; set s37 := execInstrBr s36 (.ADDI .x24 .x0 1#12)
      have ⟨h37, hc38, hp38⟩ := hpure 37 (.ADDI .x10 .x22 0#12) s37 567 hc37 hp37 (by omega) (by decide) trivial
      rw [h37]; set s38 := execInstrBr s37 (.ADDI .x10 .x22 0#12)
      have ⟨h38, hc39, hp39⟩ := hpure 38 (.ADDI .x23 .x0 16#12) s38 566 hc38 hp38 (by omega) (by decide) trivial
      rw [h38]; set s39 := execInstrBr s38 (.ADDI .x23 .x0 16#12)
      rw [show (582 : ℕ) = 1+(1+(1+(1+(1+(1+(1+(1+574))))))) by omega]
      iterate 8 refine RefinesBounded.addCycles_map ?_
      -- Rewrite spec to two 16-chain halves!
      have hspec_split :
          verifyChainsFrom idx σ 32 (fun _ => 0) =
            verifyChainsRange idx σ 0 16 (fun _ => 0) >>= verifyChainsRange idx σ 16 16 := by
        rw [verifyChainsFrom_eq_range idx σ 32 le_rfl]
        simpa using verifyChainsRange_add idx σ 16 16 0 (fun _ => 0)
      rw [hspec_split, bind_assoc]
      set rootCont : (Fin 32 → BitVec 192) → OracleComp Spec Bool := fun tops => do
        let rh ← OptimalOTS.hash (packRoot tops)
        pure (decide (rh.setWidth pkBits = pk))
      -- Sum of nibbles in half 0 and half 1
      set sum0 := ∑ j : Fin 16, (12 + nibble idx ⟨0 + (16 - 16) + j.val, by omega⟩)
      set sum1 := ∑ j : Fin 16, (12 + nibble idx ⟨16 + (16 - 16) + j.val, by omega⟩)
      have hsums : sum0 + sum1 = 544 := by
        have hns : nibbleSum idx = ∑ k : Fin 32, nibble idx k := rfl
        have h32 : ∑ k : Fin 32, nibble idx k =
            (∑ j : Fin 16, nibble idx ⟨0 + (16 - 16) + j.val, by omega⟩) +
            ∑ j : Fin 16, nibble idx ⟨16 + (16 - 16) + j.val, by omega⟩ := by
          have h1 : ∑ k : Fin 32, nibble idx k =
              ∑ i ∈ Finset.range 32, if h : i < 32 then nibble idx ⟨i, h⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < 32 then nibble idx ⟨i, h⟩ else 0) 32]
            exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
          rw [h1, Finset.sum_range_add (fun i => if h : i < 32 then nibble idx ⟨i, h⟩ else 0) 16 16]
          congr 1
        have hs0e : sum0 = 192 + ∑ j : Fin 16, nibble idx ⟨0 + (16 - 16) + j.val, by omega⟩ := by
          simp [sum0, Finset.sum_add_distrib]
        have hs1e : sum1 = 192 + ∑ j : Fin 16, nibble idx ⟨16 + (16 - 16) + j.val, by omega⟩ := by
          simp [sum1, Finset.sum_add_distrib]
        have hsum160 : nibbleSum idx = 160 := hsum
        omega
      -- Continuation after Half 1 (at [66] with half = 0): [66] -> [70..82] (1 + 24 = 25 cycles, 14 fuel)
      have hcont1 : ∀ (tops : Fin 32 → BitVec 192) (s66 : MachineState) (f : ℕ),
          s66.pc = pcAt 66 → 14 ≤ f →
          ChainStateInv pk σ (idx.extractLsb' 64 64) 0#64 tops (16 + 16) 0
            (((idx.extractLsb' (4 * 16) 64) >>> 60) >>> 4) s66 →
          RefinesBounded (execute f s66) (rootCont tops) 25 := by
        intro tops s66 f hp66 hf66 hinv66
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have h66 := execute_step_simple (fuel := f') hinv66.code_eq hp66 (by omega)
          (by decide : verifierProg[66]? = some (.BEQ .x24 .x0 (BitVec.ofInt 13 16))) (by decide)
        rw [h66]; set s70 := execInstrBr s66 (.BEQ .x24 .x0 (BitVec.ofInt 13 16))
        rw [show (25 : ℕ) = 1 + 24 by omega]
        refine RefinesBounded.addCycles_map ?_
        have hpc70 : s70.pc = pcAt 70 := by
          simp only [s70, execInstrBr, hinv66.s8_eq, getReg_x0, beq_self_eq_true, ↓reduceIte,
            MachineState.setPC, hp66]; decide
        have hc70 : s70.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hinv66.code_eq
        have hmem70 : s70.mem = s66.mem := by
          simp only [s70, execInstrBr]; split_ifs <;> rfl
        have hreg70 : ∀ r, s70.getReg r = s66.getReg r := fun r => by
          simp only [s70, execInstrBr]; split_ifs <;> simp [MachineState.getReg_setPC]
        exact exec_phase6 pk tops s70 f' hc70 hpc70
          (by rw [hreg70, hinv66.s0_eq]) (by rw [hreg70, hinv66.s1_eq]) (by rw [hreg70, hinv66.t0_eq])
          (by simpa [MachineState.getMem, hmem70] using hinv66.data16)
          (by simpa [MachineState.getMem, hmem70] using hinv66.pk0)
          (by simpa [MachineState.getMem, hmem70] using hinv66.pk8)
          (fun j i hi => by
            have hrb : readBit s70 (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i =
                readBit s66 (rootBufAddr + BitVec.ofNat 64 (24 * j.val)) i := by
              simp [readBit, MachineState.getByte, MachineState.getMem, hmem70]
            rw [hrb]; exact hinv66.root_bits j (by omega) i hi)
          (by omega)
      -- Continuation after Half 0 (at [66] with half = 1): [66..69, 38] (5 cycles) -> Half 1!
      have hcont0 : ∀ (tops : Fin 32 → BitVec 192) (s66 : MachineState) (f : ℕ),
          s66.pc = pcAt 66 → 5 + (sum1 + 14) ≤ f →
          ChainStateInv pk σ (idx.extractLsb' 64 64) 1#64 tops (0 + 16) 0
            (((idx.extractLsb' (4 * 0) 64) >>> 60) >>> 4) s66 →
          RefinesBounded (execute f s66) (verifyChainsRange idx σ 16 16 tops >>= rootCont)
            (5 + (sum1 + 25)) := by
        intro tops s66 f hp66 hf66 hinv66
        obtain ⟨f5, rfl⟩ : ∃ f5, f = f5 + 5 := ⟨f - 5, by omega⟩
        have h66 := execute_step_simple (fuel := f5 + 4) hinv66.code_eq hp66 (by omega)
          (by decide : verifierProg[66]? = some (.BEQ .x24 .x0 (BitVec.ofInt 13 16))) (by decide)
        rw [h66]; set s67 := execInstrBr s66 (.BEQ .x24 .x0 (BitVec.ofInt 13 16))
        have hne10 : (1#64 == 0#64) = false := by decide
        have hc67 : s67.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hinv66.code_eq
        have hp67 : s67.pc = pcAt 67 := by
          simp [s67, execInstrBr, hinv66.s8_eq, hne10, hp66, pcAt_add_4]
        have ⟨h67, hc68, hp68⟩ := hpure 67 (.ADDI .x24 .x0 0#12) s67 (f5 + 3) hc67 hp67 (by omega) (by decide) trivial
        rw [h67]; set s68 := execInstrBr s67 (.ADDI .x24 .x0 0#12)
        have ⟨h68, hc69, hp69⟩ := hpure 68 (.ADDI .x19 .x20 0#12) s68 (f5 + 2) hc68 hp68 (by omega) (by decide) trivial
        rw [h68]; set s69 := execInstrBr s68 (.ADDI .x19 .x20 0#12)
        have h69 := execute_step_simple (fuel := f5 + 1) hc69 hp69 (by omega)
          (by decide : verifierProg[69]? = some (.JAL .x0 (BitVec.ofInt 21 (-124)))) (by decide)
        rw [h69]; set s38' := execInstrBr s69 (.JAL .x0 (BitVec.ofInt 21 (-124)))
        have hc38' : s38'.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc69
        have hp38' : s38'.pc = pcAt 38 := by
          simp only [s38', execInstrBr, MachineState.setPC, hp69]; decide
        have ⟨h38', hc39', hp39'⟩ := hpure 38 (.ADDI .x23 .x0 16#12) s38' f5 hc38' hp38' (by omega) (by decide) trivial
        rw [h38']; set s39' := execInstrBr s38' (.ADDI .x23 .x0 16#12)
        rw [show 5 + (sum1 + 25) = 1+(1+(1+(1+(1+(sum1 + 25))))) by omega]
        iterate 5 refine RefinesBounded.addCycles_map ?_
        have hmem39' : s39'.mem = s66.mem := by
          calc s39'.mem = s38'.mem := mem_execInstrBr_nonstore trivial
            _ = s69.mem := mem_execInstrBr_nonstore trivial
            _ = s68.mem := mem_execInstrBr_nonstore trivial
            _ = s67.mem := mem_execInstrBr_nonstore trivial
            _ = s66.mem := mem_execInstrBr_nonstore trivial
        have h39'_reg : ∀ r, r ≠ .x0 → r ≠ .x19 → r ≠ .x23 → r ≠ .x24 →
            s39'.getReg r = s66.getReg r := fun r h0 h19 h23 h24 => by
          calc s39'.getReg r = s38'.getReg r := getReg_execInstrBr_ne h23
            _ = s69.getReg r := getReg_execInstrBr_ne h0
            _ = s68.getReg r := getReg_execInstrBr_ne h19
            _ = s67.getReg r := getReg_execInstrBr_ne h24
            _ = s66.getReg r := getReg_execInstrBr_ne trivial
        have hinv39' : ChainStateInv pk σ (idx.extractLsb' 64 64) 0#64 tops (16 + (16 - 16)) 16
            ((idx.extractLsb' (4 * 16) 64) >>> (4 * (16 - 16))) s39' := by
          refine
            { code_eq := hc39'
            , s0_eq := by rw [h39'_reg .x8 (by decide) (by decide) (by decide) (by decide), hinv66.s0_eq]
            , s1_eq := by rw [h39'_reg .x9 (by decide) (by decide) (by decide) (by decide), hinv66.s1_eq]
            , t0_eq := by rw [h39'_reg .x5 (by decide) (by decide) (by decide) (by decide), hinv66.t0_eq]
            , a1_eq := by rw [h39'_reg .x11 (by decide) (by decide) (by decide) (by decide), hinv66.a1_eq]
            , s5_eq := by rw [h39'_reg .x21 (by decide) (by decide) (by decide) (by decide), hinv66.s5_eq]
            , s6_eq := by rw [h39'_reg .x22 (by decide) (by decide) (by decide) (by decide)]; exact hinv66.s6_eq
            , a0_eq := by rw [h39'_reg .x10 (by decide) (by decide) (by decide) (by decide)]; exact hinv66.a0_eq
            , a2_eq := by rw [h39'_reg .x12 (by decide) (by decide) (by decide) (by decide)]; exact hinv66.a2_eq
            , s7_eq := by simp [s39', execInstrBr]
            , s3_eq := by
                have h68_20 : s68.getReg .x20 = idx.extractLsb' 64 64 := by
                  rw [getReg_execInstrBr_ne (s := s67) (r := .x20) (by decide),
                      getReg_execInstrBr_ne (s := s66) (r := .x20) trivial, hinv66.s4_eq]
                have h69_19 : s69.getReg .x19 = idx.extractLsb' 64 64 := by
                  simp [s69, execInstrBr, h68_20]
                rw [getReg_execInstrBr_ne (s := s38') (r := .x19) (by decide),
                    getReg_execInstrBr_ne (s := s69) (r := .x19) (by decide), h69_19]
                rfl
            , s4_eq := by rw [h39'_reg .x20 (by decide) (by decide) (by decide) (by decide), hinv66.s4_eq]
            , s8_eq := by
                have h68_24 : s68.getReg .x24 = 0#64 := by simp [s68, execInstrBr]
                rw [getReg_execInstrBr_ne (s := s38') (r := .x24) (by decide),
                    getReg_execInstrBr_ne (s := s69) (r := .x24) (by decide),
                    getReg_execInstrBr_ne (s := s68) (r := .x24) (by decide), h68_24]
            , data16 := by simpa [MachineState.getMem, hmem39'] using hinv66.data16
            , pk0 := by simpa [MachineState.getMem, hmem39'] using hinv66.pk0
            , pk8 := by simpa [MachineState.getMem, hmem39'] using hinv66.pk8
            , sig_bits := fun i hi => by
                simpa [readBit, MachineState.getByte, MachineState.getMem, hmem39'] using hinv66.sig_bits i hi
            , root_bits := fun j hj i hi => by
                simpa [readBit, MachineState.getByte, MachineState.getMem, hmem39'] using
                  hinv66.root_bits j (by omega) i hi }
        exact exec_half idx pk σ (idx.extractLsb' 64 64) 0#64 16 (Or.inr rfl) rootCont 25 14
          hcont1 16 (by omega) le_rfl tops s39' f5 hp39' (by omega) hinv39'
      -- Initial invariant for Half 0 at s39
      have hmem39 : s39.mem = s9.mem := by
        calc s39.mem = s38.mem := mem_execInstrBr_nonstore trivial
          _ = s37.mem := mem_execInstrBr_nonstore trivial
          _ = s36.mem := mem_execInstrBr_nonstore trivial
          _ = s35.mem := mem_execInstrBr_nonstore trivial
          _ = s34.mem := mem_execInstrBr_nonstore trivial
          _ = s33.mem := mem_execInstrBr_nonstore trivial
          _ = s32.mem := mem_execInstrBr_nonstore trivial
          _ = s31.mem := mem_execInstrBr_nonstore trivial
          _ = s9.mem := hmem31
      have h39_reg : ∀ r, r ≠ .x22 → r ≠ .x12 → r ≠ .x11 → r ≠ .x21 → r ≠ .x24 → r ≠ .x10 → r ≠ .x23 →
          s39.getReg r = s31.getReg r := fun r h22 h12 h11 h21 h24 h10 h23 => by
        calc s39.getReg r = s38.getReg r := getReg_execInstrBr_ne h23
          _ = s37.getReg r := getReg_execInstrBr_ne h10
          _ = s36.getReg r := getReg_execInstrBr_ne h24
          _ = s35.getReg r := getReg_execInstrBr_ne h21
          _ = s34.getReg r := getReg_execInstrBr_ne h21
          _ = s33.getReg r := getReg_execInstrBr_ne h11
          _ = s32.getReg r := getReg_execInstrBr_ne h12
          _ = s31.getReg r := getReg_execInstrBr_ne h22
      have h32_22 : s32.getReg .x22 = sigWordsBase := by
        simp [s32, execInstrBr, hs1_31]; decide
      have hinv39 : ChainStateInv pk σ (idx.extractLsb' 64 64) 1#64 (fun _ => 0) (0 + (16 - 16)) 16
          ((idx.extractLsb' (4 * 0) 64) >>> (4 * (16 - 16))) s39 := by
        refine
          { code_eq := hc39
          , s0_eq := by rw [h39_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_31]
          , s1_eq := by rw [h39_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_31]
          , t0_eq := by rw [h39_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht0_31]
          , a1_eq := by
              have h34_11 : s34.getReg .x11 = 160#64 := by simp [s34, execInstrBr]; decide
              rw [getReg_execInstrBr_ne (s := s38) (r := .x11) (by decide),
                  getReg_execInstrBr_ne (s := s37) (r := .x11) (by decide),
                  getReg_execInstrBr_ne (s := s36) (r := .x11) (by decide),
                  getReg_execInstrBr_ne (s := s35) (r := .x11) (by decide),
                  getReg_execInstrBr_ne (s := s34) (r := .x11) (by decide), h34_11]
          , s5_eq := by
              have h35_21 : s35.getReg .x21 = codeBase := by simp [s35, execInstrBr]; decide
              have h36_21 : s36.getReg .x21 = pcAt 61 := by simp [s36, execInstrBr, h35_21]; decide
              rw [getReg_execInstrBr_ne (s := s38) (r := .x21) (by decide),
                  getReg_execInstrBr_ne (s := s37) (r := .x21) (by decide),
                  getReg_execInstrBr_ne (s := s36) (r := .x21) (by decide), h36_21]
          , s6_eq := by
              rw [getReg_execInstrBr_ne (s := s38) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s37) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s36) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s35) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s34) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s33) (r := .x22) (by decide),
                  getReg_execInstrBr_ne (s := s32) (r := .x22) (by decide), h32_22]
              decide
          , a0_eq := by
              have h37_22 : s37.getReg .x22 = sigWordsBase := by
                rw [getReg_execInstrBr_ne (s := s36) (r := .x22) (by decide),
                    getReg_execInstrBr_ne (s := s35) (r := .x22) (by decide),
                    getReg_execInstrBr_ne (s := s34) (r := .x22) (by decide),
                    getReg_execInstrBr_ne (s := s33) (r := .x22) (by decide),
                    getReg_execInstrBr_ne (s := s32) (r := .x22) (by decide), h32_22]
              have h38_10 : s38.getReg .x10 = sigWordsBase := by simp [s38, execInstrBr, h37_22]
              rw [getReg_execInstrBr_ne (s := s38) (r := .x10) (by decide), h38_10]
              decide
          , a2_eq := by
              have h32_8 : s32.getReg .x8 = dataBase := by
                rw [getReg_execInstrBr_ne (s := s31) (r := .x8) (by decide), hs0_31]
              have h33_12 : s33.getReg .x12 = rootBufAddr := by simp [s33, execInstrBr, h32_8]; decide
              rw [getReg_execInstrBr_ne (s := s38) (r := .x12) (by decide),
                  getReg_execInstrBr_ne (s := s37) (r := .x12) (by decide),
                  getReg_execInstrBr_ne (s := s36) (r := .x12) (by decide),
                  getReg_execInstrBr_ne (s := s35) (r := .x12) (by decide),
                  getReg_execInstrBr_ne (s := s34) (r := .x12) (by decide),
                  getReg_execInstrBr_ne (s := s33) (r := .x12) (by decide), h33_12]
              decide
          , s7_eq := by simp [s39, execInstrBr]
          , s3_eq := by
              rw [h39_reg .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_31]
              rfl
          , s4_eq := by rw [h39_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_31]
          , s8_eq := by
              have h37_24 : s37.getReg .x24 = 1#64 := by simp [s37, execInstrBr]
              rw [getReg_execInstrBr_ne (s := s38) (r := .x24) (by decide),
                  getReg_execInstrBr_ne (s := s37) (r := .x24) (by decide), h37_24]
          , data16 := by simpa [MachineState.getMem, hmem39] using hd16_9
          , pk0 := by simpa [MachineState.getMem, hmem39] using hpk0_9
          , pk8 := by simpa [MachineState.getMem, hmem39] using hpk8_9
          , sig_bits := fun i hi => by
              simpa [readBit, MachineState.getByte, MachineState.getMem, hmem39] using hsig_9 i hi
          , root_bits := fun j hj => by omega }
      have hhalf0 := exec_half idx pk σ (idx.extractLsb' 64 64) 1#64 0 (Or.inl rfl)
        (fun tops => verifyChainsRange idx σ 16 16 tops >>= rootCont)
        (5 + (sum1 + 25)) (5 + (sum1 + 14)) hcont0 16 (by omega) le_rfl (fun _ => 0)
        s39 566 hp39 (by omega) hinv39
      have hfinal := hhalf0.mono (C₂ := 574) (by omega)
      refine hfinal.congr_spec ?_
      change (verifyChainsRange idx σ 0 16 (fun _ => 0) >>= fun x =>
          verifyChainsRange idx σ 16 16 x >>= fun tops =>
          OptimalOTS.hash (packRoot tops) >>= fun rh => pure (decide (rh.setWidth pkBits = pk))) = _
      exact congrArg (Bind.bind (verifyChainsRange idx σ 0 16 (fun _ => 0))) <| funext fun x =>
        congrArg (Bind.bind (verifyChainsRange idx σ 16 16 x)) <| funext fun tops =>
        congrArg (Bind.bind (OptimalOTS.hash (packRoot tops))) <| funext fun rh =>
        congrArg pure (by congr 1)
    · have hneq_s : (nibbleSum idx != targetSum) = true := by simp [hsum]
      rw [hneq_s]; simp only [↓reduceIte]
      have hne30 : s30.getReg .x6 ≠ s30.getReg .x7 := by
        rw [ht1_30, ht2_30]; intro h; exact hsum (hns_iff.1 h)
      have hp31 : s31.pc = pcAt 83 := by
        simp only [s31, execInstrBr, bne_iff_ne, ne_eq, hne30, not_false_eq_true, ↓reduceIte,
          MachineState.setPC, hp30]
        decide
      have hc31 : s31.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc30
      rw [exec_reject hc31 hp31 (by omega)]
      exact (RefinesBounded.pure_some false 3).mono (by omega)
  · have hneq_true : (σ.length != sigBits) = true := by simp [hlen]
    rw [hneq_true]; simp only [↓reduceIte]
    have hne2 : s2.getReg .x13 ≠ s2.getReg .x6 := by
      rw [ha3_2, ht1_2]; intro h; exact hlen (hlen_iff.1 h)
    have hp3 : s3.pc = pcAt 83 := by
      simp only [s3, execInstrBr, bne_iff_ne, ne_eq, hne2, not_false_eq_true, ↓reduceIte,
        MachineState.setPC, hp2]
      decide
    have hc3 : s3.code = loadProgram codeBase verifierProg := code_execInstrBr_eq hc2
    rw [exec_reject hc3 hp3 (by omega)]
    exact (RefinesBounded.pure_some false 3).mono (by omega)

/-- The complete `Riscv.Submission`. -/
noncomputable def rvSubmission : Riscv.Submission where
  scheme := scheme
  image := verifierImage
  fuel _ _ _ := fuelBound

theorem rvSubmission_implements : rvSubmission.Implements :=
  ⟨verifierImage_valid, fun pk m σ => (execute_refines_bounded pk m σ).1⟩

theorem rvSubmission_cycles : rvSubmission.CyclesAtMost claimCycles :=
  fun pk m σ b c hmem => (execute_refines_bounded pk m σ).2 b c hmem

end Submissions.UpperRiscv

