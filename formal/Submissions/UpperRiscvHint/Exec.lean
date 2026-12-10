import Submissions.UpperRiscvHint.Bits

/-!
# One run of the machine as a pure function

`execute` is an oracle computation. Along one path every HASH call receives one answer, so a path
is a pure run `mrun ans` in which the `j`-th HASH call, made in state `s`, receives `ans j s`.
Both semantics the certificate uses are of this form: a path of `support` (any answers) and the
evaluation under a fixed total oracle (`ans j s = O (hashInput s)`).
-/

open OracleSpec OracleComp RiscvZkvm.Rv64 OptimalOTS.Riscv OptimalOTS.RiscvHint

noncomputable section

namespace Submissions.UpperRiscvHint

/-- The answer of the `j`-th HASH call, made in state `s`. -/
abbrev Ans := ℕ → MachineState → BitVec OptimalOTS.hashBits

/-- `execute` with the oracle answers supplied by `ans`; `j` counts the HASH calls made. -/
def mrun (ans : Ans) : ℕ → ℕ → MachineState → Outcome
  | _, 0, _ => none
  | j, fuel + 1, s =>
    match s.code s.pc with
    | none => none
    | some instruction =>
      if !admittedInstruction instruction then none else
      match instruction with
      | .ECALL =>
        if s.getReg .x5 = 0 then
          if s.getReg .x10 = 0 then some (false, 1) else
          if s.getReg .x10 = 1 then some (true, 1) else none
        else if s.getReg .x5 = hashCall then
          if hashArgumentsValid s then
            addCycles (OptimalOTS.blockCost (hashInput s).1)
              (mrun ans (j + 1) fuel (writeHash s (ans j s)))
          else none
        else none
      | _ => match step s with
        | none => none
        | some next => addCycles 1 (mrun ans j fuel next)

/-! ## One step -/

theorem execute_succ_regular (n : ℕ) (s : MachineState) (i : Instr)
    (fetch : s.code s.pc = some i) (admitted : admittedInstruction i = true)
    (ordinary : i ≠ .ECALL) :
    execute (n + 1) s = match step s with
      | none => pure none
      | some next => addCycles 1 <$> execute n next := by
  rw [execute, fetch]
  simp only [admitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases i <;> first | exact absurd rfl ordinary | rfl

theorem execute_succ_ecall (n : ℕ) (s : MachineState) (fetch : s.code s.pc = some .ECALL) :
    execute (n + 1) s =
      if s.getReg .x5 = 0 then
        if s.getReg .x10 = 0 then pure (some (false, 1)) else
        if s.getReg .x10 = 1 then pure (some (true, 1)) else pure none
      else if s.getReg .x5 = hashCall then
        if hashArgumentsValid s then
          OptimalOTS.hash (hashInput s).2 >>= fun answer =>
            addCycles (OptimalOTS.blockCost (hashInput s).1) <$> execute n (writeHash s answer)
        else pure none
      else pure none := by
  rw [execute, fetch]
  simp only [admittedInstruction, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem execute_succ_fault (n : ℕ) (s : MachineState)
    (h : s.code s.pc = none ∨ ∃ i, s.code s.pc = some i ∧ admittedInstruction i = false) :
    execute (n + 1) s = pure none := by
  rcases h with h | ⟨i, fetch, bad⟩
  · rw [execute, h]
  · rw [execute, fetch]; simp [bad]

theorem mrun_succ_regular (ans : Ans) (j n : ℕ) (s : MachineState) (i : Instr)
    (fetch : s.code s.pc = some i) (admitted : admittedInstruction i = true)
    (ordinary : i ≠ .ECALL) :
    mrun ans j (n + 1) s = match step s with
      | none => none
      | some next => addCycles 1 (mrun ans j n next) := by
  rw [mrun, fetch]
  simp only [admitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem mrun_succ_ecall (ans : Ans) (j n : ℕ) (s : MachineState)
    (fetch : s.code s.pc = some .ECALL) :
    mrun ans j (n + 1) s =
      if s.getReg .x5 = 0 then
        if s.getReg .x10 = 0 then some (false, 1) else
        if s.getReg .x10 = 1 then some (true, 1) else none
      else if s.getReg .x5 = hashCall then
        if hashArgumentsValid s then
          addCycles (OptimalOTS.blockCost (hashInput s).1)
            (mrun ans (j + 1) n (writeHash s (ans j s)))
        else none
      else none := by
  rw [mrun, fetch]
  simp only [admittedInstruction, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem mrun_succ_fault (ans : Ans) (j n : ℕ) (s : MachineState)
    (h : s.code s.pc = none ∨ ∃ i, s.code s.pc = some i ∧ admittedInstruction i = false) :
    mrun ans j (n + 1) s = none := by
  rcases h with h | ⟨i, fetch, bad⟩
  · rw [mrun, h]
  · rw [mrun, fetch]; simp [bad]

/-! ## Paths of `execute` are pure runs -/

theorem mrun_shift (ans : Ans) : ∀ (n j : ℕ) (s : MachineState),
    mrun ans (j + 1) n s = mrun (fun k => ans (k + 1)) j n s
  | 0, _, _ => rfl
  | n + 1, j, s => by
      cases hcode : s.code s.pc with
      | none =>
        rw [mrun_succ_fault _ _ n s (Or.inl hcode), mrun_succ_fault _ _ n s (Or.inl hcode)]
      | some i =>
        by_cases hadm : admittedInstruction i = true
        · by_cases hE : i = .ECALL
          · subst hE
            rw [mrun_succ_ecall _ _ n s hcode, mrun_succ_ecall _ _ n s hcode,
              mrun_shift ans n (j + 1)]
          · rw [mrun_succ_regular _ _ n s i hcode hadm hE,
              mrun_succ_regular _ _ n s i hcode hadm hE]
            cases step s with
            | none => rfl
            | some next => exact congrArg (addCycles 1) (mrun_shift ans n j next)
        · have hbad : admittedInstruction i = false := by simpa using hadm
          rw [mrun_succ_fault _ _ n s (Or.inr ⟨i, hcode, hbad⟩),
            mrun_succ_fault _ _ n s (Or.inr ⟨i, hcode, hbad⟩)]

/-- Every outcome in the support of `execute` is a pure run on some sequence of answers. -/
theorem mem_support_execute : ∀ (n : ℕ) (s : MachineState) (x : Outcome),
    x ∈ support (execute n s) →
      ∃ as : ℕ → BitVec OptimalOTS.hashBits, x = mrun (fun j _ => as j) 0 n s
  | 0, s, x, h => by
      rw [execute, mem_support_pure_iff] at h
      exact ⟨fun _ => 0, h⟩
  | n + 1, s, x, h => by
      cases hcode : s.code s.pc with
      | none =>
        rw [execute_succ_fault n s (Or.inl hcode), mem_support_pure_iff] at h
        exact ⟨fun _ => 0, by rw [h, mrun_succ_fault _ _ n s (Or.inl hcode)]⟩
      | some i =>
        by_cases hadm : admittedInstruction i = true
        · by_cases hE : i = .ECALL
          · subst hE
            rw [execute_succ_ecall n s hcode] at h
            by_cases h5 : s.getReg .x5 = 0
            · rw [if_pos h5] at h
              refine ⟨fun _ => 0, ?_⟩
              rw [mrun_succ_ecall _ _ n s hcode, if_pos h5]
              by_cases h10 : s.getReg .x10 = 0
              · rw [if_pos h10, mem_support_pure_iff] at h
                rw [if_pos h10, h]
              · rw [if_neg h10] at h ⊢
                by_cases h10' : s.getReg .x10 = 1
                · rw [if_pos h10', mem_support_pure_iff] at h
                  rw [if_pos h10', h]
                · rw [if_neg h10', mem_support_pure_iff] at h
                  rw [if_neg h10', h]
            · rw [if_neg h5] at h
              by_cases h5' : s.getReg .x5 = hashCall
              · rw [if_pos h5'] at h
                by_cases hv : hashArgumentsValid s = true
                · rw [if_pos hv, mem_support_bind_iff] at h
                  obtain ⟨a, -, ha⟩ := h
                  rw [support_map] at ha
                  obtain ⟨y, hy, rfl⟩ := ha
                  obtain ⟨as, rfl⟩ := mem_support_execute n _ y hy
                  refine ⟨fun k => match k with | 0 => a | k + 1 => as k, ?_⟩
                  rw [mrun_succ_ecall _ _ n s hcode, if_neg h5, if_pos h5', if_pos hv,
                    mrun_shift]
                · rw [if_neg hv, mem_support_pure_iff] at h
                  exact ⟨fun _ => 0, by
                    rw [mrun_succ_ecall _ _ n s hcode, if_neg h5, if_pos h5', if_neg hv, h]⟩
              · rw [if_neg h5', mem_support_pure_iff] at h
                exact ⟨fun _ => 0, by
                  rw [mrun_succ_ecall _ _ n s hcode, if_neg h5, if_neg h5', h]⟩
          · rw [execute_succ_regular n s i hcode hadm hE] at h
            cases hstep : step s with
            | none =>
              rw [hstep] at h
              change x ∈ support (pure none : OracleComp OptimalOTS.Spec Outcome) at h
              rw [mem_support_pure_iff] at h
              exact ⟨fun _ => 0, by
                rw [mrun_succ_regular _ _ n s i hcode hadm hE, hstep, h]⟩
            | some next =>
              rw [hstep] at h
              change x ∈ support (addCycles 1 <$> execute n next) at h
              rw [support_map] at h
              obtain ⟨y, hy, rfl⟩ := h
              obtain ⟨as, rfl⟩ := mem_support_execute n _ y hy
              exact ⟨as, by rw [mrun_succ_regular _ _ n s i hcode hadm hE, hstep]⟩
        · have hbad : admittedInstruction i = false := by simpa using hadm
          rw [execute_succ_fault n s (Or.inr ⟨i, hcode, hbad⟩), mem_support_pure_iff] at h
          exact ⟨fun _ => 0, by rw [h, mrun_succ_fault _ _ n s (Or.inr ⟨i, hcode, hbad⟩)]⟩

/-- The answers of a fixed total oracle. -/
def ansO (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) : Ans := fun _ s => O (hashInput s)

theorem evalWithOracle_map {α β : Type} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (f : α → β) (oa : OracleComp OptimalOTS.Spec α) (b : β) :
    b ∈ evalWithOracle O (f <$> oa) ↔ ∃ a ∈ evalWithOracle O oa, f a = b := by
  simp [evalWithOracle]

/-- Under a fixed total oracle `execute` has one outcome, the pure run on that oracle's answers. -/
theorem mem_eval_execute (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ∀ (n j : ℕ) (s : MachineState) (x : Outcome),
      x ∈ evalWithOracle O (execute n s) → x = mrun (ansO O) j n s
  | 0, j, s, x, h => by
      rw [execute, evalWithOracle_pure] at h
      exact h
  | n + 1, j, s, x, h => by
      cases hcode : s.code s.pc with
      | none =>
        rw [execute_succ_fault n s (Or.inl hcode), evalWithOracle_pure] at h
        rw [mrun_succ_fault _ _ n s (Or.inl hcode)]
        exact h
      | some i =>
        by_cases hadm : admittedInstruction i = true
        · by_cases hE : i = .ECALL
          · subst hE
            rw [execute_succ_ecall n s hcode] at h
            rw [mrun_succ_ecall _ _ n s hcode]
            by_cases h5 : s.getReg .x5 = 0
            · rw [if_pos h5] at h ⊢
              by_cases h10 : s.getReg .x10 = 0
              · rw [if_pos h10, evalWithOracle_pure] at h
                rw [if_pos h10]; exact h
              · rw [if_neg h10] at h ⊢
                by_cases h10' : s.getReg .x10 = 1
                · rw [if_pos h10', evalWithOracle_pure] at h
                  rw [if_pos h10']; exact h
                · rw [if_neg h10', evalWithOracle_pure] at h
                  rw [if_neg h10']; exact h
            · rw [if_neg h5] at h ⊢
              by_cases h5' : s.getReg .x5 = hashCall
              · rw [if_pos h5'] at h ⊢
                by_cases hv : hashArgumentsValid s = true
                · rw [if_pos hv, evalWithOracle_bind] at h
                  rw [if_pos hv]
                  obtain ⟨a, ha, hx⟩ := h
                  rw [evalWithOracle_hash] at ha
                  rw [evalWithOracle_map] at hx
                  obtain ⟨y, hy, rfl⟩ := hx
                  rw [mem_eval_execute O n (j + 1) _ y hy, ha]
                  rfl
                · rw [if_neg hv, evalWithOracle_pure] at h
                  rw [if_neg hv]; exact h
              · rw [if_neg h5', evalWithOracle_pure] at h
                rw [if_neg h5']; exact h
          · rw [execute_succ_regular n s i hcode hadm hE] at h
            rw [mrun_succ_regular _ _ n s i hcode hadm hE]
            cases hstep : step s with
            | none =>
              rw [hstep] at h
              change x ∈ evalWithOracle O (pure none) at h
              rw [evalWithOracle_pure] at h
              exact h
            | some next =>
              rw [hstep] at h
              change x ∈ evalWithOracle O (addCycles 1 <$> execute n next) at h
              rw [evalWithOracle_map] at h
              obtain ⟨y, hy, rfl⟩ := h
              rw [mem_eval_execute O n j _ y hy]
        · have hbad : admittedInstruction i = false := by simpa using hadm
          rw [execute_succ_fault n s (Or.inr ⟨i, hcode, hbad⟩), evalWithOracle_pure] at h
          rw [mrun_succ_fault _ _ n s (Or.inr ⟨i, hcode, hbad⟩)]
          exact h

/-! ## Fuel -/

theorem addCycles_some_imp {k : ℕ} {o o' : Outcome} {r : Bool × ℕ}
    (h : addCycles k o = some r) (ih : ∀ r0, o = some r0 → o' = some r0) :
    addCycles k o' = some r := by
  cases o with
  | none => simp [addCycles] at h
  | some r0 => rw [ih r0 rfl]; exact h

/-- A halted run halts identically with more fuel. -/
theorem mrun_mono (ans : Ans) : ∀ (n k j : ℕ) (s : MachineState) (r : Bool × ℕ),
    mrun ans j n s = some r → mrun ans j (n + k) s = some r
  | 0, k, j, s, r, h => by
      rw [mrun] at h
      cases h
  | n + 1, k, j, s, r, h => by
      rw [Nat.add_right_comm]
      cases hcode : s.code s.pc with
      | none =>
        rw [mrun_succ_fault _ _ n s (Or.inl hcode)] at h
        cases h
      | some i =>
        by_cases hadm : admittedInstruction i = true
        · by_cases hE : i = .ECALL
          · subst hE
            rw [mrun_succ_ecall _ _ n s hcode] at h
            rw [mrun_succ_ecall _ _ (n + k) s hcode]
            split_ifs at h ⊢
            all_goals first
              | exact h
              | cases h
              | exact addCycles_some_imp h (fun r0 => mrun_mono ans n k (j + 1) _ r0)
          · rw [mrun_succ_regular _ _ n s i hcode hadm hE] at h
            rw [mrun_succ_regular _ _ (n + k) s i hcode hadm hE]
            cases hstep : step s with
            | none => rw [hstep] at h; cases h
            | some next =>
              rw [hstep] at h
              exact addCycles_some_imp h (fun r0 => mrun_mono ans n k j next r0)
        · have hbad : admittedInstruction i = false := by simpa using hadm
          rw [mrun_succ_fault _ _ n s (Or.inr ⟨i, hcode, hbad⟩)] at h
          cases h

end Submissions.UpperRiscvHint
