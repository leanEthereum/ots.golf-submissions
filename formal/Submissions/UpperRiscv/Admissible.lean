import Mathlib.Data.BitVec
import Mathlib.Tactic
import OptimalOTS.Model
import OptimalOTS.OracleAlgorithm
import Submissions.UpperRiscv.Valid
import Submissions.UpperRiscv.SchemeDef
import Submissions.UpperRiscv.OracleTools

/-!
# Admissibility of the 32-chain 160-bit OTS scheme

Proves all 8 fields of `scheme.Admissible`:
* `correct`: perfect correctness on every public-key-dependent message choice.
* `verifyDeterministic`: verification makes no uniform-sampling queries.
* `signingFailure`: at most `1 / 2 ^ 128` via `(8191 / 8192) ^ (2 ^ 20) ≤ 2 ^ (-128)`.
* `signatureSize`: every output signature has length `5248 ≤ 5504`.
* `rejectsOversized`: every signature of length `> 5504` is rejected immediately.
* `keygenCost`: `524 ≤ 2 ^ 20`.
* `signCost`: `2 ^ 20 ≤ 2 ^ 20`.
* `verifyCost`: `205 ≤ 2 ^ 20`.
-/

open OptimalOTS OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

set_option linter.constructorNameAsVariable false

namespace Submissions.UpperRiscv

private theorem trials_eq_signBudget : trials = signBudget := rfl
private theorem trials_eq_pow : trials = 2 ^ 20 := rfl
private theorem verifyBudget_eq : verifyBudget = 2 ^ 20 := rfl
private theorem keygenBudget_eq : keygenBudget = 2 ^ 20 := rfl

private theorem nibbleSum_eq_sum (x : BitVec 128) :
    nibbleSum x = ∑ k : Fin 32, nibble x k := rfl

attribute [local irreducible] keygenBudget signBudget verifyBudget trials nibbleSum

/-! ## Determinism and cost bounds -/

private theorem blockCost_160 : blockCost 160 = 1 := by decide
private theorem blockCost_384 : blockCost 384 = 1 := by decide
private theorem blockCost_6144 : blockCost 6144 = 12 := by decide

theorem deterministic_chainEval (n : ℕ) (x : BitVec 160) : Deterministic (chainEval n x) := by
  induction n generalizing x with
  | zero => exact deterministic_hash x
  | succ n ih => exact deterministic_bind (deterministic_hash x) fun _ => ih _

theorem deterministic_verifyChainsFrom (idx : BitVec 128) (σ : List Bool) :
    ∀ rem acc, Deterministic (verifyChainsFrom idx σ rem acc) := by
  intro rem
  induction rem with
  | zero => intro acc; exact deterministic_pure acc
  | succ rem ih =>
    intro acc
    unfold verifyChainsFrom
    dsimp only
    split_ifs
    · exact deterministic_bind (deterministic_chainEval _ _) fun _ => ih _
    · exact deterministic_pure acc

theorem scheme_verifyDeterministic : scheme.VerifyDeterministic := by
  intro pk m σ
  unfold scheme schemeVerify
  dsimp only
  by_cases hlen : (σ.length != sigBits) = true
  · rw [if_pos hlen]; exact deterministic_pure false
  · rw [if_neg hlen]
    refine deterministic_bind (deterministic_hash _) fun idxHash => ?_
    by_cases hbad : (nibbleSum (idxHash.setWidth 128) != targetSum) = true
    · rw [if_pos hbad]; exact deterministic_pure false
    · rw [if_neg hbad]
      refine deterministic_bind (deterministic_verifyChainsFrom _ _ _ _) fun _ => ?_
      refine deterministic_bind (deterministic_hash _) fun _ => deterministic_pure _

theorem costAtMost_chainEval (n : ℕ) (x : BitVec 160) : CostAtMost (chainEval n x) (n + 1) := by
  induction n generalizing x with
  | zero =>
    unfold chainEval
    have h := costAtMost_hash x
    rw [blockCost_160] at h
    exact h
  | succ n ih =>
    unfold chainEval
    have h1 := costAtMost_hash x
    rw [blockCost_160] at h1
    simpa [Nat.add_comm] using costAtMost_bind h1 fun h => ih (h.setWidth 160)

theorem costAtMost_verifyChainsFrom (idx : BitVec 128) (σ : List Bool) :
    ∀ (rem : ℕ) (hrem : rem ≤ 32) (acc : Fin 32 → BitVec 192),
      CostAtMost (verifyChainsFrom idx σ rem acc)
        (∑ k : Fin 32, if 32 - rem ≤ k.val then nibble idx k + 1 else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc
    have h0 : (∑ k : Fin 32, if 32 - 0 ≤ k.val then nibble idx k + 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have := k.isLt; simp [show ¬ (32 - 0 ≤ k.val) by omega]
    rw [h0]
    exact costAtMost_pure acc 0
  | succ rem ih =>
    intro hrem acc
    unfold verifyChainsFrom
    dsimp only
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk]
    let k₀ : Fin 32 := ⟨31 - rem, hk⟩
    have hsum : (∑ k : Fin 32, if 32 - (rem + 1) ≤ k.val then nibble idx k + 1 else 0) =
        (nibble idx k₀ + 1) +
        (∑ k : Fin 32, if 32 - rem ≤ k.val then nibble idx k + 1 else 0) := by
      have h1 : ∀ k : Fin 32,
          (if 32 - (rem + 1) ≤ k.val then nibble idx k + 1 else 0) =
          (if k = k₀ then nibble idx k + 1 else 0) +
          (if 32 - rem ≤ k.val then nibble idx k + 1 else 0) := by
        intro k
        by_cases hkeq : k = k₀
        · subst hkeq
          rw [if_pos (by change 32 - (rem + 1) ≤ 31 - rem; omega), if_pos rfl,
            if_neg (by change ¬ (32 - rem ≤ 31 - rem); omega), add_zero]
        · have hkne : k.val ≠ 31 - rem := fun h => hkeq (Fin.ext h)
          rw [if_neg hkeq, zero_add]
          by_cases hge : 32 - rem ≤ k.val
          · rw [if_pos (by omega), if_pos hge]
          · rw [if_neg (by omega), if_neg hge]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [k₀]
    rw [hsum]
    exact costAtMost_bind (costAtMost_chainEval _ _) fun _ => ih (by omega) _

theorem scheme_verifyCost_205 : scheme.VerifyCostAtMost 205 := by
  intro pk m σ
  unfold scheme schemeVerify
  dsimp only
  by_cases hlen : (σ.length != sigBits) = true
  · rw [if_pos hlen]; exact costAtMost_pure false 205
  · rw [if_neg hlen]
    have hidx : CostAtMost (OptimalOTS.hash (ofBits 128 (σ.take 128) ++ m)) 1 := by
      have h := costAtMost_hash (ofBits 128 (σ.take 128) ++ m)
      have hb : blockCost (128 + msgBits) = 1 := blockCost_384
      rwa [hb] at h
    refine CostAtMost.mono (costAtMost_bind hidx fun idxHash => ?_) (by norm_num : 1 + 204 ≤ 205)
    by_cases hbad : (nibbleSum (idxHash.setWidth 128) != targetSum) = true
    · rw [if_pos hbad]; exact costAtMost_pure false 204
    · rw [if_neg hbad]
      have hsum_eq : nibbleSum (idxHash.setWidth 128) = targetSum := by
        simpa [bne_iff_ne] using hbad
      have hchains := costAtMost_verifyChainsFrom (idxHash.setWidth 128) σ 32 (le_refl 32) (fun _ => 0)
      have h192 : (∑ k : Fin 32, if 32 - 32 ≤ k.val then nibble (idxHash.setWidth 128) k + 1 else 0) = 192 := by
        simp only [Nat.sub_self, Nat.zero_le, if_true, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        rw [← nibbleSum_eq_sum, hsum_eq, targetSum]
      rw [h192] at hchains
      refine CostAtMost.mono (costAtMost_bind hchains fun tops => ?_) (by norm_num : 192 + 12 ≤ 204)
      have hroot : CostAtMost (OptimalOTS.hash (packRoot tops)) 12 := by
        simpa [blockCost_6144] using costAtMost_hash (packRoot tops)
      exact CostAtMost.mono (costAtMost_bind hroot fun _ => costAtMost_pure _ 0) (by norm_num)

theorem scheme_verifyCost : scheme.VerifyCostAtMost verifyBudget :=
  OracleAlgorithm.Scheme.VerifyCostAtMost.mono scheme scheme_verifyCost_205
    (by rw [verifyBudget_eq]; norm_num)

theorem costAtMost_chainBuildAux (rem : ℕ) (x : BitVec 160) (acc : Fin 16 → BitVec 160) :
    CostAtMost (chainBuildAux rem x acc) (rem + 1) := by
  induction rem generalizing x acc with
  | zero =>
    unfold chainBuildAux
    have h1 := costAtMost_hash x
    rw [blockCost_160] at h1
    exact CostAtMost.mono (costAtMost_bind h1 fun _ => costAtMost_pure _ 0) (by omega)
  | succ rem ih =>
    unfold chainBuildAux
    dsimp only
    split_ifs
    · have h1 := costAtMost_hash x
      rw [blockCost_160] at h1
      simpa [Nat.add_comm] using costAtMost_bind h1 fun h => ih (h.setWidth 160) _
    · have h1 := costAtMost_hash x
      rw [blockCost_160] at h1
      exact CostAtMost.mono (costAtMost_bind h1 fun _ => costAtMost_pure _ 0) (by omega)

theorem costAtMost_keygenChainsFrom (rem : ℕ) (skAcc : Fin 32 → Fin 16 → BitVec 160)
    (topAcc : Fin 32 → BitVec 192) :
    CostAtMost (keygenChainsFrom rem skAcc topAcc) (16 * rem) := by
  induction rem generalizing skAcc topAcc with
  | zero => exact costAtMost_pure _ 0
  | succ rem ih =>
    unfold keygenChainsFrom
    dsimp only
    split_ifs
    · refine CostAtMost.mono
        (costAtMost_bind (costAtMost_sampleBits 160) fun seed =>
          costAtMost_bind (costAtMost_chainBuildAux 15 seed _) fun p => ih _ _)
        (by omega)
    · exact costAtMost_pure _ _

theorem scheme_keygenCost_524 : scheme.KeygenCostAtMost 524 := by
  unfold OracleAlgorithm.Scheme.KeygenCostAtMost scheme schemeKeygen
  dsimp only
  have h1 := costAtMost_keygenChainsFrom 32 (fun _ _ => 0) (fun _ => 0)
  refine CostAtMost.mono (costAtMost_bind h1 fun p => ?_) (by norm_num : 16 * 32 + 12 ≤ 524)
  have hroot : CostAtMost (OptimalOTS.hash (packRoot p.2)) 12 := by
    simpa [blockCost_6144] using costAtMost_hash (packRoot p.2)
  exact CostAtMost.mono (costAtMost_bind hroot fun _ => costAtMost_pure _ 0) (by norm_num)

theorem scheme_keygenCost : scheme.KeygenCostAtMost keygenBudget :=
  CostAtMost.mono scheme_keygenCost_524 (by rw [keygenBudget_eq]; norm_num)

theorem costAtMost_schemeSignLoop (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ∀ k tried, CostAtMost (schemeSignLoop sk m k tried) k := by
  intro k
  induction k with
  | zero => intro tried; exact costAtMost_pure none 0
  | succ k ih =>
    intro tried
    unfold schemeSignLoop
    dsimp only
    split_ifs with hc
    · have h0 : CostAtMost (liftM ($[0..((Finset.univ \ tried).card - 1)]) :
          OracleComp Spec (Fin ((Finset.univ \ tried).card - 1 + 1))) 0 :=
        costAtMost_uniformFin _
      have hbody : ∀ j : Fin ((Finset.univ \ tried).card - 1 + 1),
          CostAtMost (do
            let η : Nonce := ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1
            let w ← OptimalOTS.hash (η ++ m)
            let idx := w.setWidth 128
            if nibbleSum idx = targetSum then
              return some (encodeSig η (discloseWords sk idx))
            else
              schemeSignLoop sk m k (insert η tried)) (1 + k) := by
        intro j
        set η : Nonce := ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1
        have hq : CostAtMost (OptimalOTS.hash (η ++ m)) 1 := by
          have h := costAtMost_hash (η ++ m)
          have hb : blockCost (128 + msgBits) = 1 := blockCost_384
          rwa [hb] at h
        refine costAtMost_bind hq fun w => ?_
        by_cases hval : nibbleSum (w.setWidth 128) = targetSum
        · rw [if_pos hval]; exact costAtMost_pure _ k
        · rw [if_neg hval]; exact ih _
      exact CostAtMost.mono (costAtMost_bind h0 hbody) (by omega)
    · exact costAtMost_pure none _

theorem scheme_signCost : scheme.SignCostAtMost signBudget := by
  intro sk m
  rw [← trials_eq_signBudget]
  exact costAtMost_schemeSignLoop sk m trials ∅

/-! ## Signature size and oversized rejection -/

theorem schemeSignLoop_support_length (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ∀ k tried σ, some σ ∈ support (schemeSignLoop sk m k tried) → σ.length = sigBits := by
  intro k
  induction k with
  | zero =>
    intro tried σ h
    simp [schemeSignLoop] at h
  | succ k ih =>
    intro tried σ h
    unfold schemeSignLoop at h
    dsimp only at h
    split_ifs at h with hc
    · rw [support_bind] at h
      simp only [Set.mem_iUnion] at h
      obtain ⟨j, -, h⟩ := h
      rw [support_bind] at h
      simp only [Set.mem_iUnion] at h
      obtain ⟨w, -, h⟩ := h
      split_ifs at h
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
        subst h
        exact length_encodeSig _ _
      · exact ih _ σ h
    · simp at h

theorem scheme_signatureSize : scheme.SignatureSizeAtMost maxSignatureBits := by
  intro sk m σ h
  have hlen := schemeSignLoop_support_length sk m trials ∅ σ h
  rw [hlen]; unfold sigBits maxSignatureBits; norm_num

theorem scheme_rejectsOversized : scheme.RejectsOversized maxSignatureBits := by
  intro pk m σ hgt
  unfold scheme schemeVerify
  dsimp only
  have hne : (σ.length != sigBits) = true := by
    simp only [bne_iff_ne, ne_eq]
    unfold sigBits maxSignatureBits at *; omega
  rw [if_pos hne]
  simp

/-! ## Perfect correctness -/

/-- A cache `c` is consistent with a chain `(ch, top)` on indices `≥ start`. -/
def ChainConsistent (c : Cache) (ch : Fin 16 → BitVec 160) (top : BitVec 192) (start : ℕ) : Prop :=
  ∀ t : Fin 16, start ≤ t.val →
    ∃ w : BitVec hashBits, c ⟨160, ch t⟩ = some w ∧
      (if h : t.val + 1 < 16 then w.setWidth 160 = ch ⟨t.val + 1, h⟩
       else w.setWidth 192 = top)

private theorem chainBuildAux_support :
    ∀ (rem : ℕ) (hrem : rem ≤ 15) (x : BitVec 160) (acc : Fin 16 → BitVec 160) (c : Cache)
      (p : ((Fin 16 → BitVec 160) × BitVec 192) × Cache),
      p ∈ support (run (chainBuildAux rem x acc) c) →
      Cache.Sub c p.2 ∧
      (∀ t : Fin 16, t.val < 15 - rem → p.1.1 t = acc t) ∧
      p.1.1 ⟨15 - rem, by omega⟩ = x ∧
      ChainConsistent p.2 p.1.1 p.1.2 (15 - rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ x acc c p hp
    unfold chainBuildAux at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨w, c₁⟩, hw, hp⟩ := hp
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    have hsub : Cache.Sub c c₁ := sub_of_mem_support_run _ c _ hw
    have hc₁ : c₁ ⟨160, x⟩ = some w := by
      rcases hcq : c ⟨160, x⟩ with _ | v
      · rw [run_hash_none hcq, support_bind] at hw
        simp only [Set.mem_iUnion] at hw
        obtain ⟨u, -, hu⟩ := hw
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact QueryCache.cacheQuery_self _ _ _
      · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact hcq
    refine ⟨hsub, ?_, ?_, ?_⟩
    · intro t ht
      have hne : t ≠ ⟨15, by omega⟩ := fun h => by
        have := congrArg Fin.val h; change t.val = 15 at this; omega
      exact Function.update_of_ne hne x acc
    · exact Function.update_self (⟨15, by omega⟩ : Fin 16) x acc
    · intro t ht
      have ht15 : t = ⟨15, by omega⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
      rw [ht15]
      refine ⟨w, ?_, ?_⟩
      · change c₁ ⟨160, Function.update acc ⟨15, by omega⟩ x ⟨15, by omega⟩⟩ = some w
        rw [Function.update_self]; exact hc₁
      · simp
  | succ rem ih =>
    intro hrem x acc c p hp
    unfold chainBuildAux at hp
    dsimp only at hp
    have ht : 14 - rem < 16 := by omega
    rw [dif_pos ht] at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨w, c₁⟩, hw, hp⟩ := hp
    have hsub₁ : Cache.Sub c c₁ := sub_of_mem_support_run _ c _ hw
    have hc₁ : c₁ ⟨160, x⟩ = some w := by
      rcases hcq : c ⟨160, x⟩ with _ | v
      · rw [run_hash_none hcq, support_bind] at hw
        simp only [Set.mem_iUnion] at hw
        obtain ⟨u, -, hu⟩ := hw
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact QueryCache.cacheQuery_self _ _ _
      · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact hcq
    obtain ⟨hsub₂, hpres, hnext, hcons⟩ := ih (by omega) (w.setWidth 160)
      (Function.update acc ⟨14 - rem, ht⟩ x) c₁ p hp
    have heq14 : 15 - (rem + 1) = 14 - rem := by omega
    refine ⟨hsub₁.trans hsub₂, ?_, ?_, ?_⟩
    · intro t hlt
      have hlt' : t.val < 15 - rem := by omega
      have hne : t ≠ ⟨14 - rem, ht⟩ := fun h => by
        have := congrArg Fin.val h; change t.val = 14 - rem at this; omega
      rw [hpres t hlt', Function.update_of_ne hne]
    · have hlt' : (⟨15 - (rem + 1), by omega⟩ : Fin 16).val < 15 - rem := by dsimp; omega
      rw [hpres ⟨15 - (rem + 1), by omega⟩ hlt']
      have hfin : (⟨15 - (rem + 1), by omega⟩ : Fin 16) = ⟨14 - rem, ht⟩ := Fin.ext heq14
      rw [hfin, Function.update_self]
    · intro t hge
      by_cases hteq : t.val = 14 - rem
      · have hfin : t = ⟨14 - rem, ht⟩ := Fin.ext hteq
        rw [hfin]
        have hlt' : (⟨14 - rem, ht⟩ : Fin 16).val < 15 - rem := by dsimp; omega
        have hpt : p.1.1 ⟨14 - rem, ht⟩ = x := by
          rw [hpres ⟨14 - rem, ht⟩ hlt', Function.update_self]
        refine ⟨w, ?_, ?_⟩
        · rw [hpt]; exact hsub₂ _ _ hc₁
        · have hsucc : 14 - rem + 1 < 16 := by omega
          rw [dif_pos hsucc]
          have hfin' : (⟨14 - rem + 1, hsucc⟩ : Fin 16) = ⟨15 - rem, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin', hnext]
      · exact hcons t (by omega)

private theorem chainBuildAux_noenc :
    ∀ (r : ℕ) (x : BitVec 160) (acc : Fin 16 → BitVec 160) (c' : Cache)
      (p' : ((Fin 16 → BitVec 160) × BitVec 192) × Cache),
      (∀ u : EncInput, c' ⟨128 + msgBits, u⟩ = none) →
      p' ∈ support (run (chainBuildAux r x acc) c') →
      ∀ u : EncInput, p'.2 ⟨128 + msgBits, u⟩ = none := by
  have hne_len : ∀ (x : BitVec 160) (u : EncInput),
      (⟨128 + msgBits, u⟩ : Query) ≠ ⟨160, x⟩ := by
    intro x u h
    have := congrArg Sigma.fst h
    change 128 + msgBits = 160 at this
    unfold msgBits at this; omega
  intro r
  induction r with
  | zero =>
    intro x acc c' p' hn hmem u
    unfold chainBuildAux at hmem
    rw [run_bind, support_bind] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨⟨w, c₂⟩, hw, hmem⟩ := hmem
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    rcases hcq : c' ⟨160, x⟩ with _ | v
    · rw [run_hash_none hcq, support_bind] at hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨w', -, hw'⟩ := hw
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
      obtain ⟨rfl, rfl⟩ := hw'
      dsimp only
      rw [QueryCache.cacheQuery_of_ne _ _ (hne_len x u)]
      exact hn u
    · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact hn u
  | succ r ihr =>
    intro x acc c' p' hn hmem u
    unfold chainBuildAux at hmem
    dsimp only at hmem
    split_ifs at hmem
    · rw [run_bind, support_bind] at hmem
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨⟨w, c₂⟩, hw, hmem⟩ := hmem
      refine ihr _ _ c₂ p' (fun u' => ?_) hmem u
      rcases hcq : c' ⟨160, x⟩ with _ | v
      · rw [run_hash_none hcq, support_bind] at hw
        simp only [Set.mem_iUnion] at hw
        obtain ⟨w', -, hw'⟩ := hw
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
        obtain ⟨rfl, rfl⟩ := hw'
        rw [QueryCache.cacheQuery_of_ne _ _ (hne_len x u')]
        exact hn u'
      · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact hn u'
    · rw [run_bind, support_bind] at hmem
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨⟨w, c₂⟩, hw, hmem⟩ := hmem
      rw [run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      rcases hcq : c' ⟨160, x⟩ with _ | v
      · rw [run_hash_none hcq, support_bind] at hw
        simp only [Set.mem_iUnion] at hw
        obtain ⟨w', -, hw'⟩ := hw
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
        obtain ⟨rfl, rfl⟩ := hw'
        dsimp only
        rw [QueryCache.cacheQuery_of_ne _ _ (hne_len x u)]
        exact hn u
      · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact hn u

private theorem keygenChainsFrom_support :
    ∀ (rem : ℕ) (hrem : rem ≤ 32) (skAcc : Fin 32 → Fin 16 → BitVec 160)
      (topAcc : Fin 32 → BitVec 192) (c : Cache)
      (p : ((Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192)) × Cache),
      (∀ k : Fin 32, k.val < 32 - rem → ChainConsistent c (skAcc k) (topAcc k) 0) →
      (∀ u : EncInput, c ⟨128 + msgBits, u⟩ = none) →
      p ∈ support (run (keygenChainsFrom rem skAcc topAcc) c) →
      Cache.Sub c p.2 ∧
      (∀ k : Fin 32, ChainConsistent p.2 (p.1.1 k) (p.1.2 k) 0) ∧
      (∀ u : EncInput, p.2 ⟨128 + msgBits, u⟩ = none) := by
  intro rem
  induction rem with
  | zero =>
    intro _ skAcc topAcc c p hprev hnoenc hp
    unfold keygenChainsFrom at hp
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨Cache.Sub.refl c, fun k => hprev k k.isLt, hnoenc⟩
  | succ rem ih =>
    intro hrem skAcc topAcc c p hprev hnoenc hp
    unfold keygenChainsFrom at hp
    dsimp only at hp
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk] at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨seed, c₀⟩, hseed, hp⟩ := hp
    have hc₀ : c₀ = c := by
      unfold sampleBits at hseed
      rw [run_liftM, support_map] at hseed
      obtain ⟨s, -, hs⟩ := hseed
      exact (Prod.mk.inj hs).2.symm
    rw [hc₀] at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨⟨ch, top⟩, c₁⟩, hch, hp⟩ := hp
    obtain ⟨hsub₁, -, -, hcons₁⟩ := chainBuildAux_support 15 (le_refl 15) seed (fun _ => 0) c _ hch
    have hnoenc₁ : ∀ u : EncInput, c₁ ⟨128 + msgBits, u⟩ = none :=
      chainBuildAux_noenc 15 seed (fun _ => 0) c _ hnoenc hch
    have hprev' : ∀ k : Fin 32, k.val < 32 - rem →
        ChainConsistent c₁ (Function.update skAcc ⟨31 - rem, hk⟩ ch k)
          (Function.update topAcc ⟨31 - rem, hk⟩ top k) 0 := by
      intro k hlt
      by_cases hkeq : k = ⟨31 - rem, hk⟩
      · subst hkeq
        simp only [Function.update_self]
        simpa using hcons₁
      · simp only [Function.update_of_ne hkeq]
        have hlt' : k.val < 32 - (rem + 1) := by
          have hne : k.val ≠ 31 - rem := fun h => hkeq (Fin.ext h)
          omega
        intro t ht
        obtain ⟨w, hw, hres⟩ := hprev k hlt' t ht
        exact ⟨w, hsub₁ _ _ hw, hres⟩
    obtain ⟨hsub₂, hcons₂, hnoenc₂⟩ := ih (by omega) _ _ c₁ p hprev' hnoenc₁ hp
    exact ⟨hsub₁.trans hsub₂, hcons₂, hnoenc₂⟩

/-- Every `(pk, sk)` and cache `c` produced by `schemeKeygen` has all 32 chains and the root
cached, and no 384-bit encoding queries cached. -/
theorem schemeKeygen_support (p : (PublicKey × (Fin 32 → Fin 16 → BitVec 160)) × Cache)
    (hp : p ∈ support (run schemeKeygen ∅)) :
    (∃ tops : Fin 32 → BitVec 192,
      (∀ k : Fin 32, ChainConsistent p.2 (p.1.2 k) (tops k) 0) ∧
      ∃ rw, p.2 ⟨6144, packRoot tops⟩ = some rw ∧ rw.setWidth 128 = p.1.1) ∧
    (∀ u : EncInput, p.2 ⟨128 + msgBits, u⟩ = none) := by
  unfold schemeKeygen at hp
  rw [run_bind, support_bind] at hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨⟨⟨sk, tops⟩, c₁⟩, h₁, hp⟩ := hp
  obtain ⟨-, hcons₁, hnoenc₁⟩ := keygenChainsFrom_support 32 (le_refl 32) _ _ ∅ _
    (fun k hk => by omega) (fun _ => rfl) h₁
  rw [run_bind, support_bind] at hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨⟨rh, c₂⟩, h₂, hp⟩ := hp
  rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have hsub₂ : Cache.Sub c₁ c₂ := sub_of_mem_support_run _ c₁ _ h₂
  have hc₂ : c₂ ⟨6144, packRoot tops⟩ = some rh := by
    rcases hcq : c₁ ⟨6144, packRoot tops⟩ with _ | v
    · rw [run_hash_none hcq, support_bind] at h₂
      simp only [Set.mem_iUnion] at h₂
      obtain ⟨w, -, hw⟩ := h₂
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact QueryCache.cacheQuery_self _ _ _
    · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      exact hcq
  have hnoenc₂ : ∀ u : EncInput, c₂ ⟨128 + msgBits, u⟩ = none := by
    intro u
    have hne : (⟨128 + msgBits, u⟩ : Query) ≠ ⟨6144, packRoot tops⟩ := by
      intro h; have := congrArg Sigma.fst h; change 128 + msgBits = 6144 at this
      unfold msgBits at this; omega
    rcases hcq : c₁ ⟨6144, packRoot tops⟩ with _ | v
    · rw [run_hash_none hcq, support_bind] at h₂
      simp only [Set.mem_iUnion] at h₂
      obtain ⟨w, -, hw⟩ := h₂
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hnoenc₁ u
    · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      exact hnoenc₁ u
  refine ⟨⟨tops, fun k t ht => ?_, rh, hc₂, rfl⟩, hnoenc₂⟩
  obtain ⟨w, hw, hres⟩ := hcons₁ k t ht
  exact ⟨w, hsub₂ _ _ hw, hres⟩

private theorem run_chainEval_of_consistent {c : Cache} {ch : Fin 16 → BitVec 160}
    {top : BitVec 192} (hcons : ChainConsistent c ch top 0) :
    ∀ (n : ℕ) (hn : n < 16),
      ∃ out : BitVec 256, out.setWidth 192 = top ∧
        run (chainEval n (ch ⟨15 - n, by omega⟩)) c = pure (out, c) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨w, hw, hres⟩ := hcons ⟨15, by omega⟩ (Nat.zero_le _)
    have hres' : w.setWidth 192 = top := by simpa using hres
    exact ⟨w, hres', run_hash_some hw⟩
  | succ n ih =>
    intro hn
    obtain ⟨w, hw, hres⟩ := hcons ⟨15 - (n + 1), by omega⟩ (Nat.zero_le _)
    have hlt : 15 - (n + 1) + 1 < 16 := by omega
    rw [dif_pos hlt] at hres
    have hfin : (⟨15 - (n + 1) + 1, hlt⟩ : Fin 16) = ⟨15 - n, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at hres
    obtain ⟨out, hout, hrun⟩ := ih (by omega)
    refine ⟨out, hout, ?_⟩
    unfold chainEval
    rw [run_bind, run_hash_some hw, pure_bind, hres, hrun]

private theorem run_verifyChainsFrom_of_consistent {c : Cache} {sk : Fin 32 → Fin 16 → BitVec 160}
    {tops : Fin 32 → BitVec 192} (hcons : ∀ k, ChainConsistent c (sk k) (tops k) 0)
    (η : Nonce) (idx : BitVec 128) :
    ∀ (rem : ℕ) (hrem : rem ≤ 32) (acc : Fin 32 → BitVec 192),
      (∀ k : Fin 32, k.val < 32 - rem → acc k = tops k) →
      run (verifyChainsFrom idx (encodeSig η (discloseWords sk idx)) rem acc) c = pure (tops, c) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hacc
    unfold verifyChainsFrom
    rw [run_pure]
    congr 1; apply Prod.ext
    · funext k; exact hacc k k.isLt
    · rfl
  | succ rem ih =>
    intro hrem acc hacc
    unfold verifyChainsFrom
    dsimp only
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk]
    let k₀ : Fin 32 := ⟨31 - rem, hk⟩
    have hv : ofBits 160 (((encodeSig η (discloseWords sk idx)).drop (128 + 160 * (31 - rem))).take 160) =
        sk k₀ (discloseIdx idx k₀) :=
      ofBits_drop_take_encodeSig η (discloseWords sk idx) k₀
    rw [hv]
    obtain ⟨out, hout, hrun⟩ := run_chainEval_of_consistent (hcons k₀) (nibble idx k₀) (nibble_lt idx k₀)
    dsimp only [k₀, discloseIdx] at hrun ⊢
    rw [run_bind, hrun]
    simp only [pure_bind]
    rw [hout]
    refine ih (by omega) _ fun k hlt => ?_
    by_cases hkeq : k = ⟨31 - rem, hk⟩
    · subst hkeq; exact Function.update_self _ _ _
    · simp only [Function.update_of_ne hkeq]
      have hne : k.val ≠ 31 - rem := fun h => hkeq (Fin.ext h)
      exact hacc k (by omega)

private theorem schemeSignLoop_support_some (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ∀ k tried c p, p ∈ support (run (schemeSignLoop sk m k tried) c) →
      Cache.Sub c p.2 ∧
      ∀ s, p.1 = some s →
        ∃ (η : Nonce) (w : BitVec hashBits),
          p.2 ⟨128 + msgBits, η ++ m⟩ = some w ∧
          nibbleSum (w.setWidth 128) = targetSum ∧
          s = encodeSig η (discloseWords sk (w.setWidth 128)) := by
  intro k
  induction k with
  | zero =>
    intro tried c p hp
    unfold schemeSignLoop at hp
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨Cache.Sub.refl c, fun _ h => by cases h⟩
  | succ k ih =>
    intro tried c p hp
    unfold schemeSignLoop at hp
    dsimp only at hp
    split_ifs at hp with hc
    · rw [run_bind, support_bind] at hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨⟨j, c₀⟩, hj, hp⟩ := hp
      have hc₀ : c₀ = c := by
        rw [run_liftM, support_map] at hj
        obtain ⟨x, -, hx⟩ := hj
        exact (Prod.mk.inj hx).2.symm
      rw [hc₀] at hp
      let η : Nonce := ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1
      rw [run_bind, support_bind] at hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨⟨w, c₁⟩, hw, hp⟩ := hp
      have hsub₁ : Cache.Sub c c₁ := sub_of_mem_support_run _ c _ hw
      have hc₁ : c₁ ⟨128 + msgBits, η ++ m⟩ = some w := by
        rcases hcq : c ⟨128 + msgBits, η ++ m⟩ with _ | v
        · rw [run_hash_none hcq, support_bind] at hw
          simp only [Set.mem_iUnion] at hw
          obtain ⟨u, -, hu⟩ := hw
          simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact QueryCache.cacheQuery_self _ _ _
        · rw [run_hash_some hcq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact hcq
      dsimp only at hp
      split_ifs at hp with hval
      · rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
        subst hp
        refine ⟨hsub₁, fun s hs => ?_⟩
        obtain rfl := Option.some.inj hs
        exact ⟨η, w, hc₁, hval, rfl⟩
      · obtain ⟨hsub₂, hrest⟩ := ih _ c₁ p hp
        exact ⟨hsub₁.trans hsub₂, hrest⟩
    · rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨Cache.Sub.refl c, fun _ h => by cases h⟩

theorem scheme_correct : scheme.Correct := by
  intro message
  rw [probTrue_eq_E_run]
  let prog : OracleComp Spec Bool := do
    let (pk, sk) ← schemeKeygen
    let m := message pk
    let σ ← schemeSign sk m
    match σ with
    | none => return false
    | some s => return !(← schemeVerify pk m s)
  change E (run prog ∅) (fun p => if p.1 = true then 1 else 0) = 0
  have hzero : ∀ p ∈ support (run prog ∅), p.1 = false := by
    intro p hp
    dsimp only [prog] at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨⟨pk, sk⟩, c₁⟩, hkg, hp⟩ := hp
    obtain ⟨⟨tops, hcons₁, rw_, hrw₁, hpk⟩, -⟩ := schemeKeygen_support _ hkg
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨σ, c₂⟩, hsig, hp⟩ := hp
    obtain ⟨hsub₂, hsig_some⟩ := schemeSignLoop_support_some sk (message pk) trials ∅ c₁ _ hsig
    rcases σ with _ | s
    · rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; rfl
    · obtain ⟨η, w, hw, hval, rfl⟩ := hsig_some s rfl
      have hcons₂ : ∀ k, ChainConsistent c₂ (sk k) (tops k) 0 := fun k t ht => by
        obtain ⟨w', hw', hres⟩ := hcons₁ k t ht
        exact ⟨w', hsub₂ _ _ hw', hres⟩
      have hrw₂ : c₂ ⟨6144, packRoot tops⟩ = some rw_ := hsub₂ _ _ hrw₁
      have hverify : run (schemeVerify pk (message pk)
            (encodeSig η (discloseWords sk (w.setWidth 128)))) c₂ = pure (true, c₂) := by
        unfold schemeVerify
        rw [if_neg (by simp [length_encodeSig])]
        rw [ofBits_take_encodeSig, run_bind, run_hash_some hw, pure_bind]
        dsimp only
        rw [if_neg (by simp [hval])]
        rw [run_bind, run_verifyChainsFrom_of_consistent hcons₂ η (w.setWidth 128) 32 (le_refl 32)
          (fun _ => 0) (fun k hk => by omega), pure_bind]
        rw [run_bind, run_hash_some hrw₂, pure_bind, run_pure]
        dsimp only at hpk ⊢
        exact congrArg (fun b => pure (b, c₂)) (decide_eq_true hpk)
      dsimp only at hp
      rw [run_bind, hverify, pure_bind, run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      rfl
  have heq : E (run prog ∅) (fun p => if p.1 = true then 1 else 0) = E (run prog ∅) (fun _ => 0) := by
    refine expectedValue_congr_of_support fun p hp => ?_
    rw [hzero p hp]; simp
  rw [heq]
  simp [E, expectedValue_def]

/-! ## Signing failure bound -/

private theorem card_valid_hash_eq :
    (Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) = targetSum).card =
      validSet.card * 2 ^ 128 := by
  have hbij :
      (Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) = targetSum).card =
        (validSet ×ˢ (Finset.univ : Finset (BitVec 128))).card := by
    refine Finset.card_nbij'
      (fun w : BitVec hashBits => (w.setWidth 128, w.extractLsb' 128 128))
      (fun p : BitVec 128 × BitVec 128 => BitVec.cast (show 128 + 128 = hashBits from rfl) (p.2 ++ p.1)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_validSet, Finset.mem_univ,
        and_true]
      exact hw
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_validSet, Finset.mem_univ,
        and_true] at hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have hsw : (BitVec.cast (show 128 + 128 = hashBits from rfl) (p.2 ++ p.1)).setWidth 128 = p.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_cast,
          BitVec.getLsbD_append, if_pos hi]
      rw [hsw]; exact hp
    · intro w _
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
      split_ifs with hlt
      · simp [hlt]
      · rw [BitVec.getLsbD_extractLsb']
        have h1 : i - 128 < 128 := by unfold hashBits at hi; omega
        simp [h1, show 128 + (i - 128) = i by omega]
    · intro p _
      ext1
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_cast,
          BitVec.getLsbD_append, if_pos hi]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_cast,
          BitVec.getLsbD_append, if_neg (by omega)]
        simp
  rw [hbij, Finset.card_product]
  exact congrArg (validSet.card * ·) ((Finset.card_univ (α := BitVec 128)).trans (Fintype.card_bitVec 128))

private theorem card_invalid_add_valid :
    (Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) ≠ targetSum).card +
    (Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) = targetSum).card =
      2 ^ 256 := by
  let invSet : Finset (BitVec hashBits) :=
    Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) ≠ targetSum
  let valSet : Finset (BitVec hashBits) :=
    Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) = targetSum
  have hdisj : Disjoint invSet valSet := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [invSet, valSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1 h2
  have hunion : invSet.disjUnion valSet hdisj = Finset.univ := by
    ext w
    simp only [invSet, valSet, Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ne_or_eq _ _
  rw [← Finset.card_disjUnion invSet valSet hdisj, hunion, Finset.card_univ, Fintype.card_bitVec]
  exact congrArg (2 ^ ·) (show hashBits = 256 from rfl)

private theorem inv_nat_bound (invCard valCard : ℕ)
    (hvalid : valCard = validSet.card * 2 ^ 128)
    (hcomp : invCard + valCard = 2 ^ 256) :
    invCard * 8192 ≤ 8191 * 2 ^ 256 := by
  have hv := two_pow_115_le_card_validSet
  have hval_ge : 2 ^ 243 ≤ valCard := by
    rw [hvalid]
    calc 2 ^ 243 = 2 ^ 115 * 2 ^ 128 := by rw [← pow_add]
      _ ≤ validSet.card * 2 ^ 128 := Nat.mul_le_mul_right _ hv
  have h8192 : 8192 * 2 ^ 243 = 2 ^ 256 := by
    have : (8192 : ℕ) = 2 ^ 13 := by norm_num
    rw [this, ← pow_add]
  have hmul : 8192 * valCard ≥ 2 ^ 256 := by
    calc 8192 * valCard ≥ 8192 * 2 ^ 243 := Nat.mul_le_mul_left _ hval_ge
      _ = 2 ^ 256 := h8192
  have htot : invCard * 8192 + 8192 * valCard = 8192 * 2 ^ 256 := by
    calc invCard * 8192 + 8192 * valCard = 8192 * (invCard + valCard) := by ring
      _ = 8192 * 2 ^ 256 := by rw [hcomp]
  have hsplit : 8192 * 2 ^ 256 = 8191 * 2 ^ 256 + 2 ^ 256 := by
    rw [show (8192 : ℕ) = 8191 + 1 from rfl, add_mul, one_mul]
  have hle : invCard * 8192 + 2 ^ 256 ≤ invCard * 8192 + 8192 * valCard :=
    Nat.add_le_add_left hmul _
  rw [htot, hsplit] at hle
  exact Nat.le_of_add_le_add_right hle

private theorem inv_ratio_le (invCard : ℕ) (hinv_le : invCard * 8192 ≤ 8191 * 2 ^ 256) :
    (invCard : ℝ≥0∞) * (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ ≤ (8191 : ℝ≥0∞) / 8192 := by
  have hcard : Fintype.card (BitVec hashBits) = 2 ^ 256 := by
    rw [Fintype.card_bitVec]
    exact congrArg (2 ^ ·) (show hashBits = 256 from rfl)
  rw [hcard]
  have h8192_ne0 : (8192 : ℝ≥0∞) ≠ 0 := by norm_num
  have h8192_top : (8192 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h256_ne0 : ((2 ^ 256 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have h256_top : ((2 ^ 256 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff h256_ne0 h256_top]
  calc (invCard : ℝ≥0∞)
      = (invCard : ℝ≥0∞) * 8192 / 8192 :=
          (ENNReal.mul_div_cancel_right h8192_ne0 h8192_top).symm
    _ ≤ ((8191 * 2 ^ 256 : ℕ) : ℝ≥0∞) / 8192 := by
          refine ENNReal.div_le_div_right ?_ 8192
          have hle' : ((invCard * 8192 : ℕ) : ℝ≥0∞) ≤ ((8191 * 2 ^ 256 : ℕ) : ℝ≥0∞) :=
            Nat.cast_le.2 hinv_le
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle'
    _ = (8191 : ℝ≥0∞) / 8192 * ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

private theorem card_invalid_le :
    ((Finset.univ.filter fun w : BitVec hashBits => nibbleSum (w.setWidth 128) ≠ targetSum).card : ℝ≥0∞) *
      (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ ≤ (8191 : ℝ≥0∞) / 8192 :=
  inv_ratio_le _ (inv_nat_bound _ _ card_valid_hash_eq card_invalid_add_valid)

private theorem fail_pow_le :
    ((8191 : ℝ≥0∞) / 8192) ^ trials ≤ 1 / (2 : ℝ≥0∞) ^ signingFailureBits := by
  have hreal : ((8191 : ℝ) / 8192) ^ trials ≤ 1 / (2 : ℝ) ^ signingFailureBits := by
    have hstep : ((8191 : ℝ) / 8192) ^ 8192 ≤ 1 / 2 := by
      have hbern : (2 : ℝ) ≤ (1 + (1 : ℝ) / 8191) ^ 8192 := by
        have h1 : (1 : ℝ) + (8192 : ℕ) * ((1 : ℝ) / 8191) ≤ (1 + (1 : ℝ) / 8191) ^ 8192 :=
          one_add_mul_le_pow (by norm_num) 8192
        have h2 : (2 : ℝ) ≤ (1 : ℝ) + (8192 : ℕ) * ((1 : ℝ) / 8191) := by norm_num
        exact h2.trans h1
      have hinv : ((8191 : ℝ) / 8192) ^ 8192 = ((1 + (1 : ℝ) / 8191) ^ 8192)⁻¹ := by
        rw [← inv_pow]
        congr 1; norm_num
      rw [hinv, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hbern
    have hpow : trials = 8192 * signingFailureBits := by
      rw [trials_eq_pow]; unfold signingFailureBits; norm_num
    rw [hpow, pow_mul]
    calc (((8191 : ℝ) / 8192) ^ 8192) ^ signingFailureBits
        ≤ (1 / 2 : ℝ) ^ signingFailureBits := pow_le_pow_left₀ (by positivity) hstep _
      _ = 1 / (2 : ℝ) ^ signingFailureBits := by rw [one_div_pow]
  have h1 : ((8191 : ℝ≥0∞) / 8192) ^ trials = ENNReal.ofReal (((8191 : ℝ) / 8192) ^ trials) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h2 : (1 / (2 : ℝ≥0∞) ^ signingFailureBits) = ENNReal.ofReal (1 / (2 : ℝ) ^ signingFailureBits) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem schemeSignLoop_fail_bound (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ∀ (k : ℕ) (tried : Finset Nonce) (c : Cache),
      (∀ η : Nonce, η ∉ tried → c ⟨128 + msgBits, η ++ m⟩ = none) →
      tried.card + k ≤ 2 ^ 128 →
      E (run (schemeSignLoop sk m k tried) c) (fun p => if p.1.isNone then 1 else 0) ≤
        ((8191 : ℝ≥0∞) / 8192) ^ k := by
  intro k
  induction k with
  | zero =>
    intro tried c _ _
    unfold schemeSignLoop
    rw [run_pure, E_pure]
    simp
  | succ k ih =>
    intro tried c hfresh hcard
    unfold schemeSignLoop
    dsimp only
    have hpos : 0 < (Finset.univ \ tried).card := by
      have h1 : (Finset.univ \ tried).card + tried.card = 2 ^ 128 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_bitVec]
      omega
    rw [dif_pos hpos]
    have hlift : (liftM ($[0..((Finset.univ \ tried).card - 1)]) :
        OracleComp Spec (Fin ((Finset.univ \ tried).card - 1 + 1))) =
        liftM (Spec.query (.inl ((Finset.univ \ tried).card - 1))) := by
      change liftComp ($[0.._]) Spec = _
      simp [liftComp, ProbComp.uniformFin]; rfl
    rw [hlift, run_query_bind, E_bind, oracleImpl_run_inl, E_bind, E_query_unif]
    simp only [E_pure]
    have hcast : (Finset.univ \ tried).card - 1 + 1 = (Finset.univ \ tried).card := by omega
    have hcR : (((Finset.univ \ tried).card - 1 : ℕ) : ℝ≥0∞) + 1 =
        ((Finset.univ \ tried).card : ℝ≥0∞) := by
      rw [← Nat.cast_add_one, hcast]
    simp only [hcR]
    have hper : ∀ j : Fin ((Finset.univ \ tried).card - 1 + 1),
        E (run (do
          let η : Nonce := ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1
          let w ← OptimalOTS.hash (η ++ m)
          let idx := w.setWidth 128
          if nibbleSum idx = targetSum then
            return some (encodeSig η (discloseWords sk idx))
          else
            schemeSignLoop sk m k (insert η tried)) c)
          (fun p => if p.1.isNone then 1 else 0) ≤
        ((8191 : ℝ≥0∞) / 8192) ^ (k + 1) := by
      intro j
      set η := ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1
      have hη_mem : η ∈ Finset.univ \ tried :=
        ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).2
      have hη_not : η ∉ tried := (Finset.mem_sdiff.1 hη_mem).2
      have hcq : c ⟨128 + msgBits, η ++ m⟩ = none := hfresh η hη_not
      rw [run_bind, run_hash_none hcq, E_bind, E_bind, E_uniform]
      simp only [E_pure]
      have hstep : ∀ w : BitVec hashBits,
          E (run (if nibbleSum (w.setWidth 128) = targetSum then
              return some (encodeSig η (discloseWords sk (w.setWidth 128)))
            else schemeSignLoop sk m k (insert η tried))
            (c.cacheQuery ⟨128 + msgBits, η ++ m⟩ w))
            (fun p => if p.1.isNone then 1 else 0) ≤
          (if nibbleSum (w.setWidth 128) ≠ targetSum then (1 : ℝ≥0∞) else 0) *
            ((8191 : ℝ≥0∞) / 8192) ^ k := by
        intro w
        by_cases hval : nibbleSum (w.setWidth 128) = targetSum
        · rw [if_pos hval, if_neg (not_not.2 hval), zero_mul, run_pure, E_pure]
          simp
        · rw [if_neg hval, if_pos hval, one_mul]
          refine ih (insert η tried) (c.cacheQuery ⟨128 + msgBits, η ++ m⟩ w) ?_ ?_
          · intro η' hη'
            have hne : η' ≠ η := fun h => hη' (by rw [h]; exact Finset.mem_insert_self _ _)
            have hnt : η' ∉ tried := fun h => hη' (Finset.mem_insert_of_mem h)
            rw [QueryCache.cacheQuery_of_ne _ _]
            · exact hfresh η' hnt
            · intro hq
              have heq : η' ++ m = η ++ m := by
                simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hq; exact hq
              apply hne
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              have hbit := congrArg (fun v => v.getLsbD (i + msgBits)) heq
              simp only [BitVec.getLsbD_append, show ¬ (i + msgBits < msgBits) by omega,
                if_false, Nat.add_sub_cancel] at hbit
              exact hbit
          · rw [Finset.card_insert_of_notMem hη_not]; omega
      calc ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            E (run (if nibbleSum (w.setWidth 128) = targetSum then
                return some (encodeSig η (discloseWords sk (w.setWidth 128)))
              else schemeSignLoop sk m k (insert η tried))
              (c.cacheQuery ⟨128 + msgBits, η ++ m⟩ w))
              (fun p => if p.1.isNone then 1 else 0)
          ≤ ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              ((if nibbleSum (w.setWidth 128) ≠ targetSum then (1 : ℝ≥0∞) else 0) *
                ((8191 : ℝ≥0∞) / 8192) ^ k) :=
            Finset.sum_le_sum fun w _ => mul_le_mul_right (hstep w) _
        _ = ((Finset.univ.filter fun w : BitVec hashBits =>
              nibbleSum (w.setWidth 128) ≠ targetSum).card : ℝ≥0∞) *
              (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ((8191 : ℝ≥0∞) / 8192) ^ k := by
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole,
              mul_comm ((Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹)]
        _ ≤ ((8191 : ℝ≥0∞) / 8192) * ((8191 : ℝ≥0∞) / 8192) ^ k :=
            mul_le_mul_left card_invalid_le _
        _ = ((8191 : ℝ≥0∞) / 8192) ^ (k + 1) := by rw [pow_succ']
    calc ∑ j : Fin ((Finset.univ \ tried).card - 1 + 1),
          ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ * _
        ≤ ∑ _j : Fin ((Finset.univ \ tried).card - 1 + 1),
          ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ * ((8191 : ℝ≥0∞) / 8192) ^ (k + 1) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_right (hper j) _
      _ = ((8191 : ℝ≥0∞) / 8192) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcast, nsmul_eq_mul,
            ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne')
              (ENNReal.natCast_ne_top _), one_mul]

theorem scheme_signingFailure : scheme.SigningFailureAtMost (1 / 2 ^ signingFailureBits) := by
  intro message
  rw [probTrue_eq_E_run]
  change E (run (do let (pk, sk) ← schemeKeygen; return (← schemeSign sk (message pk)).isNone) ∅)
      (fun p => if p.1 = true then 1 else 0) ≤ _
  rw [run_bind, E_bind]
  have hle : E (run schemeKeygen ∅) (fun x =>
      E (run (return (← schemeSign x.1.2 (message x.1.1)).isNone) x.2)
        (fun p => if p.1 = true then 1 else 0)) ≤
      E (run schemeKeygen ∅) (fun _ => ((8191 : ℝ≥0∞) / 8192) ^ trials) := by
    refine expectedValue_mono_of_support fun p hp => ?_
    obtain ⟨-, hnoenc⟩ := schemeKeygen_support p hp
    rw [run_bind, E_bind]
    have hmap : ∀ q : Option (List Bool) × Cache,
        E (run (pure q.1.isNone) q.2) (fun r => if r.1 = true then 1 else 0) =
        if q.1.isNone then 1 else 0 := by
      intro q; rw [run_pure, E_pure]
    simp_rw [hmap]
    exact schemeSignLoop_fail_bound p.1.2 (message p.1.1) trials ∅ p.2
      (fun η _ => hnoenc (η ++ message p.1.1)) (by rw [trials_eq_pow]; norm_num)
  exact hle.trans ((E_const_le _ _).trans fail_pow_le)

/-! ## Complete Admissibility -/

theorem scheme_admissible : scheme.Admissible where
  correct := scheme_correct
  verifyDeterministic := scheme_verifyDeterministic
  signingFailure := scheme_signingFailure
  signatureSize := scheme_signatureSize
  rejectsOversized := scheme_rejectsOversized
  keygenCost := scheme_keygenCost
  signCost := scheme_signCost
  verifyCost := scheme_verifyCost

end Submissions.UpperRiscv
