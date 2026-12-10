import Mathlib.Data.BitVec
import Mathlib.Tactic
import OptimalOTS.Model
import OptimalOTS.OracleAlgorithm
import Submissions.UpperRiscv.Valid
import Submissions.UpperRiscv.SchemeDef
import Submissions.UpperRiscv.OracleTools

/-!
# Signing loop, encoding query charges, and row counts

Adapts the disjoint signing-loop bound and encoding-cache row accounting to the 32-chain 160-bit
OTS scheme with encoding inputs `η ++ m : BitVec (128 + msgBits)` and accepted index set
`validIdxSet ⊆ [0, 2 ^ 128)`.
-/

open OptimalOTS OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

set_option linter.constructorNameAsVariable false

namespace Submissions.UpperRiscv

private theorem hashBits_eq : hashBits = 256 := rfl

attribute [local irreducible] hashBits blockBits pkBits msgBits securityBits maxSignatureBits
  keygenBudget signBudget verifyBudget trials nibbleSum validIdxSet

/-- The encoding query at input `u : EncInput`. -/
def encQuery (u : EncInput) : Query := ⟨128 + msgBits, u⟩

/-- The 128-bit index read from an oracle answer, as a natural number in `[0, 2 ^ 128)`. -/
def idxOf (w : BitVec hashBits) : ℕ := (w.setWidth 128).toNat

/-- An accepted 128-bit index (represented as a natural number in `validIdxSet`). -/
abbrev ValidIdx := { i : ℕ // i ∈ validIdxSet }

/-- Recover the 128-bit index vector from a `ValidIdx`. -/
def idxBV (i : ValidIdx) : BitVec 128 := BitVec.ofNat 128 i.1

theorem idxOf_lt (w : BitVec hashBits) : idxOf w < 2 ^ 128 :=
  (w.setWidth 128).isLt

theorem idxOf_mem_validIdxSet_iff (w : BitVec hashBits) :
    idxOf w ∈ validIdxSet ↔ nibbleSum (w.setWidth 128) = targetSum := by
  rw [mem_validIdxSet_iff]
  constructor
  · rintro ⟨x, hx, hto⟩
    have : x = w.setWidth 128 := BitVec.eq_of_toNat_eq hto
    rwa [← this]
  · intro h
    exact ⟨w.setWidth 128, h, rfl⟩

theorem idxBV_idxOf (w : BitVec hashBits) (hw : idxOf w ∈ validIdxSet) :
    idxBV ⟨idxOf w, hw⟩ = w.setWidth 128 := by
  apply BitVec.eq_of_toNat_eq
  simp [idxBV, idxOf]

theorem idxBV_injective : Function.Injective idxBV := by
  intro a b h
  apply Subtype.ext
  have ha := lt_two_pow_128_of_mem_validIdxSet a.2
  have hb := lt_two_pow_128_of_mem_validIdxSet b.2
  have hto := congrArg BitVec.toNat h
  simp only [idxBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hto
  exact hto

theorem nibbleSum_idxBV (i : ValidIdx) : nibbleSum (idxBV i) = targetSum := by
  obtain ⟨x, hx, hto⟩ := mem_validIdxSet_iff.1 i.2
  have heq : idxBV i = x := by
    apply BitVec.eq_of_toNat_eq
    have ha := lt_two_pow_128_of_mem_validIdxSet i.2
    simp only [idxBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    exact hto.symm
  rw [heq]; exact hx

/-! ## Basic facts on encoding inputs `η ++ m` -/

theorem encQuery_inj {u u' : EncInput} (h : encQuery u = encQuery u') : u = u' := by
  simp only [encQuery, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  exact h

theorem ne_encQuery_of_length_ne {q : Query} (hq : q.1 ≠ 128 + msgBits)
    (u : EncInput) : q ≠ encQuery u := by
  rintro rfl
  exact hq rfl

theorem exists_eq_encQuery_of_length_eq {q : Query} (hq : q.1 = 128 + msgBits) :
    ∃ u : EncInput, q = encQuery u := by
  obtain ⟨k, v⟩ := q
  change k = 128 + msgBits at hq
  subst hq
  exact ⟨v, rfl⟩

theorem append_pair_inj {η η' : Nonce} {m m' : Message} (h : η ++ m = η' ++ m') :
    η = η' ∧ m = m' := by
  have key : ∀ i, (η ++ m).getLsbD i = (η' ++ m').getLsbD i := fun i => by rw [h]
  simp only [BitVec.getLsbD_append] at key
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := key (i + msgBits)
    simp only [show ¬ (i + msgBits < msgBits) by omega, if_false, Nat.add_sub_cancel] at this
    exact this
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := key i
    simp only [hi, if_true] at this
    exact this

theorem append_nonce_inj (m : Message) {η η' : Nonce} (h : η ++ m = η' ++ m) : η = η' :=
  (append_pair_inj h).1

theorem exists_append (u : EncInput) : ∃ (m : Message) (η : Nonce), u = η ++ m := by
  refine ⟨u.setWidth msgBits, u.extractLsb' msgBits 128, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  split_ifs with h
  · simp [BitVec.getLsbD_setWidth, h]
  · rw [BitVec.getLsbD_extractLsb']
    have : i - msgBits < 128 := by omega
    simp [this, show msgBits + (i - msgBits) = i by omega]

theorem sum_fin_equivFin {α : Type*} {s : Finset α} {n : ℕ} (h : n = s.card) (G : α → ℝ≥0∞) :
    ∑ j : Fin n, G (s.equivFin.symm (Fin.cast h j)).1 = ∑ η ∈ s, G η := by
  rw [← Finset.sum_coe_sort s]
  exact Equiv.sum_comp ((finCongr h).trans s.equivFin.symm) (fun x => G x.1)

/-- Number of 256-bit oracle outputs whose low 128-bit index lies in `A`. -/
theorem card_idxOf_mem (A : Finset ℕ) (hA : ∀ n ∈ A, n < 2 ^ 128) :
    (Finset.univ.filter fun y : BitVec hashBits => idxOf y ∈ A).card =
      A.card * 2 ^ 128 := by
  have hH : 2 ^ hashBits = 2 ^ 128 * 2 ^ 128 := by
    rw [hashBits_eq, ← pow_add]
  have hNpos : 0 < 2 ^ 128 := by positivity
  rw [← Finset.card_range (2 ^ 128), ← Finset.card_product]
  refine Finset.card_nbij' (fun y => (y.toNat % 2 ^ 128, y.toNat / 2 ^ 128))
    (fun x => BitVec.ofNat hashBits (x.1 + 2 ^ 128 * x.2)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · simpa [idxOf, BitVec.toNat_setWidth] using hy
    · rw [Nat.div_lt_iff_lt_mul hNpos]
      have := y.isLt
      rw [hH] at this
      linarith
  · intro x hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have h1 : x.1 + 2 ^ 128 * x.2 < 2 ^ hashBits := by
      rw [hH]
      have := hA _ hx.1
      nlinarith
    simp only [idxOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hA _ hx.1)]
    exact hx.1
  · intro y _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_add_div, Nat.mod_eq_of_lt y.isLt]
  · intro x hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx
    have hx1 := hA _ hx.1
    have h1 : x.1 + 2 ^ 128 * x.2 < 2 ^ hashBits := by
      rw [hH]
      nlinarith
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx1, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hx1, zero_add]

theorem inv_card_mul_pow128 (a : ℝ≥0∞) :
    (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * (a * (2 ^ 128 : ℕ)) = a / 2 ^ 128 := by
  have hc : (Fintype.card (BitVec hashBits) : ℝ≥0∞) = 2 ^ 128 * 2 ^ 128 := by
    rw [Fintype.card_bitVec, hashBits_eq, show (256 : ℕ) = 128 + 128 from rfl, pow_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 : ℝ≥0∞) ^ 128)⁻¹ * 2 ^ 128 = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
    div_eq_mul_inv]
  calc ((2 : ℝ≥0∞) ^ 128)⁻¹ * ((2 : ℝ≥0∞) ^ 128)⁻¹ * (a * 2 ^ 128)
      = a * ((2 : ℝ≥0∞) ^ 128)⁻¹ * (((2 : ℝ≥0∞) ^ 128)⁻¹ * 2 ^ 128) := by ring
    _ = a * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by rw [h2, mul_one]

/-! ## The signing loop `signIdx` -/

/-- The signing loop, returning the selected nonce and valid index. -/
def signIdxLoop (m : Message) : ℕ → Finset Nonce → OracleComp Spec (Option (Nonce × ValidIdx))
  | 0, _ => pure none
  | k + 1, tried =>
    let fresh := Finset.univ \ tried
    if h : 0 < fresh.card then do
      let j ← (liftM ($[0..(fresh.card - 1)]) : OracleComp Spec (Fin (fresh.card - 1 + 1)))
      let η : Nonce := (fresh.equivFin.symm (Fin.cast (by omega) j)).1
      let w ← OptimalOTS.hash (η ++ m)
      if hi : idxOf w ∈ validIdxSet then
        return some (η, ⟨idxOf w, hi⟩)
      else
        signIdxLoop m k (insert η tried)
    else
      pure none

/-- Signing, returning the nonce and valid index. -/
def signIdx (m : Message) : OracleComp Spec (Option (Nonce × ValidIdx)) :=
  signIdxLoop m trials ∅

theorem liftM_uniformFin_eq (n : ℕ) :
    (liftM ($[0..n]) : OracleComp Spec (Fin (n + 1))) = liftM (Spec.query (.inl n)) := by
  change liftComp ($[0..n]) Spec = _
  simp [liftComp, ProbComp.uniformFin]; rfl

def afterHash (m : Message) (k : ℕ) (tried : Finset Nonce) (η : Nonce)
    (w : BitVec hashBits) : OracleComp Spec (Option (Nonce × ValidIdx)) :=
  if hi : idxOf w ∈ validIdxSet then pure (some (η, ⟨idxOf w, hi⟩))
  else signIdxLoop m k (insert η tried)

def loopBody (m : Message) (k : ℕ) (tried : Finset Nonce) (η : Nonce) :
    OracleComp Spec (Option (Nonce × ValidIdx)) :=
  (liftM (Spec.query (.inr (encQuery (η ++ m)))) :
      OracleComp Spec (BitVec hashBits)) >>= afterHash m k tried η

def nonceOf (tried : Finset Nonce) (hc : 0 < (Finset.univ \ tried).card)
    (j : Fin ((Finset.univ \ tried).card - 1 + 1)) : Nonce :=
  ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).1

theorem nonceOf_mem (tried : Finset Nonce) (hc : 0 < (Finset.univ \ tried).card)
    (j : Fin ((Finset.univ \ tried).card - 1 + 1)) :
    nonceOf tried hc j ∈ Finset.univ \ tried :=
  ((Finset.univ \ tried).equivFin.symm (Fin.cast (by omega) j)).2

theorem signIdxLoop_succ (m : Message) (k : ℕ) (tried : Finset Nonce)
    (hc : 0 < (Finset.univ \ tried).card) :
    signIdxLoop m (k + 1) tried =
      (liftM (Spec.query (.inl ((Finset.univ \ tried).card - 1))) :
          OracleComp Spec (Fin ((Finset.univ \ tried).card - 1 + 1))) >>= fun j =>
        loopBody m k tried (nonceOf tried hc j) := by
  rw [signIdxLoop, dif_pos hc, liftM_uniformFin_eq]
  refine bind_congr fun j => ?_
  rfl

theorem costAtMost_inl_bind {α β : Type} (t : ℕ)
    (body : Fin (t + 1) → OracleComp Spec α) (kont : α → OracleComp Spec β) {b : ℕ}
    (h : CostAtMost (((liftM (Spec.query (.inl t)) : OracleComp Spec (Fin (t + 1)))
      >>= body) >>= kont) b) :
    ∀ j, CostAtMost (body j >>= kont) b := by
  rw [bind_assoc, costAtMost_query_bind_iff] at h
  intro j
  have := h.2 j
  rwa [show queryCost (.inl t) = 0 from rfl, Nat.sub_zero] at this

theorem costAtMost_inr_bind {α β : Type} (q : Query)
    (body : BitVec hashBits → OracleComp Spec α) (kont : α → OracleComp Spec β)
    {b : ℕ}
    (h : CostAtMost (((liftM (Spec.query (.inr q)) : OracleComp Spec (BitVec hashBits))
      >>= body) >>= kont) b) :
    queryCost (.inr q) ≤ b ∧
      ∀ w, CostAtMost (body w >>= kont) (b - queryCost (.inr q)) := by
  rw [bind_assoc, costAtMost_query_bind_iff] at h
  exact h

theorem schemeSignLoop_eq_map (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ∀ (k : ℕ) (tried : Finset Nonce),
      schemeSignLoop sk m k tried =
        (Option.map fun r : Nonce × ValidIdx => encodeSig r.1 (discloseWords sk (idxBV r.2))) <$>
          signIdxLoop m k tried := by
  intro k
  induction k with
  | zero => intro tried; simp [schemeSignLoop, signIdxLoop]
  | succ k ih =>
    intro tried
    by_cases hc : 0 < (Finset.univ \ tried).card
    · rw [schemeSignLoop, signIdxLoop, dif_pos hc, dif_pos hc]
      simp only [map_bind]
      refine bind_congr fun j => ?_
      refine bind_congr fun w => ?_
      by_cases hi : idxOf w ∈ validIdxSet
      · have hval : nibbleSum (w.setWidth 128) = targetSum := (idxOf_mem_validIdxSet_iff w).1 hi
        rw [if_pos hval, dif_pos hi, map_pure, Option.map_some, idxBV_idxOf w hi]
      · have hval : nibbleSum (w.setWidth 128) ≠ targetSum :=
          fun h => hi ((idxOf_mem_validIdxSet_iff w).2 h)
        rw [if_neg hval, dif_neg hi]
        exact ih _
    · rw [schemeSignLoop, signIdxLoop, dif_neg hc, dif_neg hc]
      simp

theorem schemeSign_eq_map (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    schemeSign sk m =
      (Option.map fun r : Nonce × ValidIdx => encodeSig r.1 (discloseWords sk (idxBV r.2))) <$>
        signIdx m :=
  schemeSignLoop_eq_map sk m trials ∅

theorem run_signIdxLoop_extend (m : Message) (f : Cache)
    (hf : ∀ u : EncInput, f (encQuery u) = none) :
    ∀ (k : ℕ) (tried : Finset Nonce) (d : Cache),
      run (signIdxLoop m k tried) (Cache.extend d f) =
        (fun p => (p.1, Cache.extend p.2 f)) <$> run (signIdxLoop m k tried) d := by
  intro k
  induction k with
  | zero => intro tried d; simp [signIdxLoop, run_pure]
  | succ k ih =>
    intro tried d
    by_cases hc : 0 < (Finset.univ \ tried).card
    · rw [signIdxLoop_succ m k tried hc, run_query_bind, run_query_bind, oracleImpl_run_inl,
        oracleImpl_run_inl]
      simp only [bind_assoc, pure_bind, map_bind]
      refine bind_congr fun j => ?_
      simp only [loopBody]
      rw [run_query_bind, run_query_bind]
      rcases hdq : d (encQuery (nonceOf tried hc j ++ m)) with _ | w
      · have hdq' : Cache.extend d f (encQuery (nonceOf tried hc j ++ m)) = none := by
          rw [Cache.extend_apply_of_none hdq]; exact hf _
        rw [oracleImpl_run_inr_none hdq, oracleImpl_run_inr_none hdq']
        simp only [bind_assoc, pure_bind, map_bind]
        refine bind_congr fun w => ?_
        rw [← Cache.extend_cacheQuery]
        simp only [afterHash]
        split_ifs with hi
        · simp [run_pure]
        · exact ih _ _
      · have hdq' : Cache.extend d f (encQuery (nonceOf tried hc j ++ m)) = some w :=
          Cache.extend_apply_of_some hdq
        rw [oracleImpl_run_inr_some hdq, oracleImpl_run_inr_some hdq', pure_bind, pure_bind]
        simp only [afterHash]
        split_ifs with hi
        · simp [run_pure]
        · exact ih _ _
    · rw [signIdxLoop, dif_neg hc]
      simp [run_pure]

theorem run_signIdx_extend (m : Message) (d f : Cache)
    (hf : ∀ u : EncInput, f (encQuery u) = none) :
    run (signIdx m) (Cache.extend d f) =
      (fun p => (p.1, Cache.extend p.2 f)) <$> run (signIdx m) d :=
  run_signIdxLoop_extend m f hf trials ∅ d

/-! ## Encoding cache predicates and counts -/

def IdxPre (d : Cache) (u₁ : EncInput) (i : ℕ) : Prop :=
  ∃ u, u ≠ u₁ ∧ ∃ w, d (encQuery u) = some w ∧ idxOf w = i

def EncInvariant (Φ : Cache → ℝ≥0∞) : Prop :=
  ∀ (c : Cache) (u : EncInput) (w : BitVec hashBits),
    Φ (c.cacheQuery (encQuery u) w) = Φ c

def SignExt (m : Message) (d : Cache) (r : Option (Nonce × ValidIdx)) (d' : Cache) : Prop :=
  Cache.Sub d d' ∧
  (∀ q w, d q = none → d' q = some w →
    ∃ η : Nonce, q = encQuery (η ++ m) ∧
      ∀ hi : idxOf w ∈ validIdxSet, r = some (η, ⟨idxOf w, hi⟩)) ∧
  (∀ η i, r = some (η, i) → ∃ w, d' (encQuery (η ++ m)) = some w ∧ idxOf w = i.val)

def validEncSet (d : Cache) : Finset EncInput :=
  Finset.univ.filter fun u : EncInput => ∃ w, d (encQuery u) = some w ∧ idxOf w ∈ validIdxSet

def V (d : Cache) : Finset ℕ :=
  (validEncSet d).image fun u => ((d (encQuery u)).map idxOf).getD 0

theorem mem_V {d : Cache} {u : EncInput} {w : BitVec hashBits}
    (hu : d (encQuery u) = some w) (hw : idxOf w ∈ validIdxSet) : idxOf w ∈ V d := by
  refine Finset.mem_image.2 ⟨u, ?_, ?_⟩
  · simp only [validEncSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hu, hw⟩
  · simp [hu]

theorem mem_V_iff {d : Cache} {i : ℕ} :
    i ∈ V d ↔ ∃ u w, d (encQuery u) = some w ∧ idxOf w ∈ validIdxSet ∧ idxOf w = i := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    simp only [validEncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, hi⟩ := hu
    exact ⟨u, w, hw, hi, by simp [hw]⟩
  · rintro ⟨u, w, hw, hi, rfl⟩
    exact mem_V hw hi

theorem V_subset_validIdxSet (d : Cache) : V d ⊆ validIdxSet := by
  intro i hi
  obtain ⟨u, w, -, hw, rfl⟩ := mem_V_iff.1 hi
  exact hw

theorem V_lt (d : Cache) : ∀ n ∈ V d, n < 2 ^ 128 :=
  fun n hn => lt_two_pow_128_of_mem_validIdxSet (V_subset_validIdxSet d hn)

theorem card_V_le (d : Cache) : (V d).card ≤ validIdxSet.card :=
  Finset.card_le_card (V_subset_validIdxSet d)

def encCount (d : Cache) : ℕ :=
  (Finset.univ.filter fun u : EncInput => (d (encQuery u)).isSome).card

def IdxPost (d' c : Cache) (i : ℕ) : Prop :=
  ∃ u, d' (encQuery u) = none ∧ ∃ w, c (encQuery u) = some w ∧ idxOf w = i

theorem encCount_empty : encCount ∅ = 0 := by
  simp [encCount]

theorem encCount_cacheQuery_le (d : Cache) (q : Query) (w : BitVec hashBits) :
    encCount (d.cacheQuery q w) ≤ encCount d + 1 := by
  unfold encCount
  by_cases hq : ∃ u₀ : EncInput, q = encQuery u₀
  · obtain ⟨u₀, rfl⟩ := hq
    calc (Finset.univ.filter fun u : EncInput =>
          ((d.cacheQuery (encQuery u₀) w) (encQuery u)).isSome).card
        ≤ (insert u₀ (Finset.univ.filter fun u : EncInput =>
            (d (encQuery u)).isSome)).card := by
          apply Finset.card_le_card
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases h : u = u₀
          · exact Or.inl h
          · right
            refine ⟨Finset.mem_univ _, ?_⟩
            rwa [QueryCache.cacheQuery_of_ne _ _ (fun e => h (encQuery_inj e))] at hu
      _ ≤ _ := Finset.card_insert_le _ _
  · simp only [not_exists] at hq
    have h : (Finset.univ.filter fun u : EncInput =>
        ((d.cacheQuery q w) (encQuery u)).isSome) =
        Finset.univ.filter fun u : EncInput => (d (encQuery u)).isSome := by
      apply Finset.filter_congr
      intro u _
      rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm (hq u))]
    rw [h]
    exact Nat.le_succ _

theorem idxPost_cacheQuery_of_ne_enc (d' d : Cache) {q : Query}
    (hq : ∀ u : EncInput, q ≠ encQuery u) (w : BitVec hashBits) (i : ℕ) :
    IdxPost d' (d.cacheQuery q w) i ↔ IdxPost d' d i := by
  have h : ∀ u : EncInput, (d.cacheQuery q w) (encQuery u) = d (encQuery u) :=
    fun u => QueryCache.cacheQuery_of_ne _ _ (hq u).symm
  simp only [IdxPost, h]

theorem not_idxPost_extend_of_enc_none (d' f : Cache) (hf : ∀ u : EncInput, f (encQuery u) = none)
    (i : ℕ) : ¬ IdxPost d' (Cache.extend d' f) i := by
  rintro ⟨u, hu, w, hw, -⟩
  rw [Cache.extend_apply, hu, hf] at hw
  simp at hw

theorem card_idxOf_eq_le (i : ℕ) :
    (Finset.univ.filter fun w : BitVec hashBits => idxOf w = i).card ≤ 2 ^ 128 := by
  have h1 : (Finset.univ.filter fun w : BitVec hashBits => idxOf w = i) =
      Finset.univ.filter fun w : BitVec hashBits =>
        idxOf w ∈ ({i} : Finset ℕ).filter fun n => n < 2 ^ 128 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, idxOf_lt w⟩
    · rintro ⟨h, -⟩; exact h
  rw [h1, card_idxOf_mem _ (fun n hn => (Finset.mem_filter.1 hn).2)]
  calc _ ≤ 1 * 2 ^ 128 :=
        Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) (by simp))
    _ = _ := one_mul _

theorem idxPost_cacheQuery_enc {d' d : Cache} (u : EncInput) (w : BitVec hashBits) {i : ℕ}
    (h : ¬ IdxPost d' d i) :
    IdxPost d' (d.cacheQuery (encQuery u) w) i ↔ d' (encQuery u) = none ∧ idxOf w = i := by
  constructor
  · rintro ⟨u', hu', w', hw', hi⟩
    by_cases hu : u' = u
    · rw [hu, QueryCache.cacheQuery_self] at hw'
      rw [hu] at hu'
      exact ⟨hu', by rw [Option.some.inj hw']; exact hi⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => hu (encQuery_inj e))] at hw'
      exact absurd ⟨u', hu', w', hw', hi⟩ h
  · rintro ⟨hu, hi⟩
    exact ⟨u, hu, w, QueryCache.cacheQuery_self _ _ _, hi⟩

theorem idxPost_charge (d' d : Cache) (u : EncInput) (_hq : d (encQuery u) = none) (i : ℕ) :
    ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        (if IdxPost d' (d.cacheQuery (encQuery u) w) i then 1 else 0) ≤
      (if IdxPost d' d i then 1 else 0) + ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  by_cases h : IdxPost d' d i
  · rw [if_pos h]
    calc ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
          (if IdxPost d' (d.cacheQuery (encQuery u) w) i then 1 else 0)
        ≤ ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * 1 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_right (by split_ifs <;> simp) _
      _ = 1 := sum_inv_card_mul 1
      _ ≤ 1 + ((2 : ℝ≥0∞) ^ 128)⁻¹ := le_self_add
  · rw [if_neg h, zero_add]
    have hle : ∀ w : BitVec hashBits,
        (if IdxPost d' (d.cacheQuery (encQuery u) w) i then (1 : ℝ≥0∞) else 0) ≤
          if idxOf w = i then 1 else 0 := by
      intro w
      rw [idxPost_cacheQuery_enc u w h]
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd h₁.2 h₂
      · exact zero_le
      · exact le_rfl
    calc ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
          (if IdxPost d' (d.cacheQuery (encQuery u) w) i then 1 else 0)
        ≤ ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            (if idxOf w = i then 1 else 0) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_right (hle w) _
      _ = (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun w : BitVec hashBits => idxOf w = i).card : ℝ≥0∞) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * (1 * (2 ^ 128 : ℕ)) := by
          rw [one_mul]
          exact mul_le_mul_right (Nat.cast_le.2 (card_idxOf_eq_le i)) _
      _ = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
          rw [inv_card_mul_pow128, one_div]

/-! ## Row definitions and disjoint signing bound -/

def rowAcc (d : Cache) (m : Message) : Finset Nonce :=
  Finset.univ.filter fun η => ∃ w, d (encQuery (η ++ m)) = some w ∧ idxOf w ∈ validIdxSet

def rowBad (d : Cache) (m : Message) : Finset Nonce :=
  Finset.univ.filter fun η => ∃ w, d (encQuery (η ++ m)) = some w ∧ idxOf w ∈ validIdxSet ∧
    IdxPre d (η ++ m) (idxOf w)

def rowFresh (d : Cache) (m : Message) : Finset Nonce :=
  Finset.univ.filter fun η => d (encQuery (η ++ m)) = none

def rowRej (d : Cache) (m : Message) : Finset Nonce :=
  Finset.univ.filter fun η => ∃ w, d (encQuery (η ++ m)) = some w ∧ idxOf w ∉ validIdxSet

def rowCached (d : Cache) (m : Message) : Finset Nonce :=
  Finset.univ.filter fun η => (d (encQuery (η ++ m))).isSome

def rowHit (d : Cache) (m : Message) (i : ℕ) : Finset Nonce :=
  Finset.univ.filter fun η => ∃ w, d (encQuery (η ++ m)) = some w ∧ idxOf w ∈ validIdxSet ∧
    ¬ IdxPre d (η ++ m) (idxOf w) ∧ idxOf w = i

theorem rowBad_subset (d : Cache) (m : Message) : rowBad d m ⊆ rowAcc d m := by
  intro η hη
  simp only [rowBad, rowAcc, Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
  obtain ⟨w, hw, hi, -⟩ := hη
  exact ⟨w, hw, hi⟩

theorem card_status (d : Cache) (m : Message) (U : Finset Nonce) :
    U.card = (U ∩ rowAcc d m).card + (U ∩ rowRej d m).card + (U ∩ rowFresh d m).card := by
  have h1 : Disjoint (U ∩ rowAcc d m) (U ∩ rowRej d m) := by
    rw [Finset.disjoint_left]
    intro η h1 h2
    simp only [Finset.mem_inter, rowAcc, rowRej, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨-, w, hw, hi⟩ := h1
    obtain ⟨-, w', hw', hi'⟩ := h2
    rw [hw] at hw'; cases hw'; exact hi' hi
  have h2 : Disjoint (U ∩ rowAcc d m ∪ U ∩ rowRej d m) (U ∩ rowFresh d m) := by
    rw [Finset.disjoint_left]
    intro η h1 h2
    simp only [Finset.mem_union, Finset.mem_inter, rowAcc, rowRej, rowFresh, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨-, w, hw, -⟩ | ⟨-, w, hw, -⟩ <;> rw [hw] at h2 <;> cases h2.2
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
  congr 1; ext η
  simp only [Finset.mem_union, Finset.mem_inter, rowAcc, rowRej, rowFresh, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hη
    rcases hd : d (encQuery (η ++ m)) with _ | w
    · exact Or.inr ⟨hη, rfl⟩
    · by_cases hi : idxOf w ∈ validIdxSet
      · exact Or.inl (Or.inl ⟨hη, w, rfl, hi⟩)
      · exact Or.inl (Or.inr ⟨hη, w, rfl, hi⟩)
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h

theorem frac_acc :
    ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
      (if idxOf w ∈ validIdxSet then (1 : ℝ≥0∞) else 0) = (validIdxSet.card : ℝ≥0∞) / 2 ^ 128 := by
  rw [← Finset.mul_sum, Finset.sum_boole,
    card_idxOf_mem validIdxSet (fun n hn => lt_two_pow_128_of_mem_validIdxSet hn),
    Nat.cast_mul, inv_card_mul_pow128]

theorem frac_split (w : BitVec hashBits) :
    (if idxOf w ∈ validIdxSet then (1 : ℝ≥0∞) else 0) +
      (if idxOf w ∈ validIdxSet then (0 : ℝ≥0∞) else 1) = 1 := by
  split_ifs <;> simp

theorem frac_V (d : Cache) :
    ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
      (if idxOf w ∈ V d then (1 : ℝ≥0∞) else 0) = ((V d).card : ℝ≥0∞) / 2 ^ 128 := by
  rw [← Finset.mul_sum, Finset.sum_boole, card_idxOf_mem _ (V_lt d), Nat.cast_mul,
    inv_card_mul_pow128]

theorem trial_mass (d : Cache) (m : Message) (U : Finset Nonce) (ρ vf af rf : ℝ≥0∞)
    (hsplit : af + rf = 1) (hacc : rowAcc d m ⊆ U)
    (hρ : ((rowBad d m).card : ℝ≥0∞) + (U ∩ rowFresh d m).card * vf ≤
      ρ * ((rowAcc d m).card + (U ∩ rowFresh d m).card * af)) :
    ((rowBad d m).card : ℝ≥0∞) + (U ∩ rowRej d m).card * ρ +
        (U ∩ rowFresh d m).card * (vf + ρ * rf) ≤ ρ * U.card := by
  have hU : (U.card : ℝ≥0∞) = (rowAcc d m).card + (U ∩ rowRej d m).card +
      (U ∩ rowFresh d m).card := by
    rw [card_status d m U, Finset.inter_eq_right.2 hacc]
    push_cast; ring
  rw [hU]
  calc ((rowBad d m).card : ℝ≥0∞) + (U ∩ rowRej d m).card * ρ +
        (U ∩ rowFresh d m).card * (vf + ρ * rf)
      = (((rowBad d m).card : ℝ≥0∞) + (U ∩ rowFresh d m).card * vf) +
          (U ∩ rowRej d m).card * ρ + (U ∩ rowFresh d m).card * (ρ * rf) := by ring
    _ ≤ ρ * ((rowAcc d m).card + (U ∩ rowFresh d m).card * af) +
          (U ∩ rowRej d m).card * ρ + (U ∩ rowFresh d m).card * (ρ * rf) := by gcongr
    _ = ρ * ((rowAcc d m).card + (U ∩ rowRej d m).card +
          (U ∩ rowFresh d m).card * (af + rf)) := by ring
    _ = _ := by rw [hsplit, mul_one]

private theorem cache_eq_of_notMem {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hSub : Cache.Sub d d')
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet)
    {η : Nonce} (hη : η ∉ tried) :
    d' (encQuery (η ++ m)) = d (encQuery (η ++ m)) := by
  rcases hdq : d (encQuery (η ++ m)) with _ | w
  · rcases hd'q : d' (encQuery (η ++ m)) with _ | w'
    · rfl
    · obtain ⟨η', hη', he, -⟩ := hNew _ _ hdq hd'q
      exact absurd (by rw [append_nonce_inj m (encQuery_inj he)]; exact hη') hη
  · exact hSub _ _ hdq

private theorem new_cacheQuery {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet)
    (η : Nonce) {w : BitVec hashBits} (hw : idxOf w ∉ validIdxSet) :
    ∀ q w', d q = none → (d'.cacheQuery (encQuery (η ++ m)) w) q = some w' →
      ∃ η' ∈ insert η tried, q = encQuery (η' ++ m) ∧ idxOf w' ∉ validIdxSet := by
  intro q w' h1 h2
  by_cases hq : q = encQuery (η ++ m)
  · subst hq
    rw [QueryCache.cacheQuery_self] at h2
    obtain rfl := Option.some.inj h2
    exact ⟨η, Finset.mem_insert_self _ _, rfl, hw⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ hq] at h2
    obtain ⟨η', hη', he, hi⟩ := hNew q w' h1 h2
    exact ⟨η', Finset.mem_insert_of_mem hη', he, hi⟩

private theorem new_insert {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet)
    (η : Nonce) :
    ∀ q w, d q = none → d' q = some w →
      ∃ η' ∈ insert η tried, q = encQuery (η' ++ m) ∧ idxOf w ∉ validIdxSet :=
  fun q w h1 h2 =>
    let ⟨η', hη', he, hi⟩ := hNew q w h1 h2
    ⟨η', Finset.mem_insert_of_mem hη', he, hi⟩

private theorem signExt_none {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hSub : Cache.Sub d d')
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet) :
    SignExt m d none d' := by
  refine ⟨hSub, fun q w h1 h2 => ?_, fun _ _ h => by cases h⟩
  obtain ⟨η, -, he, hi⟩ := hNew q w h1 h2
  exact ⟨η, he, fun hi' => absurd hi' hi⟩

private theorem signExt_cached {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hSub : Cache.Sub d d')
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet)
    {η : Nonce} {w : BitVec hashBits} (hi : idxOf w ∈ validIdxSet)
    (hq : d' (encQuery (η ++ m)) = some w) :
    SignExt m d (some (η, ⟨idxOf w, hi⟩)) d' := by
  refine ⟨hSub, fun q w' h1 h2 => ?_, fun η' i h => ?_⟩
  · obtain ⟨η', -, he, hi'⟩ := hNew q w' h1 h2
    exact ⟨η', he, fun h => absurd h hi'⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, hq, rfl⟩

private theorem signExt_fresh {d d' : Cache} {m : Message} {tried : Finset Nonce}
    (hSub : Cache.Sub d d')
    (hNew : ∀ q w, d q = none → d' q = some w →
      ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet)
    {η : Nonce} {w : BitVec hashBits} (hi : idxOf w ∈ validIdxSet)
    (hq : d' (encQuery (η ++ m)) = none) :
    SignExt m d (some (η, ⟨idxOf w, hi⟩)) (d'.cacheQuery (encQuery (η ++ m)) w) := by
  refine ⟨hSub.trans (Cache.sub_cacheQuery_of_none hq w), fun q w' h1 h2 => ?_, fun η' i h => ?_⟩
  · by_cases hqe : q = encQuery (η ++ m)
    · subst hqe
      rw [QueryCache.cacheQuery_self] at h2
      obtain rfl := Option.some.inj h2
      exact ⟨η, rfl, fun _ => rfl⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hqe] at h2
      obtain ⟨η', -, he, hi'⟩ := hNew q w' h1 h2
      exact ⟨η', he, fun h => absurd h hi'⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, QueryCache.cacheQuery_self _ _ _, rfl⟩

private theorem ind_le_V {d : Cache} {m : Message} {η : Nonce} {w : BitVec hashBits}
    (hi : idxOf w ∈ validIdxSet) :
    (if ∃ η' i, (some (η, ⟨idxOf w, hi⟩) : Option (Nonce × ValidIdx)) = some (η', i) ∧
        IdxPre d (η' ++ m) i.val then (1 : ℝ≥0∞) else 0) ≤
      if idxOf w ∈ V d then 1 else 0 := by
  by_cases h1 : ∃ η' i, (some (η, ⟨idxOf w, hi⟩) : Option (Nonce × ValidIdx)) =
      some (η', i) ∧ IdxPre d (η' ++ m) i.val
  · rw [if_pos h1]
    obtain ⟨η', i, he, hpre⟩ := h1
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨u, -, w', hu, hw'⟩ := hpre
    have := mem_V hu (by rw [hw']; exact hi)
    rw [hw'] at this
    rw [if_pos this]
  · rw [if_neg h1]; exact zero_le

private theorem ind_le_rowBad {d : Cache} {m : Message} {η : Nonce} {w : BitVec hashBits}
    (hi : idxOf w ∈ validIdxSet) (hw : d (encQuery (η ++ m)) = some w) :
    (if ∃ η' i, (some (η, ⟨idxOf w, hi⟩) : Option (Nonce × ValidIdx)) = some (η', i) ∧
        IdxPre d (η' ++ m) i.val then (1 : ℝ≥0∞) else 0) ≤
      if η ∈ rowBad d m then 1 else 0 := by
  by_cases h1 : ∃ η' i, (some (η, ⟨idxOf w, hi⟩) : Option (Nonce × ValidIdx)) =
      some (η', i) ∧ IdxPre d (η' ++ m) i.val
  · rw [if_pos h1]
    obtain ⟨η', i, he, hpre⟩ := h1
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [if_pos]
    simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, hi, hpre⟩
  · rw [if_neg h1]; exact zero_le

private theorem not_exists_none {d : Cache} {m : Message} :
    ¬ ∃ (η : Nonce) (i : ValidIdx),
      (none : Option (Nonce × ValidIdx)) = some (η, i) ∧ IdxPre d (η ++ m) i.val := by
  rintro ⟨_, _, h, _⟩; cases h

set_option maxHeartbeats 4000000 in
theorem signRhoLoop_bound (m : Message) (d : Cache) {β J : Type} [Nonempty J]
    (kont : J → Option (Nonce × ValidIdx) → OracleComp Spec β)
    (Fn : Option (Nonce × ValidIdx) → Cache → ℝ≥0∞)
    (Φ : Cache → ℝ≥0∞) (hΦ : EncInvariant Φ) (κ lam ρ : ℝ≥0∞)
    (I : Cache → ℕ → Prop)
    (hI_fresh : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∀ u, I (c.cacheQuery q u) (b - queryCost (.inr q)))
    (hI_cached : ∀ c b q, I c b → (c q).isSome → queryCost (.inr q) ≤ b →
      I c (b - queryCost (.inr q)))
    (hF : ∀ r d' b', SignExt m d r d' → I d' b' → (∀ j, CostAtMost (kont j r) b') →
      Fn r d' ≤ Φ d' + lam * (if ∃ η i, r = some (η, i) ∧ IdxPre d (η ++ m) i.val then 1 else 0) +
        κ * b')
    (hρ : ∀ c : ℕ, (rowFresh d m).card ≤ c + trials → c ≤ (rowFresh d m).card →
      ((rowBad d m).card : ℝ≥0∞) + c * (((V d).card : ℝ≥0∞) / 2 ^ 128) ≤
        ρ * ((rowAcc d m).card + c * ((validIdxSet.card : ℝ≥0∞) / 2 ^ 128))) :
    ∀ (k : ℕ) (tried : Finset Nonce) (d' : Cache) (b : ℕ),
      Cache.Sub d d' →
      (∀ q w, d q = none → d' q = some w →
        ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet) →
      (∀ η ∈ tried, η ∉ rowAcc d m) →
      Φ d' = Φ d →
      tried.card + k ≤ trials →
      I d' b →
      (∀ j, CostAtMost (signIdxLoop m k tried >>= kont j) b) →
      E (run (signIdxLoop m k tried) d')
        (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0)) ≤
        Φ d + κ * b + lam * ρ := by
  have hnone : ∀ (d' : Cache) (b : ℕ) (tried : Finset Nonce), Cache.Sub d d' →
      (∀ q w, d q = none → d' q = some w →
        ∃ η ∈ tried, q = encQuery (η ++ m) ∧ idxOf w ∉ validIdxSet) →
      Φ d' = Φ d → I d' b → (∀ j, CostAtMost (kont j none) b) →
      Fn none d' + (if (none : Option (Nonce × ValidIdx)) = none then lam * ρ else 0) ≤
        Φ d + κ * b + lam * ρ := by
    intro d' b tried hSub hNew hΦd hI hB
    have h := hF none d' b (signExt_none hSub hNew) hI hB
    rw [hΦd, if_neg not_exists_none, mul_zero, add_zero] at h
    rw [if_pos rfl]
    gcongr
  intro k
  induction k with
  | zero =>
    intro tried d' b hSub hNew hTried hΦd hcard hI hB
    rw [signIdxLoop, run_pure, E_pure]
    simp only [signIdxLoop, pure_bind] at hB
    exact hnone d' b tried hSub hNew hΦd hI hB
  | succ k ih =>
    intro tried d' b hSub hNew hTried hΦd hcard hI hB
    by_cases hc : 0 < (Finset.univ \ tried).card
    · simp only [signIdxLoop_succ m k tried hc] at hB ⊢
      have hB' : ∀ j i, CostAtMost (loopBody m k tried (nonceOf tried hc i) >>= kont j) b :=
        fun j => costAtMost_inl_bind _ _ _ (hB j)
      rw [run_query_bind, E_bind, oracleImpl_run_inl, E_bind, E_query_unif]
      simp only [E_pure]
      have hcast : (Finset.univ \ tried).card - 1 + 1 = (Finset.univ \ tried).card := by omega
      have hcR : (((Finset.univ \ tried).card - 1 : ℕ) : ℝ≥0∞) + 1 =
          ((Finset.univ \ tried).card : ℝ≥0∞) := by
        rw [← Nat.cast_add_one, hcast]
      simp only [hcR]
      have hc0 : ((Finset.univ \ tried).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
      have hct : ((Finset.univ \ tried).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      set vf : ℝ≥0∞ := ((V d).card : ℝ≥0∞) / 2 ^ 128 with hvf
      set af : ℝ≥0∞ := (validIdxSet.card : ℝ≥0∞) / 2 ^ 128 with haf
      set rf : ℝ≥0∞ := ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        (if idxOf w ∈ validIdxSet then (0 : ℝ≥0∞) else 1) with hrf
      have hsplit : af + rf = 1 := by
        rw [haf, ← frac_acc, hrf, ← Finset.sum_add_distrib]
        simp_rw [← mul_add, frac_split]
        exact sum_inv_card_mul 1
      let x : Nonce → ℝ≥0∞ := fun η =>
        (if η ∈ rowBad d m then 1 else 0) + (if η ∈ rowRej d m then ρ else 0) +
          (if η ∈ rowFresh d m then vf + ρ * rf else 0)
      have per : ∀ η ∈ Finset.univ \ tried,
          (∀ j, CostAtMost (loopBody m k tried η >>= kont j) b) →
          E (run (loopBody m k tried η) d')
            (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0)) ≤
            Φ d + κ * b + lam * x η := by
        intro η hη hBη
        have hηt : η ∉ tried := (Finset.mem_sdiff.1 hη).2
        have hins : (insert η tried).card + k ≤ trials := by
          rw [Finset.card_insert_of_notMem hηt]; omega
        have hBw : ∀ j w, CostAtMost (afterHash m k tried η w >>= kont j)
            (b - queryCost (.inr (encQuery (η ++ m)))) :=
          fun j => (costAtMost_inr_bind _ _ _ (hBη j)).2
        have hcost : queryCost (.inr (encQuery (η ++ m))) ≤ b :=
          (costAtMost_inr_bind _ _ _ (hBη (Classical.arbitrary J))).1
        have hb₁ : ((b - queryCost (.inr (encQuery (η ++ m))) : ℕ) : ℝ≥0∞) ≤ b :=
          Nat.cast_le.2 (Nat.sub_le _ _)
        have hq : d' (encQuery (η ++ m)) = d (encQuery (η ++ m)) :=
          cache_eq_of_notMem hSub hNew hηt
        simp only [loopBody]
        rw [run_query_bind, E_bind]
        rcases hdq : d (encQuery (η ++ m)) with _ | w
        · rw [hdq] at hq
          have hxη : x η = vf + ρ * rf := by
            have h1 : η ∉ rowBad d m := by
              simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simp
            have h2 : η ∉ rowRej d m := by
              simp only [rowRej, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simp
            have h3 : η ∈ rowFresh d m := by
              simp only [rowFresh, Finset.mem_filter, Finset.mem_univ, true_and, hdq]
            simp only [x, if_neg h1, if_neg h2, if_pos h3, zero_add]
          rw [hxη, oracleImpl_run_inr_none hq, E_bind, E_uniform]
          simp only [E_pure]
          have hΦ' : ∀ w, Φ (d'.cacheQuery (encQuery (η ++ m)) w) = Φ d := fun w =>
            (hΦ d' (η ++ m) w).trans hΦd
          have hSub' : ∀ w, Cache.Sub d (d'.cacheQuery (encQuery (η ++ m)) w) := fun w =>
            hSub.trans (Cache.sub_cacheQuery_of_none hq w)
          have hηacc : η ∉ rowAcc d m := by
            simp only [rowAcc, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simp
          have hTried' : ∀ η' ∈ insert η tried, η' ∉ rowAcc d m := by
            intro η' h'
            rcases Finset.mem_insert.1 h' with rfl | h'
            · exact hηacc
            · exact hTried η' h'
          have perw : ∀ w : BitVec hashBits,
              E (run (afterHash m k tried η w) (d'.cacheQuery (encQuery (η ++ m)) w))
                (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0)) ≤
              Φ d + κ * b + lam * ((if idxOf w ∈ V d then 1 else 0) +
                (if idxOf w ∈ validIdxSet then 0 else ρ)) := by
            intro w
            by_cases hi : idxOf w ∈ validIdxSet
            · rw [afterHash, dif_pos hi, run_pure, E_pure, if_pos hi, add_zero]
              simp only [reduceCtorEq, if_false, add_zero]
              have hBk : ∀ j, CostAtMost (kont j (some (η, ⟨idxOf w, hi⟩)))
                  (b - queryCost (.inr (encQuery (η ++ m)))) := fun j => by
                have := hBw j w
                rwa [afterHash, dif_pos hi, pure_bind] at this
              refine (hF _ _ _ (signExt_fresh hSub hNew hi hq)
                (hI_fresh d' b _ hI hq hcost w) hBk).trans ?_
              rw [hΦ' w]
              calc _ ≤ Φ d + lam * (if idxOf w ∈ V d then 1 else 0) + κ * b := by
                    gcongr
                    · exact ind_le_V hi
                _ = _ := by ring
            · rw [afterHash, dif_neg hi, if_neg hi]
              have hBk : ∀ j, CostAtMost (signIdxLoop m k (insert η tried) >>= kont j)
                  (b - queryCost (.inr (encQuery (η ++ m)))) := fun j => by
                have := hBw j w
                rwa [afterHash, dif_neg hi] at this
              refine (ih (insert η tried) _ _ (hSub' w) (new_cacheQuery hNew η hi) hTried'
                (hΦ' w) hins (hI_fresh d' b _ hI hq hcost w) hBk).trans ?_
              calc _ ≤ Φ d + κ * b + lam * ρ := by gcongr
                _ ≤ _ := by gcongr; exact le_add_self
          calc ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                E (run (afterHash m k tried η w) (d'.cacheQuery (encQuery (η ++ m)) w))
                  (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0))
              ≤ ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                  (Φ d + κ * b + lam * ((if idxOf w ∈ V d then 1 else 0) +
                    (if idxOf w ∈ validIdxSet then 0 else ρ))) :=
                Finset.sum_le_sum fun w _ => mul_le_mul_right (perw w) _
            _ = Φ d + κ * b + lam * (vf + ρ * rf) := by
                have hρw : ∀ w : BitVec hashBits, (if idxOf w ∈ validIdxSet then 0 else ρ) =
                    ρ * (if idxOf w ∈ validIdxSet then (0 : ℝ≥0∞) else 1) := fun w => by
                  split_ifs <;> simp
                simp_rw [hρw, mul_add, Finset.sum_add_distrib, sum_inv_card_mul]
                rw [hvf, ← frac_V d, hrf]
                simp only [Finset.mul_sum]
                have h1 : (∑ x : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                    (lam * if idxOf x ∈ V d then 1 else 0)) =
                    ∑ x : BitVec hashBits, lam * ((Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                      if idxOf x ∈ V d then 1 else 0) :=
                  Finset.sum_congr rfl fun _ _ => by ring
                have h2 : (∑ x : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                    (lam * (ρ * if idxOf x ∈ validIdxSet then 0 else 1))) =
                    ∑ x : BitVec hashBits, lam * (ρ * ((Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                      if idxOf x ∈ validIdxSet then 0 else 1)) :=
                  Finset.sum_congr rfl fun _ _ => by ring
                rw [h1, h2]
        · rw [hdq] at hq
          rw [oracleImpl_run_inr_some hq, E_pure]
          by_cases hi : idxOf w ∈ validIdxSet
          · have hxη : x η = if η ∈ rowBad d m then 1 else 0 := by
              have h2 : η ∉ rowRej d m := by
                simp only [rowRej, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simpa using hi
              have h3 : η ∉ rowFresh d m := by
                simp only [rowFresh, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simp
              simp only [x, if_neg h2, if_neg h3, add_zero]
            rw [hxη, afterHash, dif_pos hi, run_pure, E_pure]
            simp only [reduceCtorEq, if_false, add_zero]
            have hBk : ∀ j, CostAtMost (kont j (some (η, ⟨idxOf w, hi⟩)))
                (b - queryCost (.inr (encQuery (η ++ m)))) := fun j => by
              have := hBw j w
              rwa [afterHash, dif_pos hi, pure_bind] at this
            refine (hF _ _ _ (signExt_cached hSub hNew hi hq)
              (hI_cached d' b _ hI (by simp [hq]) hcost) hBk).trans ?_
            rw [hΦd]
            calc _ ≤ Φ d + lam * (if η ∈ rowBad d m then 1 else 0) + κ * b := by
                  gcongr
                  · exact ind_le_rowBad hi hdq
              _ = _ := by ring
          · have hxη : x η = ρ := by
              have h1 : η ∉ rowBad d m := by
                simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simpa using
                  fun h => absurd h hi
              have h2 : η ∈ rowRej d m := by
                simp only [rowRej, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simpa using hi
              have h3 : η ∉ rowFresh d m := by
                simp only [rowFresh, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simp
              simp only [x, if_neg h1, if_pos h2, if_neg h3, zero_add, add_zero]
            rw [hxη, afterHash, dif_neg hi]
            have hBk : ∀ j, CostAtMost (signIdxLoop m k (insert η tried) >>= kont j)
                (b - queryCost (.inr (encQuery (η ++ m)))) := fun j => by
              have := hBw j w
              rwa [afterHash, dif_neg hi] at this
            have hηacc : η ∉ rowAcc d m := by
              simp only [rowAcc, Finset.mem_filter, Finset.mem_univ, true_and, hdq]; simpa using hi
            have hTried' : ∀ η' ∈ insert η tried, η' ∉ rowAcc d m := by
              intro η' h'
              rcases Finset.mem_insert.1 h' with rfl | h'
              · exact hηacc
              · exact hTried η' h'
            refine (ih (insert η tried) d' _ hSub (new_insert hNew η) hTried' hΦd hins
              (hI_cached d' b _ hI (by simp [hq]) hcost) hBk).trans ?_
            gcongr
      have hacc : rowAcc d m ⊆ Finset.univ \ tried := by
        intro η hη
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hTried η h hη⟩
      have hbad : (Finset.univ \ tried) ∩ rowBad d m = rowBad d m :=
        Finset.inter_eq_right.2 ((rowBad_subset d m).trans hacc)
      have hsum : ∑ η ∈ Finset.univ \ tried, x η =
          ((rowBad d m).card : ℝ≥0∞) + ((Finset.univ \ tried) ∩ rowRej d m).card * ρ +
            ((Finset.univ \ tried) ∩ rowFresh d m).card * (vf + ρ * rf) := by
        simp only [x]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
          nsmul_eq_mul, nsmul_eq_mul, mul_one, hbad]
      have hfreshcard : (rowFresh d m).card ≤
          ((Finset.univ \ tried) ∩ rowFresh d m).card + trials := by
        have h1 : rowFresh d m ⊆ ((Finset.univ \ tried) ∩ rowFresh d m) ∪ tried := by
          intro η hη
          by_cases ht : η ∈ tried
          · exact Finset.mem_union_right _ ht
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2
              ⟨Finset.mem_univ _, ht⟩, hη⟩)
        have := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        omega
      have hmass := trial_mass d m (Finset.univ \ tried) ρ vf af rf hsplit hacc
        (hρ _ hfreshcard (Finset.card_le_card Finset.inter_subset_right))
      rw [← hsum] at hmass
      have hstep1 : ∀ j : Fin ((Finset.univ \ tried).card - 1 + 1),
          ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
            E (run (loopBody m k tried (nonceOf tried hc j)) d')
              (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0)) ≤
          ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
            (Φ d + κ * b + lam * x (nonceOf tried hc j)) :=
        fun j => mul_le_mul_right (per _ (nonceOf_mem tried hc j) (fun i => hB' i j)) _
      have hstep2 := sum_fin_equivFin hcast fun η =>
        ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ * (Φ d + κ * b + lam * x η)
      calc ∑ j, ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
            E (run (loopBody m k tried (nonceOf tried hc j)) d')
              (fun p => Fn p.1 p.2 + (if p.1 = none then lam * ρ else 0))
          ≤ ∑ j, ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
              (Φ d + κ * b + lam * x (nonceOf tried hc j)) :=
            Finset.sum_le_sum fun j _ => hstep1 j
        _ = ∑ η ∈ Finset.univ \ tried, ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
              (Φ d + κ * b + lam * x η) := hstep2
        _ = (Φ d + κ * b) + ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
              (lam * ∑ η ∈ Finset.univ \ tried, x η) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
        _ ≤ (Φ d + κ * b) + ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
              (lam * (ρ * (Finset.univ \ tried).card)) := by gcongr
        _ = Φ d + κ * b + lam * ρ := by
            have : ((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ *
                (lam * (ρ * (Finset.univ \ tried).card)) =
                lam * ρ * (((Finset.univ \ tried).card : ℝ≥0∞)⁻¹ * (Finset.univ \ tried).card) := by
              ring
            rw [this, ENNReal.inv_mul_cancel hc0 hct, mul_one]
    · rw [signIdxLoop, dif_neg hc, run_pure, E_pure]
      simp only [signIdxLoop, dif_neg hc, pure_bind] at hB
      exact hnone d' b tried hSub hNew hΦd hI hB

theorem signRho_bound (m : Message) (d : Cache) {β J : Type} [Nonempty J]
    (k : J → Option (Nonce × ValidIdx) → OracleComp Spec β)
    (Fn : Option (Nonce × ValidIdx) → Cache → ℝ≥0∞)
    (Φ : Cache → ℝ≥0∞) (hΦ : EncInvariant Φ) (κ lam ρ : ℝ≥0∞)
    (I : Cache → ℕ → Prop)
    (hI_fresh : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∀ u, I (c.cacheQuery q u) (b - queryCost (.inr q)))
    (hI_cached : ∀ c b q, I c b → (c q).isSome → queryCost (.inr q) ≤ b →
      I c (b - queryCost (.inr q)))
    (hF : ∀ r d' b', SignExt m d r d' → I d' b' → (∀ j, CostAtMost (k j r) b') →
      Fn r d' ≤ Φ d' + lam * (if ∃ η i, r = some (η, i) ∧ IdxPre d (η ++ m) i.val then 1 else 0) +
        κ * b')
    (hρ : ∀ c : ℕ, (rowFresh d m).card ≤ c + trials → c ≤ (rowFresh d m).card →
      ((rowBad d m).card : ℝ≥0∞) + c * (((V d).card : ℝ≥0∞) / 2 ^ 128) ≤
        ρ * ((rowAcc d m).card + c * ((validIdxSet.card : ℝ≥0∞) / 2 ^ 128)))
    {b : ℕ} (hI : I d b) (hB : ∀ j, CostAtMost (signIdx m >>= k j) b) :
    E (run (signIdx m) d) (fun p => Fn p.1 p.2) ≤ Φ d + lam * ρ + κ * b := by
  have h := signRhoLoop_bound m d k Fn Φ hΦ κ lam ρ I hI_fresh hI_cached hF hρ
    trials ∅ d b (Cache.Sub.refl d) (fun q w h1 h2 => by rw [h1] at h2; cases h2)
    (fun η h => by simp at h) rfl (by simp) hI hB
  refine (E_mono _ fun p => le_self_add).trans (h.trans (le_of_eq ?_))
  ring

/-! ## Row accounting for `RowPotential` -/

theorem rowHit_subset (d : Cache) (m : Message) (i : ℕ) :
    rowHit d m i ⊆ rowAcc d m \ rowBad d m := by
  intro η hη
  simp only [rowHit, Finset.mem_filter, Finset.mem_univ, true_and] at hη
  obtain ⟨w, hw, hi, hn, -⟩ := hη
  simp only [Finset.mem_sdiff, rowAcc, rowBad, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨w, hw, hi⟩, ?_⟩
  rintro ⟨w', hw', -, hpre⟩
  rw [hw] at hw'; cases hw'; exact hn hpre

theorem rowHit_eq_empty (d : Cache) (m : Message) {i : ℕ} (hi : i ∉ V d) :
    rowHit d m i = ∅ := by
  ext η
  simp only [rowHit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨w, hw, hv, -, rfl⟩
  exact hi (mem_V hw hv)

theorem sum_rowHit (d : Cache) (m : Message) :
    ∑ i ∈ V d, (rowHit d m i).card = (rowAcc d m \ rowBad d m).card := by
  have hdisj : ∀ i ∈ V d, ∀ j ∈ V d, i ≠ j → Disjoint (rowHit d m i) (rowHit d m j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro η h1 h2
    simp only [rowHit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨w, hw, -, -, rfl⟩ := h1
    obtain ⟨w', hw', -, -, rfl⟩ := h2
    rw [hw] at hw'; cases hw'; exact hij rfl
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext η
  simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, -, hη⟩
    exact Finset.mem_sdiff.1 (rowHit_subset d m i hη)
  · rintro ⟨hacc, hbad⟩
    simp only [rowAcc, Finset.mem_filter, Finset.mem_univ, true_and] at hacc
    obtain ⟨w, hw, hi⟩ := hacc
    refine ⟨idxOf w, mem_V hw hi, ?_⟩
    simp only [rowHit, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨w, hw, hi, fun hpre => hbad ?_, rfl⟩
    simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, hi, hpre⟩

theorem sum_rowFree_le (d : Cache) :
    ∑ m, (rowAcc d m \ rowBad d m).card ≤ (V d).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p => ((d (encQuery (p.2 ++ p.1))).map idxOf).getD 0) ?_ ?_
  · intro p hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ,
      true_and, Finset.mem_sdiff, rowAcc, Finset.mem_filter] at hp
    obtain ⟨⟨w, hw, hi⟩, -⟩ := hp
    simp only [Finset.mem_coe, hw, Option.map_some, Option.getD_some]
    exact mem_V hw hi
  · intro p hp p' hp' heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ,
      true_and, Finset.mem_sdiff, rowAcc, rowBad, Finset.mem_filter] at hp hp'
    obtain ⟨⟨w, hw, hi⟩, hn⟩ := hp
    obtain ⟨⟨w', hw', hi'⟩, -⟩ := hp'
    simp only [hw, hw', Option.map_some, Option.getD_some] at heq
    by_contra hne
    apply hn
    refine ⟨w, hw, hi, p'.2 ++ p'.1, ?_, w', hw', heq.symm⟩
    intro he
    apply hne
    obtain ⟨h1, h2⟩ := append_pair_inj he
    exact Sigma.ext h2.symm (heq_of_eq h1.symm)

theorem sum_rowCached_le (d : Cache) :
    ∑ m, (rowCached d m).card ≤ encCount d := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => p.2 ++ p.1) ?_ ?_
  · intro p hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ,
      true_and, rowCached, Finset.mem_filter] at hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hp
  · intro p _ p' _ heq
    obtain ⟨h1, h2⟩ := append_pair_inj heq
    exact Sigma.ext h2 (heq_of_eq h1)

section Step

variable {d : Cache} {m₀ : Message} {η₀ : Nonce} (w : BitVec hashBits)

theorem cacheQuery_enc_apply (m : Message) (η : Nonce) :
    (d.cacheQuery (encQuery (η₀ ++ m₀)) w) (encQuery (η ++ m)) =
      if m = m₀ ∧ η = η₀ then some w else d (encQuery (η ++ m)) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact QueryCache.cacheQuery_self _ _ _
  · refine QueryCache.cacheQuery_of_ne _ _ fun he => h ?_
    exact (append_pair_inj (encQuery_inj he)).symm

variable (hfresh : d (encQuery (η₀ ++ m₀)) = none)
include hfresh

theorem rowCached_cacheQuery (m : Message) :
    (rowCached (d.cacheQuery (encQuery (η₀ ++ m₀)) w) m).card =
      (rowCached d m).card + if m = m₀ then 1 else 0 := by
  by_cases hm : m = m₀
  · subst hm
    rw [if_pos rfl]
    have hnot : η₀ ∉ rowCached d m := by simp [rowCached, hfresh]
    have : rowCached (d.cacheQuery (encQuery (η₀ ++ m)) w) m = insert η₀ (rowCached d m) := by
      ext η
      simp only [rowCached, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        cacheQuery_enc_apply]
      by_cases h : η = η₀ <;> simp [h]
    rw [this, Finset.card_insert_of_notMem hnot]
  · rw [if_neg hm, add_zero]
    refine congrArg Finset.card ?_
    ext η
    simp only [rowCached, Finset.mem_filter, Finset.mem_univ, true_and, cacheQuery_enc_apply,
      hm, false_and, if_false]

theorem rowAcc_cacheQuery (m : Message) :
    (rowAcc (d.cacheQuery (encQuery (η₀ ++ m₀)) w) m).card =
      (rowAcc d m).card + if m = m₀ ∧ idxOf w ∈ validIdxSet then 1 else 0 := by
  by_cases hm : m = m₀ ∧ idxOf w ∈ validIdxSet
  · obtain ⟨rfl, hi⟩ := hm
    rw [if_pos ⟨rfl, hi⟩]
    have hnot : η₀ ∉ rowAcc d m := by simp [rowAcc, hfresh]
    have : rowAcc (d.cacheQuery (encQuery (η₀ ++ m)) w) m = insert η₀ (rowAcc d m) := by
      ext η
      simp only [rowAcc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        cacheQuery_enc_apply]
      by_cases h : η = η₀
      · simp [h, hi]
      · simp [h]
    rw [this, Finset.card_insert_of_notMem hnot]
  · rw [if_neg hm, add_zero]
    refine congrArg Finset.card ?_
    ext η
    simp only [rowAcc, Finset.mem_filter, Finset.mem_univ, true_and, cacheQuery_enc_apply]
    by_cases h : m = m₀ ∧ η = η₀
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, if_true, Option.some.injEq, exists_eq_left', hfresh, reduceCtorEq,
        false_and, exists_false, iff_false]
      exact fun hi => hm ⟨rfl, hi⟩
    · simp only [h, if_false]

theorem V_cacheQuery :
    (V (d.cacheQuery (encQuery (η₀ ++ m₀)) w)).card =
      (V d).card + if idxOf w ∈ validIdxSet ∧ idxOf w ∉ V d then 1 else 0 := by
  have hmem : ∀ i, i ∈ V (d.cacheQuery (encQuery (η₀ ++ m₀)) w) ↔
      i ∈ V d ∨ (idxOf w ∈ validIdxSet ∧ idxOf w = i) := by
    intro i
    rw [mem_V_iff, mem_V_iff]
    constructor
    · rintro ⟨u, w', hu, hi, rfl⟩
      by_cases he : u = η₀ ++ m₀
      · subst he
        rw [QueryCache.cacheQuery_self] at hu; cases hu
        exact Or.inr ⟨hi, rfl⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ (fun h => he (encQuery_inj h))] at hu
        exact Or.inl ⟨u, w', hu, hi, rfl⟩
    · rintro (⟨u, w', hu, hi, rfl⟩ | ⟨hi, rfl⟩)
      · have hne : u ≠ η₀ ++ m₀ := by rintro rfl; rw [hfresh] at hu; cases hu
        refine ⟨u, w', ?_, hi, rfl⟩
        rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hne (encQuery_inj h))]
        exact hu
      · exact ⟨η₀ ++ m₀, w, QueryCache.cacheQuery_self _ _ _, hi, rfl⟩
  split_ifs with h
  · have : V (d.cacheQuery (encQuery (η₀ ++ m₀)) w) = insert (idxOf w) (V d) := by
      ext i; rw [hmem, Finset.mem_insert]
      constructor
      · rintro (h' | ⟨-, rfl⟩)
        · exact Or.inr h'
        · exact Or.inl rfl
      · rintro (rfl | h')
        · exact Or.inr ⟨h.1, rfl⟩
        · exact Or.inl h'
    rw [this, Finset.card_insert_of_notMem h.2]
  · rw [add_zero]; congr 1; ext i; rw [hmem]
    constructor
    · rintro (h' | ⟨hi, rfl⟩)
      · exact h'
      · by_contra hn; exact h ⟨hi, hn⟩
    · exact Or.inl

theorem rowBad_cacheQuery (m : Message) :
    (rowBad (d.cacheQuery (encQuery (η₀ ++ m₀)) w) m).card ≤
      (rowBad d m).card + (rowHit d m (idxOf w)).card +
        if m = m₀ ∧ idxOf w ∈ V d then 1 else 0 := by
  set d' := d.cacheQuery (encQuery (η₀ ++ m₀)) w with hd'
  have hsub : rowBad d' m ⊆ rowBad d m ∪ rowHit d m (idxOf w) ∪
      (if m = m₀ ∧ idxOf w ∈ V d then {η₀} else ∅) := by
    intro η hη
    simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and, hd',
      cacheQuery_enc_apply] at hη
    obtain ⟨w₁, hw₁, hi₁, u, hu, w₂, hw₂, hidx⟩ := hη
    by_cases hnew : m = m₀ ∧ η = η₀
    · obtain ⟨rfl, rfl⟩ := hnew
      simp only [and_self, if_true, Option.some.injEq] at hw₁
      subst hw₁
      apply Finset.mem_union_right
      have hu' : d (encQuery u) = some w₂ := by
        rwa [QueryCache.cacheQuery_of_ne _ _ (fun h => hu (encQuery_inj h))] at hw₂
      have hV : idxOf w ∈ V d := by rw [← hidx]; exact mem_V hu' (hidx ▸ hi₁)
      rw [if_pos ⟨rfl, hV⟩]; exact Finset.mem_singleton_self _
    · rw [if_neg hnew] at hw₁
      by_cases hu0 : u = η₀ ++ m₀
      · subst hu0
        rw [QueryCache.cacheQuery_self] at hw₂; cases hw₂
        by_cases hpre : IdxPre d (η ++ m) (idxOf w₁)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w₁, hw₁, hi₁, hpre⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [rowHit, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w₁, hw₁, hi₁, hpre, hidx.symm⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [rowBad, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨w₁, hw₁, hi₁, u, hu, w₂, ?_, hidx⟩
        rwa [QueryCache.cacheQuery_of_ne _ _ (fun h => hu0 (encQuery_inj h))] at hw₂
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add (Finset.card_union_le _ _) ?_
  split_ifs <;> simp

end Step

section Other

variable {d : Cache} {q : Query} (hq : ∀ u : EncInput, q ≠ encQuery u) (w : BitVec hashBits)
include hq

theorem enc_apply_of_ne (u : EncInput) : (d.cacheQuery q w) (encQuery u) = d (encQuery u) :=
  QueryCache.cacheQuery_of_ne _ _ (hq u).symm

theorem rowCached_of_ne (m : Message) : rowCached (d.cacheQuery q w) m = rowCached d m := by
  simp only [rowCached, enc_apply_of_ne hq]

theorem rowAcc_of_ne (m : Message) : rowAcc (d.cacheQuery q w) m = rowAcc d m := by
  simp only [rowAcc, enc_apply_of_ne hq]

theorem idxPre_of_ne (u : EncInput) (i : ℕ) : IdxPre (d.cacheQuery q w) u i ↔ IdxPre d u i := by
  simp only [IdxPre, enc_apply_of_ne hq]

theorem rowBad_of_ne (m : Message) : rowBad (d.cacheQuery q w) m = rowBad d m := by
  simp only [rowBad, enc_apply_of_ne hq, idxPre_of_ne hq]

theorem V_of_ne : V (d.cacheQuery q w) = V d := by
  ext i; simp only [mem_V_iff, enc_apply_of_ne hq]

end Other

end Submissions.UpperRiscv
