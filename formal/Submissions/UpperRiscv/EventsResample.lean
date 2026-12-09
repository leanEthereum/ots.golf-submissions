import Submissions.UpperRiscv.KeygenRec

/-!
# Forgery events, `Spr`, and fiber resampling bounds

* `Spr`: a cached answer at a non-keygen point hits an honest keygen value (`SprRoot`, `SprTop`,
  `SprChain`), with `not_spr_kc`, `not_spr_fExp`, `not_spr_empty`, and `spr_charge`;
* `verify_support` and `events_verify_trace`: an accepting run of `schemeVerify` in a cache `c'`
  produces `Spr c' ξ`, a hit on `fHid`, or an encoding index collision;
* `fiberA`, `viewB`, `fiberB`, and `hits_charge_A`, `hits_charge_B`: hitting any fixed query point
  on a fiber has conditional probability at most `ε = 2 ^ (-128)`.
-/

open OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

namespace Submissions.UpperRiscv

open OptimalOTS OptimalOTS.OracleAlgorithm

private theorem hashBits_eq : hashBits = 256 := rfl
private theorem msgBits_eq : msgBits = 256 := rfl
private theorem targetSum_eq : targetSum = 160 := rfl

attribute [local irreducible] hashBits blockBits msgBits securityBits maxSignatureBits
  keygenBudget signBudget verifyBudget trials nibbleSum validIdxSet

/-- The per-event unit `2 ^ (-128)`. -/
def ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- An indicator in `ℝ≥0∞`. -/
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by rw [ind, if_pos h]
theorem ind_not {p : Prop} (h : ¬ p) : ind p = 0 := by rw [ind, if_neg h]
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; by_cases hp : p <;> simp [hp, h]
theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Total weight of a finite set of records. -/
def sumW (T : Finset Rec) : ℝ≥0∞ := ∑ _ξ ∈ T, wRec

theorem sumW_eq_card_mul (T : Finset Rec) : sumW T = (T.card : ℝ≥0∞) * wRec := by
  unfold sumW; rw [Finset.sum_const, nsmul_eq_mul]

theorem sumW_mono {T T' : Finset Rec} (h : T ⊆ T') : sumW T ≤ sumW T' :=
  Finset.sum_le_sum_of_subset h

/-! ## Unconditional cache membership helpers (without `GoodRec`) -/

private theorem foldl_cacheQuery_isSome_mem (ξ : Rec) (l : List (Fin 32 × Fin 16))
    (c0 : Cache) (q : Query) :
    ((l.foldl (fun c p => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) c0) q).isSome →
      (c0 q).isSome ∨ ∃ p ∈ l, q = qC ξ p.1 p.2 := by
  induction l generalizing c0 with
  | nil => intro h; exact Or.inl h
  | cons p ps ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨p', hp', hq⟩
    · by_cases hqp : q = qC ξ p.1 p.2
      · exact Or.inr ⟨p, List.mem_cons_self, hqp⟩
      · rw [cacheQuery_apply_ne _ _ hqp] at h1
        exact Or.inl h1
    · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', hq⟩

theorem kc_isSome_or (ξ : Rec) (q : Query) (h : (kc ξ q).isSome) :
    q = qR ξ ∨ ∃ k t, q = qC ξ k t := by
  unfold kc at h
  by_cases hq : q = qR ξ
  · exact Or.inl hq
  · rw [cacheQuery_apply_ne _ _ hq] at h
    rcases foldl_cacheQuery_isSome_mem ξ chainPairs ∅ q h with h0 | ⟨⟨k, t⟩, _, hq'⟩
    · simp [QueryCache.empty_apply] at h0
    · exact Or.inr ⟨k, t, hq'⟩

theorem fHid_isSome_or (idx₁ : BitVec 128) (ξ : Rec) (q : Query)
    (h : (fHid idx₁ ξ q).isSome) :
    ∃ k t, t.val < (discloseIdx idx₁ k).val ∧ q = qC ξ k t := by
  unfold fHid at h
  rcases foldl_cacheQuery_isSome_mem ξ _ ∅ q h with h0 | ⟨⟨k, t⟩, hp, hq'⟩
  · simp [QueryCache.empty_apply] at h0
  · simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨k, t, hp.2, hq'⟩

/-! ## `Spr`: preimage / collision against keygen values -/

def SprRoot (d : Cache) (ξ : Rec) : Prop :=
  ∃ x : BitVec 6144, x ≠ rootIn ξ ∧ ∃ w, d (rootQuery x) = some w ∧ w.setWidth 128 = pkOf ξ

def SprTop (d : Cache) (ξ : Rec) : Prop :=
  ∃ (v : BitVec 160) (k : Fin 32), v ≠ valC ξ k ⟨15, by decide⟩ ∧
    ∃ w, d (chainQuery v) = some w ∧ w.setWidth 192 = topC ξ k

def SprChain (d : Cache) (ξ : Rec) : Prop :=
  ∃ (v : BitVec 160) (w : BitVec hashBits), d (chainQuery v) = some w ∧
    ∃ (k : Fin 32) (t : Fin 16), 0 < t.val ∧ v ≠ valC ξ k ⟨t.val - 1, by omega⟩ ∧
      w.setWidth 160 = valC ξ k t

def Spr (d : Cache) (ξ : Rec) : Prop :=
  SprRoot d ξ ∨ SprTop d ξ ∨ SprChain d ξ

theorem Spr.mono {c c' : Cache} (h : Cache.Sub c c') {ξ : Rec} : Spr c ξ → Spr c' ξ := by
  rintro (⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩)
  · exact Or.inl ⟨x, hx, w, h _ _ hw, heq⟩
  · exact Or.inr (Or.inl ⟨v, k, hv, w, h _ _ hw, heq⟩)
  · exact Or.inr (Or.inr ⟨v, w, h _ _ hw, k, t, ht, hv, heq⟩)

theorem not_spr_empty (ξ : Rec) : ¬ Spr ∅ ξ := by
  rintro (⟨_, _, _, hw, _⟩ | ⟨_, _, _, _, hw, _⟩ | ⟨_, _, hw, _, _, _, _, _⟩) <;>
    simp [QueryCache.empty_apply] at hw

theorem not_spr_kc {ξ : Rec} (hG : GoodRec ξ) : ¬ Spr (kc ξ) ξ := by
  rintro (⟨x, hx, w, hw, _⟩ | ⟨v, k, hv, w, hw, htop⟩ | ⟨v, w, hw, k, t, ht, hv, hval⟩)
  · rcases (kc_eq_some_iff hG _ _).1 hw with ⟨hq, _⟩ | ⟨k, t, hq, _⟩
    · exact hx (rootQuery_injective hq)
    · exact chainQuery_ne_rootQuery _ _ hq.symm
  · rcases (kc_eq_some_iff hG _ _).1 hw with ⟨hq, _⟩ | ⟨k₁, t₁, hq, hw'⟩
    · exact chainQuery_ne_rootQuery _ _ hq
    · have hv' : v = valC ξ k₁ t₁ := chainQuery_injective hq
      have hne : (k₁, t₁) ≠ (k, ⟨15, by decide⟩) := by
        intro heq
        apply hv
        have hk : k₁ = k := congrArg Prod.fst heq
        have ht : t₁ = ⟨15, by decide⟩ := congrArg Prod.snd heq
        rw [hv', hk, ht]
      rw [hw'] at htop
      exact hG.noTopColl k₁ t₁ k hne htop
  · rcases (kc_eq_some_iff hG _ _).1 hw with ⟨hq, _⟩ | ⟨k₁, t₁, hq, hw'⟩
    · exact chainQuery_ne_rootQuery _ _ hq
    · have hv' : v = valC ξ k₁ t₁ := chainQuery_injective hq
      rw [hw'] at hval
      by_cases ht15 : t₁.val = 15
      · have ht1 : t₁ = ⟨15, by decide⟩ := Fin.ext ht15
        rw [ht1] at hval
        exact hG.noTopVal k₁ k t hval
      · have ht1lt : t₁.val + 1 < 16 := by omega
        have hstep : (ξ.2.1 k₁ t₁).setWidth 160 = valC ξ k₁ ⟨t₁.val + 1, ht1lt⟩ := rfl
        rw [hstep] at hval
        obtain ⟨hk, ht'⟩ := hG.injVal k₁ ⟨t₁.val + 1, ht1lt⟩ k t hval
        have htv : t₁.val + 1 = t.val := by
          have := congrArg Fin.val ht'
          simpa using this
        have ht1' : t₁ = ⟨t.val - 1, by omega⟩ := Fin.ext (by change t₁.val = t.val - 1; omega)
        apply hv
        rw [hv', hk, ht1']

theorem not_spr_fExp {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) :
    ¬ Spr (fExp idx₁ ξ) ξ := by
  intro hs
  apply not_spr_kc hG
  have hsub : Cache.Sub (fExp idx₁ ξ) (kc ξ) := by
    intro q w hq
    rw [← fExp_extend_fHid hG idx₁]
    exact Cache.extend_apply_of_some hq
  exact hs.mono hsub

theorem spr_of_extend {c f : Cache} {ξ : Rec} (h : Spr (Cache.extend c f) ξ) :
    Spr c ξ ∨ Spr f ξ := by
  have split : ∀ q w, Cache.extend c f q = some w → c q = some w ∨ f q = some w := by
    intro q w hq
    rw [Cache.extend_apply] at hq
    cases hc : c q with
    | some u => rw [hc] at hq; left; simpa using hq
    | none => rw [hc] at hq; right; simpa using hq
  rcases h with ⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩
  · rcases split _ _ hw with h1 | h2
    · exact Or.inl (Or.inl ⟨x, hx, w, h1, heq⟩)
    · exact Or.inr (Or.inl ⟨x, hx, w, h2, heq⟩)
  · rcases split _ _ hw with h1 | h2
    · exact Or.inl (Or.inr (Or.inl ⟨v, k, hv, w, h1, heq⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨v, k, hv, w, h2, heq⟩))
  · rcases split _ _ hw with h1 | h2
    · exact Or.inl (Or.inr (Or.inr ⟨v, w, h1, k, t, ht, hv, heq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, w, h2, k, t, ht, hv, heq⟩))

theorem spr_cacheQuery_ne_len (c : Cache) (ξ : Rec) (q : Query) (u : BitVec hashBits)
    (h160 : q.1 ≠ 160) (h6144 : q.1 ≠ 6144) :
    Spr (c.cacheQuery q u) ξ ↔ Spr c ξ := by
  have hne_root : ∀ x, rootQuery x ≠ q := fun x h => h6144 (congrArg Sigma.fst h.symm)
  have hne_chain : ∀ v, chainQuery v ≠ q := fun v h => h160 (congrArg Sigma.fst h.symm)
  constructor
  · rintro (⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩)
    · rw [cacheQuery_apply_ne _ _ (hne_root x)] at hw
      exact Or.inl ⟨x, hx, w, hw, heq⟩
    · rw [cacheQuery_apply_ne _ _ (hne_chain v)] at hw
      exact Or.inr (Or.inl ⟨v, k, hv, w, hw, heq⟩)
    · rw [cacheQuery_apply_ne _ _ (hne_chain v)] at hw
      exact Or.inr (Or.inr ⟨v, w, hw, k, t, ht, hv, heq⟩)
  · rintro (⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩)
    · exact Or.inl ⟨x, hx, w, by rw [cacheQuery_apply_ne _ _ (hne_root x)]; exact hw, heq⟩
    · exact Or.inr (Or.inl ⟨v, k, hv, w, by rw [cacheQuery_apply_ne _ _ (hne_chain v)]; exact hw, heq⟩)
    · exact Or.inr (Or.inr ⟨v, w, by rw [cacheQuery_apply_ne _ _ (hne_chain v)]; exact hw, k, t, ht, hv, heq⟩)

theorem spr_cacheQuery_enc (c : Cache) (ξ : Rec) (u : EncInput) (w : BitVec hashBits) :
    Spr (c.cacheQuery (encQuery u) w) ξ ↔ Spr c ξ := by
  have hlen : (encQuery u).1 = 384 := by simp [encQuery, msgBits_eq]
  exact spr_cacheQuery_ne_len c ξ (encQuery u) w (by omega) (by omega)

/-! ### `spr_charge` -/

private theorem bv_xor_left {n : ℕ} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv_xor_mid {n : ℕ} (a b : BitVec n) : (a ^^^ b) ^^^ a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv_xor_right {n : ℕ} (a b : BitVec n) : (a ^^^ b) ^^^ b = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv_setWidth_xor {m : ℕ} (hm : m ≤ hashBits) (u : BitVec hashBits) (d : BitVec m) :
    (u ^^^ d.setWidth hashBits).setWidth m = u.setWidth m ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < hashBits := lt_of_lt_of_le hi hm
  simp [hi, hi']

private theorem card_bitVec_setWidth_eq (m : ℕ) (hm : m ≤ hashBits) (target : BitVec m) :
    (Finset.univ.filter fun u : BitVec hashBits => u.setWidth m = target).card * 2 ^ m =
      Fintype.card (BitVec hashBits) := by
  let A := {u : BitVec hashBits // u.setWidth m = target}
  have e : A × BitVec m ≃ BitVec hashBits :=
    { toFun := fun p => p.1.1 ^^^ p.2.setWidth hashBits
      invFun := fun u =>
        let d := u.setWidth m ^^^ target
        (⟨u ^^^ d.setWidth hashBits, by
          rw [bv_setWidth_xor hm]
          exact bv_xor_left _ _⟩, d)
      left_inv := fun ⟨⟨u, hu⟩, d⟩ => by
        have hd : (u ^^^ d.setWidth hashBits).setWidth m ^^^ target = d := by
          rw [bv_setWidth_xor hm, hu]
          exact bv_xor_mid _ _
        apply Prod.ext
        · apply Subtype.ext
          change (u ^^^ d.setWidth hashBits) ^^^
            ((u ^^^ d.setWidth hashBits).setWidth m ^^^ target).setWidth hashBits = u
          rw [hd]; exact bv_xor_right _ _
        · exact hd
      right_inv := fun u => bv_xor_right _ _ }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bitVec, Fintype.card_subtype] at hc
  exact hc

private theorem avg_setWidth_eq (m : ℕ) (hm : m ≤ hashBits) (target : BitVec m) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (u.setWidth m = target) = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have h1 : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (u.setWidth m = target) =
      ((Finset.univ.filter fun u : BitVec hashBits => u.setWidth m = target).card : ℝ≥0∞) *
        (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    have hind : ∀ u : BitVec hashBits,
        ind (u.setWidth m = target) = if u.setWidth m = target then (1 : ℝ≥0∞) else 0 := fun u => by
      unfold ind; by_cases h : u.setWidth m = target <;> simp [h]
    simp_rw [hind]
    exact Finset.sum_boole (R := ℝ≥0∞) _ _
  rw [h1]
  have hcard : ((Finset.univ.filter fun u : BitVec hashBits => u.setWidth m = target).card : ℝ≥0∞) *
      (2 : ℝ≥0∞) ^ m = Fintype.card (BitVec hashBits) := by
    exact_mod_cast card_bitVec_setWidth_eq m hm target
  have h0 : (Fintype.card (BitVec hashBits) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card (BitVec hashBits) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hm0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
  have hmt : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc ((Finset.univ.filter fun u : BitVec hashBits => u.setWidth m = target).card : ℝ≥0∞) *
        (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹
      = (((Finset.univ.filter fun u : BitVec hashBits => u.setWidth m = target).card : ℝ≥0∞) *
          (2 : ℝ≥0∞) ^ m) * (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
        rw [mul_assoc _ _ ((2 : ℝ≥0∞) ^ m)⁻¹, mul_comm (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹,
          ← mul_assoc, mul_assoc _ ((2 : ℝ≥0∞) ^ m), ENNReal.mul_inv_cancel hm0 hmt, mul_one]
    _ = (Fintype.card (BitVec hashBits) : ℝ≥0∞) * (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
          ((2 : ℝ≥0∞) ^ m)⁻¹ := by rw [hcard]
    _ = ((2 : ℝ≥0∞) ^ m)⁻¹ := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul]

theorem spr_charge (c : Cache) (ξ : Rec) (q : Query) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (Spr (c.cacheQuery q u) ξ) ≤
      ind (Spr c ξ) + if q.1 = 160 ∨ q.1 = 6144 then ε else 0 := by
  by_cases h6144 : q.1 = 6144
  · rw [if_pos (Or.inr h6144)]
    have hstep : ∀ u : BitVec hashBits,
        ind (Spr (c.cacheQuery q u) ξ) ≤ ind (Spr c ξ) + ind (u.setWidth 128 = pkOf ξ) := by
      intro u
      have himp : Spr (c.cacheQuery q u) ξ → Spr c ξ ∨ u.setWidth 128 = pkOf ξ := by
        rintro (⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩)
        · by_cases hxq : rootQuery x = q
          · rw [hxq, cacheQuery_apply_self] at hw
            exact Or.inr (by rw [Option.some.inj hw]; exact heq)
          · rw [cacheQuery_apply_ne _ _ hxq] at hw
            exact Or.inl (Or.inl ⟨x, hx, w, hw, heq⟩)
        · have hne : chainQuery v ≠ q := fun h => by
            have := congrArg Sigma.fst h; rw [h6144] at this; norm_num [chainQuery] at this
          rw [cacheQuery_apply_ne _ _ hne] at hw
          exact Or.inl (Or.inr (Or.inl ⟨v, k, hv, w, hw, heq⟩))
        · have hne : chainQuery v ≠ q := fun h => by
            have := congrArg Sigma.fst h; rw [h6144] at this; norm_num [chainQuery] at this
          rw [cacheQuery_apply_ne _ _ hne] at hw
          exact Or.inl (Or.inr (Or.inr ⟨v, w, hw, k, t, ht, hv, heq⟩))
      exact (ind_mono himp).trans (ind_or_le _ _)
    calc ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (Spr (c.cacheQuery q u) ξ)
        ≤ ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            (ind (Spr c ξ) + ind (u.setWidth 128 = pkOf ξ)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_right (hstep u) _
      _ = (∑ _u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (Spr c ξ)) +
            ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              ind (u.setWidth 128 = pkOf ξ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => mul_add ..
      _ = ind (Spr c ξ) + ε := by
          rw [sum_inv_card_mul, avg_setWidth_eq 128 (by rw [hashBits_eq]; omega) (pkOf ξ), ε]
  · by_cases h160 : q.1 = 160
    · rw [if_pos (Or.inl h160)]
      have hstep : ∀ u : BitVec hashBits,
          ind (Spr (c.cacheQuery q u) ξ) ≤ ind (Spr c ξ) +
            (∑ k : Fin 32, ind (u.setWidth 192 = topC ξ k)) +
            (∑ k : Fin 32, ∑ t : Fin 16, ind (u.setWidth 160 = valC ξ k t)) := by
        intro u
        by_cases hs : Spr (c.cacheQuery q u) ξ
        · rw [ind_of hs]
          rcases hs with ⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩
          · have hne : rootQuery x ≠ q := fun h => by
              have := congrArg Sigma.fst h; rw [h160] at this; norm_num [rootQuery] at this
            rw [cacheQuery_apply_ne _ _ hne] at hw
            have hc : Spr c ξ := Or.inl ⟨x, hx, w, hw, heq⟩
            rw [ind_of hc]; exact le_add_right le_self_add
          · by_cases hvq : chainQuery v = q
            · rw [hvq, cacheQuery_apply_self] at hw
              have hu : u.setWidth 192 = topC ξ k := by rw [Option.some.inj hw]; exact heq
              have hle : (1 : ℝ≥0∞) ≤ ∑ k' : Fin 32, ind (u.setWidth 192 = topC ξ k') := by
                rw [← ind_of hu]
                exact Finset.single_le_sum (f := fun k' => ind (u.setWidth 192 = topC ξ k'))
                  (fun _ _ => zero_le) (Finset.mem_univ k)
              exact hle.trans (le_add_right (le_add_left le_rfl))
            · rw [cacheQuery_apply_ne _ _ hvq] at hw
              have hc : Spr c ξ := Or.inr (Or.inl ⟨v, k, hv, w, hw, heq⟩)
              rw [ind_of hc]; exact le_add_right le_self_add
          · by_cases hvq : chainQuery v = q
            · rw [hvq, cacheQuery_apply_self] at hw
              have hu : u.setWidth 160 = valC ξ k t := by rw [Option.some.inj hw]; exact heq
              have hle : (1 : ℝ≥0∞) ≤ ∑ k' : Fin 32, ∑ t' : Fin 16, ind (u.setWidth 160 = valC ξ k' t') := by
                rw [← ind_of hu]
                refine (Finset.single_le_sum (f := fun t' => ind (u.setWidth 160 = valC ξ k t'))
                  (fun _ _ => zero_le) (Finset.mem_univ t)).trans ?_
                exact Finset.single_le_sum (f := fun k' => ∑ t' : Fin 16, ind (u.setWidth 160 = valC ξ k' t'))
                  (fun _ _ => zero_le) (Finset.mem_univ k)
              exact hle.trans (le_add_left le_rfl)
            · rw [cacheQuery_apply_ne _ _ hvq] at hw
              have hc : Spr c ξ := Or.inr (Or.inr ⟨v, w, hw, k, t, ht, hv, heq⟩)
              rw [ind_of hc]; exact le_add_right le_self_add
        · rw [ind_not hs]; exact zero_le
      have htop : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            (∑ k : Fin 32, ind (u.setWidth 192 = topC ξ k)) = 32 * ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hm : 192 ≤ hashBits := by rw [hashBits_eq]; omega
        simp_rw [avg_setWidth_eq 192 hm]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hchain : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            (∑ k : Fin 32, ∑ t : Fin 16, ind (u.setWidth 160 = valC ξ k t)) =
            512 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        have h1 : ∀ u : BitVec hashBits,
            (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              (∑ k : Fin 32, ∑ t : Fin 16, ind (u.setWidth 160 = valC ξ k t)) =
            ∑ k : Fin 32, ∑ t : Fin 16,
              (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (u.setWidth 160 = valC ξ k t) := by
          intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ k : Fin 32,
            ∑ u : BitVec hashBits, ∑ t : Fin 16,
              (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (u.setWidth 160 = valC ξ k t) =
            16 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
          intro k; rw [Finset.sum_comm]
          have hm : 160 ≤ hashBits := by rw [hashBits_eq]; omega
          simp_rw [avg_setWidth_eq 160 hm]
          simp [Finset.sum_const, nsmul_eq_mul]
        simp_rw [h2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hbound : 32 * ((2 : ℝ≥0∞) ^ 192)⁻¹ + 512 * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ ε := by
        have h192 : ((2 : ℝ≥0∞) ^ 192)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
          ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by omega))
        calc 32 * ((2 : ℝ≥0∞) ^ 192)⁻¹ + 512 * ((2 : ℝ≥0∞) ^ 160)⁻¹
            ≤ 32 * ((2 : ℝ≥0∞) ^ 160)⁻¹ + 512 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by gcongr
          _ = 544 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
          _ ≤ (2 ^ 32 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
              refine mul_le_mul_left ?_ _; norm_num
          _ = ε := by
              unfold ε
              rw [show (160 : ℕ) = 32 + 128 from rfl, pow_add,
                ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                ← mul_assoc,
                ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
      calc ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (Spr (c.cacheQuery q u) ξ)
          ≤ ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              (ind (Spr c ξ) + (∑ k : Fin 32, ind (u.setWidth 192 = topC ξ k)) +
                (∑ k : Fin 32, ∑ t : Fin 16, ind (u.setWidth 160 = valC ξ k t))) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_right (hstep u) _
        _ = (∑ _u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ind (Spr c ξ)) +
              (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                (∑ k : Fin 32, ind (u.setWidth 192 = topC ξ k))) +
              (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                (∑ k : Fin 32, ∑ t : Fin 16, ind (u.setWidth 160 = valC ξ k t))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
        _ = ind (Spr c ξ) + (32 * ((2 : ℝ≥0∞) ^ 192)⁻¹ + 512 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            rw [sum_inv_card_mul, htop, hchain, add_assoc]
        _ ≤ ind (Spr c ξ) + ε := add_le_add_right hbound _
    · rw [if_neg (by tauto), add_zero]
      have heq : ∀ u : BitVec hashBits, ind (Spr (c.cacheQuery q u) ξ) = ind (Spr c ξ) :=
        fun u => ind_congr (spr_cacheQuery_ne_len c ξ q u h160 h6144)
      simp_rw [heq]
      rw [sum_inv_card_mul]

/-! ## Verification support and forgery-to-event analysis -/

/-- Cache-witnessed chain evaluation: `n + 1` hashes from `v` reaching `top`. -/
def ChainEvalIn (c : Cache) : ℕ → BitVec 160 → BitVec 192 → Prop
  | 0, v, top => ∃ w, c (chainQuery v) = some w ∧ w.setWidth 192 = top
  | n + 1, v, top => ∃ w, c (chainQuery v) = some w ∧ ChainEvalIn c n (w.setWidth 160) top

theorem ChainEvalIn.mono {c c' : Cache} (h : Cache.Sub c c') :
    ∀ {n v top}, ChainEvalIn c n v top → ChainEvalIn c' n v top
  | 0, _, _, ⟨w, hw, heq⟩ => ⟨w, h _ _ hw, heq⟩
  | n + 1, _, _, ⟨w, hw, hrest⟩ => ⟨w, h _ _ hw, hrest.mono h⟩

private theorem run_hash_support {n : ℕ} (x : BitVec n) (c : Cache)
    (p : BitVec hashBits × Cache) (hp : p ∈ support (run (OptimalOTS.hash x) c)) :
    Cache.Sub c p.2 ∧ p.2 ⟨n, x⟩ = some p.1 := by
  have hrun : run (OptimalOTS.hash x) c = (oracleImpl (Sum.inr ⟨n, x⟩)).run c := by
    unfold OptimalOTS.hash run; simp [simulateQ_query]
  rw [hrun] at hp
  cases hc : c ⟨n, x⟩ with
  | none =>
    rw [oracleImpl_run_inr_none hc] at hp
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    obtain ⟨u, _, heq⟩ := hp
    cases heq
    refine ⟨?_, cacheQuery_apply_self _ _ _⟩
    intro q' w' hq'
    dsimp only
    have hne : q' ≠ ⟨n, x⟩ := fun h => by rw [h, hc] at hq'; cases hq'
    rw [cacheQuery_apply_ne _ _ hne]; exact hq'
  | some w0 =>
    rw [oracleImpl_run_inr_some hc] at hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    cases hp
    exact ⟨Cache.Sub.refl c, hc⟩

attribute [local semireducible] hashBits in
theorem chainEval_support : ∀ (n : ℕ) (v : BitVec 160) (c : Cache)
    (p : BitVec hashBits × Cache), p ∈ support (run (chainEval n v) c) →
      Cache.Sub c p.2 ∧ ChainEvalIn p.2 n v (p.1.setWidth 192)
  | 0, v, c, p, hp => by
    unfold chainEval at hp
    obtain ⟨hsub, hw⟩ := run_hash_support v c p hp
    exact ⟨hsub, ⟨p.1, hw, rfl⟩⟩
  | n + 1, v, c, p, hp => by
    unfold chainEval at hp
    rw [run_bind, support_bind] at hp
    obtain ⟨⟨w, c₁⟩, h₁, h₂⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨hsub₁, hw⟩ := run_hash_support v c ⟨w, c₁⟩ h₁
    obtain ⟨hsub₂, hrest⟩ := chainEval_support n (w.setWidth 160) c₁ p h₂
    exact ⟨hsub₁.trans hsub₂, ⟨w, hsub₂ _ _ hw, hrest⟩⟩

attribute [local semireducible] hashBits in
theorem verifyChainsFrom_support (idx : BitVec 128) (σ : List Bool) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 32) (tops : Fin 32 → BitVec 192) (c : Cache)
      (p : (Fin 32 → BitVec 192) × Cache),
      p ∈ support (run (verifyChainsFrom idx σ rem tops) c) →
        Cache.Sub c p.2 ∧
          (∀ k : Fin 32, k.val < 32 - rem → p.1 k = tops k) ∧
          (∀ k : Fin 32, 32 - rem ≤ k.val →
            ChainEvalIn p.2 (nibble idx k)
              (ofBits 160 ((σ.drop (128 + 160 * k.val)).take 160)) (p.1 k))
  | 0, _, tops, c, p, hp => by
    unfold verifyChainsFrom at hp
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
    cases hp
    exact ⟨Cache.Sub.refl c, fun _ _ => rfl, fun k hk => by omega⟩
  | rem + 1, hrem, tops, c, p, hp => by
    unfold verifyChainsFrom at hp
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk, run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨out, c₁⟩, h₁, h₂⟩ := hp
    obtain ⟨hsub₁, hch⟩ := chainEval_support (nibble idx ⟨31 - rem, hk⟩)
      (ofBits 160 ((σ.drop (128 + 160 * (31 - rem))).take 160)) c ⟨out, c₁⟩ h₁
    obtain ⟨hsub₂, hlt, hge⟩ := verifyChainsFrom_support idx σ rem (by omega)
      (Function.update tops ⟨31 - rem, hk⟩ (out.setWidth 192)) c₁ p h₂
    refine ⟨hsub₁.trans hsub₂, ?_, ?_⟩
    · intro k hkv
      have hkv' : k.val < 32 - rem := by omega
      have hne : k ≠ ⟨31 - rem, hk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hlt k hkv', Function.update_of_ne hne]
    · intro k hkv
      by_cases heq : k = ⟨31 - rem, hk⟩
      · subst heq
        have hlt' : (⟨31 - rem, hk⟩ : Fin 32).val < 32 - rem := by dsimp; omega
        rw [hlt ⟨31 - rem, hk⟩ hlt', Function.update_self]
        exact hch.mono hsub₂
      · have hge' : 32 - rem ≤ k.val := by
          have : k.val ≠ 31 - rem := fun h => heq (Fin.ext h)
          omega
        exact hge k hge'

theorem verify_support (pk : PublicKey) (m : Message) (σ : List Bool) (c : Cache)
    (p : Bool × Cache) (hp : p ∈ support (run (schemeVerify pk m σ) c)) :
    Cache.Sub c p.2 ∧
      (p.1 = true →
        ∃ (η : Nonce) (words : Fin 32 → BitVec 160),
          σ = encodeSig η words ∧
          ∃ w, p.2 (encQuery (η ++ m)) = some w ∧
            idxOf w ∈ validIdxSet ∧
            ∃ tops : Fin 32 → BitVec 192,
              (∀ k : Fin 32, ChainEvalIn p.2 (nibble (w.setWidth 128) k) (words k) (tops k)) ∧
              ∃ rw_, p.2 (rootQuery (packRoot tops)) = some rw_ ∧
                rw_.setWidth 128 = pk) := by
  unfold schemeVerify at hp
  by_cases hlen : σ.length = sigBits
  · have hne_false : (σ.length != sigBits) = false := by simp [hlen]
    simp only [hne_false, Bool.false_eq_true, ↓reduceIte] at hp
    rw [run_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨w, c₁⟩, h₁, hp⟩ := hp
    obtain ⟨hsub₁, hw₁⟩ := run_hash_support (ofBits 128 (σ.take 128) ++ m) c ⟨w, c₁⟩ h₁
    by_cases hsum : nibbleSum (w.setWidth 128) = targetSum
    · have hsum_false : (nibbleSum (w.setWidth 128) != targetSum) = false := by simp [hsum]
      simp only [hsum_false, Bool.false_eq_true, ↓reduceIte] at hp
      rw [run_bind, support_bind] at hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨⟨tops, c₂⟩, h₂, hp⟩ := hp
      obtain ⟨hsub₂, _, hch⟩ := verifyChainsFrom_support (w.setWidth 128) σ 32 le_rfl
        (fun _ => 0) c₁ ⟨tops, c₂⟩ h₂
      rw [run_bind, support_bind] at hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨⟨rw_, c₃⟩, h₃, hp⟩ := hp
      obtain ⟨hsub₃, hrw⟩ := run_hash_support (packRoot tops) c₂ ⟨rw_, c₃⟩ h₃
      rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
      cases hp
      refine ⟨hsub₁.trans (hsub₂.trans hsub₃), fun hok => ?_⟩
      simp only [decide_eq_true_eq] at hok
      have hidx_mem : idxOf w ∈ validIdxSet :=
        mem_validIdxSet_iff.2 ⟨w.setWidth 128, hsum, rfl⟩
      refine ⟨ofBits 128 (σ.take 128),
        fun k => ofBits 160 ((σ.drop (128 + 160 * k.val)).take 160),
        (ofBits_extract_sig_eq σ hlen).symm, w, ?_, hidx_mem, tops, ?_, rw_, hrw, hok⟩
      · exact hsub₃ _ _ (hsub₂ _ _ hw₁)
      · intro k
        exact (hch k (Nat.zero_le _)).mono hsub₃
    · have hsum_true : (nibbleSum (w.setWidth 128) != targetSum) = true := by simp [hsum]
      simp only [hsum_true, ↓reduceIte] at hp
      rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
      cases hp
      exact ⟨hsub₁, fun h => by cases h⟩
  · have hne_true : (σ.length != sigBits) = true := by simp [hlen]
    simp only [hne_true, ↓reduceIte] at hp
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
    cases hp
    exact ⟨Cache.Sub.refl c, fun h => by cases h⟩

/-- Tracing a chain evaluation backwards from `topC ξ k` either triggers `SprTop`/`SprChain`
or recovers the honest value and witnesses that `c` queried `qC ξ k ⟨15 - n, _⟩`. -/
theorem chainEvalIn_trace (c : Cache) (ξ : Rec) (k : Fin 32) :
    ∀ (n : ℕ) (hn : n ≤ 15) (v : BitVec 160),
      ChainEvalIn c n v (topC ξ k) →
        SprTop c ξ ∨ SprChain c ξ ∨
          (v = valC ξ k ⟨15 - n, by omega⟩ ∧ (c (qC ξ k ⟨15 - n, by omega⟩)).isSome)
  | 0, _, v, ⟨w, hw, htop⟩ => by
    by_cases hv : v = valC ξ k ⟨15, by decide⟩
    · right; right
      refine ⟨hv, ?_⟩
      show (c (chainQuery (valC ξ k ⟨15, by decide⟩))).isSome
      rw [← hv, hw]; rfl
    · left
      exact ⟨v, k, hv, w, hw, htop⟩
  | n + 1, hn, v, ⟨w, hw, hrest⟩ => by
    rcases chainEvalIn_trace c ξ k n (by omega) (w.setWidth 160) hrest with htop | hch | ⟨hwv, _⟩
    · exact Or.inl htop
    · exact Or.inr (Or.inl hch)
    · by_cases hv : v = valC ξ k ⟨15 - (n + 1), by omega⟩
      · right; right
        refine ⟨hv, ?_⟩
        show (c (chainQuery (valC ξ k ⟨15 - (n + 1), by omega⟩))).isSome
        rw [← hv, hw]; rfl
      · right; left
        refine ⟨v, w, hw, k, ⟨15 - n, by omega⟩, by dsimp; omega, ?_, hwv⟩
        have hpred : (⟨(15 - n) - 1, by omega⟩ : Fin 16) = ⟨15 - (n + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hpred]

/-- Two distinct 128-bit indices with the same nibble sum must differ with one strictly larger
at some chain position `k : Fin 32`. -/
theorem exists_nibble_lt_of_ne_same_sum {idx₁ idx₂ : BitVec 128}
    (hsum : nibbleSum idx₁ = nibbleSum idx₂) (hne : idx₁ ≠ idx₂) :
    ∃ k : Fin 32, nibble idx₁ k < nibble idx₂ k := by
  by_contra h
  push Not at h
  have heq : ∀ k : Fin 32, nibble idx₂ k = nibble idx₁ k := by
    by_contra hex
    push Not at hex
    obtain ⟨k₀, hk₀⟩ := hex
    have hlt : nibble idx₂ k₀ < nibble idx₁ k₀ := lt_of_le_of_ne (h k₀) hk₀
    have hsum_lt : ∑ k : Fin 32, nibble idx₂ k < ∑ k : Fin 32, nibble idx₁ k :=
      Finset.sum_lt_sum (fun k _ => h k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
    have hs1 : nibbleSum idx₁ = ∑ k : Fin 32, nibble idx₁ k := by unfold nibbleSum; rfl
    have hs2 : nibbleSum idx₂ = ∑ k : Fin 32, nibble idx₂ k := by unfold nibbleSum; rfl
    omega
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 4 < 32 := by omega
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 := heq ⟨i / 4, hk⟩
  have hbits : (idx₂.toNat >>> (4 * (i / 4))) % 16 = (idx₁.toNat >>> (4 * (i / 4))) % 16 := h1
  have htest : Nat.testBit ((idx₂.toNat >>> (4 * (i / 4))) % 16) (i % 4) =
      Nat.testBit ((idx₁.toNat >>> (4 * (i / 4))) % 16) (i % 4) :=
    congrArg (fun x => Nat.testBit x (i % 4)) hbits
  simp only [Nat.testBit_mod_two_pow, show (16 : ℕ) = 2 ^ 4 from rfl, hr, decide_true,
    Nat.testBit_shiftRight, show 4 * (i / 4) + i % 4 = i from Nat.div_add_mod i 4] at htest
  simpa [BitVec.getLsbD] using htest.symm

/-- Master forgery-to-event analysis for `schemeVerify`: given an accepting verification trace
in cache `c'` for record `ξ`, either `Spr c' ξ` holds, or:
* `qR ξ` and every `qC ξ k (discloseIdx idx₂ k)` are queried in `c'`, AND
* `words k = valC ξ k (discloseIdx idx₂ k)` for all `k`. -/
theorem events_verify_trace {c' : Cache} {ξ : Rec} {idx₂ : BitVec 128}
    {words : Fin 32 → BitVec 160} {tops : Fin 32 → BitVec 192} {rw_ : BitVec hashBits}
    (hch : ∀ k : Fin 32, ChainEvalIn c' (nibble idx₂ k) (words k) (tops k))
    (hrw : c' (rootQuery (packRoot tops)) = some rw_)
    (hpk : rw_.setWidth 128 = pkOf ξ) :
    Spr c' ξ ∨
      ((c' (qR ξ)).isSome ∧
        ∀ k : Fin 32, words k = valC ξ k (discloseIdx idx₂ k) ∧
          (c' (qC ξ k (discloseIdx idx₂ k))).isSome) := by
  by_cases hroot : packRoot tops = rootIn ξ
  · have htops : tops = topC ξ := packRoot_injective hroot
    have hqR : (c' (qR ξ)).isSome := by
      show (c' (rootQuery (rootIn ξ))).isSome
      rw [← hroot, hrw]; rfl
    by_cases hall : ∀ k : Fin 32,
        words k = valC ξ k (discloseIdx idx₂ k) ∧ (c' (qC ξ k (discloseIdx idx₂ k))).isSome
    · exact Or.inr ⟨hqR, hall⟩
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      have hchk : ChainEvalIn c' (nibble idx₂ k) (words k) (topC ξ k) := by
        rw [← htops]; exact hch k
      have hle15 : nibble idx₂ k ≤ 15 := Nat.le_of_lt_succ (nibble_lt idx₂ k)
      rcases chainEvalIn_trace c' ξ k (nibble idx₂ k) hle15 (words k) hchk with
        htop | hchain | ⟨hv, hq⟩
      · exact Or.inl (Or.inr (Or.inl htop))
      · exact Or.inl (Or.inr (Or.inr hchain))
      · exfalso
        exact hk hv hq
  · exact Or.inl (Or.inl ⟨packRoot tops, hroot, rw_, hrw, hpk⟩)

/-! ## Fibers and hitting-probability bounds -/

/-- The finite set of all keygen records, kept irreducible so `whnf` never expands `Fintype Rec`. -/
def univRec : Finset Rec := Finset.univ

theorem univRec_eq : univRec = Finset.univ := rfl

attribute [irreducible] univRec

/-- Stage-A fiber: all keygen records with public key `pk`. -/
def fiberA (pk : PublicKey) : Finset Rec :=
  univRec.filter fun ξ : Rec => pkOf ξ = pk

/-- Stage-B public view when signing discloses index `idx`:
the 32 disclosed words, all chain outputs at positions `≥ discloseIdx idx k`, and the root output. -/
abbrev ViewB := (Fin 32 → BitVec 160) × (Fin 32 → Fin 16 → BitVec hashBits) × BitVec hashBits

def viewB (idx : BitVec 128) (ξ : Rec) : ViewB :=
  (discloseWords (skOf ξ) idx,
   fun k t => if (discloseIdx idx k).val ≤ t.val then ξ.2.1 k t else 0,
   ξ.2.2)

/-- Stage-B fiber: all keygen records sharing the public view `v` for index `idx`. -/
def fiberB (idx : BitVec 128) (v : ViewB) : Finset Rec :=
  univRec.filter fun ξ : Rec => viewB idx ξ = v

theorem pkOf_of_viewB_eq {idx : BitVec 128} {ξ₁ ξ₂ : Rec} (h : viewB idx ξ₁ = viewB idx ξ₂) :
    pkOf ξ₁ = pkOf ξ₂ := by
  have hrh : ξ₁.2.2 = ξ₂.2.2 := congrArg (fun x => x.2.2) h
  unfold pkOf; rw [hrh]

theorem discloseWords_of_viewB_eq {idx : BitVec 128} {ξ₁ ξ₂ : Rec}
    (h : viewB idx ξ₁ = viewB idx ξ₂) :
    discloseWords (skOf ξ₁) idx = discloseWords (skOf ξ₂) idx :=
  congrArg Prod.fst h

/-- Records with the same `viewB idx` have identical `valC` at all exposed positions `≥ discloseIdx idx k`. -/
theorem valC_of_viewB_eq {idx : BitVec 128} {ξ₁ ξ₂ : Rec} (h : viewB idx ξ₁ = viewB idx ξ₂)
    (k : Fin 32) :
    ∀ (t : Fin 16), (discloseIdx idx k).val ≤ t.val → valC ξ₁ k t = valC ξ₂ k t := by
  intro t ht
  rcases t with ⟨n, hn⟩
  induction n with
  | zero =>
    have hd0 : discloseIdx idx k = ⟨0, by decide⟩ := Fin.ext (by
      change (discloseIdx idx k).val = 0
      change (discloseIdx idx k).val ≤ 0 at ht
      omega)
    have hdw := congrFun (discloseWords_of_viewB_eq h) k
    simpa [discloseWords, skOf, hd0] using hdw
  | succ m _ =>
    by_cases heq : (discloseIdx idx k).val = m + 1
    · have hdm : discloseIdx idx k = ⟨m + 1, hn⟩ := Fin.ext heq
      have hdw := congrFun (discloseWords_of_viewB_eq h) k
      simpa [discloseWords, skOf, hdm] using hdw
    · have hle : (discloseIdx idx k).val ≤ m := by
        change (discloseIdx idx k).val ≤ m + 1 at ht; omega
      have hout := congrFun (congrFun (congrArg (fun x => x.2.1) h) k) ⟨m, by omega⟩
      dsimp only [viewB] at hout
      rw [if_pos hle, if_pos hle] at hout
      show (ξ₁.2.1 k ⟨m, by omega⟩).setWidth 160 = (ξ₂.2.1 k ⟨m, by omega⟩).setWidth 160
      rw [hout]

/-- Records with the same `viewB idx` have identical exposed cache `fExp idx`. -/
theorem fExp_of_viewB_eq {idx : BitVec 128} {ξ₁ ξ₂ : Rec} (h : viewB idx ξ₁ = viewB idx ξ₂) :
    fExp idx ξ₁ = fExp idx ξ₂ := by
  have hout : ∀ k (t : Fin 16), (discloseIdx idx k).val ≤ t.val → ξ₁.2.1 k t = ξ₂.2.1 k t := by
    intro k t ht
    have h' := congrFun (congrFun (congrArg (fun x => x.2.1) h) k) t
    dsimp only [viewB] at h'
    rwa [if_pos ht, if_pos ht] at h'
  have hrh : ξ₁.2.2 = ξ₂.2.2 := congrArg (fun x => x.2.2) h
  have htop : topC ξ₁ = topC ξ₂ := funext fun k => by
    unfold topC
    have hle15 : (discloseIdx idx k).val ≤ (⟨15, by decide⟩ : Fin 16).val := by
      have := (discloseIdx idx k).isLt; dsimp; omega
    rw [hout k ⟨15, by decide⟩ hle15]
  have hqR : qR ξ₁ = qR ξ₂ := by unfold qR rootIn; rw [htop]
  have hfold : ∀ (l : List (Fin 32 × Fin 16)),
      (∀ p ∈ l, (discloseIdx idx p.1).val ≤ p.2.val) →
      ∀ c0 : Cache,
        l.foldl (fun c p => c.cacheQuery (qC ξ₁ p.1 p.2) (ξ₁.2.1 p.1 p.2)) c0 =
        l.foldl (fun c p => c.cacheQuery (qC ξ₂ p.1 p.2) (ξ₂.2.1 p.1 p.2)) c0 := by
    intro l hl
    induction l with
    | nil => intro c0; rfl
    | cons p ps ih =>
      intro c0
      simp only [List.foldl_cons]
      have hp : (discloseIdx idx p.1).val ≤ p.2.val := hl p List.mem_cons_self
      have hq : qC ξ₁ p.1 p.2 = qC ξ₂ p.1 p.2 := by
        unfold qC; rw [valC_of_viewB_eq h p.1 p.2 hp]
      rw [hq, hout p.1 p.2 hp]
      exact ih (fun p' hp' => hl p' (List.mem_cons_of_mem _ hp')) _
  unfold fExp
  rw [hfold _ (fun p hp => by
      simp only [List.mem_filter, decide_eq_true_eq] at hp; exact hp.2) ∅, hqR, hrh]

private theorem card_filter_rec_congr' {P Q : Rec → Prop}
    {instP : DecidablePred P} {instQ : DecidablePred Q}
    (h : ∀ ξ, P ξ ↔ Q ξ) :
    (@Finset.filter Rec P instP Finset.univ).card = (@Finset.filter Rec Q instQ Finset.univ).card := by
  let _ := instP; let _ := instQ
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

private theorem fiber_ratio_eq {P Q : Rec → Prop} {m : ℕ}
    {instP : DecidablePred P} {instP' : DecidablePred P}
    {instPQ : DecidablePred fun ξ => P ξ ∧ Q ξ}
    (hcard : (@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ) instPQ Finset.univ).card * 2 ^ m =
      (@Finset.filter Rec P instP' Finset.univ).card) :
    ∑ ξ ∈ @Finset.filter Rec P instP Finset.univ, wRec * ind (Q ξ) =
      ((2 : ℝ≥0∞) ^ m)⁻¹ * sumW (@Finset.filter Rec P instP Finset.univ) := by
  let instQ : DecidablePred Q := fun ξ => Classical.propDecidable (Q ξ)
  have hcard' : (@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
      (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card * 2 ^ m =
      (@Finset.filter Rec P instP Finset.univ).card := by
    rw [card_filter_rec_congr' (instQ := instPQ) (fun _ => Iff.rfl),
        card_filter_rec_congr' (instQ := instP') (fun _ => Iff.rfl)]
    exact hcard
  have hsum : ∑ ξ ∈ @Finset.filter Rec P instP Finset.univ, wRec * ind (Q ξ) =
      ((@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
        (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card : ℝ≥0∞) * wRec := by
    rw [← Finset.mul_sum]
    have hboole : ∑ ξ ∈ @Finset.filter Rec P instP Finset.univ, ind (Q ξ) =
        ((@Finset.filter Rec Q instQ (@Finset.filter Rec P instP Finset.univ)).card : ℝ≥0∞) := by
      have : ∀ ξ, ind (Q ξ) = @ite _ (Q ξ) (instQ ξ) (1 : ℝ≥0∞) 0 := fun ξ => by
        unfold ind; by_cases h : Q ξ <;> simp [h]
      simp_rw [this]
      letI := instQ
      exact Finset.sum_boole (R := ℝ≥0∞) _ _
    rw [hboole, Finset.filter_filter, mul_comm]
  rw [hsum, sumW_eq_card_mul]
  have hm0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
  have hmt : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hc : ((@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
      (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ m =
      ((@Finset.filter Rec P instP Finset.univ).card : ℝ≥0∞) := by exact_mod_cast hcard'
  calc ((@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
        (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card : ℝ≥0∞) * wRec
      = ((@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
        (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ m)⁻¹) * wRec := by
        rw [ENNReal.mul_inv_cancel hm0 hmt, mul_one]
    _ = (((@Finset.filter Rec (fun ξ => P ξ ∧ Q ξ)
        (fun ξ => @instDecidableAnd _ _ (instP ξ) (instQ ξ)) Finset.univ).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ m) *
          ((2 : ℝ≥0∞) ^ m)⁻¹ * wRec := by ring
    _ = ((@Finset.filter Rec P instP Finset.univ).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m)⁻¹ * wRec := by rw [hc]
    _ = ((2 : ℝ≥0∞) ^ m)⁻¹ * (((@Finset.filter Rec P instP Finset.univ).card : ℝ≥0∞) * wRec) := by ring

/-- Stage-A hitting probability bound: on `fiberA pk`, any single query `q` hits `kc ξ`
with conditional probability at most `ε` (and `0` unless `q.1 = 160 ∨ q.1 = 6144`). -/
theorem hits_charge_A (pk : PublicKey) (q : Query) :
    ∑ ξ ∈ fiberA pk, wRec * ind ((kc ξ q).isSome) ≤
      (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW (fiberA pk) := by
  by_cases h160 : q.1 = 160
  · rw [if_pos (Or.inl h160)]
    rcases q with ⟨len, v⟩
    dsimp only at h160; subst h160
    have hpt : ∀ ξ : Rec, ind ((kc ξ (chainQuery v)).isSome) ≤
        ∑ k : Fin 32, ∑ t : Fin 16, ind (valC ξ k t = v) := by
      intro ξ
      by_cases h : (kc ξ (chainQuery v)).isSome
      · rw [ind_of h]
        rcases kc_isSome_or ξ (chainQuery v) h with hq | ⟨k, t, hq⟩
        · exact absurd hq (chainQuery_ne_rootQuery v _)
        · have hv : valC ξ k t = v := chainQuery_injective hq.symm
          rw [← ind_of hv]
          refine (Finset.single_le_sum (f := fun t' => ind (valC ξ k t' = v))
            (fun _ _ => zero_le) (Finset.mem_univ t)).trans ?_
          exact Finset.single_le_sum (f := fun k' => ∑ t' : Fin 16, ind (valC ξ k' t' = v))
            (fun _ _ => zero_le) (Finset.mem_univ k)
      · rw [ind_not h]; exact zero_le
    have hpk_seed : ∀ k (ξ : Rec) s, pkOf (updateSeed ξ k s) = pkOf ξ := fun _ _ _ => rfl
    have hpk_out : ∀ k t (ξ : Rec) w, pkOf (updateOut ξ k t w) = pkOf ξ := fun _ _ _ _ => rfl
    have hterm : ∀ (k : Fin 32) (t : Fin 16),
        ∑ ξ ∈ fiberA pk, wRec * ind (valC ξ k t = v) =
          ((2 : ℝ≥0∞) ^ 160)⁻¹ * sumW (fiberA pk) := by
      intro k t
      unfold fiberA; rw [univRec_eq]
      exact fiber_ratio_eq (card_filter_valC_eq (fun ξ => pkOf ξ = pk) k t v
        (fun _ ξ hξ s => by rw [hpk_seed]; exact hξ)
        (fun n hn _ ξ hξ w => by rw [hpk_out]; exact hξ))
    calc ∑ ξ ∈ fiberA pk, wRec * ind ((kc ξ (chainQuery v)).isSome)
        ≤ ∑ ξ ∈ fiberA pk, wRec * (∑ k : Fin 32, ∑ t : Fin 16, ind (valC ξ k t = v)) :=
          Finset.sum_le_sum fun ξ _ => mul_le_mul_right (hpt ξ) _
      _ = ∑ k : Fin 32, ∑ t : Fin 16, ∑ ξ ∈ fiberA pk, wRec * ind (valC ξ k t = v) := by
          trans ∑ ξ ∈ fiberA pk, ∑ k : Fin 32, ∑ t : Fin 16, wRec * ind (valC ξ k t = v)
          · refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (512 * ((2 : ℝ≥0∞) ^ 160)⁻¹) * sumW (fiberA pk) := by
          simp_rw [hterm]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ε * sumW (fiberA pk) := by
          refine mul_le_mul_left ?_ _
          calc (512 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹
              ≤ (2 ^ 32 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
                refine mul_le_mul_left ?_ _; norm_num
            _ = ε := by
                unfold ε
                rw [show (160 : ℕ) = 32 + 128 from rfl, pow_add,
                  ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                  ← mul_assoc,
                  ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
  · by_cases h6144 : q.1 = 6144
    · rw [if_pos (Or.inr h6144)]
      rcases q with ⟨len, x⟩
      dsimp only at h6144; subst h6144
      let target0 : BitVec 192 := x.extractLsb' 0 192
      have hpt : ∀ ξ : Rec, ind ((kc ξ (rootQuery x)).isSome) ≤
          ind ((ξ.2.1 0 ⟨15, by decide⟩).setWidth 192 = target0) := by
        intro ξ
        refine ind_mono fun h => ?_
        rcases kc_isSome_or ξ (rootQuery x) h with hq | ⟨k, t, hq⟩
        · have hx : rootIn ξ = x := rootQuery_injective hq.symm
          have h0 : topC ξ 0 = target0 := by
            unfold target0
            rw [← hx]
            exact (extractLsb'_packRoot (topC ξ) 0).symm
          exact h0
        · exact absurd hq (chainQuery_ne_rootQuery _ _).symm
      have hm : 192 ≤ hashBits := by rw [hashBits_eq]; omega
      have hcard := card_filter_out_setWidth_eq (fun ξ => pkOf ξ = pk) 0 ⟨15, by decide⟩ 192 hm
        (fun _ => target0) (fun _ hξ _ => hξ) (fun _ _ => rfl)
      calc ∑ ξ ∈ fiberA pk, wRec * ind ((kc ξ (rootQuery x)).isSome)
          ≤ ∑ ξ ∈ fiberA pk, wRec * ind ((ξ.2.1 0 ⟨15, by decide⟩).setWidth 192 = target0) :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_right (hpt ξ) _
        _ = ((2 : ℝ≥0∞) ^ 192)⁻¹ * sumW (fiberA pk) := by
            unfold fiberA; rw [univRec_eq]; exact fiber_ratio_eq hcard
        _ ≤ ε * sumW (fiberA pk) := by
            refine mul_le_mul_left ?_ _
            unfold ε
            exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by omega))
    · rw [if_neg (by tauto), zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun ξ _ => ?_)
      have hnone : kc ξ q = none := by
        cases hq : kc ξ q with
        | none => rfl
        | some w =>
          exfalso
          rcases kc_isSome_or ξ q (by rw [hq]; rfl) with heq | ⟨k, t, heq⟩
          · exact h6144 (congrArg Sigma.fst heq)
          · exact h160 (congrArg Sigma.fst heq)
      simp [hnone, ind]

/-- `updateSeed` at `k` preserves `viewB idx` whenever `0 < discloseIdx idx k`. -/
theorem viewB_updateSeed_of_pos (idx : BitVec 128) (ξ : Rec) (k : Fin 32) (s : BitVec 160)
    (hpos : 0 < (discloseIdx idx k).val) :
    viewB idx (updateSeed ξ k s) = viewB idx ξ := by
  apply Prod.ext
  · funext k'
    show valC (updateSeed ξ k s) k' (discloseIdx idx k') = valC ξ k' (discloseIdx idx k')
    by_cases hk : k' = k
    · subst hk
      rcases hd : discloseIdx idx k' with ⟨_ | m, hm⟩
      · have : (⟨0, hm⟩ : Fin 16).val = 0 := rfl
        rw [hd] at hpos; omega
      · rfl
    · exact valC_updateSeed_ne ξ k s k' _ (fun h => hk (congrArg Prod.fst h))
  · rfl

/-- `updateOut` at `(k, n)` preserves `viewB idx` whenever `n + 1 < discloseIdx idx k`. -/
theorem viewB_updateOut_of_succ_lt (idx : BitVec 128) (ξ : Rec) (k : Fin 32) (n : Fin 16)
    (w : BitVec hashBits) (hlt : n.val + 1 < (discloseIdx idx k).val) :
    viewB idx (updateOut ξ k n w) = viewB idx ξ := by
  apply Prod.ext
  · funext k'
    show valC (updateOut ξ k n w) k' (discloseIdx idx k') = valC ξ k' (discloseIdx idx k')
    by_cases hk : k' = k
    · subst hk
      rcases hd : discloseIdx idx k' with ⟨_ | m, hm⟩
      · have : (⟨0, hm⟩ : Fin 16).val = 0 := rfl
        rw [hd] at hlt; omega
      · have hm_lt : n.val + 1 < m + 1 := by
          have : (⟨m + 1, hm⟩ : Fin 16).val = m + 1 := rfl
          rw [hd] at hlt; omega
        show ((updateOut ξ k' n w).2.1 k' ⟨m, by omega⟩).setWidth 160 =
          (ξ.2.1 k' ⟨m, by omega⟩).setWidth 160
        have hne : (k', (⟨m, by omega⟩ : Fin 16)) ≠ (k', n) := by
          intro h
          have hm_eq := congrArg Fin.val (congrArg Prod.snd h)
          dsimp at hm_eq; omega
        rw [updateOut_get_ne ξ hne]
    · exact valC_updateOut_ne ξ k n w k' _ (fun _ _ _ h => hk (congrArg Prod.fst h))
  · apply Prod.ext
    · funext k' t'
      show (if (discloseIdx idx k').val ≤ t'.val then (updateOut ξ k n w).2.1 k' t' else 0) =
        (if (discloseIdx idx k').val ≤ t'.val then ξ.2.1 k' t' else 0)
      by_cases hle : (discloseIdx idx k').val ≤ t'.val
      · simp only [if_pos hle]
        have hne : (k', t') ≠ (k, n) := by
          intro h
          have hk' : k' = k := congrArg Prod.fst h
          have ht' : t' = n := congrArg Prod.snd h
          subst hk'; subst ht'; omega
        exact updateOut_get_ne ξ hne w
      · simp only [if_neg hle]
    · rfl

/-- Stage-B hitting probability bound: on `fiberB idx v`, any single query `q` hits
`fHid idx ξ` with conditional probability at most `ε` (and `0` unless `q.1 = 160`). -/
theorem hits_charge_B (idx : BitVec 128) (v : ViewB) (q : Query) :
    ∑ ξ ∈ fiberB idx v, wRec * ind ((fHid idx ξ q).isSome) ≤
      (if q.1 = 160 then ε else 0) * sumW (fiberB idx v) := by
  by_cases h160 : q.1 = 160
  · rw [if_pos h160]
    rcases q with ⟨len, val⟩
    dsimp only at h160; subst h160
    have hpt : ∀ ξ : Rec, ind ((fHid idx ξ (chainQuery val)).isSome) ≤
        ∑ k : Fin 32, ∑ t : Fin 16,
          if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0 := by
      intro ξ
      by_cases h : (fHid idx ξ (chainQuery val)).isSome
      · rw [ind_of h]
        obtain ⟨k, t, hlt, hq⟩ := fHid_isSome_or idx ξ (chainQuery val) h
        have hv : valC ξ k t = val := chainQuery_injective hq.symm
        have hle1 : (1 : ℝ≥0∞) ≤
            (if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0) := by
          rw [if_pos hlt, ind_of hv]
        refine hle1.trans ?_
        refine (Finset.single_le_sum
          (f := fun t' : Fin 16 => if t'.val < (discloseIdx idx k).val then ind (valC ξ k t' = val) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ t)).trans ?_
        exact Finset.single_le_sum
          (f := fun k' : Fin 32 => ∑ t' : Fin 16, if t'.val < (discloseIdx idx k').val then ind (valC ξ k' t' = val) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ k)
      · rw [ind_not h]; exact zero_le
    have hterm : ∀ (k : Fin 32) (t : Fin 16),
        ∑ ξ ∈ fiberB idx v, wRec * (if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0) ≤
          ((2 : ℝ≥0∞) ^ 160)⁻¹ * sumW (fiberB idx v) := by
      intro k t
      by_cases hlt : t.val < (discloseIdx idx k).val
      · simp_rw [if_pos hlt]
        unfold fiberB; rw [univRec_eq]
        refine le_of_eq (fiber_ratio_eq (card_filter_valC_eq (fun ξ => viewB idx ξ = v) k t val
          (fun ht0 ξ hξ s => by
            rw [viewB_updateSeed_of_pos idx ξ k s (by omega)]; exact hξ)
          (fun n hn ht ξ hξ w => by
            have hlt' : n + 1 < (discloseIdx idx k).val := by rw [ht] at hlt; exact hlt
            rw [viewB_updateOut_of_succ_lt idx ξ k ⟨n, by omega⟩ w hlt']; exact hξ)))
      · simp_rw [if_neg hlt, mul_zero, Finset.sum_const_zero]
        exact zero_le
    calc ∑ ξ ∈ fiberB idx v, wRec * ind ((fHid idx ξ (chainQuery val)).isSome)
        ≤ ∑ ξ ∈ fiberB idx v, wRec *
            (∑ k : Fin 32, ∑ t : Fin 16,
              if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0) :=
          Finset.sum_le_sum fun ξ _ => mul_le_mul_right (hpt ξ) _
      _ = ∑ k : Fin 32, ∑ t : Fin 16, ∑ ξ ∈ fiberB idx v,
            wRec * (if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0) := by
          trans ∑ ξ ∈ fiberB idx v, ∑ k : Fin 32, ∑ t : Fin 16,
              wRec * (if t.val < (discloseIdx idx k).val then ind (valC ξ k t = val) else 0)
          · refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ _k : Fin 32, ∑ _t : Fin 16, ((2 : ℝ≥0∞) ^ 160)⁻¹ * sumW (fiberB idx v) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun t _ => hterm k t
      _ = (512 * ((2 : ℝ≥0∞) ^ 160)⁻¹) * sumW (fiberB idx v) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ε * sumW (fiberB idx v) := by
          refine mul_le_mul_left ?_ _
          calc (512 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹
              ≤ (2 ^ 32 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
                refine mul_le_mul_left ?_ _; norm_num
            _ = ε := by
                unfold ε
                rw [show (160 : ℕ) = 32 + 128 from rfl, pow_add,
                  ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                  ← mul_assoc,
                  ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
  · rw [if_neg h160, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun ξ _ => ?_)
    have hnone : fHid idx ξ q = none := by
      cases hq : fHid idx ξ q with
      | none => rfl
      | some w =>
        exfalso
        obtain ⟨k, t, _, heq⟩ := fHid_isSome_or idx ξ q (by rw [hq]; rfl)
        exact h160 (congrArg Sigma.fst heq)
    simp [hnone, ind]

theorem pkOf_of_mem_fiberA {pk : PublicKey} {ξ : Rec} (h : ξ ∈ fiberA pk) : pkOf ξ = pk :=
  (Finset.mem_filter.1 h).2

theorem viewB_of_mem_fiberB {idx : BitVec 128} {v : ViewB} {ξ : Rec} (h : ξ ∈ fiberB idx v) :
    viewB idx ξ = v :=
  (Finset.mem_filter.1 h).2

theorem mem_fiberB_of_mem_fiberA {pk : PublicKey} {idx : BitVec 128} {v : ViewB} {ξ : Rec}
    (hA : ξ ∈ fiberA pk) (hv : viewB idx ξ = v) : ξ ∈ fiberB idx v :=
  Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1, hv⟩

theorem fiberB_subset_fiberA {idx : BitVec 128} {v : ViewB} {pk : PublicKey}
    (hpk : v.2.2.setWidth 128 = pk) : fiberB idx v ⊆ fiberA pk := by
  intro ξ hξ
  refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hξ).1, ?_⟩
  have h := (Finset.mem_filter.1 hξ).2
  have h2 : (viewB idx ξ).2.2 = v.2.2 := congrArg (fun x : ViewB => x.2.2) h
  unfold pkOf
  rw [← hpk]
  exact congrArg (BitVec.setWidth 128) h2

theorem sum_fiberA_eq (f : Rec → ℝ≥0∞) :
    ∑ pk : PublicKey, ∑ ξ ∈ fiberA pk, f ξ = ∑ ξ : Rec, f ξ := by
  simp only [fiberA, univRec_eq]
  exact Finset.sum_fiberwise_of_maps_to (g := pkOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ (α := PublicKey) _) f

end Submissions.UpperRiscv
