import Submissions.UpperRiscv.EventsResample
import Submissions.UpperRiscv.RowPotential

/-!
# Strong unforgeability of `scheme`

Proves `scheme_secure : scheme.Secure`: for every adversary `A` and pathwise budget `B`,
`probTrue (experiment scheme A) < B / 2 ^ securityBits`.

For `B ≤ 2 ^ 127`, key generation costs `524` compressions, and the two-stage potential argument
with `κ = 2 * ε = 2 ^ (-127)` yields
`probTrue (experiment scheme A) ≤ 2 ^ (-140) + 2 ^ (-127) * (B - 524) < B / 2 ^ 127`.
-/

open OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

namespace Submissions.UpperRiscv

open OptimalOTS OptimalOTS.OracleAlgorithm

private theorem hashBits_eq : hashBits = 256 := rfl
private theorem msgBits_eq : msgBits = 256 := rfl
private theorem securityBits_eq : securityBits = 127 := rfl

attribute [local irreducible] hashBits blockBits msgBits securityBits maxSignatureBits
  keygenBudget signBudget verifyBudget trials nibbleSum validIdxSet
  fiberA fiberB CostAtMost experiment signIdx

/-- Per-compression charge `κ = 2 * ε = 2 ^ (-127)`. -/
def κ : ℝ≥0∞ := 2 * ε

/-! ## Experiment decomposition -/

section Stages

variable (A : Adversary)

def stB (pk : PublicKey) (m₁ : Message) (st : A.State) (σ : Option Signature) :
    OracleComp Spec Bool := do
  let (m₂, σ₂) ← A.forge st σ
  let ok ← scheme.verify pk m₂ σ₂
  return ok && decide (σ.map (fun s => (m₁, s)) ≠ some (m₂, σ₂))

def rest₂ (pk : PublicKey) (sk : Fin 32 → Fin 16 → BitVec 160) (y : Message × A.State) :
    OracleComp Spec Bool :=
  scheme.sign sk y.1 >>= stB A pk y.1 y.2

def rest (x : PublicKey × (Fin 32 → Fin 16 → BitVec 160)) : OracleComp Spec Bool :=
  A.choose x.1 >>= rest₂ A x.1 x.2

theorem experiment_eq : experiment scheme A = schemeKeygen >>= rest A := by
  unfold experiment rest rest₂ stB
  rfl

/-- Success indicator. -/
def gWin (p : Bool × Cache) : ℝ≥0∞ := if p.1 = true then 1 else 0

theorem gWin_le_one (p : Bool × Cache) : gWin p ≤ 1 := by
  unfold gWin; split_ifs <;> simp

theorem probTrue_eq_E_gWin (oa : OracleComp Spec Bool) :
    probTrue oa = E (run oa ∅) gWin :=
  probTrue_eq_E_run oa

/-- Signature corresponding to a signing-index outcome `r`. -/
def sigOf (ξ : Rec) (r : Option (Nonce × ValidIdx)) : Option Signature :=
  r.map fun p => encodeSig p.1 (discloseWords (skOf ξ) (idxBV p.2))

theorem rest₂_eq_signIdx (pk : PublicKey) (ξ : Rec) (x : Message × A.State) :
    rest₂ A pk (skOf ξ) x =
      signIdx x.1 >>= fun r => stB A pk x.1 x.2 (sigOf ξ r) := by
  unfold rest₂
  show schemeSign (skOf ξ) x.1 >>= stB A pk x.1 x.2 = _
  rw [schemeSign_eq_map (skOf ξ) x.1, bind_map_left]
  rfl

theorem E_rest₂_extend_kc (pk : PublicKey) {ξ : Rec} (hG : GoodRec ξ) (x : Message × A.State)
    (d : Cache) :
    E (run (rest₂ A pk (skOf ξ) x) (Cache.extend d (kc ξ))) gWin =
      E (run (signIdx x.1) d) (fun p =>
        E (run (stB A pk x.1 x.2 (sigOf ξ p.1)) (Cache.extend p.2 (kc ξ))) gWin) := by
  rw [rest₂_eq_signIdx, run_bind, run_signIdx_extend x.1 d (kc ξ) (fun u => kc_encQuery_none hG u),
    bind_map_left, E_bind]

end Stages

attribute [local irreducible] rest rest₂

/-! ## Potentials and invariant -/

/-- Invariant: encoding entries plus remaining budget at most `2 ^ 127`. -/
def Inv (c : Cache) (b : ℕ) : Prop := encCount c + b ≤ 2 ^ 127

theorem one_le_queryCost (q : Query) : 1 ≤ queryCost (.inr q) := by
  show 1 ≤ blockCost q.1
  exact Nat.le_max_left _ _

theorem one_le_queryCost_ennreal (q : Query) : (1 : ℝ≥0∞) ≤ queryCost (.inr q) := by
  exact_mod_cast one_le_queryCost q

theorem Inv_fresh : ∀ (c : Cache) (b : ℕ) (q : Query), Inv c b → c q = none →
    queryCost (.inr q) ≤ b → ∀ u, Inv (c.cacheQuery q u) (b - queryCost (.inr q)) := by
  intro c b q hI _ _ u
  unfold Inv at *
  have h1 := encCount_cacheQuery_le c q u
  have h2 := one_le_queryCost q
  omega

theorem Inv_cached : ∀ (c : Cache) (b : ℕ) (q : Query), Inv c b → (c q).isSome →
    queryCost (.inr q) ≤ b → Inv c (b - queryCost (.inr q)) := by
  intro c b q hI _ _
  unfold Inv at *
  have := Nat.sub_le b (queryCost (.inr q))
  omega

theorem two_encCount_le {c : Cache} {b : ℕ} (h : Inv c b) : 2 * encCount c ≤ 2 ^ 128 := by
  have : encCount c ≤ 2 ^ 127 := le_trans (Nat.le_add_right _ _) h
  omega

/-- Encoding term of the Stage-A potential. -/
def encTerm (c : Cache) : ℝ≥0∞ := ENNReal.ofReal (Row.θ * psi c)

/-- Stage-A potential for public key `pk`. -/
def ΦA (pk : PublicKey) (c : Cache) : ℝ≥0∞ :=
  ∑ ξ ∈ fiberA pk, wRec * (ind (Cache.Hits c (kc ξ)) + ind (Spr c ξ)) +
    sumW (fiberA pk) * encTerm c

/-- Stage-B potential for a subset `T` of records, hidden cache family `fHidFn`, and optional
post-signing index check. -/
def ΦB (T : Finset Rec) (fHidFn : Rec → Cache) (d' : Cache) (i? : Option ℕ) (c : Cache) :
    ℝ≥0∞ :=
  ∑ ξ ∈ T, wRec * (ind (Cache.Hits c (fHidFn ξ)) + ind (Spr c ξ) +
    ind (∃ i, i? = some i ∧ IdxPost d' c i))

theorem ΦA_empty (pk : PublicKey) : ΦA pk ∅ = 0 := by
  unfold ΦA encTerm
  simp [psi_empty, ind, Cache.not_hits_empty, not_spr_empty]

theorem encTerm_cacheQuery_of_ne_enc (c : Cache) {q : Query}
    (hq : ∀ u : EncInput, q ≠ encQuery u) (u : BitVec hashBits) :
    encTerm (c.cacheQuery q u) = encTerm c := by
  unfold encTerm
  rw [psi_of_ne hq u]

private theorem avg_sum_comm (T : Finset Rec) (f : Rec → BitVec hashBits → ℝ≥0∞) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ∑ ξ ∈ T, wRec * f ξ u =
      ∑ ξ ∈ T, wRec * ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * f ξ u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun u _ => by ring

private theorem hits_avg_le (T : Finset Rec) (f : Rec → Cache) (c : Cache) (q : Query) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Cache.Hits (c.cacheQuery q u) (f ξ)) ≤
      ∑ ξ ∈ T, wRec * ind (Cache.Hits c (f ξ)) + ∑ ξ ∈ T, wRec * ind ((f ξ q).isSome) := by
  rw [avg_sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ wRec
  calc ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (Cache.Hits (c.cacheQuery q u) (f ξ))
      ≤ ∑ _u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
          (ind (Cache.Hits c (f ξ)) + ind ((f ξ q).isSome)) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_right ?_ _
        rw [ind_congr (Cache.hits_cacheQuery c (f ξ) q u)]
        exact ind_or_le _ _
    _ = _ := sum_inv_card_mul _

private theorem spr_avg_le (T : Finset Rec) (c : Cache) (q : Query) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Spr (c.cacheQuery q u) ξ) ≤
      ∑ ξ ∈ T, wRec * ind (Spr c ξ) +
        (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW T := by
  rw [avg_sum_comm]
  unfold sumW
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [mul_comm _ wRec, ← mul_add]
  exact mul_le_mul_right (spr_charge c ξ q) wRec

private theorem q_eq_encQuery_of_len (q : Query) (h384 : q.1 = 384) :
    ∃ u : EncInput, q = encQuery u := by
  rcases q with ⟨len, x⟩
  dsimp only at h384
  have hlen : len = 128 + msgBits := by rw [msgBits_eq]; omega
  subst hlen
  exact ⟨x, rfl⟩

private theorem encQuery_len_eq (u : EncInput) : (encQuery u).1 = 384 := by
  simp [encQuery, msgBits_eq]

/-- Per-query charge of `ΦA`. -/
theorem ΦA_charge (pk : PublicKey) (c : Cache) (b : ℕ) (q : Query)
    (hI : Inv c b) (hf : c q = none) (_hb : queryCost (.inr q) ≤ b) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ΦA pk (c.cacheQuery q u) ≤
      ΦA pk c + κ * sumW (fiberA pk) * queryCost (.inr q) := by
  have hsplit : ∀ u : BitVec hashBits,
      ΦA pk (c.cacheQuery q u) =
        (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits (c.cacheQuery q u) (kc ξ))) +
        (∑ ξ ∈ fiberA pk, wRec * ind (Spr (c.cacheQuery q u) ξ)) +
        sumW (fiberA pk) * encTerm (c.cacheQuery q u) := fun u => by
    unfold ΦA
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ξ _ => mul_add ..
  have hsplit_c : ΦA pk c =
      (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
      (∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
      sumW (fiberA pk) * encTerm c := by
    unfold ΦA; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ξ _ => mul_add ..
  have havg : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * ΦA pk (c.cacheQuery q u) =
      (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits (c.cacheQuery q u) (kc ξ))) +
      (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ fiberA pk, wRec * ind (Spr (c.cacheQuery q u) ξ)) +
      sumW (fiberA pk) * (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        encTerm (c.cacheQuery q u)) := by
    simp_rw [hsplit]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [havg, hsplit_c]
  have h1 : (1 : ℝ≥0∞) ≤ queryCost (.inr q) := one_le_queryCost_ennreal q
  by_cases h384 : q.1 = 384
  · obtain ⟨u₀, hqu⟩ := q_eq_encQuery_of_len q h384
    subst hqu
    have hnot : ¬ ((encQuery u₀).1 = 160 ∨ (encQuery u₀).1 = 6144) := by
      rw [encQuery_len_eq]; omega
    have hhit := (hits_avg_le (fiberA pk) kc c (encQuery u₀)).trans
      (add_le_add_right (hits_charge_A pk (encQuery u₀)) _)
    rw [if_neg hnot, zero_mul, add_zero] at hhit
    have hspr := spr_avg_le (fiberA pk) c (encQuery u₀)
    rw [if_neg hnot, zero_mul, add_zero] at hspr
    have henc : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        encTerm (c.cacheQuery (encQuery u₀) u) ≤ encTerm c + κ := by
      have hsplit_u : ∃ (η₀ : Nonce) (m₀ : Message), u₀ = η₀ ++ m₀ :=
        ⟨u₀.extractLsb' msgBits 128, u₀.setWidth msgBits, by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_append]
          by_cases him : i < msgBits
          · simp [him, hi]
          · simp only [him, ↓reduceIte, BitVec.getLsbD_extractLsb']
            have hlt : i - msgBits < 128 := by omega
            have hadd : msgBits + (i - msgBits) = i := Nat.add_sub_of_le (Nat.le_of_not_lt him)
            simp [hlt, hadd]⟩
      obtain ⟨η₀, m₀, rfl⟩ := hsplit_u
      have hp := psi_charge (two_encCount_le hI) hf
      simpa [encTerm, κ, ε] using hp
    calc _ ≤ (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
              (∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
              sumW (fiberA pk) * (encTerm c + κ) :=
          add_le_add (add_le_add hhit hspr) (mul_le_mul_right henc _)
      _ = (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
            (∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
            sumW (fiberA pk) * encTerm c + κ * sumW (fiberA pk) * 1 := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_right h1 _) _
  · have hne_enc : ∀ u : EncInput, q ≠ encQuery u := fun u h =>
      h384 (by rw [h, encQuery_len_eq])
    have henc : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        encTerm (c.cacheQuery q u) = encTerm c := by
      simp_rw [encTerm_cacheQuery_of_ne_enc c hne_enc]
      exact sum_inv_card_mul _
    have hhit := (hits_avg_le (fiberA pk) kc c q).trans
      (add_le_add_right (hits_charge_A pk q) _)
    have hspr := spr_avg_le (fiberA pk) c q
    have h2e : (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) +
        (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) ≤ κ := by
      split_ifs
      · unfold κ; ring_nf; exact le_rfl
      · simp
    calc _ ≤ ((∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
                (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW (fiberA pk)) +
              ((∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
                (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW (fiberA pk)) +
              sumW (fiberA pk) * encTerm c := by
          rw [henc]; exact add_le_add (add_le_add hhit hspr) le_rfl
      _ = (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
            (∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
            sumW (fiberA pk) * encTerm c +
            ((if q.1 = 160 ∨ q.1 = 6144 then ε else 0) +
              (if q.1 = 160 ∨ q.1 = 6144 then ε else 0)) * sumW (fiberA pk) := by ring
      _ ≤ (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits c (kc ξ))) +
            (∑ ξ ∈ fiberA pk, wRec * ind (Spr c ξ)) +
            sumW (fiberA pk) * encTerm c + κ * sumW (fiberA pk) * 1 := by
          rw [mul_one]; exact add_le_add_right (mul_le_mul_left h2e _) _
      _ ≤ _ := add_le_add_right (mul_le_mul_right h1 _) _

/-- Per-query charge of `ΦB` over `T ⊆ S` when `fHidFn` has hitting charge bounded on `S`. -/
theorem ΦB_charge (T S : Finset Rec) (hTS : T ⊆ S) (fHidFn : Rec → Cache)
    (hHits : ∀ q : Query, ∑ ξ ∈ S, wRec * ind ((fHidFn ξ q).isSome) ≤
      (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S)
    (d' : Cache) (i? : Option ℕ) (c : Cache) (b : ℕ) (q : Query)
    (_hI : Inv c b) (hf : c q = none) (_hb : queryCost (.inr q) ≤ b) :
    ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ΦB T fHidFn d' i? (c.cacheQuery q u) ≤
      ΦB T fHidFn d' i? c + κ * sumW S * queryCost (.inr q) := by
  have hsplit : ∀ c' : Cache, ΦB T fHidFn d' i? c' =
      (∑ ξ ∈ T, wRec * ind (Cache.Hits c' (fHidFn ξ))) +
      (∑ ξ ∈ T, wRec * ind (Spr c' ξ)) +
      sumW T * ind (∃ i, i? = some i ∧ IdxPost d' c' i) := fun c' => by
    unfold ΦB sumW
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have havg : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ΦB T fHidFn d' i? (c.cacheQuery q u) =
      (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Cache.Hits (c.cacheQuery q u) (fHidFn ξ))) +
      (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Spr (c.cacheQuery q u) ξ)) +
      sumW T * (∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (∃ i, i? = some i ∧ IdxPost d' (c.cacheQuery q u) i)) := by
    simp_rw [hsplit]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [havg, hsplit c]
  have h1 : (1 : ℝ≥0∞) ≤ queryCost (.inr q) := one_le_queryCost_ennreal q
  have hTSw : sumW T ≤ sumW S := sumW_mono hTS
  have hhit : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Cache.Hits (c.cacheQuery q u) (fHidFn ξ)) ≤
      (∑ ξ ∈ T, wRec * ind (Cache.Hits c (fHidFn ξ))) +
        (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S := by
    refine (hits_avg_le T fHidFn c q).trans (add_le_add_right ?_ _)
    exact (Finset.sum_le_sum_of_subset hTS).trans (hHits q)
  have hspr : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ∑ ξ ∈ T, wRec * ind (Spr (c.cacheQuery q u) ξ) ≤
      (∑ ξ ∈ T, wRec * ind (Spr c ξ)) +
        (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S :=
    (spr_avg_le T c q).trans (add_le_add_right (mul_le_mul_right hTSw _) _)
  have hpost : ∑ u : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
        ind (∃ i, i? = some i ∧ IdxPost d' (c.cacheQuery q u) i) ≤
      ind (∃ i, i? = some i ∧ IdxPost d' c i) + (if q.1 = 384 then ε else 0) := by
    by_cases h384 : q.1 = 384
    · rw [if_pos h384]
      obtain ⟨u₀, rfl⟩ := q_eq_encQuery_of_len q h384
      rcases i? with _ | i
      · simp [ind]
      · have hcongr : ∀ c' : Cache,
            ind (∃ i', some i = some i' ∧ IdxPost d' c' i') =
              (if IdxPost d' c' i then 1 else 0) := fun c' => by
          unfold ind; simp
        simp_rw [hcongr]
        exact idxPost_charge d' c u₀ hf i
    · rw [if_neg h384, add_zero]
      have hne_enc : ∀ u : EncInput, q ≠ encQuery u := fun u h =>
        h384 (by rw [h, encQuery_len_eq])
      have heq : ∀ u : BitVec hashBits,
          ind (∃ i, i? = some i ∧ IdxPost d' (c.cacheQuery q u) i) =
            ind (∃ i, i? = some i ∧ IdxPost d' c i) := fun u =>
        ind_congr (by simp [idxPost_cacheQuery_of_ne_enc d' c hne_enc u])
      simp_rw [heq]
      rw [sum_inv_card_mul]
  have hcoeff : (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) +
      (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) + (if q.1 = 384 then ε else 0) ≤ κ := by
    by_cases h1 : q.1 = 160 ∨ q.1 = 6144
    · have h384 : q.1 ≠ 384 := by omega
      rw [if_pos h1, if_neg h384, add_zero]; unfold κ; ring_nf; exact le_rfl
    · rw [if_neg h1, zero_add, zero_add]
      split_ifs
      · unfold κ; rw [two_mul]; exact le_self_add
      · exact zero_le
  calc _ ≤ ((∑ ξ ∈ T, wRec * ind (Cache.Hits c (fHidFn ξ))) +
              (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S) +
            ((∑ ξ ∈ T, wRec * ind (Spr c ξ)) +
              (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S) +
            sumW T * (ind (∃ i, i? = some i ∧ IdxPost d' c i) + (if q.1 = 384 then ε else 0)) :=
        add_le_add (add_le_add hhit hspr) (mul_le_mul_right hpost _)
    _ ≤ ((∑ ξ ∈ T, wRec * ind (Cache.Hits c (fHidFn ξ))) +
          (∑ ξ ∈ T, wRec * ind (Spr c ξ)) +
          sumW T * ind (∃ i, i? = some i ∧ IdxPost d' c i)) +
          ((if q.1 = 160 ∨ q.1 = 6144 then ε else 0) +
            (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) +
            (if q.1 = 384 then ε else 0)) * sumW S := by
        have hTle : sumW T * (if q.1 = 384 then ε else 0) ≤
            (if q.1 = 384 then ε else 0) * sumW S := by
          rw [mul_comm]; exact mul_le_mul_right hTSw _
        calc _ = ((∑ ξ ∈ T, wRec * ind (Cache.Hits c (fHidFn ξ))) +
                  (∑ ξ ∈ T, wRec * ind (Spr c ξ)) +
                  sumW T * ind (∃ i, i? = some i ∧ IdxPost d' c i)) +
                  ((if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S +
                    (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S +
                    sumW T * (if q.1 = 384 then ε else 0)) := by ring
          _ ≤ ((∑ ξ ∈ T, wRec * ind (Cache.Hits c (fHidFn ξ))) +
                (∑ ξ ∈ T, wRec * ind (Spr c ξ)) +
                sumW T * ind (∃ i, i? = some i ∧ IdxPost d' c i)) +
                ((if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S +
                  (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW S +
                  (if q.1 = 384 then ε else 0) * sumW S) :=
                add_le_add_right (add_le_add_right hTle _) _
          _ = _ := by ring
    _ ≤ _ := by
        refine add_le_add_right ?_ _
        calc _ ≤ κ * sumW S * 1 := by rw [mul_one]; exact mul_le_mul_left hcoeff _
          _ ≤ κ * sumW S * queryCost (.inr q) := mul_le_mul_right h1 _

/-! ## Stage B -/

section StageB

variable (A : Adversary)

private theorem sub_extend_left (c f : Cache) : Cache.Sub c (Cache.extend c f) :=
  fun _ _ h => Cache.extend_apply_of_some h

private theorem signExt_kc_none {m₁ : Message} {d d' : Cache}
    {r : Option (Nonce × ValidIdx)} (hd' : SignExt m₁ d r d')
    {ξ : Rec} (hG : GoodRec ξ) (hξ : ¬ Cache.Hits d (kc ξ))
    {q : Query} (hq : (kc ξ q).isSome) : d' q = none := by
  rcases hq' : d' q with _ | v
  · rfl
  · exfalso
    rcases hdq : d q with _ | u
    · obtain ⟨η, hqe, -⟩ := hd'.2.1 q v hdq hq'
      rw [hqe, kc_encQuery_none hG] at hq
      simp at hq
    · exact hξ ⟨q, hq, by rw [hdq]; rfl⟩

private theorem not_hits_fHid_of_signExt {m₁ : Message} {d d' : Cache}
    {r : Option (Nonce × ValidIdx)} (hd' : SignExt m₁ d r d')
    {ξ : Rec} (hG : GoodRec ξ) (hξ : ¬ Cache.Hits d (kc ξ)) (idx₁ : BitVec 128) :
    ¬ Cache.Hits d' (fHid idx₁ ξ) := by
  rintro ⟨q, hq, hq'⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hq
  have hkq : (kc ξ q).isSome := by
    rw [← fExp_extend_fHid hG idx₁, Cache.extend_apply, hw]
    cases fExp idx₁ ξ q <;> rfl
  rw [signExt_kc_none hd' hG hξ hkq] at hq'
  simp at hq'

private theorem not_hits_extend_fExp_fHid {m₁ : Message} {d d' : Cache}
    {r : Option (Nonce × ValidIdx)} (hd' : SignExt m₁ d r d')
    {ξ : Rec} (hG : GoodRec ξ) (hξ : ¬ Cache.Hits d (kc ξ)) (idx₁ : BitVec 128) :
    ¬ Cache.Hits (Cache.extend d' (fExp idx₁ ξ)) (fHid idx₁ ξ) := by
  rw [Cache.hits_extend]
  rintro (h | h)
  · exact not_hits_fHid_of_signExt hd' hG hξ idx₁ h
  · exact (fExp_disjoint_fHid hG idx₁).not_hits h

private theorem spr_signExt_iff {m₁ : Message} {d d' : Cache}
    {r : Option (Nonce × ValidIdx)} (hd' : SignExt m₁ d r d') (ξ : Rec) :
    Spr d' ξ ↔ Spr d ξ := by
  have hback : ∀ q w, d' q = some w → (q.1 = 160 ∨ q.1 = 6144) → d q = some w := by
    intro q w hw hlen
    rcases hdq : d q with _ | v
    · exfalso
      obtain ⟨η, hqe, -⟩ := hd'.2.1 q w hdq hw
      rw [hqe, encQuery_len_eq] at hlen; omega
    · rw [hd'.1 q v hdq] at hw; exact hw
  constructor
  · rintro (⟨x, hx, w, hw, heq⟩ | ⟨v, k, hv, w, hw, heq⟩ | ⟨v, w, hw, k, t, ht, hv, heq⟩)
    · exact Or.inl ⟨x, hx, w, hback _ _ hw (Or.inr rfl), heq⟩
    · exact Or.inr (Or.inl ⟨v, k, hv, w, hback _ _ hw (Or.inl rfl), heq⟩)
    · exact Or.inr (Or.inr ⟨v, w, hback _ _ hw (Or.inl rfl), k, t, ht, hv, heq⟩)
  · exact Spr.mono hd'.1

private theorem spr_extend_fExp_iff {m₁ : Message} {d d' : Cache}
    {r : Option (Nonce × ValidIdx)} (hd' : SignExt m₁ d r d')
    {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) :
    Spr (Cache.extend d' (fExp idx₁ ξ)) ξ ↔ Spr d ξ := by
  constructor
  · intro hs
    rcases spr_of_extend hs with hs | hs
    · exact (spr_signExt_iff hd' ξ).1 hs
    · exact absurd hs (not_spr_fExp hG idx₁)
  · intro hs
    exact Spr.mono (sub_extend_left d' _) ((spr_signExt_iff hd' ξ).2 hs)

private theorem encCount_extend_of_enc_none (d f : Cache)
    (hf : ∀ u : EncInput, f (encQuery u) = none) :
    encCount (Cache.extend d f) = encCount d := by
  unfold encCount
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  rw [Cache.extend_apply, hf u, Option.or_none]

private theorem Inv_extend_fExp (d' : Cache) {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) (b : ℕ) :
    Inv (Cache.extend d' (fExp idx₁ ξ)) b ↔ Inv d' b := by
  unfold Inv
  rw [encCount_extend_of_enc_none d' (fExp idx₁ ξ) (fun u => fExp_encQuery_none hG idx₁ u)]

private theorem stB_support (pk : PublicKey) (m₁ : Message) (st : A.State) (σ : Option Signature)
    (c : Cache) (p : Bool × Cache) (hp : p ∈ support (run (stB A pk m₁ st σ) c)) :
    Cache.Sub c p.2 ∧
      (p.1 = true →
        ∃ m₂ σ₂, σ.map (fun s => (m₁, s)) ≠ some (m₂, σ₂) ∧
          ∃ (η₂ : Nonce) (words : Fin 32 → BitVec 160),
            σ₂ = encodeSig η₂ words ∧
            ∃ w, p.2 (encQuery (η₂ ++ m₂)) = some w ∧
              idxOf w ∈ validIdxSet ∧
              ∃ tops : Fin 32 → BitVec 192,
                (∀ k : Fin 32, ChainEvalIn p.2 (nibble (w.setWidth 128) k) (words k) (tops k)) ∧
                ∃ rw_, p.2 (rootQuery (packRoot tops)) = some rw_ ∧
                  rw_.setWidth 128 = pk) := by
  unfold stB at hp
  rw [run_bind, support_bind] at hp
  obtain ⟨⟨⟨m₂, σ₂⟩, c₁⟩, h₁, hp⟩ := Set.mem_iUnion₂.1 hp
  have hsub₁ := sub_of_mem_support_run _ c _ h₁
  rw [run_bind, support_bind] at hp
  obtain ⟨⟨ok, c₂⟩, h₂, hp⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨hsub₂, hver⟩ := verify_support pk m₂ σ₂ c₁ ⟨ok, c₂⟩ h₂
  rw [run_pure, support_pure, Set.mem_singleton_iff] at hp
  cases hp
  refine ⟨hsub₁.trans hsub₂, fun hok => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hok
  exact ⟨m₂, σ₂, hok.2, hver hok.1⟩

private theorem events_stB {ξ : Rec} (hG : GoodRec ξ) (r : Option (Nonce × ValidIdx))
    (m₁ : Message) (st : A.State) (d d' c : Cache) (hd' : SignExt m₁ d r d')
    (hc : Cache.Sub d' c) (p : Bool × Cache)
    (hp : p ∈ support (run (stB A (pkOf ξ) m₁ st (sigOf ξ r)) c)) (hok : p.1 = true) :
    (match r with
      | none => Cache.Hits p.2 (kc ξ)
      | some (_, i) => Cache.Hits p.2 (fHid (idxBV i) ξ)) ∨
    Spr p.2 ξ ∨
    ∃ η i, r = some (η, i) ∧ (IdxPost d' p.2 i.val ∨ IdxPre d (η ++ m₁) i.val) := by
  obtain ⟨hcp, h⟩ := stB_support A (pkOf ξ) m₁ st (sigOf ξ r) c p hp
  obtain ⟨m₂, σ₂, hne, η₂, words, hσ₂, w, hw, hmem, tops, hch, rw_, hrw, hpk⟩ := h hok
  rcases events_verify_trace hch hrw hpk with hspr | ⟨hqR, hall⟩
  · exact Or.inr (Or.inl hspr)
  · rcases r with _ | ⟨η₁, i₁⟩
    · left
      refine ⟨qR ξ, ?_, hqR⟩
      have : kc ξ (qR ξ) = some ξ.2.2 := (kc_eq_some_iff hG _ _).2 (Or.inl ⟨rfl, rfl⟩)
      rw [this]; rfl
    · by_cases hidx : w.setWidth 128 = idxBV i₁
      · by_cases hu : η₂ ++ m₂ = η₁ ++ m₁
        · exfalso
          have hη : η₂ = η₁ := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have := congrArg (fun x : BitVec (128 + msgBits) => x.getLsbD (msgBits + i)) hu
            have hnot : ¬ (msgBits + i < msgBits) := by omega
            simpa [BitVec.getLsbD_append, hnot, Nat.add_sub_cancel_left] using this
          have hm : m₂ = m₁ := by
            have := congrArg (fun x : BitVec (128 + msgBits) => x.setWidth msgBits) hu
            simpa [BitVec.setWidth_append] using this
          have hwords : words = discloseWords (skOf ξ) (idxBV i₁) := by
            funext k
            rw [← hidx]
            exact (hall k).1
          apply hne
          rw [sigOf, Option.map_some, Option.map_some, hσ₂, hm, hη, hwords]
        · right; right
          have hiw : idxOf w = i₁.val := by
            unfold idxOf
            rw [hidx, idxBV, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (lt_two_pow_128_of_mem_validIdxSet i₁.2)
          refine ⟨η₁, i₁, rfl, ?_⟩
          rcases hd'q : d' (encQuery (η₂ ++ m₂)) with _ | w''
          · left
            exact ⟨η₂ ++ m₂, hd'q, w, hw, hiw⟩
          · have hw'' : w'' = w := Option.some.inj (((hc.trans hcp) _ _ hd'q).symm.trans hw)
            rcases hdq : d (encQuery (η₂ ++ m₂)) with _ | w₃
            · exfalso
              obtain ⟨η', hqe, hr⟩ := hd'.2.1 _ _ hdq hd'q
              have hr' := hr (by rw [hw'', hiw]; exact i₁.2)
              simp only [Option.some.injEq, Prod.mk.injEq] at hr'
              obtain ⟨rfl, -⟩ := hr'
              exact hu (encQuery_inj hqe)
            · right
              refine ⟨η₂ ++ m₂, hu, w₃, hdq, ?_⟩
              have h3 := hd'.1 _ _ hdq
              rw [hd'q] at h3
              rw [← Option.some.inj h3, hw'']
              exact hiw
      · left
        have hsum₁ : nibbleSum (idxBV i₁) = targetSum := by
          obtain ⟨x, hx, hxn⟩ := mem_validIdxSet_iff.1 i₁.2
          have : idxBV i₁ = x := by
            unfold idxBV; rw [← hxn, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq x
          rwa [this]
        have hsum₂ : nibbleSum (w.setWidth 128) = targetSum := by
          obtain ⟨x, hx, hxn⟩ := mem_validIdxSet_iff.1 hmem
          have : w.setWidth 128 = x := by
            apply BitVec.eq_of_toNat_eq; exact hxn.symm
          rwa [this]
        obtain ⟨k, hk⟩ := exists_nibble_lt_of_ne_same_sum (hsum₁.trans hsum₂.symm) (Ne.symm hidx)
        have hlt : (discloseIdx (w.setWidth 128) k).val < (discloseIdx (idxBV i₁) k).val := by
          unfold discloseIdx; dsimp; have := nibble_lt (w.setWidth 128) k; omega
        refine ⟨qC ξ k (discloseIdx (w.setWidth 128) k), ?_, (hall k).2⟩
        have hf : fHid (idxBV i₁) ξ (qC ξ k (discloseIdx (w.setWidth 128) k)) =
            some (ξ.2.1 k (discloseIdx (w.setWidth 128) k)) :=
          (fHid_eq_some_iff hG _ _ _).2 ⟨k, discloseIdx (w.setWidth 128) k, hlt, rfl, rfl⟩
        rw [hf]; rfl

private theorem stageB_iub {ξ : Rec} (hG : GoodRec ξ) (r : Option (Nonce × ValidIdx))
    (m₁ : Message) (st : A.State) (d d' : Cache) (hξ : ¬ Cache.Hits d (kc ξ))
    (hd' : SignExt m₁ d r d') :
    E (run (stB A (pkOf ξ) m₁ st (sigOf ξ r)) (Cache.extend d' (kc ξ))) gWin ≤
      E (run (stB A (pkOf ξ) m₁ st (sigOf ξ r))
        (match r with
          | none => d'
          | some (_, i) => Cache.extend d' (fExp (idxBV i) ξ)))
        (fun p =>
          ind (match r with
            | none => Cache.Hits p.2 (kc ξ)
            | some (_, i) => Cache.Hits p.2 (fHid (idxBV i) ξ)) +
          ind (Spr p.2 ξ) +
          ind (∃ i, r.map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i) +
          ind (∃ η i, r = some (η, i) ∧ IdxPre d (η ++ m₁) i.val)) := by
  rcases r with _ | ⟨η₁, i₁⟩
  · have hdisj : Cache.Disjoint d' (kc ξ) := fun q hq => signExt_kc_none hd' hG hξ hq
    refine (iub (stB A (pkOf ξ) m₁ st none) (kc ξ) gWin gWin_le_one d' hdisj).trans ?_
    refine expectedValue_mono_of_support fun p hp => ?_
    by_cases hh : Cache.Hits p.2 (kc ξ)
    · rw [if_pos hh]
      exact (ind_of hh).symm.le.trans (le_add_right (le_add_right le_self_add))
    · rw [if_neg hh]
      by_cases hok : p.1 = true
      · have hg : gWin (p.1, Cache.extend p.2 (kc ξ)) = 1 := by simp [gWin, hok]
        rw [hg]
        rcases events_stB A hG none m₁ st d d' d' hd' (Cache.Sub.refl d') p hp hok with
          h | h | ⟨_, _, h, _⟩
        · exact absurd h hh
        · exact (ind_of h).symm.le.trans (le_add_right (le_add_right (le_add_left le_rfl)))
        · cases h
      · have hg : gWin (p.1, Cache.extend p.2 (kc ξ)) = 0 := by simp [gWin, hok]
        rw [hg]; exact zero_le
  · have hkc : Cache.extend d' (kc ξ) =
        Cache.extend (Cache.extend d' (fExp (idxBV i₁) ξ)) (fHid (idxBV i₁) ξ) := by
      rw [Cache.extend_assoc, fExp_extend_fHid hG (idxBV i₁)]
    have hdisj : Cache.Disjoint (Cache.extend d' (fExp (idxBV i₁) ξ)) (fHid (idxBV i₁) ξ) := by
      intro q hq
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hq
      have hkq : (kc ξ q).isSome := by
        rw [← fExp_extend_fHid hG (idxBV i₁), Cache.extend_apply, hw]
        cases fExp (idxBV i₁) ξ q <;> rfl
      rw [Cache.extend_apply, signExt_kc_none hd' hG hξ hkq, Option.none_or]
      exact fExp_disjoint_fHid hG (idxBV i₁) q hq
    rw [hkc]
    refine (iub (stB A (pkOf ξ) m₁ st (sigOf ξ (some (η₁, i₁))))
      (fHid (idxBV i₁) ξ) gWin gWin_le_one _ hdisj).trans ?_
    refine expectedValue_mono_of_support fun p hp => ?_
    by_cases hh : Cache.Hits p.2 (fHid (idxBV i₁) ξ)
    · rw [if_pos hh]
      exact (ind_of hh).symm.le.trans (le_add_right (le_add_right le_self_add))
    · rw [if_neg hh]
      by_cases hok : p.1 = true
      · have hg : gWin (p.1, Cache.extend p.2 (fHid (idxBV i₁) ξ)) = 1 := by simp [gWin, hok]
        rw [hg]
        rcases events_stB A hG (some (η₁, i₁)) m₁ st d d' _ hd' (sub_extend_left d' _) p hp hok with
          h | h | ⟨η', i', hr, h | h⟩
        · exact absurd h hh
        · exact (ind_of h).symm.le.trans (le_add_right (le_add_right (le_add_left le_rfl)))
        · simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have h' : ∃ j, (some (η₁, i₁)).map (fun q => q.2.val) = some j ∧ IdxPost d' p.2 j :=
            ⟨i₁.val, rfl, h⟩
          exact (ind_of h').symm.le.trans (le_add_right (le_add_left le_rfl))
        · simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have h' : ∃ η i, some (η₁, i₁) = some (η, i) ∧ IdxPre d (η ++ m₁) i.val :=
            ⟨η₁, i₁, rfl, h⟩
          exact (ind_of h').symm.le.trans (le_add_left le_rfl)
      · have hg : gWin (p.1, Cache.extend p.2 (fHid (idxBV i₁) ξ)) = 0 := by simp [gWin, hok]
        rw [hg]; exact zero_le

private theorem stageB_none (pk : PublicKey) (m₁ : Message) (st : A.State) (d : Cache)
    (T : Finset Rec) (hT : T ⊆ fiberA pk) (hTG : ∀ ξ ∈ T, GoodRec ξ)
    (hTd : ∀ ξ ∈ T, ¬ Cache.Hits d (kc ξ)) (d' : Cache) (hd' : SignExt m₁ d none d')
    (b'' : ℕ) (hI : Inv d' b'')
    (hB : ∀ ξ ∈ T, CostAtMost (stB A pk m₁ st none) b'') :
    ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st none) d')
        (fun p => ind (Cache.Hits p.2 (kc ξ)) + ind (Spr p.2 ξ)) ≤
      ∑ ξ ∈ T, wRec * ind (Spr d ξ) + κ * sumW (fiberA pk) * b'' := by
  by_cases hTe : T = ∅
  · subst hTe; simp
  · obtain ⟨ξ₀, hξ₀⟩ := Finset.nonempty_iff_ne_empty.2 hTe
    have hE : ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st none) d')
          (fun p => ind (Cache.Hits p.2 (kc ξ)) + ind (Spr p.2 ξ)) =
        E (run (stB A pk m₁ st none) d') (fun p => ΦB T kc d' none p.2) := by
      have hrewrite : ∀ p : Bool × Cache,
          ΦB T kc d' none p.2 = ∑ ξ ∈ T, wRec * (ind (Cache.Hits p.2 (kc ξ)) + ind (Spr p.2 ξ)) := by
        intro p; unfold ΦB; refine Finset.sum_congr rfl fun ξ _ => by simp [ind]
      simp_rw [hrewrite]
      rw [E, expectedValue_finsetSum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [E, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ring
    rw [hE]
    have hm := master_single (κ * sumW (fiberA pk)) (ΦB T kc d' none) Inv
      Inv_fresh Inv_cached
      (fun c b q hIc hfq hqb => ΦB_charge T (fiberA pk) hT kc (hits_charge_A pk) d' none c b q hIc hfq hqb)
      (stB A pk m₁ st none) (fun _ c => ΦB T kc d' none c) (fun _ _ => le_rfl)
      d' b'' hI (hB ξ₀ hξ₀)
    refine hm.trans (add_le_add_left (le_of_eq ?_) _)
    unfold ΦB
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hnh : ¬ Cache.Hits d' (kc ξ) := fun ⟨q, hq, hq'⟩ => by
      rw [signExt_kc_none hd' (hTG ξ hξ) (hTd ξ hξ) hq] at hq'; simp at hq'
    rw [ind_not hnh, ind_congr (spr_signExt_iff hd' ξ)]
    simp [ind]

private theorem stageB_some (pk : PublicKey) (m₁ : Message) (st : A.State) (d : Cache)
    (T : Finset Rec) (hT : T ⊆ fiberA pk) (hTG : ∀ ξ ∈ T, GoodRec ξ)
    (hTd : ∀ ξ ∈ T, ¬ Cache.Hits d (kc ξ))
    (η₁ : Nonce) (i₁ : ValidIdx) (d' : Cache) (hd' : SignExt m₁ d (some (η₁, i₁)) d')
    (b'' : ℕ) (hI : Inv d' b'')
    (hB : ∀ ξ ∈ T, CostAtMost (stB A pk m₁ st (sigOf ξ (some (η₁, i₁)))) b'') :
    ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
        (Cache.extend d' (fExp (idxBV i₁) ξ)))
        (fun p => ind (Cache.Hits p.2 (fHid (idxBV i₁) ξ)) + ind (Spr p.2 ξ) +
          ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i)) ≤
      ∑ ξ ∈ T, wRec * ind (Spr d ξ) + κ * sumW (fiberA pk) * b'' := by
  let idx := idxBV i₁
  let Vset : Finset ViewB := T.image (viewB idx)
  have hpart : ∀ (F : Rec → ℝ≥0∞),
      ∑ ξ ∈ T, F ξ = ∑ v ∈ Vset, ∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v), F ξ := fun F => by
    rw [Finset.sum_fiberwise_of_maps_to (fun ξ hξ => Finset.mem_image_of_mem _ hξ)]
  rw [hpart, hpart (fun ξ => wRec * ind (Spr d ξ))]
  have hper : ∀ v ∈ Vset,
      ∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v),
        wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
          (Cache.extend d' (fExp idx ξ)))
          (fun p => ind (Cache.Hits p.2 (fHid idx ξ)) + ind (Spr p.2 ξ) +
            ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i)) ≤
      (∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v), wRec * ind (Spr d ξ)) +
        κ * sumW (fiberB idx v) * b'' := by
    intro v hv
    obtain ⟨ξ₀, hξ₀T, hξ₀v⟩ := Finset.mem_image.1 hv
    let Tv := T.filter (fun ξ => viewB idx ξ = v)
    have hTv_sub : Tv ⊆ fiberB idx v := fun ξ hξ =>
      mem_fiberB_of_mem_fiberA (hT (Finset.mem_filter.1 hξ).1) (Finset.mem_filter.1 hξ).2
    have hsig_eq : ∀ ξ ∈ Tv, sigOf ξ (some (η₁, i₁)) = sigOf ξ₀ (some (η₁, i₁)) := by
      intro ξ hξ
      have h1 : viewB idx ξ = viewB idx ξ₀ := ((Finset.mem_filter.1 hξ).2).trans hξ₀v.symm
      unfold sigOf
      simp only [Option.map_some]
      congr 1; exact congrArg (encodeSig η₁) (discloseWords_of_viewB_eq h1)
    have hfexp_eq : ∀ ξ ∈ Tv, fExp idx ξ = fExp idx ξ₀ := by
      intro ξ hξ
      exact fExp_of_viewB_eq (((Finset.mem_filter.1 hξ).2).trans hξ₀v.symm)
    have hE : ∑ ξ ∈ Tv, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
          (Cache.extend d' (fExp idx ξ)))
          (fun p => ind (Cache.Hits p.2 (fHid idx ξ)) + ind (Spr p.2 ξ) +
            ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i)) =
        E (run (stB A pk m₁ st (sigOf ξ₀ (some (η₁, i₁)))) (Cache.extend d' (fExp idx ξ₀)))
          (fun p => ΦB Tv (fHid idx) d' (some i₁.val) p.2) := by
      have hcongr : ∑ ξ ∈ Tv, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
            (Cache.extend d' (fExp idx ξ)))
            (fun p => ind (Cache.Hits p.2 (fHid idx ξ)) + ind (Spr p.2 ξ) +
              ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i)) =
          ∑ ξ ∈ Tv, wRec * E (run (stB A pk m₁ st (sigOf ξ₀ (some (η₁, i₁))))
            (Cache.extend d' (fExp idx ξ₀)))
            (fun p => ind (Cache.Hits p.2 (fHid idx ξ)) + ind (Spr p.2 ξ) +
              ind (∃ i, some i₁.val = some i ∧ IdxPost d' p.2 i)) :=
        Finset.sum_congr rfl fun ξ hξ => by rw [hsig_eq ξ hξ, hfexp_eq ξ hξ]; rfl
      rw [hcongr]
      unfold ΦB
      rw [E, expectedValue_finsetSum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [E, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ring
    rw [hE]
    have hHitsB : ∀ q : Query, ∑ ξ ∈ fiberB idx v, wRec * ind ((fHid idx ξ q).isSome) ≤
        (if q.1 = 160 ∨ q.1 = 6144 then ε else 0) * sumW (fiberB idx v) := by
      intro q
      refine (hits_charge_B idx v q).trans (mul_le_mul_left ?_ _)
      by_cases h160 : q.1 = 160
      · rw [if_pos h160, if_pos (Or.inl h160)]
      · rw [if_neg h160]; exact zero_le
    have hm := master_single (κ * sumW (fiberB idx v)) (ΦB Tv (fHid idx) d' (some i₁.val)) Inv
      Inv_fresh Inv_cached
      (fun c b q hIc hfq hqb => ΦB_charge Tv (fiberB idx v) hTv_sub (fHid idx) hHitsB d' (some i₁.val) c b q hIc hfq hqb)
      (stB A pk m₁ st (sigOf ξ₀ (some (η₁, i₁))))
      (fun _ c => ΦB Tv (fHid idx) d' (some i₁.val) c) (fun _ _ => le_rfl)
      (Cache.extend d' (fExp idx ξ₀)) b'' ((Inv_extend_fExp d' (hTG ξ₀ hξ₀T) idx b'').2 hI) (hB ξ₀ hξ₀T)
    refine hm.trans (add_le_add_left (le_of_eq ?_) _)
    unfold ΦB
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξT : ξ ∈ T := (Finset.mem_filter.1 hξ).1
    rw [← hfexp_eq ξ hξ]
    have hnh := not_hits_extend_fExp_fHid hd' (hTG ξ hξT) (hTd ξ hξT) idx
    have hnp : ¬ ∃ i, some i₁.val = some i ∧ IdxPost d' (Cache.extend d' (fExp idx ξ)) i := by
      rintro ⟨i, hi, hp⟩
      exact not_idxPost_extend_of_enc_none d' (fExp idx ξ) (fExp_encQuery_none (hTG ξ hξT) idx) i hp
    rw [ind_not hnh, ind_congr (spr_extend_fExp_iff hd' (hTG ξ hξT) idx), ind_not hnp, zero_add, add_zero]
  have hsumB : ∑ v ∈ Vset, sumW (fiberB idx v) ≤ sumW (fiberA pk) := by
    have hsub : Vset.biUnion (fiberB idx) ⊆ fiberA pk := by
      intro ξ hξ
      obtain ⟨v, hv, hξv⟩ := Finset.mem_biUnion.1 hξ
      obtain ⟨ξ₀, hξ₀T, hveq⟩ := Finset.mem_image.1 hv
      have hpk0 : v.2.2.setWidth 128 = pk := by
        have h0 : pkOf ξ₀ = pk := pkOf_of_mem_fiberA (hT hξ₀T)
        rw [← hveq]
        exact h0
      exact fiberB_subset_fiberA hpk0 hξv
    have hdisj : (Vset : Set ViewB).PairwiseDisjoint (fiberB idx) := by
      intro v₁ _ v₂ _ hne
      show Disjoint (fiberB idx v₁) (fiberB idx v₂)
      rw [Finset.disjoint_left]
      intro ξ h1 h2
      exact hne ((viewB_of_mem_fiberB h1).symm.trans (viewB_of_mem_fiberB h2))
    calc ∑ v ∈ Vset, sumW (fiberB idx v)
        = ∑ ξ ∈ Vset.biUnion (fiberB idx), wRec := (Finset.sum_biUnion hdisj).symm
      _ ≤ sumW (fiberA pk) := sumW_mono hsub
  calc ∑ v ∈ Vset, ∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v), _
      ≤ ∑ v ∈ Vset, ((∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v), wRec * ind (Spr d ξ)) +
          κ * sumW (fiberB idx v) * b'') := Finset.sum_le_sum hper
    _ = (∑ v ∈ Vset, ∑ ξ ∈ T.filter (fun ξ => viewB idx ξ = v), wRec * ind (Spr d ξ)) +
          κ * (∑ v ∈ Vset, sumW (fiberB idx v)) * b'' := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_left (mul_le_mul_right hsumB κ) _) _

/-- Combined Stage-B continuation bound handed to `signRho_bound`. -/
theorem stageB (pk : PublicKey) (m₁ : Message) (st : A.State) (d : Cache)
    (T : Finset Rec) (hT : T ⊆ fiberA pk) (hTG : ∀ ξ ∈ T, GoodRec ξ)
    (hTd : ∀ ξ ∈ T, ¬ Cache.Hits d (kc ξ))
    (r : Option (Nonce × ValidIdx)) (d' : Cache) (b'' : ℕ)
    (hd' : SignExt m₁ d r d') (hI : Inv d' b'')
    (hB : ∀ ξ ∈ T, CostAtMost (stB A pk m₁ st (sigOf ξ r)) b'') :
    ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st (sigOf ξ r)) (Cache.extend d' (kc ξ))) gWin ≤
      (∑ ξ ∈ T, wRec * ind (Spr d' ξ)) +
        sumW T * (if ∃ η i, r = some (η, i) ∧ IdxPre d (η ++ m₁) i.val then 1 else 0) +
        κ * sumW (fiberA pk) * b'' := by
  have hTpk : ∀ ξ ∈ T, pkOf ξ = pk := fun ξ hξ => pkOf_of_mem_fiberA (hT hξ)
  have hspr_eq : ∑ ξ ∈ T, wRec * ind (Spr d ξ) = ∑ ξ ∈ T, wRec * ind (Spr d' ξ) :=
    Finset.sum_congr rfl fun ξ _ => by rw [ind_congr (spr_signExt_iff hd' ξ)]
  rcases r with _ | ⟨η₁, i₁⟩
  · have hsig0 : ∀ ξ, sigOf ξ none = none := fun _ => rfl
    have hpre0 : (if ∃ η i, (none : Option (Nonce × ValidIdx)) = some (η, i) ∧
        IdxPre d (η ++ m₁) i.val then (1 : ℝ≥0∞) else 0) = 0 := by simp
    simp_rw [hsig0, hpre0, mul_zero, add_zero] at hB ⊢
    have hiub : ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st none) (Cache.extend d' (kc ξ))) gWin ≤
        ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st none) d')
          (fun p => ind (Cache.Hits p.2 (kc ξ)) + ind (Spr p.2 ξ)) := by
      refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_right ?_ wRec
      have h := stageB_iub A (hTG ξ hξ) none m₁ st d d' (hTd ξ hξ) hd'
      rw [hTpk ξ hξ] at h
      simpa [sigOf, ind] using h
    rw [← hspr_eq]
    exact hiub.trans (stageB_none A pk m₁ st d T hT hTG hTd d' hd' b'' hI hB)
  · have hiub : ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
          (Cache.extend d' (kc ξ))) gWin ≤
        ∑ ξ ∈ T, wRec * (E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
            (Cache.extend d' (fExp (idxBV i₁) ξ)))
            (fun p => ind (Cache.Hits p.2 (fHid (idxBV i₁) ξ)) + ind (Spr p.2 ξ) +
              ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i)) +
            (if ∃ η i, some (η₁, i₁) = some (η, i) ∧ IdxPre d (η ++ m₁) i.val then 1 else 0)) := by
      refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_right ?_ wRec
      have h := stageB_iub A (hTG ξ hξ) (some (η₁, i₁)) m₁ st d d' (hTd ξ hξ) hd'
      rw [hTpk ξ hξ] at h
      refine h.trans ?_
      simp only [E]
      rw [expectedValue_add]
      refine add_le_add_right ?_ _
      refine expectedValue_le_of_le _ fun _ => ?_
      unfold ind; split_ifs <;> rfl
    calc ∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
            (Cache.extend d' (kc ξ))) gWin
        ≤ (∑ ξ ∈ T, wRec * E (run (stB A pk m₁ st (sigOf ξ (some (η₁, i₁))))
            (Cache.extend d' (fExp (idxBV i₁) ξ)))
            (fun p => ind (Cache.Hits p.2 (fHid (idxBV i₁) ξ)) + ind (Spr p.2 ξ) +
              ind (∃ i, (some (η₁, i₁)).map (fun q => q.2.val) = some i ∧ IdxPost d' p.2 i))) +
            sumW T * (if ∃ η i, some (η₁, i₁) = some (η, i) ∧ IdxPre d (η ++ m₁) i.val then 1 else 0) := by
          refine hiub.trans (le_of_eq ?_)
          unfold sumW; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ξ _ => mul_add ..
      _ ≤ ((∑ ξ ∈ T, wRec * ind (Spr d' ξ)) + κ * sumW (fiberA pk) * b'') +
            sumW T * (if ∃ η i, some (η₁, i₁) = some (η, i) ∧ IdxPre d (η ++ m₁) i.val then 1 else 0) := by
          refine add_le_add_left ?_ _
          rw [← hspr_eq]
          exact stageB_some A pk m₁ st d T hT hTG hTd η₁ i₁ d' hd' b'' hI hB
      _ = _ := by ring

end StageB

/-! ## Stage A and final assembly -/

section Assembly

variable (A : Adversary)

/-- Stage-A continuation functional on good records in `fiberA pk`. -/
def FA (pk : PublicKey) (x : Message × A.State) (d : Cache) : ℝ≥0∞ :=
  ∑ ξ ∈ fiberA pk, wRec *
    (if GoodRec ξ then
      (if Cache.Hits d (kc ξ) then 1 else
        E (run (rest₂ A pk (skOf ξ) x) (Cache.extend d (kc ξ))) gWin)
    else 0)

theorem stageA_cont (pk : PublicKey) (x : Message × A.State) (d : Cache) (b' : ℕ)
    (hI : Inv d b') (hB : ∀ ξ : Rec, CostAtMost (rest₂ A pk (skOf ξ) x) b') :
    FA A pk x d ≤ ΦA pk d + κ * sumW (fiberA pk) * b' := by
  let T : Finset Rec := (fiberA pk).filter fun ξ => GoodRec ξ ∧ ¬ Cache.Hits d (kc ξ)
  have hT : T ⊆ fiberA pk := Finset.filter_subset _ _
  have hTG : ∀ ξ ∈ T, GoodRec ξ := fun ξ hξ => (Finset.mem_filter.1 hξ).2.1
  have hTd : ∀ ξ ∈ T, ¬ Cache.Hits d (kc ξ) := fun ξ hξ => (Finset.mem_filter.1 hξ).2.2
  have hsplit : FA A pk x d ≤ (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits d (kc ξ))) +
      ∑ ξ ∈ T, wRec * E (run (signIdx x.1) d) (fun p =>
        E (run (stB A pk x.1 x.2 (sigOf ξ p.1)) (Cache.extend p.2 (kc ξ))) gWin) := by
    unfold FA
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    by_cases hG : GoodRec ξ
    · by_cases hh : Cache.Hits d (kc ξ)
      · rw [if_pos hG, if_pos hh, if_neg (by tauto), ind_of hh, add_zero]
      · rw [if_pos hG, if_neg hh, if_pos ⟨hG, hh⟩, ind_not hh, mul_zero, zero_add,
            E_rest₂_extend_kc A pk hG x d]
    · rw [if_neg hG, if_neg (by tauto), mul_zero, add_zero]; exact zero_le
  by_cases hTe : T = ∅
  · refine hsplit.trans ?_
    rw [hTe, Finset.sum_empty, add_zero]
    unfold ΦA
    refine (Finset.sum_le_sum fun ξ _ => ?_).trans (le_add_right le_self_add)
    rw [mul_add]; exact le_self_add
  · have hne : Nonempty {ξ // ξ ∈ T} := (Finset.nonempty_iff_ne_empty.2 hTe).to_subtype
    have hΦ : EncInvariant (fun c => ∑ ξ ∈ T, wRec * ind (Spr c ξ)) := fun c u w =>
      Finset.sum_congr rfl fun ξ _ => by rw [ind_congr (spr_cacheQuery_enc c ξ u w)]
    have hB' : ∀ j : {ξ // ξ ∈ T},
        CostAtMost (signIdx x.1 >>= fun r => stB A pk x.1 x.2 (sigOf j.1 r)) b' := fun j => by
      have h := hB j.1
      rwa [rest₂_eq_signIdx] at h
    have hsig : E (run (signIdx x.1) d) (fun p => ∑ ξ ∈ T, wRec *
          E (run (stB A pk x.1 x.2 (sigOf ξ p.1)) (Cache.extend p.2 (kc ξ))) gWin) ≤
        (∑ ξ ∈ T, wRec * ind (Spr d ξ)) + sumW T * encTerm d + κ * sumW (fiberA pk) * b' := by
      refine signRho_bound x.1 d (fun (j : {ξ // ξ ∈ T}) r => stB A pk x.1 x.2 (sigOf j.1 r))
        (fun r d' => ∑ ξ ∈ T, wRec * E (run (stB A pk x.1 x.2 (sigOf ξ r)) (Cache.extend d' (kc ξ))) gWin)
        (fun c => ∑ ξ ∈ T, wRec * ind (Spr c ξ)) hΦ (κ * sumW (fiberA pk)) (sumW T) (encTerm d)
        Inv Inv_fresh Inv_cached
        (fun r d' b'' hd' hI' hB'' =>
          stageB A pk x.1 x.2 d T hT hTG hTd r d' b'' hd' hI' (fun ξ hξ => hB'' ⟨ξ, hξ⟩))
        (fun c hc1 hc2 => psi_dom (two_encCount_le hI) x.1 c hc1 hc2)
        hI hB'
    have hsum_comm : ∑ ξ ∈ T, wRec * E (run (signIdx x.1) d) (fun p =>
          E (run (stB A pk x.1 x.2 (sigOf ξ p.1)) (Cache.extend p.2 (kc ξ))) gWin) =
        E (run (signIdx x.1) d) (fun p => ∑ ξ ∈ T, wRec *
          E (run (stB A pk x.1 x.2 (sigOf ξ p.1)) (Cache.extend p.2 (kc ξ))) gWin) := by
      rw [E, expectedValue_finsetSum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [E, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ring
    calc FA A pk x d
        ≤ (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits d (kc ξ))) +
            ((∑ ξ ∈ T, wRec * ind (Spr d ξ)) + sumW T * encTerm d + κ * sumW (fiberA pk) * b') :=
          hsplit.trans (add_le_add_right (hsum_comm ▸ hsig) _)
      _ ≤ (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits d (kc ξ))) +
            ((∑ ξ ∈ fiberA pk, wRec * ind (Spr d ξ)) + sumW (fiberA pk) * encTerm d +
              κ * sumW (fiberA pk) * b') := by
          refine add_le_add_right (add_le_add_left (add_le_add ?_ ?_) _) _
          · exact Finset.sum_le_sum_of_subset hT
          · exact mul_le_mul_left (sumW_mono hT) _
      _ = ΦA pk d + κ * sumW (fiberA pk) * b' := by
          unfold ΦA
          have hadd : (∑ ξ ∈ fiberA pk, wRec * ind (Cache.Hits d (kc ξ))) +
              (∑ ξ ∈ fiberA pk, wRec * ind (Spr d ξ)) =
              ∑ ξ ∈ fiberA pk, wRec * (ind (Cache.Hits d (kc ξ)) + ind (Spr d ξ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ξ _ => (mul_add ..).symm
          rw [← hadd]; ring

theorem stageA_fiber (pk : PublicKey) (b : ℕ) (hI : Inv ∅ b)
    (hB : ∀ ξ : Rec, CostAtMost (rest A (pk, skOf ξ)) b) :
    ∑ ξ ∈ fiberA pk, wRec *
      (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0) ≤
      κ * sumW (fiberA pk) * b := by
  have hiub : ∑ ξ ∈ fiberA pk, wRec *
        (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0) ≤
      E (run (A.choose pk) ∅) (fun p => FA A pk p.1 p.2) := by
    have h1 : ∀ ξ ∈ fiberA pk,
        (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0) ≤
        E (run (A.choose pk) ∅) (fun p =>
          if GoodRec ξ then
            (if Cache.Hits p.2 (kc ξ) then 1 else
              E (run (rest₂ A pk (skOf ξ) p.1) (Cache.extend p.2 (kc ξ))) gWin)
          else 0) := by
      intro ξ _
      by_cases hG : GoodRec ξ
      · simp only [if_pos hG]
        unfold rest
        rw [run_bind, E_bind]
        have hdisj : Cache.Disjoint ∅ (kc ξ) := fun _ _ => rfl
        have hkc : (kc ξ) = Cache.extend ∅ (kc ξ) := (Cache.empty_extend _).symm
        conv_lhs => rw [hkc]
        exact iub (A.choose pk) (kc ξ)
          (fun p => E (run (rest₂ A pk (skOf ξ) p.1) p.2) gWin)
          (fun p => E_le_one _ gWin_le_one) ∅ hdisj
      · simp only [if_neg hG]; exact zero_le
    calc ∑ ξ ∈ fiberA pk, wRec *
          (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0)
        ≤ ∑ ξ ∈ fiberA pk, wRec * E (run (A.choose pk) ∅) (fun p =>
            if GoodRec ξ then
              (if Cache.Hits p.2 (kc ξ) then 1 else
                E (run (rest₂ A pk (skOf ξ) p.1) (Cache.extend p.2 (kc ξ))) gWin)
            else 0) := Finset.sum_le_sum fun ξ hξ => mul_le_mul_right (h1 ξ hξ) wRec
      _ = E (run (A.choose pk) ∅) (fun p => FA A pk p.1 p.2) := by
          unfold FA
          rw [E, expectedValue_finsetSum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [E, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => by ring
  refine hiub.trans ?_
  have hne : Nonempty Rec := ⟨(fun _ => 0, fun _ _ => 0, 0)⟩
  have hB' : ∀ ξ : Rec, CostAtMost (A.choose pk >>= rest₂ A pk (skOf ξ)) b := fun ξ => by
    have h := hB ξ; unfold rest at h; exact h
  have hfam := master_family (κ * sumW (fiberA pk)) (ΦA pk) Inv
    Inv_fresh Inv_cached (ΦA_charge pk)
    (A.choose pk) (fun ξ : Rec => rest₂ A pk (skOf ξ)) (FA A pk)
    (stageA_cont A pk) ∅ b hI hB'
  simpa [ΦA_empty] using hfam

end Assembly

/-- Main security theorem: `scheme` is 127-bit strongly unforgeable. -/
theorem scheme_secure : scheme.Secure := by
  intro A B hB
  rw [securityBits_eq]
  by_cases hbig : 2 ^ 127 < B
  · have hle1 : probTrue (experiment scheme A) ≤ 1 := by
      rw [probTrue_eq_E_gWin]; exact E_le_one _ gWin_le_one
    have hgt1 : (1 : ℝ≥0∞) < (B : ℝ≥0∞) / 2 ^ 127 := by
      have h0 : (2 : ℝ≥0∞) ^ 127 ≠ 0 := by positivity
      have ht : (2 : ℝ≥0∞) ^ 127 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ht), one_mul]
      exact_mod_cast hbig
    exact lt_of_le_of_lt hle1 hgt1
  · push Not at hbig
    rw [experiment_eq] at hB
    obtain ⟨h524, hcost⟩ := costAtMost_schemeKeygen_bind B (rest A) hB
    have hI : Inv ∅ (B - 524) := by
      unfold Inv
      have he0 : encCount ∅ = 0 := by
        unfold encCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _; simp [QueryCache.empty_apply]
      rw [he0, zero_add]; omega
    have hkey : probTrue (experiment scheme A) ≤
        ((2 : ℝ≥0∞) ^ 140)⁻¹ + κ * (B - 524 : ℕ) := by
      rw [probTrue_eq_E_gWin, experiment_eq]
      have hrun := E_run_schemeKeygen (fun p => E (run (rest A p.1) p.2) gWin)
        (fun p => E_le_one _ gWin_le_one)
      rw [run_bind, E_bind]
      refine hrun.trans ?_
      have hsplit : ∑ ξ : Rec, wRec * (if GoodRec ξ then E (run (rest A (pkOf ξ, skOf ξ)) (kc ξ)) gWin else 1) =
          (∑ ξ : Rec, wRec * (if GoodRec ξ then (0 : ℝ≥0∞) else 1)) +
          ∑ ξ : Rec, wRec * (if GoodRec ξ then E (run (rest A (pkOf ξ, skOf ξ)) (kc ξ)) gWin else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        by_cases hG : GoodRec ξ <;> simp [hG]
      rw [hsplit]
      refine add_le_add bad_rec_prob ?_
      have hpart : ∑ ξ : Rec, wRec * (if GoodRec ξ then E (run (rest A (pkOf ξ, skOf ξ)) (kc ξ)) gWin else 0) =
          ∑ pk : PublicKey, ∑ ξ ∈ fiberA pk,
            wRec * (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0) := by
        rw [← sum_fiberA_eq]
        refine Finset.sum_congr rfl fun pk _ => Finset.sum_congr rfl fun ξ hξ => ?_
        rw [pkOf_of_mem_fiberA hξ]
      rw [hpart]
      have hB_pk : ∀ (pk : PublicKey) (ξ : Rec), CostAtMost (rest A (pk, skOf ξ)) (B - 524) := by
        intro pk ξ
        let ξ' : Rec := (ξ.1, ξ.2.1, pk.setWidth hashBits)
        have hpk' : pkOf ξ' = pk := by
          unfold pkOf
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hi' : i < hashBits := by rw [hashBits_eq]; omega
          simp only [ξ', BitVec.getLsbD_setWidth, hi, hi', decide_true]
          rfl
        have hsk' : skOf ξ' = skOf ξ := rfl
        have h := hcost ξ'
        rwa [hpk', hsk'] at h
      have hsumW : ∑ pk : PublicKey, sumW (fiberA pk) = 1 := by
        unfold sumW
        rw [sum_fiberA_eq (fun _ => wRec), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wRec]
        exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      calc ∑ pk : PublicKey, ∑ ξ ∈ fiberA pk,
            wRec * (if GoodRec ξ then E (run (rest A (pk, skOf ξ)) (kc ξ)) gWin else 0)
          ≤ ∑ pk : PublicKey, κ * sumW (fiberA pk) * (B - 524 : ℕ) :=
            Finset.sum_le_sum fun pk _ => stageA_fiber A pk (B - 524) hI (hB_pk pk)
        _ = κ * (∑ pk : PublicKey, sumW (fiberA pk)) * (B - 524 : ℕ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = κ * (B - 524 : ℕ) := by rw [hsumW, mul_one]
    refine lt_of_le_of_lt hkey ?_
    have hκ : κ = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
      unfold κ ε
      rw [show (128 : ℕ) = 1 + 127 from rfl, pow_add, pow_one,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hκ, div_eq_mul_inv, mul_comm (B : ℝ≥0∞)]
    have hlt524 : ((2 : ℝ≥0∞) ^ 140)⁻¹ < ((2 : ℝ≥0∞) ^ 127)⁻¹ * (524 : ℕ) := by
      have h140 : ((2 : ℝ≥0∞) ^ 140)⁻¹ = ((2 : ℝ≥0∞) ^ 127)⁻¹ * ((2 : ℝ≥0∞) ^ 13)⁻¹ := by
        rw [show (140 : ℕ) = 127 + 13 from rfl, pow_add,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      rw [h140]
      have hlt1 : ((2 : ℝ≥0∞) ^ 13)⁻¹ < (524 : ℕ) := by
        calc ((2 : ℝ≥0∞) ^ 13)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num
          _ ≤ (524 : ℕ) := by norm_num
      have hpos : ((2 : ℝ≥0∞) ^ 127)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by norm_num))
      have htop : ((2 : ℝ≥0∞) ^ 127)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
      exact ENNReal.mul_lt_mul_right hpos htop hlt1
    have hadd_lt : ((2 : ℝ≥0∞) ^ 140)⁻¹ + ((2 : ℝ≥0∞) ^ 127)⁻¹ * (B - 524 : ℕ) <
        ((2 : ℝ≥0∞) ^ 127)⁻¹ * (524 : ℕ) + ((2 : ℝ≥0∞) ^ 127)⁻¹ * (B - 524 : ℕ) := by
      refine ENNReal.add_lt_add_right ?_ hlt524
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by positivity)) (ENNReal.natCast_ne_top _)
    refine lt_of_lt_of_le hadd_lt (le_of_eq ?_)
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le h524]

end Submissions.UpperRiscv
