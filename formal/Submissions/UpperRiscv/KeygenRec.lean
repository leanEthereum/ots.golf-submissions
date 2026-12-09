import Submissions.UpperRiscv.SignEnc

/-!
# Keygen records, caches, and resampling primitives

A keygen record `ξ : Rec` stores all randomness and oracle answers of `schemeKeygen`:
32 160-bit seeds, `32 × 16` 256-bit chain hash outputs, and one 256-bit root hash output.

This file provides:
* `Rec`, `valC`, `qC`, `topC`, `rootIn`, `qR`, `pkOf`, `skOf`, `kc`, `fExp`, `fHid`;
* `GoodRec` (collision-free keygen records) and `bad_rec_prob : Pr[¬ GoodRec] ≤ 2^(-140)`;
* coordinate-resampling cardinality lemmas (`card_filter_seed_eq`, `card_filter_out_setWidth_eq`)
  that work on arbitrary fibers (full `Rec`, `fiberA`, `fiberB`);
* `E_run_schemeKeygen` and `costAtMost_schemeKeygen_bind`.
-/

open OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

namespace Submissions.UpperRiscv

open OptimalOTS OptimalOTS.OracleAlgorithm

abbrev SeedVec := Fin 32 → BitVec 160
abbrev OutTable := Fin 32 → Fin 16 → BitVec hashBits
abbrev Rec := SeedVec × OutTable × BitVec hashBits

def chainQuery (v : BitVec 160) : Query := ⟨160, v⟩
def rootQuery (x : BitVec 6144) : Query := ⟨6144, x⟩

def valC (ξ : Rec) (k : Fin 32) (t : Fin 16) : BitVec 160 :=
  match t with
  | ⟨0, _⟩ => ξ.1 k
  | ⟨n + 1, hn⟩ => (ξ.2.1 k ⟨n, by omega⟩).setWidth 160

def qC (ξ : Rec) (k : Fin 32) (t : Fin 16) : Query :=
  chainQuery (valC ξ k t)

def topC (ξ : Rec) (k : Fin 32) : BitVec 192 :=
  (ξ.2.1 k ⟨15, by decide⟩).setWidth 192

def rootIn (ξ : Rec) : BitVec 6144 :=
  packRoot (topC ξ)

def qR (ξ : Rec) : Query :=
  rootQuery (rootIn ξ)

def pkOf (ξ : Rec) : PublicKey :=
  ξ.2.2.setWidth 128

def skOf (ξ : Rec) : Fin 32 → Fin 16 → BitVec 160 :=
  valC ξ

def wRec : ℝ≥0∞ := (Fintype.card Rec : ℝ≥0∞)⁻¹

def chainPairs : List (Fin 32 × Fin 16) :=
  (List.finRange 32).flatMap fun k => (List.finRange 16).map fun t => (k, t)

def kcChains (ξ : Rec) : Cache :=
  chainPairs.foldl (fun (c : Cache) (p : Fin 32 × Fin 16) => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) ∅

def kc (ξ : Rec) : Cache :=
  (kcChains ξ).cacheQuery (qR ξ) ξ.2.2

def fExp (idx₁ : BitVec 128) (ξ : Rec) : Cache :=
  ((chainPairs.filter fun (p : Fin 32 × Fin 16) => (discloseIdx idx₁ p.1).val ≤ p.2.val).foldl
    (fun (c : Cache) (p : Fin 32 × Fin 16) => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) ∅).cacheQuery
    (qR ξ) ξ.2.2

def fHid (idx₁ : BitVec 128) (ξ : Rec) : Cache :=
  (chainPairs.filter fun (p : Fin 32 × Fin 16) => p.2.val < (discloseIdx idx₁ p.1).val).foldl
    (fun (c : Cache) (p : Fin 32 × Fin 16) => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) ∅

/-- A keygen record with no internal chain/top collisions. -/
structure GoodRec (ξ : Rec) : Prop where
  injVal : ∀ k₁ t₁ k₂ t₂, valC ξ k₁ t₁ = valC ξ k₂ t₂ → k₁ = k₂ ∧ t₁ = t₂
  noTopColl : ∀ k₁ t₁ k₂, (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) →
    (ξ.2.1 k₁ t₁).setWidth 192 ≠ (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192
  noTopVal : ∀ k₁ k₂ t₂,
    (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 ≠ valC ξ k₂ t₂

def updateSeed (ξ : Rec) (k : Fin 32) (s : BitVec 160) : Rec :=
  (Function.update ξ.1 k s, ξ.2)

def updateOut (ξ : Rec) (k : Fin 32) (t : Fin 16) (w : BitVec hashBits) : Rec :=
  (ξ.1, Function.update ξ.2.1 k (Function.update (ξ.2.1 k) t w), ξ.2.2)

private theorem hashBits_eq : hashBits = 256 := rfl
private theorem msgBits_eq : msgBits = 256 := rfl
private theorem blockBits_eq : blockBits = 512 := rfl

attribute [local irreducible] hashBits blockBits msgBits securityBits maxSignatureBits
  keygenBudget signBudget verifyBudget trials nibbleSum validIdxSet

/-! ## Cache update helpers and query separation -/

theorem cacheQuery_apply_self (c : Cache) (q : Query) (w : BitVec hashBits) :
    (c.cacheQuery q w) q = some w := by
  simp [QueryCache.cacheQuery]

theorem cacheQuery_apply_ne (c : Cache) {q q' : Query} (w : BitVec hashBits) (h : q' ≠ q) :
    (c.cacheQuery q w) q' = c q' := by
  simp [QueryCache.cacheQuery, h]

theorem chainQuery_ne_rootQuery (v : BitVec 160) (x : BitVec 6144) :
    chainQuery v ≠ rootQuery x := by
  intro h
  have := congrArg Sigma.fst h
  norm_num [chainQuery, rootQuery] at this

theorem chainQuery_ne_encQuery (v : BitVec 160) (u : EncInput) :
    chainQuery v ≠ encQuery u := by
  intro h
  have := congrArg Sigma.fst h
  simp only [chainQuery, encQuery, msgBits_eq] at this
  omega

theorem rootQuery_ne_encQuery (x : BitVec 6144) (u : EncInput) :
    rootQuery x ≠ encQuery u := by
  intro h
  have := congrArg Sigma.fst h
  simp only [rootQuery, encQuery, msgBits_eq] at this
  omega

theorem chainQuery_injective : Function.Injective chainQuery := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem rootQuery_injective : Function.Injective rootQuery := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj h).2

/-! ## Update lemmas and coordinate resampling on arbitrary fibers -/

@[simp] theorem updateSeed_self (ξ : Rec) (k : Fin 32) :
    updateSeed ξ k (ξ.1 k) = ξ := by
  rcases ξ with ⟨s, o, r⟩
  simp [updateSeed]

@[simp] theorem updateSeed_idem (ξ : Rec) (k : Fin 32) (a b : BitVec 160) :
    updateSeed (updateSeed ξ k a) k b = updateSeed ξ k b := by
  simp [updateSeed]

@[simp] theorem updateSeed_fst_self (ξ : Rec) (k : Fin 32) (s : BitVec 160) :
    (updateSeed ξ k s).1 k = s := by
  simp [updateSeed]

theorem updateSeed_fst_ne (ξ : Rec) {k k' : Fin 32} (h : k' ≠ k) (s : BitVec 160) :
    (updateSeed ξ k s).1 k' = ξ.1 k' := by
  simp [updateSeed, Function.update_of_ne h]

@[simp] theorem updateSeed_snd (ξ : Rec) (k : Fin 32) (s : BitVec 160) :
    (updateSeed ξ k s).2 = ξ.2 := rfl

@[simp] theorem updateOut_self (ξ : Rec) (k : Fin 32) (t : Fin 16) :
    updateOut ξ k t (ξ.2.1 k t) = ξ := by
  rcases ξ with ⟨s, o, r⟩
  simp [updateOut]

@[simp] theorem updateOut_idem (ξ : Rec) (k : Fin 32) (t : Fin 16) (a b : BitVec hashBits) :
    updateOut (updateOut ξ k t a) k t b = updateOut ξ k t b := by
  simp [updateOut]

@[simp] theorem updateOut_get_self (ξ : Rec) (k : Fin 32) (t : Fin 16) (w : BitVec hashBits) :
    (updateOut ξ k t w).2.1 k t = w := by
  simp [updateOut]

theorem updateOut_get_ne (ξ : Rec) {k k' : Fin 32} {t t' : Fin 16}
    (h : (k', t') ≠ (k, t)) (w : BitVec hashBits) :
    (updateOut ξ k t w).2.1 k' t' = ξ.2.1 k' t' := by
  simp only [updateOut]
  by_cases hk : k' = k
  · subst hk
    have ht : t' ≠ t := fun ht => h (by simp [ht])
    simp [Function.update_of_ne ht]
  · simp [Function.update_of_ne hk]

@[simp] theorem updateOut_fst (ξ : Rec) (k : Fin 32) (t : Fin 16) (w : BitVec hashBits) :
    (updateOut ξ k t w).1 = ξ.1 := rfl

@[simp] theorem updateOut_snd_snd (ξ : Rec) (k : Fin 32) (t : Fin 16) (w : BitVec hashBits) :
    (updateOut ξ k t w).2.2 = ξ.2.2 := rfl

theorem valC_updateSeed_ne (ξ : Rec) (k : Fin 32) (s : BitVec 160)
    (k' : Fin 32) (t' : Fin 16) (h : (k', t') ≠ (k, ⟨0, by decide⟩)) :
    valC (updateSeed ξ k s) k' t' = valC ξ k' t' := by
  rcases t' with ⟨_ | n, hn⟩
  · have hk : k' ≠ k := fun hk => h (by simp [hk])
    simp [valC, updateSeed_fst_ne ξ hk]
  · rfl

theorem valC_updateOut_ne (ξ : Rec) (k : Fin 32) (t : Fin 16) (w : BitVec hashBits)
    (k' : Fin 32) (t' : Fin 16)
    (h : ∀ n (hn : n + 1 < 16), t' = ⟨n + 1, hn⟩ → (k', ⟨n, by omega⟩) ≠ (k, t)) :
    valC (updateOut ξ k t w) k' t' = valC ξ k' t' := by
  rcases t' with ⟨_ | n, hn⟩
  · rfl
  · simp only [valC]
    rw [updateOut_get_ne ξ (h n hn rfl)]

private theorem bv_xor_cancel_right {n : ℕ} (a b : BitVec n) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_xor_cancel_left {n : ℕ} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem bv_xor_cancel_mid {n : ℕ} (a b : BitVec n) : (a ^^^ b) ^^^ a = b := by
  rw [BitVec.xor_comm a b, bv_xor_cancel_right]

theorem setWidth_xor_setWidth {m : ℕ} (hm : m ≤ hashBits) (w : BitVec hashBits) (d : BitVec m) :
    (w ^^^ d.setWidth hashBits).setWidth m = w.setWidth m ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < hashBits := lt_of_lt_of_le hi hm
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, hi']

theorem card_filter_seed_eq (P : Rec → Prop) (k : Fin 32) (f : Rec → BitVec 160)
    (hP : ∀ ξ, P ξ → ∀ s, P (updateSeed ξ k s))
    (hf : ∀ ξ s, f (updateSeed ξ k s) = f ξ) :
    (Finset.univ.filter fun ξ : Rec => P ξ ∧ ξ.1 k = f ξ).card * 2 ^ 160 =
      (Finset.univ.filter P).card := by
  let A := {ξ : Rec // P ξ ∧ ξ.1 k = f ξ}
  let B := {ξ : Rec // P ξ}
  have e : A × BitVec 160 ≃ B :=
    { toFun := fun p => ⟨updateSeed p.1.1 k p.2, hP p.1.1 p.1.2.1 p.2⟩
      invFun := fun b =>
        (⟨updateSeed b.1 k (f b.1), hP b.1 b.2 (f b.1), by simp [hf]⟩, b.1.1 k)
      left_inv := fun ⟨⟨ξ, hξP, hξf⟩, s⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          simp only [updateSeed_idem, hf, ← hξf, updateSeed_self]
        · simp
      right_inv := fun ⟨ξ, hξP⟩ => by
        apply Subtype.ext
        simp }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bitVec] at hcard
  rw [Fintype.card_subtype, Fintype.card_subtype] at hcard
  exact hcard

theorem card_filter_out_setWidth_eq (P : Rec → Prop) (k : Fin 32) (t : Fin 16)
    (m : ℕ) (hm : m ≤ hashBits) (f : Rec → BitVec m)
    (hP : ∀ ξ, P ξ → ∀ w, P (updateOut ξ k t w))
    (hf : ∀ ξ w, f (updateOut ξ k t w) = f ξ) :
    (Finset.univ.filter fun ξ : Rec => P ξ ∧ (ξ.2.1 k t).setWidth m = f ξ).card * 2 ^ m =
      (Finset.univ.filter P).card := by
  let A := {ξ : Rec // P ξ ∧ (ξ.2.1 k t).setWidth m = f ξ}
  let B := {ξ : Rec // P ξ}
  have e : A × BitVec m ≃ B :=
    { toFun := fun p =>
        ⟨updateOut p.1.1 k t (p.1.1.2.1 k t ^^^ p.2.setWidth hashBits),
          hP p.1.1 p.1.2.1 _⟩
      invFun := fun b =>
        let d := (b.1.2.1 k t).setWidth m ^^^ f b.1
        (⟨updateOut b.1 k t (b.1.2.1 k t ^^^ d.setWidth hashBits),
          hP b.1 b.2 _,
          by
            simp only [updateOut_get_self, hf, setWidth_xor_setWidth hm, d]
            exact bv_xor_cancel_left _ _⟩, d)
      left_inv := fun ⟨⟨ξ, hξP, hξf⟩, d⟩ => by
        have hd : ((updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits)).2.1 k t).setWidth m ^^^
            f (updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits)) = d := by
          simp only [updateOut_get_self, hf, setWidth_xor_setWidth hm, ← hξf]
          exact bv_xor_cancel_mid _ _
        apply Prod.ext
        · apply Subtype.ext
          change updateOut (updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits)) k t
            ((updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits)).2.1 k t ^^^
              (((updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits)).2.1 k t).setWidth m ^^^
                f (updateOut ξ k t (ξ.2.1 k t ^^^ d.setWidth hashBits))).setWidth hashBits) = ξ
          rw [hd, updateOut_get_self, updateOut_idem, bv_xor_cancel_right, updateOut_self]
        · exact hd
      right_inv := fun ⟨ξ, hξP⟩ => by
        apply Subtype.ext
        simp only [updateOut_get_self, updateOut_idem, bv_xor_cancel_right, updateOut_self] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bitVec] at hcard
  rw [Fintype.card_subtype, Fintype.card_subtype] at hcard
  exact hcard

theorem card_filter_valC_eq (P : Rec → Prop) (k : Fin 32) (t : Fin 16) (v : BitVec 160)
    (hSeed : t.val = 0 → ∀ ξ, P ξ → ∀ s, P (updateSeed ξ k s))
    (hOut : ∀ n (hn : n + 1 < 16), t = ⟨n + 1, hn⟩ →
      ∀ ξ, P ξ → ∀ w, P (updateOut ξ k ⟨n, by omega⟩ w)) :
    (Finset.univ.filter fun ξ : Rec => P ξ ∧ valC ξ k t = v).card * 2 ^ 160 =
      (Finset.univ.filter P).card := by
  rcases t with ⟨_ | n, hn⟩
  · exact card_filter_seed_eq P k (fun _ => v) (hSeed rfl) (fun _ _ => rfl)
  · have hm : 160 ≤ hashBits := by rw [hashBits_eq]; omega
    exact card_filter_out_setWidth_eq P k ⟨n, by omega⟩ 160 hm (fun _ => v)
      (hOut n hn rfl) (fun _ _ => rfl)

/-! ## Probability of `¬ GoodRec` -/

theorem mul_wRec_of_card_mul (A : Finset Rec) (m : ℕ)
    (h : A.card * 2 ^ m = Fintype.card Rec) :
    (A.card : ℝ≥0∞) * wRec = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have hR0 : (Fintype.card Rec : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hRt : (Fintype.card Rec : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hm0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
  have hmt : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hc : (A.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ m = Fintype.card Rec := by exact_mod_cast h
  unfold wRec
  calc (A.card : ℝ≥0∞) * (Fintype.card Rec : ℝ≥0∞)⁻¹
      = (A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ m)⁻¹) * (Fintype.card Rec : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hm0 hmt, mul_one]
    _ = ((A.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ m) * (Fintype.card Rec : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
        ring
    _ = (Fintype.card Rec : ℝ≥0∞) * (Fintype.card Rec : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
        rw [hc]
    _ = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hR0 hRt, one_mul]

private theorem card_filter_rec_congr {P Q : Rec → Prop} {instP : DecidablePred P} {instQ : DecidablePred Q}
    (h : ∀ ξ, P ξ ↔ Q ξ) :
    (@Finset.filter Rec P instP Finset.univ).card = (@Finset.filter Rec Q instQ Finset.univ).card := by
  letI := instP; letI := instQ
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

theorem bad_val_pair_card (p₁ p₂ : Fin 32 × Fin 16) (hne : p₁ ≠ p₂) :
    (Finset.univ.filter fun ξ : Rec => valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2).card * 2 ^ 160 =
      Fintype.card Rec := by
  rcases p₁ with ⟨k₁, ⟨_ | n₁, hn₁⟩⟩
  · have h := card_filter_seed_eq (fun _ => True) k₁ (fun ξ => valC ξ p₂.1 p₂.2)
      (fun _ _ _ => trivial)
      (fun ξ s => valC_updateSeed_ne ξ k₁ s p₂.1 p₂.2 hne.symm)
    rw [Finset.filter_true, Finset.card_univ] at h
    exact (congrArg (· * 2 ^ 160) (card_filter_rec_congr fun ξ =>
      ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩)).trans h
  · have hm : 160 ≤ hashBits := by rw [hashBits_eq]; omega
    have h := card_filter_out_setWidth_eq (fun _ => True) k₁ ⟨n₁, by omega⟩ 160 hm
      (fun ξ => valC ξ p₂.1 p₂.2)
      (fun _ _ _ => trivial)
      (fun ξ w => valC_updateOut_ne ξ k₁ ⟨n₁, by omega⟩ w p₂.1 p₂.2 fun n₂ hn₂ ht₂ => by
        intro heq
        apply hne
        have hk : p₂.1 = k₁ := congrArg Prod.fst heq
        have hn : n₂ = n₁ := congrArg Fin.val (congrArg Prod.snd heq)
        rcases p₂ with ⟨k₂, t₂⟩
        simp only at hk ht₂
        subst hk; subst ht₂; subst hn; rfl)
    rw [Finset.filter_true, Finset.card_univ] at h
    exact (congrArg (· * 2 ^ 160) (card_filter_rec_congr fun ξ =>
      ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩)).trans h

theorem bad_top_pair_card (k₁ : Fin 32) (t₁ : Fin 16) (k₂ : Fin 32)
    (hne : (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩)) :
    (Finset.univ.filter fun ξ : Rec =>
        (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192).card * 2 ^ 192 =
      Fintype.card Rec := by
  have hm : 192 ≤ hashBits := by rw [hashBits_eq]; omega
  have h := card_filter_out_setWidth_eq (fun _ => True) k₁ t₁ 192 hm
    (fun ξ => (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192)
    (fun _ _ _ => trivial)
    (fun ξ w => by rw [updateOut_get_ne ξ hne.symm])
  rw [Finset.filter_true, Finset.card_univ] at h
  exact (congrArg (· * 2 ^ 192) (card_filter_rec_congr fun ξ =>
    ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩)).trans h

theorem bad_topVal_card (k₁ k₂ : Fin 32) (t₂ : Fin 16) :
    (Finset.univ.filter fun ξ : Rec =>
        (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 = valC ξ k₂ t₂).card * 2 ^ 160 =
      Fintype.card Rec := by
  have hm : 160 ≤ hashBits := by rw [hashBits_eq]; omega
  have h := card_filter_out_setWidth_eq (fun _ => True) k₁ ⟨15, by decide⟩ 160 hm
    (fun ξ => valC ξ k₂ t₂)
    (fun _ _ _ => trivial)
    (fun ξ w => valC_updateOut_ne ξ k₁ ⟨15, by decide⟩ w k₂ t₂ fun n hn _ heq => by
      have : n = 15 := congrArg Fin.val (congrArg Prod.snd heq)
      omega)
  rw [Finset.filter_true, Finset.card_univ] at h
  exact (congrArg (· * 2 ^ 160) (card_filter_rec_congr fun ξ =>
    ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩)).trans h

theorem bad_rec_prob :
    ∑ ξ : Rec, wRec * (if GoodRec ξ then (0 : ℝ≥0∞) else 1) ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹ := by
  let f1 : Rec → ℝ≥0∞ := fun ξ =>
    ∑ p₁ : Fin 32 × Fin 16, ∑ p₂ : Fin 32 × Fin 16,
      if p₁ ≠ p₂ ∧ valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2 then (1 : ℝ≥0∞) else 0
  let f2 : Rec → ℝ≥0∞ := fun ξ =>
    ∑ k₁ : Fin 32, ∑ t₁ : Fin 16, ∑ k₂ : Fin 32,
      if (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) ∧
          (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192 then (1 : ℝ≥0∞) else 0
  let f3 : Rec → ℝ≥0∞ := fun ξ =>
    ∑ k₁ : Fin 32, ∑ k₂ : Fin 32, ∑ t₂ : Fin 16,
      if (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 = valC ξ k₂ t₂ then (1 : ℝ≥0∞) else 0
  have hbad : ∀ ξ : Rec, (if GoodRec ξ then (0 : ℝ≥0∞) else 1) ≤ f1 ξ + f2 ξ + f3 ξ := by
    intro ξ
    by_cases hg : GoodRec ξ
    · rw [if_pos hg]; exact bot_le
    · rw [if_neg hg]
      have hnot : ¬ (∀ k₁ t₁ k₂ t₂, valC ξ k₁ t₁ = valC ξ k₂ t₂ → k₁ = k₂ ∧ t₁ = t₂) ∨
          ¬ (∀ k₁ t₁ k₂, (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) →
            (ξ.2.1 k₁ t₁).setWidth 192 ≠ (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192) ∨
          ¬ (∀ k₁ k₂ t₂, (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 ≠ valC ξ k₂ t₂) := by
        by_contra h
        push Not at h
        exact hg ⟨h.1, h.2.1, h.2.2⟩
      rcases hnot with h1 | h2 | h3
      · push Not at h1
        obtain ⟨k₁, t₁, k₂, t₂, heq, hne⟩ := h1
        have hne' : (k₁, t₁) ≠ (k₂, t₂) := fun h => hne (Prod.mk.inj h).1 (Prod.mk.inj h).2
        have h1le : (1 : ℝ≥0∞) ≤ f1 ξ := by
          dsimp only [f1]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (k₁, t₁)))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (k₂, t₂)))
          rw [if_pos ⟨hne', heq⟩]
        exact h1le.trans (le_add_right (le_add_right le_rfl))
      · push Not at h2
        obtain ⟨k₁, t₁, k₂, hne, heq⟩ := h2
        have h2le : (1 : ℝ≥0∞) ≤ f2 ξ := by
          dsimp only [f2]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ t₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k₂))
          rw [if_pos ⟨hne, heq⟩]
        exact h2le.trans (le_add_right (le_add_left le_rfl))
      · push Not at h3
        obtain ⟨k₁, k₂, t₂, heq⟩ := h3
        have h3le : (1 : ℝ≥0∞) ≤ f3 ξ := by
          dsimp only [f3]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k₂))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ t₂))
          rw [if_pos heq]
        exact h3le.trans (le_add_left le_rfl)
  have hsum_ind : ∀ (P : Rec → Prop),
      (∑ ξ : Rec, wRec * if P ξ then (1 : ℝ≥0∞) else 0) =
        ((Finset.univ.filter P).card : ℝ≥0∞) * wRec := fun P => by
    rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
  have hf1 : ∑ ξ : Rec, wRec * f1 ξ ≤ (512 * 512) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have hswap : ∑ ξ : Rec, wRec * f1 ξ =
        ∑ p₁ : Fin 32 × Fin 16, ∑ p₂ : Fin 32 × Fin 16,
          ∑ ξ : Rec, wRec * if p₁ ≠ p₂ ∧ valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2 then (1 : ℝ≥0∞) else 0 := by
      dsimp only [f1]
      trans ∑ ξ : Rec, ∑ p₁ : Fin 32 × Fin 16, ∑ p₂ : Fin 32 × Fin 16,
          wRec * if p₁ ≠ p₂ ∧ valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2 then (1 : ℝ≥0∞) else 0
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum ..
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
    rw [hswap]
    calc (∑ p₁ : Fin 32 × Fin 16, ∑ p₂ : Fin 32 × Fin 16,
            ∑ ξ : Rec, wRec * (if p₁ ≠ p₂ ∧ valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2 then (1 : ℝ≥0∞) else 0))
        ≤ ∑ _p₁ : Fin 32 × Fin 16, ∑ _p₂ : Fin 32 × Fin 16, ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
          refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
          by_cases hne : p₁ = p₂
          · simp [hne]
          · rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
            have heq : (Finset.univ.filter fun ξ : Rec => p₁ ≠ p₂ ∧ valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2) =
                (Finset.univ.filter fun ξ : Rec => valC ξ p₁.1 p₁.2 = valC ξ p₂.1 p₂.2) := by
              ext ξ; simp [hne]
            rw [congrArg Finset.card heq, mul_wRec_of_card_mul _ 160 (bad_val_pair_card p₁ p₂ hne)]
      _ = (512 * 512) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ (α := Fin 32 × Fin 16),
            Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  have hf2 : ∑ ξ : Rec, wRec * f2 ξ ≤ (32 * 16 * 32) * ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
    have hswap : ∑ ξ : Rec, wRec * f2 ξ =
        ∑ k₁ : Fin 32, ∑ t₁ : Fin 16, ∑ k₂ : Fin 32,
          ∑ ξ : Rec, wRec * (if (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) ∧
            (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192 then (1 : ℝ≥0∞) else 0) := by
      dsimp only [f2]
      trans ∑ ξ : Rec, ∑ k₁ : Fin 32, ∑ t₁ : Fin 16, ∑ k₂ : Fin 32,
          wRec * (if (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) ∧
            (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192 then (1 : ℝ≥0∞) else 0)
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum ..
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
    rw [hswap]
    calc (∑ k₁ : Fin 32, ∑ t₁ : Fin 16, ∑ k₂ : Fin 32,
            ∑ ξ : Rec, wRec * (if (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) ∧
              (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192 then (1 : ℝ≥0∞) else 0))
        ≤ ∑ _k₁ : Fin 32, ∑ _t₁ : Fin 16, ∑ _k₂ : Fin 32, ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
          refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun t₁ _ =>
            Finset.sum_le_sum fun k₂ _ => ?_
          by_cases hne : (k₁, t₁) = (k₂, ⟨15, by decide⟩)
          · simp [hne]
          · rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
            have heq : (Finset.univ.filter fun ξ : Rec => (k₁, t₁) ≠ (k₂, ⟨15, by decide⟩) ∧
                (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192) =
                (Finset.univ.filter fun ξ : Rec =>
                (ξ.2.1 k₁ t₁).setWidth 192 = (ξ.2.1 k₂ ⟨15, by decide⟩).setWidth 192) := by
              ext ξ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              intro _; exact hne
            rw [congrArg Finset.card heq, mul_wRec_of_card_mul _ 192 (bad_top_pair_card k₁ t₁ k₂ hne)]
      _ = (32 * 16 * 32) * ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ (α := Fin 32),
            Finset.card_univ (α := Fin 16), Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  have hf3 : ∑ ξ : Rec, wRec * f3 ξ ≤ (32 * 32 * 16) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have hswap : ∑ ξ : Rec, wRec * f3 ξ =
        ∑ k₁ : Fin 32, ∑ k₂ : Fin 32, ∑ t₂ : Fin 16,
          ∑ ξ : Rec, wRec * (if (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 = valC ξ k₂ t₂ then (1 : ℝ≥0∞) else 0) := by
      dsimp only [f3]
      trans ∑ ξ : Rec, ∑ k₁ : Fin 32, ∑ k₂ : Fin 32, ∑ t₂ : Fin 16,
          wRec * (if (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 = valC ξ k₂ t₂ then (1 : ℝ≥0∞) else 0)
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => Finset.mul_sum ..
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
    rw [hswap]
    refine le_of_eq ?_
    calc (∑ k₁ : Fin 32, ∑ k₂ : Fin 32, ∑ t₂ : Fin 16,
            ∑ ξ : Rec, wRec * (if (ξ.2.1 k₁ ⟨15, by decide⟩).setWidth 160 = valC ξ k₂ t₂ then (1 : ℝ≥0∞) else 0))
        = ∑ _k₁ : Fin 32, ∑ _k₂ : Fin 32, ∑ _t₂ : Fin 16, ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
            Finset.sum_congr rfl fun t₂ _ => ?_
          rw [← Finset.mul_sum, Finset.sum_boole, mul_comm,
            mul_wRec_of_card_mul _ 160 (bad_topVal_card k₁ k₂ t₂)]
      _ = (32 * 32 * 16) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ (α := Fin 32),
            Finset.card_univ (α := Fin 16), Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  calc ∑ ξ : Rec, wRec * (if GoodRec ξ then (0 : ℝ≥0∞) else 1)
      ≤ ∑ ξ : Rec, wRec * (f1 ξ + f2 ξ + f3 ξ) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_right (hbad ξ) _
    _ = (∑ ξ : Rec, wRec * f1 ξ) + (∑ ξ : Rec, wRec * f2 ξ) + (∑ ξ : Rec, wRec * f3 ξ) := by
        trans ∑ ξ : Rec, (wRec * f1 ξ + wRec * f2 ξ + wRec * f3 ξ)
        · refine Finset.sum_congr rfl fun ξ _ => by ring
        · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (512 * 512) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + (32 * 16 * 32) * ((2 : ℝ≥0∞) ^ 192)⁻¹ +
          (32 * 32 * 16) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := add_le_add (add_le_add hf1 hf2) hf3
    _ ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹ := by
        have h192 : ((2 : ℝ≥0∞) ^ 192)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
          ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by omega))
        calc (512 * 512) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + (32 * 16 * 32) * ((2 : ℝ≥0∞) ^ 192)⁻¹ +
              (32 * 32 * 16) * ((2 : ℝ≥0∞) ^ 160)⁻¹
            ≤ (512 * 512) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + (32 * 16 * 32) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
              (32 * 32 * 16) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by gcongr
          _ = (294912 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
          _ ≤ (2 ^ 20 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
              refine mul_le_mul_left ?_ _
              norm_num
          _ = ((2 : ℝ≥0∞) ^ 140)⁻¹ := by
              rw [show (160 : ℕ) = 20 + 140 from rfl, pow_add,
                ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                ← mul_assoc,
                ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]

/-! ## Cache characterization for `kc`, `fExp`, `fHid` -/

theorem mem_chainPairs (k : Fin 32) (t : Fin 16) : (k, t) ∈ chainPairs := by
  simp [chainPairs]

theorem foldl_cacheQuery_eq_some_iff {ξ : Rec} (hG : GoodRec ξ) (l : List (Fin 32 × Fin 16))
    (c : Cache) (q : Query) (w : BitVec hashBits) :
    (l.foldl (fun (c : Cache) (p : Fin 32 × Fin 16) => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) c) q =
        some w ↔
      (∃ p ∈ l, q = qC ξ p.1 p.2 ∧ w = ξ.2.1 p.1 p.2) ∨
        (c q = some w ∧ ∀ p ∈ l, q ≠ qC ξ p.1 p.2) := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro (⟨p, hp, hq, hw⟩ | ⟨hc, hne⟩)
      · exact Or.inl ⟨p, List.mem_cons_of_mem a hp, hq, hw⟩
      · by_cases hqa : q = qC ξ a.1 a.2
        · subst hqa
          rw [cacheQuery_apply_self] at hc
          exact Or.inl ⟨a, List.mem_cons_self, rfl, (Option.some.inj hc).symm⟩
        · rw [cacheQuery_apply_ne _ _ hqa] at hc
          refine Or.inr ⟨hc, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact hqa
          · exact hne p hp'
    · rintro (⟨p, hp, hq, hw⟩ | ⟨hc, hne⟩)
      · rcases List.mem_cons.1 hp with rfl | hp'
        · by_cases hin : ∃ p' ∈ l, q = qC ξ p'.1 p'.2
          · obtain ⟨p', hp', hq'⟩ := hin
            have heq : qC ξ p.1 p.2 = qC ξ p'.1 p'.2 := hq.symm.trans hq'
            have hval : valC ξ p.1 p.2 = valC ξ p'.1 p'.2 := chainQuery_injective heq
            obtain ⟨hk, ht⟩ := hG.injVal _ _ _ _ hval
            have hp_eq : p = p' := Prod.ext hk ht
            subst hp_eq
            exact Or.inl ⟨p, hp', hq', hw⟩
          · push Not at hin
            exact Or.inr ⟨by rw [hq, cacheQuery_apply_self, hw], hin⟩
        · exact Or.inl ⟨p, hp', hq, hw⟩
      · refine Or.inr ⟨?_, fun p hp => hne p (List.mem_cons_of_mem a hp)⟩
        rw [cacheQuery_apply_ne _ _ (hne a List.mem_cons_self)]
        exact hc

theorem kcChains_eq_some_iff {ξ : Rec} (hG : GoodRec ξ) (q : Query) (w : BitVec hashBits) :
    kcChains ξ q = some w ↔ ∃ k t, q = qC ξ k t ∧ w = ξ.2.1 k t := by
  unfold kcChains
  rw [foldl_cacheQuery_eq_some_iff hG]
  simp only [QueryCache.empty_apply, reduceCtorEq, false_and, or_false]
  constructor
  · rintro ⟨⟨k, t⟩, _, hq, hw⟩; exact ⟨k, t, hq, hw⟩
  · rintro ⟨k, t, hq, hw⟩; exact ⟨(k, t), mem_chainPairs k t, hq, hw⟩

theorem kc_eq_some_iff {ξ : Rec} (hG : GoodRec ξ) (q : Query) (w : BitVec hashBits) :
    kc ξ q = some w ↔ (q = qR ξ ∧ w = ξ.2.2) ∨ ∃ k t, q = qC ξ k t ∧ w = ξ.2.1 k t := by
  unfold kc
  by_cases hq : q = qR ξ
  · subst hq
    rw [cacheQuery_apply_self]
    constructor
    · intro h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨k, t, hne, _⟩)
      · rfl
      · exact absurd hne.symm (chainQuery_ne_rootQuery _ _)
  · rw [cacheQuery_apply_ne _ _ hq, kcChains_eq_some_iff hG]
    simp [hq]

theorem fExp_eq_some_iff {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128)
    (q : Query) (w : BitVec hashBits) :
    fExp idx₁ ξ q = some w ↔
      (q = qR ξ ∧ w = ξ.2.2) ∨
        ∃ k t, (discloseIdx idx₁ k).val ≤ t.val ∧ q = qC ξ k t ∧ w = ξ.2.1 k t := by
  unfold fExp
  by_cases hq : q = qR ξ
  · subst hq
    rw [cacheQuery_apply_self]
    constructor
    · intro h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨k, t, _, hne, _⟩)
      · rfl
      · exact absurd hne.symm (chainQuery_ne_rootQuery _ _)
  · rw [cacheQuery_apply_ne _ _ hq, foldl_cacheQuery_eq_some_iff hG]
    simp only [QueryCache.empty_apply, reduceCtorEq, false_and, or_false, hq, false_and, false_or]
    constructor
    · rintro ⟨⟨k, t⟩, hp, hq', hw⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      exact ⟨k, t, hp.2, hq', hw⟩
    · rintro ⟨k, t, hle, hq', hw⟩
      exact ⟨(k, t), List.mem_filter.2 ⟨mem_chainPairs k t, by simpa using hle⟩, hq', hw⟩

theorem fHid_eq_some_iff {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128)
    (q : Query) (w : BitVec hashBits) :
    fHid idx₁ ξ q = some w ↔
      ∃ k t, t.val < (discloseIdx idx₁ k).val ∧ q = qC ξ k t ∧ w = ξ.2.1 k t := by
  unfold fHid
  rw [foldl_cacheQuery_eq_some_iff hG]
  simp only [QueryCache.empty_apply, reduceCtorEq, false_and, or_false]
  constructor
  · rintro ⟨⟨k, t⟩, hp, hq', hw⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨k, t, hp.2, hq', hw⟩
  · rintro ⟨k, t, hlt, hq', hw⟩
    exact ⟨(k, t), List.mem_filter.2 ⟨mem_chainPairs k t, by simpa using hlt⟩, hq', hw⟩

theorem fExp_disjoint_fHid {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) :
    (fExp idx₁ ξ).Disjoint (fHid idx₁ ξ) := by
  intro q h2
  rcases Option.isSome_iff_exists.1 h2 with ⟨w2, hw2⟩
  rw [fHid_eq_some_iff hG] at hw2
  obtain ⟨k2, t2, hlt, rfl, _⟩ := hw2
  rcases h1 : fExp idx₁ ξ (qC ξ k2 t2) with _ | w1
  · rfl
  · exfalso
    rw [fExp_eq_some_iff hG] at h1
    rcases h1 with ⟨hne, _⟩ | ⟨k1, t1, hle, heq, _⟩
    · exact chainQuery_ne_rootQuery _ _ hne
    · obtain ⟨hk, ht⟩ := hG.injVal _ _ _ _ (chainQuery_injective heq)
      subst hk; subst ht; omega

theorem fExp_extend_fHid {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) :
    (fExp idx₁ ξ).extend (fHid idx₁ ξ) = kc ξ := by
  funext q
  rcases h : kc ξ q with _ | w
  · have h1 : fExp idx₁ ξ q = none := by
      rcases h1' : fExp idx₁ ξ q with _ | w1
      · rfl
      · exfalso
        rw [fExp_eq_some_iff hG] at h1'
        have hk : kc ξ q = some w1 := (kc_eq_some_iff hG q w1).2 (by
          rcases h1' with h1' | ⟨k, t, _, hq, hw⟩
          · exact Or.inl h1'
          · exact Or.inr ⟨k, t, hq, hw⟩)
        rw [h] at hk; cases hk
    have h2 : fHid idx₁ ξ q = none := by
      rcases h2' : fHid idx₁ ξ q with _ | w2
      · rfl
      · exfalso
        rw [fHid_eq_some_iff hG] at h2'
        obtain ⟨k, t, _, hq, hw⟩ := h2'
        have hk : kc ξ q = some w2 := (kc_eq_some_iff hG q w2).2 (Or.inr ⟨k, t, hq, hw⟩)
        rw [h] at hk; cases hk
    simp [Cache.extend, h1, h2]
  · rw [kc_eq_some_iff hG] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨k, t, rfl, rfl⟩
    · have h1 : fExp idx₁ ξ (qR ξ) = some ξ.2.2 :=
        (fExp_eq_some_iff hG idx₁ _ _).2 (Or.inl ⟨rfl, rfl⟩)
      simp [Cache.extend, h1]
    · by_cases hle : (discloseIdx idx₁ k).val ≤ t.val
      · have h1 : fExp idx₁ ξ (qC ξ k t) = some (ξ.2.1 k t) :=
          (fExp_eq_some_iff hG idx₁ _ _).2 (Or.inr ⟨k, t, hle, rfl, rfl⟩)
        simp [Cache.extend, h1]
      · have hlt : t.val < (discloseIdx idx₁ k).val := by omega
        have h2 : fHid idx₁ ξ (qC ξ k t) = some (ξ.2.1 k t) :=
          (fHid_eq_some_iff hG idx₁ _ _).2 ⟨k, t, hlt, rfl, rfl⟩
        have h1 : fExp idx₁ ξ (qC ξ k t) = none :=
          fExp_disjoint_fHid hG idx₁ (qC ξ k t) (by simp [h2])
        simp [Cache.extend, h1, h2]

theorem kc_encQuery_none {ξ : Rec} (hG : GoodRec ξ) (u : EncInput) :
    kc ξ (encQuery u) = none := by
  rcases h : kc ξ (encQuery u) with _ | w
  · rfl
  · exfalso
    rw [kc_eq_some_iff hG] at h
    rcases h with ⟨heq, _⟩ | ⟨k, t, heq, _⟩
    · exact rootQuery_ne_encQuery _ _ heq.symm
    · exact chainQuery_ne_encQuery _ _ heq.symm

theorem fExp_encQuery_none {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) (u : EncInput) :
    fExp idx₁ ξ (encQuery u) = none := by
  rcases h : fExp idx₁ ξ (encQuery u) with _ | w
  · rfl
  · exfalso
    rw [fExp_eq_some_iff hG] at h
    rcases h with ⟨heq, _⟩ | ⟨k, t, _, heq, _⟩
    · exact rootQuery_ne_encQuery _ _ heq.symm
    · exact chainQuery_ne_encQuery _ _ heq.symm

theorem fHid_encQuery_none {ξ : Rec} (hG : GoodRec ξ) (idx₁ : BitVec 128) (u : EncInput) :
    fHid idx₁ ξ (encQuery u) = none := by
  rcases h : fHid idx₁ ξ (encQuery u) with _ | w
  · rfl
  · exfalso
    rw [fHid_eq_some_iff hG] at h
    obtain ⟨k, t, _, heq, _⟩ := h
    exact chainQuery_ne_encQuery _ _ heq.symm

/-! ## Averaging over one coordinate and `E_run_schemeKeygen` -/

private theorem sum_sum_update_pi {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type}
    [∀ i, Fintype (R i)] (H : ((i : ι) → R i) → ℝ≥0∞) (i : ι) :
    ∑ u : R i, ∑ g : (j : ι) → R j, H (Function.update g i u) =
      Fintype.card (R i) * ∑ g, H g := by
  let φ : ((j : ι) → R j) × R i → ((j : ι) → R j) × R i :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hφ : Function.Involutive φ := fun p => by simp [φ]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun g u => H (Function.update g i u))]
  have := Equiv.sum_comp hφ.toPerm (fun p => H p.1)
  simp only [Function.Involutive.coe_toPerm, φ] at this
  rw [this, Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]

private theorem sum_inv_card_mul_const {α : Type} [Fintype α] [Nonempty α] (a : ℝ≥0∞) :
    ∑ _x : α, (Fintype.card α : ℝ≥0∞)⁻¹ * a = a := by
  rw [Finset.sum_const, Finset.card_univ (α := α), nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

private theorem sum_avg_update {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type}
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] (i : ι) (Φ : R i → ((j : ι) → R j) → ℝ≥0∞)
    (hΦ : ∀ u u' y, Φ u (Function.update y i u') = Φ u y) :
    ∑ u : R i, (Fintype.card (R i) : ℝ≥0∞)⁻¹ *
        ∑ y : (j : ι) → R j, (Fintype.card ((j : ι) → R j) : ℝ≥0∞)⁻¹ * Φ u y =
      ∑ y : (j : ι) → R j, (Fintype.card ((j : ι) → R j) : ℝ≥0∞)⁻¹ * Φ (y i) y := by
  have key := sum_sum_update_pi (fun y => Φ (y i) y) i
  simp only [Function.update_self, hΦ] at key
  have hn0 : (Fintype.card (R i) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnt : (Fintype.card (R i) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [← Finset.mul_sum]
  rw [key]
  calc (Fintype.card (R i) : ℝ≥0∞)⁻¹ * ((Fintype.card ((j : ι) → R j) : ℝ≥0∞)⁻¹ *
        (Fintype.card (R i) * ∑ y, Φ (y i) y))
      = ((Fintype.card (R i) : ℝ≥0∞)⁻¹ * Fintype.card (R i)) *
          ((Fintype.card ((j : ι) → R j) : ℝ≥0∞)⁻¹ * ∑ y, Φ (y i) y) := by ring
    _ = (Fintype.card ((j : ι) → R j) : ℝ≥0∞)⁻¹ * ∑ y, Φ (y i) y := by
        rw [ENNReal.inv_mul_cancel hn0 hnt, one_mul]

private def simChain (rowOut : Fin 16 → BitVec hashBits) :
    (rem : ℕ) → BitVec 160 → (Fin 16 → BitVec 160) → Cache →
      Option ((Fin 16 → BitVec 160) × BitVec 192 × Cache)
  | 0, cur, row, d =>
    match d (chainQuery cur) with
    | some _ => none
    | none =>
      let w := rowOut ⟨15, by decide⟩
      some (Function.update row ⟨15, by decide⟩ cur, w.setWidth 192,
        d.cacheQuery (chainQuery cur) w)
  | rem + 1, cur, row, d =>
    let t := 14 - rem
    if ht : t < 16 then
      match d (chainQuery cur) with
      | some _ => none
      | none =>
        let w := rowOut ⟨t, ht⟩
        simChain rowOut rem (w.setWidth 160) (Function.update row ⟨t, ht⟩ cur)
          (d.cacheQuery (chainQuery cur) w)
    else none

private theorem simChain_update_lt (rowOut : Fin 16 → BitVec hashBits) (i : Fin 16)
    (u : BitVec hashBits) :
    ∀ rem (_hrem : rem ≤ 15) cur row d, i.val < 15 - rem →
      simChain (Function.update rowOut i u) rem cur row d = simChain rowOut rem cur row d
  | 0, _, cur, row, d, hi => by
    unfold simChain
    cases d (chainQuery cur) with
    | some _ => rfl
    | none =>
      have hne : (⟨15, by decide⟩ : Fin 16) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      dsimp only
      rw [Function.update_of_ne hne]
  | rem + 1, hrem, cur, row, d, hi => by
    have ht : 14 - rem < 16 := by omega
    simp only [simChain, dif_pos ht]
    cases d (chainQuery cur) with
    | some _ => rfl
    | none =>
      have hne : (⟨14 - rem, ht⟩ : Fin 16) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      dsimp only
      rw [Function.update_of_ne hne]
      exact simChain_update_lt rowOut i u rem (by omega) _ _ _ (by omega)

private theorem run_hash_chain (x : BitVec 160) (d : Cache) :
    run (OptimalOTS.hash x) d = (oracleImpl (Sum.inr (chainQuery x))).run d := by
  simp [OptimalOTS.hash, chainQuery, run]

private theorem run_hash_root (x : BitVec 6144) (d : Cache) :
    run (OptimalOTS.hash x) d = (oracleImpl (Sum.inr (rootQuery x))).run d := by
  simp [OptimalOTS.hash, rootQuery, run]

private theorem E_run_chainBuildAux_le (F : ((Fin 16 → BitVec 160) × BitVec 192) × Cache → ℝ≥0∞)
    (hF : ∀ p, F p ≤ 1) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 15) (cur : BitVec 160) (row : Fin 16 → BitVec 160) (d : Cache),
      E (run (chainBuildAux rem cur row) d) F ≤
        ∑ rowOut : Fin 16 → BitVec hashBits,
          (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
            match simChain rowOut rem cur row d with
            | some (row', top, d') => F ((row', top), d')
            | none => 1
  | 0, _, cur, row, d => by
    unfold chainBuildAux
    rw [run_bind, E_bind, run_hash_chain]
    rcases hd : d (chainQuery cur) with _ | w0
    · rw [oracleImpl_run_inr_none hd, E_bind, E_uniform]
      simp only [E_pure]
      have step : ∀ w : BitVec hashBits,
          E (run (pure (Function.update row ⟨15, by omega⟩ cur, w.setWidth 192))
            (d.cacheQuery (chainQuery cur) w)) F =
          ∑ rowOut : Fin 16 → BitVec hashBits,
            (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
              F ((Function.update row ⟨15, by decide⟩ cur, w.setWidth 192),
                d.cacheQuery (chainQuery cur) w) := fun w => by
        rw [run_pure, E_pure, sum_inv_card_mul_const]
      simp_rw [step]
      rw [sum_avg_update (R := fun _ : Fin 16 => BitVec hashBits) ⟨15, by decide⟩
        (fun (u : BitVec hashBits) _ => F ((Function.update row ⟨15, by decide⟩ cur, u.setWidth 192),
          d.cacheQuery (chainQuery cur) u))
        (fun _ _ _ => rfl)]
      refine Finset.sum_le_sum fun rowOut _ => le_of_eq ?_
      congr 1; simp [simChain, hd]
    · rw [oracleImpl_run_inr_some hd, E_pure, run_pure, E_pure]
      refine (hF _).trans ?_
      refine (sum_inv_card_mul_const (α := Fin 16 → BitVec hashBits) 1).symm.le.trans ?_
      refine Finset.sum_le_sum fun rowOut _ => le_of_eq ?_
      congr 1; simp [simChain, hd]
  | rem + 1, hrem, cur, row, d => by
    unfold chainBuildAux
    have ht : 14 - rem < 16 := by omega
    rw [dif_pos ht, run_bind, E_bind, run_hash_chain]
    rcases hd : d (chainQuery cur) with _ | w0
    · rw [oracleImpl_run_inr_none hd, E_bind, E_uniform]
      simp only [E_pure]
      calc ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            E (run (chainBuildAux rem (w.setWidth 160) (Function.update row ⟨14 - rem, ht⟩ cur))
              (d.cacheQuery (chainQuery cur) w)) F
          ≤ ∑ w : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
            ∑ rowOut : Fin 16 → BitVec hashBits,
              (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
                match simChain rowOut rem (w.setWidth 160)
                    (Function.update row ⟨14 - rem, ht⟩ cur) (d.cacheQuery (chainQuery cur) w) with
                | some (row', top, d') => F ((row', top), d')
                | none => 1 :=
            Finset.sum_le_sum fun w _ => mul_le_mul_right
              (E_run_chainBuildAux_le F hF rem (by omega) _ _ _) _
        _ = ∑ rowOut : Fin 16 → BitVec hashBits,
              (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
                match simChain rowOut (rem + 1) cur row d with
                | some (row', top, d') => F ((row', top), d')
                | none => 1 := by
            rw [sum_avg_update ⟨14 - rem, ht⟩
              (fun u rowOut =>
                match simChain rowOut rem (u.setWidth 160)
                  (Function.update row ⟨14 - rem, ht⟩ cur) (d.cacheQuery (chainQuery cur) u) with
                | some (row', top, d') => F ((row', top), d')
                | none => 1)
              (fun u u' rowOut => by
                rw [simChain_update_lt rowOut ⟨14 - rem, ht⟩ u' rem (by omega) _ _ _ (by dsimp; omega)])]
            refine Finset.sum_congr rfl fun rowOut _ => ?_
            congr 1; conv_rhs => unfold simChain
            rw [dif_pos ht, hd]
    · rw [oracleImpl_run_inr_some hd, E_pure]
      have hle1 : E (run (chainBuildAux rem (w0.setWidth 160)
          (Function.update row ⟨14 - rem, ht⟩ cur)) d) F ≤ 1 :=
        E_le_one _ hF
      refine hle1.trans ?_
      refine (sum_inv_card_mul_const (α := Fin 16 → BitVec hashBits) 1).symm.le.trans ?_
      refine Finset.sum_le_sum fun rowOut _ => le_of_eq ?_
      congr 1; unfold simChain; rw [dif_pos ht, hd]

private def simKeygenChains (seeds : SeedVec) (outs : OutTable) :
    (rem : ℕ) → (Fin 32 → Fin 16 → BitVec 160) → (Fin 32 → BitVec 192) → Cache →
      Option ((Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192) × Cache)
  | 0, sk, tops, d => some (sk, tops, d)
  | rem + 1, sk, tops, d =>
    let k := 31 - rem
    if hk : k < 32 then
      match simChain (outs ⟨k, hk⟩) 15 (seeds ⟨k, hk⟩) (fun _ => 0) d with
      | none => none
      | some (row, top, d') =>
        simKeygenChains seeds outs rem
          (Function.update sk ⟨k, hk⟩ row) (Function.update tops ⟨k, hk⟩ top) d'
    else some (sk, tops, d)

private theorem simKeygenChains_updateSeed_lt (seeds : SeedVec) (outs : OutTable) (i : Fin 32)
    (s : BitVec 160) :
    ∀ rem (_hrem : rem ≤ 32) sk tops d, i.val < 32 - rem →
      simKeygenChains (Function.update seeds i s) outs rem sk tops d =
        simKeygenChains seeds outs rem sk tops d
  | 0, _, _, _, _, _ => rfl
  | rem + 1, hrem, sk, tops, d, hi => by
    have hk : 31 - rem < 32 := by omega
    simp only [simKeygenChains, dif_pos hk]
    have hne : (⟨31 - rem, hk⟩ : Fin 32) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
    cases simChain (outs ⟨31 - rem, hk⟩) 15 (seeds ⟨31 - rem, hk⟩) (fun _ => 0) d with
    | none => rfl
    | some r => exact simKeygenChains_updateSeed_lt seeds outs i s rem (by omega) _ _ _ (by omega)

private theorem simKeygenChains_updateOut_lt (seeds : SeedVec) (outs : OutTable) (i : Fin 32)
    (o : Fin 16 → BitVec hashBits) :
    ∀ rem (_hrem : rem ≤ 32) sk tops d, i.val < 32 - rem →
      simKeygenChains seeds (Function.update outs i o) rem sk tops d =
        simKeygenChains seeds outs rem sk tops d
  | 0, _, _, _, _, _ => rfl
  | rem + 1, hrem, sk, tops, d, hi => by
    have hk : 31 - rem < 32 := by omega
    simp only [simKeygenChains, dif_pos hk]
    have hne : (⟨31 - rem, hk⟩ : Fin 32) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
    cases simChain (outs ⟨31 - rem, hk⟩) 15 (seeds ⟨31 - rem, hk⟩) (fun _ => 0) d with
    | none => rfl
    | some r => exact simKeygenChains_updateOut_lt seeds outs i o rem (by omega) _ _ _ (by omega)

private theorem E_run_keygenChainsFrom_le
    (F : ((Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192)) × Cache → ℝ≥0∞)
    (hF : ∀ p, F p ≤ 1) :
    ∀ (rem : ℕ) (hrem : rem ≤ 32) (sk : Fin 32 → Fin 16 → BitVec 160)
      (tops : Fin 32 → BitVec 192) (d : Cache),
      E (run (keygenChainsFrom rem sk tops) d) F ≤
        ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
          ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
            match simKeygenChains seeds outs rem sk tops d with
            | some (sk', tops', d') => F ((sk', tops'), d')
            | none => 1
  | 0, _, sk, tops, d => by
    unfold keygenChainsFrom simKeygenChains
    rw [run_pure, E_pure]
    simp only [sum_inv_card_mul_const, le_rfl]
  | rem + 1, hrem, sk, tops, d => by
    unfold keygenChainsFrom
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk, run_bind, E_bind]
    have hsample : ∀ (g : BitVec 160 × Cache → ℝ≥0∞),
        E (run (sampleBits 160) d) g =
          ∑ s : BitVec 160, (Fintype.card (BitVec 160) : ℝ≥0∞)⁻¹ * g (s, d) := fun g => by
      rw [sampleBits, run_liftM, E_map, E_uniform]
    rw [hsample]
    have hstep : ∀ s : BitVec 160,
        E (run (do
            let r ← chainBuild s
            keygenChainsFrom rem (Function.update sk ⟨31 - rem, hk⟩ r.1)
              (Function.update tops ⟨31 - rem, hk⟩ r.2)) d) F ≤
        ∑ rowOut : Fin 16 → BitVec hashBits,
          (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
          ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
          ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
            match simChain rowOut 15 s (fun _ => 0) d with
            | none => 1
            | some (row, top, d') =>
              match simKeygenChains seeds outs rem
                (Function.update sk ⟨31 - rem, hk⟩ row)
                (Function.update tops ⟨31 - rem, hk⟩ top) d' with
              | some (sk', tops', d'') => F ((sk', tops'), d'')
              | none => 1 := by
      intro s
      rw [run_bind, E_bind]
      refine (E_run_chainBuildAux_le
        (fun p => E (run (keygenChainsFrom rem
          (Function.update sk ⟨31 - rem, hk⟩ p.1.1)
          (Function.update tops ⟨31 - rem, hk⟩ p.1.2)) p.2) F)
        (fun p => E_le_one _ hF)
        15 (by omega) s (fun _ => 0) d).trans ?_
      refine Finset.sum_le_sum fun rowOut _ => mul_le_mul_right ?_ _
      cases hsc : simChain rowOut 15 s (fun _ => 0) d with
      | none =>
        dsimp only
        rw [sum_inv_card_mul_const, sum_inv_card_mul_const]
      | some r =>
        rcases r with ⟨row, top, d'⟩
        exact E_run_keygenChainsFrom_le F hF rem (by omega) _ _ _
    calc ∑ s : BitVec 160, (Fintype.card (BitVec 160) : ℝ≥0∞)⁻¹ *
            E (run (do
              let r ← chainBuild s
              keygenChainsFrom rem (Function.update sk ⟨31 - rem, hk⟩ r.1)
                (Function.update tops ⟨31 - rem, hk⟩ r.2)) d) F
        ≤ ∑ s : BitVec 160, (Fintype.card (BitVec 160) : ℝ≥0∞)⁻¹ *
            ∑ rowOut : Fin 16 → BitVec hashBits,
              (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
              ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
              ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
                match simChain rowOut 15 s (fun _ => 0) d with
                | none => 1
                | some (row, top, d') =>
                  match simKeygenChains seeds outs rem
                    (Function.update sk ⟨31 - rem, hk⟩ row)
                    (Function.update tops ⟨31 - rem, hk⟩ top) d' with
                  | some (sk', tops', d'') => F ((sk', tops'), d'')
                  | none => 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_right (hstep s) _
      _ = ∑ s : BitVec 160, (Fintype.card (BitVec 160) : ℝ≥0∞)⁻¹ *
            ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
            ∑ rowOut : Fin 16 → BitVec hashBits,
              (Fintype.card (Fin 16 → BitVec hashBits) : ℝ≥0∞)⁻¹ *
              ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
                match simChain rowOut 15 s (fun _ => 0) d with
                | none => 1
                | some (row, top, d') =>
                  match simKeygenChains seeds outs rem
                    (Function.update sk ⟨31 - rem, hk⟩ row)
                    (Function.update tops ⟨31 - rem, hk⟩ top) d' with
                  | some (sk', tops', d'') => F ((sk', tops'), d'')
                  | none => 1 := by
          refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ s : BitVec 160, (Fintype.card (BitVec 160) : ℝ≥0∞)⁻¹ *
            ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
            ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
              match simChain (outs ⟨31 - rem, hk⟩) 15 s (fun _ => 0) d with
              | none => 1
              | some (row, top, d') =>
                match simKeygenChains seeds outs rem
                  (Function.update sk ⟨31 - rem, hk⟩ row)
                  (Function.update tops ⟨31 - rem, hk⟩ top) d' with
                | some (sk', tops', d'') => F ((sk', tops'), d'')
                | none => 1 := by
          refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
          refine Finset.sum_congr rfl fun seeds _ => congrArg _ ?_
          exact sum_avg_update (R := fun _ : Fin 32 => Fin 16 → BitVec hashBits) ⟨31 - rem, hk⟩
            (fun rowOut outs =>
              match simChain rowOut 15 s (fun _ => 0) d with
              | none => 1
              | some (row, top, d') =>
                match simKeygenChains seeds outs rem
                  (Function.update sk ⟨31 - rem, hk⟩ row)
                  (Function.update tops ⟨31 - rem, hk⟩ top) d' with
                | some (sk', tops', d'') => F ((sk', tops'), d'')
                | none => 1)
            (fun rowOut rowOut' outs => by
              cases simChain rowOut 15 s (fun _ => 0) d with
              | none => rfl
              | some r =>
                rcases r with ⟨row, top, d'⟩
                dsimp only
                rw [simKeygenChains_updateOut_lt seeds outs ⟨31 - rem, hk⟩ rowOut' rem
                  (by omega) _ _ _ (by dsimp; omega)])
      _ = ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
            ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
              match simKeygenChains seeds outs (rem + 1) sk tops d with
              | some (sk', tops', d') => F ((sk', tops'), d')
              | none => 1 := by
          rw [sum_avg_update (R := fun _ : Fin 32 => BitVec 160) ⟨31 - rem, hk⟩
            (fun s seeds =>
              ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
                match simChain (outs ⟨31 - rem, hk⟩) 15 s (fun _ => 0) d with
                | none => 1
                | some (row, top, d') =>
                  match simKeygenChains seeds outs rem
                    (Function.update sk ⟨31 - rem, hk⟩ row)
                    (Function.update tops ⟨31 - rem, hk⟩ top) d' with
                  | some (sk', tops', d'') => F ((sk', tops'), d'')
                  | none => 1)
            (fun s s' seeds => by
              refine Finset.sum_congr rfl fun outs _ => congrArg _ ?_
              cases simChain (outs ⟨31 - rem, hk⟩) 15 s (fun _ => 0) d with
              | none => rfl
              | some r =>
                rcases r with ⟨row, top, d'⟩
                dsimp only
                rw [simKeygenChains_updateSeed_lt seeds outs ⟨31 - rem, hk⟩ s' rem
                  (by omega) _ _ _ (by dsimp; omega)])]
          refine Finset.sum_congr rfl fun seeds _ => congrArg _ ?_
          refine Finset.sum_congr rfl fun outs _ => congrArg _ ?_
          conv_rhs => unfold simKeygenChains
          rw [dif_pos hk]
          cases simChain (outs ⟨31 - rem, hk⟩) 15 (seeds ⟨31 - rem, hk⟩) (fun _ => 0) d <;> rfl

private theorem drop_finRange_eq_cons {n a : ℕ} (ha : a < n) :
    (List.finRange n).drop a = ⟨a, ha⟩ :: (List.finRange n).drop (a + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_finRange]

private theorem simChain_of_good {ξ : Rec} (hG : GoodRec ξ) (k : Fin 32) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 15) (row : Fin 16 → BitVec 160) (d : Cache),
      (∀ t' : Fin 16, t'.val < 15 - rem → row t' = valC ξ k t') →
      (∀ t' : Fin 16, 15 - rem ≤ t'.val → d (qC ξ k t') = none) →
      simChain (ξ.2.1 k) rem (valC ξ k ⟨15 - rem, by omega⟩) row d =
        some (valC ξ k, topC ξ k,
          ((List.finRange 16).drop (15 - rem)).foldl
            (fun (c : Cache) (t' : Fin 16) => c.cacheQuery (qC ξ k t') (ξ.2.1 k t')) d)
  | 0, _, row, d, hrow, hfresh => by
    unfold simChain
    have hcur : d (chainQuery (valC ξ k ⟨15, by decide⟩)) = none := hfresh ⟨15, by decide⟩ le_rfl
    have h15 : (⟨15 - 0, by omega⟩ : Fin 16) = ⟨15, by decide⟩ := rfl
    rw [h15, hcur]
    dsimp only
    have hdrop : (List.finRange 16).drop 15 = [⟨15, by decide⟩] := by
      rw [drop_finRange_eq_cons (by omega), List.drop_eq_nil_of_le (by simp)]
    rw [show 15 - 0 = 15 from rfl, hdrop, List.foldl_cons, List.foldl_nil]
    congr 1; congr 1
    funext t'
    by_cases hteq : t' = ⟨15, by decide⟩
    · subst hteq; simp
    · rw [Function.update_of_ne hteq]
      exact hrow t' (by have := t'.isLt; have : t'.val ≠ 15 := fun h => hteq (Fin.ext h); omega)
  | rem + 1, hrem, row, d, hrow, hfresh => by
    unfold simChain
    have ht : 14 - rem < 16 := by omega
    rw [dif_pos ht]
    have hidx0 : (⟨15 - (rem + 1), by omega⟩ : Fin 16) = ⟨14 - rem, ht⟩ := Fin.ext (by dsimp; omega)
    have hcur : d (chainQuery (valC ξ k ⟨14 - rem, ht⟩)) = none :=
      hfresh ⟨14 - rem, ht⟩ (by dsimp; omega)
    rw [hidx0, hcur]
    dsimp only
    rw [show 15 - (rem + 1) = 14 - rem by omega,
      drop_finRange_eq_cons (by omega), List.foldl_cons]
    have hnext_val : (ξ.2.1 k ⟨14 - rem, ht⟩).setWidth 160 = valC ξ k ⟨15 - rem, by omega⟩ := by
      have hidx : (⟨15 - rem, by omega⟩ : Fin 16) = ⟨(14 - rem) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; rfl
    rw [hnext_val, show 14 - rem + 1 = 15 - rem by omega]
    refine simChain_of_good hG k rem (by omega) _ _ ?_ ?_
    · intro t' ht'
      by_cases hteq : t' = ⟨14 - rem, ht⟩
      · subst hteq; simp
      · rw [Function.update_of_ne hteq]
        exact hrow t' (by have : t'.val ≠ 14 - rem := fun h => hteq (Fin.ext h); omega)
    · intro t' ht'
      have hne : qC ξ k t' ≠ qC ξ k ⟨14 - rem, ht⟩ := fun h => by
        obtain ⟨_, hteq⟩ := hG.injVal _ _ _ _ (chainQuery_injective h)
        have := congrArg Fin.val hteq
        dsimp at this; omega
      change (d.cacheQuery (qC ξ k ⟨14 - rem, ht⟩) (ξ.2.1 k ⟨14 - rem, ht⟩)) (qC ξ k t') = none
      rw [cacheQuery_apply_ne _ _ hne]
      exact hfresh t' (by omega)

private theorem simKeygenChains_of_good {ξ : Rec} (hG : GoodRec ξ) :
    ∀ (rem : ℕ) (hrem : rem ≤ 32) (sk : Fin 32 → Fin 16 → BitVec 160)
      (tops : Fin 32 → BitVec 192) (d : Cache),
      (∀ k' : Fin 32, k'.val < 32 - rem → sk k' = valC ξ k' ∧ tops k' = topC ξ k') →
      (∀ (k' : Fin 32) (t' : Fin 16), 32 - rem ≤ k'.val → d (qC ξ k' t') = none) →
      simKeygenChains ξ.1 ξ.2.1 rem sk tops d =
        some (skOf ξ, topC ξ,
          (((List.finRange 32).drop (32 - rem)).flatMap
            fun k' => (List.finRange 16).map fun t' => (k', t')).foldl
            (fun (c : Cache) (p : Fin 32 × Fin 16) => c.cacheQuery (qC ξ p.1 p.2) (ξ.2.1 p.1 p.2)) d)
  | 0, _, sk, tops, d, hprev, _ => by
    unfold simKeygenChains
    rw [show 32 - 0 = 32 from rfl, List.drop_eq_nil_of_le (by simp), List.flatMap_nil, List.foldl_nil]
    congr 1; congr 1
    · funext k'; exact (hprev k' k'.isLt).1
    · congr 1; funext k'; exact (hprev k' k'.isLt).2
  | rem + 1, hrem, sk, tops, d, hprev, hfresh => by
    unfold simKeygenChains
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk]
    have hseed : ξ.1 ⟨31 - rem, hk⟩ = valC ξ ⟨31 - rem, hk⟩ ⟨0, by decide⟩ := rfl
    rw [hseed, simChain_of_good hG ⟨31 - rem, hk⟩ 15 le_rfl _ d (fun _ h => by omega)
      (fun t' _ => hfresh ⟨31 - rem, hk⟩ t' (by dsimp; omega))]
    simp only [Nat.sub_self, List.drop_zero]
    rw [show 32 - (rem + 1) = 31 - rem by omega,
      drop_finRange_eq_cons hk, List.flatMap_cons, List.foldl_append, List.foldl_map,
      show 31 - rem + 1 = 32 - rem by omega]
    refine simKeygenChains_of_good hG rem (by omega) _ _ _ ?_ ?_
    · intro k' hk'
      by_cases hkeq : k' = ⟨31 - rem, hk⟩
      · subst hkeq; simp
      · rw [Function.update_of_ne hkeq, Function.update_of_ne hkeq]
        exact hprev k' (by have : k'.val ≠ 31 - rem := fun h => hkeq (Fin.ext h); omega)
    · intro k' t' hk'
      have hfold_none : ∀ (l : List (Fin 16)) (c : Cache), c (qC ξ k' t') = none →
          (l.foldl (fun (c : Cache) (t : Fin 16) =>
            c.cacheQuery (qC ξ ⟨31 - rem, hk⟩ t) (ξ.2.1 ⟨31 - rem, hk⟩ t)) c) (qC ξ k' t') = none := by
        intro l
        induction l with
        | nil => intro c hc; exact hc
        | cons a l ih =>
          intro c hc
          rw [List.foldl_cons]
          apply ih
          have hne : qC ξ k' t' ≠ qC ξ ⟨31 - rem, hk⟩ a := fun h => by
            obtain ⟨hkeq, _⟩ := hG.injVal _ _ _ _ (chainQuery_injective h)
            have := congrArg Fin.val hkeq
            dsimp at this; omega
          rw [cacheQuery_apply_ne _ _ hne]
          exact hc
      exact hfold_none _ d (hfresh k' t' (by omega))

theorem E_run_schemeKeygen (g' : (PublicKey × (Fin 32 → Fin 16 → BitVec 160)) × Cache → ℝ≥0∞)
    (hg' : ∀ p, g' p ≤ 1) :
    E (run schemeKeygen ∅) g' ≤
      ∑ ξ : Rec, wRec * if GoodRec ξ then g' ((pkOf ξ, skOf ξ), kc ξ) else 1 := by
  let g0 : (BitVec 128 × (Fin 32 → Fin 16 → BitVec 160)) × Cache → ℝ≥0∞ := g'
  have hg0 : ∀ p, g0 p ≤ 1 := hg'
  change E (run schemeKeygen ∅) g0 ≤
    ∑ ξ : Rec, wRec * if GoodRec ξ then g0 ((pkOf ξ, skOf ξ), kc ξ) else 1
  unfold schemeKeygen
  rw [run_bind, E_bind]
  let F : ((Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192)) × Cache → ℝ≥0∞ :=
    fun p =>
      E (run (do
          let rh ← OptimalOTS.hash (packRoot p.1.2)
          pure (rh.setWidth 128, p.1.1)) p.2) g0
  have hF1 : ∀ p, F p ≤ 1 := fun p => E_le_one _ hg0
  have h1 := E_run_keygenChainsFrom_le F hF1 32 le_rfl (fun _ _ => 0) (fun _ => 0) ∅
  have hcardRec : wRec = (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
      ((Fintype.card OutTable : ℝ≥0∞)⁻¹ * (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹) := by
    unfold wRec
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
  calc E (run (keygenChainsFrom 32 (fun _ _ => 0) (fun _ => 0)) ∅) F
      ≤ ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
          ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
            match simKeygenChains seeds outs 32 (fun _ _ => 0) (fun _ => 0) ∅ with
            | some (sk', tops', d') => F ((sk', tops'), d')
            | none => 1 := h1
    _ ≤ ∑ seeds : SeedVec, (Fintype.card SeedVec : ℝ≥0∞)⁻¹ *
          ∑ outs : OutTable, (Fintype.card OutTable : ℝ≥0∞)⁻¹ *
            ∑ rh : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              if GoodRec (seeds, outs, rh) then
                g' ((pkOf (seeds, outs, rh), skOf (seeds, outs, rh)), kc (seeds, outs, rh))
              else 1 := by
        refine Finset.sum_le_sum fun seeds _ => mul_le_mul_right ?_ _
        refine Finset.sum_le_sum fun outs _ => mul_le_mul_right ?_ _
        by_cases hG : ∃ rh : BitVec hashBits, GoodRec (seeds, outs, rh)
        · obtain ⟨rh0, hG0⟩ := hG
          have hGall : ∀ rh : BitVec hashBits, GoodRec (seeds, outs, rh) := fun rh =>
            ⟨hG0.injVal, hG0.noTopColl, hG0.noTopVal⟩
          have hsim := simKeygenChains_of_good hG0 32 le_rfl (fun _ _ => 0) (fun _ => 0) ∅
            (fun _ h => by omega) (fun _ _ _ => rfl)
          simp only [Nat.sub_self, List.drop_zero] at hsim
          change simKeygenChains seeds outs 32 (fun _ _ => 0) (fun _ => 0) ∅ =
            some (skOf (seeds, outs, rh0), topC (seeds, outs, rh0), kcChains (seeds, outs, rh0)) at hsim
          rw [hsim]
          dsimp only [F]
          rw [run_bind, E_bind, run_hash_root]
          have hnone : kcChains (seeds, outs, rh0) (qR (seeds, outs, rh0)) = none := by
            rcases hq : kcChains (seeds, outs, rh0) (qR (seeds, outs, rh0)) with _ | w
            · rfl
            · exfalso
              rw [kcChains_eq_some_iff hG0] at hq
              obtain ⟨k, t, heq, _⟩ := hq
              exact chainQuery_ne_rootQuery _ _ heq.symm
          change E ((oracleImpl (Sum.inr (qR (seeds, outs, rh0)))).run (kcChains (seeds, outs, rh0))) _ ≤ _
          rw [oracleImpl_run_inr_none hnone, E_bind, E_uniform]
          refine Finset.sum_le_sum fun rh _ => mul_le_mul_right ?_ _
          rw [E_pure, run_pure, E_pure, if_pos (hGall rh)]
          rfl
        · push Not at hG
          have hle1 : (match simKeygenChains seeds outs 32 (fun _ _ => 0) (fun _ => 0) ∅ with
              | some (sk', tops', d') => F ((sk', tops'), d')
              | none => 1) ≤ 1 := by
            cases simKeygenChains seeds outs 32 (fun _ _ => 0) (fun _ => 0) ∅ with
            | none => exact le_rfl
            | some r => exact hF1 ((r.1, r.2.1), r.2.2)
          calc (match simKeygenChains seeds outs 32 (fun _ _ => 0) (fun _ => 0) ∅ with
                | some (sk', tops', d') => F ((sk', tops'), d')
                | none => 1)
              ≤ 1 := hle1
            _ = ∑ _rh : BitVec hashBits, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * 1 :=
                (sum_inv_card_mul_const 1).symm
            _ = _ := Finset.sum_congr rfl fun rh _ => by rw [if_neg (hG rh)]
    _ = ∑ ξ : Rec, wRec * if GoodRec ξ then g' ((pkOf ξ, skOf ξ), kc ξ) else 1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun seeds _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun outs _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rh _ => ?_
        rw [hcardRec]; ring

/-! ## Budget deduction for `schemeKeygen >>= k` -/

private theorem costAtMost_hash_bind_inv {n : ℕ} {α : Type} {x : BitVec n}
    {cont : BitVec hashBits → OracleComp Spec α} {B : ℕ}
    (hB : CostAtMost (OptimalOTS.hash x >>= cont) B) :
    blockCost n ≤ B ∧ ∀ w : BitVec hashBits, CostAtMost (cont w) (B - blockCost n) := by
  have h := (costAtMost_query_bind_iff (Sum.inr ⟨n, x⟩) cont B).1 hB
  exact h

private theorem costAtMost_chainBuildAux_bind {α : Type} (ξ : Rec) (k : Fin 32)
    (cont : (Fin 16 → BitVec 160) × BitVec 192 → OracleComp Spec α) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 15) (row : Fin 16 → BitVec 160) (B : ℕ),
      (∀ t' : Fin 16, t'.val < 15 - rem → row t' = valC ξ k t') →
      CostAtMost (chainBuildAux rem (valC ξ k ⟨15 - rem, by omega⟩) row >>= cont) B →
      rem + 1 ≤ B ∧ CostAtMost (cont (valC ξ k, topC ξ k)) (B - (rem + 1))
  | 0, _, row, B, hrow, hB => by
    unfold chainBuildAux at hB
    rw [bind_assoc] at hB
    have ⟨h1le, h1all⟩ := costAtMost_hash_bind_inv hB
    have hbc : blockCost 160 = 1 := by simp [blockCost, blockBits_eq]
    rw [hbc] at h1le h1all
    have h1 := h1all (ξ.2.1 k ⟨15, by decide⟩)
    rw [pure_bind] at h1
    have hrow' : Function.update row ⟨15, by omega⟩ (valC ξ k ⟨15, by decide⟩) = valC ξ k := by
      funext t'
      by_cases hteq : t' = ⟨15, by decide⟩
      · subst hteq; simp
      · rw [Function.update_of_ne hteq]
        exact hrow t' (by have := t'.isLt; have : t'.val ≠ 15 := fun h => hteq (Fin.ext h); omega)
    rw [hrow'] at h1
    exact ⟨h1le, h1⟩
  | rem + 1, hrem, row, B, hrow, hB => by
    unfold chainBuildAux at hB
    have ht : 14 - rem < 16 := by omega
    rw [dif_pos ht, bind_assoc] at hB
    have ⟨h1le, h1all⟩ := costAtMost_hash_bind_inv hB
    have hbc : blockCost 160 = 1 := by simp [blockCost, blockBits_eq]
    rw [hbc] at h1le h1all
    have h1 := h1all (ξ.2.1 k ⟨14 - rem, ht⟩)
    have hnext : (ξ.2.1 k ⟨14 - rem, ht⟩).setWidth 160 = valC ξ k ⟨15 - rem, by omega⟩ := by
      have hidx : (⟨15 - rem, by omega⟩ : Fin 16) = ⟨(14 - rem) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; rfl
    have hidx0 : (⟨15 - (rem + 1), by omega⟩ : Fin 16) = ⟨14 - rem, ht⟩ := Fin.ext (by dsimp; omega)
    rw [hnext, hidx0] at h1
    have ⟨hle, hrec⟩ := costAtMost_chainBuildAux_bind ξ k cont rem (by omega) _ (B - 1)
      (fun t' ht' => by
        by_cases hteq : t' = ⟨14 - rem, ht⟩
        · subst hteq; simp
        · rw [Function.update_of_ne hteq]
          exact hrow t' (by have : t'.val ≠ 14 - rem := fun h => hteq (Fin.ext h); omega))
      h1
    have hsub : B - 1 - (rem + 1) = B - (rem + 1 + 1) := by omega
    rw [hsub] at hrec
    exact ⟨by omega, hrec⟩

private theorem costAtMost_liftComp_bind_inv {α β : Type} [DecidableEq α] (pc : ProbComp α)
    (cont : α → OracleComp Spec β) (B : ℕ)
    (hB : CostAtMost (liftComp pc Spec >>= cont) B) :
    ∀ x, Pr[= x | pc] ≠ 0 → CostAtMost (cont x) B := by
  induction pc using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    simp only [liftComp_pure, pure_bind] at hB
    rw [probOutput_pure] at hx
    have hxa : x = a := by by_contra h; simp [h] at hx
    rwa [hxa]
  | query_bind t f ih =>
    intro x hx
    rw [liftComp_bind, bind_assoc] at hB
    have hq : liftComp (liftM (OracleSpec.query t) : ProbComp _) Spec =
        (liftM (Spec.query (.inl t)) : OracleComp Spec _) := by
      simp [liftComp]; rfl
    rw [hq, costAtMost_query_bind_iff] at hB
    have hqc : queryCost (.inl t) = 0 := rfl
    simp only [hqc, Nat.sub_zero] at hB
    rw [probOutput_bind_eq_tsum] at hx
    have hex : ∃ u, Pr[= x | f u] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      simp [hall]
    obtain ⟨u, hu⟩ := hex
    exact ih u (hB.2 u) x hu

private theorem costAtMost_keygenChainsFrom_bind {α : Type} (ξ : Rec)
    (cont : (Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192) → OracleComp Spec α) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 32) (sk : Fin 32 → Fin 16 → BitVec 160)
      (tops : Fin 32 → BitVec 192) (B : ℕ),
      (∀ k' : Fin 32, k'.val < 32 - rem → sk k' = valC ξ k' ∧ tops k' = topC ξ k') →
      CostAtMost (keygenChainsFrom rem sk tops >>= cont) B →
      16 * rem ≤ B ∧ CostAtMost (cont (skOf ξ, topC ξ)) (B - 16 * rem)
  | 0, _, sk, tops, B, hprev, hB => by
    unfold keygenChainsFrom at hB
    rw [pure_bind] at hB
    have hsk : sk = skOf ξ := funext fun k' => (hprev k' k'.isLt).1
    have htops : tops = topC ξ := funext fun k' => (hprev k' k'.isLt).2
    rw [hsk, htops] at hB
    simpa using hB
  | rem + 1, hrem, sk, tops, B, hprev, hB => by
    unfold keygenChainsFrom at hB
    have hk : 31 - rem < 32 := by omega
    rw [dif_pos hk, bind_assoc] at hB
    have hs : CostAtMost (do
        let r ← chainBuild (ξ.1 ⟨31 - rem, hk⟩)
        keygenChainsFrom rem (Function.update sk ⟨31 - rem, hk⟩ r.1)
          (Function.update tops ⟨31 - rem, hk⟩ r.2) >>= cont) B := by
      have hsup : Pr[= ξ.1 ⟨31 - rem, hk⟩ | ($ᵗ BitVec 160 : ProbComp (BitVec 160))] ≠ 0 := by
        rw [probOutput_uniformSample]
        exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
      have h1 := costAtMost_liftComp_bind_inv ($ᵗ BitVec 160 : ProbComp (BitVec 160)) _ B hB _ hsup
      simpa [bind_assoc] using h1
    have hseed : ξ.1 ⟨31 - rem, hk⟩ = valC ξ ⟨31 - rem, hk⟩ ⟨0, by decide⟩ := rfl
    rw [chainBuild, hseed] at hs
    have ⟨h16, hrest⟩ := costAtMost_chainBuildAux_bind ξ ⟨31 - rem, hk⟩
      (fun r => keygenChainsFrom rem (Function.update sk ⟨31 - rem, hk⟩ r.1)
        (Function.update tops ⟨31 - rem, hk⟩ r.2) >>= cont)
      15 le_rfl (fun _ => 0) B (fun _ h => by omega) hs
    have ⟨hle, hrec⟩ := costAtMost_keygenChainsFrom_bind ξ cont rem (by omega) _ _ (B - 16)
      (fun k' hk' => by
        by_cases hkeq : k' = ⟨31 - rem, hk⟩
        · subst hkeq; simp
        · rw [Function.update_of_ne hkeq, Function.update_of_ne hkeq]
          exact hprev k' (by have : k'.val ≠ 31 - rem := fun h => hkeq (Fin.ext h); omega))
      hrest
    have hsub : B - 16 - 16 * rem = B - 16 * (rem + 1) := by omega
    rw [hsub] at hrec
    exact ⟨by omega, hrec⟩

theorem costAtMost_schemeKeygen_bind {α : Type} (B : ℕ)
    (k : PublicKey × (Fin 32 → Fin 16 → BitVec 160) → OracleComp Spec α)
    (hB : CostAtMost (schemeKeygen >>= k) B) :
    524 ≤ B ∧ ∀ ξ : Rec, CostAtMost (k (pkOf ξ, skOf ξ)) (B - 524) := by
  let k0 : BitVec 128 × (Fin 32 → Fin 16 → BitVec 160) → OracleComp Spec α := k
  have hB0 : CostAtMost (schemeKeygen >>= k0) B := hB
  have hall : ∀ ξ : Rec, 524 ≤ B ∧ CostAtMost (k0 (pkOf ξ, skOf ξ)) (B - 524) := fun ξ => by
    unfold schemeKeygen at hB0
    rw [bind_assoc] at hB0
    have ⟨h512, hrest⟩ := costAtMost_keygenChainsFrom_bind ξ
      (fun p => (do
        let rh ← OptimalOTS.hash (packRoot p.2)
        pure (rh.setWidth 128, p.1)) >>= k0)
      32 le_rfl (fun _ _ => 0) (fun _ => 0) B (fun _ h => by omega) hB0
    simp only [Nat.reduceMul] at h512 hrest
    rw [bind_assoc] at hrest
    have ⟨h12, hallr⟩ := costAtMost_hash_bind_inv hrest
    have hbc : blockCost 6144 = 12 := by simp [blockCost, blockBits_eq]
    rw [hbc] at h12 hallr
    have hk' := hallr ξ.2.2
    rw [pure_bind] at hk'
    have hsub : B - 512 - 12 = B - 524 := by omega
    rw [hsub] at hk'
    exact ⟨by omega, hk'⟩
  have ξ0 : Rec := (fun _ => 0, fun _ _ => 0, 0)
  exact ⟨(hall ξ0).1, fun ξ => (hall ξ).2⟩

end Submissions.UpperRiscv
