import Submissions.UpperRiscvHint.Events

/-!
# Strong unforgeability

The experiment is cut at key generation, the adversary's choice, signing and the forgery.
Key generation is replaced by a uniform record (`keygen_le`); the adversary's first stage runs on
its own cache until it touches a record entry (`iub`); signing reads the signature off the
record (`Erun_sign`); the forgery stage runs with the unrevealed chain entries hidden, and an
accepted forgery then forces one of the three entries of `events`. Every probability is charged
to a potential of the adversary's cache (`master`), which gives `κA` per compression.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

set_option linter.constructorNameAsVariable false

/-! ## Preliminaries -/

theorem Erun_zero {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache) :
    Erun oa c (fun _ => 0) = 0 := by
  unfold Erun Ex
  simp

theorem exists_mem_support_run {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache) :
    ∃ z, z ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c) := by
  by_contra h
  have h1 : Erun oa c (fun _ => (1 : ℝ≥0∞)) = Erun oa c (fun _ => 0) :=
    Erun_congr_support oa c fun z hz => absurd ⟨z, hz⟩ h
  rw [Erun_one, Erun_zero] at h1
  exact one_ne_zero h1

theorem cnt_empty (n : ℕ) (P : BitVec n → V → Prop) : cnt n P ∅ = 0 :=
  cnt_eq_zero fun _ b h => by
    have h' : (none : Option V) = some b := h
    cases h'

attribute [local irreducible] cnt avg Erun

theorem costAtMost_prefix {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (k : α → OracleComp OptimalOTS.Spec β) :
    ∀ b : ℕ, OptimalOTS.CostAtMost (oa >>= k) b → OptimalOTS.CostAtMost oa b := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro b _
      trivial
  | query_bind t ou ih =>
      intro b h
      rw [bind_assoc] at h
      unfold OptimalOTS.CostAtMost at h ⊢
      rw [isQueryBound_query_bind_iff] at h ⊢
      exact ⟨h.1, fun u => ih u _ (h.2 u)⟩

theorem costAtMost_evalFin_inv {α : Type} (b : ℕ) :
    ∀ {n : ℕ} (f : Fin n → OracleComp OptimalOTS.Spec α),
      OptimalOTS.CostAtMost (evalFin f) b → ∀ i, OptimalOTS.CostAtMost (f i) b
  | 0, _, _, i => i.elim0
  | n + 1, f, h, i => by
      have h1 : evalFin f = f 0 >>= fun x => evalFin (fun i : Fin n => f i.succ) >>= fun xs =>
          pure (Fin.cons x xs) := rfl
      rw [h1] at h
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact costAtMost_prefix _ _ b h
      · obtain ⟨z, hz⟩ := exists_mem_support_run (f 0) ∅
        have h2 := costAtMost_of_bind_run _ _ b h ∅ z hz
        exact costAtMost_evalFin_inv b _ (costAtMost_prefix _ _ b h2) i'

theorem bc_word : OptimalOTS.blockCost wordBits = 1 := by decide

theorem bc_msg : OptimalOTS.blockCost 512 = 1 := by decide

theorem bc_roots : OptimalOTS.blockCost (numChains * OptimalOTS.hashBits) = 16 := by decide

theorem bc_word_cast : (OptimalOTS.blockCost wordBits : ℝ≥0∞) = 1 := by
  rw [bc_word, Nat.cast_one]

theorem bc_msg_cast : (OptimalOTS.blockCost 512 : ℝ≥0∞) = 1 := by
  rw [bc_msg, Nat.cast_one]

theorem rate_word (p : ℝ≥0∞) : p ≤ p * (OptimalOTS.blockCost wordBits : ℝ≥0∞) := by
  rw [bc_word_cast, mul_one]

theorem rate_msg (p : ℝ≥0∞) : p ≤ p * (OptimalOTS.blockCost 512 : ℝ≥0∞) := by
  rw [bc_msg_cast, mul_one]

/-! ## The experiment in stages -/

/-- The public key of a record's public-key answer. -/
abbrev pkOf (ρ : V) : OptimalOTS.PublicKey := ρ.truncate OptimalOTS.pkBits

/-- The indicator of a win. -/
def W : Bool × Cache → ℝ≥0∞ := fun z => if z.1 then 1 else 0

theorem W_eq (b : Bool) (e : Cache) : W (b, e) = if b = true then 1 else 0 := rfl

theorem W_le_one (z : Bool × Cache) : W z ≤ 1 := by
  unfold W
  split_ifs
  · exact le_refl _
  · exact zero_le

/-- The forgery and its verification. -/
def stageB (A : OptimalOTS.OracleAlgorithm.Adversary) (pk : OptimalOTS.PublicKey)
    (m₁ : OptimalOTS.Message) (st : A.State)
    (σ₁ : Option OptimalOTS.OracleAlgorithm.Signature) : OracleComp OptimalOTS.Spec Bool :=
  A.forge st σ₁ >>= fun p => wotsVerify pk p.1 p.2 >>= fun ok =>
    pure (ok && decide (σ₁.map (fun s => (m₁, s)) ≠ some (p.1, p.2)))

/-- Signing, the forgery and its verification. -/
def afterChoose (A : OptimalOTS.OracleAlgorithm.Adversary) (pk : OptimalOTS.PublicKey)
    (sk : Fin numChains → BitVec wordBits) (x : OptimalOTS.Message × A.State) :
    OracleComp OptimalOTS.Spec Bool :=
  wotsSign sk x.1 >>= fun σ₁ => stageB A pk x.1 x.2 σ₁

/-- Everything after key generation. -/
def afterKeygen (A : OptimalOTS.OracleAlgorithm.Adversary)
    (p : OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) :
    OracleComp OptimalOTS.Spec Bool :=
  A.choose p.1 >>= afterChoose A p.1 p.2

theorem experiment_eq (A : OptimalOTS.OracleAlgorithm.Adversary) :
    OptimalOTS.OracleAlgorithm.experiment wotsScheme A = wotsKeygen >>= afterKeygen A := rfl

/-- Any budget of the experiment pays for the first chain hash of key generation. -/
theorem one_le_budget (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ)
    (h : OptimalOTS.CostAtMost (wotsKeygen >>= afterKeygen A) B) : 1 ≤ B := by
  have h1 : OptimalOTS.CostAtMost wotsKeygen B := costAtMost_prefix _ _ B h
  have hk : wotsKeygen =
      evalFin (fun _ : Fin numChains => OptimalOTS.sampleBits wordBits) >>= fun sk =>
        evalFin (fun i : Fin numChains => chainFinish 15 (sk i)) >>= fun roots =>
          OptimalOTS.hash (packRoots roots) >>= fun pkHash =>
            pure (pkHash.truncate OptimalOTS.pkBits, sk) := rfl
  rw [hk] at h1
  obtain ⟨z, hz⟩ := exists_mem_support_run
    (evalFin (fun _ : Fin numChains => OptimalOTS.sampleBits wordBits)) ∅
  have h2 := costAtMost_of_bind_run _ _ B h1 ∅ z hz
  have h3 : OptimalOTS.CostAtMost (chainFinish 15 (z.1 i0)) B :=
    costAtMost_evalFin_inv B _ (costAtMost_prefix _ _ B h2) i0
  have h4 : chainFinish 15 (z.1 i0) =
      liftM (OptimalOTS.Spec.query (.inr ⟨wordBits, z.1 i0⟩)) >>= fun h =>
        chainFinish 14 (h.truncate wordBits) := rfl
  rw [h4] at h3
  unfold OptimalOTS.CostAtMost at h3
  rw [isQueryBound_query_bind_iff] at h3
  have h5 : OptimalOTS.blockCost wordBits ≤ B := h3.1
  rw [bc_word] at h5
  exact h5

/-! ## Constants -/

/-- The probability that a fresh answer lands on one of 512 chain positions. -/
def wS : ℝ≥0∞ := 512 * (1 / 2 ^ 160)

theorem c512 (x : ℝ≥0∞) : 512 * (x / 2 ^ 160) = wS * x := by
  unfold wS
  rw [div_eq_mul_inv, one_div]
  ring

theorem div_as_mul (x y : ℝ≥0∞) : x / y = y⁻¹ * x := by
  rw [div_eq_mul_inv, mul_comm]

theorem tsc_cancel :
    ((targetSumCount : ℝ≥0∞))⁻¹ * ((targetSumCount : ℝ≥0∞) / 2 ^ 128) = (2 ^ 128)⁻¹ := by
  rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel tsc_ne_zero tsc_ne_top, one_mul]

/-! ## Entry counts and their drift -/

/-- Number of chain-length entries. -/
def nW (d : Cache) : ℝ≥0∞ := (cnt wordBits (fun _ _ => True) d : ℝ≥0∞)

/-- Number of root-string entries. -/
def nR (d : Cache) : ℝ≥0∞ :=
  (cnt (numChains * OptimalOTS.hashBits) (fun _ _ => True) d : ℝ≥0∞)

/-- Number of message-and-nonce entries. -/
def nM (d : Cache) : ℝ≥0∞ := (cnt 512 (fun _ _ => True) d : ℝ≥0∞)

/-- Number of root-string entries whose answer truncates to the public key. -/
def nP (ρ : V) (d : Cache) : ℝ≥0∞ :=
  (cnt (numChains * OptimalOTS.hashBits)
    (fun _ b => b.truncate OptimalOTS.pkBits = ρ.truncate OptimalOTS.pkBits) d : ℝ≥0∞)

/-- Number of message-and-nonce entries with the target digit sum. -/
def nS (d : Cache) : ℝ≥0∞ := (cnt 512 SumP d : ℝ≥0∞)

theorem drift_nW : Drift nW 1 :=
  drift_cnt _ 1 1 (fun _ => avg_le_one fun _ => ind_le_one)
    (rate_word _)

theorem drift_nM : Drift nM 1 :=
  drift_cnt _ 1 1 (fun _ => avg_le_one fun _ => ind_le_one)
    (rate_msg _)

theorem drift_nR : Drift nR (16 : ℝ≥0∞)⁻¹ :=
  drift_cnt _ 1 _ (fun _ => avg_le_one fun _ => ind_le_one)
    (by rw [bc_roots, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by simp)])

theorem pk_rate :
    (1 : ℝ≥0∞) / 2 ^ 128 ≤ (2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹ *
      (OptimalOTS.blockCost (numChains * OptimalOTS.hashBits) : ℝ≥0∞) := by
  rw [bc_roots, Nat.cast_ofNat, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp),
    mul_one, one_div]

theorem drift_nP (ρ : V) : Drift (nP ρ) ((2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹) :=
  drift_cnt _ (1 / 2 ^ 128) _
    (fun _ => (avg_mono fun _ => ind_le_ind id).trans (avg_trunc_pk_eq _).le) pk_rate

theorem avg_SumP_le (u : BitVec 512) :
    avg V (fun a => if SumP u a then 1 else 0) ≤ (targetSumCount : ℝ≥0∞) / 2 ^ 128 := by
  refine le_trans (avg_mono fun a => ?_) avg_digitSum.le
  exact ind_le_ind id

theorem drift_nS : Drift nS ((targetSumCount : ℝ≥0∞) / 2 ^ 128) :=
  drift_cnt SumP ((targetSumCount : ℝ≥0∞) / 2 ^ 128) ((targetSumCount : ℝ≥0∞) / 2 ^ 128)
    avg_SumP_le (rate_msg _)

theorem avg_SprP_le (ξ : Rec) (y : BitVec wordBits) :
    avg V (fun a => if SprP ξ y a then 1 else 0) ≤ wS := by
  refine (avg_mono fun a => ?_).trans
    (avg_exists_le (fun (a : V) i j => a.truncate wordBits = Xn ξ i (j + 1)) (1 / 2 ^ 160)
      fun i j _ => (avg_mono fun a => ind_le_ind id).trans (avg_trunc_eq _).le)
  exact ind_le_ind fun ⟨i, j, hj, _, h⟩ => ⟨i, j, hj, h⟩

theorem drift_spr (ξ : Rec) : Drift (fun c => (cnt wordBits (SprP ξ) c : ℝ≥0∞)) wS :=
  drift_cnt _ wS wS (avg_SprP_le ξ) (rate_word _)

theorem drift_pkp (ξ : Rec) (ρ : V) :
    Drift (fun c => (cnt (numChains * OptimalOTS.hashBits) (PkP ξ ρ) c : ℝ≥0∞))
      ((2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹) :=
  drift_cnt _ (1 / 2 ^ 128) _
    (fun _ => (avg_mono fun _ => ind_le_ind And.right).trans (avg_trunc_pk_eq _).le) pk_rate

theorem drift_dc (m : OptimalOTS.Message) (o : Option (BitVec nonceBits × V)) :
    Drift (fun c => (cnt 512 (DCp m o) c : ℝ≥0∞)) (1 / 2 ^ 128) := by
  refine drift_cnt _ (1 / 2 ^ 128) _ (fun u => ?_) (rate_msg _)
  rcases o with _ | ⟨r, h⟩
  · refine le_trans (avg_mono fun a => ?_) (le_trans (avg_zero (T := V)).le zero_le)
    exact le_of_eq (if_neg fun h => h)
  · exact (avg_mono fun a => ind_le_ind
      fun (hh : u ≠ msgNonceInput m r ∧ ∀ i, extractDigit a i = extractDigit h i) =>
        (digits_eq hh.2).symm).trans (avg_split_eq (splitHashEquiv h).1).le

/-- The three event counts of `events`. -/
def EvPot (ξ : Rec) (ρ : V) (m : OptimalOTS.Message) (o : Option (BitVec nonceBits × V))
    (e : Cache) : ℝ≥0∞ :=
  (cnt wordBits (SprP ξ) e : ℝ≥0∞) +
    (cnt (numChains * OptimalOTS.hashBits) (PkP ξ ρ) e : ℝ≥0∞) +
      (cnt 512 (DCp m o) e : ℝ≥0∞)

/-- Drift of the event counts. -/
def κB : ℝ≥0∞ := wS + (2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹ + 1 / 2 ^ 128

theorem drift_EvPot (ξ : Rec) (ρ : V) (m : OptimalOTS.Message)
    (o : Option (BitVec nonceBits × V)) : Drift (EvPot ξ ρ m o) κB :=
  ((drift_spr ξ).add (drift_pkp ξ ρ)).add (drift_dc m o)

/-! ## The visible part of a record holds none of the three entries -/

theorem fVis_word {ξ : Rec} {ρ : V} {ℓ : Fin numChains → ℕ} {u : BitVec wordBits} {b : V}
    (h : fVis ξ ρ ℓ ⟨wordBits, u⟩ = some b) :
    ∃ i j, j < 16 ∧ u = Xn ξ i j ∧ b = An ξ i j := by
  rcases cacheOf_some h with ⟨i, j, hj, -, hq, hv⟩ | ⟨hq, -⟩
  · exact ⟨i, j, hj, qmk_inj hq, hv⟩
  · exact absurd (congrArg Sigma.fst hq) word_ne_roots

theorem cnt_spr_fVis {ξ : Rec} (hNC : NC ξ) (ρ : V) (ℓ : Fin numChains → ℕ) :
    cnt wordBits (SprP ξ) (fVis ξ ρ ℓ) = 0 := by
  refine cnt_eq_zero fun u b hb hP => ?_
  obtain ⟨i, j, hj, rfl, rfl⟩ := fVis_word hb
  obtain ⟨i', j', hj', hne, he⟩ := hP
  obtain ⟨rfl, hjj⟩ := hNC.eq (j := j + 1) (j' := j' + 1) (by omega) (by omega) he
  have hj2 : j = j' := by omega
  subst hj2
  exact hne rfl

theorem cnt_pkp_fVis (ξ : Rec) (ρ : V) (ℓ : Fin numChains → ℕ) :
    cnt (numChains * OptimalOTS.hashBits) (PkP ξ ρ) (fVis ξ ρ ℓ) = 0 := by
  refine cnt_eq_zero fun u b hb hP => ?_
  rcases cacheOf_some hb with ⟨i, j, hj, -, hq, -⟩ | ⟨hq, -⟩
  · exact absurd (congrArg Sigma.fst hq).symm word_ne_roots
  · exact hP.1 (qmk_inj hq)

theorem cnt_dc_fVis (ξ : Rec) (ρ : V) (ℓ : Fin numChains → ℕ) (P : BitVec 512 → V → Prop) :
    cnt 512 P (fVis ξ ρ ℓ) = 0 := by
  refine cnt_eq_zero fun u b hb _ => ?_
  rcases cacheOf_some hb with ⟨i, j, hj, -, hq, -⟩ | ⟨hq, -⟩
  · exact absurd (congrArg Sigma.fst hq) (show (512 : ℕ) ≠ wordBits by decide)
  · exact absurd (congrArg Sigma.fst hq)
      (show (512 : ℕ) ≠ numChains * OptimalOTS.hashBits by decide)

theorem EvPot_start (ξ : Rec) (ρ : V) (hNC : NC ξ) (m₁ : OptimalOTS.Message)
    (o : Option (BitVec nonceBits × V)) (d d₁ : Cache)
    (hag : ∀ q : OptimalOTS.Query, q.1 ≠ 512 → d₁ q = d q) :
    EvPot ξ ρ m₁ o (ext d₁ (fVis ξ ρ (lvl o))) ≤
      (cnt wordBits (SprP ξ) d : ℝ≥0∞) + nP ρ d + (cnt 512 (DCp m₁ o) d₁ : ℝ≥0∞) := by
  have h1 : cnt wordBits (SprP ξ) (ext d₁ (fVis ξ ρ (lvl o))) ≤ cnt wordBits (SprP ξ) d := by
    have h := cnt_ext_le (P := SprP ξ) d₁ (fVis ξ ρ (lvl o))
    rw [cnt_spr_fVis hNC, Nat.add_zero,
      cnt_congr fun u => hag ⟨wordBits, u⟩ (show wordBits ≠ 512 by decide)] at h
    exact h
  have h2 : cnt (numChains * OptimalOTS.hashBits) (PkP ξ ρ) (ext d₁ (fVis ξ ρ (lvl o))) ≤
      cnt (numChains * OptimalOTS.hashBits)
        (fun _ b => b.truncate OptimalOTS.pkBits = ρ.truncate OptimalOTS.pkBits) d := by
    have h := cnt_ext_le (P := PkP ξ ρ) d₁ (fVis ξ ρ (lvl o))
    rw [cnt_pkp_fVis, Nat.add_zero,
      cnt_congr fun u => hag ⟨numChains * OptimalOTS.hashBits, u⟩
        (show numChains * OptimalOTS.hashBits ≠ 512 by decide)] at h
    exact h.trans (cnt_mono d fun _ _ hP => hP.2)
  have h3 : cnt 512 (DCp m₁ o) (ext d₁ (fVis ξ ρ (lvl o))) ≤ cnt 512 (DCp m₁ o) d₁ := by
    have h := cnt_ext_le (P := DCp m₁ o) d₁ (fVis ξ ρ (lvl o))
    rw [cnt_dc_fVis, Nat.add_zero] at h
    exact h
  exact add_le_add (add_le_add (Nat.cast_le.mpr h1) (Nat.cast_le.mpr h2)) (Nat.cast_le.mpr h3)

/-! ## The forgery stage -/

/-- An accepted forgery that touches no hidden position leaves one of the three entries. -/
theorem stageB_event (A : OptimalOTS.OracleAlgorithm.Adversary) (ξ : Rec) (ρ : V)
    (m₁ : OptimalOTS.Message) (st : A.State) (o : Option (BitVec nonceBits × V)) (c₁ : Cache)
    (z : Bool × Cache)
    (hz : z ∈ support ((simulateQ OptimalOTS.oracleImpl
      (stageB A (pkOf ρ) m₁ st (sigOf ξ o))).run c₁))
    (hacc : z.1 = true)
    (ho : ∀ r h, o = some (r, h) →
      c₁ ⟨512, msgNonceInput m₁ r⟩ = some h ∧ digitSum h = targetSum)
    (hnh : ¬ HitPos z.2 ξ (lvl o)) : (1 : ℝ≥0∞) ≤ EvPot ξ ρ m₁ o z.2 := by
  unfold stageB at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_run_bind _ _ c₁ z).mp hz
  obtain ⟨y', hy', hz⟩ := (mem_support_run_bind _ _ y.2 z).mp hz
  have hz' := (mem_support_run_pure _ y'.2 z).mp hz
  subst hz'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  have hext := cacheExtends_of_mem_support _ c₁ y.2 y.1 hy
  have hev := events ξ ρ m₁ o y.1.1 y.1.2 y.2 y' hy' hacc.1
    (fun r h e => ⟨hext _ _ (ho r h e).1, (ho r h e).2⟩) hacc.2 hnh
  unfold EvPot
  exact_mod_cast hev

/-- The forgery stage on a record's cache: hide the unrevealed chain entries, and charge the
win to a hit of a hidden position or to the event counts. -/
theorem stageB_le (A : OptimalOTS.OracleAlgorithm.Adversary) (ξ : Rec) (ρ : V) (hNC : NC ξ)
    (m₁ : OptimalOTS.Message) (st : A.State) (o : Option (BitVec nonceBits × V)) (d₁ : Cache)
    (ho : ∀ r h, o = some (r, h) →
      d₁ ⟨512, msgNonceInput m₁ r⟩ = some h ∧ digitSum h = targetSum)
    (b' : ℕ) (hc : OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b') :
    Erun (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) (ext d₁ (fAll ξ ρ)) W ≤
      Erun (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) (ext d₁ (fVis ξ ρ (lvl o)))
          (fun z => if HitPos z.2 ξ (lvl o) then 1 else 0) +
        (EvPot ξ ρ m₁ o (ext d₁ (fVis ξ ρ (lvl o))) + κB * (b' : ℝ≥0∞)) := by
  have h1 : ext d₁ (fAll ξ ρ) = ext (ext d₁ (fVis ξ ρ (lvl o))) (fHid ξ (lvl o)) := by
    rw [ext_assoc, ← fAll_eq_ext hNC]
  rw [h1]
  refine (iub (fHid ξ (lvl o)) W W_le_one _ _).trans ?_
  refine le_trans (Erun_mono_support _ _
    (G' := fun z => (if HitPos z.2 ξ (lvl o) then 1 else 0) + EvPot ξ ρ m₁ o z.2)
    fun z hz => ?_) ?_
  · by_cases hH : Hits z.2 (fHid ξ (lvl o))
    · rw [if_pos hH, if_pos (hitPos_of_hits hH)]
      exact le_self_add
    · rw [if_neg hH]
      by_cases hP : HitPos z.2 ξ (lvl o)
      · rw [if_pos hP]
        exact (W_le_one _).trans le_self_add
      · rw [if_neg hP, zero_add, W_eq]
        by_cases hacc : z.1 = true
        · rw [if_pos hacc]
          exact stageB_event A ξ ρ m₁ st o _ z hz hacc
            (fun r h e => ⟨cacheExtends_ext _ _ _ _ (ho r h e).1, (ho r h e).2⟩) hP
        · rw [if_neg hacc]
          exact zero_le
  · exact (le_of_eq (Erun_add _ _ (fun z => if HitPos z.2 ξ (lvl o) then 1 else 0)
      (fun z => EvPot ξ ρ m₁ o z.2))).trans
      (add_le_add (le_refl _) (master_run (EvPot ξ ρ m₁ o) κB (drift_EvPot ξ ρ m₁ o) _ _ b' hc))

/-! ## Hits of a hidden position -/

theorem sigOf_mix (ξ ξ' : Rec) (o : Option (BitVec nonceBits × V)) :
    sigOf (mix (lvl o) ξ ξ') o = sigOf ξ o := by
  rcases o with _ | ⟨r, h⟩
  · rfl
  · have h1 : (fun i => Xn (mix (lvl (some (r, h))) ξ ξ') i (extractDigit h i)) =
        fun i => Xn ξ i (extractDigit h i) := by
      funext i
      rw [Xn_mix _ ξ ξ' i (extractDigit_lt h i).le]
      exact if_neg (Nat.lt_irrefl _)
    show some (encodeSig r _) = some (encodeSig r _)
    rw [h1]

/-- The forgery stage's chance to hit a hidden position, as a function of the record. -/
def VH (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (b' : ℕ) (o : Option (BitVec nonceBits × V)) (d₁ : Cache) (ξ : Rec) : ℝ≥0∞ :=
  if OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b' then
    Erun (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) (ext d₁ (fVis ξ ρ (lvl o)))
      (fun z => if HitPos z.2 ξ (lvl o) then 1 else 0)
  else 0

theorem hitPos_fun (e : Cache) (ℓ : Fin numChains → ℕ) (ξ ξ' : Rec) :
    (if HitPos e (mix ℓ ξ ξ') ℓ then (1 : ℝ≥0∞) else 0) = if HitPos e ξ' ℓ then 1 else 0 := by
  by_cases h : HitPos e ξ' ℓ
  · rw [if_pos h, if_pos ((HitPos_mix e ℓ ξ ξ').mpr h)]
  · rw [if_neg h, if_neg fun h' => h ((HitPos_mix e ℓ ξ ξ').mp h')]

/-- The hidden positions are independent of everything the forgery stage sees. -/
theorem avg_Vh_le (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (o : Option (BitVec nonceBits × V)) (d₁ : Cache) (b' : ℕ) :
    avg Rec (fun ξ => VH A ρ m₁ st b' o d₁ ξ) ≤ wS * (nW d₁ + 512) + wS * (b' : ℝ≥0∞) := by
  rw [avg_mix (lvl o)]
  refine avg_le_of_le fun ξ => ?_
  by_cases hc : OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b'
  · have h1 : ∀ ξ' : Rec, VH A ρ m₁ st b' o d₁ (mix (lvl o) ξ ξ') =
        Erun (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) (ext d₁ (fVis ξ ρ (lvl o)))
          (fun z => if HitPos z.2 ξ' (lvl o) then 1 else 0) := by
      intro ξ'
      unfold VH
      rw [sigOf_mix, fVis_mix _ (lvl_le o), if_pos hc]
      exact congrArg _ (funext fun z => hitPos_fun z.2 (lvl o) ξ ξ')
    refine (le_of_eq (avg_congr h1)).trans ?_
    refine (le_of_eq (Erun_avg _ _
      (fun (ξ' : Rec) (z : Bool × Cache) => if HitPos z.2 ξ' (lvl o) then (1 : ℝ≥0∞) else 0)).symm).trans ?_
    refine (Erun_mono _ _ fun z => (avg_hitPos_le z.2 (lvl o)).trans (le_of_eq (c512 _))).trans ?_
    refine (master_run (fun c => wS * nW c) (wS * 1) (drift_nW.const_mul wS) _ _ b' hc).trans ?_
    rw [mul_one]
    refine add_le_add (mul_le_mul' (le_refl _) ?_) (le_refl _)
    have h2 := (cnt_ext_le (P := fun _ _ => True) d₁ (fVis ξ ρ (lvl o))).trans
      (Nat.add_le_add_left (cnt_fVis_le ξ ρ (lvl o) _) _)
    unfold nW
    exact_mod_cast h2
  · have h1 : ∀ ξ' : Rec, VH A ρ m₁ st b' o d₁ (mix (lvl o) ξ ξ') = 0 := by
      intro ξ'
      unfold VH
      rw [sigOf_mix, if_neg hc]
    rw [avg_congr h1, avg_zero]
    exact zero_le

/-- The record's chain positions are uniform, so a fixed cache holds few landing entries. -/
theorem avg_SprC_le (d : Cache) :
    avg Rec (fun ξ => (cnt wordBits (SprP ξ) d : ℝ≥0∞)) ≤ nW d * wS := by
  refine avg_cnt_le (fun ξ => SprP ξ) (fun _ _ => True) wS d fun u b => ?_
  refine (avg_mono fun ξ => ?_).trans
    ((avg_exists_le (fun (ξ : Rec) i j => b.truncate wordBits = Xn ξ i (j + 1)) (1 / 2 ^ 160)
      fun i j _ => ?_).trans (le_of_eq (if_pos trivial).symm))
  · exact ind_le_ind fun ⟨i, j, hj, _, h⟩ => ⟨i, j, hj, h⟩
  · refine (avg_mono fun ξ => ind_le_ind id).trans (le_of_eq
      ((avg_Xn i (j + 1) (fun x => if b.truncate wordBits = x then 1 else 0)).trans ?_))
    rw [avg_point', cardW]

/-! ## After signing -/

/-- The forgery stage's win on a record's cache, guarded by its budget. -/
def QB (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (b' : ℕ) (ξ : Rec) (o : Option (BitVec nonceBits × V)) (d₁ : Cache) : ℝ≥0∞ :=
  if NC ξ then
    (if OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b' then
      Erun (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) (ext d₁ (fAll ξ ρ)) W
    else 0)
  else 0

theorem QB_le_one (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (b' : ℕ) (ξ : Rec) (o : Option (BitVec nonceBits × V)) (d₁ : Cache) :
    QB A ρ m₁ st b' ξ o d₁ ≤ 1 := by
  unfold QB
  by_cases h : NC ξ
  · rw [if_pos h]
    by_cases hc : OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b'
    · rw [if_pos hc]
      exact Erun_le_of_le _ _ W_le_one
    · rw [if_neg hc]
      exact zero_le
  · rw [if_neg h]
    exact zero_le

/-- What the forgery stage costs beyond the digest collisions. -/
def CB (ρ : V) (d : Cache) (b' : ℕ) : ℝ≥0∞ :=
  wS * (nW d + 512) + wS * (b' : ℝ≥0∞) + nW d * wS + nP ρ d + κB * (b' : ℝ≥0∞)

/-- The forgery stage, averaged over the record, for a fixed signing outcome. -/
theorem leaf_le (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (d : Cache) (b' : ℕ) (o : Option (BitVec nonceBits × V)) (d₁ : Cache)
    (hag : ∀ q : OptimalOTS.Query, q.1 ≠ 512 → d₁ q = d q)
    (ho : ∀ r h, o = some (r, h) →
      d₁ ⟨512, msgNonceInput m₁ r⟩ = some h ∧ digitSum h = targetSum) :
    avg Rec (fun ξ => QB A ρ m₁ st b' ξ o d₁) ≤
      (cnt 512 (DCp m₁ o) d₁ : ℝ≥0∞) + CB ρ d b' := by
  have hpt : ∀ ξ : Rec, QB A ρ m₁ st b' ξ o d₁ ≤ VH A ρ m₁ st b' o d₁ ξ +
      ((cnt wordBits (SprP ξ) d : ℝ≥0∞) +
        (nP ρ d + (cnt 512 (DCp m₁ o) d₁ : ℝ≥0∞) + κB * (b' : ℝ≥0∞))) := by
    intro ξ
    unfold QB VH
    by_cases hNC : NC ξ
    · rw [if_pos hNC]
      by_cases hc : OptimalOTS.CostAtMost (stageB A (pkOf ρ) m₁ st (sigOf ξ o)) b'
      · rw [if_pos hc, if_pos hc]
        refine (stageB_le A ξ ρ hNC m₁ st o d₁ ho b' hc).trans (add_le_add (le_refl _) ?_)
        refine (add_le_add (EvPot_start ξ ρ hNC m₁ o d d₁ hag) (le_refl _)).trans (le_of_eq ?_)
        ring
      · rw [if_neg hc, if_neg hc]
        exact zero_le
    · rw [if_neg hNC]
      exact zero_le
  have hnW : nW d₁ = nW d := by
    unfold nW
    rw [cnt_congr fun u => hag ⟨wordBits, u⟩ (show wordBits ≠ 512 by decide)]
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add_const]
  refine (add_le_add (avg_Vh_le A ρ m₁ st o d₁ b')
    (add_le_add (avg_SprC_le d) (le_refl _))).trans (le_of_eq ?_)
  rw [hnW]
  unfold CB
  ring

/-- One starting nonce of the search. -/
theorem r0_le (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (b' : ℕ) (d : Cache) (r₀ : BitVec nonceBits) :
    Erun (findDigest m₁ r₀ maxSignAttempts) d
        (fun z => avg Rec (fun ξ => QB A ρ m₁ st b' ξ z.1 z.2)) ≤
      (if AllFresh m₁ r₀ maxSignAttempts d then 0 else 1) +
        ((targetSumCount : ℝ≥0∞)⁻¹ * nS d + CB ρ d b') := by
  by_cases hf : AllFresh m₁ r₀ maxSignAttempts d
  · rw [if_pos hf, zero_add]
    refine le_trans (Erun_mono_support _ _
      (G' := fun z => (cnt 512 (DCp m₁ z.1) z.2 : ℝ≥0∞) + CB ρ d b') fun z hz => ?_) ?_
    · obtain ⟨hag, ho⟩ := findDigest_support m₁ r₀ _ d z hz
      exact leaf_le A ρ m₁ st d b' z.1 z.2 hag ho
    · refine (Erun_add_const_le _ _ _ _).trans (add_le_add ?_ (le_refl _))
      exact (Erun_findDigest_DC m₁ r₀ _ d (le_refl _) hf).trans (le_of_eq (div_as_mul _ _))
  · rw [if_neg hf]
    exact (Erun_le_of_le _ _ fun z => avg_le_one fun ξ => QB_le_one A ρ m₁ st b' ξ z.1 z.2).trans
      le_self_add

theorem notFresh_le (m : OptimalOTS.Message) (d : Cache) :
    avg (BitVec nonceBits) (fun r₀ => if AllFresh m r₀ maxSignAttempts d then 0 else 1) ≤
      (maxSignAttempts : ℝ≥0∞) * ((2 ^ 256)⁻¹ * nM d) :=
  (avg_not_allFresh m _ d).trans (le_of_eq (congrArg _ (div_as_mul _ _)))

theorem hitsAll_le (d : Cache) (ρ : V) :
    avg Rec (fun ξ => if Hits d (fAll ξ ρ) then 1 else 0) ≤ wS * nW d + (2 ^ 256)⁻¹ * nR d :=
  (avg_hitsAll_le d ρ).trans (le_of_eq (congrArg₂ _ (c512 _) (div_as_mul _ _)))

/-- Signing and the forgery stage, averaged over the record. -/
theorem sumS_le (A : OptimalOTS.OracleAlgorithm.Adversary) (ρ : V) (m₁ : OptimalOTS.Message)
    (st : A.State) (b' : ℕ) (d : Cache) :
    avg Rec (fun ξ => avg (BitVec nonceBits) (fun r₀ =>
        Erun (findDigest m₁ r₀ maxSignAttempts) d (fun z => QB A ρ m₁ st b' ξ z.1 z.2))) ≤
      (maxSignAttempts : ℝ≥0∞) * ((2 ^ 256)⁻¹ * nM d) +
        ((targetSumCount : ℝ≥0∞)⁻¹ * nS d + CB ρ d b') := by
  have e := avg_comm (fun (ξ : Rec) (r₀ : BitVec nonceBits) =>
    Erun (findDigest m₁ r₀ maxSignAttempts) d (fun z => QB A ρ m₁ st b' ξ z.1 z.2))
  rw [e]
  have hpt : ∀ r₀ : BitVec nonceBits,
      avg Rec (fun ξ => Erun (findDigest m₁ r₀ maxSignAttempts) d
        (fun z => QB A ρ m₁ st b' ξ z.1 z.2)) ≤
      (if AllFresh m₁ r₀ maxSignAttempts d then 0 else 1) +
        ((targetSumCount : ℝ≥0∞)⁻¹ * nS d + CB ρ d b') := fun r₀ =>
    (le_of_eq (Erun_avg _ _ (fun (ξ : Rec) (z : Option (BitVec nonceBits × V) × Cache) =>
      QB A ρ m₁ st b' ξ z.1 z.2)).symm).trans (r0_le A ρ m₁ st b' d r₀)
  refine (avg_mono hpt).trans ?_
  rw [avg_add_const]
  exact add_le_add (notFresh_le m₁ d) (le_refl _)

/-! ## The potential of the first stage -/

/-- The potential of the adversary's cache before signing. -/
def ΦA (ρ : V) (c : Cache) : ℝ≥0∞ :=
  3 * (wS * nW c) + (2 ^ 256)⁻¹ * nR c + nP ρ c + (targetSumCount : ℝ≥0∞)⁻¹ * nS c +
    (maxSignAttempts : ℝ≥0∞) * (2 ^ 256)⁻¹ * nM c + wS * 512

/-- The advantage per compression. -/
def κA : ℝ≥0∞ :=
  3 * (wS * 1) + (2 ^ 256)⁻¹ * (16 : ℝ≥0∞)⁻¹ + (2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹ +
    (targetSumCount : ℝ≥0∞)⁻¹ * ((targetSumCount : ℝ≥0∞) / 2 ^ 128) +
    (maxSignAttempts : ℝ≥0∞) * (2 ^ 256)⁻¹ * 1 + 0

theorem drift_ΦA (ρ : V) : Drift (ΦA ρ) κA :=
  ((((((drift_nW.const_mul wS).const_mul 3).add (drift_nR.const_mul ((2 ^ 256)⁻¹))).add
    (drift_nP ρ)).add (drift_nS.const_mul ((targetSumCount : ℝ≥0∞)⁻¹))).add
      (drift_nM.const_mul ((maxSignAttempts : ℝ≥0∞) * (2 ^ 256)⁻¹))).add (Drift.const (wS * 512))

theorem ΦA_empty (ρ : V) : ΦA ρ ∅ = wS * 512 := by
  unfold ΦA nW nR nP nS nM
  simp only [cnt_empty, Nat.cast_zero, mul_zero, add_zero, zero_add]

theorem κ_le : wS + κB ≤ κA := by
  unfold κA κB
  rw [tsc_cancel, one_div]
  calc wS + (wS + (2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹ + (2 ^ 128)⁻¹)
      ≤ wS + (wS + (2 ^ 128)⁻¹ * (16 : ℝ≥0∞)⁻¹ + (2 ^ 128)⁻¹) +
          (wS + (2 ^ 256)⁻¹ * (16 : ℝ≥0∞)⁻¹ + (maxSignAttempts : ℝ≥0∞) * (2 ^ 256)⁻¹) :=
        le_self_add
    _ = _ := by ring

/-! ## The first stage -/

/-- The record is collision-free and leaves the experiment within its budget. -/
def condA (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V) (ξ : Rec) : Prop :=
  NC ξ ∧ OptimalOTS.CostAtMost (afterKeygen A (pkOf ρ, skOf ξ)) B

/-- After the first stage, for one record. -/
def HAt (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V) (ξ : Rec)
    (z : (OptimalOTS.Message × A.State) × Cache) : ℝ≥0∞ :=
  if condA A B ρ ξ then
    (if Hits z.2 (fAll ξ ρ) then 1
      else Erun (afterChoose A (pkOf ρ) (skOf ξ) z.1) (ext z.2 (fAll ξ ρ)) W)
  else 0

/-- After the first stage, averaged over the record. -/
def HA (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V)
    (z : (OptimalOTS.Message × A.State) × Cache) : ℝ≥0∞ :=
  avg Rec (fun ξ => HAt A B ρ ξ z)

/-- The experiment after key generation on a record's cache, guarded by its budget. -/
def TA (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V) (ξ : Rec) : ℝ≥0∞ :=
  if OptimalOTS.CostAtMost (afterKeygen A (pkOf ρ, skOf ξ)) B then
    Erun (afterKeygen A (pkOf ρ, skOf ξ)) (fAll ξ ρ) W
  else 0

theorem leafA_le (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V)
    (x : OptimalOTS.Message × A.State) (d : Cache) (b' : ℕ)
    (hc : ∀ ξ, condA A B ρ ξ → OptimalOTS.CostAtMost (afterChoose A (pkOf ρ) (skOf ξ) x) b') :
    HA A B ρ (x, d) ≤ ΦA ρ d + κA * (b' : ℝ≥0∞) := by
  obtain ⟨m₁, st⟩ := x
  show avg Rec (fun ξ => HAt A B ρ ξ ((m₁, st), d)) ≤ _
  have hpt : ∀ ξ : Rec, HAt A B ρ ξ ((m₁, st), d) ≤
      (if Hits d (fAll ξ ρ) then 1 else 0) + avg (BitVec nonceBits) (fun r₀ =>
        Erun (findDigest m₁ r₀ maxSignAttempts) d (fun z => QB A ρ m₁ st b' ξ z.1 z.2)) := by
    intro ξ
    show (if condA A B ρ ξ then
      (if Hits d (fAll ξ ρ) then 1
        else Erun (afterChoose A (pkOf ρ) (skOf ξ) (m₁, st)) (ext d (fAll ξ ρ)) W)
      else 0) ≤ _
    by_cases hcd : condA A B ρ ξ
    · rw [if_pos hcd]
      by_cases hH : Hits d (fAll ξ ρ)
      · rw [if_pos hH, if_pos hH]
        exact le_self_add
      · rw [if_neg hH, if_neg hH, zero_add]
        have h1 : afterChoose A (pkOf ρ) (skOf ξ) (m₁, st) =
            wotsSign (skOf ξ) m₁ >>= fun σ₁ => stageB A (pkOf ρ) m₁ st σ₁ := rfl
        have hcost := hc ξ hcd
        rw [h1] at hcost ⊢
        rw [Erun_bind_guard _ _ _ _ b' hcost, Erun_sign ξ ρ hcd.1 d hH]
        refine le_of_eq (avg_congr fun r₀ => Erun_congr_support _ _ fun z _ => ?_)
        show _ = QB A ρ m₁ st b' ξ z.1 z.2
        unfold QB
        exact (if_pos hcd.1).symm
    · rw [if_neg hcd]
      exact zero_le
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  refine (add_le_add (hitsAll_le d ρ) (sumS_le A ρ m₁ st b' d)).trans ?_
  calc wS * nW d + (2 ^ 256)⁻¹ * nR d +
        ((maxSignAttempts : ℝ≥0∞) * ((2 ^ 256)⁻¹ * nM d) +
          ((targetSumCount : ℝ≥0∞)⁻¹ * nS d + CB ρ d b'))
      = ΦA ρ d + (wS + κB) * (b' : ℝ≥0∞) := by
        unfold ΦA CB
        ring
    _ ≤ ΦA ρ d + κA * (b' : ℝ≥0∞) := add_le_add (le_refl _) (mul_le_mul' κ_le (le_refl _))

theorem termA_le (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V) (ξ : Rec) :
    (if NC ξ then TA A B ρ ξ else 0) ≤ Erun (A.choose (pkOf ρ)) ∅ (HAt A B ρ ξ) := by
  by_cases hc : condA A B ρ ξ
  · rw [if_pos hc.1]
    unfold TA
    rw [if_pos hc.2]
    have h1 : afterKeygen A (pkOf ρ, skOf ξ) =
        A.choose (pkOf ρ) >>= afterChoose A (pkOf ρ) (skOf ξ) := rfl
    rw [h1, Erun_bind]
    have h2 := iub (fAll ξ ρ)
      (fun p : (OptimalOTS.Message × A.State) × Cache =>
        Erun (afterChoose A (pkOf ρ) (skOf ξ) p.1) p.2 W)
      (fun p => Erun_le_of_le _ _ W_le_one) (A.choose (pkOf ρ)) ∅
    rw [ext_empty] at h2
    refine h2.trans (le_of_eq (Erun_congr_support _ _ fun z _ => ?_))
    show _ = HAt A B ρ ξ z
    unfold HAt
    exact (if_pos hc).symm
  · have h0 : (if NC ξ then TA A B ρ ξ else 0) = 0 := by
      by_cases hNC : NC ξ
      · rw [if_pos hNC]
        unfold TA
        rw [if_neg fun h => hc ⟨hNC, h⟩]
      · rw [if_neg hNC]
    rw [h0]
    exact zero_le

/-- The experiment after key generation, averaged over the record. -/
theorem stageA_le (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ) (ρ : V) :
    avg Rec (fun ξ => if NC ξ then TA A B ρ ξ else 0) ≤ ΦA ρ ∅ + κA * (B : ℝ≥0∞) := by
  by_cases hJ : ∃ ξ, condA A B ρ ξ
  · obtain ⟨ξ₀, h₀⟩ := hJ
    have : Nonempty {ξ // condA A B ρ ξ} := ⟨⟨ξ₀, h₀⟩⟩
    refine (avg_mono fun ξ => termA_le A B ρ ξ).trans ?_
    refine (le_of_eq (Erun_avg (A.choose (pkOf ρ)) ∅ (HAt A B ρ)).symm).trans ?_
    exact master (J := {ξ // condA A B ρ ξ}) (ΦA ρ) κA (drift_ΦA ρ)
      (fun j x => afterChoose A (pkOf ρ) (skOf j.1) x) (HA A B ρ)
      (fun x d b' hc => leafA_le A B ρ x d b' fun ξ hξ => hc ⟨ξ, hξ⟩)
      (A.choose (pkOf ρ)) ∅ B (fun j => j.2.2)
  · have h0 : ∀ ξ : Rec, (if NC ξ then TA A B ρ ξ else 0) = 0 := by
      intro ξ
      by_cases hNC : NC ξ
      · rw [if_pos hNC]
        unfold TA
        rw [if_neg fun hc => hJ ⟨ξ, hNC, hc⟩]
      · rw [if_neg hNC]
    rw [avg_congr h0, avg_zero]
    exact zero_le

/-! ## Key generation -/

/-- Everything after key generation, guarded by its budget. -/
def GA (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ)
    (z : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache) : ℝ≥0∞ :=
  if OptimalOTS.CostAtMost (afterKeygen A z.1) B then Erun (afterKeygen A z.1) z.2 W else 0

theorem GA_mk (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ)
    (p : OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) (c : Cache) :
    GA A B (p, c) =
      if OptimalOTS.CostAtMost (afterKeygen A p) B then Erun (afterKeygen A p) c W else 0 := rfl

theorem GA_le_one (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ)
    (z : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache) : GA A B z ≤ 1 := by
  unfold GA
  by_cases h : OptimalOTS.CostAtMost (afterKeygen A z.1) B
  · rw [if_pos h]
    exact Erun_le_of_le _ _ W_le_one
  · rw [if_neg h]
    exact zero_le

theorem main_le (A : OptimalOTS.OracleAlgorithm.Adversary) (B : ℕ)
    (hB : OptimalOTS.CostAtMost (wotsKeygen >>= afterKeygen A) B) :
    Erun (wotsKeygen >>= afterKeygen A) ∅ W ≤
      295936 / 2 ^ 160 + (wS * 512 + κA * (B : ℝ≥0∞)) := by
  rw [Erun_bind_guard _ _ _ _ B hB]
  refine (keygen_le (GA A B) (GA_le_one A B)).trans ?_
  have hpt : ∀ (ξ : Rec) (ρ : V),
      (if NC ξ then GA A B ((ρ.truncate OptimalOTS.pkBits, skOf ξ), fAll ξ ρ) else 1) ≤
        (if NC ξ then 0 else 1) + (if NC ξ then TA A B ρ ξ else 0) := by
    intro ξ ρ
    by_cases h : NC ξ
    · rw [if_pos h, if_pos h, if_pos h, zero_add]
      show GA A B ((pkOf ρ, skOf ξ), fAll ξ ρ) ≤ TA A B ρ ξ
      rw [GA_mk]
      unfold TA
      exact le_refl _
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  refine (avg_mono fun ξ => avg_mono fun ρ => hpt ξ ρ).trans ?_
  have e1 : ∀ ξ : Rec,
      avg V (fun ρ => (if NC ξ then (0 : ℝ≥0∞) else 1) + (if NC ξ then TA A B ρ ξ else 0)) =
        (if NC ξ then 0 else 1) + avg V (fun ρ => if NC ξ then TA A B ρ ξ else 0) :=
    fun ξ => avg_const_add _ _
  refine (le_of_eq (avg_congr e1)).trans ?_
  rw [avg_add]
  have e2 := avg_comm (fun (ξ : Rec) (ρ : V) => if NC ξ then TA A B ρ ξ else 0)
  rw [e2]
  refine add_le_add avg_not_NC (avg_le_of_le fun ρ => ?_)
  refine (stageA_le A B ρ).trans (le_of_eq ?_)
  rw [ΦA_empty]

/-! ## The numbers -/

/-- The unit of the final comparison. -/
def uu : ℝ≥0∞ := (2 ^ 260)⁻¹

theorem two_pow_ne_zero' (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ 0 := by positivity

theorem two_pow_ne_top' (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ ⊤ := by simp

theorem uu_ne_zero : uu ≠ 0 := ENNReal.inv_ne_zero.mpr (two_pow_ne_top' 260)

theorem uu_ne_top : uu ≠ ⊤ := ENNReal.inv_ne_top.mpr (two_pow_ne_zero' 260)

theorem inv_mul_inv_pow (a b c : ℕ) (h : a + b = c) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ * (2 ^ b)⁻¹ = (2 ^ c)⁻¹ := by
  rw [← h, pow_add, ENNReal.mul_inv (Or.inl (two_pow_ne_zero' a)) (Or.inl (two_pow_ne_top' a))]

theorem inv2 (a b : ℕ) (h : a + b = 260) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ = ((2 ^ b : ℕ) : ℝ≥0∞) * uu := by
  have h1 : ((2 : ℝ≥0∞) ^ b) * ((2 ^ a)⁻¹ * (2 ^ b)⁻¹) = (2 ^ a)⁻¹ := by
    rw [mul_left_comm, ENNReal.mul_inv_cancel (two_pow_ne_zero' b) (two_pow_ne_top' b), mul_one]
  unfold uu
  rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_mul_inv_pow a b 260 h, h1]

theorem wS_eq : wS = ((512 * 2 ^ 100 : ℕ) : ℝ≥0∞) * uu := by
  unfold wS
  rw [one_div, inv2 160 100 rfl]
  push_cast
  ring

/-- `κA` in units of `2 ^ -260`. -/
def nκ : ℕ := 1536 * 2 ^ 100 + 1 + 2 ^ 128 + 2 ^ 132 + 6400000

theorem κA_eq : κA = (nκ : ℝ≥0∞) * uu := by
  have h16 : (16 : ℝ≥0∞)⁻¹ = (2 ^ 4)⁻¹ := by norm_num
  unfold κA
  rw [tsc_cancel, h16, inv_mul_inv_pow 256 4 260 rfl, inv_mul_inv_pow 128 4 132 rfl, wS_eq,
    inv2 260 0 rfl, inv2 132 128 rfl, inv2 128 132 rfl, inv2 256 4 rfl]
  unfold nκ maxSignAttempts
  push_cast
  ring

theorem numeric (B : ℕ) (hB : 1 ≤ B) :
    295936 / 2 ^ 160 + (wS * 512 + κA * (B : ℝ≥0∞)) <
      (B : ℝ≥0∞) / 2 ^ OptimalOTS.securityBits := by
  have hL : (295936 : ℝ≥0∞) / 2 ^ 160 + (wS * 512 + κA * (B : ℝ≥0∞)) =
      ((558080 * 2 ^ 100 + nκ * B : ℕ) : ℝ≥0∞) * uu := by
    rw [κA_eq, wS_eq, div_eq_mul_inv, inv2 160 100 rfl]
    push_cast
    ring
  have hR : (B : ℝ≥0∞) / 2 ^ OptimalOTS.securityBits = ((B * 2 ^ 133 : ℕ) : ℝ≥0∞) * uu := by
    show (B : ℝ≥0∞) / 2 ^ 127 = _
    rw [div_eq_mul_inv, inv2 127 133 rfl]
    push_cast
    ring
  rw [hL, hR]
  refine ENNReal.mul_lt_mul_left uu_ne_zero uu_ne_top (Nat.cast_lt.mpr ?_)
  unfold nκ
  omega

/-! ## Security -/

/-- Target-Sum WOTS is strongly unforgeable at the competition's level. -/
theorem wotsScheme_secure : wotsScheme.Secure := by
  intro A B hB
  rw [experiment_eq] at hB ⊢
  rw [probTrue_eq_Erun]
  exact lt_of_le_of_lt (main_le A B hB) (numeric B (one_le_budget A B hB))

end Submissions.UpperRiscvHint
