import Submissions.UpperRiscvHint.Master
import Submissions.UpperRiscvHint.Bits

/-!
# The key-generation record

A record `ξ : Fin 32 × Fin 17 → V` holds, for every chain `i`, a seed `ξ (i, 0)` and the sixteen
oracle answers `ξ (i, j + 1)` along the chain. The chain positions are the truncations
`Xn ξ i j`, `j ≤ 16`. This file collects the averaging facts over records and the caches built
from one: all entries, and the split into entries below and at or above a level vector.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

/-! ## Averages over coordinates -/

theorem avg_coord {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T] (i : ι)
    (F : T → ℝ≥0∞) : avg (ι → T) (fun f => F (f i)) = avg T F := by
  have h := avg_equiv (Equiv.funSplitAt i T) (fun p : T × ({j // j ≠ i} → T) => F p.1)
  rw [avg_prod] at h
  simp only [avg_const] at h
  exact h

theorem avg_coord₂ {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T] (i i' : ι)
    (h : i ≠ i') (F : T → T → ℝ≥0∞) :
    avg (ι → T) (fun f => F (f i) (f i')) = avg T (fun y => avg T (fun x => F x y)) := by
  have h1 := avg_equiv (Equiv.funSplitAt i' T)
    (fun p : T × ({j // j ≠ i'} → T) => F (p.2 ⟨i, h⟩) p.1)
  rw [avg_prod] at h1
  refine h1.trans ?_
  congr 1
  funext y
  exact avg_coord (⟨i, h⟩ : {j // j ≠ i'}) (fun x => F x y)

theorem avg_point {T : Type} [Fintype T] [DecidableEq T] (t : T) :
    avg T (fun w => if w = t then 1 else 0) = 1 / (Fintype.card T : ℝ≥0∞) := by
  unfold avg
  rw [Finset.sum_ite_eq' Finset.univ t]
  simp

theorem avg_point' {T : Type} [Fintype T] [DecidableEq T] (t : T) :
    avg T (fun w => if t = w then 1 else 0) = 1 / (Fintype.card T : ℝ≥0∞) := by
  unfold avg
  rw [Finset.sum_ite_eq Finset.univ t]
  simp

/-! ## Truncations of a uniform answer are uniform -/

/-- Split an answer into its low `k` bits and the rest. -/
def truncEquiv (k r : ℕ) (h : r + k = OptimalOTS.hashBits) : V ≃ BitVec k × BitVec r where
  toFun a := (a.truncate k, a.extractLsb' k r)
  invFun p := (p.2 ++ p.1).cast h
  left_inv a := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases hlt : b < k
    · simp [hlt]
    · have h2 : b - k < r := by omega
      have h3 : k + (b - k) = b := by omega
      simp [hlt, h2, h3]
  right_inv p := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast,
        BitVec.getLsbD_append]
      simp [hb]
    · apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      have : ¬ (k + b < k) := by omega
      simp [hb, this]

theorem avg_trunc (k r : ℕ) (h : r + k = OptimalOTS.hashBits) (F : BitVec k → ℝ≥0∞) :
    avg V (fun a => F (a.truncate k)) = avg (BitVec k) F := by
  have h1 := avg_equiv (truncEquiv k r h) (fun p : BitVec k × BitVec r => F p.1)
  rw [avg_prod] at h1
  simp only [avg_const] at h1
  exact h1

theorem avg_trunc_word (F : BitVec wordBits → ℝ≥0∞) :
    avg V (fun a => F (a.truncate wordBits)) = avg (BitVec wordBits) F :=
  avg_trunc wordBits 96 (by decide) F

theorem avg_trunc_pk (F : BitVec OptimalOTS.pkBits → ℝ≥0∞) :
    avg V (fun a => F (a.truncate OptimalOTS.pkBits)) = avg (BitVec OptimalOTS.pkBits) F :=
  avg_trunc OptimalOTS.pkBits 128 (by decide) F

theorem cardW : (Fintype.card (BitVec wordBits) : ℝ≥0∞) = 2 ^ 160 := by
  rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem cardP : (Fintype.card (BitVec OptimalOTS.pkBits) : ℝ≥0∞) = 2 ^ 128 := by
  rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem cardV : (Fintype.card V : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem avg_trunc_eq (t : BitVec wordBits) :
    avg V (fun a => if a.truncate wordBits = t then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 160 := by
  rw [avg_trunc_word (fun w => if w = t then 1 else 0), avg_point, cardW]

theorem avg_trunc_pk_eq (t : BitVec OptimalOTS.pkBits) :
    avg V (fun a => if a.truncate OptimalOTS.pkBits = t then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 128 := by
  rw [avg_trunc_pk (fun w => if w = t then 1 else 0), avg_point, cardP]

/-! ## Union bounds over the 512 chain positions -/

theorem ind_exists_le_sum (P : Fin numChains → ℕ → Prop) :
    (if ∃ i j, j < 16 ∧ P i j then (1 : ℝ≥0∞) else 0) ≤
      ∑ i : Fin numChains, ∑ j ∈ Finset.range 16, if P i j then (1 : ℝ≥0∞) else 0 := by
  split_ifs with h
  · obtain ⟨i, j, hj, hP⟩ := h
    calc (1 : ℝ≥0∞) = if P i j then (1 : ℝ≥0∞) else 0 := by rw [if_pos hP]
      _ ≤ ∑ j ∈ Finset.range 16, if P i j then (1 : ℝ≥0∞) else 0 :=
          Finset.single_le_sum (f := fun j => if P i j then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
      _ ≤ _ :=
          Finset.single_le_sum
            (f := fun i => ∑ j ∈ Finset.range 16, if P i j then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ i)
  · exact zero_le

theorem avg_exists_le {T : Type} [Fintype T] (P : T → Fin numChains → ℕ → Prop) (g : ℝ≥0∞)
    (h : ∀ i j, j < 16 → avg T (fun t => if P t i j then 1 else 0) ≤ g) :
    avg T (fun t => if ∃ i j, j < 16 ∧ P t i j then 1 else 0) ≤ 512 * g := by
  refine (avg_mono fun t => ind_exists_le_sum (P t)).trans ?_
  rw [avg_sum]
  simp only [avg_finset_sum]
  calc ∑ i : Fin numChains, ∑ j ∈ Finset.range 16, avg T (fun t => if P t i j then 1 else 0)
      ≤ ∑ _i : Fin numChains, ∑ _j ∈ Finset.range 16, g :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => h i j (Finset.mem_range.mp hj)
    _ = 512 * g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]
        unfold numChains
        rw [← mul_assoc]
        norm_num

/-! ## Records -/

/-- A key-generation record: seeds at level `0`, oracle answers at levels `1` to `16`. -/
abbrev Rec := Fin numChains × Fin 17 → V

/-- Level `j` as an index. -/
def lv (j : ℕ) : Fin 17 := ⟨j % 17, Nat.mod_lt _ (by norm_num)⟩

theorem lv_val {j : ℕ} (h : j ≤ 16) : (lv j).val = j := Nat.mod_eq_of_lt (by omega)

/-- The chain position of chain `i` at level `j`. -/
def Xn (ξ : Rec) (i : Fin numChains) (j : ℕ) : BitVec wordBits := (ξ (i, lv j)).truncate wordBits

/-- The oracle answer at the position of level `j`. -/
def An (ξ : Rec) (i : Fin numChains) (j : ℕ) : V := ξ (i, lv (j + 1))

theorem Xn_succ (ξ : Rec) (i : Fin numChains) (j : ℕ) :
    Xn ξ i (j + 1) = (An ξ i j).truncate wordBits := rfl

/-- The secret key of a record. -/
def skOf (ξ : Rec) : Fin numChains → BitVec wordBits := fun i => Xn ξ i 0

/-- The chain roots of a record. -/
def rootsOf (ξ : Rec) : Fin numChains → V := fun i => An ξ i 15

/-- No two of the 544 chain positions coincide. -/
def NC (ξ : Rec) : Prop :=
  Function.Injective fun p : Fin numChains × Fin 17 => (ξ p).truncate wordBits

theorem NC.eq {ξ : Rec} (h : NC ξ) {i i' : Fin numChains} {j j' : ℕ} (hj : j ≤ 16) (hj' : j' ≤ 16)
    (he : Xn ξ i j = Xn ξ i' j') : i = i' ∧ j = j' := by
  have h1 : (i, lv j) = (i', lv j') := h he
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 := congrArg Fin.val h3
  rw [lv_val hj, lv_val hj'] at h4
  exact ⟨h2, h4⟩

theorem avg_Xn (i : Fin numChains) (j : ℕ) (F : BitVec wordBits → ℝ≥0∞) :
    avg Rec (fun ξ => F (Xn ξ i j)) = avg (BitVec wordBits) F :=
  (avg_coord (ι := Fin numChains × Fin 17) (T := V) (i, lv j)
    (fun a => F (a.truncate wordBits))).trans (avg_trunc_word F)

theorem avg_An (i : Fin numChains) (j : ℕ) (F : V → ℝ≥0∞) :
    avg Rec (fun ξ => F (An ξ i j)) = avg V F :=
  avg_coord (ι := Fin numChains × Fin 17) (T := V) (i, lv (j + 1)) F

/-- Two chain positions coincide with probability at most `544 ^ 2 / 2 ^ 160`. -/
theorem avg_not_NC : avg Rec (fun ξ => if NC ξ then 0 else 1) ≤ 295936 / 2 ^ 160 := by
  have hpt : ∀ ξ : Rec, (if NC ξ then (0 : ℝ≥0∞) else 1) ≤
      ∑ p : Fin numChains × Fin 17, ∑ p' : Fin numChains × Fin 17,
        if p ≠ p' ∧ (ξ p).truncate wordBits = (ξ p').truncate wordBits then (1 : ℝ≥0∞) else 0 := by
    intro ξ
    by_cases h : NC ξ
    · rw [if_pos h]
      exact zero_le
    · rw [if_neg h]
      unfold NC at h
      rw [Function.not_injective_iff] at h
      obtain ⟨p, p', he, hne⟩ := h
      calc (1 : ℝ≥0∞)
          = if p ≠ p' ∧ (ξ p).truncate wordBits = (ξ p').truncate wordBits then (1 : ℝ≥0∞) else 0 := by
            rw [if_pos ⟨hne, he⟩]
        _ ≤ ∑ p'' : Fin numChains × Fin 17,
              if p ≠ p'' ∧ (ξ p).truncate wordBits = (ξ p'').truncate wordBits
                then (1 : ℝ≥0∞) else 0 :=
            Finset.single_le_sum
              (f := fun p'' => if p ≠ p'' ∧ (ξ p).truncate wordBits = (ξ p'').truncate wordBits
                then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) (Finset.mem_univ p')
        _ ≤ _ :=
            Finset.single_le_sum
              (f := fun p₀ => ∑ p'' : Fin numChains × Fin 17,
                if p₀ ≠ p'' ∧ (ξ p₀).truncate wordBits = (ξ p'').truncate wordBits
                  then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) (Finset.mem_univ p)
  refine (avg_mono hpt).trans ?_
  rw [avg_sum]
  simp only [avg_sum]
  have hterm : ∀ p p' : Fin numChains × Fin 17,
      avg Rec (fun ξ => if p ≠ p' ∧ (ξ p).truncate wordBits = (ξ p').truncate wordBits
        then (1 : ℝ≥0∞) else 0) ≤ 1 / 2 ^ 160 := by
    intro p p'
    by_cases hne : p = p'
    · simp [hne, avg_zero]
    · simp only [ne_eq, hne, not_false_eq_true, true_and]
      have h2 := avg_coord₂ (ι := Fin numChains × Fin 17) (T := V) p p' hne
        (fun x y : V => if x.truncate wordBits = y.truncate wordBits then (1 : ℝ≥0∞) else 0)
      refine (le_of_eq h2).trans ?_
      simp only [avg_trunc_eq]
      rw [avg_const]
  calc ∑ p : Fin numChains × Fin 17, ∑ p' : Fin numChains × Fin 17,
        avg Rec (fun ξ => if p ≠ p' ∧ (ξ p).truncate wordBits = (ξ p').truncate wordBits
          then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _p : Fin numChains × Fin 17, ∑ _p' : Fin numChains × Fin 17, (1 / 2 ^ 160 : ℝ≥0∞) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hterm p p'
    _ = 295936 / 2 ^ 160 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        unfold numChains
        rw [← mul_assoc, mul_one_div]
        congr 1
        norm_num

/-! ## Swapping the coordinates below a level vector -/

/-- The record with the coordinates below `ℓ` taken from `ξ'` and the others from `ξ`. -/
def mix (ℓ : Fin numChains → ℕ) (ξ ξ' : Rec) : Rec := fun p =>
  if p.2.val < ℓ p.1 then ξ' p else ξ p

theorem mix_mix (ℓ : Fin numChains → ℕ) (a b : Rec) : mix ℓ (mix ℓ a b) (mix ℓ b a) = a := by
  funext p
  unfold mix
  split_ifs <;> rfl

theorem avg_mix (ℓ : Fin numChains → ℕ) (Q : Rec → ℝ≥0∞) :
    avg Rec Q = avg Rec (fun ξ => avg Rec (fun ξ' => Q (mix ℓ ξ ξ'))) := by
  let e : Rec × Rec ≃ Rec × Rec :=
    Function.Involutive.toPerm (fun p => (mix ℓ p.1 p.2, mix ℓ p.2 p.1))
      (fun p => Prod.ext (mix_mix ℓ p.1 p.2) (mix_mix ℓ p.2 p.1))
  have h1 := avg_equiv e (fun p : Rec × Rec => Q p.1)
  rw [avg_prod, avg_prod] at h1
  simp only [avg_const] at h1
  exact h1.symm

theorem Xn_mix (ℓ : Fin numChains → ℕ) (ξ ξ' : Rec) (i : Fin numChains) {j : ℕ} (hj : j ≤ 16) :
    Xn (mix ℓ ξ ξ') i j = if j < ℓ i then Xn ξ' i j else Xn ξ i j := by
  unfold Xn mix
  simp only [lv_val hj]
  split_ifs <;> rfl

theorem An_mix (ℓ : Fin numChains → ℕ) (ξ ξ' : Rec) (i : Fin numChains) {j : ℕ} (hj : j < 16) :
    An (mix ℓ ξ ξ') i j = if j + 1 < ℓ i then An ξ' i j else An ξ i j := by
  unfold An mix
  simp only [lv_val (show j + 1 ≤ 16 by omega)]

/-! ## The caches of a record -/

/-- The query of the public-key hash. -/
abbrev pkQuery (ξ : Rec) : OptimalOTS.Query :=
  ⟨numChains * OptimalOTS.hashBits, packRoots (rootsOf ξ)⟩

/-- Chain entries below the level vector. -/
def Shid (ξ : Rec) (ℓ : Fin numChains → ℕ) : OptimalOTS.Query → V → Prop := fun q v =>
  ∃ i j, j < 16 ∧ j < ℓ i ∧ q = ⟨wordBits, Xn ξ i j⟩ ∧ v = An ξ i j

/-- Chain entries at or above the level vector, and the public-key entry. -/
def Svis (ξ : Rec) (ρ : V) (ℓ : Fin numChains → ℕ) : OptimalOTS.Query → V → Prop := fun q v =>
  (∃ i j, j < 16 ∧ ℓ i ≤ j ∧ q = ⟨wordBits, Xn ξ i j⟩ ∧ v = An ξ i j) ∨ (q = pkQuery ξ ∧ v = ρ)

/-- All entries key generation writes. -/
def Sall (ξ : Rec) (ρ : V) : OptimalOTS.Query → V → Prop := fun q v =>
  (∃ i j, j < 16 ∧ q = ⟨wordBits, Xn ξ i j⟩ ∧ v = An ξ i j) ∨ (q = pkQuery ξ ∧ v = ρ)

def fHid (ξ : Rec) (ℓ : Fin numChains → ℕ) : Cache := cacheOf (Shid ξ ℓ)

def fVis (ξ : Rec) (ρ : V) (ℓ : Fin numChains → ℕ) : Cache := cacheOf (Svis ξ ρ ℓ)

def fAll (ξ : Rec) (ρ : V) : Cache := cacheOf (Sall ξ ρ)

/-- The cache has an entry at a chain position below the level vector. -/
def HitPos (e : Cache) (ξ : Rec) (ℓ : Fin numChains → ℕ) : Prop :=
  ∃ i j, j < 16 ∧ j < ℓ i ∧ e ⟨wordBits, Xn ξ i j⟩ ≠ none

theorem rootsOf_mix (ℓ : Fin numChains → ℕ) (hℓ : ∀ i, ℓ i ≤ 16) (ξ ξ' : Rec) :
    rootsOf (mix ℓ ξ ξ') = rootsOf ξ := by
  funext i
  unfold rootsOf
  rw [An_mix ℓ ξ ξ' i (by norm_num), if_neg (by have := hℓ i; omega)]

theorem Svis_mix (ℓ : Fin numChains → ℕ) (hℓ : ∀ i, ℓ i ≤ 16) (ξ ξ' : Rec) (ρ : V) :
    Svis (mix ℓ ξ ξ') ρ ℓ = Svis ξ ρ ℓ := by
  funext q v
  unfold Svis pkQuery
  rw [rootsOf_mix ℓ hℓ]
  apply propext
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨i, j, hj, hl, hq, hv⟩
    refine ⟨i, j, hj, hl, ?_, ?_⟩
    · rw [hq, Xn_mix ℓ ξ ξ' i (by omega), if_neg (by omega)]
    · rw [hv, An_mix ℓ ξ ξ' i hj, if_neg (by omega)]
  · rintro ⟨i, j, hj, hl, hq, hv⟩
    refine ⟨i, j, hj, hl, ?_, ?_⟩
    · rw [hq, Xn_mix ℓ ξ ξ' i (by omega), if_neg (by omega)]
    · rw [hv, An_mix ℓ ξ ξ' i hj, if_neg (by omega)]

theorem fVis_mix (ℓ : Fin numChains → ℕ) (hℓ : ∀ i, ℓ i ≤ 16) (ξ ξ' : Rec) (ρ : V) :
    fVis (mix ℓ ξ ξ') ρ ℓ = fVis ξ ρ ℓ := by
  unfold fVis
  rw [Svis_mix ℓ hℓ]

theorem HitPos_mix (e : Cache) (ℓ : Fin numChains → ℕ) (ξ ξ' : Rec) :
    HitPos e (mix ℓ ξ ξ') ℓ ↔ HitPos e ξ' ℓ := by
  constructor
  · rintro ⟨i, j, hj, hl, he⟩
    refine ⟨i, j, hj, hl, ?_⟩
    rwa [Xn_mix ℓ ξ ξ' i (by omega), if_pos hl] at he
  · rintro ⟨i, j, hj, hl, he⟩
    refine ⟨i, j, hj, hl, ?_⟩
    rwa [Xn_mix ℓ ξ ξ' i (by omega), if_pos hl]

theorem hitPos_of_hits {e : Cache} {ξ : Rec} {ℓ : Fin numChains → ℕ} (h : Hits e (fHid ξ ℓ)) :
    HitPos e ξ ℓ := by
  obtain ⟨q, hq, hf⟩ := h
  obtain ⟨v, i, j, hj, hl, rfl, -⟩ := cacheOf_ne_none.mp hf
  exact ⟨i, j, hj, hl, hq⟩

theorem word_ne_roots : wordBits ≠ numChains * OptimalOTS.hashBits := by decide

theorem Sall_fun {ξ : Rec} {ρ : V} (h : NC ξ) {q : OptimalOTS.Query} {v v' : V}
    (h1 : Sall ξ ρ q v) (h2 : Sall ξ ρ q v') : v = v' := by
  rcases h1 with ⟨i, j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨i', j', hj', hq, rfl⟩ | ⟨hq, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h.eq (by omega) (by omega) (qmk_inj hq)
    rfl
  · exact absurd (congrArg Sigma.fst hq) word_ne_roots
  · exact absurd (congrArg Sigma.fst hq).symm word_ne_roots
  · rfl

theorem fAll_lookup {ξ : Rec} {ρ : V} (h : NC ξ) (i : Fin numChains) {j : ℕ} (hj : j < 16) :
    fAll ξ ρ ⟨wordBits, Xn ξ i j⟩ = some (An ξ i j) :=
  cacheOf_eq_some (Or.inl ⟨i, j, hj, rfl, rfl⟩)
    fun _ hv' => Sall_fun h hv' (Or.inl ⟨i, j, hj, rfl, rfl⟩)

theorem fAll_eq_ext {ξ : Rec} {ρ : V} (h : NC ξ) (ℓ : Fin numChains → ℕ) :
    fAll ξ ρ = ext (fVis ξ ρ ℓ) (fHid ξ ℓ) := by
  have hvis : ∀ q v, Svis ξ ρ ℓ q v → Sall ξ ρ q v := by
    rintro q v (⟨i, j, hj, -, hq, hv⟩ | h)
    · exact Or.inl ⟨i, j, hj, hq, hv⟩
    · exact Or.inr h
  have hhid : ∀ q v, Shid ξ ℓ q v → Sall ξ ρ q v := by
    rintro q v ⟨i, j, hj, -, hq, hv⟩
    exact Or.inl ⟨i, j, hj, hq, hv⟩
  have hall : ∀ q v, Sall ξ ρ q v → Svis ξ ρ ℓ q v ∨ Shid ξ ℓ q v := by
    rintro q v (⟨i, j, hj, hq, hv⟩ | h)
    · by_cases hl : j < ℓ i
      · exact Or.inr ⟨i, j, hj, hl, hq, hv⟩
      · exact Or.inl (Or.inl ⟨i, j, hj, by omega, hq, hv⟩)
    · exact Or.inl (Or.inr h)
  funext q
  have key : ∀ v, Sall ξ ρ q v → fAll ξ ρ q = some v := fun v hv =>
    cacheOf_eq_some hv fun v' hv' => Sall_fun h hv' hv
  cases h1 : fVis ξ ρ ℓ q with
  | some v =>
      rw [ext_some h1]
      exact key v (hvis q v (cacheOf_some h1))
  | none =>
      rw [ext_none h1]
      cases h2 : fHid ξ ℓ q with
      | some v => exact key v (hhid q v (cacheOf_some h2))
      | none =>
          apply cacheOf_eq_none
          intro v hv
          rcases hall q v hv with h3 | h3
          · exact (cacheOf_ne_none.mpr ⟨v, h3⟩) h1
          · exact (cacheOf_ne_none.mpr ⟨v, h3⟩) h2

/-- The record's cache has no 512-bit entry. -/
theorem fAll_len {ξ : Rec} {ρ : V} {q : OptimalOTS.Query} (h : fAll ξ ρ q ≠ none) : q.1 ≠ 512 := by
  obtain ⟨v, hv⟩ := cacheOf_ne_none.mp h
  rcases hv with ⟨i, j, hj, rfl, -⟩ | ⟨rfl, -⟩
  · show wordBits ≠ 512
    decide
  · show numChains * OptimalOTS.hashBits ≠ 512
    decide

theorem cnt_fVis_le (ξ : Rec) (ρ : V) (ℓ : Fin numChains → ℕ) (P : BitVec wordBits → V → Prop) :
    cnt wordBits P (fVis ξ ρ ℓ) ≤ 512 := by
  unfold cnt
  calc (Finset.univ.filter fun u : BitVec wordBits =>
          ∃ b, fVis ξ ρ ℓ ⟨wordBits, u⟩ = some b ∧ P u b).card
      ≤ (Finset.univ.image (fun p : Fin numChains × Fin 16 => Xn ξ p.1 p.2.val)).card := by
        refine Finset.card_le_card fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨b, hb, -⟩ := hu
        rcases cacheOf_some hb with ⟨i, j, hj, -, hq, -⟩ | ⟨hq, -⟩
        · rw [qmk_inj hq]
          exact Finset.mem_image.mpr ⟨(i, ⟨j, hj⟩), Finset.mem_univ _, rfl⟩
        · exact absurd (congrArg Sigma.fst hq) word_ne_roots
    _ ≤ (Finset.univ : Finset (Fin numChains × Fin 16)).card := Finset.card_image_le
    _ = 512 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rfl

/-! ## Averages of hit indicators -/

theorem ite_inst_le (p : Prop) (d1 d2 : Decidable p) :
    @ite ℝ≥0∞ p d1 1 0 ≤ @ite ℝ≥0∞ p d2 1 0 := by
  by_cases h : p <;> simp [h]

theorem avg_lands_Xn (e : Cache) (i : Fin numChains) (j : ℕ) :
    avg Rec (fun ξ => @ite ℝ≥0∞ (e ⟨wordBits, Xn ξ i j⟩ ≠ none) (Classical.propDecidable _) 1 0) ≤
      (cnt wordBits (fun _ _ => True) e : ℝ≥0∞) / 2 ^ 160 := by
  have h := avg_lands (fun ξ : Rec => Xn ξ i j) (fun F => avg_Xn i j F) e
  rw [cardW] at h
  rw [← h]
  exact avg_mono fun t => ite_inst_le _ _ _

theorem card_le_cnt {n : ℕ} (d : Cache) (S : Finset (BitVec n)) (hS : ∀ u ∈ S, d ⟨n, u⟩ ≠ none) :
    S.card ≤ cnt n (fun _ _ => True) d := by
  unfold cnt
  refine Finset.card_le_card fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  exact Option.ne_none_iff_exists'.mp (hS u hu)

theorem avg_hitPos_le (e : Cache) (ℓ : Fin numChains → ℕ) :
    avg Rec (fun ξ => if HitPos e ξ ℓ then 1 else 0) ≤
      512 * ((cnt wordBits (fun _ _ => True) e : ℝ≥0∞) / 2 ^ 160) := by
  refine (avg_mono fun ξ => ?_).trans
    (avg_exists_le (fun ξ i j => e ⟨wordBits, Xn ξ i j⟩ ≠ none) _ fun i j _ => ?_)
  · by_cases h : HitPos e ξ ℓ
    · have h2 : ∃ i j, j < 16 ∧ e ⟨wordBits, Xn ξ i j⟩ ≠ none := by
        obtain ⟨i, j, hj, -, he⟩ := h
        exact ⟨i, j, hj, he⟩
      rw [if_pos h, if_pos h2]
    · rw [if_neg h]
      exact zero_le
  · exact avg_lands_Xn e i j

/-- Chain `0`. -/
def i0 : Fin numChains := ⟨0, by decide⟩

theorem avg_pkHit_le (d : Cache) :
    avg Rec (fun ξ => if d (pkQuery ξ) ≠ none then 1 else 0) ≤
      (cnt (numChains * OptimalOTS.hashBits) (fun _ _ => True) d : ℝ≥0∞) / 2 ^ 256 := by
  let D : Finset (BitVec (numChains * OptimalOTS.hashBits)) :=
    Finset.univ.filter fun u => d ⟨numChains * OptimalOTS.hashBits, u⟩ ≠ none
  let D' : Finset V := D.image fun u => unpackRoot u i0
  have hpt : ∀ ξ : Rec, (if d (pkQuery ξ) ≠ none then (1 : ℝ≥0∞) else 0) ≤
      if An ξ i0 15 ∈ D' then 1 else 0 := by
    intro ξ
    by_cases h : d (pkQuery ξ) ≠ none
    · have h2 : An ξ i0 15 ∈ D' := by
        refine Finset.mem_image.mpr ⟨packRoots (rootsOf ξ), ?_, unpackRoot_packRoots _ _⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
      rw [if_pos h, if_pos h2]
    · rw [if_neg h]
      exact zero_le
  refine (avg_mono hpt).trans ?_
  rw [avg_An i0 15 (fun a => if a ∈ D' then 1 else 0), avg_indicator, cardV]
  gcongr
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.card_image_le.trans (card_le_cnt d D fun u hu => ?_)
  simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and] using hu

/-- The probability, over the record, that a cache touches one of its entries. -/
theorem avg_hitsAll_le (d : Cache) (ρ : V) :
    avg Rec (fun ξ => if Hits d (fAll ξ ρ) then 1 else 0) ≤
      512 * ((cnt wordBits (fun _ _ => True) d : ℝ≥0∞) / 2 ^ 160) +
        (cnt (numChains * OptimalOTS.hashBits) (fun _ _ => True) d : ℝ≥0∞) / 2 ^ 256 := by
  have hpt : ∀ ξ : Rec, (if Hits d (fAll ξ ρ) then (1 : ℝ≥0∞) else 0) ≤
      (if ∃ i j, j < 16 ∧ d ⟨wordBits, Xn ξ i j⟩ ≠ none then 1 else 0) +
        (if d (pkQuery ξ) ≠ none then 1 else 0) := by
    intro ξ
    by_cases h : Hits d (fAll ξ ρ)
    · rw [if_pos h]
      obtain ⟨q, hq, hf⟩ := h
      obtain ⟨v, hv⟩ := cacheOf_ne_none.mp hf
      rcases hv with ⟨i, j, hj, rfl, -⟩ | ⟨rfl, -⟩
      · rw [if_pos ⟨i, j, hj, hq⟩]
        exact le_self_add
      · rw [if_pos hq]
        exact le_add_self
    · rw [if_neg h]
      exact zero_le
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  refine add_le_add (avg_exists_le (fun ξ i j => d ⟨wordBits, Xn ξ i j⟩ ≠ none) _ fun i j _ => ?_)
    (avg_pkHit_le d)
  exact avg_lands_Xn d i j

end Submissions.UpperRiscvHint
