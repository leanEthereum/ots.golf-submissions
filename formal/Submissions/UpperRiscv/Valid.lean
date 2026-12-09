import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import OptimalOTS.Model

/-!
# Valid 128-bit indices (32 nibbles summing to 160)

An index `x : BitVec 128` consists of 32 four-bit nibbles. It is accepted when the sum of its
32 nibbles equals `targetSum = 160`. We prove by stars-and-bars + inclusion-exclusion that the
exact count of accepted indices is `44383521204130784290044027201113527`, which is at least
`2 ^ 115` and at most `2 ^ 127`.
-/

namespace Submissions.UpperRiscv

/-- Number of hash chains. -/
def numChains : ℕ := 32

/-- Target sum of the 32 nibbles of a 128-bit index. -/
def targetSum : ℕ := 160

/-- The `k`-th 4-bit nibble of a 128-bit index, as a natural number in `[0, 15]`. -/
def nibble (x : BitVec 128) (k : Fin 32) : ℕ :=
  (x.extractLsb' (4 * k.val) 4).toNat

theorem nibble_lt (x : BitVec 128) (k : Fin 32) : nibble x k < 16 :=
  (x.extractLsb' (4 * k.val) 4).isLt

/-- Sum of all 32 nibbles of `x`. -/
def nibbleSum (x : BitVec 128) : ℕ :=
  ∑ k : Fin 32, nibble x k

/-- Whether `x : BitVec 128` is an accepted index. -/
def isValid (x : BitVec 128) : Bool :=
  decide (nibbleSum x = targetSum)

/-- The finite set of accepted 128-bit indices. -/
def validSet : Finset (BitVec 128) :=
  Finset.univ.filter fun x => nibbleSum x = targetSum

/-- The accepted indices as natural numbers in `[0, 2 ^ 128)`. -/
def validIdxSet : Finset ℕ :=
  validSet.image BitVec.toNat

theorem mem_validSet {x : BitVec 128} : x ∈ validSet ↔ nibbleSum x = targetSum := by
  simp [validSet]

theorem card_validIdxSet : validIdxSet.card = validSet.card := by
  unfold validIdxSet
  exact Finset.card_image_of_injective _ (fun _ _ h => BitVec.eq_of_toNat_eq h)

theorem mem_validIdxSet_iff {i : ℕ} :
    i ∈ validIdxSet ↔ ∃ x : BitVec 128, nibbleSum x = targetSum ∧ x.toNat = i := by
  simp [validIdxSet, validSet]

theorem lt_two_pow_128_of_mem_validIdxSet {i : ℕ} (hi : i ∈ validIdxSet) : i < 2 ^ 128 := by
  obtain ⟨x, _, rfl⟩ := mem_validIdxSet_iff.1 hi
  exact x.isLt

/-! ## Bijection between `BitVec 128` and `Fin 32 → Fin 16` -/

/-- Extract the 32 nibbles of `x : BitVec 128`. -/
def toNibbles (x : BitVec 128) : Fin 32 → Fin 16 :=
  fun k => ⟨nibble x k, nibble_lt x k⟩

/-- Assemble 32 nibbles into a `BitVec 128`. -/
def ofNibbles (f : Fin 32 → Fin 16) : BitVec 128 :=
  BitVec.ofNat 128 (∑ k : Fin 32, (f k).val * 16 ^ k.val)

private theorem sum_nibbles_lt (f : Fin 32 → Fin 16) :
    ∀ m ≤ 32, ∑ k : Fin 32, (if k.val < m then (f k).val * 16 ^ k.val else 0) < 16 ^ m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let km : Fin 32 := ⟨m, by omega⟩
    have hsplit : ∑ k : Fin 32, (if k.val < m + 1 then (f k).val * 16 ^ k.val else 0) =
        (∑ k : Fin 32, (if k.val < m then (f k).val * 16 ^ k.val else 0)) +
          (f km).val * 16 ^ m := by
      have h1 : ∀ k : Fin 32,
          (if k.val < m + 1 then (f k).val * 16 ^ k.val else 0) =
          (if k.val < m then (f k).val * 16 ^ k.val else 0) +
          (if k = km then (f k).val * 16 ^ k.val else 0) := by
        intro k
        by_cases hkm : k.val < m
        · have hne : k ≠ km := fun h => by
            have := congrArg Fin.val h; change k.val = m at this; omega
          simp [hkm, hne, show k.val < m + 1 by omega]
        · by_cases heq : k = km
          · rw [heq]; simp [km]
          · have hnot : ¬ (k.val < m + 1) := by
              intro hlt; apply heq; apply Fin.ext; change k.val = m; omega
            simp [hkm, heq, hnot]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [km]
    rw [hsplit]
    have hprev := ih (by omega)
    have hf : (f km).val ≤ 15 := Nat.lt_succ_iff.mp (f km).isLt
    have hpow : 16 ^ (m + 1) = 16 ^ m + 15 * 16 ^ m := by ring
    rw [hpow]
    have hmul : (f km).val * 16 ^ m ≤ 15 * 16 ^ m := Nat.mul_le_mul_right _ hf
    omega

private theorem sum_nibbles_lt_pow (f : Fin 32 → Fin 16) :
    ∑ k : Fin 32, (f k).val * 16 ^ k.val < 2 ^ 128 := by
  have h := sum_nibbles_lt f 32 (le_refl 32)
  have hconv : (∑ k : Fin 32, if k.val < 32 then (f k).val * 16 ^ k.val else 0) =
      ∑ k : Fin 32, (f k).val * 16 ^ k.val :=
    Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  rw [hconv] at h
  have hpow : (16 : ℕ) ^ 32 = 2 ^ 128 := by norm_num
  omega

private theorem toNibbles_ofNibbles (f : Fin 32 → Fin 16) : toNibbles (ofNibbles f) = f := by
  funext j
  apply Fin.ext
  change ((ofNibbles f).extractLsb' (4 * j.val) 4).toNat = (f j).val
  rw [BitVec.extractLsb'_toNat, ofNibbles, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (sum_nibbles_lt_pow f), Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (4 * j.val) = 16 ^ j.val := by rw [pow_mul]; norm_num
  rw [hpow]
  have hsplit : ∑ k : Fin 32, (f k).val * 16 ^ k.val =
      (∑ k : Fin 32, if k.val < j.val then (f k).val * 16 ^ k.val else 0) +
      (f j).val * 16 ^ j.val +
      (∑ k : Fin 32, if j.val < k.val then (f k).val * 16 ^ k.val else 0) := by
    have h1 : ∀ k : Fin 32, (f k).val * 16 ^ k.val =
        (if k.val < j.val then (f k).val * 16 ^ k.val else 0) +
        (if k = j then (f k).val * 16 ^ k.val else 0) +
        (if j.val < k.val then (f k).val * 16 ^ k.val else 0) := by
      intro k
      rcases lt_trichotomy k.val j.val with h | h | h
      · have hne : k ≠ j := fun e => by subst e; omega
        simp [h, hne, Nat.not_lt.mpr (le_of_lt h)]
      · have heq : k = j := Fin.ext h
        subst heq; simp
      · have hne : k ≠ j := fun e => by subst e; omega
        simp [h, hne, Nat.not_lt.mpr (le_of_lt h)]
    calc ∑ k : Fin 32, (f k).val * 16 ^ k.val
        = ∑ k : Fin 32, ((if k.val < j.val then (f k).val * 16 ^ k.val else 0) +
            (if k = j then (f k).val * 16 ^ k.val else 0) +
            (if j.val < k.val then (f k).val * 16 ^ k.val else 0)) :=
          Finset.sum_congr rfl fun k _ => h1 k
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  set lo := ∑ k : Fin 32, if k.val < j.val then (f k).val * 16 ^ k.val else 0
  set hi := ∑ k : Fin 32, if j.val < k.val then (f k).val * 16 ^ k.val else 0
  have hlo : lo < 16 ^ j.val := sum_nibbles_lt f j.val (le_of_lt j.isLt)
  have hhi_div : 16 ^ (j.val + 1) ∣ hi := by
    apply Finset.dvd_sum
    intro k _
    split_ifs with hk
    · exact dvd_mul_of_dvd_right (pow_dvd_pow 16 (by omega)) _
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_div
  rw [hq]
  have hpos : 0 < 16 ^ j.val := by positivity
  have hrew : lo + (f j).val * 16 ^ j.val + 16 ^ (j.val + 1) * q =
      lo + ((f j).val + 16 * q) * 16 ^ j.val := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  rw [h16, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f j).isLt]

private theorem ofNibbles_toNibbles (x : BitVec 128) : ofNibbles (toNibbles x) = x := by
  have hbit : ∀ i : ℕ, i < 128 →
      (ofNibbles (toNibbles x)).getLsbD i = x.getLsbD i := by
    intro i hi
    let j : Fin 32 := ⟨i / 4, by omega⟩
    have hmod : i % 4 < 4 := Nat.mod_lt i (by omega)
    have heq : 4 * j.val + i % 4 = i := by change 4 * (i / 4) + i % 4 = i; omega
    have h1 := congrArg (fun f => (f j).val) (toNibbles_ofNibbles (toNibbles x))
    have h2 : ((ofNibbles (toNibbles x)).extractLsb' (4 * j.val) 4) =
        (x.extractLsb' (4 * j.val) 4) := BitVec.eq_of_toNat_eq h1
    have h3 := congrArg (fun v => v.getLsbD (i % 4)) h2
    simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, heq] at h3
    exact h3
  exact BitVec.eq_of_getLsbD_eq fun i hi => hbit i hi

/-- Equivalence between `BitVec 128` and 32-tuples of nibbles. -/
def nibbleEquiv : BitVec 128 ≃ (Fin 32 → Fin 16) where
  toFun := toNibbles
  invFun := ofNibbles
  left_inv := ofNibbles_toNibbles
  right_inv := toNibbles_ofNibbles

/-! ## Exact count via stars-and-bars and inclusion-exclusion -/

/-- The discrete simplex: tuples `Fin n → Fin (s + 1)` summing to `s`. -/
def simplex (n s : ℕ) : Finset (Fin n → Fin (s + 1)) :=
  Finset.univ.filter fun c => ∑ k, (c k).val = s

private theorem card_simplex (n s : ℕ) :
    (simplex (n + 1) s).card = Nat.choose (s + n) n := by
  induction n generalizing s with
  | zero =>
    have h : simplex 1 s = {fun _ => ⟨s, Nat.lt_succ_self s⟩} := by
      ext c
      simp only [simplex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one]
      constructor
      · intro hc; funext k; fin_cases k; exact Fin.ext hc
      · intro hc; rw [hc]
    rw [h, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    -- Partition `simplex (n + 2) s` by `c 0 = d ∈ [0 .. s]`
    have hpart : (simplex (n + 2) s).card =
        ∑ d ∈ Finset.range (s + 1), (simplex (n + 1) (s - d)).card := by
      have hbi : (simplex (n + 2) s).card =
          ∑ d : Fin (s + 1), ((simplex (n + 2) s).filter fun c => c 0 = d).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext c
          simp [Finset.mem_biUnion]
        · intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      rw [hbi, ← Fin.sum_univ_eq_sum_range (fun d => (simplex (n + 1) (s - d)).card) (s + 1)]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.card_bij
        (fun c hc => fun k : Fin (n + 1) =>
          ⟨(c k.succ).val, by
            simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and] at hc
            have hsum : ∑ j : Fin (n + 2), (c j).val = s := hc.1
            rw [Fin.sum_univ_succ, hc.2] at hsum
            have hle : (c k.succ).val ≤ ∑ j : Fin (n + 1), (c j.succ).val :=
              Finset.single_le_sum (f := fun j : Fin (n + 1) => (c j.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            omega⟩)
        ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and] at hc ⊢
        have hsum := hc.1
        rw [Fin.sum_univ_succ, hc.2] at hsum
        omega
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_filter] at hc₁ hc₂
        funext j
        refine Fin.cases ?_ ?_ j
        · exact hc₁.2.trans hc₂.2.symm
        · intro k
          have := congrArg (fun f => (f k).val) heq
          exact Fin.ext this
      · intro g hg
        simp only [simplex, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let c : Fin (n + 2) → Fin (s + 1) :=
          Fin.cons d (fun k => ⟨(g k).val, by omega⟩)
        refine ⟨c, ?_, ?_⟩
        · simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [c]⟩
          rw [Fin.sum_univ_succ]
          simp only [c, Fin.cons_zero, Fin.cons_succ]
          omega
        · funext k; apply Fin.ext; simp [c]
    rw [hpart]
    simp_rw [ih]
    -- Hockey-stick identity: ∑ d ∈ range (s+1), choose (s - d + n) n = choose (s + n + 1) (n + 1)
    have hrev : ∑ d ∈ Finset.range (s + 1), Nat.choose (s - d + n) n =
        ∑ j ∈ Finset.range (s + 1), Nat.choose (j + n) n := by
      rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (s + 1)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have : s + 1 - 1 - d = s - d := by omega
      rw [this]
    rw [hrev]
    -- Prove ∑ j ∈ range (s+1), choose (j + n) n = choose (s + n + 1) (n + 1) by induction on s
    clear hpart hrev ih
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [Finset.sum_range_succ, ihs]
      have h1 : s + 1 + (n + 1) = (s + (n + 1)) + 1 := by omega
      have h2 : s + 1 + n = s + (n + 1) := by omega
      rw [h1, h2, Nat.choose_succ_succ, add_comm]

private theorem card_simplex_ge (n s : ℕ) (A : Finset (Fin (n + 1))) :
    ((simplex (n + 1) s).filter fun c => ∀ k ∈ A, 16 ≤ (c k).val).card =
      if 16 * A.card ≤ s then Nat.choose (s - 16 * A.card + n) n else 0 := by
  by_cases hle : 16 * A.card ≤ s
  · rw [if_pos hle, ← card_simplex n (s - 16 * A.card)]
    refine Finset.card_bij
      (fun c hc => fun k : Fin (n + 1) =>
        ⟨if k ∈ A then (c k).val - 16 else (c k).val, by
          simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and] at hc
          have hsub : ∑ j : Fin (n + 1), (if j ∈ A then (c j).val - 16 else (c j).val) =
              s - 16 * A.card := by
            have h1 : ∀ j : Fin (n + 1),
                (if j ∈ A then (c j).val - 16 else (c j).val) + (if j ∈ A then 16 else 0) =
                  (c j).val := by
              intro j
              split_ifs with hj
              · have := hc.2 j hj; omega
              · omega
            have h2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h1 j
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, hc.1] at h2
            omega
          have hsingle : (if k ∈ A then (c k).val - 16 else (c k).val) ≤
              ∑ j : Fin (n + 1), (if j ∈ A then (c j).val - 16 else (c j).val) :=
            Finset.single_le_sum
              (f := fun j : Fin (n + 1) => if j ∈ A then (c j).val - 16 else (c j).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega⟩)
      ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and] at hc ⊢
      have h1 : ∀ j : Fin (n + 1),
          (if j ∈ A then (c j).val - 16 else (c j).val) + (if j ∈ A then 16 else 0) =
            (c j).val := by
        intro j
        split_ifs with hj
        · have := hc.2 j hj; omega
        · omega
      have h2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h1 j
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, hc.1] at h2
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter] at hc₁ hc₂
      funext k
      have hk := congrArg (fun f => (f k).val) heq
      dsimp only at hk
      apply Fin.ext
      by_cases hka : k ∈ A
      · simp only [hka, if_true] at hk
        have h1 := hc₁.2 k hka
        have h2 := hc₂.2 k hka
        omega
      · simp only [hka, if_false] at hk
        exact hk
    · intro g hg
      simp only [simplex, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let c : Fin (n + 1) → Fin (s + 1) := fun k =>
        ⟨if k ∈ A then (g k).val + 16 else (g k).val, by
          have := (g k).isLt
          split_ifs with hka
          · have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨k, hka⟩
            omega
          · omega⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and, c]
        refine ⟨?_, ?_⟩
        · have h1 : ∀ j : Fin (n + 1),
              (if j ∈ A then (g j).val + 16 else (g j).val) =
                (g j).val + (if j ∈ A then 16 else 0) := by
            intro j; split_ifs <;> omega
          simp_rw [h1, Finset.sum_add_distrib, hg, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
          omega
        · intro k hk; simp [hk]
      · funext k; apply Fin.ext; dsimp only [c]; split_ifs <;> omega
  · rw [if_neg hle]
    have hempty : ((simplex (n + 1) s).filter fun c => ∀ k ∈ A, 16 ≤ (c k).val) = ∅ := by
      ext c
      simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hsum hall
      have h1 : 16 * A.card ≤ ∑ k ∈ A, (c k).val := by
        calc 16 * A.card = ∑ _k ∈ A, 16 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ k ∈ A, (c k).val := Finset.sum_le_sum hall
      have h2 : ∑ k ∈ A, (c k).val ≤ ∑ k : Fin (n + 1), (c k).val :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    rw [hempty, Finset.card_empty]

private theorem ie_identity (n s : ℕ) :
    (((simplex (n + 1) s).filter fun c => ∀ k, (c k).val < 16).card : ℤ) =
      ∑ j ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) *
          (if 16 * j ≤ s then (Nat.choose (s - 16 * j + n) n : ℤ) else 0) := by
  -- Expand ∏ k, (1 - 1_{c k ≥ 16}) = ∑ A ⊆ univ, (-1)^|A| * 1_{∀ k ∈ A, c k ≥ 16}
  have hprod : ∀ c : Fin (n + 1) → Fin (s + 1),
      (if ∀ k, (c k).val < 16 then (1 : ℤ) else 0) =
        ∑ A : Finset (Fin (n + 1)),
          (-1 : ℤ) ^ A.card * (if ∀ k ∈ A, 16 ≤ (c k).val then 1 else 0) := by
    intro c
    let B : Finset (Fin (n + 1)) := Finset.univ.filter fun k => 16 ≤ (c k).val
    have h1 : ∀ A : Finset (Fin (n + 1)),
        (if ∀ k ∈ A, 16 ≤ (c k).val then (1 : ℤ) else 0) = if A ⊆ B then 1 else 0 := by
      intro A
      refine if_congr ?_ rfl rfl
      simp [B, Finset.subset_iff]
    simp_rw [h1]
    have hsum_alt : ∑ A : Finset (Fin (n + 1)),
        (-1 : ℤ) ^ A.card * (if A ⊆ B then 1 else 0) =
        if B = ∅ then 1 else 0 := by
      have hrew : ∑ A : Finset (Fin (n + 1)),
          (-1 : ℤ) ^ A.card * (if A ⊆ B then 1 else 0) =
          ∑ A ∈ B.powerset, (-1 : ℤ) ^ A.card := by
        rw [← Finset.sum_subset (Finset.subset_univ B.powerset)]
        · refine Finset.sum_congr rfl fun A hA => ?_
          rw [Finset.mem_powerset] at hA; simp [hA]
        · intro A _ hA
          rw [Finset.mem_powerset] at hA; simp [hA]
      rw [hrew]
      by_cases hB : B = ∅
      · simp [hB]
      · rw [if_neg hB]
        have hpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
        have hbin : ∑ A ∈ B.powerset, (-1 : ℤ) ^ A.card = ((-1 : ℤ) + 1) ^ B.card := by
          rw [add_pow]
          have hpart : ∑ A ∈ B.powerset, (-1 : ℤ) ^ A.card =
              ∑ j ∈ Finset.range (B.card + 1), ∑ A ∈ B.powersetCard j, (-1 : ℤ) ^ A.card := by
            rw [← Finset.sum_biUnion]
            · congr 1
              ext A
              simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
                Finset.mem_powersetCard]
              constructor
              · intro hA
                exact ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_card hA), hA, rfl⟩
              · rintro ⟨_, _, hA, _⟩; exact hA
            · intro j₁ _ j₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro A h1 h2
              rw [Finset.mem_powersetCard] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [hpart]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ A ∈ B.powersetCard j, (-1 : ℤ) ^ A.card =
              ∑ _A ∈ B.powersetCard j, (-1 : ℤ) ^ j :=
            Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
        rw [hbin]
        simp [zero_pow (by omega : B.card ≠ 0)]
    rw [hsum_alt]
    refine if_congr ?_ rfl rfl
    simp only [B, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le]
  calc (((simplex (n + 1) s).filter fun c => ∀ k, (c k).val < 16).card : ℤ)
      = ∑ c ∈ simplex (n + 1) s, (if ∀ k, (c k).val < 16 then (1 : ℤ) else 0) := by
          rw [Finset.card_filter]; push_cast; rfl
    _ = ∑ c ∈ simplex (n + 1) s, ∑ A : Finset (Fin (n + 1)),
          (-1 : ℤ) ^ A.card * (if ∀ k ∈ A, 16 ≤ (c k).val then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => hprod c
    _ = ∑ A : Finset (Fin (n + 1)), (-1 : ℤ) ^ A.card *
          (((simplex (n + 1) s).filter fun c => ∀ k ∈ A, 16 ≤ (c k).val).card : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.mul_sum, Finset.card_filter]; push_cast; rfl
    _ = ∑ A : Finset (Fin (n + 1)), (-1 : ℤ) ^ A.card *
          (if 16 * A.card ≤ s then (Nat.choose (s - 16 * A.card + n) n : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [card_simplex_ge]
          split_ifs <;> simp
    _ = ∑ j ∈ Finset.range (n + 2),
          ∑ A ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
            (-1 : ℤ) ^ A.card *
              (if 16 * A.card ≤ s then (Nat.choose (s - 16 * A.card + n) n : ℤ) else 0) := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext A
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
            exact ⟨A.card, by have := Finset.card_le_univ A; simp at this; omega, rfl⟩
          · intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro A h1 h2
            rw [Finset.mem_powersetCard] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ A ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
              (-1 : ℤ) ^ A.card *
                (if 16 * A.card ≤ s then (Nat.choose (s - 16 * A.card + n) n : ℤ) else 0) =
              ∑ _A ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
                (-1 : ℤ) ^ j * (if 16 * j ≤ s then (Nat.choose (s - 16 * j + n) n : ℤ) else 0) :=
            Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem choose_eq_descFactorial_div (n k : ℕ) :
    Nat.choose n k = n.descFactorial k / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

private def descFact (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (n - k) * descFact n k

private theorem descFact_eq (n k : ℕ) : descFact n k = n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descFact, Nat.descFactorial_succ, ih]

private def ieSum : ℤ :=
  (List.range 11).foldl
    (fun acc j => acc + (-1 : ℤ) ^ j * (descFact 32 j / Nat.factorial j : ℕ) *
      (descFact (160 - 16 * j + 31) 31 / Nat.factorial 31 : ℕ))
    0

private theorem ieSum_eq : ieSum = 44383521204130784290044027201113527 := by decide

private theorem card_bounded_simplex_32_160 :
    ((simplex 32 160).filter fun c => ∀ k, (c k).val < 16).card =
      44383521204130784290044027201113527 := by
  have h := ie_identity 31 160
  have hval : (∑ j ∈ Finset.range 33,
      (-1 : ℤ) ^ j * (Nat.choose 32 j : ℤ) *
        (if 16 * j ≤ 160 then (Nat.choose (160 - 16 * j + 31) 31 : ℤ) else 0)) =
      (44383521204130784290044027201113527 : ℤ) := by
    have hsplit : (∑ j ∈ Finset.range 33,
        (-1 : ℤ) ^ j * (Nat.choose 32 j : ℤ) *
          (if 16 * j ≤ 160 then (Nat.choose (160 - 16 * j + 31) 31 : ℤ) else 0)) =
        ∑ j ∈ Finset.range 11,
          (-1 : ℤ) ^ j * (Nat.choose 32 j : ℤ) * (Nat.choose (160 - 16 * j + 31) 31 : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 11 ≤ 33))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < 11 := Finset.mem_range.mp hj
        rw [if_pos (by omega)]
      · intro j _ hj
        have hj' : ¬ j < 11 := by simpa [Finset.mem_range] using hj
        rw [if_neg (by omega), mul_zero]
    rw [hsplit]
    simp_rw [choose_eq_descFactorial_div, ← descFact_eq]
    rw [← ieSum_eq]
    unfold ieSum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil, zero_add]
  rw [hval] at h
  exact_mod_cast h

set_option linter.constructorNameAsVariable false in
theorem card_validSet : validSet.card = 44383521204130784290044027201113527 := by
  rw [← card_bounded_simplex_32_160]
  unfold validSet
  refine Finset.card_bij
    (fun x _ => fun k : Fin 32 => ⟨nibble x k, by have := nibble_lt x k; omega⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplex] at hx ⊢
    exact ⟨hx, fun k => nibble_lt x k⟩
  · intro x₁ _ x₂ _ heq
    apply nibbleEquiv.injective
    funext k
    apply Fin.ext
    exact congrArg (fun f => (f k).val) heq
  · intro c hc
    simp only [Finset.mem_filter, simplex, Finset.mem_univ, true_and] at hc
    let f : Fin 32 → Fin 16 := fun k => ⟨(c k).val, hc.2 k⟩
    refine ⟨ofNibbles f, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change ∑ k : Fin 32, nibble (ofNibbles f) k = targetSum
      have hfn : ∀ k : Fin 32, nibble (ofNibbles f) k = (c k).val := fun k =>
        congrArg Fin.val (congrFun (toNibbles_ofNibbles f) k)
      simp_rw [hfn]
      exact hc.1
    · funext k
      apply Fin.ext
      change nibble (ofNibbles f) k = (c k).val
      exact congrArg Fin.val (congrFun (toNibbles_ofNibbles f) k)

theorem two_pow_115_le_card_validSet : 2 ^ 115 ≤ validSet.card := by
  rw [card_validSet]; norm_num

theorem two_le_card_validIdxSet : 2 ≤ validIdxSet.card := by
  rw [card_validIdxSet, card_validSet]; norm_num

theorem two_mul_card_validIdxSet_le : 2 * validIdxSet.card ≤ 2 ^ 128 := by
  rw [card_validIdxSet, card_validSet]; norm_num

end Submissions.UpperRiscv
