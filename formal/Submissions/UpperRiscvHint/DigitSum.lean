import Submissions.UpperRiscvHint.Scheme

open scoped BigOperators

noncomputable section

namespace Submissions.UpperRiscvHint

/-- Add two lists of natural numbers pointwise, padding the shorter with 0. -/
def addPoly : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPoly xs ys

theorem getD_addPoly (xs ys : List ℕ) (n : ℕ) :
    (addPoly xs ys).getD n 0 = xs.getD n 0 + ys.getD n 0 := by
  induction xs generalizing ys n with
  | nil => simp [addPoly]
  | cons x xs ih =>
      cases ys with
      | nil => simp [addPoly]
      | cons y ys =>
          cases n with
          | zero => simp [addPoly]
          | succ n =>
              simp only [addPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              simpa [List.getD_eq_getElem?_getD] using ih ys n

/-- Shift a polynomial right by `k` (multiply by `X^k`). -/
def shiftPoly (k : ℕ) (xs : List ℕ) : List ℕ :=
  List.replicate k 0 ++ xs

theorem getD_shiftPoly (k : ℕ) (xs : List ℕ) (n : ℕ) :
    (shiftPoly k xs).getD n 0 = if k ≤ n then xs.getD (n - k) 0 else 0 := by
  unfold shiftPoly
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : n < k
  · rw [List.getElem?_append_left (by simp [h]), List.getElem?_replicate, if_pos h]
    have hnot : ¬ k ≤ n := by omega
    simp [hnot]
  · have hle : k ≤ n := by omega
    rw [List.getElem?_append_right (by simp [hle]), List.length_replicate, if_pos hle]

/-- Multiply a polynomial by `1 + X^k`. -/
def mulOnePlusPow (k : ℕ) (xs : List ℕ) : List ℕ :=
  addPoly xs (shiftPoly k xs)

theorem getD_mulOnePlusPow (k : ℕ) (xs : List ℕ) (n : ℕ) :
    (mulOnePlusPow k xs).getD n 0 =
      xs.getD n 0 + if k ≤ n then xs.getD (n - k) 0 else 0 := by
  unfold mulOnePlusPow
  rw [getD_addPoly, getD_shiftPoly]

theorem getD_mul_window (k : ℕ) (xs : List ℕ) (f : List ℕ → List ℕ)
    (hf : ∀ ys n, (f ys).getD n 0 =
      ∑ j ∈ Finset.range k, if j ≤ n then ys.getD (n - j) 0 else 0) (n : ℕ) :
    (mulOnePlusPow k (f xs)).getD n 0 =
      ∑ j ∈ Finset.range (2 * k), if j ≤ n then xs.getD (n - j) 0 else 0 := by
  rw [getD_mulOnePlusPow, hf xs n]
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ (Finset.range k).image (· + k) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases h : x < k
      · exact Or.inl h
      · exact Or.inr ⟨x - k, by omega, by omega⟩
    · rintro (h | ⟨y, hy, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range k) ((Finset.range k).image (· + k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨y, _, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
  congr 1
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, hf xs (n - k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j ≤ n - k
    · rw [if_pos hjk, if_pos (by omega : j + k ≤ n), Nat.sub_sub, Nat.add_comm k j]
    · rw [if_neg hjk, if_neg (by omega : ¬ j + k ≤ n)]
  · rw [if_neg hkn]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega : ¬ j + k ≤ n)]

/-- Multiply a polynomial by `1 + X + X^2 + ... + X^15` using 4 doublings. -/
def mulDigits16 (xs : List ℕ) : List ℕ :=
  mulOnePlusPow 8 (mulOnePlusPow 4 (mulOnePlusPow 2 (mulOnePlusPow 1 xs)))

theorem getD_mulDigits16 (xs : List ℕ) (n : ℕ) :
    (mulDigits16 xs).getD n 0 =
      ∑ d : Fin 16, if d.val ≤ n then xs.getD (n - d.val) 0 else 0 := by
  have h1 : ∀ ys m, (mulOnePlusPow 1 ys).getD m 0 =
      ∑ j ∈ Finset.range 2, if j ≤ m then ys.getD (m - j) 0 else 0 := by
    intro ys m
    rw [getD_mulOnePlusPow, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h2 : ∀ ys m, (mulOnePlusPow 2 (mulOnePlusPow 1 ys)).getD m 0 =
      ∑ j ∈ Finset.range 4, if j ≤ m then ys.getD (m - j) 0 else 0 :=
    fun ys m => getD_mul_window 2 ys (mulOnePlusPow 1) h1 m
  have h4 : ∀ ys m, (mulOnePlusPow 4 (mulOnePlusPow 2 (mulOnePlusPow 1 ys))).getD m 0 =
      ∑ j ∈ Finset.range 8, if j ≤ m then ys.getD (m - j) 0 else 0 :=
    fun ys m => getD_mul_window 4 ys (fun z => mulOnePlusPow 2 (mulOnePlusPow 1 z)) h2 m
  have h8 := getD_mul_window 8 xs
    (fun z => mulOnePlusPow 4 (mulOnePlusPow 2 (mulOnePlusPow 1 z))) h4 n
  unfold mulDigits16
  rw [h8, Fin.sum_univ_eq_sum_range (fun d => if d ≤ n then xs.getD (n - d) 0 else 0) 16]

/-- Polynomial of digit-sum counts for `k` independent 4-bit digits. -/
def digitSumPoly : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => mulDigits16 (digitSumPoly k)

/-- Count of `k`-tuples of 4-bit digits summing to `s`. -/
def digitSumCount (k s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin 16)).filter (fun f => ∑ i : Fin k, (f i).val = s)).card

theorem digitSumCount_eq_poly (k : ℕ) :
    ∀ s : ℕ, digitSumCount k s = (digitSumPoly k).getD s 0 := by
  induction k with
  | zero =>
      intro s
      unfold digitSumCount digitSumPoly
      cases s with
      | zero => simp
      | succ s => simp
  | succ k ih =>
      intro s
      unfold digitSumCount digitSumPoly
      rw [getD_mulDigits16]
      let e : (Fin (k + 1) → Fin 16) ≃ Fin 16 × (Fin k → Fin 16) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by
            funext i
            cases i using Fin.cases <;> rfl
          right_inv := fun ⟨a, g⟩ => by
            ext <;> simp }
      have hcard :
          ((Finset.univ : Finset (Fin (k + 1) → Fin 16)).filter
            (fun f => ∑ i : Fin (k + 1), (f i).val = s)).card =
          ((Finset.univ : Finset (Fin 16 × (Fin k → Fin 16))).filter
            (fun p => p.1.val + ∑ i : Fin k, (p.2 i).val = s)).card := by
        refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          rw [Fin.sum_univ_succ] at hf
          exact hf
        · intro f₁ _ f₂ _ h
          exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [Fin.sum_univ_succ]
          simpa [e] using hp
      rw [hcard]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hle : d.val ≤ s
      · rw [if_pos hle, ← ih (s - d.val)]
        unfold digitSumCount
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hiff : (d.val + ∑ i : Fin k, (g i).val = s) ↔ (∑ i : Fin k, (g i).val = s - d.val) := by
          omega
        simp [hiff]
      · rw [if_neg hle]
        refine Finset.sum_eq_zero fun g _ => ?_
        have hne : ¬ (d.val + ∑ i : Fin k, (g i).val = s) := by omega
        simp [hne]

/-- Exact count of 32-digit tuples summing to `targetSum = 315`. -/
def targetSumCount : ℕ := (digitSumPoly numChains).getD targetSum 0

theorem targetSumCount_mul_ge : targetSumCount * 4240 ≥ 2 ^ 128 := by
  decide

theorem targetSumCount_pos : 0 < targetSumCount := by
  have h := targetSumCount_mul_ge
  omega

/-- Extract `k` 4-bit digits from a `4 * k`-bit vector, digit `i` at bits `[4*i, 4*i+4)`. -/
def vecToDigits {k : ℕ} (x : BitVec (4 * k)) : Fin k → Fin 16 :=
  fun i => ⟨(x.extractLsb' (4 * i.val) 4).toNat, BitVec.isLt _⟩

/-- Pack `k` 4-bit digits into a `4 * k`-bit vector, digit `i` at bits `[4*i, 4*i+4)`. -/
def digitsToVec : {k : ℕ} → (Fin k → Fin 16) → BitVec (4 * k)
  | 0, _ => 0#0
  | k + 1, f =>
      let hi : BitVec (4 * k) := digitsToVec (fun i : Fin k => f i.succ)
      let lo : BitVec 4 := BitVec.ofNat 4 (f 0).val
      (hi ++ lo).cast (by omega)

theorem vecToDigits_digitsToVec {k : ℕ} (f : Fin k → Fin 16) :
    vecToDigits (digitsToVec f) = f := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
      funext i
      cases i using Fin.cases with
      | zero =>
          apply Fin.ext
          change ((digitsToVec f).extractLsb' 0 4).toNat = (f 0).val
          have hbv : (digitsToVec f).extractLsb' 0 4 = BitVec.ofNat 4 (f 0).val := by
            apply BitVec.eq_of_getLsbD_eq
            intro j hj
            simp only [digitsToVec, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
              Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ite_true]
          rw [hbv, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (f 0).isLt
      | succ j =>
          have hih := congrFun (ih (fun r : Fin k => f r.succ)) j
          apply Fin.ext
          change ((digitsToVec f).extractLsb' (4 * (j.val + 1)) 4).toNat = (f j.succ).val
          have hbv : (digitsToVec f).extractLsb' (4 * (j.val + 1)) 4 =
              (digitsToVec (fun r : Fin k => f r.succ)).extractLsb' (4 * j.val) 4 := by
            apply BitVec.eq_of_getLsbD_eq
            intro b hb
            simp only [digitsToVec, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
              BitVec.getLsbD_cast, BitVec.getLsbD_append]
            have hnot : ¬ (4 * (j.val + 1) + b < 4) := by omega
            rw [if_neg hnot]
            congr 1; omega
          rw [hbv]
          exact congrArg Fin.val hih

theorem digitsToVec_vecToDigits {k : ℕ} (x : BitVec (4 * k)) :
    digitsToVec (vecToDigits x) = x := by
  induction k with
  | zero =>
      apply BitVec.eq_of_toNat_eq
      have h1 := (digitsToVec (vecToDigits x)).isLt
      have h2 := x.isLt
      omega
  | succ k ih =>
      let hi : BitVec (4 * k) := x.extractLsb' 4 (4 * k)
      have hvec : (fun i : Fin k => vecToDigits x i.succ) = vecToDigits hi := by
        funext i
        apply Fin.ext
        change (x.extractLsb' (4 * (i.val + 1)) 4).toNat = (hi.extractLsb' (4 * i.val) 4).toNat
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        simp only [hi, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
        have hlt : 4 * i.val + b < 4 * k := by have := i.isLt; omega
        rw [decide_eq_true hlt, Bool.true_and]
        congr 1; omega
      have hhi := ih hi
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [digitsToVec, hvec, hhi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hlt : b < 4
      · rw [if_pos hlt]
        have hbv : BitVec.ofNat 4 (vecToDigits x 0).val = x.extractLsb' 0 4 := by
          apply BitVec.eq_of_toNat_eq
          simp only [vecToDigits, Fin.val_zero, Nat.mul_zero, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (BitVec.isLt _)
        rw [hbv, BitVec.getLsbD_extractLsb']
        simp [hlt]
      · rw [if_neg hlt]
        simp only [hi, BitVec.getLsbD_extractLsb']
        have hlt2 : b - 4 < 4 * k := by omega
        rw [decide_eq_true hlt2, Bool.true_and, Nat.add_sub_cancel' (by omega)]

/-- Bijection between `BitVec 256` and `(Fin 32 → Fin 16) × BitVec 128`. -/
def splitHashEquiv : BitVec OptimalOTS.hashBits ≃ (Fin numChains → Fin 16) × BitVec 128 where
  toFun h := (vecToDigits (h.extractLsb' 0 (4 * numChains)), h.extractLsb' 128 128)
  invFun p := (p.2 ++ digitsToVec p.1).cast (by decide)
  left_inv h := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    dsimp only
    rw [BitVec.getLsbD_cast, digitsToVec_vecToDigits, BitVec.getLsbD_append]
    by_cases hlt : b < 4 * numChains
    · rw [if_pos hlt, BitVec.getLsbD_extractLsb']
      simp [hlt]
    · rw [if_neg hlt, BitVec.getLsbD_extractLsb']
      have hlt2 : b - 4 * numChains < 128 := by
        unfold OptimalOTS.hashBits numChains at *; omega
      have hsum : 128 + (b - 4 * numChains) = b := by unfold numChains at hlt ⊢; omega
      rw [decide_eq_true hlt2, Bool.true_and, hsum]
  right_inv p := by
    apply Prod.ext
    · dsimp only
      have hlo : ((p.2 ++ digitsToVec p.1).cast (by decide : 128 + 4 * numChains = OptimalOTS.hashBits)).extractLsb' 0 (4 * numChains) =
          digitsToVec p.1 := by
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add,
          BitVec.getLsbD_cast, BitVec.getLsbD_append, ite_true]
      rw [hlo, vecToDigits_digitsToVec]
    · apply BitVec.eq_of_getLsbD_eq
      intro b hb
      dsimp only
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        BitVec.getLsbD_cast, BitVec.getLsbD_append]
      have hnot : ¬ (128 + b < 4 * numChains) := by unfold numChains; omega
      have hsub : 128 + b - 4 * numChains = b := by unfold numChains; omega
      rw [if_neg hnot, hsub]

theorem extractDigit_eq_splitHashEquiv (h : BitVec OptimalOTS.hashBits) (i : Fin numChains) :
    extractDigit h i = ((splitHashEquiv h).1 i).val := by
  change (h.extractLsb' (4 * i.val) 4).toNat = ((h.extractLsb' 0 (4 * numChains)).extractLsb' (4 * i.val) 4).toNat
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add]
  have hlt : 4 * i.val + b < 4 * numChains := by have := i.isLt; omega
  rw [decide_eq_true hlt, Bool.true_and]

theorem digitSum_eq_splitHashEquiv (h : BitVec OptimalOTS.hashBits) :
    digitSum h = ∑ i : Fin numChains, ((splitHashEquiv h).1 i).val := by
  unfold digitSum
  rw [Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  exact extractDigit_eq_splitHashEquiv h i

set_option linter.constructorNameAsVariable false in
/-- Exact number of 256-bit hashes with `digitSum h = targetSum`. -/
theorem card_digitSum_eq_targetSum :
    ((Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter
      (fun h => digitSum h = targetSum)).card = targetSumCount * 2 ^ 128 := by
  have hcard :
      ((Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter
        (fun h => digitSum h = targetSum)).card =
      ((Finset.univ : Finset ((Fin numChains → Fin 16) × BitVec 128)).filter
        (fun p => ∑ i : Fin numChains, (p.1 i).val = targetSum)).card := by
    refine Finset.card_bij (fun h _ => splitHashEquiv h) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [← digitSum_eq_splitHashEquiv, hh]
    · intro h₁ _ h₂ _ heq
      exact splitHashEquiv.injective heq
    · intro p hp
      refine ⟨splitHashEquiv.symm p, ?_, splitHashEquiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [digitSum_eq_splitHashEquiv, splitHashEquiv.apply_symm_apply, hp]
  rw [hcard]
  have hprod :
      ((Finset.univ : Finset ((Fin numChains → Fin 16) × BitVec 128)).filter
        (fun p => ∑ i : Fin numChains, (p.1 i).val = targetSum)) =
      ((Finset.univ : Finset (Fin numChains → Fin 16)).filter
        (fun f => ∑ i : Fin numChains, (f i).val = targetSum)) ×ˢ
        (Finset.univ : Finset (BitVec 128)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_true]
  rw [hprod, Finset.card_product]
  have h1 : ((Finset.univ : Finset (Fin numChains → Fin 16)).filter
      (fun f => ∑ i : Fin numChains, (f i).val = targetSum)).card = targetSumCount := by
    exact digitSumCount_eq_poly numChains targetSum
  have h2 : (Finset.univ : Finset (BitVec 128)).card = 2 ^ 128 := by
    rw [Finset.card_univ]
    exact Fintype.card_congr (Equiv.mk (fun x : BitVec 128 => x.toFin)
      (fun n : Fin (2 ^ 128) => BitVec.ofFin n) BitVec.ofFin_toFin BitVec.toFin_ofFin) |>.trans
      (Fintype.card_fin _)
  rw [h1, h2]

end Submissions.UpperRiscvHint
