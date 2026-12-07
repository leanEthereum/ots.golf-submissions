import Submissions.LowerGenerality1.AveragedSearch
import Submissions.LowerGenerality1.AveragedSigning
import Submissions.LowerGenerality1.Patterns

/-! Dominance-poset averaging over source-dependent reconstruction patterns.

For any finite poset of size at most `K_all` and antichain width at most `K_ac`, combining
Cauchy--Schwarz on the diagonal with an inductive Motzkin--Straus bound on comparable pairs
forces the sum of down-set sizes to grow quadratically with coefficient `(1 / K_all + 1 / K_ac) / 2`.
Splitting indices into heavy (`|domPattern i| ≥ 2^20`) and light (`|domPattern i| < 2^20`) parts
yields a uniform lower bound on the averaged search success rate.
-/

open OracleSpec OracleComp OracleComp.EvalDist ENNReal
noncomputable section
open scoped Classical
set_option maxRecDepth 4096

namespace OptimalOTS.AveragedCounting

open OptimalOTS.Dag

private theorem card_fin_numCuts : Fintype.card (Fin numCuts) = 2 ^ 115 := by
  rw [Fintype.card_fin]
  rfl

private theorem choose_130_41 :
    Nat.choose 130 41 = 11710378991863102913553189794796000 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

private theorem choose_131_42 :
    Nat.choose 131 42 = 36525229712715868611320663407578000 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

private theorem rate_nonneg_trials : 0 ≤ FreshSign.rate trials :=
  FreshSign.rate_nonneg
    (by norm_num [nonceBits, idxBits, numCuts, trials, idxCost, blockCost, signBudget, msgBits, blockBits]) _

attribute [local irreducible] Nat.choose hashBits blockBits pkBits msgBits securityBits
  maxSignatureBits keygenBudget signBudget nonceBits idxBits numCuts trials

private theorem sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  · have h := Finset.sq_sum_div_le_sum_sq_div s f (g := fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_one] at h
    have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    exact ((div_le_iff₀ hpos).mp h).trans_eq (mul_comm _ _)

/-- Inductive Motzkin--Straus bound for a finite partial order of bounded antichain width:
if every antichain in `P` has size at most `k`, then the comparable-pair quadratic form is at
least `(∑ x ∈ P, w x)^2 / k`. -/
theorem comparable_sum_ge {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α]
    (P : Finset α) (k : ℕ) (w : α → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x)
    (hk : ∀ F ⊆ P, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (x ≤ y)) → F.card ≤ k) :
    (∑ x ∈ P, w x) ^ 2 ≤
      (k : ℝ) * ∑ x ∈ P, ∑ y ∈ P, if x ≤ y ∨ y ≤ x then w x * w y else 0 := by
  let Q : (α → ℝ) → ℝ := fun f =>
    ∑ x ∈ P, ∑ y ∈ P, if x ≤ y ∨ y ≤ x then f x * f y else 0
  let c : α → α → ℝ := fun x y => if x ≤ y ∨ y ≤ x then 1 else 0
  suffices h : ∀ n : ℕ, ∀ f : α → ℝ, (∀ x ∈ P, 0 ≤ f x) →
      (P.filter fun x => f x ≠ 0).card = n →
      (∑ x ∈ P, f x) ^ 2 ≤ (k : ℝ) * Q f from h _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hcard
    let S := P.filter fun x => f x ≠ 0
    by_cases hac : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (x ≤ y)
    · have hSk : S.card ≤ k := hk S (Finset.filter_subset _ _) hac
      have hsum_eq : ∑ x ∈ P, f x = ∑ x ∈ S, f x := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hxS
        simp only [Finset.mem_filter, hx, true_and, not_not] at hxS
        exact hxS
      have hdiag : ∑ x ∈ S, f x ^ 2 ≤ Q f := by
        calc ∑ x ∈ S, f x ^ 2
            ≤ ∑ x ∈ P, f x ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => sq_nonneg _)
          _ ≤ Q f := by
              apply Finset.sum_le_sum
              intro x hx
              have hle := Finset.single_le_sum
                (f := fun y => if x ≤ y ∨ y ≤ x then f x * f y else 0)
                (fun y hy => by
                  split_ifs
                  · exact mul_nonneg (hf x hx) (hf y hy)
                  · exact le_rfl) hx
              simpa [sq] using hle
      have hcs : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 :=
        sq_sum_le_card_mul_sum_sq' S f
      calc (∑ x ∈ P, f x) ^ 2 = (∑ x ∈ S, f x) ^ 2 := by rw [hsum_eq]
        _ ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := hcs
        _ ≤ (k : ℝ) * ∑ x ∈ S, f x ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSk)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ (k : ℝ) * Q f := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)
    · push Not at hac
      obtain ⟨u, huS, v, hvS, huv, hle⟩ := hac
      have huP : u ∈ P := (Finset.mem_filter.mp huS).1
      have hvP : v ∈ P := (Finset.mem_filter.mp hvS).1
      have hfu : 0 ≤ f u := hf u huP
      have hfv : 0 ≤ f v := hf v hvP
      let δ : α → ℝ := fun x => (if x = v then 1 else 0) - (if x = u then 1 else 0)
      let ft : ℝ → α → ℝ := fun t x => f x + t * δ x
      have hdelta : ∀ g : α → ℝ, ∑ x ∈ P, g x * δ x = g v - g u := by
        intro g
        have h1 : ∀ x ∈ P, g x * δ x =
            (if x = v then g x else 0) - (if x = u then g x else 0) := by
          intro x _
          dsimp only [δ]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
          Finset.sum_ite_eq' P v g, if_pos hvP, Finset.sum_ite_eq' P u g, if_pos huP]
      have hsum_ft : ∀ t : ℝ, ∑ x ∈ P, ft t x = ∑ x ∈ P, f x := by
        intro t
        have h0 : ∑ x ∈ P, δ x = 0 := by simpa using hdelta (fun _ => 1)
        simp only [ft, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
      let L : ℝ := ∑ x ∈ P, ∑ y ∈ P, (c x y * f x * δ y + c x y * δ x * f y)
      have hA : ∑ x ∈ P, ∑ y ∈ P, c x y * δ x * δ y = 0 := by
        have h1 : ∀ x ∈ P, ∑ y ∈ P, c x y * δ x * δ y = (c x v - c x u) * δ x := by
          intro x _
          calc ∑ y ∈ P, c x y * δ x * δ y
              = ∑ y ∈ P, (c x y * δ y) * δ x :=
                Finset.sum_congr rfl fun y _ => by ring
            _ = (∑ y ∈ P, c x y * δ y) * δ x := (Finset.sum_mul ..).symm
            _ = (c x v - c x u) * δ x := by rw [hdelta (c x)]
        rw [Finset.sum_congr rfl h1, hdelta (fun x => c x v - c x u)]
        have hvv : c v v = 1 := by simp [c]
        have hvu : c v u = 1 := by simp [c, hle]
        have huv' : c u v = 1 := by simp [c, hle]
        have huu : c u u = 1 := by simp [c]
        linarith
      have hQ_ft : ∀ t : ℝ, Q (ft t) = Q f + t * L := by
        intro t
        have hexp : ∀ x ∈ P, ∀ y ∈ P,
            (if x ≤ y ∨ y ≤ x then ft t x * ft t y else 0) =
            (if x ≤ y ∨ y ≤ x then f x * f y else 0) +
            t * (c x y * f x * δ y + c x y * δ x * f y) +
            t ^ 2 * (c x y * δ x * δ y) := by
          intro x _ y _
          dsimp only [ft, c]
          split_ifs <;> ring
        calc Q (ft t)
            = ∑ x ∈ P, ∑ y ∈ P,
                ((if x ≤ y ∨ y ≤ x then f x * f y else 0) +
                t * (c x y * f x * δ y + c x y * δ x * f y) +
                t ^ 2 * (c x y * δ x * δ y)) :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hexp x hx y hy
          _ = Q f + t * L + t ^ 2 * ∑ x ∈ P, ∑ y ∈ P, c x y * δ x * δ y := by
              simp only [Q, L, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = Q f + t * L := by rw [hA, mul_zero, add_zero]
      rcases le_total L 0 with hL | hL
      · let f₁ := ft (f u)
        have hf₁ : ∀ x ∈ P, 0 ≤ f₁ x := by
          intro x hx
          dsimp only [f₁, ft, δ]
          split_ifs with hxv hxu hxu'
          · subst hxv; exact (huv hxu.symm).elim
          · linarith [hf x hx]
          · subst hxu'; linarith
          · linarith [hf x hx]
        have hsub₁ : (P.filter fun x => f₁ x ≠ 0) ⊆ S.erase u := by
          intro x hx
          obtain ⟨hxP, hne⟩ := Finset.mem_filter.mp hx
          have hxu : x ≠ u := by
            intro he; subst he
            apply hne
            dsimp only [f₁, ft, δ]
            rw [if_neg huv, if_pos rfl]
            ring
          refine Finset.mem_erase.mpr ⟨hxu, ?_⟩
          by_cases hxv : x = v
          · exact hxv ▸ hvS
          · refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
            simpa [f₁, ft, δ, hxv, hxu] using hne
        have hlt₁ : (P.filter fun x => f₁ x ≠ 0).card < n := by
          rw [← hcard]
          exact (Finset.card_le_card hsub₁).trans_lt (Finset.card_erase_lt_of_mem huS)
        have hQ₁ : Q f₁ ≤ Q f := by
          rw [hQ_ft (f u)]
          nlinarith
        calc (∑ x ∈ P, f x) ^ 2 = (∑ x ∈ P, f₁ x) ^ 2 := by rw [hsum_ft (f u)]
          _ ≤ (k : ℝ) * Q f₁ := ih _ hlt₁ f₁ hf₁ rfl
          _ ≤ (k : ℝ) * Q f := mul_le_mul_of_nonneg_left hQ₁ (Nat.cast_nonneg _)
      · let f₂ := ft (-f v)
        have hf₂ : ∀ x ∈ P, 0 ≤ f₂ x := by
          intro x hx
          dsimp only [f₂, ft, δ]
          split_ifs with hxv hxu
          · subst hxv; exact (huv hxu.symm).elim
          · subst hxv; linarith
          · linarith [hf x hx]
          · linarith [hf x hx]
        have hsub₂ : (P.filter fun x => f₂ x ≠ 0) ⊆ S.erase v := by
          intro x hx
          obtain ⟨hxP, hne⟩ := Finset.mem_filter.mp hx
          have hxv : x ≠ v := by
            intro he; subst he
            apply hne
            dsimp only [f₂, ft, δ]
            rw [if_pos rfl, if_neg huv.symm]
            ring
          refine Finset.mem_erase.mpr ⟨hxv, ?_⟩
          by_cases hxu : x = u
          · exact hxu ▸ huS
          · refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
            simpa [f₂, ft, δ, hxv, hxu] using hne
        have hlt₂ : (P.filter fun x => f₂ x ≠ 0).card < n := by
          rw [← hcard]
          exact (Finset.card_le_card hsub₂).trans_lt (Finset.card_erase_lt_of_mem hvS)
        have hQ₂ : Q f₂ ≤ Q f := by
          rw [hQ_ft (-f v)]
          nlinarith
        calc (∑ x ∈ P, f x) ^ 2 = (∑ x ∈ P, f₂ x) ^ 2 := by rw [hsum_ft (-f v)]
          _ ≤ (k : ℝ) * Q f₂ := ih _ hlt₂ f₂ hf₂ rfl
          _ ≤ (k : ℝ) * Q f := mul_le_mul_of_nonneg_left hQ₂ (Nat.cast_nonneg _)

/-- Exact identity splitting twice the weighted down-set sum into diagonal and comparable pairs. -/
theorem two_mul_down_sum_eq {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α]
    (P : Finset α) (w : α → ℝ) :
    2 * ∑ x ∈ P, w x * (∑ y ∈ P, if y ≤ x then w y else 0) =
      (∑ x ∈ P, w x ^ 2) +
        ∑ x ∈ P, ∑ y ∈ P, if x ≤ y ∨ y ≤ x then w x * w y else 0 := by
  have hL1 : ∑ x ∈ P, w x * (∑ y ∈ P, if y ≤ x then w y else 0) =
      ∑ x ∈ P, ∑ y ∈ P, if y ≤ x then w x * w y else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hL2 : ∑ x ∈ P, ∑ y ∈ P, (if y ≤ x then w x * w y else 0) =
      ∑ x ∈ P, ∑ y ∈ P, (if x ≤ y then w x * w y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hdiag : ∑ x ∈ P, w x ^ 2 =
      ∑ x ∈ P, ∑ y ∈ P, if x = y then w x * w y else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq P x (fun y => w x * w y), if_pos hx, sq]
  rw [hL1, two_mul]
  conv_lhs => rhs; rw [hL2]
  rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h1 : y ≤ x
    · have h2 : ¬ (x ≤ y) := fun h2 => hxy (le_antisymm h2 h1)
      simp [hxy, h1, h2]
    · by_cases h2 : x ≤ y
      · simp [hxy, h1, h2]
      · simp [hxy, h1, h2]

/-- Quadratic lower bound on the sum of dominated-pattern cardinalities over any index subset. -/
theorem domPattern_sum_ge (S : Scheme) (L : Finset (Fin numCuts))
    {Kall Kac : ℕ} (hKall_pos : 0 < Kall) (hKac_pos : 0 < Kac)
    (hcount : (Finset.univ.image S.secretHashPattern).card ≤ Kall)
    (hac : ∀ F ⊆ Finset.univ.image S.secretHashPattern,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) → F.card ≤ Kac) :
    (L.card : ℝ) ^ 2 / 2 * (1 / (Kall : ℝ) + 1 / (Kac : ℝ)) ≤
      ∑ i ∈ L, ((S.domPattern i).card : ℝ) := by
  let P := Finset.univ.image S.secretHashPattern
  let w : Finset (Fin S.graph.size) → ℝ := fun A =>
    ((L.filter fun i => S.secretHashPattern i = A).card : ℝ)
  have hmaps : ∀ i ∈ L, S.secretHashPattern i ∈ P := fun i _ =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsum_w : ∑ A ∈ P, w A = (L.card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast h.symm
  have hdown_card : ∀ A ∈ P,
      ((L.filter fun j => S.secretHashPattern j ⊆ A).card : ℝ) =
        ∑ B ∈ P, if B ≤ A then w B else 0 := by
    intro A _
    let LA := L.filter fun j => S.secretHashPattern j ⊆ A
    have hmapsA : ∀ j ∈ LA, S.secretHashPattern j ∈ P.filter (· ⊆ A) := by
      intro j hj
      obtain ⟨hjL, hsub⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hmaps j hjL, hsub⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmapsA
    have hcongr : ∀ B ∈ P.filter (· ⊆ A),
        (LA.filter fun j => S.secretHashPattern j = B).card =
          (L.filter fun j => S.secretHashPattern j = B).card := by
      intro B hB
      congr 1
      ext j
      simp only [LA, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hjL, _⟩, hjeq⟩; exact ⟨hjL, hjeq⟩
      · rintro ⟨hjL, hjeq⟩
        exact ⟨⟨hjL, hjeq ▸ (Finset.mem_filter.mp hB).2⟩, hjeq⟩
    have hnat : LA.card = ∑ B ∈ P.filter (· ⊆ A), (L.filter fun j => S.secretHashPattern j = B).card := by
      rw [hfib]
      exact Finset.sum_congr rfl hcongr
    have hreal : (LA.card : ℝ) = ∑ B ∈ P.filter (· ⊆ A), w B := by
      rw [hnat, Nat.cast_sum]
    rw [hreal, Finset.sum_filter]
  have hdom_le : ∑ A ∈ P, w A * (∑ B ∈ P, if B ≤ A then w B else 0) ≤
      ∑ i ∈ L, ((S.domPattern i).card : ℝ) := by
    have hgroup : ∑ i ∈ L, ((L.filter fun j => S.secretHashPattern j ⊆ S.secretHashPattern i).card : ℝ) =
        ∑ A ∈ P, w A * (∑ B ∈ P, if B ≤ A then w B else 0) := by
      have hf := Finset.sum_fiberwise_of_maps_to'
        (s := L) (t := P) (g := S.secretHashPattern) hmaps
        (fun A => ((L.filter fun j => S.secretHashPattern j ⊆ A).card : ℝ))
      rw [← hf]
      refine Finset.sum_congr rfl fun A hA => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hdown_card A hA]
    rw [← hgroup]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.cast_le.mpr (Finset.card_le_card (fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩))
  have hcs_diag : (L.card : ℝ) ^ 2 / (Kall : ℝ) ≤ ∑ A ∈ P, w A ^ 2 := by
    have hKall_posR : (0 : ℝ) < Kall := Nat.cast_pos.mpr hKall_pos
    rw [div_le_iff₀ hKall_posR]
    calc (L.card : ℝ) ^ 2 = (∑ A ∈ P, w A) ^ 2 := by rw [hsum_w]
      _ ≤ (P.card : ℝ) * ∑ A ∈ P, w A ^ 2 := sq_sum_le_card_mul_sum_sq' P w
      _ ≤ (Kall : ℝ) * ∑ A ∈ P, w A ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ A ∈ P, w A ^ 2) * (Kall : ℝ) := mul_comm _ _
  have hms : (L.card : ℝ) ^ 2 / (Kac : ℝ) ≤
      ∑ A ∈ P, ∑ B ∈ P, if A ≤ B ∨ B ≤ A then w A * w B else 0 := by
    have hKac_posR : (0 : ℝ) < Kac := Nat.cast_pos.mpr hKac_pos
    rw [div_le_iff₀ hKac_posR]
    have hcmp := comparable_sum_ge P Kac w (fun _ _ => Nat.cast_nonneg _) hac
    rw [hsum_w, mul_comm] at hcmp
    exact hcmp
  have htwo := two_mul_down_sum_eq P w
  have hcomb : (L.card : ℝ) ^ 2 / 2 * (1 / (Kall : ℝ) + 1 / (Kac : ℝ)) ≤
      ∑ A ∈ P, w A * (∑ B ∈ P, if B ≤ A then w B else 0) := by
    have hsum2 : (L.card : ℝ) ^ 2 / (Kall : ℝ) + (L.card : ℝ) ^ 2 / (Kac : ℝ) ≤
        2 * ∑ A ∈ P, w A * (∑ B ∈ P, if B ≤ A then w B else 0) := by
      rw [htwo]
      exact add_le_add hcs_diag hms
    have heq : (L.card : ℝ) ^ 2 / 2 * (1 / (Kall : ℝ) + 1 / (Kac : ℝ)) =
        ((L.card : ℝ) ^ 2 / (Kall : ℝ) + (L.card : ℝ) ^ 2 / (Kac : ℝ)) / 2 := by
      ring
    linarith
  exact hcomb.trans hdom_le

theorem paper_weighted_rate_ge (S : Scheme)
    (hcount : (Finset.univ.image S.secretHashPattern).card ≤ Nat.choose 131 42)
    (hac : ∀ F ⊆ Finset.univ.image S.secretHashPattern,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) → F.card ≤ Nat.choose 130 41) :
    (9 / 2 ^ 30 : ℝ≥0∞) ≤
      ENNReal.ofReal (FreshSign.rate trials) *
        ∑ i, AveragedSearch.hitRate (S.domPattern i).card := by
  let D : ℝ := 2 ^ 28
  let T : ℝ := 2 ^ 20
  let H := Finset.univ.filter fun i : Fin numCuts => (2 ^ 20 : ℕ) ≤ (S.domPattern i).card
  let L := Finset.univ.filter fun i : Fin numCuts => ¬ ((2 ^ 20 : ℕ) ≤ (S.domPattern i).card)
  have hHL : H.card + L.card = 2 ^ 115 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin numCuts)))
      (p := fun i => (2 ^ 20 : ℕ) ≤ (S.domPattern i).card)
    rw [Finset.card_univ, card_fin_numCuts] at h
    exact h
  have hterm_nonneg : ∀ i : Fin numCuts,
      0 ≤ ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := fun i =>
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hreal : (9 / 2 ^ 30 : ℝ) ≤
      (128 : ℝ) / (129 * 2 ^ 115) *
        ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := by
    by_cases hH : (2 ^ 97 : ℕ) ≤ H.card
    · have hsum_H : (2 ^ 97 : ℝ) * (T / (D + T)) ≤
          ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := by
        have hmono : ∀ i ∈ H, T / (D + T) ≤
            ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := by
          intro i hi
          have hki : T ≤ ((S.domPattern i).card : ℝ) := by
            have h : (2 ^ 20 : ℕ) ≤ (S.domPattern i).card := (Finset.mem_filter.mp hi).2
            have h' : ((2 ^ 20 : ℕ) : ℝ) ≤ ((S.domPattern i).card : ℝ) := Nat.cast_le.mpr h
            simpa only [T, Nat.cast_pow, Nat.cast_ofNat] using h'
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hH_real : (2 ^ 97 : ℝ) ≤ (H.card : ℝ) := by
          have h' : ((2 ^ 97 : ℕ) : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr hH
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h'
        calc (2 ^ 97 : ℝ) * (T / (D + T))
            ≤ (H.card : ℝ) * (T / (D + T)) :=
              mul_le_mul_of_nonneg_right hH_real (by positivity)
          _ = ∑ _i ∈ H, T / (D + T) := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ H, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) :=
              Finset.sum_le_sum hmono
          _ ≤ ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => hterm_nonneg i)
      have hnum : (9 / 2 ^ 30 : ℝ) ≤
          (128 : ℝ) / (129 * 2 ^ 115) * ((2 ^ 97 : ℝ) * (T / (D + T))) := by
        norm_num [D, T]
      exact hnum.trans (mul_le_mul_of_nonneg_left hsum_H (by positivity))
    · have hL_nat : 2 ^ 115 - 2 ^ 97 ≤ L.card := by omega
      have hL_real : (2 ^ 115 - 2 ^ 97 : ℝ) ≤ (L.card : ℝ) := by
        have h : ((2 ^ 115 - 2 ^ 97 : ℕ) : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr hL_nat
        rw [Nat.cast_sub (show 2 ^ 97 ≤ 2 ^ 115 by norm_num)] at h
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have hdom := domPattern_sum_ge S L
        (Kall := Nat.choose 131 42) (Kac := Nat.choose 130 41)
        (by rw [choose_131_42]; norm_num) (by rw [choose_130_41]; norm_num) hcount hac
      have hL_sq : (2 ^ 115 - 2 ^ 97 : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hL_real 2
      have hsum_L : ((2 ^ 115 - 2 ^ 97 : ℝ) ^ 2 / 2 *
            (1 / ((Nat.choose 131 42 : ℕ) : ℝ) + 1 / ((Nat.choose 130 41 : ℕ) : ℝ))) / (D + T) ≤
          ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := by
        have hlight : ∀ i ∈ L, ((S.domPattern i).card : ℝ) / (D + T) ≤
            ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) := by
          intro i hi
          have hlt : (S.domPattern i).card < 2 ^ 20 := by
            have h := (Finset.mem_filter.mp hi).2
            omega
          have hltR : ((S.domPattern i).card : ℝ) ≤ T := by
            have h' : ((S.domPattern i).card : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
            simpa only [T, Nat.cast_pow, Nat.cast_ofNat] using h'
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
        calc ((2 ^ 115 - 2 ^ 97 : ℝ) ^ 2 / 2 *
                (1 / ((Nat.choose 131 42 : ℕ) : ℝ) + 1 / ((Nat.choose 130 41 : ℕ) : ℝ))) / (D + T)
            ≤ ((L.card : ℝ) ^ 2 / 2 *
                (1 / ((Nat.choose 131 42 : ℕ) : ℝ) + 1 / ((Nat.choose 130 41 : ℕ) : ℝ))) / (D + T) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (∑ i ∈ L, ((S.domPattern i).card : ℝ)) / (D + T) :=
              div_le_div_of_nonneg_right hdom (by positivity)
          _ = ∑ i ∈ L, ((S.domPattern i).card : ℝ) / (D + T) := Finset.sum_div ..
          _ ≤ ∑ i ∈ L, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) :=
              Finset.sum_le_sum hlight
          _ ≤ ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => hterm_nonneg i)
      have hnum : (9 / 2 ^ 30 : ℝ) ≤
          (128 : ℝ) / (129 * 2 ^ 115) *
            (((2 ^ 115 - 2 ^ 97 : ℝ) ^ 2 / 2 *
              (1 / ((Nat.choose 131 42 : ℕ) : ℝ) + 1 / ((Nat.choose 130 41 : ℕ) : ℝ))) / (D + T)) := by
        rw [choose_131_42, choose_130_41]
        norm_num [D, T]
      exact hnum.trans (mul_le_mul_of_nonneg_left hsum_L (by positivity))
  have hmul : (9 / 2 ^ 30 : ℝ) ≤
      FreshSign.rate trials *
        ∑ i : Fin numCuts, ((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card) :=
    hreal.trans (mul_le_mul_of_nonneg_right AveragedSigning.paper_rate_ge
      (Finset.sum_nonneg fun i _ => hterm_nonneg i))
  have h := ENNReal.ofReal_le_ofReal hmul
  rw [ENNReal.ofReal_mul rate_nonneg_trials,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm_nonneg i)] at h
  have he : ∀ i : Fin numCuts,
      ENNReal.ofReal (((S.domPattern i).card : ℝ) / (D + (S.domPattern i).card)) =
        AveragedSearch.hitRate (S.domPattern i).card := by
    intro i
    rw [ENNReal.ofReal_div_of_pos (add_pos_of_pos_of_nonneg (by positivity : (0 : ℝ) < D) (Nat.cast_nonneg _)),
      ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ D) (Nat.cast_nonneg _)]
    simp only [D, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, AveragedSearch.hitRate]
  simpa only [he, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h

end OptimalOTS.AveragedCounting
