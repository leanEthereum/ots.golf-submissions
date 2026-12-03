import Submissions.UpperCompressions.HashH1Failure
import Submissions.UpperCompressions.ProofBundle11

/-! Signing failure after an arbitrary adaptive public program on the shared oracle. -/
noncomputable section
open scoped Classical BigOperators ENNReal
open OracleSpec OracleComp OracleComp.EvalDist
open OptimalOTS WeightedReplacement OptimalOTS.WeightedSampling
open OptimalOTS.Chain18Compact
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace CryptoOps.HashH1

attribute [local irreducible] Finset.univ Finset.filter hashBits msgBits

abbrev Table := BitVec (msgBits+86) → BitVec hashBits

theorem fixed_loop_failure {M : Nat} (decode : BitVec hashBits → Option (Fin M))
    (rank : Fin M → Nat) (m : Message) (row : Nonce 86 → BitVec hashBits)
    (c : Cache) (h : ∀ v, c ⟨msgBits+86,m++v⟩ = some (row v)) (k : Nat) :
    outE (loop 86 decode rank m k) c (fun z => if z = none then 1 else 0) =
      ENNReal.ofReal (fraction (fun v => decode (row v) = none) ^ k) := by
  rw [outE,run_loop_fixed_row 86 decode rank m row c h,E_map]
  let f := fun xs => if WeightedCompletion.selected (decode ∘ row) rank xs = none then (1:ℝ) else 0
  have hf : ∀ xs, 0 ≤ f xs := by intro xs; unfold f; split_ifs <;> norm_num
  have he := E_drawList_ofReal 86 k f hf
  have hsel := selector_failure_law (decode ∘ row) rank k
  change iidMean k f = (fraction fun v => decode (row v) = none)^k at hsel
  rw [← hsel]
  convert he using 1
  congr 1
  funext xs
  dsimp only [f,WeightedCompletion.selected,candidate,Function.comp_apply]
  split_ifs <;> simp_all

def rowDeficit (P : BitVec hashBits → Prop) (m : Message) (g : Table) : Prop :=
  empirical P (fun v : Nonce 86 => g (m ++ v)) ≤ fraction P - 1/(11000 * (L:ℝ))

theorem deficit_uniform (P : BitVec hashBits → Prop) :
    E ($ᵗ Table) (fun g => if ∃ m, rowDeficit P m g then 1 else 0) ≤
      (2:ℝ≥0∞)⁻¹^760 := by
  have hb (m : Message) :
      E ($ᵗ Table) (fun g => if rowDeficit P m g then 1 else 0) ≤ (2:ℝ≥0∞)⁻¹^1024 := by
    have h := E_table_deficit (fun v : BitVec 86 => m ++ v) (append_right_injective m)
      P (1/(11000*(2:ℝ)^20)) (by norm_num) (by norm_num)
    unfold rowDeficit
    rw [show (L:ℝ) = (2:ℝ)^20 by norm_num [L]]
    apply h.trans
    exact (ENNReal.ofReal_le_ofReal concrete_row_exponent).trans_eq (by
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num)
  have hu := E_finite_union ($ᵗ Table) (rowDeficit P) ((2:ℝ≥0∞)⁻¹^1024) hb
  refine le_trans (le_trans (E_mono _ ?_) hu) ?_
  · intro g
    by_cases h : ∃ m, rowDeficit P m g <;> simp only [if_pos,if_neg,h,le_refl]
  have hcard : Fintype.card Message = 2^256 := by norm_num [Message,msgBits]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ≥0∞)^264 * (2:ℝ≥0∞)⁻¹^1024 :=
      mul_le_mul' (pow_le_pow_right₀ (by norm_num) (by decide : 256 ≤ 264)) le_rfl
    _ = _ := by
      rw [show (1024:ℕ) = 264+760 by decide,pow_add,← mul_assoc,← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),one_pow,one_mul]

theorem complement_fraction {D : Type} [Fintype D] [Nonempty D] (P : D → Prop) :
    fraction (fun x => ¬ P x) = 1 - fraction P := by
  unfold fraction uniformMean
  rw [eq_sub_iff_add_eq, ← add_div]
  have hs : (∑ x : D, if ¬ P x then (1 : ℝ) else 0) +
      (∑ x : D, if P x then (1 : ℝ) else 0) = Fintype.card D := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : D, (1 : ℝ) := Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
      _ = _ := by simp
  convert div_self (show (Fintype.card D : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero) using 1
  congr 1
  convert hs using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P x <;> simp [h]

/-- The prefix and signer are executed as one shared-oracle program. A prefix
may choose its message after reading the public index table or other domains.
The initial cache may already contain arbitrary non-index planted entries. -/
theorem adaptive_loop_failure {M : Nat} (decode : BitVec hashBits → Option (Fin M))
    (rank : Fin M → Nat)
    (hmass : fraction (fun y => decode y ≠ none) = (acceptedAliases:ℝ)/R)
    {α : Type} (choose : OracleComp Spec α) (message : α → Message)
    (c : Cache) (hc : ∀ x : BitVec (msgBits+86), c ⟨msgBits+86,x⟩ = none) :
    outE (choose >>= fun a => loop 86 decode rank (message a) L) c
        (fun z => if z = none then 1 else 0) ≤
      ENNReal.ofReal (((2:ℝ)^129)⁻¹) + (2:ℝ≥0∞)⁻¹^760 := by
  let P := fun y => decode y ≠ none
  let bad := fun g => ∃ m, rowDeficit P m g
  let η := ENNReal.ofReal (((2:ℝ)^129)⁻¹)
  rw [outE_finite_preload (lengthSlice (msgBits+86))]
  calc
    _ ≤ E ($ᵗ Table) (fun g => η + (if bad g then 1 else 0)) := by
      apply E_mono
      intro g
      by_cases hb : bad g
      · rw [if_pos hb]
        exact (E_le_one _ (fun p => by dsimp only; split_ifs <;> norm_num)).trans le_add_self
      · rw [if_neg hb,add_zero]
        rw [outE,run_bind,E_bind]
        refine le_trans ?_ (E_const_le (run choose ((lengthSlice (msgBits+86)).preload c g)) η)
        apply expectedValue_mono_of_support
        intro p hp
        let m := message p.1
        let row := fun v : Nonce 86 => g (m ++ v)
        have hrow : ∀ v, p.2 ⟨msgBits+86,m++v⟩ = some (row v) :=
          fun v => sub_of_mem_support_run choose _ p hp _ _ (preload_complete_initial _ c hc g _)
        change outE (loop 86 decode rank m L) p.2 (fun z => if z = none then 1 else 0) ≤ η
        rw [fixed_loop_failure decode rank m row p.2 hrow L]
        apply ENNReal.ofReal_le_ofReal
        refine le_trans ?_ failurePower.le
        have hgood : ¬ rowDeficit P m g := fun h => hb ⟨m,h⟩
        have hr : fraction P - 1/(11000*(L:ℝ)) < fraction (P ∘ row) := lt_of_not_ge hgood
        have hcomp : fraction (fun v => decode (row v) = none) = 1-fraction (P ∘ row) := by
          rw [← complement_fraction]
          congr 1
          funext v
          simp [P]
        apply pow_le_pow_left₀
        · unfold fraction uniformMean
          positivity
        · rw [hcomp]
          change fraction P = _ at hmass
          unfold failureBase
          linarith
    _ ≤ _ := by
      calc
        _ = E ($ᵗ Table) (fun _ => η) + E ($ᵗ Table) (fun g => if bad g then 1 else 0) := by
          simp only [E,expectedValue_def,mul_add,ENNReal.tsum_add]
        _ ≤ _ := add_le_add (E_const_le _ _) (deficit_uniform P)

end CryptoOps.HashH1
