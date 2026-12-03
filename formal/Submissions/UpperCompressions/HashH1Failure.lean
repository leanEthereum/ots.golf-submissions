import Submissions.UpperCompressions.CompactSchedule91
import Submissions.UpperCompressions.ProofBundle07

/-! Failure on a completed table. Every draw indexes the same table, including
repeated nonces. The selected message can depend on the entire completed table. -/
noncomputable section
open scoped Classical BigOperators ENNReal
open OracleSpec OracleComp OracleComp.EvalDist
open OptimalOTS WeightedReplacement OptimalOTS.WeightedSampling

namespace CryptoOps.HashH1
open OptimalOTS.Chain18Compact

def failureBase : ℝ := 1 - (acceptedAliases : ℝ) / R + 1 / (11000 * (L : ℝ))
def failureStart : Nat := (R - acceptedAliases) * R + Q ⌈/⌉ (11000 * L)

theorem failureBase_nonneg : 0 ≤ failureBase := by
  rw [failureBase, acceptedAliases_exact]
  norm_num [R,L]

theorem failureBase_le : failureBase ≤ (failureStart : ℝ) / Q := by
  rw [failureBase, failureStart, acceptedAliases_exact]
  have hround : Q ⌈/⌉ (11000 * L) = (Q + 11000 * L - 1) / (11000 * L) := by decide +kernel
  rw [hround]
  norm_num [R,L,Q]

theorem failureInteger : iterateUpper 20 failureStart * 2^129 < Q := by
  rw [failureStart, acceptedAliases_exact]
  decide +kernel

theorem failurePower : failureBase ^ L < ((2 : ℝ)^129)⁻¹ := by
  have h := iterateUpper_bound 20 failureStart failureBase_nonneg failureBase_le
  have hi : (iterateUpper 20 failureStart : ℝ) * 2^129 < Q := by exact_mod_cast failureInteger
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Q_pos
  apply lt_of_le_of_lt h
  rw [div_lt_iff₀ hQ, ← div_eq_inv_mul, lt_div_iff₀ (by norm_num)]
  exact hi

theorem selector_failure_law {D I : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [DecidableEq I] (table : D → Option I) (rank : I → Nat) (l : Nat) :
    iidMean l (fun xs => if WeightedCompletion.selected table rank xs = none then 1 else 0) =
      fraction (fun d => table d = none) ^ l := by
  rw [← iidMean_allPass (fun d => table d = none) l]
  apply congrArg (iidMean l)
  funext xs
  unfold allPass WeightedCompletion.selected
  simp only [select_none_iff, List.forall_mem_map]
  congr 1
  apply propext
  constructor <;> intro h d hd <;> specialize h d hd <;> cases e : table d <;> simp_all

/-- On the good-table event this is pointwise for all messages at once.
All adaptive choices or additional message-selection randomness are allowed. -/
theorem selected_failure_good {D I M : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [DecidableEq I] (table : M → D → Option I) (rank : I → Nat)
    (good : ∀ m, fraction (fun d => table m d = none) ≤ failureBase) (m : M) :
    iidMean L (fun xs => if WeightedCompletion.selected (table m) rank xs = none then 1 else 0) <
        ((2 : ℝ)^129)⁻¹ := by
  rw [selector_failure_law]
  apply lt_of_le_of_lt _ failurePower
  apply pow_le_pow_left₀ _ (good m)
  unfold fraction uniformMean
  positivity

theorem joint_bad_table_bound {T M : Type} (tables : ProbComp T)
    (choose : T → ProbComp M) (bad : T → Prop) (fail : T → M → ℝ≥0∞)
    (δ η : ℝ≥0∞) (hbad : E tables (fun t => if bad t then 1 else 0) ≤ δ)
    (hgood : ∀ t, ¬ bad t → ∀ m, fail t m ≤ η) (hunit : ∀ t m, fail t m ≤ 1) :
    E tables (fun t => E (choose t) (fail t)) ≤ η + δ := by
  calc
    _ ≤ E tables (fun t => η + (if bad t then 1 else 0)) := by
      apply E_mono
      intro t
      by_cases hb : bad t
      · rw [if_pos hb]
        exact (E_le_one _ (hunit t)).trans le_add_self
      · rw [if_neg hb,add_zero]
        exact (E_mono _ (hgood t hb)).trans (E_const_le _ _)
    _ ≤ η + δ := by
      calc
        _ = E tables (fun _ => η) + E tables (fun t => if bad t then 1 else 0) := by
          simp only [E, expectedValue_def, mul_add, ENNReal.tsum_add]
        _ ≤ _ := add_le_add (E_const_le _ _) hbad

theorem small_total : (10001/10000 : ℚ)*(65/64)*(2453/2500)+2/1000+1/4000 =
    319641889/320000000 := by norm_num
theorem large_total : (10001/10000 : ℚ)*(123/125)+(10001/10000)/98+1/1000+1/4000 =
    15244413/15312500 := by norm_num

end CryptoOps.HashH1
