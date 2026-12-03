import Submissions.UpperCompressions.HashH1AdaptiveFailure
import Submissions.UpperCompressions.LongChain91Codec

noncomputable section
open scoped Classical BigOperators ENNReal
open OracleSpec OracleComp OracleComp.EvalDist
open OptimalOTS WeightedReplacement OptimalOTS.WeightedSampling OptimalOTS.Chain18Compact
open OptimalOTS.WeightedConstruction
set_option maxRecDepth 100000
namespace CryptoOps.HashH1
variable [LongChain91Schedule.ScheduleMaps]
attribute [local irreducible] Finset.univ Finset.filter

theorem acceptance_fraction :
    fraction (fun y : BitVec 256 => LongChain91Schedule.decode y ≠ none) =
      (acceptedAliases : ℝ) / R := by
  calc
    _ = uniformMean (fun y : BitVec 256 => if (LongChain91Schedule.decode y).isSome then 1 else 0) := by
      unfold fraction
      apply congrArg uniformMean
      funext y
      cases e : LongChain91Schedule.decode y <;> simp [e]
    _ = _ := (WeightedCompletion.uniformMean_indicator
      (fun y : BitVec 256 => (LongChain91Schedule.decode y).isSome = true)).trans (by
        rw [LongChain91Schedule.accepted_count,Fintype.card_bitVec]
        rfl)

/-- The actual shared-cache signer-failure contribution after an arbitrary
adaptive prefix, for the 160-tier schedule and its canonical rank/alias maps. -/
theorem signing_failure_after_choose {α : Type} (choose : OracleComp Spec α)
    (message : α → Message) (c : Cache)
    (hc : ∀ x : BitVec (msgBits+86), c ⟨msgBits+86,x⟩ = none) :
    E (run choose c) (fun p =>
      outE (loop 86 LongChain91Schedule.decode (fun i => (LongChain91Schedule.tier i).val)
          (message p.1) L) p.2 (fun z => if z = none then 1 else 0)) ≤
      ENNReal.ofReal (((2:ℝ)^129)⁻¹) + (2:ℝ≥0∞)⁻¹^760 := by
  simpa only [outE,run_bind,E_bind] using adaptive_loop_failure LongChain91Schedule.decode
    (fun i => (LongChain91Schedule.tier i).val) acceptance_fraction choose message c hc

def jointReserve : ℝ≥0∞ := ENNReal.ofReal (((2:ℝ)^129)⁻¹) + (2:ℝ≥0∞)⁻¹^760

theorem jointReserve_le (B : Nat) (hB : 1386 ≤ B) :
    jointReserve ≤ ENNReal.ofReal (kappa * (B:ℝ)/4000) := by
  have hc : ((2:ℝ)^760)⁻¹ ≤ ((2:ℝ)^131)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by decide : 131 ≤ 760))
  have hb : (1386:ℝ) ≤ B := by exact_mod_cast hB
  have hk : (0:ℝ) ≤ kappa := by unfold kappa; positivity
  have hnum : ((2:ℝ)^129)⁻¹ + ((2:ℝ)^131)⁻¹ ≤ kappa * 1386 / 4000 := by
    norm_num [kappa]
  have h := ENNReal.ofReal_le_ofReal ((add_le_add (le_refl (((2:ℝ)^129)⁻¹)) hc).trans
    (hnum.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk) (by norm_num))))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ)<2^760),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat,ENNReal.inv_pow] at h
  exact h

end CryptoOps.HashH1
