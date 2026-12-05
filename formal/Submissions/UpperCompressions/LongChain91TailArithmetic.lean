import Submissions.UpperCompressions.LongChain91BudgetArithmetic
import Submissions.UpperCompressions.LongChain91Occupancy

/-!
# Negligible completion tails for the cost-91 proof

The simultaneous occupancy exception is paid once.  The row-completion error
may be paid once per remaining signing opportunity.  Even at the largest
budget both fit together inside one `kappa * B / 1000` reserve.
-/

noncomputable section

namespace OptimalOTS.WeightedConstruction.LongChain91TailArithmetic

open ENNReal

abbrev kappa : ℝ := LongChain91BudgetArithmetic.kappa

theorem completion_exception_margin (B : ℝ) (hB : 1390 ≤ B)
    (hcap : B ≤ (2 : ℝ)^127) (n : ℕ) (hn : 384 ≤ n) :
    ((2 : ℝ)^334)⁻¹ + (1 + B) * ((2 : ℝ)^n)⁻¹ ≤
      kappa * B / 1000 := by
  have hinv (n k : ℕ) (h : k ≤ n) :
      ((2 : ℝ)^n)⁻¹ ≤ ((2 : ℝ)^k)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ (by norm_num) h
  have hocc := hinv 334 256 (by decide)
  have htab := hinv n 384 hn
  have hp : 0 ≤ 1 + B := by linarith
  have hb : 1 + B ≤ (2 : ℝ)^128 := by linarith
  have hterm := mul_le_mul htab hb hp
    (show (0 : ℝ) ≤ ((2 : ℝ)^384)⁻¹ by positivity)
  have he : ((2 : ℝ)^384)⁻¹ * (2 : ℝ)^128 =
      ((2 : ℝ)^256)⁻¹ := by
    rw [show (384 : ℕ) = 256 + 128 by omega, pow_add]
    field_simp
  rw [he, mul_comm _ (1 + B)] at hterm
  have hsmall : 2 * ((2 : ℝ)^256)⁻¹ ≤
      kappa * 1390 / 1000 := by
    norm_num [kappa, LongChain91BudgetArithmetic.kappa,
      Chain18Compact.kappa]
  have hfinal := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ kappa / 1000 by
      exact div_nonneg LongChain91BudgetArithmetic.kappa_pos.le (by norm_num))
  have hbudget : kappa * 1390 / 1000 ≤ kappa * B / 1000 := by
    nlinarith
  calc
    _ ≤ ((2 : ℝ)^256)⁻¹ + ((2 : ℝ)^256)⁻¹ :=
      add_le_add hocc hterm
    _ = 2 * ((2 : ℝ)^256)⁻¹ := by ring
    _ ≤ kappa * 1390 / 1000 := hsmall
    _ ≤ kappa * B / 1000 := hbudget

theorem tail_ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal (((2 : ℝ)^n)⁻¹) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)^n),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  simpa only [ENNReal.inv_pow]

theorem completion_exception_margin_ennreal (B : ℕ) (hB : 1390 ≤ B)
    (hcap : (B : ℝ) ≤ (2 : ℝ)^127) (n : ℕ) (hn : 384 ≤ n) :
    (2 : ℝ≥0∞)⁻¹^334 +
        (1 + (B : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹^n ≤
      ENNReal.ofReal (kappa * (B : ℝ) / 1000) := by
  have h := ENNReal.ofReal_le_ofReal
    (completion_exception_margin (B : ℝ) (by exact_mod_cast hB) hcap n hn)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast,
    tail_ofReal_inv_two_pow, tail_ofReal_inv_two_pow] at h
  exact h

end OptimalOTS.WeightedConstruction.LongChain91TailArithmetic
