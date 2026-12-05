import Submissions.UpperCompressions.LongChain91SecurityData
import Submissions.UpperCompressions.LongChain91CachedRow

/-!
# Exact budget arithmetic for the cost-91 long-chain proof

The execution modules feed this file nonnegative clocks and scalar payoff
bounds.  Everything below is deterministic real arithmetic: it records the
common drift rate, the pre-sign and post-sign rates, and the exact coefficients
used by the small- and large-budget endpoints.
-/

noncomputable section

namespace OptimalOTS.WeightedConstruction.LongChain91BudgetArithmetic

open scoped BigOperators

abbrev kappa : ℝ := Chain18Compact.kappa

/-- Common empirical-kernel envelope. -/
def C : ℝ := 10001 / 10000

/-- Pre-signature (and failed-signature) clock rate: the authentication rate
`kappa / 2` plus one extra epsilon, `3 * kappa / 4` in total. -/
def preRate : ℝ := 3 * kappa / 4

/-- Room, per post-sign compression, for the extra charge of a failed
signature. -/
def postExtra : ℝ := kappa / 2 ^ 100

/-- Authentication, the failed-signature room, and the completed-row excess
payoff (`477/1000` plus the `1/1000` row allowance). -/
def postRate : ℝ := kappa / 2 + postExtra + C * ((478 / 1000) * kappa)

theorem kappa_pos : 0 < kappa := by
  unfold kappa Chain18Compact.kappa
  positivity

theorem C_nonneg : 0 ≤ C := by norm_num [C]

theorem preRate_nonneg : 0 ≤ preRate := by
  unfold preRate
  exact div_nonneg (mul_nonneg (by norm_num) kappa_pos.le) (by norm_num)

/-- The plain authentication rate sits under the pre-signature rate. -/
theorem half_le_preRate : kappa / 2 ≤ preRate := by
  unfold preRate
  have hk := kappa_pos.le
  linarith

theorem postExtra_nonneg : 0 ≤ postExtra := by
  unfold postExtra
  exact div_nonneg kappa_pos.le (by positivity)

theorem postRate_nonneg : 0 ≤ postRate := by
  unfold postRate
  exact add_nonneg (add_nonneg (div_nonneg kappa_pos.le (by norm_num))
    postExtra_nonneg)
    (mul_nonneg C_nonneg (mul_nonneg (by norm_num) kappa_pos.le))

/-- The coefficient produced by the small-game kernel envelope, its `65/64`
stopping factor, the certified mean, and two `1/1000` allowances stays below
`199/200`, leaving `kappa * K / 200` below the target. -/
theorem small_coefficient_le (K : ℝ) (hK : 0 ≤ kappa * K) :
    C * (65 / 64) * (977 / 1000) * kappa * K +
        2 * (kappa * K / 1000) ≤
      (199 / 200) * kappa * K := by
  unfold C
  nlinarith

end OptimalOTS.WeightedConstruction.LongChain91BudgetArithmetic
