import OptimalOTS.WholeWords
import Submissions.LowerGenerality1.WholeWordOrigins
import Submissions.LowerGenerality1.AveragedAssembly

/-!
# Verification lower bound of 92 compressions for whole-word DAGs

A 5376-bit payload contains at most 42 whole 128-bit words and therefore represents at most
42 hash or secret-source origins. Restricting reconstruction patterns to source-dependent
non-root hash nodes preserves convertibility via public graph evaluation (`evalPublic`) and
ensures that every active pattern node lies strictly above an origin of its own disclosure.
If every verification cost were at most 91, each source-dependent pattern would have size at
most 89, giving at most `choose(131, 42)` distinct patterns and antichain width at most
`choose(130, 41)`. By dominance conversion, Motzkin--Straus poset averaging, and a heavy/light
split, the 2^100-trial forgery attack succeeds with probability at least `88209 / (10000 * 2^30)`,
exceeding its complete experiment budget divided by `2^127`.
-/

namespace OptimalOTS

open OptimalOTS.Dag

/-- Whole-word operations force a verification costing at least 92 compressions. -/
theorem wholeWordVerificationLowerBound_92 :
    LowerBoundGenerality1 92 := by
  intro S hwords hS
  have hdis := S.allOriginsBound42_of_wholeWords hwords
  by_contra hn
  push Not at hn
  have hcost : ∀ i, S.verifyCost i ≤ 91 := fun i => Nat.lt_succ_iff.mp (hn i)
  have hrecon : ∀ i, S.graph.reconstructCost (S.sets i) ≤ 90 := by
    intro i
    have h := hcost i
    change 1 + S.graph.reconstructCost (S.sets i) ≤ 91 at h
    omega
  have hb := PatternAttack.cost_experiment S (2 ^ 100) 90 (by decide) hrecon
  have hsec := hS.weaklySecure _ _ hb
  have hsuccess := AveragedAssembly.success_ge_count S
    (S.card_secretHashPattern_image_le hdis hcost)
    (S.card_secretHashPattern_antichain_le hdis hcost)
  exact (not_lt_of_ge hsuccess) (hsec.trans AveragedAssembly.budget_lt)

/-- The exported restricted lower-track certificate. -/
theorem Challenge.LowerGenerality1.candidate :
    LowerBoundGenerality1 92 :=
  wholeWordVerificationLowerBound_92

end OptimalOTS

/--
info: 'OptimalOTS.Challenge.LowerGenerality1.candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OptimalOTS.Challenge.LowerGenerality1.candidate
