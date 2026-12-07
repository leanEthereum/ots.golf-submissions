import Submissions.LowerGenerality1.PatternAssembly
import Submissions.LowerGenerality1.AveragedAttack
import Submissions.LowerGenerality1.AveragedCounting
import Submissions.LowerGenerality1.PatternGoods
import Submissions.LowerGenerality1.PatternHelpers

/-! Average all dominated source-dependent pattern classes to lower-bound forgery success by
`88209 / (10000 * 2^30)`, exceeding the total experiment budget divided by `2^127`. -/

open OracleSpec OracleComp OracleComp.EvalDist ENNReal
noncomputable section
open scoped Classical
set_option linter.constructorNameAsVariable false

namespace OptimalOTS.AveragedAssembly

open OptimalOTS.Dag

open PatternAttack

open BareLower

variable (S : Scheme)

attribute [local irreducible] signIdx signIdxLoop Scheme.sign Scheme.signLoop
  weakExperiment forge adversary Graph.encode Scheme.hashPattern Scheme.samePattern
  Scheme.secretHashPattern Scheme.domPattern goodIndices

theorem signed_stage_ge
    (hcount : (Finset.univ.image S.secretHashPattern).card ≤ Nat.choose 131 42)
    (hac : ∀ F ⊆ Finset.univ.image S.secretHashPattern,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) → F.card ≤ Nat.choose 130 41)
    (x : S.graph.Assignment) (c : Cache) (hc : S.graph.CacheConsistent x c)
    (D : Finset Query) (hD : HasSupport c D) (hcard : D.card ≤ 2 ^ 20)
    (m : Message) (hfresh : FreshMessage c m) :
    (891 / (100 * 2 ^ 30) : ℝ≥0∞) ≤ E (run (signIdx m) c)
      (fun p => E (run (afterSign S (2 ^ 100) (S.publicKey x) x m p.1) p.2) win) := by
  let f := fun i : Fin numCuts => AveragedSearch.hitRate (S.domPattern i).card
  have hsign : (9 / 2 ^ 30 : ℝ≥0∞) ≤
      E (run (signIdx m) c) (fun p => AveragedSigning.reward f p.1) := by
    rw [AveragedSigning.sign_reward_eq f m c hfresh]
    exact AveragedCounting.paper_weighted_rate_ge S hcount hac
  have hstage : E (run (signIdx m) c)
      (fun p => AveragedSigning.reward f p.1) * (99 / 100) ≤
      E (run (signIdx m) c)
        (fun p => E (run (afterSign S (2 ^ 100) (S.publicKey x) x m p.1) p.2) win) := by
    rw [← expectedValue_mul_const]
    apply expectedValue_mono_of_support
    intro p hp
    obtain ⟨hsub, _, hidx⟩ := signIdx_support m c p hp
    obtain ⟨D', hD', hcard'⟩ := exists_support_run (signIdx m)
      (cost_signIdx S (by decide) m) hD p hp
    have hcard'' : D'.card ≤ 2 ^ 22 := by
      change D'.card ≤ D.card + 2 ^ 20 at hcard'
      omega
    cases hr : p.1 with
    | none => simp only [AveragedSigning.reward, zero_mul, zero_le]
    | some r =>
      obtain ⟨η,i⟩ := r
      simp only [AveragedSigning.reward, afterSign_some]
      obtain ⟨w, hw, hwi⟩ := hidx η i hr
      simpa only [f, mul_comm] using
        AveragedAttack.forge_success_ge S i x p.2 (Graph.CacheConsistent.mono _ hsub hc)
          D' hD' hcard'' m η w hw hwi
  calc
    (891 / (100 * 2 ^ 30) : ℝ≥0∞) = (9 / 2 ^ 30) * (99 / 100) := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    _ ≤ _ := (mul_le_mul' hsign le_rfl).trans hstage

theorem choose_stage_ge
    (hcount : (Finset.univ.image S.secretHashPattern).card ≤ Nat.choose 131 42)
    (hac : ∀ F ⊆ Finset.univ.image S.secretHashPattern,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) → F.card ≤ Nat.choose 130 41)
    (x : S.graph.Assignment) (c : Cache) (hc : S.graph.CacheConsistent x c)
    (D : Finset Query) (hD : HasSupport c D) (hcard : D.card ≤ 2 ^ 20) :
    (88209 / (10000 * 2 ^ 30) : ℝ≥0∞) ≤ E ($ᵗ BitVec msgBits) (fun m =>
      E (run (signIdx m) c)
        (fun p => E (run (afterSign S (2 ^ 100) (S.publicKey x) x m p.1) p.2) win)) := by
  have hmass := fresh_mass_paper_99 hD (hcard.trans (by norm_num : 2 ^ 20 ≤ 2 ^ 22))
  have h := expectedValue_ge_indicator ($ᵗ BitVec msgBits) (FreshMessage c)
    (fun m => E (run (signIdx m) c)
      (fun p => E (run (afterSign S (2 ^ 100) (S.publicKey x) x m p.1) p.2) win))
    (891 / (100 * 2 ^ 30)) (fun m _ hm => signed_stage_ge S hcount hac x c hc D hD hcard m hm)
  calc
    (88209 / (10000 * 2 ^ 30) : ℝ≥0∞) = (99 / 100) * (891 / (100 * 2 ^ 30)) := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    _ ≤ _ := (mul_le_mul' hmass le_rfl).trans h

theorem success_ge_count
    (hcount : (Finset.univ.image S.secretHashPattern).card ≤ Nat.choose 131 42)
    (hac : ∀ F ⊆ Finset.univ.image S.secretHashPattern,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) → F.card ≤ Nat.choose 130 41) :
    (88209 / (10000 * 2 ^ 30) : ℝ≥0∞) ≤ probTrue (weakExperiment S (adversary S (2 ^ 100))) := by
  rw [probTrue_eq_expectation, experiment_eq, run_bind, E_bind]
  rw [← expectedValue_const (mx := run S.keygen ∅) (by simp)
    (88209 / (10000 * 2 ^ 30) : ℝ≥0∞)]
  apply expectedValue_mono_of_support
  intro p hp
  obtain ⟨hpk, hc⟩ := S.keygen_cacheConsistent ∅ p hp
  obtain ⟨D, hD, hcard⟩ := exists_support_run_empty S.costAtMost_keygen p hp
  change D.card ≤ 2 ^ 20 at hcard
  rcases p with ⟨⟨pk,x⟩,c⟩
  dsimp only at hpk hc hD hcard ⊢
  subst hpk
  rw [run_bind, E_bind, sampleBits, run_liftM, E_map]
  simp only [run_bind, E_bind]
  exact choose_stage_ge S hcount hac x c hc D hD hcard

/-- The whole experiment, including key generation, public evaluation, and signing, beats 127-bit security. -/
theorem budget_lt :
    ((2 * keygenBudget + trials + 2 ^ 100 + 2 * 90 + 2 : ℕ) : ℝ≥0∞) /
      2 ^ securityBits < 88209 / (10000 * 2 ^ 30) := by
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, hashBits, blockBits, pkBits, msgBits, securityBits, maxSignatureBits, keygenBudget, signBudget, nonceBits, idxBits, numCuts, trials, idxCost, blockCost]

end OptimalOTS.AveragedAssembly
