import Submissions.UpperCompressions.LongChain91InitialGame
import Submissions.UpperCompressions.LongChain91Continuation
import Submissions.UpperCompressions.ProofBundle11

/-!
# Actual payoff expansion for the cost-87 long-chain construction

This module keeps the public choose clock, post-sign reserve, gated replay
hazard, and completion error on the same adaptive execution.
-/

section

/-! The actual adaptive choose program cannot spend the 1390 keygen cost or any
of the all-L signing reserve, even on a raw oracle-answer path. -/
open OracleSpec OracleComp OracleComp.EvalDist ENNReal
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace OptimalOTS.WeightedConstruction.LongChain91InitialGame
open OptimalOTS.Dag LongChain91 LongChain91.Name WeightedReplacement WeightedSampling
attribute [local irreducible] Finset.univ Finset.filter
variable (A : scheme.toAlgorithm.Adversary)

theorem afterChoose_reserve (pk : PublicKey) (ξ : Rec) (x : Message × A.State)
    (b : ℕ) (hB : CostAtMost (afterChoose A pk (graph.evalRec ξ) x) b) : signBudget ≤ b := by
  rw [afterChoose_loop] at hB
  exact (loop_reserve 86 signedDecode signedTier x.1 index86_cost signBudget
    (fun s => stB A pk x.1 x.2 (signatureFromWinner ξ s)) b hB).1

theorem choose_reserved_budget {B : ℕ}
    (hB : CostAtMost (scheme.toAlgorithm.experiment A) B) (pk : PublicKey) :
    signBudget ≤ B-1390 ∧ CostAtMost (A.choose pk) (B-1390-signBudget) := by
  obtain ⟨ξ,hξ⟩ := fiber_nonempty pk
  have hpk := pkOf_of_subset_fiberA (Finset.Subset.refl _) ξ hξ
  have h := (keygen_remaining A hB).2 ξ
  have hh : CostAtMost (A.choose pk >>= afterChoose A pk (graph.evalRec ξ)) (B-1390) := by
    simpa only [afterKeygen,hpk] using h
  exact costAtMost_prefix_reserved (A.choose pk) (afterChoose A pk (graph.evalRec ξ)) signBudget
    (fun x b hb => afterChoose_reserve A pk ξ x b hb) (B-1390) hh

end OptimalOTS.WeightedConstruction.LongChain91InitialGame
end
end

section

/-! The actual first-stage spent budget and actual supported post-sign reserve
share the public experiment budget after 1390 keygen and all-L signing. -/
open OracleSpec OracleComp OracleComp.EvalDist ENNReal
noncomputable section
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace OptimalOTS.WeightedConstruction.LongChain91InitialGame
open OptimalOTS.Dag LongChain91 LongChain91.Name WeightedReplacement WeightedSampling
attribute [local irreducible] Finset.univ Finset.filter
variable (A : scheme.toAlgorithm.Adversary)

theorem choose_spent_post_remaining_le {B : ℕ}
    (hB : CostAtMost (scheme.toAlgorithm.experiment A) B) (pk : PublicKey) :
    expectedCharge (fun t => queryCost t) (A.choose pk) ∅ +
      E (runRemaining (A.choose pk) ∅ (B-1390))
        (fun r => ((r.2.2-signBudget:ℕ):ℝ≥0∞)) ≤ (B-1390-signBudget:ℕ) := by
  obtain ⟨ξ,hξ⟩ := fiber_nonempty pk
  have hpk := pkOf_of_subset_fiberA (Finset.Subset.refl _) ξ hξ
  have h := (keygen_remaining A hB).2 ξ
  have hh : CostAtMost (A.choose pk >>= afterChoose A pk (graph.evalRec ξ)) (B-1390) := by
    simpa only [afterKeygen,hpk] using h
  exact expected_spent_reserved_remaining_le (A.choose pk) (afterChoose A pk (graph.evalRec ξ)) signBudget
    (fun x b hb => afterChoose_reserve A pk ξ x b hb) ∅ (B-1390) hh

theorem sum_fiber_weights : (∑ pk : PublicKey, sumW (fiberA pk)) = 1 := by
  unfold sumW fiberA
  exact (Finset.sum_fiberwise Finset.univ pkOf (fun _ => w)).trans sum_w

end OptimalOTS.WeightedConstruction.LongChain91InitialGame
end
end

section

/-! Concrete replay/excess expansion of the actual full-game payoff. The bad
gate is paid once, while the conditional table error is kept separate and only
bounded after averaging over the actual adaptive public execution. -/
open OracleSpec OracleComp OracleComp.EvalDist ENNReal
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
namespace OptimalOTS.WeightedConstruction.LongChain91
open OptimalOTS.Dag Name WeightedReplacement WeightedSampling LongChain91InitialGame
open WeightedCacheCounts WideDomains LongChain91Schedule LongChain91Continuation
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Finset.univ Finset.filter

def cacheHazard (m : Message) (c : Cache) : ℝ :=
  LongChain91Continuation.cacheHazard m c

/-! ## Failed signing

Failing to sign is charged `ε` extra per post-sign compression (`preRate`
against `authRate`). Given a completed row, the all-`L` signer fails exactly
when every sampled nonce lands on a non-accepted word, so its failure mass is
the `L`-th power of the non-accepted fraction of the row; a good row keeps that
fraction below `survival(acceptedAliases) + empiricalDelta`. -/

theorem E_loop_fixed_row_none (n k : ℕ)
    (dec : BitVec hashBits → Option (Fin M)) (tr : Fin M → ℕ) (m : Message)
    (table : Nonce n → BitVec hashBits) (c : Cache)
    (hc : ∀ η, c ⟨msgBits+n,m++η⟩ = some (table η)) :
    E (run (loop n dec tr m k) c)
        (fun p => if p.1 = none then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (fraction (fun a => dec (table a) = none) ^ k) := by
  rw [run_loop_fixed_row n dec tr m table c hc, E_map]
  have hfun : ∀ xs : List (Nonce n),
      (if select (fun r : Winner n M => tr r.2)
          (xs.map fun η => candidate dec η (table η)) = none then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (allPass (fun a => dec (table a) = none) xs) := by
    intro xs
    have hiff : select (fun r : Winner n M => tr r.2)
        (xs.map fun η => candidate dec η (table η)) = none ↔
          ∀ a ∈ xs, dec (table a) = none := by
      rw [select_none_iff]
      simp [candidate]
    unfold allPass
    by_cases h : ∀ a ∈ xs, dec (table a) = none
    · rw [if_pos (hiff.2 h), if_pos h, ENNReal.ofReal_one]
    · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h, ENNReal.ofReal_zero]
  have hnn : ∀ xs : List (Nonce n), 0 ≤ allPass (fun a => dec (table a) = none) xs := by
    intro xs
    unfold allPass
    split_ifs <;> norm_num
  calc
    _ = E (drawList n k) (fun xs =>
        ENNReal.ofReal (allPass (fun a => dec (table a) = none) xs)) :=
      congrArg (E (drawList n k)) (funext hfun)
    _ = _ := by rw [E_drawList_ofReal n k _ hnn, iidMean_allPass]

theorem fraction_nonneg' {D : Type} [Fintype D] (p : D → Prop) : 0 ≤ fraction p := by
  unfold fraction uniformMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (Nat.cast_nonneg _)

def lastTier : Chain18Compact.Tier := ⟨159, by norm_num⟩

/-- Some class sits in the last tier, whose prefix and own mass cover every
accepted alias. -/
theorem last_tier_class : ∃ i : Fin M,
    Chain18Compact.prefixMass (LongChain91Schedule.tier i) +
      Chain18Compact.tierMass (LongChain91Schedule.tier i) =
        Chain18Compact.acceptedAliases := by
  have hpos : 0 < Chain18Compact.classes lastTier := by
    unfold lastTier
    decide +kernel
  have hmass : Chain18Compact.prefixMass lastTier + Chain18Compact.tierMass lastTier =
      Chain18Compact.acceptedAliases := by
    rw [Chain18Compact.acceptedAliases_exact]
    unfold lastTier
    decide +kernel
  refine ⟨LongChain91Schedule.classEquiv ⟨lastTier, ⟨0, hpos⟩⟩, ?_⟩
  have ht : LongChain91Schedule.tier
      (LongChain91Schedule.classEquiv ⟨lastTier, ⟨0, hpos⟩⟩) = lastTier := by
    simp [LongChain91Schedule.tier]
  rw [ht]
  exact hmass

/-- A good row has at most `survival(acceptedAliases) + empiricalDelta` of
non-accepted entries: the strict-rank tail of a last-tier class contains them. -/
theorem rowGood_none_fraction {D : Type} [Fintype D] [Nonempty D]
    (table : D → Option (Fin M)) (hg : LongChain91Empirical.rowGood table) :
    fraction (fun a => table a = none) ≤
      Chain18Compact.survival Chain18Compact.acceptedAliases +
        LongChain91Security.empiricalDelta := by
  obtain ⟨i, hi⟩ := last_tier_class
  have h2 := (hg i).2
  rw [hi] at h2
  refine le_trans ?_ h2
  unfold fraction
  apply uniformMean_mono
  intro a
  by_cases h : table a = none
  · have hs : (WeightedReplacement.strictRank LongChain91Empirical.rank i ∘ table) a := by
      simp [Function.comp, WeightedReplacement.strictRank, h]
    rw [if_pos h, if_pos hs]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem none_base_le :
    Chain18Compact.survival Chain18Compact.acceptedAliases +
      LongChain91Security.empiricalDelta ≤ 1 - (8999 : ℝ) / 104857600 := by
  unfold Chain18Compact.survival LongChain91Security.empiricalDelta
  rw [Chain18Compact.acceptedAliases_exact]
  norm_num [Chain18Compact.R, Chain18Compact.L]

theorem epsilon_eq_ofReal : ε = ENNReal.ofReal (((2 : ℝ)^129)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  rfl

theorem signer_none_bound (m : Message) (c : Cache) :
    signerAverage m c signBudget noneIndicator ≤
      ε + ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
  have hind : noneIndicator = fun s => if s = none then (1 : ℝ≥0∞) else 0 := by
    funext s
    cases s <;> simp [noneIndicator]
  rw [signerAverage_eq_actual, hind, outE_index342_preload]
  have hg (g : BitVec 342 → BitVec hashBits) :
      outE (loop 86 LongChain91CachedRow.decode LongChain91CachedRow.tier m
          Chain18Compact.L) ((lengthSlice 342).preload c g)
        (fun s => if s = none then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (fraction (fun a =>
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none) ^ Chain18Compact.L) :=
    E_loop_fixed_row_none 86 Chain18Compact.L LongChain91CachedRow.decode
      LongChain91CachedRow.tier m (cachedRow 86 m c g) _ (length_preload_row 86 m c g)
  have hb : ∀ g : BitVec 342 → BitVec hashBits,
      fraction (fun a => (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none) ^
          Chain18Compact.L ≤
        ((2 : ℝ)^129)⁻¹ + (if LongChain91Empirical.rowGood
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) then 0 else 1) := by
    intro g
    have hnn := fraction_nonneg' (fun a =>
      (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none)
    by_cases hgood : LongChain91Empirical.rowGood (LongChain91CachedRow.decode ∘ cachedRow 86 m c g)
    · rw [if_pos hgood, add_zero]
      have hf := (rowGood_none_fraction _ hgood).trans none_base_le
      have hpow := pow_le_pow_left₀ hnn hf Chain18Compact.L
      refine hpow.trans ?_
      have he := _root_.WeightedAvailability.empirical_failure
      simpa only [Chain18Compact.L] using he
    · rw [if_neg hgood]
      have h1 : fraction (fun a =>
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none) ^ Chain18Compact.L ≤ 1 :=
        pow_le_one₀ hnn (LongChain91Empirical.fraction_le_one _)
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  calc
    _ = E ($ᵗ (BitVec 342 → BitVec hashBits)) (fun g => ENNReal.ofReal
        (fraction (fun a =>
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none) ^
            Chain18Compact.L)) := by
      congr 1
      funext g
      exact hg g
    _ = ENNReal.ofReal (uniformMean (fun g : BitVec 342 → BitVec hashBits =>
        fraction (fun a =>
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) a = none) ^
            Chain18Compact.L)) :=
      E_uniform_ofReal _ (fun g => pow_nonneg (fraction_nonneg' _) _)
    _ ≤ ENNReal.ofReal (uniformMean (fun g : BitVec 342 → BitVec hashBits =>
        ((2 : ℝ)^129)⁻¹ + (if LongChain91Empirical.rowGood
          (LongChain91CachedRow.decode ∘ cachedRow 86 m c g) then 0 else 1))) :=
      ENNReal.ofReal_le_ofReal (uniformMean_mono _ _ hb)
    _ = ENNReal.ofReal (((2 : ℝ)^129)⁻¹ + LongChain91CachedRow.tableFailure m c) := by
      rw [uniformMean_add, uniformMean_const]
      rfl
    _ ≤ ENNReal.ofReal (((2 : ℝ)^129)⁻¹) +
        ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := ENNReal.ofReal_add_le
    _ = _ := by rw [← epsilon_eq_ofReal]

/-- The failed-signature surcharge `ε` times the failure mass `≤ ε`, explicit
and far below the `κ / 2^100` room carried by `postRate`. -/
def noneSlack : ℝ≥0∞ := ε * ε

theorem noneSlack_le_postExtra :
    noneSlack ≤ ENNReal.ofReal LongChain91BudgetArithmetic.postExtra := by
  unfold noneSlack
  rw [epsilon_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold LongChain91BudgetArithmetic.postExtra LongChain91BudgetArithmetic.kappa
    Chain18Compact.kappa
  norm_num

theorem signer_replay_bound (m : Message) (c : Cache) :
    signerAverage m c signBudget (winnerReplay c m) ≤
      ENNReal.ofReal (C*cacheHazard m c)+ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
  rw [signerAverage_eq_actual]
  have he : winnerReplay c m = LongChain91CachedRow.alternatePayoff m c := by
    funext s
    cases s with
    | none => rfl
    | some s =>
      rcases s with ⟨η,i⟩
      rw [LongChain91CachedRow.alternatePayoff_some]
      rfl
  rw [he]
  exact (LongChain91CachedRow.actual_alternative_bound m c).trans ENNReal.ofReal_add_le

theorem signer_excess_bound (m : Message) (c : Cache) (hc : LongChain91Empirical.Good c) :
    signerAverage m c signBudget winnerExcess ≤
      ENNReal.ofReal (C*((478/1000 : ℝ)*kappa)) + noneSlack +
        (1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
  have h1 : signerAverage m c signBudget winnerExcessSome ≤
      ENNReal.ofReal (C*((478/1000 : ℝ)*kappa)) +
        ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
    rw [signerAverage_eq_actual]
    have he : winnerExcessSome = (fun s => ENNReal.ofReal (WeightedCompletion.score s
        (fun r : Winner 86 LongChain91Schedule.M => LongChain91Security.excess r.2))) := by
      funext s
      cases s <;> simp [winnerExcessSome,WeightedCompletion.score]
    rw [he]
    exact LongChain91Continuation.direct_excess_bound m c hc
  rw [signerAverage_winnerExcess]
  calc
    _ ≤ (ENNReal.ofReal (C*((478/1000 : ℝ)*kappa)) +
          ENNReal.ofReal (LongChain91CachedRow.tableFailure m c)) +
        ε*(ε + ENNReal.ofReal (LongChain91CachedRow.tableFailure m c)) :=
      add_le_add h1 (mul_le_mul_right (signer_none_bound m c) ε)
    _ = _ := by unfold noneSlack; ring

theorem concrete_postRate : authRate +
    ENNReal.ofReal LongChain91BudgetArithmetic.postExtra +
    ENNReal.ofReal (C*((478/1000 : ℝ)*kappa)) =
      ENNReal.ofReal postRate :=
  LongChain91Continuation.concrete_postRate

theorem concrete_continuation_bound (m : Message) (c : Cache) (hc : LongChain91Empirical.Good c)
    (remaining : ℕ) :
    signerAverage m c signBudget (winnerReplay c m) +
      remaining*(authRate+signerAverage m c signBudget winnerExcess) ≤
      ENNReal.ofReal (C*cacheHazard m c)+ENNReal.ofReal postRate*remaining +
        (1+ε)*(1+remaining)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
  have he : authRate+signerAverage m c signBudget winnerExcess ≤
      ENNReal.ofReal postRate+(1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by
    calc
      _ ≤ authRate + (ENNReal.ofReal (C*((478/1000 : ℝ)*kappa)) + noneSlack +
          (1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c)) :=
        add_le_add le_rfl (signer_excess_bound m c hc)
      _ = (authRate + noneSlack + ENNReal.ofReal (C*((478/1000 : ℝ)*kappa))) +
          (1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := by ring
      _ ≤ (authRate + ENNReal.ofReal LongChain91BudgetArithmetic.postExtra +
          ENNReal.ofReal (C*((478/1000 : ℝ)*kappa))) +
          (1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) :=
        add_le_add (add_le_add (add_le_add le_rfl noneSlack_le_postExtra) le_rfl) le_rfl
      _ = _ := by rw [concrete_postRate]
  calc
    _ ≤ (ENNReal.ofReal (C*cacheHazard m c)+ENNReal.ofReal (LongChain91CachedRow.tableFailure m c)) +
        remaining*(ENNReal.ofReal postRate+(1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c)) :=
      add_le_add (signer_replay_bound m c) (mul_le_mul_right he remaining)
    _ = ENNReal.ofReal (C*cacheHazard m c)+ENNReal.ofReal postRate*remaining +
        (ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) +
          remaining*((1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c))) := by ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ (ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) +
            remaining*((1+ε)*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c))) +
              ε*ENNReal.ofReal (LongChain91CachedRow.tableFailure m c) := le_self_add
        _ = _ := by ring

def preAuth (A : scheme.toAlgorithm.Adversary) : ℝ≥0∞ :=
  ∑ pk : PublicKey, (preRate*sumW (fiberA pk))*
    expectedCharge (otherPaid (isIndexLength (msgBits+86))) (A.choose pk) ∅

def weightedClock (A : scheme.toAlgorithm.Adversary) (B : ℕ)
    (F : PublicKey → ((Message × A.State) × Cache × ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ pk : PublicKey, sumW (fiberA pk)*E (runRemaining (A.choose pk) ∅ (B-1390)) (F pk)

def gatedHazard (A : scheme.toAlgorithm.Adversary)
    (good : PublicKey → ((Message × A.State) × Cache × ℕ) → Prop)
    (pk : PublicKey) (r : (Message × A.State) × Cache × ℕ) : ℝ≥0∞ :=
  if good pk r then ENNReal.ofReal (C*cacheHazard r.1.1 r.2.1) else 0

def badGate (A : scheme.toAlgorithm.Adversary)
    (good : PublicKey → ((Message × A.State) × Cache × ℕ) → Prop)
    (pk : PublicKey) (r : (Message × A.State) × Cache × ℕ) : ℝ≥0∞ :=
  if good pk r then 0 else 1

def postRemaining (A : scheme.toAlgorithm.Adversary)
    (_pk : PublicKey) (r : (Message × A.State) × Cache × ℕ) : ℝ≥0∞ := (r.2.2-signBudget : ℕ)

def tableError (A : scheme.toAlgorithm.Adversary)
    (_pk : PublicKey) (r : (Message × A.State) × Cache × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (LongChain91CachedRow.tableFailure r.1.1 r.2.1)

theorem gated_payoff_pointwise (A : scheme.toAlgorithm.Adversary) (B : ℕ)
    (good : PublicKey → ((Message × A.State) × Cache × ℕ) → Prop)
    (hgood : ∀ pk r, good pk r → LongChain91Empirical.Good r.2.1)
    (pk : PublicKey) (r : (Message × A.State) × Cache × ℕ)
    (hr : r.2.2-signBudget ≤ B) :
    gatedContinuationPayoff A good pk r ≤ sumW (fiberA pk)*
      (gatedHazard A good pk r+ENNReal.ofReal postRate*postRemaining A pk r+
        badGate A good pk r+(1+ε)*(1+B)*tableError A pk r) := by
  by_cases hg : good pk r
  · simp only [gatedContinuationPayoff,gatedHazard,badGate,if_pos hg,add_zero,postRemaining,tableError]
    apply mul_le_mul_right
    refine (concrete_continuation_bound r.1.1 r.2.1 (hgood pk r hg) _).trans ?_
    gcongr
  · simp only [gatedContinuationPayoff,gatedHazard,badGate,if_neg hg,zero_add,mul_one]
    calc
      _ = sumW (fiberA pk)*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_right (le_add_right le_add_self) _

theorem weightedClock_add (A : scheme.toAlgorithm.Adversary) (B : ℕ)
    (F G : PublicKey → ((Message × A.State) × Cache × ℕ) → ℝ≥0∞) :
    weightedClock A B (fun pk r => F pk r+G pk r) = weightedClock A B F+weightedClock A B G := by
  unfold weightedClock
  simp only [auth_E_add,mul_add,Finset.sum_add_distrib]

theorem weightedClock_const_mul (A : scheme.toAlgorithm.Adversary) (B : ℕ) (a : ℝ≥0∞)
    (F : PublicKey → ((Message × A.State) × Cache × ℕ) → ℝ≥0∞) :
    weightedClock A B (fun pk r => a*F pk r) = a*weightedClock A B F := by
  unfold weightedClock
  simp_rw [← E_const_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weightedClock_tableError_le (A : scheme.toAlgorithm.Adversary) (B : ℕ) :
    weightedClock A B (tableError A) ≤ (2:ℝ≥0∞)⁻¹^760 := by
  have htail (pk : PublicKey) : E (runRemaining (A.choose pk) ∅ (B-1390)) (tableError A pk) ≤
      (2:ℝ≥0∞)⁻¹^760 := by
    have h := LongChain91CachedRow.tableFailure_average (A.choose pk) (fun x => x.1) ∅ (fun _ _ => rfl)
    rw [← runRemaining_project (A.choose pk) ∅ (B-1390),E_map] at h
    exact h
  calc
    _ ≤ ∑ pk : PublicKey, sumW (fiberA pk)*((2:ℝ≥0∞)⁻¹^760) :=
      Finset.sum_le_sum fun pk _ => mul_le_mul_right (htail pk) _
    _ = _ := by rw [← Finset.sum_mul,sum_fiber_weights,one_mul]

/-- The failed-signature surcharge doubles the table exception at worst. -/
theorem table_slack_le : (1+ε)*(2:ℝ≥0∞)⁻¹^760 ≤ (2:ℝ≥0∞)⁻¹^759 := by
  have h2 : (1+ε) ≤ 2 := by
    have hε : ε ≤ 1 := by
      unfold ε
      exact ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
    calc
      1+ε ≤ 1+1 := add_le_add le_rfl hε
      _ = 2 := one_add_one_eq_two
  have h : (2:ℝ≥0∞)⁻¹^759 = 2*(2:ℝ≥0∞)⁻¹^760 := by
    have e : (2:ℝ≥0∞)⁻¹^760 = 2⁻¹ * 2⁻¹^759 := pow_succ' _ _
    have h2inv : (2:ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [e, ← mul_assoc, h2inv, one_mul]
  rw [h]
  exact mul_le_mul_left h2 _

/-- Shared concrete final-payoff expansion. The good hazard remains gated;
post remaining cost is ungated; bad probability and the averaged completion
tail are each charged once. Small and large numerical closures use this same
actual-game bound. -/
theorem global_actual_payoff_expanded (A : scheme.toAlgorithm.Adversary) {B : ℕ}
    (hB : CostAtMost (scheme.toAlgorithm.experiment A) B)
    (good : PublicKey → ((Message × A.State) × Cache × ℕ) → Prop)
    (hgood : ∀ pk r, good pk r → LongChain91Empirical.Good r.2.1) :
    E (run (scheme.toAlgorithm.experiment A) ∅) successValue ≤
      preAuth A+weightedClock A B (gatedHazard A good)+
      ENNReal.ofReal postRate*weightedClock A B (postRemaining A)+
      weightedClock A B (badGate A good)+(1+B)*((2:ℝ≥0∞)⁻¹^759) := by
  have h := global_actual_game_payoff_gated A hB good
  have hp : (∑ pk : PublicKey, E (runRemaining (A.choose pk) ∅ (B-1390))
      (gatedContinuationPayoff A good pk)) ≤
      weightedClock A B (fun pk r => gatedHazard A good pk r+
        ENNReal.ofReal postRate*postRemaining A pk r+badGate A good pk r+(1+ε)*(1+B)*tableError A pk r) := by
    apply Finset.sum_le_sum
    intro pk _
    rw [E_const_mul]
    apply expectedValue_mono_of_support
    intro r hr
    apply gated_payoff_pointwise A B good hgood pk r
    exact (Nat.sub_le _ _).trans ((experiment_choose_reserve A hB pk r hr).2.1.trans (Nat.sub_le _ _))
  refine (h.trans (add_le_add le_rfl hp)).trans ?_
  rw [weightedClock_add,weightedClock_add,weightedClock_add,
    weightedClock_const_mul,weightedClock_const_mul]
  calc
    _ = preAuth A+weightedClock A B (gatedHazard A good)+
        ENNReal.ofReal postRate*weightedClock A B (postRemaining A)+
        weightedClock A B (badGate A good)+((1+ε)*(1+B))*weightedClock A B (tableError A) := by
      unfold preAuth; ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ((1+ε)*(1+B))*(2:ℝ≥0∞)⁻¹^760 :=
          mul_le_mul_right (weightedClock_tableError_le A B) _
        _ = (1+B)*((1+ε)*(2:ℝ≥0∞)⁻¹^760) := by ring
        _ ≤ _ := mul_le_mul_right table_slack_le _

end OptimalOTS.WeightedConstruction.LongChain91
end
end
