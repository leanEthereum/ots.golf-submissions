import Submissions.UpperCompressions.HashH1Fiber
import Submissions.UpperCompressions.HashH1AliasCodec

namespace OptimalOTS.WeightedConstruction.LongChain91Schedule

open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 100000

variable [ScheduleMaps]

attribute [local irreducible] aliasEquiv classEquiv Chain18Compact.acceptedAliases Chain18Compact.familyCardinality

attribute [local irreducible] Finset.univ Finset.filter Chain18Compact.aliases Chain18Compact.classes
set_option Elab.async false

theorem decode_fiber (i : Fin M) :
    (Finset.univ.filter fun x : BitVec 256 => decode x = some i).card =
      Chain18Compact.aliases (tier i) := by
  exact CryptoOps.HashH1.mapped_fiber rawClass classEquiv multiplicity rawClass_fiber i

def rawTier (x : BitVec 256) : Option Tier := (rawAlias x).map fun a => a.1.1

def acceptedEquiv : {x : BitVec 256 // (rawAlias x).isSome} ≃ Alias :=
  (Equiv.ofBijective
    (fun a : Alias =>
      (⟨aliasBits a, by simp⟩ : {x : BitVec 256 // (rawAlias x).isSome}))
    (by
      constructor
      · intro a b h
        have he := congrArg
          (fun x : {x : BitVec 256 // (rawAlias x).isSome} => rawAlias x.val) h
        simpa using he
      · intro x
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp x.property
        exact ⟨a, Subtype.ext (aliasBits_of_rawAlias ha)⟩)).symm

theorem accepted_count :
    (Finset.univ.filter fun x : BitVec 256 => (decode x).isSome).card = A := by
  have hisSome (x : BitVec 256) : (decode x).isSome = (rawAlias x).isSome := by
    simp [decode, rawClass]
  simp only [hisSome]
  rw [← Fintype.card_subtype, Fintype.card_congr acceptedEquiv, card_alias]

/-- Reindex a class sum by the emitted tier populations. -/
theorem sum_tier (f : Tier → ℝ) :
    (∑ i : Fin M, f (tier i)) = ∑ j : Tier, (population j : ℝ) * f j := by
  calc
    _ = ∑ c : Class, f c.1 := by
      apply Fintype.sum_equiv classEquiv.symm
      intro i
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def classProbability (i : Fin M) : ℝ :=
  (Chain18Compact.aliases (tier i) : ℝ) / (Chain18Compact.R : ℝ)

theorem class_probability_real (i : Fin M) :
    ((Finset.univ.filter fun x : BitVec 256 => decode x = some i).card : ℝ) /
        2^256 = classProbability i := by
  rw [decode_fiber]
  unfold classProbability Chain18Compact.R
  norm_num

end

noncomputable instance scheduleMapsH0 : ScheduleMaps := h0Maps

theorem scheduleMapsH0_spec : scheduleMapsH0 = h0Maps := rfl
attribute [irreducible] scheduleMapsH0

end OptimalOTS.WeightedConstruction.LongChain91Schedule
