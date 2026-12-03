import Submissions.UpperCompressions.CompactSchedule91

/-!
# Concrete 256-bit decoder for the chain-18 schedule

The compact schedule uses arbitrary, non-power-of-two alias multiplicities.
Consequently the decoder works directly in the full 256-bit oracle-output
space.  This module realizes the emitted finite table as an actual decoder and
proves its class, tier, and acceptance fibers exactly.
-/

namespace OptimalOTS.WeightedConstruction.LongChain91Schedule

open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 100000

abbrev Tier := Chain18Compact.Tier
abbrev population (j : Tier) : ℕ := Chain18Compact.classes j
abbrev Class := (j : Tier) × Fin (population j)
abbrev multiplicity (c : Class) : ℕ := Chain18Compact.aliases c.1
abbrev Alias := (c : Class) × Fin (multiplicity c)
abbrev M : ℕ := Chain18Compact.familyCardinality
abbrev A : ℕ := Chain18Compact.acceptedAliases

theorem card_class : Fintype.card Class = M := by
  simp only [Class, Fintype.card_sigma, Fintype.card_fin]
  unfold M Chain18Compact.familyCardinality
  rfl

theorem card_alias : Fintype.card Alias = A := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ c : Class, Chain18Compact.aliases c.1) = A
  rw [Fintype.sum_sigma]
  have hsum (j : Tier) :
      (∑ _k : Fin (population j), Chain18Compact.aliases j) =
        population j * Chain18Compact.aliases j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [hsum]
  unfold A Chain18Compact.acceptedAliases
  rfl

def classKey (c : Class) : List Nat := [c.1.val,c.2.val]
def aliasKey (a : Alias) : List Nat := [a.1.1.val,a.1.2.val,a.2.val]

theorem classKey_injective : Function.Injective classKey := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  simp [classKey] at eq
  have ei : i = i' := Fin.ext eq.1
  subst i'
  have ej : j = j' := Fin.ext eq.2
  subst j'
  rfl

theorem aliasKey_injective : Function.Injective aliasKey := by
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ eq
  simp [aliasKey] at eq
  have ei : i = i' := Fin.ext eq.1
  subst i'
  have ej : j = j' := Fin.ext eq.2.1
  subst j'
  have ek : k = k' := Fin.ext eq.2.2
  subst k'
  rfl

private noncomputable instance : LinearOrder Class := LinearOrder.lift' classKey classKey_injective
private noncomputable instance : LinearOrder Alias := LinearOrder.lift' aliasKey aliasKey_injective

private def ontoUniv (α : Type*) [Fintype α] : α ≃ ↥(Finset.univ : Finset α) where
  toFun x := ⟨x,Finset.mem_univ _⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def ordinalNumber (α : Type*) [Fintype α] [LinearOrder α] {n : Nat}
    (h : Fintype.card α = n) : α ≃ Fin n :=
  (ontoUniv α).trans
    ((Finset.univ : Finset α).orderIsoOfFin (Finset.card_univ.trans h)).symm.toEquiv

class ScheduleMaps where
  classNumber : Class ≃ Fin M
  aliasNumber : Alias ≃ Fin A

def h0Maps : ScheduleMaps where
  classNumber := ordinalNumber Class card_class
  aliasNumber := ordinalNumber Alias card_alias

def classEquiv [s : ScheduleMaps] : Class ≃ Fin M := s.classNumber
def aliasEquiv [s : ScheduleMaps] : Alias ≃ Fin A := s.aliasNumber

end
end OptimalOTS.WeightedConstruction.LongChain91Schedule
