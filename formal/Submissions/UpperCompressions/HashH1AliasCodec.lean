import Submissions.UpperCompressions.HashH1TierOrder

namespace OptimalOTS.WeightedConstruction.LongChain91Schedule

open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 100000

variable [ScheduleMaps]

attribute [local irreducible] aliasEquiv classEquiv Chain18Compact.acceptedAliases Chain18Compact.familyCardinality

def tier (i : Fin M) : Tier := (classEquiv.symm i).1

theorem accepted_lt : A < 2 ^ 256 := Chain18Compact.acceptedAliases_bounds.2

/-- Interpret the accepted prefix of the 256-bit oracle-output space as the
schedule's alias type. -/
def rawAlias (x : BitVec 256) : Option Alias :=
  if h : x.toNat < A then some (aliasEquiv.symm ⟨x.toNat, h⟩) else none

def rawClass (x : BitVec 256) : Option Class := (rawAlias x).map Sigma.fst

def decode (x : BitVec 256) : Option (Fin M) := (rawClass x).map classEquiv

def aliasBits (a : Alias) : BitVec 256 := BitVec.ofNat 256 (aliasEquiv a).val

theorem aliasBits_toNat (a : Alias) : (aliasBits a).toNat = (aliasEquiv a).val := by
  rw [aliasBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (aliasEquiv a).isLt accepted_lt

@[simp] theorem rawAlias_aliasBits (a : Alias) : rawAlias (aliasBits a) = some a := by
  simp only [rawAlias, aliasBits_toNat, dif_pos (aliasEquiv a).isLt]
  rw [Equiv.symm_apply_apply]

theorem aliasBits_of_rawAlias {x : BitVec 256} {a : Alias}
    (h : rawAlias x = some a) : aliasBits a = x := by
  unfold rawAlias at h
  split_ifs at h with hx
  · simp only [Option.some.injEq] at h
    rw [← h]
    apply BitVec.eq_of_toNat_eq
    rw [aliasBits_toNat, Equiv.apply_symm_apply]

/-- A class's alias fiber is exactly its emitted multiplicity coordinate. -/
def aliasFiberEquiv (c : Class) :
    {a : Alias // a.1 = c} ≃ Fin (multiplicity c) where
  toFun a := a.property ▸ a.val.2
  invFun b := ⟨⟨c, b⟩, rfl⟩
  left_inv := by rintro ⟨⟨d, b⟩, h⟩; cases h; rfl
  right_inv _ := rfl

def rawFiberEquiv (c : Class) :
    {x : BitVec 256 // rawClass x = some c} ≃ {a : Alias // a.1 = c} :=
  (Equiv.ofBijective
    (fun a : {a : Alias // a.1 = c} =>
      (⟨aliasBits a.val, by simp [rawClass, a.property]⟩ :
        {x : BitVec 256 // rawClass x = some c}))
    (by
      constructor
      · intro a b h
        apply Subtype.ext
        have he := congrArg
          (fun x : {x : BitVec 256 // rawClass x = some c} => rawAlias x.val) h
        simpa using he
      · intro x
        have hx := x.property
        rw [rawClass, Option.map_eq_some_iff] at hx
        obtain ⟨a, ha, hc⟩ := hx
        exact ⟨⟨a, hc⟩, Subtype.ext (aliasBits_of_rawAlias ha)⟩)).symm

theorem rawClass_fiber (c : Class) :
    (Finset.univ.filter fun x : BitVec 256 => rawClass x = some c).card =
      multiplicity c := by
  rw [← Fintype.card_subtype, Fintype.card_congr (rawFiberEquiv c),
    Fintype.card_congr (aliasFiberEquiv c), Fintype.card_fin]

theorem decode_eq_some (x : BitVec 256) (i : Fin M) :
    decode x = some i ↔ rawClass x = some (classEquiv.symm i) := by
  rw [decode, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, hi⟩
    have he : c = classEquiv.symm i := by
      apply classEquiv.injective
      simpa using hi
    simpa [he] using hc
  · intro h
    exact ⟨classEquiv.symm i, h, classEquiv.apply_symm_apply i⟩


end
end OptimalOTS.WeightedConstruction.LongChain91Schedule
