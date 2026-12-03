import Submissions.UpperCompressions.ProofBundle00

noncomputable section
open scoped Classical
namespace CryptoOps.HashH1

/-- Enumerate a finite payload type by increasing lexicographic key. -/
def lexEnumerate {α : Type*} [Fintype α] (key : α → List Nat)
    (inj : Function.Injective key) : Fin (Fintype.card α) ↪ α :=
  letI : LinearOrder α := LinearOrder.lift' key inj
  ((Finset.univ : Finset α).orderEmbOfFin Finset.card_univ).toEmbedding

theorem lexEnumerate_increases {α : Type*} [Fintype α] (key : α → List Nat)
    (inj : Function.Injective key) {i j : Fin (Fintype.card α)} (h : i < j) :
    key (lexEnumerate key inj i) < key (lexEnumerate key inj j) := by
  letI : LinearOrder α := LinearOrder.lift' key inj
  exact ((Finset.univ : Finset α).orderEmbOfFin Finset.card_univ).strictMono h

structure OrderedRanks {α : Type*} (key : α → List Nat) (n : Nat) where
  pick : Fin n → α
  increasing : StrictMono (key ∘ pick)

def takeRanks {α : Type*} [Fintype α] (key : α → List Nat) (inj : Function.Injective key)
    (n : Nat) (capacity : n ≤ Fintype.card α) : OrderedRanks key n where
  pick i := lexEnumerate key inj (Fin.castLE capacity i)
  increasing := fun i j h => lexEnumerate_increases key inj
    (i := Fin.castLE capacity i) (j := Fin.castLE capacity j) h

end CryptoOps.HashH1
