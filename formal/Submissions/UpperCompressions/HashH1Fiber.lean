import Submissions.UpperCompressions.ProofBundle00

noncomputable section
namespace CryptoOps.HashH1

theorem mapped_fiber {D X Y : Type*} [Fintype D] [DecidableEq X] [DecidableEq Y]
    (read : D → Option X) (e : X ≃ Y) (size : X → Nat)
    (fiber : ∀ x, (Finset.univ.filter fun d => read d = some x).card = size x) (y : Y) :
    (Finset.univ.filter fun d => (read d).map e = some y).card = size (e.symm y) := by
  calc
    _ = (Finset.univ.filter fun d => read d = some (e.symm y)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro d _
      cases h : read d with
      | none => simp
      | some x => simp [Equiv.eq_symm_apply]
    _ = _ := fiber _

end CryptoOps.HashH1
