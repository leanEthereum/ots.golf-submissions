import Submissions.UpperRiscvHint.Admissible
import Submissions.UpperRiscvHint.Program

/-!
# Bit-string encodings are injective

`encodeSig` is inverted by `decodeSig` on strings of the signature length, `packRoots` is
injective, and the message-and-nonce input determines both parts.
-/

namespace Submissions.UpperRiscvHint

theorem toBits_ofBits {n : ℕ} (l : List Bool) (h : l.length = n) :
    OptimalOTS.toBits (OptimalOTS.ofBits n l) = l := by
  apply List.ext_getElem
  · rw [length_toBits, h]
  · intro i h₁ h₂
    have hi : i < n := by
      rw [length_toBits] at h₁
      exact h₁
    have h3 : (OptimalOTS.toBits (OptimalOTS.ofBits n l))[i] =
        (OptimalOTS.ofBits n l).getLsbD i := by
      simp [OptimalOTS.toBits, BitVec.getLsbD_eq_getElem hi]
    rw [h3, getLsbD_ofBits n l hi]
    simp [List.getD_eq_getElem?_getD, h₂]

theorem length_flatMap_finRange {α : Type} : ∀ (n m : ℕ) (f : Fin n → List α),
    (∀ i, (f i).length = m) → ((List.finRange n).flatMap f).length = n * m
  | 0, _, _, _ => by simp
  | n + 1, m, f, hf => by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append, hf 0,
        length_flatMap_finRange n m (fun i => f i.succ) (fun i => hf i.succ)]
      ring

theorem encodeSig_decodeSig {σ : OptimalOTS.OracleAlgorithm.Signature} (h : σ.length = sigBits) :
    encodeSig (decodeSig σ).1 (decodeSig σ).2 = σ := by
  unfold encodeSig decodeSig
  dsimp only
  have h1 : (σ.take nonceBits).length = nonceBits := by
    rw [List.length_take, h]
    decide
  rw [toBits_ofBits _ h1]
  have h2 : ((List.finRange numChains).flatMap fun i =>
      OptimalOTS.toBits (OptimalOTS.ofBits wordBits
        ((σ.drop (nonceBits + i.val * wordBits)).take wordBits))) =
      (List.finRange numChains).flatMap (fun i =>
        ((σ.drop nonceBits).drop (i.val * wordBits)).take wordBits) := by
    congr 1
    funext i
    have hl : ((σ.drop (nonceBits + i.val * wordBits)).take wordBits).length = wordBits := by
      rw [List.length_take, List.length_drop, h]
      have := i.isLt
      unfold sigBits nonceBits numChains wordBits at *
      omega
    rw [toBits_ofBits _ hl, List.drop_drop]
  rw [h2]
  have hdroplen : (σ.drop nonceBits).length = numChains * wordBits := by
    rw [List.length_drop, h]
    unfold sigBits
    omega
  rw [flatMap_finRange_chunks numChains wordBits (σ.drop nonceBits) hdroplen, List.take_append_drop]

/-- Root `i` of a packed root string. -/
def unpackRoot (u : BitVec (numChains * OptimalOTS.hashBits)) (i : Fin numChains) :
    BitVec OptimalOTS.hashBits :=
  OptimalOTS.ofBits OptimalOTS.hashBits
    (((OptimalOTS.toBits u).drop (i.val * OptimalOTS.hashBits)).take OptimalOTS.hashBits)

theorem unpackRoot_packRoots (r : Fin numChains → BitVec OptimalOTS.hashBits) (i : Fin numChains) :
    unpackRoot (packRoots r) i = r i := by
  unfold unpackRoot packRoots
  rw [toBits_ofBits _ (length_flatMap_finRange numChains OptimalOTS.hashBits _
      (fun j => length_toBits (r j))),
    drop_take_flatMap_finRange' numChains OptimalOTS.hashBits _ (fun j => length_toBits (r j)) i,
    ofBits_toBits]

theorem packRoots_injective : Function.Injective packRoots := fun r r' h =>
  funext fun i => by rw [← unpackRoot_packRoots r i, h, unpackRoot_packRoots]

theorem msgNonceInput_inj {m m' : OptimalOTS.Message} {r r' : BitVec nonceBits}
    (h : msgNonceInput m r = msgNonceInput m' r') : m = m' ∧ r = r' := by
  unfold msgNonceInput at h
  replace h : (r ++ m : BitVec (nonceBits + OptimalOTS.msgBits)) = r' ++ m' := h
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_append] at this
    rwa [if_pos hi, if_pos hi] at this
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x => x.getLsbD (OptimalOTS.msgBits + i)) h
    simp only [BitVec.getLsbD_append] at this
    rwa [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this

end Submissions.UpperRiscvHint
