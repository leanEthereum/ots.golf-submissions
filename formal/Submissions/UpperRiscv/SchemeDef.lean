import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import OptimalOTS.Model
import OptimalOTS.OracleAlgorithm
import Submissions.UpperRiscv.Valid

/-!
# The 32-chain 160-bit untweaked OTS scheme

* 32 chains of length 16 (`t ∈ Fin 16`), 160-bit chain values, untweaked queries.
* Keygen: 32 uniform 160-bit seeds, 16 hashes per chain (512 queries of 160 bits), 1 root hash of
  `32 × 192 = 6144` bits (`12` compressions), total keygen cost `524`. Public key is the low 128
  bits of the root hash.
* Signing: up to `2 ^ 20` fresh random 128-bit nonces `η`; query `H(η ++ m)` (384 bits, 1
  compression); accept when the low 128 bits have nibble sum `160`; disclose `c_{k, 15 - nibble k}`
  for each `k ∈ Fin 32`. Total signature length `128 + 32 * 160 = 5248` bits.
* Verification: check length `5248`, query `H(η ++ m)`, check nibble sum `160`, run `1 + nibble k`
  hashes on chain `k` for `k = 0 .. 31`, pack the 32 low-192-bit outputs into 6144 bits, hash, and
  compare the low 128 bits with `pk`.
-/

open OptimalOTS OracleSpec OracleComp ENNReal

noncomputable section

open scoped Classical

namespace Submissions.UpperRiscv

abbrev Nonce := BitVec 128
abbrev EncInput := BitVec (128 + msgBits)

def sigBits : ℕ := 5248
def trials : ℕ := 2 ^ 20

/-! ## `toBits` and `ofBits` roundtrip -/

private theorem foldr_toBits_eq : ∀ (n : ℕ) (x : BitVec n),
    (toBits x).foldr (fun b acc => b.toNat + 2 * acc) 0 = x.toNat := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [toBits, Subsingleton.elim x (0 : BitVec 0)]
  | succ n ih =>
    intro x
    have h1 : toBits x = x.getLsbD 0 :: toBits (x.extractLsb' 1 n) := by
      unfold toBits
      rw [List.ofFn_succ]
      congr 1
      refine congrArg List.ofFn (funext fun i => ?_)
      simp [i.isLt, add_comm]
    rw [h1, List.foldr_cons, ih (x.extractLsb' 1 n)]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_one,
      Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    have h0 : (x.getLsbD 0).toNat = x.toNat % 2 := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
    rw [h0]
    omega

theorem ofBits_toBits {n : ℕ} (x : BitVec n) : ofBits n (toBits x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [ofBits, foldr_toBits_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem length_toBits {n : ℕ} (x : BitVec n) : (toBits x).length = n := by
  simp [toBits]

theorem getLsbD_ofBits (n : ℕ) (l : List Bool) {i : ℕ} (hi : i < n) :
    (ofBits n l).getLsbD i = l.getD i false := by
  rw [ofBits]
  have hfold : ∀ (l : List Bool) (i : ℕ),
      (l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0).testBit i = l.getD i false := by
    intro l
    induction l with
    | nil =>
      intro i; simp [List.getD]
    | cons b bs ih =>
      intro i
      rw [List.foldr_cons]
      cases i with
      | zero =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          Nat.testBit_zero]
        cases b <;> simp
      | succ i =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        rw [Nat.testBit_succ]
        have hdiv : (b.toNat + 2 * bs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0) / 2 =
            bs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 := by
          cases b <;> simp [Nat.add_mul_div_left]
        rw [hdiv]
        simpa [List.getD_eq_getElem?_getD] using ih i
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, hfold]

/-! ## Root-input packing -/

/-- Pack 32 words of 192 bits into one 6144-bit vector, placing `tops k` at bit offset `192 * k`. -/
def packRoot (tops : Fin 32 → BitVec 192) : BitVec 6144 :=
  ofBits 6144 (List.ofFn fun i : Fin 6144 => (tops ⟨i.val / 192, by omega⟩).getLsbD (i.val % 192))

theorem getLsbD_packRoot (tops : Fin 32 → BitVec 192) {i : ℕ} (hi : i < 6144) :
    (packRoot tops).getLsbD i = (tops ⟨i / 192, by omega⟩).getLsbD (i % 192) := by
  unfold packRoot
  rw [getLsbD_ofBits 6144 _ hi, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos hi, Option.getD_some]

theorem extractLsb'_packRoot (tops : Fin 32 → BitVec 192) (j : Fin 32) :
    (packRoot tops).extractLsb' (192 * j.val) 192 = tops j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
    getLsbD_packRoot tops (by omega)]
  have hdiv : (192 * j.val + i) / 192 = j.val := by omega
  have hmod : (192 * j.val + i) % 192 = i := by omega
  have hfin : (⟨(192 * j.val + i) / 192, by omega⟩ : Fin 32) = j := Fin.ext hdiv
  rw [hfin, hmod]

theorem packRoot_injective : Function.Injective packRoot := by
  intro t₁ t₂ h
  funext j
  have := congrArg (fun v => v.extractLsb' (192 * j.val) 192) h
  rwa [extractLsb'_packRoot, extractLsb'_packRoot] at this

/-! ## Signature encoding -/

/-- Encode a nonce and 32 chain words into a 5248-bit signature. -/
def encodeSig (η : Nonce) (words : Fin 32 → BitVec 160) : List Bool :=
  toBits η ++ (List.finRange 32).flatMap fun k => toBits (words k)

theorem length_encodeSig (η : Nonce) (words : Fin 32 → BitVec 160) :
    (encodeSig η words).length = sigBits := by
  unfold encodeSig sigBits
  rw [List.length_append, length_toBits, List.length_flatMap]
  have hmap : ((List.finRange 32).map fun k => (toBits (words k)).length) =
      List.replicate 32 160 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_replicate, length_toBits]
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem take_encodeSig (η : Nonce) (words : Fin 32 → BitVec 160) :
    (encodeSig η words).take 128 = toBits η := by
  unfold encodeSig
  rw [List.take_append_of_le_length (by rw [length_toBits]),
    List.take_of_length_le (by rw [length_toBits])]

theorem ofBits_take_encodeSig (η : Nonce) (words : Fin 32 → BitVec 160) :
    ofBits 128 ((encodeSig η words).take 128) = η := by
  rw [take_encodeSig, ofBits_toBits]

private theorem flatMap_finRange_drop_take (f : Fin 32 → List Bool)
    (hlen : ∀ k, (f k).length = 160) (k : Fin 32) :
    (((List.finRange 32).flatMap f).drop (160 * k.val)).take 160 = f k := by
  have hsplit : List.finRange 32 =
      (List.finRange 32).take k.val ++ k :: (List.finRange 32).drop (k.val + 1) := by
    have hk : k.val < (List.finRange 32).length := by simp [k.isLt]
    have hget : (List.finRange 32)[k.val]'hk = k := by simp
    conv_lhs => rw [← List.take_append_drop k.val (List.finRange 32)]
    congr 1
    rw [List.drop_eq_getElem_cons hk, hget]
  have hprelen : (((List.finRange 32).take k.val).flatMap f).length = 160 * k.val := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange 32).take k.val).map fun j => (f j).length) =
        List.replicate k.val 160 := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rw [List.getElem_map, List.getElem_replicate, hlen]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append, hprelen, Nat.sub_self,
    List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hprelen), List.nil_append,
    List.take_append_of_le_length (le_of_eq (hlen k).symm),
    List.take_of_length_le (le_of_eq (hlen k))]

theorem ofBits_drop_take_encodeSig (η : Nonce) (words : Fin 32 → BitVec 160) (k : Fin 32) :
    ofBits 160 (((encodeSig η words).drop (128 + 160 * k.val)).take 160) = words k := by
  unfold encodeSig
  have h1 : ((toBits η ++ (List.finRange 32).flatMap fun j => toBits (words j)).drop
      (128 + 160 * k.val)) =
      (((List.finRange 32).flatMap fun j => toBits (words j)).drop (160 * k.val)) := by
    rw [List.drop_append, length_toBits,
      List.drop_eq_nil_of_le (by rw [length_toBits]; omega), List.nil_append]
    simp
  rw [h1, flatMap_finRange_drop_take (fun j => toBits (words j)) (fun j => length_toBits _) k,
    ofBits_toBits]

theorem encodeSig_eq_iff {η₁ η₂ : Nonce} {w₁ w₂ : Fin 32 → BitVec 160} :
    encodeSig η₁ w₁ = encodeSig η₂ w₂ ↔ η₁ = η₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun l => ofBits 128 (l.take 128)) h
      rwa [ofBits_take_encodeSig, ofBits_take_encodeSig] at h1
    · funext k
      have h1 := congrArg (fun l => ofBits 160 ((l.drop (128 + 160 * k.val)).take 160)) h
      rwa [ofBits_drop_take_encodeSig, ofBits_drop_take_encodeSig] at h1
  · rintro ⟨rfl, rfl⟩; rfl

theorem getElem?_toBits {n : ℕ} (x : BitVec n) {i : ℕ} (hi : i < n) :
    (toBits x)[i]? = some (x.getLsbD i) := by
  unfold toBits
  rw [List.getElem?_ofFn, dif_pos hi]

theorem ofBits_extract_sig_eq (σ : List Bool) (hlen : σ.length = sigBits) :
    encodeSig (ofBits 128 (σ.take 128))
      (fun k => ofBits 160 ((σ.drop (128 + 160 * k.val)).take 160)) = σ := by
  set lhs := encodeSig (ofBits 128 (σ.take 128))
    (fun k => ofBits 160 ((σ.drop (128 + 160 * k.val)).take 160)) with hlhs_def
  have hlhs_len : lhs.length = sigBits := length_encodeSig _ _
  apply List.ext_getElem?
  intro i
  by_cases hi_lt : i < sigBits
  · have hσ : i < σ.length := by omega
    by_cases hi : i < 128
    · have htake : lhs.take 128 = toBits (ofBits 128 (σ.take 128)) := take_encodeSig _ _
      have hget := congrArg (fun l => l[i]?) htake
      rw [List.getElem?_take_of_lt hi] at hget
      rw [hget, getElem?_toBits _ hi, getLsbD_ofBits 128 _ hi, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hσ, Option.getD_some]
    · let k : Fin 32 := ⟨(i - 128) / 160, by unfold sigBits at hi_lt; omega⟩
      let r : ℕ := (i - 128) % 160
      have hr : r < 160 := Nat.mod_lt _ (by omega)
      have hi_eq : 128 + 160 * k.val + r = i := by
        change 128 + 160 * ((i - 128) / 160) + (i - 128) % 160 = i; omega
      have hslice : (lhs.drop (128 + 160 * k.val)).take 160 =
          toBits (ofBits 160 ((σ.drop (128 + 160 * k.val)).take 160)) := by
        rw [hlhs_def]
        unfold encodeSig
        have hdrop : ((toBits (ofBits 128 (σ.take 128)) ++
            (List.finRange 32).flatMap fun j =>
              toBits (ofBits 160 ((σ.drop (128 + 160 * j.val)).take 160))).drop
            (128 + 160 * k.val)) =
            (((List.finRange 32).flatMap fun j =>
              toBits (ofBits 160 ((σ.drop (128 + 160 * j.val)).take 160))).drop (160 * k.val)) := by
          rw [List.drop_append, length_toBits,
            List.drop_eq_nil_of_le (by rw [length_toBits]; omega), List.nil_append]
          simp
        rw [hdrop, flatMap_finRange_drop_take _ (fun _ => length_toBits _) k]
      have hget := congrArg (fun l => l[r]?) hslice
      rw [List.getElem?_take_of_lt hr, List.getElem?_drop, hi_eq] at hget
      rw [hget, getElem?_toBits _ hr, getLsbD_ofBits 160 _ hr, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hr, List.getElem?_drop, hi_eq, List.getElem?_eq_getElem hσ,
        Option.getD_some]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## The OTS scheme -/

/-- Run `n + 1` sequential 160-bit chain hashes starting from `x`, returning the final 256-bit output. -/
def chainEval : ℕ → BitVec 160 → OracleComp Spec (BitVec 256)
  | 0, x => hash x
  | n + 1, x => do
    let h ← hash x
    chainEval n (h.setWidth 160)

/-- Build one chain of 16 values (`t = 0 .. 15`) from a seed, returning all 16 inputs and the
192-bit top value. -/
def chainBuildAux : (rem : ℕ) → BitVec 160 → (Fin 16 → BitVec 160) →
    OracleComp Spec ((Fin 16 → BitVec 160) × BitVec 192)
  | 0, x, acc => do
    let h ← hash x
    pure (Function.update acc ⟨15, by omega⟩ x, h.setWidth 192)
  | rem + 1, x, acc =>
    let t := 14 - rem
    if ht : t < 16 then do
      let h ← hash x
      chainBuildAux rem (h.setWidth 160) (Function.update acc ⟨t, ht⟩ x)
    else do
      let h ← hash x
      pure (acc, h.setWidth 192)

/-- Build one complete 16-step chain from its seed. -/
def chainBuild (seed : BitVec 160) : OracleComp Spec ((Fin 16 → BitVec 160) × BitVec 192) :=
  chainBuildAux 15 seed (fun _ => 0)

/-- Build all 32 chains in order `k = 0 .. 31`. -/
def keygenChainsFrom : (rem : ℕ) → (Fin 32 → Fin 16 → BitVec 160) → (Fin 32 → BitVec 192) →
    OracleComp Spec ((Fin 32 → Fin 16 → BitVec 160) × (Fin 32 → BitVec 192))
  | 0, skAcc, topAcc => pure (skAcc, topAcc)
  | rem + 1, skAcc, topAcc =>
    let k := 31 - rem
    if hk : k < 32 then do
      let seed ← sampleBits 160
      let (ch, top) ← chainBuild seed
      keygenChainsFrom rem (Function.update skAcc ⟨k, hk⟩ ch) (Function.update topAcc ⟨k, hk⟩ top)
    else pure (skAcc, topAcc)

/-- Key generation: sample 32 seeds, evaluate all 32 chains, and hash the 6144-bit root input. -/
def schemeKeygen : OracleComp Spec (PublicKey × (Fin 32 → Fin 16 → BitVec 160)) := do
  let (sk, tops) ← keygenChainsFrom 32 (fun _ _ => 0) (fun _ => 0)
  let rh ← hash (packRoot tops)
  return (rh.setWidth 128, sk)

/-- Disclosed chain height for chain `k` under index `idx`. -/
def discloseIdx (idx : BitVec 128) (k : Fin 32) : Fin 16 :=
  ⟨15 - nibble idx k, by have := nibble_lt idx k; omega⟩

/-- Extract the 32 disclosed chain words from a secret key for a given index. -/
def discloseWords (sk : Fin 32 → Fin 16 → BitVec 160) (idx : BitVec 128) :
    Fin 32 → BitVec 160 :=
  fun k => sk k (discloseIdx idx k)

/-- The signing loop: try up to `k` distinct fresh random nonces. -/
def schemeSignLoop (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    ℕ → Finset Nonce → OracleComp Spec (Option (List Bool))
  | 0, _ => pure none
  | k + 1, tried =>
    let fresh := Finset.univ \ tried
    if h : 0 < fresh.card then do
      let j ← (liftM ($[0..(fresh.card - 1)]) : OracleComp Spec (Fin (fresh.card - 1 + 1)))
      let η : Nonce := (fresh.equivFin.symm (Fin.cast (by omega) j)).1
      let w ← hash (η ++ m)
      let idx := w.setWidth 128
      if nibbleSum idx = targetSum then
        return some (encodeSig η (discloseWords sk idx))
      else
        schemeSignLoop sk m k (insert η tried)
    else
      pure none

/-- Signing algorithm. -/
def schemeSign (sk : Fin 32 → Fin 16 → BitVec 160) (m : Message) :
    OracleComp Spec (Option (List Bool)) :=
  schemeSignLoop sk m trials ∅

/-- Evaluate chains `k = 0 .. 31` in order during verification. -/
def verifyChainsFrom (idx : BitVec 128) (σ : List Bool) :
    (rem : ℕ) → (Fin 32 → BitVec 192) → OracleComp Spec (Fin 32 → BitVec 192)
  | 0, acc => pure acc
  | rem + 1, acc =>
    let k := 31 - rem
    if hk : k < 32 then do
      let v := ofBits 160 ((σ.drop (128 + 160 * k)).take 160)
      let out ← chainEval (nibble idx ⟨k, hk⟩) v
      verifyChainsFrom idx σ rem (Function.update acc ⟨k, hk⟩ (out.setWidth 192))
    else pure acc

/-- Deterministic verification algorithm, matching the RV64IM image query-for-query. -/
def schemeVerify (pk : PublicKey) (m : Message) (σ : List Bool) : OracleComp Spec Bool := do
  if σ.length != sigBits then
    return false
  let η : Nonce := ofBits 128 (σ.take 128)
  let idxHash ← hash (η ++ m)
  let idx : BitVec 128 := idxHash.setWidth 128
  if nibbleSum idx != targetSum then
    return false
  let tops ← verifyChainsFrom idx σ 32 (fun _ => 0)
  let rootHash ← hash (packRoot tops)
  return decide (rootHash.setWidth 128 = pk)

/-- The concrete `OracleAlgorithm.Scheme`. -/
def scheme : OracleAlgorithm.Scheme where
  SecretKey := Fin 32 → Fin 16 → BitVec 160
  keygen := schemeKeygen
  sign := schemeSign
  verify := schemeVerify

end Submissions.UpperRiscv
