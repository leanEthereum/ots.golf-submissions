import OptimalOTS.OracleAlgorithm

open OracleSpec OracleComp ENNReal

noncomputable section

namespace Submissions.UpperRiscvHint

/-- Number of WOTS chains. -/
def numChains : ℕ := 32

/-- Bit-length of each chain word. -/
def wordBits : ℕ := 160

/-- Bit-length of the signing nonce. -/
def nonceBits : ℕ := 256

/-- Exact bit-length of an encoded signature: 256 + 32 * 160 = 5376 ≤ 5504. -/
def sigBits : ℕ := nonceBits + numChains * wordBits

/-- Target sum of the 32 4-bit digits. -/
def targetSum : ℕ := 315

/-- Number of random nonces tried during signing. -/
def maxSignAttempts : ℕ := 400000

/-- Extract the `i`-th 4-bit digit of a 256-bit hash. -/
def extractDigit (h : BitVec OptimalOTS.hashBits) (i : Fin numChains) : ℕ :=
  (h.extractLsb' (4 * i.val) 4).toNat

/-- Sum of the 32 4-bit digits of a 256-bit hash. -/
def digitSum (h : BitVec OptimalOTS.hashBits) : ℕ :=
  ((List.finRange numChains).map (extractDigit h)).sum

theorem extractDigit_lt (h : BitVec OptimalOTS.hashBits) (i : Fin numChains) :
    extractDigit h i < 16 := by
  unfold extractDigit
  exact BitVec.isLt _

/-- Concatenate `m` (low 256 bits) and `r` (high 256 bits) into a 512-bit query. -/
def msgNonceInput (m : OptimalOTS.Message) (r : BitVec nonceBits) : BitVec 512 :=
  r ++ m

/-- Pack 32 256-bit chain roots into an 8192-bit query, root `0` in the lowest bits. -/
def packRoots (roots : Fin numChains → BitVec OptimalOTS.hashBits) : BitVec (numChains * OptimalOTS.hashBits) :=
  OptimalOTS.ofBits (numChains * OptimalOTS.hashBits)
    ((List.finRange numChains).flatMap fun i => OptimalOTS.toBits (roots i))

/-- Encode a nonce and 32 160-bit chain words into a 5248-bit signature. -/
def encodeSig (r : BitVec nonceBits) (words : Fin numChains → BitVec wordBits) :
    OptimalOTS.OracleAlgorithm.Signature :=
  OptimalOTS.toBits r ++ (List.finRange numChains).flatMap fun i => OptimalOTS.toBits (words i)

/-- Decode a signature into a nonce and 32 160-bit chain words. -/
def decodeSig (σ : OptimalOTS.OracleAlgorithm.Signature) :
    BitVec nonceBits × (Fin numChains → BitVec wordBits) :=
  let r := OptimalOTS.ofBits nonceBits (σ.take nonceBits)
  let words := fun i : Fin numChains =>
    OptimalOTS.ofBits wordBits ((σ.drop (nonceBits + i.val * wordBits)).take wordBits)
  (r, words)

/-- Iterate the 160-bit chain hash `k` times. -/
def chainIter : ℕ → BitVec wordBits → OracleComp OptimalOTS.Spec (BitVec wordBits)
  | 0, v => pure v
  | k + 1, v => do
      let h ← OptimalOTS.hash v
      chainIter k (h.truncate wordBits)

/-- Do `k + 1` chain hashes, returning the full 256-bit output of the last hash. -/
def chainFinish : ℕ → BitVec wordBits → OracleComp OptimalOTS.Spec (BitVec OptimalOTS.hashBits)
  | 0, v => OptimalOTS.hash v
  | k + 1, v => do
      let h ← OptimalOTS.hash v
      chainFinish k (h.truncate wordBits)

/-- Map an oracle computation over `Fin n`. -/
def evalFin {α : Type} : {n : ℕ} → (Fin n → OracleComp OptimalOTS.Spec α) →
    OracleComp OptimalOTS.Spec (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
      let x ← f 0
      let xs ← evalFin (fun i : Fin n => f i.succ)
      pure (Fin.cons x xs)

/-- Key generation: sample 32 160-bit secrets, hash each 16 times, hash all 32 roots. -/
def wotsKeygen : OracleComp OptimalOTS.Spec (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) := do
  let sk ← evalFin (fun _ : Fin numChains => OptimalOTS.sampleBits wordBits)
  let roots ← evalFin (fun i : Fin numChains => chainFinish 15 (sk i))
  let pkHash ← OptimalOTS.hash (packRoots roots)
  pure (pkHash.truncate OptimalOTS.pkBits, sk)

/-- Try up to `attempts` distinct nonces `r₀ + t` to find one whose 32 4-bit digits sum to `targetSum`. -/
def signLoop (sk : Fin numChains → BitVec wordBits) (m : OptimalOTS.Message)
    (r₀ : BitVec nonceBits) :
    ℕ → OracleComp OptimalOTS.Spec (Option OptimalOTS.OracleAlgorithm.Signature)
  | 0 => pure none
  | attempts + 1 => do
      let r := r₀ + BitVec.ofNat nonceBits attempts
      let h ← OptimalOTS.hash (msgNonceInput m r)
      if digitSum h = targetSum then do
        let words ← evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))
        pure (some (encodeSig r words))
      else
        signLoop sk m r₀ attempts

/-- Signing algorithm. -/
def wotsSign (sk : Fin numChains → BitVec wordBits) (m : OptimalOTS.Message) :
    OracleComp OptimalOTS.Spec (Option OptimalOTS.OracleAlgorithm.Signature) := do
  let r₀ ← OptimalOTS.sampleBits nonceBits
  signLoop sk m r₀ maxSignAttempts

/-- Verification algorithm. -/
def wotsVerify (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) : OracleComp OptimalOTS.Spec Bool := do
  if σ.length ≠ sigBits then
    pure false
  else
    let h ← OptimalOTS.hash (msgNonceInput m (decodeSig σ).1)
    if digitSum h ≠ targetSum then
      pure false
    else do
      let roots ← evalFin (fun i : Fin numChains => chainFinish (15 - extractDigit h i) ((decodeSig σ).2 i))
      let pkHash ← OptimalOTS.hash (packRoots roots)
      pure (decide (pkHash.truncate OptimalOTS.pkBits = pk))

/-- The Target-Sum WOTS scheme. -/
def wotsScheme : OptimalOTS.OracleAlgorithm.Scheme where
  SecretKey := Fin numChains → BitVec wordBits
  keygen := wotsKeygen
  sign := wotsSign
  verify := wotsVerify

end Submissions.UpperRiscvHint
