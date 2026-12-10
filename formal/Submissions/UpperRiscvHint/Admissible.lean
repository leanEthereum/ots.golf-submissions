import Submissions.UpperRiscvHint.Scheme
import Submissions.UpperRiscvHint.Cache
import Submissions.UpperRiscvHint.DigitSum

open OracleSpec OracleComp ENNReal
open scoped BigOperators

noncomputable section

namespace Submissions.UpperRiscvHint

/-- `CostAtMost` for `pure`. -/
theorem costAtMost_pure {α : Type} (x : α) (b : ℕ) :
    OptimalOTS.CostAtMost (pure x : OracleComp OptimalOTS.Spec α) b := by
  trivial

/-- `CostAtMost` for `bind`. -/
theorem costAtMost_bind {α β : Type} {oa : OracleComp OptimalOTS.Spec α}
    {f : α → OracleComp OptimalOTS.Spec β} {b₁ b₂ : ℕ}
    (h₁ : OptimalOTS.CostAtMost oa b₁) (h₂ : ∀ x, OptimalOTS.CostAtMost (f x) b₂) :
    OptimalOTS.CostAtMost (oa >>= f) (b₁ + b₂) := by
  induction oa using OracleComp.inductionOn generalizing b₁ with
  | pure x =>
      simp only [pure_bind]
      exact OptimalOTS.CostAtMost.mono (h₂ x) (Nat.le_add_left b₂ b₁)
  | query_bind t k ih =>
      simp only [bind_assoc, OptimalOTS.CostAtMost, isQueryBound_query_bind_iff] at h₁ ⊢
      refine ⟨le_trans h₁.1 (Nat.le_add_right b₁ b₂), fun u => ?_⟩
      have hsub : b₁ + b₂ - OptimalOTS.queryCost t = (b₁ - OptimalOTS.queryCost t) + b₂ :=
        Nat.sub_add_comm h₁.1
      rw [hsub]
      exact ih u (h₁.2 u)

/-- Any `ProbComp` lifted into `Spec` has cost 0. -/
theorem costAtMost_liftProb {α : Type} (oa : ProbComp α) :
    OptimalOTS.CostAtMost (liftM oa : OracleComp OptimalOTS.Spec α) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact costAtMost_pure x 0
  | query_bind t k ih =>
      have h : (liftM (liftM (unifSpec.query t) >>= k) : OracleComp OptimalOTS.Spec α) =
          (liftM (OptimalOTS.Spec.query (Sum.inl t)) : OracleComp OptimalOTS.Spec _) >>=
            fun u => liftM (k u) := by
        rfl
      rw [h]
      unfold OptimalOTS.CostAtMost
      rw [isQueryBound_query_bind_iff]
      exact ⟨by simp [OptimalOTS.queryCost], fun u => by
        simpa [OptimalOTS.queryCost, OptimalOTS.CostAtMost] using ih u⟩

theorem costAtMost_ite {α : Type} {p : Prop} {inst : Decidable p}
    {a b : OracleComp OptimalOTS.Spec α} {c : ℕ}
    (ha : p → OptimalOTS.CostAtMost a c) (hb : ¬p → OptimalOTS.CostAtMost b c) :
    OptimalOTS.CostAtMost (@ite _ p inst a b) c := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

theorem deterministic_ite {α : Type} {p : Prop} {inst : Decidable p}
    {a b : OracleComp OptimalOTS.Spec α}
    (ha : p → OptimalOTS.Deterministic a) (hb : ¬p → OptimalOTS.Deterministic b) :
    OptimalOTS.Deterministic (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

/-- `CostAtMost` for `sampleBits` is 0. -/
theorem costAtMost_sampleBits (n : ℕ) :
    OptimalOTS.CostAtMost (OptimalOTS.sampleBits n) 0 :=
  costAtMost_liftProb ($ᵗ BitVec n)

/-- `CostAtMost` for `hash` is `blockCost k`. -/
theorem costAtMost_hash {k : ℕ} (u : BitVec k) :
    OptimalOTS.CostAtMost (OptimalOTS.hash u) (OptimalOTS.blockCost k) := by
  unfold OptimalOTS.hash OptimalOTS.CostAtMost
  simp [OptimalOTS.queryCost]

/-- `CostAtMost` for `chainIter k v` is `k`. -/
theorem costAtMost_chainIter (k : ℕ) (v : BitVec wordBits) :
    OptimalOTS.CostAtMost (chainIter k v) k := by
  induction k generalizing v with
  | zero => exact costAtMost_pure v 0
  | succ k ih =>
      unfold chainIter
      have h1 : OptimalOTS.CostAtMost (OptimalOTS.hash v) 1 := by
        have := costAtMost_hash v
        have hbc : OptimalOTS.blockCost wordBits = 1 := by decide
        rwa [hbc] at this
      have := costAtMost_bind h1 (fun h => ih (h.truncate wordBits))
      rwa [Nat.add_comm] at this

/-- `CostAtMost` for `chainFinish k v` is `k + 1`. -/
theorem costAtMost_chainFinish (k : ℕ) (v : BitVec wordBits) :
    OptimalOTS.CostAtMost (chainFinish k v) (k + 1) := by
  induction k generalizing v with
  | zero =>
      unfold chainFinish
      have := costAtMost_hash v
      have hbc : OptimalOTS.blockCost wordBits = 1 := by decide
      rwa [hbc] at this
  | succ k ih =>
      unfold chainFinish
      have h1 : OptimalOTS.CostAtMost (OptimalOTS.hash v) 1 := by
        have := costAtMost_hash v
        have hbc : OptimalOTS.blockCost wordBits = 1 := by decide
        rwa [hbc] at this
      have := costAtMost_bind h1 (fun h => ih (h.truncate wordBits))
      rwa [Nat.add_comm] at this

/-- `CostAtMost` for `evalFin`. -/
theorem costAtMost_evalFin {α : Type} : ∀ {n : ℕ} {f : Fin n → OracleComp OptimalOTS.Spec α}
    {c : Fin n → ℕ}, (∀ i, OptimalOTS.CostAtMost (f i) (c i)) →
    OptimalOTS.CostAtMost (evalFin f) (∑ i : Fin n, c i)
  | 0, _, _, _ => by simp [evalFin]; exact costAtMost_pure _ 0
  | n + 1, f, c, hf => by
      simp only [evalFin, Fin.sum_univ_succ]
      refine costAtMost_bind (hf 0) (fun x => ?_)
      have hrest := costAtMost_evalFin (n := n) (f := fun i => f i.succ)
        (c := fun i => c i.succ) (fun i => hf i.succ)
      have := costAtMost_bind hrest (fun xs => costAtMost_pure (Fin.cons (α := fun _ => α) x xs) 0)
      simpa using this

/-- `Deterministic` for `pure`. -/
theorem deterministic_pure {α : Type} (x : α) :
    OptimalOTS.Deterministic (pure x : OracleComp OptimalOTS.Spec α) := by
  trivial

/-- `Deterministic` for `bind`. -/
theorem deterministic_bind {α β : Type} {oa : OracleComp OptimalOTS.Spec α}
    {f : α → OracleComp OptimalOTS.Spec β}
    (h₁ : OptimalOTS.Deterministic oa) (h₂ : ∀ x, OptimalOTS.Deterministic (f x)) :
    OptimalOTS.Deterministic (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using h₂ x
  | query_bind t k ih =>
      simp only [bind_assoc, OptimalOTS.Deterministic, isQueryBound_query_bind_iff] at h₁ ⊢
      exact ⟨h₁.1, fun u => ih u (h₁.2 u)⟩

/-- `Deterministic` for `hash`. -/
theorem deterministic_hash {k : ℕ} (u : BitVec k) :
    OptimalOTS.Deterministic (OptimalOTS.hash u) := by
  unfold OptimalOTS.hash OptimalOTS.Deterministic
  simp

/-- `Deterministic` for `chainFinish`. -/
theorem deterministic_chainFinish (k : ℕ) (v : BitVec wordBits) :
    OptimalOTS.Deterministic (chainFinish k v) := by
  induction k generalizing v with
  | zero => exact deterministic_hash v
  | succ k ih => exact deterministic_bind (deterministic_hash v) (fun h => ih (h.truncate wordBits))

/-- `Deterministic` for `evalFin`. -/
theorem deterministic_evalFin {α : Type} : ∀ {n : ℕ} {f : Fin n → OracleComp OptimalOTS.Spec α},
    (∀ i, OptimalOTS.Deterministic (f i)) → OptimalOTS.Deterministic (evalFin f)
  | 0, _, _ => deterministic_pure _
  | _n + 1, _f, hf =>
      deterministic_bind (hf 0) (fun x =>
        deterministic_bind (deterministic_evalFin (fun i => hf i.succ)) (fun xs =>
          deterministic_pure (Fin.cons (α := fun _ => α) x xs)))

theorem digitSum_eq_sum (h : BitVec OptimalOTS.hashBits) :
    digitSum h = ∑ i : Fin numChains, extractDigit h i := by
  unfold digitSum
  rw [Fin.sum_univ_def]

attribute [local irreducible] evalFin digitSum

theorem wotsScheme_verifyDeterministic : wotsScheme.VerifyDeterministic := by
  intro pk m σ
  show OptimalOTS.Deterministic (wotsVerify pk m σ)
  unfold wotsVerify
  by_cases hlen : σ.length ≠ sigBits
  · rw [if_pos hlen]; exact deterministic_pure false
  · rw [if_neg hlen]
    refine deterministic_bind (deterministic_hash _) (fun h => ?_)
    refine deterministic_ite (fun _ => deterministic_pure false) (fun _ => ?_)
    have hchains : OptimalOTS.Deterministic
        (evalFin (n := numChains) (fun i => chainFinish (15 - extractDigit h i) ((decodeSig σ).2 i))) :=
      deterministic_evalFin (fun i => deterministic_chainFinish _ _)
    refine deterministic_bind hchains (fun roots => ?_)
    refine deterministic_bind (deterministic_hash _) (fun pkHash => ?_)
    exact deterministic_pure _

theorem length_toBits {n : ℕ} (x : BitVec n) : (OptimalOTS.toBits x).length = n := by
  simp [OptimalOTS.toBits]

theorem length_encodeSig (r : BitVec nonceBits) (words : Fin numChains → BitVec wordBits) :
    (encodeSig r words).length = sigBits := by
  unfold encodeSig sigBits
  simp [length_toBits, List.length_flatMap]

theorem wotsScheme_signatureSize : wotsScheme.SignatureSizeAtMost OptimalOTS.maxSignatureBits := by
  intro sk m σ hmem
  change some σ ∈ support (wotsSign sk m) at hmem
  unfold wotsSign at hmem
  simp only [mem_support_bind_iff] at hmem
  rcases hmem with ⟨r₀, _, hmem⟩
  suffices ∀ attempts, some σ ∈ support (signLoop sk m r₀ attempts) → σ.length ≤ OptimalOTS.maxSignatureBits from
    this maxSignAttempts hmem
  intro attempts
  induction attempts with
  | zero => simp [signLoop]
  | succ attempts ih =>
      intro h
      simp only [signLoop, mem_support_bind_iff] at h
      rcases h with ⟨hval, _, h⟩
      by_cases hsum : digitSum hval = targetSum
      · simp only [hsum, ↓reduceIte, mem_support_bind_iff, mem_support_pure_iff] at h
        rcases h with ⟨words, _, heq⟩
        cases heq
        rw [length_encodeSig]
        decide
      · simp only [hsum, ↓reduceIte] at h
        exact ih h

theorem wotsScheme_rejectsOversized : wotsScheme.RejectsOversized OptimalOTS.maxSignatureBits := by
  intro pk m σ hgt
  change true ∉ support (wotsVerify pk m σ)
  unfold wotsVerify
  have hne : σ.length ≠ sigBits := by
    unfold sigBits nonceBits numChains wordBits
    unfold OptimalOTS.maxSignatureBits at hgt
    omega
  simp [hne]

theorem wotsScheme_keygenCost : wotsScheme.KeygenCostAtMost OptimalOTS.keygenBudget := by
  change OptimalOTS.CostAtMost wotsKeygen OptimalOTS.keygenBudget
  unfold wotsKeygen
  have h1 : OptimalOTS.CostAtMost (evalFin (fun _ : Fin numChains => OptimalOTS.sampleBits wordBits)) 0 := by
    have := costAtMost_evalFin (c := fun _ : Fin numChains => 0) (fun _ => costAtMost_sampleBits wordBits)
    simpa using this
  have h2 : ∀ sk : Fin numChains → BitVec wordBits,
      OptimalOTS.CostAtMost (evalFin (fun i : Fin numChains => chainFinish 15 (sk i))) (32 * 16) := by
    intro sk
    have := costAtMost_evalFin (c := fun _ : Fin numChains => 16) (fun i => costAtMost_chainFinish 15 (sk i))
    have hsum : (∑ _i : Fin numChains, 16) = 32 * 16 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    rwa [hsum] at this
  have h3 : ∀ roots : Fin numChains → BitVec OptimalOTS.hashBits,
      OptimalOTS.CostAtMost (OptimalOTS.hash (packRoots roots)) 16 := by
    intro roots
    have := costAtMost_hash (packRoots roots)
    have hbc : OptimalOTS.blockCost (numChains * OptimalOTS.hashBits) = 16 := by decide
    rwa [hbc] at this
  refine OptimalOTS.CostAtMost.mono ?_ (show 0 + (32 * 16 + (16 + 0)) ≤ OptimalOTS.keygenBudget by decide)
  exact costAtMost_bind h1 (fun sk =>
    costAtMost_bind (h2 sk) (fun roots =>
      costAtMost_bind (h3 roots) (fun pkHash => costAtMost_pure _ 0)))

theorem costAtMost_signLoop (sk : Fin numChains → BitVec wordBits) (m : OptimalOTS.Message)
    (r₀ : BitVec nonceBits) (attempts : ℕ) :
    OptimalOTS.CostAtMost (signLoop sk m r₀ attempts) (attempts + targetSum) := by
  induction attempts with
  | zero => exact costAtMost_pure none _
  | succ attempts ih =>
      simp only [signLoop]
      have hhash : OptimalOTS.CostAtMost (OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts))) 1 := by
        have := costAtMost_hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts))
        have hbc : OptimalOTS.blockCost 512 = 1 := by decide
        rwa [hbc] at this
      have hstep : OptimalOTS.CostAtMost
          (OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)) >>= fun h =>
            if digitSum h = targetSum then do
              let words ← evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))
              pure (some (encodeSig (r₀ + BitVec.ofNat nonceBits attempts) words))
            else signLoop sk m r₀ attempts)
          (1 + (attempts + targetSum)) := by
        refine costAtMost_bind hhash (fun h => ?_)
        refine costAtMost_ite (fun hsum => ?_) (fun _ => ih)
        have hchains : OptimalOTS.CostAtMost
            (evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))) targetSum := by
          have := costAtMost_evalFin (c := fun i => extractDigit h i)
            (fun i => costAtMost_chainIter (extractDigit h i) (sk i))
          rw [← digitSum_eq_sum, hsum] at this
          exact this
        refine OptimalOTS.CostAtMost.mono
          (costAtMost_bind hchains (fun words => costAtMost_pure _ 0)) ?_
        omega
      exact OptimalOTS.CostAtMost.mono hstep (by omega)

theorem wotsScheme_signCost : wotsScheme.SignCostAtMost OptimalOTS.signBudget := by
  intro sk m
  change OptimalOTS.CostAtMost (wotsSign sk m) OptimalOTS.signBudget
  unfold wotsSign
  refine OptimalOTS.CostAtMost.mono
    (costAtMost_bind (costAtMost_sampleBits nonceBits) (fun r₀ => costAtMost_signLoop sk m r₀ maxSignAttempts)) ?_
  decide

theorem wotsScheme_verifyCost : wotsScheme.VerifyCostAtMost OptimalOTS.verifyBudget := by
  intro pk m σ
  change OptimalOTS.CostAtMost (wotsVerify pk m σ) OptimalOTS.verifyBudget
  unfold wotsVerify
  by_cases hlen : σ.length ≠ sigBits
  · rw [if_pos hlen]; exact costAtMost_pure false _
  · rw [if_neg hlen]
    have hhash : OptimalOTS.CostAtMost (OptimalOTS.hash (msgNonceInput m (decodeSig σ).1)) 1 := by
      have := costAtMost_hash (msgNonceInput m (decodeSig σ).1)
      have hbc : OptimalOTS.blockCost 512 = 1 := by decide
      rwa [hbc] at this
    refine OptimalOTS.CostAtMost.mono
      (costAtMost_bind hhash (b₂ := 32 * 16 + (16 + 0)) fun h => ?_) (by decide)
    refine costAtMost_ite (fun _ => costAtMost_pure false _) (fun _ => ?_)
    have hchains : OptimalOTS.CostAtMost
        (evalFin (fun i : Fin numChains => chainFinish (15 - extractDigit h i) ((decodeSig σ).2 i)))
        (32 * 16) := by
      have := costAtMost_evalFin (c := fun i => 15 - extractDigit h i + 1)
        (fun i => costAtMost_chainFinish (15 - extractDigit h i) ((decodeSig σ).2 i))
      refine OptimalOTS.CostAtMost.mono this ?_
      have hle : ∀ i : Fin numChains, 15 - extractDigit h i + 1 ≤ 16 := fun i => by omega
      calc ∑ i : Fin numChains, (15 - extractDigit h i + 1)
          ≤ ∑ _i : Fin numChains, 16 := Finset.sum_le_sum (fun i _ => hle i)
        _ = 32 * 16 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    have hpk : ∀ roots : Fin numChains → BitVec OptimalOTS.hashBits,
        OptimalOTS.CostAtMost (OptimalOTS.hash (packRoots roots)) 16 := by
      intro roots
      have := costAtMost_hash (packRoots roots)
      have hbc : OptimalOTS.blockCost (numChains * OptimalOTS.hashBits) = 16 := by decide
      rwa [hbc] at this
    exact costAtMost_bind hchains (fun roots =>
      costAtMost_bind (hpk roots) (fun pkHash => costAtMost_pure _ 0))

/-! ## Bit-encoding roundtrip -/

theorem testBit_foldr_bits (l : List Bool) :
    ∀ k : ℕ, (l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0).testBit k = l.getD k false := by
  induction l with
  | nil => intro k; simp
  | cons b bs ih =>
      intro k
      simp only [List.foldr_cons]
      cases k with
      | zero =>
          rw [Nat.testBit_zero]
          cases b <;> simp
      | succ k =>
          rw [Nat.testBit_succ]
          have hdiv : (b.toNat + 2 * bs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0) / 2 =
              bs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 := by
            cases b <;> (simp only [Bool.toNat, cond_false, cond_true]; omega)
          rw [hdiv, ih k]
          simp

theorem getLsbD_ofBits (n : ℕ) (l : List Bool) {i : ℕ} (hi : i < n) :
    (OptimalOTS.ofBits n l).getLsbD i = l.getD i false := by
  unfold OptimalOTS.ofBits
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, testBit_foldr_bits]

theorem ofBits_toBits {n : ℕ} (x : BitVec n) :
    OptimalOTS.ofBits n (OptimalOTS.toBits x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofBits n _ hi]
  simp [OptimalOTS.toBits, List.getD_eq_getElem?_getD, hi]

theorem drop_take_flatMap_finRange' {α : Type} : ∀ (n m : ℕ) (f : Fin n → List α)
    (_hf : ∀ i, (f i).length = m) (i : Fin n),
    (((List.finRange n).flatMap f).drop (i.val * m)).take m = f i
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, m, f, hf, i => by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          rw [List.take_append_of_le_length (le_of_eq (hf 0).symm),
              List.take_of_length_le (le_of_eq (hf 0))]
      | succ j =>
          simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_comm (j.val * m) m, ← List.drop_drop,
              List.drop_append_of_le_length (le_of_eq (hf 0).symm),
              List.drop_of_length_le (le_of_eq (hf 0)), List.nil_append]
          exact drop_take_flatMap_finRange' n m (fun k => f k.succ) (fun k => hf k.succ) j

theorem decodeSig_encodeSig (r : BitVec nonceBits) (words : Fin numChains → BitVec wordBits) :
    decodeSig (encodeSig r words) = (r, words) := by
  apply Prod.ext
  · unfold decodeSig encodeSig
    dsimp only
    have hlen : (OptimalOTS.toBits r).length = nonceBits := length_toBits r
    rw [List.take_append_of_le_length (le_of_eq hlen.symm),
        List.take_of_length_le (le_of_eq hlen), ofBits_toBits]
  · funext i
    unfold decodeSig encodeSig
    dsimp only
    have hlen : (OptimalOTS.toBits r).length = nonceBits := length_toBits r
    rw [← List.drop_drop, List.drop_append_of_le_length (le_of_eq hlen.symm),
        List.drop_of_length_le (le_of_eq hlen), List.nil_append]
    rw [drop_take_flatMap_finRange' numChains wordBits
      (fun j => OptimalOTS.toBits (words j)) (fun j => length_toBits (words j)) i]
    exact ofBits_toBits (words i)

/-! ## Pure fixed-oracle evaluators and correctness -/

def evalChainIter (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ℕ → BitVec wordBits → BitVec wordBits
  | 0, v => v
  | k + 1, v => evalChainIter O k ((O ⟨wordBits, v⟩).truncate wordBits)

def evalChainFinish (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ℕ → BitVec wordBits → BitVec OptimalOTS.hashBits
  | 0, v => O ⟨wordBits, v⟩
  | k + 1, v => evalChainFinish O k ((O ⟨wordBits, v⟩).truncate wordBits)

def evalVerify (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) : Bool :=
  if σ.length ≠ sigBits then
    false
  else
    let h := O ⟨512, msgNonceInput m (decodeSig σ).1⟩
    if digitSum h ≠ targetSum then
      false
    else
      let roots := fun i : Fin numChains =>
        evalChainFinish O (15 - extractDigit h i) ((decodeSig σ).2 i)
      let pkHash := O ⟨numChains * OptimalOTS.hashBits, packRoots roots⟩
      decide (pkHash.truncate OptimalOTS.pkBits = pk)

theorem evalChainFinish_evalChainIter (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ∀ (d n : ℕ) (_hd : d ≤ n) (v : BitVec wordBits),
      evalChainFinish O (n - d) (evalChainIter O d v) = evalChainFinish O n v
  | 0, n, _, v => rfl
  | d + 1, 0, hd, _ => by omega
  | d + 1, n + 1, hd, v => by
      simp only [Nat.succ_sub_succ_eq_sub, evalChainIter, evalChainFinish]
      exact evalChainFinish_evalChainIter O d n (by omega) _

theorem evalWithOracle_chainIter (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (k : ℕ) (v : BitVec wordBits) :
    evalWithOracle O (chainIter k v) = {evalChainIter O k v} := by
  induction k generalizing v with
  | zero => exact evalWithOracle_pure O v
  | succ k ih =>
      ext x
      simp only [chainIter, evalChainIter, evalWithOracle_bind, evalWithOracle_hash,
        Set.mem_singleton_iff, exists_eq_left, ih]

theorem evalWithOracle_chainFinish (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (k : ℕ) (v : BitVec wordBits) :
    evalWithOracle O (chainFinish k v) = {evalChainFinish O k v} := by
  induction k generalizing v with
  | zero => exact evalWithOracle_hash O v
  | succ k ih =>
      ext x
      simp only [chainFinish, evalChainFinish, evalWithOracle_bind, evalWithOracle_hash,
        Set.mem_singleton_iff, exists_eq_left, ih]

theorem evalWithOracle_evalFin_singleton {α : Type}
    (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    ∀ {n : ℕ} {f : Fin n → OracleComp OptimalOTS.Spec α} {g : Fin n → α},
      (∀ i, evalWithOracle O (f i) = {g i}) →
      evalWithOracle O (evalFin f) = {g}
  | 0, _, g, _ => by
      ext x
      simp only [evalFin, evalWithOracle_pure, Set.mem_singleton_iff]
      constructor <;> (intro h; funext i; exact Fin.elim0 i)
  | n + 1, f, g, hf => by
      have hrest := evalWithOracle_evalFin_singleton O (n := n)
        (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => hf i.succ)
      ext x
      simp only [evalFin, evalWithOracle_bind, hf 0, hrest, evalWithOracle_pure,
        Set.mem_singleton_iff, exists_eq_left]
      have hcons : Fin.cons (α := fun _ => α) (g 0) (fun i => g i.succ) = g := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]

theorem evalWithOracle_wotsVerify (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) :
    evalWithOracle O (wotsVerify pk m σ) = {evalVerify O pk m σ} := by
  unfold wotsVerify evalVerify
  by_cases hlen : σ.length ≠ sigBits
  · rw [if_pos hlen, if_pos hlen]; exact evalWithOracle_pure O false
  · rw [if_neg hlen, if_neg hlen]
    ext b
    simp only [evalWithOracle_bind, evalWithOracle_hash, Set.mem_singleton_iff, exists_eq_left]
    by_cases hsum : digitSum (O ⟨512, msgNonceInput m (decodeSig σ).1⟩) ≠ targetSum
    · rw [if_pos hsum, if_pos hsum, evalWithOracle_pure, Set.mem_singleton_iff]
    · rw [if_neg hsum, if_neg hsum]
      have hchains := evalWithOracle_evalFin_singleton O
        (f := fun i : Fin numChains =>
          chainFinish (15 - extractDigit (O ⟨512, msgNonceInput m (decodeSig σ).1⟩) i)
            ((decodeSig σ).2 i))
        (g := fun i : Fin numChains =>
          evalChainFinish O (15 - extractDigit (O ⟨512, msgNonceInput m (decodeSig σ).1⟩) i)
            ((decodeSig σ).2 i))
        (fun i => evalWithOracle_chainFinish O _ _)
      simp only [evalWithOracle_bind, hchains, evalWithOracle_hash, evalWithOracle_pure,
        Set.mem_singleton_iff, exists_eq_left]

theorem wotsScheme_correct : wotsScheme.Correct := by
  intro message
  rw [probTrue_eq_zero_iff]
  intro hmem
  rw [StateT.run'_eq, support_map] at hmem
  rcases hmem with ⟨⟨b, c'⟩, hbc, hb⟩
  dsimp only at hb
  subst hb
  have ⟨_, heval⟩ := mem_support_simulateQ_oracleImpl _ ∅ c' true hbc
  let O := oracleOfCache c'
  have hO := heval O (oracleConsistent_oracleOfCache c')
  rw [evalWithOracle_bind] at hO
  rcases hO with ⟨⟨pk, sk⟩, hkg, hO⟩
  rw [evalWithOracle_bind] at hO
  rcases hO with ⟨σ, hsign, hO⟩
  cases σ with
  | none =>
      simp [evalWithOracle_pure] at hO
  | some s =>
      rw [evalWithOracle_bind] at hO
      rcases hO with ⟨ok, hok, hres⟩
      simp only [evalWithOracle_pure, Set.mem_singleton_iff] at hres
      have hok_false : ok = false := by
        cases ok
        · rfl
        · simp at hres
      -- Extract keygen relation
      let sk_fn : Fin numChains → BitVec wordBits := sk
      replace hkg : (pk, sk_fn) ∈ evalWithOracle O wotsKeygen := hkg
      unfold wotsKeygen at hkg
      rw [evalWithOracle_bind] at hkg
      rcases hkg with ⟨sk', _, hkg⟩
      have hroots := evalWithOracle_evalFin_singleton O
        (f := fun i : Fin numChains => chainFinish 15 (sk' i))
        (g := fun i : Fin numChains => evalChainFinish O 15 (sk' i))
        (fun i => evalWithOracle_chainFinish O 15 (sk' i))
      simp only [evalWithOracle_bind, hroots, evalWithOracle_hash, evalWithOracle_pure,
        Set.mem_singleton_iff, exists_eq_left, Prod.mk.injEq] at hkg
      rcases hkg with ⟨rfl, hsk_eq⟩
      -- Extract sign relation
      let pk' : OptimalOTS.PublicKey :=
        (O ⟨numChains * OptimalOTS.hashBits, packRoots (fun i => evalChainFinish O 15 (sk' i))⟩).truncate OptimalOTS.pkBits
      replace hsign : some s ∈ evalWithOracle O (wotsSign sk' (message pk')) := by
        simpa [wotsScheme, sk_fn, hsk_eq, pk'] using hsign
      unfold wotsSign at hsign
      rw [evalWithOracle_bind] at hsign
      rcases hsign with ⟨r₀, _, hloop⟩
      have hsign_props : ∀ attempts,
          some s ∈ evalWithOracle O (signLoop sk' (message pk') r₀ attempts) →
          ∃ r, digitSum (O ⟨512, msgNonceInput (message pk') r⟩) = targetSum ∧
            s = encodeSig r (fun i => evalChainIter O
              (extractDigit (O ⟨512, msgNonceInput (message pk') r⟩) i) (sk' i)) := by
        intro attempts
        induction attempts with
        | zero => simp [signLoop, evalWithOracle_pure]
        | succ attempts ih =>
            intro h
            simp only [signLoop, evalWithOracle_bind, evalWithOracle_hash, Set.mem_singleton_iff,
              exists_eq_left] at h
            by_cases hsum : digitSum (O ⟨512, msgNonceInput (message pk') (r₀ + BitVec.ofNat nonceBits attempts)⟩) = targetSum
            · rw [if_pos hsum] at h
              have hw := evalWithOracle_evalFin_singleton O
                (f := fun i : Fin numChains =>
                  chainIter (extractDigit (O ⟨512, msgNonceInput (message pk') (r₀ + BitVec.ofNat nonceBits attempts)⟩) i) (sk' i))
                (g := fun i : Fin numChains =>
                  evalChainIter O (extractDigit (O ⟨512, msgNonceInput (message pk') (r₀ + BitVec.ofNat nonceBits attempts)⟩) i) (sk' i))
                (fun i => evalWithOracle_chainIter O _ _)
              simp only [evalWithOracle_bind, hw, evalWithOracle_pure, Set.mem_singleton_iff,
                exists_eq_left, Option.some.injEq] at h
              exact ⟨r₀ + BitVec.ofNat nonceBits attempts, hsum, h⟩
            · rw [if_neg hsum] at h
              exact ih h
      rcases hsign_props maxSignAttempts hloop with ⟨r, hsum, hs_eq⟩
      -- Evaluate verify
      replace hok : ok ∈ evalWithOracle O (wotsVerify pk' (message pk') s) := hok
      rw [evalWithOracle_wotsVerify, Set.mem_singleton_iff, hok_false, hs_eq] at hok
      unfold evalVerify at hok
      rw [length_encodeSig, if_neg (by simp), decodeSig_encodeSig] at hok
      dsimp only at hok
      rw [if_neg (by simp [hsum])] at hok
      have hroots_eq : (fun i : Fin numChains =>
          evalChainFinish O (15 - extractDigit (O ⟨512, msgNonceInput (message pk') r⟩) i)
            (evalChainIter O (extractDigit (O ⟨512, msgNonceInput (message pk') r⟩) i) (sk' i))) =
          (fun i : Fin numChains => evalChainFinish O 15 (sk' i)) := by
        funext i
        have hlt := extractDigit_lt (O ⟨512, msgNonceInput (message pk') r⟩) i
        exact evalChainFinish_evalChainIter O _ 15 (by omega) (sk' i)
      rw [hroots_eq] at hok
      simp [pk'] at hok

/-! ## Signing failure bound -/

/-- Elementary binomial lower bound `(1 + x)^k ≥ 1 + k*x + k*(k-1)/2 * x^2` for `x : ℚ`, `x ≥ 0`. -/
theorem one_add_pow_ge_quad (x : ℚ) (hx : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℚ) * x + ((k * (k - 1) : ℕ) : ℚ) / 2 * x ^ 2 ≤ (1 + x) ^ k
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
      have ih := one_add_pow_ge_quad x hx (k + 1)
      have h1 : 0 ≤ 1 + x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1
      rw [← pow_succ] at hmul
      refine le_trans ?_ hmul
      have hcast1 : (((k + 2) * (k + 2 - 1) : ℕ) : ℚ) = ((k + 2 : ℚ) * (k + 1 : ℚ)) := by
        push_cast; ring
      have hcast2 : (((k + 1) * (k + 1 - 1) : ℕ) : ℚ) = ((k + 1 : ℚ) * (k : ℚ)) := by
        push_cast; ring
      rw [hcast1, hcast2]
      have h3 : 0 ≤ ((k + 1 : ℚ) * (k : ℚ)) / 2 * x ^ 3 := by positivity
      have hpush : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by push_cast; ring
      have hpush1 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [hpush, hpush1]
      nlinarith

theorem failure_pow_le :
    ((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts ≤ 1 / (2 : ℝ≥0∞) ^ OptimalOTS.signingFailureBits := by
  have hstep_rat : (2 : ℚ) ≤ (4240 / 4239 : ℚ) ^ 3125 := by
    have hq := one_add_pow_ge_quad (1 / 4239 : ℚ) (by norm_num) 3125
    have h1 : (1 : ℚ) + 1 / 4239 = 4240 / 4239 := by norm_num
    rw [h1] at hq
    exact le_trans (by norm_num) hq
  have hstep_nat : (2 : ℕ) * 4239 ^ 3125 ≤ 4240 ^ 3125 := by
    have hpos : (0 : ℚ) < (4239 : ℚ) ^ 3125 := by positivity
    have hq : (2 : ℚ) * (4239 : ℚ) ^ 3125 ≤ (4240 : ℚ) ^ 3125 := by
      rw [div_pow] at hstep_rat
      exact (le_div_iff₀ hpos).mp hstep_rat
    exact_mod_cast hq
  have hstep_enn : ((4239 : ℝ≥0∞) / 4240) ^ 3125 ≤ (1 : ℝ≥0∞) / 2 := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    rw [ENNReal.div_le_iff (by simp) (by simp)]
    rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
    rw [mul_comm]
    exact_mod_cast hstep_nat
  have hsplit : maxSignAttempts = 3125 * OptimalOTS.signingFailureBits := by decide
  rw [hsplit, pow_mul]
  calc (((4239 : ℝ≥0∞) / 4240) ^ 3125) ^ OptimalOTS.signingFailureBits
      ≤ ((1 : ℝ≥0∞) / 2) ^ OptimalOTS.signingFailureBits := pow_le_pow_left' hstep_enn _
    _ = 1 / (2 : ℝ≥0∞) ^ OptimalOTS.signingFailureBits := by
        rw [one_div, ← ENNReal.inv_pow, one_div]

set_option linter.constructorNameAsVariable false in
/-- Probability that a fresh uniform 256-bit hash has `digitSum ≠ targetSum` is at most `4239 / 4240`. -/
theorem probEvent_digitSum_ne_le :
    Pr[fun h : BitVec OptimalOTS.hashBits => digitSum h ≠ targetSum |
      ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] ≤ (4239 : ℝ≥0∞) / 4240 := by
  have hcard_tot : Fintype.card (BitVec OptimalOTS.hashBits) = 2 ^ 256 := by
    exact Fintype.card_congr (Equiv.mk (fun x : BitVec OptimalOTS.hashBits => x.toFin)
      (fun n : Fin (2 ^ OptimalOTS.hashBits) => BitVec.ofFin n) BitVec.ofFin_toFin BitVec.toFin_ofFin) |>.trans
      (Fintype.card_fin _)
  have hcard_eq := card_digitSum_eq_targetSum
  have hcard_ne :
      ((Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter
        (fun h => digitSum h ≠ targetSum)).card = 2 ^ 256 - targetSumCount * 2 ^ 128 := by
    let S₁ := (Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter (fun h => digitSum h = targetSum)
    let S₂ := (Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter (fun h => digitSum h ≠ targetSum)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext h
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (digitSum h = targetSum)
    have hsum : S₁.card + S₂.card = (Finset.univ : Finset (BitVec OptimalOTS.hashBits)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hS1 : S₁.card = targetSumCount * 2 ^ 128 := hcard_eq
    rw [hS1, Finset.card_univ, hcard_tot] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hsum_val :
      (∑ h : BitVec OptimalOTS.hashBits,
        if digitSum h ≠ targetSum then Pr[= h | ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] else 0) =
      (((Finset.univ : Finset (BitVec OptimalOTS.hashBits)).filter
        (fun h => digitSum h ≠ targetSum)).card : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [probOutput_uniformSample, hcard_tot]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val, hcard_ne, ← div_eq_mul_inv]
  rw [ENNReal.div_le_iff (by positivity) (by simp)]
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have hnat : (2 ^ 256 - targetSumCount * 2 ^ 128) * 4240 ≤ 4239 * 2 ^ 256 := by
    have hmul := targetSumCount_mul_ge
    have hpow : (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
    have hge : 2 ^ 256 ≤ targetSumCount * 2 ^ 128 * 4240 := by
      calc 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := hpow
        _ ≤ (targetSumCount * 4240) * 2 ^ 128 := Nat.mul_le_mul_right _ hmul
        _ = targetSumCount * 2 ^ 128 * 4240 := by ring
    rw [Nat.sub_mul]
    have h4240 : 2 ^ 256 * 4240 = 4239 * 2 ^ 256 + 2 ^ 256 := by ring
    rw [h4240]
    exact Nat.sub_le_of_le_add (Nat.add_le_add_left hge _)
  exact_mod_cast hnat

/-- Cache has no entries for 512-bit queries. -/
def No512Cached (c : OptimalOTS.hashSpec.QueryCache) : Prop :=
  ∀ u : BitVec 512, c ⟨512, u⟩ = none

theorem no512Cached_step_of_ne {k : ℕ} (hk : k ≠ 512) (u : BitVec k)
    (c c' : OptimalOTS.hashSpec.QueryCache) (v : BitVec OptimalOTS.hashBits)
    (hc : No512Cached c)
    (hmem : (v, c') ∈ support ((OptimalOTS.oracleImpl (.inr ⟨k, u⟩)).run c)) :
    No512Cached c' := by
  have h₁ : (OptimalOTS.oracleImpl (.inr ⟨k, u⟩)).run c =
      (OptimalOTS.hashSpec.randomOracle ⟨k, u⟩).run c := rfl
  rw [h₁, randomOracle.run_eq] at hmem
  cases hcq : c ⟨k, u⟩ with
  | some w =>
      rw [hcq] at hmem
      simp only [mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]; exact hc
  | none =>
      rw [hcq] at hmem
      rw [mem_support_bind_iff] at hmem
      rcases hmem with ⟨w, _, hw⟩
      simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
      rw [hw.2]
      intro u'
      have hne : (⟨512, u'⟩ : OptimalOTS.Query) ≠ ⟨k, u⟩ := by
        intro heq
        exact hk (congrArg Sigma.fst heq).symm
      rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hne]
      exact hc u'

/-- Any computation whose hash queries all have length ≠ 512 preserves `No512Cached`. -/
theorem no512Cached_of_isQueryBound {α : Type} (oa : OracleComp OptimalOTS.Spec α)
    (hnb : oa.IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u)) :
    ∀ (c c' : OptimalOTS.hashSpec.QueryCache) (a : α),
      No512Cached c →
      (a, c') ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c) →
      No512Cached c' := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c c' a hc h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      rw [h.2]; exact hc
  | query_bind t k ih =>
      rw [isQueryBound_query_bind_iff] at hnb
      intro c c' a hc h
      rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at h
      rcases h with ⟨⟨u, c₁⟩, hq, hk⟩
      cases t with
      | inl t =>
          have h₁ : (OptimalOTS.oracleImpl (.inl t)).run c =
              (fun x => (x, c)) <$>
                (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t) := rfl
          replace hq : (u, c₁) ∈ support ((OptimalOTS.oracleImpl (.inl t)).run c) := hq
          rw [h₁, support_map] at hq
          rcases hq with ⟨x, _, hxe⟩
          obtain ⟨_, rfl⟩ := Prod.mk.inj hxe
          exact ih u (hnb.2 u) c c' a hc hk
      | inr q =>
          let u' : BitVec OptimalOTS.hashBits := u
          replace hq : (u', c₁) ∈ support ((OptimalOTS.oracleImpl (.inr q)).run c) := hq
          have hc₁ : No512Cached c₁ := no512Cached_step_of_ne hnb.1 q.2 c c₁ u' hc hq
          exact ih u (hnb.2 u) c₁ c' a hc₁ hk

theorem isQueryBound_no512_bind {α β : Type} {oa : OracleComp OptimalOTS.Spec α}
    {f : α → OracleComp OptimalOTS.Spec β}
    (h₁ : oa.IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u))
    (h₂ : ∀ x, (f x).IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u)) :
    (oa >>= f).IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using h₂ x
  | query_bind t k ih =>
      simp only [bind_assoc, isQueryBound_query_bind_iff] at h₁ ⊢
      exact ⟨h₁.1, fun u => ih u (h₁.2 u)⟩

theorem isQueryBound_no512_sampleBits (n : ℕ) :
    (OptimalOTS.sampleBits n).IsQueryBound ()
      (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u) := by
  unfold OptimalOTS.sampleBits
  induction ($ᵗ BitVec n : ProbComp (BitVec n)) using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t k ih =>
      change (liftM (OptimalOTS.Spec.query (.inl t)) >>= fun u => liftM (k u) : OracleComp OptimalOTS.Spec _).IsQueryBound _ _ _
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u⟩

theorem isQueryBound_no512_chainFinish (k : ℕ) (v : BitVec wordBits) :
    (chainFinish k v).IsQueryBound ()
      (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u) := by
  induction k generalizing v with
  | zero =>
      unfold chainFinish OptimalOTS.hash
      rw [isQueryBound_query_iff]
      dsimp only; decide
  | succ k ih =>
      unfold chainFinish
      refine isQueryBound_no512_bind ?_ (fun h => ih (h.truncate wordBits))
      unfold OptimalOTS.hash
      rw [isQueryBound_query_iff]
      dsimp only; decide

theorem isQueryBound_no512_evalFin {α : Type} :
    ∀ {n : ℕ} {f : Fin n → OracleComp OptimalOTS.Spec α},
      (∀ i, (f i).IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u)) →
      (evalFin f).IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u)
  | 0, _, _ => by unfold evalFin; trivial
  | _ + 1, _, hf => by
      unfold evalFin
      exact isQueryBound_no512_bind (hf 0) (fun _ =>
        isQueryBound_no512_bind (isQueryBound_no512_evalFin (fun i => hf i.succ)) (fun _ => trivial))

theorem isQueryBound_no512_wotsKeygen :
    wotsKeygen.IsQueryBound ()
      (fun t _ => match t with | .inl _ => True | .inr q => q.1 ≠ 512) (fun _ u => u) := by
  unfold wotsKeygen
  refine isQueryBound_no512_bind (isQueryBound_no512_evalFin (fun _ => isQueryBound_no512_sampleBits wordBits)) (fun sk => ?_)
  refine isQueryBound_no512_bind (isQueryBound_no512_evalFin (fun i => isQueryBound_no512_chainFinish 15 (sk i))) (fun roots => ?_)
  refine isQueryBound_no512_bind ?_ (fun _ => trivial)
  unfold OptimalOTS.hash
  rw [isQueryBound_query_iff]
  dsimp only; decide

/-- Probability that `signLoop` returns `none` when all upcoming attempt nonces are uncached. -/
theorem prob_signLoop_isNone_le (sk : Fin numChains → BitVec wordBits)
    (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) :
    ∀ (attempts : ℕ) (_hatt : attempts ≤ maxSignAttempts)
      (c : OptimalOTS.hashSpec.QueryCache),
      (∀ k < attempts, c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits k)⟩ = none) →
      Pr[= true | (simulateQ OptimalOTS.oracleImpl ((·.isNone) <$> signLoop sk m r₀ attempts)).run' c] ≤
        ((4239 : ℝ≥0∞) / 4240) ^ attempts
  | 0, _, c, _ => by
      simp [signLoop, StateT.run'_eq]
  | attempts + 1, hatt, c, hfree => by
      have hcur : c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ = none :=
        hfree attempts (Nat.lt_succ_self attempts)
      have hrun_eq :
          (simulateQ OptimalOTS.oracleImpl ((·.isNone) <$> signLoop sk m r₀ (attempts + 1))).run' c =
          ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _) >>= fun h =>
            let c₁ := c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h
            if digitSum h = targetSum then
              (simulateQ OptimalOTS.oracleImpl
                ((·.isNone) <$> (do
                  let words ← evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))
                  pure (some (encodeSig (r₀ + BitVec.ofNat nonceBits attempts) words))))).run' c₁
            else
              (simulateQ OptimalOTS.oracleImpl ((·.isNone) <$> signLoop sk m r₀ attempts)).run' c₁ := by
        simp only [signLoop, map_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind]
        have hq : (simulateQ OptimalOTS.oracleImpl
            (OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)))).run c =
            ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _) >>= fun h =>
              pure (h, c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h) := by
          unfold OptimalOTS.hash
          rw [simulateQ_query]
          change (id <$> OptimalOTS.oracleImpl (.inr ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩)).run c = _
          rw [id_map]
          have h1 : (OptimalOTS.oracleImpl (.inr ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩)).run c =
              (OptimalOTS.hashSpec.randomOracle ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩).run c := rfl
          rw [h1, randomOracle.run_eq, hcur]
        rw [hq, bind_assoc]
        simp only [pure_bind]
        refine bind_congr fun h => ?_
        split_ifs
        · simp only [map_bind, simulateQ_bind, StateT.run_bind]
        · rfl
      rw [hrun_eq, probOutput_bind_eq_tsum]
      have hterm : ∀ h : BitVec OptimalOTS.hashBits,
          Pr[= h | ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] *
            Pr[= true |
              if digitSum h = targetSum then
                (simulateQ OptimalOTS.oracleImpl
                  ((·.isNone) <$> (do
                    let words ← evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))
                    pure (some (encodeSig (r₀ + BitVec.ofNat nonceBits attempts) words))))).run'
                  (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h)
              else
                (simulateQ OptimalOTS.oracleImpl ((·.isNone) <$> signLoop sk m r₀ attempts)).run'
                  (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h)] ≤
          (if digitSum h ≠ targetSum then Pr[= h | ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] else 0) *
            ((4239 : ℝ≥0∞) / 4240) ^ attempts := by
        intro h
        by_cases hsum : digitSum h = targetSum
        · rw [if_pos hsum, if_neg (by simp [hsum]), zero_mul]
          have hzero : Pr[= true | (simulateQ OptimalOTS.oracleImpl
                ((·.isNone) <$> (do
                  let words ← evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i))
                  pure (some (encodeSig (r₀ + BitVec.ofNat nonceBits attempts) words))))).run'
                (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h)] = 0 := by
            rw [probOutput_eq_zero_iff]
            intro hmem
            have hsub := support_simulateQ_run'_subset OptimalOTS.oracleImpl _ _ hmem
            simp [support_map] at hsub
          rw [hzero, mul_zero]
        · rw [if_neg hsum, if_pos hsum]
          gcongr
          refine prob_signLoop_isNone_le sk m r₀ attempts (by omega)
            (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ h) ?_
          intro k hk
          have hne_bv : BitVec.ofNat nonceBits k ≠ BitVec.ofNat nonceBits attempts := by
            intro heq
            have hnat := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at hnat
            have h1 : k < 2 ^ nonceBits := by
              unfold maxSignAttempts nonceBits at *; omega
            have h2 : attempts < 2 ^ nonceBits := by
              unfold maxSignAttempts nonceBits at *; omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hnat
            omega
          have hne_r : r₀ + BitVec.ofNat nonceBits k ≠ r₀ + BitVec.ofNat nonceBits attempts := by
            intro heq
            apply hne_bv
            have hsub := congrArg (fun x => x - r₀) heq
            simpa using hsub
          have hne_msg : msgNonceInput m (r₀ + BitVec.ofNat nonceBits k) ≠
              msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts) := by
            intro heq
            apply hne_r
            apply BitVec.eq_of_getLsbD_eq
            intro b hb
            have heq' : (r₀ + BitVec.ofNat nonceBits k) ++ m = (r₀ + BitVec.ofNat nonceBits attempts) ++ m := heq
            have hbit := congrArg (fun x : BitVec (nonceBits + OptimalOTS.msgBits) =>
              x.getLsbD (OptimalOTS.msgBits + b)) heq'
            rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at hbit
            have hnot : ¬ (OptimalOTS.msgBits + b < OptimalOTS.msgBits) := by omega
            rw [if_neg hnot, if_neg hnot, Nat.add_sub_cancel_left] at hbit
            exact hbit
          have hne_q : (⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits k)⟩ : OptimalOTS.Query) ≠
              ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits attempts)⟩ := by
            intro heq
            exact hne_msg (eq_of_heq (Sigma.mk.inj heq).2)
          rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hne_q]
          exact hfree k (Nat.lt_succ_of_lt hk)
      calc _ ≤ ∑' h : BitVec OptimalOTS.hashBits,
              (if digitSum h ≠ targetSum then Pr[= h | ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] else 0) *
                ((4239 : ℝ≥0∞) / 4240) ^ attempts := ENNReal.tsum_le_tsum hterm
        _ = (∑' h : BitVec OptimalOTS.hashBits,
              if digitSum h ≠ targetSum then Pr[= h | ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] else 0) *
              ((4239 : ℝ≥0∞) / 4240) ^ attempts := ENNReal.tsum_mul_right
        _ = Pr[fun h : BitVec OptimalOTS.hashBits => digitSum h ≠ targetSum |
              ($ᵗ BitVec OptimalOTS.hashBits : ProbComp _)] *
              ((4239 : ℝ≥0∞) / 4240) ^ attempts := by rw [probEvent_eq_tsum_ite]
        _ ≤ ((4239 : ℝ≥0∞) / 4240) * ((4239 : ℝ≥0∞) / 4240) ^ attempts := by
            gcongr; exact probEvent_digitSum_ne_le
        _ = ((4239 : ℝ≥0∞) / 4240) ^ (attempts + 1) := by rw [pow_succ']

theorem wotsScheme_signingFailure :
    wotsScheme.SigningFailureAtMost (1 / 2 ^ OptimalOTS.signingFailureBits) := by
  intro message
  unfold OptimalOTS.probTrue
  have hrewrite :
      (do
        let (pk, sk) ← wotsScheme.keygen
        return (← wotsScheme.sign sk (message pk)).isNone) =
      (do
        let (pk, sk) ← wotsKeygen
        (·.isNone) <$> wotsSign sk (message pk)) := by
    refine bind_congr fun ⟨pk, sk⟩ => ?_
    simp [wotsScheme, map_eq_bind_pure_comp]
  rw [hrewrite]
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  have hstep : ∀ p : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × OptimalOTS.hashSpec.QueryCache,
      Pr[= p | (simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅] *
        Pr[= true | Prod.fst <$> (simulateQ OptimalOTS.oracleImpl
          ((·.isNone) <$> wotsSign p.1.2 (message p.1.1))).run p.2] ≤
      Pr[= p | (simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅] *
        (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := by
    intro ⟨⟨pk, sk⟩, c₁⟩
    by_cases hmem : ((pk, sk), c₁) ∈ support ((simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅)
    · gcongr
      have hc₁ : No512Cached c₁ :=
        no512Cached_of_isQueryBound wotsKeygen isQueryBound_no512_wotsKeygen ∅ c₁ (pk, sk)
          (fun _ => rfl) hmem
      change Pr[= true | (simulateQ OptimalOTS.oracleImpl
        ((·.isNone) <$> wotsSign sk (message pk))).run' c₁] ≤ _
      unfold wotsSign
      rw [map_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
      have hsamp : (simulateQ OptimalOTS.oracleImpl (OptimalOTS.sampleBits nonceBits)).run c₁ =
          (fun r₀ => (r₀, c₁)) <$> ($ᵗ BitVec nonceBits : ProbComp _) := by
        unfold OptimalOTS.sampleBits
        induction ($ᵗ BitVec nonceBits : ProbComp (BitVec nonceBits)) using OracleComp.inductionOn with
        | pure x => simp [StateT.run_pure]
        | query_bind t k ih =>
            change (simulateQ OptimalOTS.oracleImpl
              (OptimalOTS.Spec.query (.inl t) >>= fun u => liftM (k u))).run c₁ = _
            rw [simulateQ_bind, simulateQ_query, StateT.run_bind]
            have h0 : ((OracleSpec.query (Sum.inl t)).cont <$>
                OptimalOTS.oracleImpl (OracleSpec.query (Sum.inl t)).input) =
                OptimalOTS.oracleImpl (Sum.inl t) := by
              change id <$> OptimalOTS.oracleImpl (Sum.inl t) = _
              exact id_map _
            rw [h0]
            have h₁ : (OptimalOTS.oracleImpl (.inl t)).run c₁ =
                (fun x => (x, c₁)) <$> (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t) := rfl
            rw [h₁, map_bind]
            simp only [bind_map_left]
            exact bind_congr fun u => ih u
      rw [hsamp, bind_map_left, probOutput_bind_eq_tsum]
      calc ∑' r₀ : BitVec nonceBits,
            Pr[= r₀ | ($ᵗ BitVec nonceBits : ProbComp _)] *
              Pr[= true | (simulateQ OptimalOTS.oracleImpl
                ((·.isNone) <$> signLoop sk (message pk) r₀ maxSignAttempts)).run' c₁]
          ≤ ∑' r₀ : BitVec nonceBits,
            Pr[= r₀ | ($ᵗ BitVec nonceBits : ProbComp _)] *
              (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := by
            refine ENNReal.tsum_le_tsum fun r₀ => ?_
            gcongr
            exact prob_signLoop_isNone_le sk (message pk) r₀ maxSignAttempts (le_refl _) c₁
              (fun k _ => hc₁ _)
        _ = (∑' r₀ : BitVec nonceBits, Pr[= r₀ | ($ᵗ BitVec nonceBits : ProbComp _)]) *
              (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := ENNReal.tsum_mul_right
        _ ≤ 1 * (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := by
            gcongr; exact tsum_probOutput_le_one
        _ = ((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts := one_mul _
    · have hzero : Pr[= ((pk, sk), c₁) | (simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅] = 0 :=
        (probOutput_eq_zero_iff _ _).mpr hmem
      rw [hzero, zero_mul, zero_mul]
  calc _ ≤ ∑' p, Pr[= p | (simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅] *
            (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := ENNReal.tsum_le_tsum hstep
    _ = (∑' p, Pr[= p | (simulateQ OptimalOTS.oracleImpl wotsKeygen).run ∅]) *
          (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := ENNReal.tsum_mul_right
    _ ≤ 1 * (((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts) := by
        gcongr; exact tsum_probOutput_le_one
    _ = ((4239 : ℝ≥0∞) / 4240) ^ maxSignAttempts := one_mul _
    _ ≤ 1 / (2 : ℝ≥0∞) ^ OptimalOTS.signingFailureBits := failure_pow_le

theorem wotsScheme_admissible : wotsScheme.Admissible where
  correct := wotsScheme_correct
  verifyDeterministic := wotsScheme_verifyDeterministic
  signingFailure := wotsScheme_signingFailure
  signatureSize := wotsScheme_signatureSize
  rejectsOversized := wotsScheme_rejectsOversized
  keygenCost := wotsScheme_keygenCost
  signCost := wotsScheme_signCost
  verifyCost := wotsScheme_verifyCost

end Submissions.UpperRiscvHint
