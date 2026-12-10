import Submissions.UpperRiscvHint.Loop

/-!
# What an accepted forgery leaves in the cache

`verify_trace` reads the accepting run of the verifier off the final cache. `events` is the
deterministic core of the security proof: an accepted pair other than the signed one, on a cache
that has no entry at a chain position below the revealed levels, forces one of three entries —
a chain entry landing on the record's chain from off it, a second preimage of the public key,
or a second digest with the digits of the signed one.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

set_option linter.constructorNameAsVariable false

attribute [local irreducible] cnt avg Erun

/-! ## Chains in a cache -/

/-- The cache holds a chain of `k + 1` hashes from `v` whose last answer is `root`. -/
def ChainIn (c : Cache) : ℕ → BitVec wordBits → V → Prop
  | 0, v, root => c ⟨wordBits, v⟩ = some root
  | k + 1, v, root => ∃ a, c ⟨wordBits, v⟩ = some a ∧ ChainIn c k (a.truncate wordBits) root

theorem ChainIn.mono {c c' : Cache} (he : CacheExtends c c') :
    ∀ {k : ℕ} {v : BitVec wordBits} {root : V}, ChainIn c k v root → ChainIn c' k v root
  | 0, _, _, h => he _ _ h
  | _ + 1, _, _, ⟨a, ha, h⟩ => ⟨a, he _ _ ha, ChainIn.mono he h⟩

theorem ChainIn.head {c : Cache} :
    ∀ {k : ℕ} {v : BitVec wordBits} {root : V}, ChainIn c k v root → c ⟨wordBits, v⟩ ≠ none
  | 0, _, _, h => by
      have h' : c ⟨wordBits, _⟩ = some _ := h
      rw [h']
      simp
  | _ + 1, _, _, ⟨a, ha, _⟩ => by
      rw [ha]
      simp

theorem chainFinish_trace :
    ∀ (k : ℕ) (v : BitVec wordBits) (c : Cache) (z : V × Cache),
      z ∈ support ((simulateQ OptimalOTS.oracleImpl (chainFinish k v)).run c) →
      ChainIn z.2 k v z.1
  | 0, v, c, z, hz => by
      have h0 : chainFinish 0 v = OptimalOTS.hash v >>= pure := (bind_pure _).symm
      rw [h0] at hz
      obtain ⟨a, c₁, -, hc₁, hz⟩ := mem_support_run_hash_bind' v _ c z hz
      have hz' := (mem_support_run_pure a c₁ z).mp hz
      subst hz'
      exact hc₁
  | k + 1, v, c, z, hz => by
      have h1 : chainFinish (k + 1) v =
          OptimalOTS.hash v >>= fun h => chainFinish k (h.truncate wordBits) := rfl
      rw [h1] at hz
      obtain ⟨a, c₁, -, hc₁, hz⟩ := mem_support_run_hash_bind' v _ c z hz
      exact ⟨a, cacheExtends_of_mem_support _ c₁ z.2 z.1 hz _ _ hc₁,
        chainFinish_trace k _ c₁ z hz⟩

theorem evalFin_trace {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp OptimalOTS.Spec α) (Q : Fin n → α → Cache → Prop)
      (_hQ : ∀ i x c c', Q i x c → CacheExtends c c' → Q i x c')
      (_hf : ∀ i c z, z ∈ support ((simulateQ OptimalOTS.oracleImpl (f i)).run c) → Q i z.1 z.2)
      (c : Cache) (z : (Fin n → α) × Cache),
      z ∈ support ((simulateQ OptimalOTS.oracleImpl (evalFin f)).run c) → ∀ i, Q i (z.1 i) z.2
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | n + 1, f, Q, hQ, hf, c, z, hz, i => by
      have h1 : evalFin f = f 0 >>= fun x => evalFin (fun i : Fin n => f i.succ) >>= fun xs =>
          pure (Fin.cons x xs) := rfl
      rw [h1] at hz
      obtain ⟨y, hy, hz⟩ := (mem_support_run_bind _ _ c z).mp hz
      obtain ⟨y', hy', hz⟩ := (mem_support_run_bind _ _ y.2 z).mp hz
      have hz' := (mem_support_run_pure _ y'.2 z).mp hz
      subst hz'
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hQ 0 _ _ _ (hf 0 c y hy) (cacheExtends_of_mem_support _ y.2 y'.2 y'.1 hy')
      · exact evalFin_trace (fun i : Fin n => f i.succ) (fun i => Q i.succ)
          (fun i => hQ i.succ) (fun i => hf i.succ) y.2 y' hy' i'

/-- The accepting run of the verifier, read off the final cache. -/
theorem verify_trace (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (σ : OptimalOTS.OracleAlgorithm.Signature) (c : Cache) (z : Bool × Cache)
    (hz : z ∈ support ((simulateQ OptimalOTS.oracleImpl (wotsVerify pk m σ)).run c))
    (hacc : z.1 = true) :
    CacheExtends c z.2 ∧ σ.length = sigBits ∧
      ∃ h, z.2 ⟨512, msgNonceInput m (decodeSig σ).1⟩ = some h ∧ digitSum h = targetSum ∧
        ∃ roots : Fin numChains → V,
          (∀ i, ChainIn z.2 (15 - extractDigit h i) ((decodeSig σ).2 i) (roots i)) ∧
            ∃ b, z.2 ⟨numChains * OptimalOTS.hashBits, packRoots roots⟩ = some b ∧
              b.truncate OptimalOTS.pkBits = pk := by
  refine ⟨cacheExtends_of_mem_support _ c z.2 z.1 hz, ?_⟩
  unfold wotsVerify at hz
  by_cases hlen : σ.length ≠ sigBits
  · rw [if_pos hlen] at hz
    have hz' := (mem_support_run_pure _ c z).mp hz
    subst hz'
    cases hacc
  rw [if_neg hlen] at hz
  obtain ⟨h, c₁, -, hc₁, hz⟩ := mem_support_run_hash_bind' _ _ c z hz
  by_cases hd : digitSum h ≠ targetSum
  · rw [if_pos hd] at hz
    have hz' := (mem_support_run_pure _ c₁ z).mp hz
    subst hz'
    cases hacc
  rw [if_neg hd] at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_run_bind _ _ c₁ z).mp hz
  obtain ⟨b, c₃, hext₃, hc₃, hz⟩ := mem_support_run_hash_bind' _ _ y.2 z hz
  have hz' := (mem_support_run_pure _ c₃ z).mp hz
  subst hz'
  have hext₂ : CacheExtends c₁ y.2 := cacheExtends_of_mem_support _ c₁ y.2 y.1 hy
  refine ⟨not_not.mp hlen, h, hext₃ _ _ (hext₂ _ _ hc₁), not_not.mp hd, y.1, fun i => ?_, b, hc₃,
    of_decide_eq_true hacc⟩
  exact ChainIn.mono hext₃ (evalFin_trace _
    (fun i x c => ChainIn c (15 - extractDigit h i) ((decodeSig σ).2 i) x)
    (fun _ _ _ _ hq he => ChainIn.mono he hq)
    (fun i c z hz => chainFinish_trace _ _ c z hz) c₁ y hy i)

/-! ## The three entries -/

/-- A chain entry off the record's chain whose answer lands on it. -/
def SprP (ξ : Rec) : BitVec wordBits → V → Prop := fun y b =>
  ∃ i j, j < 16 ∧ y ≠ Xn ξ i j ∧ b.truncate wordBits = Xn ξ i (j + 1)

/-- A second preimage of the public key. -/
def PkP (ξ : Rec) (ρ : V) : BitVec (numChains * OptimalOTS.hashBits) → V → Prop := fun u b =>
  u ≠ packRoots (rootsOf ξ) ∧ b.truncate OptimalOTS.pkBits = ρ.truncate OptimalOTS.pkBits

/-- A chain in the cache ending at a record's root follows the record's chain. -/
theorem chain_walk (ξ : Rec) (i : Fin numChains) (c : Cache)
    (hno : ¬ ∃ y b, c ⟨wordBits, y⟩ = some b ∧ SprP ξ y b) :
    ∀ (k j : ℕ) (v : BitVec wordBits), j + k = 15 → ChainIn c k v (An ξ i 15) → v = Xn ξ i j
  | 0, j, v, hj, h => by
      by_contra hne
      have hj' : j = 15 := by omega
      subst hj'
      exact hno ⟨v, _, h, i, 15, by norm_num, hne, rfl⟩
  | k + 1, j, v, hj, ⟨a, ha, h⟩ => by
      have h1 := chain_walk ξ i c hno k (j + 1) _ (by omega) h
      by_contra hne
      exact hno ⟨v, a, ha, i, j, by omega, hne, h1⟩

theorem sum_digits_eq {h h' : V} (hle : ∀ i, extractDigit h i ≤ extractDigit h' i)
    (hs : digitSum h = digitSum h') : ∀ i, extractDigit h i = extractDigit h' i := by
  rw [digitSum_eq_sum, digitSum_eq_sum] at hs
  intro i
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp hs i (Finset.mem_univ i)

/-- The deterministic core: what an accepted forgery leaves in the cache. -/
theorem events (ξ : Rec) (ρ : V) (m₁ : OptimalOTS.Message) (o : Option (BitVec nonceBits × V))
    (m₂ : OptimalOTS.Message) (σ₂ : OptimalOTS.OracleAlgorithm.Signature)
    (c : Cache) (z : Bool × Cache)
    (hz : z ∈ support ((simulateQ OptimalOTS.oracleImpl
      (wotsVerify (ρ.truncate OptimalOTS.pkBits) m₂ σ₂)).run c))
    (hacc : z.1 = true)
    (ho : ∀ r h, o = some (r, h) →
      c ⟨512, msgNonceInput m₁ r⟩ = some h ∧ digitSum h = targetSum)
    (hforge : (sigOf ξ o).map (fun s => (m₁, s)) ≠ some (m₂, σ₂))
    (hnh : ¬ HitPos z.2 ξ (lvl o)) :
    1 ≤ cnt wordBits (SprP ξ) z.2 + cnt (numChains * OptimalOTS.hashBits) (PkP ξ ρ) z.2 +
      cnt 512 (DCp m₁ o) z.2 := by
  obtain ⟨hext, hlen, h', hh', hsum', roots, hchain, b, hb, hpk⟩ :=
    verify_trace _ m₂ σ₂ c z hz hacc
  by_cases hroots : packRoots roots = packRoots (rootsOf ξ)
  swap
  · have := cnt_pos (P := PkP ξ ρ) hb ⟨hroots, hpk⟩
    omega
  have hroots' : roots = rootsOf ξ := packRoots_injective hroots
  by_cases hspr : ∃ y b, z.2 ⟨wordBits, y⟩ = some b ∧ SprP ξ y b
  · obtain ⟨y, b', hy, hP⟩ := hspr
    have := cnt_pos (P := SprP ξ) hy hP
    omega
  have hw : ∀ i, (decodeSig σ₂).2 i = Xn ξ i (extractDigit h' i) := by
    intro i
    have hc := hchain i
    rw [hroots'] at hc
    exact chain_walk ξ i z.2 hspr _ (extractDigit h' i) _
      (by have := extractDigit_lt h' i; omega) hc
  have hge : ∀ i, lvl o i ≤ extractDigit h' i := by
    intro i
    by_contra hlt
    refine hnh ⟨i, extractDigit h' i, extractDigit_lt h' i, by omega, ?_⟩
    rw [← hw i]
    exact (hchain i).head
  rcases o with _ | ⟨r, h⟩
  · have h1 := hge i0
    have h2 := extractDigit_lt h' i0
    have h3 : lvl none i0 = 16 := rfl
    omega
  obtain ⟨hc, hsum⟩ := ho r h rfl
  have hdig : ∀ i, extractDigit h i = extractDigit h' i :=
    sum_digits_eq hge (hsum.trans hsum'.symm)
  by_cases hq : msgNonceInput m₂ (decodeSig σ₂).1 = msgNonceInput m₁ r
  · exfalso
    obtain ⟨hm, hr⟩ := msgNonceInput_inj hq
    have hhh : h' = h := by
      have h1 := hext _ _ hc
      rw [← hq, hh'] at h1
      exact Option.some.inj h1
    apply hforge
    have hσ : encodeSig r (fun i => Xn ξ i (extractDigit h i)) = σ₂ := by
      have h6 : (fun i => Xn ξ i (extractDigit h i)) = (decodeSig σ₂).2 :=
        funext fun i => by rw [hw i, hhh]
      rw [h6, ← hr]
      exact encodeSig_decodeSig hlen
    have h5 : sigOf ξ (some (r, h)) = some σ₂ := congrArg some hσ
    rw [h5, hm]
    rfl
  · have := cnt_pos (P := DCp m₁ (some (r, h))) hh' ⟨hq, fun i => (hdig i).symm⟩
    omega

end Submissions.UpperRiscvHint
