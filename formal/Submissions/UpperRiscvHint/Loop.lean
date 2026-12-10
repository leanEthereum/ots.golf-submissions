import Submissions.UpperRiscvHint.Keygen
import Submissions.UpperRiscvHint.DigitSum

/-!
# Signing

Signing splits into the nonce search `findDigest`, which makes only 512-bit queries, and
`reveal`, which walks the chains and is deterministic on a cache holding a record's entries.
`Erun_findDigest_DC` is the exact accounting of the search: an earlier 512-bit entry shares
the digits of the digest found with probability `1 / targetSumCount` when it has the target sum.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

set_option linter.constructorNameAsVariable false

attribute [local irreducible] cnt avg Erun

/-! ## Indicators -/

theorem ind_le_ind {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p → q) :
    @ite ℝ≥0∞ p dp 1 0 ≤ @ite ℝ≥0∞ q dq 1 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]
    exact zero_le

theorem ind_le_one {p : Prop} {dp : Decidable p} : @ite ℝ≥0∞ p dp 1 0 ≤ 1 := by
  split_ifs
  · exact le_refl _
  · exact zero_le

/-- The probability that an injective image of a uniform point lands in the cache. -/
theorem avg_lands_inj {T : Type} [Fintype T] {n : ℕ} (Y : T → BitVec n)
    (hY : Function.Injective Y) (c : Cache) :
    avg T (fun t => if c ⟨n, Y t⟩ ≠ none then 1 else 0) ≤
      (cnt n (fun _ _ => True) c : ℝ≥0∞) / (Fintype.card T : ℝ≥0∞) := by
  rw [avg_indicator]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rw [← Finset.card_image_of_injective _ hY]
  refine card_le_cnt c _ fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_filter.mp ht).2

/-! ## The nonce search and the reveal -/

/-- The nonce search of signing: the first nonce tried whose digest has the target digit sum. -/
def findDigest (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) :
    ℕ → OracleComp OptimalOTS.Spec (Option (BitVec nonceBits × V))
  | 0 => pure none
  | n + 1 =>
      OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) >>= fun h =>
        if digitSum h = targetSum then pure (some (r₀ + BitVec.ofNat nonceBits n, h))
        else findDigest m r₀ n

theorem findDigest_succ (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) (n : ℕ) :
    findDigest m r₀ (n + 1) =
      OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) >>= fun h =>
        if digitSum h = targetSum then pure (some (r₀ + BitVec.ofNat nonceBits n, h))
        else findDigest m r₀ n := rfl

/-- Walk the chains to the digits of the digest found. -/
def reveal (sk : Fin numChains → BitVec wordBits) :
    Option (BitVec nonceBits × V) →
      OracleComp OptimalOTS.Spec (Option OptimalOTS.OracleAlgorithm.Signature)
  | none => pure none
  | some (r, h) =>
      evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i)) >>= fun words =>
        pure (some (encodeSig r words))

theorem signLoop_eq (sk : Fin numChains → BitVec wordBits) (m : OptimalOTS.Message)
    (r₀ : BitVec nonceBits) : ∀ n, signLoop sk m r₀ n = findDigest m r₀ n >>= reveal sk
  | 0 => by
      show (pure none : OracleComp OptimalOTS.Spec _) = pure none >>= reveal sk
      rw [pure_bind]
      rfl
  | n + 1 => by
      rw [findDigest_succ, bind_assoc]
      show (OptimalOTS.hash (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) >>= fun h =>
        if digitSum h = targetSum then
          evalFin (fun i : Fin numChains => chainIter (extractDigit h i) (sk i)) >>= fun words =>
            pure (some (encodeSig (r₀ + BitVec.ofNat nonceBits n) words))
        else signLoop sk m r₀ n) = _
      refine bind_congr fun h => ?_
      split_ifs with hd
      · rw [pure_bind]
        rfl
      · exact signLoop_eq sk m r₀ n

/-- The search commutes with extending the cache by entries that are not 512-bit. -/
theorem Erun_findDigest_ext (f : Cache) (hf : ∀ u : BitVec 512, f ⟨512, u⟩ = none)
    (m : OptimalOTS.Message) (r₀ : BitVec nonceBits)
    (G : Option (BitVec nonceBits × V) × Cache → ℝ≥0∞) :
    ∀ (n : ℕ) (c : Cache), Erun (findDigest m r₀ n) (ext c f) G =
      Erun (findDigest m r₀ n) c (fun z => G (z.1, ext z.2 f))
  | 0, c => by
      show Erun (pure none) _ _ = Erun (pure none) _ _
      rw [Erun_pure, Erun_pure]
  | n + 1, c => by
      rw [findDigest_succ]
      cases hc : c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)⟩ with
      | some v =>
          rw [Erun_hash_some _ _ _ v (ext_some hc), Erun_hash_some _ _ _ v hc]
          split_ifs
          · rw [Erun_pure, Erun_pure]
          · exact Erun_findDigest_ext f hf m r₀ G n c
      | none =>
          rw [Erun_hash_none _ _ _ (by rw [ext_none hc]; exact hf _), Erun_hash_none _ _ _ hc]
          refine avg_congr fun a => ?_
          rw [ext_cacheQuery]
          split_ifs
          · rw [Erun_pure, Erun_pure]
          · exact Erun_findDigest_ext f hf m r₀ G n _

/-- The search changes only 512-bit entries, and what it returns is in the final cache. -/
theorem findDigest_support (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) :
    ∀ (n : ℕ) (c : Cache) (z : Option (BitVec nonceBits × V) × Cache),
      z ∈ support ((simulateQ OptimalOTS.oracleImpl (findDigest m r₀ n)).run c) →
      (∀ q : OptimalOTS.Query, q.1 ≠ 512 → z.2 q = c q) ∧
        ∀ r h, z.1 = some (r, h) →
          z.2 ⟨512, msgNonceInput m r⟩ = some h ∧ digitSum h = targetSum
  | 0, c, z, hz => by
      have hz' : z = (none, c) := (mem_support_run_pure _ c z).mp hz
      subst hz'
      exact ⟨fun _ _ => rfl, fun r h e => by cases e⟩
  | n + 1, c, z, hz => by
      rw [findDigest_succ] at hz
      obtain ⟨a, ⟨hc, hz⟩ | ⟨hc, hz⟩⟩ := mem_support_run_hash_bind _ _ c z hz
      · split_ifs at hz with hd
        · have hz' := (mem_support_run_pure _ c z).mp hz
          subst hz'
          refine ⟨fun _ _ => rfl, fun r h e => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact ⟨hc, hd⟩
        · exact findDigest_support m r₀ n c z hz
      · split_ifs at hz with hd
        · have hz' := (mem_support_run_pure _ _ z).mp hz
          subst hz'
          refine ⟨fun q hq => QueryCache.cacheQuery_of_ne _ _ fun e => hq (by rw [e]), fun r h e => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact ⟨QueryCache.cacheQuery_self _ _ _, hd⟩
        · obtain ⟨h1, h2⟩ := findDigest_support m r₀ n _ z hz
          refine ⟨fun q hq => ?_, h2⟩
          rw [h1 q hq]
          exact QueryCache.cacheQuery_of_ne _ _ fun e => hq (by rw [e])

/-! ## The reveal is deterministic on a record's cache -/

theorem runsTo_pure' {α : Type} {x y : α} (c : Cache) (h : x = y) :
    RunsTo (pure x : OracleComp OptimalOTS.Spec α) c y := h ▸ runsTo_pure x c

theorem runsTo_Erun {α : Type} {oa : OracleComp OptimalOTS.Spec α} {c : Cache} {x : α}
    (h : RunsTo oa c x) (G : α × Cache → ℝ≥0∞) : Erun oa c G = G (x, c) := by
  have h1 := h α pure G
  rw [bind_pure, Erun_pure] at h1
  exact h1

theorem runsTo_chainIter (c : Cache) (ξ : Rec) (i : Fin numChains)
    (hc : ∀ j, j < 16 → c ⟨wordBits, Xn ξ i j⟩ = some (An ξ i j)) :
    ∀ (k j : ℕ), j + k ≤ 16 → RunsTo (chainIter k (Xn ξ i j)) c (Xn ξ i (j + k))
  | 0, j, _ => runsTo_pure _ _
  | k + 1, j, h => by
      have h1 : chainIter (k + 1) (Xn ξ i j) =
          OptimalOTS.hash (Xn ξ i j) >>= fun a => chainIter k (a.truncate wordBits) := rfl
      have h2 : j + (k + 1) = j + 1 + k := by omega
      rw [h1, h2]
      exact runsTo_bind (runsTo_hash _ c _ (hc j (by omega)))
        (runsTo_chainIter c ξ i hc k (j + 1) (by omega))

theorem runsTo_evalFin {α : Type} (c : Cache) :
    ∀ {n : ℕ} (f : Fin n → OracleComp OptimalOTS.Spec α) (g : Fin n → α),
      (∀ i, RunsTo (f i) c (g i)) → RunsTo (evalFin f) c g
  | 0, f, g, _ => by
      have h : evalFin f = pure Fin.elim0 := rfl
      rw [h]
      exact runsTo_pure' c (funext fun i => i.elim0)
  | n + 1, f, g, h => by
      have h1 : evalFin f = f 0 >>= fun x => evalFin (fun i : Fin n => f i.succ) >>= fun xs =>
          pure (Fin.cons x xs) := rfl
      rw [h1]
      exact runsTo_bind (h 0) (runsTo_bind (runsTo_evalFin c _ (fun i => g i.succ) fun i => h i.succ)
        (runsTo_pure' c (Fin.cons_self_tail g)))

/-- The levels a signing outcome reveals: the digits of the digest, or nothing. -/
def lvl : Option (BitVec nonceBits × V) → Fin numChains → ℕ
  | none => fun _ => 16
  | some (_, h) => fun i => extractDigit h i

theorem lvl_le (o : Option (BitVec nonceBits × V)) (i : Fin numChains) : lvl o i ≤ 16 := by
  rcases o with _ | ⟨r, h⟩
  · exact le_refl _
  · exact (extractDigit_lt h i).le

/-- The signature of a signing outcome under a record. -/
def sigOf (ξ : Rec) : Option (BitVec nonceBits × V) →
    Option OptimalOTS.OracleAlgorithm.Signature
  | none => none
  | some (r, h) => some (encodeSig r (fun i => Xn ξ i (extractDigit h i)))

theorem runsTo_reveal (ξ : Rec) (c : Cache)
    (hc : ∀ i j, j < 16 → c ⟨wordBits, Xn ξ i j⟩ = some (An ξ i j))
    (o : Option (BitVec nonceBits × V)) : RunsTo (reveal (skOf ξ) o) c (sigOf ξ o) := by
  rcases o with _ | ⟨r, h⟩
  · exact runsTo_pure _ _
  · refine runsTo_bind (runsTo_evalFin c _ (fun i => Xn ξ i (extractDigit h i)) fun i => ?_)
      (runsTo_pure _ _)
    have h1 := runsTo_chainIter c ξ i (hc i) (extractDigit h i) 0
      (by have := extractDigit_lt h i; omega)
    rw [Nat.zero_add] at h1
    exact h1

theorem fAll_512 (ξ : Rec) (ρ : V) (u : BitVec 512) : fAll ξ ρ ⟨512, u⟩ = none := by
  by_contra h
  exact fAll_len h rfl

theorem not_hits_of_agree {d d' f : Cache} (hd : ¬ Hits d f)
    (hlen : ∀ q, f q ≠ none → q.1 ≠ 512) (hag : ∀ q : OptimalOTS.Query, q.1 ≠ 512 → d' q = d q) :
    ¬ Hits d' f := by
  rintro ⟨q, hq, hf⟩
  exact hd ⟨q, by rw [← hag q (hlen q hf)]; exact hq, hf⟩

/-- Signing on a record's cache: the search runs on the adversary's part alone, and the
signature is read off the record. -/
theorem Erun_sign (ξ : Rec) (ρ : V) (hNC : NC ξ) (d : Cache) (hd : ¬ Hits d (fAll ξ ρ))
    (m : OptimalOTS.Message)
    (G : Option OptimalOTS.OracleAlgorithm.Signature × Cache → ℝ≥0∞) :
    Erun (wotsSign (skOf ξ) m) (ext d (fAll ξ ρ)) G =
      avg (BitVec nonceBits) (fun r₀ => Erun (findDigest m r₀ maxSignAttempts) d
        (fun z => G (sigOf ξ z.1, ext z.2 (fAll ξ ρ)))) := by
  have h1 : wotsSign (skOf ξ) m = OptimalOTS.sampleBits nonceBits >>= fun r₀ =>
      signLoop (skOf ξ) m r₀ maxSignAttempts := rfl
  rw [h1, Erun_sampleBits_bind]
  refine avg_congr fun r₀ => ?_
  rw [signLoop_eq, Erun_bind, Erun_findDigest_ext _ (fAll_512 ξ ρ)]
  refine Erun_congr_support _ _ fun z hz => ?_
  obtain ⟨hag, -⟩ := findDigest_support m r₀ _ d z hz
  have hnh : ¬ Hits z.2 (fAll ξ ρ) := not_hits_of_agree hd (fun q hq => fAll_len hq) hag
  refine runsTo_Erun (runsTo_reveal ξ _ (fun i j hj => ?_) z.1) G
  have hl := fAll_lookup (ρ := ρ) hNC i hj
  show ext z.2 (fAll ξ ρ) ⟨wordBits, Xn ξ i j⟩ = some (An ξ i j)
  rw [ext_of_not_hits hnh (by rw [hl]; simp), hl]

/-! ## Freshness of the tried nonces -/

/-- The first `n` nonces tried are not in the cache. -/
def AllFresh (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) (n : ℕ) (c : Cache) : Prop :=
  ∀ t < n, c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ = none

theorem cardN : (Fintype.card (BitVec nonceBits) : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem attempts_lt : maxSignAttempts < 2 ^ nonceBits := by
  unfold maxSignAttempts nonceBits
  norm_num

theorem nonce_ne (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) {t n : ℕ} (ht : t < n)
    (hn : n < 2 ^ nonceBits) :
    msgNonceInput m (r₀ + BitVec.ofNat nonceBits t) ≠
      msgNonceInput m (r₀ + BitVec.ofNat nonceBits n) := by
  intro h
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj r₀).mp (msgNonceInput_inj h).2)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
    at h1
  omega

theorem avg_not_allFresh (m : OptimalOTS.Message) (n : ℕ) (c : Cache) :
    avg (BitVec nonceBits) (fun r₀ => if AllFresh m r₀ n c then 0 else 1) ≤
      (n : ℝ≥0∞) * ((cnt 512 (fun _ _ => True) c : ℝ≥0∞) / 2 ^ 256) := by
  have hpt : ∀ r₀ : BitVec nonceBits, (if AllFresh m r₀ n c then (0 : ℝ≥0∞) else 1) ≤
      ∑ t ∈ Finset.range n,
        if c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ ≠ none then (1 : ℝ≥0∞) else 0 := by
    intro r₀
    by_cases h : AllFresh m r₀ n c
    · rw [if_pos h]
      exact zero_le
    · rw [if_neg h]
      unfold AllFresh at h
      push Not at h
      obtain ⟨t, ht, hne⟩ := h
      calc (1 : ℝ≥0∞)
          = if c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ ≠ none then (1 : ℝ≥0∞)
              else 0 := by rw [if_pos hne]
        _ ≤ _ := Finset.single_le_sum
            (f := fun t => if c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ ≠ none
              then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_range.mpr ht)
  refine (avg_mono hpt).trans ?_
  rw [avg_finset_sum]
  have hterm : ∀ t : ℕ, avg (BitVec nonceBits) (fun r₀ =>
      if c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ ≠ none then (1 : ℝ≥0∞) else 0) ≤
        (cnt 512 (fun _ _ => True) c : ℝ≥0∞) / 2 ^ 256 := by
    intro t
    have h := avg_lands_inj (fun r₀ : BitVec nonceBits =>
      msgNonceInput m (r₀ + BitVec.ofNat nonceBits t))
      (fun r r' e => (BitVec.add_left_inj _).mp (msgNonceInput_inj e).2) c
    rw [cardN] at h
    exact h
  calc ∑ t ∈ Finset.range n, avg (BitVec nonceBits) (fun r₀ =>
        if c ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits t)⟩ ≠ none then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _t ∈ Finset.range n, (cnt 512 (fun _ _ => True) c : ℝ≥0∞) / 2 ^ 256 :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (n : ℝ≥0∞) * ((cnt 512 (fun _ _ => True) c : ℝ≥0∞) / 2 ^ 256) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Digit probabilities -/

theorem card_digits : (Fintype.card (Fin numChains → Fin 16) : ℝ≥0∞) = 2 ^ 128 := by
  have h : Fintype.card (Fin numChains → Fin 16) = 2 ^ 128 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    unfold numChains
    norm_num
  rw [h, Nat.cast_pow, Nat.cast_ofNat]

/-- A uniform answer has a prescribed digit vector with probability `2 ^ -128`. -/
theorem avg_split_eq (δ : Fin numChains → Fin 16) :
    avg V (fun a => if (splitHashEquiv a).1 = δ then 1 else 0) = 1 / 2 ^ 128 := by
  have h := avg_equiv splitHashEquiv
    (fun p : (Fin numChains → Fin 16) × BitVec 128 => if p.1 = δ then (1 : ℝ≥0∞) else 0)
  rw [avg_prod] at h
  have h2 : ∀ s : Fin numChains → Fin 16,
      avg (BitVec 128) (fun _ => if s = δ then (1 : ℝ≥0∞) else 0) = if s = δ then 1 else 0 :=
    fun s => avg_const _
  rw [h, avg_congr h2, avg_point, card_digits]

theorem digits_eq {a b : V} (h : ∀ i, extractDigit b i = extractDigit a i) :
    (splitHashEquiv a).1 = (splitHashEquiv b).1 := by
  funext i
  apply Fin.ext
  rw [← extractDigit_eq_splitHashEquiv, ← extractDigit_eq_splitHashEquiv, h i]

theorem digitSum_eq_of_digits {a b : V} (h : ∀ i, extractDigit b i = extractDigit a i) :
    digitSum b = digitSum a := by
  rw [digitSum_eq_sum, digitSum_eq_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- A uniform answer has the target digit sum with probability `targetSumCount / 2 ^ 128`. -/
theorem avg_digitSum :
    avg V (fun a => if digitSum a = targetSum then 1 else 0) =
      (targetSumCount : ℝ≥0∞) / 2 ^ 128 := by
  rw [avg_indicator, card_digitSum_eq_targetSum, cardV, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h : (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
  rw [h]
  exact ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)

theorem tsc_ne_zero : (targetSumCount : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast targetSumCount_pos.ne'

theorem tsc_ne_top : (targetSumCount : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _

/-! ## The digest found against the earlier entries -/

/-- A 512-bit entry other than the signing query whose answer has the digits of the digest. -/
def DCp (m : OptimalOTS.Message) : Option (BitVec nonceBits × V) → BitVec 512 → V → Prop
  | none => fun _ _ => False
  | some (r, h) => fun u b => u ≠ msgNonceInput m r ∧ ∀ i, extractDigit b i = extractDigit h i

theorem DCp_some (m : OptimalOTS.Message) (r : BitVec nonceBits) (h : V) :
    DCp m (some (r, h)) =
      fun u b => u ≠ msgNonceInput m r ∧ ∀ i, extractDigit b i = extractDigit h i := rfl

/-- 512-bit entries with the target digit sum. -/
def SumP : BitVec 512 → V → Prop := fun _ b => digitSum b = targetSum

theorem Erun_findDigest_DC (m : OptimalOTS.Message) (r₀ : BitVec nonceBits) :
    ∀ (n : ℕ) (c : Cache), n ≤ maxSignAttempts → AllFresh m r₀ n c →
      Erun (findDigest m r₀ n) c (fun z => (cnt 512 (DCp m z.1) z.2 : ℝ≥0∞)) ≤
        (cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞)
  | 0, c, _, _ => by
      show Erun (pure none) c _ ≤ _
      rw [Erun_pure]
      have h0 : cnt 512 (DCp m none) c = 0 := cnt_eq_zero fun _ _ _ h => h
      show ((cnt 512 (DCp m none) c : ℕ) : ℝ≥0∞) ≤ _
      rw [h0, Nat.cast_zero]
      exact zero_le
  | n + 1, c, hn, hfr => by
      have hc := hfr n (Nat.lt_succ_self n)
      rw [findDigest_succ, Erun_hash_none _ _ c hc]
      have hpt : ∀ a : V,
          Erun (if digitSum a = targetSum then pure (some (r₀ + BitVec.ofNat nonceBits n, a))
              else findDigest m r₀ n)
            (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)⟩ a)
            (fun z => (cnt 512 (DCp m z.1) z.2 : ℝ≥0∞)) ≤
          (cnt 512 (fun _ b => digitSum a = targetSum ∧
              ∀ i, extractDigit b i = extractDigit a i) c : ℝ≥0∞) +
            (if digitSum a = targetSum then 0 else 1) *
              ((cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞)) := by
        intro a
        by_cases hS : digitSum a = targetSum
        · rw [if_pos hS, if_pos hS, zero_mul, add_zero, Erun_pure]
          show ((cnt 512 (DCp m (some (r₀ + BitVec.ofNat nonceBits n, a)))
            (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)⟩ a) : ℕ) : ℝ≥0∞) ≤ _
          rw [DCp_some]
          exact Nat.cast_le.mpr (le_trans (cnt_cacheQuery_excl
            (P := fun _ b => ∀ i, extractDigit b i = extractDigit a i) c
            (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) a)
            (cnt_mono c fun _ _ h => ⟨hS, h⟩))
        · rw [if_neg hS, if_neg hS, one_mul]
          have hn' : n < 2 ^ nonceBits := by
            have := attempts_lt
            omega
          have hfr' : AllFresh m r₀ n
              (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)⟩ a) := by
            intro t ht
            rw [QueryCache.cacheQuery_of_ne _ _ (qmk_ne (nonce_ne m r₀ ht hn'))]
            exact hfr t (by omega)
          have hcnt : cnt 512 SumP
              (c.cacheQuery ⟨512, msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)⟩ a) ≤
                cnt 512 SumP c := by
            have h := cnt_cacheQuery_le (P := SumP) c
              (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) a
            rw [if_neg (show ¬ SumP (msgNonceInput m (r₀ + BitVec.ofNat nonceBits n)) a from hS),
              Nat.add_zero] at h
            exact h
          exact le_add_left ((Erun_findDigest_DC m r₀ n _ (by omega) hfr').trans
            (ENNReal.div_le_div_right (Nat.cast_le.mpr hcnt) _))
      refine (avg_mono hpt).trans ?_
      rw [avg_add, avg_mul_const]
      have hA : avg V (fun a => (cnt 512 (fun _ b => digitSum a = targetSum ∧
          ∀ i, extractDigit b i = extractDigit a i) c : ℝ≥0∞)) ≤
            (cnt 512 SumP c : ℝ≥0∞) * (1 / 2 ^ 128) := by
        refine avg_cnt_le _ SumP _ c fun u b => ?_
        by_cases hb : SumP u b
        · rw [if_pos hb]
          refine le_trans (avg_mono fun a => ?_) (avg_split_eq (splitHashEquiv b).1).le
          exact ind_le_ind fun h => digits_eq h.2
        · rw [if_neg hb]
          refine le_trans (avg_mono fun a => ?_) avg_zero.le
          rw [if_neg]
          rintro ⟨hS, hdig⟩
          exact hb ((digitSum_eq_of_digits hdig).trans hS)
      have hsum : avg V (fun a => if digitSum a = targetSum then (1 : ℝ≥0∞) else 0) +
          avg V (fun a => if digitSum a = targetSum then (0 : ℝ≥0∞) else 1) = 1 := by
        rw [← avg_add]
        have h1 : ∀ a : V, (if digitSum a = targetSum then (1 : ℝ≥0∞) else 0) +
            (if digitSum a = targetSum then (0 : ℝ≥0∞) else 1) = 1 := by
          intro a
          split_ifs <;> simp
        simp only [h1]
        exact avg_const 1
      rw [avg_digitSum] at hsum
      have hkey : (targetSumCount : ℝ≥0∞) / 2 ^ 128 *
          ((cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞)) =
            (cnt 512 SumP c : ℝ≥0∞) * (1 / 2 ^ 128) := by
        simp only [div_eq_mul_inv, one_mul]
        calc (targetSumCount : ℝ≥0∞) * (2 ^ 128)⁻¹ *
              ((cnt 512 SumP c : ℝ≥0∞) * (targetSumCount : ℝ≥0∞)⁻¹)
            = (cnt 512 SumP c : ℝ≥0∞) * (2 ^ 128)⁻¹ *
                ((targetSumCount : ℝ≥0∞) * (targetSumCount : ℝ≥0∞)⁻¹) := by ring
          _ = (cnt 512 SumP c : ℝ≥0∞) * (2 ^ 128)⁻¹ := by
              rw [ENNReal.mul_inv_cancel tsc_ne_zero tsc_ne_top, mul_one]
      calc avg V (fun a => (cnt 512 (fun _ b => digitSum a = targetSum ∧
              ∀ i, extractDigit b i = extractDigit a i) c : ℝ≥0∞)) +
            avg V (fun a => if digitSum a = targetSum then (0 : ℝ≥0∞) else 1) *
              ((cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞))
          ≤ (targetSumCount : ℝ≥0∞) / 2 ^ 128 *
              ((cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞)) +
            avg V (fun a => if digitSum a = targetSum then (0 : ℝ≥0∞) else 1) *
              ((cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞)) := by
            rw [hkey]
            exact add_le_add hA (le_refl _)
        _ = (cnt 512 SumP c : ℝ≥0∞) / (targetSumCount : ℝ≥0∞) := by
            rw [← add_mul, hsum, one_mul]

end Submissions.UpperRiscvHint
