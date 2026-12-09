import VCVio.EvalDist.Expectation
import OptimalOTS.Model

/-!
# Lazy random oracle tools

Generic cache operations (`extend`, `Hits`, `Disjoint`, `Sub`), one-step run lemmas for
`oracleImpl`, expectation helpers, the identical-until-bad coupling (`iub`), and the
supermartingale master lemmas (`master`, `master_single`, `master_family`).
-/

open OptimalOTS OracleSpec OracleComp OracleComp.EvalDist ENNReal

noncomputable section

open scoped Classical

namespace Submissions.UpperRiscv

/-- The cache of the random oracle. -/
abbrev Cache := hashSpec.QueryCache

/-- The lazy random oracle run from cache `c`. -/
abbrev run {α : Type} (oa : OracleComp Spec α) (c : Cache) : ProbComp (α × Cache) :=
  (simulateQ oracleImpl oa).run c

/-- Expected value of `g` over a probabilistic computation. -/
abbrev E {α : Type} (p : ProbComp α) (g : α → ℝ≥0∞) : ℝ≥0∞ := expectedValue p g

namespace Cache

/-- Overlay `f` under `c`: entries of `c` take priority. -/
def extend (c f : Cache) : Cache := fun q => (c q).or (f q)

/-- Some point cached in `f` is cached in `c`. -/
def Hits (c f : Cache) : Prop := ∃ q, (f q).isSome ∧ (c q).isSome

/-- `c` has no point in common with `f`. -/
def Disjoint (c f : Cache) : Prop := ∀ q, (f q).isSome → c q = none

/-- Every entry of `c` is an entry of `c'`. -/
def Sub (c c' : Cache) : Prop := ∀ q u, c q = some u → c' q = some u

theorem Sub.refl (c : Cache) : Sub c c := fun _ _ h => h

theorem Sub.trans {c₁ c₂ c₃ : Cache} (h₁ : Sub c₁ c₂) (h₂ : Sub c₂ c₃) : Sub c₁ c₃ :=
  fun q u h => h₂ q u (h₁ q u h)

theorem Sub.isSome {c c' : Cache} (h : Sub c c') {q : Query} (hq : (c q).isSome) :
    (c' q).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hq
  rw [h q u hu]; rfl

@[simp] theorem extend_apply (c f : Cache) (q : Query) : extend c f q = (c q).or (f q) := rfl

theorem extend_apply_of_some {c f : Cache} {q : Query} {u : BitVec hashBits}
    (h : c q = some u) : extend c f q = some u := by simp [extend, h]

theorem extend_apply_of_none {c f : Cache} {q : Query} (h : c q = none) :
    extend c f q = f q := by simp [extend, h]

@[simp] theorem extend_empty (c : Cache) : extend c ∅ = c := by
  funext q; simp [extend]

@[simp] theorem empty_extend (f : Cache) : extend ∅ f = f := by
  funext q; simp [extend]

theorem extend_cacheQuery (c f : Cache) (q : Query) (u : BitVec hashBits) :
    extend (c.cacheQuery q u) f = (extend c f).cacheQuery q u := by
  funext q'
  by_cases h : q' = q
  · subst h; simp [extend]
  · simp [extend, QueryCache.cacheQuery_of_ne _ _ h]

theorem extend_assoc (c f g : Cache) : extend (extend c f) g = extend c (extend f g) := by
  funext q; simp [extend, Option.or_assoc]

theorem extend_isSome (c f : Cache) (q : Query) :
    (extend c f q).isSome ↔ (c q).isSome ∨ (f q).isSome := by
  simp [extend, Option.isSome_or]

theorem not_hits_empty (f : Cache) : ¬ Hits ∅ f := by
  rintro ⟨q, -, h⟩; simp at h

theorem Disjoint.not_hits {c f : Cache} (h : Disjoint c f) : ¬ Hits c f := by
  rintro ⟨q, hf, hc⟩
  rw [h q hf] at hc; simp at hc

theorem hits_cacheQuery (c f : Cache) (q : Query) (u : BitVec hashBits) :
    Hits (c.cacheQuery q u) f ↔ Hits c f ∨ (f q).isSome := by
  constructor
  · rintro ⟨q', hf, hc⟩
    by_cases h : q' = q
    · subst h; exact Or.inr hf
    · rw [QueryCache.cacheQuery_of_ne _ _ h] at hc
      exact Or.inl ⟨q', hf, hc⟩
  · rintro (⟨q', hf, hc⟩ | hf)
    · by_cases h : q' = q
      · subst h; exact ⟨q', hf, by simp⟩
      · exact ⟨q', hf, by rw [QueryCache.cacheQuery_of_ne _ _ h]; exact hc⟩
    · exact ⟨q, hf, by simp⟩

theorem hits_extend (c f g : Cache) : Hits (extend c f) g ↔ Hits c g ∨ Hits f g := by
  constructor
  · rintro ⟨q, hg, hc⟩
    rw [extend_isSome] at hc
    rcases hc with hc | hc
    · exact Or.inl ⟨q, hg, hc⟩
    · exact Or.inr ⟨q, hg, hc⟩
  · rintro (⟨q, hg, hc⟩ | ⟨q, hg, hc⟩)
    · exact ⟨q, hg, (extend_isSome c f q).2 (Or.inl hc)⟩
    · exact ⟨q, hg, (extend_isSome c f q).2 (Or.inr hc)⟩

theorem disjoint_cacheQuery {c f : Cache} (h : Disjoint c f) {q : Query}
    (hq : f q = none) (u : BitVec hashBits) : Disjoint (c.cacheQuery q u) f := by
  intro q' hq'
  have hne : q' ≠ q := fun e => by rw [e, hq] at hq'; simp at hq'
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact h q' hq'

theorem sub_cacheQuery_of_none {c : Cache} {q : Query} (h : c q = none)
    (u : BitVec hashBits) : Sub c (c.cacheQuery q u) := by
  intro q' u' hq'
  have hne : q' ≠ q := fun e => by rw [e, h] at hq'; cases hq'
  rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hq'

theorem sub_extend_left (c f : Cache) : Sub c (extend c f) :=
  fun _ _ h => extend_apply_of_some h

end Cache

/-! ## One-step run lemmas -/

theorem oracleImpl_run_inl (c : Cache) (t : ℕ) :
    (oracleImpl (.inl t)).run c =
      HasQuery.query (spec := unifSpec) (m := ProbComp) t >>= fun u => pure (u, c) := by
  simp [oracleImpl, StateT.run_monadLift]

theorem oracleImpl_run_inr_none {c : Cache} {q : Query} (hc : c q = none) :
    (oracleImpl (.inr q)).run c =
      ($ᵗ BitVec hashBits) >>= fun u => pure (u, c.cacheQuery q u) := by
  have := randomOracle.run_eq (spec₀ := hashSpec) q c
  rw [hc] at this
  exact this

theorem oracleImpl_run_inr_some {c : Cache} {q : Query} {u : BitVec hashBits}
    (hc : c q = some u) : (oracleImpl (.inr q)).run c = pure (u, c) := by
  have := randomOracle.run_eq (spec₀ := hashSpec) q c
  rw [hc] at this
  exact this

theorem run_pure {α : Type} (x : α) (c : Cache) :
    run (pure x) c = pure (x, c) := by
  simp [run]

theorem run_query_bind {α : Type} (t : Spec.Domain)
    (k : Spec.Range t → OracleComp Spec α) (c : Cache) :
    run (liftM (Spec.query t) >>= k) c =
      (oracleImpl t).run c >>= fun p => run (k p.1) p.2 := by
  simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem run_bind {α β : Type} (oa : OracleComp Spec α)
    (k : α → OracleComp Spec β) (c : Cache) :
    run (oa >>= k) c = run oa c >>= fun p => run (k p.1) p.2 := by
  simp only [run, simulateQ_bind, StateT.run_bind]

theorem run_map {α β : Type} (oa : OracleComp Spec α) (f : α → β) (c : Cache) :
    run (f <$> oa) c = (fun p => (f p.1, p.2)) <$> run oa c := by
  simp only [run, simulateQ_map, StateT.run_map]

theorem run'_eq {α : Type} (oa : OracleComp Spec α) (c : Cache) :
    (simulateQ oracleImpl oa).run' c = Prod.fst <$> run oa c := by
  simp [run, StateT.run'_eq]

theorem run_liftM {α : Type} (pc : ProbComp α) (c : Cache) :
    run (liftM pc : OracleComp Spec α) c = (fun x => (x, c)) <$> pc := by
  change run (liftComp pc Spec) c = _
  induction pc using OracleComp.inductionOn generalizing c with
  | pure x => simp [liftComp, run_pure]
  | query_bind t mx ih =>
    rw [liftComp_bind]
    have hq : liftComp (liftM (OracleSpec.query t) : ProbComp _) Spec =
        (liftM (Spec.query (.inl t)) : OracleComp Spec _) := by
      simp [liftComp]; rfl
    rw [hq, run_query_bind, oracleImpl_run_inl]
    simp only [bind_assoc, pure_bind, ih, map_bind]
    rfl

theorem run_hash_some {k : ℕ} {u : BitVec k} {c : Cache} {w : BitVec hashBits}
    (hc : c ⟨k, u⟩ = some w) : run (OptimalOTS.hash u) c = pure (w, c) := by
  unfold OptimalOTS.hash
  have h : run (liftM (Spec.query (.inr ⟨k, u⟩)) : OracleComp Spec (BitVec hashBits)) c =
      (oracleImpl (.inr ⟨k, u⟩)).run c := by
    simp [run]
  rw [h, oracleImpl_run_inr_some hc]

theorem run_hash_none {k : ℕ} {u : BitVec k} {c : Cache} (hc : c ⟨k, u⟩ = none) :
    run (OptimalOTS.hash u) c = ($ᵗ BitVec hashBits) >>= fun w => pure (w, c.cacheQuery ⟨k, u⟩ w) := by
  unfold OptimalOTS.hash
  have h : run (liftM (Spec.query (.inr ⟨k, u⟩)) : OracleComp Spec (BitVec hashBits)) c =
      (oracleImpl (.inr ⟨k, u⟩)).run c := by
    simp [run]
  rw [h, oracleImpl_run_inr_none hc]

theorem sub_of_mem_support_run {α : Type} (oa : OracleComp Spec α) :
    ∀ (c : Cache) (p : α × Cache), p ∈ support (run oa c) → Cache.Sub c p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro c p hp
    rw [run_pure, support_pure] at hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact Cache.Sub.refl c
  | query_bind t k ih =>
    intro c p hp
    rw [run_query_bind, support_bind] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨⟨u, c'⟩, hu, hp⟩ := hp
    rcases t with t | q
    · rw [oracleImpl_run_inl, support_bind] at hu
      simp only [Set.mem_iUnion] at hu
      obtain ⟨w, -, hw⟩ := hu
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ih u _ p hp
    · rcases hc : c q with _ | v
      · rw [oracleImpl_run_inr_none hc, support_bind] at hu
        simp only [Set.mem_iUnion] at hu
        obtain ⟨w, -, hw⟩ := hu
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact (Cache.sub_cacheQuery_of_none hc u).trans (ih u _ p hp)
      · rw [oracleImpl_run_inr_some hc, support_pure] at hu
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ih u _ p hp

/-! ## Expectation helpers -/

theorem E_le_one {α : Type} (p : ProbComp α) {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) : E p g ≤ 1 :=
  (expectedValue_le_of_le p hg).trans (by simp)

theorem E_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (g : β → ℝ≥0∞) :
    E (p >>= k) g = E p fun x => E (k x) g :=
  expectedValue_bind p k g

theorem E_pure {α : Type} (x : α) (g : α → ℝ≥0∞) : E (pure x) g = g x :=
  expectedValue_pure x g

theorem E_mono {α : Type} (p : ProbComp α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    E p g ≤ E p h :=
  expectedValue_mono p hgh

theorem E_map {α β : Type} (p : ProbComp α) (f : α → β) (g : β → ℝ≥0∞) :
    E (f <$> p) g = E p fun x => g (f x) :=
  expectedValue_map p f g

theorem E_const_le {α : Type} (p : ProbComp α) (c : ℝ≥0∞) : E p (fun _ => c) ≤ c :=
  expectedValue_le_of_le p fun _ => le_rfl

theorem E_const_mul {α : Type} (p : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    c * E p g = E p (fun x => c * g x) := by
  rw [E, E, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by ring

theorem E_finsetSum {α ι : Type} (p : ProbComp α) (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    E p (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, E p (g i) :=
  expectedValue_finsetSum p s g

theorem E_add {α : Type} (p : ProbComp α) (g h : α → ℝ≥0∞) :
    E p (fun x => g x + h x) = E p g + E p h :=
  expectedValue_add p g h

theorem E_uniform (n : ℕ) (g : BitVec n → ℝ≥0∞) :
    E ($ᵗ BitVec n) g = ∑ x, (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹ * g x := by
  rw [E, expectedValue_def, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [probOutput_uniformSample]

theorem E_query_unif (n : ℕ) (g : Fin (n + 1) → ℝ≥0∞) :
    E (HasQuery.query (spec := unifSpec) (m := ProbComp) n) g =
      ∑ j, ((n : ℝ≥0∞) + 1)⁻¹ * g j := by
  rw [E, expectedValue_def, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact ProbComp.probOutput_uniformFin n j

theorem probTrue_eq_E_run (oa : OracleComp Spec Bool) :
    probTrue oa = E (run oa ∅) (fun p => if p.1 = true then 1 else 0) := by
  unfold probTrue
  rw [run'_eq, probOutput_map_eq_tsum_ite, E, expectedValue_def]
  refine tsum_congr fun x => ?_
  rcases x with ⟨b, c⟩
  cases b <;> simp

theorem sum_inv_card_mul {n : ℕ} (a : ℝ≥0∞) :
    ∑ _x : BitVec n, (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹ * a = a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ## CostAtMost helpers -/

theorem costAtMost_query_bind_iff {α : Type} (t : Spec.Domain)
    (k : Spec.Range t → OracleComp Spec α) (b : ℕ) :
    CostAtMost (liftM (Spec.query t) >>= k) b ↔
      queryCost t ≤ b ∧ ∀ u, CostAtMost (k u) (b - queryCost t) := by
  unfold CostAtMost
  rw [isQueryBound_query_bind_iff]

theorem costAtMost_pure {α : Type} (x : α) (b : ℕ) : CostAtMost (pure x) b := by
  unfold CostAtMost; trivial

theorem costAtMost_bind {α β : Type} {oa : OracleComp Spec α} {k : α → OracleComp Spec β}
    {b₁ b₂ : ℕ} (h₁ : CostAtMost oa b₁) (h₂ : ∀ x, CostAtMost (k x) b₂) :
    CostAtMost (oa >>= k) (b₁ + b₂) := by
  induction oa using OracleComp.inductionOn generalizing b₁ with
  | pure x =>
    rw [pure_bind]
    exact CostAtMost.mono (h₂ x) (Nat.le_add_left _ _)
  | query_bind t f ih =>
    rw [bind_assoc, costAtMost_query_bind_iff]
    rw [costAtMost_query_bind_iff] at h₁
    refine ⟨le_trans h₁.1 (Nat.le_add_right _ _), fun u => ?_⟩
    have hsub : b₁ + b₂ - queryCost t = (b₁ - queryCost t) + b₂ := by omega
    rw [hsub]
    exact ih u (h₁.2 u)

theorem costAtMost_hash {k : ℕ} (u : BitVec k) : CostAtMost (OptimalOTS.hash u) (blockCost k) := by
  unfold OptimalOTS.hash CostAtMost
  rw [isQueryBound_query_iff]
  exact le_rfl

theorem costAtMost_sampleBits (n : ℕ) : CostAtMost (sampleBits n) 0 := by
  unfold sampleBits CostAtMost
  change (liftComp ($ᵗ BitVec n : ProbComp (BitVec n)) Spec).IsQueryBound 0 _ _
  have hgen : ∀ {α : Type} (pc : ProbComp α),
      CostAtMost (liftComp pc Spec) 0 := by
    intro α pc
    induction pc using OracleComp.inductionOn with
    | pure x => simp [liftComp]; exact costAtMost_pure x 0
    | query_bind t k ih =>
      rw [liftComp_bind]
      have hq : liftComp (liftM (OracleSpec.query t) : ProbComp _) Spec =
          (liftM (Spec.query (.inl t)) : OracleComp Spec _) := by
        simp [liftComp]; rfl
      rw [hq, costAtMost_query_bind_iff]
      exact ⟨Nat.zero_le _, fun u => ih u⟩
  exact hgen _

theorem costAtMost_uniformFin (n : ℕ) :
    CostAtMost (liftM ($[0..n]) : OracleComp Spec (Fin (n + 1))) 0 := by
  have hq : (liftM ($[0..n]) : OracleComp Spec (Fin (n + 1))) = liftM (Spec.query (.inl n)) := by
    change liftComp ($[0..n]) Spec = _
    simp [liftComp, ProbComp.uniformFin]
    rfl
  rw [hq]
  unfold CostAtMost
  rw [isQueryBound_query_iff]
  exact Nat.zero_le _

theorem deterministic_pure {α : Type} (x : α) : Deterministic (pure x) := by
  unfold Deterministic; trivial

theorem deterministic_hash {k : ℕ} (u : BitVec k) : Deterministic (OptimalOTS.hash u) := by
  unfold OptimalOTS.hash Deterministic
  rw [isQueryBound_query_iff]
  rfl

theorem deterministic_bind {α β : Type} {oa : OracleComp Spec α} {k : α → OracleComp Spec β}
    (h₁ : Deterministic oa) (h₂ : ∀ x, Deterministic (k x)) : Deterministic (oa >>= k) := by
  induction oa using OracleComp.inductionOn with
  | pure x => rw [pure_bind]; exact h₂ x
  | query_bind t f ih =>
    rw [bind_assoc]
    unfold Deterministic at h₁ ⊢
    rw [isQueryBound_query_bind_iff] at h₁ ⊢
    exact ⟨h₁.1, fun u => ih u (h₁.2 u)⟩

/-! ## Identical until bad -/

theorem iub {α : Type} (oa : OracleComp Spec α) (f : Cache)
    (φ : α × Cache → ℝ≥0∞) (hφ : ∀ p, φ p ≤ 1) :
    ∀ c : Cache, Cache.Disjoint c f →
      E (run oa (Cache.extend c f)) φ ≤
        E (run oa c) fun p => if Cache.Hits p.2 f then 1 else φ (p.1, Cache.extend p.2 f) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro c hc
    rw [run_pure, run_pure, E_pure, E_pure]
    simp [hc.not_hits]
  | query_bind t k ih =>
    intro c hc
    rw [run_query_bind, run_query_bind, E_bind, E_bind]
    rcases t with t | q
    · rw [oracleImpl_run_inl, oracleImpl_run_inl, E_bind, E_bind]
      refine E_mono _ fun u => ?_
      rw [E_pure, E_pure]
      exact ih u c hc
    · rcases hcq : c q with _ | v
      · rcases hfq : f q with _ | w
        · have hcq' : Cache.extend c f q = none := by simp [Cache.extend, hcq, hfq]
          rw [oracleImpl_run_inr_none hcq, oracleImpl_run_inr_none hcq', E_bind, E_bind]
          refine E_mono _ fun u => ?_
          rw [E_pure, E_pure]
          dsimp only
          rw [← Cache.extend_cacheQuery]
          exact ih u _ (Cache.disjoint_cacheQuery hc hfq u)
        · have hcq' : Cache.extend c f q = some w := by simp [Cache.extend, hcq, hfq]
          rw [oracleImpl_run_inr_some hcq', oracleImpl_run_inr_none hcq, E_pure, E_bind]
          have hw : (f q).isSome := by simp [hfq]
          calc E (run (k w) (Cache.extend c f)) φ ≤ 1 := E_le_one _ hφ
            _ ≤ E ($ᵗ BitVec hashBits) fun u => E (pure (u, c.cacheQuery q u)) fun p =>
                  E (run (k p.1) p.2) fun p =>
                    if Cache.Hits p.2 f then 1 else φ (p.1, Cache.extend p.2 f) := by
                rw [E_uniform]
                have h1 : ∀ u : BitVec hashBits, E (pure (u, c.cacheQuery q u)) (fun p =>
                    E (run (k p.1) p.2) fun p =>
                      if Cache.Hits p.2 f then 1 else φ (p.1, Cache.extend p.2 f)) = 1 := by
                  intro u
                  rw [E_pure]
                  have hsub : ∀ p ∈ support (run (k u) (c.cacheQuery q u)),
                      Cache.Hits p.2 f := fun p hp =>
                    ⟨q, hw, (sub_of_mem_support_run _ _ p hp).isSome (by simp)⟩
                  have : E (run (k u) (c.cacheQuery q u)) (fun p =>
                      if Cache.Hits p.2 f then 1 else φ (p.1, Cache.extend p.2 f)) =
                      E (run (k u) (c.cacheQuery q u)) (fun _ => 1) := by
                    refine expectedValue_congr_of_support fun p hp => ?_
                    rw [if_pos (hsub p hp)]
                  rw [this, E, expectedValue_const (by simp)]
                simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                rw [ENNReal.mul_inv_cancel (by simp) (by simp)]
      · have hcq' : Cache.extend c f q = some v := by simp [Cache.extend, hcq]
        rw [oracleImpl_run_inr_some hcq, oracleImpl_run_inr_some hcq', E_pure, E_pure]
        exact ih v c hc

/-! ## Supermartingale master lemmas -/

theorem kappa_split (κ : ℝ≥0∞) {c b : ℕ} (h : c ≤ b) :
    κ * c + κ * ((b - c : ℕ) : ℝ≥0∞) = κ * b := by
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' h]

theorem master {α β : Type} (κ : ℝ≥0∞) (Φ : Cache → ℝ≥0∞)
    (I : Cache → ℕ → Prop)
    (hI_fresh : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∀ u, I (c.cacheQuery q u) (b - queryCost (.inr q)))
    (hI_cached : ∀ c b q, I c b → (c q).isSome → queryCost (.inr q) ≤ b →
      I c (b - queryCost (.inr q)))
    (hΦ : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * Φ (c.cacheQuery q u) ≤
        Φ c + κ * queryCost (.inr q))
    (oa : OracleComp Spec α) (k : α → OracleComp Spec β) (Fv : α → Cache → ℝ≥0∞)
    (hF : ∀ x d b', I d b' → CostAtMost (k x) b' → Fv x d ≤ Φ d + κ * b') :
    ∀ (c : Cache) (b : ℕ), I c b → CostAtMost (oa >>= k) b →
      E (run oa c) (fun p => Fv p.1 p.2) ≤ Φ c + κ * b := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro c b hI hB
    rw [pure_bind] at hB
    rw [run_pure, E_pure]
    exact hF x c b hI hB
  | query_bind t k' ih =>
    intro c b hI hB
    rw [bind_assoc, costAtMost_query_bind_iff] at hB
    obtain ⟨hcost, hB⟩ := hB
    rw [run_query_bind, E_bind]
    rcases t with t | q
    · rw [oracleImpl_run_inl, E_bind]
      refine expectedValue_le_of_le _ fun u => ?_
      rw [E_pure]
      have := ih u c b hI (hB u)
      simpa [queryCost] using this
    · rcases hcq : c q with _ | v
      · rw [oracleImpl_run_inr_none hcq, E_bind, E_uniform]
        calc ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              E (pure (u, c.cacheQuery q u)) (fun p => E (run (k' p.1) p.2) fun p => Fv p.1 p.2)
            ≤ ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                (Φ (c.cacheQuery q u) + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [E_pure]
              dsimp only
              gcongr
              exact ih u _ _ (hI_fresh c b q hI hcq hcost u) (hB u)
          _ = (∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * Φ (c.cacheQuery q u)) +
                κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) := by
              simp only [mul_add, Finset.sum_add_distrib, sum_inv_card_mul]
          _ ≤ Φ c + κ * queryCost (.inr q) + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) :=
              add_le_add_left (hΦ c b q hI hcq hcost) _
          _ = Φ c + κ * b := by rw [add_assoc, kappa_split κ hcost]
      · rw [oracleImpl_run_inr_some hcq, E_pure]
        have hsome : (c q).isSome := by simp [hcq]
        calc E (run (k' v) c) (fun p => Fv p.1 p.2)
            ≤ Φ c + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) :=
              ih v c _ (hI_cached c b q hI hsome hcost) (hB v)
          _ ≤ Φ c + κ * b := by
              gcongr
              exact Nat.sub_le _ _

theorem master_single {α : Type} (κ : ℝ≥0∞) (Φ : Cache → ℝ≥0∞)
    (I : Cache → ℕ → Prop)
    (hI_fresh : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∀ u, I (c.cacheQuery q u) (b - queryCost (.inr q)))
    (hI_cached : ∀ c b q, I c b → (c q).isSome → queryCost (.inr q) ≤ b →
      I c (b - queryCost (.inr q)))
    (hΦ : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * Φ (c.cacheQuery q u) ≤
        Φ c + κ * queryCost (.inr q))
    (oa : OracleComp Spec α) (Fv : α → Cache → ℝ≥0∞)
    (hF : ∀ x d, Fv x d ≤ Φ d) :
    ∀ (c : Cache) (b : ℕ), I c b → CostAtMost oa b →
      E (run oa c) (fun p => Fv p.1 p.2) ≤ Φ c + κ * b := by
  intro c b hI hB
  exact master κ Φ I hI_fresh hI_cached hΦ oa pure Fv
    (fun x d b' _ _ => (hF x d).trans le_self_add) c b hI (by rwa [bind_pure])

theorem master_family {α β J : Type} [Nonempty J] (κ : ℝ≥0∞) (Φ : Cache → ℝ≥0∞)
    (I : Cache → ℕ → Prop)
    (hI_fresh : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∀ u, I (c.cacheQuery q u) (b - queryCost (.inr q)))
    (hI_cached : ∀ c b q, I c b → (c q).isSome → queryCost (.inr q) ≤ b →
      I c (b - queryCost (.inr q)))
    (hΦ : ∀ c b q, I c b → c q = none → queryCost (.inr q) ≤ b →
      ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * Φ (c.cacheQuery q u) ≤
        Φ c + κ * queryCost (.inr q))
    (oa : OracleComp Spec α) (k : J → α → OracleComp Spec β) (Fv : α → Cache → ℝ≥0∞)
    (hF : ∀ x d b', I d b' → (∀ j, CostAtMost (k j x) b') → Fv x d ≤ Φ d + κ * b') :
    ∀ (c : Cache) (b : ℕ), I c b → (∀ j, CostAtMost (oa >>= k j) b) →
      E (run oa c) (fun p => Fv p.1 p.2) ≤ Φ c + κ * b := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro c b hI hB
    rw [run_pure, E_pure]
    exact hF x c b hI fun j => by simpa [pure_bind] using hB j
  | query_bind t k' ih =>
    intro c b hI hB
    have hcost : queryCost t ≤ b := by
      have := hB (Classical.arbitrary J)
      rw [bind_assoc, costAtMost_query_bind_iff] at this
      exact this.1
    have hB' : ∀ u j, CostAtMost (k' u >>= k j) (b - queryCost t) := fun u j => by
      have := hB j
      rw [bind_assoc, costAtMost_query_bind_iff] at this
      exact this.2 u
    rw [run_query_bind, E_bind]
    rcases t with t | q
    · rw [oracleImpl_run_inl, E_bind]
      refine expectedValue_le_of_le _ fun u => ?_
      rw [E_pure]
      have := ih u c b hI (hB' u)
      simpa [queryCost] using this
    · rcases hcq : c q with _ | v
      · rw [oracleImpl_run_inr_none hcq, E_bind, E_uniform]
        calc ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
              E (pure (u, c.cacheQuery q u)) (fun p => E (run (k' p.1) p.2) fun p => Fv p.1 p.2)
            ≤ ∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ *
                (Φ (c.cacheQuery q u) + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [E_pure]
              dsimp only
              gcongr
              exact ih u _ _ (hI_fresh c b q hI hcq hcost u) (hB' u)
          _ = (∑ u, (Fintype.card (BitVec hashBits) : ℝ≥0∞)⁻¹ * Φ (c.cacheQuery q u)) +
                κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) := by
              simp only [mul_add, Finset.sum_add_distrib, sum_inv_card_mul]
          _ ≤ Φ c + κ * queryCost (.inr q) + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) :=
              add_le_add_left (hΦ c b q hI hcq hcost) _
          _ = Φ c + κ * b := by rw [add_assoc, kappa_split κ hcost]
      · rw [oracleImpl_run_inr_some hcq, E_pure]
        have hsome : (c q).isSome := by simp [hcq]
        calc E (run (k' v) c) (fun p => Fv p.1 p.2)
            ≤ Φ c + κ * ((b - queryCost (.inr q) : ℕ) : ℝ≥0∞) :=
              ih v c _ (hI_cached c b q hI hsome hcost) (hB' v)
          _ ≤ Φ c + κ * b := by
              gcongr
              exact Nat.sub_le _ _

end Submissions.UpperRiscv
