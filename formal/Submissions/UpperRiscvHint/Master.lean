import Submissions.UpperRiscvHint.Expect

/-!
# Generic tools for the security proof

* `ext c f`, `Hits` and the identical-until-bad lemma `iub`;
* `Drift` and the potential (`master`) lemma;
* cost inversions along binds;
* continuation-style support lemmas for cached runs;
* entry counts `cnt` and their drift;
* caches given by a relation (`cacheOf`) and deterministic cached runs (`RunsTo`).
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

/-! ## Total mass -/

theorem Ex_one {β : Type} (p : ProbComp β) : Ex p (fun _ => 1) = 1 := by
  unfold Ex
  simp only [mul_one]
  exact tsum_probOutput_eq_one' probFailure_eq_zero

theorem Erun_one {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache) :
    Erun oa c (fun _ => 1) = 1 :=
  Ex_one _

theorem Erun_congr_support {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    {G G' : α × Cache → ℝ≥0∞}
    (h : ∀ z ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c), G z = G' z) :
    Erun oa c G = Erun oa c G' :=
  Ex_congr_support _ h

theorem avg_zero {T : Type} [Fintype T] : avg T (fun _ => 0) = 0 := by
  simp [avg]

theorem avg_sum {T ι : Type} [Fintype T] [Fintype ι] (F : T → ι → ℝ≥0∞) :
    avg T (fun t => ∑ i, F t i) = ∑ i, avg T (fun t => F t i) := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem avg_finset_sum {T ι : Type} [Fintype T] (s : Finset ι) (F : T → ι → ℝ≥0∞) :
    avg T (fun t => ∑ i ∈ s, F t i) = ∑ i ∈ s, avg T (fun t => F t i) := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem avg_le_one {T : Type} [Fintype T] [Nonempty T] {G : T → ℝ≥0∞} (h : ∀ t, G t ≤ 1) :
    avg T G ≤ 1 :=
  avg_le_of_le h

/-! ## Queries -/

theorem qmk_inj {n : ℕ} {u u' : BitVec n} (h : (⟨n, u⟩ : OptimalOTS.Query) = ⟨n, u'⟩) : u = u' := by
  cases h
  rfl

theorem qmk_ne {n : ℕ} {u u' : BitVec n} (h : u ≠ u') : (⟨n, u⟩ : OptimalOTS.Query) ≠ ⟨n, u'⟩ :=
  fun e => h (qmk_inj e)

theorem qmk_ne_len {n k : ℕ} {u : BitVec n} {u' : BitVec k} (h : n ≠ k) :
    (⟨n, u⟩ : OptimalOTS.Query) ≠ ⟨k, u'⟩ :=
  fun e => h (congrArg Sigma.fst e)

/-! ## Extending a cache by a hidden part -/

/-- `c` extended by the entries of `f` at the points where `c` is undefined. -/
def ext (c f : Cache) : Cache := fun q =>
  match c q with
  | some v => some v
  | none => f q

theorem ext_some {c f : Cache} {q : OptimalOTS.Query} {v : V} (h : c q = some v) :
    ext c f q = some v := by
  simp [ext, h]

theorem ext_none {c f : Cache} {q : OptimalOTS.Query} (h : c q = none) : ext c f q = f q := by
  simp [ext, h]

theorem ext_empty (f : Cache) : ext ∅ f = f := by
  funext q
  exact ext_none rfl

theorem ext_cacheQuery (c f : Cache) (q : OptimalOTS.Query) (a : V) :
    (ext c f).cacheQuery q a = ext (c.cacheQuery q a) f := by
  funext q'
  by_cases h : q' = q
  · subst h
    rw [QueryCache.cacheQuery_self]
    exact (ext_some (QueryCache.cacheQuery_self _ _ _)).symm
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    unfold ext
    rw [QueryCache.cacheQuery_of_ne _ _ h]

theorem ext_assoc (c f g : Cache) : ext (ext c f) g = ext c (ext f g) := by
  funext q
  unfold ext
  cases c q <;> simp

theorem cacheExtends_ext (c f : Cache) : CacheExtends c (ext c f) :=
  fun _ _ h => ext_some h

/-- The cache `d` has an entry at a point of `f`. -/
def Hits (d f : Cache) : Prop := ∃ q, d q ≠ none ∧ f q ≠ none

theorem Hits.mono {d d' f : Cache} (h : Hits d f) (he : CacheExtends d d') : Hits d' f := by
  obtain ⟨q, hd, hf⟩ := h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd
  exact ⟨q, by rw [he q v hv]; simp, hf⟩

theorem ext_of_not_hits {d f : Cache} (h : ¬ Hits d f) {q : OptimalOTS.Query}
    (hf : f q ≠ none) : ext d f q = f q := by
  apply ext_none
  by_contra hd
  exact h ⟨q, hd, hf⟩

/-- Identical until bad: running on `ext c f` is bounded by running on `c` alone, charging
one whenever the run touches a point of `f`. -/
theorem iub {α : Type} (f : Cache) (φ : α × Cache → ℝ≥0∞) (hφ : ∀ z, φ z ≤ 1)
    (oa : OracleComp OptimalOTS.Spec α) :
    ∀ c : Cache, Erun oa (ext c f) φ ≤
      Erun oa c (fun z => if Hits z.2 f then 1 else φ (z.1, ext z.2 f)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c
      rw [Erun_pure, Erun_pure]
      split_ifs
      · exact hφ _
      · exact le_rfl
  | query_bind t ou ih =>
      intro c
      cases t with
      | inl t =>
          rw [Erun_sample_bind, Erun_sample_bind]
          exact Ex_mono _ fun u => ih u c
      | inr q =>
          cases hc : c q with
          | some v =>
              rw [Erun_hash_bind_some q ou (ext c f) v (ext_some hc),
                Erun_hash_bind_some q ou c v hc]
              exact ih v c
          | none =>
              cases hf : f q with
              | some v =>
                  have hR : Erun (liftM (OptimalOTS.Spec.query (.inr q)) >>= ou) c
                      (fun z => if Hits z.2 f then 1 else φ (z.1, ext z.2 f)) = 1 := by
                    rw [Erun_hash_bind_none q ou c hc]
                    have h1 : ∀ a, Erun (ou a) (c.cacheQuery q a)
                        (fun z => if Hits z.2 f then 1 else φ (z.1, ext z.2 f)) = 1 := by
                      intro a
                      refine (Erun_congr_support _ _ fun z hz => ?_).trans
                        (Erun_one (ou a) (c.cacheQuery q a))
                      have hext := cacheExtends_of_mem_support (ou a) _ z.2 z.1 hz
                      have hh : Hits z.2 f :=
                        ⟨q, by rw [hext q a (QueryCache.cacheQuery_self _ _ _)]; simp,
                          by rw [hf]; simp⟩
                      simp [hh]
                    simp only [h1]
                    exact avg_const 1
                  rw [hR]
                  exact Erun_le_of_le _ _ hφ
              | none =>
                  rw [Erun_hash_bind_none q ou (ext c f) (by rw [ext_none hc]; exact hf),
                    Erun_hash_bind_none q ou c hc]
                  refine avg_mono fun a => ?_
                  rw [ext_cacheQuery]
                  exact ih a _

/-! ## Potentials -/

/-- `Φ` grows by at most `κ` per compression, in expectation over a fresh answer. -/
def Drift (Φ : Cache → ℝ≥0∞) (κ : ℝ≥0∞) : Prop :=
  ∀ (c : Cache) (q : OptimalOTS.Query), c q = none →
    avg V (fun a => Φ (c.cacheQuery q a)) ≤ Φ c + κ * (OptimalOTS.blockCost q.1 : ℝ≥0∞)

theorem Drift.add {Φ₁ Φ₂ : Cache → ℝ≥0∞} {κ₁ κ₂ : ℝ≥0∞} (h₁ : Drift Φ₁ κ₁) (h₂ : Drift Φ₂ κ₂) :
    Drift (fun c => Φ₁ c + Φ₂ c) (κ₁ + κ₂) := by
  intro c q hq
  rw [avg_add]
  calc avg V (fun a => Φ₁ (c.cacheQuery q a)) + avg V (fun a => Φ₂ (c.cacheQuery q a))
      ≤ (Φ₁ c + κ₁ * (OptimalOTS.blockCost q.1 : ℝ≥0∞)) +
          (Φ₂ c + κ₂ * (OptimalOTS.blockCost q.1 : ℝ≥0∞)) :=
        add_le_add (h₁ c q hq) (h₂ c q hq)
    _ = Φ₁ c + Φ₂ c + (κ₁ + κ₂) * (OptimalOTS.blockCost q.1 : ℝ≥0∞) := by ring

theorem Drift.const_mul {Φ : Cache → ℝ≥0∞} {κ : ℝ≥0∞} (w : ℝ≥0∞) (h : Drift Φ κ) :
    Drift (fun c => w * Φ c) (w * κ) := by
  intro c q hq
  rw [avg_const_mul]
  calc w * avg V (fun a => Φ (c.cacheQuery q a))
      ≤ w * (Φ c + κ * (OptimalOTS.blockCost q.1 : ℝ≥0∞)) := by
        gcongr
        exact h c q hq
    _ = w * Φ c + w * κ * (OptimalOTS.blockCost q.1 : ℝ≥0∞) := by ring

theorem Drift.const (x : ℝ≥0∞) : Drift (fun _ => x) 0 := by
  intro c q _
  rw [avg_const]
  simp

theorem Drift.mono {Φ : Cache → ℝ≥0∞} {κ κ' : ℝ≥0∞} (h : Drift Φ κ) (hle : κ ≤ κ') :
    Drift Φ κ' := fun c q hq => (h c q hq).trans (by gcongr)

/-- The potential lemma. `k` is a family of cost witnesses for what follows `oa`; `H` is any
functional bounded by the potential plus `κ` times the budget those witnesses leave. -/
theorem master {α β J : Type} [Nonempty J] (Φ : Cache → ℝ≥0∞) (κ : ℝ≥0∞) (hΦ : Drift Φ κ)
    (k : J → α → OracleComp OptimalOTS.Spec β) (H : α × Cache → ℝ≥0∞)
    (hH : ∀ x d (b' : ℕ), (∀ j, OptimalOTS.CostAtMost (k j x) b') → H (x, d) ≤ Φ d + κ * b')
    (oa : OracleComp OptimalOTS.Spec α) :
    ∀ (c : Cache) (b : ℕ), (∀ j, OptimalOTS.CostAtMost (oa >>= k j) b) →
      Erun oa c H ≤ Φ c + κ * b := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c b hc
      rw [Erun_pure]
      exact hH x c b fun j => by simpa using hc j
  | query_bind t ou ih =>
      intro c b hc
      have hc' : ∀ j, OptimalOTS.queryCost t ≤ b ∧
          ∀ u, OptimalOTS.CostAtMost (ou u >>= k j) (b - OptimalOTS.queryCost t) := by
        intro j
        have h := hc j
        rw [bind_assoc] at h
        unfold OptimalOTS.CostAtMost at h ⊢
        rw [isQueryBound_query_bind_iff] at h
        exact h
      obtain ⟨j₀⟩ := ‹Nonempty J›
      have hle := (hc' j₀).1
      have hrec : ∀ u c', Erun (ou u) c' H ≤
          Φ c' + κ * ((b - OptimalOTS.queryCost t : ℕ) : ℝ≥0∞) :=
        fun u c' => ih u c' _ fun j => (hc' j).2 u
      have hmono : κ * ((b - OptimalOTS.queryCost t : ℕ) : ℝ≥0∞) ≤ κ * (b : ℝ≥0∞) := by
        gcongr
        exact Nat.sub_le _ _
      cases t with
      | inl t =>
          rw [Erun_sample_bind]
          exact (Ex_le_of_le _ fun u => hrec u c).trans (by gcongr)
      | inr q =>
          cases hq : c q with
          | some v =>
              rw [Erun_hash_bind_some q ou c v hq]
              exact (hrec v c).trans (by gcongr)
          | none =>
              rw [Erun_hash_bind_none q ou c hq]
              calc avg V (fun a => Erun (ou a) (c.cacheQuery q a) H)
                  ≤ avg V (fun a => Φ (c.cacheQuery q a) +
                      κ * ((b - OptimalOTS.queryCost (.inr q) : ℕ) : ℝ≥0∞)) :=
                    avg_mono fun a => hrec a _
                _ = avg V (fun a => Φ (c.cacheQuery q a)) +
                      κ * ((b - OptimalOTS.queryCost (.inr q) : ℕ) : ℝ≥0∞) := avg_add_const _ _
                _ ≤ Φ c + κ * (OptimalOTS.blockCost q.1 : ℝ≥0∞) +
                      κ * ((b - OptimalOTS.queryCost (.inr q) : ℕ) : ℝ≥0∞) := by
                    gcongr
                    exact hΦ c q hq
                _ = Φ c + κ * (b : ℝ≥0∞) := by
                    rw [add_assoc, ← mul_add]
                    congr 2
                    have hq' : OptimalOTS.queryCost (.inr q) = OptimalOTS.blockCost q.1 := rfl
                    have : OptimalOTS.blockCost q.1 + (b - OptimalOTS.queryCost (.inr q)) = b := by
                      omega
                    exact_mod_cast this

/-- The potential lemma for a single run. -/
theorem master_run {α : Type} (Φ : Cache → ℝ≥0∞) (κ : ℝ≥0∞) (hΦ : Drift Φ κ)
    (oa : OracleComp OptimalOTS.Spec α) (c : Cache) (b : ℕ) (hc : OptimalOTS.CostAtMost oa b) :
    Erun oa c (fun z => Φ z.2) ≤ Φ c + κ * b :=
  master (J := Unit) Φ κ hΦ (fun _ x => pure x) _ (fun _ _ _ _ => le_self_add) oa c b
    fun _ => by simpa using hc

/-! ## Cost inversions -/

theorem costAtMost_of_bind {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (k : α → OracleComp OptimalOTS.Spec β) :
    ∀ b : ℕ, OptimalOTS.CostAtMost (oa >>= k) b → ∀ x ∈ support oa,
      OptimalOTS.CostAtMost (k x) b := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro b h x hx
      simp only [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      simpa using h
  | query_bind t ou ih =>
      intro b h x hx
      rw [bind_assoc] at h
      unfold OptimalOTS.CostAtMost at h
      rw [isQueryBound_query_bind_iff] at h
      rw [mem_support_bind_iff] at hx
      obtain ⟨u, _, hu⟩ := hx
      exact OptimalOTS.CostAtMost.mono (ih u _ (h.2 u) x hu) (Nat.sub_le _ _)

theorem costAtMost_of_bind_run {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (k : α → OracleComp OptimalOTS.Spec β) (b : ℕ) (h : OptimalOTS.CostAtMost (oa >>= k) b)
    (c : Cache) (z : α × Cache)
    (hz : z ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c)) :
    OptimalOTS.CostAtMost (k z.1) b :=
  costAtMost_of_bind oa k b h z.1 (mem_support_of_mem_support_run oa z.1 c z.2 hz)

/-- Splitting a bind, remembering the cost bound of the continuation. -/
theorem Erun_bind_guard {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (k : α → OracleComp OptimalOTS.Spec β) (c : Cache) (G : β × Cache → ℝ≥0∞) (b : ℕ)
    (h : OptimalOTS.CostAtMost (oa >>= k) b) :
    Erun (oa >>= k) c G =
      Erun oa c (fun z => if OptimalOTS.CostAtMost (k z.1) b then Erun (k z.1) z.2 G else 0) := by
  rw [Erun_bind]
  refine Erun_congr_support _ _ fun z hz => ?_
  rw [if_pos (costAtMost_of_bind_run oa k b h c z hz)]

/-! ## Supports of cached runs -/

theorem mem_support_run_bind {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (k : α → OracleComp OptimalOTS.Spec β) (c : Cache) (z : β × Cache) :
    z ∈ support ((simulateQ OptimalOTS.oracleImpl (oa >>= k)).run c) ↔
      ∃ y ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c),
        z ∈ support ((simulateQ OptimalOTS.oracleImpl (k y.1)).run y.2) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]

theorem mem_support_run_pure {α : Type} (x : α) (c : Cache) (z : α × Cache) :
    z ∈ support ((simulateQ OptimalOTS.oracleImpl (pure x : OracleComp OptimalOTS.Spec α)).run c) ↔
      z = (x, c) := by
  rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff]

/-- A hash query either reads the cache or adds one entry. -/
theorem mem_support_run_hash_bind {α : Type} {n : ℕ} (u : BitVec n)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (z : α × Cache)
    (h : z ∈ support ((simulateQ OptimalOTS.oracleImpl (OptimalOTS.hash u >>= k)).run c)) :
    ∃ a, (c ⟨n, u⟩ = some a ∧ z ∈ support ((simulateQ OptimalOTS.oracleImpl (k a)).run c)) ∨
      (c ⟨n, u⟩ = none ∧
        z ∈ support ((simulateQ OptimalOTS.oracleImpl (k a)).run (c.cacheQuery ⟨n, u⟩ a))) := by
  rw [hash_eq_query, run_query_bind, mem_support_bind_iff] at h
  obtain ⟨⟨a, c₁⟩, hq, hk⟩ := h
  have h₁ : (OptimalOTS.oracleImpl (.inr ⟨n, u⟩)).run c =
      (OptimalOTS.hashSpec.randomOracle ⟨n, u⟩).run c := rfl
  let a' : OptimalOTS.hashSpec.Range ⟨n, u⟩ := a
  replace hq : (a', c₁) ∈ support ((OptimalOTS.oracleImpl (.inr ⟨n, u⟩)).run c) := hq
  rw [h₁, randomOracle.run_eq] at hq
  cases hc : c ⟨n, u⟩ with
  | some v =>
      rw [hc] at hq
      replace hq : (a', c₁) ∈ support (pure (v, c) : ProbComp _) := hq
      simp only [mem_support_pure_iff, Prod.mk.injEq] at hq
      obtain ⟨ha, rfl⟩ := hq
      refine ⟨a, Or.inl ⟨?_, hk⟩⟩
      exact congrArg some ha.symm
  | none =>
      rw [hc] at hq
      replace hq : (a', c₁) ∈
          support (($ᵗ OptimalOTS.hashSpec.Range ⟨n, u⟩) >>= fun w =>
            pure (w, c.cacheQuery ⟨n, u⟩ w)) := hq
      rw [mem_support_bind_iff] at hq
      obtain ⟨w, _, hw⟩ := hq
      simp only [mem_support_pure_iff, Prod.mk.injEq] at hw
      obtain ⟨ha, rfl⟩ := hw
      refine ⟨a, Or.inr ⟨rfl, ?_⟩⟩
      have : a = w := ha
      subst this
      exact hk

/-- The weak form: the answer is in the cache the continuation starts from. -/
theorem mem_support_run_hash_bind' {α : Type} {n : ℕ} (u : BitVec n)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (z : α × Cache)
    (h : z ∈ support ((simulateQ OptimalOTS.oracleImpl (OptimalOTS.hash u >>= k)).run c)) :
    ∃ a c₁, CacheExtends c c₁ ∧ c₁ ⟨n, u⟩ = some a ∧
      z ∈ support ((simulateQ OptimalOTS.oracleImpl (k a)).run c₁) := by
  obtain ⟨a, ⟨hc, hz⟩ | ⟨hc, hz⟩⟩ := mem_support_run_hash_bind u k c z h
  · exact ⟨a, c, fun _ _ h => h, hc, hz⟩
  · refine ⟨a, c.cacheQuery ⟨n, u⟩ a, ?_, QueryCache.cacheQuery_self _ _ _, hz⟩
    intro q v hq
    by_cases hqq : q = ⟨n, u⟩
    · subst hqq
      rw [hc] at hq
      cases hq
    · rw [QueryCache.cacheQuery_of_ne _ _ hqq]
      exact hq

/-! ## Entry counts -/

/-- Number of `n`-bit entries `u ↦ b` of `c` satisfying `P u b`. -/
def cnt (n : ℕ) (P : BitVec n → V → Prop) (c : Cache) : ℕ :=
  (Finset.univ.filter fun u : BitVec n => ∃ b, c ⟨n, u⟩ = some b ∧ P u b).card

theorem cnt_mono {n : ℕ} {P P' : BitVec n → V → Prop} (c : Cache) (h : ∀ u b, P u b → P' u b) :
    cnt n P c ≤ cnt n P' c :=
  Finset.card_le_card fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨b, hb, hP⟩ := hu
    exact ⟨b, hb, h u b hP⟩

theorem cnt_congr {n : ℕ} {P : BitVec n → V → Prop} {c c' : Cache}
    (h : ∀ u : BitVec n, c ⟨n, u⟩ = c' ⟨n, u⟩) : cnt n P c = cnt n P c' := by
  unfold cnt
  simp only [h]

theorem cnt_cacheQuery_ne {n k : ℕ} {P : BitVec n → V → Prop} (c : Cache) (u : BitVec k) (a : V)
    (h : k ≠ n) : cnt n P (c.cacheQuery ⟨k, u⟩ a) = cnt n P c :=
  cnt_congr fun _ => QueryCache.cacheQuery_of_ne _ _ (qmk_ne_len (Ne.symm h))

theorem cnt_cacheQuery_le {n : ℕ} {P : BitVec n → V → Prop} (c : Cache) (u : BitVec n) (a : V) :
    cnt n P (c.cacheQuery ⟨n, u⟩ a) ≤ cnt n P c + (if P u a then 1 else 0) := by
  unfold cnt
  calc (Finset.univ.filter fun u' : BitVec n =>
          ∃ b, c.cacheQuery ⟨n, u⟩ a ⟨n, u'⟩ = some b ∧ P u' b).card
      ≤ ((Finset.univ.filter fun u' : BitVec n => ∃ b, c ⟨n, u'⟩ = some b ∧ P u' b) ∪
          (if P u a then {u} else ∅)).card := by
        refine Finset.card_le_card fun u' hu' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu' ⊢
        obtain ⟨b, hb, hP⟩ := hu'
        by_cases hu : u' = u
        · subst hu
          rw [QueryCache.cacheQuery_self] at hb
          cases hb
          right
          simp [hP]
        · rw [QueryCache.cacheQuery_of_ne _ _ (qmk_ne hu)] at hb
          exact Or.inl ⟨b, hb, hP⟩
    _ ≤ _ := (Finset.card_union_le _ _).trans (by split_ifs <;> simp)

theorem cnt_cacheQuery_excl {n : ℕ} {P : BitVec n → V → Prop} (c : Cache) (u : BitVec n) (a : V) :
    cnt n (fun u' b => u' ≠ u ∧ P u' b) (c.cacheQuery ⟨n, u⟩ a) ≤ cnt n P c := by
  refine Finset.card_le_card fun u' hu' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
  obtain ⟨b, hb, hne, hP⟩ := hu'
  rw [QueryCache.cacheQuery_of_ne _ _ (qmk_ne hne)] at hb
  exact ⟨b, hb, hP⟩

theorem cnt_ext_le {n : ℕ} {P : BitVec n → V → Prop} (c f : Cache) :
    cnt n P (ext c f) ≤ cnt n P c + cnt n P f := by
  unfold cnt
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
  obtain ⟨b, hb, hP⟩ := hu
  cases hc : c ⟨n, u⟩ with
  | some v =>
      rw [ext_some hc] at hb
      exact Or.inl ⟨b, hb, hP⟩
  | none =>
      rw [ext_none hc] at hb
      exact Or.inr ⟨b, hb, hP⟩

theorem cnt_pos {n : ℕ} {P : BitVec n → V → Prop} {c : Cache} {u : BitVec n} {b : V}
    (h : c ⟨n, u⟩ = some b) (hP : P u b) : 1 ≤ cnt n P c :=
  Finset.card_pos.mpr ⟨u, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, h, hP⟩⟩

theorem cnt_eq_zero {n : ℕ} {P : BitVec n → V → Prop} {c : Cache}
    (h : ∀ u b, c ⟨n, u⟩ = some b → ¬ P u b) : cnt n P c = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨b, hb, hP⟩
  exact h u b hb hP

/-- A count grows by the probability that a fresh entry satisfies the predicate. -/
theorem drift_cnt {n : ℕ} (P : BitVec n → V → Prop) (p κ : ℝ≥0∞)
    (hp : ∀ u, avg V (fun a => if P u a then 1 else 0) ≤ p)
    (hκ : p ≤ κ * (OptimalOTS.blockCost n : ℝ≥0∞)) :
    Drift (fun c => (cnt n P c : ℝ≥0∞)) κ := by
  rintro c ⟨k, u⟩ -
  by_cases hk : k = n
  · subst hk
    calc avg V (fun a => ((cnt k P (c.cacheQuery ⟨k, u⟩ a) : ℕ) : ℝ≥0∞))
        ≤ avg V (fun a => (cnt k P c : ℝ≥0∞) + (if P u a then 1 else 0)) :=
          avg_mono fun a => by
            have h := cnt_cacheQuery_le (P := P) c u a
            calc ((cnt k P (c.cacheQuery ⟨k, u⟩ a) : ℕ) : ℝ≥0∞)
                ≤ ((cnt k P c + (if P u a then 1 else 0) : ℕ) : ℝ≥0∞) := by exact_mod_cast h
              _ = (cnt k P c : ℝ≥0∞) + (if P u a then 1 else 0) := by split_ifs <;> simp
      _ = (cnt k P c : ℝ≥0∞) + avg V (fun a => if P u a then 1 else 0) := avg_const_add _ _
      _ ≤ (cnt k P c : ℝ≥0∞) + κ * (OptimalOTS.blockCost k : ℝ≥0∞) := by
          gcongr
          exact (hp u).trans hκ
  · simp only [cnt_cacheQuery_ne c u _ hk]
    rw [avg_const]
    exact le_self_add

theorem cnt_eq_sum {n : ℕ} (P : BitVec n → V → Prop) (c : Cache) :
    (cnt n P c : ℝ≥0∞) = ∑ u : BitVec n,
      (match c ⟨n, u⟩ with
        | some b => if P u b then (1 : ℝ≥0∞) else 0
        | none => 0) := by
  unfold cnt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases c ⟨n, u⟩ <;> simp

/-- Averaging a count over a parameter of the predicate. -/
theorem avg_cnt_le {T : Type} [Fintype T] {n : ℕ} (P : T → BitVec n → V → Prop)
    (Q : BitVec n → V → Prop) (p : ℝ≥0∞) (c : Cache)
    (h : ∀ u b, avg T (fun t => if P t u b then 1 else 0) ≤ if Q u b then p else 0) :
    avg T (fun t => (cnt n (P t) c : ℝ≥0∞)) ≤ (cnt n Q c : ℝ≥0∞) * p := by
  simp only [cnt_eq_sum]
  rw [avg_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  cases c ⟨n, u⟩ with
  | none => simp [avg_zero]
  | some b =>
      refine (h u b).trans ?_
      by_cases hQ : Q u b <;> simp [hQ]

/-- The probability that a uniform point lands in the cache. -/
theorem avg_lands {T : Type} [Fintype T] {n : ℕ} (Y : T → BitVec n)
    (hY : ∀ F : BitVec n → ℝ≥0∞, avg T (fun t => F (Y t)) = avg (BitVec n) F) (c : Cache) :
    avg T (fun t => if c ⟨n, Y t⟩ ≠ none then 1 else 0) =
      (cnt n (fun _ _ => True) c : ℝ≥0∞) / (Fintype.card (BitVec n) : ℝ≥0∞) := by
  refine (hY (fun y => if c ⟨n, y⟩ ≠ none then 1 else 0)).trans ?_
  unfold avg
  rw [cnt_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  cases hc : c ⟨n, u⟩ <;> simp [hc]

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (Equiv.mk (fun x : BitVec n => x.toFin) (fun x => BitVec.ofFin x)
    (fun _ => rfl) (fun _ => rfl)), Fintype.card_fin]

/-! ## Caches given by a relation -/

/-- The cache holding `q ↦ v` whenever `S q v`. -/
def cacheOf (S : OptimalOTS.Query → V → Prop) : Cache := fun q =>
  if h : ∃ v, S q v then some (Classical.choose h) else none

theorem cacheOf_some {S : OptimalOTS.Query → V → Prop} {q : OptimalOTS.Query} {v : V}
    (h : cacheOf S q = some v) : S q v := by
  unfold cacheOf at h
  split_ifs at h with hex
  cases h
  exact Classical.choose_spec hex

theorem cacheOf_eq_some {S : OptimalOTS.Query → V → Prop} {q : OptimalOTS.Query} {v : V}
    (hS : S q v) (hf : ∀ v', S q v' → v' = v) : cacheOf S q = some v := by
  unfold cacheOf
  rw [dif_pos ⟨v, hS⟩]
  exact congrArg some (hf _ (Classical.choose_spec _))

theorem cacheOf_ne_none {S : OptimalOTS.Query → V → Prop} {q : OptimalOTS.Query} :
    cacheOf S q ≠ none ↔ ∃ v, S q v := by
  unfold cacheOf
  split_ifs with h <;> simp [h]

theorem cacheOf_eq_none {S : OptimalOTS.Query → V → Prop} {q : OptimalOTS.Query}
    (h : ∀ v, ¬ S q v) : cacheOf S q = none := by
  unfold cacheOf
  rw [dif_neg]
  rintro ⟨v, hv⟩
  exact h v hv

/-! ## Deterministic cached runs -/

/-- From cache `c`, `oa` returns `x` and leaves the cache alone. -/
def RunsTo {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache) (x : α) : Prop :=
  ∀ (β : Type) (K : α → OracleComp OptimalOTS.Spec β) (G : β × Cache → ℝ≥0∞),
    Erun (oa >>= K) c G = Erun (K x) c G

theorem runsTo_pure {α : Type} (x : α) (c : Cache) :
    RunsTo (pure x : OracleComp OptimalOTS.Spec α) c x := fun _ K G => by rw [pure_bind]

theorem runsTo_bind {α β : Type} {oa : OracleComp OptimalOTS.Spec α}
    {f : α → OracleComp OptimalOTS.Spec β} {c : Cache} {x : α} {y : β}
    (h₁ : RunsTo oa c x) (h₂ : RunsTo (f x) c y) : RunsTo (oa >>= f) c y := fun γ K G => by
  rw [bind_assoc, h₁, h₂]

theorem runsTo_hash {n : ℕ} (u : BitVec n) (c : Cache) (v : V) (h : c ⟨n, u⟩ = some v) :
    RunsTo (OptimalOTS.hash u) c v := fun _ K G => Erun_hash_some u K c v h G

/-- A hash step, charging one when the query is not fresh. -/
theorem Erun_hash_le {α : Type} {n : ℕ} (u : BitVec n)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (G : α × Cache → ℝ≥0∞)
    (hG : ∀ z, G z ≤ 1) :
    Erun (OptimalOTS.hash u >>= k) c G ≤
      avg V (fun a => if c ⟨n, u⟩ = none then Erun (k a) (c.cacheQuery ⟨n, u⟩ a) G else 1) := by
  by_cases hc : c ⟨n, u⟩ = none
  · rw [Erun_hash_none u k c hc]
    simp [hc]
  · simp only [hc, if_false]
    rw [avg_const]
    exact Erun_le_of_le _ _ hG

end Submissions.UpperRiscvHint
