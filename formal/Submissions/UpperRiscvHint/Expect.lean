import Submissions.UpperRiscvHint.Cache

/-!
# Expectations of cached runs

`Ex p G` is the expectation of `G` on the output of a `ProbComp`; `Erun oa c G` is the expectation
of `G` on the output and final cache of `oa` run under the lazily sampled oracle from cache `c`.
The structural rules below are all the security proof uses about the simulation.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators

noncomputable section

namespace Submissions.UpperRiscvHint

/-- The query cache of the random oracle. -/
abbrev Cache := OptimalOTS.hashSpec.QueryCache

/-- Oracle answers. -/
abbrev V := BitVec OptimalOTS.hashBits

/-! ## Finite averages -/

/-- Uniform average over a finite type. -/
def avg (T : Type) [Fintype T] (G : T → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ t, G t) / (Fintype.card T : ℝ≥0∞)

theorem avg_mono {T : Type} [Fintype T] {G G' : T → ℝ≥0∞} (h : ∀ t, G t ≤ G' t) :
    avg T G ≤ avg T G' := by
  unfold avg
  gcongr
  exact h _

theorem card_ne_zero' (T : Type) [Fintype T] [Nonempty T] : (Fintype.card T : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem card_ne_top' (T : Type) [Fintype T] : (Fintype.card T : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.natCast_ne_top _

theorem avg_const {T : Type} [Fintype T] [Nonempty T] (c : ℝ≥0∞) : avg T (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right (card_ne_zero' T) (card_ne_top' T)

theorem avg_le_of_le {T : Type} [Fintype T] [Nonempty T] {G : T → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ t, G t ≤ c) : avg T G ≤ c :=
  (avg_mono h).trans (avg_const c).le

theorem avg_add {T : Type} [Fintype T] (G G' : T → ℝ≥0∞) :
    avg T (fun t => G t + G' t) = avg T G + avg T G' := by
  unfold avg
  rw [Finset.sum_add_distrib, ENNReal.add_div]

theorem avg_add_const {T : Type} [Fintype T] [Nonempty T] (G : T → ℝ≥0∞) (c : ℝ≥0∞) :
    avg T (fun t => G t + c) = avg T G + c := by
  rw [avg_add, avg_const]

theorem avg_const_add {T : Type} [Fintype T] [Nonempty T] (G : T → ℝ≥0∞) (c : ℝ≥0∞) :
    avg T (fun t => c + G t) = c + avg T G := by
  rw [avg_add, avg_const]

theorem avg_mul_const {T : Type} [Fintype T] (G : T → ℝ≥0∞) (c : ℝ≥0∞) :
    avg T (fun t => G t * c) = avg T G * c := by
  unfold avg
  rw [← Finset.sum_mul, ENNReal.mul_div_right_comm]

theorem avg_const_mul {T : Type} [Fintype T] (G : T → ℝ≥0∞) (c : ℝ≥0∞) :
    avg T (fun t => c * G t) = c * avg T G := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_comm {S T : Type} [Fintype S] [Fintype T] (G : S → T → ℝ≥0∞) :
    avg S (fun s => avg T (fun t => G s t)) = avg T (fun t => avg S (fun s => G s t)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

/-- An average of indicators is a cardinality ratio. -/
theorem avg_indicator {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
    avg T (fun t => if p t then 1 else 0) =
      ((Finset.univ.filter p).card : ℝ≥0∞) / (Fintype.card T : ℝ≥0∞) := by
  unfold avg
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Reindexing an average along an equivalence. -/
theorem avg_equiv {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T) (G : T → ℝ≥0∞) :
    avg S (fun s => G (e s)) = avg T G := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e G]

/-- An average over a product is an iterated average. -/
theorem avg_prod {S T : Type} [Fintype S] [Fintype T] (G : S × T → ℝ≥0∞) :
    avg (S × T) G = avg S (fun s => avg T (fun t => G (s, t))) := by
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr (card_ne_top' T)) (Or.inl (card_ne_top' S))]
  rw [mul_assoc, mul_comm (Fintype.card S : ℝ≥0∞)⁻¹]

/-! ## Expectations of probabilistic computations -/

/-- Expectation of `G` on the output of `p`. -/
def Ex {β : Type} (p : ProbComp β) (G : β → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr[= z | p] * G z

theorem Ex_pure {β : Type} (z : β) (G : β → ℝ≥0∞) : Ex (pure z : ProbComp β) G = G z := by
  unfold Ex
  rw [tsum_eq_single z]
  · rw [probOutput_pure_self, one_mul]
  · intro b hb
    rw [probOutput_eq_zero_of_not_mem_support (by simpa using hb), zero_mul]

theorem Ex_bind {α β : Type} (p : ProbComp α) (f : α → ProbComp β) (G : β → ℝ≥0∞) :
    Ex (p >>= f) G = Ex p (fun x => Ex (f x) G) := by
  unfold Ex
  simp only [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

theorem Ex_map {α β : Type} (p : ProbComp α) (f : α → β) (G : β → ℝ≥0∞) :
    Ex (f <$> p) G = Ex p (fun x => G (f x)) := by
  rw [map_eq_bind_pure_comp, Ex_bind]
  simp only [Function.comp, Ex_pure]

theorem Ex_mono {β : Type} (p : ProbComp β) {G G' : β → ℝ≥0∞} (h : ∀ z, G z ≤ G' z) :
    Ex p G ≤ Ex p G' :=
  ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl (h z)

theorem Ex_mono_support {β : Type} (p : ProbComp β) {G G' : β → ℝ≥0∞}
    (h : ∀ z ∈ support p, G z ≤ G' z) : Ex p G ≤ Ex p G' := by
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support p
  · exact mul_le_mul' le_rfl (h z hz)
  · rw [probOutput_eq_zero_of_not_mem_support hz, zero_mul, zero_mul]

theorem Ex_congr_support {β : Type} (p : ProbComp β) {G G' : β → ℝ≥0∞}
    (h : ∀ z ∈ support p, G z = G' z) : Ex p G = Ex p G' :=
  le_antisymm (Ex_mono_support p fun z hz => (h z hz).le)
    (Ex_mono_support p fun z hz => (h z hz).ge)

theorem Ex_const_le {β : Type} (p : ProbComp β) (c : ℝ≥0∞) : Ex p (fun _ => c) ≤ c := by
  unfold Ex
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left zero_le tsum_probOutput_le_one

theorem Ex_le_of_le {β : Type} (p : ProbComp β) {G : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z, G z ≤ c) :
    Ex p G ≤ c :=
  (Ex_mono p h).trans (Ex_const_le p c)

theorem Ex_le_of_le_support {β : Type} (p : ProbComp β) {G : β → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ z ∈ support p, G z ≤ c) : Ex p G ≤ c :=
  (Ex_mono_support p h).trans (Ex_const_le p c)

theorem Ex_add {β : Type} (p : ProbComp β) (G G' : β → ℝ≥0∞) :
    Ex p (fun z => G z + G' z) = Ex p G + Ex p G' := by
  unfold Ex
  simp only [mul_add]
  exact ENNReal.tsum_add

theorem Ex_add_const_le {β : Type} (p : ProbComp β) (G : β → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex p (fun z => G z + c) ≤ Ex p G + c := by
  rw [Ex_add]
  gcongr
  exact Ex_const_le p c

theorem Ex_mul_const {β : Type} (p : ProbComp β) (G : β → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex p (fun z => G z * c) = Ex p G * c := by
  unfold Ex
  simp only [← mul_assoc, ENNReal.tsum_mul_right]

/-- Averaging a parameter commutes with the expectation of a fixed computation. -/
theorem Ex_avg {β T : Type} [Fintype T] (p : ProbComp β) (G : T → β → ℝ≥0∞) :
    Ex p (fun z => avg T (fun t => G t z)) = avg T (fun t => Ex p (G t)) := by
  unfold Ex avg
  simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right, Finset.mul_sum]
  congr 1
  exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).trans rfl

/-- The expectation of a uniform sample is the average. -/
theorem Ex_uniform (T : Type) [SampleableType T] [Fintype T] (G : T → ℝ≥0∞) :
    Ex ($ᵗ T : ProbComp T) G = avg T G := by
  unfold Ex avg
  simp only [probOutput_uniformSample]
  rw [tsum_fintype, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-! ## Expectations of cached runs -/

/-- Expectation of `G` on the output and final cache of `oa` run from cache `c`. -/
def Erun {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    (G : α × Cache → ℝ≥0∞) : ℝ≥0∞ :=
  Ex ((simulateQ OptimalOTS.oracleImpl oa).run c) G

theorem Erun_pure {α : Type} (x : α) (c : Cache) (G : α × Cache → ℝ≥0∞) :
    Erun (pure x) c G = G (x, c) := by
  unfold Erun
  rw [simulateQ_pure, StateT.run_pure, Ex_pure]

theorem Erun_bind {α β : Type} (oa : OracleComp OptimalOTS.Spec α)
    (f : α → OracleComp OptimalOTS.Spec β) (c : Cache) (G : β × Cache → ℝ≥0∞) :
    Erun (oa >>= f) c G = Erun oa c (fun p => Erun (f p.1) p.2 G) := by
  unfold Erun
  rw [simulateQ_bind, StateT.run_bind, Ex_bind]

theorem Erun_map {α β : Type} (oa : OracleComp OptimalOTS.Spec α) (f : α → β) (c : Cache)
    (G : β × Cache → ℝ≥0∞) :
    Erun (f <$> oa) c G = Erun oa c (fun p => G (f p.1, p.2)) := by
  rw [map_eq_bind_pure_comp, Erun_bind]
  simp only [Function.comp, Erun_pure]

theorem Erun_mono {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    {G G' : α × Cache → ℝ≥0∞} (h : ∀ z, G z ≤ G' z) : Erun oa c G ≤ Erun oa c G' :=
  Ex_mono _ h

theorem Erun_mono_support {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    {G G' : α × Cache → ℝ≥0∞}
    (h : ∀ z ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c), G z ≤ G' z) :
    Erun oa c G ≤ Erun oa c G' :=
  Ex_mono_support _ h

theorem Erun_le_of_le {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    {G : α × Cache → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ z, G z ≤ b) : Erun oa c G ≤ b :=
  Ex_le_of_le _ h

theorem Erun_le_of_le_support {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    {G : α × Cache → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ z ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c), G z ≤ b) :
    Erun oa c G ≤ b :=
  Ex_le_of_le_support _ h

theorem Erun_add {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    (G G' : α × Cache → ℝ≥0∞) :
    Erun oa c (fun z => G z + G' z) = Erun oa c G + Erun oa c G' :=
  Ex_add _ G G'

theorem Erun_add_const_le {α : Type} (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    (G : α × Cache → ℝ≥0∞) (b : ℝ≥0∞) :
    Erun oa c (fun z => G z + b) ≤ Erun oa c G + b :=
  Ex_add_const_le _ G b

theorem Erun_avg {α T : Type} [Fintype T] (oa : OracleComp OptimalOTS.Spec α) (c : Cache)
    (G : T → α × Cache → ℝ≥0∞) :
    Erun oa c (fun z => avg T (fun t => G t z)) = avg T (fun t => Erun oa c (G t)) :=
  Ex_avg _ G

/-- The run of a query followed by a continuation. -/
theorem run_query_bind {α : Type} (t : OptimalOTS.Spec.Domain)
    (k : OptimalOTS.Spec.Range t → OracleComp OptimalOTS.Spec α) (c : Cache) :
    (simulateQ OptimalOTS.oracleImpl (liftM (OptimalOTS.Spec.query t) >>= k)).run c =
      (OptimalOTS.oracleImpl t).run c >>= fun p =>
        (simulateQ OptimalOTS.oracleImpl (k p.1)).run p.2 := by
  rw [simulateQ_query_bind, StateT.run_bind]
  rfl

/-- A sampling query leaves the cache alone. -/
theorem Erun_sample_bind {α : Type} (t : ℕ)
    (k : OptimalOTS.Spec.Range (.inl t) → OracleComp OptimalOTS.Spec α) (c : Cache)
    (G : α × Cache → ℝ≥0∞) :
    Erun (liftM (OptimalOTS.Spec.query (.inl t)) >>= k) c G =
      Ex (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t)
        (fun u => Erun (k u) c G) := by
  unfold Erun
  rw [run_query_bind]
  have h₁ : (OptimalOTS.oracleImpl (.inl t)).run c =
      (fun x => (x, c)) <$> (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t) := rfl
  rw [h₁, Ex_bind, Ex_map]

/-- A cached hash query returns the cached answer. -/
theorem Erun_hash_bind_some {α : Type} (q : OptimalOTS.Query)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (v : V) (hc : c q = some v)
    (G : α × Cache → ℝ≥0∞) :
    Erun (liftM (OptimalOTS.Spec.query (.inr q)) >>= k) c G = Erun (k v) c G := by
  unfold Erun
  rw [run_query_bind]
  have h₁ : (OptimalOTS.oracleImpl (.inr q)).run c =
      (OptimalOTS.hashSpec.randomOracle q).run c := rfl
  rw [h₁, randomOracle.run_eq, hc]
  show Ex ((pure (v, c) : ProbComp _) >>= _) G = _
  rw [pure_bind]

/-- A fresh hash query samples a uniform answer and caches it. -/
theorem Erun_hash_bind_none {α : Type} (q : OptimalOTS.Query)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (hc : c q = none)
    (G : α × Cache → ℝ≥0∞) :
    Erun (liftM (OptimalOTS.Spec.query (.inr q)) >>= k) c G =
      avg V (fun u => Erun (k u) (c.cacheQuery q u) G) := by
  unfold Erun
  rw [run_query_bind]
  have h₁ : (OptimalOTS.oracleImpl (.inr q)).run c =
      (OptimalOTS.hashSpec.randomOracle q).run c := rfl
  rw [h₁, randomOracle.run_eq, hc]
  show Ex ((($ᵗ V : ProbComp V) >>= fun u => pure (u, c.cacheQuery q u)) >>= _) G = _
  rw [bind_assoc, Ex_bind, Ex_uniform]
  simp only [pure_bind]

/-- `hash u` as a query. -/
theorem hash_eq_query {k : ℕ} (u : BitVec k) :
    OptimalOTS.hash u = liftM (OptimalOTS.Spec.query (.inr ⟨k, u⟩)) := rfl

theorem Erun_hash_some {α : Type} {n : ℕ} (u : BitVec n)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (v : V) (hc : c ⟨n, u⟩ = some v)
    (G : α × Cache → ℝ≥0∞) :
    Erun (OptimalOTS.hash u >>= k) c G = Erun (k v) c G :=
  Erun_hash_bind_some ⟨n, u⟩ k c v hc G

theorem Erun_hash_none {α : Type} {n : ℕ} (u : BitVec n)
    (k : V → OracleComp OptimalOTS.Spec α) (c : Cache) (hc : c ⟨n, u⟩ = none)
    (G : α × Cache → ℝ≥0∞) :
    Erun (OptimalOTS.hash u >>= k) c G =
      avg V (fun a => Erun (k a) (c.cacheQuery ⟨n, u⟩ a) G) :=
  Erun_hash_bind_none ⟨n, u⟩ k c hc G

/-- Uniform sampling of a bit string leaves the cache alone. -/
theorem run_sampleBits (n : ℕ) (c : Cache) :
    (simulateQ OptimalOTS.oracleImpl (OptimalOTS.sampleBits n)).run c =
      (fun r => (r, c)) <$> ($ᵗ BitVec n : ProbComp _) := by
  unfold OptimalOTS.sampleBits
  induction ($ᵗ BitVec n : ProbComp (BitVec n)) using OracleComp.inductionOn with
  | pure x => simp [StateT.run_pure]
  | query_bind t k ih =>
      change (simulateQ OptimalOTS.oracleImpl
        (OptimalOTS.Spec.query (.inl t) >>= fun u => liftM (k u))).run c = _
      rw [run_query_bind]
      have h₁ : (OptimalOTS.oracleImpl (.inl t)).run c =
          (fun x => (x, c)) <$> (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t) := rfl
      rw [h₁, map_bind]
      simp only [bind_map_left]
      exact bind_congr fun u => ih u

theorem Erun_sampleBits_bind {α : Type} (n : ℕ)
    (k : BitVec n → OracleComp OptimalOTS.Spec α) (c : Cache) (G : α × Cache → ℝ≥0∞) :
    Erun (OptimalOTS.sampleBits n >>= k) c G = avg (BitVec n) (fun r => Erun (k r) c G) := by
  rw [Erun_bind]
  unfold Erun
  rw [run_sampleBits, Ex_map, Ex_uniform]

/-- The winning probability of a Boolean experiment as an expectation. -/
theorem probTrue_eq_Erun (oa : OracleComp OptimalOTS.Spec Bool) :
    OptimalOTS.probTrue oa = Erun oa ∅ (fun z => if z.1 then 1 else 0) := by
  unfold OptimalOTS.probTrue Erun
  rw [StateT.run'_eq, probOutput_map_eq_tsum]
  unfold Ex
  refine tsum_congr fun z => ?_
  rcases z with ⟨b, c⟩
  cases b
  · have h0 : Pr[= true | (pure false : ProbComp Bool)] = 0 :=
      probOutput_eq_zero_of_not_mem_support (by simp)
    show _ * Pr[= true | (pure false : ProbComp Bool)] = _
    rw [h0]
    simp
  · show _ * Pr[= true | (pure true : ProbComp Bool)] = _
    rw [probOutput_pure_self]
    simp

/-- The final cache of a run extends the initial one. -/
theorem cacheExtends_of_mem_support {α : Type} (oa : OracleComp OptimalOTS.Spec α)
    (c c' : Cache) (a : α)
    (h : (a, c') ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c)) :
    CacheExtends c c' :=
  (mem_support_simulateQ_oracleImpl oa c c' a h).1

/-- Every output of a cached run is an output of the computation. -/
theorem mem_support_of_mem_support_run {α : Type} (oa : OracleComp OptimalOTS.Spec α) (a : α)
    (c₀ c : Cache) (h : (a, c) ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c₀)) :
    a ∈ support oa := by
  refine support_simulateQ_run'_subset OptimalOTS.oracleImpl oa c₀ ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨(a, c), h, rfl⟩

end Submissions.UpperRiscvHint
