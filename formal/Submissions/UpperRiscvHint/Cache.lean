import OptimalOTS.Model

open OracleSpec OracleComp ENNReal

noncomputable section

namespace Submissions.UpperRiscvHint

/-- Cache `c₂` extends `c₁` if every entry in `c₁` is preserved in `c₂`. -/
def CacheExtends (c₁ c₂ : OptimalOTS.hashSpec.QueryCache) : Prop :=
  ∀ q v, c₁ q = some v → c₂ q = some v

/-- Total oracle `O` is consistent with cache `c`. -/
def OracleConsistent (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (c : OptimalOTS.hashSpec.QueryCache) : Prop :=
  ∀ q v, c q = some v → O q = v

/-- Fixed-oracle implementation: uniform sampling stays uniform, hash queries return `O q`. -/
def fixedOracleImpl (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) :
    QueryImpl OptimalOTS.Spec ProbComp :=
  (HasQuery.toQueryImpl : QueryImpl unifSpec ProbComp) +
    (fun q => (pure (O q) : ProbComp _))

/-- Pure nondeterministic evaluation of an `OracleComp Spec α` under a fixed total hash oracle `O`. -/
def evalWithOracle {α : Type} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (oa : OracleComp OptimalOTS.Spec α) : Set α :=
  support (simulateQ (fixedOracleImpl O) oa)

theorem evalWithOracle_pure {α : Type} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) (x : α) :
    evalWithOracle O (pure x) = {x} := by
  simp [evalWithOracle]

theorem evalWithOracle_bind {α β : Type} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (oa : OracleComp OptimalOTS.Spec α) (f : α → OracleComp OptimalOTS.Spec β) (b : β) :
    b ∈ evalWithOracle O (oa >>= f) ↔ ∃ a ∈ evalWithOracle O oa, b ∈ evalWithOracle O (f a) := by
  simp [evalWithOracle]

theorem evalWithOracle_hash {k : ℕ} (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits)
    (u : BitVec k) :
    evalWithOracle O (OptimalOTS.hash u) = {O ⟨k, u⟩} := by
  show support (simulateQ (fixedOracleImpl O) (OptimalOTS.Spec.query (.inr ⟨k, u⟩))) = {O ⟨k, u⟩}
  rw [simulateQ_query]
  show support (pure (O ⟨k, u⟩) : ProbComp _) = {O ⟨k, u⟩}
  simp

theorem evalWithOracle_sampleBits (O : OptimalOTS.Query → BitVec OptimalOTS.hashBits) (n : ℕ) :
    evalWithOracle O (OptimalOTS.sampleBits n) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  unfold evalWithOracle OptimalOTS.sampleBits
  have : simulateQ (fixedOracleImpl O) (liftM ($ᵗ BitVec n : ProbComp (BitVec n))) =
      ($ᵗ BitVec n : ProbComp (BitVec n)) := by
    induction ($ᵗ BitVec n : ProbComp (BitVec n)) using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
        change simulateQ (fixedOracleImpl O) (OptimalOTS.Spec.query (.inl t) >>= fun u => liftM (k u)) = _
        rw [simulateQ_bind, simulateQ_query]
        show (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t >>=
            fun u => simulateQ (fixedOracleImpl O) (liftM (k u))) = _
        exact bind_congr fun u => ih u
  rw [this]
  exact mem_support_uniformSample _

/-- `probTrue oa = 0` iff `true` is not in the support of the cached simulation. -/
theorem probTrue_eq_zero_iff (oa : OracleComp OptimalOTS.Spec Bool) :
    OptimalOTS.probTrue oa = 0 ↔
      true ∉ support ((simulateQ OptimalOTS.oracleImpl oa).run' ∅) :=
  probOutput_eq_zero_iff _ _

/-- Master Cache Lemma: any `(a, c')` in the support of `simulateQ oracleImpl oa` starting from `c`
    extends `c`, and for any total oracle `O` consistent with `c'`, `a ∈ evalWithOracle O oa`. -/
theorem mem_support_simulateQ_oracleImpl {α : Type} (oa : OracleComp OptimalOTS.Spec α) :
    ∀ (c c' : OptimalOTS.hashSpec.QueryCache) (a : α),
      (a, c') ∈ support ((simulateQ OptimalOTS.oracleImpl oa).run c) →
      CacheExtends c c' ∧
        ∀ O, OracleConsistent O c' → a ∈ evalWithOracle O oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro c c' a h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun _ _ h => h, fun _ _ => by simp [evalWithOracle]⟩
  | query_bind t k ih =>
      intro c c' a h
      rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at h
      rcases h with ⟨⟨u, c₁⟩, hq, hk⟩
      have ⟨hext₂, heval₂⟩ := ih u c₁ c' a hk
      cases t with
      | inl t =>
          have h₁ : (OptimalOTS.oracleImpl (.inl t)).run c =
              (fun x => (x, c)) <$>
                (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) t) := rfl
          replace hq : (u, c₁) ∈ support ((OptimalOTS.oracleImpl (.inl t)).run c) := hq
          rw [h₁, support_map] at hq
          rcases hq with ⟨x, hx, hxe⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxe
          refine ⟨hext₂, fun O hO => ?_⟩
          rw [evalWithOracle_bind]
          refine ⟨x, ?_, heval₂ O hO⟩
          show x ∈ support (simulateQ (fixedOracleImpl O) (OptimalOTS.Spec.query (.inl t)))
          rw [simulateQ_query]
          exact hx
      | inr q =>
          let u' : OptimalOTS.hashSpec.Range q := u
          have h₁ : (OptimalOTS.oracleImpl (.inr q)).run c =
              (OptimalOTS.hashSpec.randomOracle q).run c := rfl
          replace hq : (u', c₁) ∈ support ((OptimalOTS.oracleImpl (.inr q)).run c) := hq
          rw [h₁, randomOracle.run_eq] at hq
          cases hc : c q with
          | some v =>
              rw [hc] at hq
              replace hq : (u', c₁) ∈ support (pure (v, c) : ProbComp _) := hq
              simp only [mem_support_pure_iff, Prod.mk.injEq] at hq
              obtain ⟨hu', rfl⟩ := hq
              subst hu'
              refine ⟨hext₂, fun O hO => ?_⟩
              have hOq : O q = u' := hO q u' (hext₂ q u' hc)
              rw [evalWithOracle_bind]
              refine ⟨u', ?_, heval₂ O hO⟩
              show u' ∈ support (simulateQ (fixedOracleImpl O) (OptimalOTS.Spec.query (.inr q)))
              rw [simulateQ_query]
              show u' ∈ support (pure (O q) : ProbComp _)
              simp [hOq]
          | none =>
              rw [hc] at hq
              replace hq : (u', c₁) ∈
                  support (($ᵗ OptimalOTS.hashSpec.Range q) >>= fun w =>
                    pure (w, c.cacheQuery q w)) := hq
              rw [mem_support_bind_iff] at hq
              rcases hq with ⟨v, _, hv⟩
              simp only [mem_support_pure_iff, Prod.mk.injEq] at hv
              obtain ⟨hu', rfl⟩ := hv
              have hext₁ : CacheExtends c (c.cacheQuery q v) := by
                intro q' v'' hq'
                by_cases hqq : q' = q
                · subst hqq; rw [hc] at hq'; cases hq'
                · rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hqq]; exact hq'
              refine ⟨fun q' v'' hq' => hext₂ q' v'' (hext₁ q' v'' hq'), fun O hO => ?_⟩
              have hOq : O q = u' := by
                rw [hu']
                exact hO q v (hext₂ q v (OracleSpec.QueryCache.cacheQuery_self _ _ _))
              rw [evalWithOracle_bind]
              refine ⟨u', ?_, heval₂ O hO⟩
              show u' ∈ support (simulateQ (fixedOracleImpl O) (OptimalOTS.Spec.query (.inr q)))
              rw [simulateQ_query]
              show u' ∈ support (pure (O q) : ProbComp _)
              simp [hOq]

/-- Extract a consistent total oracle from any cache. -/
def oracleOfCache (c : OptimalOTS.hashSpec.QueryCache) :
    OptimalOTS.Query → BitVec OptimalOTS.hashBits :=
  fun q => (c q).getD 0

theorem oracleConsistent_oracleOfCache (c : OptimalOTS.hashSpec.QueryCache) :
    OracleConsistent (oracleOfCache c) c := by
  intro q v h
  simp [oracleOfCache, h]

end Submissions.UpperRiscvHint
