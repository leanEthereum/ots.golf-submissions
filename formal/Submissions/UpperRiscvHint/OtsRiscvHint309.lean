-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import OptimalOTS.RiscvHint

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

section
open OptimalOTS OracleSpec OracleSpec.QueryCache OracleComp OracleComp.EvalDist ENNReal Finset
open scoped Classical
namespace OtsRiscvHint309
noncomputable section
local notation "R" => ℝ≥0∞
local notation "O" => OracleComp Spec
local notation "D" => hashSpec.Domain
local notation "Rg" => hashSpec.Range
local notation "H" => BitVec hashBits
local notation "N" => ((2 ^ 256 : ℕ) : ℝ≥0∞)
local notation "S" => simulateQ oracleImpl
local notation "B" => BitVec
local notation "Ind" => OracleComp.inductionOn
local notation "qI" q:max => liftM (Spec.query (Sum.inl q))
local notation "qh" q:max => liftM (Spec.query (Sum.inr q))
local notation "Rq" q:max => Spec.Range (Sum.inr q)
abbrev Cache := hashSpec.QueryCache
local notation "Q" => Cache
local notation "Fn" t:max => t -> Q -> R
variable {α : Type}
theorem card_bitvec (n : ℕ) : Fintype.card (B n) = 2 ^ n := by
  rw [Fintype.card_congr ⟨fun x => ⟨x.toNat, x.isLt⟩, fun i => BitVec.ofNat n i.val,
    fun _ => BitVec.eq_of_toNat_eq (by simp), fun _ => Fin.ext (by simp)⟩, Fintype.card_fin]
def Subcache (c1 c2 : Q) : Prop := ∀ ⦃q : D⦄ ⦃u : Rg q⦄, c1 q = some u -> c2 q = some u
local notation "SC" => Subcache
theorem Subcache.refl (c : Q) : SC c c := fun _ _ h => h
theorem Subcache.trans {c1 c2 c3 : Q} (h1 : SC c1 c2) (h2 : SC c2 c3) : SC c1 c3 := fun _ _ h => h2 (h1 h)
def DisjCache (c1 c2 : Q) : Prop := ∀ q : D, c1 q = none ∨ c2 q = none
local notation "DC" => DisjCache
theorem DisjCache.empty_right (c0 : Q) : DC c0 ∅ := fun _ => Or.inr rfl
def unionCache (c0 c : Q) : Q := fun q => (c q).or (c0 q)
local notation "U" => unionCache
theorem cache_ext {c1 c2 : Q} (h : ∀ q, c1 q = c2 q) : c1 = c2 := funext h
theorem unionCache_empty_right (c0 : Q) : U c0 ∅ = c0 := cache_ext fun _ => rfl
theorem unionCache_assoc (c1 c2 c3 : Q) : U (U c1 c2) c3 = U c1 (U c2 c3) :=
  cache_ext fun q => by simp only [unionCache]; cases c3 q <;> cases c2 q <;> rfl
private lemma ucs {c0 c : Q} {q : D} {u : Rg q} (h : c q = some u) : U c0 c q = some u := by simp [unionCache, h]
theorem unionCache_toFn_of_none {c0 c : Q} {q : D} (h : c q = none) : U c0 c q = c0 q := by simp [unionCache, h]
private lemma ucc {c0 c : Q} {q : D} {y : Rg q} : U c0 (c.cacheQuery q y) = (U c0 c).cacheQuery q y :=
  cache_ext fun q' => if h : q' = q then by subst h; simp [unionCache, cacheQuery_self] else by simp [unionCache, cacheQuery_of_ne _ _ h]
theorem subcache_unionCache_right (c0 c : Q) : SC c (U c0 c) := fun _ _ => ucs
theorem probTrue_eq_zero_of_not_mem (oa : O Bool) (h : true ∉ support ((S oa).run' ∅)) : probTrue oa = 0 :=
  (probOutput_eq_zero_iff _ _).mpr h
private lemma hstep {q : D} {c c' : Q} {u : Rg q} (h : (u, c') ∈ support ((oracleImpl (.inr q)).run c)) :
    (c q = some u ∧ c' = c) ∨ (c q = none ∧ c' = c.cacheQuery q u) := by
  change (u, c') ∈ support ((hashSpec.randomOracle q).run c) at h; rw [randomOracle.run_eq] at h
  cases hc : c q <;> rw [hc] at h <;> simp at h
  · rcases h with ⟨-, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨congrArg some h.1.symm, h.2⟩
theorem cache_holds_answer (q : D) (c c' : Q) (u : Rg q) (h : (u, c') ∈ support ((oracleImpl (.inr q)).run c)) :
    c' q = some u := by rcases hstep h with ⟨h1, rfl⟩ | ⟨_, rfl⟩; exact h1; exact cacheQuery_self ..
theorem subcache_run_grow (oa : O α) : ∀ (c : Q) (a : α) (c' : Q), (a, c') ∈ support ((S oa).run c) -> SC c c' := by
  induction oa using Ind with
  | pure x => intro c a c' h; simp [simulateQ_pure, StateT.run_pure] at h; rw [h.2]; exact Subcache.refl _
  | query_bind t k ih =>
    intro c a c' h; rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨u, m⟩, hs, hr⟩ := h; refine Subcache.trans ?_ (ih u m a c' hr); cases t with
    | inl n =>
      change (u, m) ∈ support ((·, c) <$> ($[0..n] : ProbComp _)) at hs
      rw [support_map] at hs; rcases hs with ⟨_, -, he⟩; cases he; exact Subcache.refl _
    | inr q =>
      let u' : Rg q := u; rcases hstep (q := q) (u := u') hs with ⟨_, rfl⟩ | ⟨hc, rfl⟩
      · exact Subcache.refl _
      · intro q' v hq; exact if e : q' = q then by subst e; simp [hc] at hq else by rwa [cacheQuery_of_ne _ _ e]
theorem replay_deterministic (oa : O α) : Deterministic oa ->
    ∀ (c c' c'' : Q) (a : α), (a, c') ∈ support ((S oa).run c) -> SC c' c'' -> (S oa).run c'' = pure (a, c'') := by
  induction oa using Ind with
  | pure x => intro _ c c' c'' a h _; simp [simulateQ_pure, StateT.run_pure] at h ⊢; exact h.1.symm
  | query_bind t k ih =>
    intro hd c c' c'' a h hs; unfold Deterministic at hd; rw [isQueryBound_query_bind_iff] at hd; cases t with
    | inl _ => simp at hd
    | inr q =>
      rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at h; obtain ⟨⟨u, m⟩, hst, hr⟩ := h
      have hc := hs (subcache_run_grow (k u) m a c' hr (cache_holds_answer q c m u hst))
      rw [simulateQ_query_bind, StateT.run_bind]
      change ((hashSpec.randomOracle q).run c'' >>= fun p : Rq q × Q => (S (k p.1)).run p.2) = _
      rw [randomOracle.run_eq, hc, pure_bind]; exact ih u (hd.2 u) m c' c'' a hr hs
private lemma probFailure_run (oa : O α) : ∀ (c : Q), Pr[⊥ | (S oa).run c] = 0 := by
  induction oa using Ind with
  | pure x => intro c; simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    intro c; rw [simulateQ_query_bind, StateT.run_bind, probFailure_bind_eq_add_tsum]
    simp only [OracleQuery.input_query]
    have ht : Pr[⊥ | (oracleImpl t).run c] = 0 := by
      cases t with
      | inl n =>
        change Pr[⊥ | (·, c) <$> ($[0..n] : ProbComp _)] = 0
        rw [probFailure_map, ProbComp.probFailure_uniformFin]
      | inr q =>
        change Pr[⊥ | (hashSpec.randomOracle q).run c] = 0
        rw [randomOracle.run_eq]
        cases hc : c q with
        | some u => simp
        | none =>
          rw [probFailure_bind_eq_add_tsum, probFailure_uniformSample, zero_add]
          simp
    change Pr[⊥ | (oracleImpl t).run c] + ∑' x, Pr[= x | (oracleImpl t).run c] * Pr[⊥ | (S (k x.1)).run x.2] = 0
    rw [ht, zero_add]; simp_rw [ih]; simp
def E (oa : O α) (c : Q) (f : Fn α) : R := expectedValue ((S oa).run c) (fun p => f p.1 p.2)
theorem probTrue_eq_E (oa : O Bool) : probTrue oa = E oa ∅ (fun b _ => if b then 1 else 0) := by
  unfold probTrue E expectedValue
  rw [StateT.run'_eq, probOutput_fst_map_eq_tsum, ENNReal.tsum_prod']
  simp
theorem E_pure (x : α) (c : Q) (f : Fn α) : E (pure x) c f = f x c := by
  unfold E expectedValue; rw [simulateQ_pure, StateT.run_pure, tsum_probOutput_pure_mul]
theorem E_bind {β : Type} (oa : O α) (k : α -> O β) (c : Q) (f : Fn β) :
    E (oa >>= k) c f = E oa c (fun a c' => E (k a) c' f) := by
  unfold E expectedValue; rw [simulateQ_bind, StateT.run_bind, tsum_probOutput_bind_mul]
theorem E_mono_support {oa : O α} {c : Q} {f g : Fn α}
    (h : ∀ a c', (a, c') ∈ support ((S oa).run c) -> f a c' <= g a c') : E oa c f <= E oa c g :=
  expectedValue_mono_of_support fun p hp => h p.1 p.2 hp
theorem E_mono {oa : O α} {c : Q} {f g : Fn α} (h : ∀ a c', f a c' <= g a c') : E oa c f <= E oa c g :=
  expectedValue_mono _ fun p => h p.1 p.2
theorem E_congr_support {oa : O α} {c : Q} {f g : Fn α}
    (h : ∀ a c', (a, c') ∈ support ((S oa).run c) -> f a c' = g a c') : E oa c f = E oa c g :=
  expectedValue_congr_of_support fun p hp => h p.1 p.2 hp
theorem E_const (oa : O α) (c : Q) (C : R) : E oa c (fun _ _ => C) = C := by
  unfold E expectedValue; rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one' (probFailure_run oa c), one_mul]
theorem E_le_const {oa : O α} {c : Q} {f : Fn α} {C : R} (h : ∀ a c', f a c' <= C) : E oa c f <= C :=
  (E_mono h).trans_eq (E_const oa c C)
theorem E_add (oa : O α) (c : Q) (f g : Fn α) : E oa c (fun a c' => f a c' + g a c') = E oa c f + E oa c g :=
  expectedValue_add _ _ _
theorem E_avg_swap {ι : Type} [Fintype ι] (oa : O α) (c : Q) (f : ι -> Fn α) :
    (∑ i : ι, E oa c (f i)) / (Fintype.card ι : R) = E oa c (fun a c' => (∑ i : ι, f i a c') / (Fintype.card ι : R)) := by
  have hs : E oa c (fun a c' => ∑ i : ι, f i a c') = ∑ i : ι, E oa c (f i) :=
    tsum_probOutput_mul_finsetSum ((S oa).run c) Finset.univ (fun i p => f i p.1 p.2)
  rw [← hs]; unfold E; simp_rw [div_eq_mul_inv]; exact (expectedValue_mul_const _ _ _).symm
private lemma lbv (n : ℕ) (g : B n -> R) :
    expectedValue ($ᵗ B n : ProbComp (B n)) g = (∑ x : B n, g x) / ((2 ^ n : ℕ) : R) := by
  rw [expectedValue_def, tsum_fintype]
  simp only [probOutput_uniformSample, card_bitvec, div_eq_mul_inv, ← Finset.mul_sum]; exact mul_comm _ _
private lemma avgc {ι : Type} [Fintype ι] [Nonempty ι] (x : R) : (∑ _ : ι, x) / (Fintype.card ι : R) = x := by
  rw [sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_comm, <- mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (natCast_ne_top _), one_mul]
private lemma avgbv (x : R) : (∑ _ : H, x) / N = x := by rw [<- show (Fintype.card H : R) = N by rw [card_bitvec]; rfl]; exact avgc x
private lemma dsum (ι : Type) [Fintype ι] {f g : ι -> R} {d : R} (h : ∀ i, f i <= g i) :
    (∑ i, f i) / d <= (∑ i, g i) / d := ENNReal.div_le_div_right (sum_le_sum fun i _ => h i) d
private lemma Elift (p : ProbComp α) (c : Q) (f : Fn α) : E (liftM p : O α) c f = expectedValue p (fun a => f a c) := by
  unfold E expectedValue
  suffices (S (liftM p : O α)).run c = (·, c) <$> p by rw [this, tsum_probOutput_map_mul]
  induction p using Ind with
  | pure x => change (S (pure x : O _)).run c = _; simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    change (S (liftM (Spec.query (.inl t)) >>= fun u => liftM (k u))).run c = _; rw [simulateQ_query_bind, StateT.run_bind]
    change ((·, c) <$> (liftM (OracleSpec.query t) : ProbComp _) >>= fun p => (S (liftM (k p.1) : O _)).run p.2) = _
    simp [map_eq_bind_pure_comp, bind_assoc, ih]
theorem E_unif_bind (n : ℕ) (k : Fin (n + 1) -> O α) (c : Q) (f : Fn α) :
    E (liftM (Spec.query (.inl n)) >>= k) c f = (∑ u : Fin (n + 1), E (k u) c f) / ((n + 1 : ℕ) : R) := by
  rw [E_bind]; change E (liftM ($[0..n] : ProbComp _) : O _) c _ = _
  rw [Elift, expectedValue_def, tsum_fintype]
  change (∑ u : Fin (n + 1), Pr[= u | $[0..n]] * E (k u) c f) = _
  simp only [ProbComp.probOutput_uniformFin, div_eq_mul_inv, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]; exact mul_comm _ _
theorem E_sampleBits_bind (n : ℕ) (k : B n -> O α) (c : Q) (f : Fn α) :
    E (sampleBits n >>= k) c f = (∑ x : B n, E (k x) c f) / ((2 ^ n : ℕ) : R) := by
  rw [E_bind]; exact (Elift _ c _).trans (lbv n _)
private lemma runq (q : D) (c : Q) : (S (qh q : O (Rq q))).run c = (hashSpec.randomOracle q).run c := by
  rw [simulateQ_query]; change (id <$> oracleImpl (.inr q)).run c = _; rw [id_map]; rfl
private lemma Eqs (q : D) (y : Rg q) (k : Rq q -> O α) (c : Q) (f : Fn α) (hc : c q = some y) :
    E (qh q >>= k) c f = E (k y) c f := by
  rw [E_bind]; unfold E expectedValue; rw [runq, randomOracle.run_eq, hc, tsum_probOutput_pure_mul]
private lemma Eqn (q : D) (k : Rq q -> O α) (c : Q) (f : Fn α) (hc : c q = none) :
    E (qh q >>= k) c f = (∑ y : H, E (k y) (c.cacheQuery q y) f) / N := by
  rw [E_bind]; unfold E expectedValue
  rw [runq, randomOracle.run_eq, hc, show (($ᵗ H : ProbComp H) >>= fun y => pure (y, c.cacheQuery q y)) =
    (fun y => (y, c.cacheQuery q y)) <$> ($ᵗ H : ProbComp H) by simp [map_eq_bind_pure_comp],
    tsum_probOutput_map_mul]
  exact lbv hashBits _
theorem E_hash_bind_some {k : ℕ} (u : B k) (y : H) (cont : H -> O α) (c : Q) (f : Fn α) (hc : c ⟨k, u⟩ = some y) :
    E (OptimalOTS.hash u >>= cont) c f = E (cont y) c f := Eqs ⟨k, u⟩ y cont c f hc
theorem E_hash_bind_none {k : ℕ} (u : B k) (cont : H -> O α) (c : Q) (f : Fn α) (hc : c ⟨k, u⟩ = none) :
    E (OptimalOTS.hash u >>= cont) c f = (∑ y : H, E (cont y) (c.cacheQuery ⟨k, u⟩ y) f) / N := Eqn ⟨k, u⟩ cont c f hc
theorem E_hash_some {k : ℕ} (u : B k) (y : H) (c : Q) (f : Fn H) (hc : c ⟨k, u⟩ = some y) :
    E (OptimalOTS.hash u) c f = f y c := by
  have h := E_hash_bind_some u y pure c f hc; simpa [E_pure] using h
theorem E_hash_none {k : ℕ} (u : B k) (c : Q) (f : Fn H) (hc : c ⟨k, u⟩ = none) :
    E (OptimalOTS.hash u) c f = (∑ y : H, f y (c.cacheQuery ⟨k, u⟩ y)) / N := by
  have h := E_hash_bind_none u pure c f hc; simpa [E_pure] using h
theorem E_IUB_disjoint (oa : O α) : ∀ (c0 c : Q), DC c0 c -> ∀ (f : Fn α), (∀ a c', f a c' <= 1) ->
    E oa (U c0 c) f <= E oa c (fun a c' => if ¬ DC c0 c' then 1 else f a (U c0 c')) := by
  induction oa using Ind with
  | pure x => intro c0 c hd f _; rw [E_pure, E_pure]; simp [hd]
  | query_bind t k ih =>
    intro c0 c hd f hf; cases t with
    | inl n => rw [E_unif_bind, E_unif_bind]; exact dsum _ fun u => ih u c0 c hd f hf
    | inr q =>
      cases hc : c q with
      | some y => rw [Eqs q y k _ f (ucs hc), Eqs q y k c _ hc]; exact ih y c0 c hd f hf
      | none =>
        cases h0 : c0 q with
        | some y0 =>
          rw [Eqs q y0 k _ f (by rw [unionCache_toFn_of_none hc, h0]), Eqn q k c _ hc]
          refine (E_le_const hf).trans ((avgbv 1).symm.trans_le (dsum H fun y =>
            (E_const _ _ 1).symm.trans_le (E_mono_support fun a c' hp => ?_)))
          have hn : ¬ DC c0 c' := fun h => by
            rcases h q with ha | hb; rw [h0] at ha; cases ha
            rw [subcache_run_grow _ _ _ _ hp (cacheQuery_self c q y)] at hb; cases hb
          simp [hn]
        | none =>
          rw [Eqn q k _ f (by rw [unionCache_toFn_of_none hc, h0]), Eqn q k c _ hc]
          exact dsum H fun y => by
            rw [<- ucc]
            exact ih y c0 _ (fun q' => if e : q' = q then Or.inl (e ▸ h0) else (cacheQuery_of_ne _ _ e).symm ▸ hd q') f hf
def OnlyQueryPred (oa : O α) (P : Query -> Prop) : Prop :=
  oa.IsQueryBound () (fun t _ => match t with | .inl _ => True | .inr q => P q) (fun _ u => u)
theorem E_unionCache_of_disjoint_queries (oa : O α) (P : Query -> Prop) (hP : OnlyQueryPred oa P)
    (c0 : Q) (hc0 : ∀ q, P q -> c0 q = none) :
    ∀ (c : Q) (f : Fn α), E oa (U c0 c) f = E oa c (fun a c' => f a (U c0 c')) := by
  induction oa using Ind with
  | pure x => intro c f; rw [E_pure, E_pure]
  | query_bind t k ih =>
    intro c f; unfold OnlyQueryPred at hP; rw [isQueryBound_query_bind_iff] at hP; cases t with
    | inl n => rw [E_unif_bind, E_unif_bind]; exact congrArg (· / _) (sum_congr rfl fun u _ => ih u (hP.2 u) c f)
    | inr q =>
      have h0 := hc0 q hP.1; cases hc : c q with
      | some y => rw [Eqs q y k _ f (ucs hc), Eqs q y k c _ hc]; exact ih y (hP.2 y) c f
      | none =>
        rw [Eqn q k _ f (by rw [unionCache_toFn_of_none hc, h0]), Eqn q k c _ hc]
        exact congrArg (· / N) (sum_congr rfl fun y _ => by rw [<- ucc]; exact ih y (hP.2 y) _ f)
theorem master_potential (oa : O α) (Φ : Q -> R) (Inv : Q -> Prop) (κ : R)
    (hInv : ∀ c q y, Inv c -> c q = none -> Inv (c.cacheQuery q y))
    (hDrift : ∀ c q, Inv c -> c q = none -> (∑ y : H, Φ (c.cacheQuery q y)) / N <= Φ c + (blockCost q.1 : R) * κ)
    (b : ℕ) (hB : CostAtMost oa b) (c : Q) (hc : Inv c) : E oa c (fun _ c' => Φ c') <= Φ c + (b : R) * κ := by
  revert b c; induction oa using Ind with
  | pure a => intro b _ c _; rw [E_pure]; exact le_self_add
  | query_bind t k ih =>
    intro b hB c hc; unfold CostAtMost at hB; rw [isQueryBound_query_bind_iff] at hB; cases t with
    | inl n =>
      have h0 : queryCost (.inl n) = 0 := rfl; simp only [h0, Nat.sub_zero] at hB; rw [E_unif_bind]
      refine (dsum _ fun u => ih u b (hB.2 u) c hc).trans_eq ?_
      rw [<- show (Fintype.card (Fin (n + 1)) : R) = ((n + 1 : ℕ) : R) by rw [Fintype.card_fin]]; exact avgc _
    | inr q =>
      have hq : queryCost (.inr q) = blockCost q.1 := rfl; rw [hq] at hB
      cases hcq : c q with
      | some y => rw [Eqs q y k c _ hcq]; exact (ih y _ (hB.2 y) c hc).trans (by gcongr; exact_mod_cast Nat.sub_le ..)
      | none =>
        rw [Eqn q k c _ hcq]
        refine (dsum H fun y => ih y _ (hB.2 y) _ (hInv c q y hc hcq)).trans ?_
        rw [sum_add_distrib, ENNReal.add_div, avgbv]
        exact (add_le_add (hDrift c q hc hcq) le_rfl).trans_eq (by rw [add_assoc, <- add_mul, <- Nat.cast_add, Nat.add_sub_of_le hB.1])
end
end OtsRiscvHint309
end
section
open OptimalOTS ENNReal Finset
open scoped Classical
namespace OtsRiscvHint309
local notation "R"=>ℝ≥0∞
local notation "BV"=>BitVec
local notation "F"=>Fin
local macro "om" : tactic => `(tactic| omega)
local macro "si" : tactic => `(tactic| split_ifs)
def numChains : ℕ := 34
def wChain : ℕ := 137
def nonceBits : ℕ := 164
def encBits : ℕ := 420
def zLo : ℕ := 2
def zHi : ℕ := 5
def wTarget : ℕ := 206
def qBucket : ℕ := 65535 * 2 ^ 113
def mVal : ℕ := 15794614910978028216491819951041644
def expectedSigLen (z : ℕ) : ℕ := nonceBits + (numChains - z) * wChain + z * 256
theorem expectedSigLen_le_max {z : ℕ} (hz : z <= zHi) : expectedSigLen z <= maxSignatureBits := by
  unfold expectedSigLen nonceBits numChains wChain zHi maxSignatureBits at *; om
theorem blockCost_wChain : blockCost wChain = 1 := rfl
theorem blockCost_encBits : blockCost encBits = 1 := rfl
theorem blockCost_rootBits : blockCost 8704 = 17 := by decide
def wBlkHint (d0 d1 d2 d3 : ℕ) : ℕ :=
  d0 + d1 + d2 + d3 + 2 * (if d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 then 1
    else 1 + (if 0 < d1 then 1 else 0) + (if 0 < d2 then 1 else 0) + (if 0 < d3 then 1 else 0))
def wBlkLast (d0 d1 : ℕ) : ℕ := d0 + d1 + 2
private lemma wm {a0 a1 a2 a3 b0 b1 b2 b3 : ℕ} (h0 : a0 <= b0) (h1 : a1 <= b1) (h2 : a2 <= b2) (h3 : a3 <= b3) :
    wBlkHint a0 a1 a2 a3 <= wBlkHint b0 b1 b2 b3 ∧
    ((a0 < b0 ∨ a1 < b1 ∨ a2 < b2 ∨ a3 < b3) -> wBlkHint a0 a1 a2 a3 < wBlkHint b0 b1 b2 b3) := by
  unfold wBlkHint
  have : (if 0 < a1 then 1 else 0) <= if 0 < b1 then 1 else 0 := by si <;> om
  have : (if 0 < a2 then 1 else 0) <= if 0 < b2 then 1 else 0 := by si <;> om
  have : (if 0 < a3 then 1 else 0) <= if 0 < b3 then 1 else 0 := by si <;> om
  si <;> constructor <;> om
def decode4Nat (c : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let d0 := c % 8; let d1 := (c / 8) % 16; let d2 := (c / 128) % 16; let d3 := (c / 2048) % 16
  if wBlkHint d0 d1 d2 d3 <= wBlkHint (15 - d0) (15 - d1) (15 - d2) (15 - d3) then (d0, d1, d2, d3)
  else (15 - d0, 15 - d1, 15 - d2, 15 - d3)
theorem decode4Nat_lt (c : ℕ) :
    (decode4Nat c).1 < 16 ∧ (decode4Nat c).2.1 < 16 ∧ (decode4Nat c).2.2.1 < 16 ∧ (decode4Nat c).2.2.2 < 16 := by
  unfold decode4Nat; dsimp only; si <;> dsimp only <;> om
private lemma d4i {c1 c2 : ℕ} (h1 : c1 < 32768) (h2 : c2 < 32768)
    (heq : decode4Nat c1 = decode4Nat c2) : c1 = c2 := by
  dsimp only [decode4Nat] at heq; split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> om
def zCount4 (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if t.1 = 0 then 1 else 0) + (if t.2.1 = 0 then 1 else 0) + (if t.2.2.1 = 0 then 1 else 0) + (if t.2.2.2 = 0 then 1 else 0)
def w4 (c : F 32768) : ℕ := let t := decode4Nat c.val; wBlkHint t.1 t.2.1 t.2.2.1 t.2.2.2 + 1
def z4 (c : F 32768) : ℕ := zCount4 (decode4Nat c.val)
private lemma wb (a b c d : ℕ) : 2 <= wBlkHint a b c d ∧ wBlkHint a b c d <= a + b + c + d + 8 := by
  unfold wBlkHint
  have : (if 0 < b then 1 else 0) <= 1 := by si <;> om
  have : (if 0 < c then 1 else 0) <= 1 := by si <;> om
  have : (if 0 < d then 1 else 0) <= 1 := by si <;> om
  si <;> om
theorem w4_bounds (c : F 32768) : 3 <= w4 c ∧ w4 c <= 39 := by
  unfold w4 decode4Nat; dsimp only
  set d0 := c.val % 8; set d1 := (c.val / 8) % 16; set d2 := (c.val / 128) % 16; set d3 := (c.val / 2048) % 16
  have := wb d0 d1 d2 d3; have := wb (15 - d0) (15 - d1) (15 - d2) (15 - d3)
  si <;> dsimp only <;> om
theorem z4_le (c : F 32768) : z4 c <= 4 := by unfold z4 zCount4; si <;> om
def decode8Nat (c : ℕ) : ℕ × ℕ :=
  if c < 1 then (1, 1) else if c < 3 then (c, 3 - c) else if c < 6 then (c - 2, 6 - c)
  else if c < 10 then (c - 5, 10 - c) else if c < 15 then (c - 9, 15 - c)
  else if c < 21 then (c - 14, 21 - c) else if c < 28 then (c - 20, 28 - c)
  else if c < 36 then (c - 27, 36 - c) else if c < 45 then (c - 35, 45 - c)
  else if c < 55 then (c - 44, 55 - c) else if c < 66 then (c - 54, 66 - c)
  else if c < 78 then (c - 65, 78 - c) else if c < 91 then (c - 77, 91 - c)
  else if c < 105 then (c - 90, 105 - c) else if c < 120 then (c - 104, 120 - c)
  else (c - 118, 135 - c)
def decode8 (c : F 128) : ℕ × ℕ := decode8Nat c.val
def w8 (c : F 128) : ℕ := wBlkLast (decode8 c).1 (decode8 c).2
theorem decode8_bounds (c : F 128) :
    1 <= (decode8 c).1 ∧ (decode8 c).1 <= 15 ∧ 1 <= (decode8 c).2 ∧ (decode8 c).2 <= 15 ∧ (decode8 c).1 + (decode8 c).2 <= 17 :=
  (show ∀ x : F 128, 1 <= (decode8 x).1 ∧ (decode8 x).1 <= 15 ∧ 1 <= (decode8 x).2 ∧ (decode8 x).2 <= 15 ∧
    (decode8 x).1 + (decode8 x).2 <= 17 by decide) c
theorem w8_bounds (c : F 128) : 4 <= w8 c ∧ w8 c <= 19 := by have := decode8_bounds c; unfold w8 wBlkLast; om
private lemma d8i : Function.Injective decode8 := by
  let inv : ℕ × ℕ -> ℕ := fun p => let s := p.1 + p.2; if s <= 16 then (s - 2) * (s - 1) / 2 + (p.1 - 1) else 120 + (p.1 - 2)
  have hi : ∀ x : F 128, inv (decode8 x) = x.val := by decide
  intro c1 c2 h; exact Fin.ext (by rw [<- hi c1, <- hi c2, h])
private def d8C (w : ℕ) : ℕ := if 4 <= w ∧ w <= 18 then w - 3 else if w = 19 then 8 else 0
private lemma cw8 (w : ℕ) (hw : 4 <= w ∧ w <= 19) : (univ.filter fun c : F 128 => w8 c = w).card = d8C w := by
  have h : ∀ k : F 16, (univ.filter fun c : F 128 => w8 c = k.val + 4).card = d8C (k.val + 4) := by decide
  simpa [show w - 4 + 4 = w by om] using h ⟨w - 4, by om⟩
abbrev Idx := (F 8 -> F 32768) × F 128
def wTot (x : Idx) : ℕ := (∑ b : F 8, w4 (x.1 b)) + w8 x.2
def zTot (x : Idx) : ℕ := ∑ b : F 8, z4 (x.1 b)
theorem wTot_bounds (x : Idx) : 28 <= wTot x ∧ wTot x <= 331 := by
  have hlo : 24 <= ∑ b : F 8, w4 (x.1 b) := (show 24 = ∑ _ : F 8, 3 by decide).trans_le (sum_le_sum fun b _ => (w4_bounds (x.1 b)).1)
  have hhi : ∑ b : F 8, w4 (x.1 b) <= 312 := (sum_le_sum fun b _ => (w4_bounds (x.1 b)).2).trans_eq (by decide)
  have := w8_bounds x.2; unfold wTot; om
theorem zTot_le (x : Idx) : zTot x <= 32 := (sum_le_sum fun b _ => z4_le (x.1 b)).trans_eq (by decide)
def lane4 (t : ℕ × ℕ × ℕ × ℕ) : ℕ -> ℕ | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2
def cutOfIdx (x : Idx) (k : F 34) : ℕ :=
  if _hk : k.val < 32 then lane4 (decode4Nat (x.1 ⟨k.val / 4, by om⟩).val) (k.val % 4)
  else if k.val = 32 then (decode8 x.2).1 else (decode8 x.2).2
theorem cutOfIdx_lt (x : Idx) (k : F 34) : cutOfIdx x k < 16 := by
  unfold cutOfIdx; si
  · have := decode4Nat_lt (x.1 ⟨k.1 / 4, by om⟩).1
    have : k.1 % 4 = 0 ∨ k.1 % 4 = 1 ∨ k.1 % 4 = 2 ∨ k.1 % 4 = 3 := by om
    rcases this with h | h | h | h <;> rw [h] <;> simp [lane4] <;> om
  · have := decode8_bounds x.2; om
  · have := decode8_bounds x.2; om
theorem cutOfIdx_block (x : Idx) (b : F 8) :
    decode4Nat (x.1 b).val = (cutOfIdx x ⟨4 * b.val, by om⟩, cutOfIdx x ⟨4 * b.val + 1, by om⟩,
      cutOfIdx x ⟨4 * b.val + 2, by om⟩, cutOfIdx x ⟨4 * b.val + 3, by om⟩) := by
  fin_cases b <;> simp [cutOfIdx, lane4]
theorem zTot_eq_sum_zero (x : Idx) : zTot x = ∑ k : F 34, if cutOfIdx x k = 0 then 1 else 0 := by
  have hb := decode8_bounds x.2
  have h32 : cutOfIdx x ⟨32, by om⟩ ≠ 0 := by simp [cutOfIdx]; om
  have h33 : cutOfIdx x ⟨33, by om⟩ ≠ 0 := by simp [cutOfIdx]; om
  have hs : (∑ k : F 34, if cutOfIdx x k = 0 then 1 else 0) = ∑ k : F 32, if cutOfIdx x ⟨k.val, by om⟩ = 0 then 1 else 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp only [show (Fin.last 32 : F 33).castSucc = ⟨32, by om⟩ from rfl,
      show (Fin.last 33 : F 34) = ⟨33, by om⟩ from rfl, h32, h33, ↓reduceIte, add_zero]; rfl
  rw [hs]; unfold zTot
  let e : F 8 × F 4 ≃ F 32 := ⟨fun p => ⟨4 * p.1.val + p.2.val, by om⟩, fun k => (⟨k.val / 4, by om⟩, ⟨k.val % 4, by om⟩),
    fun ⟨_, _⟩ => by ext <;> dsimp only <;> om, fun _ => by ext; dsimp only; om⟩
  rw [<- Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_; rw [Fin.sum_univ_four]; unfold z4 zCount4; rw [cutOfIdx_block x b]; simp [e]
theorem cut_antichain {x1 x2 : Idx} (hw : wTot x1 = wTot x2) (hne : x1 ≠ x2) :
    ∃ k : F 34, cutOfIdx x1 k < cutOfIdx x2 k := by
  by_contra hall; push Not at hall
  have h4 : ∀ b : F 8, w4 (x2.1 b) <= w4 (x1.1 b) := fun b => by
    unfold w4; rw [cutOfIdx_block x1 b, cutOfIdx_block x2 b]
    exact Nat.add_le_add_right (wm (hall _) (hall _) (hall _) (hall _)).1 1
  have h32 := hall ⟨32, by om⟩; have h33 := hall ⟨33, by om⟩; simp [cutOfIdx] at h32 h33
  have h8 : w8 x2.2 <= w8 x1.2 := by unfold w8 wBlkLast; om
  have hex : ∃ k : F 34, cutOfIdx x2 k < cutOfIdx x1 k := by
    by_contra hn; push Not at hn; apply hne
    have hf : ∀ k, cutOfIdx x1 k = cutOfIdx x2 k := fun k => le_antisymm (hn k) (hall k)
    refine Prod.ext (funext fun b => Fin.ext (d4i (x1.1 b).isLt (x2.1 b).isLt ?_)) (d8i ?_)
    · rw [cutOfIdx_block x1 b, cutOfIdx_block x2 b, hf, hf, hf, hf]
    · have a := hf ⟨32, by om⟩; have b := hf ⟨33, by om⟩; simp [cutOfIdx] at a b; exact Prod.ext a b
  obtain ⟨k, hk⟩ := hex; unfold wTot at hw
  by_cases hlt : k.val < 32
  · let b : F 8 := ⟨k.val / 4, by om⟩
    have hb : w4 (x2.1 b) < w4 (x1.1 b) := by
      unfold w4; rw [cutOfIdx_block x1 b, cutOfIdx_block x2 b]; apply Nat.add_lt_add_right
      refine (wm (hall _) (hall _) (hall _) (hall _)).2 ?_
      have : k = ⟨4 * b.val, by om⟩ ∨ k = ⟨4 * b.val + 1, by om⟩ ∨
          k = ⟨4 * b.val + 2, by om⟩ ∨ k = ⟨4 * b.val + 3, by om⟩ := by simp [Fin.ext_iff, b]; om
      rcases this with h | h | h | h <;> rw [h] at hk <;> simp [hk]
    have := sum_lt_sum (fun i _ => h4 i) ⟨b, mem_univ b, hb⟩; om
  · have : k = ⟨32, by om⟩ ∨ k = ⟨33, by om⟩ := by simp [Fin.ext_iff]; om
    have h8lt : w8 x2.2 < w8 x1.2 := by
      unfold w8 wBlkLast; rcases this with h | h <;> rw [h] at hk <;> simp [cutOfIdx] at hk <;> om
    have := sum_le_sum fun i (_ : i ∈ univ) => h4 i; om
abbrev ValidIdx := {x : Idx // wTot x = wTarget ∧ zLo <= zTot x ∧ zTot x <= zHi}
def blockBitPos (b : F 8) : ℕ := if b.val < 4 then 15 * b.val else 64 + 15 * (b.val - 4)
def idxOfHash (h : BV 256) : Idx :=
  (fun b : F 8 => ⟨(h.extractLsb' (blockBitPos b) 15).toNat, (h.extractLsb' (blockBitPos b) 15).isLt⟩,
   ⟨(h.extractLsb' 128 7).toNat, (h.extractLsb' 128 7).isLt⟩)
def decodeValid (h : BV 256) : Option ValidIdx :=
  if h.extractLsb' 240 16 ≠ 0#16 then
    let x := idxOfHash h
    if hp : wTot x = wTarget ∧ zLo <= zTot x ∧ zTot x <= zHi then some ⟨x, hp⟩ else none
  else none
private lemma exL {m n s l : ℕ} {a : BV m} {b : BV n} (h : s + l <= n) :
    (a ++ b).extractLsb' s l = b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and, show s + i < n by om, ↓reduceIte]
private lemma exH {m n s l : ℕ} {a : BV m} {b : BV n} (h : n <= s) :
    (a ++ b).extractLsb' s l = a.extractLsb' (s - n) l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and, show ¬(s + i < n) by om, ↓reduceIte]
  congr 1; om
private lemma exS {m : ℕ} {a : BV m} : a.extractLsb' 0 m = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, zero_add]
private lemma apE {m s a b : ℕ} {x : BV m} : x.extractLsb' (s + a) b ++ x.extractLsb' s a = x.extractLsb' s (b + a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  by_cases h : i < a
  · simp only [h, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, show i - a < b by om, decide_true, Bool.true_and]; congr 1; om
private abbrev b15 (k : F 32768) : BV 15 := BitVec.ofNat 15 k.1
private def pk4 (a b c d : BV 15) (p : BV 4) : BV 64 := p ++ d ++ c ++ b ++ a
private lemma p4e (a b c d : BV 15) (p : BV 4) :
    (pk4 a b c d p).extractLsb' 0 15 = a ∧ (pk4 a b c d p).extractLsb' 15 15 = b ∧
    (pk4 a b c d p).extractLsb' 30 15 = c ∧ (pk4 a b c d p).extractLsb' 45 15 = d ∧
    (pk4 a b c d p).extractLsb' 60 4 = p := by
  unfold pk4; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> repeat (first | rw [exS] | rw [exL (by om)] | rw [exH (by om)])
private lemma p4l (h : BV 256) (o : ℕ) :
    pk4 (h.extractLsb' o 15) (h.extractLsb' (o + 15) 15) (h.extractLsb' (o + 30) 15) (h.extractLsb' (o + 45) 15) (h.extractLsb' (o + 60) 4) =
      h.extractLsb' o 64 := by
  unfold pk4
  rw [show o + 60 = o + 45 + 15 by om, apE (s := o + 45) (a := 15) (b := 4),
    show o + 45 = o + 30 + 15 by om, apE (s := o + 30) (a := 15) (b := 19),
    show o + 30 = o + 15 + 15 by om, apE (s := o + 15) (a := 15) (b := 34), apE (s := o) (a := 15) (b := 49)]
private def pkH (x : Idx) (p0 p1 : BV 4) (p2 : BV 105) (q : BV 16) : BV 256 :=
  q ++ p2 ++ BitVec.ofNat 7 x.2.1 ++ pk4 (b15 (x.1 4)) (b15 (x.1 5)) (b15 (x.1 6)) (b15 (x.1 7)) p1 ++
    pk4 (b15 (x.1 0)) (b15 (x.1 1)) (b15 (x.1 2)) (b15 (x.1 3)) p0
private lemma pkL (h : BV 256) :
    pkH (idxOfHash h) (h.extractLsb' 60 4) (h.extractLsb' 124 4) (h.extractLsb' 135 105) (h.extractLsb' 240 16) = h := by
  dsimp only [pkH, b15, idxOfHash]
  have ofN : ∀ {n : ℕ} (v : BV n), BitVec.ofNat n v.toNat = v := fun v => BitVec.eq_of_toNat_eq (by simp)
  have bp : blockBitPos 0 = 0 ∧ blockBitPos 1 = 15 ∧ blockBitPos 2 = 30 ∧ blockBitPos 3 = 45 ∧
      blockBitPos 4 = 64 ∧ blockBitPos 5 = 79 ∧ blockBitPos 6 = 94 ∧ blockBitPos 7 = 109 := by decide
  simp only [bp.1, bp.2.1, bp.2.2.1, bp.2.2.2.1, bp.2.2.2.2.1, bp.2.2.2.2.2.1, bp.2.2.2.2.2.2.1, bp.2.2.2.2.2.2.2, ofN]
  rw [p4l h 0, p4l h 64, apE (s := 135) (a := 105) (b := 16), apE (s := 128) (a := 7) (b := 121),
    apE (s := 64) (a := 64) (b := 128), apE (s := 0) (a := 64) (b := 192), exS]
private lemma eS_pc {m : ℕ} (x : BV m) (o s l : ℕ) (h : s + l <= 64) :
    x.extractLsb' (o + s) l = (x.extractLsb' o 64).extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, decide_eq_true (show s + i < 64 by om)]; congr 1; om
private lemma pkE {x : Idx} {p0 p1 : BV 4} {p2 : BV 105} {q : BV 16} :
    idxOfHash (pkH x p0 p1 p2 q) = x ∧ (pkH x p0 p1 p2 q).extractLsb' 60 4 = p0 ∧
    (pkH x p0 p1 p2 q).extractLsb' 124 4 = p1 ∧ (pkH x p0 p1 p2 q).extractLsb' 135 105 = p2 ∧
    (pkH x p0 p1 p2 q).extractLsb' 240 16 = q := by
  rcases x with ⟨f, c8⟩; set P := pkH (f, c8) p0 p1 p2 q
  have f15 : ∀ k : F 32768, (b15 k).toNat = k.1 := fun k => by rw [b15, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt k.2
  have hw0 : P.extractLsb' 0 64 = pk4 (b15 (f 0)) (b15 (f 1)) (b15 (f 2)) (b15 (f 3)) p0 := by dsimp only [P, pkH]; rw [exL (by om), exS]
  have hw1 : P.extractLsb' 64 64 = pk4 (b15 (f 4)) (b15 (f 5)) (b15 (f 6)) (b15 (f 7)) p1 := by dsimp only [P, pkH]; rw [exH (by om), exL (by om), exS]
  have e0 := p4e (b15 (f 0)) (b15 (f 1)) (b15 (f 2)) (b15 (f 3)) p0; rw [<- hw0] at e0
  have e1 := p4e (b15 (f 4)) (b15 (f 5)) (b15 (f 6)) (b15 (f 7)) p1; rw [<- hw1] at e1
  refine ⟨Prod.ext (funext fun b => Fin.ext ?_) (Fin.ext ?_),
    by rw [eS_pc P 0 60 4 (by om)]; exact e0.2.2.2.2, by rw [eS_pc P 64 60 4 (by om)]; exact e1.2.2.2.2,
    by dsimp only [P, pkH]; repeat (first | rw [exS] | rw [exL (by om)] | rw [exH (by om)]),
    by dsimp only [P, pkH]; repeat (first | rw [exS] | rw [exH (by om)])⟩
  · dsimp only [idxOfHash]; fin_cases b
    · change (P.extractLsb' (0 + 0) 15).toNat = (f 0).1; rw [eS_pc P 0 0 15 (by om), e0.1, f15]
    · change (P.extractLsb' (0 + 15) 15).toNat = (f 1).1; rw [eS_pc P 0 15 15 (by om), e0.2.1, f15]
    · change (P.extractLsb' (0 + 30) 15).toNat = (f 2).1; rw [eS_pc P 0 30 15 (by om), e0.2.2.1, f15]
    · change (P.extractLsb' (0 + 45) 15).toNat = (f 3).1; rw [eS_pc P 0 45 15 (by om), e0.2.2.2.1, f15]
    · change (P.extractLsb' (64 + 0) 15).toNat = (f 4).1; rw [eS_pc P 64 0 15 (by om), e1.1, f15]
    · change (P.extractLsb' (64 + 15) 15).toNat = (f 5).1; rw [eS_pc P 64 15 15 (by om), e1.2.1, f15]
    · change (P.extractLsb' (64 + 30) 15).toNat = (f 6).1; rw [eS_pc P 64 30 15 (by om), e1.2.2.1, f15]
    · change (P.extractLsb' (64 + 45) 15).toNat = (f 7).1; rw [eS_pc P 64 45 15 (by om), e1.2.2.2.1, f15]
  · dsimp only [idxOfHash, P, pkH]; repeat (first | rw [exS] | rw [exL (by om)] | rw [exH (by om)])
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt c8.2
theorem card_decodeValid_eq (v : ValidIdx) :
    (univ.filter fun h : BV 256 => decodeValid h = some v).card = qBucket := by
  rw [<- Fintype.card_subtype]
  let e : {h : BV 256 // decodeValid h = some v} ≃ BV 4 × BV 4 × BV 105 × {q : BV 16 // q ≠ 0#16} :=
    ⟨fun ⟨h, hh⟩ => (h.extractLsb' 60 4, h.extractLsb' 124 4, h.extractLsb' 135 105,
        ⟨h.extractLsb' 240 16, by unfold decodeValid at hh; dsimp only at hh; split_ifs at hh with h1; exact h1⟩),
      fun ⟨p0, p1, p2, ⟨q, hq⟩⟩ => ⟨pkH v.1 p0 p1 p2 q, by
        rcases pkE (x := v.1) (p0 := p0) (p1 := p1) (p2 := p2) (q := q) with ⟨hx, -, -, -, hqe⟩
        unfold decodeValid; simp [hqe, hq, hx, v.2]⟩,
      fun ⟨h, hh⟩ => Subtype.ext (by
        dsimp only
        have hx : idxOfHash h = v.1 := by
          unfold decodeValid at hh; dsimp only at hh; split_ifs at hh; exact congrArg Subtype.val (Option.some.inj hh)
        rw [<- hx]; exact pkL h),
      fun ⟨p0, p1, p2, ⟨q, _⟩⟩ => by
        rcases pkE (x := v.1) (p0 := p0) (p1 := p1) (p2 := p2) (q := q) with ⟨-, h0, h1, h2, hq⟩
        exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Subtype.ext hq)))⟩
  rw [Fintype.card_congr e]
  have hqc : Fintype.card {q : BV 16 // q ≠ 0#16} = 65535 := by
    rw [Fintype.card_subtype, show univ.filter (fun q : BV 16 => q ≠ 0#16) = univ.erase 0#16 by ext; simp,
      card_erase_of_mem (mem_univ _), card_univ, card_bitvec]; norm_num
  simp only [Fintype.card_prod, card_bitvec, hqc]; unfold qBucket; norm_num
private lemma cfIS {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α -> Option β) (q : ℕ)
    (hf : ∀ b : β, (univ.filter fun a : α => f a = some b).card = q) :
    (univ.filter fun a : α => (f a).isSome).card = Fintype.card β * q := by
  have hm : Set.MapsTo f (↑(univ.filter fun a => (f a).isSome)) (↑((univ : Finset β).map ⟨some, Option.some_injective _⟩)) := fun a ha => by
    rw [mem_coe, mem_filter] at ha; rw [mem_coe, mem_map]; rcases Option.isSome_iff_exists.mp ha.2 with ⟨b, hb⟩; exact ⟨b, mem_univ b, hb.symm⟩
  rw [card_eq_sum_card_fiberwise hm, sum_map]
  have ht : ∀ b : β, ((univ.filter fun a => (f a).isSome).filter fun a => f a = some b).card = q := fun b => by
    rw [<- hf b]; refine congrArg Finset.card ?_; ext a; simp only [mem_filter, mem_univ, true_and]; exact ⟨(·.2), fun e => ⟨by rw [e]; rfl, e⟩⟩
  simp_rw [Function.Embedding.coeFn_mk, ht]; rw [sum_const, card_univ, smul_eq_mul]
theorem card_decodeValid_isSome :
    (univ.filter fun h : BV 256 => (decodeValid h).isSome).card = Fintype.card ValidIdx * qBucket :=
  cfIS decodeValid qBucket card_decodeValid_eq
private def sN : ℕ -> (ℕ -> ℕ) -> ℕ | 0, _ => 0 | n + 1, f => sN n f + f n
private lemma sNe (n : ℕ) (f : ℕ -> ℕ) : sN n f = ∑ i ∈ range n, f i := by
  induction n with | zero => rfl | succ n ih => rw [sN, ih, sum_range_succ]
private lemma sbl {B : ℕ} (c : ℕ -> ℕ) : ∀ n, (∀ i < n, c i < B) -> ∑ i ∈ range n, c i * B ^ i < B ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hc; rw [sum_range_succ, pow_succ]
    have := ih fun i hi => hc i (by om); have hcn : c n + 1 <= B := hc n (by om)
    have : c n * B ^ n + B ^ n <= B ^ n * B := by
      calc c n * B ^ n + B ^ n = (c n + 1) * B ^ n := by ring
        _ <= B * B ^ n := Nat.mul_le_mul_right _ hcn
        _ = B ^ n * B := by ring
    om
private lemma bd {N B : ℕ} (hB : 0 < B) (c : ℕ -> ℕ) (hc : ∀ i < N, c i < B) {w : ℕ} (hw : w < N) :
    (∑ i ∈ range N, c i * B ^ i) / B ^ w % B = c w := by
  have hs : ∑ i ∈ range N, c i * B ^ i = (∑ i ∈ range w, c i * B ^ i) +
      B ^ w * (c w + B * ∑ j ∈ range (N - w - 1), c (w + 1 + j) * B ^ j) := by
    rw [show range N = range (w + 1 + (N - w - 1)) by congr 1; om, sum_range_add, sum_range_succ]
    have hh : ∑ j ∈ range (N - w - 1), c (w + 1 + j) * B ^ (w + 1 + j) =
        B ^ w * (B * ∑ j ∈ range (N - w - 1), c (w + 1 + j) * B ^ j) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_add, pow_add, pow_one]; ring
    rw [hh]; ring
  rw [hs, Nat.add_mul_div_left _ _ (pow_pos hB w), Nat.div_eq_of_lt (sbl c w fun i hi => hc i (by om)),
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc w hw)]
private lemma spf {α : Type} [Fintype α] (s : Finset α) (g : α -> ℕ) (B N : ℕ)
    (hm : ∀ a ∈ s, g a < N) : ∑ a ∈ s, B ^ g a = ∑ m ∈ range N, (s.filter fun a => g a = m).card * B ^ m := by
  rw [<- sum_fiberwise_of_maps_to (g := g) (t := range N) (fun a ha => mem_range.mpr (hm a ha))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, smul_eq_mul]
private def wM : ℕ -> ℕ -> ℕ
  | 0, t => if t = 0 then 1 else 0
  | 1, t => if 1 <= t ∧ t <= 14 then 1 else 0
  | 2, t => if 2 <= t ∧ t <= 28 then min (t - 1) (29 - t) else 0
  | 3, t => if 3 <= t ∧ t <= 42 then ((t - 1) * (t - 2) / 2 + (if 31 <= t then 3 * (t - 29) * (t - 30) / 2 else 0)) - (if 17 <= t then 3 * (t - 15) * (t - 16) / 2 else 0) else 0
  | _, _ => 0
private def c3 : ℕ -> ℕ -> ℕ
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1 | _, _ => 0
private def sF (k s z f : ℕ) : ℕ :=
  if z + f <= k ∧ 15 * f <= s then c3 k z * c3 (k - z) f * wM (k - z - f) (s - 15 * f) else 0
private def sSt (prev : ℕ -> ℕ -> ℕ -> ℕ) (s z f : ℕ) : ℕ :=
  sN 16 fun d => let dz := if d = 0 then 1 else 0; let df := if d = 15 then 1 else 0
    if d <= s ∧ dz <= z ∧ df <= f then prev (s - d) (z - dz) (f - df) else 0
private def sR : ℕ -> ℕ -> ℕ -> ℕ -> ℕ
  | 0, s, z, f => if s = 0 ∧ z = 0 ∧ f = 0 then 1 else 0
  | k + 1, s, z, f => sSt (sR k) s z f
private lemma sRo (k : ℕ) : ∀ s z f, 15 * k < s ∨ k < z ∨ k < f -> sR k s z f = 0 := by
  induction k with
  | zero => intro s z f h; unfold sR; si <;> om
  | succ k ih =>
    intro s z f h; unfold sR sSt; rw [sNe]; refine sum_eq_zero fun d hd => ?_; rw [mem_range] at hd; dsimp only
    by_cases hl : d <= s ∧ (if d = 0 then 1 else 0) <= z ∧ (if d = 15 then 1 else 0) <= f
    · simp only [hl]; exact ih _ _ _ (by split_ifs at hl ⊢ <;> om)
    · simp only [hl, ite_false]
private lemma sFo {k s z f : ℕ} (hk : k <= 3) (h : 15 * k < s ∨ k < z ∨ k < f) : sF k s z f = 0 := by
  unfold sF; split_ifs with h1
  · have : k - z - f = 0 ∨ k - z - f = 1 ∨ k - z - f = 2 ∨ k - z - f = 3 := by om
    rcases this with hm | hm | hm | hm
    · rw [hm]; simp only [wM, show ¬(s - 15 * f = 0) by om, ↓reduceIte, mul_zero]
    · rw [hm]; simp only [wM, show ¬(1 <= s - 15 * f ∧ s - 15 * f <= 14) by om, ↓reduceIte, mul_zero]
    · rw [hm]; simp only [wM, show ¬(2 <= s - 15 * f ∧ s - 15 * f <= 28) by om, ↓reduceIte, mul_zero]
    · rw [hm]; simp only [wM, show ¬(3 <= s - 15 * f ∧ s - 15 * f <= 42) by om, ↓reduceIte, mul_zero]
  · rfl
private lemma sR1 (s z f : ℕ) : sR 1 s z f = sF 1 s z f := by
  by_cases h : s <= 15 ∧ z <= 1 ∧ f <= 1
  · exact (show ∀ a : F 16, ∀ b : F 2, ∀ c : F 2, sR 1 a.val b.val c.val = sF 1 a.val b.val c.val by decide) ⟨s, by om⟩ ⟨z, by om⟩ ⟨f, by om⟩
  · rw [sRo 1 s z f (by om), sFo (by om) (by om)]
private lemma sRs {k : ℕ} (ih : ∀ s z f, sR k s z f = sF k s z f) (s z f : ℕ) :
    sR (k + 1) s z f = sSt (sF k) s z f := by
  unfold sR sSt; rw [sNe, sNe]; refine sum_congr rfl fun d _ => ?_; dsimp only
  by_cases hl : d <= s ∧ (if d = 0 then 1 else 0) <= z ∧ (if d = 15 then 1 else 0) <= f
  · simp only [hl]; exact ih ..
  · simp only [hl, ite_false]
private lemma sR2 (s z f : ℕ) : sR 2 s z f = sF 2 s z f := by
  by_cases h : s <= 30 ∧ z <= 2 ∧ f <= 2
  · rw [sRs sR1]
    exact (show ∀ a : F 31, ∀ b : F 3, ∀ c : F 3, sSt (sF 1) a.val b.val c.val = sF 2 a.val b.val c.val by decide) ⟨s, by om⟩ ⟨z, by om⟩ ⟨f, by om⟩
  · rw [sRo 2 s z f (by om), sFo (by om) (by om)]
private lemma sR3 (s z f : ℕ) : sR 3 s z f = sF 3 s z f := by
  by_cases h : s <= 45 ∧ z <= 3 ∧ f <= 3
  · rw [sRs sR2]
    exact (show ∀ a : F 46, ∀ b : F 4, ∀ c : F 4, sSt (sF 2) a.val b.val c.val = sF 3 a.val b.val c.val by decide) ⟨s, by om⟩ ⟨z, by om⟩ ⟨f, by om⟩
  · rw [sRo 3 s z f (by om), sFo (by om) (by om)]
private def s3 {k : ℕ} (v : F k -> F 16) : ℕ × ℕ × ℕ :=
  (∑ i, (v i).1, ∑ i, if (v i).1 = 0 then 1 else 0, ∑ i, if (v i).1 = 15 then 1 else 0)
private lemma csV (k : ℕ) : ∀ s z f, (univ.filter fun v : F k -> F 16 => s3 v = (s, z, f)).card = sR k s z f := by
  induction k with
  | zero =>
    intro s z f; unfold sR s3; split_ifs with h
    · rw [filter_true_of_mem fun _ _ => by simp [h.1, h.2.1, h.2.2]]; simp
    · rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h'; simp [Prod.mk.injEq] at h'; exact h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩
  | succ k ih =>
    intro s z f; rw [card_eq_sum_card_fiberwise (f := fun v : F (k + 1) -> F 16 => v 0) (t := univ) fun _ _ => mem_univ _]
    unfold sR sSt; rw [sNe, <- Fin.sum_univ_eq_sum_range]; refine sum_congr rfl fun d _ => ?_
    set dz := if d.1 = 0 then 1 else 0; set df := if d.1 = 15 then 1 else 0
    have hb : ((univ.filter fun v : F (k + 1) -> F 16 => s3 v = (s, z, f)).filter (· 0 = d)).card =
        (univ.filter fun v : F k -> F 16 => d.1 + (s3 v).1 = s ∧ dz + (s3 v).2.1 = z ∧ df + (s3 v).2.2 = f).card := by
      refine card_bij (fun v _ i => v i.succ) ?_ ?_ ?_
      · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; simp only [s3, Prod.mk.injEq] at hv ⊢
        rcases hv with ⟨⟨h1, h2, h3⟩, rfl⟩; rw [Fin.sum_univ_succ] at h1 h2 h3; exact ⟨h1, h2, h3⟩
      · intro v1 h1 v2 h2 ht; simp only [mem_filter, mem_univ, true_and] at h1 h2
        funext i; exact Fin.cases (h1.2.trans h2.2.symm) (fun j => congrFun ht j) i
      · intro v hv; refine ⟨Fin.cons d v, ?_, funext fun _ => rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hv ⊢; simp only [s3, Prod.mk.injEq] at hv ⊢
        exact ⟨⟨by rw [Fin.sum_univ_succ]; exact hv.1, by rw [Fin.sum_univ_succ]; exact hv.2.1, by rw [Fin.sum_univ_succ]; exact hv.2.2⟩, rfl⟩
    rw [hb]; dsimp only
    by_cases hl : d.1 <= s ∧ dz <= z ∧ df <= f
    · simp only [hl]; rw [<- ih (s - d.1) (z - dz) (f - df)]
      refine congrArg Finset.card ?_; ext v; simp only [mem_filter, mem_univ, true_and]
      rcases s3 v with ⟨a, b, c⟩; simp only [Prod.mk.injEq]; om
    · simp only [hl, ite_false]; rw [card_eq_zero, filter_eq_empty_iff]; intro v _ hv; om
private def wzS (d0 s z f : ℕ) : ℕ × ℕ :=
  let wT := d0 + s + 2 * (if d0 = 0 ∧ z = 3 then 1 else 4 - z)
  let wT2 := (15 - d0) + (45 - s) + 2 * (4 - f)
  if wT <= wT2 then (wT + 1, (if d0 = 0 then 1 else 0) + z) else (wT2 + 1, f)
private lemma nz_z (a : ℕ) : (if 0 < a then 1 else 0) + (if a = 0 then 1 else 0) = 1 := by si <;> om
private lemma wzV (d0 : F 8) (v : F 3 -> F 16) :
    let c : F 32768 := ⟨d0.1 + 8 * (v 0).1 + 128 * (v 1).1 + 2048 * (v 2).1, by
      have := d0.2; have := (v 0).2; have := (v 1).2; have := (v 2).2; om⟩
    (w4 c, z4 c) = wzS d0.1 (s3 v).1 (s3 v).2.1 (s3 v).2.2 := by
  dsimp only [w4, z4, zCount4, decode4Nat, wzS, s3]
  have hd0 := d0.2; have h1 := (v 0).2; have h2 := (v 1).2; have h3 := (v 2).2
  have e : (d0.1 + 8 * (v 0).1 + 128 * (v 1).1 + 2048 * (v 2).1) % 8 = d0.1 ∧
      (d0.1 + 8 * (v 0).1 + 128 * (v 1).1 + 2048 * (v 2).1) / 8 % 16 = (v 0).1 ∧
      (d0.1 + 8 * (v 0).1 + 128 * (v 1).1 + 2048 * (v 2).1) / 128 % 16 = (v 1).1 ∧
      (d0.1 + 8 * (v 0).1 + 128 * (v 1).1 + 2048 * (v 2).1) / 2048 % 16 = (v 2).1 := by om
  simp only [e.1, e.2.1, e.2.2.1, e.2.2.2, Fin.sum_univ_three]
  set a0 := d0.1; set a1 := (v 0).1; set a2 := (v 1).1; set a3 := (v 2).1
  set z := (if a1 = 0 then 1 else 0) + (if a2 = 0 then 1 else 0) + (if a3 = 0 then 1 else 0)
  set f := (if a1 = 15 then 1 else 0) + (if a2 = 15 then 1 else 0) + (if a3 = 15 then 1 else 0)
  have hz3 : (a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ↔ z = 3 := by dsimp only [z]; si <;> om
  have hw1 : wBlkHint a0 a1 a2 a3 = a0 + (a1 + a2 + a3) + 2 * (if a0 = 0 ∧ z = 3 then 1 else 4 - z) := by
    have := nz_z a1; have := nz_z a2; have := nz_z a3; unfold wBlkHint
    by_cases h0 : a0 = 0 ∧ z = 3
    · have ha : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := ⟨h0.1, hz3.mpr h0.2⟩; simp [h0, ha]
    · have ha : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) := fun h => h0 ⟨h.1, hz3.mp h.2⟩
      simp only [h0, ha, ↓reduceIte]; clear e; om
  have hw2 : wBlkHint (15 - a0) (15 - a1) (15 - a2) (15 - a3) = (15 - a0) + (45 - (a1 + a2 + a3)) + 2 * (4 - f) := by
    have := nz_z (15 - a1); have := nz_z (15 - a2); have := nz_z (15 - a3)
    have hf : ∀ a < 16, (if 15 - a = 0 then 1 else 0) = if a = 15 then 1 else 0 := fun _ _ => by si <;> om
    have := hf a1 h1; have := hf a2 h2; have := hf a3 h3
    unfold wBlkHint; simp only [show ¬(15 - a0 = 0 ∧ 15 - a1 = 0 ∧ 15 - a2 = 0 ∧ 15 - a3 = 0) by om, ↓reduceIte]; clear e; om
  by_cases hle : a0 + (a1 + a2 + a3) + 2 * (if a0 = 0 ∧ z = 3 then 1 else 4 - z) <= (15 - a0) + (45 - (a1 + a2 + a3)) + 2 * (4 - f)
  · simp only [hle, show wBlkHint a0 a1 a2 a3 <= wBlkHint (15 - a0) (15 - a1) (15 - a2) (15 - a3) by rw [hw1, hw2]; exact hle, ↓reduceIte]
    exact Prod.ext (congrArg (· + 1) hw1) (by dsimp only [z]; clear e; om)
  · simp only [hle, show ¬(wBlkHint a0 a1 a2 a3 <= wBlkHint (15 - a0) (15 - a1) (15 - a2) (15 - a3)) by rw [hw1, hw2]; exact hle, ↓reduceIte]
    exact Prod.ext (congrArg (· + 1) hw2) (by dsimp only [f]; clear e; si <;> om)
private def kB : ℕ := 2 ^ 128
private def pB (z : ℕ) : ℕ :=
  sN 46 fun s => sN 4 fun zs => sN 4 fun fs =>
    let cnt := sF 3 s zs fs
    if cnt = 0 then 0 else
      sN 8 fun d0 => let wz := wzS d0 s zs fs; if wz.2 = z then cnt * kB ^ wz.1 else 0
private structure P6 where
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
private def P6.get (P : P6) : ℕ -> ℕ | 0 => P.p0 | 1 => P.p1 | 2 => P.p2 | 3 => P.p3 | 4 => P.p4 | _ => P.p5
private def P6.mul (A B : P6) : P6 :=
  ⟨A.p0 * B.p0, A.p0 * B.p1 + A.p1 * B.p0, A.p0 * B.p2 + A.p1 * B.p1 + A.p2 * B.p0,
   A.p0 * B.p3 + A.p1 * B.p2 + A.p2 * B.p1 + A.p3 * B.p0,
   A.p0 * B.p4 + A.p1 * B.p3 + A.p2 * B.p2 + A.p3 * B.p1 + A.p4 * B.p0,
   A.p0 * B.p5 + A.p1 * B.p4 + A.p2 * B.p3 + A.p3 * B.p2 + A.p4 * B.p1 + A.p5 * B.p0⟩
private lemma P6.get_mul (A B : P6) {z : ℕ} (hz : z < 6) :
    (A.mul B).get z = ∑ z1 ∈ range (z + 1), A.get z1 * B.get (z - z1) := by
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by om
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [P6.mul, P6.get, sum_range_succ]
private def kP1 : P6 := ⟨pB 0, pB 1, pB 2, pB 3, pB 4, pB 5⟩
private def kP2 : P6 := kP1.mul kP1
private def kP4 : P6 := kP2.mul kP2
private def kP8 : P6 := kP4.mul kP4
private def mK : ℕ :=
  sN 4 fun dz => let p := kP8.get (dz + 2); sN 16 fun dw8 => ((p / kB ^ (206 - (dw8 + 4))) % kB) * d8C (dw8 + 4)
private lemma mKe : mK = mVal := rfl
private def gP4 (k z : ℕ) : ℕ :=
  ∑ f : F k -> F 32768, if (∑ i : F k, z4 (f i)) = z then kB ^ (∑ i : F k, w4 (f i)) else 0
private def cP4 (k w z : ℕ) : ℕ :=
  (univ.filter fun f : F k -> F 32768 => (∑ i, w4 (f i)) = w ∧ (∑ i, z4 (f i)) = z).card
private lemma gPc (k z : ℕ) : gP4 k z = ∑ w ∈ range (39 * k + 1), cP4 k w z * kB ^ w := by
  unfold gP4 cP4; rw [<- sum_filter, spf _ _ _ (39 * k + 1) fun f _ => by
    have : ∑ i : F k, w4 (f i) <= k * 39 := (sum_le_sum fun i _ => (w4_bounds (f i)).2).trans_eq (by simp)
    om]
  refine sum_congr rfl fun w _ => congrArg (· * _) (congrArg card (by ext f; simp [and_comm]))
private lemma gPa (k1 k2 z : ℕ) :
    gP4 (k1 + k2) z = ∑ z1 ∈ range (z + 1), gP4 k1 z1 * gP4 k2 (z - z1) := by
  let e : (F (k1 + k2) -> F 32768) ≃ (F k1 -> F 32768) × (F k2 -> F 32768) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)
  have hs : ∀ f (g : F 32768 -> ℕ), ∑ i, g (f i) = (∑ i, g ((e f).1 i)) + ∑ i, g ((e f).2 i) :=
    fun f g => by rw [<- Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; rfl
  unfold gP4; rw [<- Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [hs (e.symm _), e.apply_symm_apply, sum_mul, mul_sum, mul_ite, ite_mul, zero_mul, mul_zero, <- pow_add]
  symm; rw [sum_comm]; refine sum_congr rfl fun f1 _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun f2 _ => ?_
  by_cases h : (∑ i, z4 (f1 i)) + ∑ i, z4 (f2 i) = z
  · simp only [h, ↓reduceIte]; rw [sum_eq_single (∑ i, z4 (f1 i))]
    · simp [show z - ∑ i, z4 (f1 i) = ∑ i, z4 (f2 i) by om]
    · intro z1 _ hne; simp [Ne.symm hne]
    · intro hm; simp only [mem_range] at hm; om
  · simp only [h, ↓reduceIte]; exact sum_eq_zero fun z1 hz1 => by rw [mem_range] at hz1; si <;> om
private lemma gP1 (z : ℕ) : gP4 1 z = pB z := by
  let e1 : (F 1 -> F 32768) ≃ F 32768 := ⟨(· 0), fun c _ => c, fun _ => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
  let e2 : F 8 × (F 3 -> F 16) ≃ F 32768 :=
    ⟨fun p => ⟨p.1.val + 8 * (p.2 0).val + 128 * (p.2 1).val + 2048 * (p.2 2).val, by
        have := p.1.isLt; have := (p.2 0).isLt; have := (p.2 1).isLt; have := (p.2 2).isLt; om⟩,
      fun c => (⟨c.val % 8, by om⟩, fun i => match i with
        | ⟨0, _⟩ => ⟨(c.val / 8) % 16, by om⟩ | ⟨1, _⟩ => ⟨(c.val / 128) % 16, by om⟩ | ⟨2, _⟩ => ⟨(c.val / 2048) % 16, by om⟩),
      fun ⟨d0, v⟩ => Prod.ext (Fin.ext (by have := d0.isLt; have := (v 0).isLt; have := (v 1).isLt; have := (v 2).isLt; dsimp only; om))
        (funext fun i => by
          have := d0.isLt; have := (v 0).isLt; have := (v 1).isLt; have := (v 2).isLt
          fin_cases i <;> exact Fin.ext (by dsimp only; (first | change _ = (v 0).val | change _ = (v 1).val | change _ = (v 2).val); om)),
      fun c => Fin.ext (by have := c.isLt; dsimp only; om)⟩
  unfold gP4 pB; rw [<- Equiv.sum_comp e1.symm]
  simp_rw [show ∀ c : F 32768, (∑ i : F 1, z4 (e1.symm c i)) = z4 c from fun _ => Fin.sum_univ_one _,
    show ∀ c : F 32768, (∑ i : F 1, w4 (e1.symm c i)) = w4 c from fun _ => Fin.sum_univ_one _]
  rw [<- Equiv.sum_comp e2, Fintype.sum_prod_type, sum_comm,
    <- sum_fiberwise_of_maps_to (g := s3) (t := range 46 ×ˢ range 4 ×ˢ range 4) (fun v _ => by
      simp only [mem_product, mem_range, s3, Fin.sum_univ_three]
      have := (v 0).2; have := (v 1).2; have := (v 2).2; si <;> om)]
  simp_rw [sum_product, sNe]
  refine sum_congr rfl fun s _ => sum_congr rfl fun zs _ => sum_congr rfl fun fs _ => ?_
  have hp : ∀ v ∈ univ.filter (fun v => s3 v = (s, zs, fs)),
      (∑ d0 : F 8, if z4 (e2 (d0, v)) = z then kB ^ w4 (e2 (d0, v)) else 0) =
      ∑ d0 : F 8, let wz := wzS d0.1 s zs fs; if wz.2 = z then kB ^ wz.1 else 0 := fun v hv =>
    sum_congr rfl fun d0 _ => by
      have h := wzV d0 v; rw [(mem_filter.mp hv).2] at h
      have hw : w4 (e2 (d0, v)) = (wzS d0.1 s zs fs).1 := congrArg Prod.fst h
      have hz' : z4 (e2 (d0, v)) = (wzS d0.1 s zs fs).2 := congrArg Prod.snd h
      rw [hw, hz']
  rw [sum_congr rfl hp, sum_const, smul_eq_mul, csV, sR3]; dsimp only
  split_ifs with h0; · rw [h0, zero_mul]
  · rw [<- Fin.sum_univ_eq_sum_range, mul_sum]; refine sum_congr rfl fun d0 _ => by si <;> simp
private lemma k8e {z : ℕ} (hz : z < 6) : kP8.get z = gP4 8 z := by
  have step : ∀ (A B : P6) k1 k2, (∀ z < 6, A.get z = gP4 k1 z) -> (∀ z < 6, B.get z = gP4 k2 z) ->
      ∀ z < 6, (A.mul B).get z = gP4 (k1 + k2) z := fun A B k1 k2 hA hB z hz => by
    rw [A.get_mul B hz, gPa]; exact sum_congr rfl fun z1 h1 => by rw [mem_range] at h1; rw [hA _ (by om), hB _ (by om)]
  have h1 : ∀ z < 6, kP1.get z = gP4 1 z := fun z hz => by
    rw [gP1]; have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by om
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact step kP4 kP4 4 4 (step kP2 kP2 2 2 (step kP1 kP1 1 1 h1 h1) (step kP1 kP1 1 1 h1 h1))
    (step kP2 kP2 2 2 (step kP1 kP1 1 1 h1 h1) (step kP1 kP1 1 1 h1 h1)) z hz
private lemma cff {α β : Type} [Fintype α] [DecidableEq β] (p : α -> Prop) [DecidablePred p]
    (f : α -> β) (t : Finset β) (ht : ∀ a : α, p a -> f a ∈ t) :
    (univ.filter p).card = ∑ b ∈ t, ((univ.filter p).filter (fun a => f a = b)).card :=
  card_eq_sum_card_fiberwise fun a ha => by rw [mem_coe, mem_filter] at ha; exact mem_coe.mpr (ht a ha.2)
private lemma ici (a n : ℕ) : Ico a (a + n) = (range n).image (· + a) := by
  ext x; simp only [mem_Ico, mem_image, mem_range]; exact ⟨fun ⟨_, _⟩ => ⟨x - a, by om, by om⟩, fun ⟨_, _, _⟩ => by om⟩
private lemma cvK : Fintype.card ValidIdx = mK := by
  rw [Fintype.card_subtype]; unfold mK; simp_rw [sNe]
  rw [cff (p := fun x : Idx => wTot x = wTarget ∧ zLo <= zTot x ∧ zTot x <= zHi)
    (f := fun x : Idx => (zTot x, w8 x.2)) (t := Ico 2 6 ×ˢ Ico 4 20)
    (fun x hx => by have := w8_bounds x.2; rw [mem_product, mem_Ico, mem_Ico]; unfold zLo zHi at hx; om),
    sum_product, ici 2 4, sum_image (fun _ _ _ _ h => by om)]
  refine sum_congr rfl fun dz hdz => ?_; rw [mem_range] at hdz
  rw [ici 4 16, sum_image (fun _ _ _ _ h => by om)]
  refine sum_congr rfl fun dw8 hdw8 => ?_; rw [mem_range] at hdw8
  have hpr : ((univ.filter fun x : Idx => wTot x = wTarget ∧ zLo <= zTot x ∧ zTot x <= zHi).filter
      fun x => (zTot x, w8 x.2) = (dz + 2, dw8 + 4)).card = cP4 8 (wTarget - (dw8 + 4)) (dz + 2) * d8C (dw8 + 4) := by
    unfold cP4; rw [<- cw8 (dw8 + 4) (by om), <- card_product]; refine congrArg Finset.card ?_
    ext ⟨f, c8⟩; have := w8_bounds c8; simp only [mem_filter, mem_univ, true_and, mem_product, Prod.mk.injEq]
    unfold wTot zTot zLo zHi wTarget; dsimp only; constructor <;> intro h <;> om
  rw [hpr, k8e (by om), gPc]
  refine congrArg (· * d8C (dw8 + 4)) ?_
  exact (bd (N := 39 * 8 + 1) (B := kB) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    (fun w => cP4 8 w (dz + 2)) (fun w _ => by
      have : cP4 8 w (dz + 2) <= Fintype.card (F 8 -> F 32768) := card_le_univ _
      simp only [Fintype.card_fun, Fintype.card_fin] at this; unfold kB; om) (by unfold wTarget; om)).symm
theorem card_validIdx_eq : Fintype.card ValidIdx = mVal := cvK.trans mKe
theorem mVal_mul_qBucket_lt : mVal * qBucket < 2 ^ 256 := by unfold mVal qBucket; norm_num
private lemma edl {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d <= c * b) : (a : R) / b <= (c : R) / d := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb) (natCast_ne_top _), div_eq_mul_inv, mul_comm (c : R), mul_assoc,
    mul_comm ((d : R)⁻¹), <- div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd)) (Or.inl (natCast_ne_top _))]
  exact_mod_cast h
private lemma od2 (k : ℕ) : (1 : R) / (2 ^ k : R) = ((1 : ℕ) : R) / ((2 ^ k : ℕ) : R) := by simp
private lemma ad2 {a b p q : ℕ} (h : p <= q) :
    (a : R) / ((2 ^ p : ℕ) : R) + (b : R) / ((2 ^ q : ℕ) : R) = ((a * 2 ^ (q - p) + b : ℕ) : R) / ((2 ^ q : ℕ) : R) := by
  have hs : ((2 ^ q : ℕ) : R) = ((2 ^ p : ℕ) : R) * ((2 ^ (q - p) : ℕ) : R) := by
    rw [<- Nat.cast_mul, <- pow_add, Nat.add_sub_of_le h]
  rw [Nat.cast_add, ENNReal.add_div, Nat.cast_mul, hs, ENNReal.mul_div_mul_right _ _ (by positivity) (natCast_ne_top _)]
private lemma poq (n a b : ℕ) (hq : 2 * b ^ 2 <= b ^ 2 + (n + 2) * a * b + Nat.choose (n + 2) 2 * a ^ 2) :
    2 * b ^ (n + 2) <= (a + b) ^ (n + 2) := by
  have h3 : ∑ j ∈ range 3, a ^ j * b ^ (n + 2 - j) * Nat.choose (n + 2) j =
      b ^ n * (b ^ 2 + (n + 2) * a * b + Nat.choose (n + 2) 2 * a ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
      show n + 2 - 0 = n + 2 from rfl, show n + 2 - 1 = n + 1 by om, show n + 2 - 2 = n by om,
      pow_zero, one_mul, mul_one, pow_succ]; ring
  calc 2 * b ^ (n + 2) = b ^ n * (2 * b ^ 2) := by rw [pow_add]; ring
    _ <= b ^ n * _ := Nat.mul_le_mul_left _ hq
    _ = ∑ j ∈ range 3, a ^ j * b ^ (n + 2 - j) * Nat.choose (n + 2) j := h3.symm
    _ <= ∑ j ∈ range (n + 3), a ^ j * b ^ (n + 2 - j) * Nat.choose (n + 2) j := sum_le_sum_of_subset (range_mono (by om))
    _ = (a + b) ^ (n + 2) := (add_pow a b (n + 2)).symm
theorem bernoulli_signing_failure :
    (((2 ^ 256 - mVal * qBucket : ℕ) : R) / ((2 ^ 256 : ℕ) : R)) ^ (2 ^ 20) <= 1 / (2 ^ signingFailureBits : R) := by
  have hf : ((2 ^ 256 - mVal * qBucket : ℕ) : R) / ((2 ^ 256 : ℕ) : R) <= ((2096958 : ℕ) : R) / ((2 ^ 21 : ℕ) : R) :=
    edl (by positivity) (by positivity) (by unfold mVal qBucket; norm_num)
  have h8 : 2 * 2096958 ^ 8192 <= (2 ^ 21) ^ 8192 := by
    rw [show (2 ^ 21 : ℕ) = 194 + 2096958 by norm_num, show (8192 : ℕ) = 8190 + 2 from rfl]
    exact poq 8190 194 2096958 (by rw [Nat.choose_two_right]; norm_num)
  have hp : 2 ^ 128 * 2096958 ^ (2 ^ 20) <= (2 ^ 21) ^ (2 ^ 20) := by
    have h1 := Nat.pow_le_pow_left h8 128; have he : 8192 * 128 = 2 ^ 20 := by decide
    have hm1 : (2 * 2096958 ^ 8192) ^ 128 = 2 ^ 128 * 2096958 ^ (2 ^ 20) := by rw [mul_pow, <- pow_mul, he]
    have hm2 : ((2 ^ 21) ^ 8192) ^ 128 = (2 ^ 21) ^ (2 ^ 20) := by rw [<- pow_mul, he]
    rw [hm1, hm2] at h1; exact h1
  refine (pow_le_pow_left' hf (2 ^ 20)).trans ?_
  rw [div_eq_mul_inv, mul_pow, <- ENNReal.inv_pow, <- div_eq_mul_inv, <- Nat.cast_pow, <- Nat.cast_pow, od2]
  exact edl (pow_ne_zero _ (pow_ne_zero _ (by decide))) (pow_ne_zero _ (by decide))
    (by unfold signingFailureBits; rw [one_mul, mul_comm]; exact hp)
noncomputable def kappa : R := 1 / (2 ^ securityBits : R)
theorem chain_charge_le : (510 : R) / ((2 ^ 137 : ℕ) : R) + (476 : R) / ((2 ^ 137 : ℕ) : R) + (34 : R) / ((2 ^ 256 : ℕ) : R) <= kappa := by
  unfold kappa securityBits
  rw [<- ENNReal.add_div, show (510 : R) + 476 = ((986 : ℕ) : R) by norm_num, show (34 : R) = ((34 : ℕ) : R) from rfl,
    ad2 (by om), od2]
  exact edl (by positivity) (by positivity) (by norm_num)
private lemma npR {a b : ℕ} (h : a <= b) : ((2 ^ a : ℕ) : R) <= ((2 ^ b : ℕ) : R) :=
  Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) h)
theorem root_charge_le : (1 : R) / ((2 ^ 8704 : ℕ) : R) + (1 : R) / ((2 ^ 128 : ℕ) : R) <= (17 : R) * kappa := by
  unfold kappa securityBits
  have h1 : (1 : R) / ((2 ^ 8704 : ℕ) : R) <= (1 : R) / ((2 ^ 128 : ℕ) : R) := ENNReal.div_le_div_left (npR (by decide)) 1
  refine (add_le_add h1 le_rfl).trans ?_
  rw [<- ENNReal.add_div, one_add_one_eq_two, mul_one_div, show (2 : R) = ((2 : ℕ) : R) from rfl,
    show (17 : R) = ((17 : ℕ) : R) from rfl, <- Nat.cast_pow]
  exact edl (by positivity) (by positivity) (by norm_num)
theorem stageA_enc_charge_le : (1 : R) / ((2 ^ 144 : ℕ) : R) + (qBucket : R) / ((2 ^ 256 : ℕ) : R) <= kappa := by
  unfold kappa securityBits qBucket
  rw [od2, show (1 : R) / ((2 ^ 144 : ℕ) : R) = ((1 : ℕ) : R) / ((2 ^ 144 : ℕ) : R) by simp, ad2 (by om)]
  exact edl (by positivity) (by positivity) (by norm_num)
theorem stageB_enc_charge_le : (qBucket : R) / ((2 ^ 256 : ℕ) : R) <= kappa := le_trans le_add_self stageA_enc_charge_le
theorem keygen_coll_lt : (147696 : R) / ((2 ^ 137 : ℕ) : R) < (527 : R) * kappa := by
  unfold kappa securityBits
  have h2 : (527 : R) * (1 / (2 ^ 127 : R)) = ((527 * 1024 : ℕ) : R) / ((2 ^ 137 : ℕ) : R) := by
    have hpow : ((2 ^ 137 : ℕ) : R) = (2 ^ 127 : R) * ((1024 : ℕ) : R) := by norm_cast
    rw [mul_one_div, hpow, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by norm_num) (by simp)]; norm_cast
  rw [h2]; exact ENNReal.div_lt_div_right (by norm_num) (by simp) (by norm_cast)
end OtsRiscvHint309
end
section
open OptimalOTS OptimalOTS.OracleAlgorithm OracleSpec OracleComp ENNReal Finset
namespace OtsRiscvHint309
local notation "B"=>BitVec
local notation "H"=>BitVec hashBits
local notation "O"=>OracleComp Spec
local notation "R"=>ENNReal
local notation "oh"=>@OptimalOTS.hash
local notation "C"=>CostAtMost
local notation:max "x7" y:arg => BitVec.extractLsb' 0 137 y
private abbrev f34:=List.finRange 34
private abbrev cqn:=@OracleSpec.QueryCache.cacheQuery_of_ne
private abbrev srg:=@subcache_run_grow
private abbrev cm:=@CostAtMost.mono
private abbrev pb:=@pure_bind
private abbrev bve:=@BitVec.eq_of_getLsbD_eq
private abbrev iqb:=@isQueryBound_query_bind_iff
private abbrev sim (oa:O a) (c:Cache):=(simulateQ oracleImpl oa).run c
private abbrev S (x:a) (c':Cache) (oa:O a) (c:Cache):=(x,c') ∈ support (sim oa c)
local macro "bo" : term => `(by omega)
theorem length_toBits {n:ℕ} (x:B n):(toBits x).length=n:=by simp[toBits]
theorem getElem?_toBits {n i:ℕ} (x:B n) (hi:i<n):(toBits x)[i]?=some (x.getLsbD i):=by simp[toBits,hi]
theorem getLsbD_ofBits (n:ℕ) (l:List Bool) (i:ℕ):(ofBits n l).getLsbD i=(decide (i<n) && l[i]?.getD false):=by
 let f (l:List Bool):=l.foldr (fun (b:Bool) (a:ℕ)=>b.toNat+2*a) 0
 have h:∀ l i, (f l).testBit i=l[i]?.getD false:=List.rec (by simp[f]) fun b bs ih=>by
  rintro (_|i)
  · cases b <;> simp[f,Nat.testBit_zero]
  · simpa[f,Nat.testBit_succ,show (b.toNat+2*f bs)/2=f bs by cases b <;> simp;omega] using ih i
 rw[ofBits,BitVec.getLsbD_ofNat,h]
theorem ofBits_take_append {n:ℕ} (x:B n) (rest:List Bool):ofBits n ((toBits x ++ rest).take n)=x:=by
 rw[List.take_append_of_le_length (length_toBits x).ge,List.take_of_length_le (length_toBits x).le]
 exact bve fun i hi=>by rw[getLsbD_ofBits,decide_eq_true hi,Bool.true_and,getElem?_toBits x hi];rfl
private lemma dt (x:B n) (r:List Bool):(toBits x ++ r).drop n=r:=by
 rw[List.drop_append_of_le_length (length_toBits x).ge,List.drop_of_length_le (length_toBits x).le,List.nil_append]
def decodeValidH (h:H):Option ValidIdx:=decodeValid h
local notation "dH"=>decodeValidH
def packTops (tops:Fin 34->H):B 8704:=ofBits 8704 ((List.finRange 34).flatMap fun k=>toBits (tops k))
theorem getLsbD_packTops (tops:Fin 34->H) (i:ℕ) (hi:i<8704):(packTops tops).getLsbD i=(tops ⟨i/256,bo⟩).getLsbD (i%256):=by
 unfold packTops;rw[getLsbD_ofBits,decide_eq_true hi,Bool.true_and]
 have hf:∀ (l:List (Fin 34)) j, j<l.length*256->(l.flatMap fun k=>toBits (tops k))[j]?=l[j/256]?.map fun k=>(tops k).getLsbD (j%256):=
  List.rec (fun _ h=>by simp at h) fun k ks ih j h=>by
   simp only[List.flatMap_cons];have l:(toBits (tops k)).length=256:=length_toBits _
   by_cases h0:j<256
   · rw[List.getElem?_append_left (l ▸ h0),getElem?_toBits (tops k) h0,Nat.div_eq_of_lt h0,Nat.mod_eq_of_lt h0];simp
   · rw[List.getElem?_append_right bo,l,ih (j-256) (by simp at h;omega),show j/256=(j-256)/256+1 from bo,show j%256=(j-256)%256 from bo];simp
 rw[hf _ i (by simp;omega),show (List.finRange 34)[i/256]?=some ⟨i/256,bo⟩ by simp[show i/256<34 from bo]];rfl
theorem packTops_inj:Function.Injective packTops:=fun t1 t2 h=>funext fun k=>bve fun j hj=>by
 change j<256 at hj
 simpa[getLsbD_packTops _ _ (show 256*k.1+j<8704 from bo),show (256*k.1+j)/256=k.1 from bo,show (256*k.1+j)%256=j from bo] using congrArg (·.getLsbD (256*k.1+j)) h
structure KeyRec where
 seeds:Fin 34->B 137
 chainH:Fin 34->Fin 15->H
 rootH:H
local notation "KR"=>KeyRec
def KeyRec.nodeIn (r:KR) (k:Fin 34):Fin 15->B 137|⟨0,_⟩=>r.seeds k|⟨j+1,_⟩=>x7 (r.chainH k ⟨j,bo⟩)
def KeyRec.top (r:KR) (k:Fin 34):H:=r.chainH k ⟨14,bo⟩
def KeyRec.rootIn (r:KR):B 8704:=packTops r.top
def KeyRec.pk (r:KR):PublicKey:=r.rootH.extractLsb' 0 pkBits
def KeyRec.Consistent (r:KR) (c:Cache):Prop:=(∀ (k:Fin 34) (j:Fin 15), c ⟨137,r.nodeIn k j⟩=some (r.chainH k j)) /\ c ⟨8704,r.rootIn⟩=some r.rootH
def genChainSteps (x0:B 137):(n:ℕ)->O (Fin n->H)
 | 0=>pure Fin.elim0
 | n+1=>do let p<-genChainSteps x0 n;let c:B 137:=match n with | 0=>x0 | m+1=>x7 (p ⟨m,bo⟩);let y<-oh c;pure (Fin.snoc p y)
def genChains:(n:ℕ)->O ((Fin n->B 137) × (Fin n->Fin 15->H))
 | 0=>pure (Fin.elim0,Fin.elim0)
 | n+1=>do let (s,h)<-genChains n;let x<-sampleBits 137;let c<-genChainSteps x 15;pure (Fin.snoc s x,Fin.snoc h c)
def hintedKeygen:O (PublicKey × KR):=do let (s,c)<-genChains 34;let rh<-oh (packTops fun k=>c k ⟨14,bo⟩);let r:KR:=⟨s,c,rh⟩;pure (r.pk,r)
def encodeChainPayload (r:KR) (x:Idx) (k:Fin 34):List Bool:=
 let d:=cutOfIdx x k;if hd:d=0 then toBits (r.top k) else toBits (r.nodeIn k ⟨15-d,by have:=cutOfIdx_lt x k;omega⟩)
local notation "eP"=>encodeChainPayload
def encodeSig (nonce:B 164) (r:KR) (x:Idx):Signature:=toBits nonce ++ (List.finRange 34).flatMap (eP r x)
local notation "eS"=>encodeSig
def mkNonce (ctr:B 20) (salt:B 144):B 164:=ctr ++ salt
def encInput (nonce:B 164) (m:Message):B 420:=nonce ++ m
private lemma aI {x1 x2:B a} {y1 y2:B b} (h:x1 ++ y1=x2 ++ y2):x1=x2 /\ y1=y2:=by
 have g j:=congrArg (·.getLsbD j) h;simp only[BitVec.getLsbD_append] at g
 exact ⟨bve fun i _=>by simpa[show ¬(b+i<b) from bo,show b+i-b=i from bo] using g (b+i),bve fun i hi=>by simpa[hi] using g i⟩
theorem mkNonce_inj {c1 c2:B 20} {s1 s2:B 144} (h:mkNonce c1 s1=mkNonce c2 s2):c1=c2 /\ s1=s2:=aI h
theorem encInput_inj {n1 n2:B 164} {m1 m2:Message} (h:encInput n1 m1=encInput n2 m2):n1=n2 /\ m1=m2:=aI (b:=msgBits) h
def signLoop (r:KR) (m:Message) (salt:B 144):ℕ->O (Option Signature)
 | 0=>pure none
 | k+1=>do
  let n:=mkNonce (BitVec.ofNat 20 (2^20-(k+1))) salt;let h<-oh (encInput n m)
  match dH h with | some v=>pure (some (eS n r v.1)) | none=>signLoop r m salt k
local notation "sL"=>signLoop
def hintedSign (r:KR) (m:Message):O (Option Signature):=do let s<-sampleBits 144;sL r m s (2^20)
def evalChain:ℕ->B 137->O H
 | 0,_=>pure 0#hashBits
 | 1,x=>oh x
 | d+2,x=>do let y<-oh x;evalChain (d+1) (x7 y)
def evalChainsList (x:Idx):List (Fin 34)->List Bool->O (List H)
 | [],_=>pure []
 | k::ks,l=>do
  let d:=cutOfIdx x k
  if d=0 then let t:=ofBits hashBits (l.take hashBits);let tl<-evalChainsList x ks (l.drop hashBits);pure (t::tl)
  else let t<-evalChain d (ofBits 137 (l.take 137));let tl<-evalChainsList x ks (l.drop 137);pure (t::tl)
local notation "eL"=>evalChainsList
def hintedVerify (pk:PublicKey) (m:Message) (σ:Signature):O Bool:=do
 if σ.length>maxSignatureBits \/ σ.length<nonceBits then return false
 let n:B 164:=ofBits 164 (σ.take 164);let h<-oh (encInput n m)
 match dH h with
 |none=>return false
 |some v=>
  if σ.length≠expectedSigLen (zTot v.1) then return false
  let tl<-eL v.1 (List.finRange 34) (σ.drop 164);let rh<-oh (packTops fun k=>tl.getD k.1 0#hashBits)
  return decide ((rh.extractLsb' 0 pkBits:PublicKey)=pk)
def hintedScheme:OracleAlgorithm.Scheme where SecretKey:=KR;keygen:=hintedKeygen;sign:=hintedSign;verify:=hintedVerify
open scoped Classical
theorem length_encodeSig (nonce:B 164) (r:KR) (x:Idx):(eS nonce r x).length=expectedSigLen (zTot x):=by
 simp only[encodeSig,expectedSigLen,nonceBits,numChains,wChain,List.length_append,length_toBits,List.length_flatMap]
 have hs:((List.finRange 34).map fun k=>(eP r x k).length).sum=∑ k:Fin 34, (137+(if cutOfIdx x k=0 then 1 else 0)*119):=by
  rw[<- List.sum_ofFn,List.ofFn_eq_map];congr 1;apply List.map_congr_left;intro k _
  unfold encodeChainPayload;dsimp;split_ifs <;> simp[length_toBits];rfl
 rw[hs,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,<- sum_mul,<- zTot_eq_sum_zero];have:=zTot_le x;omega
private lemma qp:(pure x:O a).IsQueryBound s P u:=isQueryBound_pure x s P u
private lemma iqH (h:P (.inr ⟨k,x⟩) s):(oh (x:B k)).IsQueryBound s P u:=by
 unfold OptimalOTS.hash;rw[<- bind_pure (liftM (Spec.query (.inr ⟨k,x⟩)):O H),iqb];exact ⟨h,fun _=>qp⟩
private lemma iqS (h1:∀ t, P (.inl t) s) (h2:∀ t, u (.inl t) s=s) (p:ProbComp a):(liftM p:O a).IsQueryBound s P u:=by
 induction p using OracleComp.inductionOn with
 |pure _=>exact qp
 |query_bind t k ih=>change IsQueryBound (liftM (Spec.query (.inl t)) >>= fun v=>liftM (k v)) s P u;rw[iqb,h2];exact ⟨h1 t,ih⟩
private lemma q0:C (pure x:O a) 0:=qp
private lemma cS n:C (sampleBits n) 0:=iqS (fun _=>Nat.zero_le _) (fun _=>rfl) _
section
variable {oa:O a} {k:a->O b}
private lemma qB (f:s->s) (h1:∀ t x, P t x->P t (f x)) (h2:∀ t x, P t x->u t (f x)=f (u t x))
 (h3:∀ x y, (k x).IsQueryBound (f y) P u):∀ y, oa.IsQueryBound y P u->(oa >>= k).IsQueryBound (f y) P u:=by
 induction oa using OracleComp.inductionOn with
 |pure x=>intro _ _;rw[pb];exact h3 x _
 |query_bind t _ ih=>intro y h;rw[iqb] at h;rw[bind_assoc,iqb];exact ⟨h1 t y h.1,fun v=>h2 t y h.1 ▸ ih v (u t y) (h.2 v)⟩
private lemma iqB (h1:oa.IsQueryBound () P u) (h2:∀ x, (k x).IsQueryBound () P u):(oa >>= k).IsQueryBound () P u:=
 qB id (fun _ _ h=>h) (fun _ _ _=>rfl) (fun x _=>h2 x) () h1
private lemma cB (h1:C oa b1) (h2:∀ x, C (k x) b2) (hb:b1+b2<=b3):C (oa >>= k) b3:=
 cm (qB (·+b2) (fun _ _ h=>h.trans (Nat.le_add_right _ _)) (fun _ _ h=>bo) (fun x _=>cm (h2 x) (Nat.le_add_left _ _)) _ h1) hb
private lemma mb (h:S y c' (oa >>= k) c):∃ x cm, S x cm oa c /\ S y c' (k x) cm:=by
 simpa[S,sim,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] using h
private lemma sb (oa:O a) (k:a->O b) c:sim (oa >>= k) c=sim oa c >>= fun p=>sim (k p.1) p.2:=by rw[sim,simulateQ_bind,StateT.run_bind]
private lemma c0 {f:a->b} (h:C oa b1):C (oa >>= fun x=>pure (f x)) b1:=cB h (fun _=>q0) le_rfl
end
private lemma cH (h:blockCost k=b):C (oh (u:B k)) b:=h ▸ iqH le_rfl
theorem onlyQueryPred_bind {α β:Type} {oa:O α} {k:α->O β} {P:Query->Prop} (h1:OnlyQueryPred oa P) (h2:∀ a, OnlyQueryPred (k a) P):OnlyQueryPred (oa >>= k) P:=iqB h1 h2
theorem onlyQueryPred_hash {k:ℕ} (u:B k) {P:Query->Prop} (hP:P ⟨k,u⟩):OnlyQueryPred (oh u) P:=iqH hP
theorem onlyQueryPred_sampleBits (n:ℕ) (P:Query->Prop):OnlyQueryPred (sampleBits n) P:=iqS (fun _=>trivial) (fun _=>rfl) _
private lemma mp (h:S y c' (pure x) c):y=x /\ c'=c:=by simpa[S,sim,simulateQ_pure,StateT.run_pure] using h
private lemma sp (x:a) c:sim (pure x) c=pure (x,c):=by simp[sim,simulateQ_pure,StateT.run_pure]
theorem cache_holds_hash {k:ℕ} (u:B k) (c c':Cache) (y:H) (h:(y,c') ∈ support ((simulateQ oracleImpl (oh u)).run c)):c' ⟨k,u⟩=some y:=by
 unfold OptimalOTS.hash at h;rw[simulateQ_query] at h;exact cache_holds_answer ⟨k,u⟩ c c' y (by simpa[id_map] using h)
private lemma shS (u:B k) (y:H) (c:Cache) (h:c ⟨k,u⟩=some y):sim (oh u) c=pure (y,c):=by
 unfold OptimalOTS.hash;rw[sim,simulateQ_query];change (id <$> oracleImpl (.inr ⟨k,u⟩)).run c=_;rw[id_map];exact (randomOracle.run_eq _ _).trans (by rw[h])
theorem keygen_consistent {pk:PublicKey} {r:KR} {c c':Cache} (h:((pk,r),c') ∈ support ((simulateQ oracleImpl hintedKeygen).run c)):pk=r.pk /\ r.Consistent c':=by
 let ni (x0:B 137) {n} (f:Fin n->H):Fin n->B 137|⟨0,_⟩=>x0|⟨m+1,_⟩=>x7 (f ⟨m,bo⟩)
 have hs:∀ x0 n c1 f c2, S f c2 (genChainSteps x0 n) c1->∀ j, c2 ⟨137,ni x0 f j⟩=some (f j):=fun x0=>
  Nat.rec (fun _ _ _ _ j=>Fin.elim0 j) fun n ih c1 f c2 hm j=>by
   obtain ⟨p,c1',hp,hr⟩:=mb hm;obtain ⟨y,c2',hy,hpu⟩:=mb hr;obtain ⟨rfl,rfl⟩:=mp hpu
   have sl m (hm:m<n):Fin.snoc (α:=fun _=>H) p y ⟨m,bo⟩=p ⟨m,hm⟩:=Fin.snoc_castSucc (α:=fun _=>H) y p ⟨m,hm⟩
   refine Fin.lastCases ?_ (fun j'=>?_) j
   · rw[Fin.snoc_last];have hc:=cache_holds_hash _ _ _ _ hy;cases n with
     |zero=>exact hc
     |succ m=>dsimp only[ni,Fin.last];rw[sl m bo];exact hc
   · rw[Fin.snoc_castSucc];have ho:=srg _ _ _ _ hy (ih c1 p c1' hp j');rcases j' with ⟨_|m,_⟩
     · exact ho
     · dsimp only[ni,Fin.castSucc_mk];rw[sl m bo];exact ho
 have hc:∀ n c1 p c2, S p c2 (genChains n) c1->∀ k j, c2 ⟨137,ni (p.1 k) (p.2 k) j⟩=some (p.2 k j):=
  Nat.rec (fun _ _ _ _ k=>Fin.elim0 k) fun _ ih c1 p c2 hm k j=>by
   obtain ⟨⟨s,h1⟩,c1',hp,hr1⟩:=mb hm;obtain ⟨x0,c2',hx,hr2⟩:=mb hr1;obtain ⟨ch,_,hch,hpu⟩:=mb hr2;obtain ⟨rfl,rfl⟩:=mp hpu
   refine Fin.lastCases ?_ (fun k'=>?_) k
   · dsimp;rw[Fin.snoc_last,Fin.snoc_last];exact hs x0 15 c2' ch c2 hch j
   · dsimp;rw[Fin.snoc_castSucc,Fin.snoc_castSucc];exact srg _ _ _ _ hch (srg _ _ _ _ hx (ih c1 (s,h1) c1' hp k' j))
 obtain ⟨⟨s,ch⟩,c1,hcs,hr⟩:=mb h;obtain ⟨rh,c2,hrt,hpu⟩:=mb hr;obtain ⟨⟨rfl,rfl⟩,rfl⟩:=mp hpu
 refine ⟨rfl,fun k j=>?_,cache_holds_hash _ _ _ _ hrt⟩;have hkj:=srg _ _ _ _ hrt (hc 34 c (s,ch) c1 hcs k j);rcases j with ⟨_|_,_⟩ <;> exact hkj
private lemma avgLe [Fintype a] [Nonempty a] {f:a->R} {V} (h:∀ x, f x<=V):(∑ x, f x)/(Fintype.card a:R)<=V:=
 (ENNReal.div_le_div_right (sum_le_sum fun x _=>h x) _).trans_eq <| by
  rw[sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,mul_comm (Fintype.card a:R),mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]
theorem hintedScheme_admissible:hintedScheme.Admissible where
 correct:=fun msg=>by
  apply probTrue_eq_zero_of_not_mem;intro hm
  rw[StateT.run'_eq,support_map] at hm;obtain ⟨⟨b,ce⟩,hbc,hb⟩:=hm;cases hb
  obtain ⟨⟨pk,(r:KR)⟩,c1,hkg,hr⟩:=mb hbc;obtain ⟨rfl,hc1⟩:=keygen_consistent hkg
  obtain ⟨os,c2,hsn,hmt⟩:=mb hr;cases os with
  |none=>cases (mp hmt).1
  |some s=>
   set m:=msg r.pk;have hg:=srg _ _ _ _ hsn;have hc2:r.Consistent c2:=⟨fun k j=>hg (hc1.1 k j),hg hc1.2⟩
   obtain ⟨sl,cm,-,hl⟩:=mb (oa:=sampleBits 144) hsn
   have h1:∀ k c0, S (some s) c2 (sL r m sl k) c0->∃ n hv v, c2 ⟨420,encInput n m⟩=some hv /\ dH hv=some v /\ s=eS n r v.1:=
    Nat.rec (fun _ h=>by cases (mp h).1) fun _ ih _ h=>by
     obtain ⟨hv,_,hh,hc⟩:=mb h;cases hd:dH hv with
     |some v=>rw[hd] at hc;obtain ⟨hs,rfl⟩:=mp hc;exact ⟨_,hv,v,cache_holds_hash _ _ _ _ hh,hd,Option.some.inj hs⟩
     |none=>rw[hd] at hc;exact ih _ hc
   obtain ⟨n,hv,v,hca,hdec,rfl⟩:=h1 (2^20) cm hl
   have hec:∀ (k:Fin 34) d (hd:d<15), sim (evalChain (d+1) (r.nodeIn k ⟨15-(d+1),bo⟩)) c2=pure (r.top k,c2):=fun k=>
    Nat.rec (fun _=>shS _ _ _ (hc2.1 k ⟨14,bo⟩)) fun d ih hd=>by
     simp only[evalChain];rw[sb,shS _ _ _ (hc2.1 k ⟨15-(d+2),bo⟩),pb];dsimp
     have:=ih bo;rwa[show (⟨15-(d+1),bo⟩:Fin 15)=⟨15-(d+2)+1,bo⟩ from Fin.ext (by dsimp;omega)] at this
   have hel:∀ ks:List (Fin 34), sim (eL v.1 ks (ks.flatMap (eP r v.1))) c2=pure (ks.map r.top,c2):=
    List.rec (sp [] c2) fun k ks ih=>by
     simp only[List.flatMap_cons,List.map_cons,evalChainsList]
     cases hd:cutOfIdx v.1 k with
     |zero=>simp only[encodeChainPayload,hd,↓reduceIte,↓reduceDIte,ofBits_take_append,dt,sb,ih,pb,sp]
     |succ d=>simp only[encodeChainPayload,hd,Nat.succ_ne_zero,↓reduceIte,↓reduceDIte,ofBits_take_append,dt,sb,hec k d (by have:=cutOfIdx_lt v.1 k;omega),pb,ih,sp]
   have hv':sim (hintedVerify r.pk m (eS n r v.1)) c2=pure (true,c2):=by
    set s:=eS n r v.1;have hl:s.length=expectedSigLen (zTot v.1):=length_encodeSig n r v.1
    have hok:¬(s.length>maxSignatureBits \/ s.length<nonceBits):=by have hle:=hl.trans_le (expectedSigLen_le_max v.2.2.2);unfold expectedSigLen at hl;omega
    unfold hintedVerify
    simp only[hok,↓reduceIte,show ofBits 164 (s.take 164)=n from ofBits_take_append n _,show s.drop 164=f34.flatMap (eP r v.1) from dt n _]
    rw[sb,shS _ hv c2 hca,pb];dsimp;rw[hdec]
    simp only[hl,not_true_eq_false,↓reduceIte,sb,hel,pb,show (fun k:Fin 34=>(f34.map r.top).getD k.1 0#hashBits)=r.top by funext k;simp[f34,List.getD_eq_getElem?_getD,k.2]]
    rw[shS (packTops r.top) r.rootH c2 hc2.2,pb,sp];simp[KeyRec.pk]
   dsimp[hintedScheme] at hmt;obtain ⟨_,_,h1',h2'⟩:=mb hmt
   rw[S,hv',support_pure] at h1';rcases Prod.mk.inj h1' with ⟨rfl,rfl⟩;cases (mp h2').1
 verifyDeterministic:=fun pk m s=>by
  have d1:∀ d x, Deterministic (evalChain d x):=Nat.rec (fun _=>qp) fun | 0,_,_=>iqH rfl | _+1,ih,_=>iqB (iqH rfl) fun _=>ih _
  have d2:∀ x ks r, Deterministic (eL x ks r):=fun x=>List.rec (fun _=>qp) fun k ks ih _=>by
   unfold evalChainsList;dsimp;split_ifs
   · exact iqB (ih _) (fun _=>qp)
   · exact iqB (d1 _ _) fun _=>iqB (ih _) (fun _=>qp)
  dsimp[hintedScheme];unfold hintedVerify;split_ifs
  · exact qp
  · exact iqB (iqH rfl) fun hv=>match dH hv with
     |none=>qp
     |some _=>by
      dsimp;split_ifs
      · exact iqB (d2 _ _ _) fun _=>iqB (iqH rfl) (fun _=>qp)
      · exact qp
 signingFailure:=fun msg=>by
  rw[probTrue_eq_E,E_bind]
  let I (c:Cache):=∀ u:B 420, c ⟨420,u⟩=none;let V:R:=1/(2^signingFailureBits:R)
  have eH {k} (hk:k≠420) (u:B k) {g} (hg:∀ y c', I c'->g y c'<=V) c (hc:I c):E (oh u) c g<=V:=by
   cases h:c ⟨k,u⟩ with
   |some y=>rw[E_hash_some _ y c g h];exact hg y c hc
   |none=>rw[E_hash_none _ c g h,<- card_bitvec 256];exact avgLe fun y=>hg y _ fun v=>by rw[cqn _ _ fun e=>hk (congrArg Sigma.fst e).symm];exact hc v
  have e1 x0:∀ n g, (∀ f c', I c'->g f c'<=V)->∀ c, I c->E (genChainSteps x0 n) c g<=V:=
   Nat.rec (fun _ hg c hc=>by rw[genChainSteps,E_pure];exact hg _ c hc) fun _ ih _ hg c hc=>by
    simp only[genChainSteps,E_bind];exact ih _ (fun _ _ h=>eH bo _ (fun _ _ h'=>by rw[E_pure];exact hg _ _ h') _ h) c hc
  have e2:∀ n g, (∀ p c', I c'->g p c'<=V)->∀ c, I c->E (genChains n) c g<=V:=
   Nat.rec (fun _ hg c hc=>by rw[genChains,E_pure];exact hg _ c hc) fun _ ih _ hg c hc=>by
    rw[genChains,E_bind];exact ih _ (fun _ _ h=>by rw[E_sampleBits_bind,<- card_bitvec 137];exact avgLe fun x=>by rw[E_bind];exact e1 x 15 _ (fun _ _ h'=>by rw[E_pure];exact hg _ _ h') _ h) c hc
  simp only[hintedScheme,hintedKeygen,E_bind]
  refine e2 34 _ (fun _ _ h=>eH bo _ (fun _ c1 hc1=>?_) _ h) ∅ fun _=>rfl
  rw[E_pure];dsimp only;set r:KR:=⟨_,_,_⟩;simp_rw[E_pure];unfold hintedSign;rw[E_sampleBits_bind,<- card_bitvec 144]
  have h0:(univ.filter fun y:B 256=>!(decodeValid y).isSome).card=2^256-mVal*qBucket:=by
   have h1:(univ.filter fun y:B 256=>(decodeValid y).isSome).card+(univ.filter fun y:B 256=>!(decodeValid y).isSome).card=(univ:Finset (B 256)).card:=by
    rw[<- card_union_of_disjoint (disjoint_filter.mpr fun y _ h1 h2=>by simp[h1] at h2)];apply congrArg card;ext y;simp only[mem_union,mem_filter,mem_univ,true_and];cases (decodeValid y).isSome <;> simp
   rw[card_decodeValid_isSome,card_validIdx_eq,card_univ,card_bitvec] at h1;omega
  let d0:R:=((2^256:ℕ):R);let p:R:=((2^256-mVal*qBucket:ℕ):R)/d0
  let q (s:B 144) (n:ℕ):Query:=⟨420,encInput (mkNonce (BitVec.ofNat 20 n) s) (msg r.pk)⟩
  have e3 s:∀ k, k<=2^20->∀ c:Cache, (∀ j, 2^20-k<=j->j<2^20->c (q s j)=none)->E (sL r (msg r.pk) s k) c (fun o _=>if o.isNone=true then 1 else 0)=p^k:=
   Nat.rec (fun _ _ _=>by simp[signLoop,E_pure]) fun k ih hr c hf=>by
    simp only[signLoop];rw[E_hash_bind_none _ _ c _ (hf _ le_rfl bo),pow_succ' p k,show p*p^k=((2^256-mVal*qBucket:ℕ):R)*p^k/d0 from ENNReal.mul_div_right_comm.symm,<- h0,<- nsmul_eq_mul,<- sum_const,sum_filter]
    refine congrArg (·/d0) (sum_congr rfl fun y _=>?_)
    cases hd:decodeValid y with
    |some _=>simp[decodeValidH,hd,E_pure]
    |none=>
     simp only[decodeValidH,hd,Option.isSome_none,Bool.not_false,↓reduceIte];refine ih bo _ fun j hj1 hj2=>?_
     rw[cqn _ _ fun h=>by have:=congrArg BitVec.toNat (mkNonce_inj (encInput_inj (eq_of_heq (Sigma.mk.inj h).2)).1).1;simp at this;omega]
     exact hf j bo hj2
  exact avgLe fun s:B 144=>by rw[e3 s (2^20) le_rfl c1 fun _ _ _=>hc1 _];exact bernoulli_signing_failure
 signatureSize:=fun (r:KR) m s hm=>by
  unfold hintedScheme hintedSign at hm;dsimp at hm;rw[mem_support_bind_iff] at hm;obtain ⟨sl,-,hl⟩:=hm
  have hr:∀ k, some s ∈ support (sL r m sl k)->s.length<=maxSignatureBits:=
   Nat.rec (fun h=>by simp[signLoop] at h) fun _ ih h=>by
    simp only[signLoop] at h;rw[mem_support_bind_iff] at h;obtain ⟨hv,-,hc⟩:=h
    cases hd:dH hv with
    |some v=>rw[hd] at hc;simp at hc;rw[hc,length_encodeSig];exact expectedSigLen_le_max v.2.2.2
    |none=>rw[hd] at hc;exact ih hc
  exact hr (2^20) hl
 rejectsOversized:=fun pk m s hl hm=>by unfold hintedScheme hintedVerify at hm;simp[Or.inl hl] at hm
 keygenCost:=by
  have hs x0 n:C (genChainSteps x0 n) n:=by induction n with | zero=>exact q0 | succ _ ih=>simp only[genChainSteps];exact cB ih (fun _=>c0 (cH blockCost_wChain)) le_rfl
  have hc n:C (genChains n) (15*n):=by induction n with | zero=>exact q0 | succ _ ih=>simp only[genChains];apply cB ih (b2:=15) _ bo;rintro ⟨_,_⟩;apply cB (cS 137) (b2:=15) _ le_rfl;intro x;have h15:=hs x 15;generalize genChainSteps x 15=g at h15 ⊢;exact c0 h15
  unfold hintedScheme hintedKeygen;have h34:=hc 34;generalize genChains 34=g at h34 ⊢;apply cB h34 (b2:=17) _ (by unfold keygenBudget;omega);rintro ⟨_,_⟩;exact c0 (cH blockCost_rootBits)
 signCost:=fun (r:KR) m=>by
  unfold hintedScheme hintedSign;dsimp
  have hl s:∀ k, C (sL r m s k) k:=Nat.rec q0 fun k ih=>by simp only[signLoop];exact cB (b2:=k) (cH blockCost_encBits) (fun hv=>match dH hv with|some _=>qp|none=>ih) bo
  exact cB (cS 144) (fun s=>hl s (2^20)) (by unfold signBudget;omega)
 verifyCost:=fun pk m s=>by
  have hc:∀ d x, C (evalChain d x) d:=Nat.rec (fun _=>q0) fun | 0,_,_=>cH blockCost_wChain | _+1,ih,_=>by unfold evalChain;exact cB (cH blockCost_wChain) (fun _=>ih _) bo
  have hl x:∀ ks r, C (eL x ks r) (15*ks.length):=List.rec (fun _=>q0) fun k ks ih _=>by
   unfold evalChainsList;simp only[List.length_cons];split_ifs
   · exact cB (ih _) (fun _=>q0) bo
   · exact cB (b1:=15) (cm (hc _ _) (by have:=cutOfIdx_lt x k;omega)) (fun _=>c0 (ih _)) bo
  refine cm ?_ (by unfold verifyBudget;omega:528<=verifyBudget)
  unfold hintedScheme hintedVerify;dsimp;split_ifs
  · exact qp
  · exact cB (b2:=527) (cH blockCost_encBits) (fun hv=>match dH hv with
     |none=>qp
     |some v=>by
      dsimp;split_ifs
      · exact cB (hl v.1 _ _) (fun _=>c0 (cH blockCost_rootBits)) (by simp)
      · exact qp) le_rfl
end OtsRiscvHint309
end
section
open OptimalOTS OptimalOTS.OracleAlgorithm OracleSpec OracleComp ENNReal Finset Lean.Parser.Tactic Lean.Parser.Command
open scoped Classical
namespace OtsRiscvHint309
namespace _S
noncomputable section
local macro "N" s:str t:term : command => `(local notation $s:str => $t)
local macro "L" n:ident g:declSig ":=" e:term : command => `(theorem $n $g := $e)
N "B" BitVec
N "H" (BitVec hashBits)
N "O" (OracleComp Spec)
N "R" ENNReal
N "C" CostAtMost
N "K" Cache
N "Z" (∅:Cache)
N "Q" Query
N "Ms" Message
N "T" (Fin 34)
N "J" (Fin 15)
N "dH" decodeValidH
N "KR" KeyRec
N "Op" (Option (B 164×ValidIdx))
N "q1" (Sigma.mk 137:B 137->Q)
N "q4" (Sigma.mk 420:B 420->Q)
N "q8" (Sigma.mk 8704:B 8704->Q)
N "cq" QueryCache.cacheQuery
N "uC" unionCache
N "dC" DisjCache
N "co" cutOfIdx
N "qB" qBucket
N "mV" mVal
N "bC" blockCost
N "ka" kappa
N "HB" hashBits
N "eP" encodeChainPayload
N "eI" encInput
N "hK" hintedKeygen
N "ni" KeyRec.nodeIn
N "tp" KeyRec.top
N "ri" KeyRec.rootIn
N "oh" @OptimalOTS.hash
N "cqs" @QueryCache.cacheQuery_self
N "cH" cache_holds_hash
N "sg" @subcache_run_grow
N "uc" @unionCache_toFn_of_none
N "bv" @BitVec.eq_of_getLsbD_eq
N "gl" @BitVec.getLsbD_append
N "iq" @isQueryBound_query_bind_iff
N "oI" OracleComp.inductionOn
N "fc" @Fintype.card
N "cf" Fintype.card_fin
N "cp" Fintype.card_prod
N "cB" card_bitvec
N "cu" card_univ
N "al" @add_le_add
N "dl" @ENNReal.div_le_div_right
N "os" @Option.some.inj
N "cc" @Classical.choose
N "cs" @Classical.choose_spec
N "cg" congrArg
N "fs" @Fin.snoc
N "fi" @Fin.init
N "fl" @Fin.last
N "jC" Fin.castSucc
N "E0" Fin.elim0
N "se" @Subsingleton.elim
N "il" Or.inl
N "ir" Or.inr
N "lr" le_rfl
N "zl" zero_le
N "gD" List.getD_eq_getElem?_getD
N "tA" true_and
N "aZ" add_zero
N "zA" zero_add
N "aA" add_assoc
N "mA" mul_assoc
N "eL" E_le_const
N "dE" div_eq_mul_inv
N "dT" decide_eq_true
N "bT" Bool.true_and
N "pB" pure_bind
N "bA" bind_assoc
N "mI" ENNReal.mul_inv_cancel
N "nT" natCast_ne_top
N "nZ" Nat.cast_ne_zero.mpr
N "nC" Nat.cast_mul
N "nS" nsmul_eq_mul
N "mO" mul_one_div
N "sC" sum_const
N "sR" (sum_congr rfl)
N "pE" Prod.ext
N "uI" Function.update_idem
N "uD" Function.update
N "mS" mem_support_bind_iff
N "si" Fin.snoc_init_self
N "eB" E_bind
N "ep" E_pure
N "eH" E_hash_bind_none
N "ls" le_self_add
N "la" le_add_self
N "pM" map_eq_bind_pure_comp
N "cN" Nat.cast_add
N "sLs" sum_le_sum
local notation:max "p2" n:arg => ((2^n:ℕ):R)
local macro "bo" : term => `(by omega)
local macro "bs" : term => `(by simp)
N "J4" (⟨14,bo⟩:J)
local macro "uf" f:term : term => `(univ.filter $f)
local macro "so" "[" xs:simpLemma,* "]" l:(location)? : tactic => match l with | some l => `(tactic| simp only [$xs,*] $l:location) | none => `(tactic| simp only [$xs,*])
local macro "sr" "[" xs:simpLemma,* "]" l:(location)? : tactic => match l with | some l => `(tactic| simp only [$xs,*,↓reduceIte,↓reduceDIte] $l:location) | none => `(tactic| simp only [$xs,*,↓reduceIte,↓reduceDIte])
local macro "S" "[" xs:simpLemma,* "]" : tactic => `(tactic| simp [$xs,*])
local macro "W" "[" xs:rwRule,* "]" l:(location)? : tactic => match l with | some l => `(tactic| rw [$xs,*] $l:location) | none => `(tactic| rw [$xs,*])
local macro "U" xs:ident+ l:(location)? : tactic => match l with | some l => `(tactic| unfold $xs:ident* $l:location) | none => `(tactic| unfold $xs:ident*)
local macro "bc" h:ident ":" p:term : tactic => `(tactic| by_cases $h : $p)
local macro "X" t:term : tactic => `(tactic| exact $t)
local macro "F" t:term : tactic => `(tactic| refine $t)
local macro "tr" t:term : tactic => `(tactic| refine ($t).trans ?_)
local macro "ob" p:rcasesPatMed ":=" t:term : tactic => `(tactic| obtain $p := $t)
local macro "rc" x:elimTarget "," p:rcasesPatMed : tactic => `(tactic| rcases $x with $p)
local macro "om" : tactic => `(tactic| omega)
local macro "ds" : tactic => `(tactic| dsimp only)
local macro "sf" : tactic => `(tactic| split_ifs)
abbrev f3:=List.finRange 34
abbrev x7 (y:H):=y.extractLsb' 0 137
abbrev CD (n:ℕ):=(Fin n->B 137)×(Fin n->J->H)
N "D" (CD 34)
abbrev mk (p:D) (z:H):KR:=⟨p.1,p.2,z⟩
abbrev sim (oa:O a) (c:K):=(simulateQ oracleImpl oa).run c
abbrev Sp (x:a) (c':K) (oa:O a) (c:K):=(x,c')∈support (sim oa c)
abbrev b1 (b:Bool) (_:K):R:=if b then 1 else 0
L mb {oa:O a} {k:a->O b}:Sp y c' (oa>>=k) c<->∃ x m, Sp x m oa c/\Sp y c' (k x) m:=by S[Sp,sim,simulateQ_bind,StateT.run_bind,mS]
L mp (h:Sp y c' (pure x) c):y=x/\c'=c:=by simpa[Sp,sim,simulateQ_pure,StateT.run_pure] using h
L mpf (h:Sp true c' (pure false) c):False:=by cases (mp h).1
L bL:∀ b c, b1 b c<=1:=λ b _=>by cases b <;> S[b1]
L E1 {oa:O Bool} {c}:E oa c b1<=1:=eL bL
L p5:p2 HB=p2 256:=rfl
L bc1:bC 137=1:=blockCost_wChain
L bc17:bC 8704=17:=blockCost_rootBits
L qn {c:K} {q q':Q} {y}:q≠q'->(cq c q' y) q=c q:=QueryCache.cacheQuery_of_ne _ _
L s2 {k} {u v:B k} (h:(⟨k,u⟩:Q)=⟨k,v⟩):u=v:=eq_of_heq (Sigma.mk.inj h).2
L n1 {k1 k2} {u1:B k1} {u2:B k2} (h:k1≠k2):(⟨k1,u1⟩:Q)≠⟨k2,u2⟩:=λ e=>h (cg Sigma.fst e)
L n2 {k} {u1 u2:B k} (h:u1≠u2):(⟨k,u1⟩:Q)≠⟨k,u2⟩:=λ e=>h (s2 e)
def I (P:Prop):R:=if P then 1 else 0
L I1 (h:P):1<=I P:=by U I;sr[h];X lr
L Iz (h:¬P):I P=0:=by U I;sr[h]
L Im (h:P->P'):I P<=I P':=by U I;sf;X lr;X absurd (h ‹_›) ‹_›;X zl;X lr
L Io P P':I (P\/P')<=I P+I P':=by U I;bc p:P <;> bc q:P' <;> S[p,q]
section
variable [Fintype a]
L Ie (P:a->Prop):I (∃ i, P i)<=∑ i:a, I (P i):=by U I;split_ifs with h;ob ⟨i,hi⟩:=h;X (I1 hi).trans (single_le_sum (f:=λ j=>I (P j)) (λ _ _=>zl) (mem_univ i));X zl
def A (f:a->R):R:=(∑ x:a, f x)/(fc a:R)
L Ac [Nonempty a] (c:R):A (λ _:a=>c)=c:=by U A;W[sC,cu,nS,dE,mul_comm (fc a:R),mA,mI (nZ Fintype.card_ne_zero) bs,mul_one]
L Am {f g:a->R} (h:∀ x, f x<=g x):A f<=A g:=dl (sLs λ x _=>h x) _
L a1 [Nonempty a] {f:a->R} (h:∀ x, 1<=f x):1<=A f:=(Ac 1).symm.trans_le (Am h)
L Al [Nonempty a] {f:a->R} (h:∀ x, f x<=c):A f<=c:=(Am h).trans_eq (Ac c)
L A0 [Nonempty a] {f:a->R} (h:∀ x, f x=0):A f=0:=le_antisymm (Al λ x=>(h x).le) zl
L Aa (f g:a->R):A (λ x=>f x+g x)=A f+A g:=by U A;W[sum_add_distrib,ENNReal.add_div]
L As (s:Finset b) (f:b->a->R):A (λ x=>∑ i∈s, f i x)=∑ i∈s, A (f i):=by U A;W[sum_comm];so[dE,sum_mul]
L Ap [Fintype b] [Fintype c] (e : a ≃ b × c) (f:a->R):A f=A λ x:b=>A λ y:c=>f (e.symm (x,y)):=by
 U A;so[dE,<- sum_mul,mA,<- ENNReal.mul_inv (ir (nT _)) (il (nT _)),mul_comm (fc c:R),<- nC,<- cp,<- Fintype.card_congr e,<- Fintype.sum_prod_type'];apply cg (·*_);X Fintype.sum_equiv e _ _ λ _=>bs
L Ao [Fintype b] (f:a->b->R):A (λ x=>A λ y=>f x y)=A λ y=>A λ x=>f x y:=by U A;so[dE,<- sum_mul,mA];W[sum_comm,mul_comm ((fc b:R)⁻¹)]
L Ai [Fintype b] [Nonempty b] (e:a×b≃a×b) (f:a->R):A f=A λ x=>A λ y=>f (e (x,y)).1:=by
 W[(by W[Ap (Equiv.refl _)];X cg A (funext λ x=>(Ac (a:=b) (f x)).symm):A f=A λ p:a×b=>f p.1),(by U A;apply cg (·/_);X (Fintype.sum_equiv e _ _ λ _=>rfl).symm:A (λ p:a×b=>f p.1)=A λ p=>f (e p).1),Ap (Equiv.refl _)];rfl
L sI (P:a->Prop) [DecidablePred P]:(∑ x:a, I (P x))=((uf P).card:R):=by W[card_filter,Nat.cast_sum];X sR λ _ _=>by U I;sf <;> simp
L Aq (u:a):A (λ x:a=>I (x=u))=1/(fc a:R):=by let :=Classical.decEq a;U A;W[sI,(by ext;simp:(uf λ x:a=>x=u)={u}),card_singleton,Nat.cast_one]
end
L aE {b:Type} [Fintype b] (oa:O a) c (f:b->a->K->R):A (λ x=>E oa c (f x))=E oa c λ y c'=>A λ x=>f x y c':=E_avg_swap oa c f
L Ab (f:B n->R):A f=(∑ x:B n, f x)/p2 n:=by U A;W[cB]
L d1 (v:ValidIdx):(uf λ y:H=>dH y=some v).card=qB:=card_decodeValid_eq v
L Ax w (hw:w<=256) (u:B w):A (λ y:H=>I (y.extractLsb' 0 w=u))=1/p2 w:=by
 let e:H≃B (256-w)×B w:=⟨λ y=>(y.extractLsb' w (256-w),y.extractLsb' 0 w),λ p=>BitVec.cast (by U hashBits;om) (p.1++p.2),
  λ y=>bv λ i hi=>by U hashBits at hi;W[BitVec.getLsbD_cast,gl];split_ifs with h;S[h];S[show i-w<256-w from bo,show w+(i-w)=i from bo],
  λ(x,y)=>pE (bv λ i h=>by S[BitVec.getLsbD_cast,gl,h,show ¬(w+i<w) from bo,show w+i-w=i from bo]) (bv λ i h=>by S[BitVec.getLsbD_cast,gl,h])⟩
 W[Ap e];simp_rw[show ∀ x y,(e.symm (x,y)).extractLsb' 0 w=y from λ x y=>cg Prod.snd (e.apply_symm_apply (x,y)),Aq,cB,Ac]
L tb n (l:List Bool) (hl:l.length=n):toBits (ofBits n l)=l:=
 List.ext_getElem (by W[length_toBits,hl]) λ i h1 h2=>by ob e1:=List.getElem?_eq_getElem h1;W[getElem?_toBits _ (hl▸h2),getLsbD_ofBits,dT (hl▸h2),bT,List.getElem?_eq_getElem h2] at e1;X os e1.symm
L lS {g:Type} (q:ProbComp g) c:(simulateQ oracleImpl (liftM q:O g)).run c=(λ x=>(x,c))<$>q:=by
 induction q using oI with
 |pure x=>change (simulateQ oracleImpl (pure x:O _)).run c=_;S[simulateQ_pure,StateT.run_pure]
 |query_bind t f ih=>change ((oracleImpl (.inl t)).run c>>=λ q=>(simulateQ oracleImpl (liftM (f q.1))).run q.2)=_;W[show (oracleImpl (.inl t)).run c=(λ x=>(x,c))<$>(liftM (OracleSpec.query t):ProbComp _) from rfl,pM,bA];so[Function.comp_apply,pB,ih,pM,bA]
L sS {n} (x:B n) c:Sp x c (sampleBits n) c:=by U Sp sim sampleBits;W[lS,support_map];X ⟨x,bs,rfl⟩
L kR {oa:O a} {k:a->O b} {n} (h:C (oa>>=k) n):∀ c x c', Sp x c' oa c->C (k x) n:=by
 revert n;induction oa using oI with
 |pure x=>intro _ h _ _ _ hm;W[(mp hm).1];rwa[pB] at h
 |query_bind t _ ih=>intro _ h _ _ _ hm;W[bA] at h;U CostAtMost at h;W[iq] at h;W[Sp,sim,simulateQ_query_bind,StateT.run_bind,mS] at hm;ob ⟨⟨u,_⟩,-,hr⟩:=hm;X CostAtMost.mono (ih u (h.2 u) _ _ _ hr) (Nat.sub_le _ _)
L kQ {u:B k} {f:H->O a} (h:C (oh u>>=f) b):bC k<=b/\∀ y, C (f y) (b-bC k):=by U OptimalOTS.hash CostAtMost at h;rwa[iq] at h
L kS {x0:B 137}:∀ n {f:(Fin n->H)->O a} {b}, C (genChainSteps x0 n>>=f) b->n<=b/\∀ g, C (f g) (b-n):=
 Nat.rec (λ h=>by so[genChainSteps,pB,Nat.sub_zero] at h ⊢;X ⟨Nat.zero_le _,λ g=>se g E0▸h⟩)
  λ n ih f b h=>by so[genChainSteps,bA,pB] at h;ob ⟨hn,hr⟩:=ih h;have hs p:=bc1▸kQ (hr p);F ⟨by ob _:=((hs λ _=>0#256).1);om,λ g=>?_⟩;W[<- si g,(bo:b-(n+1)=b-n-1)];X (hs (fi g)).2 (g (fl n))
L kC:∀ n {f:CD n->O a} {b}, C (genChains n>>=f) b->15*n<=b/\∀ p, C (f p) (b-15*n):=
 Nat.rec (λ h=>by so[genChains,pB,Nat.mul_zero,Nat.sub_zero] at h ⊢;X ⟨Nat.zero_le _,λ(s,c)=>se s E0▸se c E0▸h⟩)
  λ n ih f b h=>by so[genChains,bA] at h;ob ⟨hn,hr⟩:=ih h;have hs s c x:=kS 15 (by ob h1:=kR (hr (s,c)) Z x Z (sS x Z);so[pB] at h1;X h1);F ⟨by ob _:=((hs (λ _=>0#137) (λ _ _=>0#256) 0#137).1);om,λ(s,c)=>?_⟩;W[<- si s,<- si c,(bo:b-15*(n+1)=b-15*n-15)];X (hs (fi s) (fi c) (s (fl n))).2 (c (fl n))
L kH {f:PublicKey×KR->O a} {b} (h:C (hK>>=f) b):527<=b/\∀ r:KR, C (f (r.pk,r)) (b-527):=by
 U hintedKeygen at h;so[bA,pB] at h;ob ⟨h5,hr⟩:=kC 34 h;have ht s c:=bc17▸kQ (hr (s,c));F ⟨by ob _:=((ht (λ _=>0#137) (λ _ _=>0#256)).1);om,λ⟨s,c,z⟩=>?_⟩;W[(bo:b-527=b-510-17)];X (ht s c).2 z
L mB {a b d:Type} (i0:d) (oa:O a) (k:d->a->O b) (P:K->R) kp (hD:∀ c q, c q=none->A (λ y:H=>P (cq c q y))<=P c+(bC q.1:R)*kp) (h:a->K->R) (hC:∀ x c' b', (∀ i, C (k i x) b')->h x c'<=P c'+(b':R)*kp):
 ∀ n, (∀ i, C (oa>>=k i) n)->∀ c, E oa c h<=P c+(n:R)*kp:=by
 induction oa using oI with
 |pure x=>intro n hB c;W[ep];X hC x c n λ i=>by ob h1:=hB i;rwa[pB] at h1
 |query_bind t f ih=>
 intro n hB c;have hB' i:=((iq) _ _ _ _ _).mp (by ob h1:=hB i;rwa[bA] at h1:C _ n)
 match t with
 |.inl m=>W[E_unif_bind];simpa[A,cf] using Al (a:=Fin (m+1)) λ u=>ih u n (λ i=>by ob h1:=(hB' i).2 u;change C _ (n-0) at h1;simpa using h1) c
 |.inr ⟨l,u⟩=>
 let f':H->O a:=f;change E (oh u>>=f') c h<=_;have hc:bC l<=n:=(hB' i0).1;have ih' y:=ih y (n-bC l) (λ i=>(hB' i).2 y);rc hq:c ⟨l,u⟩,_|y
 . W[eH u f' c h hq,<- p5,<- Ab];tr Am λ y=>ih' y _;W[Aa,Ac];X (al (hD c ⟨l,u⟩ hq) lr).trans_eq (by W[aA,<- add_mul,<- cN,Nat.add_sub_of_le hc])
 . W[E_hash_bind_some u y f' c h hq];X (ih' y c).trans (al lr (mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _))
def fN (p:D):T×Fin 16->B 137|(k,⟨0,_⟩)=>p.1 k|(k,⟨j+1,_⟩)=>x7 (p.2 k ⟨j,bo⟩)
def GC (p:D):Prop:=Function.Injective (fN p)
def GK (r:KR):Prop:=GC (r.1,r.2)
L nE (r:KR) k (j:J):ni r k j=fN (r.1,r.2) (k,jC j):=by rc j,⟨_|_,_⟩ <;> rfl
L gI (hg:GK r) (h:ni r k1 j1=ni r k2 j2):k1=k2/\j1=j2:=by W[nE,nE] at h;ob e:=hg h;X ⟨cg Prod.fst e,Fin.castSucc_injective 15 (cg Prod.snd e)⟩
def mQ (f:B 137->Option H) (g:B 8704->Option H):K:=λ q=>if h1:q.1=137 then f (h1▸q.2) else if h2:q.1=8704 then g (h2▸q.2) else none
L mc1 f g u:(mQ f g) (q1 u)=f u:=by S[mQ]
L mc8 f g u:(mQ f g) (q8 u)=g u:=by S[mQ]
L mco f g {q:Q} (h1:q.1≠137) (h2:q.1≠8704):(mQ f g) q=none:=by S[mQ,h1,h2]
def oP (r:KR) (P:T->J->Prop) (u:B 137):Option H:=if h:∃ i:T×J, P i.1 i.2/\ni r i.1 i.2=u then some (r.2 (cc h).1 (cc h).2) else none
def hN:Op->T->ℕ->Prop|none,_,_=>True|some (_,v),k,d=>d<15-co v.1 k
def kg (r:KR):K:=mQ (oP r λ _ _=>True) λ u=>if u=ri r then some r.3 else none
def vc (r:KR):Op->K|none=>Z|some p=>mQ (oP r λ k j=>¬hN (some p) k j.1) λ u=>if u=ri r then some r.3 else none
def hc (r:KR):Op->K|none=>kg r|some p=>mQ (oP r λ k j=>hN (some p) k j.1) λ _=>none
L k4 (r:KR) u:(kg r) (q4 u)=none:=mco _ _ bs bs
L o1 (h:oP r P u=some y):∃ k j, P k j/\ni r k j=u/\r.2 k j=y:=by U oP at h;split_ifs at h with e;X ⟨(cc e).1,(cc e).2,(cs e).1,(cs e).2,os h⟩
L o2 (hg:GK r) k j (hP:P k j):oP r P (ni r k j)=some (r.2 k j):=by have e:∃ i:T×J, P i.1 i.2/\ni r i.1 i.2=ni r k j:=⟨(k,j),hP,rfl⟩;U oP;sr[e];ob ⟨a,b⟩:=gI hg (cs e).2;W[a,b]
L oPc {r1 r2:KR} {P:T->J->Prop} (h1:∀ k j, P k j->ni r1 k j=ni r2 k j) (h2:∀ k j, P k j->r1.2 k j=r2.2 k j):oP r1 P=oP r2 P:=funext λ u=>by
 U oP;let f r (i:T×J):=P i.1 i.2/\ni r i.1 i.2=u;have hp:f r1=f r2:=funext λ i=>propext ⟨λ⟨a,b⟩=>⟨a,h1 _ _ a▸b⟩,λ⟨a,b⟩=>⟨a,(h1 _ _ a).symm▸b⟩⟩
 X dite_congr (cg Exists hp) (λ e=>cg some (by W[show cc (_:∃ i, f r1 i)=cc e by congr 1];X h2 _ _ (cs e).1)) λ _=>rfl
L dV (hg:GK r) o:dC (hc r o) (vc r o):=by
 rc o,_|p;X DisjCache.empty_right _
 rintro ⟨l,u⟩;bc h1:l=137
 . subst h1;U hc vc;ds;W[mc1,mc1];rc h:oP r (λ k j=>hN (some p) k j.1) u,_|y;X il rfl
   right;U oP;split_ifs with e;ob ⟨_,_,a,b,-⟩:=o1 h;ob ⟨hk,hj⟩:=gI hg ((cs e).2.trans b.symm);X absurd (hk▸hj▸a) (cs e).1;rfl
 . left;U hc;bc h2:l=8704;subst h2;X mc8 _ _ u;X mco _ _ h1 h2
L uV (hg:GK r) o:uC (hc r o) (vc r o)=kg r:=by
 rc o,_|p;X unionCache_empty_right _
 apply funext;rintro ⟨l,u⟩;U unionCache hc vc kg;ds;bc h1:l=137
 . subst h1;so[mc1];bc e:∃ i:T×J, ni r i.1 i.2=u
   . ob ⟨⟨k,j⟩,rfl⟩:=e;W[o2 (P:=λ _ _=>True) hg k j trivial];bc hh:hN (some p) k j.1
     . W[(by U oP;split_ifs with e';ob ⟨a,b⟩:=gI hg (cs e').2;X (a▸b▸(cs e').1) hh;rfl:oP r (λ k' j'=>¬hN (some p) k' j'.1) (ni r k j)=none),Option.none_or,o2 hg k j hh]
     . W[o2 hg k j hh];rfl
   . have hn P:oP r P u=none:=by U oP;split_ifs with e';X absurd ⟨cc e',(cs e').2⟩ e;rfl
     W[hn,hn,hn];rfl
 . bc h2:l=8704;subst h2;so[mc8];sf <;> rfl;so[mco (q:=⟨l,u⟩) _ _ h1 h2];rfl
L s0 (p:Fin n->a) x:fi (fs (α:=λ _=>a) p x)=p:=Fin.init_snoc (α:=λ _=>a) x p
L s1 (p:Fin n->a) x:fs (α:=λ _=>a) p x (fl n)=x:=Fin.snoc_last (α:=λ _=>a) x p
def sn n:(Fin (n+1)->a)≃(Fin n->a)×a:=⟨λ f=>(fi f,f (fl n)),λ p=>fs p.1 p.2,si,λ p=>pE (s0 p.1 p.2) (s1 p.1 p.2)⟩
def tI (x0:B 137) {n} (f:Fin n->H):Fin n->B 137|⟨0,_⟩=>x0|⟨m+1,_⟩=>x7 (f ⟨m,bo⟩)
L tC x0 {n} (f:Fin (n+1)->H) (j:Fin n):tI x0 f (jC j)=tI x0 (fi f) j:=by rc j,⟨_|_,_⟩ <;> rfl
def iS (x0:B 137):∀ n, (Fin n->H)->K->K|0,_,c=>c|n+1,f,c=>cq (iS x0 n (fi f) c) (q1 (tI x0 f (fl n))) (f (fl n))
def iF (x0:B 137):∀ n, (Fin n->H)->K->Prop|0,_,_=>True|n+1,f,c=>iF x0 n (fi f) c/\(iS x0 n (fi f) c) (q1 (tI x0 f (fl n)))=none
def iC:∀ n, CD n->K->K|0,_,c=>c|n+1,p,c=>iS (p.1 (fl n)) 15 (p.2 (fl n)) (iC n (fi p.1,fi p.2) c)
def iG:∀ n, CD n->K->Prop|0,_,_=>True|n+1,p,c=>let q:CD n:=(fi p.1,fi p.2);iG n q c/\iF (p.1 (fl n)) 15 (p.2 (fl n)) (iC n q c)
def nI (x0:B 137):∀ n, (Fin n->H)->B 137|0,_=>x0|m+1,p=>x7 (p ⟨m,bo⟩)
L tL x0 {n} (p:Fin n->H) y:tI x0 (fs p y) (fl n)=nI x0 n p:=by rc n,_|m;rfl;change x7 (fs (α:=λ _=>H) p y (jC (⟨m,bo⟩:Fin (m+1))))=_;W[Fin.snoc_castSucc];rfl
L eS x0 n c (g:(Fin n->H)->K->R) (hg:∀ f c', g f c'<=1):E (genChainSteps x0 n) c g<=A λ f:Fin n->H=>if iF x0 n f c then g f (iS x0 n f c) else 1:=by
 induction n with
 |zero=>sr[genChainSteps,ep,iF,iS];X (Ac _).symm.trans_le (Am λ f=>se f E0▸lr)
 |succ n ih=>
 U genChainSteps;W[eB];tr ih _ λ _ _=>eL hg;W[Ap (sn (a:=H) n)];F Am λ p=>?_;so[sn,Equiv.coe_fn_symm_mk];bc hf:iF x0 n p c
 . sr[hf];rc hq:(iS x0 n p c) (q1 (nI x0 n p)),_|_
   . change E (oh (nI x0 n p)>>=_) _ _<=_;W[eH _ _ _ g hq,<- p5,<- Ab];F Am λ y=>?_;W[ep];S[iF,iS,s0,s1,hf];W[tL x0 p y];S[hq]
   . X (eL hg).trans (a1 λ y=>by U iF;W[s0 p y,tL x0 p y,hq];simp)
 . sr[hf];X a1 λ y=>by U iF;W[s0 p y];S[hf]
L eC n c (g:CD n->K->R) (hg:∀ p c', g p c'<=1):E (genChains n) c g<=A λ p:CD n=>if iG n p c then g p (iC n p c) else 1:=by
 induction n with
 |zero=>sr[genChains,ep,iG,iC];X (Ac _).symm.trans_le (Am λ(s,ch)=>se s E0▸se ch E0▸lr)
 |succ n ih=>
 change E (genChains n>>=_) c g<=_;W[eB];tr ih _ λ _ _=>eL hg;W[Ap ((sn n).prodCongr (sn n)|>.trans (Equiv.prodProdProdComm _ _ _ _))];F Am λ(s,hs)=>?_;W[Ap (Equiv.refl _)];bc hf:iG n (s,hs) c
 . sr[hf,E_sampleBits_bind,<- Ab];F Am λ x0=>?_;W[eB];X (eS x0 15 (iC n (s,hs) c) _ λ _ _=>eL hg).trans (Am λ ch=>by W[ep];S[sn,iG,iC,hf])
 . sr[hf];X a1 λ _=>a1 λ _=>by S[sn,iG,hf]
L iN x0 n (f:Fin n->H) c q:(iS x0 n f c) q=none<->c q=none/\∀ j:Fin n, q≠q1 (tI x0 f j):=by
 induction n with |zero=>S[iS]|succ n ih=>
 so[iS];bc hq:q=q1 (tI x0 f (fl n));subst hq;W[cqs];X ⟨λ h=>(by cases h),λ⟨_,h⟩=>absurd rfl (h (fl n))⟩;W[qn hq,ih (fi f)];X ⟨λ⟨a,b⟩=>⟨a,Fin.lastCases hq λ j'=>tC x0 f j'▸b j'⟩,λ⟨a,b⟩=>⟨a,λ j'=>tC x0 f j'▸b (jC j')⟩⟩
L iP x0 n (f:Fin n->H) c (hf:iF x0 n f c):(∀ q u, c q=some u->(iS x0 n f c) q=some u)/\∀ j:Fin n, (iS x0 n f c) (q1 (tI x0 f j))=some (f j):=by
 induction n with |zero=>X ⟨λ _ _ h=>h,λ j=>E0 j⟩|succ n ih=>
 so[iF] at hf;ob ⟨g,p⟩:=ih (fi f) hf.1;so[iS];F ⟨λ q u hq=>?_,Fin.lastCases (cqs _ _ _) λ j'=>?_⟩
 . W[qn λ e=>by subst e;ob h:=g _ _ hq;W[hf.2] at h;cases h];X g q u hq
 . W[tC,qn λ e=>by ob h:=p j';W[e,hf.2] at h;cases h];X p j'
L iM n (p:CD n) q:(iC n p Z) q=none<->∀ (k:Fin n) (j:J), q≠q1 (tI (p.1 k) (p.2 k) j):=by
 induction n with |zero=>S[iC]|succ n ih=>so[iC];W[iN,ih (fi p.1,fi p.2)];X ⟨λ⟨a,b⟩ k j=>Fin.lastCases (b j) (λ k'=>a k' j) k,λ h=>⟨λ k' j=>h (jC k') j,λ j=>h (fl n) j⟩⟩
L f0 x0:∀ n (f:Fin n->H) c, (∀ j, c (q1 (tI x0 f j))=none)->Function.Injective (tI x0 f)->iF x0 n f c:=
 Nat.rec (λ _ _ _ _=>trivial) λ n ih f c hc hi=>⟨ih (fi f) c (λ j=>tC x0 f j▸hc (jC j)) λ a b e=>Fin.castSucc_injective n (hi (by rwa[tC,tC])),
  (iN x0 n (fi f) c _).mpr ⟨hc (fl n),λ j e=>Fin.castSucc_ne_last j (hi ((tC x0 f j).symm▸s2 e)).symm⟩⟩
L g0:∀ n (p:CD n), (∀ k1 j1 k2 j2, tI (p.1 k1) (p.2 k1) j1=tI (p.1 k2) (p.2 k2) j2->k1=k2/\j1=j2)->iG n p Z:=
 Nat.rec (λ _ _=>trivial) λ n ih p hi=>⟨ih (fi p.1,fi p.2) λ k1 j1 k2 j2 e=>let ⟨a,b⟩:=hi (jC k1) j1 (jC k2) j2 e;⟨Fin.castSucc_injective n a,b⟩,
  f0 _ 15 _ _ (λ j=>(iM n _ _).mpr λ k' j' e=>Fin.castSucc_ne_last k' (hi (fl n) j (jC k') j' (s2 e)).1.symm) λ a b e=>(hi (fl n) a (fl n) b e).2⟩
L iE {p:D} (hg:GC p) z:iG 34 p Z/\cq (iC 34 p Z) (q8 (ri (mk p z))) z=kg (mk p z):=by
 let r:=mk p z;have gr:GK r:=hg;have h0 k (j:J):tI (p.1 k) (p.2 k) j=ni r k j:=by rc j,⟨_|_,_⟩ <;> rfl
 ob hf:=g0 34 p λ a b c d e=>gI gr (by simpa[h0] using e)
 have hs:∀ n (q:CD n), iG n q Z->∀ (k:Fin n) (j:J), (iC n q Z) (q1 (tI (q.1 k) (q.2 k) j))=some (q.2 k j):=
  Nat.rec (λ _ _ k=>E0 k) λ n ih q h k j=>by so[iG] at h;so[iC];ob ⟨g,l⟩:=iP _ 15 _ _ h.2;X Fin.lastCases (l j) (λ k'=>g _ _ (ih _ h.1 k' j)) k
 F ⟨hf,funext λ⟨l,u⟩=>?_⟩;bc h1:l=137
 . subst h1;W[qn (n1 bo),kg,mc1];bc e:∃ i:T×J, ni r i.1 i.2=u
   . ob ⟨⟨k,j⟩,rfl⟩:=e;W[o2 (P:=λ _ _=>True) gr k j trivial,<- h0];X hs 34 p hf k j
   . W[(by W[iM];X λ k j h=>e ⟨(k,j),(h0 k j▸s2 h).symm⟩:(iC 34 p Z) (q1 u)=none)];U oP;split_ifs with e';X absurd ⟨cc e',(cs e').2⟩ e;rfl
 . bc h2:l=8704
   . subst h2;U kg;W[mc8];bc hu:u=ri (mk p z);subst hu;W[cqs];simp;W[qn (n2 hu)];sr[hu];W[iM];X λ _ _=>n1 bo
   . W[qn (n1 h2),kg,mco (q:=⟨l,u⟩) _ _ h1 h2,iM];X λ _ _=>n1 h1
L kA (g:KR->K->R) (hg:∀ r c, g r c<=1):E hK Z (λ p c=>g p.2 c)<=A λ z:H=>A λ p:D=>if GC p then g (mk p z) (kg (mk p z)) else 1:=by
 U hintedKeygen;W[eB];tr eC 34 Z _ λ _ _=>eL λ _ _=>hg _ _;W[Ao];F Am λ p=>?_;bc h:GC p
 . ob ⟨hf,_⟩:=iE h 0#256;sr[hf,h];W[eH _ _ _ _ (by W[iM];X λ _ _=>n1 bo),<- p5,<- Ab];F Am λ z=>?_;W[ep];W[show cq (iC 34 p Z) (q8 (packTops λ k=>p.2 k J4)) z=kg (mk p z) from (iE h z).2]
 . sr[h,Ac];sf;X eL λ _ _=>hg _ _;X lr
def iK (f:a->a) (h:∀ x, f (f x)=x):a≃a:=⟨f,f,h,h⟩
def wS (k0:T):D×B 137≃D×B 137:=iK (λ q=>((uD q.1.1 k0 q.2,q.1.2),q.1.1 k0)) λ((_,_),_)=>by S[uI]
def wC (k0:T) (j0:J):D×H≃D×H:=iK (λ q=>((q.1.1,uD q.1.2 k0 (uD (q.1.2 k0) j0 q.2)),q.1.2 k0 j0)) λ((_,_),_)=>by S[uI]
def wT:D×(T->H)≃D×(T->H):=iK (λ q=>((q.1.1,λ k=>uD (q.1.2 k) J4 (q.2 k)),λ k=>q.1.2 k J4)) λ((_,_),_)=>by S[uI]
def mC (o:Op) (v h:D):D:=(λ k=>if hN o k 0 then h.1 k else v.1 k,λ k j=>if hN o k (j.1+1) then h.2 k j else v.2 k j)
def mK (o:Op) (v h:D) (z:H):KR:=mk (mC o v h) z
def wM (o:Op):D×D≃D×D:=iK (λ q=>(mC o q.1 q.2,mC o q.2 q.1)) λ((_,_),(_,_))=>by apply pE <;> (apply pE <;> [funext k;funext k j] <;> (dsimp only[mC];sf <;> rfl))
L aN (k:T) (j:Fin 16) (u:D->B 137) (h:match j with | ⟨0,_⟩ => (∀ p x, u (wS k (p,x)).1=u p) | ⟨m+1,_⟩ => (∀ p y, u (wC k ⟨m,bo⟩ (p,y)).1=u p)):A (λ p:D=>I (fN p (k,j)=u p))<=1/p2 137:=by
 rc j,⟨_|m,hj⟩
 . W[Ai (wS k)];F Al λ p=>?_;simp_rw[show ∀ x, fN (wS k (p,x)).1 (k,⟨0,hj⟩)=x from λ _=>by S[wS,iK,fN],h p];W[Aq,cB]
 . W[Ai (wC k ⟨m,bo⟩)];F Al λ p=>?_;simp_rw[show ∀ y, fN (wC k ⟨m,bo⟩ (p,y)).1 (k,⟨m+1,hj⟩)=x7 y from λ _=>by S[wC,iK,fN],h p];X (Ax 137 bo _).le
L Ch:A (λ p:D=>I (¬GC p))<=(147696:R)/p2 137:=by
 F (ENNReal.mul_le_mul_iff_right (a:=2) bs bs).mp ?_;let U:=(univ:Finset (T×Fin 16)).offDiag
 W[(by U A;W[<- mul_sum,mul_div_assoc]:(2:R)*A (λ p:D=>I (¬GC p))=A λ p=>(2:R)*I (¬GC p))]
 tr Am (g:=λ p=>∑ x∈U, I (fN p x.1=fN p x.2)) λ p=>by
  bc hg:GC p;S[I,hg]
  have ⟨a,b,he,hn⟩:∃ a b, fN p a=fN p b/\a≠b:=by by_contra h;X hg λ a b e=>by by_contra hn;X h ⟨a,b,e,hn⟩
  ob hs:=sum_le_sum_of_subset (f:=λ x=>I (fN p x.1=fN p x.2)) (s:={(a,b),(b,a)}) (t:=U) (by intro x hx;so[mem_insert,mem_singleton] at hx;ob rfl|rfl:=hx <;> S[U,hn,hn.symm])
  W[sum_pair λ h=>hn (cg Prod.fst h)] at hs;simpa[I,hg,he,one_add_one_eq_two] using hs
 W[As];F (sLs (?_ : ∀ x∈U, _<=1/p2 137)).trans_eq (by W[sC,offDiag_card,cu,cp,cf,cf,nS,mO,<- mul_div_assoc];norm_num)
 rintro ⟨⟨k1,j1⟩,⟨k2,⟨j2,h2⟩⟩⟩ hx;ob hn:=(mem_offDiag.mp hx).2.2;F aN k1 j1 (λ p=>fN p (k2,⟨j2,h2⟩)) ?_;rc j1,⟨_|m1,h1⟩
 . intro p x;rc j2,_|_;S[wS,iK,fN,show k2≠k1 from λ e=>hn (pE e.symm rfl)];rfl
 . intro p y;rc j2,_|m2;rfl;bc hk:k2=k1;subst hk;S[wC,iK,fN,show (⟨m2,bo⟩:J)≠⟨m1,bo⟩ from λ h=>hn (pE rfl (Fin.ext (by ob e:=cg Fin.val h;dsimp at e ⊢;om)))];S[wC,iK,fN,hk]
def SS (r:KR) (q:Q) (y:H):Prop:=
 if h1:q.1=137 then let u:B 137:=h1▸q.2;(∃ (k:T) (j:Fin 14), u≠ni r k (jC j)/\x7 y=ni r k j.succ)\/(∃ k:T, u≠ni r k J4/\y=tp r k)
 else if h2:q.1=8704 then (h2▸q.2:B 8704)≠ri r/\y.extractLsb' 0 pkBits=r.pk else False
def SF (r:KR) (c c0:K):Prop:=∃ q y, c0 q=none/\c q=some y/\SS r q y
def HF (t c c0:K):Prop:=∃ q:Q, c0 q=none/\c q≠none/\t q≠none
def IH (c s:K):Op->Prop|none=>False|some (_,v)=>∃ (u:B 420) (h:H), s (q4 u)=none/\c (q4 u)=some h/\dH h=some v
def UE (s:K):Op->Ms->Prop|none,_=>True|some (n,v),m=>∀ (u:B 420) (h:H), s (q4 u)=some h->dH h=some v->u=eI n m
def B1 (l:ℕ):R:=if l=137 then (510:R)/p2 137 else if l=8704 then 1/p2 8704 else 0
def B2 (l:ℕ):R:=if l=137 then (476:R)/p2 137+(34:R)/p2 256 else if l=8704 then 1/p2 128 else 0
L aS r q:A (λ y:H=>I (SS r q y))<=B2 q.1:=by
 U B2;bc h1:q.1=137
 . sr[h1];tr Am λ y=>by U SS;sr[h1];X (Io _ _).trans (al ((Im λ⟨k,j,_,h⟩=>⟨(k,j),h⟩).trans (Ie (λ p:T×Fin 14=>x7 y=ni r p.1 p.2.succ))) ((Im λ⟨k,_,h⟩=>⟨k,h⟩).trans (Ie (λ k:T=>y=tp r k))))
   W[Aa,As,As];F al ?_ ?_
   . W[sR λ(p:T×Fin 14) _=>Ax 137 bo (ni r p.1 p.2.succ),sC,cu,cp,cf,cf,nS,mO];norm_num
   . W[sR λ k _=>by W[Aq,cB,p5],sC,cu,cf,nS,mO];norm_num
 . bc h2:q.1=8704
   . sr[h1,h2];X (Am λ y=>by U SS;sr[h1,h2];X Im And.right).trans_eq (Ax pkBits (by U pkBits;om) r.pk)
   . sr[h1,h2];X Al λ _=>by S[SS,I,h1,h2]
L ec {r:KR} {c1 c2:K} {k:T}:∀ d (_:1<=d) (_:d<=15) (u:B 137) (t:H), Sp t c2 (evalChain d u) c1->t=tp r k->(u=ni r k ⟨15-d,bo⟩/\c2 (q1 (ni r k ⟨15-d,bo⟩))≠none)\/SF r c2 Z:=by
 intro d;induction d generalizing c1 with |zero=>intro h;om|succ d ih=>
 intro h1 h2 u t hm ht;rc d,_|d
 . ob hc:=cH u c1 c2 t hm;bc hi:u=ni r k J4;X il ⟨hi,by W[<- hi,hc];simp⟩;X ir ⟨q1 u,t,rfl,hc,by S[SS];right;X ⟨k,hi,ht⟩⟩
 . ob ⟨y,m,hy,hr⟩:=mb.mp hm;ob cy:=sg _ m t c2 hr (cH u c1 m y hy);ob ⟨y',_⟩|hs:=ih bo bo (x7 y) t hr ht
   . bc hi:u=ni r k ⟨15-(d+2),bo⟩;X il ⟨hi,by W[<- hi,cy];simp⟩;F ir ⟨q1 u,y,rfl,cy,?_⟩;S[SS];left;F ⟨k,⟨15-(d+2),bo⟩,hi,?_⟩;W[(Fin.ext (by dsimp;om):(⟨15-(d+2),bo⟩:Fin 14).succ=⟨15-(d+1),bo⟩)];X y'
   . X ir hs
section
open List
def of (x:Idx) (l:List T):ℕ:=l.foldl (λ a k=>a+if co x k=0 then HB else 137) 0
L oA x a (l:List T):l.foldl (λ b k=>b+if co x k=0 then HB else 137) a=a+of x l:=by U of;induction l generalizing a with |nil=>simp|cons h t ih=>so[foldl_cons,zA];W[ih];(conv_rhs=>rw[ih]);om
def el (x:Idx) (rs:List Bool) (c2:K) (ts:List H) (ks:List T) (i:ℕ) (hi:i < ks.length):Prop:=
 let k:=ks[i];let o:=of x (ks.take i)
 if co x k=0 then ts.getD i 0#HB=ofBits HB ((rs.drop o).take HB) else ∃ m1 m2, Subcache m2 c2/\Sp (ts.getD i 0#HB) m2 (evalChain (co x k) (ofBits 137 ((rs.drop o).take 137))) m1
L ev {x:Idx} {ks:List T} {rs:List Bool} {c1 c2:K} {ts:List H} (h:Sp ts c2 (evalChainsList x ks rs) c1):∀ i (hi:i < ks.length), el x rs c2 ts ks i hi:=by
 induction ks generalizing rs c1 ts with
 |nil=>intro _ hi;simp at hi
 |cons k ks ih=>
 so[evalChainsList] at h
 have st {w tl m} (hl:Sp tl c2 (evalChainsList x ks (rs.drop w)) m) (hw:w=if co x k=0 then HB else 137) t0 i hi:el x rs c2 (t0::tl) (k::ks) (i+1) hi:=by
  so[el,getElem_cons_succ,take_succ_cons,of,foldl_cons,zA,gD,getElem?_cons_succ];W[oA,<- hw,<- drop_drop];simpa[el,gD] using ih hl i (by simp at hi;om)
 bc h0:co x k=0
 . sr[h0] at h;ob ⟨tl,m,ht,hp⟩:=mb.mp h;ob ⟨rfl,rfl⟩:=mp hp;rintro (_|i) hi;S[el,h0,of];X st ht (by sr[h0]) _ i hi
 . sr[h0] at h;ob ⟨t,m1,ht,hr⟩:=mb.mp h;ob ⟨tl,m2,hl,hp⟩:=mb.mp hr;ob ⟨rfl,rfl⟩:=mp hp;rintro (_|i) hi;S[el,of,h0];X ⟨c1,m1,sg _ _ _ _ hl,ht⟩;X st hl (by sr[h0]) _ i hi
def oK (r:KR) (x:Idx) (l:List Bool) (k:T) (o:ℕ):Prop:=if hd:co x k=0 then ofBits HB ((l.drop o).take HB)=tp r k else ofBits 137 ((l.drop o).take 137)=ni r k ⟨15-co x k,by ob _:=cutOfIdx_lt x k;om⟩
L sE {n:B 164} {r:KR} {x:Idx} {s:Signature} (hl:s.length=expectedSigLen (zTot x)) (hn:ofBits 164 (s.take 164)=n) (hc:∀ k:T, oK r x (s.drop 164) k (of x (f3.take k.1))):s=encodeSig n r x:=by
 have hr:∀ (l:List T) (b:List Bool), b.length=(l.flatMap (eP r x)).length->(∀ i (hi:i < l.length), oK r x b l[i] (of x (l.take i)))->b=l.flatMap (eP r x):=
  List.rec (λ b h _=>by simp at h;X h) λ k ks ih b hbs ha=>by
   so[flatMap_cons,length_append] at hbs ⊢;ob h0:=ha 0 bs;so[oK,getElem_cons_zero,take_zero,of,foldl_nil,drop_zero] at h0
   let w:=if co x k=0 then HB else 137;have ln:(eP r x k).length=w:=by U encodeChainPayload;ds;sf <;> S[w,length_toBits,‹_›]
   have ht:b.take w=eP r x k:=by U encodeChainPayload;ds;bc hd:co x k=0 <;> (sr[w,hd] at h0 ln ⊢;W[<- h0,tb _ _ (by W[length_take];om)])
   W[<- take_append_drop w b,ht];congr 1;F ih (b.drop w) (by W[length_drop];om) λ i hi=>?_;ob h1:=ha (i+1) (by simp;om);so[oK,getElem_cons_succ,take_succ_cons,of,foldl_cons,zA] at h1 ⊢;rwa[oA,<- drop_drop] at h1
 U encodeSig;W[<- take_append_drop 164 s,(by W[<- hn,tb 164 _ (by W[length_take,hl];U expectedSigLen nonceBits;om)]:s.take 164=toBits n)];congr 1
 F hr f3 (s.drop 164) (by ob h:=length_encodeSig n r x;U encodeSig at h;W[length_append,length_toBits] at h;W[length_drop,hl,<- h];dsimp[f3];om) λ i hi=>?_;simp[f3] at hi;simpa[f3] using hc ⟨i,hi⟩
end
def oS (r:KR) (o:Op):Option Signature:=o.map λ p=>encodeSig p.1 r p.2.1
L sM (hs:Subcache c1 c2) (h:SF r c1 Z):SF r c2 Z:=let ⟨q,y,h0,hc,hS⟩:=h;⟨q,y,h0,hs hc,hS⟩
L fi3 (k:T):f3[k.1]'(by S[f3,k.2])=k:=by S[f3]
L fE {r:KR} {o:Op} {m1 m2:Ms} {s2:Signature} {cS c1 cE:K} (sS:Subcache cS cE) (hu:UE cS o m1) (hd:dC (hc r o) cE) (hv:Sp true cE (hintedVerify r.pk m2 s2) c1) (hne:(oS r o).map (λ s=>(m1,s))≠some (m2,s2)):SF r cE Z\/IH cE cS o:=by
 U hintedVerify at hv;split_ifs at hv;X (mpf hv).elim
 ob ⟨h2,_,hh2,r1⟩:=mb.mp hv;set n2:=ofBits 164 (s2.take 164);set e2:=eI n2 m2;rc d2:dH h2,_|v2
 . W[d2] at r1;X (mpf r1).elim
 W[d2] at r1;dsimp only at r1;split_ifs at r1 with h2';X (mpf r1).elim
 ob ⟨ts,_,ht,r2⟩:=mb.mp r1;ob ⟨rh,_,hr,hp⟩:=mb.mp r2;ob ⟨p1,rfl⟩:=mp hp;ob pk:=of_decide_eq_true p1.symm;ob s3:=sg _ _ _ _ hr
 ob he2:=s3 (sg _ _ _ _ ht (cH _ _ _ _ hh2));set pt:=packTops λ k=>ts.getD k.1 0#HB;ob re:=cH _ _ _ _ hr;bc ri0:pt=ri r
 . rc o,_|⟨n1,v1⟩
   . ob h0|h0:=hd (q8 (ri r));simp[hc,kg,mc8] at h0;W[ri0] at re;W[re] at h0;cases h0
   . ob te:=packTops_inj ri0;ob hl:=ev ht;bc hv':v2=v1
     . subst hv';bc he:e2=eI n1 m1
       . ob ⟨rfl,rfl⟩:=encInput_inj he;bc hs:SF r cE Z;X il hs
         exfalso;apply hne;S[oS];symm;F sE bo rfl λ k=>?_;ob hk:=hl k.1 (by S[k.2]);so[el,fi3,congrFun te k] at hk;U oK;bc h0:co v2.1 k=0;sr[h0] at hk ⊢;X hk.symm
         sr[h0] at hk ⊢;ob ⟨_,cb,b2,cm⟩:=hk;ob ⟨hi,_⟩|hsc:=ec (co v2.1 k) bo (by ob _:=cutOfIdx_lt v2.1 k;om) _ _ cm rfl;X hi;X absurd (sM (b2.trans s3) hsc) hs
       . right;F ⟨e2,h2,?_,he2,d2⟩;rc cs0:cS (q4 e2),_|h';rfl;ob hs':=sS cs0;W[he2] at hs';X absurd (hu _ _ cs0 (os hs'▸d2)) he
     . ob ⟨k,hlt⟩:=cut_antichain (v1.2.1.trans v2.2.1.symm) λ h=>hv' (Subtype.ext h.symm);ob hk:=hl k.1 (by S[k.2]);ob _:=cutOfIdx_lt v2.1 k
       sr[el,fi3,congrFun te k,show co v2.1 k≠0 from bo] at hk;ob ⟨_,cb,b2,cm⟩:=hk;ob ⟨_,nn0⟩|hsc:=ec (co v2.1 k) bo bo _ _ cm rfl
       . exfalso;set j0:J:=⟨15-co v2.1 k,bo⟩;ob h0|h0:=hd (q1 (ni r k j0))
         . so[hc,mc1,oP] at h0;simp[(⟨(k,j0),by U hN;dsimp[j0];om,rfl⟩:∃ i:T×J, hN (some (n1,v1)) i.1 i.2.1/\ni r i.1 i.2=ni r k j0)] at h0
         . rc cb0:cb (q1 (ni r k j0)),_|_;X nn0 cb0;W[s3 (b2 cb0)] at h0;cases h0
       . X il (sM (b2.trans s3) hsc)
 . X il ⟨q8 pt,rh,rfl,re,by S[SS,ri0,pk]⟩
def BS (c:K):Finset (B 144):=uf λ s:B 144=>∃ (m:Ms) (ctr:B 20), c (q4 (eI (mkNonce ctr s) m))≠none
def VI (c:K):Finset ValidIdx:=(Set.toFinite {v:ValidIdx|∃ (u:B 420) (h:H), c (q4 u)=some h/\dH h=some v}).toFinset
L m1 c v:v∈VI c<->∃ (u:B 420) (h:H), c (q4 u)=some h/\dH h=some v:=by S[VI]
def Y (c:K):R:=((BS c).card:R)/p2 144+((VI c).card:R)/(mV:R)
L k1 c (u:B 420) y:(BS (cq c (q4 u) y)).card<=(BS c).card+1:=by
 F (card_le_card (t:=insert (u.extractLsb' 256 144) (BS c)) ?_).trans (card_insert_le _ _);intro s hs;so[BS,mem_filter,mem_univ,tA,mem_insert] at hs ⊢;ob ⟨m,ctr,hne⟩:=hs;bc he:eI (mkNonce ctr s) m=u
 . left;X bv λ i hi=>by symm;W[<- he,BitVec.getLsbD_extractLsb',dT hi,bT];change ((ctr++s:B 164)++m).getLsbD (256+i)=_;W[gl];sr[(by U msgBits;om:¬(256+i<msgBits)),(by U msgBits;om:256+i-msgBits=i),gl,hi]
 . right;X ⟨m,ctr,by rwa[qn (n2 he)] at hne⟩
L k2 c (u:B 420) y:(VI (cq c (q4 u) y)).card<=(VI c).card+if (dH y).isSome then 1 else 0:=by
 F (card_le_card (t:=(dH y).toFinset∪VI c) λ v hv=>?_).trans ((card_union_le _ _).trans_eq (by W[add_comm,(by cases dH y <;> simp:(dH y).toFinset.card=if (dH y).isSome then 1 else 0)]))
 W[m1] at hv;W[mem_union,Option.mem_toFinset,m1];ob ⟨u',h,hc,hd⟩:=hv;bc he:u'=u;W[he,cqs] at hc;X il (os hc▸hd);W[qn (n2 he)] at hc;X ir ⟨u',h,hc,hd⟩
L Yd c q:A (λ y:H=>Y (cq c q y))<=Y c+if q.1=420 then ka else 0:=by
 rc q,⟨l,u⟩;bc h4:l=420
 . subst h4;so[↓reduceIte];let P (y:H):=(dH y).isSome=true
   tr Am (g:=λ y=>Y c+1/p2 144+I (P y)/(mV:R)) λ y=>by U Y;F (al (dl (Nat.cast_le.mpr (k1 c u y)) _) (dl (Nat.cast_le.mpr (k2 c u y)) _)).trans_eq ?_;so[cN,Nat.cast_one,ENNReal.add_div];W[(by cases h:(dH y).isSome <;> S[I,P,h]:I (P y)=((if (dH y).isSome then 1 else 0:ℕ):R))];ring
   W[Aa,Aa,Ac,Ac,(by W[Ab];so[dE,<- sum_mul];W[sI,(by W[<- card_validIdx_eq];X card_decodeValid_isSome:(uf P).card=mV*qB),p5,nC,mA (mV:R),mul_comm (qB:R),<- mA,mI (nZ (by U mVal;om)) bs,one_mul]:A (λ y:H=>I (P y)/(mV:R))=(qB:R)/p2 256),aA];X al lr stageA_enc_charge_le
 . sr[h4,aZ];F Al λ y=>?_;have e (w:B 420):q4 w≠⟨l,u⟩:=n1 (Ne.symm h4);U Y;W[(by ext;so[BS,mem_filter,mem_univ,tA];simp_rw[qn (e _)]:BS (cq c ⟨l,u⟩ y)=BS c),(by ext;so[m1];simp_rw[qn (e _)]:VI (cq c ⟨l,u⟩ y)=VI c)]
def sq (m:Ms) (s:B 144) (n:ℕ):B 420:=eI (mkNonce (BitVec.ofNat 20 n) s) m
abbrev qS m s n:=q4 (sq m s n)
def sL (m:Ms) (s:B 144):ℕ->O Op|0=>pure none|k+1=>do let h<-oh (sq m s (2^20-(k+1)));match dH h with | some v=>pure (some (mkNonce (BitVec.ofNat 20 (2^20-(k+1))) s,v)) | none=>sL m s k
def sO (m:Ms):O Op:=do let s<-sampleBits 144;sL m s (2^20)
L hE (r:KR) m:hintedSign r m=oS r<$>sO m:=by
 have hl s:∀ k, signLoop r m s k=oS r<$>sL m s k:=Nat.rec (by S[signLoop,sL,oS]) λ k ih=>by so[signLoop,sL,sq,map_bind];congr 1;funext h;rc dH h,_|_;X ih;S[oS]
 U hintedSign sO;W[map_bind];congr 1;funext s;X hl s (2^20)
L oQ m:OnlyQueryPred (sO m) λ q=>q.1=420:=by
 have hl s:∀ k, OnlyQueryPred (sL m s k) λ q=>q.1=420:=Nat.rec (isQueryBound_pure _ () _ _) λ k ih=>by so[sL];X onlyQueryPred_bind (onlyQueryPred_hash (P:=λ q=>q.1=420) _ rfl) λ h=>match dH h with |some _=>isQueryBound_pure _ () _ _|none=>ih
 X onlyQueryPred_bind (onlyQueryPred_sampleBits 144 _) λ s=>hl s (2^20)
L sN {m:Ms} {s:B 144} {k i:ℕ} (hk:k+1<=2^20) (hi:i < k):qS m s (2^20-k+i)≠qS m s (2^20-(k+1)):=λ e=>by ob h:=cg BitVec.toNat (mkNonce_inj (encInput_inj (s2 e)).1).1;simp at h;om
L sP m s:∀ k, k<=2^20->∀ c1 c2 o, (∀ i < k, c1 (qS m s (2^20-k+i))=none)->Sp o c2 (sL m s k) c1->
 (∀ q:Q, q.1≠420->c2 q=c1 q)/\match o with |none=>True|some (n,v)=>(∀ u h, c1 (q4 u)=some h->dH h≠some v)->UE c2 (some (n,v)) m:=by
 intro k;induction k with |zero=>intro _ c1 c2 o _ hm;ob ⟨rfl,rfl⟩:=mp hm;X ⟨λ _ _=>rfl,trivial⟩|succ k ih=>
 intro hk c1 c2 o hf hm;so[sL] at hm;ob ⟨v,cm,hh,hr⟩:=mb.mp hm;set q0:=sq m s (2^20-(k+1));have hq:c1 (q4 q0)=none:=by simpa[q0] using hf 0 bo
 have hm':cq c1 (q4 q0) v=cm:=by simpa[OptimalOTS.hash,Sp,sim,simulateQ_query,oracleImpl,randomOracle.run_eq,hq,mS] using hh
 subst hm';rc hd:dH v,_|w
 . W[hd] at hr;ob ⟨h4,hu⟩:=ih bo _ c2 o (λ i hi=>by W[qn (sN hk hi),(bo:2^20-k+i=2^20-(k+1)+(i+1))];X hf (i+1) bo) hr
   F ⟨λ q hq=>(h4 q hq).trans (qn λ e=>hq (cg Sigma.fst e)),?_⟩;rc o,_|p;trivial;intro hn;F hu λ u h hc=>?_;bc hu':u=q0;subst hu';W[cqs] at hc;W[<- os hc,hd];simp;W[qn (n2 hu')] at hc;X hn u h hc
 . W[hd] at hr;ob ⟨rfl,rfl⟩:=mp hr;F ⟨λ q hq=>qn λ e=>hq (cg Sigma.fst e),λ hn u h hc dv=>?_⟩;bc hu:u=q0;X hu;W[qn (n2 hu)] at hc;X absurd dv (hn u h hc)
L sH m s (S:Finset ValidIdx):∀ k, k<=2^20->∀ c:K, (∀ i < k, c (qS m s (2^20-k+i))=none)->E (sL m s k) c (λ o _=>match o with |some (_,v)=>I (v∈S)|none=>0)<=(S.card:R)/(mV:R):=by
 let sc:R:=S.card;let qb:R:=qB;let mv:R:=mV;let d:R:=sc/mv;let G (o:Op) (_:K):R:=match o with |some (_,v)=>I (v∈S)|none=>0;intro k;induction k with |zero=>intro _ c _;S[sL,ep]|succ k ih=>
 intro hk c hf;so[sL];set q0:=sq m s (2^20-(k+1));W[eH q0 _ c _ (by simpa[q0] using hf 0 bo)];let F0 (y:H):R:=match dH y with |some v=>I (v∈S)|none=>d
 tr dl (sLs λ y _=>(by rc hd:dH y,_|v;S[F0,hd];X ih bo _ λ i hi=>(by W[qn (sN hk hi),(bo:2^20-k+i=2^20-(k+1)+(i+1))];X hf (i+1) bo);W[ep];S[G,F0,hd]:E _ (cq c (q4 q0) y) G<=F0 y)) _
 let P1 (y:H):=∃ v∈S, dH y=some v;let P0 (y:H):=dH y=none
 have cS:(uf P1).card=S.card*qB:=by W[(by ext;S[P1]:(uf P1)=S.biUnion λ v=>uf λ y:H=>dH y=some v),card_biUnion λ v1 _ v2 _ hn=>disjoint_filter.mpr λ y _ a b=>hn (os (a.symm.trans b)),sR λ v _=>d1 v,sC,smul_eq_mul]
 have cn:(uf P0).card=2^256-mV*qB:=by have:(uf λ y:H=>(dH y).isSome=true).card=mV*qB:=(by W[<- card_validIdx_eq];X card_decodeValid_isSome);have:(uf λ y:H=>(dH y).isSome=true).card+(uf P0).card=2^256:=(by W[<- card_union_of_disjoint (disjoint_filter.mpr λ y _ a b=>by simp[P0] at b;simp[b] at a),(by ext y;cases h:dH y <;> S[P0,h]:_∪_=univ),cu,cB];rfl);om
 have t1:sc*qb=((mV*qB:ℕ):R)*d:=by W[nC,show d=sc*mv⁻¹ from dE _ _];(conv_lhs=>rw[<- one_mul (sc*qb),<- @ENNReal.mul_inv_cancel mv (nZ (by U mVal;om)) (nT _)]);ring
 W[sR λ y _=>(by U F0 P1 P0;cases dH y <;> S[I]:F0 y=I (P1 y)+I (P0 y)*d),sum_add_distrib,<- sum_mul,sI,sI,cS,cn,nC,t1,<- add_mul,<- cN,Nat.add_sub_of_le (le_of_lt mVal_mul_qBucket_lt),dE,mul_comm (p2 256),mA,mI (nZ (pow_ne_zero 256 bo)) bs,mul_one]
L mN v h z:mK none v h z=mk h z:=by U mK mC hN;simp
L aH o v z q:A (λ h:D=>I ((hc (mK o v h z) o) q≠none))<=B1 q.1:=by
 rc q,⟨l,u⟩;let M h:=mK o v h z;U B1;bc h1:l=137
 . subst h1;so[↓reduceIte]
   tr Am (g:=λ h=>∑ i:T×J, I (hN o i.1 i.2.1/\ni (M h) i.1 i.2=u)) λ h=>by F (Im λ h'=>?_).trans (Ie _);W[(by cases o <;> S[hc,kg,mc1];rfl:(hc (M h) o) (q1 u)=oP (M h) (λ k j=>hN o k j.1) u)] at h';rc c':oP (M h) (λ k j=>hN o k j.1) u,_|_;X absurd c' h';ob ⟨k,j,hh,he,_⟩:=o1 c';X ⟨(k,j),hh,he⟩
   W[As];F (sLs (λ(k,j) _=>by
    bc hh:hN o k j.1
    . have fn h:ni (M h) k j=fN h (k,jC j):=by rc j,⟨_|m,hj⟩ <;> S[M,mK,mC,KeyRec.nodeIn,fN,hh]
      so[hh,tA,fn];X aN k (jC j) (λ _=>u) (by rc j,⟨_|_,_⟩ <;> (intro _ _;rfl))
    . X Al λ _=>by S[I,hh]:∀ i∈(univ:Finset (T×J)), _<=1/p2 137)).trans_eq (by W[sC,cu,cp,cf,cf,nS,mO];norm_num)
 . bc h2:l=8704
   . subst h2;sr[h1];rc o,_|_
     . let tt:T->H:=λ k=>u.extractLsb' (256*k.1) HB
       tr Am (g:=λ h:D=>I ((λ k:T=>h.2 k J4)=tt)) λ h=>by
        F Im λ h'=>?_;have qu:u=ri (mk h z):=by by_contra hn;simp[mN,hc,kg,mc8,hn] at h'
        funext k;F bv λ i hi=>?_;have h2:i<256:=hi;ob hb:=cg (·.getLsbD (256*k.1+i)) qu;W[KeyRec.rootIn,getLsbD_packTops _ _ bo] at hb
        so[show (256*k.1+i)/256=k.1 from bo,show (256*k.1+i)%256=i from bo,KeyRec.top] at hb;dsimp[tt];W[BitVec.getLsbD_extractLsb',dT hi,bT,hb];rfl
       W[Ai wT];F Al λ h=>?_;W[(by funext t;S[wT,iK]:(λ t:T->H=>I ((λ k:T=>(wT (h,t)).1.2 k J4)=tt))=λ t=>I (t=tt)),Aq,Fintype.card_fun,cf,cB,<- pow_mul,show HB*34=8704 from rfl]
     . X Al λ _=>by sr[hc,mc8,I,ne_eq,not_true_eq_false];X zl
   . sr[h1,h2];X Al λ _=>by cases o <;> S[hc,kg,mco (q:=⟨l,u⟩) _ _ h1 h2,I]
L mn {o v h z} k (j:J) (h0:¬hN o k j.1):ni (mK o v h z) k j=ni (mk v z) k j:=by rc j,⟨_|m,hj⟩ <;> S[mK,mC,KeyRec.nodeIn,h0]
L mT {n w v h z} k:tp (mK (some (n,w)) v h z) k=tp (mk v z) k:=by S[KeyRec.top,mK,mC,(by U hN;om:¬hN (some (n,w)) k 15)]
L mW o v h z:vc (mK o v h z) o=vc (mk v z) o:=by rc o,_|⟨n,w⟩;rfl;U vc;ds;W[oPc mn λ k j a=>by S[mK,mC,show ¬hN (some (n,w)) k (j.1+1) by U hN at a ⊢;om],show ri (mK (some (n,w)) v h z)=ri (mk v z) by U KeyRec.rootIn;congr 1;funext k;X mT k];rfl
L cC l e (he:e<=ka):B1 l+B2 l+(if l=420 then e else 0)<=(bC l:R)*ka:=by
 U B1 B2;bc h1:l=137;subst h1;sr[show (137:ℕ)≠420 from bo,aZ];W[bc1,Nat.cast_one,one_mul,<- aA];X chain_charge_le
 bc h2:l=8704;subst h2;sr[h1,show (8704:ℕ)≠420 from bo,aZ];W[bc17,Nat.cast_ofNat];X root_charge_le
 bc h3:l=420;subst h3;sr[h1,h2,zA];W[show bC 420=1 from blockCost_encBits,Nat.cast_one,one_mul];X he
 sr[h1,h2,h3,aZ];X zl
def sB (V:Adversary) (r:KR) (m:Ms) (st:V.State) (o:Op):O Bool:=do let (m2,s2)<-V.forge st (oS r o);let ok<-hintedVerify r.pk m2 s2;return ok && decide ((oS r o).map (λ s=>(m,s))≠some (m2,s2))
def aC (V:Adversary) (r:KR) (m:Ms) (st:V.State):O Bool:=do let o<-sO m;sB V r m st o
def pK (V:Adversary) (r:KR):O Bool:=do let (m,st)<-V.choose r.pk;aC V r m st
def S0 (V:Adversary) (z:H) (m:Ms) (st:V.State) (o:Op) (a s:K) (p:D):R:=if GC p/\dC (kg (mk p z)) a/\¬SF (mk p z) a Z then E (sB V (mk p z) m st o) (uC (kg (mk p z)) s) b1 else 0
L sV {r:KR} (hg:GK r) o {a s:K} (h4:∀ q:Q, q.1≠420->s q=a q):¬SF r (uC (vc r o) s) a:=by
 rintro ⟨⟨l,u⟩,y,h0,hs,hS⟩;U SS at hS;bc h1:l=137
 . subst h1;so[↓reduceDIte] at hS;W[uc ((h4 (q1 u) bs).trans h0)] at hs;rc o,_|_;cases hs
   U vc at hs;dsimp only at hs;W[mc1] at hs;ob ⟨k',j',_,rfl,rfl⟩:=o1 hs
   have f k x (hx:x7 (r.2 k' j')=fN (r.1,r.2) (k,x)):=hg (show fN (r.1,r.2) (k',j'.succ)=fN (r.1,r.2) (k,x) from hx)
   ob ⟨k,j,hn,hy⟩|⟨k,hn,hy⟩:=hS
   . ob e:=f k (jC j.succ) (by W[hy,nE]);X hn (by W[(Prod.mk.inj e).1,(Fin.ext (by ob h:=cg (λ p=>p.2.1) e;dsimp at h ⊢;om):j'=jC j)])
   . ob e:=f k ⟨15,bo⟩ (by change x7 (r.2 k' j')=x7 (tp r k);W[hy]);X hn (by W[(Prod.mk.inj e).1,(Fin.ext (by ob h:=cg (λ p=>p.2.1) e;dsimp at h ⊢;om):j'=J4)])
 . bc h2:l=8704
   . subst h2;sr[h1] at hS;W[uc ((h4 (q8 u) bs).trans h0)] at hs;rc o,_|_;cases hs;U vc at hs;dsimp only at hs;W[mc8] at hs;simp[hS.1] at hs
   . sr[h1,h2] at hS
L hV {r:KR} (hg:GK r) o {a s:K} (h4:∀ q:Q, q.1≠420->s q=a q):¬HF (hc r o) (uC (vc r o) s) a:=by
 rintro ⟨⟨l,u⟩,h0,hs,hh⟩;have h4':(⟨l,u⟩:Q).1≠420:=λ h=>by dsimp at h;subst h;rc o,_|_;X hh (k4 r u);U hc at hh;X hh (mco (q:=q4 u) _ _ bs bs)
 W[uc ((h4 _ h4').trans h0)] at hs;X (dV hg o _).elim hh hs
def hP (o:Op) (v:D) (z:H) (c0:K) (G:D->Prop) (c:K):R:=A λ h:D=>I (G h/\HF (hc (mK o v h z) o) c c0)+I (G h/\SF (mK o v h z) c c0)
L hD o v z c0 G c q:A (λ y:H=>hP o v z c0 G (cq c q y))<=hP o v z c0 G c+B1 q.1+B2 q.1:=by
 let M h:=mK o v h z
 tr Am (g:=λ y=>hP o v z c0 G c+A (λ h=>I ((hc (M h) o) q≠none))+A λ h=>I (SS (M h) q y)) λ y=>by
  U hP;W[<- Aa,<- Aa];F Am λ h=>?_;bc hg:G h;so[hg,tA]
  . W[aA (I _+I _),add_add_add_comm];F al ((Im λ⟨q',h0,hc',ht⟩=>if e:q'=q then ir (e▸ht) else il ⟨q',h0,(by rw[qn e] at hc';exact hc'),ht⟩).trans (Io _ _)) ((Im λ⟨q',y',h0,hc',hs⟩=>if e:q'=q then ir (by subst e;W[cqs] at hc';X os hc'▸hs) else il ⟨q',y',h0,(by rw[qn e] at hc';exact hc'),hs⟩).trans (Io _ _))
  . S[I,hg]
 W[Aa,Aa,Ac,Ac];X al (al lr (aH o v z q)) (by W[Ao];X Al λ h=>aS _ q)
L bB V z m st o a s (h4:∀ q:Q, q.1≠420->s q=a q) (hu:UE s o m) (b':ℕ) (hb:∀ p:D, C (sB V (mk p z) m st o) b'):A (S0 V z m st o a s)<=(b':R)*ka:=by
 W[Ai (wM o)];F Al λ v=>?_;let v0:=mk v z;let M h:=mK o v h z;let G h:=GK (M h);let c0:=uC (vc v0 o) s;let b0:=sB V v0 m st o;let P c:=hP o v z a G c+I (IH c s o)
 have w0 h:vc (mk (mC o v h) z) o=vc v0 o:=mW o v h z
 have e0 h:sB V (mk (mC o v h) z) m st o=b0:=by U sB b0;W[(by rc o,_|⟨n,w⟩;rfl;so[oS,Option.map_some,Option.some.injEq];U encodeSig;congr 1;F List.flatMap_congr λ k _=>?_;U encodeChainPayload;ds;split_ifs with hd;X cg toBits (mT k);X cg toBits (mn k _ (by U hN;dsimp;om)):oS (mk (mC o v h) z) o=oS v0 o)];rfl
 have hi h:S0 V z m st o a s (mC o v h)<=E b0 c0 λ _ e=>I (G h/\HF (hc (M h) o) e a)+I (G h/\SF (M h) e a)+I (IH e s o):=by
  U S0;set r:=mk (mC o v h) z;bc h':GC (mC o v h)/\dC (kg r) a/\¬SF r a Z
  . sr[h'];ob ⟨hg,dA,ns⟩:=h';have gr:GK r:=hg
    have dS:dC (kg r) s:=λ q=>if h:q.1=420 then by rc q,⟨_,u⟩;dsimp at h;subst h;X il (k4 r u) else by W[h4 q h];X dA q
    have d0:dC (hc r o) (uC (vc r o) s):=λ q=>(dV gr o q).elim il λ hv=>(dS q).elim (λ h=>il (by rwa[<- uV gr o,uc hv] at h)) λ h=>ir (by U unionCache;W[h,hv];rfl)
    W[<- uV gr o,unionCache_assoc];tr E_IUB_disjoint _ _ _ d0 b1 bL;W[e0 h,w0 h];F E_mono_support λ b e hm=>?_;ob sS:=(subcache_unionCache_right _ _).trans (sg _ _ _ _ hm);bc de:dC (hc r o) e
    . sr[de,not_true_eq_false];cases b with |false=>S[b1]|true=>
      sr[b1];W[<- e0 h,<- w0 h] at hm;U sB at hm;ob ⟨⟨m2,s2⟩,_,_,r1⟩:=mb.mp hm;ob ⟨ok,_,hv,hp⟩:=mb.mp r1;ob ⟨hok,rfl⟩:=mp hp
      ob ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp hok.symm;subst h1;ob ⟨q,y,_,hc,hS⟩|hix:=fE sS hu de hv (of_decide_eq_true h2)
      . X (I1 ⟨gr,⟨q,y,by rc h':a q,_|ya;rfl;ob h1:=sS ((h4 q λ e=>by U SS at hS;simp[e] at hS).trans h');W[hc] at h1;X (ns ⟨q,y,rfl,os h1▸h',hS⟩).elim,hc,hS⟩⟩).trans ((la).trans ls)
      . X (I1 hix).trans la
    . so[de];X (I1 ⟨gr,by U DisjCache at de;push Not at de;ob ⟨q,hh,hc'⟩:=de;X ⟨q,(dA q).elim (λ h=>False.elim ((dV gr o q).elim hh λ hv=>hh (by rwa[<- uV gr o,uc hv] at h))) id,hc',hh⟩⟩).trans ((ls).trans ls)
  . sr[h'];X zl
 tr (Am hi).trans_eq (by W[aE];apply cg (E _ _);funext _ e;so[P,hP,Aa,Ac];rfl:_=E b0 c0 λ _ e=>P e)
 have p0:P c0=0:=by dsimp[P,hP];W[A0 λ h=>by dsimp[c0];W[<- w0 h,Iz λ⟨g,h'⟩=>hV g o h4 h',Iz λ⟨g,h'⟩=>sV g o h4 h',aZ],Iz (by rc o,_|_;X id;rintro ⟨u,_,hcs,hs,_⟩;dsimp only[c0] at hs;W[uc hcs] at hs;U vc at hs;dsimp only at hs;W[mco (q:=q4 u) _ _ bs bs] at hs;cases hs),aZ]
 have dB c q (_:c q=none):A (λ y:H=>P (cq c q y))<=P c+(bC q.1:R)*ka:=by
  have hI:A (λ y:H=>I (IH (cq c q y) s o))<=I (IH c s o)+if q.1=420 then (qB:R)/p2 256 else 0:=by
   rc o,_|⟨n1,v1⟩;S[IH,I,Ac]
   tr Am (g:=λ y=>I (IH c s (some (n1,v1)))+I (q.1=420/\dH y=some v1)) λ y=>(Im (P':=IH c s (some (n1,v1))\/(q.1=420/\dH y=some v1)) λ⟨u,h,h1,h2,h3⟩=>if e:q4 u=q then ir ⟨by W[<- e],by subst e;W[cqs] at h2;X os h2▸h3⟩ else il ⟨u,h,h1,(by rw[qn e] at h2;exact h2),h3⟩).trans (Io _ _)
   W[Aa,Ac];F al lr ?_;bc h4':q.1=420;sr[h4',tA];W[Ab,sI,d1 v1,p5];sr[h4',false_and];X Al λ _=>by S[I]
  dsimp only[P];W[Aa];X (al (hD o v z a G c q) hI).trans ((by ring:_=_).trans_le (al lr (cC q.1 _ stageB_enc_charge_le)))
 have:=mB () b0 (λ _=>pure) P ka dB (λ _=>P) (λ _ _ _ _=>ls) b' (λ _=>by W[bind_pure];X hb v) c0;rwa[p0,zA] at this
L bK V z (B':ℕ) (hB:∀ p:D, C (pK V (mk p z)) B'):A (λ p:D=>if GC p then E (pK V (mk p z)) (kg (mk p z)) b1 else 0)<=(B':R)*ka:=by
 let k:=z.extractLsb' 0 pkBits;let z0:D:=(λ _=>0#137,λ _ _=>0#256);let r p:=mk p z;let g p:=kg (r p);let B0 p c:=¬dC (g p) c\/SF (r p) c Z
 let P c:=hP none z0 z Z (λ _=>True) c+Y c;let G p (x:Ms×V.State) c:=if GC p then if B0 p c then 1 else E (aC V (r p) x.1 x.2) (uC (g p) c) b1 else 0
 tr Am (g:=λ p=>E (V.choose k) Z λ x a=>G p x a) λ p=>by
  bc hg:GC p
  . sr[hg];change E (pK V (r p)) (g p) b1<=_;U pK;W[eB,<- unionCache_empty_right (g p)];F (E_IUB_disjoint _ _ Z (DisjCache.empty_right _) _ λ _ _=>E1).trans (E_mono λ(m,st) a=>?_);dsimp[G];sr[hg];bc hd:¬dC (g p) a;S[B0,hd];bc hs:SF (r p) a Z;sr[B0,hd,hs,or_true];X E1;S[B0,hd,hs]
  . S[G,hg]
 W[aE]
 have p0:P Z=0:=by W[show P Z=hP none z0 z Z (λ _=>True) Z+0 by dsimp[P];W[show Y Z=0 by U Y;W[(by ext;S[BS]:BS Z=∅),(show VI Z=∅ from by ext;so[m1,notMem_empty,iff_false];rintro ⟨_,_,h,_⟩;cases h)];simp],aZ];U hP;X A0 λ p=>by W[Iz λ h=>h.2.choose_spec.2.1 rfl,Iz λ h=>by ob ⟨_,_,_,hc,_⟩:=h.2;cases hc];simp
 have dA c q (_:c q=none):A (λ y:H=>P (cq c q y))<=P c+(bC q.1:R)*ka:=by dsimp only[P];W[Aa];X (al (hD none z0 z Z (λ _=>True) c q) (Yd c q)).trans ((by ring:_=_).trans_le (al lr (cC q.1 ka lr)))
 have hC (x:Ms×V.State) a b' (hb:∀ p:D, C (aC V (r p) x.1 x.2) b'):A (λ p:D=>G p x a)<=P a+(b':R)*ka:=by
  rc x,⟨m,st⟩
  tr Am (g:=λ p=>(I (True/\HF (hc (mK none z0 p z) none) a Z)+I (True/\SF (mK none z0 p z) a Z))+E (sO m) a λ o s=>S0 V z m st o a s p) λ p=>by
   dsimp[G];bc hg:GC p
   . bc hb:B0 p a
     . sr[hg,hb,tA,mN,hc];X (I1 (hb.elim (λ h=>il (by U DisjCache at h;push Not at h;ob ⟨q,x,y⟩:=h;X ⟨q,rfl,y,x⟩)) ir)).trans ((Io _ _).trans ls)
     . sr[hg,hb];dsimp[B0] at hb;push Not at hb;ob ⟨hd,ns⟩:=hb;U aC;W[eB,E_unionCache_of_disjoint_queries (sO m) (λ q=>q.1=420) (oQ m) (g p) (λ⟨_,u⟩ hq=>by dsimp at hq;subst hq;X k4 _ u) a]
       F (la).trans' (E_mono λ o s=>by S[S0,g,r,hg,hd,ns])
   . S[hg]
  W[Aa,aE];so[P,hP];W[aA];F al lr ?_;U sO;W[E_sampleBits_bind,<- Ab]
  have h1 o c':A (S0 V z m st o a c')<=1:=Al λ _=>by U S0;sf;X E1;X zl
  tr Am (g:=λ s=>I (s∈BS a)+((VI a).card:R)/(mV:R)+(b':R)*ka) λ s=>by
   bc hbs:s∈BS a;X (eL λ o c'=>h1 o c').trans ((I1 hbs).trans ((ls).trans ls))
   have hf:∀ i < 2^20, a (qS m s (2^20-2^20+i))=none:=λ i _=>by so[BS,mem_filter,mem_univ,tA,not_exists,not_not] at hbs;X hbs m _
   tr E_mono_support (g:=λ o _=>(match o with |some (_,v)=>I (v∈VI a)|none=>0)+(b':R)*ka) λ o c' hm=>?_
   . ob ⟨h4,huf⟩:=sP m s (2^20) lr a c' o hf hm;have h2 p:=kR (hb p) a o c' (mb.mpr ⟨s,a,sS s a,hm⟩)
     rc o,_|⟨n1,v1⟩;W[zA];X bB V z m st none a c' h4 trivial b' h2
     bc hv:v1∈VI a;ds;X (h1 _ _).trans ((I1 hv).trans ls);X (bB V z m st _ a c' h4 (huf λ u h hc hd=>hv ((m1 a v1).mpr ⟨u,h,hc,hd⟩)) b' h2).trans la
   . W[E_add,E_const];X (al (sH m s (VI a) (2^20) lr a hf) lr).trans (by W[aA];X la)
  W[Aa,Aa,Ac,Ac,Ab,sI,filter_mem_eq_inter,univ_inter];U Y;X lr
 have:=mB z0 (V.choose k) (λ(p:D) x=>aC V (r p) x.1 x.2) P ka dA _ hC B' hB Z;rwa[p0,zA] at this
L sec:hintedScheme.Secure:=λ V B0 hB=>by
 let eb:PublicKey×KR->O Bool:=λ p=>do let (m,t)<-V.choose p.1;let s1<-hintedSign p.2 m;let (m',s')<-V.forge t s1;let b<-hintedVerify p.1 m' s';return b && decide (s1.map (λ s=>(m,s))≠some (m',s'))
 have hbe (r:KR):eb (r.pk,r)=pK V r:=by U eb pK aC sB;congr 1;funext (m,t);ds;W[hE,pM,bA];so[Function.comp_apply,pB]
 ob ⟨h5,hB'⟩:=kH (hB:C (hK>>=eb) B0)
 W[(by W[probTrue_eq_E];change E (hK>>=eb) Z b1=_;W[eB];X E_congr_support λ(pk,r) c hm=>by ob ⟨rfl,-⟩:=keygen_consistent hm;W[hbe r]:probTrue (experiment hintedScheme V)=E hK Z λ p c=>E (pK V p.2) c b1)]
 F (kA (λ r c=>E (pK V r) c b1) λ _ _=>E1).trans_lt ?_;F (Al (c:=((B0-527:ℕ):R)*ka+(147696:R)/p2 137) λ z:H=>?_).trans_lt ?_
 . let f p:=E (pK V (mk p z)) (kg (mk p z)) b1;W[(by funext p;U I;bc h:GC p <;> S[h]:(λ p:D=>if GC p then f p else 1)=λ p=>(if GC p then f p else 0)+I (¬GC p)),Aa]
   X al (bK V z (B0-527) λ p=>hbe (mk p z)▸hB' (mk p z)) Ch
 . F (ENNReal.add_lt_add_left (by U kappa securityBits;X mul_ne_top (nT _) (div_ne_top bs (by norm_num))) keygen_coll_lt).trans_eq ?_;W[<- add_mul,<- show ((527:ℕ):R)=527 from rfl,<- cN,Nat.sub_add_cancel h5];U kappa;W[mO]
end
end _S
theorem hintedScheme_secure:hintedScheme.Secure:=_S.sec
end OtsRiscvHint309
end
section

open OptimalOTS OptimalOTS.Riscv RiscvZkvm.Rv64

namespace OtsRiscvHint309
namespace P
open List Reg

abbrev w12 := BitVec.ofNat 12
abbrev w64 := BitVec.ofNat 64
abbrev adm := admittedInstruction
def nop : Instr := .ADDI x0 x0 0#12
def adv (δ : ℕ) : List Instr := [.ADDI x10 x10 (w12 (32 * δ)), .ADDI x12 x12 (w12 (32 * δ))]
def rej3 : List Instr := [.ADDI x10 x0 0#12, .ADDI x5 x0 0#12, .ECALL]
def ln (δ d : ℕ) : List Instr := if d > 0 then adv δ ++ replicate d .ECALL else []
def lns (j p : ℕ) : List ℕ → List Instr
  | [] => adv (j - p) ++ [.JALR x0 x1 0#12]
  | d :: ds => ln (j - p) d ++ lns (j + 1) (if d > 0 then j else p) ds
def sCore (a b c : ℕ) := lns 1 0 [a, b, c]
theorem lLn (δ d : ℕ) : (ln δ d).length = if d > 0 then 2 + d else 0 := by unfold ln adv; split_ifs <;> simp; omega
theorem lLns (j p : ℕ) (ds : List ℕ) : (lns j p ds).length = (ds.map fun d => if d > 0 then 2 + d else 0).sum + 3 := by
  induction ds generalizing j p with | nil => rfl | cons d ds ih => simp [lns, lLn, ih]; omega
theorem d0_sc (c : Fin 32768) : let t := decode4Nat c.val; t.1 + (sCore t.2.1 t.2.2.1 t.2.2.2).length = w4 c := by
  dsimp only; rw [sCore, lLns]; unfold w4 wBlkHint; dsimp only; simp; split_ifs <;> omega
def sBody (s : ℕ) : List Instr :=
  let c := sCore (s % 16) ((s / 16) % 16) ((s / 256) % 16)
  if c.length ≤ 39 then replicate (39 - c.length) .ECALL ++ c else replicate 39 nop
theorem lSB (s : ℕ) : (sBody s).length = 39 := by unfold sBody; dsimp only; split_ifs <;> simp; omega
def epT : List Instr :=
  [ .ANDI x6 x21 3327#12, .BNE x6 x0 56#13, .ADDI x10 x12 3040#12, .LUI x11 2#20, .ADDI x11 x11 512#12
  , .ECALL, .LD x6 x12 0#12, .LD x7 x12 2944#12, .BNE x6 x7 28#13, .LD x6 x12 8#12, .LD x7 x12 2952#12
  , .BNE x6 x7 16#13, .ADDI x10 x0 1#12, .ADDI x5 x0 0#12, .ECALL ] ++ rej3
def b8Ep (w : ℕ) : List Instr := .ADDI x21 x21 (w12 (3378 + w)) :: epT
def b8S (k : ℕ) : List Instr :=
  let p := decode8Nat (k % 128)
  let q := replicate p.1 .ECALL ++ adv 1 ++ replicate p.2 .ECALL ++ b8Ep (wBlkLast p.1 p.2)
  q ++ replicate (64 - q.length) nop
theorem lB8S (k : ℕ) : (b8S k).length = 64 := by
  unfold b8S; dsimp only; have hb := decode8_bounds ⟨k % 128, Nat.mod_lt _ (by decide)⟩
  unfold decode8 at hb; dsimp only at hb; simp [adv, b8Ep, epT, rej3]; omega
def tIdx (c : ℕ) :=
  let t := decode4Nat c
  83984 + (t.2.1 + 16 * t.2.2.1 + 256 * t.2.2.2) * 39 + (39 - (sCore t.2.1 t.2.2.1 t.2.2.2).length - t.1)
def tStub (c : ℕ) : List Instr :=
  let t := decode4Nat c
  [ .ADDI x21 x21 (w12 (256 * zCount4 t + (wBlkHint t.1 t.2.1 t.2.2.1 t.2.2.2 + 1)))
  , .JAL x0 (BitVec.ofNat 21 ((tIdx c - (18448 + 2 * c + 1)) * 4)) ]
def d1 (r : Reg) (sh : Bool) : List Instr := .AND x6 r x20 :: (if sh then [.SRLI r r 15#6] else []) ++ [.ADD x6 x18 x6, .JALR x1 x6 0#12]
def dR (r : Reg) : ℕ → List Instr | 0 => [] | k + 1 => d1 r (k != 0) ++ dR r k
def mCode : List Instr :=
  [ .ADDI x5 x0 1#12, .ADDI x10 x11 0#12, .ADDI x11 x0 420#12, .ECALL, .LHU x6 x12 30#12
  , .BEQ x6 x0 200#13, .LD x8 x12 0#12, .LD x7 x12 32#12, .BNE x8 x7 188#13, .LD x9 x12 8#12
  , .LD x7 x12 40#12, .BNE x9 x7 176#13, .LBU x28 x12 16#12, .ADDI x10 x12 48#12, .ADDI x12 x10 0#12
  , .ADDI x11 x0 137#12, .AUIPC x18 18#20, .AUIPC x19 1#20, .LUI x20 64#20, .ADDI x20 x20 4088#12
  , .SLLI x8 x8 3#6, .SLLI x9 x9 3#6 ] ++ dR x8 4 ++ dR x9 4 ++ [.SLLI x28 x28 8#6, .ADD x28 x19 x28, .JALR x0 x28 0#12] ++ rej3
def sec (n : ℕ) (f : ℕ → List Instr) := (range n).flatMap f
theorem lSec {n st} {f : ℕ → List Instr} (h : ∀ k < n, (f k).length = st) : (sec n f).length = n * st := by
  unfold sec; induction n with
  | zero => simp
  | succ n ih => rw [range_succ, flatMap_append, length_append, flatMap_cons, flatMap_nil, append_nil, ih (fun k hk => h k (by omega)), h n (by omega), Nat.add_mul, one_mul]
theorem aSec {n} {f : ℕ → List Instr} (h : ∀ k i, i ∈ f k → adm i = true) : ∀ i ∈ sec n f, adm i = true := by
  intro i hi; unfold sec at hi; rw [mem_flatMap] at hi; obtain ⟨k, _, hk⟩ := hi; exact h k i hk
theorem pSec {code base n st} {f : ℕ → List Instr} (hl : ∀ j < n, (f j).length = st) (hp : ProgramAt code base (sec n f)) {k} (hk : k < n) :
    ProgramAt code (base + w64 (4 * (k * st))) (f k) := by
  unfold sec at hp
  have hr : range n = range k ++ k :: (range (n - 1 - k)).map (· + (k + 1)) := by
    conv_lhs => rw [show n = k + (1 + (n - 1 - k)) by omega]
    rw [range_add, range_add]; simp only [range_one, singleton_append, map_cons, map_map]
    congr 2; apply map_congr_left; intro x _; simp only [Function.comp_apply]; omega
  rw [hr, flatMap_append, flatMap_cons] at hp; have hs := hp.suffix.prefix
  rwa [show ((range k).flatMap f).length = k * st from lSec fun j hj => hl j (by omega)] at hs
attribute [irreducible] sec
def buildCode := mCode ++ replicate 983 nop ++ sec 256 b8S ++ replicate 1023 nop ++ sec 32768 tStub ++ sec 4096 sBody
def img : Image := ⟨buildCode, []⟩
theorem img_code_eq : img.code = buildCode := rfl
theorem img_data_eq : img.data = [] := rfl
theorem lMC : mCode.length = 58 := rfl
theorem lB8 : (sec 256 b8S).length = 16384 := lSec fun k _ => lB8S k
theorem lTr : (sec 32768 tStub).length = 65536 := lSec (st := 2) fun _ _ => rfl
theorem lBC : buildCode.length = 243728 := by
  unfold buildCode; simp only [length_append, length_replicate, lMC, lB8, lTr, lSec (n := 4096) (st := 39) (f := sBody) fun k _ => lSB k]
private theorem img_sz_aux (x : Image) (hc : x.code.length = 243728) (hd : x.data = []) : x.byteSize < 1048576 := by
  unfold Image.byteSize; rw [hc, hd, length_nil]; omega
theorem img_sz : img.byteSize < 1048576 := img_sz_aux img (by rw [img_code_eq]; exact lBC) img_data_eq
theorem aLns (j p : ℕ) (ds : List ℕ) : ∀ i ∈ lns j p ds, adm i = true := by
  induction ds generalizing j p with
  | nil => intro i hi; simp only [lns, adv, mem_append, mem_cons, not_mem_nil, or_false] at hi; rcases hi with (rfl | rfl) | rfl <;> rfl
  | cons d ds ih =>
    intro i hi; simp only [lns, mem_append] at hi; rcases hi with h | h
    · unfold ln at h; split_ifs at h
      · simp only [adv, mem_append, mem_cons, not_mem_nil, or_false, mem_replicate] at h; rcases h with (rfl | rfl) | ⟨_, rfl⟩ <;> rfl
      · cases h
    · exact ih _ _ _ h
private theorem img_valid_aux (x : Image) (hc : x.code = buildCode) (hd : x.data = [])
    (hl : buildCode.length ≤ 262144) (ha : ∀ i ∈ buildCode, adm i = true) : x.Valid := by
  unfold Image.Valid; rw [hc, hd]; exact ⟨hl, by simp, ha⟩
private theorem buildCode_adm : ∀ i ∈ buildCode, adm i = true := by
  intro i hi
  simp only [buildCode, mem_append, mem_replicate] at hi
  rcases hi with ((((h | ⟨_, rfl⟩) | h) | ⟨_, rfl⟩) | h) | h
  · exact all_eq_true.mp (rfl : mCode.all adm = true) i h
  · rfl
  · refine aSec (fun k j hj => ?_) i h
    unfold b8S at hj; simp only [adv, mem_append, mem_replicate, mem_cons, not_mem_nil, or_false, b8Ep] at hj
    rcases hj with (((⟨_, rfl⟩ | rfl | rfl) | ⟨_, rfl⟩) | rfl | hj) | ⟨_, rfl⟩ <;> try rfl
    exact all_eq_true.mp (rfl : epT.all adm = true) j hj
  · rfl
  · refine aSec (fun c j hj => ?_) i h
    unfold tStub at hj; simp only [mem_cons, not_mem_nil, or_false] at hj; rcases hj with rfl | rfl; · rfl
    · simp only [adm, admittedInstruction, BitVec.toNat_ofNat, beq_iff_eq]; rw [show (2 ^ 21 : ℕ) = 2 * 2 ^ 20 by decide]; omega
  · refine aSec (fun s j hj => ?_) i h
    unfold sBody at hj; dsimp only at hj; split_ifs at hj
    · rw [mem_append, mem_replicate] at hj; rcases hj with ⟨_, rfl⟩ | hj; exact rfl; exact aLns _ _ _ _ hj
    · rw [mem_replicate] at hj; rw [hj.2]; rfl
theorem img_valid : img.Valid := img_valid_aux img img_code_eq img_data_eq (by rw [lBC]; omega) buildCode_adm
theorem wadd4 (a : Word) (m n : ℕ) : a + w64 (4 * m) + w64 (4 * n) = a + w64 (4 * (m + n)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod, ← Nat.mul_add]
abbrev C := loadProgram codeBase img.code
abbrev B (n : ℕ) := codeBase + w64 (4 * n)
theorem pB : ProgramAt C codeBase buildCode := by rw [C, img_code_eq]; exact loadProgram_programAt (by rw [lBC]; omega)
theorem pAt {a b : List Instr} {n} (h : ProgramAt C codeBase (a ++ b)) (hl : a.length = n) : ProgramAt C (B n) b := by
  simpa only [B, hl] using h.suffix
theorem pMain : ProgramAt C codeBase mCode := by have h := pB; unfold buildCode at h; exact h.prefix.prefix.prefix.prefix.prefix
theorem pB8 {k} (h : k < 256) : ProgramAt C (B (1041 + k * 64)) (b8S k) := by
  have hp := pB; unfold buildCode at hp
  simpa only [B, wadd4] using pSec (fun j _ => lB8S j) (pAt hp.prefix.prefix.prefix (by simp only [length_append, length_replicate, lMC])) h
theorem pTr {c} (h : c < 32768) : ProgramAt C (B (18448 + 2 * c)) (tStub c) := by
  have hp := pB; unfold buildCode at hp
  have hr := pSec (st := 2) (fun _ _ => rfl) (pAt (n := 18448) hp.prefix (by simp only [length_append, length_replicate, lMC, lB8])) h
  rw [B, wadd4] at hr; simpa only [B, show 18448 + c * 2 = 18448 + 2 * c by omega] using hr
theorem pBd {s} (h : s < 4096) : ProgramAt C (B (83984 + s * 39)) (sBody s) := by
  have hp := pB; unfold buildCode at hp
  simpa only [B, wadd4] using pSec (fun j _ => lSB j) (pAt hp (by simp only [length_append, length_replicate, lMC, lB8, lTr])) h
attribute [irreducible] buildCode

end P
end OtsRiscvHint309
end
section
open OptimalOTS OptimalOTS.Riscv OptimalOTS.RiscvHint OptimalOTS.OracleAlgorithm OracleSpec OracleComp RiscvZkvm.Rv64
namespace OtsRiscvHint309
open P
namespace S
open Reg BitVec List MachineState
abbrev H:=BitVec hashBits
abbrev M:=MachineState
abbrev Q:=OracleComp Spec
abbrev W:=Word
abbrev PK:=PublicKey
abbrev pA:=ProgramAt
abbrev eG:=@eq_of_getLsbD_eq
abbrev eN:=@eq_of_toNat_eq
abbrev dT:=@decide_eq_true
abbrev dF:=@decide_eq_false
abbrev bT:=Bool.true_and
abbrev bF:=Bool.false_eq_true
abbrev gE:=@getLsbD_extractLsb'
abbrev gR:=@getLsbD_ushiftRight
abbrev gO:=@getLsbD_ofBits
abbrev tN:=@toNat_ofNat
abbrev tA:=@toNat_add
abbrev tB:=@Nat.testBit_eq_decide_div_mod_eq
abbrev nn:=@Classical.not_not
abbrev gNo:=@List.getElem?_eq_none
abbrev gT:=@List.getElem?_take_of_lt
abbrev pL:=@Nat.pow_le_pow_right
abbrev mL:=@Nat.mod_eq_of_lt
abbrev cA:=@congrArg
local notation "N"=>Nat
local notation "R"=>getReg
local notation "E"=>BitVec.extractLsb'
local notation "gL"=>BitVec.getLsbD
local notation "zE"=>BitVec.zeroExtend
local notation "sB"=>signatureBase
local notation "pB"=>publicKeyBase
local notation "mB"=>messageBase
local notation "cB"=>codeBase
local notation "wH"=>writeHash
local notation "aC"=>addCycles
local notation "sE"=>signExtend12
local notation "bV"=>bytesOfVector
local notation "hV"=>hashArgumentsValid
local notation "wB"=>writeBytesAsWords
local notation "iV"=>isValidDwordAccess
local notation "lV"=>loadView
local notation "Oh"=>OptimalOTS.hash
local notation "ex"=>execute
local notation "J"=>w64
local macro "O":term=>`(by omega)
local macro "D":term=>`(by decide)
local macro "T":term=>`(rfl)
local macro "$("t:tacticSeq")":term=>`(by $t)
local macro "SR"t:term:max:term=>`(show $t from rfl)
local macro "SO"t:term:max:term=>`(show $t from by omega)
local macro "SD"t:term:max:term=>`(show $t from by decide)
local macro "Z":tactic=>`(tactic|omega)
local macro "Y":tactic=>`(tactic|decide)
local macro "F":tactic=>`(tactic|rfl)
local macro "V""["ts:Lean.Parser.Tactic.rwRule,*"]":tactic=>`(tactic|rw[$ts,*])
local macro "P""["ts:Lean.Parser.Tactic.simpLemma,*"]":tactic=>`(tactic|simp[$ts,*])
local macro "K""["ts:Lean.Parser.Tactic.simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*])
local macro "I""["ts:Lean.Parser.Tactic.simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*,↓reduceIte])
local macro "I0":tactic=>`(tactic|simp only [↓reduceIte])
local macro "X"t:term:tactic=>`(tactic|exact $t)
local macro "bc"h:ident":"p:term:tactic=>`(tactic|by_cases $h : $p)
local macro "uf"l:ident+:tactic=>`(tactic|unfold $l*)
local macro "ob"p:Lean.Parser.Tactic.rcasesPatMed":="t:term:tactic=>`(tactic|obtain $p := $t)
local macro "rf"t:term:tactic=>`(tactic|refine $t)
local macro "hv"h:ident":="t:term:tactic=>`(tactic|have $h := $t)
local macro "hv"h:ident":"ty:term":="t:term:tactic=>`(tactic|have $h : $ty := $t)
lemma iL{p:Prop} [Decidable p]{A}{a b:A}(h:p):(if p then a else b)=a:=if_pos h
lemma iR{p:Prop} [Decidable p]{A}{a b:A}(h:¬p):(if p then a else b)=b:=if_neg h
def U(t:N->H)(k:N)(y:H)(i:N):H:=if i=k then y else t i
lemma U_eq(t k y):U t k y k=y:=by P[U]
lemma U_ne(t){k i}(y)(h:i≠k):U t k y i=t i:=by P[U,h]
lemma U_id(t k a b):U (U t k a) k b=U t k b:=funext λi=>$(uf U;split_ifs<;>F)
lemma U_self{t k y}(h:t k=y):U t k y=t:=funext λi=>$(bc e:i=k;(subst e;V[U_eq,h]);V[U_ne _ _ e])
def vN(v:View):BitVec 164:=ofBits 164 (v.take 164)
def v0(v:View):W:=ofBits 64 ((v.drop 256).take 64)
def v1(v:View):W:=ofBits 64 ((v.drop 320).take 64)
def iS(v:View)(k:N):H:=ofBits hashBits ((v.drop (384+256*k)).take hashBits)
def eC(v:View)(x:Idx)(k:Fin 34):Q H:=if cutOfIdx x k=0 then pure (iS v k.1) else evalChain (cutOfIdx x k) (ofBits 137 ((v.drop (384+256*k.1)).take 137))
def eS(v:View)(x:Idx):N->N->(N->H)->Q (N->H)
|_,0,t=>pure t
|k,r+1,t=>if hk:k<34 then eC v x ⟨k,hk⟩>>=λy=>eS v x (k+1) r (U t k y) else pure t
def mS(pk:PK)(m:Message)(v:View):Q Bool:=do
 let h<-Oh (encInput (vN v) m)
 if E 240 16 h=0#16 then pure false else if E 0 64 h≠v0 v then pure false else if E 64 64 h≠v1 v then pure false else
  let x:=idxOfHash h;let t<-eS v x 0 34 (iS v)
  if wTot x=wTarget/\zLo<=zTot x/\zTot x<=zHi then let r<-Oh (packTops λk=>t k.1);pure (decide ((E 0 pkBits r:PK)=pk)) else pure false
lemma eS_s(v x k r t)(hk:k<34):eS v x k (r+1) t=(eC v x ⟨k,hk⟩>>=λy=>eS v x (k+1) r (U t k y)):=by K[eS,hk,↓reduceDIte]
lemma eS_a(v x k r1 r2 t):eS v x k (r1+r2) t=(eS v x k r1 t>>=eS v x (k+r1) r2):=by
 induction r1 generalizing k t with|zero=>P[eS]|succ r1 ih=>
  V[Nat.succ_add];uf eS;bc hk:k<34
  . K[hk,↓reduceDIte,bind_assoc];congr 1;funext y;have:=ih (k+1) (U t k y);rwa[(O:k+1+r1=k+(r1+1))] at this
  . K[hk,↓reduceDIte,pure_bind];cases r2 with|zero=>F|succ r2=>uf eS;P[SO(¬(k+(r1+1)<34))]
def MA(oa:Q Outcome)(sp:Q Bool)(a:N)(ok:Prop):Prop:=
 (ok->decision<$>oa=some<$>sp)/\(∀c,some (true,c)∈support oa->a+c=309)/\
 (∀c c0 c1,(some (true,c),c1)∈support ((simulateQ oracleImpl oa).run c0)->(true,c1)∈support ((simulateQ oracleImpl sp).run c0))
lemma mm'{A B G}(g:B->G)(f:A->B)(x:Q A):g<$>(f<$>x)=(g∘f)<$>x:=by V[map_eq_pure_bind,map_eq_pure_bind,map_eq_pure_bind,bind_assoc];F
lemma acI{d c o}(h:aC d o=some (true,c)):∃y,o=some (true,y)/\d+y=c:=by
 cases o with
 |none=>simp[addCycles] at h
 |some p=>rcases p with ⟨b,y⟩;simp only [addCycles,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h;X⟨y,$(V[h.1]),h.2⟩
section
variable {oa:Q Outcome}{sp:Q Bool}{d a f:N}{ok:Prop}
lemma MA.ac(h:MA oa sp (a+d) ok):MA (aC d<$>oa) sp a ok:=
 ⟨λf=>$(V[mm',(funext λo=>$(cases o<;>F):decision∘aC d=decision)];X h.1 f),
  λc hc=>$(rw[support_map] at hc;ob ⟨o,ho,he⟩:=hc;ob ⟨y,rfl,rfl⟩:=acI he;have:=h.2.1 y ho;Z),
  λc c0 c1 hc=>$(rw[simulateQ_map,StateT.run_map,support_map] at hc;ob ⟨⟨o,c'⟩,hm,he⟩:=hc;simp only [Prod.mk.injEq] at he;ob ⟨y,rfl,-⟩:=acI he.1;V[<-he.2];X h.2.2 y c0 c' hm)⟩
lemma MA.pn(hn:¬ok):MA (pure none) sp a ok:=⟨λf=>absurd f hn,λ_ h=>$(simp at h),λ_ _ _ h=>$(simp[simulateQ_pure,StateT.run_pure] at h)⟩
lemma MA.mn{P' Q':Prop}(h:MA oa sp a P')(hp:Q'->P'):MA oa sp a Q':=⟨λq=>h.1 (hp q),h.2.1,h.2.2⟩
lemma MA.bd{A:Type}(o:Q A)(f:A->Q Outcome)(g:A->Q Bool)(h:∀y,MA (f y) (g y) a ok):MA (o>>=f) (o>>=g) a ok:=
 ⟨λhf=>$(V[map_bind,map_bind];congr 1;funext y;X(h y).1 hf),
  λc hc=>$(rw[mem_support_bind_iff] at hc;ob ⟨y,_,hy⟩:=hc;X(h y).2.1 c hy),
  λc c0 c1 hc=>$(rw[simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at hc ⊢;ob ⟨⟨y,cm⟩,hy,hr⟩:=hc;X⟨⟨y,cm⟩,hy,(h y).2.2 c cm c1 hr⟩)⟩
end
def exB(n:N)(s:M):Instr->Q Outcome
|.ECALL=>if R s x5=0 then if R s x10=0 then pure (some (false,1)) else if R s x10=1 then pure (some (true,1)) else pure none
 else if R s x5=hashCall then if hV s then Oh (hashInput s).2>>=λy=>aC (blockCost (hashInput s).1)<$>ex n (wH s y) else pure none else pure none
|_=>match step s with|none=>pure none|some q=>aC 1<$>ex n q
lemma exU(n:N)(s:M){i:Instr}(hc:s.code s.pc=some i)(ha:adm i=true):ex (n+1) s=exB n s i:=by
 change (match s.code s.pc with|none=>pure none|some ins=>if !adm ins then pure none else exB n s ins)=_;V[hc];P[ha]
def RT(s q:M)(d:N):Prop:=∀n,ex n s=if d<=n then aC d<$>ex (n-d) q else pure none
lemma RT.rf(s:M):RT s s 0:=λn=>$(P[(funext λo=>$(cases o<;>P[addCycles]):aC 0=id)])
lemma RT.s1{s q:M}{i:Instr}(hc:s.code s.pc=some i)(ha:adm i=true)(hn:i≠.ECALL)(hs:step s=some q):RT s q 1:=λn=>$(cases n with|zero=>F|succ n=>I[Nat.add_sub_cancel,Nat.succ_le_succ_iff,Nat.zero_le];V[exU n s hc ha];cases i<;>simp_all[exB])
lemma RT.tr{s0 s1 s2:M}{a b:N}(h1:RT s0 s1 a)(h2:RT s1 s2 b):RT s0 s2 (a+b):=λn=>by
 V[h1 n];bc h1n:a<=n
 . I[h1n];V[h2 (n-a)];bc h2n:b<=n-a
   . I[h2n,SO(a+b<=n),mm',(funext λo=>$(cases o with|none=>F|some _=>P[addCycles,Nat.add_assoc]):aC a∘aC b=aC (a+b)),(O:n-a-b=n-(a+b))]
   . I[h2n,map_pure];V[iR (O:¬(a+b<=n))];F
 . I[h1n];V[iR (O:¬(a+b<=n))]
lemma MA.rt{s q:M}{d a f:N}{sp:Q Bool}(hr:RT s q d)(hc:∀m,MA (ex m q) sp (a+d) (f<=m)):∀n,MA (ex n s) sp a (d+f<=n):=λn=>$(V[hr n];bc hd:d<=n;(I[hd];X(hc (n-d)).ac.mn O);I[hd];X MA.pn O)
lemma MA.hl{s:M}{a:N}{b:Bool}(hb:b=true->a+1=309)(hc:s.code s.pc=some .ECALL)(ht:R s x5=0)(ha:R s x10=if b then 1 else 0):∀n,MA (ex n s) (pure b) a (1<=n):=λn=>by
 cases n with|zero=>X MA.pn O|succ n=>
  V[exU n s hc T];cases b with
  |false=>I[exB,ht,ha];X⟨λ_=>$(P[decision]),λ_ h=>$(simp at h),λ_ _ _ h=>$(simp[simulateQ_pure,StateT.run_pure] at h)⟩
  |true=>I[exB,ht,ha,(D:(1:W)≠0)];X⟨λ_=>$(P[decision]),λ_ h=>$(simp at h;V[h];X hb T),λ_ _ _ h=>$(simp[simulateQ_pure,StateT.run_pure] at h ⊢;X h.2)⟩
lemma MA.hs{s:M}{k:N}{u:BitVec k}{g:H->Q Bool}{a f:N}(hc:s.code s.pc=some .ECALL)(ht:R s x5=1)
  (hv:hV s=true)(hi:hashInput s=⟨k,u⟩)(ho:∀y m,MA (ex m (wH s y)) (g y) (a+blockCost k) (f<=m)):∀n,MA (ex n s) (Oh u>>=g) a (1+f<=n):=λn=>$(cases n with|zero=>X MA.pn O|succ n=>V[exU n s hc T];I[exB,ht,hashCall,hv,(D:(1:W)≠0)];V[hi];X MA.bd (Oh u) _ g λy=>(ho y n).ac.mn O)
structure RTo{A:Type}(s:M)(oa:Q A)(d:N)(p:A->M->Prop):Prop where
 go:∀{g:A->Q Bool}{a f},(∀y q,p y q->∀m,MA (ex m q) (g y) (a+d) (f<=m))->∀n,MA (ex n s) (oa>>=g) a (d+f<=n)
section
variable {A B:Type}{s q:M}{oa:Q A}{ob:A->Q B}{d d1 d2:N}{p p':A->M->Prop}{r:B->M->Prop}
lemma RTo.pu{y:A}(h:p y s):RTo s (Pure.pure y) 0 p:=⟨λhc n=>$(V[pure_bind];X(hc y s h n).mn O)⟩
lemma RTo.rt(hr:RT s q d1)(h:RTo q oa d2 p):RTo s oa (d1+d2) p:=⟨λhc n=>(MA.rt hr (λm=>h.go (λy u hp m'=>$(V[Nat.add_assoc];X hc y u hp m')) m) n).mn O⟩
lemma RTo.bd(h1:RTo s oa d1 p)(h2:∀y u,p y u->RTo u (ob y) d2 r):RTo s (oa>>=ob) (d1+d2) r:=⟨λhc n=>$(V[bind_assoc];X(h1.go (λy u hp=>(h2 y u hp).go λb z hq m=>$(V[Nat.add_assoc];X hc b z hq m)) n).mn O)⟩
lemma RTo.wk(h:RTo s oa d p)(hw:∀y u,p y u->p' y u):RTo s oa d p':=⟨λhc=>h.go λy u hp=>hc y u (hw y u hp)⟩
lemma RTo.h1{k:N}{u:BitVec k}(hc:s.code s.pc=some .ECALL)(ht:R s x5=1)(hv:hV s=true)(hi:hashInput s=⟨k,u⟩)(hb:blockCost k=1):RTo s (Oh u) 1 (λy u=>u=wH s y):=
 ⟨λhc' n=>MA.hs hc ht hv hi (λy m=>$(V[hb];X hc' y (wH s y) T m)) n⟩
end
def sA(k:N):W:=0x400060#64+J (32*k)
lemma wA(a b:N):J a+J b=J (a+b):=eN $(P[Nat.add_mod])
lemma w4p(p:W)(j:N):p+4#64+J (4*j)=p+J (4*(j+1)):=by simpa only [SR(J (4*1)=4#64),(O:1+j=j+1)] using wadd4 p 1 j
lemma gbF(f:N->Bool)(r:N)(hr:r<8):gL (BitVec.ofNat 8 ((range 8).foldl (λn k=>n+if f k then 2^k else 0) 0)) r=f r:=by
 hv h:∀m,let S:=(range m).foldl (λn k=>n+if f k then 2^k else 0) 0;S<2^m/\∀i<m,S.testBit i=f i:=λm=>by
  induction m with|zero=>X⟨$(simp),λ_ _=>O⟩|succ m ih=>
   dsimp only at ih ⊢;V[range_succ,foldl_append];K[foldl_cons,foldl_nil];rf⟨$(V[Nat.pow_succ];split_ifs<;>Z),λi hi=>?_⟩;bc e:i=m
   . subst e;V[tB];cases f i;(P[Nat.div_eq_of_lt ih.1]);P[Nat.add_div_right _ (Nat.two_pow_pos i),Nat.div_eq_of_lt ih.1]
   . V[<-ih.2 i O,tB,tB];cases f m;(simp);I[($(V[<-Nat.pow_succ',<-pow_add,(O:i+(m-1-i+1)=m)]):2^m=2^i*(2*2^(m-1-i))),Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),mul_comm 2];simp
 V[getLsbD_ofNat,dT hr,bT];X(h 8).2 r hr
lemma grI(s:M)(r r':Reg)(v:W):R (setReg s r v) r'=if r'=x0 then 0#64 else if r'=r then v else R s r':=by cases r<;>cases r'<;>F
lemma gbL(bs:List (BitVec 8))(i:N)(hi:i<64):gL (bytesToWordLE bs) i=gL (bs[i/8]?.getD 0#8) (i%8):=by
 hv hs:∀(b:BitVec 8)(n:W),n.toNat<64->n.toNat%8=0->gL ((zE 64 b:W)<<<n) i=if i/8=n.toNat/8 then gL b (i%8) else false:=λb n hl h8=>by
  change gL ((zE 64 b:W)<<<n.toNat) i=_;V[getLsbD_shiftLeft,getLsbD_setWidth,dT hi,bT];bc e:i/8=n.toNat/8
  . I[e,dF (O:¬(i<n.toNat)),Bool.not_false,(O:i-n.toNat=i%8),(O:i%8<64),decide_true,bT]
  . I[e];bc h1:i<n.toNat;(P[h1]);have:gL b (i-n.toNat)=false:=by change b.toNat.testBit _=_;V[tB,Nat.div_eq_of_lt (lt_of_lt_of_le b.isLt (pL O O))];F
    P[this]
 hv h0:∀b:BitVec 8,gL (zE 64 b:W) i=if i/8=0 then gL b (i%8) else false:=λb=>$(simpa[($(simp):(zE 64 b:W)<<<(0:W)=zE 64 b)] using hs b 0 D D)
 uf bytesToWordLE;dsimp only;K[getLsbD_or,h0,hs _ 8 D D,hs _ 16 D D,hs _ 24 D D,hs _ 32 D D,hs _ 40 D D,hs _ 48 D D,hs _ 56 D D]
 rcases (O:i/8=0\/i/8=1\/i/8=2\/i/8=3\/i/8=4\/i/8=5\/i/8=6\/i/8=7) with h|h|h|h|h|h|h|h<;>P[h]
lemma wbS(s:M)(b:W)(bs:List (BitVec 8))(hn:b.toNat+8*((bs.length+7)/8)<2^64):
  (wB s b bs).regs=s.regs/\(wB s b bs).pc=s.pc/\(∀a,a.toNat<b.toNat\/b.toNat+8*((bs.length+7)/8)<=a.toNat->getMem (wB s b bs) a=getMem s a)/\
  (∀w,8*w<bs.length->getMem (wB s b bs) (b+J (8*w))=bytesToWordLE ((bs.drop (8*w)).take 8)):=by
 induction e:bs.length using Nat.strong_induction_on generalizing bs s b with|h n ih=>cases bs with
  |nil=>V[writeBytesAsWords_nil];X⟨T,T,λ_ _=>T,λ_ h=>$(rw[<-e] at h;X absurd h (Nat.not_lt_zero _))⟩
  |cons x xs=>
   uf writeBytesAsWords;dsimp only;hv hl:((x::xs).drop 8).length=(x::xs).length-8:=length_drop;hv hp:1<=(x::xs).length:=$(simp);hv h8:(8:W)=8#64:=T;hv ha:(b+8).toNat=b.toNat+8:=$(V[h8,tA];K[tN];Z)
   ob ⟨hr,hpc,ho,hi⟩:=ih _ $(V[hl,e];simp at e ⊢;Z) (s.setMem b (bytesToWordLE ((x::xs).take 8))) (b+8) ((x::xs).drop 8) $(V[ha,hl];Z) T
   rf⟨hr,hpc,λa h=>$(V[ho a $(V[ha,hl];Z)];X getMem_setMem_ne λhe=>$(subst he;Z)),λw hw=>?_⟩
   cases w with
   |zero=>K[Nat.mul_zero,ofNat_eq_ofNat,BitVec.add_zero,drop_zero];V[<-h8,ho b (Or.inl O)];X getMem_setMem_eq
   |succ w'=>V[($(apply eN;V[h8];K[tA,tN];Z):b+J (8*(w'+1))=(b+8)+J (8*w')),hi w' $(V[hl];Z),drop_drop,(O:8+8*w'=8*(w'+1))]
lemma bovD{n:N}(v:BitVec n)(w:N)(hw:64*(w+1)<=n):bytesToWordLE (((bV v).drop (8*w)).take 8)=E (64*w) 64 v:=eG λi hi=>by
 V[gbL _ i hi,gE,dT hi,bT,gT O,getElem?_drop,List.getElem?_eq_getElem $(P[bytesOfVector];Z)];K[Option.getD_some,bytesOfVector,getElem_map,getElem_range,gE,dT (O:i%8<8),bT];congr 1;Z
lemma lvA(pk:PK)(m:Message)(v:View):let s:=lV img pk m v
  s.pc=cB/\R s x11=mB/\R s x12=sB/\R s x21=0#64/\(∀w<2,s.mem (pB+J (8*w))=E (64*w) 64 pk)/\(∀w<4,s.mem (mB+J (8*w))=E (64*w) 64 m)/\
  (∀w<16384,∀i<64,gL (s.mem (sB+J (8*w))) i=v[64*w+i]?.getD false):=by
 set bt:=v.take maxViewBits;set bs:=bytesOfBits bt;hv hM:maxViewBits=1048576:=T
 set s0:M:={regs:=λ_=>0,mem:=λ_=>0,code:=loadProgram cB img.code,pc:=cB};set s1:=wB s0 pB (bV pk);set s2:=wB s1 mB (bV m);set s3:=wB s2 sB bs
 hv hb:bs.length=(bt.length+7)/8:=$(P[bs,bytesOfBits]);hv he:bs.length<=131072:=$(V[hb];K[bt,length_take,hM];Z)
 hv hm:(bV m).length=32:=$(P[bytesOfVector,msgBits]);hv hp:(bV pk).length=16:=$(P[bytesOfVector,pkBits])
 hv h1:=wbS s0 pB (bV pk) $(V[hp];Y);hv h2:=wbS s1 mB (bV m) $(V[hm];Y);hv h3:=wbS s2 sB bs $(P[signatureBase];Z)
 hv hq:lV img pk m v=setReg (setReg (setReg (setReg (setReg s3 x2 stackTop) x10 pB) x11 mB) x12 sB) x13 (J (min v.length (maxViewBits+1))):=$(uf loadView;K[img_data_eq,writeBytesAsWords_nil];F)
 hv m3:(lV img pk m v).mem=s3.mem:=$(V[hq];F)
 rf⟨$(V[hq];K[(λ_ r _=>$(cases r<;>F):∀(s:M)r v,(setReg s r v).pc=s.pc)];X h3.2.1.trans (h2.2.1.trans h1.2.1)),$(V[hq];F),$(V[hq];F),
  $(V[hq];uf getReg;I[setReg,beq_iff_eq,reduceCtorEq];V[h3.1,h2.1,h1.1];F),
  λw hw=>$(V[m3];change getMem s3 _=_;V[h3.2.2.1 _ (Or.inl $(P[publicKeyBase,signatureBase];Z)),h2.2.2.1 _ (Or.inl $(P[publicKeyBase,messageBase];Z)),h1.2.2.2 w $(V[hp];Z)];X bovD pk w $(uf pkBits;Z)),
  λw hw=>$(V[m3];change getMem s3 _=_;V[h3.2.2.1 _ (Or.inl $(P[messageBase,signatureBase];Z)),h2.2.2.2 w $(V[hm];Z)];X bovD m w $(uf msgBits;Z)),λw hw i hi=>?_⟩
 V[m3];change gL (getMem s3 _) i=_;hv bq:∀j<maxViewBits,bt[j]?=v[j]? :=λj h=>$(K[bt,gT h]);bc wi:8*w<bs.length
 . V[h3.2.2.2 w wi,gbL _ i hi,gT O,getElem?_drop];bc bi:8*w+i/8<bs.length
   . V[List.getElem?_eq_getElem bi];K[Option.getD_some,bs,bytesOfBits,getElem_map,getElem_range];V[gbF _ (i%8) O,(O:(8*w+i/8)*8+i%8=64*w+i),bq _ O]
   . V[gNo O];K[Option.getD_none,getLsbD_zero];V[<-bq _ O,gNo $(rw[hb] at bi;Z)];F
 . V[h3.2.2.1 _ (Or.inr $(P[signatureBase];Z)),h2.2.2.1 _ (Or.inr $(V[hm];P[messageBase,signatureBase];Z)),h1.2.2.1 _ (Or.inr $(V[hp];P[publicKeyBase,signatureBase];Z))]
   change gL 0#64 i=_;V[getLsbD_zero,<-bq _ O,gNo $(rw[hb] at wi;Z)];F
lemma gbA(s:M)(b:W)(i:N)(ha:b.toNat%8=0)(hn:b.toNat+i/8<2^64):gL (s.getByte (b+J (i/8))) (i%8)=gL (s.mem (b+J (8*(i/64)))) (i%64):=by
 uf getByte getMem extractByte
 have al:alignToDword (b+J (i/8))=b+J (8*(i/64)):=by
  hv hm:∀k:Fin 64,gL (~~~7#64) k.1=decide (3<=k.1):=D
  hv sh:∀x:W,x&&&~~~7#64=(x>>>3)<<<3:=λx=>eG λk hk=>$(V[getLsbD_and,hm ⟨k,hk⟩,getLsbD_shiftLeft,gR,dT hk,bT];bc h3:k<3;(P[h3]);P[h3,(O:3<=k),(O:3+(k-3)=k)])
  V[alignToDword,sh];apply eN;K[toNat_shiftLeft,toNat_ushiftRight,tA,tN,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow];Z
 hv ho:byteOffset (b+J (i/8))=(i/8)%8:=$(uf byteOffset;V[toNat_and,tA,tN,SR((7#64).toNat=7),mL (O:i/8<2^64),mL hn,Nat.and_two_pow_sub_one_eq_mod _ 3];Z)
 V[al,ho,getLsbD_setWidth,dT O,bT,gR,(O:(i/8)%8*8+i%8=i%64)]
def ssm(m:W->W)(a:W)(y:H)(q:W):W:=if q==a+24#64 then E 192 64 y else if q==a+16#64 then E 128 64 y else if q==a+8#64 then E 64 64 y else if q==a then E 0 64 y else m q
lemma whE(s:M)(y:H):wH s y={s with mem:=ssm s.mem (R s x12) y,pc:=s.pc+4#64}:=by
 uf writeHash;K[writeWords,setMem,setPC];congr 1;funext a;uf ssm;V[($(bv_omega):R s x12+8+8=R s x12+16#64),($(bv_omega):R s x12+16#64+8=R s x12+24#64),SR((8:W)=8#64)]
lemma whR(s:M)(y:H)(r:Reg):R (wH s y) r=R s r:=by V[whE];cases r<;>F
lemma whP(s:M)(y:H):(wH s y).pc=s.pc+4#64:=by V[whE]
def SM(m:W->W)(a:W)(v:H):Prop:=∀j<4,m (a+J (8*j))=E (64*j) 64 v
def MI(s:M)(pk:PK)(t:N->H):Prop:=s.code=C/\s.mem pB=E 0 64 pk/\s.mem (pB+8#64)=E 64 64 pk/\∀k<34,SM s.mem (sA k) (t k)
def CI(s:M)(pk:PK)(t:N->H)(k:N):Prop:=MI s pk t/\R s x5=1#64/\R s x10=sA k/\R s x11=137#64/\R s x12=sA k
def Kp(t' t:N->H)(a b:N):Prop:=∀i,i<a\/b<=i->t' i=t i
def RK(q s:M)(l:List Reg):Prop:=∀r,r∉l->R q r=R s r
lemma tnA{k:N}(hk:k<64):(sA k).toNat=0x400060+32*k:=by K[sA,tA,tN,SR((0x400060#64:W).toNat=0x400060)];Z
lemma smO(m:W->W)(a q:W)(y:H)(hn:a.toNat+32<2^64)(ho:q.toNat<a.toNat\/a.toNat+32<=q.toNat):ssm m a y q=m q:=by
 hv h:∀c<32,q≠a+J c:=λc hc he=>$(have:=cA BitVec.toNat he;simp only [tA,tN] at this;Z);uf ssm;P[h 24 O,h 16 O,h 8 O,show q≠a from λh=>$(subst h;Z)]
lemma smH(m:W->W)(a:W)(y:H)(_:a.toNat+32<2^64):SM (ssm m a y) a y:=by
 hv h:∀c d:N,c<32->d<32->c≠d->a+J c≠a+J d:=λc d hc hd hcd he=>$(have:=cA BitVec.toNat he;simp only [tA,tN] at this;Z)
 intro j hj;uf ssm;rcases (O:j=0\/j=1\/j=2\/j=3) with rfl|rfl|rfl|rfl;(simp);(P[h 8 24 O O O,h 8 16 O O O]);(P[h 16 24 O O O]);simp
lemma whS{s:M}{pk:PK}{t:N->H}{k:N}(hk:k<34)(hi:MI s pk t)(h2:R s x12=sA k)(y:H):MI (wH s y) pk (U t k y):=by
 V[whE,h2];hv hk':=tnA (k:=k) O;rf⟨hi.1,?_,?_,λk' hk''=>?_⟩
 . dsimp only;V[smO _ _ _ _ O (Or.inl $(P[publicKeyBase];Z))];X hi.2.1
 . dsimp only;V[smO _ _ _ _ O (Or.inl $(P[publicKeyBase];Z))];X hi.2.2.1
 . bc e:k'=k;(subst e;V[U_eq];X smH s.mem (sA k') y O);V[U_ne _ _ e];intro j hj;dsimp only;have:=tnA (k:=k') O;V[smO _ _ _ _ O $(K[tA,tN,hk',this];Z)];X hi.2.2.2 k' hk'' j hj
lemma whG{s:M}{pk:PK}{t:N->H}(hi:MI s pk t)(h2:R s x12=sB)(h:H):
  MI (wH s h) pk t/\(wH s h).mem (sB+32#64)=s.mem (sB+32#64)/\(wH s h).mem (sB+40#64)=s.mem (sB+40#64)/\SM (wH s h).mem sB h:=by
 V[whE,h2];rf⟨⟨hi.1,?_,?_,λk hk j hj=>?_⟩,smO s.mem sB (sB+32#64) h D (Or.inr D),smO s.mem sB (sB+40#64) h D (Or.inr D),smH s.mem sB h D⟩
 . dsimp only;V[smO s.mem sB pB h D (Or.inl D)];X hi.2.1
 . dsimp only;V[smO s.mem sB (pB+8#64) h D (Or.inl D)];X hi.2.2.1
 . dsimp only;V[smO s.mem sB _ h D (Or.inr $(P[signatureBase,tnA (k:=k) O];Z))];X hi.2.2.2 k hk j hj
lemma hiE{s:M}{b:W}{k:N}{u:BitVec k}(hk:k<2^64)(ha:b.toNat%8=0)(hn:b.toNat+k/8<2^64)(h0:R s x10=b)(h1:R s x11=J k)
  (hb:∀i<k,gL (s.mem (b+J (8*(i/64)))) (i%64)=gL u i):hashInput s=⟨k,u⟩:=by
 uf hashInput;V[h0,h1];dsimp only;V[($(simp;Z):(J k).toNat=k)];rf Sigma.ext T (heq_of_eq ?_);dsimp only;apply eG;intro i hi;V[gO,dT hi,bT,getElem?_map,getElem?_range hi,Option.map_some,Option.getD_some,gbA s b i ha O,hb i hi]
lemma hiS{s:M}{k:N}(hk:k<34){v:H}(h0:R s x10=sA k)(h1:R s x11=137#64)(hs:SM s.mem (sA k) v):hashInput s=⟨137,E 0 137 v⟩:=by
 have:=tnA (k:=k) O;X hiE O O O h0 h1 λi hi=>$(V[hs (i/64) O,gE,gE,dT O,dT hi,bT,bT,Nat.zero_add,(O:64*(i/64)+i%64=i)])
lemma hiR{s:M}{t:N->H}(h0:R s x10=sA 0)(h1:R s x11=8704#64)(hs:∀k<34,SM s.mem (sA k) (t k)):hashInput s=⟨8704,packTops λk:Fin 34=>t k.1⟩:=
 hiE O D $(V[tnA O];Z) h0 h1 λi hi=>$(V[($(apply eN;K[tA,tN,tnA (O:0<64),tnA (O:i/256<64)];Z):sA 0+J (8*(i/64))=sA (i/256)+J (8*((i%256)/64))),hs (i/256) O ((i%256)/64) O,gE,dT O,bT,getLsbD_packTops _ _ hi];congr 1;Z)
lemma iS137(v:View)(k:N):E 0 137 (iS v k)=ofBits 137 ((v.drop (384+256*k)).take 137):=eG λi hi=>$(V[gE,dT hi,bT,Nat.zero_add,iS,gO,gO,dT $(uf hashBits;Z),dT hi,bT,bT,gT $(uf hashBits;Z),gT hi])
lemma wbC(s:M)(b:W)(bs:List (BitVec 8)):(wB s b bs).code=s.code:=by
 induction e:bs.length using Nat.strong_induction_on generalizing bs s b with|h n ih=>cases bs with|nil=>V[writeBytesAsWords_nil]|cons _ xs=>uf writeBytesAsWords;X ih _ $(V[<-e];simp) _ _ _ T
lemma lvI(pk:PK)(m:Message)(v:View):MI (lV img pk m v) pk (iS v):=by
 hv hm:=lvA pk m v;rf⟨$(uf loadView;P[setReg,wbC,C];F),$(simpa using hm.2.2.2.2.1 0 D),$(simpa using hm.2.2.2.2.1 1 D),λk hk j hj=>eG λi hi=>?_⟩
 V[($(apply eN;V[tA,tA,tN,tN,tnA O,SR((sB).toNat=0x400030)];Z):sA k+J (8*j)=sB+J (8*(6+4*k+j))),hm.2.2.2.2.2.2 (6+4*k+j) O i hi,gE,dT hi,bT,iS,gO,dT $(uf hashBits;Z),bT,gT $(uf hashBits;Z),getElem?_drop,(O:384+256*k+(64*j+i)=64*(6+4*k+j)+i)]
lemma hiN(pk:PK)(m:Message)(v:View)(s:M)(hm:s.mem=(lV img pk m v).mem)(h0:R s x10=mB)(h1:R s x11=420#64):hashInput s=⟨420,encInput (vN v) m⟩:=
 hiE O D D h0 h1 λi hi=>by
  V[hm];change _=gL (vN v++m:BitVec (164+msgBits)) i;V[getLsbD_append];bc h2:i<256
  . I[($(uf msgBits;Z):i<msgBits)];V[(lvA pk m v).2.2.2.2.2.1 (i/64) O,gE,dT O,bT,(O:64*(i/64)+i%64=i)]
  . I[($(uf msgBits;Z):¬(i<msgBits))]
    V[($(apply eN;P[messageBase,signatureBase];Z):mB+J (8*(i/64))=sB+J (8*((i-256)/64))),(lvA pk m v).2.2.2.2.2.2 ((i-256)/64) O (i%64) O,vN,gO,dT $(uf msgBits;Z),bT,gT $(uf msgBits;Z),($(uf msgBits;Z):64*((i-256)/64)+i%64=i-msgBits)]
lemma scI(x:Idx):((J (256*zTot x+wTot x)-718#64)&&&sE 3327#12=0#64)↔(wTot x=wTarget/\zLo<=zTot x/\zTot x<=zHi):=by
 hv hm:∀v:W,v&&&~~~768#64=0#64↔v=0#64\/v=256#64\/v=512#64\/v=768#64:=λv=>⟨λhz=>by
   hv h7:∀k:Fin 64,gL (~~~768#64) k.1=decide (k.1≠8/\k.1≠9):=D;hv h0:∀(a b:Bool)(k:Fin 64),k.1≠8->k.1≠9->gL ((if a then 256#64 else 0#64)+(if b then 512#64 else 0#64)) k.1=false:=D
   hv hv:v=(if gL v 8 then 256#64 else 0#64)+(if gL v 9 then 512#64 else 0#64):=eG λi hi=>$(hv hg:=cA (λu=>gL u i) hz;rw[getLsbD_and,h7 ⟨i,hi⟩,getLsbD_zero] at hg;bc h8:i=8;(subst h8;cases gL v 8<;>cases gL v 9<;>Y);bc h9:i=9;(subst h9;cases gL v 8<;>cases gL v 9<;>Y);rw[($(P[h8,h9]):decide (i≠8/\i≠9)=true),Bool.and_true] at hg;V[hg,h0 _ _ ⟨i,hi⟩ h8 h9])
   cases h1:gL v 8<;>cases h2:gL v 9<;>simp only [h1,h2,bF,↓reduceIte] at hv<;>P[hv],$(rintro (rfl|rfl|rfl|rfl)<;>Y)⟩
 V[SD(sE 3327#12= ~~~768#64),hm];hv hw:=wTot_bounds x;hv hz:=zTot_le x;hv h7:∀k,718#64+J k=J (718+k):=wA 718
 hv hs:∀k<1000,(J (256*zTot x+wTot x)-718#64=J k↔256*zTot x+wTot x=718+k):=λk hk=>
  ⟨λhv=>$(hv h1:J (256*zTot x+wTot x)=J (718+k):=$(V[<-h7 k,<-hv];bv_omega);have:=cA BitVec.toNat h1;simp only [tN] at this;Z),λhe=>$(V[he,<-h7 k];bv_omega)⟩
 V[hs 0 O,hs 256 O,hs 512 O,hs 768 O];uf wTarget zLo zHi;Z
def upd(f:Reg->W)(d:Reg)(v:W)(r:Reg):W:=if r=d then v else f r
lemma eqt{A}(a:A):(a=a)=True:=eq_true T
local macro "G":tactic=>`(tactic|simp only [upd,eqt,reduceCtorEq,↓reduceIte])
structure St(s0 s:M)(n:N)(p:W)(rg:Reg->W):Prop where
 run:RT s0 s n
 code:s.code=s0.code
 mem:s.mem=s0.mem
 pc:s.pc=p
 reg:∀r,R s r=rg r
lemma pAt{c:CodeMem}{b:W}{p:List Instr}(hp:pA c b p){i:N}{ins:Instr}(hg:p[i]?=some ins):c (b+J (4*i))=some ins:=by
 hv hi:i<p.length:=$(by_contra h;rw[gNo (Nat.le_of_not_lt h)] at hg;cases hg);V[hp.get hi,hg]
lemma pRep{c:CodeMem}{p:W}{d:N}(h:pA c p (replicate d .ECALL)):∀j<d,c (p+J (4*j))=some .ECALL:=λj hj=>$(simpa[getElem?_replicate,hj] using h.get (i:=j) $(simp;Z))
lemma pcI(b:W)(i:N):b+J (4*i)+4=b+J (4*(i+1)):=by simpa only [SR(J (4*1)=(4:W))] using wadd4 b i 1
lemma eqS{s:M}{d:Reg}{a b p:W}(h:a=b):setPC (setReg s d a) p=setPC (setReg s d b) p:=by V[h]
section
variable {s0 s:M}{n i:N}{p b:W}{rg:Reg->W}{pr:List Instr}
lemma St.iA(hp:s0.pc=p):St s0 s0 0 p (R s0):=⟨RT.rf s0,T,T,hp,λ_=>T⟩
lemma St.i0(hp:s0.pc=b):St s0 s0 0 (b+J (4*0)) (R s0):=St.iA $(P[hp])
lemma St.mI{pk t}(h:St s0 s n p rg)(hi:MI s0 pk t):MI s pk t:=⟨h.code.trans hi.1,h.mem▸hi.2.1,h.mem▸hi.2.2.1,h.mem▸hi.2.2.2⟩
lemma St.ci{pk t k}(h:St s0 s n p rg)(hi:CI s0 pk t k)(h5:rg x5=R s0 x5)(h0:rg x10=R s0 x10)(h1:rg x11=R s0 x11)(h2:rg x12=R s0 x12):CI s pk t k:=
 ⟨h.mI hi.1,(h.reg x5).trans (h5.trans hi.2.1),(h.reg x10).trans (h0.trans hi.2.2.1),(h.reg x11).trans (h1.trans hi.2.2.2.1),(h.reg x12).trans (h2.trans hi.2.2.2.2)⟩
lemma St.r0(h:St s0 s n p rg):rg x0=0#64:=(h.reg x0).symm
lemma St.at(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr){ins}(hg:pr[i]?=some ins):s.code s.pc=some ins:=by V[h.code,h.pc];X pAt hp hg
lemma St.mkR(h:St s0 s n p rg){ins:Instr}{d:Reg}{v p':W}(hd:d≠x0)(hc:s.code s.pc=some ins)(ha:adm ins=true)(hn:ins≠.ECALL)(hs:step s=some (setPC (setReg s d v) p')):∃q,St s0 q (n+1) p' (upd rg d v):=
 ⟨setPC (setReg s d v) p',h.run.tr (RT.s1 hc ha hn hs),($(cases d<;>F):(setReg s d v).code=s.code).trans h.code,($(cases d<;>F):(setReg s d v).mem=s.mem).trans h.mem,T,λr=>$(change R (setReg s d v) r=upd rg d v r;V[grI,upd];bc hr:r=d;(subst hr;P[hd]);bc h0:r=x0;(subst h0;P[hr,h.r0]);P[hr,h0,h.reg])⟩
lemma St.r1{ins d}(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr)(v:W)(hg:pr[i]?=some ins)(he:execInstrBr s ins=setPC (setReg s d v) (s.pc+4))
  (hs:s.code s.pc=some ins->step s=some (execInstrBr s ins):=by intro hc;uf step;V[hc])(ha:adm ins=true:=by rfl)(hn:ins≠.ECALL:=by simp)(hd:d≠x0:=by decide):∃q,St s0 q (n+1) (b+J (4*(i+1))) (upd rg d v):=
 have hc:=h.at hp hg;h.mkR hd hc ha hn $(V[hs hc,he,h.pc,pcI])
lemma St.p1{ins}(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr)(p':W)(hg:pr[i]?=some ins)(he:execInstrBr s ins=setPC s p')
  (hs:s.code s.pc=some ins->step s=some (execInstrBr s ins):=by intro hc;uf step;V[hc])(ha:adm ins=true:=by rfl)(hn:ins≠.ECALL:=by simp):∃q,St s0 q (n+1) p' rg:=
 have hc:=h.at hp hg;⟨setPC s p',h.run.tr (RT.s1 hc ha hn $(V[hs hc,he])),h.code,h.mem,T,h.reg⟩
lemma St.ld{d rs im}(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr)(a v:W)(hg:pr[i]?=some (.LD d rs im))(ha:rg rs+sE im=a)(hv:iV a=true)(hm:s0.mem a=v)(hd:d≠x0:=by decide):
  ∃q,St s0 q (n+1) (b+J (4*(i+1))) (upd rg d v):=
 have hc:=h.at hp hg;h.mkR hd hc T $(simp) $(uf step;V[hc];I[h.reg,ha,hv,execInstrBr,getMem,h.mem,hm,h.pc,pcI])
lemma St.b0{r1 r2 off}(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr)(hg:pr[i]?=some (.BNE r1 r2 off))(he:rg r1=rg r2)(ha:adm (.BNE r1 r2 off)=true:=by rfl):∃q,St s0 q (n+1) (b+J (4*(i+1))) rg:=
 h.p1 hp _ hg $(I[execInstrBr,h.reg,he,bne_self_eq_false,bF,h.pc,pcI]) $(intro hc;uf step;V[hc]) ha
lemma St.b1{r1 r2 off}(h:St s0 s n (b+J (4*i)) rg)(hp:pA s0.code b pr)(p':W)(hg:pr[i]?=some (.BNE r1 r2 off))(hn:rg r1≠rg r2)(hpc:b+J (4*i)+signExtend13 off=p')(ha:adm (.BNE r1 r2 off)=true:=by rfl):∃q,St s0 q (n+1) p' rg:=
 h.p1 hp p' hg $(I[execInstrBr,h.reg,bne_iff_ne,h.pc,hpc,eq_true hn]) $(intro hc;uf step;V[hc]) ha
end
local macro "G1"h:ident:tactic=>`(tactic|try simp only [($h).reg,($h).r0,($h).pc,upd,eqt,reduceCtorEq,↓reduceIte])
local macro "A0"s:ident h:ident hp:term:max v:term:max:tactic=>`(tactic|obtain ⟨$s,$h⟩:=($h).r1 $hp $v rfl (eqS (by G1 $h;first|done|rfl|decide)))
local macro "A"s:ident h:ident hp:term:max v:term:max"("pf:tacticSeq")":tactic=>`(tactic|obtain ⟨$s,$h⟩:=($h).r1 $hp $v rfl (eqS (by G1 $h;exact (by $pf))))
local macro "L"s:ident h:ident hp:term:max a:term:max v:term:max"("pf:tacticSeq")"m:term:max:tactic=>`(tactic|obtain ⟨$s,$h⟩:=($h).ld $hp $a $v rfl (by (try G);exact (by $pf)) D $m)
local macro "N0"s:ident h:ident hp:term:max"("pf:tacticSeq")":tactic=>`(tactic|obtain ⟨$s,$h⟩:=($h).b0 $hp rfl (by G1 $h;exact (by $pf)))
local macro "N1"s:ident h:ident hp:term:max pc:term:max"("pf:tacticSeq")"hp':term:max:tactic=>`(tactic|obtain ⟨$s,$h⟩:=($h).b1 $hp $pc rfl (by G1 $h;exact (by $pf)) $hp')
lemma seL{n:N}(hn:0<n/\n<=64){v:N}(hv:v<2^(n-1)):(BitVec.ofNat n v).signExtend 64=J v:=eN $(hv h1:v<2^n:=lt_of_lt_of_le hv (pL O O);have:v<2^64:=lt_of_lt_of_le h1 (pL O hn.2);V[signExtend_eq_setWidth_of_msb_false];(P[mL h1]);V[msb_eq_decide,tN,mL h1];X dF (O:¬(2^(n-1)<=v)))
lemma aN1{w:W}(hev:w.toNat%2=0):(w+sE 0#12)&&&~~~1#64=w:=by
 V[SR(sE 0#12=0#64),BitVec.add_zero];hv h1:∀k:Fin 64,gL (~~~1#64) k.1=decide (0<k.1):=D
 apply eG;intro i hi;V[getLsbD_and,h1 ⟨i,hi⟩];cases i with|zero=>change (w.toNat.testBit 0&&false)=w.toNat.testBit 0;V[Nat.testBit_zero];P[hev]|succ _=>simp
lemma St.rej{s0 s n p rg a f}(h:St s0 s n p rg)(hp:pA s0.code p rej3)(hf:n+3<=f):∀m,MA (ex m s0) (pure false) a (f<=m):=by
 hv hq:=St.i0 (s0:=s) T;hv hp':pA s.code s.pc rej3:=$(V[h.code,h.pc];X hp);A0 q hq hp' 0#64;A0 q hq hp' 0#64
 X λm=>(MA.rt (h.run.tr hq.run) (λm'=>MA.hl (b:=false) $(simp) (hq.at hp' T) $(V[hq.reg];G;F) $(V[hq.reg];G;F) m') m).mn O
lemma stA{s0:M}{pk:PK}{t:N->H}{k d:N}(hd:1<=d/\d<=4)(hp:pA s0.code s0.pc (adv d))(hi:CI s0 pk t k):
  ∃q,RT s0 q 2/\q.code=s0.code/\q.pc=s0.pc+J (4*2)/\CI q pk t (k+d)/\RK q s0 [x10,x12]:=by
 hv hs:sE (w12 (32*d))=J (32*d):=$(rcases (O:d=1\/d=2\/d=3\/d=4) with rfl|rfl|rfl|rfl<;>Y)
 hv ha:sA k+J (32*d)=sA (k+d):=$(uf sA;V[BitVec.add_assoc,wA,<-Nat.mul_add])
 hv h:=St.i0 (s0:=s0) T;A s1 h hp (sA (k+d)) (V[hi.2.2.1,hs,ha]);A q h hp (sA (k+d)) (V[hi.2.2.2.2,hs,ha])
 X⟨q,h.run,h.code,h.pc,⟨h.mI hi.1,$(V[h.reg];G;X hi.2.1),$(V[h.reg];G),$(V[h.reg];G;X hi.2.2.2.1),$(V[h.reg];G)⟩,λr hr=>$(simp at hr;V[h.reg];I[upd,hr.1,hr.2])⟩
section
variable {v:View}{x:Idx}{pk:PK}
lemma exSl(d:N)(hd:1<=d)(k:N)(hk:k<34)(s:M)(t:N->H)(hi:CI s pk t k)(hc:∀j<d,s.code (s.pc+J (4*j))=some .ECALL):
  RTo s (evalChain d (E 0 137 (t k))) d (λy q=>CI q pk (U t k y) k/\(∀r,R q r=R s r)/\q.pc=s.pc+J (4*d)):=by
 induction d generalizing s t with|zero=>Z|succ d ih=>
  hv hv:hV s=true:=$(hv hl:∀i:Fin 34,isValidOutputRange (sA i.1) ((137+7)/8)&&iV (sA i.1)&&iV (sA i.1+8#64)&&iV (sA i.1+16#64)&&iV (sA i.1+24#64)=true:=D;uf hashArgumentsValid;V[hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2];have h':=hl ⟨k,hk⟩;dsimp only at h';simpa[BitVec.toNat_ofNat] using h')
  hv h1:=RTo.h1 $(simpa using hc 0 O) hi.2.1 hv (hiS hk hi.2.2.1 hi.2.2.2.1 (hi.1.2.2.2 k hk)) D
  hv ci:∀y,CI (wH s y) pk (U t k y) k:=λy=>⟨whS hk hi.1 hi.2.2.2.2 y,$(V[whR,hi.2.1]),$(V[whR,hi.2.2.1]),$(V[whR,hi.2.2.2.1]),$(V[whR,hi.2.2.2.2])⟩
  cases d with|zero=>X h1.wk λy q e=>$(subst e;X⟨ci y,whR s y,whP s y⟩)|succ d'=>
   K[evalChain];V[(O:d'+2=1+(d'+1))];rf h1.bd λy s1 e=>?_;subst e
   hv c1:∀j<d'+1,(wH s y).code ((wH s y).pc+J (4*j))=some .ECALL:=λj hj=>$(V[(ci y).1.1,<-hi.1.1,whP,w4p s.pc j];X hc (j+1) O)
   hv h':=(ih O (wH s y) (U t k y) (ci y) c1).wk (p':=λy' q=>CI q pk (U t k y') k/\(∀r,R q r=R s r)/\q.pc=s.pc+J (4*(1+(d'+1)))) λy' q ⟨i',r',p'⟩=>$(rw[U_id] at i';X⟨i',λr=>(r' r).trans (whR s y r),$(V[p',whP,w4p s.pc (d'+1)];congr 2;Z)⟩);rwa[U_eq] at h'
lemma exLns(b:Fin 8):∀(ds:List N)(j p:N)(hj:j+ds.length=4),1<=j->p<j->(∀(i:N)(hi:i<ds.length),ds[i]=cutOfIdx x ⟨4*b.1+(j+i),O⟩)->
  ∀(s:M)(t:N->H),CI s pk t (4*b.1+p)->(∀i<ds.length,t (4*b.1+(j+i))=iS v (4*b.1+(j+i)))->pA s.code s.pc (lns j p ds)->(R s x1).toNat%4=0->
  RTo s (eS v x (4*b.1+j) ds.length t) (lns j p ds).length (λt' q=>CI q pk t' (4*b.1+4)/\Kp t' t (4*b.1+j) (4*b.1+4)/\RK q s [x10,x12]/\q.pc=R s x1):=by
 set o:=4*b.1;intro ds;induction ds with
 |nil=>
  intro j p hj _ hp _ s t hi _ pr rt;hv j4:j=4:=$(simp at hj;Z);subst j4;K[length_nil,eS];unfold lns at pr
  ob ⟨s2,r2,c2,p2,i2,k2⟩:=stA (d:=4-p) O pr.prefix hi;hv h2:St s2 s2 0 (s.pc+J (4*2)) (R s2):=St.iA p2
  ob ⟨s3,h3⟩:=h2.p1 $(V[c2];X pr) (R s x1) $(uf adv;F) $(K[execInstrBr,setReg,k2 x1 D,aN1 (O:(R s x1).toNat%2=0)])
  V[($(P[lns,adv]):(lns 4 p []).length=(2+1)+0)];X RTo.rt (r2.tr h3.run) (RTo.pu ⟨h3.ci ((O:o+p+(4-p)=o+4)▸i2) T T T T,λ_ _=>T,λr hr=>$(V[h3.reg,k2 r hr]),h3.pc⟩)
 |cons d ds ih=>
  intro j p hj h1 hp ds' s t hi ht pr rt;simp only [length_cons] at hj ds' ht ⊢
  V[($(P[lns]):(lns j p (d::ds)).length=(ln (j-p) d).length+(lns (j+1) (if d>0 then j else p) ds).length),eS_s v x (o+j) ds.length t O,(O:o+j+1=o+(j+1))]
  hv dj:d=cutOfIdx x ⟨o+j,O⟩:=$(simpa using ds' 0 O);hv t0:t (o+j)=iS v (o+j):=$(simpa using ht 0 O)
  hv hln:RTo s (eC v x ⟨o+j,O⟩) (ln (j-p) d).length (λy s1=>CI s1 pk (U t (o+j) y) (o+if d>0 then j else p)/\RK s1 s [x10,x12]/\s1.pc=s.pc+J (4*(ln (j-p) d).length)):=by
   bc h0:d=0;(hv l0:(ln (j-p) d).length=0:=$(V[lLn];P[h0]);V[eC,<-dj,l0,h0];I0;X RTo.pu ⟨$(simpa[h0,U_self t0] using hi),λ_ _=>T,$(simp)⟩)
   hv po:d>0:=O;hv ld:(ln (j-p) d).length=2+d:=$(V[lLn];P[po]);V[eC,<-dj,ld];I[h0];V[<-iS137,<-t0];hv pf:=pr.prefix;unfold ln at pf;simp only [po,↓reduceIte] at pf
   ob ⟨s2,r2,c2,p2,i2,k2⟩:=stA (d:=j-p) O pf.prefix hi
   X RTo.rt r2 ((exSl d O (o+j) O s2 t ((O:o+p+(j-p)=o+j)▸i2) (pRep (c:=s2.code) (p:=s2.pc) (d:=d) $(V[c2,p2];simpa[SR((adv (j-p)).length=2)] using pf.suffix))).wk λy s1 ⟨i1,r1,p1⟩=>⟨$(simpa[po] using i1),λr hr=>(r1 r).trans (k2 r hr),$(V[p1,p2,wadd4])⟩)
  rf hln.bd λy s1 ⟨i1,r1,p1⟩=>?_
  X(ih (j+1) (if d>0 then j else p) O O $(split_ifs<;>Z) (λi h=>$(change (d::ds)[i+1]'$(simp;Z)=_;K[(O:j+1+i=j+(i+1))];X ds' (i+1) O))
    s1 (U t (o+j) y) i1 (λi h=>$(V[U_ne _ _ O];simpa[(O:j+1+i=j+(i+1))] using ht (i+1) O)) $(hv hs:=pr.suffix;rwa[<-p1,hi.1.1,<-i1.1.1] at hs) $(V[r1 x1 D];X rt)).wk λt' q ⟨i',k',r',p'⟩=>
    ⟨i',λi h=>$(V[k' i O,U_ne _ _ O]),λr hr=>(r' r hr).trans (r1 r hr),$(V[p',r1 x1 D])⟩
lemma exTr(b:Fin 8)(s:M)(t:N->H)(hi:CI s pk t (4*b.1))(ht:∀j<4,t (4*b.1+j)=iS v (4*b.1+j))(pc:s.pc=B (18448+2*(x.1 b).1))(rt:(R s x1).toNat%4=0):
  RTo s (eS v x (4*b.1) 4 t) (2+w4 (x.1 b)) (λt' q=>CI q pk t' (4*b.1+4)/\Kp t' t (4*b.1) (4*b.1+4)/\RK q s [x10,x12,x21]/\R q x21=R s x21+J (256*z4 (x.1 b)+w4 (x.1 b))/\q.pc=R s x1):=by
 set o:=4*b.1;set c:=x.1 b;set d0:=(decode4Nat c.1).1;set d1:=(decode4Nat c.1).2.1;set d2:=(decode4Nat c.1).2.2.1;set d3:=(decode4Nat c.1).2.2.2
 hv lt:d0<16/\d1<16/\d2<16/\d3<16:=decode4Nat_lt c.1;hv hb:=cutOfIdx_block x b;hv bl:d0=cutOfIdx x ⟨o,O⟩/\d1=cutOfIdx x ⟨o+1,O⟩/\d2=cutOfIdx x ⟨o+2,O⟩/\d3=cutOfIdx x ⟨o+3,O⟩:=⟨cA Prod.fst hb,cA (Prod.fst∘Prod.snd) hb,cA (Prod.fst∘Prod.snd∘Prod.snd) hb,cA (Prod.snd∘Prod.snd∘Prod.snd) hb⟩
 set sc:=sCore d1 d2 d3;hv w4':d0+sc.length=w4 c:=d0_sc c;hv wb:=w4_bounds c;hv zb:=z4_le c
 set sI:=d1+16*d2+256*d3;set wz:=256*z4 c+w4 c;set k:=39-sc.length;hv ti:tIdx c.1=83984+sI*39+(k-d0):=T
 hv pt:pA s.code (B (18448+2*c.1)) (tStub c.1):=$(V[hi.1.1];X pTr c.isLt);hv h1:=St.i0 pc
 A s1 h1 pt (R s x21+J wz) (congr 1;X seL O (O:wz<2^11))
 hv jl:(tIdx c.1-(18448+2*c.1+1))*4<2^20:=$(V[ti];have:=c.isLt;Z)
 ob ⟨sT,hT⟩:=h1.p1 pt (B (tIdx c.1)) T $(K[execInstrBr,setReg,h1.pc,signExtend21];congr 1;V[seL O jl];apply eN;K[B,tA,tN,SR((cB).toNat=0x1000)];rw[ti] at *;have:=c.isLt;Z)
  $(intro hc;uf step;V[hc]) $(K[adm,admittedInstruction,tN,beq_iff_eq];V[(D:(2^21:N)=2*2^20)];Z)
 hv bd:=pBd (s:=sI) O;rw[($(uf sBody;dsimp only;V[(O:sI%16=d1),(O:(sI/16)%16=d2),(O:(sI/256)%16=d3)];I[show (sCore d1 d2 d3).length<=39 from SO(sc.length<=39)];F):sBody sI=replicate k .ECALL++sc)] at bd
 hv pC:pA C (B (tIdx c.1)+J (4*d0)) sc:=$(V[($(V[B,B,wadd4,wadd4,ti];congr 2;Z):B (tIdx c.1)+J (4*d0)=B (83984+sI*39)+J (4*k))];simpa[length_replicate] using bd.suffix)
 V[eS_s v x o 3 t O,<-w4'];hv cT:=hT.ci hi $(G) $(G) $(G) $(G);hv t0:t o=iS v o:=$(simpa using ht 0 O)
 hv r0:RTo sT (eC v x ⟨o,O⟩) d0 (λt0 s0=>CI s0 pk (U t o t0) o/\RK s0 s [x21]/\R s0 x21=R s x21+J wz/\s0.pc=B (tIdx c.1)+J (4*d0)):=by
  bc h0:d0=0;(V[eC,<-bl.1,h0];I0;X RTo.pu ⟨(U_self t0).symm▸cT,λr hr=>$(simp at hr;V[hT.reg];I[upd,hr]),$(V[hT.reg];G),$(V[hT.pc];simp)⟩)
  V[eC,<-bl.1];I[h0,<-t0,<-iS137]
  X(exSl d0 O o O sT t cT λj hj=>$(hv hp:=pRep bd.prefix (k-d0+j) O;rw[B,wadd4] at hp;V[hT.code,hi.1.1,hT.pc,B,wadd4,ti];simpa only [(O:83984+sI*39+(k-d0)+j=83984+sI*39+(k-d0+j))] using hp)).wk λt0 s0 ⟨i0,r0,p0⟩=>⟨i0,λr hr=>$(simp at hr;V[r0,hT.reg];I[upd,hr]),$(V[r0,hT.reg];G),$(V[p0,hT.pc])⟩
 rf RTo.rt hT.run (r0.bd λt0 s0 ⟨i0,r0,s5,p0⟩=>?_)
 X(exLns b [d1,d2,d3] 1 0 T O O (λi h=>$(rcases ($(simp at h;Z):i=0\/i=1\/i=2) with rfl|rfl|rfl;X bl.2.1;X bl.2.2.1;X bl.2.2.2))
  s0 (U t o t0) $(simpa using i0) (λi h=>$(V[U_ne _ _ O];X ht (1+i) $(simp at h;Z))) $(V[i0.1.1,p0];X pC) $(V[r0 x1 D];X rt)).wk λt' q ⟨i',k',r',p'⟩=>
  ⟨i',λi h=>$(V[k' i O,U_ne _ _ O]),λr hr=>$(simp at hr;V[r' r $(P[hr.1,hr.2.1]),r0 r $(P[hr.2.2])]),$(V[r' x21 D,s5]),$(V[p',r0 x1 D])⟩
lemma wEB(w:W)(j:N)(hj:j<4):((w<<<3)>>>(15*j))&&&0x3FFF8#64=J (8*(E (15*j) 15 w).toNat):=by
 hv hm:∀k:Fin 64,gL 0x3FFF8#64 k.1=decide (3<=k.1/\k.1<18):=D
 apply eG;intro i hi;V[getLsbD_and,hm ⟨i,hi⟩,gR,getLsbD_shiftLeft,getLsbD_ofNat,dT hi,bT];bc hr:3<=i/\i<18
 . K[hr,_root_.and_self,decide_true,Bool.and_true,SO(15*j+i<64),dF (O:¬(15*j+i<3)),Bool.not_false,bT]
   V[tB,($(V[(D:(8:N)=2^3),<-pow_add,(O:3+(i-3)=i)]):2^i=8*2^(i-3)),Nat.mul_div_mul_left _ _ D,<-tB];change _=gL (E (15*j) 15 w) (i-3);V[gE,dT (O:i-3<15),bT,(O:15*j+(i-3)=15*j+i-3)]
 K[hr,decide_false,Bool.and_false,tB];bc h3:i<3;(rcases (O:i=0\/i=1\/i=2) with rfl|rfl|rfl<;>simp<;>Z)
 have:=(E (15*j) 15 w).isLt;have:2^18<=2^i:=pL O O;V[Nat.div_eq_of_lt O];F
def hR(u:Fin 2):Reg:=if u.1=0 then x8 else x9
def bS(x:Idx)(u:Fin 2)(r j:N)(hj:j+r=4)(g:Fin 32768->N):N:=∑i:Fin r,g (x.1 ⟨4*u.1+(j+i.1),$(have:=u.2;have:=i.2;Z)⟩)
lemma exDR(u:Fin 2)(w:W)(hw:∀j(hj:j<4),(E (15*j) 15 w).toNat=(x.1 ⟨4*u.1+j,$(have:=u.2;Z)⟩).1):
  ∀(r j:N)(hj:j+r=4)(s:M)(t:N->H),CI s pk t (4*(4*u.1+j))->(∀k,4*(4*u.1+j)<=k->k<16*u.1+16->t k=iS v k)->pA s.code s.pc (dR (hR u) r)->
  s.pc.toNat%4=0->R s x18=B 18448->R s x20=0x3FFF8#64->(0<r->R s (hR u)=(w<<<3)>>>(15*j))->
  RTo s (eS v x (4*(4*u.1+j)) (4*r) t) ((dR (hR u) r).length+2*r+bS x u r j hj w4)
   (λt' q=>CI q pk t' (16*u.1+16)/\Kp t' t (4*(4*u.1+j)) (16*u.1+16)/\RK q s [x1,x6,hR u,x10,x12,x21]/\R q x21=R s x21+J (256*bS x u r j hj z4+bS x u r j hj w4)/\q.pc=s.pc+J (4*(dR (hR u) r).length)):=by
 set rs:=hR u;hv hn:∀r,r∉[x8,x9]->rs≠r:=λr hr=>$(uf rs hR;have:=u.2;bc hu:u.1=0<;>(I[hu];intro h;subst h;simp at hr))
 intro r;induction r with
 |zero=>intro j hj s t hi _ _ _ _ _ _;hv j4:j=4:=O;subst j4;K[Nat.mul_zero,eS,dR,length_nil,bS,Fin.sum_univ_zero,Nat.add_zero];X RTo.pu ⟨$(simpa[(O:4*(4*u.1+4)=16*u.1+16)] using hi),λ_ _=>T,λ_ _=>T,$(simp),$(simp)⟩
 |succ r ih=>
  intro j hj s t hi ht pr pc4 s2 s4 hv;set b:Fin 8:=⟨4*u.1+j,$(have:=u.2;Z)⟩;set sh:Bool:=r != 0;set v8:=J (8*(x.1 b).1);set tb:=B (18448+2*(x.1 b).1)
  hv sp:∀g,bS x u (r+1) j hj g=g (x.1 b)+bS x u r (j+1) O g:=λg=>$(uf bS;V[Fin.sum_univ_succ];congr 1;rf Finset.sum_congr T λi _=>cA (g∘x.1) (Fin.ext $(P[Fin.val_succ];Z)))
  hv hl:(dR rs (r+1)).length=(d1 rs sh).length+(dR rs r).length:=$(P[dR,sh]);hv h0:=St.i0 (s0:=s) T;hv hp1:pA s.code s.pc (d1 rs sh):=pr.prefix
  ob ⟨q1,h1⟩:=h0.r1 (ins:=.AND x6 rs x20) hp1 v8 $(cases sh<;>F) (eqS $(V[h0.reg,h0.reg,hv O,s4,wEB w j O,hw j O]))
  set n2:=if sh then 2 else 1;set rg2:=if sh then upd (upd (R s) x6 v8) rs ((w<<<3)>>>(15*(j+1))) else upd (R s) x6 v8
  obtain ⟨q2,h2⟩:∃q,St s q n2 (s.pc+J (4*n2)) rg2:=by
   dsimp only [n2,rg2];cases hsh:sh with
   |false=>I[bF];X⟨q1,h1⟩
   |true=>I0;have hp1':=hp1;rw[hsh] at hp1';X h1.r1 (ins:=.SRLI rs rs 15#6) hp1' _ T (eqS $(V[h1.reg];I[upd,hn x6 D,hv O];apply eG;intro i _;K[gR,tN];congr 1;Z)) $(intro hc;uf step;V[hc]) T $(simp) (hn x0 D)
  hv ta:R s x18+v8=tb:=$(V[s2];uf v8 tb;V[B,B,(O:8*(x.1 b).1=4*(2*(x.1 b).1)),wadd4])
  ob ⟨q3,h3⟩:=h2.r1 (ins:=.ADD x6 x18 x6) hp1 tb $(dsimp only [n2];cases sh<;>F) (eqS $(V[h2.reg,h2.reg];dsimp only [rg2];cases sh<;>I[upd,bF,(hn x6 D).symm,(hn x18 D).symm,reduceCtorEq]<;>X ta))
  hv hc3:=h3.at hp1 (ins:=.JALR x1 x6 0#12) $(dsimp only [n2];cases sh<;>F)
  ob ⟨q4,h4⟩:=h3.mkR (d:=x1) (v:=s.pc+J (4*(n2+1+1))) (p':=tb) D hc3 T $(simp) $(uf step;V[hc3];K[execInstrBr,h3.reg,h3.pc,pcI];G;V[aN1 $(K[tb,B,SR((cB).toNat=0x1000),tA,tN];Z)])
  hv hl1:(d1 rs sh).length=n2+2:=$(dsimp only [n2];cases sh<;>F);hv f:∀r,r≠x1->r≠x6->r≠rs->R q4 r=R s r:=λr h1 h6 hr=>$(V[h4.reg];dsimp only [rg2];cases sh<;>I[upd,bF,h1,h6,hr])
  hv c4:CI q4 pk t (4*b.1):=⟨h4.mI hi.1,$(V[f x5 D D (hn x5 D).symm,hi.2.1]),$(V[f x10 D D (hn x10 D).symm,hi.2.2.1]),$(V[f x11 D D (hn x11 D).symm,hi.2.2.2.1]),$(V[f x12 D D (hn x12 D).symm,hi.2.2.2.2])⟩
  V[(T:4*(4*u.1+j)=4*b.1),($(V[(O:4*(r+1)=4+4*r),eS_a,($(dsimp[b];Z):4*b.1+4=4*(4*u.1+(j+1)))]):eS v x (4*b.1) (4*(r+1)) t=(eS v x (4*b.1) 4 t>>=eS v x (4*(4*u.1+(j+1))) (4*r))),
   ($(V[hl,hl1,sp w4];Z):(dR rs (r+1)).length+2*(r+1)+bS x u (r+1) j hj w4=((n2+2)+(2+w4 (x.1 b)))+((dR rs r).length+2*r+bS x u r (j+1) O w4))]
  rf(RTo.rt h4.run (exTr b q4 t c4 (λl hl=>ht (4*b.1+l) $(dsimp[b];Z) $(dsimp[b];Z)) h4.pc $(V[h4.reg];G;V[tA,tN];Z))).bd λt1 s1 ⟨i1,k1,r1,s5',p1⟩=>?_
  hv p1':s1.pc=s.pc+J (4*(d1 rs sh).length):=$(V[p1,h4.reg];G;V[hl1])
  X(ih (j+1) O s1 t1 $(simpa[b,(O:4*(4*u.1+j)+4=4*(4*u.1+(j+1)))] using i1) (λk _ h2=>$(V[k1 k (Or.inr $(dsimp[b];Z))];X ht k O h2)) $(hv hs:=pr.suffix;rwa[<-p1',hi.1.1,<-i1.1.1] at hs) $(V[p1',tA,tN];Z)
   $(V[r1 x18 D,f x18 D D (hn x18 D).symm,s2]) $(V[r1 x20 D,f x20 D D (hn x20 D).symm,s4]) (λhr=>$(V[r1 rs $(P[hn x10 D,hn x12 D,hn x21 D]),h4.reg];hv hs:sh=true:=$(uf sh;P[bne_iff_ne];Z);I[hs,rg2,upd,hn x1 D,hn x6 D]))).wk λt' q ⟨i',k',r',s5'',p'⟩=>
   ⟨i',λi h=>$(V[k' i O,k1 i $(dsimp[b];Z)]),λr hr=>$(simp at hr;V[r' r $(P[hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2]),r1 r $(P[hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2]),f r hr.1 hr.2.1 hr.2.2.1]),
    $(V[s5'',s5',f x21 D D (hn x21 D).symm,BitVec.add_assoc,wA,sp z4,sp w4];congr 2;Z),$(V[p',p1',wadd4,hl])⟩
lemma exB8(i8:N)(hi8:i8<256)(hm:i8%128=x.2.1)(s:M)(t:N->H)(hi:CI s pk t 32)(h32:t 32=iS v 32)(h33:t 33=iS v 33)(pc:s.pc=B (1041+i8*64))
  (s5:R s x21=J (256*zTot x+∑b:Fin 8,w4 (x.1 b))){a:N}(ha:a=71+∑b:Fin 8,w4 (x.1 b)):
  ∀n,MA (ex n s) (eS v x 32 2 t>>=λtF=>if wTot x=wTarget/\zLo<=zTot x/\zTot x<=zHi then Oh (packTops λk=>tF k.1)>>=λr=>pure (decide ((E 0 pkBits r:PK)=pk)) else pure false) a (w8 x.2+19<=n):=by
 hv p8:=pB8 hi8;unfold b8S at p8;dsimp only at p8;rw[($(V[hm];F):decode8Nat (i8%128)=decode8 x.2)] at p8
 set d2:=(decode8 x.2).1;set d3:=(decode8 x.2).2;hv b8:=decode8_bounds x.2;set w8v:=w8 x.2
 hv hs2:eS v x 32 2 t=(evalChain d2 (E 0 137 (t 32))>>=λt2=>evalChain d3 (E 0 137 (t 33))>>=λt3=>pure (U (U t 32 t2) 33 t3)):=$(I[eS,SD(32<34),SD(33<34),↓reduceDIte,eC,show cutOfIdx x ⟨32,D⟩=d2 by P[cutOfIdx,d2],show cutOfIdx x ⟨33,D⟩=d3 by P[cutOfIdx,d3],SO(d2≠0),SO(d3≠0),h32,h33,iS137])
 hv hr:RTo s (eS v x 32 2 t) (d2+(2+(d3+0))) (λtF s3=>CI s3 pk tF 33/\pA s3.code s3.pc (b8Ep w8v)/\R s3 x21=R s x21):=by
  V[hs2];rf(exSl d2 O 32 D s t hi (pRep $(V[hi.1.1,pc];X p8.prefix.prefix.prefix.prefix))).bd λt2 s1 ⟨i1,r1,p1⟩=>?_
  hv pm:pA s1.code s1.pc (adv 1++replicate d3 .ECALL++b8Ep w8v):=$(V[i1.1.1,p1,pc];hv p':=p8.prefix;rw[List.append_assoc,List.append_assoc] at p';hv s':=p'.suffix;rwa[length_replicate,<-List.append_assoc] at s')
  ob ⟨s2,r2,c2,p2,i2,k2⟩:=stA (d:=1) O pm.prefix.prefix i1;rf RTo.rt r2 ?_;V[<-U_ne t (k:=32) t2 D]
  rf(exSl d3 O 33 D s2 (U t 32 t2) i2 (pRep $(V[c2,p2];simpa[SR((adv 1).length=2)] using pm.prefix.suffix))).bd λt3 s3 ⟨i3,r3,p3⟩=>RTo.pu ⟨i3,?_,$(V[r3,k2 x21 D,r1])⟩
  hv s':=pm.suffix;simp only [length_append,SR((adv 1).length=2),length_replicate] at s';rwa[<-wadd4,<-p2,<-p3,i1.1.1,<-i3.1.1] at s'
 X λn=>(hr.go (f:=19) (λtF s3 ⟨i3,pE,s5'⟩ m=>by
  hv se:sE (w12 (3378+w8v))=J w8v-718#64:=$(have:=w8_bounds x.2;hv hl:∀k:Fin 16,sE (w12 (3378+(k.1+4)))=J (k.1+4)-718#64:=D;simpa[(O:w8v-4+4=w8v)] using hl ⟨w8v-4,O⟩)
  set sa:=J (256*zTot x+wTot x)-718#64;set t1:=sa&&&sE 3327#12;hv he:=St.i0 (s0:=s3) T
  A e he pE sa (V[s5',s5,se,($(bv_omega):J (256*zTot x+∑b:Fin 8,w4 (x.1 b))+(J w8v-718#64)=(J (256*zTot x+∑b:Fin 8,w4 (x.1 b))+J w8v)-718#64),wA];congr 2;uf wTot w8v;Z);A0 e he pE t1
  hv pR:pA s3.code (s3.pc+J (4*16)) rej3:=$(hv h:pA s3.code s3.pc ((.ADDI x21 x21 (w12 (3378+w8v))::epT.take 15)++rej3):=pE;simpa[epT] using h.suffix)
  bc hv:¬(wTot x=wTarget/\zLo<=zTot x/\zTot x<=zHi);(V[iR hv];N1 e he pE (s3.pc+J (4*16)) (X λh=>hv ((scI x).mp h)) $(V[SD(signExtend13 56#13=56#64)];bv_omega);X he.rej pR O m)
  hv hv':=nn.mp hv;V[iL hv'];N0 e he pE (X(scI x).mpr hv');A e he pE (sA 0) (V[i3.2.2.2.2];Y);A0 e he pE 8192#64;A0 e he pE 8704#64
  hv i6:=he.mI i3.1;hv a0:R e x10=sA 0:=$(V[he.reg];G);hv a1:R e x11=8704#64:=$(V[he.reg];G);hv a2:R e x12=sA 33:=$(V[he.reg];G;X i3.2.2.2.2)
  X(MA.rt he.run (a:=a+(d2+(2+(d3+0)))) (f:=10) (λm1=>(MA.hs (he.at pE T) $(V[he.reg];G;X i3.2.1) $(uf hashArgumentsValid;V[a0,a1,a2];Y) (hiR a0 a1 i6.2.2.2) (f:=9) (λr m2=>by
   set w0:=wH e r;hv iW:=whS O i6 a2 r;hv pW:pA w0.code s3.pc (b8Ep w8v):=$(V[iW.1,<-i3.1.1];X pE);hv rW:pA w0.code (s3.pc+J (4*16)) rej3:=$(V[iW.1,<-i3.1.1];X pR)
   hv hw:St w0 w0 0 (s3.pc+J (4*7)) (R w0):=St.iA $(V[whP,he.pc];X pcI s3.pc 6)
   L w hw pW (sA 33) (E 0 64 r) (V[whR,a2];Y) $(simpa[U_eq] using iW.2.2.2 33 O 0 O);L w hw pW pB (E 0 64 pk) (V[whR,a2];Y) iW.2.1
   hv pk':((E 0 pkBits r:PK)=pk)↔(E 0 64 r=E 0 64 pk/\E 64 64 r=E 64 64 pk):=
    ⟨λhe=>$(subst he;constructor<;>(apply eG;intro i hi;P[hi,($(uf pkBits;Z):i<pkBits),($(uf pkBits;Z):64+i<pkBits)])),
     λ⟨z0,z1⟩=>eG λi hi=>$(bc h6:i<64;(simpa[gE,h6,hi] using cA (λu=>gL u i) z0);simpa[gE,($(unfold pkBits at hi;Z):i-64<64),hi,(O:64+(i-64)=i)] using cA (λu=>gL u (i-64)) z1)⟩
   bc z0:E 0 64 r≠E 0 64 pk;(V[dF λh=>z0 (pk'.mp h).1];N1 w hw pW (s3.pc+J (4*16)) (X z0) $(V[SD(signExtend13 28#13=28#64)];bv_omega);X hw.rej rW O m2)
   N0 w hw pW (X nn.mp z0);L w hw pW (sA 33+8#64) (E 64 64 r) (V[whR,a2];Y) $(simpa[U_eq] using iW.2.2.2 33 O 1 O);L w hw pW (pB+8#64) (E 64 64 pk) (V[whR,a2];Y) iW.2.2.1
   bc z1:E 64 64 r≠E 64 64 pk;(V[dF λh=>z1 (pk'.mp h).2];N1 w hw pW (s3.pc+J (4*16)) (X z1) $(V[SD(signExtend13 16#13=16#64)];bv_omega);X hw.rej rW O m2)
   V[dT (pk'.mpr ⟨nn.mp z0,nn.mp z1⟩)];N0 w hw pW (X nn.mp z1);A0 w hw pW 1#64;A0 w hw pW 0#64
   X(MA.rt hw.run (λm3=>MA.hl (b:=true) (λ_=>$(have:=hv'.1;unfold wTot wTarget at this;have:w8 x.2=d2+d3+2:=T;V[(D:blockCost 8704=17),ha];Z)) (hw.at pW T) $(V[hw.reg];G;F) $(V[hw.reg];G;F) m3) m2).mn O) m1).mn O) m).mn O) n).mn $(have:w8 x.2=d2+d3+2:=T;Z)
end
theorem exFull(pk:PK)(m:Message)(v:View):∀n,MA (ex n (lV img pk m v)) (mS pk m v) 0 (500<=n):=by
 set s0:=lV img pk m v;hv i0:=lvI pk m v;hv lv:=lvA pk m v;hv pM:pA s0.code cB mCode:=$(V[i0.1];X pMain);hv hp:=St.i0 lv.1
 A0 p hp pM 1#64;A p hp pM mB (V[lv.2.1];Y);A0 p hp pM 420#64
 hv a0:R p x10=mB:=$(V[hp.reg];G);hv a1:R p x11=420#64:=$(V[hp.reg];G);hv a2:R p x12=sB:=$(V[hp.reg];G;X lv.2.2.1)
 hv dL:∀r,(dR r 4).length=15:=λ_=>T;hv hM:=pMain;unfold mCode at hM
 hv pR:pA C (B 55) rej3:=$(simpa only [B,length_append,length_cons,length_nil,dL] using hM.suffix)
 hv vH:∀k<6,s0.mem (sB+J (8*k))=ofBits 64 ((v.drop (64*k)).take 64):=λk hk=>eG λi hi=>$(V[lv.2.2.2.2.2.2 k O i hi,gO,dT hi,bT,gT hi,getElem?_drop])
 uf mS;rf λn=>(MA.rt hp.run (a:=0) (f:=497) (λm3=>(MA.hs (hp.at pM T) $(V[hp.reg];G;F) $(uf hashArgumentsValid;V[a0,a1,a2];Y) (hiN pk m v p hp.mem a0 a1) (f:=496) (λh m4=>by
  set q0:=wH p h;ob ⟨iQ,v0',v1',sH⟩:=whG (hp.mI i0) a2 h;hv pQ:pA q0.code cB mCode:=$(V[iQ.1];X pMain);hv rQ:pA q0.code (B 55) rej3:=$(V[iQ.1];X pR)
  hv h0:St q0 q0 0 (cB+J (4*4)) (R q0):=St.iA $(V[whP,hp.pc];X pcI cB 3)
  hv qv:zE 64 (q0.getHalfword (sB+sE 30#12))=zE 64 (E 240 16 h):=$(congr 1;uf getHalfword;V[(D:alignToDword (sB+sE 30#12)=sB+24#64),(D:byteOffset (sB+sE 30#12)/2=3),show getMem q0 (sB+24#64)=E 192 64 h from sH 3 O];uf extractHalfword;X eG λi hi=>$(P[hi,(O:48+i<64),(O:192+(48+i)=240+i)]))
  hv qa2:R q0 x12=sB:=(whR p h x12).trans a2
  ob ⟨q,u⟩:=h0.r1 (d:=x6) pQ (zE 64 (E 240 16 h)) T $(K[execInstrBr,qa2,qv]) λhc=>$(uf step;V[hc];I[qa2,(D:isValidHalfwordAccess (sB+sE 30#12)=true)])
  hv qz:(zE 64 (E 240 16 h)=0#64)↔(E 240 16 h=0#16):=⟨λz=>eG λi hi=>$(simpa[getLsbD_setWidth,hi,(O:i<64)] using cA (λu=>gL u i) z),λz=>$(V[z];Y)⟩
  bc qb:E 240 16 h=0#16;(I[qb];ob ⟨q,u⟩:=u.p1 pQ (B 55) T $(K[execInstrBr,u.reg,u.r0,u.pc];G;P[qz.mpr qb];congr 1);X u.rej rQ O m4)
  I[qb];ob ⟨q,u⟩:=u.p1 pQ (cB+J (4*(5+1))) T $(K[execInstrBr,u.reg,u.r0,u.pc,pcI];G;P[show zE 64 (E 240 16 h)≠0#64 from λe=>qb (qz.mp e)])
  L q u pQ sB (E 0 64 h) (V[whR,a2];Y) $(simpa using sH 0 O);L q u pQ (sB+32#64) (v0 v) (V[whR,a2];Y) $(show (wH p h).mem _=_;V[v0',hp.mem];X vH 4 O)
  bc e0:E 0 64 h≠v0 v;(V[iL e0];N1 q u pQ (B 55) (X e0) D;X u.rej rQ O m4);V[iR e0];N0 q u pQ (X nn.mp e0)
  L q u pQ (sB+8#64) (E 64 64 h) (V[whR,a2];Y) $(simpa using sH 1 O);L q u pQ (sB+40#64) (v1 v) (V[whR,a2];Y) $(show (wH p h).mem _=_;V[v1',hp.mem];X vH 5 O)
  bc e1:E 64 64 h≠v1 v;(V[iL e1];N1 q u pQ (B 55) (X e1) D;X u.rej rQ O m4);V[iR e1];set k:N:=(E 128 8 h).toNat;hv hk:k<256:=(E 128 8 h).isLt
  hv hm:k%128=(idxOfHash h).2.1:=$(change (E 128 8 h).toNat%2^7=(E 128 7 h).toNat;V[<-toNat_setWidth (i:=7)];congr 1;X eG λi hi=>$(P[hi,(O:i<8)]))
  hv bv:zE 64 (q0.getByte (sB+sE 16#12))=J k:=$(V[<-(eN $(K[toNat_setWidth,tN];Z):zE 64 (E 128 8 h)=J k)];congr 1;uf getByte;V[(D:alignToDword (sB+sE 16#12)=sB+16#64),(D:byteOffset (sB+sE 16#12)=0),show getMem q0 (sB+16#64)=E 128 64 h from sH 2 O];uf extractByte;X eG λi hi=>$(P[hi,(O:i<64)]))
  N0 q u pQ (X nn.mp e1);ob ⟨q,u⟩:=u.r1 (d:=x28) pQ (J k) T $(K[execInstrBr,u.reg];G;V[whR,a2];K[getByte,getMem,u.mem];X eqS bv) λhc=>$(uf step;V[hc];K[u.reg];G;V[whR,a2,(D:isValidByteAccess (sB+sE 16#12)=true)];F)
  A q u pQ (sA 0) (V[whR,a2];Y);A0 q u pQ (sA 0);A0 q u pQ 137#64;A0 q u pQ (B 18448);A0 q u pQ (B 1041);A0 q u pQ 0x40000#64;A0 q u pQ 0x3FFF8#64;A0 q u pQ (E 0 64 h<<<3);A0 q u pQ (E 64 64 h<<<3)
  set x:=idxOfHash h;V[($(V[(D:(34:N)=16+(16+2)),eS_a];congr 1;funext t1;V[eS_a]):eS v x 0 34 (iS v)=(eS v x 0 16 (iS v)>>=λt1=>eS v x 16 16 t1>>=λt2=>eS v x 32 2 t2))];K[bind_assoc]
  hv wl:∀(u:Fin 2)(j:N)(hj:j<4),(E (15*j) 15 (E (64*u.1) 64 h)).toNat=(x.1 ⟨4*u.1+j,$(have:=u.2;Z)⟩).1:=λu j hj=>$(change _=(E (blockBitPos ⟨4*u.1+j,_⟩) 15 h).toNat;V[($(uf blockBitPos;have:=u.2;bc hu:u.1=0;(P[hu,hj]);P[(O:u.1=1),hj]):blockBitPos ⟨4*u.1+j,_⟩=64*u.1+15*j)];congr 1;X eG λi hi=>$(K[gE,dT hi,dT (O:15*j+i<64),bT,Nat.add_assoc]))
  hv s8:∀g:Fin 32768->N,∑b:Fin 8,g (x.1 b)=bS x 0 4 0 T g+bS x 1 4 0 T g:=λg=>$(uf bS;V[Fin.sum_univ_eight,Fin.sum_univ_four,Fin.sum_univ_four];let f:=g∘x.1;change f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7=(f 0+f 1+f 2+f 3)+(f 4+f 5+f 6+f 7);Z)
  hv cQ:CI q pk (iS v) 0:=⟨u.mI iQ,$(V[u.reg];G;V[whR,hp.reg];G),$(V[u.reg];G),$(V[u.reg];G),$(V[u.reg];G)⟩
  hv dr:=(exDR 0 (E 0 64 h) (wl 0) 4 0 T q (iS v) cQ (λ_ _ _=>T) $(V[cQ.1.1,u.pc];change pA C (cB+J (4*22)) (dR x8 4);X hM.prefix.prefix.prefix.suffix) $(V[u.pc];Y) $(V[u.reg];G) $(V[u.reg];G) λ_=>$(V[u.reg,hR];G;simp)).bd λt1 q1 ⟨a1,b1,c1,d1,e1⟩=>
   (exDR 1 (E 64 64 h) (wl 1) 4 0 T q1 t1 a1 (λj _ _=>b1 j (Or.inr O)) $(V[a1.1.1,e1,u.pc,dL,wadd4];change pA C (cB+J (4*37)) (dR x9 4);X hM.prefix.prefix.suffix) $(V[e1,u.pc,dL];Y) $(V[c1 x18 D,u.reg];G) $(V[c1 x20 D,u.reg];G) λ_=>$(change R q1 x9=_;V[c1 x9 D,u.reg];G;simp)).wk
    (p':=λt2 q2=>CI q2 pk t2 32/\Kp t2 (iS v) 0 32/\R q2 x19=B 1041/\R q2 x28=J k/\R q2 x21=J (256*zTot x+∑b:Fin 8,w4 (x.1 b))/\q2.pc=cB+J (4*52))
    λt2 q2 ⟨a2,b2,c2,d2,e2⟩=>⟨a2,λi hi=>$(V[b2 i O,b1 i O]),$(V[c2 x19 D,c1 x19 D,u.reg];G),$(V[c2 x28 D,c1 x28 D,u.reg];G),
     $(V[d2,d1,u.reg];G;V[whR,hp.reg];G;V[lv.2.2.2.1,BitVec.zero_add,wA,s8 w4,zTot,s8 z4];X cA J O),$(V[e2,e1,u.pc,dL,dL];Y)⟩
  hv wt:=wTot_bounds x;V[<-bind_assoc]
  X((RTo.rt u.run dr).go (a:=0+3+blockCost 420) (f:=3+(w8 x.2+19)) (λt2 q2 ⟨a2,b2,r19,r28,d2,e2⟩ m2=>by
   hv p2:pA q2.code cB mCode:=$(V[a2.1.1];X pMain);hv hb:=St.iA e2
   A b hb p2 (J (4*(k*64))) (V[r28];apply eN;K[toNat_shiftLeft,tN,mL (O:k<2^64),Nat.shiftLeft_eq,SR(8%2^6=8)];Z);A b hb p2 (B (1041+k*64)) (V[r19,B,B,wadd4])
   ob ⟨b,hb⟩:=hb.p1 p2 (B (1041+k*64)) T $(K[execInstrBr,setReg,hb.reg];G;V[aN1 $(K[B,SR((cB).toNat=0x1000),tA,tN];Z)])
   X(MA.rt hb.run (λm5=>exB8 k hk hm b t2 (hb.ci a2 $(G) $(G) $(G) $(G)) (b2 32 (Or.inr O)) (b2 33 (Or.inr O)) hb.pc $(V[hb.reg];G;X d2) $(V[(D:blockCost 420=1),s8 w4,dL,dL];Z) m5) m2).mn O) m4).mn
   $(unfold wTot at wt;rw[s8 w4] at wt;K[dL];Z)) m3).mn O) n).mn O
end S
end OtsRiscvHint309
end
section
open OptimalOTS OptimalOTS.Riscv OptimalOTS.RiscvHint OptimalOTS.OracleAlgorithm OracleSpec OracleComp
namespace OtsRiscvHint309
namespace _H
open P S List Lean.Parser.Tactic
abbrev FR:=finRange 34
abbrev R0{A:Type}(oa:Q A)(c:Cache):=support ((simulateQ oracleImpl oa).run c)
abbrev esc(σ:Signature):=replicate 9088 false++σ
abbrev vL(x:Idx):=wTot x=wTarget/\zLo<=zTot x/\zTot x<=zHi
abbrev bL(σ:Signature):=σ.length>maxSignatureBits\/σ.length<nonceBits
local notation "N"=>Nat
local notation "E"=>BitVec.extractLsb'
local notation "Oh"=>OptimalOTS.hash
local notation "eSL"=>expectedSigLen
local notation "dVH"=>decodeValidH
local notation "iH"=>idxOfHash
local notation "aA"=>append_assoc
local notation "mSB"=>mem_support_bind_iff
local notation "mPB"=>map_eq_pure_bind
local macro "O":term=>`(by omega)
local macro "$("t:tacticSeq")":term=>`(by $t)
local macro "Z":tactic=>`(tactic|omega)
local macro "K""["ts:simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*])
local macro "Ka"h:ident"["ts:simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*] at $h:ident)
local macro "I""["ts:simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*,↓reduceIte])
local macro "Ia"h:ident"["ts:simpLemma,*"]":tactic=>`(tactic|simp only [$ts,*,↓reduceIte] at $h:ident)
local macro "X"t:term:tactic=>`(tactic|exact $t)
local macro "bc"h:ident":"p:term:tactic=>`(tactic|by_cases $h : $p)
local macro "uf"xs:ident+:tactic=>`(tactic|unfold $xs*)
local macro "ua"h:ident xs:ident+:tactic=>`(tactic|unfold $xs* at $h:ident)
local macro "ob"p:rcasesPatMed":="t:term:tactic=>`(tactic|obtain $p := $t)
def pd(n:N)(l:List Bool):=l.take n++replicate (n-l.length) false
def i01(a b:W):Fin 8->Fin 32768:=λj=>if j.1<4 then ⟨(E (15*j.1) 15 a).toNat,(E _ _ _).isLt⟩ else ⟨(E (15*(j.1-4)) 15 b).toNat,(E _ _ _).isLt⟩
def dI(a b:W):Idx:=(i01 a b,⟨0,by decide⟩)
def wK(x:Idx)(k:Fin 34):N:=if cutOfIdx x k=0 then 256 else 137
def hC(v:View):Signature:=
 let a:=v0 v;let b:=v1 v
 if a=0#64/\b=0#64 then v.drop 9088 else
 let x:=dI a b;let z:=zTot x
 if zLo<=z/\z<=zHi then pd 164 v++FR.flatMap λk=>pd (wK x k) (v.drop (384+256*k.1)) else []
def eSl(x:Idx):List (Fin 34)->List Bool->List Bool
|[],_=>[]
|k::ks,r=>let w:=wK x k;pd w r++replicate (256-w) false++eSl x ks (r.drop w)
def hE(_:PK)(m:Message)(σ:Signature):Q View:=do
 if bL σ then return esc σ
 let h<-Oh (encInput (ofBits 164 (σ.take 164)) m)
 match dVH h with
 |none=>return esc σ
 |some v=>if σ.length≠eSL (zTot v.1) then return esc σ else
  return σ.take 164++replicate 92 false++toBits (E 0 64 h)++toBits (E 64 64 h)++eSl v.1 FR (σ.drop 164)
def sub:Submission:={scheme:=hintedScheme,image:=img,compress:=hC,expand:=hE,fuel:=λ_ _ _=>500}
def sL(x:Idx)(ks:List (Fin 34)):N:=(ks.map (wK x)).sum
def vT(pk:PK)(x:Idx)(σ:Signature):Q Bool:=
 evalChainsList x FR (σ.drop 164)>>=λts=>Oh (packTops λk=>ts.getD k.1 0#hashBits)>>=λr=>pure (decide ((E 0 pkBits r:PK)=pk))
section
variable {pk:PK}{m:Message}{v:View}{σ:Signature}{c0 c1 c2 c3:Cache}{x:Idx}
lemma lPd(n:N)(l:List Bool):(pd n l).length=n:=by simp[pd];Z
lemma pdG{n:N}{l:List Bool}(h:n<=l.length):pd n l=l.take n:=by simp[pd,(O:n-l.length=0)]
lemma pdA{n:N}{a b:List Bool}(h:a.length=n):pd n (a++b)=a:=by rw[pdG $(simp[h]),take_append_of_le_length O,take_of_length_le O]
lemma oPd(n:N)(l:List Bool):ofBits n (pd n l)=ofBits n (l.take n):=eG λi hi=>by
 rw[gO,gO,dT hi,bT,bT,pd];bc h:i<l.length;(rw[getElem?_append_left $(simp;Z)])
 rw[getElem?_append_right $(simp;Z),getElem?_replicate,($(simp;Z):(l.take n).length=l.length),gNo $(simp;Z)];simp[(O:i-l.length<n-l.length)]
lemma dAG{A}{a b:List A}{n:N}(h:a.length<=n):(a++b).drop n=b.drop (n-a.length):=by rw[drop_append,drop_eq_nil_of_le h,nil_append]
lemma pS(n:N)(l b:List Bool):(pd n l++b).take n=pd n l/\(pd n l++b).drop n=b:=
 ⟨by have:=lPd n l;rw[take_append_of_le_length O,take_of_length_le O],by rw[dAG $(rw[lPd]),lPd,Nat.sub_self,drop_zero]⟩
lemma fD(j:N)(h:j<34):FR.drop j=⟨j,h⟩::FR.drop (j+1):=by uf FR;rw[←cons_getElem_drop_succ (h:=$(simp;Z))];simp
lemma f34:FR.drop 34=[]:=drop_eq_nil_of_le (by decide)
lemma bCM{A B:Type}{oa:Q A}{f g:A->Q B}(h:∀a∈support oa,f a=g a):oa>>=f=oa>>=g:=by
 induction oa using OracleComp.inductionOn with
 |pure a=>rw[pure_bind,pure_bind];X h a $(simp)
 |query_bind t k ih=>rw[bind_assoc,bind_assoc];congr 1;funext u;X ih u λa ha=>h a $(rw[mSB];X⟨u,$(simp),ha⟩)
lemma sB{A B:Type}{oa:Q A}{k:A->Q B}{y:B}(h:(y,c1)∈R0 (oa>>=k) c0):∃a c,(a,c)∈R0 oa c0/\(y,c1)∈R0 (k a) c:=by
 ua h R0;uf R0;rw[simulateQ_bind,StateT.run_bind,mSB] at h;ob ⟨⟨a,c⟩,h1,h2⟩:=h;X⟨a,c,h1,h2⟩
lemma sP{A:Type}{a b:A}(h:(a,c1)∈R0 (pure b) c0):a=b/\c1=c0:=by
 ua h R0;Ka h[simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq];X h
lemma sH{k:N}{A:Type}{u:BitVec k}{f:H->Q A}{y:A}{h:H}(hc:c0 ⟨k,u⟩=some h)(hm:(y,c1)∈R0 (Oh u>>=f) c0):(y,c1)∈R0 (f h) c0:=by
 have r:(simulateQ oracleImpl (Oh u)).run c0=pure (h,c0):=$(uf OptimalOTS.hash;rw[simulateQ_query];change (id<$>(hashSpec.randomOracle ⟨k,u⟩)).run c0=_;rw[id_map,randomOracle.run_eq,hc])
 ua hm R0;uf R0;rw[simulateQ_bind,StateT.run_bind,r,pure_bind] at hm;X hm
lemma rpl{A:Type}{oa:Q A}{a b:A}(hd:Deterministic oa)(h1:(a,c1)∈R0 oa c0)(h2:(b,c2)∈R0 oa c1):b=a:=by
 ua h2 R0;rw[replay_deterministic oa hd c0 c1 c1 a h1 (Subcache.refl c1)] at h2;Ka h2[support_pure,Set.mem_singleton_iff,Prod.mk.injEq];X h2.1
lemma pZ2{A B:Type}{oa:Q A}{ob:Q B}{f:A->B->Bool}
  (h:∀a c1 b c2,(a,c1)∈R0 oa ∅->(b,c2)∈R0 ob c1->f a b=true->False):probTrue (oa>>=λa=>ob>>=λb=>pure (f a b))=0:=by
 apply probTrue_eq_zero_of_not_mem;intro hm;rw[StateT.run'_eq,support_map] at hm;ob ⟨⟨_,_⟩,hr,hb⟩:=hm;Ka hb[];subst hb
 ob ⟨a,c1,ha,hr⟩:=sB hr;ob ⟨b,c2,hb,hf⟩:=sB hr;X h a c1 b c2 ha hb (sP hf).1.symm
lemma dVs{h:H}{u:ValidIdx}(hd:dVH h=some u):E 240 16 h≠0#16/\u.1=iH h:=by ua hd decodeValidH decodeValid;dsimp only at hd;split_ifs at hd with h1 h2;cases hd;X⟨h1,rfl⟩
lemma dVe{h:BitVec 256}(hq:E 240 16 h≠0#16)(hv:vL (iH h)):dVH h=some ⟨iH h,hv⟩:=by uf decodeValidH decodeValid;rw[iL hq];K[hv,and_self,↓reduceDIte]
lemma iE(h:H):i01 (E 0 64 h) (E 64 64 h)=(iH h).1:=funext λb=>Fin.ext (by
 uf i01 idxOfHash blockBitPos;bc h4:b.1<4
 . I[h4];X cA BitVec.toNat (show E (15*b.1) 15 (E 0 64 h)=E (15*b.1) 15 h from eG λi hi=>$(K[gE,hi,decide_true,bT,(O:15*b.1+i<64),Nat.zero_add]))
 . I[h4];X cA BitVec.toNat (show E (15*(b.1-4)) 15 (E 64 64 h)=E (64+15*(b.1-4)) 15 h from eG λi hi=>$(K[gE,hi,decide_true,bT,(O:15*(b.1-4)+i<64),(O:64+(15*(b.1-4)+i)=64+15*(b.1-4)+i)])))
lemma wKD(h:H)(k:Fin 34):wK (dI (E 0 64 h) (E 64 64 h)) k=wK (iH h) k:=by
 uf wK;bc hk:k.1<32;(uf cutOfIdx dI;K[hk,↓reduceDIte,iE])
 have hne:∀y:Idx,cutOfIdx y k≠0:=λy=>$(have:=decode8_bounds y.2;uf cutOfIdx;K[hk,↓reduceDIte];split_ifs<;>Z);simp[hne]
lemma z00(h:H)(h0:E 0 64 h=0#64)(h1:E 64 64 h=0#64):zTot (iH h)=32:=by
 have hb:∀b:Fin 8,(iH h).1 b=⟨0,by decide⟩:=λb=>$(rw[←iE,h0,h1];uf i01;split_ifs<;>X Fin.ext (cA BitVec.toNat (eG λi hi=>$(simp))))
 uf zTot;rw[Finset.sum_congr rfl λb _=>$(rw[hb b])];decide
lemma vNZ(h:H)(hz:zTot (iH h)<=zHi):¬(E 0 64 h=0#64/\E 64 64 h=0#64):=λ⟨a,b⟩=>$(have:=z00 h a b;ua hz zHi;Z)
lemma vE(k:N)(hk:k+64<=9088):ofBits 64 (((esc σ).drop k).take 64)=0#64:=eG λi hi=>by
 rw[gO,dT hi,bT,gT hi,getElem?_drop,getElem?_append_left $(rw[length_replicate];Z),getElem?_replicate,iL (O:k+i<9088)];simp[BitVec.getLsbD_zero]
lemma cE:hC (esc σ)=σ:=by
 uf hC;dsimp only;rw[show v0 _=0#64 from vE 256 O,show v1 _=0#64 from vE 320 O];I[and_self];rw[dAG $(rw[length_replicate]),length_replicate,Nat.sub_self,drop_zero]
lemma cVP(a b:W)(sl:List Bool)(hσ:164<=σ.length):
  let w:=σ.take 164++replicate 92 false++toBits a++toBits b++sl
  vN w=ofBits 164 (σ.take 164)/\v0 w=a/\v1 w=b/\pd 164 w=σ.take 164/\∀k,w.drop (384+256*k)=sl.drop (256*k):=by
 dsimp only;set p:=σ.take 164++replicate 92 false;have hp:p.length=256:=$(simp[p];Z)
 have h1:(p++toBits a).length=320:=$(simp[hp,length_toBits]);have h2:(p++toBits a++toBits b).length=384:=$(simp[hp,length_toBits])
 refine ⟨$(uf vN;K[p,aA];rw[take_append_of_le_length $(simp;Z),take_of_length_le $(simp)]),
  $(uf v0;rw[aA,aA,dAG O,hp,Nat.sub_self,drop_zero,ofBits_take_append]),
  $(uf v1;rw[aA,dAG O,h1,Nat.sub_self,drop_zero,ofBits_take_append]),
  $(K[p,aA];X pdA $(simp;Z)),λk=>$(rw[dAG $(rw[h2];Z),h2,(O:384+256*k-384=256*k)])⟩
lemma sLF:sL x FR=eSL (zTot x)-164:=by
 uf sL FR;rw[←Fin.sum_univ_def,Finset.sum_congr rfl λk _=>show wK x k=137+119*(if cutOfIdx x k=0 then 1 else 0) by uf wK;split_ifs<;>Z,
  Finset.sum_add_distrib,←Finset.mul_sum,←zTot_eq_sum_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
 have:=zTot_le x;K[smul_eq_mul];uf expectedSigLen nonceBits numChains wChain;Z
lemma cES:∀(j rem:N),j+rem=34->∀(r:List Bool),r.length=sL x (FR.drop j)->
  ((FR.drop j).flatMap λk=>pd (wK x k) ((eSl x (FR.drop j) r).drop (256*(k.1-j))))=r:=by
 intro j rem;induction rem generalizing j with
 |zero=>intro hj r hl;obtain rfl:j=34:=O;simp[f34,sL] at hl ⊢;X hl
 |succ rem ih=>
  intro hj r hl;have hk:j<34:=O;rw[fD j hk] at hl ⊢;Ka hl[sL,map_cons,sum_cons]
  rw[eSl,flatMap_cons,Nat.sub_self,Nat.mul_zero,drop_zero];set w:=wK x ⟨j,hk⟩;have hw:w<=256:=$(uf w wK;split_ifs<;>Z)
  set s:=pd w r++replicate (256-w) false;have h256:s.length=256:=$(rw[length_append,lPd,length_replicate];Z)
  rw[show pd w (s++_)=r.take w from $(rw[aA,pdA (lPd w r),pdG O]),
   flatMap_congr λk hm=>$(have:j+1<=k.1:=$(rw[mem_iff_getElem] at hm;ob ⟨i,hi,rfl⟩:=hm;simp[getElem_drop]);rw[dAG $(rw[h256];Z),h256,(O:256*(k.1-j)-256=256*(k.1-(j+1)))]),
   ih (j+1) O (r.drop w) $(rw[length_drop,hl];K[sL];Z),take_append_drop]
lemma hCan(h:H)(u:ValidIdx)(hd:dVH h=some u)(hn:σ.length=eSL (zTot u.1))(hl:164<=σ.length):
  hC (σ.take 164++replicate 92 false++toBits (E 0 64 h)++toBits (E 64 64 h)++eSl u.1 FR (σ.drop 164))=σ:=by
 have hu:u.1=iH h:=(dVs hd).2;ob ⟨-,h0,h1,hp,hdr⟩:=cVP (σ:=σ) (E 0 64 h) (E 64 64 h) (eSl u.1 FR (σ.drop 164)) hl
 uf hC;dsimp only;rw[h0,h1,show zTot (dI _ _)=zTot (iH h) from $(uf zTot dI;rw[iE]),←hu];I[vNZ h (hu▸u.2.2.2),u.2.2,and_self,hp]
 have hc:=cES (x:=u.1) 0 34 rfl (σ.drop 164) $(rw[drop_zero,length_drop,hn,sLF]);Ka hc[drop_zero,Nat.sub_zero]
 rw[flatMap_congr λk _=>$(rw[wKD h k,←hu,hdr k.1]),hc,take_append_drop]
lemma eSP:∀(k r:N)(a b:N->H),b∈support (eS v x k r a)->∀i<k,b i=a i:=by
 intro k r;induction r generalizing k with
 |zero=>intro a b hb _ _;simp[eS] at hb;rw[hb]
 |succ r ih=>
  intro a b hb i hi;ua hb eS;bc hk:k<34
  . Ka hb[hk,↓reduceDIte,mSB];ob ⟨u,_,hr⟩:=hb;rw[ih (k+1) _ _ hr i O,U_ne _ _ O]
  . Ka hb[hk,↓reduceDIte,support_pure,Set.mem_singleton_iff];rw[hb]
lemma eEq:∀(k rem:N),k+rem=34->∀(t:N->H),
  (λf=>(range rem).map λj=>f (k+j))<$>eS v x k rem t=
  evalChainsList x (FR.drop k) ((FR.drop k).flatMap λi=>pd (wK x i) (v.drop (384+256*i.1))):=by
 intro k rem;induction rem generalizing k with
 |zero=>intro hk t;obtain rfl:k=34:=O;rw[f34];simp[eS,evalChainsList]
 |succ rem ih=>
  intro hk t;have hlt:k<34:=O;rw[fD k hlt,flatMap_cons];uf eS;K[hlt,↓reduceDIte];uf evalChainsList eC
  have hsm:∀top:H,(λf=>(range (rem+1)).map λj=>f (k+j))<$>eS v x (k+1) rem (U t k top)=
    (top::·)<$>((λf=>(range rem).map λj=>f (k+1+j))<$>eS v x (k+1) rem (U t k top)):=λtop=>by
   rw[mPB,mPB,mPB,bind_assoc];refine bCM λf hf=>?_
   K[pure_bind,range_succ_eq_map,map_cons,map_map,Nat.add_zero,eSP (k+1) rem _ _ hf k O,U_eq];congr 2;refine map_congr_left λj _=>cA f O
  set d:=v.drop (384+256*k);bc h0:cutOfIdx x ⟨k,hlt⟩=0
  . I[h0,pure_bind];rw[show wK x ⟨k,hlt⟩=hashBits by uf wK;I[h0];rfl,(pS hashBits d _).1,(pS hashBits d _).2,show ofBits hashBits (pd hashBits d)=iS v k from oPd hashBits d,hsm,ih (k+1) O,mPB]
  . I[h0];rw[show wK x ⟨k,hlt⟩=137 by uf wK;I[h0],(pS 137 d _).1,(pS 137 d _).2,oPd 137 d,map_bind];congr 1;funext top;rw[hsm,ih (k+1) O,mPB]
lemma vTD(h:H)(u:ValidIdx)(hl:¬bL σ)(hd:dVH h=some u)(hn:σ.length=eSL (zTot u.1)):Deterministic (vT pk u.1 σ):=by
 have hv:=hintedScheme_admissible.verifyDeterministic pk 0#msgBits σ;change Deterministic (hintedVerify pk 0#msgBits σ) at hv
 ua hv hintedVerify;rw[iR hl] at hv;ua hv OptimalOTS.hash Deterministic;rw[isQueryBound_query_bind_iff] at hv
 have h2:=hv.2 h;Ka h2[hd];rw[iR (nn.mpr hn)] at h2;X h2
lemma mC(h:H)(hh0:E 0 64 h=v0 v)(hh1:E 64 64 h=v1 v)(hv:vL (iH h)):
  let x:=iH h;let σ:=hC v
  σ.length=eSL (zTot x)/\¬bL σ/\ofBits 164 (σ.take 164)=vN v/\
  (eS v x 0 34 (iS v)>>=λt=>Oh (packTops λk=>t k.1)>>=λr=>pure (decide ((E 0 pkBits r:PK)=pk)))=vT pk x σ:=by
 dsimp only;set x:=iH h;set fl:=FR.flatMap λk=>pd (wK x k) (v.drop (384+256*k.1))
 have hc:hC v=pd 164 v++fl:=$(uf hC;dsimp only;I[show ¬(v0 v=0#64/\v1 v=0#64) from $(rw[←hh0,←hh1];X vNZ h hv.2.2),show zTot (dI (v0 v) (v1 v))=zTot x from $(rw[←hh0,←hh1];uf zTot dI;rw[iE]),hv.2,and_self];congr 1;refine flatMap_congr λk _=>$(rw[←hh0,←hh1,wKD]))
 have hsl:(hC v).length=eSL (zTot x):=$(rw[hc,length_append,lPd,show fl.length=eSL (zTot x)-164 from $(rw[length_flatMap,map_congr_left λk _=>lPd _ _];X sLF)];uf expectedSigLen nonceBits;Z)
 refine ⟨hsl,$(have h1:=expectedSigLen_le_max hv.2.2;uf bL;rw[hsl];ua h1 expectedSigLen;uf expectedSigLen;Z),$(rw[hc,(pS 164 v fl).1,oPd];rfl),?_⟩
 have hg:=eEq (v:=v) (x:=x) 0 34 rfl (iS v);Ka hg[drop_zero,Nat.zero_add];uf vT;rw[hc,(pS 164 v fl).2,←hg,mPB,bind_assoc];refine bCM λt _=>?_
 rw[pure_bind];have:(λk:Fin 34=>t k.1)=(λk:Fin 34=>((range 34).map t).getD k.1 0#hashBits):=funext λk=>$(have:=k.isLt;simp[getD_eq_getElem?_getD,this]);rw[this]
lemma mT(hm:(true,c1)∈R0 (mS pk m v) c0):
  ∃h ch,(h,ch)∈R0 (Oh (encInput (vN v) m)) c0/\E 240 16 h≠0#16/\E 0 64 h=v0 v/\E 64 64 h=v1 v/\vL (iH h)/\
  (true,c1)∈R0 (vT pk (iH h) (hC v)) ch:=by
 ua hm mS;ob ⟨h,ch,hh,hs⟩:=sB hm
 bc q0:E 240 16 h=0#16;(rw[iL q0] at hs;cases (sP hs).1);rw[iR q0] at hs
 bc q1:E 0 64 h≠v0 v;(rw[iL q1] at hs;cases (sP hs).1);rw[iR q1] at hs
 bc q2:E 64 64 h≠v1 v;(rw[iL q2] at hs;cases (sP hs).1);rw[iR q2] at hs
 bc hvl:vL (iH h)
 . simp_rw[iL hvl] at hs;ob ⟨-,-,-,heq⟩:=mC (pk:=pk) h (nn.mp q1) (nn.mp q2) hvl;rw[heq] at hs;X⟨h,ch,hh,q0,nn.mp q1,nn.mp q2,hvl,hs⟩
 . Ia hs[hvl];ob ⟨_,_,_,hf⟩:=sB hs;cases (sP hf).1
lemma fE{mb ac:Bool}(hn:some mb≠some ac)(he:(v,c0)∈R0 (pure (esc σ)) c2)(hm:(mb,c1)∈R0 (mS pk m v) c0)
  (hv:(ac,c3)∈R0 (pure false) c1):False:=by
 ob ⟨rfl,rfl⟩:=sP he;have hmb:mb=false:=$(cases mb;rfl;ob ⟨h,_,_,_,h0,h1,hv,_⟩:=mT hm;rw[show v0 _=0#64 from vE 256 O] at h0;rw[show v1 _=0#64 from vE 320 O] at h1;X absurd ⟨h0,h1⟩ (vNZ h hv.2.2))
 X hn $(rw[hmb,(sP hv).1])
end
theorem sE:sub.Expands:=by
 intro pk m σ v hm;change hC v=σ;Ka hm[sub,hE]
 bc hl:bL σ;(Ia hm[hl,support_pure,Set.mem_singleton_iff];rw[hm];X cE)
 Ia hm[hl,mSB];ob ⟨h,-,hm⟩:=hm;cases hd:dVH h with
 |none=>Ka hm[hd,support_pure,Set.mem_singleton_iff];rw[hm];X cE
 |some u=>
  Ka hm[hd];bc hn:σ.length≠eSL (zTot u.1);(rw[iL hn] at hm;Ka hm[support_pure,Set.mem_singleton_iff];rw[hm];X cE)
  rw[iR hn] at hm;Ka hm[support_pure,Set.mem_singleton_iff];rw[hm];X hCan h u hd (nn.mp hn) $(ua hl bL nonceBits;Z)
theorem sS:sub.Sound:=λpk m v n=>pZ2 λoc c1 ac c2 ho hv hf=>by
 cases oc with
 |none=>Ka hf[decision];simp at hf
 |some p=>
  rcases p with ⟨res,cyc⟩;Ka hf[decision,Option.map_some];cases res<;>cases ac<;>simp at hf
  ob ⟨h,ch,hh,q0,h0,h1,hvl,hs⟩:=mT ((exFull pk m v n).2.2 cyc ∅ c1 ho)
  ob ⟨hsl,hnl,hno,-⟩:=mC (pk:=pk) h h0 h1 hvl;have hds:=dVe q0 hvl
  have hch:=subcache_run_grow _ ch true c1 hs (cache_holds_answer ⟨420,encInput (vN v) m⟩ ∅ ch h hh)
  change (false,c2)∈R0 (hintedVerify pk m (hC v)) c1 at hv
  ua hv hintedVerify;Ia hv[hnl,hno];have hv:=sH hch hv;Ka hv[hds];rw[iR (O:¬((hC v).length≠eSL (zTot (iH h))))] at hv
  cases rpl (vTD h ⟨iH h,hvl⟩ hnl hds hsl) hs hv
theorem sF:sub.Faithful:=λpk m σ=>pZ2 λoc c1 ac c2 hh hv hf=>by
 have hnr:oc≠some ac:=$(simpa using hf);ua hh Submission.honestRun Submission.exec sub;Ka hh[(exFull pk m _ 500).1 O]
 ob ⟨v,c0,he,hm⟩:=sB hh;ua hm R0;rw[simulateQ_map,StateT.run_map,support_map] at hm
 ob ⟨⟨mb,c1'⟩,hm,heq⟩:=hm;Ka heq[Prod.mk.injEq];ob ⟨rfl,rfl⟩:=heq
 change (ac,c2)∈R0 (hintedVerify pk m σ) c1' at hv;ua he hE;bc hl:bL σ
 . Ia he[hl];ua hv hintedVerify;Ia hv[hl];X fE hnr he hm hv
 . Ia he[hl];ob ⟨h,ch,hhh,he⟩:=sB he
   have hch:=(subcache_run_grow _ ch v c0 he).trans (subcache_run_grow _ c0 mb c1' hm) (cache_holds_answer _ ∅ ch h hhh)
   ua hv hintedVerify;Ia hv[hl];have hv:=sH hch hv
   cases hd:dVH h with
   |none=>Ka he[hd];Ka hv[hd];X fE hnr he hm hv
   |some u=>
    Ka he[hd];Ka hv[hd];bc hn:σ.length≠eSL (zTot u.1);(rw[iL hn] at he hv;X fE hnr he hm hv)
    rw[iR hn] at he hv;ob ⟨rfl,rfl⟩:=sP he
    have h164:164<=σ.length:=$(ua hl bL nonceBits;Z)
    ob ⟨hq0,hu⟩:=dVs hd;ob ⟨hvn,hh0,hh1,-,-⟩:=cVP (σ:=σ) (E 0 64 h) (E 64 64 h) (eSl u.1 FR (σ.drop 164)) h164
    ua hm mS;have hm:=sH (h:=h) $(rw[hvn];X cache_holds_answer _ ∅ c0 h hhh) hm
    have hvh:vL (iH h):=hu▸u.2;rw[iR hq0,iR (nn.mpr hh0.symm),iR (nn.mpr hh1.symm)] at hm
    simp_rw[iL hvh] at hm;ob ⟨-,-,-,heq⟩:=mC (pk:=pk) h hh0.symm hh1.symm hvh;rw[hCan h u hd (nn.mp hn) h164] at heq;rw[heq,←hu] at hm
    X hnr $(rw[rpl (vTD h u hl hd (nn.mp hn)) hm hv])
theorem sC:sub.CyclesAtMost 309:=λpk m v n c h=>$(have:=(exFull pk m v n).2.1 c h;Z)
end _H
end OtsRiscvHint309
end
open OtsRiscvHint309 in
theorem upper_riscv_hint_309 :
    ∃ S : OptimalOTS.RiscvHint.Submission,
      S.Certificate 309 ∧ S.image.byteSize < 1048576 :=
  ⟨_H.sub,⟨hintedScheme_admissible,hintedScheme_secure,P.img_valid,_H.sE,_H.sF,_H.sS,_H.sC⟩,P.img_sz⟩
