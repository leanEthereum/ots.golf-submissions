import Submissions.UpperRiscvHint.Record

/-!
# Key generation as a uniform record

`keygen_le`: running key generation from the empty cache is dominated by drawing a uniform
record `ξ` and a uniform answer `ρ` for the public-key hash, and returning the keys of `ξ`
together with the cache `fAll ξ ρ`, up to the event that two chain positions of `ξ` collide.
-/

open OracleSpec OracleComp ENNReal
open scoped BigOperators Classical

noncomputable section

namespace Submissions.UpperRiscvHint

/-! ## Sequential cache updates -/

/-- A cache entry. -/
abbrev Entry := OptimalOTS.Query × V

/-- Add the entries of a list to a cache, in order. -/
def addList (c : Cache) : List Entry → Cache
  | [] => c
  | e :: L => addList (c.cacheQuery e.1 e.2) L

/-- Every entry of the list is fresh when it is added. -/
def FreshL (c : Cache) : List Entry → Prop
  | [] => True
  | e :: L => c e.1 = none ∧ FreshL (c.cacheQuery e.1 e.2) L

theorem addList_append (c : Cache) (L L' : List Entry) :
    addList c (L ++ L') = addList (addList c L) L' := by
  induction L generalizing c with
  | nil => rfl
  | cons e L ih => exact ih _

theorem freshL_append (c : Cache) (L L' : List Entry) :
    FreshL c (L ++ L') ↔ FreshL c L ∧ FreshL (addList c L) L' := by
  induction L generalizing c with
  | nil => simp [FreshL, addList]
  | cons e L ih => simp only [List.cons_append, FreshL, addList, ih, and_assoc]

theorem addList_of_forall_ne (c : Cache) (L : List Entry) (q : OptimalOTS.Query)
    (h : ∀ e ∈ L, e.1 ≠ q) : addList c L q = c q := by
  induction L generalizing c with
  | nil => rfl
  | cons e L ih =>
      rw [addList, ih _ fun e' he' => h e' (List.mem_cons_of_mem _ he'),
        QueryCache.cacheQuery_of_ne _ _ (h e (by simp)).symm]

theorem addList_of_mem (c : Cache) (L : List Entry) (hnd : (L.map Prod.fst).Nodup)
    {q : OptimalOTS.Query} {v : V} (h : (q, v) ∈ L) : addList c L q = some v := by
  induction L generalizing c with
  | nil => simp at h
  | cons e L ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [addList]
      rcases List.mem_cons.mp h with h' | h'
      · subst h'
        rw [addList_of_forall_ne _ _ _ fun e' he' hq => hnd.1 (List.mem_map.mpr ⟨e', he', hq⟩)]
        exact QueryCache.cacheQuery_self _ _ _
      · exact ih _ hnd.2 h'

theorem freshL_of_nodup (c : Cache) (L : List Entry) (hnd : (L.map Prod.fst).Nodup)
    (hc : ∀ e ∈ L, c e.1 = none) : FreshL c L := by
  induction L generalizing c with
  | nil => trivial
  | cons e L ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      refine ⟨hc e (by simp), ih _ hnd.2 fun e' he' => ?_⟩
      have hne : e'.1 ≠ e.1 := fun hq => hnd.1 (List.mem_map.mpr ⟨e', he', hq⟩)
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hc e' (List.mem_cons_of_mem _ he')

/-! ## Averages over tuples -/

theorem avg_congr {T : Type} [Fintype T] {G G' : T → ℝ≥0∞} (h : ∀ t, G t = G' t) :
    avg T G = avg T G' :=
  congrArg (avg T) (funext h)

/-- A tuple as its head and tail. -/
def consEquiv (n : ℕ) (T : Type) : T × (Fin n → T) ≃ (Fin (n + 1) → T) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := Fin.cons_self_tail f

theorem avg_cons {n : ℕ} {T : Type} [Fintype T] (F : (Fin (n + 1) → T) → ℝ≥0∞) :
    avg (Fin (n + 1) → T) F = avg T (fun a => avg (Fin n → T) (fun g => F (Fin.cons a g))) := by
  have h := avg_equiv (consEquiv n T) F
  rw [avg_prod] at h
  exact h.symm

theorem avg_fin0 {T : Type} [Fintype T] (F : (Fin 0 → T) → ℝ≥0∞) :
    avg (Fin 0 → T) F = F Fin.elim0 := by
  have h : F = fun _ => F Fin.elim0 := funext fun g => congrArg F (Subsingleton.elim _ _)
  calc avg (Fin 0 → T) F = avg (Fin 0 → T) (fun _ => F Fin.elim0) := congrArg _ h
    _ = F Fin.elim0 := avg_const _

/-- Truncating a uniform tuple of answers gives a uniform tuple of words. -/
theorem avg_truncFun : ∀ (n : ℕ) (F : (Fin n → BitVec wordBits) → ℝ≥0∞),
    avg (Fin n → V) (fun s => F (fun i => (s i).truncate wordBits)) =
      avg (Fin n → BitVec wordBits) F
  | 0, F => by
      rw [avg_fin0, avg_fin0]
      exact congrArg F (funext fun i => i.elim0)
  | n + 1, F => by
      calc avg (Fin (n + 1) → V) (fun s => F (fun i => (s i).truncate wordBits))
          = avg V (fun a => avg (Fin n → V) (fun g =>
              F (fun i => ((Fin.cons a g : Fin (n + 1) → V) i).truncate wordBits))) := avg_cons _
        _ = avg V (fun a => avg (Fin n → V) (fun g =>
              F (Fin.cons (a.truncate wordBits) (fun i => (g i).truncate wordBits)))) := by
            refine avg_congr fun a => avg_congr fun g => congrArg F (funext fun i => ?_)
            refine Fin.cases ?_ (fun _ => ?_) i <;> simp
        _ = avg V (fun a => avg (Fin n → BitVec wordBits) (fun g =>
              F (Fin.cons (a.truncate wordBits) g))) := by
            exact avg_congr fun a => avg_truncFun n (fun g => F (Fin.cons (a.truncate wordBits) g))
        _ = avg (BitVec wordBits) (fun a => avg (Fin n → BitVec wordBits) (fun g =>
              F (Fin.cons a g))) :=
            avg_trunc_word (fun a => avg (Fin n → BitVec wordBits) (fun g => F (Fin.cons a g)))
        _ = avg (Fin (n + 1) → BitVec wordBits) F := (avg_cons F).symm

/-! ## One chain -/

/-- Position `j` of the chain from `v` with answers `g`. -/
def posn {k : ℕ} (v : BitVec wordBits) (g : Fin (k + 1) → V) (j : Fin (k + 1)) : BitVec wordBits :=
  Fin.cases v (fun j' => (g j'.castSucc).truncate wordBits) j

/-- The entries a chain of `k + 1` hashes writes. -/
def chainL (k : ℕ) (v : BitVec wordBits) (g : Fin (k + 1) → V) : List Entry :=
  (List.finRange (k + 1)).map fun j => (⟨wordBits, posn v g j⟩, g j)

theorem posn_succ {k : ℕ} (v : BitVec wordBits) (g : Fin (k + 2) → V) (j : Fin (k + 1)) :
    posn v g j.succ = posn ((g 0).truncate wordBits) (Fin.tail g) j := by
  unfold posn
  rw [Fin.cases_succ]
  refine Fin.cases ?_ (fun j' => ?_) j
  · rfl
  · rw [Fin.cases_succ]
    rfl

theorem chainL_zero (v : BitVec wordBits) (g : Fin 1 → V) :
    chainL 0 v g = [(⟨wordBits, v⟩, g 0)] := rfl

theorem chainL_succ (k : ℕ) (v : BitVec wordBits) (g : Fin (k + 2) → V) :
    chainL (k + 1) v g =
      (⟨wordBits, v⟩, g 0) :: chainL k ((g 0).truncate wordBits) (Fin.tail g) := by
  unfold chainL
  rw [List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show (_, g j.succ) = (_, Fin.tail g j)
  rw [posn_succ]
  rfl

theorem Erun_chainFinish_le {α : Type} (G : α × Cache → ℝ≥0∞) (hG : ∀ z, G z ≤ 1) :
    ∀ (k : ℕ) (v : BitVec wordBits) (K : V → OracleComp OptimalOTS.Spec α) (c : Cache),
      Erun (chainFinish k v >>= K) c G ≤
        avg (Fin (k + 1) → V) (fun g => if FreshL c (chainL k v g) then
          Erun (K (g (Fin.last k))) (addList c (chainL k v g)) G else 1)
  | 0, v, K, c => by
      refine (Erun_hash_le v K c G hG).trans (le_of_eq ?_)
      have h := avg_coord (ι := Fin 1) (T := V) 0 (fun a =>
        if c ⟨wordBits, v⟩ = none then Erun (K a) (c.cacheQuery ⟨wordBits, v⟩ a) G else 1)
      rw [← h]
      refine avg_congr fun g => ?_
      simp [chainL_zero, FreshL, addList]
  | k + 1, v, K, c => by
      have hstep : chainFinish (k + 1) v >>= K =
          OptimalOTS.hash v >>= fun a => chainFinish k (a.truncate wordBits) >>= K := by
        show (OptimalOTS.hash v >>= fun h => chainFinish k (h.truncate wordBits)) >>= K = _
        rw [bind_assoc]
      rw [hstep, avg_cons]
      refine (Erun_hash_le v _ c G hG).trans (avg_mono fun a => ?_)
      by_cases hc : c ⟨wordBits, v⟩ = none
      · rw [if_pos hc]
        refine (Erun_chainFinish_le G hG k (a.truncate wordBits) K
          (c.cacheQuery ⟨wordBits, v⟩ a)).trans (avg_mono fun g => ?_)
        have hlast : (Fin.cons a g : Fin (k + 2) → V) (Fin.last (k + 1)) = g (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        simp only [chainL_succ, FreshL, addList, Fin.cons_zero, Fin.tail_cons, hc, true_and, hlast]
        exact le_rfl
      · rw [if_neg hc]
        have hnf : ∀ g : Fin (k + 1) → V, ¬ FreshL c (chainL (k + 1) v (Fin.cons a g)) := by
          intro g hF
          rw [chainL_succ] at hF
          exact hc hF.1
        simp only [hnf, if_false]
        rw [avg_const]

/-! ## All chains -/

/-- The entries the chains from the seeds `sk` write, with answers `g`. -/
def allL (n : ℕ) (sk : Fin n → BitVec wordBits) (g : Fin n → Fin 16 → V) : List Entry :=
  (List.finRange n).flatMap fun i => chainL 15 (sk i) (g i)

theorem allL_succ (n : ℕ) (sk : Fin (n + 1) → BitVec wordBits) (g : Fin (n + 1) → Fin 16 → V) :
    allL (n + 1) sk g =
      chainL 15 (sk 0) (g 0) ++ allL n (fun i => sk i.succ) (fun i => g i.succ) := by
  unfold allL
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

theorem cons_comp_last {n : ℕ} (g0 : Fin 16 → V) (g' : Fin n → Fin 16 → V) :
    (fun i => (Fin.cons g0 g' : Fin (n + 1) → Fin 16 → V) i (Fin.last 15)) =
      Fin.cons (g0 (Fin.last 15)) (fun i => g' i (Fin.last 15)) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i <;> simp

theorem Erun_allChains_le {α : Type} (G : α × Cache → ℝ≥0∞) (hG : ∀ z, G z ≤ 1) :
    ∀ (n : ℕ) (sk : Fin n → BitVec wordBits) (K : (Fin n → V) → OracleComp OptimalOTS.Spec α)
      (c : Cache),
      Erun (evalFin (fun i => chainFinish 15 (sk i)) >>= K) c G ≤
        avg (Fin n → Fin 16 → V) (fun g => if FreshL c (allL n sk g) then
          Erun (K (fun i => g i (Fin.last 15))) (addList c (allL n sk g)) G else 1)
  | 0, sk, K, c => by
      rw [avg_fin0]
      have h0 : (fun i : Fin 0 => (Fin.elim0 : Fin 0 → Fin 16 → V) i (Fin.last 15)) = Fin.elim0 :=
        funext fun i => i.elim0
      have hL : allL 0 sk Fin.elim0 = [] := rfl
      rw [hL, h0]
      simp only [evalFin, pure_bind, FreshL, addList]
      exact le_of_eq (if_pos trivial).symm
  | n + 1, sk, K, c => by
      have hstep : evalFin (fun i : Fin (n + 1) => chainFinish 15 (sk i)) >>= K =
          chainFinish 15 (sk 0) >>= fun x =>
            evalFin (fun i : Fin n => chainFinish 15 (sk i.succ)) >>= fun xs =>
              K (Fin.cons x xs) := by
        simp only [evalFin, bind_assoc, pure_bind]
      rw [hstep, avg_cons]
      refine (Erun_chainFinish_le G hG 15 (sk 0) _ c).trans (avg_mono fun g0 => ?_)
      by_cases hF : FreshL c (chainL 15 (sk 0) g0)
      · rw [if_pos hF]
        refine (Erun_allChains_le G hG n (fun i => sk i.succ)
          (fun xs => K (Fin.cons (g0 (Fin.last 15)) xs)) _).trans (avg_mono fun g' => ?_)
        rw [allL_succ, freshL_append, addList_append, cons_comp_last]
        simp only [Fin.cons_zero, Fin.cons_succ, hF, true_and]
        exact le_rfl
      · rw [if_neg hF]
        have hnf : ∀ g' : Fin n → Fin 16 → V, ¬ FreshL c (allL (n + 1) sk (Fin.cons g0 g')) := by
          intro g' hF'
          rw [allL_succ, freshL_append] at hF'
          exact hF (by simpa using hF'.1)
        simp only [hnf, if_false]
        rw [avg_const]

/-! ## The seeds -/

theorem Erun_seeds {α : Type} (G : α × Cache → ℝ≥0∞) :
    ∀ (n : ℕ) (K : (Fin n → BitVec wordBits) → OracleComp OptimalOTS.Spec α) (c : Cache),
      Erun (evalFin (fun _ : Fin n => OptimalOTS.sampleBits wordBits) >>= K) c G =
        avg (Fin n → BitVec wordBits) (fun s => Erun (K s) c G)
  | 0, K, c => by
      rw [avg_fin0]
      simp only [evalFin, pure_bind]
  | n + 1, K, c => by
      have hstep : evalFin (fun _ : Fin (n + 1) => OptimalOTS.sampleBits wordBits) >>= K =
          OptimalOTS.sampleBits wordBits >>= fun x =>
            evalFin (fun _ : Fin n => OptimalOTS.sampleBits wordBits) >>= fun xs =>
              K (Fin.cons x xs) := by
        simp only [evalFin, bind_assoc, pure_bind]
      rw [hstep, Erun_sampleBits_bind, avg_cons]
      exact avg_congr fun x => Erun_seeds G n _ c

/-! ## Records from seeds and answers -/

/-- The record with seeds `s` and chain answers `g`. -/
def recOf (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V) : Rec := fun p =>
  Fin.cases (s p.1) (fun j => g p.1 j) p.2

def recEquiv : (Fin numChains → V) × (Fin numChains → Fin 16 → V) ≃ Rec where
  toFun p := recOf p.1 p.2
  invFun ξ := (fun i => ξ (i, 0), fun i j => ξ (i, j.succ))
  left_inv p := by
    refine Prod.ext (funext fun i => rfl) (funext fun i => funext fun j => ?_)
    simp [recOf]
  right_inv ξ := by
    funext p
    obtain ⟨i, j⟩ := p
    refine Fin.cases ?_ (fun j' => ?_) j <;> simp [recOf]

theorem lv_succ {j : ℕ} (hj : j < 16) : lv (j + 1) = Fin.succ ⟨j, hj⟩ :=
  Fin.ext (by simp [lv, Nat.mod_eq_of_lt (show j + 1 < 17 by omega)])

theorem Xn_recOf_zero (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V)
    (i : Fin numChains) : Xn (recOf s g) i 0 = (s i).truncate wordBits := rfl

theorem An_recOf (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V)
    (i : Fin numChains) {j : ℕ} (hj : j < 16) : An (recOf s g) i j = g i ⟨j, hj⟩ := by
  unfold An recOf
  simp only [lv_succ hj, Fin.cases_succ]

theorem Xn_recOf_succ (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V)
    (i : Fin numChains) {j : ℕ} (hj : j < 16) :
    Xn (recOf s g) i (j + 1) = (g i ⟨j, hj⟩).truncate wordBits := by
  rw [Xn_succ, An_recOf s g i hj]

theorem posn_recOf (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V)
    (i : Fin numChains) (j : Fin 16) :
    posn ((s i).truncate wordBits) (g i) j = Xn (recOf s g) i j.val := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · rfl
  · unfold posn
    simp only [Fin.cases_succ, Fin.val_succ]
    rw [Xn_recOf_succ s g i (show j'.val < 16 by omega)]
    rfl

/-- The entries of a record's chains, in the order key generation writes them. -/
def recL (ξ : Rec) : List Entry :=
  (List.finRange numChains).flatMap fun i =>
    (List.finRange 16).map fun j : Fin 16 => (⟨wordBits, Xn ξ i j.val⟩, An ξ i j.val)

theorem allL_recOf (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V) :
    allL numChains (fun i => (s i).truncate wordBits) g = recL (recOf s g) := by
  unfold allL recL chainL
  congr 1

theorem mem_recL {ξ : Rec} {e : Entry} :
    e ∈ recL ξ ↔ ∃ (i : Fin numChains) (j : Fin 16), e = (⟨wordBits, Xn ξ i j.val⟩, An ξ i j.val) := by
  unfold recL
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩

theorem recL_nodup {ξ : Rec} (h : NC ξ) : ((recL ξ).map Prod.fst).Nodup := by
  unfold recL
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · rw [List.map_map]
    refine (List.nodup_finRange 16).map fun j j' hjj => ?_
    have h1 : Xn ξ i j.val = Xn ξ i j'.val := qmk_inj hjj
    exact Fin.ext (h.eq (by omega) (by omega) h1).2
  · refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_finRange numChains)
    intro q hq hq'
    simp only [List.mem_map, List.mem_finRange, true_and] at hq hq'
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hq
    obtain ⟨_, ⟨j', rfl⟩, hj'⟩ := hq'
    have h1 : Xn ξ b j'.val = Xn ξ a j.val := qmk_inj hj'
    exact hab (h.eq (by omega) (by omega) h1).1.symm

theorem recL_fresh {ξ : Rec} (h : NC ξ) : FreshL ∅ (recL ξ) :=
  freshL_of_nodup ∅ _ (recL_nodup h) fun _ _ => rfl

theorem recL_pk_none (ξ : Rec) (u : BitVec (numChains * OptimalOTS.hashBits)) :
    addList ∅ (recL ξ) ⟨numChains * OptimalOTS.hashBits, u⟩ = none := by
  rw [addList_of_forall_ne]
  · rfl
  · intro e he
    obtain ⟨i, j, rfl⟩ := mem_recL.mp he
    exact qmk_ne_len word_ne_roots

theorem recL_cache {ξ : Rec} (h : NC ξ) (ρ : V) :
    (addList ∅ (recL ξ)).cacheQuery (pkQuery ξ) ρ = fAll ξ ρ := by
  funext q
  have key : ∀ v, Sall ξ ρ q v → fAll ξ ρ q = some v := fun v hv =>
    cacheOf_eq_some hv fun v' hv' => Sall_fun h hv' hv
  by_cases hq : q = pkQuery ξ
  · subst hq
    rw [QueryCache.cacheQuery_self]
    exact (key ρ (Or.inr ⟨rfl, rfl⟩)).symm
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    by_cases hm : ∃ v, (q, v) ∈ recL ξ
    · obtain ⟨v, hv⟩ := hm
      rw [addList_of_mem ∅ _ (recL_nodup h) hv]
      obtain ⟨i, j, he⟩ := mem_recL.mp hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (key _ (Or.inl ⟨i, j.val, j.isLt, rfl, rfl⟩)).symm
    · rw [addList_of_forall_ne ∅ _ q fun e he heq => hm ⟨e.2, by rw [← heq]; exact he⟩]
      symm
      apply cacheOf_eq_none
      rintro v (⟨i, j, hj, rfl, rfl⟩ | ⟨hq', -⟩)
      · exact hm ⟨_, mem_recL.mpr ⟨i, ⟨j, hj⟩, rfl⟩⟩
      · exact hq hq'

/-! ## Key generation -/

/-- The bound in terms of a record. -/
def kgR (G : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache → ℝ≥0∞)
    (ξ : Rec) : ℝ≥0∞ :=
  avg V (fun ρ => if NC ξ then G ((ρ.truncate OptimalOTS.pkBits, skOf ξ), fAll ξ ρ) else 1)

/-- The bound after the chains, in terms of seeds and answers. -/
def kgQ (G : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache → ℝ≥0∞)
    (sk : Fin numChains → BitVec wordBits) (g : Fin numChains → Fin 16 → V) : ℝ≥0∞ :=
  if FreshL ∅ (allL numChains sk g) then
    avg V (fun ρ =>
      if addList ∅ (allL numChains sk g)
          ⟨numChains * OptimalOTS.hashBits, packRoots (fun i => g i (Fin.last 15))⟩ = none then
        G ((ρ.truncate OptimalOTS.pkBits, sk),
          (addList ∅ (allL numChains sk g)).cacheQuery
            ⟨numChains * OptimalOTS.hashBits, packRoots (fun i => g i (Fin.last 15))⟩ ρ)
      else 1)
  else 1

theorem kgQ_le (G : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache → ℝ≥0∞)
    (hG : ∀ z, G z ≤ 1) (s : Fin numChains → V) (g : Fin numChains → Fin 16 → V) :
    kgQ G (fun i => (s i).truncate wordBits) g ≤ kgR G (recOf s g) := by
  have hroot : (fun i => g i (Fin.last 15)) = rootsOf (recOf s g) :=
    funext fun i => (An_recOf s g i (by norm_num)).symm
  have hsk : (fun i => (s i).truncate wordBits) = skOf (recOf s g) := rfl
  unfold kgQ kgR
  rw [allL_recOf, hroot, hsk]
  by_cases hNC : NC (recOf s g)
  · rw [if_pos (recL_fresh hNC)]
    refine avg_mono fun ρ => ?_
    rw [if_pos (recL_pk_none _ _), if_pos hNC, recL_cache hNC]
  · simp only [if_neg hNC]
    rw [avg_const]
    split_ifs
    · exact avg_le_one fun ρ => hG _
    · exact (avg_const _).le
    · exact le_refl _

/-- Key generation is dominated by a uniform record. -/
theorem keygen_le
    (G : (OptimalOTS.PublicKey × (Fin numChains → BitVec wordBits)) × Cache → ℝ≥0∞)
    (hG : ∀ z, G z ≤ 1) :
    Erun wotsKeygen ∅ G ≤ avg Rec (fun ξ => avg V (fun ρ =>
      if NC ξ then G ((ρ.truncate OptimalOTS.pkBits, skOf ξ), fAll ξ ρ) else 1)) := by
  have h1 : Erun wotsKeygen ∅ G ≤ avg (Fin numChains → BitVec wordBits) (fun sk =>
      avg (Fin numChains → Fin 16 → V) (kgQ G sk)) := by
    have hk : wotsKeygen =
        evalFin (fun _ : Fin numChains => OptimalOTS.sampleBits wordBits) >>= fun sk =>
          evalFin (fun i : Fin numChains => chainFinish 15 (sk i)) >>= fun roots =>
            OptimalOTS.hash (packRoots roots) >>= fun pkHash =>
              pure (pkHash.truncate OptimalOTS.pkBits, sk) := rfl
    rw [hk, Erun_seeds]
    refine avg_mono fun sk => ?_
    refine (Erun_allChains_le G hG numChains sk _ ∅).trans (avg_mono fun g => ?_)
    unfold kgQ
    by_cases hF : FreshL ∅ (allL numChains sk g)
    · rw [if_pos hF, if_pos hF]
      refine (Erun_hash_le _ _ _ G hG).trans (avg_mono fun ρ => ?_)
      exact le_of_eq (by simp only [Erun_pure])
    · rw [if_neg hF, if_neg hF]
  refine h1.trans ?_
  rw [← avg_truncFun numChains (fun sk => avg (Fin numChains → Fin 16 → V) (kgQ G sk))]
  rw [← avg_prod (fun p : (Fin numChains → V) × (Fin numChains → Fin 16 → V) =>
    kgQ G (fun i => (p.1 i).truncate wordBits) p.2)]
  have h2 : avg ((Fin numChains → V) × (Fin numChains → Fin 16 → V))
        (fun p => kgQ G (fun i => (p.1 i).truncate wordBits) p.2) ≤
      avg ((Fin numChains → V) × (Fin numChains → Fin 16 → V)) (fun p => kgR G (recEquiv p)) :=
    avg_mono fun p => kgQ_le G hG p.1 p.2
  exact h2.trans (le_of_eq (avg_equiv recEquiv (kgR G)))

end Submissions.UpperRiscvHint
