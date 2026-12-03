import Submissions.UpperCompressions.HashH1Rank
import Submissions.UpperCompressions.HashH1Dag
import Submissions.UpperCompressions.LongChain91Geometry

open OracleSpec OracleComp ENNReal
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

open OptimalOTS.Dag
open Name

/-! ## The visited set of a cut -/

/-- Nodes visited when reconstructing from `cutOf c`, by name. -/
def VisN (c : Choice) : Name → Prop
  | .src b k => k ∈ neededC (c b).1 ∧ ((c b).2 k).val = 0
  | .ci b k t => k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val
  | .ch b k t => k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val
  | .cv b k t => k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val + 1
  | .hc b j => j ∈ (c b).1
  | .hh b j => j ∈ (c b).1
  | .hv b j => j ∈ neededH (c b).1
  | .rc => True
  | .rh => True

theorem cv_eq_chainNode (b : Fin 1) (k : Fin 42) (t : Fin 24) :
    Name.cv b k t = chainNode b k t.succ := by
  simp [chainNode]

theorem src_eq_chainNode (b : Fin 1) (k : Fin 42) :
    Name.src b k = chainNode b k 0 := by
  simp [chainNode]

theorem visN_chainNode (c : Choice) (b : Fin 1) (k : Fin 42) (p : Fin 25) :
    VisN c (chainNode b k p) ↔ k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ p.val := by
  unfold chainNode
  split_ifs with hp
  · simp only [VisN, hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  · simp only [VisN]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem visN_kid_name (c : Choice) (b : Fin 1) (x : Kid) :
    VisN c (x.name b) ↔ Needed (c b).1 x := by
  cases x with
  | c k =>
      simp only [Kid.name, VisN, mem_neededC]
      have := ((c b).2 k).isLt
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        have h17 : ((23 : Fin 24) : ℕ) = 23 := rfl
        omega
  | h j => simp [Kid.name, VisN]

theorem not_mem_cutOf_of_len {c : Choice} {n : Name} (h : n.len ≠ 129) : n ∉ cutOf c :=
  fun hn => h (cutOf_values c n hn)

theorem cv_mem_cutOf (c : Choice) (b : Fin 1) (k : Fin 42) (t : Fin 24) :
    Name.cv b k t ∈ cutOf c ↔ k ∈ neededC (c b).1 ∧ ((c b).2 k).val = t.val + 1 := by
  rw [cv_eq_chainNode, chainNode_mem_cutOf, Fin.ext_iff, Fin.val_succ]

theorem prev_succ (b : Fin 1) (k : Fin 42) (t : Fin 24) (ht : t.val < 23) :
    prev b k ⟨t.val + 1, by omega⟩ = Name.cv b k t := by
  simp [prev]

theorem visN_closed (c : Choice) (w v : Name) (hw : VisN c w) (hwA : w ∉ cutOf c)
    (hv : v ∈ parents w) : VisN c v := by
  cases w with
  | src b k => simp [parents] at hv
  | ci b k t =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      rw [prev_eq_chainNode, visN_chainNode]
      exact hw
  | ch b k t =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      exact hw
  | cv b k t =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      rw [cv_mem_cutOf] at hwA
      refine ⟨hw.1, ?_⟩
      have := hw.2
      have hne : ¬ ((c b).2 k).val = t.val + 1 := fun h => hwA ⟨hw.1, h⟩
      omega
  | hc b j =>
      obtain ⟨i, rfl⟩ := (mem_parents_hc v b j).1 hv
      exact (visN_kid_name c b _).2 (needed_kid hw i)
  | hh b j =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      exact hw
  | hv b j =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      rw [hv_mem_cutOf] at hwA
      by_contra hj
      exact hwA ⟨hw, hj⟩
  | rc =>
      obtain ⟨r, rfl⟩ := (mem_parents_rc v).1 hv
      exact top_mem_neededH _ _
  | rh =>
      rw [parents, Finset.mem_singleton] at hv
      subst hv
      trivial

theorem visN_supported (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) (v : Name)
    (hv : VisN c v) (hr : v ≠ .rh) : ∃ w, VisN c w ∧ w ∉ cutOf c ∧ v ∈ parents w := by
  cases v with
  | src b k =>
      have h2 := hv.2
      refine ⟨.ci b k 0, ⟨hv.1, show _ ≤ (0 : ℕ) by omega⟩,
        not_mem_cutOf_of_len (by simp [Name.len]), ?_⟩
      simp [parents, prev]
  | ci b k t =>
      exact ⟨.ch b k t, hv, not_mem_cutOf_of_len (by simp [Name.len]),
        Finset.mem_singleton_self _⟩
  | ch b k t =>
      refine ⟨.cv b k t, ⟨hv.1, by have := hv.2; omega⟩, ?_, Finset.mem_singleton_self _⟩
      rw [cv_mem_cutOf]
      have := hv.2
      omega
  | cv b k t =>
      by_cases ht : t.val = 23
      · have hn := (mem_neededC _ _).1 hv.1
        rcases hn with ⟨s, h⟩ | ⟨e, he, i, hi⟩
        · cases h
        · refine ⟨.hc b e, he, not_mem_cutOf_of_len (hc_len_ne b e), ?_⟩
          rw [mem_parents_hc]
          refine ⟨i, ?_⟩
          rw [hi]
          simp only [Kid.name]
          congr 1
          exact Fin.ext (by simp [ht])
      · refine ⟨.ci b k ⟨t.val + 1, by omega⟩, ⟨hv.1, hv.2⟩,
          not_mem_cutOf_of_len (by simp [Name.len]), ?_⟩
        rw [parents, Finset.mem_singleton, prev_succ b k t (by omega)]
  | hc b j =>
      exact ⟨.hh b j, hv, not_mem_cutOf_of_len (by simp [Name.len]),
        Finset.mem_singleton_self _⟩
  | hh b j =>
      refine ⟨.hv b j, hvalid b hv, ?_, Finset.mem_singleton_self _⟩
      rw [hv_mem_cutOf]
      exact fun h => h.2 hv
  | hv b j =>
      rcases (mem_neededH _ _).1 hv with ⟨s, h⟩ | ⟨e, he, i, hi⟩
      · cases h
        exact ⟨.rc, trivial, not_mem_cutOf_of_len (by simp [Name.len]),
          (mem_parents_rc _).2 ⟨⟨3 * b.val + s.val, by omega⟩, rootIn_mk b s⟩⟩
      · refine ⟨.hc b e, he, not_mem_cutOf_of_len (hc_len_ne b e), ?_⟩
        rw [mem_parents_hc]
        exact ⟨i, by rw [hi]; rfl⟩
  | rc =>
      exact ⟨.rh, trivial, not_mem_cutOf_of_len (by simp [Name.len]),
        Finset.mem_singleton_self _⟩
  | rh => exact absurd rfl hr

/-- Exact visited set of a cut with valid block shapes. -/
theorem visited_cutOf_iff (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) (n : Name) :
    graph.Visited (fins (cutOf c)) n.fin ↔ VisN c n := by
  have key := visited_iff_of_closed graph (fins (cutOf c))
    (fun v => VisN c (Name.ofFin v)) ?_ ?_ ?_ n.fin
  · simpa only [Name.ofFin_fin] using key
  · show VisN c (Name.ofFin Name.rh.fin)
    rw [Name.ofFin_fin]
    trivial
  · intro w v hw hwA hvw
    obtain ⟨w', rfl⟩ : ∃ w' : Name, w'.fin = w := ⟨_, Name.fin_ofFin w⟩
    obtain ⟨v', rfl⟩ : ∃ v' : Name, v'.fin = v := ⟨_, Name.fin_ofFin v⟩
    simp only [Name.ofFin_fin] at hw ⊢
    exact visN_closed c w' v' hw ((mem_fins_fin _ _).not.1 hwA)
      ((mem_graph_parents_iff v' w').1 hvw)
  · intro v hv hr
    obtain ⟨v', rfl⟩ : ∃ v' : Name, v'.fin = v := ⟨_, Name.fin_ofFin v⟩
    simp only [Name.ofFin_fin] at hv
    have hr' : v' ≠ .rh := fun h => hr (by subst h; rfl)
    obtain ⟨w, hw, hwA, hvw⟩ := visN_supported c hvalid v' hv hr'
    exact ⟨w.fin, by simpa only [Name.ofFin_fin] using hw,
      (mem_fins_fin _ _).not.2 hwA, (mem_graph_parents_iff v' w).2 hvw⟩

/-! ## Evaluated nodes and cost -/

theorem evaluated_cutOf_iff (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) (n : Name) :
    Evaluated (cutOf c) n ↔ VisN c n ∧ n ∉ cutOf c := by
  rw [Evaluated, nameEmbedding_apply, visited_cutOf_iff c hvalid]

theorem evaluated_hh_iff (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1)
    (b : Fin 1) (j : Fin 377) : Evaluated (cutOf c) (.hh b j) ↔ j ∈ (c b).1 := by
  rw [evaluated_cutOf_iff c hvalid]
  exact ⟨fun h => h.1, fun h => ⟨h, not_mem_cutOf_of_len (by simp [Name.len])⟩⟩

theorem evaluated_ch_iff (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1)
    (b : Fin 1) (k : Fin 42) (t : Fin 24) : Evaluated (cutOf c) (.ch b k t) ↔
      k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val := by
  rw [evaluated_cutOf_iff c hvalid]
  exact ⟨fun h => h.1, fun h => ⟨h, not_mem_cutOf_of_len (by simp [Name.len])⟩⟩

theorem evaluated_rh (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) :
    Evaluated (cutOf c) .rh :=
  (evaluated_cutOf_iff c hvalid _).2 ⟨trivial, not_mem_cutOf_of_len (by simp [Name.len])⟩

/-- The compression charge of each evaluated node. -/
def charge (c : Choice) : Name → ℕ
  | .ch b k t => if k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val then 1 else 0
  | .hh b j => if j ∈ (c b).1 then 1 else 0
  | .rh => 1
  | _ => 0

theorem evaluated_cost_eq_charge (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1)
    (n : Name) : (if Evaluated (cutOf c) n then n.cost else 0) = charge c n := by
  cases n with
  | ch b k t => simp only [evaluated_ch_iff c hvalid, charge, Name.cost.eq_def]
  | hh b j => simp only [evaluated_hh_iff c hvalid, charge, Name.cost.eq_def]
  | rh => simp [evaluated_rh c hvalid, charge, Name.cost.eq_def]
  | src _ _ | ci _ _ _ | cv _ _ _ | hc _ _ | hv _ _ | rc => simp [charge, Name.cost.eq_def]

/-! Splitting sums over `Name` by constructor. -/

abbrev NameSum :=
  (Fin 1 × Fin 42) ⊕ (Fin 1 × Fin 42 × Fin 24) ⊕ (Fin 1 × Fin 42 × Fin 24) ⊕
    (Fin 1 × Fin 42 × Fin 24) ⊕ (Fin 1 × Fin 377) ⊕ (Fin 1 × Fin 377) ⊕
      (Fin 1 × Fin 377) ⊕ Unit ⊕ Unit

def Name.ofSum : NameSum → Name
  | .inl (b, k) => .src b k
  | .inr (.inl (b, k, t)) => .ci b k t
  | .inr (.inr (.inl (b, k, t))) => .ch b k t
  | .inr (.inr (.inr (.inl (b, k, t)))) => .cv b k t
  | .inr (.inr (.inr (.inr (.inl (b, j))))) => .hc b j
  | .inr (.inr (.inr (.inr (.inr (.inl (b, j)))))) => .hh b j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, j))))))) => .hv b j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .rc
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .rh

def Name.toSum : Name → NameSum
  | .src b k => .inl (b, k)
  | .ci b k t => .inr (.inl (b, k, t))
  | .ch b k t => .inr (.inr (.inl (b, k, t)))
  | .cv b k t => .inr (.inr (.inr (.inl (b, k, t))))
  | .hc b j => .inr (.inr (.inr (.inr (.inl (b, j)))))
  | .hh b j => .inr (.inr (.inr (.inr (.inr (.inl (b, j))))))
  | .hv b j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, j)))))))
  | .rc => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .rh => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))

def Name.sumEquiv : Name ≃ NameSum where
  toFun := Name.toSum
  invFun := Name.ofSum
  left_inv n := by cases n <;> rfl
  right_inv s := by
    rcases s with ⟨b, k⟩ | ⟨b, k, t⟩ | ⟨b, k, t⟩ | ⟨b, k, t⟩ | ⟨b, j⟩ | ⟨b, j⟩ | ⟨b, j⟩ |
      ⟨⟩ | ⟨⟩ <;> rfl

theorem sum_names {M : Type} [AddCommMonoid M] (f : Name → M) :
    ∑ n, f n =
      (∑ b, ∑ k, f (.src b k)) + (∑ b, ∑ k, ∑ t, f (.ci b k t)) +
      (∑ b, ∑ k, ∑ t, f (.ch b k t)) + (∑ b, ∑ k, ∑ t, f (.cv b k t)) +
      (∑ b, ∑ j, f (.hc b j)) + (∑ b, ∑ j, f (.hh b j)) + (∑ b, ∑ j, f (.hv b j)) +
      f .rc + f .rh := by
  rw [← Fintype.sum_equiv Name.sumEquiv.symm (fun s => f (Name.ofSum s)) f
    (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Name.ofSum, add_assoc]

theorem sum_fin18_ge (v : ℕ) :
    ∑ t : Fin 24, (if v ≤ t.val then 1 else 0) = 24 - v := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if v ≤ t then 1 else 0) 24,
    ← Finset.card_filter]
  have h : (Finset.range 24).filter (fun t => v ≤ t) = Finset.Ico v 24 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h, Nat.card_Ico]

theorem sum_charge (c : Choice) : ∑ n, charge c n = reconstructionCost c := by
  rw [sum_names]
  simp only [charge, Finset.sum_const_zero, zero_add, add_zero]
  have hchain : ∀ b, (∑ k : Fin 42, ∑ t : Fin 24,
      (if k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val then 1 else 0)) =
        localChainCost (c b) := by
    intro b
    have hinner : ∀ k : Fin 42,
        (∑ t : Fin 24,
          (if k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val then 1 else 0)) =
          if k ∈ neededC (c b).1 then 24 - ((c b).2 k).val else 0 := by
      intro k
      by_cases hk : k ∈ neededC (c b).1
      · simp only [hk, true_and, if_true]
        exact sum_fin18_ge _
      · simp [hk]
    simp only [hinner, localChainCost]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hhash : ∀ b, (∑ j : Fin 377, (if j ∈ (c b).1 then 1 else 0)) = (c b).1.card := by
    intro b
    rw [Finset.sum_boole]
    simp
  simp only [hchain, hhash]
  rw [reconstructionCost, choiceCost]
  simp only [localCost, Finset.sum_add_distrib]
  ring

theorem reconstructCost_as_sum (A : Finset Name) :
    graph.reconstructCost (fins A) =
      ∑ n : Name, if Evaluated A n then n.cost else 0 := by
  unfold Graph.reconstructCost
  rw [evaluated_eq_fins]
  refine (Finset.sum_map (evaluatedNames A) nameEmbedding
    graph.nodeCost).trans ?_
  rw [evaluatedNames, Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ => by
    rw [nameEmbedding_apply, graph_nodeCost_fin]

theorem reconstructCost_cutOf_eq (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) :
    graph.reconstructCost (fins (cutOf c)) = reconstructionCost c := by
  rw [reconstructCost_as_sum, ← sum_charge]
  exact Finset.sum_congr rfl fun n _ => evaluated_cost_eq_charge c hvalid n

theorem reconstructCost_supported {c : Choice} (hc : c ∈ supportedChoices) :
    graph.reconstructCost (fins (cutOf c)) = 83 :=
  (reconstructCost_cutOf_eq c (shapeValid_of_supported hc)).trans (reconstructionCost_eq hc)

/-! ## Disclosure size -/

theorem revealBits_fins (A : Finset Name) :
    graph.revealBits (fins A) = ∑ n ∈ A, n.len := by
  unfold Graph.revealBits
  refine (Finset.sum_map A nameEmbedding graph.len).trans ?_
  exact Finset.sum_congr rfl fun n _ => by
    rw [nameEmbedding_apply, graph_len_fin]

theorem revealBits_cutOf (c : Choice) :
    graph.revealBits (fins (cutOf c)) = 129 * choiceWords c := by
  rw [revealBits_fins, Finset.sum_congr rfl (cutOf_values c), Finset.sum_const,
    smul_eq_mul, card_cutOf, mul_comm]

/-! ## Codec injectivity -/

theorem cutOf_injOn : Set.InjOn cutOf (supportedChoices : Set Choice) := by
  intro c hc d hd hcut
  have hvc := shapeValid_of_supported hc
  have hvd := shapeValid_of_supported hd
  have hE : ∀ b, (c b).1 = (d b).1 := by
    intro b
    ext j
    rw [← evaluated_hh_iff c hvc, ← evaluated_hh_iff d hvd, hcut]
  funext b
  refine Prod.ext (hE b) (funext fun k => ?_)
  by_cases hk : k ∈ neededC (c b).1
  · have hm : chainNode b k ((c b).2 k) ∈ cutOf d := by
      rw [← hcut]
      exact (chainNode_mem_cutOf c b k _).2 ⟨hk, rfl⟩
    exact ((chainNode_mem_cutOf d b k _).1 hm).2.symm
  · rw [canonical_of_supported hc b k hk,
      canonical_of_supported hd b k (by rwa [← hE b])]

/-! ## Cut families -/

/-- All supported cuts. -/
def fullFamily : Finset (Finset Name) := supportedChoices.image cutOf

theorem card_fullFamily : fullFamily.card = supportedChoices.card :=
  Finset.card_image_of_injOn cutOf_injOn

theorem K91_le_card_fullFamily : K91 ≤ fullFamily.card := by
  rw [card_fullFamily]
  exact K91_le_card_supportedChoices

end OptimalOTS.WeightedConstruction.LongChain91
