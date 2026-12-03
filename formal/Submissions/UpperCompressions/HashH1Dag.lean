import Submissions.UpperCompressions.ProofBundle03
import Submissions.UpperCompressions.HashH1Incidence

/-!
# Concrete DAG for the cost-84 shared-DAG construction

This module turns the names of `LongChain91Geometry` into the `Dag.Graph`
consumed by the generic weighted scheme: one block of forty-two length-24
chains and 377 ternary hashes with shared inputs, under a three-word root
hash.
-/

open OracleSpec OracleComp ENNReal
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

open OptimalOTS.Dag

abbrev N : ℕ := nodeCount

namespace Name

/-- Inverse of the compact topological numbering. -/
def ofFin (v : Fin N) : Name :=
  if hc : v.val < 3066 then
    let k : Fin 42 := ⟨v.val / 73, by omega⟩
    let r := v.val % 73
    if hz : r = 0 then .src 0 k else
      let t : Fin 24 := ⟨(r - 1) / 3, by omega⟩
      if (r-1) % 3 = 0 then .ci 0 k t
      else if (r-1) % 3 = 1 then .ch 0 k t else .cv 0 k t

  else if h₄ : v.val < 4197 then
    let m := v.val - 3066
    let b : Fin 1 := ⟨m / 1131, by omega⟩
    let j : Fin 377 := ⟨m % 1131 / 3, by omega⟩
    if m % 3 = 0 then .hc b j
    else if m % 3 = 1 then .hh b j
    else .hv b j
  else if h₅ : v.val < 4198 then .rc
  else .rh

theorem fin_ofFin_aux (v : Fin N) : (ofFin v).fin = v := by
  have hv : v.val < 4199 := v.isLt
  rw [Fin.ext_iff]
  simp only [ofFin]
  split_ifs <;> simp only [fin, idx] <;> omega

@[simp] theorem ofFin_fin (n : Name) : ofFin n.fin = n :=
  idx_injective (congrArg Fin.val (fin_ofFin_aux n.fin))

@[simp] theorem fin_ofFin (v : Fin N) : (ofFin v).fin = v := fin_ofFin_aux v

def nameEquiv : Name ≃ Fin N where
  toFun := fin
  invFun := ofFin
  left_inv := ofFin_fin
  right_inv := fin_ofFin

/-- The graph inputs of each node. -/
def parents : Name → Finset Name
  | .src _ _ => ∅
  | .ci b k t => {prev b k t}
  | .ch b k t => {.ci b k t}
  | .cv b k t => {.ch b k t}
  | .hc b j => Finset.univ.image fun i : Fin 3 => (kid j i).name b
  | .hh b j => {.hc b j}
  | .hv b j => {.hh b j}
  | .rc => Finset.univ.image rootIn
  | .rh => {.rc}

@[simp] theorem mem_parents_hc (m : Name) (b : Fin 1) (j : Fin 377) :
    m ∈ parents (.hc b j) ↔ ∃ i, (kid j i).name b = m := by
  simp [parents]

@[simp] theorem mem_parents_rc (m : Name) :
    m ∈ parents .rc ↔ ∃ r, rootIn r = m := by
  simp [parents]

theorem kid_name_idx_lt (b : Fin 1) (j : Fin 377) (i : Fin 3) :
    ((kid j i).name b).idx < (Name.hc b j).idx := by
  cases hk : kid j i with
  | c k => simp only [Kid.name, idx]; omega
  | h j' =>
      have := kid_h_lt hk
      simp only [Kid.name, idx]
      omega

theorem idx_lt_of_mem_parents {m n : Name} (h : m ∈ parents n) : m.idx < n.idx := by
  cases n with
  | src b k => simp [parents] at h
  | ci b k t =>
      rw [parents, Finset.mem_singleton] at h
      subst h
      unfold prev
      split_ifs <;> simp only [idx] <;> omega
  | hc b j =>
      obtain ⟨i, rfl⟩ := (mem_parents_hc m b j).1 h
      exact kid_name_idx_lt b j i
  | rc =>
      obtain ⟨r, rfl⟩ := (mem_parents_rc m).1 h
      simp only [rootIn, idx]
      omega
  | ch b k t | cv b k t | hh b j | hv b j | rh =>
      rw [parents, Finset.mem_singleton] at h
      subst h
      simp only [idx]
      omega

theorem fin_lt_fin_of_mem_parents {m n : Name} (h : m ∈ parents n) : m.fin < n.fin :=
  idx_lt_of_mem_parents h

def parentFins (n : Name) : Finset (Fin N) := (parents n).map nameEquiv.toEmbedding

theorem fin_mem_parentFins {m n : Name} (h : m ∈ parents n) : m.fin ∈ parentFins n :=
  Finset.mem_map_of_mem _ h

end Name

open Name

/-! ## Tweaks and deterministic inputs -/

def wireTag : Name → Nat
  | .ch _ k t => k.val * 24 + t.val
  | .hh _ j => 1008 + j.val
  | .rh => 1385
  | n => 1386 + n.idx

def tw (h : Name) : BitVec 16 := BitVec.ofNat 16 (wireTag h)

/-- Convert a raw header to the topological name used by the authentication game. -/
def tagIndex (k : Nat) : Nat :=
  if k < 1008 then 73 * (k / 24) + 2 + 3 * (k % 24)
  else if k < 1385 then 3067 + 3 * (k - 1008)
  else if k = 1385 then 4198 else k - 1386

theorem tagIndex_tw (h : Name) : tagIndex (tw h).toNat = h.idx := by
  revert h
  decide +kernel

def lenF (v : Fin N) : ℕ := (Name.ofFin v).len

@[simp] theorem lenF_fin (n : Name) : lenF n.fin = n.len := by simp [lenF]

/-- Concatenation of 129-bit words; index `0` is the high word and the last
index the low word. -/
def catW : {n : ℕ} → (Fin n → BitVec 129) → BitVec (129 * n)
  | 0, _ => 0
  | _ + 1, a => (a 0 ++ catW fun i => a i.succ).cast (by omega)

def lowWord {w : ℕ} (x : BitVec w) : BitVec 129 := x.setWidth 129
def lowPk {w : ℕ} (x : BitVec w) : BitVec 128 := x.setWidth 128

abbrev Asg := (v : Fin N) → BitVec (lenF v)

/-- Deterministic node functions.  A hash input puts the exclusive kid in the
low slot. -/
def detVal (n : Name) (x : Asg) : BitVec n.len :=
  match n with
  | Name.ci b k t => tw (Name.ch b k t) ++ lowWord (x (prev b k t).fin)
  | Name.cv b k t => lowWord (x (Name.ch b k t).fin)
  | Name.hc b j => tw (Name.hh b j) ++ catW fun i => lowWord (x ((kid j i).name b).fin)
  | Name.hv b j => lowWord (x (Name.hh b j).fin)
  | Name.rc => tw Name.rh ++ ((0 : BitVec 1) ++ catW fun r => lowWord (x (rootIn r).fin))
  | _ => 0

theorem eq_fin_of_ofFin_eq {v : Fin N} {n : Name} (h : Name.ofFin v = n) : v = n.fin := by
  rw [← h, Name.fin_ofFin]

theorem hash_parent_lt {v : Fin N} {n m : Name} (h : Name.ofFin v = n)
    (hm : m ∈ parents n) : m.fin < v := by
  rw [eq_fin_of_ofFin_eq h]
  exact Name.fin_lt_fin_of_mem_parents hm

theorem det_parents_lt {v : Fin N} {n : Name} (h : Name.ofFin v = n) :
    ∀ w ∈ Name.parentFins n, w < v := by
  intro w hw
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hw
  exact hash_parent_lt h hm

theorem detVal_local (n : Name) (x y : Asg)
    (hxy : ∀ w ∈ Name.parentFins n, x w = y w) :
    detVal n x = detVal n y := by
  have hp : ∀ m, m ∈ parents n → x m.fin = y m.fin :=
    fun m hm => hxy _ (Name.fin_mem_parentFins hm)
  cases n with
  | ci b k t =>
      show tw (Name.ch b k t) ++ lowWord (x (prev b k t).fin) =
        tw (Name.ch b k t) ++ lowWord (y (prev b k t).fin)
      rw [hp _ (Finset.mem_singleton_self _)]
  | cv b k t =>
      show lowWord (x (Name.ch b k t).fin) = lowWord (y (Name.ch b k t).fin)
      rw [hp _ (Finset.mem_singleton_self _)]
  | hc b j =>
      show tw (Name.hh b j) ++ catW (fun i => lowWord (x ((kid j i).name b).fin)) =
        tw (Name.hh b j) ++ catW (fun i => lowWord (y ((kid j i).name b).fin))
      have he : (fun i => lowWord (x ((kid j i).name b).fin)) =
          fun i => lowWord (y ((kid j i).name b).fin) := by
        funext i
        rw [hp _ ((mem_parents_hc _ b j).2 ⟨i, rfl⟩)]
      rw [he]
  | hv b j =>
      show lowWord (x (Name.hh b j).fin) = lowWord (y (Name.hh b j).fin)
      rw [hp _ (Finset.mem_singleton_self _)]
  | rc =>
      show tw Name.rh ++ ((0 : BitVec 1) ++ catW (fun r => lowWord (x (rootIn r).fin))) =
        tw Name.rh ++ ((0 : BitVec 1) ++ catW (fun r => lowWord (y (rootIn r).fin)))
      have he : (fun r => lowWord (x (rootIn r).fin)) =
          fun r => lowWord (y (rootIn r).fin) := by
        funext r
        rw [hp _ ((mem_parents_rc _).2 ⟨r, rfl⟩)]
      rw [he]
  | src _ _ | ch _ _ _ | hh _ _ | rh => rfl

/-! ## `Dag.Graph` instance -/

def kindOf (v : Fin N) : (n : Name) → Name.ofFin v = n → NodeKind N lenF v
  | Name.src _ _, _ => .source
  | Name.ci b k t, h => .det (Name.parentFins (Name.ci b k t))
      (det_parents_lt h)
      (fun x => (detVal (Name.ci b k t) x).cast (by rw [lenF, h]))
      (by intro x y hxy; exact congrArg _ (detVal_local _ x y hxy))
  | Name.ch b k t, h => .hash (Name.ci b k t).fin
      (hash_parent_lt h (Finset.mem_singleton_self _)) (by rw [lenF, h]; rfl)
  | Name.cv b k t, h => .det (Name.parentFins (Name.cv b k t))
      (det_parents_lt h)
      (fun x => (detVal (Name.cv b k t) x).cast (by rw [lenF, h]))
      (by intro x y hxy; exact congrArg _ (detVal_local _ x y hxy))
  | Name.hc b j, h => .det (Name.parentFins (Name.hc b j))
      (det_parents_lt h)
      (fun x => (detVal (Name.hc b j) x).cast (by rw [lenF, h]))
      (by intro x y hxy; exact congrArg _ (detVal_local _ x y hxy))
  | Name.hh b j, h => .hash (Name.hc b j).fin
      (hash_parent_lt h (Finset.mem_singleton_self _)) (by rw [lenF, h]; rfl)
  | Name.hv b j, h => .det (Name.parentFins (Name.hv b j))
      (det_parents_lt h)
      (fun x => (detVal (Name.hv b j) x).cast (by rw [lenF, h]))
      (by intro x y hxy; exact congrArg _ (detVal_local _ x y hxy))
  | Name.rc, h => .det (Name.parentFins Name.rc)
      (det_parents_lt h)
      (fun x => (detVal Name.rc x).cast (by rw [lenF, h]))
      (by intro x y hxy; exact congrArg _ (detVal_local _ x y hxy))
  | Name.rh, h => .hash Name.rc.fin
      (hash_parent_lt h (Finset.mem_singleton_self _)) (by rw [lenF, h]; rfl)

theorem kindOf_isHash (v : Fin N) (n : Name) (h : Name.ofFin v = n) :
    (kindOf v n h).IsHash ↔ n.cost ≠ 0 := by
  cases n <;> simp [kindOf, NodeKind.IsHash, Name.cost.eq_def]

theorem kindOf_isSource (v : Fin N) (n : Name) (h : Name.ofFin v = n) :
    (kindOf v n h).IsSource ↔ ∃ b k, n = .src b k := by
  cases n <;> simp [kindOf, NodeKind.IsSource]

theorem kindOf_parents (v : Fin N) (n : Name) (h : Name.ofFin v = n) :
    (kindOf v n h).parents = (parents n).map Name.nameEquiv.toEmbedding := by
  cases n <;> simp [kindOf, NodeKind.parents, Name.parentFins, parents, nameEquiv]

def graph : Graph where
  size := N
  len := lenF
  kind v := kindOf v (Name.ofFin v) rfl
  root := Name.rh.fin
  root_isHash := (kindOf_isHash _ _ rfl).2 (by rw [Name.ofFin_fin]; decide)

theorem graph_kind_eq (v : Fin N) (n : Name) (h : Name.ofFin v = n) :
    graph.kind v = kindOf v n h := by subst h; rfl

theorem graph_kind_fin (n : Name) :
    graph.kind n.fin = kindOf n.fin n (Name.ofFin_fin n) := graph_kind_eq _ _ _

@[simp] theorem graph_len_fin (n : Name) : graph.len n.fin = n.len := lenF_fin n

theorem graph_parents_fin (n : Name) :
    (graph.kind n.fin).parents = (parents n).map Name.nameEquiv.toEmbedding := by
  rw [graph_kind_fin]
  exact kindOf_parents _ _ _

theorem graph_isSource_fin (n : Name) :
    (graph.kind n.fin).IsSource ↔ ∃ b k, n = .src b k := by
  rw [graph_kind_fin]
  exact kindOf_isSource _ _ _

theorem graph_nodeCost_fin (n : Name) : graph.nodeCost n.fin = n.cost := by
  unfold Graph.nodeCost
  rw [graph_kind_fin]
  cases n <;> simp only [kindOf, graph_len_fin] <;>
    simp [Name.cost.eq_def, Name.len, blockCost, blockBits]

theorem graph_keygenCost : graph.keygenCost = 1386 := by
  show ∑ v : Fin N, graph.nodeCost v = 1386
  rw [← Fintype.sum_equiv Name.nameEquiv
    (fun n => graph.nodeCost n.fin) (fun v => graph.nodeCost v) (fun _ => rfl)]
  simp only [graph_nodeCost_fin]
  exact sum_name_cost.trans keygenCost_eq

end OptimalOTS.WeightedConstruction.LongChain91

/-!
# Concrete cut bridge for the cost-84 shared-DAG graph

This module connects the combinatorial cuts of `LongChain91Geometry` to the
protected `Dag.Graph` interface.  The visited set of a supported cut is
characterized by name (`VisN`): a block's needed hash values, its expanded
triples, and each needed chain from its disclosure position upward.  From it we
read off the exact reconstruction cost 83, the disclosure size, injectivity of
the codec, the binding rule, and the equal-cost cross-cut witness.
-/

open OracleSpec OracleComp ENNReal
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

open OptimalOTS.Dag
open Name

/-! ## Names and graph sets -/

/-- The name/index equivalence, viewed at the graph's definitional size. -/
def graphNameEquiv : Name ≃ Fin graph.size :=
  Name.nameEquiv

def nameEmbedding : Name ↪ Fin graph.size :=
  graphNameEquiv.toEmbedding

@[simp] theorem nameEmbedding_apply (n : Name) : nameEmbedding n = n.fin := rfl

/-- Map a set of concrete names to the corresponding graph vertices. -/
def fins (A : Finset Name) : Finset (Fin graph.size) :=
  A.map nameEmbedding

@[simp] theorem mem_fins_embedding (A : Finset Name) (n : Name) :
    nameEmbedding n ∈ fins A ↔ n ∈ A :=
  Finset.mem_map' nameEmbedding

@[simp] theorem mem_fins_fin (A : Finset Name) (n : Name) :
    n.fin ∈ fins A ↔ n ∈ A :=
  Finset.mem_map' nameEmbedding

/-- Graph parent membership is exactly the concrete input relation. -/
theorem mem_graph_parents_iff (m n : Name) :
    m.fin ∈ (graph.kind n.fin).parents ↔ m ∈ parents n := by
  rw [graph_parents_fin]
  exact Finset.mem_map' _

/-! ## A generic visited characterization -/

theorem kind_parents_lt (G : Graph) {w v : Fin G.size}
    (h : v ∈ (G.kind w).parents) : v < w := by
  generalize G.kind w = k at h
  cases k with
  | source => simp [NodeKind.parents] at h
  | det ps hlt _ _ => exact hlt v h
  | hash p hp _ =>
      simp only [NodeKind.parents, Finset.mem_singleton] at h
      subst h
      exact hp

/-- A predicate containing the root, closed under reading the inputs of an
unrevealed node, and supported from above is exactly `Visited`. -/
theorem visited_iff_of_closed (G : Graph) (A : Finset (Fin G.size))
    (P : Fin G.size → Prop) (hroot : P G.root)
    (hclosed : ∀ w v, P w → w ∉ A → v ∈ (G.kind w).parents → P v)
    (hsupp : ∀ v, P v → v ≠ G.root → ∃ w, P w ∧ w ∉ A ∧ v ∈ (G.kind w).parents)
    (v : Fin G.size) : G.Visited A v ↔ P v := by
  constructor
  · intro h
    induction h with
    | root => exact hroot
    | parent _ hwA hv ih => exact hclosed _ _ ih hwA hv
  · suffices ∀ n, ∀ v : Fin G.size, G.size - v.val = n → P v → G.Visited A v from
      this _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro v hn hv
        by_cases hr : v = G.root
        · subst hr
          exact Graph.Visited.root
        · obtain ⟨w, hw, hwA, hvw⟩ := hsupp v hv hr
          have hlt : v < w := kind_parents_lt G hvw
          have hwlt : w.val < G.size := w.isLt
          have hlt' : v.val < w.val := hlt
          exact Graph.Visited.parent (ih (G.size - w.val) (by omega) w rfl hw) hwA hvw

/-- A concrete name is evaluated exactly when the generic reconstruction
visits it and it is not itself disclosed. -/
def Evaluated (A : Finset Name) (n : Name) : Prop :=
  graph.Visited (fins A) (nameEmbedding n) ∧ n ∉ A

theorem mem_evaluated_iff (A : Finset Name) (n : Name) :
    nameEmbedding n ∈ graph.evaluated (fins A) ↔ Evaluated A n := by
  unfold Graph.evaluated Evaluated
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fins_embedding]

def evaluatedNames (A : Finset Name) : Finset Name :=
  Finset.univ.filter (Evaluated A)

theorem evaluated_eq_fins (A : Finset Name) :
    graph.evaluated (fins A) = fins (evaluatedNames A) := by
  ext v
  obtain ⟨n, rfl⟩ : ∃ n : Name, nameEmbedding n = v :=
    ⟨graphNameEquiv.symm v, graphNameEquiv.apply_symm_apply v⟩
  rw [mem_evaluated_iff, mem_fins_embedding]
  simp [evaluatedNames]

end OptimalOTS.WeightedConstruction.LongChain91
