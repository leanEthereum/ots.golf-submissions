import Submissions.LowerGenerality1.Patterns
import Submissions.LowerGenerality1.OrderedCounting

/-! Hash origins of disclosed values: the hash nodes reached from a node by following parent edges
backwards, stopping at each hash node. The largest hash node in a directed pattern difference is a
disclosed origin. -/
noncomputable section
open scoped Classical
namespace OptimalOTS

open OptimalOTS.Dag

namespace Dag.Graph
attribute [local irreducible] hashBits blockBits pkBits msgBits securityBits maxSignatureBits keygenBudget signBudget nonceBits idxBits numCuts trials

variable (G : Graph)

/-- `HashOrigin h v` reaches hash node `h` from `v` without passing another hash. -/
inductive HashOrigin : Fin G.size → Fin G.size → Prop
  | hash {h} : (G.kind h).IsHash → HashOrigin h h
  | step {h v w} : ¬ (G.kind v).IsHash → w ∈ (G.kind v).parents →
      HashOrigin h w → HashOrigin h v

/-- The hash origins of one node. -/
def hashOrigins (v : Fin G.size) : Finset (Fin G.size) :=
  Finset.univ.filter fun h => G.HashOrigin h v

/-- The union of a payload's hash origins, counting each node once. -/
def disclosureOrigins (A : Finset (Fin G.size)) : Finset (Fin G.size) :=
  A.biUnion G.hashOrigins

/-- Every disclosure set has at most `b` distinct hash origins. -/
def _root_.OptimalOTS.Dag.Scheme.DisclosureBound (S : Scheme) (b : ℕ) : Prop :=
  ∀ i, (S.graph.disclosureOrigins (S.sets i)).card ≤ b

@[simp] theorem mem_hashOrigins {h v : Fin G.size} :
    h ∈ G.hashOrigins v ↔ G.HashOrigin h v := by
  simp only [hashOrigins, Finset.mem_filter, Finset.mem_univ, true_and]

theorem HashOrigin.le {h v : Fin G.size} (ho : G.HashOrigin h v) : h ≤ v := by
  induction ho with
  | hash _ => exact le_rfl
  | step _ hp _ ih => exact ih.trans ((G.kind _).lt_of_mem_parents hp).le

theorem HashOrigin.eq_of_hash {h v : Fin G.size} (ho : G.HashOrigin h v)
    (hv : (G.kind v).IsHash) : h = v := by
  cases ho with
  | hash _ => rfl
  | step hn _ _ => exact (hn hv).elim

theorem origin_mem_disclosure {A : Finset (Fin G.size)} {h v : Fin G.size}
    (hv : v ∈ A) (ho : G.HashOrigin h v) : h ∈ G.disclosureOrigins A :=
  Finset.mem_biUnion.mpr ⟨v, hv, (G.mem_hashOrigins).mpr ho⟩

/-- Reaching an uncomputed origin through a visited node entails disclosing that origin. -/
theorem origin_disclosed_of_visited {A : Finset (Fin G.size)} {h v : Fin G.size}
    (ho : G.HashOrigin h v) (hv : G.Visited A v) (hn : h ∉ G.evalHash A) :
    h ∈ G.disclosureOrigins A := by
  induction ho with
  | hash hh =>
    apply G.origin_mem_disclosure (v := h) _ (HashOrigin.hash hh)
    by_contra ha
    exact hn (by simp only [evalHash, evaluated, Finset.mem_filter, Finset.mem_univ,
      true_and]; exact ⟨⟨hv, ha⟩, hh⟩)
  | @step v w hnh hp ho ih =>
    by_cases ha : v ∈ A
    · exact G.origin_mem_disclosure ha (HashOrigin.step hnh hp ho)
    · exact ih (Visited.parent hv ha hp)

/-- `Origin h v` reaches a hash node or secret source `h` from `v` without passing another
hash node or source. -/
inductive Origin : Fin G.size → Fin G.size → Prop
  | base {h} : ((G.kind h).IsHash ∨ (G.kind h).IsSource) → Origin h h
  | step {h v w} : ¬ (G.kind v).IsHash → ¬ (G.kind v).IsSource → w ∈ (G.kind v).parents →
      Origin h w → Origin h v

/-- All hash and source origins of one node. -/
def nodeOrigins (v : Fin G.size) : Finset (Fin G.size) :=
  Finset.univ.filter fun h => G.Origin h v

/-- All hash and source origins of a disclosure set. -/
def allOrigins (A : Finset (Fin G.size)) : Finset (Fin G.size) :=
  A.biUnion G.nodeOrigins

/-- Every disclosure set has at most `b` distinct hash-or-source origins. -/
def _root_.OptimalOTS.Dag.Scheme.AllOriginsBound (S : Scheme) (b : ℕ) : Prop :=
  ∀ i, (S.graph.allOrigins (S.sets i)).card ≤ b

@[simp] theorem mem_nodeOrigins {h v : Fin G.size} :
    h ∈ G.nodeOrigins v ↔ G.Origin h v := by
  simp only [nodeOrigins, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Origin.le {h v : Fin G.size} (ho : G.Origin h v) : h ≤ v := by
  induction ho with
  | base _ => exact le_rfl
  | step _ _ hp _ ih => exact ih.trans ((G.kind _).lt_of_mem_parents hp).le

theorem Origin.eq_of_hash_or_source {h v : Fin G.size} (ho : G.Origin h v)
    (hv : (G.kind v).IsHash ∨ (G.kind v).IsSource) : h = v := by
  cases ho with
  | base _ => rfl
  | step hnh hns _ _ => exact (hv.elim hnh hns).elim

theorem HashOrigin.toOrigin {h v : Fin G.size} (ho : G.HashOrigin h v) : G.Origin h v := by
  induction ho with
  | hash hh => exact Origin.base (Or.inl hh)
  | @step v w hnh hp _ ih =>
    have hns : ¬ (G.kind v).IsSource := by
      intro hs
      cases hk : G.kind v with
      | source => simp [hk, NodeKind.parents] at hp
      | det _ _ _ _ => simp [hk, NodeKind.IsSource] at hs
      | hash _ _ _ => simp [hk, NodeKind.IsSource] at hs
    exact Origin.step hnh hns hp ih

theorem HashOrigin.hasSource {h v : Fin G.size} (ho : G.HashOrigin h v)
    (hs : G.HasSource h) : G.HasSource v := by
  induction ho with
  | hash _ => exact hs
  | step _ hp _ ih => exact HasSource.parent hp ih

theorem disclosureOrigins_subset_allOrigins (A : Finset (Fin G.size)) :
    G.disclosureOrigins A ⊆ G.allOrigins A := by
  intro h hh
  obtain ⟨v, hv, hhv⟩ := Finset.mem_biUnion.mp hh
  exact Finset.mem_biUnion.mpr ⟨v, hv, G.mem_nodeOrigins.mpr ((G.mem_hashOrigins.mp hhv).toOrigin G)⟩

theorem exists_origin_of_hasSource {v : Fin G.size} (hs : G.HasSource v) :
    ∃ x, G.Origin x v := by
  induction hs with
  | source hsrc => exact ⟨_, Origin.base (Or.inr hsrc)⟩
  | @parent v w hw _ ih =>
    by_cases hbase : (G.kind v).IsHash ∨ (G.kind v).IsSource
    · exact ⟨v, Origin.base hbase⟩
    · obtain ⟨x, hx⟩ := ih
      exact ⟨x, Origin.step (fun hh => hbase (Or.inl hh)) (fun hsrc => hbase (Or.inr hsrc)) hw hx⟩

theorem allOrigin_mem {A : Finset (Fin G.size)} {h v : Fin G.size}
    (hv : v ∈ A) (ho : G.Origin h v) : h ∈ G.allOrigins A :=
  Finset.mem_biUnion.mpr ⟨v, hv, G.mem_nodeOrigins.mpr ho⟩

end Dag.Graph
namespace Dag.Scheme
attribute [local irreducible] hashBits blockBits pkBits msgBits securityBits maxSignatureBits keygenBudget signBudget nonceBits idxBits numCuts trials

variable (S : Scheme)

/-- Along a visited path, an undisclosed missing origin has a strictly later missing hash. -/
theorem origin_disclosed_or_later (i j : Fin numCuts) {v : Fin S.graph.size}
    (hv : S.graph.Visited (S.sets i) v) :
    ∀ h, S.graph.HashOrigin h v → h ∉ S.graph.evalHash (S.sets j) →
      h ∈ S.graph.disclosureOrigins (S.sets j) ∨
      ∃ g ∈ S.graph.evalHash (S.sets i), g ∉ S.graph.evalHash (S.sets j) ∧
        h < g ∧ (S.graph.HasSource h → S.graph.HasSource g) := by
  induction hv with
  | root =>
    intro h ho hn
    have he := Graph.HashOrigin.eq_of_hash S.graph ho S.graph.root_isHash
    subst h
    exact (hn (S.root_mem_evalHash j)).elim
  | @parent w v hw hwa hp ih =>
    intro h ho hn
    by_cases hwh : (S.graph.kind w).IsHash
    · by_cases hwj : w ∈ S.graph.evalHash (S.sets j)
      · left
        have hh := (Finset.mem_filter.mp hwj).1
        have hh := Finset.mem_filter.mp hh
        exact S.graph.origin_disclosed_of_visited ho
          (Graph.Visited.parent hh.2.1 hh.2.2 hp) hn
      · right
        refine ⟨w, ?_, hwj, ?_, ?_⟩
        · simp only [Graph.evalHash, Graph.evaluated, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨⟨hw, hwa⟩, hwh⟩
        · exact (Graph.HashOrigin.le S.graph ho).trans_lt ((S.graph.kind w).lt_of_mem_parents hp)
        · intro hs
          exact Graph.HasSource.parent hp (ho.hasSource S.graph hs)
    · exact ih h (Graph.HashOrigin.step hwh hp ho) hn

/-- The maximal difference of two reconstruction patterns is an origin of the second payload. -/
theorem max_difference_disclosed (i j : Fin numCuts) (v : Fin S.graph.size)
    (hv : v ∈ S.hashPattern i \ S.hashPattern j)
    (hmax : ∀ w ∈ S.hashPattern i \ S.hashPattern j, w ≤ v) :
    v ∈ S.graph.disclosureOrigins (S.sets j) := by
  obtain ⟨hvi, hvj⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvr, hvi⟩ := Finset.mem_erase.mp hvi
  have hvj' : v ∉ S.graph.evalHash (S.sets j) :=
    fun h => hvj (Finset.mem_erase.mpr ⟨hvr, h⟩)
  have hh := Finset.mem_filter.mp hvi
  have hvisit := (Finset.mem_filter.mp hh.1).2.1
  rcases S.origin_disclosed_or_later i j hvisit v (Graph.HashOrigin.hash hh.2) hvj' with
    hd | ⟨g, hgi, hgj, hvg, _⟩
  · exact hd
  · have hgr : g ≠ S.graph.root := fun e => hgj (e ▸ S.root_mem_evalHash j)
    have hgp : g ∈ S.hashPattern i \ S.hashPattern j :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hgr, hgi⟩,
        fun h => hgj (Finset.mem_of_mem_erase h)⟩
    exact (not_lt_of_ge (hmax g hgp) hvg).elim

/-- The maximal difference of two source-dependent patterns is a disclosed origin of the second. -/
theorem max_secret_difference_disclosed (i j : Fin numCuts) (v : Fin S.graph.size)
    (hv : v ∈ S.secretHashPattern i \ S.secretHashPattern j)
    (hmax : ∀ w ∈ S.secretHashPattern i \ S.secretHashPattern j, w ≤ v) :
    v ∈ S.graph.allOrigins (S.sets j) := by
  obtain ⟨hvi, hvj⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvi_p, hvs⟩ := Finset.mem_filter.mp hvi
  obtain ⟨hvr, hvi_e⟩ := Finset.mem_erase.mp hvi_p
  have hvj' : v ∉ S.graph.evalHash (S.sets j) := fun h =>
    hvj (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvr, h⟩, hvs⟩)
  have hh := Finset.mem_filter.mp hvi_e
  have hvisit := (Finset.mem_filter.mp hh.1).2.1
  rcases S.origin_disclosed_or_later i j hvisit v (Graph.HashOrigin.hash hh.2) hvj' with
    hd | ⟨g, hgi, hgj, hvg, hgs⟩
  · exact S.graph.disclosureOrigins_subset_allOrigins (S.sets j) hd
  · have hgr : g ≠ S.graph.root := fun e => hgj (e ▸ S.root_mem_evalHash j)
    have hgp : g ∈ S.secretHashPattern i \ S.secretHashPattern j :=
      Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hgr, hgi⟩, hgs hvs⟩,
         fun h => hgj (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)⟩
    exact (not_lt_of_ge (hmax g hgp) hvg).elim

/-- Every visited node depending on a secret source lies above a disclosed hash-or-source origin. -/
theorem exists_allOrigin_le_of_visited_hasSource (i : Fin numCuts) {p : Fin S.graph.size}
    (hs : S.graph.HasSource p) (hv : S.graph.Visited (S.sets i) p) :
    ∃ x ∈ S.graph.allOrigins (S.sets i), x ≤ p := by
  induction hs with
  | @source p hsrc =>
    have hpA : p ∈ S.sets i := by
      by_contra hnot
      exact S.no_hidden_source i p hv hnot hsrc
    exact ⟨p, S.graph.allOrigin_mem hpA (Graph.Origin.base (Or.inr hsrc)), le_rfl⟩
  | @parent p w hw hsw ih =>
    by_cases hpA : p ∈ S.sets i
    · obtain ⟨x, hx⟩ := S.graph.exists_origin_of_hasSource (Graph.HasSource.parent hw hsw)
      exact ⟨x, S.graph.allOrigin_mem hpA hx, hx.le S.graph⟩
    · obtain ⟨x, hx, hxw⟩ := ih (Graph.Visited.parent hv hpA hw)
      exact ⟨x, hx, hxw.trans ((S.graph.kind p).lt_of_mem_parents hw).le⟩

/-- Every evaluated source-dependent hash node sits strictly above some disclosed origin. -/
theorem hasSource_origin_lt (i : Fin numCuts) {u : Fin S.graph.size}
    (hu : u ∈ S.secretHashPattern i) :
    ∃ x ∈ S.graph.allOrigins (S.sets i), x < u := by
  obtain ⟨hup, hus⟩ := Finset.mem_filter.mp hu
  have hue : u ∈ S.graph.evalHash (S.sets i) := Finset.mem_of_mem_erase hup
  have hh := Finset.mem_filter.mp hue
  have hve := Finset.mem_filter.mp hh.1
  have hnot_src : ¬ (S.graph.kind u).IsSource := by
    cases hk : S.graph.kind u with
    | source => have h2 := hh.2; simp [hk, NodeKind.IsHash] at h2
    | det _ _ _ _ => simp [NodeKind.IsSource]
    | hash _ _ _ => simp [NodeKind.IsSource]
  cases hus with
  | source hsrc => exact (hnot_src hsrc).elim
  | @parent _ p hp hsp =>
    have hvp : S.graph.Visited (S.sets i) p := Graph.Visited.parent hve.2.1 hve.2.2 hp
    obtain ⟨x, hx, hxp⟩ := S.exists_allOrigin_le_of_visited_hasSource i hsp hvp
    exact ⟨x, hx, hxp.trans_lt ((S.graph.kind u).lt_of_mem_parents hp)⟩

attribute [local semireducible] hashBits blockBits pkBits msgBits securityBits maxSignatureBits keygenBudget signBudget nonceBits idxBits numCuts trials

/-- At most 42 disclosed origins and cost at most 89 give at most `choose 129 42` patterns. -/
theorem card_hashPattern_image_le_disclosure (S : Scheme)
    (hdis : S.DisclosureBound 42) (hcost : ∀ i, S.verifyCost i ≤ 89) :
    (Finset.univ.image S.hashPattern).card ≤ Nat.choose 129 42 := by
  let Fn := Finset.univ.image S.hashPattern
  let idx (a : Finset (Fin S.graph.size)) : Fin numCuts :=
    if h : ∃ i, S.hashPattern i = a then Classical.choose h else ⟨0, by decide⟩
  have hidx : ∀ a ∈ Fn, S.hashPattern (idx a) = a := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    have he : ∃ i, S.hashPattern i = a := ⟨i, hi⟩
    simp only [idx, dif_pos he]
    exact Classical.choose_spec he
  have hA : ∀ a ∈ Fn, a.card ≤ 87 := by
    intro a ha
    rw [← hidx a ha]
    have hc := hcost (idx a)
    have hp := S.card_hashPattern_le (idx a)
    change 1 + S.graph.reconstructCost (S.sets (idx a)) ≤ 89 at hc
    omega
  have h := DisclosureCounting.card_le_choose 87 42 Fn id
    (fun a => S.graph.disclosureOrigins (S.sets (idx a)))
    (fun _ _ _ _ he => he) hA (fun a _ => hdis (idx a)) (by
      intro a ha b hb v hv hm
      apply S.max_difference_disclosed (idx a) (idx b) v
      · simpa only [hidx a ha, hidx b hb, id_eq] using hv
      · simpa only [hidx a ha, hidx b hb, id_eq] using hm)
  have he : Nat.choose 129 87 = Nat.choose 129 42 := by
    rw [Nat.choose_symm (show 87 ≤ 129 by omega)]
  exact h.trans_eq he

/-- At most 42 hash-or-source origins and cost at most 91 give at most `choose 131 42`
source-dependent patterns. -/
theorem card_secretHashPattern_image_le (S : Scheme)
    (hdis : S.AllOriginsBound 42) (hcost : ∀ i, S.verifyCost i ≤ 91) :
    (Finset.univ.image S.secretHashPattern).card ≤ Nat.choose 131 42 := by
  let Fn := Finset.univ.image S.secretHashPattern
  let idx (a : Finset (Fin S.graph.size)) : Fin numCuts :=
    if h : ∃ i, S.secretHashPattern i = a then Classical.choose h else ⟨0, by decide⟩
  have hidx : ∀ a ∈ Fn, S.secretHashPattern (idx a) = a := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    have he : ∃ i, S.secretHashPattern i = a := ⟨i, hi⟩
    simp only [idx, dif_pos he]
    exact Classical.choose_spec he
  have hA : ∀ a ∈ Fn, a.card ≤ 89 := by
    intro a ha
    rw [← hidx a ha]
    have hc := hcost (idx a)
    have hp := S.card_hashPattern_le (idx a)
    have hs := S.card_secretHashPattern_le (idx a)
    change 1 + S.graph.reconstructCost (S.sets (idx a)) ≤ 91 at hc
    omega
  have h := DisclosureCounting.card_le_choose 89 42 Fn id
    (fun a => S.graph.allOrigins (S.sets (idx a)))
    (fun _ _ _ _ he => he) hA (fun a _ => hdis (idx a)) (by
      intro a ha b hb v hv hm
      apply S.max_secret_difference_disclosed (idx a) (idx b) v
      · simpa only [hidx a ha, hidx b hb, id_eq] using hv
      · simpa only [hidx a ha, hidx b hb, id_eq] using hm)
  have he : Nat.choose 131 89 = Nat.choose 131 42 := by
    rw [Nat.choose_symm (show 89 ≤ 131 by omega)]
  exact h.trans_eq he

/-- Every antichain of source-dependent patterns at cost at most 91 has size at most
`choose 130 41`. -/
theorem card_secretHashPattern_antichain_le (S : Scheme)
    (hdis : S.AllOriginsBound 42) (hcost : ∀ i, S.verifyCost i ≤ 91)
    (F : Finset (Finset (Fin S.graph.size)))
    (hF : F ⊆ Finset.univ.image S.secretHashPattern)
    (hac : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ (a ⊆ b)) :
    F.card ≤ Nat.choose 130 41 := by
  let idx (a : Finset (Fin S.graph.size)) : Fin numCuts :=
    if h : ∃ i, S.secretHashPattern i = a then Classical.choose h else ⟨0, by decide⟩
  have hidx : ∀ a ∈ F, S.secretHashPattern (idx a) = a := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hF ha)
    have he : ∃ i, S.secretHashPattern i = a := ⟨i, hi⟩
    simp only [idx, dif_pos he]
    exact Classical.choose_spec he
  have hA : ∀ a ∈ F, a.card ≤ 89 := by
    intro a ha
    rw [← hidx a ha]
    have hc := hcost (idx a)
    have hp := S.card_hashPattern_le (idx a)
    have hs := S.card_secretHashPattern_le (idx a)
    change 1 + S.graph.reconstructCost (S.sets (idx a)) ≤ 91 at hc
    omega
  have h := DisclosureCounting.card_antichain_le_choose 89 41 F id
    (fun a => S.graph.allOrigins (S.sets (idx a)))
    (fun a ha b hb hne => hac a ha b hb hne)
    hA (fun a _ => hdis (idx a))
    (by
      intro a ha b hb v hv hm
      apply S.max_secret_difference_disclosed (idx a) (idx b) v
      · simpa only [hidx a ha, hidx b hb, id_eq] using hv
      · simpa only [hidx a ha, hidx b hb, id_eq] using hm)
    (by
      intro a ha u hu
      apply S.hasSource_origin_lt (idx a)
      simpa only [hidx a ha, id_eq] using hu)
  have he : Nat.choose 130 89 = Nat.choose 130 41 := by
    rw [Nat.choose_symm (show 89 ≤ 130 by omega)]
  exact h.trans_eq he

end Dag.Scheme
end OptimalOTS
