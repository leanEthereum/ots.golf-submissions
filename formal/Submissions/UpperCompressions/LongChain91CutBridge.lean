import Submissions.UpperCompressions.HashH1CutCost

open OracleSpec OracleComp ENNReal
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

open OptimalOTS.Dag
open Name

/-- The 42 private-path expenditures in H0 topological path order. Inactive
paths have zero expenditure. List order is lexicographic. -/
def spendKey (c : ↥supportedChoices) : List Nat := List.ofFn (localPathCode (c.1 0))

theorem spendKey_injective : Function.Injective spendKey := by
  intro x y h
  have hf : localPathCode (x.1 0) = localPathCode (y.1 0) := List.ofFn_inj.mp h
  have eq := localPathCode_injective
    (((mem_supportedChoices _).1 x.property).1 0)
    (((mem_supportedChoices _).1 y.property).1 0) hf
  apply Subtype.ext
  funext b
  have hb : b = 0 := Subsingleton.elim _ _
  simpa only [hb] using eq

class RankedCuts where
  table : CryptoOps.HashH1.OrderedRanks spendKey K91

def h0Ranks : RankedCuts where
  table := CryptoOps.HashH1.takeRanks spendKey spendKey_injective K91
    (by rw [Fintype.card_coe]; exact K91_le_card_supportedChoices)

section
variable [ranks : RankedCuts]

def choiceAt : Fin K91 → ↥supportedChoices := ranks.table.pick

theorem choiceAt_strict {i j : Fin K91} (h : i < j) :
    spendKey (choiceAt i) < spendKey (choiceAt j) := ranks.table.increasing h

def cutAt (i : Fin K91) : Finset Name := cutOf (choiceAt i).1

theorem cutAt_injective : Function.Injective cutAt := by
  intro i j e
  have eq := cutOf_injOn (choiceAt i).property (choiceAt j).property e
  have eq' : choiceAt i = choiceAt j := Subtype.ext eq
  exact ranks.table.increasing.injective (congrArg spendKey eq')

def family : Finset (Finset Name) := Finset.univ.map ⟨cutAt,cutAt_injective⟩

theorem cutAt_mem (i : Fin K91) : cutAt i ∈ family :=
  Finset.mem_map.2 ⟨i,Finset.mem_univ _,rfl⟩

theorem card_family_exact :
    family.card = 665873648918166247184238334009407 := by
  rw [family, Finset.card_map, Finset.card_univ, Fintype.card_fin, K91]

theorem family_subset_fullFamily : family ⊆ fullFamily := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_image.2 ⟨_, (choiceAt i).property,rfl⟩

theorem exists_choice_of_mem_family {A : Finset Name} (hA : A ∈ family) :
    ∃ c ∈ supportedChoices, cutOf c = A :=
  Finset.mem_image.1 (family_subset_fullFamily hA)

/-- Semantic cut interface: a supported codec cut. -/
def IsCut (A : Finset Name) : Prop := ∃ c ∈ supportedChoices, cutOf c = A

theorem isCut_of_mem_family {A : Finset Name} (hA : A ∈ family) : IsCut A :=
  exists_choice_of_mem_family hA

theorem IsCut.values {A : Finset Name} (hA : IsCut A) : ∀ n ∈ A, n.len = 129 := by
  obtain ⟨c, _, rfl⟩ := hA
  exact cutOf_values c

theorem visited_of_mem_cutOf (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1)
    {n : Name} (hn : n ∈ cutOf c) : graph.Visited (fins (cutOf c)) n.fin := by
  rw [visited_cutOf_iff c hvalid]
  rcases (mem_cutOf c n).1 hn with ⟨b, j, hj, _, rfl⟩ | ⟨b, k, hk, rfl⟩
  · exact hj
  · exact (visN_chainNode c b k _).2 ⟨hk, le_rfl⟩

/-- Every disclosed value is needed by the reconstruction. -/
theorem IsCut.visited_of_mem {A : Finset Name} (hA : IsCut A) {n : Name} (hn : n ∈ A) :
    graph.Visited (fins A) n.fin := by
  obtain ⟨c, hc, rfl⟩ := hA
  exact visited_of_mem_cutOf c (shapeValid_of_supported hc) hn

/-- A visited source is disclosed. -/
theorem IsCut.src_mem_of_visited {A : Finset Name} (hA : IsCut A) {b : Fin 1} {k : Fin 42}
    (hv : graph.Visited (fins A) (Name.src b k).fin) : Name.src b k ∈ A := by
  obtain ⟨c, hc, rfl⟩ := hA
  have h := (visited_cutOf_iff c (shapeValid_of_supported hc) _).1 hv
  rw [src_eq_chainNode, chainNode_mem_cutOf]
  exact ⟨h.1, Fin.ext h.2⟩

/-! ## Family-level statements consumed by the scheme -/

theorem family_root_not_mem {A : Finset Name} (hA : A ∈ family) :
    graph.root ∉ fins A := by
  obtain ⟨c, _, rfl⟩ := exists_choice_of_mem_family hA
  change Name.rh.fin ∉ fins (cutOf c)
  rw [mem_fins_fin]
  exact not_mem_cutOf_of_len (by simp [Name.len])

theorem family_no_hidden_source {A : Finset Name} (hA : A ∈ family) :
    ∀ v, graph.Visited (fins A) v → v ∉ fins A →
      ¬ (graph.kind v).IsSource := by
  intro v hv hvA hs
  obtain ⟨n, rfl⟩ : ∃ n : Name, n.fin = v := ⟨Name.ofFin v, Name.fin_ofFin v⟩
  obtain ⟨b, k, rfl⟩ := (graph_isSource_fin n).mp hs
  exact hvA ((mem_fins_fin _ _).2 ((isCut_of_mem_family hA).src_mem_of_visited hv))

theorem family_reconstructCost_eq {A : Finset Name} (hA : A ∈ family) :
    graph.reconstructCost (fins A) = 83 := by
  obtain ⟨c, hc, rfl⟩ := exists_choice_of_mem_family hA
  exact reconstructCost_supported hc

theorem family_reconstructCost {A : Finset Name} (hA : A ∈ family) :
    graph.reconstructCost (fins A) ≤ 83 :=
  (family_reconstructCost_eq hA).le

theorem family_disclosure_and_nonce {A : Finset Name} (hA : A ∈ family) :
    graph.revealBits (fins A) + 86 ≤ 5504 := by
  obtain ⟨c, hc, rfl⟩ := exists_choice_of_mem_family hA
  rw [revealBits_cutOf]
  have := choiceWords_le hc
  omega

theorem family_revealBits_pos {A : Finset Name} (hA : A ∈ family) :
    0 < graph.revealBits (fins A) := by
  obtain ⟨c, hc, rfl⟩ := exists_choice_of_mem_family hA
  rw [revealBits_cutOf]
  have h0 : 1 ≤ localWords (c 0) :=
    shapeWords_pos _ ((mem_validShapes _).2 (shapeValid_of_supported hc 0))
  have : localWords (c 0) ≤ choiceWords c :=
    Finset.single_le_sum (f := fun b => localWords (c b)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
  omega

/-! ## Binding rule and equal-cost cross-cut witness -/

/-- Binding rule: the exclusive (last-slot) kid of every unexpanded hash node
is outside the needed set, hence neither visited nor disclosed. -/
theorem binding_rule (c : Choice) (hvalid : ∀ b, ShapeValid (c b).1) (b : Fin 1)
    (j : Fin 377) (hj : j ∉ (c b).1) :
    ¬ graph.Visited (fins (cutOf c)) ((kid j 2).name b).fin ∧
      (kid j 2).name b ∉ cutOf c := by
  have hnv : ¬ graph.Visited (fins (cutOf c)) ((kid j 2).name b).fin := by
    rw [visited_cutOf_iff c hvalid, visN_kid_name, needed_kid_excl_iff]
    exact hj
  exact ⟨hnv, fun hm => hnv (visited_of_mem_cutOf c hvalid hm)⟩

/-- Equal cost forces incomparability: distinct supported cuts have a hash node
evaluated under the second but not the first, whose 129-bit input value is not
visited (so hidden) under the first. -/
theorem exists_hidden_of_ne {c d : Choice} (hc : c ∈ supportedChoices)
    (hd : d ∈ supportedChoices) (hne : cutOf c ≠ cutOf d) :
    ∃ u, Evaluated (cutOf d) u ∧ ¬ Evaluated (cutOf c) u ∧ u.cost ≠ 0 ∧
      ∃ q ∈ parents u, ∃ w ∈ parents q, w.len = 129 ∧
        ¬ graph.Visited (fins (cutOf c)) w.fin := by
  have hvc := shapeValid_of_supported hc
  have hvd := shapeValid_of_supported hd
  obtain ⟨u, hud, huc, hu⟩ : ∃ u, Evaluated (cutOf d) u ∧ ¬ Evaluated (cutOf c) u ∧
      u.cost ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let f : Choice → Name → ℕ := fun x n => if Evaluated (cutOf x) n then n.cost else 0
    have hle : ∀ n ∈ (Finset.univ : Finset Name), f d n ≤ f c n := by
      intro n _
      simp only [f]
      by_cases h : Evaluated (cutOf d) n
      · by_cases hcn : Evaluated (cutOf c) n
        · rw [if_pos h, if_pos hcn]
        · rw [if_pos h, if_neg hcn, hcon n h hcn]
      · rw [if_neg h]
        exact Nat.zero_le _
    have hsum : ∑ n, f d n = ∑ n, f c n := by
      simp only [f]
      rw [← reconstructCost_as_sum, ← reconstructCost_as_sum,
        reconstructCost_supported hc, reconstructCost_supported hd]
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
    have hiff : ∀ n, n.cost ≠ 0 → (Evaluated (cutOf d) n ↔ Evaluated (cutOf c) n) := by
      intro n h0
      have := heq n (Finset.mem_univ _)
      simp only [f] at this
      constructor
      · intro hdn
        by_contra hcn
        rw [if_pos hdn, if_neg hcn] at this
        exact h0 this
      · intro hcn
        by_contra hdn
        rw [if_neg hdn, if_pos hcn] at this
        exact h0 this.symm
    have hE : ∀ b, (d b).1 = (c b).1 := by
      intro b
      ext j
      rw [← evaluated_hh_iff d hvd, ← evaluated_hh_iff c hvc]
      exact hiff _ (by simp [Name.cost.eq_def])
    have hpos : ∀ b k, (d b).2 k = (c b).2 k := by
      intro b k
      by_cases hk : k ∈ neededC (c b).1
      · have hkd : k ∈ neededC (d b).1 := by rwa [hE b]
        have ht : ∀ t : Fin 24, ((d b).2 k).val ≤ t.val ↔ ((c b).2 k).val ≤ t.val := by
          intro t
          have h := hiff (.ch b k t) (by simp [Name.cost.eq_def])
          rw [evaluated_ch_iff d hvd, evaluated_ch_iff c hvc] at h
          constructor
          · intro hle
            exact (h.1 ⟨hkd, hle⟩).2
          · intro hle
            exact (h.2 ⟨hk, hle⟩).2
        apply Fin.ext
        by_contra hpq
        rcases Nat.lt_or_gt_of_ne hpq with h | h
        · have h19 := ((c b).2 k).isLt
          have := (ht ⟨((d b).2 k).val, by omega⟩).1 le_rfl
          exact absurd this (by show ¬ ((c b).2 k).val ≤ ((d b).2 k).val; omega)
        · have h19 := ((d b).2 k).isLt
          have := (ht ⟨((c b).2 k).val, by omega⟩).2 le_rfl
          exact absurd this (by show ¬ ((d b).2 k).val ≤ ((c b).2 k).val; omega)
      · rw [canonical_of_supported hc b k hk,
          canonical_of_supported hd b k (by rwa [hE b])]
    have hcd : d = c := by
      funext b
      exact Prod.ext (hE b) (funext fun k => hpos b k)
    exact hne (by rw [hcd])
  refine ⟨u, hud, huc, hu, ?_⟩
  cases u with
  | hh b j =>
      have hjd := (evaluated_hh_iff d hvd b j).1 hud
      have hjc : j ∉ (c b).1 := fun h => huc ((evaluated_hh_iff c hvc b j).2 h)
      refine ⟨.hc b j, Finset.mem_singleton_self _, (kid j 2).name b,
        (mem_parents_hc _ b j).2 ⟨2, rfl⟩, ?_, (binding_rule c hvc b j hjc).1⟩
      cases kid j 2 <;> rfl
  | ch b k t =>
      have hcn : ¬ (k ∈ neededC (c b).1 ∧ ((c b).2 k).val ≤ t.val) :=
        fun h => huc ((evaluated_ch_iff c hvc b k t).2 h)
      refine ⟨.ci b k t, Finset.mem_singleton_self _, prev b k t,
        Finset.mem_singleton_self _, ?_, ?_⟩
      · rw [prev_eq_chainNode]
        exact chainNode_len _ _ _
      · rw [visited_cutOf_iff c hvc, prev_eq_chainNode, visN_chainNode]
        simpa using hcn
  | rh => exact absurd (evaluated_rh c hvc) huc
  | src _ _ | ci _ _ _ | cv _ _ _ | hc _ _ | hv _ _ | rc => simp [Name.cost.eq_def] at hu

end

noncomputable instance candidateRanks : RankedCuts := h0Ranks
theorem candidateRanks_spec : candidateRanks = h0Ranks := rfl
attribute [irreducible] candidateRanks

end OptimalOTS.WeightedConstruction.LongChain91
