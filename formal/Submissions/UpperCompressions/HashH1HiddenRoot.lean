import Submissions.UpperCompressions.LongChain91Auth

open OracleSpec OracleComp ENNReal
open scoped Classical
noncomputable section
namespace OptimalOTS.WeightedConstruction.LongChain91
open OptimalOTS.Dag Name

theorem root_of_parent_length404 {h p : Name} (hp : hashParent h = some p)
    (hlen : p.len = 404) : h = Name.rh := by
  cases h <;> simp only [hashParent,Option.some.injEq,reduceCtorEq] at hp
  all_goals first | rfl | subst p; norm_num [Name.len] at hlen

theorem hidden_root_none_of_evaluated {A : Finset Name} (hroot : Evaluated A Name.rh)
    (ξ : Rec) (q : Query) (hq : q.1 = 404) : fHid (some A) ξ q = none := by
  cases he : fHid (some A) ξ q with
  | none => rfl
  | some value =>
    have hit : (fHid (some A) ξ q).isSome := by simp [he]
    obtain ⟨h,p,hp,unseen,point⟩ := (fHid_isSome_some_iff A ξ q).1 hit
    have hlen : p.len = 404 := (congrArg Sigma.fst point).symm.trans hq
    have root := root_of_parent_length404 hp hlen
    subst h
    exact False.elim (unseen hroot)

theorem hidden_root_none_of_values {A : Finset Name} (hA : ∀ n ∈ A, n.len = 129)
    (ξ : Rec) (q : Query) (hq : q.1 = 404) : fHid (some A) ξ q = none := by
  apply hidden_root_none_of_evaluated _ ξ q hq
  exact ⟨Graph.Visited.root, fun h => by have := hA .rh h; contradiction⟩

end OptimalOTS.WeightedConstruction.LongChain91
