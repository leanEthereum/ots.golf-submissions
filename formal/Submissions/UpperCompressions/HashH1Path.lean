import Mathlib

/-! The active ternary slots on a private spine form a suffix below its head.
The statement covers a 13-slot spine and all 25 private-chain positions. -/
namespace CryptoOps.HashH1
set_option autoImplicit false

def flags (n t : Fin 14) (i : Fin 13) : Bool :=
  decide (t.val ≤ i.val ∧ i.val < n.val)

private theorem flags_count (n t : Fin 14) (ht : t ≤ n) :
    (List.ofFn (flags n t)).countP id = n.val - t.val := by
  revert n t
  decide +kernel

theorem suffix_exists (n : Fin 14) (b : Fin 13 → Bool)
    (hoff : ∀ i : Fin 13, n.val ≤ i.val → b i = false)
    (hstep : ∀ i : Fin 12, i.val + 1 < n.val → b i.castSucc = true → b i.succ = true) :
    ∃ t : Fin 14, t ≤ n ∧ b = flags n t := by
  let bit (j : Nat) := if h : j < 13 then b ⟨j, h⟩ else false
  by_cases hex : ∃ j, bit j = true ∧ j < n.val
  · let t := Nat.find hex
    have ht : bit t = true ∧ t < n.val := Nat.find_spec hex
    have up (j : Nat) : t ≤ j → j < n.val → bit j = true := by
      induction j with
      | zero =>
        intro hj _
        have eq : t = 0 := by omega
        simpa only [eq] using ht.1
      | succ j ih =>
        intro hj hn
        by_cases eq : t = j + 1
        · simpa only [eq] using ht.1
        have hj12 : j < 12 := by omega
        have prev := ih (by omega) (by omega)
        have prev' : b (⟨j, hj12⟩ : Fin 12).castSucc = true := by
          simpa [bit, show j < 13 by omega] using prev
        simpa [bit, show j + 1 < 13 by omega, Fin.succ] using hstep ⟨j,hj12⟩ hn prev'
    refine ⟨⟨t,by omega⟩, by change t ≤ n.val; omega, ?_⟩
    funext i
    by_cases inside : i.val < n.val
    · by_cases starts : t ≤ i.val
      · have yes := up i.val starts inside
        simpa [bit, i.isLt, flags, starts, inside] using yes
      · have off : b i = false := by
          cases eq : b i with
          | false => rfl
          | true =>
            have small : Nat.find hex ≤ i.val :=
              Nat.find_min' hex ⟨by simpa [bit, i.isLt] using eq, inside⟩
            exact False.elim (starts small)
        simpa [flags, inside, starts] using off
    · simpa [flags,inside] using hoff i (by omega)
  · refine ⟨n,le_rfl,?_⟩
    funext i
    have no : b i = false := by
      by_cases hi : n.val ≤ i.val
      · exact hoff i hi
      cases eq : b i with
      | false => rfl
      | true => exact False.elim (hex ⟨i.val, by simpa [bit, i.isLt] using eq, by omega⟩)
    simp [no,flags, show ¬ (n.val ≤ i.val ∧ i.val < n.val) by omega]

theorem decode_spine (n : Fin 14) (b : Fin 13 → Bool) (p : Fin 25)
    (hoff : ∀ i : Fin 13, n.val ≤ i.val → b i = false)
    (hstep : ∀ i : Fin 12, i.val + 1 < n.val → b i.castSucc = true → b i.succ = true)
    (hchain : 0 < n.val → b 0 = false → p = 24) :
    let z := (List.ofFn b).countP id + (24 - p.val)
    z < n.val + 25 ∧
      (∀ i : Fin 13, b i = decide (i.val < n.val ∧ n.val ≤ z + i.val)) ∧
      p.val = 24 - (z - n.val) := by
  obtain ⟨t,ht,rfl⟩ := suffix_exists n b hoff hstep
  dsimp only
  rw [flags_count n t ht]
  have le : t.val ≤ n.val := ht
  have endpos : 0 < t.val → p.val = 24 := by
    intro hs
    have hz : flags n t 0 = false := by simp [flags, show ¬ t.val ≤ 0 by omega]
    have hp := congrArg Fin.val (hchain (by omega) hz)
    exact hp
  refine ⟨by omega, ?_, by by_cases h : 0 < t.val <;> omega⟩
  intro i
  unfold flags
  by_cases first : t.val ≤ i.val ∧ i.val < n.val
  · have last : i.val < n.val ∧ n.val ≤ n.val - t.val + (24 - p.val) + i.val := by omega
    simp [first,last]
  · have last : ¬ (i.val < n.val ∧ n.val ≤ n.val - t.val + (24 - p.val) + i.val) := by
      by_cases ht0 : 0 < t.val <;> omega
    simp [first,last]

end CryptoOps.HashH1
