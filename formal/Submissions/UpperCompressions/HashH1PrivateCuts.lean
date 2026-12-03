import Submissions.UpperCompressions.HashH1Recurrence
open scoped BigOperators

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

/-! ## Block structure -/



theorem shapeWords_le : ∀ E ∈ validShapes, shapeWords E ≤ 42 := by
  classical
  intro E hE
  let needed : Finset Kid := Finset.univ.filter (Needed E)
  have hcard : needed.card = (neededH E).card + (neededC E).card := by
    have heq : needed = (neededH E).image Kid.h ∪ (neededC E).image Kid.c := by
      ext x
      cases x <;> simp [needed]
    have hd : Disjoint ((neededH E).image Kid.h) ((neededC E).image Kid.c) := by
      simp [Finset.disjoint_left]
    rw [heq, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => Kid.h.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => Kid.c.inj h)]
  have hinj : Function.Injective (fun j : Fin 377 => kid j 2) := by
    intro j k h
    exact ((kid_eq_kid_excl_iff j k 2).1 h).1
  have hsub : ((Finset.univ \ E).image fun j => kid j 2) ⊆
      (Finset.univ \ needed) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj ⊢
    simpa [needed, needed_kid_excl_iff] using hj
  have bound := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_sdiff_of_subset (Finset.subset_univ E),
    Finset.card_sdiff_of_subset (Finset.subset_univ needed)] at bound
  have cardK : Fintype.card Kid = 419 := by decide
  simp only [Finset.card_univ, Fintype.card_fin, cardK, hcard] at bound
  have hv : E ⊆ neededH E := (mem_validShapes E).1 hE
  have hEc := Finset.card_le_card hv
  have hNc : needed.card ≤ 419 := by
    simpa only [Finset.card_univ, cardK] using
      Finset.card_le_card (Finset.subset_univ needed)
  rw [hcard] at hNc
  rw [shapeWords, Finset.card_sdiff_of_subset hv]
  omega


/-! ## Base-`B` digit counting -/

/-- Digit `n` of `∑ B ^ e x` counts the elements with exponent `n`, provided
the finset has fewer than `B` elements. -/
theorem digit_sum_pow {ι : Type*} (T : Finset ι) (e : ι → ℕ) {B : ℕ} (n : ℕ)
    (hB : T.card < B) :
    (∑ x ∈ T, B ^ e x) / B ^ n % B = (T.filter fun x => e x = n).card := by
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  let lo : ι → ℕ := fun x => if e x < n then B ^ e x else 0
  let mid : ι → ℕ := fun x => if e x = n then 1 else 0
  let hi : ι → ℕ := fun x => if n < e x then B ^ (e x - n - 1) else 0
  have hpt : ∀ x, B ^ e x = lo x + B ^ n * (mid x + B * hi x) := by
    intro x
    rcases lt_trichotomy (e x) n with h | h | h
    · simp [lo, mid, hi, h, h.ne, not_lt.2 h.le]
    · simp [lo, mid, hi, h]
    · have h1 : ¬ e x < n := by omega
      have h2 : e x ≠ n := by omega
      simp only [lo, mid, hi, h1, h2, h, if_false, if_true, zero_add]
      rw [← mul_assoc, ← pow_succ, ← pow_add]
      congr 1
      omega
  have hsum : ∑ x ∈ T, B ^ e x =
      (∑ x ∈ T, lo x) + B ^ n * ((∑ x ∈ T, mid x) + B * ∑ x ∈ T, hi x) := by
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmid : ∑ x ∈ T, mid x = (T.filter fun x => e x = n).card := by
    simp only [mid]
    rw [Finset.sum_boole]
    simp
  have hlo : ∑ x ∈ T, lo x < B ^ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ∑ x ∈ T, lo x = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [lo]
      rw [this]
      simp
    · have hle : ∀ x ∈ T, lo x ≤ B ^ (n - 1) := by
        intro x _
        simp only [lo]
        split_ifs with h
        · exact Nat.pow_le_pow_right hB0 (by omega)
        · exact Nat.zero_le _
      calc ∑ x ∈ T, lo x ≤ T.card * B ^ (n - 1) := by
            simpa using Finset.sum_le_sum hle
        _ < B * B ^ (n - 1) :=
            Nat.mul_lt_mul_of_pos_right hB (pow_pos hB0 _)
        _ = B ^ n := by
            rw [← pow_succ']
            congr 1
            omega
  have hmidB : (T.filter fun x => e x = n).card < B :=
    lt_of_le_of_lt (Finset.card_filter_le _ _) hB
  rw [hsum, Nat.add_mul_div_left _ _ (pow_pos hB0 _),
    Nat.div_eq_of_lt hlo, zero_add, hmid, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hmidB]

/-- A shape discloses a word: a top when nothing is expanded, else the
exclusive kid of the lowest expanded node. -/
theorem shapeWords_pos : ∀ E ∈ validShapes, 1 ≤ shapeWords E := by
  intro E _
  unfold shapeWords
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h : (376 : Fin 377) ∈ neededH ∅ \ ∅ := by simp [neededH, topSet]
    have := Finset.card_pos.2 ⟨_, h⟩
    omega
  · have he : E.min' hne ∈ E := E.min'_mem hne
    cases hk : kid (E.min' hne) 2 with
    | c k =>
        have h : k ∈ neededC E := (mem_neededC E k).2 (Or.inr ⟨_, he, 2, hk⟩)
        have := Finset.card_pos.2 ⟨k, h⟩
        omega
    | h j =>
        have hjE : j ∉ E := fun h => absurd (E.min'_le j h) (not_le.2 (kid_h_lt hk))
        have h : j ∈ neededH E \ E :=
          Finset.mem_sdiff.2 ⟨(mem_neededH E j).2 (Or.inr ⟨_, he, 2, hk⟩), hjE⟩
        have := Finset.card_pos.2 ⟨j, h⟩
        omega

/-! ## Per-block and full choices -/

/-- A block choice: expanded hash nodes and one position per local chain. -/
abbrev Local := Finset (Fin 377) × (Fin 42 → Fin 25)

def localWords (v : Local) : ℕ := shapeWords v.1

def localChainCost (v : Local) : ℕ := ∑ k ∈ neededC v.1, (24 - (v.2 k).val)

/-- Block reconstruction cost: one compression per expanded hash node plus
the walked chain suffixes. -/
def localCost (v : Local) : ℕ := v.1.card + localChainCost v

/-- Allowed positions: free on needed chains, fixed to `24` elsewhere. -/
def posSet (E : Finset (Fin 377)) (k : Fin 42) : Finset (Fin 25) :=
  if k ∈ neededC E then Finset.univ else {24}

def localSet : Finset Local :=
  (validShapes.sigma fun E => Fintype.piFinset (posSet E)).map
    (Equiv.sigmaEquivProd _ _).toEmbedding

attribute [irreducible] localSet

theorem mem_localSet (v : Local) : v ∈ localSet ↔
    ShapeValid v.1 ∧ ∀ k, k ∉ neededC v.1 → v.2 k = 24 := by
  rw [localSet]
  constructor
  · intro h
    obtain ⟨⟨E, p⟩, hx, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨hE, hp⟩ := Finset.mem_sigma.1 hx
    refine ⟨(mem_validShapes E).1 hE, fun k hk => ?_⟩
    have := Fintype.mem_piFinset.1 hp k
    have hk' : ¬ Needed E (.c k) := by simpa using hk
    simpa [posSet, hk'] using this
  · rintro ⟨hE, hp⟩
    refine Finset.mem_map.2 ⟨⟨v.1, v.2⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
    · exact (mem_validShapes _).2 hE
    · refine Fintype.mem_piFinset.2 fun k => ?_
      by_cases hk : k ∈ neededC v.1
      · simp [posSet, hk]
      · simp [posSet, hk, hp k hk]

/-- A full choice: one block choice per block. -/
abbrev Choice := Fin 1 → Local

def choiceCost (c : Choice) : ℕ := ∑ b, localCost (c b)

def choiceWords (c : Choice) : ℕ := ∑ b, localWords (c b)

/-- Root cost plus the block costs. -/
def reconstructionCost (c : Choice) : ℕ := 1 + choiceCost c

def choiceTuples : Finset Choice := Fintype.piFinset fun _ : Fin 1 => localSet

theorem mem_choiceTuples (c : Choice) : c ∈ choiceTuples ↔ ∀ b, c b ∈ localSet := by
  rw [choiceTuples, Fintype.mem_piFinset]

/-- The supported layer: valid blocks and in-graph cost exactly 82. -/
def supportedChoices : Finset Choice :=
  choiceTuples.filter fun c => choiceCost c = 82

attribute [irreducible] supportedChoices

theorem mem_supportedChoices (c : Choice) : c ∈ supportedChoices ↔
    (∀ b, c b ∈ localSet) ∧ choiceCost c = 82 := by
  rw [supportedChoices, Finset.mem_filter, mem_choiceTuples]

theorem shapeValid_of_supported {c : Choice} (hc : c ∈ supportedChoices) (b : Fin 1) :
    ShapeValid (c b).1 :=
  ((mem_localSet _).1 (((mem_supportedChoices c).1 hc).1 b)).1

theorem canonical_of_supported {c : Choice} (hc : c ∈ supportedChoices) (b : Fin 1)
    (k : Fin 42) (hk : k ∉ neededC (c b).1) : (c b).2 k = 24 :=
  ((mem_localSet _).1 (((mem_supportedChoices c).1 hc).1 b)).2 k hk

theorem reconstructionCost_eq {c : Choice} (hc : c ∈ supportedChoices) :
    reconstructionCost c = 83 := by
  rw [reconstructionCost, ((mem_supportedChoices c).1 hc).2]

theorem choiceWords_le {c : Choice} (hc : c ∈ supportedChoices) : choiceWords c ≤ 42 := by
  have h : ∀ b, localWords (c b) ≤ 42 := fun b =>
    shapeWords_le _ ((mem_validShapes _).2 (shapeValid_of_supported hc b))
  calc choiceWords c ≤ ∑ _b : Fin 1, 42 := Finset.sum_le_sum fun b _ => h b
    _ = 42 := by simp

/-! ## Cost generating number -/

/-- Digit base exceeds the proved bound on all canonical choices of cost at most 82. -/
def digitBase : ℕ := 2 ^ 111

attribute [irreducible] digitBase

def blockGen : ℕ := ∑ v ∈ localSet, digitBase ^ localCost v

attribute [irreducible] blockGen

/-- Generating number of one needed chain: positions `24 - t` steps deep. -/
def chainGen : ℕ := ∑ t : Fin 25, digitBase ^ (24 - t.val)

theorem blockGen_eq : blockGen = dfs digitBase 1 chainGen 377 topMask 0 := by
  rw [← sum_validShapes_eq_dfs]
  unfold blockGen localSet
  rw [Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hfac : ∀ p : Fin 42 → Fin 25,
      digitBase ^ localCost ((Equiv.sigmaEquivProd _ _).toEmbedding ⟨E, p⟩) =
        digitBase ^ E.card *
          ∏ k : Fin 42, (if k ∈ neededC E then digitBase ^ (24 - (p k).val) else 1) := by
    intro p
    simp only [Equiv.toEmbedding_apply, Equiv.sigmaEquivProd_apply, localCost,
      localChainCost]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [Finset.sum_congr rfl fun p _ => hfac p, ← Finset.mul_sum, one_pow, mul_one]
  congr 1
  refine (Finset.prod_univ_sum (posSet E) fun k (t : Fin 25) =>
    if k ∈ neededC E then digitBase ^ (24 - t.val) else 1).symm.trans ?_
  rw [← Finset.prod_const, show (∏ _k ∈ neededC E, chainGen) =
    ∏ k : Fin 42, (if k ∈ neededC E then chainGen else 1) by
      rw [Finset.prod_ite_mem, Finset.univ_inter]]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ neededC E
  · simp [posSet, hk, chainGen]
  · simp [posSet, hk]

theorem card_localSet_eq_dfs : localSet.card = dfs 1 1 25 377 topMask 0 := by
  rw [← sum_validShapes_eq_dfs]
  unfold localSet
  rw [Finset.card_map, Finset.card_sigma]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Fintype.card_piFinset]
  have hpos : ∀ k, (posSet E k).card = if k ∈ neededC E then 25 else 1 := by
    intro k
    by_cases hk : k ∈ neededC E <;> simp [posSet, hk]
  simp_rw [hpos]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  simp


def pathCode13 (b : Fin 13 → Bool) (p : Fin 25) : Nat :=
  (List.ofFn b).countP id + (24 - p.val)

def pathValid13 (n : Fin 14) (b : Fin 13 → Bool) (p : Fin 25) : Prop :=
  (∀ i, n.val ≤ i.val → b i = false) ∧
  (∀ i : Fin 12, i.val + 1 < n.val → b i.castSucc = true → b i.succ = true) ∧
  (0 < n.val → b 0 = false → p = 24)

instance (n b p) : Decidable (pathValid13 n b p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem pathCode13_decode : ∀ n b p, pathValid13 n b p →
    pathCode13 b p < n.val + 25 ∧
    (∀ i : Fin 13, b i = decide (i.val < n.val ∧ n.val ≤ pathCode13 b p + i.val)) ∧
    p.val = 24 - (pathCode13 b p - n.val) := by
  intro n b p hv
  exact CryptoOps.HashH1.decode_spine n b p hv.1 hv.2.1 hv.2.2


def privatePathLen : Fin 42 → Fin 14 := (fun tableIndex : Fin 42 => (if tableIndex.val < 21 then (if tableIndex.val < 10 then (if tableIndex.val < 5 then (if tableIndex.val < 2 then (if tableIndex.val < 1 then 13 else 13) else (if tableIndex.val < 3 then 13 else (if tableIndex.val < 4 then 13 else 13))) else (if tableIndex.val < 7 then (if tableIndex.val < 6 then 13 else 13) else (if tableIndex.val < 8 then 13 else (if tableIndex.val < 9 then 13 else 13)))) else (if tableIndex.val < 15 then (if tableIndex.val < 12 then (if tableIndex.val < 11 then 13 else 13) else (if tableIndex.val < 13 then 13 else (if tableIndex.val < 14 then 13 else 13))) else (if tableIndex.val < 18 then (if tableIndex.val < 16 then 13 else (if tableIndex.val < 17 then 13 else 12)) else (if tableIndex.val < 19 then 12 else (if tableIndex.val < 20 then 11 else 11))))) else (if tableIndex.val < 31 then (if tableIndex.val < 26 then (if tableIndex.val < 23 then (if tableIndex.val < 22 then 10 else 10) else (if tableIndex.val < 24 then 9 else (if tableIndex.val < 25 then 9 else 8))) else (if tableIndex.val < 28 then (if tableIndex.val < 27 then 8 else 7) else (if tableIndex.val < 29 then 7 else (if tableIndex.val < 30 then 6 else 6)))) else (if tableIndex.val < 36 then (if tableIndex.val < 33 then (if tableIndex.val < 32 then 5 else 5) else (if tableIndex.val < 34 then 4 else (if tableIndex.val < 35 then 4 else 3))) else (if tableIndex.val < 39 then (if tableIndex.val < 37 then 3 else (if tableIndex.val < 38 then 2 else 2)) else (if tableIndex.val < 40 then 1 else (if tableIndex.val < 41 then 1 else 0)))))))
def privatePathAt : Fin 42 → Fin 13 → Fin 377 := (fun tableIndex : Fin 42 => (if tableIndex.val < 21 then (if tableIndex.val < 10 then (if tableIndex.val < 5 then (if tableIndex.val < 2 then (if tableIndex.val < 1 then ![364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376] else ![351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363]) else (if tableIndex.val < 3 then ![338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350] else (if tableIndex.val < 4 then ![325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337] else ![312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324]))) else (if tableIndex.val < 7 then (if tableIndex.val < 6 then ![299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311] else ![286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298]) else (if tableIndex.val < 8 then ![273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285] else (if tableIndex.val < 9 then ![260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272] else ![247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259])))) else (if tableIndex.val < 15 then (if tableIndex.val < 12 then (if tableIndex.val < 11 then ![234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246] else ![221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233]) else (if tableIndex.val < 13 then ![208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220] else (if tableIndex.val < 14 then ![195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207] else ![182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194]))) else (if tableIndex.val < 18 then (if tableIndex.val < 16 then ![169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181] else (if tableIndex.val < 17 then ![156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168] else ![144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 0])) else (if tableIndex.val < 19 then ![132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 0] else (if tableIndex.val < 20 then ![121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 0, 0] else ![110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 0, 0]))))) else (if tableIndex.val < 31 then (if tableIndex.val < 26 then (if tableIndex.val < 23 then (if tableIndex.val < 22 then ![100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 0, 0, 0] else ![90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 0, 0, 0]) else (if tableIndex.val < 24 then ![81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 0, 0, 0] else (if tableIndex.val < 25 then ![72, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 0, 0] else ![64, 65, 66, 67, 68, 69, 70, 71, 0, 0, 0, 0, 0]))) else (if tableIndex.val < 28 then (if tableIndex.val < 27 then ![56, 57, 58, 59, 60, 61, 62, 63, 0, 0, 0, 0, 0] else ![49, 50, 51, 52, 53, 54, 55, 0, 0, 0, 0, 0, 0]) else (if tableIndex.val < 29 then ![42, 43, 44, 45, 46, 47, 48, 0, 0, 0, 0, 0, 0] else (if tableIndex.val < 30 then ![36, 37, 38, 39, 40, 41, 0, 0, 0, 0, 0, 0, 0] else ![30, 31, 32, 33, 34, 35, 0, 0, 0, 0, 0, 0, 0])))) else (if tableIndex.val < 36 then (if tableIndex.val < 33 then (if tableIndex.val < 32 then ![25, 26, 27, 28, 29, 0, 0, 0, 0, 0, 0, 0, 0] else ![20, 21, 22, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0]) else (if tableIndex.val < 34 then ![16, 17, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0] else (if tableIndex.val < 35 then ![12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0] else ![9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))) else (if tableIndex.val < 39 then (if tableIndex.val < 37 then ![6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else (if tableIndex.val < 38 then ![4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) else (if tableIndex.val < 40 then ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else (if tableIndex.val < 41 then ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))))))
def privatePathIndex : Fin 377 → Fin 42 := (fun tableIndex : Fin 377 => (if tableIndex.val < 188 then (if tableIndex.val < 94 then (if tableIndex.val < 47 then (if tableIndex.val < 23 then (if tableIndex.val < 11 then (if tableIndex.val < 5 then (if tableIndex.val < 2 then (if tableIndex.val < 1 then 40 else 39) else (if tableIndex.val < 3 then 38 else (if tableIndex.val < 4 then 38 else 37))) else (if tableIndex.val < 8 then (if tableIndex.val < 6 then 37 else (if tableIndex.val < 7 then 36 else 36)) else (if tableIndex.val < 9 then 36 else (if tableIndex.val < 10 then 35 else 35)))) else (if tableIndex.val < 17 then (if tableIndex.val < 14 then (if tableIndex.val < 12 then 35 else (if tableIndex.val < 13 then 34 else 34)) else (if tableIndex.val < 15 then 34 else (if tableIndex.val < 16 then 34 else 33))) else (if tableIndex.val < 20 then (if tableIndex.val < 18 then 33 else (if tableIndex.val < 19 then 33 else 33)) else (if tableIndex.val < 21 then 32 else (if tableIndex.val < 22 then 32 else 32))))) else (if tableIndex.val < 35 then (if tableIndex.val < 29 then (if tableIndex.val < 26 then (if tableIndex.val < 24 then 32 else (if tableIndex.val < 25 then 32 else 31)) else (if tableIndex.val < 27 then 31 else (if tableIndex.val < 28 then 31 else 31))) else (if tableIndex.val < 32 then (if tableIndex.val < 30 then 31 else (if tableIndex.val < 31 then 30 else 30)) else (if tableIndex.val < 33 then 30 else (if tableIndex.val < 34 then 30 else 30)))) else (if tableIndex.val < 41 then (if tableIndex.val < 38 then (if tableIndex.val < 36 then 30 else (if tableIndex.val < 37 then 29 else 29)) else (if tableIndex.val < 39 then 29 else (if tableIndex.val < 40 then 29 else 29))) else (if tableIndex.val < 44 then (if tableIndex.val < 42 then 29 else (if tableIndex.val < 43 then 28 else 28)) else (if tableIndex.val < 45 then 28 else (if tableIndex.val < 46 then 28 else 28)))))) else (if tableIndex.val < 70 then (if tableIndex.val < 58 then (if tableIndex.val < 52 then (if tableIndex.val < 49 then (if tableIndex.val < 48 then 28 else 28) else (if tableIndex.val < 50 then 27 else (if tableIndex.val < 51 then 27 else 27))) else (if tableIndex.val < 55 then (if tableIndex.val < 53 then 27 else (if tableIndex.val < 54 then 27 else 27)) else (if tableIndex.val < 56 then 27 else (if tableIndex.val < 57 then 26 else 26)))) else (if tableIndex.val < 64 then (if tableIndex.val < 61 then (if tableIndex.val < 59 then 26 else (if tableIndex.val < 60 then 26 else 26)) else (if tableIndex.val < 62 then 26 else (if tableIndex.val < 63 then 26 else 26))) else (if tableIndex.val < 67 then (if tableIndex.val < 65 then 25 else (if tableIndex.val < 66 then 25 else 25)) else (if tableIndex.val < 68 then 25 else (if tableIndex.val < 69 then 25 else 25))))) else (if tableIndex.val < 82 then (if tableIndex.val < 76 then (if tableIndex.val < 73 then (if tableIndex.val < 71 then 25 else (if tableIndex.val < 72 then 25 else 24)) else (if tableIndex.val < 74 then 24 else (if tableIndex.val < 75 then 24 else 24))) else (if tableIndex.val < 79 then (if tableIndex.val < 77 then 24 else (if tableIndex.val < 78 then 24 else 24)) else (if tableIndex.val < 80 then 24 else (if tableIndex.val < 81 then 24 else 23)))) else (if tableIndex.val < 88 then (if tableIndex.val < 85 then (if tableIndex.val < 83 then 23 else (if tableIndex.val < 84 then 23 else 23)) else (if tableIndex.val < 86 then 23 else (if tableIndex.val < 87 then 23 else 23))) else (if tableIndex.val < 91 then (if tableIndex.val < 89 then 23 else (if tableIndex.val < 90 then 23 else 22)) else (if tableIndex.val < 92 then 22 else (if tableIndex.val < 93 then 22 else 22))))))) else (if tableIndex.val < 141 then (if tableIndex.val < 117 then (if tableIndex.val < 105 then (if tableIndex.val < 99 then (if tableIndex.val < 96 then (if tableIndex.val < 95 then 22 else 22) else (if tableIndex.val < 97 then 22 else (if tableIndex.val < 98 then 22 else 22))) else (if tableIndex.val < 102 then (if tableIndex.val < 100 then 22 else (if tableIndex.val < 101 then 21 else 21)) else (if tableIndex.val < 103 then 21 else (if tableIndex.val < 104 then 21 else 21)))) else (if tableIndex.val < 111 then (if tableIndex.val < 108 then (if tableIndex.val < 106 then 21 else (if tableIndex.val < 107 then 21 else 21)) else (if tableIndex.val < 109 then 21 else (if tableIndex.val < 110 then 21 else 20))) else (if tableIndex.val < 114 then (if tableIndex.val < 112 then 20 else (if tableIndex.val < 113 then 20 else 20)) else (if tableIndex.val < 115 then 20 else (if tableIndex.val < 116 then 20 else 20))))) else (if tableIndex.val < 129 then (if tableIndex.val < 123 then (if tableIndex.val < 120 then (if tableIndex.val < 118 then 20 else (if tableIndex.val < 119 then 20 else 20)) else (if tableIndex.val < 121 then 20 else (if tableIndex.val < 122 then 19 else 19))) else (if tableIndex.val < 126 then (if tableIndex.val < 124 then 19 else (if tableIndex.val < 125 then 19 else 19)) else (if tableIndex.val < 127 then 19 else (if tableIndex.val < 128 then 19 else 19)))) else (if tableIndex.val < 135 then (if tableIndex.val < 132 then (if tableIndex.val < 130 then 19 else (if tableIndex.val < 131 then 19 else 19)) else (if tableIndex.val < 133 then 18 else (if tableIndex.val < 134 then 18 else 18))) else (if tableIndex.val < 138 then (if tableIndex.val < 136 then 18 else (if tableIndex.val < 137 then 18 else 18)) else (if tableIndex.val < 139 then 18 else (if tableIndex.val < 140 then 18 else 18)))))) else (if tableIndex.val < 164 then (if tableIndex.val < 152 then (if tableIndex.val < 146 then (if tableIndex.val < 143 then (if tableIndex.val < 142 then 18 else 18) else (if tableIndex.val < 144 then 18 else (if tableIndex.val < 145 then 17 else 17))) else (if tableIndex.val < 149 then (if tableIndex.val < 147 then 17 else (if tableIndex.val < 148 then 17 else 17)) else (if tableIndex.val < 150 then 17 else (if tableIndex.val < 151 then 17 else 17)))) else (if tableIndex.val < 158 then (if tableIndex.val < 155 then (if tableIndex.val < 153 then 17 else (if tableIndex.val < 154 then 17 else 17)) else (if tableIndex.val < 156 then 17 else (if tableIndex.val < 157 then 16 else 16))) else (if tableIndex.val < 161 then (if tableIndex.val < 159 then 16 else (if tableIndex.val < 160 then 16 else 16)) else (if tableIndex.val < 162 then 16 else (if tableIndex.val < 163 then 16 else 16))))) else (if tableIndex.val < 176 then (if tableIndex.val < 170 then (if tableIndex.val < 167 then (if tableIndex.val < 165 then 16 else (if tableIndex.val < 166 then 16 else 16)) else (if tableIndex.val < 168 then 16 else (if tableIndex.val < 169 then 16 else 15))) else (if tableIndex.val < 173 then (if tableIndex.val < 171 then 15 else (if tableIndex.val < 172 then 15 else 15)) else (if tableIndex.val < 174 then 15 else (if tableIndex.val < 175 then 15 else 15)))) else (if tableIndex.val < 182 then (if tableIndex.val < 179 then (if tableIndex.val < 177 then 15 else (if tableIndex.val < 178 then 15 else 15)) else (if tableIndex.val < 180 then 15 else (if tableIndex.val < 181 then 15 else 15))) else (if tableIndex.val < 185 then (if tableIndex.val < 183 then 14 else (if tableIndex.val < 184 then 14 else 14)) else (if tableIndex.val < 186 then 14 else (if tableIndex.val < 187 then 14 else 14)))))))) else (if tableIndex.val < 282 then (if tableIndex.val < 235 then (if tableIndex.val < 211 then (if tableIndex.val < 199 then (if tableIndex.val < 193 then (if tableIndex.val < 190 then (if tableIndex.val < 189 then 14 else 14) else (if tableIndex.val < 191 then 14 else (if tableIndex.val < 192 then 14 else 14))) else (if tableIndex.val < 196 then (if tableIndex.val < 194 then 14 else (if tableIndex.val < 195 then 14 else 13)) else (if tableIndex.val < 197 then 13 else (if tableIndex.val < 198 then 13 else 13)))) else (if tableIndex.val < 205 then (if tableIndex.val < 202 then (if tableIndex.val < 200 then 13 else (if tableIndex.val < 201 then 13 else 13)) else (if tableIndex.val < 203 then 13 else (if tableIndex.val < 204 then 13 else 13))) else (if tableIndex.val < 208 then (if tableIndex.val < 206 then 13 else (if tableIndex.val < 207 then 13 else 13)) else (if tableIndex.val < 209 then 12 else (if tableIndex.val < 210 then 12 else 12))))) else (if tableIndex.val < 223 then (if tableIndex.val < 217 then (if tableIndex.val < 214 then (if tableIndex.val < 212 then 12 else (if tableIndex.val < 213 then 12 else 12)) else (if tableIndex.val < 215 then 12 else (if tableIndex.val < 216 then 12 else 12))) else (if tableIndex.val < 220 then (if tableIndex.val < 218 then 12 else (if tableIndex.val < 219 then 12 else 12)) else (if tableIndex.val < 221 then 12 else (if tableIndex.val < 222 then 11 else 11)))) else (if tableIndex.val < 229 then (if tableIndex.val < 226 then (if tableIndex.val < 224 then 11 else (if tableIndex.val < 225 then 11 else 11)) else (if tableIndex.val < 227 then 11 else (if tableIndex.val < 228 then 11 else 11))) else (if tableIndex.val < 232 then (if tableIndex.val < 230 then 11 else (if tableIndex.val < 231 then 11 else 11)) else (if tableIndex.val < 233 then 11 else (if tableIndex.val < 234 then 11 else 10)))))) else (if tableIndex.val < 258 then (if tableIndex.val < 246 then (if tableIndex.val < 240 then (if tableIndex.val < 237 then (if tableIndex.val < 236 then 10 else 10) else (if tableIndex.val < 238 then 10 else (if tableIndex.val < 239 then 10 else 10))) else (if tableIndex.val < 243 then (if tableIndex.val < 241 then 10 else (if tableIndex.val < 242 then 10 else 10)) else (if tableIndex.val < 244 then 10 else (if tableIndex.val < 245 then 10 else 10)))) else (if tableIndex.val < 252 then (if tableIndex.val < 249 then (if tableIndex.val < 247 then 10 else (if tableIndex.val < 248 then 9 else 9)) else (if tableIndex.val < 250 then 9 else (if tableIndex.val < 251 then 9 else 9))) else (if tableIndex.val < 255 then (if tableIndex.val < 253 then 9 else (if tableIndex.val < 254 then 9 else 9)) else (if tableIndex.val < 256 then 9 else (if tableIndex.val < 257 then 9 else 9))))) else (if tableIndex.val < 270 then (if tableIndex.val < 264 then (if tableIndex.val < 261 then (if tableIndex.val < 259 then 9 else (if tableIndex.val < 260 then 9 else 8)) else (if tableIndex.val < 262 then 8 else (if tableIndex.val < 263 then 8 else 8))) else (if tableIndex.val < 267 then (if tableIndex.val < 265 then 8 else (if tableIndex.val < 266 then 8 else 8)) else (if tableIndex.val < 268 then 8 else (if tableIndex.val < 269 then 8 else 8)))) else (if tableIndex.val < 276 then (if tableIndex.val < 273 then (if tableIndex.val < 271 then 8 else (if tableIndex.val < 272 then 8 else 8)) else (if tableIndex.val < 274 then 7 else (if tableIndex.val < 275 then 7 else 7))) else (if tableIndex.val < 279 then (if tableIndex.val < 277 then 7 else (if tableIndex.val < 278 then 7 else 7)) else (if tableIndex.val < 280 then 7 else (if tableIndex.val < 281 then 7 else 7))))))) else (if tableIndex.val < 329 then (if tableIndex.val < 305 then (if tableIndex.val < 293 then (if tableIndex.val < 287 then (if tableIndex.val < 284 then (if tableIndex.val < 283 then 7 else 7) else (if tableIndex.val < 285 then 7 else (if tableIndex.val < 286 then 7 else 6))) else (if tableIndex.val < 290 then (if tableIndex.val < 288 then 6 else (if tableIndex.val < 289 then 6 else 6)) else (if tableIndex.val < 291 then 6 else (if tableIndex.val < 292 then 6 else 6)))) else (if tableIndex.val < 299 then (if tableIndex.val < 296 then (if tableIndex.val < 294 then 6 else (if tableIndex.val < 295 then 6 else 6)) else (if tableIndex.val < 297 then 6 else (if tableIndex.val < 298 then 6 else 6))) else (if tableIndex.val < 302 then (if tableIndex.val < 300 then 5 else (if tableIndex.val < 301 then 5 else 5)) else (if tableIndex.val < 303 then 5 else (if tableIndex.val < 304 then 5 else 5))))) else (if tableIndex.val < 317 then (if tableIndex.val < 311 then (if tableIndex.val < 308 then (if tableIndex.val < 306 then 5 else (if tableIndex.val < 307 then 5 else 5)) else (if tableIndex.val < 309 then 5 else (if tableIndex.val < 310 then 5 else 5))) else (if tableIndex.val < 314 then (if tableIndex.val < 312 then 5 else (if tableIndex.val < 313 then 4 else 4)) else (if tableIndex.val < 315 then 4 else (if tableIndex.val < 316 then 4 else 4)))) else (if tableIndex.val < 323 then (if tableIndex.val < 320 then (if tableIndex.val < 318 then 4 else (if tableIndex.val < 319 then 4 else 4)) else (if tableIndex.val < 321 then 4 else (if tableIndex.val < 322 then 4 else 4))) else (if tableIndex.val < 326 then (if tableIndex.val < 324 then 4 else (if tableIndex.val < 325 then 4 else 3)) else (if tableIndex.val < 327 then 3 else (if tableIndex.val < 328 then 3 else 3)))))) else (if tableIndex.val < 353 then (if tableIndex.val < 341 then (if tableIndex.val < 335 then (if tableIndex.val < 332 then (if tableIndex.val < 330 then 3 else (if tableIndex.val < 331 then 3 else 3)) else (if tableIndex.val < 333 then 3 else (if tableIndex.val < 334 then 3 else 3))) else (if tableIndex.val < 338 then (if tableIndex.val < 336 then 3 else (if tableIndex.val < 337 then 3 else 3)) else (if tableIndex.val < 339 then 2 else (if tableIndex.val < 340 then 2 else 2)))) else (if tableIndex.val < 347 then (if tableIndex.val < 344 then (if tableIndex.val < 342 then 2 else (if tableIndex.val < 343 then 2 else 2)) else (if tableIndex.val < 345 then 2 else (if tableIndex.val < 346 then 2 else 2))) else (if tableIndex.val < 350 then (if tableIndex.val < 348 then 2 else (if tableIndex.val < 349 then 2 else 2)) else (if tableIndex.val < 351 then 2 else (if tableIndex.val < 352 then 1 else 1))))) else (if tableIndex.val < 365 then (if tableIndex.val < 359 then (if tableIndex.val < 356 then (if tableIndex.val < 354 then 1 else (if tableIndex.val < 355 then 1 else 1)) else (if tableIndex.val < 357 then 1 else (if tableIndex.val < 358 then 1 else 1))) else (if tableIndex.val < 362 then (if tableIndex.val < 360 then 1 else (if tableIndex.val < 361 then 1 else 1)) else (if tableIndex.val < 363 then 1 else (if tableIndex.val < 364 then 1 else 0)))) else (if tableIndex.val < 371 then (if tableIndex.val < 368 then (if tableIndex.val < 366 then 0 else (if tableIndex.val < 367 then 0 else 0)) else (if tableIndex.val < 369 then 0 else (if tableIndex.val < 370 then 0 else 0))) else (if tableIndex.val < 374 then (if tableIndex.val < 372 then 0 else (if tableIndex.val < 373 then 0 else 0)) else (if tableIndex.val < 375 then 0 else (if tableIndex.val < 376 then 0 else 0))))))))))
def privatePathDepth : Fin 377 → Fin 13 := (fun tableIndex : Fin 377 => (if tableIndex.val < 188 then (if tableIndex.val < 94 then (if tableIndex.val < 47 then (if tableIndex.val < 23 then (if tableIndex.val < 11 then (if tableIndex.val < 5 then (if tableIndex.val < 2 then (if tableIndex.val < 1 then 0 else 0) else (if tableIndex.val < 3 then 0 else (if tableIndex.val < 4 then 1 else 0))) else (if tableIndex.val < 8 then (if tableIndex.val < 6 then 1 else (if tableIndex.val < 7 then 0 else 1)) else (if tableIndex.val < 9 then 2 else (if tableIndex.val < 10 then 0 else 1)))) else (if tableIndex.val < 17 then (if tableIndex.val < 14 then (if tableIndex.val < 12 then 2 else (if tableIndex.val < 13 then 0 else 1)) else (if tableIndex.val < 15 then 2 else (if tableIndex.val < 16 then 3 else 0))) else (if tableIndex.val < 20 then (if tableIndex.val < 18 then 1 else (if tableIndex.val < 19 then 2 else 3)) else (if tableIndex.val < 21 then 0 else (if tableIndex.val < 22 then 1 else 2))))) else (if tableIndex.val < 35 then (if tableIndex.val < 29 then (if tableIndex.val < 26 then (if tableIndex.val < 24 then 3 else (if tableIndex.val < 25 then 4 else 0)) else (if tableIndex.val < 27 then 1 else (if tableIndex.val < 28 then 2 else 3))) else (if tableIndex.val < 32 then (if tableIndex.val < 30 then 4 else (if tableIndex.val < 31 then 0 else 1)) else (if tableIndex.val < 33 then 2 else (if tableIndex.val < 34 then 3 else 4)))) else (if tableIndex.val < 41 then (if tableIndex.val < 38 then (if tableIndex.val < 36 then 5 else (if tableIndex.val < 37 then 0 else 1)) else (if tableIndex.val < 39 then 2 else (if tableIndex.val < 40 then 3 else 4))) else (if tableIndex.val < 44 then (if tableIndex.val < 42 then 5 else (if tableIndex.val < 43 then 0 else 1)) else (if tableIndex.val < 45 then 2 else (if tableIndex.val < 46 then 3 else 4)))))) else (if tableIndex.val < 70 then (if tableIndex.val < 58 then (if tableIndex.val < 52 then (if tableIndex.val < 49 then (if tableIndex.val < 48 then 5 else 6) else (if tableIndex.val < 50 then 0 else (if tableIndex.val < 51 then 1 else 2))) else (if tableIndex.val < 55 then (if tableIndex.val < 53 then 3 else (if tableIndex.val < 54 then 4 else 5)) else (if tableIndex.val < 56 then 6 else (if tableIndex.val < 57 then 0 else 1)))) else (if tableIndex.val < 64 then (if tableIndex.val < 61 then (if tableIndex.val < 59 then 2 else (if tableIndex.val < 60 then 3 else 4)) else (if tableIndex.val < 62 then 5 else (if tableIndex.val < 63 then 6 else 7))) else (if tableIndex.val < 67 then (if tableIndex.val < 65 then 0 else (if tableIndex.val < 66 then 1 else 2)) else (if tableIndex.val < 68 then 3 else (if tableIndex.val < 69 then 4 else 5))))) else (if tableIndex.val < 82 then (if tableIndex.val < 76 then (if tableIndex.val < 73 then (if tableIndex.val < 71 then 6 else (if tableIndex.val < 72 then 7 else 0)) else (if tableIndex.val < 74 then 1 else (if tableIndex.val < 75 then 2 else 3))) else (if tableIndex.val < 79 then (if tableIndex.val < 77 then 4 else (if tableIndex.val < 78 then 5 else 6)) else (if tableIndex.val < 80 then 7 else (if tableIndex.val < 81 then 8 else 0)))) else (if tableIndex.val < 88 then (if tableIndex.val < 85 then (if tableIndex.val < 83 then 1 else (if tableIndex.val < 84 then 2 else 3)) else (if tableIndex.val < 86 then 4 else (if tableIndex.val < 87 then 5 else 6))) else (if tableIndex.val < 91 then (if tableIndex.val < 89 then 7 else (if tableIndex.val < 90 then 8 else 0)) else (if tableIndex.val < 92 then 1 else (if tableIndex.val < 93 then 2 else 3))))))) else (if tableIndex.val < 141 then (if tableIndex.val < 117 then (if tableIndex.val < 105 then (if tableIndex.val < 99 then (if tableIndex.val < 96 then (if tableIndex.val < 95 then 4 else 5) else (if tableIndex.val < 97 then 6 else (if tableIndex.val < 98 then 7 else 8))) else (if tableIndex.val < 102 then (if tableIndex.val < 100 then 9 else (if tableIndex.val < 101 then 0 else 1)) else (if tableIndex.val < 103 then 2 else (if tableIndex.val < 104 then 3 else 4)))) else (if tableIndex.val < 111 then (if tableIndex.val < 108 then (if tableIndex.val < 106 then 5 else (if tableIndex.val < 107 then 6 else 7)) else (if tableIndex.val < 109 then 8 else (if tableIndex.val < 110 then 9 else 0))) else (if tableIndex.val < 114 then (if tableIndex.val < 112 then 1 else (if tableIndex.val < 113 then 2 else 3)) else (if tableIndex.val < 115 then 4 else (if tableIndex.val < 116 then 5 else 6))))) else (if tableIndex.val < 129 then (if tableIndex.val < 123 then (if tableIndex.val < 120 then (if tableIndex.val < 118 then 7 else (if tableIndex.val < 119 then 8 else 9)) else (if tableIndex.val < 121 then 10 else (if tableIndex.val < 122 then 0 else 1))) else (if tableIndex.val < 126 then (if tableIndex.val < 124 then 2 else (if tableIndex.val < 125 then 3 else 4)) else (if tableIndex.val < 127 then 5 else (if tableIndex.val < 128 then 6 else 7)))) else (if tableIndex.val < 135 then (if tableIndex.val < 132 then (if tableIndex.val < 130 then 8 else (if tableIndex.val < 131 then 9 else 10)) else (if tableIndex.val < 133 then 0 else (if tableIndex.val < 134 then 1 else 2))) else (if tableIndex.val < 138 then (if tableIndex.val < 136 then 3 else (if tableIndex.val < 137 then 4 else 5)) else (if tableIndex.val < 139 then 6 else (if tableIndex.val < 140 then 7 else 8)))))) else (if tableIndex.val < 164 then (if tableIndex.val < 152 then (if tableIndex.val < 146 then (if tableIndex.val < 143 then (if tableIndex.val < 142 then 9 else 10) else (if tableIndex.val < 144 then 11 else (if tableIndex.val < 145 then 0 else 1))) else (if tableIndex.val < 149 then (if tableIndex.val < 147 then 2 else (if tableIndex.val < 148 then 3 else 4)) else (if tableIndex.val < 150 then 5 else (if tableIndex.val < 151 then 6 else 7)))) else (if tableIndex.val < 158 then (if tableIndex.val < 155 then (if tableIndex.val < 153 then 8 else (if tableIndex.val < 154 then 9 else 10)) else (if tableIndex.val < 156 then 11 else (if tableIndex.val < 157 then 0 else 1))) else (if tableIndex.val < 161 then (if tableIndex.val < 159 then 2 else (if tableIndex.val < 160 then 3 else 4)) else (if tableIndex.val < 162 then 5 else (if tableIndex.val < 163 then 6 else 7))))) else (if tableIndex.val < 176 then (if tableIndex.val < 170 then (if tableIndex.val < 167 then (if tableIndex.val < 165 then 8 else (if tableIndex.val < 166 then 9 else 10)) else (if tableIndex.val < 168 then 11 else (if tableIndex.val < 169 then 12 else 0))) else (if tableIndex.val < 173 then (if tableIndex.val < 171 then 1 else (if tableIndex.val < 172 then 2 else 3)) else (if tableIndex.val < 174 then 4 else (if tableIndex.val < 175 then 5 else 6)))) else (if tableIndex.val < 182 then (if tableIndex.val < 179 then (if tableIndex.val < 177 then 7 else (if tableIndex.val < 178 then 8 else 9)) else (if tableIndex.val < 180 then 10 else (if tableIndex.val < 181 then 11 else 12))) else (if tableIndex.val < 185 then (if tableIndex.val < 183 then 0 else (if tableIndex.val < 184 then 1 else 2)) else (if tableIndex.val < 186 then 3 else (if tableIndex.val < 187 then 4 else 5)))))))) else (if tableIndex.val < 282 then (if tableIndex.val < 235 then (if tableIndex.val < 211 then (if tableIndex.val < 199 then (if tableIndex.val < 193 then (if tableIndex.val < 190 then (if tableIndex.val < 189 then 6 else 7) else (if tableIndex.val < 191 then 8 else (if tableIndex.val < 192 then 9 else 10))) else (if tableIndex.val < 196 then (if tableIndex.val < 194 then 11 else (if tableIndex.val < 195 then 12 else 0)) else (if tableIndex.val < 197 then 1 else (if tableIndex.val < 198 then 2 else 3)))) else (if tableIndex.val < 205 then (if tableIndex.val < 202 then (if tableIndex.val < 200 then 4 else (if tableIndex.val < 201 then 5 else 6)) else (if tableIndex.val < 203 then 7 else (if tableIndex.val < 204 then 8 else 9))) else (if tableIndex.val < 208 then (if tableIndex.val < 206 then 10 else (if tableIndex.val < 207 then 11 else 12)) else (if tableIndex.val < 209 then 0 else (if tableIndex.val < 210 then 1 else 2))))) else (if tableIndex.val < 223 then (if tableIndex.val < 217 then (if tableIndex.val < 214 then (if tableIndex.val < 212 then 3 else (if tableIndex.val < 213 then 4 else 5)) else (if tableIndex.val < 215 then 6 else (if tableIndex.val < 216 then 7 else 8))) else (if tableIndex.val < 220 then (if tableIndex.val < 218 then 9 else (if tableIndex.val < 219 then 10 else 11)) else (if tableIndex.val < 221 then 12 else (if tableIndex.val < 222 then 0 else 1)))) else (if tableIndex.val < 229 then (if tableIndex.val < 226 then (if tableIndex.val < 224 then 2 else (if tableIndex.val < 225 then 3 else 4)) else (if tableIndex.val < 227 then 5 else (if tableIndex.val < 228 then 6 else 7))) else (if tableIndex.val < 232 then (if tableIndex.val < 230 then 8 else (if tableIndex.val < 231 then 9 else 10)) else (if tableIndex.val < 233 then 11 else (if tableIndex.val < 234 then 12 else 0)))))) else (if tableIndex.val < 258 then (if tableIndex.val < 246 then (if tableIndex.val < 240 then (if tableIndex.val < 237 then (if tableIndex.val < 236 then 1 else 2) else (if tableIndex.val < 238 then 3 else (if tableIndex.val < 239 then 4 else 5))) else (if tableIndex.val < 243 then (if tableIndex.val < 241 then 6 else (if tableIndex.val < 242 then 7 else 8)) else (if tableIndex.val < 244 then 9 else (if tableIndex.val < 245 then 10 else 11)))) else (if tableIndex.val < 252 then (if tableIndex.val < 249 then (if tableIndex.val < 247 then 12 else (if tableIndex.val < 248 then 0 else 1)) else (if tableIndex.val < 250 then 2 else (if tableIndex.val < 251 then 3 else 4))) else (if tableIndex.val < 255 then (if tableIndex.val < 253 then 5 else (if tableIndex.val < 254 then 6 else 7)) else (if tableIndex.val < 256 then 8 else (if tableIndex.val < 257 then 9 else 10))))) else (if tableIndex.val < 270 then (if tableIndex.val < 264 then (if tableIndex.val < 261 then (if tableIndex.val < 259 then 11 else (if tableIndex.val < 260 then 12 else 0)) else (if tableIndex.val < 262 then 1 else (if tableIndex.val < 263 then 2 else 3))) else (if tableIndex.val < 267 then (if tableIndex.val < 265 then 4 else (if tableIndex.val < 266 then 5 else 6)) else (if tableIndex.val < 268 then 7 else (if tableIndex.val < 269 then 8 else 9)))) else (if tableIndex.val < 276 then (if tableIndex.val < 273 then (if tableIndex.val < 271 then 10 else (if tableIndex.val < 272 then 11 else 12)) else (if tableIndex.val < 274 then 0 else (if tableIndex.val < 275 then 1 else 2))) else (if tableIndex.val < 279 then (if tableIndex.val < 277 then 3 else (if tableIndex.val < 278 then 4 else 5)) else (if tableIndex.val < 280 then 6 else (if tableIndex.val < 281 then 7 else 8))))))) else (if tableIndex.val < 329 then (if tableIndex.val < 305 then (if tableIndex.val < 293 then (if tableIndex.val < 287 then (if tableIndex.val < 284 then (if tableIndex.val < 283 then 9 else 10) else (if tableIndex.val < 285 then 11 else (if tableIndex.val < 286 then 12 else 0))) else (if tableIndex.val < 290 then (if tableIndex.val < 288 then 1 else (if tableIndex.val < 289 then 2 else 3)) else (if tableIndex.val < 291 then 4 else (if tableIndex.val < 292 then 5 else 6)))) else (if tableIndex.val < 299 then (if tableIndex.val < 296 then (if tableIndex.val < 294 then 7 else (if tableIndex.val < 295 then 8 else 9)) else (if tableIndex.val < 297 then 10 else (if tableIndex.val < 298 then 11 else 12))) else (if tableIndex.val < 302 then (if tableIndex.val < 300 then 0 else (if tableIndex.val < 301 then 1 else 2)) else (if tableIndex.val < 303 then 3 else (if tableIndex.val < 304 then 4 else 5))))) else (if tableIndex.val < 317 then (if tableIndex.val < 311 then (if tableIndex.val < 308 then (if tableIndex.val < 306 then 6 else (if tableIndex.val < 307 then 7 else 8)) else (if tableIndex.val < 309 then 9 else (if tableIndex.val < 310 then 10 else 11))) else (if tableIndex.val < 314 then (if tableIndex.val < 312 then 12 else (if tableIndex.val < 313 then 0 else 1)) else (if tableIndex.val < 315 then 2 else (if tableIndex.val < 316 then 3 else 4)))) else (if tableIndex.val < 323 then (if tableIndex.val < 320 then (if tableIndex.val < 318 then 5 else (if tableIndex.val < 319 then 6 else 7)) else (if tableIndex.val < 321 then 8 else (if tableIndex.val < 322 then 9 else 10))) else (if tableIndex.val < 326 then (if tableIndex.val < 324 then 11 else (if tableIndex.val < 325 then 12 else 0)) else (if tableIndex.val < 327 then 1 else (if tableIndex.val < 328 then 2 else 3)))))) else (if tableIndex.val < 353 then (if tableIndex.val < 341 then (if tableIndex.val < 335 then (if tableIndex.val < 332 then (if tableIndex.val < 330 then 4 else (if tableIndex.val < 331 then 5 else 6)) else (if tableIndex.val < 333 then 7 else (if tableIndex.val < 334 then 8 else 9))) else (if tableIndex.val < 338 then (if tableIndex.val < 336 then 10 else (if tableIndex.val < 337 then 11 else 12)) else (if tableIndex.val < 339 then 0 else (if tableIndex.val < 340 then 1 else 2)))) else (if tableIndex.val < 347 then (if tableIndex.val < 344 then (if tableIndex.val < 342 then 3 else (if tableIndex.val < 343 then 4 else 5)) else (if tableIndex.val < 345 then 6 else (if tableIndex.val < 346 then 7 else 8))) else (if tableIndex.val < 350 then (if tableIndex.val < 348 then 9 else (if tableIndex.val < 349 then 10 else 11)) else (if tableIndex.val < 351 then 12 else (if tableIndex.val < 352 then 0 else 1))))) else (if tableIndex.val < 365 then (if tableIndex.val < 359 then (if tableIndex.val < 356 then (if tableIndex.val < 354 then 2 else (if tableIndex.val < 355 then 3 else 4)) else (if tableIndex.val < 357 then 5 else (if tableIndex.val < 358 then 6 else 7))) else (if tableIndex.val < 362 then (if tableIndex.val < 360 then 8 else (if tableIndex.val < 361 then 9 else 10)) else (if tableIndex.val < 363 then 11 else (if tableIndex.val < 364 then 12 else 0)))) else (if tableIndex.val < 371 then (if tableIndex.val < 368 then (if tableIndex.val < 366 then 1 else (if tableIndex.val < 367 then 2 else 3)) else (if tableIndex.val < 369 then 4 else (if tableIndex.val < 370 then 5 else 6))) else (if tableIndex.val < 374 then (if tableIndex.val < 372 then 7 else (if tableIndex.val < 373 then 8 else 9)) else (if tableIndex.val < 375 then 10 else (if tableIndex.val < 376 then 11 else 12))))))))))

theorem privatePath_cover (j : Fin 377) :
    (privatePathDepth j).val < (privatePathLen (privatePathIndex j)).val ∧
    privatePathAt (privatePathIndex j) (privatePathDepth j) = j := by
  revert j
  decide +kernel

theorem privatePath_base (k : Fin 42) (h : 0 < (privatePathLen k).val) :
    kid (privatePathAt k 0) 2 = .c k := by
  revert k
  decide +kernel

theorem privatePath_next (k : Fin 42) (i : Fin 12)
    (h : i.val + 1 < (privatePathLen k).val) :
    kid (privatePathAt k i.succ) 2 = .h (privatePathAt k i.castSucc) := by
  revert k i
  decide +kernel

def localPathFlags (v : Local) (k : Fin 42) : Fin 13 → Bool := fun i =>
  decide (i.val < (privatePathLen k).val ∧ privatePathAt k i ∈ v.1)

theorem localPath_valid (v : Local) (hv : v ∈ localSet) (k : Fin 42) :
    pathValid13 (privatePathLen k) (localPathFlags v k) (v.2 k) := by
  obtain ⟨hs, hp⟩ := (mem_localSet v).1 hv
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp [localPathFlags, show ¬ i.val < (privatePathLen k).val by omega]
  · intro i hi hb
    have hc : privatePathAt k i.castSucc ∈ v.1 := (of_decide_eq_true hb).2
    have hn := (mem_neededH v.1 _).1 (hs hc)
    have hparent : privatePathAt k i.succ ∈ v.1 :=
      (needed_kid_excl_iff v.1 _).1 (by rwa [privatePath_next k i hi])
    exact decide_eq_true (show i.succ.val < (privatePathLen k).val ∧
      privatePathAt k i.succ ∈ v.1 from ⟨hi, hparent⟩)
  · intro hi hb
    apply hp k
    intro hn
    have hparent : privatePathAt k 0 ∈ v.1 :=
      (needed_kid_excl_iff v.1 _).1 (by
        rw [privatePath_base k hi]
        exact (mem_neededC v.1 k).1 hn)
    have htrue : localPathFlags v k 0 = true := by simp [localPathFlags, hi, hparent]
    rw [hb] at htrue
    contradiction

def localPathCode (v : Local) (k : Fin 42) : Nat :=
  pathCode13 (localPathFlags v k) (v.2 k)

theorem localPathCode_injective {v w : Local} (hv : v ∈ localSet) (hw : w ∈ localSet)
    (hc : localPathCode v = localPathCode w) : v = w := by
  have hcode (k : Fin 42) : pathCode13 (localPathFlags v k) (v.2 k) =
      pathCode13 (localPathFlags w k) (w.2 k) := congrFun hc k
  have hdv (k : Fin 42) := pathCode13_decode _ _ _ (localPath_valid v hv k)
  have hdw (k : Fin 42) := pathCode13_decode _ _ _ (localPath_valid w hw k)
  apply Prod.ext
  · ext j
    obtain ⟨hdepth, hslot⟩ := privatePath_cover j
    have hb : localPathFlags v (privatePathIndex j) (privatePathDepth j) =
        localPathFlags w (privatePathIndex j) (privatePathDepth j) := by
      rw [(hdv _).2.1, (hdw _).2.1, hcode]
    simpa [localPathFlags, hdepth, hslot] using hb
  · funext k
    apply Fin.ext
    rw [(hdv k).2.2, (hdw k).2.2, hcode]

def pathPopulationBound : Nat := ∏ k : Fin 42, ((privatePathLen k).val + 25)

theorem card_localSet_path_le : localSet.card ≤ pathPopulationBound := by
  classical
  let f : ↥localSet → (k : Fin 42) → Fin ((privatePathLen k).val + 25) := fun v k =>
    ⟨localPathCode v.val k, (pathCode13_decode _ _ _ (localPath_valid v.val v.property k)).1⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply localPathCode_injective v.property w.property
    funext k
    exact congrArg Fin.val (congrFun h k)
  calc
    localSet.card = Fintype.card ↥localSet := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((k : Fin 42) → Fin ((privatePathLen k).val + 25)) :=
      Fintype.card_le_of_injective f hf
    _ = pathPopulationBound := by simp [pathPopulationBound, Fintype.card_pi]

theorem pathPopulationBound_eq : pathPopulationBound =
    14139808895476386620665349943939923598185965640107627118592000000 := by
  decide +kernel


theorem privatePath_inverse (k : Fin 42) (i : Fin 13)
    (h : i.val < (privatePathLen k).val) :
    privatePathIndex (privatePathAt k i) = k ∧
    privatePathDepth (privatePathAt k i) = i := by
  revert k i
  decide +kernel


theorem privatePath_sum (f : Fin 377 → Nat) :
    (∑ k : Fin 42, ∑ i : Fin 13,
      if i.val < (privatePathLen k).val then f (privatePathAt k i) else 0) = ∑ j, f j := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => privatePathAt p.1 p.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro p hp q hq he
    have hp' := privatePath_inverse p.1 p.2 (Finset.mem_filter.1 hp).2
    have hq' := privatePath_inverse q.1 q.2 (Finset.mem_filter.1 hq).2
    apply Prod.ext
    · exact hp'.1.symm.trans ((congrArg privatePathIndex he).trans hq'.1)
    · exact hp'.2.symm.trans ((congrArg privatePathDepth he).trans hq'.2)
  · intro j _
    exact ⟨(privatePathIndex j, privatePathDepth j),
      Finset.mem_filter.2 ⟨by simp, (privatePath_cover j).1⟩, (privatePath_cover j).2⟩


theorem localPathFlags_count (v : Local) :
    (∑ k : Fin 42, (List.ofFn (localPathFlags v k)).countP id) = v.1.card := by
  have h (b : Fin 13 → Bool) : (List.ofFn b).countP id =
      ∑ i : Fin 13, if b i then 1 else 0 := by
    have hc (l : List Bool) : l.countP id = (l.map fun b => if b then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons b l ih => cases b <;> simp [ih, Nat.add_comm]
    rw [hc, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [h, localPathFlags, decide_eq_true_eq]
  have hs := privatePath_sum (fun j => if j ∈ v.1 then 1 else 0)
  convert hs.trans (by simp : (∑ j : Fin 377, if j ∈ v.1 then 1 else 0) = v.1.card) using 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all


theorem localPathCode_sum (v : Local) (hv : v ∈ localSet) :
    (∑ k : Fin 42, localPathCode v k) = localCost v := by
  have ht : (∑ k ∈ neededC v.1, (24 - (v.2 k).val)) =
      ∑ k : Fin 42, (24 - (v.2 k).val) := by
    apply Finset.sum_subset (Finset.subset_univ (neededC v.1))
    intro k _ hk
    rw [((mem_localSet v).1 hv).2 k hk]
    rfl
  calc
    (∑ k : Fin 42, localPathCode v k) =
        (∑ k : Fin 42, (List.ofFn (localPathFlags v k)).countP id) +
        ∑ k : Fin 42, (24 - (v.2 k).val) := Finset.sum_add_distrib
    _ = v.1.card + ∑ k ∈ neededC v.1, (24 - (v.2 k).val) := by
      rw [localPathFlags_count, ← ht]
    _ = localCost v := rfl


-- Generic stars-and-bars bound, with one slack coordinate for sum ≤ r.
theorem card_cost_layer_le {α : Type*} (T : Finset α) (z : α → Fin 42 → Nat)
    (cost : α → Nat) (r : Nat)
    (hinj : ∀ v ∈ T, ∀ w ∈ T, z v = z w → v = w)
    (hsum : ∀ v ∈ T, ∑ k, z v k = cost v) :
    (T.filter fun v => cost v ≤ r).card ≤ (42 + r).choose r := by
  classical
  let S := T.filter fun v => cost v ≤ r
  let z' (v : ↥S) : Fin 43 → Nat := Fin.cons (r - cost v.val) (z v.val)
  let f (v : ↥S) : Fin 43 →₀ Nat := Finsupp.equivFunOnFinite.symm (z' v)
  have hf (v : ↥S) : f v ∈ (Finset.univ : Finset (Fin 43)).finsuppAntidiag r := by
    apply Finset.mem_finsuppAntidiag.2
    refine ⟨?_, Finset.subset_univ _⟩
    change (∑ k, z' v k) = r
    rw [Fin.sum_cons, hsum v.val (Finset.mem_filter.1 v.property).1]
    exact Nat.sub_add_cancel (Finset.mem_filter.1 v.property).2
  have hi : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply hinj v.val (Finset.mem_filter.1 v.property).1 w.val (Finset.mem_filter.1 w.property).1
    funext k
    exact congrArg (fun p : Fin 43 →₀ Nat => p k.succ) h
  calc
    S.card = (S.attach.image f).card := by simp [Finset.card_image_of_injective _ hi]
    _ ≤ ((Finset.univ : Finset (Fin 43)).finsuppAntidiag r).card :=
      Finset.card_le_card (by intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hx; exact hf v)
    _ = (42 + r).choose r := by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [Finset.card_univ, Fintype.card_fin]
      congr 1
      omega

theorem card_localSet_cost_le (r : Nat) :
    (localSet.filter fun v => localCost v ≤ r).card ≤ (42 + r).choose r :=
  card_cost_layer_le localSet localPathCode localCost r
    (fun _ hv _ hw h => localPathCode_injective hv hw h) localPathCode_sum

theorem card_choiceTuples_cost_le (r : Nat) :
    (choiceTuples.filter fun c => choiceCost c ≤ r).card ≤ (42 + r).choose r := by
  apply card_cost_layer_le choiceTuples (fun c => localPathCode (c 0)) choiceCost r
  · intro v hv w hw h
    have he : v 0 = w 0 := localPathCode_injective
      ((mem_choiceTuples v).1 hv 0) ((mem_choiceTuples w).1 hw 0) h
    funext b
    have hb : b = 0 := Subsingleton.elim _ _
    simpa [hb] using he
  · intro v hv
    simpa [choiceCost] using localPathCode_sum (v 0) ((mem_choiceTuples v).1 hv 0)

theorem card_choiceTuples_cost_lt_small :
    (choiceTuples.filter fun c => choiceCost c ≤ 82).card < 2^111 := by
  apply lt_of_le_of_lt (card_choiceTuples_cost_le 82)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel


theorem card_localSet_le : localSet.card ≤ 2 ^ 377 * 25 ^ 42 := by
  have h := Finset.card_le_univ localSet
  simpa [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun] using h

theorem card_choiceTuples_cost_lt :
    (choiceTuples.filter fun c => choiceCost c ≤ 82).card < digitBase := by
  rw [digitBase]
  exact card_choiceTuples_cost_lt_small

theorem blockGen_pow :
    blockGen ^ 1 = ∑ c ∈ choiceTuples, digitBase ^ choiceCost c := by
  rw [blockGen, ← Fin.prod_const, Finset.prod_univ_sum, choiceTuples]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem digit_sum_pow_truncated {ι : Type*} (T : Finset ι) (e : ι → Nat)
    {B : Nat} (n : Nat) (hB : (T.filter fun x => e x ≤ n).card < B) :
    (∑ x ∈ T, B ^ e x) / B ^ n % B = (T.filter fun x => e x = n).card := by
  have hm : (∑ x ∈ T, B ^ e x) % B ^ (n+1) =
      (∑ x ∈ T.filter (fun x => e x ≤ n), B ^ e x) % B ^ (n+1) := by
    rw [Finset.sum_filter]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : e x ≤ n
    · simp [hx]
    · simp only [hx, if_false, Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow B (by omega))
  have hd := digit_sum_pow (T.filter fun x => e x ≤ n) e n hB
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, hm,
    pow_succ, Nat.mod_mul_right_div_self, hd]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩


theorem card_supportedChoices_eq_digit :
    supportedChoices.card = blockGen ^ 1 / digitBase ^ 82 % digitBase := by
  rw [blockGen_pow, digit_sum_pow_truncated _ _ _ card_choiceTuples_cost_lt, supportedChoices]

theorem digit_from_mod (x b d k y z : Nat) (hk : k = d + 1)
    (hm : x % b^k = y) (hy : y / b^d = z) :
    x^1 / b^d % b = z := by
  subst k
  rw [pow_one, ← Nat.mod_mul_right_div_self, ← pow_succ, hm]
  exact hy

end OptimalOTS.WeightedConstruction.LongChain91
