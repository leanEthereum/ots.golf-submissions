import Submissions.UpperCompressions.HashH1Incidence
open scoped BigOperators

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

/-! ## Block structure -/



def dfs (a u g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, need, needC =>
      if need.testBit n then
        u * dfs a u g n need needC +
          a * newW g needC n * dfs a u g n (need ||| khMask n) (needC ||| kcMask n)
      else dfs a u g n need needC

attribute [irreducible] dfs

/-- Neededness of a hash node under an initial mask and an expanded set. -/
def NdH (need : ℕ) (E : Finset (Fin 377)) (j : Fin 377) : Prop :=
  need.testBit j = true ∨ ∃ e ∈ E, j ∈ kidsH e

def NdC (needC : ℕ) (E : Finset (Fin 377)) (k : Fin 42) : Prop :=
  needC.testBit k = true ∨ ∃ e ∈ E, k ∈ kidsC e

instance (need : ℕ) (E : Finset (Fin 377)) (j : Fin 377) : Decidable (NdH need E j) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (needC : ℕ) (E : Finset (Fin 377)) (k : Fin 42) : Decidable (NdC needC E k) :=
  inferInstanceAs (Decidable (_ ∨ _))

def low (n : ℕ) : Finset (Fin 377) := Finset.univ.filter fun j => j.val < n

/-- Product weight of an expanded set among the nodes below `n`; zero when an
expanded node is not needed. -/
def wt (a u g need needC n : ℕ) (E : Finset (Fin 377)) : ℕ :=
  (∏ j ∈ low n, if j ∈ E then (if NdH need E j then a else 0)
    else (if NdH need E j then u else 1)) *
  ∏ k : Fin 42, if NdC needC E k ∧ needC.testBit k = false then g else 1

theorem dfs_eq (a u g : ℕ) : ∀ n, n ≤ 377 → ∀ need needC,
    dfs a u g n need needC = ∑ E ∈ (low n).powerset, wt a u g need needC n E
  | 0, _, need, needC => by
      have hlow : low 0 = ∅ := by
        ext j
        simp [low]
      rw [hlow, Finset.powerset_empty, Finset.sum_singleton, dfs, wt, hlow,
        Finset.prod_empty, one_mul]
      symm
      refine Finset.prod_eq_one fun k _ => if_neg ?_
      rintro ⟨h | ⟨e, he, _⟩, h'⟩
      · rw [h] at h'
        exact Bool.noConfusion h'
      · exact absurd he (Finset.notMem_empty e)
  | n + 1, hn, need, needC => by
      have ih := dfs_eq a u g n (by omega)
      let jn : Fin 377 := ⟨n, by omega⟩
      have hlow : low (n + 1) = insert jn (low n) := by
        ext j
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          jn, Fin.ext_iff]
        omega
      have hnot : jn ∉ low n := by simp [low, jn]
      have hbelow : ∀ E ∈ (low n).powerset, ∀ e ∈ E, jn ∉ kidsH e := by
        intro E hE e he hk
        have he' := Finset.mem_powerset.1 hE he
        have h1 := kidsH_lt e jn hk
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        have h2 : n < e.val := h1
        omega
      have hself : jn ∉ kidsH jn := fun hk => lt_irrefl _ (kidsH_lt jn jn hk)
      have hE1 : ∀ E ∈ (low n).powerset, wt a u g need needC (n + 1) E =
          (if need.testBit n then u else 1) * wt a u g need needC n E := by
        intro E hE
        have hjE : jn ∉ E := fun h => hnot (Finset.mem_powerset.1 hE h)
        have hnd : NdH need E jn ↔ need.testBit n = true := by
          constructor
          · rintro (h | ⟨e, he, hk⟩)
            · exact h
            · exact absurd hk (hbelow E hE e he)
          · exact Or.inl
        unfold wt
        rw [hlow, Finset.prod_insert hnot, if_neg hjE]
        simp only [hnd]
        ring
      have hE2 : ∀ E ∈ (low n).powerset, wt a u g need needC (n + 1) (insert jn E) =
          ((if need.testBit n then a else 0) * newW g needC n) *
            wt a u g (need ||| khMask n) (needC ||| kcMask n) n E := by
        intro E hE
        have hnd : NdH need (insert jn E) jn ↔ need.testBit n = true := by
          constructor
          · rintro (h | ⟨e, he, hk⟩)
            · exact h
            · rcases Finset.mem_insert.1 he with rfl | he
              · exact absurd hk hself
              · exact absurd hk (hbelow E hE e he)
          · exact Or.inl
        have hndj : ∀ j : Fin 377,
            NdH need (insert jn E) j ↔ NdH (need ||| khMask n) E j := by
          intro j
          have hk := testBit_khMask jn j
          simp only [NdH, Finset.mem_insert, exists_eq_or_imp, Nat.testBit_or,
            Bool.or_eq_true]
          change _ ↔ (_ ∨ (khMask jn).testBit j = true) ∨ _
          rw [hk]
          tauto
        have hndc : ∀ k : Fin 42,
            (if NdC needC (insert jn E) k ∧ needC.testBit k = false then g else 1) =
              (if k ∈ kidsC jn ∧ needC.testBit k = false then g else 1) *
              (if NdC (needC ||| kcMask n) E k ∧
                (needC ||| kcMask n).testBit k = false then g else 1) := by
          intro k
          have hk : (kcMask n).testBit k = true ↔ k ∈ kidsC jn := testBit_kcMask jn k
          simp only [NdC, Finset.mem_insert, exists_eq_or_imp, Nat.testBit_or]
          by_cases h1 : needC.testBit k = true <;> by_cases h2 : k ∈ kidsC jn <;>
            by_cases h3 : ∃ e ∈ E, k ∈ kidsC e <;> simp_all
        have hrest : ∀ j ∈ low n,
            (if j ∈ insert jn E then (if NdH need (insert jn E) j then a else 0)
              else (if NdH need (insert jn E) j then u else 1)) =
            (if j ∈ E then (if NdH (need ||| khMask n) E j then a else 0)
              else (if NdH (need ||| khMask n) E j then u else 1)) := by
          intro j hj
          have hne : j ≠ jn := fun h => hnot (h ▸ hj)
          simp only [Finset.mem_insert, hne, false_or, hndj]
        unfold wt
        rw [hlow, Finset.prod_insert hnot, if_pos (Finset.mem_insert_self _ _),
          Finset.prod_congr rfl hrest]
        have hnw : newW g needC n =
            ∏ k : Fin 42, if k ∈ kidsC jn ∧ needC.testBit k = false then g else 1 :=
          newW_eq g needC jn
        rw [Finset.prod_congr rfl fun k _ => hndc k, Finset.prod_mul_distrib, ← hnw]
        simp only [hnd]
        ring
      rw [hlow, Finset.sum_powerset_insert hnot, Finset.sum_congr rfl hE1,
        Finset.sum_congr rfl hE2, ← Finset.mul_sum, ← Finset.mul_sum, ← ih need needC,
        ← ih (need ||| khMask n) (needC ||| kcMask n), dfs]
      by_cases h : need.testBit n = true <;> simp [h]

theorem low_213 : low 377 = Finset.univ := by
  ext j
  simp [low]

theorem wt_top (a u g : ℕ) (E : Finset (Fin 377)) :
    wt a u g topMask 0 377 E = if ShapeValid E then
      a ^ E.card * u ^ (neededH E \ E).card * g ^ (neededC E).card else 0 := by
  have hH : ∀ j, NdH topMask E j ↔ j ∈ neededH E := by
    intro j
    simp only [NdH, testBit_topMask, neededH, Finset.mem_union, Finset.mem_biUnion]
  have hC : ∀ k : Fin 42, (NdC 0 E k ∧ Nat.testBit 0 k = false) ↔ k ∈ neededC E := by
    intro k
    simp [NdC, neededC]
  unfold wt
  simp only [hH, hC, low_213]
  rw [Finset.prod_ite, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.prod_const]
  have hsd : (Finset.univ.filter fun j => j ∉ E) ∩ neededH E = neededH E \ E := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    tauto
  have hE : (Finset.univ.filter fun j => j ∈ E) = E := by
    ext j
    simp
  rw [hsd, hE]
  split_ifs with hv
  · rw [Finset.prod_congr rfl fun j hj => if_pos (hv hj), Finset.prod_const]
  · obtain ⟨j, hj, hjn⟩ := Finset.not_subset.1 hv
    rw [Finset.prod_eq_zero hj (if_neg hjn), zero_mul, zero_mul]

theorem sum_validShapes_eq_dfs (a u g : ℕ) :
    ∑ E ∈ validShapes, a ^ E.card * u ^ (neededH E \ E).card * g ^ (neededC E).card =
      dfs a u g 377 topMask 0 := by
  rw [dfs_eq a u g 377 le_rfl, low_213, Finset.powerset_univ, validShapes, Finset.sum_filter]
  exact Finset.sum_congr rfl fun E _ => (wt_top a u g E).symm

/-! ## Merged-state evaluation of `dfs`

`dfs` depends only on the bits of `need` below the current level and on the
chain bits that nodes below the level can still read (`chainMask n`).  A
forward pass keeps a list of weighted states, prunes those bits, and merges
equal states; the recursion collapses to at most 419 states per
level. -/

/-- Chain bits read by the nodes below level `n`. -/
def chainMask (i : ℕ) : ℕ := if i < 378 then (if i < 189 then (if i < 94 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 3298534883328) else (if i < 3 then 3848290697216 else (if i < 4 then 4123168604160 else 4123168604160))) else (if i < 8 then (if i < 6 then 4260607557632 else (if i < 7 then 4260607557632 else 4329327034368)) else (if i < 9 then 4329327034368 else (if i < 10 then 4329327034368 else 4363686772736)))) else (if i < 17 then (if i < 14 then (if i < 12 then 4363686772736 else (if i < 13 then 4363686772736 else 4380866641920)) else (if i < 15 then 4380866641920 else (if i < 16 then 4380866641920 else 4380866641920))) else (if i < 20 then (if i < 18 then 4389456576512 else (if i < 19 then 4389456576512 else 4389456576512)) else (if i < 21 then 4389456576512 else (if i < 22 then 4393751543808 else 4393751543808))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 4393751543808 else (if i < 25 then 4393751543808 else 4393751543808)) else (if i < 27 then 4395899027456 else (if i < 28 then 4395899027456 else 4395899027456))) else (if i < 32 then (if i < 30 then 4395899027456 else (if i < 31 then 4395899027456 else 4396972769280)) else (if i < 33 then 4396972769280 else (if i < 34 then 4396972769280 else 4396972769280)))) else (if i < 41 then (if i < 38 then (if i < 36 then 4396972769280 else (if i < 37 then 4396972769280 else 4397509640192)) else (if i < 39 then 4397509640192 else (if i < 40 then 4397509640192 else 4397509640192))) else (if i < 44 then (if i < 42 then 4397509640192 else (if i < 43 then 4397509640192 else 4397778075648)) else (if i < 45 then 4397778075648 else (if i < 46 then 4397778075648 else 4397778075648)))))) else (if i < 70 then (if i < 58 then (if i < 52 then (if i < 49 then (if i < 48 then 4397778075648 else 4397778075648) else (if i < 50 then 4397778075648 else (if i < 51 then 4397912293376 else 4397912293376))) else (if i < 55 then (if i < 53 then 4397912293376 else (if i < 54 then 4397912293376 else 4397912293376)) else (if i < 56 then 4397912293376 else (if i < 57 then 4397912293376 else 4397979402240)))) else (if i < 64 then (if i < 61 then (if i < 59 then 4397979402240 else (if i < 60 then 4397979402240 else 4397979402240)) else (if i < 62 then 4397979402240 else (if i < 63 then 4397979402240 else 4397979402240))) else (if i < 67 then (if i < 65 then 4397979402240 else (if i < 66 then 4398012956672 else 4398012956672)) else (if i < 68 then 4398012956672 else (if i < 69 then 4398012956672 else 4398012956672))))) else (if i < 82 then (if i < 76 then (if i < 73 then (if i < 71 then 4398012956672 else (if i < 72 then 4398012956672 else 4398012956672)) else (if i < 74 then 4398029733888 else (if i < 75 then 4398029733888 else 4398029733888))) else (if i < 79 then (if i < 77 then 4398029733888 else (if i < 78 then 4398029733888 else 4398029733888)) else (if i < 80 then 4398029733888 else (if i < 81 then 4398029733888 else 4398029733888)))) else (if i < 88 then (if i < 85 then (if i < 83 then 4398038122496 else (if i < 84 then 4398038122496 else 4398038122496)) else (if i < 86 then 4398038122496 else (if i < 87 then 4398038122496 else 4398038122496))) else (if i < 91 then (if i < 89 then 4398038122496 else (if i < 90 then 4398038122496 else 4398038122496)) else (if i < 92 then 4398042316800 else (if i < 93 then 4398042316800 else 4398042316800))))))) else (if i < 141 then (if i < 117 then (if i < 105 then (if i < 99 then (if i < 96 then (if i < 95 then 4398042316800 else 4398042316800) else (if i < 97 then 4398042316800 else (if i < 98 then 4398042316800 else 4398042316800))) else (if i < 102 then (if i < 100 then 4398042316800 else (if i < 101 then 4398042316800 else 4398044413952)) else (if i < 103 then 4398044413952 else (if i < 104 then 4398044413952 else 4398044413952)))) else (if i < 111 then (if i < 108 then (if i < 106 then 4398044413952 else (if i < 107 then 4398044413952 else 4398044413952)) else (if i < 109 then 4398044413952 else (if i < 110 then 4398044413952 else 4398044413952))) else (if i < 114 then (if i < 112 then 4398045462528 else (if i < 113 then 4398045462528 else 4398045462528)) else (if i < 115 then 4398045462528 else (if i < 116 then 4398045462528 else 4398045462528))))) else (if i < 129 then (if i < 123 then (if i < 120 then (if i < 118 then 4398045462528 else (if i < 119 then 4398045462528 else 4398045462528)) else (if i < 121 then 4398045462528 else (if i < 122 then 4398045462528 else 4398045986816))) else (if i < 126 then (if i < 124 then 4398045986816 else (if i < 125 then 4398045986816 else 4398045986816)) else (if i < 127 then 4398045986816 else (if i < 128 then 4398045986816 else 4398045986816)))) else (if i < 135 then (if i < 132 then (if i < 130 then 4398045986816 else (if i < 131 then 4398045986816 else 4398045986816)) else (if i < 133 then 4398045986816 else (if i < 134 then 4398046248960 else 4398046248960))) else (if i < 138 then (if i < 136 then 4398046248960 else (if i < 137 then 4398046248960 else 4398046248960)) else (if i < 139 then 4398046248960 else (if i < 140 then 4398046248960 else 4398046248960)))))) else (if i < 165 then (if i < 153 then (if i < 147 then (if i < 144 then (if i < 142 then 4398046248960 else (if i < 143 then 4398046248960 else 4398046248960)) else (if i < 145 then 4398046248960 else (if i < 146 then 4398046380032 else 4398046380032))) else (if i < 150 then (if i < 148 then 4398046380032 else (if i < 149 then 4398046380032 else 4398046380032)) else (if i < 151 then 4398046380032 else (if i < 152 then 4398046380032 else 4398046380032)))) else (if i < 159 then (if i < 156 then (if i < 154 then 4398046380032 else (if i < 155 then 4398046380032 else 4398046380032)) else (if i < 157 then 4398046380032 else (if i < 158 then 4398046445568 else 4398046445568))) else (if i < 162 then (if i < 160 then 4398046445568 else (if i < 161 then 4398046445568 else 4398046445568)) else (if i < 163 then 4398046445568 else (if i < 164 then 4398046445568 else 4398046445568))))) else (if i < 177 then (if i < 171 then (if i < 168 then (if i < 166 then 4398046445568 else (if i < 167 then 4398046445568 else 4398046445568)) else (if i < 169 then 4398046445568 else (if i < 170 then 4398046445568 else 4398046478336))) else (if i < 174 then (if i < 172 then 4398046478336 else (if i < 173 then 4398046478336 else 4398046478336)) else (if i < 175 then 4398046478336 else (if i < 176 then 4398046478336 else 4398046478336)))) else (if i < 183 then (if i < 180 then (if i < 178 then 4398046478336 else (if i < 179 then 4398046478336 else 4398046478336)) else (if i < 181 then 4398046478336 else (if i < 182 then 4398046478336 else 4398046478336))) else (if i < 186 then (if i < 184 then 4398046494720 else (if i < 185 then 4398046494720 else 4398046494720)) else (if i < 187 then 4398046494720 else (if i < 188 then 4398046494720 else 4398046494720)))))))) else (if i < 283 then (if i < 236 then (if i < 212 then (if i < 200 then (if i < 194 then (if i < 191 then (if i < 190 then 4398046494720 else 4398046494720) else (if i < 192 then 4398046494720 else (if i < 193 then 4398046494720 else 4398046494720))) else (if i < 197 then (if i < 195 then 4398046494720 else (if i < 196 then 4398046494720 else 4398046502912)) else (if i < 198 then 4398046502912 else (if i < 199 then 4398046502912 else 4398046502912)))) else (if i < 206 then (if i < 203 then (if i < 201 then 4398046502912 else (if i < 202 then 4398046502912 else 4398046502912)) else (if i < 204 then 4398046502912 else (if i < 205 then 4398046502912 else 4398046502912))) else (if i < 209 then (if i < 207 then 4398046502912 else (if i < 208 then 4398046502912 else 4398046502912)) else (if i < 210 then 4398046507008 else (if i < 211 then 4398046507008 else 4398046507008))))) else (if i < 224 then (if i < 218 then (if i < 215 then (if i < 213 then 4398046507008 else (if i < 214 then 4398046507008 else 4398046507008)) else (if i < 216 then 4398046507008 else (if i < 217 then 4398046507008 else 4398046507008))) else (if i < 221 then (if i < 219 then 4398046507008 else (if i < 220 then 4398046507008 else 4398046507008)) else (if i < 222 then 4398046507008 else (if i < 223 then 4398046509056 else 4398046509056)))) else (if i < 230 then (if i < 227 then (if i < 225 then 4398046509056 else (if i < 226 then 4398046509056 else 4398046509056)) else (if i < 228 then 4398046509056 else (if i < 229 then 4398046509056 else 4398046509056))) else (if i < 233 then (if i < 231 then 4398046509056 else (if i < 232 then 4398046509056 else 4398046509056)) else (if i < 234 then 4398046509056 else (if i < 235 then 4398046509056 else 4398046510080)))))) else (if i < 259 then (if i < 247 then (if i < 241 then (if i < 238 then (if i < 237 then 4398046510080 else 4398046510080) else (if i < 239 then 4398046510080 else (if i < 240 then 4398046510080 else 4398046510080))) else (if i < 244 then (if i < 242 then 4398046510080 else (if i < 243 then 4398046510080 else 4398046510080)) else (if i < 245 then 4398046510080 else (if i < 246 then 4398046510080 else 4398046510080)))) else (if i < 253 then (if i < 250 then (if i < 248 then 4398046510080 else (if i < 249 then 4398046510592 else 4398046510592)) else (if i < 251 then 4398046510592 else (if i < 252 then 4398046510592 else 4398046510592))) else (if i < 256 then (if i < 254 then 4398046510592 else (if i < 255 then 4398046510592 else 4398046510592)) else (if i < 257 then 4398046510592 else (if i < 258 then 4398046510592 else 4398046510592))))) else (if i < 271 then (if i < 265 then (if i < 262 then (if i < 260 then 4398046510592 else (if i < 261 then 4398046510592 else 4398046510848)) else (if i < 263 then 4398046510848 else (if i < 264 then 4398046510848 else 4398046510848))) else (if i < 268 then (if i < 266 then 4398046510848 else (if i < 267 then 4398046510848 else 4398046510848)) else (if i < 269 then 4398046510848 else (if i < 270 then 4398046510848 else 4398046510848)))) else (if i < 277 then (if i < 274 then (if i < 272 then 4398046510848 else (if i < 273 then 4398046510848 else 4398046510848)) else (if i < 275 then 4398046510976 else (if i < 276 then 4398046510976 else 4398046510976))) else (if i < 280 then (if i < 278 then 4398046510976 else (if i < 279 then 4398046510976 else 4398046510976)) else (if i < 281 then 4398046510976 else (if i < 282 then 4398046510976 else 4398046510976))))))) else (if i < 330 then (if i < 306 then (if i < 294 then (if i < 288 then (if i < 285 then (if i < 284 then 4398046510976 else 4398046510976) else (if i < 286 then 4398046510976 else (if i < 287 then 4398046510976 else 4398046511040))) else (if i < 291 then (if i < 289 then 4398046511040 else (if i < 290 then 4398046511040 else 4398046511040)) else (if i < 292 then 4398046511040 else (if i < 293 then 4398046511040 else 4398046511040)))) else (if i < 300 then (if i < 297 then (if i < 295 then 4398046511040 else (if i < 296 then 4398046511040 else 4398046511040)) else (if i < 298 then 4398046511040 else (if i < 299 then 4398046511040 else 4398046511040))) else (if i < 303 then (if i < 301 then 4398046511072 else (if i < 302 then 4398046511072 else 4398046511072)) else (if i < 304 then 4398046511072 else (if i < 305 then 4398046511072 else 4398046511072))))) else (if i < 318 then (if i < 312 then (if i < 309 then (if i < 307 then 4398046511072 else (if i < 308 then 4398046511072 else 4398046511072)) else (if i < 310 then 4398046511072 else (if i < 311 then 4398046511072 else 4398046511072))) else (if i < 315 then (if i < 313 then 4398046511072 else (if i < 314 then 4398046511088 else 4398046511088)) else (if i < 316 then 4398046511088 else (if i < 317 then 4398046511088 else 4398046511088)))) else (if i < 324 then (if i < 321 then (if i < 319 then 4398046511088 else (if i < 320 then 4398046511088 else 4398046511088)) else (if i < 322 then 4398046511088 else (if i < 323 then 4398046511088 else 4398046511088))) else (if i < 327 then (if i < 325 then 4398046511088 else (if i < 326 then 4398046511088 else 4398046511096)) else (if i < 328 then 4398046511096 else (if i < 329 then 4398046511096 else 4398046511096)))))) else (if i < 354 then (if i < 342 then (if i < 336 then (if i < 333 then (if i < 331 then 4398046511096 else (if i < 332 then 4398046511096 else 4398046511096)) else (if i < 334 then 4398046511096 else (if i < 335 then 4398046511096 else 4398046511096))) else (if i < 339 then (if i < 337 then 4398046511096 else (if i < 338 then 4398046511096 else 4398046511096)) else (if i < 340 then 4398046511100 else (if i < 341 then 4398046511100 else 4398046511100)))) else (if i < 348 then (if i < 345 then (if i < 343 then 4398046511100 else (if i < 344 then 4398046511100 else 4398046511100)) else (if i < 346 then 4398046511100 else (if i < 347 then 4398046511100 else 4398046511100))) else (if i < 351 then (if i < 349 then 4398046511100 else (if i < 350 then 4398046511100 else 4398046511100)) else (if i < 352 then 4398046511100 else (if i < 353 then 4398046511102 else 4398046511102))))) else (if i < 366 then (if i < 360 then (if i < 357 then (if i < 355 then 4398046511102 else (if i < 356 then 4398046511102 else 4398046511102)) else (if i < 358 then 4398046511102 else (if i < 359 then 4398046511102 else 4398046511102))) else (if i < 363 then (if i < 361 then 4398046511102 else (if i < 362 then 4398046511102 else 4398046511102)) else (if i < 364 then 4398046511102 else (if i < 365 then 4398046511102 else 4398046511103)))) else (if i < 372 then (if i < 369 then (if i < 367 then 4398046511103 else (if i < 368 then 4398046511103 else 4398046511103)) else (if i < 370 then 4398046511103 else (if i < 371 then 4398046511103 else 4398046511103))) else (if i < 375 then (if i < 373 then 4398046511103 else (if i < 374 then 4398046511103 else 4398046511103)) else (if i < 376 then 4398046511103 else (if i < 377 then 4398046511103 else 4398046511103))))))))) else 4398046511103

theorem chainMask_succ (j : Fin 377) :
    chainMask (j.val + 1) = chainMask j.val ||| kcMask j.val := by
  revert j
  decide +kernel

theorem newW_congr (g y y' n : ℕ) (hn : n < 377)
    (h : ∀ k, (kcMask n).testBit k = true → y.testBit k = y'.testBit k) :
    newW g y n = newW g y' n := by
  have e1 : newW g y n = _ := newW_eq g y ⟨n, hn⟩
  have e2 : newW g y' n = _ := newW_eq g y' ⟨n, hn⟩
  rw [e1, e2]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ kidsC ⟨n, hn⟩
  · rw [h k ((testBit_kcMask ⟨n, hn⟩ k).2 hk)]
  · simp [hk]

theorem dfs_congr (a u g : ℕ) : ∀ n, n ≤ 377 → ∀ x x' y y' : ℕ,
    (∀ k < n, x.testBit k = x'.testBit k) →
    (∀ k, (chainMask n).testBit k = true → y.testBit k = y'.testBit k) →
    dfs a u g n x y = dfs a u g n x' y'
  | 0, _, _, _, _, _, _, _ => by rw [dfs, dfs]
  | n + 1, hn, x, x', y, y', hx, hy => by
      have hcm : ∀ k, (chainMask (n + 1)).testBit k =
          ((chainMask n).testBit k || (kcMask n).testBit k) := fun k => by
        rw [chainMask_succ ⟨n, by omega⟩, Nat.testBit_or]
      have hx' : ∀ k < n, x.testBit k = x'.testBit k := fun k hk => hx k (by omega)
      have hy' : ∀ k, (chainMask n).testBit k = true → y.testBit k = y'.testBit k :=
        fun k hk => hy k (by rw [hcm, hk, Bool.true_or])
      have h1 := dfs_congr a u g n (by omega) x x' y y' hx' hy'
      have h2 := dfs_congr a u g n (by omega) (x ||| khMask n) (x' ||| khMask n)
        (y ||| kcMask n) (y' ||| kcMask n)
        (fun k hk => by rw [Nat.testBit_or, Nat.testBit_or, hx' k hk])
        (fun k hk => by rw [Nat.testBit_or, Nat.testBit_or, hy' k hk])
      have h3 := newW_congr g y y' n (by omega)
        (fun k hk => hy k (by rw [hcm, hk, Bool.or_true]))
      rw [dfs, dfs, hx n (by omega), h1, h2, h3]

abbrev DfsState := ℕ × ℕ × ℕ

/-- Weighted value of a state list `(need, needC, weight)` at level `n`. -/
def stVal (a u g n : ℕ) (L : List DfsState) : ℕ :=
  (L.map fun s => s.2.2 * dfs a u g n s.1 s.2.1).sum

theorem stVal_cons (a u g n : ℕ) (s : DfsState) (L : List DfsState) :
    stVal a u g n (s :: L) = s.2.2 * dfs a u g n s.1 s.2.1 + stVal a u g n L := by
  simp [stVal]

def stStops (u n : ℕ) : List DfsState → List DfsState
  | [] => []
  | (x, y, w) :: L =>
      (x, y, if x.testBit n then w * u else w) :: stStops u n L

def stExpands (a g n : ℕ) : List DfsState → List DfsState
  | [] => []
  | (x, y, w) :: L =>
      if x.testBit n then
        (x ||| khMask n, y ||| kcMask n, w * (a * newW g y n)) :: stExpands a g n L
      else stExpands a g n L

def stStep (a u g n : ℕ) (L : List DfsState) : List DfsState :=
  stStops u n L ++ stExpands a g n L

theorem stVal_append (a u g n : ℕ) (L K : List DfsState) :
    stVal a u g n (L ++ K) = stVal a u g n L + stVal a u g n K := by
  simp [stVal, List.map_append, List.sum_append]

theorem stVal_split (a u g n : ℕ) (L : List DfsState) :
    stVal a u g (n + 1) L =
      stVal a u g n (stStops u n L) + stVal a u g n (stExpands a g n L) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      obtain ⟨x, y, w⟩ := s
      rw [stVal_cons, ih, dfs, stStops, stExpands, stVal_cons]
      by_cases h : x.testBit n = true
      · simp only [h, ↓reduceIte, stVal_cons]
        ring
      · simp only [h, ↓reduceIte, stVal_cons, Bool.false_eq_true]
        omega

theorem stVal_step (a u g n : ℕ) (L : List DfsState) :
    stVal a u g (n + 1) L = stVal a u g n (stStep a u g n L) := by
  rw [stStep, stVal_append, stVal_split]


def stIns (e : DfsState) : List DfsState → List DfsState
  | [] => [e]
  | f :: L => if e.1 = f.1 ∧ e.2.1 = f.2.1 then (f.1, f.2.1, e.2.2 + f.2.2) :: L
      else f :: stIns e L

theorem stVal_ins (a u g n : ℕ) (e : DfsState) (L : List DfsState) :
    stVal a u g n (stIns e L) = e.2.2 * dfs a u g n e.1 e.2.1 + stVal a u g n L := by
  induction L with
  | nil => simp [stIns, stVal]
  | cons f L ih =>
      rw [stIns]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [stVal_cons, stVal_cons, h1, h2]
        dsimp only
        ring
      · rw [stVal_cons, stVal_cons, ih]
        ring

def stCombine (e : DfsState) : List DfsState → List DfsState
  | [] => [e]
  | f :: L =>
      if e.1 = f.1 ∧ e.2.1 = f.2.1 then
        stCombine (f.1, f.2.1, e.2.2 + f.2.2) L
      else e :: stCombine f L

theorem stVal_combine (a u g n : ℕ) (e : DfsState) (L : List DfsState) :
    stVal a u g n (stCombine e L) =
      e.2.2 * dfs a u g n e.1 e.2.1 + stVal a u g n L := by
  induction L generalizing e with
  | nil => simp [stCombine, stVal]
  | cons f L ih =>
      rw [stCombine]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [ih, stVal_cons, h1, h2]
        dsimp only
        ring
      · rw [stVal_cons, stVal_cons, ih]

def stOrder (e f : DfsState) : Bool :=
  e.1 < f.1 || (e.1 == f.1 && e.2.1 ≤ f.2.1)

def stJoin : ℕ → List DfsState → List DfsState → List DfsState
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (x.1, x.2.1, x.2.2 + y.2.2) :: stJoin fuel xs ys
      else if stOrder x y then x :: stJoin fuel xs (y :: ys)
      else y :: stJoin fuel (x :: xs) ys

theorem stVal_join (a u g n fuel : ℕ) (xs ys : List DfsState) :
    stVal a u g n (stJoin fuel xs ys) = stVal a u g n xs + stVal a u g n ys := by
  induction fuel generalizing xs ys with
  | zero => simp [stJoin, stVal]
  | succ fuel ih =>
      cases xs with
      | nil => simp [stJoin, stVal]
      | cons x xs =>
          cases ys with
          | nil => simp [stJoin, stVal]
          | cons y ys =>
              rw [stJoin]
              split_ifs with h ho
              · obtain ⟨h1, h2⟩ := h
                simp only [stVal_cons, ih, h1, h2]
                ring
              · simp only [stVal_cons, ih]
                omega
              · simp only [stVal_cons, ih]
                omega

def stPairRuns : List (List DfsState) → List (List DfsState)
  | x :: y :: rest => stJoin (x.length + y.length) x y :: stPairRuns rest
  | runs => runs

def stTotal (a u g n : ℕ) (runs : List (List DfsState)) : ℕ :=
  (runs.map (stVal a u g n)).sum

theorem stTotal_pair (a u g n : ℕ) : ∀ runs,
    stTotal a u g n (stPairRuns runs) = stTotal a u g n runs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [stPairRuns, stTotal, List.map_cons, List.sum_cons]
      rw [stVal_join, ← stTotal, stTotal_pair, stTotal]
      omega

theorem stVal_flatten (a u g n : ℕ) (runs : List (List DfsState)) :
    stVal a u g n runs.flatten = stTotal a u g n runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
      simpa [stVal, stTotal, List.sum_append] using ih

def stSortRuns : ℕ → List (List DfsState) → List DfsState
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [run] => run
  | fuel + 1, runs => stSortRuns fuel (stPairRuns runs)

theorem stVal_sortRuns (a u g n fuel : ℕ) (runs : List (List DfsState)) :
    stVal a u g n (stSortRuns fuel runs) = stTotal a u g n runs := by
  induction fuel generalizing runs with
  | zero => exact stVal_flatten a u g n runs
  | succ fuel ih =>
      cases runs with
      | nil => rfl
      | cons run rest =>
          cases rest with
          | nil => simp [stSortRuns, stTotal]
          | cons run' rest => rw [stSortRuns, ih, stTotal_pair] <;> simp

def stRunsAux (prev : DfsState) (acc : List DfsState) :
    List DfsState → List (List DfsState)
  | [] => [(prev :: acc).reverse]
  | e :: L => if stOrder prev e then stRunsAux e (prev :: acc) L
      else (prev :: acc).reverse :: stRunsAux e [] L

theorem stVal_reverse (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n L.reverse = stVal a u g n L := by
  simp [stVal, List.map_reverse, List.sum_reverse]

theorem stTotal_runsAux (a u g n : ℕ) (prev : DfsState) (acc L : List DfsState) :
    stTotal a u g n (stRunsAux prev acc L) =
      stVal a u g n (prev :: acc) + stVal a u g n L := by
  induction L generalizing prev acc with
  | nil => simp [stRunsAux, stTotal, stVal, Nat.add_comm]
  | cons e L ih =>
      rw [stRunsAux]
      split
      · rw [ih]
        simp only [stVal_cons]
        omega
      · change stVal a u g n ((prev :: acc).reverse) +
          stTotal a u g n (stRunsAux e [] L) = _
        rw [stVal_reverse, ih]
        simp only [stVal_cons]
        have hz : stVal a u g n [] = 0 := rfl
        rw [hz]
        omega

def stRuns : List DfsState → List (List DfsState)
  | [] => []
  | e :: L => stRunsAux e [] L

theorem stTotal_runs (a u g n : ℕ) (L : List DfsState) :
    stTotal a u g n (stRuns L) = stVal a u g n L := by
  cases L with
  | nil => rfl
  | cons e L =>
      rw [stRuns, stTotal_runsAux, stVal_cons, stVal_cons]
      simp [stVal]

def stSort (L : List DfsState) : List DfsState :=
  stSortRuns L.length (stRuns L)

theorem stVal_sort (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n (stSort L) = stVal a u g n L := by
  rw [stSort, stVal_sortRuns]
  exact stTotal_runs a u g n L

def stMerge (L : List DfsState) : List DfsState :=
  match stSort L with
  | [] => []
  | e :: rest => stCombine e rest

theorem stVal_merge (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n (stMerge L) = stVal a u g n L := by
  rw [← stVal_sort a u g n L]
  cases h : stSort L with
  | nil => simp only [stMerge, h]
  | cons e rest => simp only [stMerge, h, stVal_combine, stVal_cons]

example : stMerge [(4, 2, 7), (1, 3, 4), (4, 2, 9)] =
    [(1, 3, 4), (4, 2, 16)] := by decide +kernel


def stPrune (n : ℕ) (L : List DfsState) : List DfsState :=
  L.map fun s => (s.1 % 2 ^ n, s.2.1 &&& chainMask n, s.2.2)

theorem stVal_prune (a u g n : ℕ) (hn : n ≤ 377) (L : List DfsState) :
    stVal a u g n (stPrune n L) = stVal a u g n L := by
  simp only [stVal, stPrune, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  rw [dfs_congr a u g n hn (s.1 % 2 ^ n) s.1 (s.2.1 &&& chainMask n) s.2.1
    (fun k hk => by simp [Nat.testBit_mod_two_pow, hk])
    (fun k hk => by simp [Nat.testBit_and, hk])]

def stRun (a u g : ℕ) : ℕ → List DfsState → List DfsState
  | 0, L => L
  | n + 1, L => stRun a u g n (stMerge (stPrune n (stStep a u g n L)))

attribute [irreducible] stRun

theorem stVal_run (a u g : ℕ) : ∀ n, n ≤ 377 → ∀ L : List DfsState,
    stVal a u g n L = stVal a u g 0 (stRun a u g n L)
  | 0, _, _ => by rw [stRun]
  | n + 1, hn, L => by
      rw [stVal_step, stRun, ← stVal_run a u g n (by omega), stVal_merge,
        stVal_prune a u g n (by omega)]

theorem stVal_zero (a u g : ℕ) (L : List DfsState) :
    stVal a u g 0 L = (L.map fun s => s.2.2).sum := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [stVal_cons, ih, dfs, mul_one, List.map_cons, List.sum_cons]

theorem dfs_top_eq_run (a u g : ℕ) :
    dfs a u g 377 topMask 0 = ((stRun a u g 377 [(topMask, 0, 1)]).map fun s => s.2.2).sum := by
  rw [← stVal_zero, ← stVal_run a u g 377 le_rfl, stVal_cons]
  simp [stVal]

def stClip (m : ℕ) : List DfsState → List DfsState
  | [] => []
  | s :: L => if s.2.2 % m = 0 then stClip m L
      else (s.1, s.2.1, s.2.2 % m) :: stClip m L

theorem stVal_clip (a u g n m : ℕ) (L : List DfsState) :
    stVal a u g n (stClip m L) % m = stVal a u g n L % m := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      rw [stClip]
      split_ifs with h
      · rw [ih, stVal_cons]
        simp only [Nat.add_mod, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.mod_mod]
      · rw [stVal_cons, stVal_cons]
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ih]

def stRunMod (m a u g : ℕ) : ℕ → List DfsState → List DfsState
  | 0, L => L
  | n + 1, L => stRunMod m a u g n (stMerge (stClip m (stPrune n (stStep a u g n L))))

attribute [irreducible] stRunMod

theorem stVal_runMod (m a u g : ℕ) : ∀ n, n ≤ 377 → ∀ L : List DfsState,
    stVal a u g n L % m = stVal a u g 0 (stRunMod m a u g n L) % m
  | 0, _, _ => by rw [stRunMod]
  | n + 1, hn, L => by
      rw [stVal_step, stRunMod, ← stVal_runMod m a u g n (by omega), stVal_merge,
        stVal_clip, stVal_prune a u g n (by omega)]

theorem dfs_top_mod (m a u g : ℕ) :
    dfs a u g 377 topMask 0 % m =
      ((stRunMod m a u g 377 [(topMask, 0, 1)]).map fun s => s.2.2).sum % m := by
  rw [← stVal_zero, ← stVal_runMod m a u g 377 le_rfl, stVal_cons]
  simp [stVal]

theorem dfs_top_digit_mod (a u g b d : ℕ) :
    dfs a u g 377 topMask 0 / b ^ d % b =
      (((stRunMod (b^(d+1)) a u g 377 [(topMask, 0, 1)]).map fun s => s.2.2).sum %
        b^(d+1)) / b^d := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, dfs_top_mod]


theorem dfs_drop (a u g n k x y : ℕ) (hk : k ≤ n) (hx : x < 2^k) :
    dfs a u g n x y = dfs a u g k x y := by
  induction n with
  | zero =>
      have : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      by_cases hkn : k ≤ n
      · have hbit : x.testBit n = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hkn))
        rw [dfs, hbit]
        exact ih hkn
      · have : k = n + 1 := by omega
        subst k
        rfl

theorem dfs_jump (a u g n k x y : ℕ) (hn : n ≤ 377) (hk : k ≤ n)
    (hx : x % 2^n < 2^k) :
    dfs a u g n x y = dfs a u g k (x % 2^n) (y &&& chainMask k) := by
  calc
    dfs a u g n x y = dfs a u g n (x % 2^n) y :=
      dfs_congr a u g n hn _ _ _ _
        (fun i hi => by simp [Nat.testBit_mod_two_pow, hi]) (fun _ _ => rfl)
    _ = dfs a u g k (x % 2^n) y := dfs_drop a u g n k _ _ hk hx
    _ = dfs a u g k (x % 2^n) (y &&& chainMask k) :=
      dfs_congr a u g k (by omega) _ _ _ _ (fun _ _ => rfl)
        (fun i hi => by simp [Nat.testBit_and, hi])

def memoBounds (p n x y kl kr xl yl xr yr : ℕ) : Bool :=
  p == n+1 && n < 377 && kl ≤ n && kr ≤ n && x.testBit n &&
    xl == x % 2^n && yl == (y &&& chainMask kl) &&
    xr == (x ||| khMask n) % 2^n && yr == ((y ||| kcMask n) &&& chainMask kr) &&
    xl < 2^kl && xr < 2^kr

theorem memoBounds_sound (p n x y kl kr xl yl xr yr : ℕ)
    (h : memoBounds p n x y kl kr xl yl xr yr = true) :
    p = n+1 ∧ n < 377 ∧ kl ≤ n ∧ kr ≤ n ∧ x.testBit n = true ∧
      xl = x % 2^n ∧ yl = (y &&& chainMask kl) ∧
      xr = (x ||| khMask n) % 2^n ∧ yr = ((y ||| kcMask n) &&& chainMask kr) ∧
      xl < 2^kl ∧ xr < 2^kr := by
  simpa only [memoBounds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc] using h

theorem dfs_memo_step (m a g p n x y kl kr xl yl xr yr l r v : ℕ)
    (bounds : memoBounds p n x y kl kr xl yl xr yr = true)
    (left : dfs a 1 g kl xl yl % m = l)
    (right : dfs a 1 g kr xr yr % m = r)
    (arithmetic : (l + a * newW g y n * r) % m = v) :
    dfs a 1 g p x y % m = v := by
  obtain ⟨hp, hn, hkl, hkr, hb, hxl, hyl, hxr, hyr, hl, hr⟩ :=
    memoBounds_sound p n x y kl kr xl yl xr yr bounds
  subst p xl yl xr yr
  simp only [dfs, hb, ↓reduceIte, one_mul]
  rw [dfs_jump a 1 g n kl x y (by omega) hkl hl,
      dfs_jump a 1 g n kr (x ||| khMask n) (y ||| kcMask n) (by omega) hkr hr]
  calc
    _ = (l + a * newW g y n * r) % m := by
      simp only [Nat.add_mod, Nat.mul_mod, left, right, Nat.mod_mod]
    _ = v := arithmetic

structure DfsMemoKey where
  h : Nat
  c : Nat
deriving BEq

instance : Hashable DfsMemoKey where
  hash k := mixHash (mixHash (mixHash (mixHash
    (UInt64.ofNat k.h) (UInt64.ofNat (k.h >>> 64)))
    (UInt64.ofNat (k.h >>> 128))) (UInt64.ofNat (k.h >>> 192)))
    (UInt64.ofNat k.c)

theorem dfs_memo_h_congr (m a g n h h' c v : Nat) (hh : h = h')
    (proof : dfs a 1 g n h' c % m = v) : dfs a 1 g n h c % m = v := by
  subst h
  exact proof

open Lean Meta Elab Tactic in
def memoMaskExpr (h : Nat) : Expr :=
  if h == 0 then mkNatLit 0 else
    mkApp2 (mkConst ``Nat.shiftRight)
      (mkRawNatLit ((h <<< 64) + (hash (DfsMemoKey.mk h 0)).toNat)) (mkNatLit 64)

open Lean Meta Elab Tactic in
structure DfsMemoState where
  cache : Std.HashMap DfsMemoKey (Nat × Lean.Name) := {}
  entries : Nat := 0

open Lean Meta Elab Tactic in
partial def buildDfsMemo (m a g : Nat) (h c : Nat) :
    StateRefT DfsMemoState MetaM (Nat × Expr) := do
  if h == 0 then
    let v := 1 % m
    return (v, ← mkEqRefl (mkRawNatLit v))
  let n := h.log2 + 1
  let c := c &&& chainMask n
  if let some (v, name) := (← get).cache[DfsMemoKey.mk h c]? then
    return (v, mkConst name)
  let j := n - 1
  let lh := h % 2^j
  let rh := (h ||| khMask j) % 2^j
  let kl := if lh == 0 then 0 else lh.log2 + 1
  let kr := if rh == 0 then 0 else rh.log2 + 1
  let lc := c &&& chainMask kl
  let rc := (c ||| kcMask j) &&& chainMask kr
  let (l, lp) ← buildDfsMemo m a g lh c
  let (r, rp) ← buildDfsMemo m a g rh (c ||| kcMask j)
  let v := (l + a * newW g c j * r) % m
  -- A distinct low word gives each large literal a useful expression hash.
  -- Right-shifting removes it, so the kernel checks exactly the same Nat.
  let tag := (← get).entries + 1
  let ve := mkApp2 (mkConst ``Nat.shiftRight)
    (mkRawNatLit ((v <<< 64) + tag)) (mkNatLit 64)
  let le := (← inferType lp).getAppArgs[2]!
  let re := (← inferType rp).getAppArgs[2]!
  let args := (#[m,a,g,n,j,h,c,kl,kr,lh,lc,rh,rc].map mkNatLit)
    |>.set! 5 (memoMaskExpr h) |>.set! 9 (memoMaskExpr lh) |>.set! 11 (memoMaskExpr rh)
  let step := mkAppN (mkConst ``dfs_memo_step) (args ++ #[le,re,ve])
  let bp ← mkEqRefl (mkConst ``Bool.true)
  let ap ← mkEqRefl ve
  let proof := mkAppN step #[bp,lp,rp,ap]
  -- Preserve the helper's exact expression syntax. Rebuilding its remainder
  -- with `Nat.mod` would mismatch the elaborated `%` notation and can force
  -- the kernel to unfold a closed `dfs` while comparing premise types.
  let type ← inferType proof
  let name ← mkAuxDeclName (kind := `_dfs_memo)
  addDecl (.thmDecl {name := name, levelParams := [], type := type, value := proof})
  modify fun s => {cache := s.cache.insert ⟨h,c⟩ (v,name), entries := s.entries+1}
  return (v,mkConst name)

open Lean Meta Elab Tactic in
elab "memo_count" m:num a:num g:num h:num : tactic => do
  let ((_, proof), _) ← withOptions (Elab.async.set · false) do
    (buildDfsMemo m.getNat a.getNat g.getNat h.getNat 0).run {}
  let rhs := (← inferType proof).getAppArgs[2]!
  let heq ← mkEqRefl (mkRawNatLit h.getNat)
  let n := if h.getNat == 0 then 0 else h.getNat.log2 + 1
  let bridge := mkAppN (mkConst ``dfs_memo_h_congr)
    #[mkNatLit m.getNat, mkNatLit a.getNat, mkNatLit g.getNat, mkNatLit n,
      mkNatLit h.getNat, memoMaskExpr h.getNat, mkNatLit 0, rhs, heq, proof]
  closeMainGoalUsing `memo_count fun _ _ => pure bridge


/-! ## Structural disclosure bound -/

end OptimalOTS.WeightedConstruction.LongChain91
