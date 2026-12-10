import Submissions.UpperRiscvHint.Exec

/-!
# Memory and bit-layout lemmas for the hinted RISC-V verifier

Relates `loadView`, `writeHash`, `hashInput` and `LD` (`getMem`) to the bit-level encodings
(`msgNonceInput`, `decodeSig`, `wotsCompress`, `packRoots`) in `Scheme.lean` and `Program.lean`.
-/

open RiscvZkvm.Rv64 OptimalOTS.Riscv OptimalOTS.RiscvHint

namespace Submissions.UpperRiscvHint

/-! ## Basic `getMem` / `setMem` / `writeWords` / `writeBytesAsWords` lemmas -/

theorem getMem_setReg (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

theorem getMem_setPC (s : MachineState) (v a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl

theorem getMem_setMem (s : MachineState) (a v a' : Word) :
    (s.setMem a v).getMem a' = if a' = a then v else s.getMem a' := by
  unfold MachineState.getMem MachineState.setMem
  simp

theorem getMem_writeWords_ne (s : MachineState) (base : Word) :
    ∀ (ws : List Word) (a : Word),
      (∀ k < ws.length, a ≠ base + BitVec.ofNat 64 (8 * k)) →
      (s.writeWords base ws).getMem a = s.getMem a
  | [], _, _ => rfl
  | w :: ws, a, h => by
      unfold MachineState.writeWords
      rw [getMem_writeWords_ne _ (base + 8) ws a]
      · rw [getMem_setMem, if_neg]
        simpa using h 0 (Nat.zero_lt_succ _)
      · intro k hk
        have h' := h (k + 1) (Nat.succ_lt_succ hk)
        intro heq
        apply h'
        rw [heq, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_add, Nat.add_comm]

theorem getMem_writeWords_at (s : MachineState) (base : Word) :
    ∀ (ws : List Word) (k : ℕ) (hk : k < ws.length),
      ws.length * 8 < 2 ^ 64 →
      (s.writeWords base ws).getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k]
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | w :: ws, 0, _, hlen => by
      unfold MachineState.writeWords
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem_cons_zero]
      rw [show base + 8#64 = base + 8 from rfl, getMem_writeWords_ne _ (base + 8) ws base]
      · rw [getMem_setMem, if_pos rfl]
      · intro j hj heq
        simp only [List.length_cons] at hlen
        bv_omega
  | w :: ws, k + 1, hk, hlen => by
      unfold MachineState.writeWords
      simp only [List.getElem_cons_succ]
      have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_add, Nat.add_comm]
      rw [haddr]
      exact getMem_writeWords_at (s.setMem base w) (base + 8) ws k (Nat.lt_of_succ_lt_succ hk) (by
        simp only [List.length_cons] at hlen; omega)

theorem getMem_writeBytesAsWords_ne (s : MachineState) (base : Word)
    (bs : List (BitVec 8)) (a : Word)
    (h : ∀ k < (bs.length + 7) / 8, a ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  match bs with
  | [] => simp
  | b :: bs =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      rw [getMem_writeBytesAsWords_ne _ (base + 8) ((b :: bs).drop 8) a]
      · rw [getMem_setMem, if_neg]
        have h0 := h 0 (by simp)
        simpa using h0
      · intro k hk
        have hlen : (((b :: bs).drop 8).length + 7) / 8 = ((b :: bs).length + 7) / 8 - 1 := by
          simp only [List.length_drop, List.length_cons]
          omega
        have hk' : k + 1 < ((b :: bs).length + 7) / 8 := by omega
        have h' := h (k + 1) hk'
        intro heq
        apply h'
        rw [heq, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_add, Nat.add_comm]
termination_by bs.length

theorem getMem_writeBytesAsWords_at (s : MachineState) (base : Word)
    (bs : List (BitVec 8)) (k : ℕ)
    (hk : 8 * k < bs.length) (hlen : bs.length + 8 < 2 ^ 64) :
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
      bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  match bs, k with
  | [], _ => exact absurd hk (Nat.not_lt_zero _)
  | b :: bs, 0 =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.drop_zero]
      rw [show base + 8#64 = base + 8 from rfl,
        getMem_writeBytesAsWords_ne _ (base + 8) ((b :: bs).drop 8) base]
      · rw [getMem_setMem, if_pos rfl]
      · intro j hj heq
        simp only [List.length_drop, List.length_cons] at hj hlen
        bv_omega
  | b :: bs, k + 1 =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_add, Nat.add_comm]
      rw [haddr]
      have hk' : 8 * k < ((b :: bs).drop 8).length := by
        simp only [List.length_drop]; omega
      have hlen' : ((b :: bs).drop 8).length + 8 < 2 ^ 64 := by
        simp only [List.length_drop]; omega
      rw [getMem_writeBytesAsWords_at _ (base + 8) ((b :: bs).drop 8) k hk' hlen', List.drop_drop,
        show 8 + 8 * k = 8 * (k + 1) by omega]
termination_by bs.length

/-! ## Bit-level extraction from `bytesToWordLE`, `getByte`, `bytesOfVector`, `bytesOfBits` -/

theorem getLsbD_extractByte (w : Word) (pos : ℕ) (hpos : pos < 8) (k : ℕ) (hk : k < 8) :
    (extractByte w pos).getLsbD k = w.getLsbD (8 * pos + k) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight]
  simp [Nat.mul_comm, Nat.add_comm]

theorem alignToDword_add_of_aligned {base : Word} (halign : base.toNat % 8 = 0)
    (j : ℕ) (hj : j < 8) :
    alignToDword (base + BitVec.ofNat 64 j) = base := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbase : base.toNat < 2 ^ 64 := base.isLt
  have hsum : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  have hdiv : base.toNat + j = 2 ^ 3 * (base.toNat / 8) + j := by omega
  have hbase' : base.toNat = 2 ^ 3 * (base.toNat / 8) := by omega
  by_cases hi3 : i < 3
  · have h7 : (7#64 : Word).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [h7, Bool.not_true, Bool.and_false]
    change false = base.toNat.testBit i
    rw [hbase', Nat.testBit_two_pow_mul, decide_eq_false (by omega), Bool.false_and]
  · have h7 : (7#64 : Word).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : (7 : ℕ) < 2 ^ i := by
        calc 7 < 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_lt_two_pow this]
    rw [h7, Bool.not_false, Bool.and_true]
    change (base + BitVec.ofNat 64 j).toNat.testBit i = base.toNat.testBit i
    rw [hsum, hdiv, Nat.testBit_two_pow_mul_add _ (show j < 2 ^ 3 by omega),
      if_neg (by omega : ¬(i < 3)), hbase', Nat.testBit_two_pow_mul,
      decide_eq_true (by omega : 3 ≤ i), Bool.true_and]
    congr 1; omega

theorem byteOffset_add_of_aligned {base : Word} (halign : base.toNat % 8 = 0)
    (j : ℕ) (hj : j < 8) :
    byteOffset (base + BitVec.ofNat 64 j) = j := by
  unfold byteOffset
  have hbase : base.toNat < 2 ^ 64 := base.isLt
  have hsum : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_and, hsum]
  have h7 : (7#64 : Word).toNat = 2 ^ 3 - 1 := by decide
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem getLsbD_getByte_aligned (s : MachineState) {base : Word} (halign : base.toNat % 8 = 0)
    (j : ℕ) (hj : j < 8) (k : ℕ) (hk : k < 8) :
    (s.getByte (base + BitVec.ofNat 64 j)).getLsbD k = (s.getMem base).getLsbD (8 * j + k) := by
  unfold MachineState.getByte
  rw [alignToDword_add_of_aligned halign j hj, byteOffset_add_of_aligned halign j hj]
  exact getLsbD_extractByte _ j hj k hk

theorem getLsbD_bytesToWordLE (bs : List (BitVec 8)) (t : ℕ) (ht : t < 64) :
    (bytesToWordLE bs).getLsbD t = (bs[t / 8]?.getD 0).getLsbD (t % 8) := by
  unfold bytesToWordLE
  have hge : ∀ (b : BitVec 8) (m : ℕ), 8 ≤ m → b.getLsbD m = false :=
    fun b m hm => BitVec.getLsbD_of_ge b m hm
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, ht,
    decide_true, Bool.true_and]
  have hdiv : t / 8 = 0 ∨ t / 8 = 1 ∨ t / 8 = 2 ∨ t / 8 = 3 ∨
      t / 8 = 4 ∨ t / 8 = 5 ∨ t / 8 = 6 ∨ t / 8 = 7 := by omega
  rcases hdiv with h | h | h | h | h | h | h | h
  · rw [h, show t % 8 = t by omega]
    simp [ht, show t < 8 by omega, show t < 16 by omega, show t < 24 by omega,
      show t < 32 by omega, show t < 40 by omega, show t < 48 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 8 by omega]
    simp [ht, hge _ t (by omega), show ¬(t < 8) by omega, show t - 8 < 64 by omega,
      show t < 16 by omega, show t < 24 by omega, show t < 32 by omega,
      show t < 40 by omega, show t < 48 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 16 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega),
      show ¬(t < 8) by omega, show ¬(t < 16) by omega, show t - 16 < 64 by omega,
      show t < 24 by omega, show t < 32 by omega, show t < 40 by omega,
      show t < 48 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 24 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega), hge _ (t - 16) (by omega),
      show ¬(t < 8) by omega, show ¬(t < 16) by omega, show ¬(t < 24) by omega,
      show t - 24 < 64 by omega, show t < 32 by omega, show t < 40 by omega,
      show t < 48 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 32 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega), hge _ (t - 16) (by omega),
      hge _ (t - 24) (by omega), show ¬(t < 8) by omega, show ¬(t < 16) by omega,
      show ¬(t < 24) by omega, show ¬(t < 32) by omega, show t - 32 < 64 by omega,
      show t < 40 by omega, show t < 48 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 40 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega), hge _ (t - 16) (by omega),
      hge _ (t - 24) (by omega), hge _ (t - 32) (by omega), show ¬(t < 8) by omega,
      show ¬(t < 16) by omega, show ¬(t < 24) by omega, show ¬(t < 32) by omega,
      show ¬(t < 40) by omega, show t - 40 < 64 by omega, show t < 48 by omega,
      show t < 56 by omega]
  · rw [h, show t % 8 = t - 48 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega), hge _ (t - 16) (by omega),
      hge _ (t - 24) (by omega), hge _ (t - 32) (by omega), hge _ (t - 40) (by omega),
      show ¬(t < 8) by omega, show ¬(t < 16) by omega, show ¬(t < 24) by omega,
      show ¬(t < 32) by omega, show ¬(t < 40) by omega, show ¬(t < 48) by omega,
      show t - 48 < 64 by omega, show t < 56 by omega]
  · rw [h, show t % 8 = t - 56 by omega]
    simp [ht, hge _ t (by omega), hge _ (t - 8) (by omega), hge _ (t - 16) (by omega),
      hge _ (t - 24) (by omega), hge _ (t - 32) (by omega), hge _ (t - 40) (by omega),
      hge _ (t - 48) (by omega), show ¬(t < 8) by omega, show ¬(t < 16) by omega,
      show ¬(t < 24) by omega, show ¬(t < 32) by omega, show ¬(t < 40) by omega,
      show ¬(t < 48) by omega, show ¬(t < 56) by omega, show t - 56 < 64 by omega]

theorem getLsbD_bytesOfVector {n : ℕ} (v : BitVec n) (j : ℕ) (hj : j < (n + 7) / 8)
    (k : ℕ) (hk : k < 8) :
    ((bytesOfVector v)[j]?.getD 0).getLsbD k = v.getLsbD (8 * j + k) := by
  unfold bytesOfVector
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
    BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]

theorem getLsbD_bytesOfBits (bits : List Bool) (j : ℕ) (hj : j < (bits.length + 7) / 8)
    (k : ℕ) (hk : k < 8) :
    ((bytesOfBits bits)[j]?.getD 0).getLsbD k = bits[8 * j + k]?.getD false := by
  unfold bytesOfBits
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
    BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hfold : ∀ (m : ℕ), m ≤ 8 →
      ((List.range m).foldl
        (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0) < 2 ^ m ∧
      (((List.range m).foldl
        (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0).testBit k =
        if k < m then bits[j * 8 + k]?.getD false else false) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        obtain ⟨hlt, htb⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set acc := (List.range m).foldl
          (fun n r => n + if bits[j * 8 + r]?.getD false then 2 ^ r else 0) 0
        constructor
        · split_ifs
          · have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
            omega
          · have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        · by_cases hbit : bits[j * 8 + m]?.getD false = true
          · rw [if_pos hbit]
            have hadd : (acc + 2 ^ m).testBit k =
                if k < m then acc.testBit k else if k = m then true else false := by
              rw [show acc + 2 ^ m = 2 ^ m * 1 + acc by omega,
                Nat.testBit_two_pow_mul_add _ hlt]
              by_cases hkm : k < m
              · rw [if_pos hkm, if_pos hkm]
              · rw [if_neg hkm, if_neg hkm]
                by_cases hkeq : k = m
                · subst hkeq; simp
                · rw [if_neg hkeq, Nat.testBit_lt_two_pow]
                  calc 1 = 2 ^ 0 := rfl
                    _ < 2 ^ (k - m) := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [hadd, htb]
            by_cases hkm : k < m
            · rw [if_pos hkm, if_pos (by omega : k < m + 1), if_pos hkm]
            · by_cases hkeq : k = m
              · subst hkeq; simp [hbit]
              · rw [if_neg hkm, if_neg hkeq, if_neg (by omega)]
          · rw [if_neg hbit, Nat.add_zero, htb]
            by_cases hkm : k < m
            · rw [if_pos hkm, if_pos (by omega)]
            · by_cases hkeq : k = m
              · subst hkeq; simp [hbit]
              · rw [if_neg hkm, if_neg (by omega)]
  have := (hfold 8 (le_refl _)).2
  rw [if_pos hk] at this
  conv_rhs => rw [Nat.mul_comm 8 j]
  exact this

/-! ## `readBits` and `hashInput` -/

/-- Read `n` bits from `s` starting at byte address `addr`, LSB first. -/
def readBits (s : MachineState) (addr : Word) (n : ℕ) : BitVec n :=
  OptimalOTS.ofBits n ((List.range n).map fun i =>
    (s.getByte (addr + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8))

theorem hashInput_eq_readBits (s : MachineState) :
    hashInput s = ⟨(s.getReg .x11).toNat, readBits s (s.getReg .x10) (s.getReg .x11).toNat⟩ := rfl

theorem getLsbD_readBits (s : MachineState) (addr : Word) (n i : ℕ) (hi : i < n) :
    (readBits s addr n).getLsbD i =
      (s.getByte (addr + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
  unfold readBits
  rw [getLsbD_ofBits n _ hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem getLsbD_readBits_aligned (s : MachineState) {addr : Word} (halign : addr.toNat % 8 = 0)
    (n i : ℕ) (hi : i < n) :
    (readBits s addr n).getLsbD i =
      (s.getMem (addr + BitVec.ofNat 64 (8 * (i / 64)))).getLsbD (i % 64) := by
  rw [getLsbD_readBits s addr n i hi]
  have haddr : addr + BitVec.ofNat 64 (i / 8) =
      (addr + BitVec.ofNat 64 (8 * (i / 64))) + BitVec.ofNat 64 ((i / 8) % 8) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : 8 * (i / 64) + (i / 8) % 8 = i / 8 := by omega
    rw [← Nat.add_mod, this]
  have halign' : (addr + BitVec.ofNat 64 (8 * (i / 64))).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h264 : 2 ^ 64 % 8 = 0 := by decide
    omega
  rw [haddr, getLsbD_getByte_aligned s halign' ((i / 8) % 8) (by omega) (i % 8) (by omega)]
  congr 1
  omega

/-! ## `writeHash` lemmas -/

theorem getMem_writeHash_ne (s : MachineState) (ans : BitVec OptimalOTS.hashBits) (a : Word)
    (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8)
    (h2 : a ≠ s.getReg .x12 + 16) (h3 : a ≠ s.getReg .x12 + 24) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash
  rw [getMem_setPC]
  apply getMem_writeWords_ne
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simpa

theorem getMem_writeHash_at (s : MachineState) (ans : BitVec OptimalOTS.hashBits)
    (k : ℕ) (hk : k < 4) :
    (writeHash s ans).getMem (s.getReg .x12 + BitVec.ofNat 64 (8 * k)) =
      ans.extractLsb' (64 * k) 64 := by
  unfold writeHash
  rw [getMem_setPC]
  have hlen : ([ans.extractLsb' 0 64, ans.extractLsb' 64 64,
      ans.extractLsb' 128 64, ans.extractLsb' 192 64] : List Word).length * 8 < 2 ^ 64 := by
    simp
  have h := getMem_writeWords_at s (s.getReg .x12)
    [ans.extractLsb' 0 64, ans.extractLsb' 64 64,
     ans.extractLsb' 128 64, ans.extractLsb' 192 64] k (by simpa using hk) hlen
  rw [h]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem readBits_writeHash_160 (s : MachineState) (ans : BitVec OptimalOTS.hashBits)
    (halign : (s.getReg .x12).toNat % 8 = 0) :
    readBits (writeHash s ans) (s.getReg .x12) wordBits = ans.truncate wordBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readBits_aligned _ halign wordBits i hi]
  have hk : i / 64 < 4 := by unfold wordBits at hi; omega
  rw [getMem_writeHash_at s ans (i / 64) hk]
  simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and, show i % 64 < 64 by omega]
  congr 1
  omega

/-! ## `packRoots` from memory -/

theorem readBits_packRoots (s : MachineState) (roots : Fin numChains → BitVec OptimalOTS.hashBits)
    (hmem : ∀ (i : Fin numChains) (k : ℕ), k < 4 →
      s.getMem ((0x400050 : Word) + BitVec.ofNat 64 (32 * i.val + 8 * k)) =
        (roots i).extractLsb' (64 * k) 64) :
    readBits s 0x400050 (numChains * OptimalOTS.hashBits) = packRoots roots := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have halign : (0x400050 : Word).toNat % 8 = 0 := by decide
  rw [getLsbD_readBits_aligned s halign _ t ht]
  set ci : ℕ := t / 256
  set k : ℕ := (t % 256) / 64
  have hci : ci < numChains := by
    unfold numChains OptimalOTS.hashBits at ht
    unfold numChains; omega
  have hk : k < 4 := by omega
  have haddr : (0x400050 : Word) + BitVec.ofNat 64 (8 * (t / 64)) =
      (0x400050 : Word) + BitVec.ofNat 64 (32 * ci + 8 * k) := by
    congr 1; congr 1; omega
  rw [haddr, hmem ⟨ci, hci⟩ k hk]
  simp only [BitVec.getLsbD_extractLsb', show t % 64 < 64 by omega, decide_true, Bool.true_and]
  unfold packRoots
  rw [getLsbD_ofBits _ _ ht]
  have hdt := drop_take_flatMap_finRange numChains OptimalOTS.hashBits
    (fun i => OptimalOTS.toBits (roots i)) (fun i => length_toBits (roots i)) ⟨ci, hci⟩
  have hget : ((List.finRange numChains).flatMap fun i => OptimalOTS.toBits (roots i))[t]?.getD false =
      (OptimalOTS.toBits (roots ⟨ci, hci⟩))[t % 256]?.getD false := by
    have hlt256 : t % 256 < OptimalOTS.hashBits := by unfold OptimalOTS.hashBits; omega
    have h1 := congrArg (fun l => l[t % 256]?.getD false) hdt
    simp only [List.getElem?_take, hlt256, ↓reduceIte, List.getElem?_drop] at h1
    rw [show ci * OptimalOTS.hashBits + t % 256 = t by unfold OptimalOTS.hashBits; omega] at h1
    exact h1
  rw [List.getD_eq_getElem?_getD, hget]
  have hlt256 : t % 256 < (OptimalOTS.toBits (roots ⟨ci, hci⟩)).length := by
    rw [length_toBits]; unfold OptimalOTS.hashBits; omega
  rw [List.getElem?_eq_getElem hlt256, Option.getD_some]
  simp only [OptimalOTS.toBits, List.getElem_ofFn]
  congr 1
  omega

/-! ## Initial memory of `loadView wotsImage pk m view` -/

theorem loadView_getMem_pk (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message) (view : View)
    (k : ℕ) (hk : k < 2) :
    (loadView wotsImage pk m view).getMem (publicKeyBase + BitVec.ofNat 64 (8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  unfold loadView
  simp only [getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [getMem_writeBytesAsWords_at]
      · apply BitVec.eq_of_getLsbD_eq
        intro t ht
        rw [getLsbD_bytesToWordLE _ t ht]
        simp only [BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and]
        rw [List.getElem?_take, if_pos (by omega : t / 8 < 8), List.getElem?_drop]
        have hj : 8 * k + t / 8 < (OptimalOTS.pkBits + 7) / 8 := by
          unfold OptimalOTS.pkBits; omega
        rw [getLsbD_bytesOfVector pk (8 * k + t / 8) hj (t % 8) (by omega)]
        congr 1; omega
      · unfold bytesOfVector OptimalOTS.pkBits; simp; omega
      · unfold bytesOfVector OptimalOTS.pkBits; simp
    · intro j hj heq
      unfold bytesOfVector OptimalOTS.msgBits at hj
      simp only [List.length_map, List.length_range] at hj
      unfold publicKeyBase messageBase at heq
      bv_omega
  · intro j hj heq
    unfold bytesOfBits maxViewBits at hj
    simp only [List.length_map, List.length_range, List.length_take] at hj
    have hj' : j < 131072 := by omega
    unfold publicKeyBase signatureBase at heq
    bv_omega

theorem loadView_readBits_msgNonce (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (view : View) (hlen : view.length = viewBits) :
    readBits (loadView wotsImage pk m view) messageBase 512 =
      msgNonceInput m (decodeSig (wotsCompress view)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have halign : messageBase.toNat % 8 = 0 := by decide
  rw [getLsbD_readBits_aligned _ halign 512 i hi]
  unfold loadView
  simp only [getMem_setReg]
  by_cases him : i < 256
  · -- First 256 bits come from `messageBase` (`m`)
    rw [getMem_writeBytesAsWords_ne]
    · rw [getMem_writeBytesAsWords_at]
      · rw [getLsbD_bytesToWordLE _ (i % 64) (by omega)]
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]
        have hj : 8 * (i / 64) + i % 64 / 8 < (OptimalOTS.msgBits + 7) / 8 := by
          unfold OptimalOTS.msgBits; omega
        rw [getLsbD_bytesOfVector m _ hj (i % 64 % 8) (by omega)]
        change m.getLsbD _ = ((decodeSig (wotsCompress view)).1 ++ m).getLsbD i
        rw [BitVec.getLsbD_append, if_pos (by unfold OptimalOTS.msgBits; omega)]
        congr 1; omega
      · unfold bytesOfVector OptimalOTS.msgBits; simp; omega
      · unfold bytesOfVector OptimalOTS.msgBits; simp
    · intro j hj heq
      unfold bytesOfBits maxViewBits at hj
      simp only [List.length_map, List.length_range, List.length_take] at hj
      have hj' : j < 131072 := by omega
      have h1 := congrArg BitVec.toNat heq
      unfold messageBase signatureBase at h1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      have hm : (0x400010 : Word).toNat = 0x400010 := by decide
      have hs : (0x400030 : Word).toNat = 0x400030 := by decide
      rw [hm, hs] at h1
      omega
  · -- High 256 bits come from `signatureBase` (`view.take 256`)
    have haddr : messageBase + BitVec.ofNat 64 (8 * (i / 64)) =
        signatureBase + BitVec.ofNat 64 (8 * (i / 64 - 4)) := by
      unfold messageBase signatureBase; bv_omega
    rw [haddr, getMem_writeBytesAsWords_at]
    · rw [getLsbD_bytesToWordLE _ (i % 64) (by omega)]
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]
      have htake : view.take maxViewBits = view := List.take_of_length_le (by
        rw [hlen]; decide)
      rw [htake]
      have hj : 8 * (i / 64 - 4) + i % 64 / 8 < (view.length + 7) / 8 := by
        rw [hlen]; unfold viewBits nonceBits numChains; omega
      rw [getLsbD_bytesOfBits view _ hj (i % 64 % 8) (by omega)]
      change _ = ((decodeSig (wotsCompress view)).1 ++ m).getLsbD i
      rw [BitVec.getLsbD_append, if_neg (by unfold OptimalOTS.msgBits; omega)]
      unfold decodeSig wotsCompress
      rw [if_pos hlen]
      dsimp only
      rw [getLsbD_ofBits nonceBits _ (by unfold OptimalOTS.msgBits nonceBits; omega)]
      have htake2 : (view.take nonceBits ++ (List.finRange numChains).flatMap fun j =>
          (view.drop (nonceBits + j.val * 256)).take wordBits).take nonceBits = view.take nonceBits := by
        have hlen1 : (view.take nonceBits).length = nonceBits := by
          rw [List.length_take, hlen]; decide
        rw [List.take_append_of_le_length (le_of_eq hlen1.symm), List.take_of_length_le (le_of_eq hlen1)]
      rw [htake2, List.getD_eq_getElem?_getD, List.getElem?_take,
        if_pos (by unfold OptimalOTS.msgBits nonceBits; omega),
        show 8 * (8 * (i / 64 - 4) + i % 64 / 8) + i % 64 % 8 = i - OptimalOTS.msgBits by
          unfold OptimalOTS.msgBits; omega]
    · unfold bytesOfBits
      have htake : view.take maxViewBits = view := List.take_of_length_le (by rw [hlen]; decide)
      rw [htake]; simp [hlen]; unfold viewBits nonceBits numChains; omega
    · unfold bytesOfBits
      have htake : view.take maxViewBits = view := List.take_of_length_le (by rw [hlen]; decide)
      rw [htake]; simp [hlen]; unfold viewBits nonceBits numChains; omega

theorem loadView_readBits_chain (pk : OptimalOTS.PublicKey) (m : OptimalOTS.Message)
    (view : View) (hlen : view.length = viewBits) (ci : Fin numChains) :
    readBits (loadView wotsImage pk m view) ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci.val)) wordBits =
      (decodeSig (wotsCompress view)).2 ci := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have halign : ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci.val)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hci := ci.isLt
    unfold numChains at hci
    have : (0x400050 : Word).toNat = 0x400050 := by decide
    rw [this]; omega
  rw [getLsbD_readBits_aligned _ halign wordBits i hi]
  unfold loadView
  simp only [getMem_setReg]
  have haddr : ((0x400050 : Word) + BitVec.ofNat 64 (32 * ci.val)) + BitVec.ofNat 64 (8 * (i / 64)) =
      signatureBase + BitVec.ofNat 64 (8 * (4 + 4 * ci.val + i / 64)) := by
    have hci := ci.isLt; unfold numChains at hci
    unfold signatureBase wordBits at *
    bv_omega
  rw [haddr, getMem_writeBytesAsWords_at]
  · rw [getLsbD_bytesToWordLE _ (i % 64) (by omega)]
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]
    have htake : view.take maxViewBits = view := List.take_of_length_le (by rw [hlen]; decide)
    rw [htake]
    have hci := ci.isLt
    have hj : 8 * (4 + 4 * ci.val + i / 64) + i % 64 / 8 < (view.length + 7) / 8 := by
      rw [hlen]; unfold viewBits nonceBits numChains wordBits at *; omega
    rw [getLsbD_bytesOfBits view _ hj (i % 64 % 8) (by omega)]
    unfold decodeSig wotsCompress
    rw [if_pos hlen]
    dsimp only
    rw [getLsbD_ofBits wordBits _ hi]
    have hlen1 : (view.take nonceBits).length = nonceBits := by
      rw [List.length_take, hlen]; decide
    rw [← List.drop_drop, List.drop_append_of_le_length (le_of_eq hlen1.symm),
        List.drop_of_length_le (le_of_eq hlen1), List.nil_append]
    have hblk : ∀ j : Fin numChains, ((view.drop (nonceBits + j.val * 256)).take wordBits).length = wordBits := by
      intro j
      rw [List.length_take, List.length_drop, hlen]
      have := j.isLt; unfold viewBits nonceBits numChains wordBits at *; omega
    rw [drop_take_flatMap_finRange numChains wordBits _ hblk ci]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_drop]
    congr 2
    unfold nonceBits wordBits at *; omega
  · unfold bytesOfBits
    have htake : view.take maxViewBits = view := List.take_of_length_le (by rw [hlen]; decide)
    rw [htake]; simp [hlen]
    have hci := ci.isLt; unfold viewBits nonceBits numChains wordBits at *; omega
  · unfold bytesOfBits
    have htake : view.take maxViewBits = view := List.take_of_length_le (by rw [hlen]; decide)
    rw [htake]; simp [hlen]
    unfold viewBits nonceBits numChains; omega

end Submissions.UpperRiscvHint
