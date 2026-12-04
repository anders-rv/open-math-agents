import OMAReductions.R_oeis_a266121_R1

/-! The repeated-remainder construction for fibbinary multiples appears in OEIS A300867.
Shifting a positive multiple by an even number of bits leaves room for a final `1` and makes
the multiplier as large as desired. -/

namespace OMA.A266121

def repunit : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * repunit n + 1

lemma repunit_add (i j : ℕ) : repunit (i + j) = repunit i + 4 ^ i * repunit j := by
  induction i with
  | zero => simp [repunit]
  | succ i ih => rw [Nat.succ_add, repunit, ih, repunit, pow_succ']; ring

def OddBitsClear (x : ℕ) : Prop := ∀ i : ℕ, x.testBit (2 * i + 1) = false

lemma oddBitsClear_append {x b : ℕ} (hx : OddBitsClear x) (hb : b ≤ 1) :
    OddBitsClear (4 * x + b) := by
  intro i
  cases i with
  | zero =>
    change (4 * x + b).testBit 1 = false
    rw [Nat.testBit_succ, Nat.testBit_zero]
    have h : (4 * x + b) / 2 % 2 = 0 := by omega
    simp [h]
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1).succ.succ by omega,
      Nat.testBit_succ, Nat.testBit_succ]
    have h : (4 * x + b) / 2 / 2 = x := by omega
    rw [h]
    exact hx i

lemma repunit_clear (n : ℕ) : OddBitsClear (repunit n) := by
  induction n with
  | zero => intro i; simp [repunit]
  | succ n ih => exact oddBitsClear_append ih le_rfl

lemma oddBitsClear_shift (n : ℕ) {x : ℕ} (hx : OddBitsClear x) : OddBitsClear (4 ^ n * x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    simpa using oddBitsClear_append ih (Nat.zero_le 1)

lemma fibbinary_of_clear {x : ℕ} (hx : OddBitsClear x) : OMA.S_oeis_a266121.Fibbinary x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · cases j with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1).succ by omega, Nat.testBit_succ (2 * x)]
      have h : 2 * x / 2 = x := by omega
      simp [h, hx j]
  · simp [hx j]

lemma positive_clear_multiple {r : ℕ} (hr : 0 < r) : ∃ k : ℕ, 0 < k ∧ OddBitsClear (r * k) := by
  let f (i : Fin (r + 1)) : Fin r := ⟨repunit i % r, Nat.mod_lt _ hr⟩
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hm : repunit a % r = repunit b % r := congrArg Fin.val heq
  obtain ⟨i, j, hij, hmod⟩ : ∃ i j : ℕ, i < j ∧ repunit i ≡ repunit j [MOD r] := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hab | hba
    · exact ⟨a, b, hab, hm⟩
    · exact ⟨b, a, hba, hm.symm⟩
  let w := 4 ^ i * repunit (j - i)
  have hw : repunit j = repunit i + w := by
    conv_lhs => rw [show j = i + (j - i) by omega, repunit_add]
  have hdvd : r ∣ w := by
    rw [hw, ← add_zero (repunit i)] at hmod
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (repunit i) hmod).symm
  have hpos : 0 < w := by
    have hdiff : 0 < j - i := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdiff.ne'
    simp [w, hn, repunit]
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    have : k = 0 := by omega
    simp [hk, this] at hpos
  · rw [← hk]
    exact oddBitsClear_shift i (repunit_clear (j - i))

end OMA.A266121

open OMA.A266121 in
theorem OMA.solution : OMA.R_oeis_a266121_R1.H1 := by
  intro r hr N
  obtain ⟨k, hk, hclear⟩ := positive_clear_multiple hr
  refine ⟨4 ^ (N + 1) * k, ?_, ?_⟩
  · exact (Nat.lt_succ_self N).trans_le
      ((Nat.lt_pow_self (by decide : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hk))
  · apply fibbinary_of_clear
    rw [show 1 + (4 ^ (N + 1) * k) * r = 4 * (4 ^ N * (r * k)) + 1 by rw [pow_succ']; ring]
    exact oddBitsClear_append (oddBitsClear_shift N hclear) le_rfl
