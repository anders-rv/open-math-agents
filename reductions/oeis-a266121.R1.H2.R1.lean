import OMAReductions.R_oeis_a266121_R1

/-!
If the greedy walk reaches arbitrarily large powers of two, it is forced to visit their
neighbors. The same forcing argument propagates to vertices with related odd parts.
Connectivity on the odd parts congruent to 1 modulo 4 then ensures that every odd vertex
in that residue occurs. Euler's theorem provides infinitely many crossing neighbors for
each odd vertex in the other residue, and arbitrarily large odd fibbinary multipliers
supply the even vertices. The repunit construction uses the same basic arithmetic as
OEIS A300867.
-/

namespace FibbinaryReductionBits

open OMA.S_oeis_a266121

lemma fibbinary_bit (b : Bool) (x : ℕ) :
    Fibbinary (Nat.bit b x) ↔ (x &&& Nat.bit b x) = 0 := by
  unfold Fibbinary
  rw [show 2 * Nat.bit b x = Nat.bit false (Nat.bit b x) by simp [Nat.bit_false], Nat.land_bit]
  simp [Nat.bit_false]

lemma fibbinary_double (x : ℕ) : Fibbinary (2 * x) ↔ Fibbinary x := by
  simpa only [Nat.bit_false, Fibbinary] using fibbinary_bit false x

lemma fibbinary_append_one (x : ℕ) : Fibbinary (4 * x + 1) ↔ Fibbinary x := by
  have append : 4 * x + 1 = Nat.bit true (Nat.bit false x) := by
    simp only [Nat.bit_true, Nat.bit_false]
    omega
  rw [append, fibbinary_bit, Nat.land_bit]
  simp [Fibbinary]

lemma fibbinary_shift (e x : ℕ) : Fibbinary (2 ^ e * x) ↔ Fibbinary x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, fibbinary_double, ih]

lemma fibbinary_shift_add_one {e : ℕ} (he : 2 ≤ e) (x : ℕ) :
    Fibbinary (1 + 2 ^ e * x) ↔ Fibbinary x := by
  have split : e = 2 + (e - 2) := by omega
  rw [split, pow_add]
  change Fibbinary (1 + (4 * 2 ^ (e - 2)) * x) ↔ Fibbinary x
  rw [add_comm, mul_assoc, fibbinary_append_one, fibbinary_shift]

end FibbinaryReductionBits

open Filter OMA.S_oeis_a266121 OMA.R_oeis_a266121_R1

namespace FibbinaryReductionGreedy

private theorem a_succ_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  have hk : k < (terms k).length := by rw [terms_length]; omega
  calc
    a (k + 1) = (terms (k + 1)).reverse.getD k 0 := by simp [a]
    _ = (terms k).reverse.getD k 0 :=
      terms_rev_getD (Nat.le_succ k) (Nat.lt_succ_self k)
    _ = (terms k).headD 0 := by
      rw [List.getD_reverse k hk, List.headD_eq_getD, terms_length]
      simp

private theorem occurs_of_mem_terms {m k : ℕ} (h : m ∈ terms k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction k with
  | zero =>
    have h' : m = 1 := by simpa [terms] using h
    exact ⟨1, le_rfl, by simpa [a_succ_head, terms] using h'.symm⟩
  | succ k ih =>
    change m ∈ (terms (k + 1)).headD 0 :: terms k at h
    rcases List.mem_cons.mp h with he | hm
    · exact ⟨k + 1 + 1, by omega, (a_succ_head (k + 1)).trans he.symm⟩
    · exact ih hm

private theorem positive_index_injective (available : OMA.R_oeis_a266121_R1.H1) :
    Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j h
  let N := i + j + 2
  have hi : i < (terms N).reverse.length := by
    rw [List.length_reverse, terms_length]
    dsimp [N]
    omega
  have hj : j < (terms N).reverse.length := by
    rw [List.length_reverse, terms_length]
    dsimp [N]
    omega
  have ei : a (i + 1) = (terms N).reverse[i] := by
    rw [a_eq (by omega) (by dsimp [N]; omega : i + 1 ≤ N), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hi]
  have ej : a (j + 1) = (terms N).reverse[j] := by
    rw [a_eq (by omega) (by dsimp [N]; omega : j + 1 ≤ N), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hj]
  change a (i + 1) = a (j + 1) at h
  rw [ei, ej] at h
  exact ((List.nodup_reverse.mpr (terms_inv available N).1).getElem_inj_iff).mp h

theorem forced_occurrence (available : OMA.R_oeis_a266121_R1.H1) {m : ℕ} (hm : 0 < m)
    (vis : ∀ B : ℕ, ∃ y : ℕ, B < y ∧ (∃ n : ℕ, 1 ≤ n ∧ a n = y) ∧
      Fibbinary (1 + y * m)) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_contra hmiss
  have ht : Tendsto (fun i : ℕ => a (i + 1)) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using (positive_index_injective available).tendsto_cofinite
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp ht (m + 1)
  obtain ⟨y, hy, ⟨n, hn, hny⟩, hadj⟩ := vis (terms T).sum
  have hindex : T < n := by
    by_contra! hle
    have hlen : n - 1 < (terms T).reverse.length := by
      rw [List.length_reverse, terms_length]
      omega
    rw [a_eq hn hle, List.getD_eq_getElem _ _ hlen] at hny
    have hmem : y ∈ terms T := List.mem_reverse.mp (hny ▸ List.getElem_mem hlen)
    exact (not_le_of_gt hy) (List.le_sum_of_mem hmem)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hnxt : a (k + 1 + 1) ≤ m := by
    rw [a_succ_head]
    change next (terms k) ≤ m
    apply Nat.sInf_le
    refine ⟨hm, fun hmem => hmiss (occurs_of_mem_terms hmem), ?_⟩
    rw [← a_succ_head, hny, mul_comm]
    exact hadj
  exact (not_le_of_gt (hT (k + 1) (by omega))) hnxt

end FibbinaryReductionGreedy

namespace FibbinaryReductionArith

open OMA.S_oeis_a266121

lemma odd_bits_append {x b : ℕ} (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false)
    (hb : b ≤ 1) : ∀ i : ℕ, (4 * x + b).testBit (2 * i + 1) = false := by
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
    simpa only [h] using hx i

lemma fibbinary_of_odd_bits_clear {x : ℕ} (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    Fibbinary x := by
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

lemma four_repunit (t : ℕ) : ∃ s : ℕ, 4 ^ t = 1 + 3 * s ∧
    (t = 0 ∨ Odd s) ∧ (∀ i : ℕ, s.testBit (2 * i + 1) = false) := by
  induction t with
  | zero => exact ⟨0, by decide, .inl rfl, by simp⟩
  | succ t ih =>
    obtain ⟨s, hs, _, ht⟩ := ih
    refine ⟨4 * s + 1, ?_, .inr ⟨2 * s, by omega⟩, odd_bits_append ht le_rfl⟩
    rw [pow_succ', hs]
    ring

lemma large_power_four (m B : ℕ) (hm : 0 < m) (hodd : Odd m) :
    ∃ t x : ℕ, 0 < t ∧ B < x ∧ 4 ^ t = 1 + 3 * (m * x) := by
  let C := 3 * m * B + 1
  let t := (3 * m).totient * C
  have hco : Nat.Coprime 4 (3 * m) := by
    have htwo := (show Odd (3 * m) from (by decide : Odd 3).mul hodd).coprime_two_left
    simpa using htwo.pow_left 2
  have htpos : 0 < (3 * m).totient := Nat.totient_pos.mpr (by positivity)
  have ht : C ≤ t := Nat.le_mul_of_pos_left _ htpos
  have hC : 0 < C := by dsimp [C]; omega
  have htzero : 0 < t := hC.trans_le ht
  have hlarge : C < 4 ^ t := ht.trans_lt (Nat.lt_pow_self (by decide))
  have hcong : 4 ^ t ≡ 1 [MOD 3 * m] := by
    simpa [t, pow_mul] using (Nat.ModEq.pow_totient hco).pow C
  have hpowpos : 0 < (4 : ℕ) ^ t := by positivity
  have hd : 3 * m ∣ 4 ^ t - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 ^ t)).mp hcong.symm
  obtain ⟨x, hx⟩ := hd
  have hform : 4 ^ t = 1 + 3 * m * x := by omega
  refine ⟨t, x, htzero, ?_, by simpa only [mul_assoc] using hform⟩
  by_contra! hb
  have hbound := Nat.mul_le_mul_left (3 * m) hb
  dsimp [C] at hlarge
  omega

lemma fibbinary_odd_multiple (m B : ℕ) (hm : 0 < m) (hodd : Odd m) :
    ∃ x : ℕ, B < x ∧ Odd x ∧ Fibbinary (m * x) := by
  obtain ⟨t, x, ht, hx, hpower⟩ := large_power_four m B hm hodd
  obtain ⟨s, hs, hsodd, hsbits⟩ := four_repunit t
  have heq : m * x = s := by omega
  have hoddprod : Odd (m * x) := heq ▸ hsodd.resolve_left ht.ne'
  exact ⟨x, hx, (Nat.odd_mul.mp hoddprod).2, fibbinary_of_odd_bits_clear (heq ▸ hsbits)⟩

lemma fibbinary_opposite_neighbor (m B : ℕ) (hm : 0 < m) (hmod : m % 4 = 3) :
    ∃ x : ℕ, B < x ∧ x % 4 = 1 ∧ Fibbinary (1 + m * x) := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, x, ht, hx, hpower⟩ := large_power_four m B hm hodd
  have heq : 1 + m * (3 * x) = 4 ^ t := by rw [hpower]; ring
  refine ⟨3 * x, by omega, ?_, ?_⟩
  · have htmod : 4 ^ t % 4 = 0 := by
      cases t with
      | zero => omega
      | succ t => simp [pow_succ]
    have hmprod := congrArg (· % 4) heq
    rw [htmod, Nat.add_mod, Nat.mul_mod m, hmod] at hmprod
    omega
  · rw [heq]
    apply fibbinary_of_odd_bits_clear
    intro i
    rw [show (4 : ℕ) ^ t = 2 ^ (2 * t) by norm_num [pow_mul]]
    exact Nat.testBit_two_pow_of_ne (by omega)

end FibbinaryReductionArith

namespace OMA.R_oeis_a266121_R1_H2_R1

open OMA.S_oeis_a266121 FibbinaryReductionBits FibbinaryReductionGreedy

/-- The greedy walk reaches arbitrarily large powers of two. -/
def H1 : Prop := ∀ B : ℕ, ∃ e : ℕ, 2 ≤ e ∧ B < 2 ^ e ∧
  ∃ n : ℕ, 1 ≤ n ∧ a n = 2 ^ e

/-- The product-compatibility graph on the odd numbers congruent to 1 modulo 4 is connected to 1. -/
def H2 : Prop := ∀ q : ℕ, q % 4 = 1 → Relation.ReflTransGen
  (fun u v : ℕ => u % 4 = 1 ∧ v % 4 = 1 ∧ Fibbinary (u * v)) 1 q

theorem main : H1 → H2 → OMA.R_oeis_a266121_R1.H2 := by
  have odd_multiple (m : ℕ) (hm : Odd m) (B : ℕ) :
      ∃ y : ℕ, B < y ∧ Odd y ∧ Fibbinary (m * y) :=
    FibbinaryReductionArith.fibbinary_odd_multiple m B (by have := Nat.odd_iff.mp hm; omega) hm
  have cross (m : ℕ) (hm : m % 4 = 3) (B : ℕ) :
      ∃ y : ℕ, B < y ∧ y % 4 = 1 ∧ Fibbinary (1 + m * y) :=
    FibbinaryReductionArith.fibbinary_opposite_neighbor m B (by omega) hm
  intro powers connected
  let Hit (y : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ a n = y
  let Recurs (q : ℕ) := ∀ B : ℕ, ∃ e : ℕ, 2 ≤ e ∧ B < 2 ^ e * q ∧ Hit (2 ^ e * q)
  have big {x : ℕ} (hx : 0 < x) (B : ℕ) : B < 2 ^ (B + 2) * x :=
    (show B < B + 2 by omega).trans_le
      ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans (Nat.le_mul_of_pos_right _ hx))
  have available : OMA.R_oeis_a266121_R1.H1 := by
    intro r hr B
    obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
    obtain ⟨y, hy, _, hfy⟩ := odd_multiple q hq B
    refine ⟨4 * y, by omega, ?_⟩
    rw [show 1 + (4 * y) * (2 ^ e * q) = 4 * (2 ^ e * (q * y)) + 1 by ring,
      fibbinary_append_one, fibbinary_shift]
    exact hfy
  have force {q y : ℕ} (hq : Recurs q) (hy : 0 < y) (hfy : Fibbinary (q * y)) : Hit y := by
    apply forced_occurrence available hy
    intro B
    obtain ⟨e, he, hbig, hhit⟩ := hq B
    refine ⟨2 ^ e * q, hbig, hhit, ?_⟩
    rw [mul_assoc, fibbinary_shift_add_one he]
    exact hfy
  have propagate {q p : ℕ} (hq : Recurs q) (hp : 0 < p) (hqp : Fibbinary (q * p)) :
      Recurs p := by
    intro B
    refine ⟨B + 2, by omega, big hp B, force hq (by positivity) ?_⟩
    rw [show q * (2 ^ (B + 2) * p) = 2 ^ (B + 2) * (q * p) by ring, fibbinary_shift]
    exact hqp
  have within {q : ℕ} (hq : q % 4 = 1) : Recurs q := by
    have path := connected q hq
    induction path with
    | refl => intro B; simpa [Hit] using powers B
    | tail _ edge ih => exact propagate (ih edge.1) (by have := edge.2.1; omega) edge.2.2
  have hit_one {q : ℕ} (hq : q % 4 = 1) : Hit q := by
    have path := connected q hq
    cases path with
    | refl => exact ⟨1, le_rfl, by rfl⟩
    | tail _ edge => exact force (within edge.1) (by have := edge.2.1; omega) edge.2.2
  have hit_odd {q : ℕ} (hq : Odd q) : Hit q := by
    have hmod := Nat.odd_iff.mp hq
    by_cases h : q % 4 = 1
    · exact hit_one h
    · apply forced_occurrence available (by omega : 0 < q)
      intro B
      obtain ⟨y, hy, h1, hfy⟩ := cross q (by omega) B
      exact ⟨y, hy, hit_one h1, by simpa only [Nat.mul_comm y q] using hfy⟩
  have hit_high {q e : ℕ} (hq : Odd q) (he : 2 ≤ e) : Hit (2 ^ e * q) := by
    have hpos : 0 < q := by have := Nat.odd_iff.mp hq; omega
    apply forced_occurrence available (by positivity : 0 < 2 ^ e * q)
    intro B
    obtain ⟨y, hy, hyodd, hfy⟩ := odd_multiple q hq B
    refine ⟨y, hy, hit_odd hyodd, ?_⟩
    rw [show y * (2 ^ e * q) = 2 ^ e * (q * y) by ring, fibbinary_shift_add_one he]
    exact hfy
  have all_recur {q : ℕ} (hq : Odd q) : Recurs q := by
    have hpos : 0 < q := by have := Nat.odd_iff.mp hq; omega
    intro B
    exact ⟨B + 2, by omega, big hpos B, hit_high hq (by omega)⟩
  intro m hm
  obtain ⟨e, q, hq, hmq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  obtain ⟨y, _, hy, hfy⟩ := odd_multiple q hq 0
  apply force (all_recur hy) (by omega : 0 < m)
  rw [hmq, show y * (2 ^ e * q) = 2 ^ e * (q * y) by ring, fibbinary_shift]
  exact hfy

end OMA.R_oeis_a266121_R1_H2_R1
