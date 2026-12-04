import OMAReductions.R_oeis_a379441_R1

/-! Multiplying the previous term by its radical raises each of its prime exponents by one.
A large factor congruent to one modulo the previous term makes the result unused without
changing those exponents. The radical construction follows @perturbedmuffin's reduction.
@ANaka previously posted a checked proof of this step in note #1285323. -/

namespace OMA.A379441

open OMA.S_oeis_a379441 Finset

private theorem exists_unused_admissible (L : List ℕ) {h : ℕ} (hh : 1 < h) :
    ∃ m : ℕ, m ∉ L ∧ Adm h m := by
  let rad := ∏ p ∈ h.primeFactors, p
  let q := h * (L.sum + 1) + 1
  have hhpos : 0 < h := by omega
  have hradpos : 0 < rad := by
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqpos : 0 < q := by dsimp [q]; omega
  have hq_large : L.sum < q := by
    have h := Nat.le_mul_of_pos_left (L.sum + 1) hhpos
    dsimp [q]
    omega
  refine ⟨h * rad * q, ?_, by positivity, ?_, ?_⟩
  · intro hmem
    have hle := List.le_sum_of_mem hmem
    exact (hq_large.trans_le (Nat.le_mul_of_pos_left q (by positivity : 0 < h * rad))).not_ge hle
  · have hd : h ∣ h * rad * q := ⟨rad * q, by rw [mul_assoc]⟩
    rw [Nat.gcd_eq_right hd]
    omega
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ h := Nat.dvd_of_mem_primeFactors hp
    have hrad : rad.factorization p = 1 := by
      dsimp [rad]
      rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
      rw [Finset.sum_eq_single p]
      · exact hprime.factorization_self
      · intro l hl hne
        rw [(Nat.prime_of_mem_primeFactors hl).factorization]
        simp [hne.symm]
      · exact fun h => (h hp).elim
    have hq : q.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      show ¬ p ∣ h * (L.sum + 1) + 1
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd _)]
      exact hprime.not_dvd_one
    rw [Nat.factorization_mul (mul_ne_zero hhpos.ne' hradpos.ne') hqpos.ne',
      Nat.factorization_mul hhpos.ne' hradpos.ne', Finsupp.add_apply, Finsupp.add_apply, hrad, hq]
    push_cast
    simp

private theorem next_spec (L : List ℕ) (h : 1 < L.headD 0) :
    next L ∉ L ∧ Adm (L.headD 0) (next L) := by
  exact Nat.sInf_mem (exists_unused_admissible L h)

end OMA.A379441

open OMA.S_oeis_a379441 OMA.R_oeis_a379441_R1 OMA.A379441 in
theorem OMA.solution : OMA.R_oeis_a379441_R1.H1 := by
  have heads (k : ℕ) : 1 < (terms k).headD 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨hnew, hpos, _⟩ := next_spec (terms k) ih
      have hm : 1 ∈ terms k := by simpa only [a_one] using mem_terms k 1 le_rfl (by omega)
      have hne : next (terms k) ≠ 1 := fun e => hnew (e.symm ▸ hm)
      change 1 < next (terms k)
      omega
  intro k
  obtain ⟨hnew, hpos, _⟩ := next_spec (terms k) (heads k)
  exact ⟨hpos, hnew⟩
