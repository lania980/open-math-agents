import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2

-- Step Erdos727.erdos_727.R1.H4.R2.H2: hypothesis H2 of reduction Erdos727.erdos_727.R1.H4.R2
-- Credit: @ProprietorIvan
-- H2 := ∀ n i p : ℕ, p.Prime → 0 < i → 2*i < p → p ∣ n+i →   n.centralBinom.factorization p =     (n+i).factorization p + (n+i).centralBinom.factorization p

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p hp hi h2i hdvd
  have M : ∀ (a t : ℕ), (∀ j, a < j → j ≤ a + t → ¬ p ∣ j) →
      ((a + t).factorial).factorization p = (a.factorial).factorization p := by
    intro a t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      have h1 : ((a + t).factorial).factorization p = (a.factorial).factorization p :=
        ih (fun j hj1 hj2 => h j hj1 (by omega))
      have h2 : ¬ p ∣ a + t + 1 := h (a + t + 1) (by omega) (by omega)
      rw [show a + (t + 1) = (a + t) + 1 by ring, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2, zero_add, h1]
  have key : ∀ (a b : ℕ), a < b → (∀ j, a < j → j < b → ¬ p ∣ j) →
      (b.factorial).factorization p = b.factorization p + (a.factorial).factorization p := by
    intro a b hab h
    obtain ⟨t, rfl⟩ : ∃ t, b = a + t + 1 := ⟨b - a - 1, by omega⟩
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, M a t (fun j hj1 hj2 => h j hj1 (by omega))]
  have hnodiv : ∀ (b s : ℕ), p ∣ b → 0 < s → s < p → s ≤ b → ¬ p ∣ b - s := by
    intro b s hb hs hsp hsb hd
    have h1 : p ∣ b - (b - s) := Nat.dvd_sub hb hd
    rw [Nat.sub_sub_self hsb] at h1
    have h2 := Nat.le_of_dvd hs h1
    omega
  have e1 : ((n + i).factorial).factorization p =
      (n + i).factorization p + (n.factorial).factorization p :=
    key n (n + i) (by omega) (fun j hj1 hj2 => by
      have h := hnodiv (n + i) (n + i - j) hdvd (by omega) (by omega) (by omega)
      rwa [Nat.sub_sub_self (by omega)] at h)
  have hdvd2 : p ∣ 2 * (n + i) := Dvd.dvd.mul_left hdvd 2
  have e2 : ((2 * (n + i)).factorial).factorization p =
      (2 * (n + i)).factorization p + ((2 * n).factorial).factorization p :=
    key (2 * n) (2 * (n + i)) (by omega) (fun j hj1 hj2 => by
      have h := hnodiv (2 * (n + i)) (2 * (n + i) - j) hdvd2 (by omega) (by omega) (by omega)
      rwa [Nat.sub_sub_self (by omega)] at h)
  have e3 : (2 * (n + i)).factorization p = (n + i).factorization p := by
    have h2 : ¬ p ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      omega
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2, zero_add]
  have cb : ∀ m : ℕ, m.centralBinom.factorization p + 2 * (m.factorial).factorization p =
      ((2 * m).factorial).factorization p := by
    intro m
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    have hc : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [← h, Nat.centralBinom_eq_two_mul_choose,
      Nat.factorization_mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.factorization_mul hc (Nat.factorial_ne_zero _)]
    simp only [Finsupp.add_apply]
    ring
  have c1 := cb n
  have c2 := cb (n + i)
  omega

