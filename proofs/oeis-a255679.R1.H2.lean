import OMAReductions.R_oeis_a255679_R1

theorem OMA.solution : OMA.R_oeis_a255679_R1.H2 := by
  show ∀ n i : ℕ, 0 < n → 0 < i →
    n ≤ Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) →
    ∃ k : ℕ, 0 < k ∧ Nat.primeCounting (k * n) = i
  intro n i hn hi hgap
  have hxp : (Nat.nth Nat.Prime (i - 1)).Prime := Nat.prime_nth_prime _
  have hx2 : 2 ≤ Nat.nth Nat.Prime (i - 1) := hxp.two_le
  have hcx : Nat.primeCounting' (Nat.nth Nat.Prime (i - 1)) = i - 1 :=
    Nat.primeCounting'_nth_eq _
  have hcy : Nat.primeCounting' (Nat.nth Nat.Prime i) = i :=
    Nat.primeCounting'_nth_eq _
  generalize Nat.nth Nat.Prime (i - 1) = x at hxp hx2 hcx hgap
  generalize Nat.nth Nat.Prime i = y at hcy hgap
  have hdm := Nat.div_add_mod' (x + n - 1) n
  have hml := Nat.mod_lt (x + n - 1) hn
  generalize (x + n - 1) / n = k at hdm
  generalize (x + n - 1) % n = r at hdm hml
  have h1 : x ≤ k * n := by omega
  have h2 : k * n + 1 ≤ y := by omega
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      omega
    · exact h
  refine ⟨k, hk, le_antisymm ?_ ?_⟩
  · rw [Nat.primeCounting_eq_primeCounting'_succ]
    calc Nat.primeCounting' (k * n + 1) ≤ Nat.primeCounting' y :=
          Nat.monotone_primeCounting' h2
      _ = i := hcy
  · have hsucc : Nat.primeCounting' (x + 1) = Nat.primeCounting' x + 1 := by
      show Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1
      rw [Nat.count_succ, if_pos hxp]
    have hx : Nat.primeCounting x = i := by
      rw [Nat.primeCounting_eq_primeCounting'_succ, hsucc, hcx]
      omega
    calc i = Nat.primeCounting x := hx.symm
      _ ≤ Nat.primeCounting (k * n) := Nat.monotone_primeCounting h1
