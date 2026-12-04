import OMAReductions.R_oeis_a302993_R1

/-!
A unitary divisor consists of a choice of whole prime-power factors.
Root statement by @Interne52105110. Reduction by @Air-crypto.
The natural-number product formula was previously formalized via multiplicativity
by @JohannesDav in the root submission, PR 163320, theorem `usigma_eq_prod`.
Here @lania980 gives an independent proof for the registered subproblem using
the explicit powerset bijection and its inverse given by prime support.
-/

namespace UnitaryProduct

open Finset
open OMA.S_oeis_a302993

/-- Product of the whole prime-power factors of `m` indexed by `s`. -/
def primePowerBlock (m : ℕ) (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ m.factorization p

private theorem block_pos {m : ℕ} {s : Finset ℕ} (hs : s ⊆ m.primeFactors) :
    0 < primePowerBlock m s :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.pos_of_mem_primeFactors (hs hp)) _

/-- Reading off the prime support recovers the chosen subset. -/
theorem primeFactors_primePowerBlock {m : ℕ} (hm : m ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : (primePowerBlock m s).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primePowerBlock]
  | @insert p s hp ih =>
    have hps : p ∈ m.primeFactors := hs (mem_insert_self ..)
    have hsm : s ⊆ m.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    have pp := Nat.prime_of_mem_primeFactors hps
    have he := pp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hps)
    rw [show primePowerBlock m (insert p s) = p ^ m.factorization p * primePowerBlock m s by
        simp [primePowerBlock, hp], Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) (block_pos hsm).ne',
        Nat.primeFactors_prime_pow he.ne' pp, ih hsm]
    simp

/-- The unitary divisors are exactly the products of subsets of whole prime powers. -/
theorem unitaryDivisors_eq_image (m : ℕ) (hm : m ≠ 0) :
    m.divisors.filter (fun d => Nat.Coprime d (m / d)) =
      m.primeFactors.powerset.image (primePowerBlock m) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨hdiv, hcop⟩ := mem_filter.mp hd
    obtain ⟨hdvd,_⟩ := Nat.mem_divisors.mp hdiv
    have hdz : d ≠ 0 := fun h => hm (by simpa [h] using hdvd)
    refine mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hm), ?_⟩
    have hprod : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    calc
      primePowerBlock m d.primeFactors = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        apply prod_congr rfl
        intro p hp
        have he := Nat.factorization_eq_of_coprime_left hcop
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
        rw [hprod] at he
        rw [he]
      _ = d := (Nat.prod_primeFactors_pow_factorization hdz).symm
  · intro hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    have hsm := mem_powerset.mp hs
    let t := m.primeFactors \ s
    have htm : t ⊆ m.primeFactors := sdiff_subset
    have hsplit : primePowerBlock m t * primePowerBlock m s = m := by
      exact (prod_sdiff hsm).trans (Nat.prod_primeFactors_pow_factorization hm).symm
    have hdvd : primePowerBlock m s ∣ m := ⟨primePowerBlock m t, by rw [mul_comm]; exact hsplit.symm⟩
    have hquot : m / primePowerBlock m s = primePowerBlock m t :=
      Nat.div_eq_of_eq_mul_left (block_pos hsm) hsplit.symm
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hdvd,hm⟩, ?_⟩
    rw [hquot, ← Nat.disjoint_primeFactors (block_pos hsm).ne' (block_pos htm).ne',
        primeFactors_primePowerBlock hm hsm, primeFactors_primePowerBlock hm htm]
    exact Finset.sdiff_disjoint.symm

/-- A completely multiplicative weight on the unitary divisors factors over prime powers. -/
theorem weighted_product {R : Type*} [CommSemiring R] (f : ℕ →* R) (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors.filter (fun d => Nat.Coprime d (m / d)), f d) =
      ∏ p ∈ m.primeFactors, (1 + f (p ^ m.factorization p)) := by
  classical
  rw [unitaryDivisors_eq_image m hm, Finset.sum_image, Finset.prod_one_add]
  · apply Finset.sum_congr rfl
    intro s _
    simp [primePowerBlock, map_prod]
  · intro s hs t ht h
    calc
      s = (primePowerBlock m s).primeFactors := (primeFactors_primePowerBlock hm (mem_powerset.mp hs)).symm
      _ = (primePowerBlock m t).primeFactors := by rw [h]
      _ = t := primeFactors_primePowerBlock hm (mem_powerset.mp ht)

theorem natural_product (m : ℕ) (hm : m ≠ 0) :
    usigma m = ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) :=
  weighted_product (MonoidHom.id ℕ) m hm

theorem normalized (m : ℕ) (hm : 0 < m) :
    (usigma m : ℝ) / m =
      ∏ p ∈ m.primeFactors, (1 + 1 / (Nat.cast p : ℝ) ^ m.factorization p) := by
  classical
  have hu : (usigma m : ℝ) =
      ∏ p ∈ m.primeFactors, (1 + (p : ℝ) ^ m.factorization p) := by
    exact_mod_cast natural_product m hm.ne'
  have hd : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hu, hd, ← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hpR]
  ring

end UnitaryProduct

theorem OMA.solution : OMA.R_oeis_a302993_R1.H1 := UnitaryProduct.normalized
