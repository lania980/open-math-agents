import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1

/-! Exclusion of nontrivial odd coindices in the original 257-supplier balance. -/

section
/-
# Exponent restrictions for the normalized 43-supplier branch

For a≥16, let U be a finite set of ordinary primes satisfying the exclusions
in the original reduction and the balance with coefficient 3^8·43. Every
odd solution exponent is prime. Every even exponent is eight modulo sixteen,
a pure power 2^k with k≥20, or a multiple of 2^(2^20).

The two-source allocation assigns 43, 11, each prime supplier of 43, and the
entire ternary exponent nine to every proper factor 2^u+1 with u≥14.
The complementary forest then has an exact pure binary balance. The largest
prime shared by two such components divides both roots. A quantitative
Mersenne bound and the residue of the complementary scalar finish the odd
case. In the deeply even case, a nontrivial odd cofactor forces simultaneous
primality of 2^k+1 and 2^(2^k+1)−1. The checked Fermat divisors for F5 to
F19 give k≥2^20.

The initial root and finite graph estimates build on the OMA exponent-thirteen
reduction in PR 48327, its PhiTenLaw estimates, and the project's ElevenPratt
binary Lucas verifier. The Fermat divisors used in the certificates are
listed at https://www.fermatsearch.org/factors/faclist.php . All divisibility,
primality, and weight checks below run in the Lean kernel.
-/

/-
# Dyadic exponent alternatives for the repeated-3 branch with supplier 43

From the normalized product with coefficient 3^8·43, only the exponent phases
odd, eight modulo sixteen, and zero modulo 2^20 survive. The proof uses
explicit divisors of Fermat numbers F7 through F19. Each prime certificate,
modular-power computation, and successor path is checked in the kernel.
The Fermat factors are listed by the FermatSearch project at
https://www.fermatsearch.org/factors/faclist.php . The binary Lucas verifier
is adapted from the project's ElevenPratt certificate method.

The same product excludes odd multiples of 49. When 43 occurs in the
dyadic seed, its exponent is seven times an odd integer u≥14 coprime to 7.
The exact split at 2^u+1 forces a surviving forest above 129/128, while
its single remaining factor of three gives a strict upper bound below that
value. Thus 43 always has a unique ordinary supplier; below 2063 the only
possibilities are 257, 773, and 1031.
-/

/- Prime support of the normalized single source with coefficient 3^8·43.
The Lucas verifier below uses the binary certificate method of ElevenPratt. -/
namespace OMA.Thirteen43
open Finset

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)

private theorem support {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣(2^a+1)*2^19*(∏p∈U,(p+1))) : c∈U := by
  rw [bal] at dv
  have off {q : ℕ} (factor : q∣2*3*43) : ¬c∣q :=
    fun h => ((Nat.Prime.coprime_iff_not_dvd pc).mp cop) (h.trans factor)
  have inProd : c∣∏p∈U,p := by
    rcases pc.dvd_mul.mp dv with h|h
    · rcases pc.dvd_mul.mp h with h|h
      · exact (off (q:=2) (by decide) (pc.dvd_of_dvd_pow h)).elim
      · rcases pc.dvd_mul.mp h with h|h
        · exact (off (q:=3) (by decide) (pc.dvd_of_dvd_pow h)).elim
        · exact (off (q:=43) (by decide) h).elim
    · exact h
  obtain ⟨p,mem,div⟩ := pc.prime.exists_mem_finset_dvd inProd
  exact ((Nat.prime_dvd_prime_iff_eq pc (pr p mem).1).mp div) ▸ mem

theorem seed_mem {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣2^a+1) : c∈U :=
  support pr bal pc cop ((dv.mul_right _).mul_right _)

theorem child_mem {a c p : ℕ} {U : Finset ℕ} (pr : ∀q∈U, Allowed q)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (mem : p∈U) (dv : c∣p+1) : c∈U :=
  support pr bal pc cop ((dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)).mul_left _)

theorem odd_seed {a d q : ℕ} (residue : a%(2*d)=d) (part : q∣2^d+1) : q∣2^a+1 := by
  have h : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [residue]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),by omega⟩
  rw [h,pow_mul]
  exact part.trans (by simpa using odd.nat_add_dvd_pow_add_pow (2^d) 1)

private def repeatedSquare (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | k+1 => let r := repeatedSquare q k; (r*r)%q

private theorem repeatedSquare_spec (q k : ℕ) : 2^(2^k)%q=repeatedSquare q k := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]; rfl

theorem fermat_witness {q k : ℕ} (check : (repeatedSquare q k + 1)%q=0) :
    q∣2^(2^k)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,repeatedSquare_spec]
  exact check

namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt
end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem indexPrime19 : Nat.Prime 19 := by norm_num

private theorem indexPrime2 : Nat.Prime 2 := by norm_num

private theorem indexPrime3 : Nat.Prime 3 := by norm_num

private theorem indexPrime7 : Nat.Prime 7 := by norm_num

private theorem indexPrime127 : Nat.Prime 127 := by norm_num

private theorem indexPrime337 : Nat.Prime 337 := by norm_num

private theorem indexPrime5419 : Nat.Prime 5419 := by norm_num

set_option maxRecDepth 32768 in
private theorem indexPrime4363953127297 : Nat.Prime 4363953127297 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,7,7,127,337,5419]
  refine Pratt.certify (p:=4363953127297) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨indexPrime2,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4363953127296) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime3,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=3735730723197) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime7,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4329593388929) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime127,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=741582913463) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime337,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=551396850060) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime5419,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=603965658536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- An odd multiple of 49 would force the forbidden successor 19. -/
theorem odd_no_49 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (odd : Odd a) : ¬49∣a := by
  intro div
  obtain ⟨n,hn⟩ := odd
  have residue : a%(2*49)=49 := by omega
  have h0 := seed_mem pr bal indexPrime4363953127297 (by decide) (odd_seed residue (by decide +kernel : 4363953127297∣2^49+1))
  have h1 := child_mem pr bal indexPrime19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)
theorem seed_43_index {a : ℕ} (seed : 43∣2^a+1) : a%14=7 := by
  have cycle : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] := ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have div := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr seed))
  have lookup : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide +kernel
  exact lookup ⟨a%14,by omega⟩ div

/-- Physical inputs for splitting the source at its first factor 2^u+1. -/
theorem large_quotient {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ),a%(2*d)≠d) (seed : 43∣2^a+1) :
    ∃u : ℕ, a=7*u ∧ Odd u ∧ ¬7∣u ∧ 14≤u := by
  have index := seed_43_index seed
  let u := 2*(a/14)+1
  have hu : a=7*u := by dsimp [u]; omega
  have ou : Odd u := ⟨a/14,rfl⟩
  have oa : Odd a := ⟨7*(a/14)+3,by omega⟩
  have off := odd_no_49 pr bal oa
  have cop : ¬7∣u := by rintro ⟨t,ht⟩; exact off ⟨t,by omega⟩
  refine ⟨u,hu,ou,cop,?_⟩
  by_contra! small
  obtain ⟨t,ht⟩ := ou
  have cases : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 := by omega
  rcases cases with h|h|h|h|h|h|h
  · omega
  · exact sieve 21 (by decide) (by omega)
  · exact sieve 35 (by decide) (by omega)
  · exact cop (by omega)
  · exact sieve 63 (by decide) (by omega)
  · exact sieve 77 (by decide) (by omega)
  · exact sieve 91 (by decide) (by omega)

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem firstPrime5 : Nat.Prime 5 := by norm_num

private theorem firstPrime7 : Nat.Prime 7 := by norm_num

private theorem firstPrime13 : Nat.Prime 13 := by norm_num

private theorem firstPrime17 : Nat.Prime 17 := by norm_num

private theorem firstPrime19 : Nat.Prime 19 := by norm_num

private theorem firstPrime59 : Nat.Prime 59 := by norm_num

private theorem firstPrime67 : Nat.Prime 67 := by norm_num

private theorem firstPrime113 : Nat.Prime 113 := by norm_num

private theorem firstPrime1259 : Nat.Prime 1259 := by norm_num

private theorem firstPrime11621 : Nat.Prime 11621 := by norm_num

private theorem firstPrime2 : Nat.Prime 2 := by norm_num

private theorem firstPrime3 : Nat.Prime 3 := by norm_num

private theorem firstPrime23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime36709 : Nat.Prime 36709 := by
  let fs : List ℕ := [2,2,3,7,19,23]
  refine Pratt.certify (p:=36709) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=36709) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=23 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=36708) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=31437) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=2697) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=6879) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime23,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=34566) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime41 : Nat.Prime 41 := by norm_num

private theorem firstPrime463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime37967 : Nat.Prime 37967 := by
  let fs : List ℕ := [2,41,463]
  refine Pratt.certify (p:=37967) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=37967) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=41 ∨ q=463 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=37966) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime41,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=14992) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime463,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=9084) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime114689 : Nat.Prime 114689 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]
  refine Pratt.certify (p:=114689) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=114689) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=114688) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=72185) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime319489 : Nat.Prime 319489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,3,13]
  refine Pratt.certify (p:=319489) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=319489) (g:=23) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=319488) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=288206) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=26620) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2424833 : Nat.Prime 2424833 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]
  refine Pratt.certify (p:=2424833) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2424833) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=37 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2424832) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime37,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2139377) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime13631489 : Nat.Prime 13631489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]
  refine Pratt.certify (p:=13631489) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13631489) (g:=15) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=13631488) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=5216385) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11131 : Nat.Prime 11131 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime45592577 : Nat.Prime 45592577 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,11131]
  refine Pratt.certify (p:=45592577) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=45592577) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11131 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=45592576) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11131,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=6181419) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime825753601 : Nat.Prime 825753601 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,7]
  refine Pratt.certify (p:=825753601) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=825753601) (g:=23) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=825753600) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=769286199) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=50952529) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=709772069) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime1214251009 : Nat.Prime 1214251009 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193]
  refine Pratt.certify (p:=1214251009) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1214251008) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1178454085) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime193,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=566651089) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime1201 : Nat.Prime 1201 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime33629 : Nat.Prime 33629 := by
  let fs : List ℕ := [2,2,7,1201]
  refine Pratt.certify (p:=33629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=33629) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=1201 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=33628) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=22631) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1201,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=8778) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime70525124609 : Nat.Prime 70525124609 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629]
  refine Pratt.certify (p:=70525124609) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=70525124609) (g:=3) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=33629 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=70525124608) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime33629,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=41758406289) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11 : Nat.Prime 11 := by norm_num

private theorem firstPrime103 : Nat.Prime 103 := by norm_num

private theorem firstPrime1217 : Nat.Prime 1217 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime752107 : Nat.Prime 752107 := by
  let fs : List ℕ := [2,3,103,1217]
  refine Pratt.certify (p:=752107) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=752107) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=103 ∨ q=1217 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=752106) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=602144) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime103,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=10481) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1217,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=746396) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime2710954639361 : Nat.Prime 2710954639361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]
  refine Pratt.certify (p:=2710954639361) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=752107 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=2710954639360) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=578004030706) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1306675758872) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime752107,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=213065350207) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime503 : Nat.Prime 503 := by norm_num

private theorem firstPrime15643 : Nat.Prime 15643 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime57457 : Nat.Prime 57457 := by
  let fs : List ℕ := [2,2,2,2,3,3,3,7,19]
  refine Pratt.certify (p:=57457) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57457) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=57456) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=15995) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=39640) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=13776) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime13562889751591 : Nat.Prime 13562889751591 := by
  let fs : List ℕ := [2,3,5,503,15643,57457]
  refine Pratt.certify (p:=13562889751591) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=503 ∨ q=15643 ∨ q=57457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=13562889751590) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=4765861943083) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=601171651600) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime503,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1996861145169) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime15643,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1205480546483) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime57457,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=2259943784594) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime449 : Nat.Prime 449 := by norm_num

private theorem firstPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2821517 : Nat.Prime 2821517 := by
  let fs : List ℕ := [2,2,449,1571]
  refine Pratt.certify (p:=2821517) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2821517) (g:=2) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=449 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2821516) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2204251) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2248667) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime31065037602817 : Nat.Prime 31065037602817 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,2821517]
  refine Pratt.certify (p:=31065037602817) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=2821517 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=31065037602816) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8563864821674) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8857347445025) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime2821517,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=23804604093954) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime18773 : Nat.Prime 18773 := by norm_num

private theorem firstPrime1013 : Nat.Prime 1013 := by norm_num

private theorem firstPrime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime75403 : Nat.Prime 75403 := by
  let fs : List ℕ := [2,3,3,59,71]
  refine Pratt.certify (p:=75403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=75403) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=59 ∨ q=71 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=75402) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=45096) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime59,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=31449) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime71,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=6569) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime611065913 : Nat.Prime 611065913 := by
  let fs : List ℕ := [2,2,2,1013,75403]
  refine Pratt.certify (p:=611065913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=611065913) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1013 ∨ q=75403 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=611065912) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1013,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=340408484) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime75403,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=306963438) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime206487726925483 : Nat.Prime 206487726925483 := by
  let fs : List ℕ := [2,3,3,18773,611065913]
  refine Pratt.certify (p:=206487726925483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18773 ∨ q=611065913 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=206487726925482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=2152959480421) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18773,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=204828111120102) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime611065913,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=51630314293860) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime157 : Nat.Prime 157 := by norm_num

private theorem firstPrime719 : Nat.Prime 719 := by norm_num

private theorem firstPrime16747 : Nat.Prime 16747 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime3853149761 : Nat.Prime 3853149761 := by
  let fs : List ℕ := [2,2,2,2,2,2,5,719,16747]
  refine Pratt.certify (p:=3853149761) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3853149761) (g:=6) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=719 ∨ q=16747 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3853149760) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=2694843562) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime719,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=803003822) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime16747,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3140195378) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1238926361552897 : Nat.Prime 1238926361552897 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  refine Pratt.certify (p:=1238926361552897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1) 51 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=3853149761 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1238926361552896) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime157,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=196133765836405) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3853149761,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=437771075092802) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime181 : Nat.Prime 181 := by norm_num

private theorem firstPrime823 : Nat.Prime 823 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime52673 : Nat.Prime 52673 := by
  let fs : List ℕ := [2,2,2,2,2,2,823]
  refine Pratt.certify (p:=52673) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=52673) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=823 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=52672) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime823,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=26011) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1896229 : Nat.Prime 1896229 := by
  let fs : List ℕ := [2,2,3,3,52673]
  refine Pratt.certify (p:=1896229) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1896229) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=52673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1896228) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1634291) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime52673,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=137776) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime18533742247 : Nat.Prime 18533742247 := by
  let fs : List ℕ := [2,3,3,3,181,1896229]
  refine Pratt.certify (p:=18533742247) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18533742247) (g:=6) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=1896229 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=18533742246) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=17436423204) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime181,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=4318986892) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1896229,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=16378712013) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime116503103764643 : Nat.Prime 116503103764643 := by
  let fs : List ℕ := [2,7,449,18533742247]
  refine Pratt.certify (p:=116503103764643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=449 ∨ q=18533742247 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=116503103764642) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=10593569056013) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=12829831376547) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18533742247,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=65489195555553) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime59649589127497217 : Nat.Prime 59649589127497217 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,116503103764643]
  refine Pratt.certify (p:=59649589127497217) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=116503103764643 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=59649589127497216) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime116503103764643,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=20416608684428934) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem no7 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^7)≠2^7 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime59649589127497217 (by decide) (odd_seed residue (fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime13562889751591 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime37967 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime7 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no8 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^8)≠2^8 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1238926361552897 (by decide) (odd_seed residue (fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime206487726925483 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime11621 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime13 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no9 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^9)≠2^9 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2424833 (by decide) (odd_seed residue (fermat_witness (q:=2424833) (k:=9) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime1259 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no10 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^10)≠2^10 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime45592577 (by decide) (odd_seed residue (fermat_witness (q:=45592577) (k:=10) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime36709 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no11 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^11)≠2^11 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime319489 (by decide) (odd_seed residue (fermat_witness (q:=319489) (k:=11) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no12 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^12)≠2^12 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime114689 (by decide) (odd_seed residue (fermat_witness (q:=114689) (k:=12) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no13 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^13)≠2^13 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2710954639361 (by decide) (odd_seed residue (fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime59 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no15 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^15)≠2^15 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1214251009 (by decide) (odd_seed residue (fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no16 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^16)≠2^16 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime825753601 (by decide) (odd_seed residue (fermat_witness (q:=825753601) (k:=16) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime113 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime19 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no17 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^17)≠2^17 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime31065037602817 (by decide) (odd_seed residue (fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no18 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^18)≠2^18 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime13631489 (by decide) (odd_seed residue (fermat_witness (q:=13631489) (k:=18) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no19 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^19)≠2^19 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime70525124609 (by decide) (odd_seed residue (fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

theorem excluded_fermat_indices {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) :
    ∀k∈({7,8,9,10,11,12,13,15,16,17,18,19} : Finset ℕ), a%(2*2^k)≠2^k := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no7 pr bal
  · exact no8 pr bal
  · exact no9 pr bal
  · exact no10 pr bal
  · exact no11 pr bal
  · exact no12 pr bal
  · exact no13 pr bal
  · exact no15 pr bal
  · exact no16 pr bal
  · exact no17 pr bal
  · exact no18 pr bal
  · exact no19 pr bal

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem fourteenPrime11 : Nat.Prime 11 := by norm_num

private theorem fourteenPrime2551 : Nat.Prime 2551 := by norm_num

private theorem fourteenPrime2 : Nat.Prime 2 := by norm_num

private theorem fourteenPrime3 : Nat.Prime 3 := by norm_num

private theorem fourteenPrime7 : Nat.Prime 7 := by norm_num

private theorem fourteenPrime13 : Nat.Prime 13 := by norm_num

private theorem fourteenPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime1715533 : Nat.Prime 1715533 := by
  let fs : List ℕ := [2,2,3,7,13,1571]
  refine Pratt.certify (p:=1715533) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1715533) (g:=11) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1715532) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1062699) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=506062) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1443714) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=497554) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime603867617 : Nat.Prime 603867617 := by
  let fs : List ℕ := [2,2,2,2,2,11,1715533]
  refine Pratt.certify (p:=603867617) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=603867617) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=1715533 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=603867616) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime11,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=218029995) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1715533,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=321754386) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime5 : Nat.Prime 5 := by norm_num

private theorem fourteenPrime127 : Nat.Prime 127 := by norm_num

private theorem fourteenPrime17 : Nat.Prime 17 := by norm_num

private theorem fourteenPrime31 : Nat.Prime 31 := by norm_num

private theorem fourteenPrime401 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime845309 : Nat.Prime 845309 := by
  let fs : List ℕ := [2,2,17,31,401]
  refine Pratt.certify (p:=845309) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=845309) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=17 ∨ q=31 ∨ q=401 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=845308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime17,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=439700) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime31,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=408541) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime401,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=843811) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9661881871 : Nat.Prime 9661881871 := by
  let fs : List ℕ := [2,3,3,5,127,845309]
  refine Pratt.certify (p:=9661881871) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9661881871) (g:=11) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=845309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=9661881870) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3357650980) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=4559789779) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3475361764) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime845309,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=41311167) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime941 : Nat.Prime 941 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime553309 : Nat.Prime 553309 := by
  let fs : List ℕ := [2,2,3,7,7,941]
  refine Pratt.certify (p:=553309) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=553309) (g:=6) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=941 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=553308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=521952) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=178345) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime941,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=162011) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9959563 : Nat.Prime 9959563 := by
  let fs : List ℕ := [2,3,3,553309]
  refine Pratt.certify (p:=9959563) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9959563) (g:=2) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=553309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9959562) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9143068) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime553309,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=262144) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime1439 : Nat.Prime 1439 := by norm_num

private theorem fourteenPrime3463 : Nat.Prime 3463 := by norm_num

private theorem fourteenPrime2833 : Nat.Prime 2833 := by norm_num

private theorem fourteenPrime47 : Nat.Prime 47 := by norm_num

private theorem fourteenPrime1103 : Nat.Prime 1103 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime518411 : Nat.Prime 518411 := by
  let fs : List ℕ := [2,5,47,1103]
  refine Pratt.certify (p:=518411) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=518411) (g:=2) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=47 ∨ q=1103 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=518410) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=19049) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime47,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=124301) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1103,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=282182) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime2937316727 : Nat.Prime 2937316727 := by
  let fs : List ℕ := [2,2833,518411]
  refine Pratt.certify (p:=2937316727) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2833 ∨ q=518411 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=2937316726) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2833,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=559649464) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime518411,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1096917264) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime761145015334071629 : Nat.Prime 761145015334071629 := by
  let fs : List ℕ := [2,2,13,1439,3463,2937316727]
  refine Pratt.certify (p:=761145015334071629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=1) 60 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=1439 ∨ q=3463 ∨ q=2937316727 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=761145015334071628) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=338322455532595746) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1439,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=329189789386551514) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3463,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=294223303145502828) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2937316727,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=48063209786497848) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime107 : Nat.Prime 107 := by norm_num

private theorem fourteenPrime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime188107 : Nat.Prime 188107 := by
  let fs : List ℕ := [2,3,107,293]
  refine Pratt.certify (p:=188107) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=188107) (g:=3) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=107 ∨ q=293 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=188106) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=85322) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime107,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=279) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime293,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=51751) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime6269 : Nat.Prime 6269 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime50153 : Nat.Prime 50153 := by
  let fs : List ℕ := [2,2,2,6269]
  refine Pratt.certify (p:=50153) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=50153) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=6269 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=50152) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime6269,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=6561) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime179 : Nat.Prime 179 := by norm_num

private theorem fourteenPrime5227 : Nat.Prime 5227 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime5613799 : Nat.Prime 5613799 := by
  let fs : List ℕ := [2,3,179,5227]
  refine Pratt.certify (p:=5613799) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5613799) (g:=15) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=179 ∨ q=5227 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=5613798) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3315339) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime179,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=34794) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5227,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3424730) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime643620696810643 : Nat.Prime 643620696810643 := by
  let fs : List ℕ := [2,3,3,127,50153,5613799]
  refine Pratt.certify (p:=643620696810643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=127 ∨ q=50153 ∨ q=5613799 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=643620696810642) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=11262356464105) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=371599021910739) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime50153,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=250277297141578) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5613799,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=497809978569278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  let fs : List ℕ := [2,2,2,3,3,188107,643620696810643]
  refine Pratt.certify (p:=8717008205877092841673) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=1) 73 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=188107 ∨ q=643620696810643 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=8717008205877092841672) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7343390186032111538464) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime188107,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=2202464808706072287353) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime643620696810643,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7313602266967842624858) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,9959563,761145015334071629,8717008205877092841673]
  refine Pratt.certify (p:=116928085873074369829035993834596371340386703423373313) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=1) 177 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=9959563 ∨ q=761145015334071629 ∨ q=8717008205877092841673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=116928085873074369829035993834596371340386703423373312) 176 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=49067573676489472842253551286141007228252506114172807) 175 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime9959563,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=42667818912291893027423909550891575419819132189033998) 154 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime761145015334071629,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=113675781698961535315298001192578299458232658608361774) 117 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime8717008205877092841673,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=88896328563985109771361010271091762988159944350705466) 104 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- The known prime factor of the fourteenth Fermat number forces 11. -/
theorem no_fermat_14 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) : a%(2*2^14)≠2^14 := by
  intro residue
  have h0 := seed_mem pr bal fourteenPrime116928085873074369829035993834596371340386703423373313 (by decide) (odd_seed residue (fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)))
  have h1 := child_mem pr bal fourteenPrime9661881871 (by decide) h0 (by decide)
  have h2 := child_mem pr bal fourteenPrime603867617 (by decide) h1 (by decide)
  have h3 := child_mem pr bal fourteenPrime2551 (by decide) h2 (by decide)
  have h4 := child_mem pr bal fourteenPrime11 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.1 rfl
end OMA.Thirteen43

/- Uniqueness of the ordinary prime supplying 43 and the two initial remainders. -/
namespace OMA.Thirteen43
open Finset

private theorem rhs_free {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) :
    ¬43∣2^(a+1)*3^8*(∏p∈U,p) := by
  have hp : Nat.Prime 43 := by decide
  intro h
  rcases hp.dvd_mul.mp h with scal|den
  · rcases hp.dvd_mul.mp scal with two|three
    · exact (by decide : ¬43∣2) (hp.dvd_of_dvd_pow two)
    · exact (by decide : ¬43∣3) (hp.dvd_of_dvd_pow three)
  · obtain ⟨p,mem,hit⟩ := hp.prime.exists_mem_finset_dvd den
    exact (pr p mem).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (pr p mem).1).mp hit).symm

theorem single_supplier {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (seed : ¬43∣2^a+1) : ∃!q : ℕ,q∈U ∧ 43∣q+1 := by
  have hp : Nat.Prime 43 := by decide
  have scaled : (2^a+1)*2^19*(∏p∈U,(p+1))=43*(2^(a+1)*3^8*(∏p∈U,p)) := by rw [bal]; ring
  have one : 43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := scaled ▸ dvd_mul_right _ _
  have two : ¬43*43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := by
    rw [scaled]
    exact fun h => rhs_free pr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<43) h)
  have right := (hp.dvd_mul.mp one).resolve_left (fun h => (hp.dvd_mul.mp h).elim seed (by decide : ¬43∣2^19))
  obtain ⟨q,mq,qd⟩ := hp.prime.exists_mem_finset_dvd right
  refine ⟨q,⟨mq,qd⟩,?_⟩
  rintro p ⟨mp,pd⟩
  by_contra neq
  have sub : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨mp,Finset.singleton_subset_iff.mpr mq⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair neq] at both
  exact two (((mul_dvd_mul pd qd).trans both).mul_left _)

private theorem no_child {a q c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (off : c∈({5,7,11,13,17,19}:Finset ℕ)) : ¬c∣q+1 := by
  intro edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at off
  rcases off with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have m := child_mem pr bal (by decide) (by decide) mem edge
  all_goals first | exact (pr _ m).2.2.2.2 (by decide) | exact (pr _ m).2.2.1 rfl

theorem small_suppliers {a q : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (edge : 43∣q+1) :
    q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q := by
  by_cases big : 2063≤q
  · exact Or.inr (Or.inr (Or.inr big))
  have check : ∀ t : Fin 2063, 43∣t.val+1 → t.val.Prime →
      (∀c∈({5,7,11,13,17,19}:Finset ℕ),¬c∣t.val+1) → t.val=257 ∨ t.val=773 ∨ t.val=1031 := by decide +kernel
  rcases check ⟨q,by omega⟩ edge (pr q mem).1 (fun c h => no_child pr bal mem h) with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem erase257 {a : ℕ} {U : Finset ℕ} (mem : 257∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 257,(p+1))=2^(a+1)*(3^7*257)*(∏p∈U.erase 257,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem erase773 {a : ℕ} {U : Finset ℕ} (mem : 773∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 773,(p+1))=2^(a+1)*(3^6*773)*(∏p∈U.erase 773,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem forced257 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (idx : a%16=8) : 257∈U :=
  seed_mem pr bal (by norm_num) (by decide) (odd_seed (d:=8) idx (by decide))

end OMA.Thirteen43

/- Two-adic alternatives for the exponent of the normalized 3^8·43 source. -/
namespace OMA.Thirteen43
open Finset

private theorem next {a d : ℕ} (hd : 0<d) (div : d∣a) (bad : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨n,hn⟩ := div
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨t,by rw [hn,ht]; ring⟩
  · have h : a=d+(2*d)*t := by rw [hn,ht]; ring
    have lt : d<2*d := by omega
    exact (bad (by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])).elim

/-- Every even exponent allowed by the original reduction is eight modulo
sixteen or a multiple of 2^20. Each intermediate Fermat factor has a
successor path ending at a prime prohibited by the original equation. -/
theorem exponent_phases {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (base : ∀d∈({2,4,16,32,64}:Finset ℕ), a%(2*d)≠d) :
    Odd a ∨ a%16=8 ∨ 1048576∣a := by
  rcases Nat.even_or_odd a with even|odd
  swap
  · exact Or.inl odd
  by_cases eight : a%16=8
  · exact Or.inr (Or.inl eight)
  apply Or.inr
  apply Or.inr
  have d2 : 2∣a := even.two_dvd
  have d4 : 4∣a := by
    have off : a%4≠2 := base 2 (by decide)
    exact next (d:=2) (by decide) d2 off
  have d8 : 8∣a := by
    have off : a%8≠4 := base 4 (by decide)
    exact next (d:=4) (by decide) d4 off
  have d16 : 16∣a := by
    have off : a%16≠8 := eight
    exact next (d:=8) (by decide) d8 off
  have d32 : 32∣a := by
    have off : a%32≠16 := base 16 (by decide)
    exact next (d:=16) (by decide) d16 off
  have d64 : 64∣a := by
    have off : a%64≠32 := base 32 (by decide)
    exact next (d:=32) (by decide) d32 off
  have d128 : 128∣a := by
    have off : a%128≠64 := base 64 (by decide)
    exact next (d:=64) (by decide) d64 off
  have d256 : 256∣a := by
    have off : a%256≠128 := excluded_fermat_indices pr bal 7 (by decide)
    exact next (d:=128) (by decide) d128 off
  have d512 : 512∣a := by
    have off : a%512≠256 := excluded_fermat_indices pr bal 8 (by decide)
    exact next (d:=256) (by decide) d256 off
  have d1024 : 1024∣a := by
    have off : a%1024≠512 := excluded_fermat_indices pr bal 9 (by decide)
    exact next (d:=512) (by decide) d512 off
  have d2048 : 2048∣a := by
    have off : a%2048≠1024 := excluded_fermat_indices pr bal 10 (by decide)
    exact next (d:=1024) (by decide) d1024 off
  have d4096 : 4096∣a := by
    have off : a%4096≠2048 := excluded_fermat_indices pr bal 11 (by decide)
    exact next (d:=2048) (by decide) d2048 off
  have d8192 : 8192∣a := by
    have off : a%8192≠4096 := excluded_fermat_indices pr bal 12 (by decide)
    exact next (d:=4096) (by decide) d4096 off
  have d16384 : 16384∣a := by
    have off : a%16384≠8192 := excluded_fermat_indices pr bal 13 (by decide)
    exact next (d:=8192) (by decide) d8192 off
  have d32768 : 32768∣a := by
    have off : a%32768≠16384 := no_fermat_14 pr bal
    exact next (d:=16384) (by decide) d16384 off
  have d65536 : 65536∣a := by
    have off : a%65536≠32768 := excluded_fermat_indices pr bal 15 (by decide)
    exact next (d:=32768) (by decide) d32768 off
  have d131072 : 131072∣a := by
    have off : a%131072≠65536 := excluded_fermat_indices pr bal 16 (by decide)
    exact next (d:=65536) (by decide) d65536 off
  have d262144 : 262144∣a := by
    have off : a%262144≠131072 := excluded_fermat_indices pr bal 17 (by decide)
    exact next (d:=131072) (by decide) d131072 off
  have d524288 : 524288∣a := by
    have off : a%524288≠262144 := excluded_fermat_indices pr bal 18 (by decide)
    exact next (d:=262144) (by decide) d262144 off
  have d1048576 : 1048576∣a := by
    have off : a%1048576≠524288 := excluded_fermat_indices pr bal 19 (by decide)
    exact next (d:=524288) (by decide) d524288 off
  exact d1048576

end OMA.Thirteen43

/- Exact rational caps for the two small supports. -/
namespace Forest43Gap
open Finset

def v0 : Finset ℕ := {191,8191,16381}
theorem cert0 : (∏p∈v0,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v0.card+1)*(100002/99998)<129/128 := by
  norm_num [v0, Finset.prod_insert, Finset.card_insert_of_notMem]

def v1 : Finset ℕ := {383,1531,2297,3061,6121,6143,8191,9187,12241,13781,16381,18371,24481,24571,36767,36857,48991,55127,73483,97927,98047}
theorem cert1 : (∏p∈v1,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v1.card+1)*(100002/99998)<129/128 := by
  norm_num [v1, Finset.prod_insert, Finset.card_insert_of_notMem]

end Forest43Gap

/- A one-charge Graham forest cannot have mass between 129/128 and 128/127. -/
namespace Forest43Gap
open Finset
set_option maxRecDepth 8192 in


private theorem cons_covered {S V : Finset ℕ} {p : ℕ} {L : List ℕ}
    (head : p∈S → p∈V) (tail : ∀q∈L,q∈S → q∈V) :
    ∀q∈p::L,q∈S → q∈V := by
  intro q h
  rcases List.mem_cons.mp h with rfl|keep
  · exact head
  · exact tail q keep
set_option maxRecDepth 8192 in

private theorem mass_mono {S T : Finset ℕ} (h : S⊆T) :
    (∏p∈S,(1+1/(p:ℚ)))≤∏p∈T,(1+1/(p:ℚ)) := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have hh : 0≤1/(p:ℚ) := by positivity
    linarith
set_option maxRecDepth 8192 in

private theorem finish {S V : Finset ℕ} (sub : S.filter (·≤100000)⊆V)
    (hf : let T:=S.filter (·≤100000)
      (∏p∈S,(1+1/(p:ℚ)))≤(∏p∈T,(1+1/(p:ℚ)))*
        ((100002:ℚ)/100000)^(T.card+1)*(100002/99998))
    (check : (∏p∈V,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(V.card+1)*(100002/99998)<129/128) :
    (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have h1 := mass_mono sub
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤100002/100000)
    (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  apply lt_of_le_of_lt hf
  apply lt_of_le_of_lt _ check
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
    (Finset.prod_nonneg (fun p _ => by positivity))) (by norm_num)
set_option maxRecDepth 8192 in

private theorem prime47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime127 : Nat.Prime 127 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime281 : Nat.Prime 281 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime383 : Nat.Prime 383 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime563 : Nat.Prime 563 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime751 : Nat.Prime 751 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime761 : Nat.Prime 761 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1123 : Nat.Prime 1123 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1523 : Nat.Prime 1523 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1531 : Nat.Prime 1531 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime2251 : Nat.Prime 2251 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime2297 : Nat.Prime 2297 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime3061 : Nat.Prime 3061 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime4583 : Nat.Prime 4583 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6091 : Nat.Prime 6091 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6121 : Nat.Prime 6121 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6143 : Nat.Prime 6143 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6737 : Nat.Prime 6737 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime9007 : Nat.Prime 9007 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime12241 : Nat.Prime 12241 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime18371 : Nat.Prime 18371 := by norm_num

set_option maxRecDepth 8192 in
/-- The gap uses the checked list of small primes and Graham's tail estimate. -/
theorem mass_gap {S : Finset ℕ} (prime : ∀ p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S)
    (unique : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) : (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have coarse : (∏p∈S,(1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) :=
    upper.le.trans (by norm_num)
  obtain ⟨large,three,tail⟩ := PhiTenLaw.metric prime child unique budget coarse
  have pool := PhiTenLaw.finite prime child square budget large
  have m47 : 47∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have m127 : 127∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have down {p c : ℕ} (no : c∉S) (pr : c.Prime) (odd : c≠2) (nt : c≠3) (dvd : c∣p+1) : p∉S :=
    fun hp => no (child c pr odd nt p hp dvd)
  by_cases m191 : 191∈S
  · have off {p : ℕ} (ne : p≠191) (div : 3∣p+1) : p∉S :=
      fun h => ne (three p h 191 m191 div (by decide))
    have m281 : 281∉S := off (by decide) (by decide)
    have m383 : 383∉S := off (by decide) (by decide)
    have m563 : 563∉S := off (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := off (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := off (by decide) (by decide)
    have m1531 : 1531∉S := down m383 prime383 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m2297 : 2297∉S := off (by decide) (by decide)
    have m3061 : 3061∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := off (by decide) (by decide)
    have m4583 : 4583∉S := off (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6121 : 6121∉S := down m3061 prime3061 (by decide) (by decide) (by decide)
    have m6143 : 6143∉S := off (by decide) (by decide)
    have m6737 : 6737∉S := off (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := off (by decide) (by decide)
    have m9137 : 9137∉S := off (by decide) (by decide)
    have m9187 : 9187∉S := down m2297 prime2297 (by decide) (by decide) (by decide)
    have m12241 : 12241∉S := down m6121 prime6121 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := off (by decide) (by decide)
    have m13781 : 13781∉S := off (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := off (by decide) (by decide)
    have m18371 : 18371∉S := off (by decide) (by decide)
    have m24481 : 24481∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m24571 : 24571∉S := down m6143 prime6143 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := off (by decide) (by decide)
    have m27011 : 27011∉S := off (by decide) (by decide)
    have m36527 : 36527∉S := off (by decide) (by decide)
    have m36551 : 36551∉S := off (by decide) (by decide)
    have m36671 : 36671∉S := off (by decide) (by decide)
    have m36767 : 36767∉S := off (by decide) (by decide)
    have m36857 : 36857∉S := off (by decide) (by decide)
    have m48767 : 48767∉S := off (by decide) (by decide)
    have m48991 : 48991∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := off (by decide) (by decide)
    have m53951 : 53951∉S := off (by decide) (by decide)
    have m55127 : 55127∉S := off (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := off (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m73483 : 73483∉S := down m18371 prime18371 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := off (by decide) (by decide)
    have m97927 : 97927∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m98047 : 98047∉S := down m383 prime383 (by decide) (by decide) (by decide)
    apply finish (V:=v0) ?_ tail cert0
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v0 := by simp
    have cover1 := cons_covered (p:=98047) (fun h => (m98047 h).elim) cover0
    have cover2 := cons_covered (p:=97927) (fun h => (m97927 h).elim) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun h => (m73483 h).elim) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun h => (m55127 h).elim) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun h => (m48991 h).elim) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun h => (m36857 h).elim) cover12
    have cover14 := cons_covered (p:=36767) (fun h => (m36767 h).elim) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun h => (m24571 h).elim) cover20
    have cover22 := cons_covered (p:=24481) (fun h => (m24481 h).elim) cover21
    have cover23 := cons_covered (p:=18371) (fun h => (m18371 h).elim) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v0]) cover25
    have cover27 := cons_covered (p:=13781) (fun h => (m13781 h).elim) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun h => (m12241 h).elim) cover28
    have cover30 := cons_covered (p:=9187) (fun h => (m9187 h).elim) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v0]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun h => (m6143 h).elim) cover35
    have cover37 := cons_covered (p:=6121) (fun h => (m6121 h).elim) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun h => (m3061 h).elim) cover41
    have cover43 := cons_covered (p:=2297) (fun h => (m2297 h).elim) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun h => (m1531 h).elim) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun h => (m383 h).elim) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun _ => by norm_num [v0]) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
  · have no191 : 191∉S := m191
    have m281 : 281∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m563 : 563∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m4583 : 4583∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6737 : 6737∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m9137 : 9137∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m27011 : 27011∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m36527 : 36527∉S := down m761 prime761 (by decide) (by decide) (by decide)
    have m36551 : 36551∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m36671 : 36671∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m48767 : 48767∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m53951 : 53951∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := down m6091 prime6091 (by decide) (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := down m281 prime281 (by decide) (by decide) (by decide)
    apply finish (V:=v1) ?_ tail cert1
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v1 := by simp
    have cover1 := cons_covered (p:=98047) (fun _ => by norm_num [v1]) cover0
    have cover2 := cons_covered (p:=97927) (fun _ => by norm_num [v1]) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun _ => by norm_num [v1]) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun _ => by norm_num [v1]) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun _ => by norm_num [v1]) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun _ => by norm_num [v1]) cover12
    have cover14 := cons_covered (p:=36767) (fun _ => by norm_num [v1]) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun _ => by norm_num [v1]) cover20
    have cover22 := cons_covered (p:=24481) (fun _ => by norm_num [v1]) cover21
    have cover23 := cons_covered (p:=18371) (fun _ => by norm_num [v1]) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v1]) cover25
    have cover27 := cons_covered (p:=13781) (fun _ => by norm_num [v1]) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun _ => by norm_num [v1]) cover28
    have cover30 := cons_covered (p:=9187) (fun _ => by norm_num [v1]) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v1]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun _ => by norm_num [v1]) cover35
    have cover37 := cons_covered (p:=6121) (fun _ => by norm_num [v1]) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun _ => by norm_num [v1]) cover41
    have cover43 := cons_covered (p:=2297) (fun _ => by norm_num [v1]) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun _ => by norm_num [v1]) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun _ => by norm_num [v1]) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun h => (no191 h).elim) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
end Forest43Gap

/- The seventh-cyclotomic split identifies the one-charge 43 component. -/
namespace Forest43Gap

/-- Once the 43 component contains 11 as well, its stripped mass is in the forbidden gap. -/
theorem phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (129:ℚ)/128<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0<H := by dsimp [H]; positivity
  have ltKH : K<H := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) more
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posXY : 0<X*Y := mul_pos (by linarith) (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<11/10 := by
    have t := mul_le_mul_of_nonneg_left minY (by linarith : 0≤X)
    linarith
  have lo : (2:ℚ)^u < 2^i*3^j := by
    change K<_
    rw [←first]
    nlinarith only [oneX,mul_nonneg (show 0≤K by linarith) (sub_nonneg.mpr oneX)]
  have hi : 8*((2:ℚ)^i*3^j)<9*2^u := by
    change _<9*K
    rw [←first]
    have t := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨seven,exponent⟩ := ThirteenPhase.dyadic_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  have pk : K=2^i*2048 := by
    dsimp only [K]
    rw [←exponent,pow_add]
    norm_num
  rw [seven] at first
  norm_num at first
  have one : 2048*(K+1)*X=2187*K := by linarith
  have same : 8*K*(H+1)*Y=9*H*(K+1) := by
    have t := congrArg (fun r : ℚ => r*(K+1)) total
    have s := congrArg (fun r : ℚ => 8*(H+1)*Y*r) one
    nlinarith only [t,s]
  have yl : 9/8<Y := by
    by_contra! small
    have t := mul_le_mul_of_nonneg_left small (show 0≤8*K*(H+1) by positivity)
    nlinarith only [t,same,ltKH]
  have yu : 8*K*Y<9*(K+1) := by
    by_contra! high
    have t := mul_le_mul_of_nonneg_right high (show 0≤H+1 by linarith)
    nlinarith only [t,same,kmin]
  have limit := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤8*Y-9 by linarith)
  exact ⟨seven,by linarith,by nlinarith only [limit,yu]⟩

end Forest43Gap

/- The allocation of 43 and its successor 11 in the two factors of 2^(7u)+1.
Restoring the two stripped primes gives the allocation at total ternary budget
nine from ThirteenEleven. Removing both nodes preserves closure in the second
source, including closure at 11 and 43. -/
namespace Thirteen43Allocation
open Finset

abbrev weight (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

structure Branch (a u : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  S : Finset ℕ
  i : ℕ
  j : ℕ
  jle : j≤9
  first : ((2:ℚ)^u+1)*weight X = 2^i*3^j
  total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a
  oneX : 1≤weight X
  minY : 48/43≤weight Y
  removed : weight Y*(43/48)=weight S
  prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3
  child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S
  unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q
  square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1
  budget : j=7 → (∑p∈S,(p+1).factorization 3)≤1
  k : ℕ
  l : ℕ
  powers : i+k=a-14 ∧ j+l=9
  exactRemaining : ((2^(7*u)+1)/(2^u+1)/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p)
  oneRemaining : j=7 → ((2^(7*u)+1)/(2^u+1)/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)

theorem seed_product (u : ℕ) :
    (2^u+1)*((2^(7*u)+1)/(2^u+1)) = 2^(7*u)+1 := by
  apply Nat.mul_div_cancel'
  rw [Nat.mul_comm 7 u,pow_mul]
  simpa only [one_pow] using (by decide : Odd 7).nat_add_dvd_pow_add_pow (2^u) 1

theorem residue_43 {a : ℕ} (h : 43∣2^a+1) : a%14=7 := by
  have small : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add]; congr 1; omega
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] :=
           ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have hd := Nat.modEq_zero_iff_dvd.mp ((small.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide
  exact table ⟨a%14,by omega⟩ hd

theorem in_second {u : ℕ} (odd : Odd u) (no7 : ¬7∣u) :
    43∣(2^(7*u)+1)/(2^u+1) := by
  have both : 43∣2^(7*u)+1 := by
    rw [pow_mul]
    exact (by decide : 43∣2^7+1).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^7) 1)
  have first : ¬43∣2^u+1 := fun h => no7 ⟨2*(u/14)+1,by have := residue_43 h; omega⟩
  rw [← seed_product] at both
  exact ((by decide : Nat.Prime 43).dvd_mul.mp both).resolve_left first

theorem two_sources {R : Finset ℕ} {a u : ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃ X⊆R, ∃ i j k l : ℕ, 43∈R\X ∧ 11∈R\X ∧
      (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p) ∧
      ((2^(7*u)+1)/(2^u+1))*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p) ∧
      i+k=a-14 ∧ j+l=9 := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*((2^(7*u)+1)/(2^u+1))*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [seed_product,←au]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,s2,s3⟩ := ThirteenEleven.allocation pr eq
  have yp : ∀p∈R\X,p.Prime := fun p m => (pr p (Finset.mem_sdiff.mp m).1).1
  have y43 := ThirteenEleven.source_divisor yp cy (by decide : Nat.Prime 43)
    (by decide) (by decide) (in_second odd no7)
  have y11 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11)
    (by decide) (by decide)).1 43 y43 (by decide)
  exact ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩

theorem trimmed {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1) ∧
    (l=2 → (∑p∈S,(p+1).factorization 3)≤1) := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have yp : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have no43 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 43) (by decide) (by decide)).2.2.2 div
  have only := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11) (by decide) (by decide)).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc c2 c3 p mp edge
    have mem := (ThirteenEleven.forest_facts yp cy hc c2 c3).1 p (sub mp) edge
    have c43 : c≠43 := fun h => no43 p (sub mp) (h ▸ edge)
    have c11 : c≠11 := by
      rintro rfl
      have eq := only p (sub mp) 43 y43 edge (by decide)
      exact (mem_erase.mp mp).1 eq
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,mem⟩⟩
  · intro c hc c2 c3 p mp q mq
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.1 p (sub mp) q (sub mq)
  · intro c hc c2 c3 p mp
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.2.1 p (sub mp)
  · intro hl
    have val := ThirteenEleven.pool_valuation yp cy 3
    have no : 3∉Y := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,zero_add,add_zero] at val
    have split := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    have one : (12:ℕ).factorization 3=1 := by decide +kernel
    change _ + (12:ℕ).factorization 3 = _ at split
    rw [one] at split
    have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    omega

/-- Removing 43 and 11 cancels both denominator primes. The numerator at
43 supplies 11, so only a division by 43 is required in the source. -/
theorem trimmed_balance {Y : Finset ℕ} {D k l : ℕ} (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) ∧
      (l=2 → (D/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)) := by
  let S := (Y.erase 11).erase 43
  have in43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have numerator : (∏p∈Y,(p+1)) = (12*44)*(∏p∈S,(p+1)) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p+1) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p+1) in43]
    change 12*(44*_)=(12*44)*_
    ring
  have denominator : (∏p∈Y,p) = (11*43)*(∏p∈S,p) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p) in43]
    ring
  rw [numerator,denominator] at cy
  have canc : 43*(D/43)=D := Nat.mul_div_cancel' div
  rw [←canc] at cy
  have eq : (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11*43)
    linear_combination cy
  refine ⟨eq,?_⟩
  rintro rfl
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  linear_combination eq

theorem trimmed_subset {U X : Finset ℕ} :
    (((insert 11 (insert 43 U) \ X).erase 11).erase 43)⊆U := by
  intro p m
  obtain ⟨n43,m⟩ := mem_erase.mp m
  obtain ⟨n11,m⟩ := mem_erase.mp m
  rcases mem_insert.mp (mem_sdiff.mp m).1 with h|m
  · exact (n11 h).elim
  · exact (mem_insert.mp m).resolve_left n43

theorem branch {a u : ℕ} {U : Finset ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    Nonempty (Branch a u) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  obtain ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩ := two_sources floor au odd no7 rp glob
  let Y := R\X
  let S := (Y.erase 11).erase 43
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => rp p (mem_sdiff.mp m).1
  have sp : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => yp p (mem_of_mem_erase (mem_of_mem_erase m))
  obtain ⟨child,unique,square,budget⟩ := trimmed yp y43 y11 (in_second odd no7) cy
  obtain ⟨remain,oneRemain⟩ := trimmed_balance y43 y11 (in_second odd no7) cy
  have first := ThirteenPhase.scalar (fun p m => (rp p (sub m)).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have firstErase := ThirteenPhase.eleven_weight y11
  have second : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have secondErase := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p : ℕ => 1+1/(p:ℚ)) second
  change weight S*(1+1/(43:ℚ))=weight (Y.erase 11) at secondErase
  have removed : weight Y*(43/48)=weight S := by
    change weight Y=weight (Y.erase 11)*(12/11) at firstErase
    rw [firstErase,←secondErase]
    ring
  have minY : 48/43≤weight Y := by
    have one : 1≤weight S := ThirteenPhase.weight_one_le S
    linarith
  exact ⟨⟨X,Y,S,i,j,by omega,first,total,ThirteenPhase.weight_one_le X,minY,removed,
    sp,child,unique,square,fun seven => budget (by omega),k,l,⟨s2,s3⟩,remain,
    fun seven => oneRemain (by omega)⟩⟩

end Thirteen43Allocation

/- The repeated-prime exponent thirteen admits no input with 43 in the dyadic seed. -/
namespace OMA.Thirteen43
open Finset

theorem no_seed_43 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ), a%(2*d)≠d) : ¬43∣2^a+1 := by
  intro seed
  obtain ⟨u,au,odd,no7,hu⟩ := large_quotient pr bal floor sieve seed
  obtain ⟨b⟩ := Thirteen43Allocation.branch floor au odd no7 pr bal
  obtain ⟨seven,low,high⟩ := Forest43Gap.phases hu (by omega : u<a) b.jle b.first b.total b.oneX b.minY
  rw [b.removed] at low high
  exact (not_lt_of_ge low.le) (Forest43Gap.mass_gap b.prime b.child b.unique b.square (b.budget seven) high)

end OMA.Thirteen43

/- A quantitative gap for Graham forests with one occurrence of 3 and one of 43. -/
namespace Forest43Gap
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
set_option maxRecDepth 12000 in


private def B (n : ℕ) : ℚ := ((n:ℚ)+1)/(n-1)
set_option maxRecDepth 12000 in
private def W (n : ℕ) : ℚ := if n=191 ∨ n=257 then 503/500 else B n
set_option maxRecDepth 12000 in

private theorem weight_bounds {n : ℕ} (prime : n.Prime) :
    1 + 1/(n:ℚ) ≤ W n ∧ W n ≤ B n := by
  by_cases special : n=191 ∨ n=257
  · rcases special with rfl|rfl <;> norm_num [W,B]
  · simpa [W,special,B] using And.intro (one_add_le_B prime.two_le) (le_rfl : B n≤B n)
set_option maxRecDepth 12000 in

private theorem weight_step {c p : ℕ} (pc : c.Prime) (pp : p.Prime)
    (sz : 2*c≤p+1) (dv : c∣p+1) : (1+1/(c:ℚ))*W p ≤ W c := by
  have whole := mul_le_mul_of_nonneg_left (weight_bounds pp).2 (show (0:ℚ)≤1+1/(c:ℚ) by positivity)
  by_cases spec : c=191 ∨ c=257
  · rcases spec with rfl|rfl
    · obtain ⟨k,eq⟩ := dv
      have low : 2673≤p := by
        by_contra! no
        have h : ∀ m : Fin 14, ¬Nat.Prime (191*m.val-1) := by decide +kernel
        exact (h ⟨k,by omega⟩) (by simpa only [show 191*k-1=p by omega] using pp)
      have bound := B_anti (by decide : 2≤2673) low
      change B p≤B 2673 at bound
      exact whole.trans ((mul_le_mul_of_nonneg_left bound (by norm_num)).trans (by norm_num [B,W]))
    · obtain ⟨k,eq⟩ := dv
      have low : 1027≤p := by
        by_contra! no
        have h : ∀ m : Fin 4, ¬Nat.Prime (257*m.val-1) := by decide +kernel
        exact (h ⟨k,by omega⟩) (by simpa only [show 257*k-1=p by omega] using pp)
      have bound := B_anti (by decide : 2≤1027) low
      change B p≤B 1027 at bound
      exact whole.trans ((mul_le_mul_of_nonneg_left bound (by norm_num)).trans (by norm_num [B,W]))
  · exact whole.trans (by simpa [W,spec,B] using B_step pc.two_le sz)
set_option maxRecDepth 12000 in

private def tests : Finset ℕ := {5,7,11,13,19,23,29,37,47,53}
set_option maxRecDepth 12000 in
private theorem safe : ∀c∈tests,c.Prime ∧ c≠2 ∧ c≠3 ∧ c≠43 ∧ c<129 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem three_table : ∀v : Fin 335,129≤v.val → v.val.Prime → 3∣v.val+1 →
    v.val=191 ∨ v.val=257 ∨ ∃c∈tests,c∣v.val+1 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem table43 : ∀k : Fin 128, let p := 43*k.val-1
    129≤p → p.Prime → ¬3∣p+1 → ¬43^2∣p+1 → ∃c∈tests,c∣p+1 := by
  let trial : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have tab : ∀k : Fin 128, let p := 43*k.val-1
      129≤p → ¬3∣p+1 → ¬43^2∣p+1 → (∃c∈tests,c∣p+1) ∨ ∃f∈trial,1<f ∧ f<p ∧ f∣p := by decide +kernel
  intro k
  dsimp only
  intro lo pr no three
  obtain good|⟨f,_,f1,fp,dv⟩ := tab k lo no three
  · exact good
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
set_option maxRecDepth 12000 in

private theorem leaf_cap {S : Finset ℕ} {p : ℕ} (hp : p∈S) (prime : p.Prime)
    (low : 129≤p) (none : ∀c∈tests,¬c∣p+1) (b43 : (∑q∈S,(q+1).factorization 43)≤1)
    (endpt : 3∣p+1 ∨ 43∣p+1) :
    W p ≤ (503/500:ℚ)^((p+1).factorization 3)*(5504/5502:ℚ)^((p+1).factorization 43) := by
  by_cases d3 : 3∣p+1
  · have b : W p≤503/500 := by
      by_cases sz : 335≤p
      · exact (weight_bounds prime).2.trans ((B_anti (by decide : 2≤335) sz).trans (by norm_num))
      · rcases three_table ⟨p,by omega⟩ low prime d3 with h|h|⟨c,mem,dv⟩
        · change p=191 at h
          simp [W,h]
        · change p=257 at h
          simp [W,h]
        · exact (none c mem dv).elim
    have pos := Nat.prime_three.factorization_pos_of_dvd (by omega) d3
    apply b.trans
    apply (show (503/500:ℚ)≤(503/500:ℚ)^((p+1).factorization 3) by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤503/500) pos).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · have d43 := endpt.resolve_left d3
    have val := (single_le_sum (fun q (_ : q∈S) => Nat.zero_le ((q+1).factorization 43)) hp).trans b43
    have nsq : ¬43^2∣p+1 := fun h => by
      have hv := ((show Nat.Prime 43 by norm_num).pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp h
      omega
    have lo : 5503≤p := by
      by_contra! lt
      obtain ⟨k,hk⟩ := d43
      have eq : 43*k-1=p := by omega
      obtain ⟨c,mem,dv⟩ := table43 ⟨k,by omega⟩ (eq ▸ low) (eq ▸ prime) (eq ▸ d3) (eq ▸ nsq)
      exact none c mem (eq ▸ dv)
    have b : W p≤5504/5502 := (weight_bounds prime).2.trans ((B_anti (by decide : 2≤5503) lo).trans (by norm_num))
    have pos := (show Nat.Prime 43 by norm_num).factorization_pos_of_dvd (by omega) d43
    apply b.trans
    apply (show (5504/5502:ℚ)≤(5504/5502:ℚ)^((p+1).factorization 43) by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5504/5502) pos).trans
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

set_option maxRecDepth 12000 in
/-- A one-charge forest remains below 1.007 even when one endpoint may additionally feed 43. -/
theorem general_mass_gap {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (child : ∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (b3 : (∑p∈S,(p+1).factorization 3)≤1) (b43 : (∑p∈S,(p+1).factorization 43)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) :
    (∏p∈S,(1+1/(p:ℚ))) ≤ (708739072:ℚ)/703912125 := by
  classical
  have large {p : ℕ} (hp : p∈S) : 129≤p := by
    by_contra! sm
    have n128 : p≠128 := fun eq => (by decide : ¬Nat.Prime 128) (eq ▸ prime p hp)
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    have le : (p:ℚ)≤127 := by exact_mod_cast (show p≤127 by omega)
    have wt : (∏x∈({p}:Finset ℕ),(1+1/(x:ℚ)))≤∏x∈S,(1+1/(x:ℚ)) := by
      apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      · intro q _; positivity
      · intro q _ _
        have posq : 0≤1/(q:ℚ) := by positivity
        linarith
    rw [prod_singleton] at wt
    linarith [one_div_le_one_div_of_le pos le]
  have odd {p : ℕ} (hp : p∈S) : p≠2 := by have := large hp; omega
  let N : Finset ℕ := {3,43}
  obtain ⟨g,rule⟩ := exists_child N
  let L := S.filter (fun q => g q∉S)
  have sub : L⊆S := filter_subset _ _
  have intern {p : ℕ} (hp : p∈S) (stay : g p∈S) : 2*g p≤p+1 :=
    two_mul_le (prime _ stay) (odd stay) (prime _ hp) (odd hp) (rule p).1
  have path : (∏p∈S,(1+1/(p:ℚ)))≤∏p∈L,W p := by
    apply path_bound g W S.card S rfl (fun p hp => (prime p hp).pos)
    · intro p hp stay; have := intern hp stay; have := large stay; omega
    · intro p hp q hq stay eq
      have lo := large stay
      exact unique _ (prime _ stay) (by omega) (by omega) (by omega) p hp q hq (rule p).1 (eq ▸ (rule q).1)
    · exact fun p hp => (weight_bounds (prime p hp)).1
    · exact fun p hp stay => weight_step (prime _ stay) (prime _ hp) (intern hp stay) (rule p).1
  have leaf {q : ℕ} (hq : q∈L) : ∀ c,c.Prime → c≠2 → c∣q+1 → c∈N := by
    have g1 : g q=1 := by
      by_contra ne
      obtain ⟨gp,g2,gn⟩ := (rule q).2.2.1 ne
      have n3 : g q≠3 := fun eq => gn (eq ▸ (by decide : 3∈N))
      have n43 : g q≠43 := fun eq => gn (eq ▸ (by decide : 43∈N))
      exact (mem_filter.mp hq).2 (child _ gp g2 n3 n43 q (sub hq) (rule q).1)
    exact (rule q).2.1 g1
  let M := L.filter (fun q => ∃k : ℕ,q+1=2^k)
  let A := L.filter (fun q => ¬∃k : ℕ,q+1=2^k)
  have ms : M⊆S := (filter_subset _ _).trans sub
  have rs : A⊆S := (filter_subset _ _).trans sub
  have pos {p : ℕ} (hp : p∈S) : 0≤W p := (show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (weight_bounds (prime p hp)).1
  have mm : (∏q∈M,W q)≤(8192:ℚ)/8188 := by
    apply (prod_le_prod (fun q hq => pos (ms hq)) (fun q hq => (weight_bounds (prime q (ms hq))).2)).trans
    apply (tail_bound M.card M 8191 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro q h
      obtain ⟨k,eq⟩ := (mem_filter.mp h).2
      by_cases hi : 13≤k
      · have e := Nat.pow_le_pow_right (by decide : 0<2) hi
        norm_num at e
        omega
      · have table : ∀ k : Fin 13, 129≤2^k.val-1 → ¬Nat.Prime (2^k.val-1) := by
          intro k
          fin_cases k <;> norm_num
        have rep : 2^k-1=q := by omega
        exact (table ⟨k,by omega⟩ (rep ▸ large (ms h)) (rep ▸ prime q (ms h))).elim
    · intro q h r m lt
      obtain ⟨k,qe⟩ := (mem_filter.mp h).2
      obtain ⟨l,re⟩ := (mem_filter.mp m).2
      have kl : k<l := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0<2) no
        omega
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
      rw [pow_succ] at this
      omega
  have point {p : ℕ} (hp : p∈A) :
      W p≤(503/500:ℚ)^((p+1).factorization 3)*(5504/5502:ℚ)^((p+1).factorization 43) := by
    have hL := (mem_filter.mp hp).1
    apply leaf_cap (rs hp) (prime p (rs hp)) (large (rs hp)) _ b43
    · obtain ⟨k,d,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
      have d1 : d≠1 := by rintro rfl; exact (mem_filter.mp hp).2 ⟨k,by simpa using eq⟩
      have pr := Nat.minFac_prime d1
      have dvd := Nat.minFac_dvd d
      have c2 : d.minFac≠2 := fun same => nd (same ▸ dvd)
      have hit : d.minFac∣p+1 := eq ▸ dvd.mul_left _
      have one := leaf hL _ pr c2 hit
      simp only [N,mem_insert,mem_singleton] at one
      exact one.elim (fun h => Or.inl (h ▸ hit)) (fun h => Or.inr (h ▸ hit))
    · intro c hc hd
      obtain ⟨cp,h2,h3,h43,small⟩ := safe c hc
      exact Nat.not_le_of_lt small (large (child c cp h2 h3 h43 p (rs hp) hd))
  have aa : (∏p∈A,W p)≤(503/500:ℚ)*(5504/5502) := by
    apply (prod_le_prod (fun q hq => pos (rs hq)) (fun q hq => point hq)).trans
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    have c3 := (sum_le_sum_of_subset rs (f:=fun p : ℕ => (p+1).factorization 3)).trans b3
    have c43 := (sum_le_sum_of_subset rs (f:=fun p : ℕ => (p+1).factorization 43)).trans b43
    simpa using mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤503/500) c3)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5504/5502) c43) (by positivity) (by positivity)
  have both := mul_le_mul mm aa (prod_nonneg (fun p hp => pos (rs hp))) (by norm_num)
  change (∏p∈M,W p)*(∏p∈A,W p)≤_ at both
  rw [prod_filter_mul_prod_filter_not] at both
  exact path.trans (both.trans (by norm_num))
end Forest43Gap

/- The dyadic factor containing 11 and 43 must carry all nine occurrences of 3. -/
namespace Forest43Gap

private theorem paid_interval {u i j : ℕ} (hj : j≤9) (lo : 11*2^u<10*(2^i*3^j))
    (hi : 100*(2^i*3^j)<121*2^u) :
    (j=2 ∧ i+3=u) ∨ (j=9 ∧ i+14=u) := by
  let d := Nat.log 2 (3^j)
  have bot : 2^d≤3^j := Nat.pow_log_le_self 2 (by positivity)
  have top : 3^j<2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have l : 2^(i+d)≤2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ bot
  have h : 2^i*3^j<2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left top (by positivity)
  have i1 : u < i+d+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have i2 : i+d < u+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]
    omega
  have du : u=i+d := by omega
  rw [du,pow_add] at lo hi
  have low : 11*2^d < 10*3^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using lo
  have upper : 100*3^j<121*2^d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hi
  have table : ∀v : Fin 10, let f := Nat.log 2 (3^v.val)
      11*2^f <10*3^v.val → 100*3^v.val<121*2^f →
        (v.val=2 ∧ f=3) ∨ (v.val=9 ∧ f=14) := by decide +kernel
  rcases table ⟨j,by omega⟩ low upper with h|h
  · obtain ⟨j2,d3⟩ := h
    change d=3 at d3
    exact Or.inl ⟨j2,by omega⟩
  · obtain ⟨j9,d14⟩ := h
    change d=14 at d14
    exact Or.inr ⟨j9,by omega⟩

/-- The alternative with charge two falls strictly inside the general forest gap. -/
theorem paid_phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (minX : 48/43≤X) (oneY : 1≤Y) :
    (j=9 ∧ i+14=u) ∨ (j=2 ∧ (708739072:ℚ)/703912125<X*(43/48) ∧ X*(43/48)<128/127) := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have kpos : 0<K := by linarith
  have hpos : 0<H := by dsimp [H]; positivity
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posX : 0<X := by linarith
  have posXY : 0<X*Y := mul_pos posX (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<1202/1000 := by
    have t := mul_le_mul_of_nonneg_left oneY posX.le
    linarith
  have lo : 11*(2:ℚ)^u < 10*(2^i*3^j) := by
    change 11*K<_
    rw [←first]
    have b := mul_le_mul_of_nonneg_left minX (show 0≤K+1 by linarith)
    linarith
  have hi : 100*((2:ℚ)^i*3^j)<121*2^u := by
    change _<121*K
    rw [←first]
    have b := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨j2,iu⟩|rest := paid_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  · right
    have pk : K=2^i*8 := by dsimp only [K]; rw [←iu,pow_add]; norm_num
    rw [j2] at first
    norm_num at first
    have eq : 8*(K+1)*X=9*K := by linarith
    have xl : X<9/8 := by
      by_contra! no
      have b := mul_le_mul_of_nonneg_left no (show 0≤8*(K+1) by positivity)
      nlinarith only [eq,b]
    have xt := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤9-8*X by linarith)
    exact ⟨j2,by nlinarith only [eq,xt],by linarith⟩
  · exact Or.inl rest

end Forest43Gap

/- Allocation of an arbitrary nontrivial dyadic subfactor in the normalized
43-supplier equation. The two explicitly stated mass estimates are the only
external analytic inputs. All other properties follow from the source balances. -/
namespace Thirteen43Component
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏ p∈S, (1+1/(p:ℚ))

/-- The metric bound for a forest with one ternary charge and one 43 charge. -/
def GapLaw : Prop := ∀ {S : Finset ℕ}, (∀p∈S,p.Prime) →
    (∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,c∣p+1 → c∈S) →
    (∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) →
    (∑p∈S,(p+1).factorization 3)≤1 → (∑p∈S,(p+1).factorization 43)≤1 →
    mass S<128/127 → mass S≤708739072/703912125

/-- The dyadic comparison when the first source contains both removed primes. -/
def PaidLaw : Prop := ∀ {u a i j : ℕ} {X Y : ℚ}, 14≤u → j≤9 →
    ((2:ℚ)^u+1)*X=2^i*3^j → (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a →
    48/43≤X → 1≤Y →
    (j=9 ∧ i+14=u) ∨ (j=2 ∧ (708739072:ℚ)/703912125<X*(43/48) ∧ X*(43/48)<128/127)

private theorem erased_weight {Y : Finset ℕ} (y43 : 43∈Y) (y11 : 11∈Y) :
    mass Y*(43/48)=mass ((Y.erase 11).erase 43) ∧ 48/43≤ mass Y := by
  let S := (Y.erase 11).erase 43
  have w11 := ThirteenPhase.eleven_weight y11
  have e43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have w43 := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p:ℕ => 1+1/(p:ℚ)) e43
  change mass S*(1+1/(43:ℚ))=mass (Y.erase 11) at w43
  change mass Y=mass (Y.erase 11)*(12/11) at w11
  have removed : mass Y*(43/48)=mass S := by rw [w11,←w43]; ring
  have one : 1≤ mass S := ThirteenPhase.weight_one_le S
  exact ⟨removed,by linarith⟩

/-- Erasing 11 and 43 leaves at most one input divisible by 43. If the
component has ternary exponent two, 11 has already used one ternary input. -/
private theorem stripped_gap (gap : GapLaw) {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (bal : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) (ternary : l=2)
    (upper : mass Y*(43/48)<128/127) : mass Y*(43/48)≤708739072/703912125 := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have prY : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have rem := (erased_weight y43 y11).1
  rw [rem] at upper ⊢
  change mass S<_ at upper
  change mass S≤_
  have unique11 := (ThirteenEleven.forest_facts prY bal (by decide : Nat.Prime 11)
    (by decide) (by decide)).2.1
  apply gap (fun p m => prY p (sub m)) _ _ _ _ upper
  · intro c hc c2 c3 c43 p mp edge
    have found := (ThirteenEleven.forest_facts prY bal hc c2 c3).1 p (sub mp) edge
    have c11 : c≠11 := by
      rintro rfl
      exact (mem_erase.mp mp).1 (unique11 p (sub mp) 43 y43 edge (by decide))
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,found⟩⟩
  · intro c hc c2 c3 _ p mp q mq
    exact (ThirteenEleven.forest_facts prY bal hc c2 c3).2.1 p (sub mp) q (sub mq)
  · have v := ThirteenEleven.pool_valuation prY bal 3
    have off : 3∉Y := fun h => (pr 3 h).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,off,zero_add,add_zero] at v
    have sum := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    change _ + (12:ℕ).factorization 3 = _ at sum
    rw [show (12 : ℕ).factorization 3=1 by decide +kernel] at sum
    have sm := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    change (∑p∈(Y.erase 11).erase 43,(p+1).factorization 3)≤1
    omega
  · have v := ThirteenEleven.pool_valuation prY bal 43
    simp only [show ¬(43:ℕ)=2 by decide,show ¬(43:ℕ)=3 by decide,if_false,y43,if_true,
      zero_add,add_zero] at v
    have sm := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 43)
      sub (fun _ _ _ => Nat.zero_le _)
    omega

/-- Applies to every allocation satisfying the two natural-number balances. -/
theorem every_allocation (gap : GapLaw) (paid : PaidLaw) {a u D i j k l : ℕ} {R X : Finset ℕ}
    (hu : 14≤u) (more : u<a) (sub : X⊆R) (m43 : 43∈R)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p))
    (bx : (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p))
    (cy : D*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p))
    (weights : j+l=9) :
    43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧ j=9 ∧ i+14=u := by
  let Y := R\X
  have xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (sub m)
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (mem_sdiff.mp m).1
  have first := ThirteenPhase.scalar (fun p m => (xp p m).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*mass X*mass Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have both : 43∈X := by
    by_contra away
    have y43 : 43∈Y := mem_sdiff.mpr ⟨m43,away⟩
    have y11 := (ThirteenEleven.forest_facts (fun p m => (yp p m).1) cy
      (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 y43 (by decide)
    obtain ⟨seven,lo,hi⟩ := Forest43Gap.phases hu more (by omega : j≤9) first total
      (ThirteenPhase.weight_one_le X) (erased_weight y43 y11).2
    have cap := stripped_gap gap yp y43 y11 cy (by omega) hi
    linarith
  have x11 := (ThirteenEleven.forest_facts (fun p m => (xp p m).1) bx
    (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 both (by decide)
  have suppliers (p : ℕ) (mp : p∈R) (edge : 43∣p+1) : p∈X := by
    by_contra away
    have bad := (ThirteenEleven.forest_facts (fun r m => (yp r m).1) cy
      (by decide : Nat.Prime 43) (by decide) (by decide)).1 p (mem_sdiff.mpr ⟨mp,away⟩) edge
    exact (mem_sdiff.mp bad).2 both
  refine ⟨both,x11,suppliers,?_⟩
  rcases paid hu (by omega : j≤9) first total (erased_weight both x11).2
      (ThirteenPhase.weight_one_le Y) with yes|⟨two,lo,hi⟩
  · exact yes
  · exact (not_lt_of_ge (stripped_gap gap xp both x11 bx two hi) lo).elim

/-- The component supporting the dyadic divisor uses all nine powers of three.
Its complement consequently has an exact pure two-power balance. -/
theorem restored (gap : GapLaw) (paid : PaidLaw) {a u D : ℕ} {R : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1) (m43 : 43∈R)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃X⊆R, 43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈R\X,(p+1))=2^(a-u)*(∏p∈R\X,p) := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*D*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [factors]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,bi,bj⟩ := ThirteenEleven.allocation pr eq
  obtain ⟨x43,x11,sup,eqj,eqi⟩ := every_allocation gap paid hu more sub m43 pr glob bx cy bj
  have ieq : i=u-14 := by omega
  have keq : k=a-u := by omega
  have leq : l=0 := by omega
  exact ⟨X,sub,x43,x11,sup,ieq ▸ eqj ▸ bx,by simpa only [keq,leq,pow_zero,mul_one] using cy⟩

set_option maxRecDepth 8192 in
/-- Direct specialization to the normalized 3^8·43 branch. -/
theorem initial (gap : GapLaw) (paid : PaidLaw) {a u D : ℕ} {U : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    let R := insert 11 (insert 43 U)
    ∃X⊆R, 43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈R\X,(p+1))=2^(a-u)*(∏p∈R\X,p) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  apply restored gap paid hu more factors (R:=R) _ rp glob
  apply mem_insert_of_mem
  exact mem_insert_self _ _

end Thirteen43Component

/- Every eligible dyadic subfactor of the normalized 43 equation supports
both distinguished primes, all nine ternary powers, and the prime supplying 43. -/
namespace Thirteen43Component
open Finset

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ)

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

abbrev augmented (U : Finset ℕ) := insert 11 (insert 43 U)

theorem valid_universe {U : Finset ℕ} (pr : ∀p∈U,Allowed p) :
    ∀p∈augmented U,p.Prime ∧ p≠2 ∧ p≠3 := by
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · decide
  rcases mem_insert.mp h with rfl|m
  · decide
  exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩

theorem actual {a u D : ℕ} {U : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    ∃X⊆augmented U, 43∈X ∧ 11∈X ∧ (∀p∈augmented U,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈augmented U\X,(p+1))=2^(a-u)*(∏p∈augmented U\X,p) :=
  initial (@Forest43Gap.general_mass_gap) (@Forest43Gap.paid_phases)
    hu more factors pr bal

end Thirteen43Component

/- The proper binary indices of a zero-charge complementary source form a divisibility chain. -/
namespace Forest43Gap
open Finset

/-- Divisibility of two binary numbers of the form 2^m+1 implies divisibility of the exponents. -/
theorem index_of_seed_divisor {m n : ℕ} (hm : 0 < m) (dvd : 2^m+1∣2^n+1) : m∣n := by
  let r := n%(2*m)
  let K := 2^m
  have posK : 0 < K := by dsimp [K]; positivity
  have prev : K-1+1=K := by omega
  have wrap : 2^(2*m) ≡ 1 [MOD K+1] := by
    have eq : 2^(2*m)=(K+1)*(K-1)+1 := by
      rw [Nat.mul_comm 2 m,pow_mul]
      change K^2=(K+1)*(K-1)+1
      nlinarith only [congrArg (fun z : ℕ => z*(K+1)) prev]
    rw [eq]
    simp [Nat.ModEq]
  have full : 2*m*(n/(2*m))+r=n := Nat.div_add_mod n (2*m)
  have red : 2^n ≡ 2^r [MOD K+1] := calc
    2^n = (2^(2*m))^(n/(2*m))*2^r := by rw [←pow_mul,←pow_add,full]
    _ ≡ 1^(n/(2*m))*2^r [MOD K+1] := (wrap.pow _).mul_right _
    _ = _ := by simp
  have hit : K+1∣2^r+1 :=
    Nat.modEq_zero_iff_dvd.mp ((red.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
  have bound := Nat.le_of_dvd (Nat.succ_pos _) hit
  have upper : r < 2*m := Nat.mod_lt _ (by omega)
  have lower : m≤r := by
    by_contra! sm
    have t : 2^r < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr sm
    omega
  have exactR : r=m := by
    by_contra no
    let t := r-m
    have st : t < m := by dsimp [t]; omega
    have pt : 0 < t := by dsimp [t]; omega
    have ps : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
    have lt : 2^t < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr st
    have eq : (2^r+1)+(2^t-1)=(K+1)*2^t := by
      have ex : r=m+t := by dsimp [t]; omega
      rw [ex,pow_add]
      change (K*2^t+1)+(2^t-1)=(K+1)*2^t
      rw [Nat.add_mul,one_mul]
      omega
    have other : K+1∣2^t-1 := (Nat.dvd_add_right hit).mp (eq ▸ dvd_mul_right _ _)
    have := Nat.le_of_dvd (by omega : 0 < 2^t-1) other
    omega
  refine ⟨2*(n/(2*m))+1,?_⟩
  calc n = 2*m*(n/(2*m))+m := by simpa only [exactR] using full.symm
       _ = _ := by ring

/-- All prime divisors of the complementary odd source exceed 2^u. -/
theorem pure_primes_large {a u D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hu : u≤a)
    (split : (2^u+1)*D=2^a+1) (pr : ∀p∈S,p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^(a-u)*(∏p∈S,p)) :
    ∀p : ℕ,p.Prime → p∣D → 2^u < p := by
  let K : ℚ := 2^u
  let Z : ℚ := 2^(a-u)
  let W : ℚ := ∏p∈S,(1+1/(p:ℚ))
  have posD : (0:ℚ) < D := by
    exact_mod_cast (show 0 < D by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at split)
  have scalar : (D:ℚ)*W=Z := by
    have z := ThirteenPhase.scalar (fun p hp => (pr p hp).pos) bal
    push_cast at z
    exact z
  have scales : K*Z=(2:ℚ)^a := by dsimp [K,Z]; rw [←pow_add]; congr 1; omega
  have sp : (K+1)*(D:ℚ)=2^a+1 := by dsimp [K]; exact_mod_cast split
  have cap : K*(W-1) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right posD).mp
    nlinarith only [sp,scales,congrArg (fun z : ℚ => K*z) scalar]
  have outside2 : ¬2∣D := by
    intro h
    have both := h.mul_left (2^u+1)
    rw [split] at both
    have t := dvd_pow_self 2 ha.ne'
    omega
  intro p hp dv
  have md := dv.mul_right (∏p∈S,(p+1))
  rw [bal] at md
  have mem : p∈S := by
    rcases hp.dvd_mul.mp md with powd|prod
    · have t := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow powd)
      exact (outside2 (t ▸ dv)).elim
    · obtain ⟨q,m,d⟩ := hp.prime.exists_mem_finset_dvd prod
      exact ((Nat.prime_dvd_prime_iff_eq hp (pr q m)).mp d).symm ▸ m
  have mono : (∏q∈({p}:Finset ℕ),(1+1/(q:ℚ)))≤W := by
    apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr mem)
    · intro q _; positivity
    · intro q _ _
      have qt : 0≤1/(q:ℚ) := by positivity
      linarith
  rw [prod_singleton] at mono
  by_contra! no
  have kr : (p:ℚ)≤K := by dsimp [K]; exact_mod_cast no
  have pp : (0:ℚ) < p := by exact_mod_cast hp.pos
  have term := mul_le_mul_of_nonneg_left mono (show 0≤K by dsimp [K]; positivity)
  have den : K*(1/(p:ℚ))≥1 := by rw [mul_one_div]; exact (one_le_div pp).mpr kr
  nlinarith only [term,den,cap]

/-- Any shorter dyadic source must divide the exponent of a split with a pure complement. -/
theorem nested_index {a m n D : ℕ} {S : Finset ℕ} (hm : 0 < m) (mn : m < n) (na : n≤a)
    (small : 2^m+1∣2^a+1) (split : (2^n+1)*D=2^a+1) (pr : ∀p∈S,p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^(a-n)*(∏p∈S,p)) : m∣n := by
  have large := pure_primes_large (by omega) na split pr bal
  have cop : Nat.Coprime (2^m+1) D := Nat.coprime_of_dvd (fun p hp hs big => by
    have lo := large p hp big
    have hi := Nat.le_of_dvd (Nat.succ_pos _) hs
    have sep : 2^m < 2^n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr mn
    omega)
  rw [←split] at small
  exact index_of_seed_divisor hm (cop.dvd_of_dvd_mul_right small)

end Forest43Gap

/- The exponent ratio in a purely dyadic complementary source is one modulo three. -/
namespace Forest43Gap
open Finset

/-- Every prime dividing an odd source with zero 3-charge is one modulo three. -/
theorem pure_mod_three {D k : ℕ} {S : Finset ℕ} (odd : ¬2∣D)
    (pr : ∀p∈S,p.Prime ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^k*(∏p∈S,p)) : D%3=1 := by
  have b : D*(∏p∈S,(p+1))=2^k*3^0*(∏p∈S,p) := by simpa using bal
  have three : 3∉S := fun h => (pr 3 h).2 rfl
  have eq := ThirteenEleven.pool_valuation (fun p hp => (pr p hp).1) b 3
  simp only [show (3:ℕ)≠2 by decide,if_false,if_true,three,add_zero] at eq
  have no3 : ¬3∣D := by
    intro dv
    have pos := Nat.prime_three.factorization_pos_of_dvd (by rintro rfl; exact odd (dvd_zero _)) dv
    omega
  have all (p : ℕ) (hp : p∈S) : p%3=1 := by
    have non : ¬3∣p := fun h => (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp h).symm
    have n3 : ¬3∣p+1 := by
      intro h
      have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) h
      have le := single_le_sum (fun q (_ : q∈S) => Nat.zero_le ((q+1).factorization 3)) hp
      omega
    omega
  have listone : ∀L : List ℕ,(∀p∈L,p%3=1) → L.prod%3=1 := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      intro one
      rw [List.prod_cons,Nat.mul_mod,one p List.mem_cons_self,
        ih (fun q h => one q (List.mem_cons_of_mem p h))]
  have nz : D≠0 := by rintro rfl; exact odd (dvd_zero _)
  rw [← Nat.prod_primeFactorsList nz]
  apply listone
  intro p h
  have hp := Nat.prime_of_mem_primeFactorsList h
  have dv := Nat.dvd_of_mem_primeFactorsList h
  exact all p (ThirteenEleven.source_divisor (fun q hq => (pr q hq).1) b hp
    (fun same => odd (same ▸ dv)) (fun same => no3 (same ▸ dv)) dv)

/-- At a base congruent to minus one modulo three, the odd-power quotient has residue t. -/
theorem odd_quotient_mod_three {x t D : ℕ} (hx : x%3=2) (ht : Odd t)
    (eq : (x+1)*D=x^t+1) : D%3=t%3 := by
  obtain ⟨m,rfl⟩ := ht
  induction m generalizing D with
  | zero =>
    have one : D=1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x) (by simpa using eq)
    simp [one]
  | succ m ih =>
    let E := (x^(2*m+1)+1)/(x+1)
    have oddn : Odd (2*m+1) := ⟨m,rfl⟩
    have old : (x+1)*E=x^(2*m+1)+1 := Nat.mul_div_cancel'
      (by simpa only [one_pow] using oddn.nat_add_dvd_pow_add_pow x 1)
    have res := ih old
    have x1 : x-1+1=x := by omega
    have powrec : x^(2*(m+1)+1)=x^(2*m+1)*x^2 := by rw [←pow_add]; congr 1
    rw [powrec] at eq
    have shift : D+(x-1)=x^2*E := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x)
      rw [Nat.mul_add,eq]
      calc
        _ = x^2*(x^(2*m+1)+1) := by nlinarith only [congrArg (fun v : ℕ => v*(x+1)) x1]
        _ = _ := by rw [←old]; simp only [Nat.succ_eq_add_one]; ring
    have shiftmod := congrArg (fun n : ℕ => n%3) shift
    have x2 : x^2%3=1 := by rw [pow_two,Nat.mul_mod,hx]
    have xm : (x-1)%3=1 := by omega
    change (D+(x-1))%3=(x^2*E)%3 at shiftmod
    rw [Nat.add_mod,Nat.mul_mod,xm,x2,res] at shiftmod
    omega

/-- For an odd subindex u, every complementary source paid only in powers of two forces t ≡ 1 mod 3. -/
theorem exponent_ratio_mod_three {u t D k : ℕ} {S : Finset ℕ}
    (hu : Odd u) (ht : Odd t) (split : (2^u+1)*D=2^(t*u)+1)
    (pr : ∀p∈S,p.Prime ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^k*(∏p∈S,p)) : t%3=1 := by
  have uo := Nat.odd_iff.mp hu
  have to' := Nat.odd_iff.mp ht
  have div2 : 2∣2^(t*u) := dvd_pow_self 2 (Nat.mul_ne_zero (by omega) (by omega))
  have no2 : ¬2∣D := by
    intro h
    have both := h.mul_left (2^u+1)
    rw [split] at both
    omega
  have residue := pure_mod_three no2 pr bal
  obtain ⟨m,um⟩ := hu
  have pow3 : 2^u%3=2 := by
    rw [um,pow_add,pow_mul]
    have one : ((2:ℕ)^2)^m ≡ 1^m [MOD 3] := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow m
    have modm : ((2:ℕ)^2)^m%3=1 := by simpa [Nat.ModEq] using one
    rw [Nat.mul_mod,modm]
    norm_num
  have tEq : (2^u+1)*D=(2^u)^t+1 := by rwa [←pow_mul,Nat.mul_comm u t]
  exact (odd_quotient_mod_three pow3 ht tEq).symm.trans residue

end Forest43Gap

/- An arithmetic divisibility chain and a congruence for the registered residual equation. -/
namespace Forest43Gap
open Finset Thirteen43Component

private theorem odd_right_seed {a m : ℕ} (dm : m∣a) (o : Odd (a/m)) :
    2^m+1∣2^a+1 := by
  have e : m*(a/m)=a := Nat.mul_div_cancel' dm
  conv_rhs => rw [←e,pow_mul]
  simpa only [one_pow] using o.nat_add_dvd_pow_add_pow (2^m) 1

/-- Every two source indices compare by divisibility whenever the larger is at least fourteen. -/
theorem actual_divisor_chain {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (apos : 0<a) :
    ∀ m n : ℕ,m∣a → n∣a → Odd (a/m) → Odd (a/n) → m < n → 14≤n → m∣n := by
  intro m n dm dn om on mn floor
  have na := Nat.le_of_dvd apos dn
  by_cases same : n=a
  · simpa only [same] using dm
  have mp : 0 < m := by
    by_contra! no
    obtain rfl := Nat.eq_zero_of_le_zero no
    exact apos.ne' (by simpa using dm)
  obtain ⟨D,sp⟩ := odd_right_seed dn on
  obtain ⟨X,_,_,_,_,_,rest⟩ := Thirteen43Component.actual floor (by omega) sp.symm pr bal
  exact nested_index mp mn na (odd_right_seed dm om) sp.symm
    (fun p h => (valid_universe pr p (mem_sdiff.mp h).1).1) rest

/-- For an odd proper index u, the complementary multiplicative factor of a is one modulo three. -/
theorem actual_odd_ratio {a u t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (floor : 14≤u) (more : u < a) (hu : Odd u) (ht : Odd t) (au : a=t*u) : t%3=1 := by
  have div : 2^u+1∣2^a+1 := by
    rw [au,Nat.mul_comm t u,pow_mul]
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,sp⟩ := div
  obtain ⟨X,_,_,_,_,_,rest⟩ := Thirteen43Component.actual floor more sp.symm pr bal
  apply exponent_ratio_mod_three hu ht (by simpa only [←au] using sp.symm) _ rest
  intro p h
  have prime := valid_universe pr p (mem_sdiff.mp h).1
  exact ⟨prime.1,prime.2.2⟩

end Forest43Gap

/- A zero-ternary-charge forest has no mass just below 257/256. -/
namespace Thirteen43SmallSource
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

private def supportList : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]
private def possible : Finset ℕ := {1531,2251,3061,6007,6091,6121,8191,9007,9187,12241,16381,18013,24481,24571,26947,48991,72031,73327,73483,97927,98047}

private theorem finite_filter :
    ∀p∈supportList, 256<p → ¬3∣p+1 → ¬47∣p+1 → ¬281∣p+1 → p∈possible := by decide +kernel

private theorem checked_cap :
    mass possible*((100002:ℚ)/100000)^(possible.card+1)*(100002/99998)<2007/2000 := by
  norm_num [possible,mass,Finset.prod_insert,Finset.card_insert_of_notMem]

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 8192 in
theorem zero_gap {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)=0) (upper : mass S<257/256) :
    mass S<2007/2000 := by
  have cap : mass S≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) := upper.le.trans (by norm_num)
  have one : (∑p∈S,(p+1).factorization 3)≤1 := by omega
  obtain ⟨large,_,tail⟩ := PhiTenLaw.metric prime child unique one cap
  have pool := PhiTenLaw.finite prime child square one large
  have minimum {p : ℕ} (m : p∈S) : 256<p := by
    by_contra! h
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p m).1.pos
    have hp : (p:ℚ)≤256 := by exact_mod_cast h
    have lo := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,Finset.prod_singleton] at lo
    have bad : (1:ℚ)/256 ≤ 1/p := one_div_le_one_div_of_le pos hp
    linarith
  have no3 {p : ℕ} (m : p∈S) : ¬3∣p+1 := by
    intro edge
    have v : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have bound : (p+1).factorization 3 ≤ ∑q∈S,(q+1).factorization 3 :=
      single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) m
    rw [budget] at bound
    exact (Nat.not_lt_of_ge bound) v
  let T := S.filter (·≤100000)
  have incl : T⊆possible := by
    intro p mem
    obtain ⟨m,le⟩ := mem_filter.mp mem
    apply finite_filter _ (pool p m le) (minimum m) (no3 m)
    · intro edge
      exact no3 (child 47 (by decide) (by decide) (by decide) p m edge) (by decide)
    · intro edge
      exact no3 (child 281 (by decide) (by decide) (by decide) p m edge) (by decide)
  have c := Nat.add_le_add_right (Finset.card_le_card incl) 1
  have pw := pow_le_pow_right₀ (show 1≤((100002:ℚ)/100000) by norm_num) c
  have pos : 0≤ mass possible := Finset.prod_nonneg fun p _ => by positivity
  exact lt_of_le_of_lt (tail.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mass_mono incl) pw (by positivity) pos) (by norm_num))) checked_cap

end Thirteen43SmallSource

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace Thirteen43SmallSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end Thirteen43SmallSource

/- Two large dyadic divisors of the same source share an ordinary prime.
The maximal prime in the intersection of their supporting sets is terminal
in each set. -/
namespace Thirteen43Component
open Finset

private theorem highest_is_terminal {r Aroot Brest i j k l : ℕ} {R A B : Finset ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) (sub : A⊆R) (ma : r∈A) (mb : r∈B)
    (maximum : ∀p∈A,p∈B → p≤r)
    (src : Aroot*(∏p∈A,(p+1))=2^i*3^j*(∏p∈A,p))
    (rest : Brest*(∏p∈R\B,(p+1))=2^k*3^l*(∏p∈R\B,p)) :
    r∣Aroot := by
  rcases ThirteenEleven.source_or_unique_parent (fun p h => pr p (sub h)) src ma with root|follows
  · exact root.1
  obtain ⟨q,⟨qm,rq,edge⟩,_⟩ := follows.2
  by_cases qb : q∈B
  · exact (not_le_of_gt rq (maximum q qm qb)).elim
  · have qr : q∈R\B := mem_sdiff.mpr ⟨sub qm,qb⟩
    obtain ⟨rp,r2,r3⟩ := pr r (sub ma)
    have rr := (ThirteenEleven.forest_facts (fun p h => (pr p (mem_sdiff.mp h).1).1)
      rest rp r2 r3).1 q qr edge
    exact ((mem_sdiff.mp rr).2 mb).elim

/-- Simultaneous primality of all factors is used only for the rigorous
increase towards a terminal. No restriction on the parity of the indices is needed. -/
theorem common_prime {a u v : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (hu : 14≤u) (ua : u<a) (du : 2^u+1∣2^a+1) (hv : 14≤v) (va : v<a)
    (dv : 2^v+1∣2^a+1) : ∃r∈augmented U, r.Prime ∧ r≠2 ∧ r≠3 ∧ r∣2^u+1 ∧ r∣2^v+1 := by
  obtain ⟨D,hD⟩ := du
  obtain ⟨E,hE⟩ := dv
  obtain ⟨X,sX,x43,_,_,firstX,restX⟩ := actual hu ua hD.symm pr bal
  obtain ⟨Y,sY,y43,_,_,firstY,restY⟩ := actual hv va hE.symm pr bal
  let I := X∩Y
  have ne : I.Nonempty := ⟨43,mem_inter.mpr ⟨x43,y43⟩⟩
  let r := I.max' ne
  obtain ⟨mx,my⟩ := mem_inter.mp (I.max'_mem ne)
  have max (p : ℕ) (h : p∈X) (k : p∈Y) : p≤r := I.le_max' p (mem_inter.mpr ⟨h,k⟩)
  have rp := valid_universe pr
  have inR := sX mx
  have xroot := highest_is_terminal rp sX mx my max firstX
    (k:=a-v) (l:=0) (Brest:=E) (by simpa only [pow_zero,mul_one] using restY)
  have yroot := highest_is_terminal rp sY my mx (fun p h k => max p k h) firstY
    (k:=a-u) (l:=0) (Brest:=D) (by simpa only [pow_zero,mul_one] using restX)
  exact ⟨r,inR,(rp r inR).1,(rp r inR).2.1,(rp r inR).2.2,xroot,yroot⟩

private theorem square_divisor {t r : ℕ} (h : r∣2^t+1) : r∣2^(2*t)-1 := by
  rw [Nat.mul_comm 2 t,pow_mul]
  have pos : 1≤2^t := Nat.one_le_of_lt (pow_pos (by decide : 0<2) _)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le pos
  rw [hs] at h ⊢
  apply h.trans
  refine ⟨s,?_⟩
  have id : (1+s)^2=(1+s+1)*s+1 := by ring
  omega

/-- Distinct coprime indices at or above 14 cannot give two proper
dyadic divisors of the same solution. -/
theorem incompatible_coprime {a u v : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (hu : 14≤u) (ua : u<a) (du : 2^u+1∣2^a+1) (hv : 14≤v) (va : v<a)
    (dv : 2^v+1∣2^a+1) : ¬u.Coprime v := by
  intro cop
  obtain ⟨r,_,prime,_,n3,ru,rv⟩ := common_prime pr bal hu ua du hv va dv
  have divisor := Nat.dvd_gcd (square_divisor ru) (square_divisor rv)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one] at divisor
  exact n3 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp divisor)

theorem odd_factor {u a : ℕ} (oa : Odd a) (du : u∣a) : 2^u+1∣2^a+1 := by
  obtain ⟨v,vu⟩ := du
  rw [vu] at oa ⊢
  rw [pow_mul]
  simpa using (Nat.odd_mul.mp oa).2.nat_add_dvd_pow_add_pow (2^u) 1

end Thirteen43Component

/- The complementary uncharged forest supplies a Mersenne prime at a
neighboring exponent for every proper dyadic divisor of size at least 16. -/
namespace Thirteen43Component
open Finset

theorem tail_pair {a u : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (hu : 16≤u) (more : u+2≤a)
    (div : 2^u+1∣2^a+1) :
    (2^(u+1)-1).Prime ∨ (2^(u+2)-1).Prime := by
  obtain ⟨D,hD⟩ := div
  obtain ⟨X,_,_,_,_,_,rest⟩ := actual (by omega : 14≤u) (by omega : u<a) hD.symm pr bal
  let Y := augmented U\X
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p h => valid_universe pr p (mem_sdiff.mp h).1
  have cy : D*(∏p∈Y,(p+1))=2^(a-u)*3^0*(∏p∈Y,p) := by simpa only [pow_zero,mul_one] using rest
  have law {c : ℕ} (pc : c.Prime) (n2 : c≠2) (n3 : c≠3) :=
    ThirteenEleven.forest_facts (fun p m => (yp p m).1) cy pc n2 n3
  have no3 (p : ℕ) (mp : p∈Y) : ¬3∣p+1 := by
    have v := ThirteenEleven.pool_valuation (fun p m => (yp p m).1) cy 3
    have off : 3∉Y := fun h => (yp 3 h).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,off,add_zero] at v
    have van : (∑r∈Y,(r+1).factorization 3)=0 := (Nat.add_eq_zero_iff.mp v).2
    have sm := Finset.single_le_sum (f:=fun q:ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) mp
    intro dv
    have pos : 0<(p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    exact Nat.not_lt_of_ge (van ▸ sm) pos
  let K : ℚ := 2^(a-u)
  have k4 : 4≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 2≤a-u by omega)
  have scalar := ThirteenPhase.scalar (fun p m => (yp p m).1.pos) rest
  push_cast at scalar
  change (D:ℚ)*mass Y=K at scalar
  have full : (2:ℚ)^a+1=(2^u+1)*(D:ℚ) := by exact_mod_cast hD
  have pow : K*(2:ℚ)^u=2^a := by dsimp only [K]; rw [←pow_add,show a-u+u=a by omega]
  have bulk : (K*(2:ℚ)^u+1)*mass Y=K*(2^u+1) := by
    rw [pow,full,mul_assoc,scalar,mul_comm]
  rcases Thirteen43SmallSource.leaf_pair hu k4 yp (fun _ pc n2 n3 => (law pc n2 n3).1)
      (fun _ pc n2 n3 => (law pc n2 n3).2.1) no3 bulk with m|m
  · exact Or.inl (yp _ m).1
  · exact Or.inr (yp _ m).1

theorem odd_square_impossible {a p : ℕ} {U : Finset ℕ}
    (pr : ∀r∈U,Allowed r) (bal : Balance a U) (oa : Odd a) (pbig : 14≤p)
    (not3 : ¬3∣p) (po : Odd p) (more : p^2<a) (div : 2^(p^2)+1∣2^a+1) : False := by
  have bound : 16≤p^2 := by nlinarith only [pbig]
  have osq : Odd (p^2) := po.pow
  have room : p^2+2≤a := by obtain ⟨n,hn⟩ := oa; obtain ⟨m,hm⟩ := osq; omega
  rcases tail_pair pr bal bound room div with one|two
  · have even : Even (p^2+1) := by obtain ⟨m,hm⟩ := osq; exact ⟨m+1,by omega⟩
    exact Thirteen43SmallSource.no_even_mersenne even (by omega) one
  · have rem : p%3=1 ∨ p%3=2 := by omega
    have square : p^2%3=1 := by rw [Nat.pow_mod]; rcases rem with r|r <;> rw [r]
    have three : 3∣p^2+2 := by omega
    exact Thirteen43SmallSource.no_three_mersenne three (by omega) two

end Thirteen43Component

/- Odd exponents in the normalized 3^8·43 equation have at most one
large prime factor, exclusively to the first or second power. -/
namespace Thirteen43Component
open Finset

private theorem odd_divisor_half {a d : ℕ} (oa : Odd a) (dv : d∣a) (pos : 0<d) :
    a%(2*d)=d := by
  obtain ⟨k,ak⟩ := dv
  obtain ⟨s,hs⟩ := (Nat.odd_mul.mp (ak ▸ oa : Odd (d*k))).2
  have eq : a=d+(2*d)*s := by rw [ak,hs]; ring
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : d<2*d)]

private theorem primes_large {a p : ℕ} (oa : Odd a) (pp : p.Prime) (dv : p∣a) (n3 : p≠3)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) : 14≤p := by
  by_contra! sm
  have c : ∀z : Fin 14,z.val.Prime → z.val=2 ∨z.val=3 ∨z.val=5 ∨z.val=7 ∨z.val=11 ∨z.val=13 := by decide
  rcases c ⟨p,sm⟩ pp with h|h|h|h|h|h
  · change p=2 at h
    subst p
    obtain ⟨s,hs⟩ := oa
    omega
  · exact n3 h
  · change p=5 at h
    subst p
    exact s11 ((by decide : 11∣2^5+1).trans (odd_factor oa dv))
  · change p=7 at h
    subst p
    exact s43 ((by decide : 43∣2^7+1).trans (odd_factor oa dv))
  · change p=11 at h
    subst p
    exact sieve 11 (by decide) (odd_divisor_half oa dv (by decide))
  · change p=13 at h
    subst p
    exact sieve 13 (by decide) (odd_divisor_half oa dv (by decide))

/-- If 3 is present in a, its cofactor is at least two and prime-powered.
If 3 is absent, the entire exponent is prime-powered. -/
theorem odd_core {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) :
    ∃p k : ℕ,p.Prime ∧ 14≤p ∧ 0<k ∧ (a=p^k ∨ a=3*p^k) := by
  have no9 : ¬9∣a := fun h => sieve 9 (by decide) (odd_divisor_half oa h (by decide))
  let t := if 3∣a then a/3 else a
  have shapes : a=t ∨ a=3*t := by
    dsimp only [t]
    split <;> omega
  have t3 : ¬3∣t := by dsimp only [t]; split <;> omega
  have tpos : 2≤t := by omega
  have ta : t≤a := by omega
  have divta : t∣a := by
    rcases shapes with e|e
    · exact e.symm ▸ dvd_refl t
    · exact ⟨3,by rw [e,Nat.mul_comm]⟩
  have pow : IsPrimePow t := by
    by_contra no
    obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le tpos).mp no
    obtain ⟨pp,pt,_⟩ := Nat.mem_primeFactors.mp mp
    obtain ⟨qp,qt,_⟩ := Nat.mem_primeFactors.mp mq
    have pa := pt.trans divta
    have qa := qt.trans divta
    have pb := primes_large oa pp pa (fun e => t3 (e ▸ pt)) s11 s43 sieve
    have qb := primes_large oa qp qa (fun e => t3 (e ▸ qt)) s11 s43 sieve
    have less {r s : ℕ} (rp : r.Prime) (sp : s.Prime) (rs : r≠s) (rd : r∣t) (sd : s∣t) : r<a := by
      have le := Nat.le_of_dvd (by omega : 0<t) rd
      by_contra! fail
      have rt : r=t := by omega
      exact rs ((Nat.prime_dvd_prime_iff_eq sp rp).mp (rt.symm ▸ sd)).symm
    have cp := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
    exact incompatible_coprime pr bal pb (less pp qp diff pt qt) (odd_factor oa pa)
      qb (less qp pp diff.symm qt pt) (odd_factor oa qa) cp
  obtain ⟨p,k,prime,hk,pk⟩ := (isPrimePow_nat_iff t).mp pow
  have pt : p∣t := pk ▸ dvd_pow_self p (by omega : k≠0)
  have big := primes_large oa prime (pt.trans divta) (fun h => t3 (h ▸ pt)) s11 s43 sieve
  exact ⟨p,k,prime,big,hk,by simpa only [pk] using shapes⟩

/-- For an odd exponent only a prime, a prime square, and three times a prime remain. -/
theorem odd_shapes {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) :
    ∃p : ℕ,p.Prime ∧ 14≤p ∧ (a=p ∨ a=p^2 ∨ a=3*p) := by
  obtain ⟨p,k,pp,big,hk,form⟩ := odd_core pr bal floor oa s11 s43 sieve
  have po : Odd p := pp.odd_of_ne_two (by omega)
  have not3 : ¬3∣p := fun h => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  have impossible (more : p^2<a) (div : p^2∣a) := odd_square_impossible pr bal oa big not3 po more (odd_factor oa div)
  refine ⟨p,pp,big,?_⟩
  rcases form with eq|eq
  · obtain h|h := le_or_gt k 2
    · obtain h|h : k=1 ∨ k=2 := by omega
      · exact Or.inl (by simpa only [h,pow_one] using eq)
      · exact Or.inr (Or.inl (by simpa only [h] using eq))
    · have less : p^2<p^k := Nat.pow_lt_pow_right (by omega) h
      exact (impossible (eq ▸ less) (eq ▸ pow_dvd_pow p (by omega : 2≤k))).elim
  · by_cases one : k=1
    · exact Or.inr (Or.inr (by simpa only [one,pow_one] using eq))
    · have div : p^2∣p^k := pow_dvd_pow p (by omega)
      have bound := Nat.pow_le_pow_right (by omega : 0<p) (by omega : 2≤k)
      have pos : 0<p^k := by positivity
      have less : p^2 < 3*p^k := by omega
      exact (impossible (eq ▸ less) (eq ▸ div.mul_left 3)).elim

end Thirteen43Component

/- The normalized residual enforces a prime exponent on its entire odd branch.
A large even exponent with a nontrivial odd cofactor forces a Fermat prime
and the corresponding Mersenne prime one level later. -/
namespace Thirteen43Component

/-- Only prime exponents survive in the odd branch. The three sieve indices
and both excluded seed divisors are exactly the parts of the original
hypotheses used by the arithmetic argument. -/
theorem odd_prime {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) : a.Prime := by
  obtain ⟨p,pp,big,eq|eq|eq⟩ := odd_shapes pr bal floor oa s11 s43 sieve
  · exact eq ▸ pp
  · have po := pp.odd_of_ne_two (by omega)
    have pb : 16≤p := by
      by_contra! sm
      have cases : p=14 ∨ p=15 := by omega
      rcases cases with rfl|rfl <;> norm_num at pp
    have room : p+2≤a := by rw [eq]; nlinarith only [pb]
    have sp : a=p*p := by simpa only [pow_two] using eq
    have mod := Forest43Gap.actual_odd_ratio pr bal big (by omega : p<a) po po sp
    have dp : p∣a := sp ▸ dvd_mul_right _ _
    rcases tail_pair pr bal pb room (odd_factor oa dp) with one|two
    · have even : Even (p+1) := by obtain ⟨t,ht⟩ := po; exact ⟨t+1,by omega⟩
      exact (Thirteen43SmallSource.no_even_mersenne even (by omega) one).elim
    · exact (Thirteen43SmallSource.no_three_mersenne (by omega : 3∣p+2) (by omega) two).elim
  · have mod := Forest43Gap.actual_odd_ratio pr bal big (by omega : p<a)
        (pp.odd_of_ne_two (by omega)) (by decide : Odd 3) eq
    omega

/-- For a proper odd multiple of 2^k with k≥4, both 2^k+1 and the
Mersenne number with that exponent are prime. In particular k is itself
a power of two. -/
theorem even_fermat {a k t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (hk : 4≤k) (more : 1<t) (odd : Odd t) (shape : a=2^k*t) :
    (2^(2^k+1)-1).Prime ∧ (2^k+1).Prime ∧ ∃h : ℕ, k=2^h := by
  have big : 16≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have room : 2^k+2≤a := by
    have lower := Nat.mul_le_mul_left (2^k) (show 2≤t by omega)
    omega
  have div : 2^(2^k)+1∣2^a+1 := by
    rw [shape,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1
  have even : Even (2^k) := (even_two.pow_of_ne_zero (by omega))
  have pair := tail_pair pr bal big room div
  have prime := pair.resolve_right (Thirteen43SmallSource.no_even_mersenne (even.add (by decide : Even 2)) (by omega))
  have fp := (Nat.prime_of_pow_sub_one_prime (by omega : 2^k+1≠1) prime).2
  obtain ⟨h,eq⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : k≠0) fp
  exact ⟨prime,fp,h,eq⟩

end Thirteen43Component

/- A large even exponent having an odd cofactor requires a Fermat prime. The
known divisors for F5 to F19 force its two-adic valuation to at least 2^20. -/
namespace Thirteen43Component

private theorem from_factor {h q m : ℕ} (qbig : q≠1) (qsmall : q≤2^m) (floor : m≤2^h)
    (dvd : q∣2^(2^h)+1) : ¬(2^(2^h)+1).Prime := by
  intro prime
  have bound : q≤2^(2^h) := qsmall.trans (Nat.pow_le_pow_right (by decide) floor)
  rcases (Nat.dvd_prime prime).mp dvd with one|all
  · exact qbig one
  · omega

theorem fermat_index_above_19 {h : ℕ} (start : 5≤h) (prime : (2^(2^h)+1).Prime) : 20≤h := by
  by_contra! fail
  have which : h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from_factor (q:=641) (m:=10) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=641) (k:=5) (by decide +kernel)) prime
  · exact from_factor (q:=274177) (m:=19) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=274177) (k:=6) (by decide +kernel)) prime
  · exact from_factor (q:=59649589127497217) (m:=56) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)) prime
  · exact from_factor (q:=1238926361552897) (m:=51) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)) prime
  · exact from_factor (q:=2424833) (m:=22) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=2424833) (k:=9) (by decide +kernel)) prime
  · exact from_factor (q:=45592577) (m:=26) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=45592577) (k:=10) (by decide +kernel)) prime
  · exact from_factor (q:=319489) (m:=19) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=319489) (k:=11) (by decide +kernel)) prime
  · exact from_factor (q:=114689) (m:=17) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=114689) (k:=12) (by decide +kernel)) prime
  · exact from_factor (q:=2710954639361) (m:=42) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)) prime
  · exact from_factor (q:=116928085873074369829035993834596371340386703423373313) (m:=177) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)) prime
  · exact from_factor (q:=1214251009) (m:=31) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)) prime
  · exact from_factor (q:=825753601) (m:=30) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=825753601) (k:=16) (by decide +kernel)) prime
  · exact from_factor (q:=31065037602817) (m:=45) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)) prime
  · exact from_factor (q:=13631489) (m:=24) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=13631489) (k:=18) (by decide +kernel)) prime
  · exact from_factor (q:=70525124609) (m:=37) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)) prime

theorem odd_cofactor_floor {a k t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (k20 : 20≤k) (more : 1<t) (odd : Odd t) (shape : a=2^k*t) :
    1048576≤k ∧ (2^(2^k+1)-1).Prime := by
  obtain ⟨mp,fp,h,eq⟩ := even_fermat pr bal (by omega) more odd shape
  have enough : 5≤h := by
    by_contra! small
    have le : 2^h≤(16:ℕ) := Nat.pow_le_pow_right (by decide) (by omega : h≤4)
    omega
  rw [eq] at fp
  have big := fermat_index_above_19 enough fp
  have lower : 1048576≤(2:ℕ)^h := Nat.pow_le_pow_right (by decide : 0<2) big
  exact ⟨eq ▸ lower,mp⟩

/-- The previously certified phase 2^20 | a consists of pure powers of
two and mixed exponents divisible by 2^(2^20). -/
theorem pure_or_huge {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (apos : 0<a) (start : 1048576∣a) :
    (∃k:ℕ,20≤k ∧ a=2^k) ∨ 2^1048576∣a := by
  obtain ⟨k,t,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt apos)
  have k20 : 20≤k := by
    by_contra! small
    have step : 2^(k+1)∣a := (pow_dvd_pow (2:ℕ) (by omega : k+1≤20)).trans start
    rw [pow_succ,shape] at step
    have even : 2∣t := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<2) k) step
    obtain ⟨b,hb⟩ := odd
    omega
  by_cases co : t=1
  · exact Or.inl ⟨k,k20,by simpa only [co,mul_one] using shape⟩
  · have more : 1<t := by obtain ⟨b,hb⟩ := odd; omega
    have big := (odd_cofactor_floor pr bal k20 more odd shape).1
    exact Or.inr (shape ▸ (pow_dvd_pow (2:ℕ) big).mul_right t)

end Thirteen43Component

/- The thirteen inherited residues used in the phase proof are already
impossible from the bare normalized balance. Each displayed prime is a
checked divisor of the seed or the next shifted factor. -/
namespace Thirteen43Component
open Finset

private theorem sievePrime5 : Nat.Prime 5 := by norm_num

private theorem sievePrime11 : Nat.Prime 11 := by norm_num

private theorem sievePrime17 : Nat.Prime 17 := by norm_num

private theorem sievePrime19 : Nat.Prime 19 := by norm_num

private theorem sievePrime617 : Nat.Prime 617 := by norm_num

private theorem sievePrime683 : Nat.Prime 683 := by norm_num

private theorem sievePrime2731 : Nat.Prime 2731 := by norm_num

private theorem sievePrime5419 : Nat.Prime 5419 := by norm_num

private theorem sievePrime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime65537 : Nat.Prime 65537 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  refine OMA.Thirteen43.Pratt.certify (p:=65537) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=65537) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 := by decide +kernel
    rcases which q hq with rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=65537) (g:=3) (r:=65536) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem sievePrime3 : Nat.Prime 3 := by norm_num

private theorem sievePrime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime137089 : Nat.Prime 137089 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,7,17]
  refine OMA.Thirteen43.Pratt.certify (p:=137089) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=137088) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=96315) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime7,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=132501) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=27933) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem sievePrime274177 : Nat.Prime 274177 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,3,7,17]
  refine OMA.Thirteen43.Pratt.certify (p:=274177) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=274176) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=135453) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime7,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=2009) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=216812) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem sievePrime17449 : Nat.Prime 17449 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime3350209 : Nat.Prime 3350209 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,17449]
  refine OMA.Thirteen43.Pratt.certify (p:=3350209) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17449 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=3350208) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=2566014) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17449,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=2483110) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem sievePrime6700417 : Nat.Prime 6700417 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,17449]
  refine OMA.Thirteen43.Pratt.certify (p:=6700417) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17449 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=6700416) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=660974) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17449,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=1909498) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem forbidden_small_indices {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    ∀d∈({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ), a%(2*d)≠d := by
  intro d mem h
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime5 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 5∣2^2+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime17 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 17∣2^4+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime19 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 19∣2^9+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime683 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 683∣2^11+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime2731 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 2731∣2^13+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime683 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime65537 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 65537∣2^16+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime11 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.1 rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime5419 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 5419∣2^21+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime6700417 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 6700417∣2^32+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime3350209 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime11 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 11∣2^35+1))
    exact (pr _ m0).2.2.1 rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime19 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 19∣2^63+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime274177 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 274177∣2^64+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime137089 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime617 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 617∣2^77+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime2731 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 2731∣2^91+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime683 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)

theorem no_eleven {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : ¬11∣2^a+1 := by
  intro h
  have el := OMA.Thirteen43.seed_mem pr bal (by decide : Nat.Prime 11) (by decide) h
  exact (pr _ el).2.2.1 rfl

end Thirteen43Component

/- The odd and deeply even exponent constraints for the primitive
3^8·43 product, with the necessary small residues discharged internally. -/
namespace Thirteen43Component
open Finset

/-- Every solution above fifteen belongs to one of four exponent classes.
No residue or seed-divisibility hypotheses are needed. -/
theorem raw_exponent_cases {a : ℕ} {U : Finset ℕ} (floor : 16≤a)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    a.Prime ∨ a%16=8 ∨ (∃k : ℕ,20≤k ∧ a=2^k) ∨ 2^1048576∣a := by
  have small := forbidden_small_indices pr bal
  have s1 : ({21,35,63,77,91}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s2 : ({2,4,16,32,64}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s3 : ({9,11,13}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have no43 := OMA.Thirteen43.no_seed_43 pr bal floor (fun d m => small d (s1 m))
  rcases OMA.Thirteen43.exponent_phases pr bal (fun d m => small d (s2 m)) with odd|eight|large
  · exact Or.inl (odd_prime pr bal floor odd (no_eleven pr bal) no43 (fun d m => small d (s3 m)))
  · exact Or.inr (Or.inl eight)
  · exact Or.inr (Or.inr (pure_or_huge pr bal (by omega) large))

/-- The exact odd-branch conclusion from the two input data alone. -/
theorem raw_odd_prime {a : ℕ} {U : Finset ℕ} (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a.Prime := by
  have small := forbidden_small_indices pr bal
  have s1 : ({21,35,63,77,91}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s3 : ({9,11,13}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  exact odd_prime pr bal floor odd (no_eleven pr bal)
    (OMA.Thirteen43.no_seed_43 pr bal floor (fun d h => small d (s1 h))) (fun d h => small d (s3 h))

end Thirteen43Component
end

section
/- Quantitative estimates for a pure complementary forest with a blocked first doubling. -/
namespace OMA.Thirteen43FermatTail
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

def B (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

theorem one_mod_three {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (no3 : ∀p∈S,¬3∣p+1) {p : ℕ} (m : p∈S) : p%3=1 := by
  have a : ¬3∣p := fun d => (pr p m).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p m).1).mp d).symm
  have b := no3 p m
  omega

theorem heights {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1) (pq : q.Prime)
    (q2 : q≠2) (qc : q%3=1) (edge : q∣p+1) :
    p+1=2*q ∨ p+1=8*q ∨ 14*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have even : Even (q*s) := by rw [←e];exact (pp.odd_of_ne_two p2).add_one
  have odd := pq.odd_of_ne_two q2
  have esm := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩;obtain ⟨w,hw⟩ := odd;omega)
  have eq3 := congrArg (fun v : ℕ => v%3) e
  change (p+1)%3=(q*s)%3 at eq3
  rw [Nat.add_mod,Nat.mul_mod,pc,qc] at eq3
  have smod : s%3=2 := by simpa using eq3.symm
  obtain ⟨k,ek⟩ := esm
  rcases (show s=2 ∨ s=8 ∨ 14 ≤ s by omega) with e2|e8|eh
  · left;rw [e,e2,mul_comm]
  · right;left;rw [e,e8,mul_comm]
  · right;right;rw [e,mul_comm 14 q];exact Nat.mul_le_mul_left q eh

theorem height_room {p q k : ℕ} (pq : 2≤q) (pp : 2≤p) (kk : 2≤k) (high : k*q≤p+1) :
    (1+1/(q:ℚ))*B p + ((k:ℚ)-2)/(k*q) ≤ B q := by
  have qr : (2:ℚ)≤q := by exact_mod_cast pq
  have pr : (2:ℚ)≤p := by exact_mod_cast pp
  have kr : (2:ℚ)≤k := by exact_mod_cast kk
  have hr : (k:ℚ)*q≤p+1 := by exact_mod_cast high
  have qpos : (0:ℚ)<q := by linarith
  have kpos : (0:ℚ)<k := by linarith
  have qd : (0:ℚ)<q-1 := by linarith
  have pd : (0:ℚ)<p-1 := by linarith
  have ident : 1+1/(q:ℚ)=(q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) qd]
  let x : ℚ := (p:ℚ)+1-k*q
  let y : ℚ := (q:ℚ)-2
  let z : ℚ := (k:ℚ)-2
  have xn : 0≤x := by dsimp [x];linarith
  have yn : 0≤y := by dsimp [y];linarith
  have zn : 0≤z := by dsimp [z];linarith
  have px : (p:ℚ)=k*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have kz : (k:ℚ)=z+2 := by dsimp [z];ring
  apply sub_nonneg.mp
  rw [px,qy,kz]
  ring_nf
  positivity

theorem stop_room {q : ℕ} (pq : 2≤q) : 1+1/(q:ℚ)+1/q ≤ B q := by
  have h : (2:ℚ)≤q := by exact_mod_cast pq
  have p : (0:ℚ)<q := by linarith
  have d : (0:ℚ)<q-1 := by linarith
  unfold B
  field_simp
  nlinarith

theorem root_function {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (f : ℕ→ℚ) (stop : ∀p∈S,1+1/(p:ℚ)≤f p)
    (step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*f p≤f q) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ (∀j,2^j-1∈S → 2^j-1∈R) ∧
      mass S ≤ ∏q∈R,f q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,f q :=  by
    apply path_bound g f S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact stop p m
    · intro p m im; exact step p m (g p) im (hg p).1
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩

  refine ⟨R,rs,fun q m => shape m,?_,bound⟩
  intro j first
  refine mem_filter.mpr ⟨first,?_⟩
  intro m
  let v := 2^(j)-1
  have vp : 0 < (2:ℕ)^(j) := by positivity
  have e : v+1=2^(j) := by dsimp [v];omega
  have dvd : g v∣2^(j) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))


/-- Distinct odd Mersenne exponents force quadrupling of successive root heights. -/
theorem fourth_tail : ∀n:ℕ,∀(S:Finset ℕ)(a:ℕ),S.card=n → 4≤a → (∀p∈S,a≤p) →
    (∀p∈S,∀q∈S,p<q → 4*p+3≤q) → (∏p∈S,B p)≤(3*(a:ℚ)+3)/(3*(a:ℚ)-5) := by
  intro n
  induction n with
  | zero =>
    intro S a sz low _ _
    have four : (4:ℚ)≤a := by exact_mod_cast low
    rw [card_eq_zero.mp sz,prod_empty,le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro S a sz low large gap
    have ne : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' ne
    have pm : p∈S := min'_mem _ _
    have leq : a≤p := large p pm
    have next := ih (S.erase p) (4*p+3) (by rw [card_erase_of_mem pm,sz];rfl) (by omega)
      (fun q m=>gap p pm q (mem_of_mem_erase m) (lt_of_le_of_ne (min'_le S q (mem_of_mem_erase m)) (ne_of_mem_erase m).symm))
      (fun x m y w=>gap x (mem_of_mem_erase m) y (mem_of_mem_erase w))
    have ar : (4:ℚ)≤a := by exact_mod_cast low
    have pq : (a:ℚ)≤p := by exact_mod_cast leq
    have bp : 0≤B p := div_nonneg (by linarith) (by linarith)
    rw [←mul_prod_erase S B pm]
    calc
      _ ≤ B p*((3*((4*p+3:ℕ):ℚ)+3)/(3*((4*p+3:ℕ):ℚ)-5)) := mul_le_mul_of_nonneg_left next bp
      _ ≤ (3*(p:ℚ)+3)/(3*(p:ℚ)-5) := by
        unfold B
        push_cast
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

def reduced (M p : ℕ) : ℚ := if p=M then B p-3/(4*(p:ℚ)) else B p

private theorem reduced_le (M p : ℕ) : reduced M p≤B p := by
  unfold reduced
  split
  · exact sub_le_self _ (by positivity)
  · rfl

theorem reduced_stop {M p : ℕ} (pp : 2≤p) : 1+1/(p:ℚ)≤reduced M p := by
  have left := stop_room pp
  have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have sub : (3:ℚ)/(4*p)≤1/p := by rw [div_le_div_iff₀ (by positivity) pos];linarith
  unfold reduced
  split
  · linarith
  · exact one_add_le_B pp

theorem reduced_edge {M p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1)
    (qp : q.Prime) (q2 : q≠2) (qc : q%3=1) (dv : q∣p+1) (blocked : q=M → p+1≠2*q) :
    (1+1/(q:ℚ))*reduced M p≤reduced M q := by
  have upper := mul_le_mul_of_nonneg_left (reduced_le M p) (by positivity : (0:ℚ)≤1+1/q)
  by_cases same : q=M
  · have high : 8*q≤p+1 := by
      rcases heights pp p2 pc qp q2 qc dv with e|e|e
      · exact (blocked same e).elim
      · omega
      · omega
    have save := height_room qp.two_le pp.two_le (by decide : 2≤8) high
    have qr : (0:ℚ)<q := by exact_mod_cast qp.pos
    have id : ((8:ℚ)-2)/(8*q)=3/(4*q) := by field_simp;ring
    change (1+1/(q:ℚ))*B p+((8:ℚ)-2)/(8*q)≤B q at save
    rw [id] at save
    rw [show reduced M q=B q-3/(4*(q:ℚ)) from if_pos same]
    linarith only [upper,save]
  · rw [show reduced M q=B q from if_neg same]
    exact upper.trans (B_step qp.two_le (two_mul_le qp q2 pp p2 dv))

/-- The full finite root bound lies strictly below the exact mass as soon
as both integer scales reach 1024. -/
theorem compare {T Z : ℚ} (ht : 1024≤T) (hz : 1024≤Z) :
    (2*T/(2*T-2)-3/(4*(2*T-1)))*(3*T/(3*T-1)) < Z*(T+1)/(Z*T+1) := by
  have qt : 0<T := by linarith
  have qz : 0<Z := by linarith
  have d1 : 0<2*T-2 := by linarith
  have d2 : 0<4*(2*T-1) := by linarith
  have d3 : 0<3*T-1 := by linarith
  rw [div_sub_div _ _ d1.ne' d2.ne',div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hz
  ring_nf
  positivity

end OMA.Thirteen43FermatTail
end

section
/- A blocked first doubling excludes the whole pure complementary forest,
with no assumption on the number of terminal primes or on branching. -/
namespace OMA.Thirteen43FermatTail
open Finset

theorem no_blocked_forest {t : ℕ} {Z : ℚ} {S : Finset ℕ} (ht : 16≤t) (ev : Even t)
    (residue : (2^t)%11=9) (far : 1024≤Z)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c,c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c,c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (Z*(2:ℚ)^t+1)*mass S=Z*(2^t+1)) : False := by
  classical
  let T : ℕ := 2^t
  let M : ℕ := 2^(t+1)-1
  have tl : 1024≤T := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤t)
  have tz : (1024:ℚ)≤T := by exact_mod_cast tl
  have cast : (2:ℚ)^t=(T:ℚ) := by dsimp only [T];norm_cast
  have mf : M=2*T-1 := by dsimp only [M,T];rw [pow_succ']
  have zpos : 0<Z := by linarith
  have tp : (0:ℚ)<T := by linarith
  have num : 0<Z*T+1 := by positivity
  rw [cast] at bulk
  have upper : mass S<1+1/(T:ℚ) := by
    apply (mul_lt_mul_iff_right₀ num).mp
    rw [bulk]
    field_simp
    nlinarith
  have floor (p : ℕ) (pm : p∈S) : T<p := by
    by_contra! le
    have lo := (Thirteen43SmallSource.mass_mono (singleton_subset_iff.mpr pm)).trans_lt upper
    simp only [Thirteen43SmallSource.mass,prod_singleton] at lo
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p pm).1.pos
    have rev := one_div_le_one_div_of_le pp (show (p:ℚ)≤T by exact_mod_cast le)
    linarith
  have m0 : M∈S := by
    have start := Thirteen43SmallSource.leaf_pair ht (by linarith : 4≤Z) pr child unique no3 (cast ▸ bulk)
    exact start.resolve_right (fun h=>Thirteen43SmallSource.no_even_mersenne (ev.add (by decide : Even 2)) (by omega) (pr _ h).1)
  have edge (p : ℕ) (pm : p∈S) (q : ℕ) (qm : q∈S) (dvd : q∣p+1) :
      (1+1/(q:ℚ))*reduced M p≤reduced M q := by
    apply reduced_edge (pr p pm).1 (pr p pm).2.1 (one_mod_three pr no3 pm) (pr _ qm).1 (pr _ qm).2.1 (one_mod_three pr no3 qm) dvd
    rintro rfl twice
    change T%11=9 at residue
    have d : 11∣p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (pr p pm).1).mp d
    have pl := floor p pm
    omega
  obtain ⟨R,rs,form,origin,cap⟩ := root_function pr child unique no3 (reduced M) (fun p pm=>reduced_stop (pr p pm).1.two_le) edge
  have mm : M∈R := origin (t+1) m0
  let L := R.erase M
  have sub : L⊆R := erase_subset _ _
  have odd_exp (p : ℕ) (pm : p∈R) {i : ℕ} (eq : p+1=2^i) : Odd i := by
    have pv := floor p (rs pm)
    have i1 : i≠1 := by rintro rfl;norm_num at eq;omega
    have mp : (2^i-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact (pr p (rs pm)).1
    have ip := (Nat.prime_of_pow_sub_one_prime i1 mp).2
    apply ip.odd_of_ne_two
    rintro rfl
    norm_num at eq
    omega
  have first (p : ℕ) (pm : p∈L) : 8*T-1≤p := by
    obtain ⟨i,eq⟩ := form p (sub pm)
    have iv := odd_exp p (sub pm) eq
    have it : t< i := by
      by_contra! le
      have no := Nat.pow_le_pow_right (by decide : 0<2) le
      have pl := floor p (rs (sub pm))
      change 2^i≤T at no
      omega
    have ne : i≠t+1 := by
      rintro rfl
      apply (mem_erase.mp pm).1
      change p=2^(t+1)-1
      omega
    have min : t+3≤ i := by obtain ⟨j,jv⟩ := iv;obtain ⟨v,vv⟩ := ev;omega
    have lb := Nat.pow_le_pow_right (by decide : 0<2) min
    rw [pow_add,show (2:ℕ)^3=8 by decide] at lb
    change T*8≤2^i at lb
    omega
  have gap (p : ℕ) (pm : p∈L) (q : ℕ) (qm : q∈L) (less : p<q) : 4*p+3≤q := by
    obtain ⟨i,eq⟩ := form p (sub pm)
    obtain ⟨j,eq'⟩ := form q (sub qm)
    have ij : i<j := by
      by_contra! le
      have no := Nat.pow_le_pow_right (by decide : 0<2) le
      omega
    obtain ⟨v,vv⟩ := odd_exp p (sub pm) eq
    obtain ⟨w,ww⟩ := odd_exp q (sub qm) eq'
    have no := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j by omega)
    rw [pow_add,show (2:ℕ)^2=4 by decide,←eq,←eq'] at no
    omega
  have tail := fourth_tail L.card L (8*T-1) rfl (by omega) first gap
  have target : (∏p∈L,B p)≤3*(T:ℚ)/(3*T-1) := by
    have castMin : ((8*T-1:ℕ):ℚ)=8*(T:ℚ)-1 := by rw [Nat.cast_sub (by omega)];push_cast;ring
    rw [castMin] at tail
    convert tail using 1
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  have prod : (∏p∈L,reduced M p) = ∏p∈L,B p := prod_congr rfl (fun p m=>if_neg (mem_erase.mp m).1)
  rw [←mul_prod_erase R (reduced M) mm] at cap
  change mass S≤reduced M M*(∏p∈L,reduced M p) at cap
  rw [prod] at cap
  have pos : 0≤reduced M M := by
    have v := reduced_stop (M:=M) (by omega : 2≤M)
    have w : (0:ℚ)≤1/M := by positivity
    linarith
  have cm : (M:ℚ)=2*(T:ℚ)-1 := by rw [mf,Nat.cast_sub (by omega)];push_cast;ring
  have val : reduced M M=2*(T:ℚ)/(2*T-2)-3/(4*(2*T-1)) := by
    rw [reduced,if_pos rfl,B,cm]
    ring
  have all := cap.trans (mul_le_mul_of_nonneg_left target pos)
  rw [val] at all
  have exactM : mass S=Z*(T+1)/(Z*T+1) := (eq_div_iff num.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact ((all.trans_lt (compare tz far)).ne) exactM

end OMA.Thirteen43FermatTail
end

section
/- Every binary valuation at least four in the original 43 equation
has trivial odd coindex. -/
namespace OMA.Thirteen43FermatTail
open Finset

private theorem power_class {k : ℕ} (kl : 4≤k) (form : ∃h:ℕ,k=2^h) :
    (2^(2^k))%11=9 := by
  obtain ⟨h,kh⟩ := form
  have h2 : 2≤h := by
    by_contra! small
    have up := Nat.pow_le_pow_right (by decide : 0<2) (show h≤1 by omega)
    omega
  obtain ⟨j,kj⟩ := (show 4∣k from kh ▸ pow_dvd_pow 2 h2)
  have jp : 0<j := by omega
  have cycle (m : ℕ) : 16^(m+1)≡6 [MOD 10] := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      exact (ih.mul_right 16).trans (by decide : 6*16≡6 [MOD 10])
  have kr : 2^k ≡ 6 [MOD 10] := by
    rw [kj,pow_mul]
    have jj : j=j-1+1 := by omega
    exact jj ▸ cycle (j-1)
  let u := 2^k
  have res : u%10=6 := kr
  have eq : u=10*(u/10)+6 := by omega
  change (2^u)%11=9
  calc
    (2^u)%11 = (2^(10*(u/10)+6))%11 := congrArg (fun n:ℕ=>(2^n)%11) eq
    _ = 9 := by
      rw [pow_add,pow_mul]
      exact (((by decide : 2^10≡1 [MOD 11]).pow (u/10)).mul_right (2^6)).trans (show 1^(u/10)*2^6 ≡ 9 [MOD 11] by simp only [one_pow,one_mul]; decide)

/-- The hypothesis on the 2-adic valuation is precisely the entry point
of the existing Fermat-index theorem. The odd coindex is otherwise unrestricted. -/
theorem no_deep_mixed {a k t : ℕ} {U : Finset ℕ} (kl : 4≤k) (more : 1<t) (ot : Odd t)
    (shape : a=2^k*t) (pr : ∀p∈U,Thirteen43Component.Allowed p) (bal : Thirteen43Component.Balance a U) : False := by
  obtain ⟨_,_,form⟩ := Thirteen43Component.even_fermat pr bal kl more ot shape
  let u := 2^k
  have low : 16≤u := Nat.pow_le_pow_right (by decide : 0<2) kl
  have evenU : Even u := even_two.pow_of_ne_zero (by omega : k≠0)
  have enough := Nat.mul_le_mul_left u (show 2≤t by omega)
  have room : u+10≤a := by rw [shape];change u+10≤u*t;omega
  have dvd : 2^u+1∣2^a+1 := by rw [shape,pow_mul];simpa only [u,one_pow] using ot.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,sp⟩ := dvd
  obtain ⟨B,_,_,_,_,_,tail⟩ := Thirteen43Component.actual (by omega : 14≤u) (by omega : u<a) sp.symm pr bal
  let S := Thirteen43Component.augmented U\B
  have ok : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m=>Thirteen43Component.valid_universe pr p (mem_sdiff.mp m).1
  have pure : D*(∏p∈S,(p+1))=2^(a-u)*3^0*(∏p∈S,p) := by simpa only [pow_zero,mul_one] using tail
  have law {c : ℕ} (cp : c.Prime) (c2 : c≠2) (c3 : c≠3) :=
    ThirteenEleven.forest_facts (fun p m=>(ok p m).1) pure cp c2 c3
  have no3 (p : ℕ) (m : p∈S) : ¬3∣p+1 := by
    have v := ThirteenEleven.pool_valuation (fun p m=>(ok p m).1) pure 3
    have miss : 3∉S := fun mem=>(ok 3 mem).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,miss,add_zero] at v
    have van := (Nat.add_eq_zero_iff.mp v).2
    have me := Finset.single_le_sum (f:=fun p:ℕ=>(p+1).factorization 3) (fun _ _=>Nat.zero_le _) m
    intro d
    have cost : 0<(p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    omega
  let Z : ℚ := 2^(a-u)
  have far : 1024≤Z := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 10≤a-u by omega)
  have metric := ThirteenPhase.scalar (fun p m=>(ok p m).1.pos) tail
  push_cast at metric
  change (D:ℚ)*mass S=Z at metric
  have src : (2:ℚ)^a+1=(2^u+1)*(D:ℚ) := by exact_mod_cast sp
  have scale : Z*(2:ℚ)^u=2^a := by dsimp only [Z];rw [←pow_add,show a-u+u=a by omega]
  have physical : (Z*(2:ℚ)^u+1)*mass S=Z*(2^u+1) := by rw [scale,src,mul_assoc,metric,mul_comm]
  exact no_blocked_forest low evenU (power_class kl form) far ok
    (fun _ cp c2 c3=>(law cp c2 c3).1) (fun _ cp c2 c3=>(law cp c2 c3).2.1) no3 physical

end OMA.Thirteen43FermatTail
end

namespace OMA.FermatH4Restore
open Finset

theorem restored {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
    (∀r∈insert 257 V,Thirteen43Component.Allowed r) ∧ Thirteen43Component.Balance a (insert 257 V) := by
  have fresh : 257∉V := fun m => (pr _ m).2 (by decide)
  constructor
  · intro r m
    rcases mem_insert.mp m with rfl|rm
    · decide +kernel
    obtain ⟨prime,off⟩ := pr r rm
    simp only [mem_insert,mem_singleton,not_or] at off
    exact ⟨prime,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 129*((2^a+1)*2^20*(∏r∈V,(r+1))) := by ring
      _ = _ := by rw [bal];ring

end OMA.FermatH4Restore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  refine ⟨1,by decide,?_⟩
  intro a k t W high odd shape pr bal
  by_contra! more
  obtain ⟨allowed,eq⟩ := OMA.FermatH4Restore.restored pr bal
  exact OMA.Thirteen43FermatTail.no_deep_mixed high more odd shape allowed eq
