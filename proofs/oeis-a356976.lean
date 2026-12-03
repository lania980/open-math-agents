import OMAStatements.S_oeis_a356976
import Mathlib

/-!
# A356976 (Zhi-Wei Sun), Conjecture 1: the discriminator of x³+3x
Proof and finite certificates: @lania980 with Codex. Official statement by @JeremyDevs.
The power-of-three valuation uses the work of @alecdibble (PR #112409).
The Kloosterman bound is adapted from Charlie Dorsey's Weil Bounds Toolkit,
Apache License 2.0. Source information and the full license appear in its section.
The proof uses a positive box for the Eisenstein norm, maximal prime-power
components, and finite witness checks in Lean's kernel.
-/


section
namespace A356976Medium

def mark (j : ℕ) := 1 <<< j

def squareBits (p R : ℕ) : ℕ :=
  Nat.rec 0 (fun r acc => acc ||| mark (((r+1)*(r+1))%p)) R

def row (p sq mask b : ℕ) : ℕ :=
  let good := sq &&& (mask ^^^ (mark ((b*b)%p) ||| mark (((3*b)*(3*b))%p)))
  let d := (3*b*b)%p
  (good <<< d) ||| (good >>> (p-d))

def rows (p sq mask n : ℕ) : ℕ :=
  Nat.rec 0 (fun b acc => acc ||| row p sq mask (b+1)) n

def valid (p u v : ℕ) : Bool := decide (0<u ∧ u<v ∧ v≤p/9)
def extras (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u,v)::ws => extras p ws ||| (if valid p u v then mark ((u*u+u*v+v*v)%p) else 0)

def finish (p k sq : ℕ) (ws : List (ℕ×ℕ)) : Bool :=
  let mask := mark p - 1
  let bits := rows p sq mask (min k (p/18))
  ((bits ||| extras p ws ||| 1) &&& mask) == mask

def check (p k : ℕ) (ws : List (ℕ×ℕ)) : Bool :=
  match squareBits p (p/9) with
  | 0 => false
  | sq+1 => finish p k (sq+1) ws

def Witness (p z : ℕ) : Prop :=
  ∃ u v : ℕ, 0<u ∧ u<v ∧ v≤p/9 ∧ (u*u+u*v+v*v)%p=z

private theorem mark_eq (j : ℕ) : mark j = 2^j := by simp [mark, Nat.shiftLeft_eq]

private theorem bit_mark (j z : ℕ) : (mark j).testBit z = decide (j=z) := by
  rw [mark_eq, Nat.testBit_two_pow]

private theorem squares_sound {p R i : ℕ} (h : (squareBits p R).testBit i) :
    ∃ r, 0<r ∧ r≤R ∧ r*r%p=i := by
  induction R with
  | zero => simp [squareBits] at h
  | succ R ih =>
    simp only [squareBits, Nat.testBit_or, Bool.or_eq_true, bit_mark, decide_eq_true_eq] at h
    rcases h with hh | hh
    · obtain ⟨r,hr,hrR,hi⟩ := ih hh
      exact ⟨r,hr,by omega,hi⟩
    · exact ⟨R+1,by omega,by omega,hh⟩

private theorem geometry {p r b : ℕ} (hr : 0<r) (hrB : r≤p/9) (hb : 0<b)
    (hbB : 2*b≤p/9) (hbr : r ≠ b) (h3 : r ≠ 3*b) :
    Witness p ((r*r+3*b*b)%p) := by
  by_cases hs : r < b
  · refine ⟨b-r,b+r,by omega,by omega,by omega,?_⟩
    have e : (b-r)*(b-r)+(b-r)*(b+r)+(b+r)*(b+r) = r*r+3*b*b := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs.le
      simp
      ring
    rw [e]
  · let x := r-b
    let y := 2*b
    have hx : 0<x := by dsimp [x];omega
    have hy : 0<y := by dsimp [y];omega
    have hxB : x≤p/9 := by dsimp [x];omega
    have hyB : y≤p/9 := hbB
    have hn : x≠y := by dsimp [x, y];omega
    have e : x*x+x*y+y*y = r*r+3*b*b := by
      dsimp [x,y]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show b≤r by omega)
      simp
      ring
    by_cases hxy : x<y
    · exact ⟨x,y,hx,hxy,hyB,congrArg (· % p) e⟩
    · exact ⟨y,x,hy,by omega,hxB,congrArg (· % p) (by linear_combination e)⟩

private theorem row_sound {p z b : ℕ} (hp : 0<p) (hz : z<p) (hb : 0<b) (hB : 2*b≤p/9)
    (ht : (row p (squareBits p (p/9)) (mark p - 1) b).testBit z) :
    Witness p z := by
  let d := (3*b*b)%p
  let drop := mark ((b*b)%p) ||| mark (((3*b)*(3*b))%p)
  let good := squareBits p (p/9) &&& ((mark p - 1) ^^^ drop)
  have hd : d<p := Nat.mod_lt _ hp
  have pre : ∃ i, good.testBit i ∧ (i+d)%p=z := by
    change ((good <<< d) ||| (good >>> (p-d))).testBit z = true at ht
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨hl,hi⟩ | hi
    · exact ⟨z-d,hi,by rw [show z-d+d=z by omega, Nat.mod_eq_of_lt hz]⟩
    · refine ⟨p-d+z,hi,?_⟩
      rw [show p-d+z+d=z+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hz]
  obtain ⟨i,hi,he⟩ := pre
  change (squareBits p (p/9) &&& ((mark p - 1) ^^^ drop)).testBit i = true at hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  obtain ⟨r,hr,hrB,hi'⟩ := squares_sound hi.1
  have hil : i<p := hi' ▸ Nat.mod_lt _ hp
  have hdrop : drop.testBit i = false := by
    have hm : (mark p - 1).testBit i = true := by simp [mark_eq, hil]
    have q := hi.2
    rw [Nat.testBit_xor,hm] at q
    cases hv : drop.testBit i <;> simp_all
  have hne₁ : r ≠ b := by
    intro hrb
    subst r
    simp [drop, bit_mark, hi'] at hdrop
  have hne₃ : r ≠ 3*b := by
    intro hrb
    subst r
    simp [drop, bit_mark, hi'] at hdrop
  have hz' : (r*r+3*b*b)%p = z := by
    rw [Nat.add_mod,hi']
    exact he
  rw [←hz']
  exact geometry hr hrB hb hB hne₁ hne₃

private theorem rows_sound {p z k : ℕ} (hp : 0<p) (hz : z<p) (hk : k≤p/18)
    (ht : (rows p (squareBits p (p/9)) (mark p - 1) k).testBit z) :
    Witness p z := by
  induction k with
  | zero => simp [rows] at ht
  | succ k ih =>
    simp only [rows, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with hh | hh
    · exact ih (by omega) hh
    · exact row_sound hp hz (by omega) (by omega) hh

private theorem extras_sound {p z : ℕ} (ws : List (ℕ×ℕ)) (ht : (extras p ws).testBit z) :
    Witness p z := by
  induction ws with
  | nil => simp [extras] at ht
  | cons head tail ih =>
    obtain ⟨u,v⟩ := head
    simp only [extras, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact ih h
    · by_cases hv : valid p u v = true
      · simp only [hv,if_true,bit_mark,decide_eq_true_eq] at h
        simp only [valid,decide_eq_true_eq] at hv
        exact ⟨u,v,hv.1,hv.2.1,hv.2.2,h⟩
      · simp [hv] at h

theorem check_sound {p k : ℕ} {ws : List (ℕ×ℕ)} (h : check p k ws = true)
    {z : ℕ} (hpos : 0<z) (hlt : z<p) : Witness p z := by
  have finished : finish p k (squareBits p (p/9)) ws = true := by
    cases he : squareBits p (p/9) with
    | zero => simp [check,he] at h
    | succ n => simpa only [check, he] using h
  have e := beq_iff_eq.mp finished
  change ((rows p (squareBits p (p/9)) (mark p - 1) (min k (p/18)) ||| extras p ws ||| 1) &&&
    (mark p - 1)) = (mark p - 1) at e
  have bit := congrArg (fun n : ℕ => n.testBit z) e
  have mask : (mark p - 1).testBit z = true := by simp [mark_eq,hlt]
  have onebit : (1 : ℕ).testBit z = false := by
    rw [show 1=2^0 by decide, Nat.testBit_two_pow_of_ne (by omega)]
  simp only [Nat.testBit_and,Nat.testBit_or,onebit,mask,Bool.or_false,Bool.and_true,
    Bool.or_eq_true] at bit
  rcases bit with hh | hh
  · exact rows_sound (by omega) hlt (min_le_right _ _) hh
  · exact extras_sound ws hh

end A356976Medium

namespace A356976Medium

def fallback : ℕ → List (ℕ × ℕ)
  | 1301 => [(83,111)]
  | 1303 => [(109,111)]
  | 1319 => [(79,99), (87,99)]
  | 1361 => [(108,115)]
  | 1373 => [(90,141)]
  | 1399 => [(121,128)]
  | 1427 => [(117,120), (63,109)]
  | 1447 => [(108,116)]
  | 1451 => [(73,125)]
  | 1481 => [(97,140)]
  | 1487 => [(45,135)]
  | 1523 => [(79,111)]
  | 1543 => [(110,129)]
  | 1553 => [(126,135)]
  | 1571 => [(130,152)]
  | 1709 => [(166,171)]
  | 1861 => [(81,129)]
  | _ => []

def divisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]

def hasDivisor (p : ℕ) : Bool :=
  divisors.any (fun d => decide (1<d ∧ d<p ∧ p%d=0))

def oneModulus (p : ℕ) := if hasDivisor p then true else check p 145 (fallback p)

private theorem no_divisor {p : ℕ} (hp : p.Prime) : hasDivisor p = false := by
  cases h : hasDivisor p with
  | false => rfl
  | true =>
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
    simp only [decide_eq_true_eq] at hd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2.2) with e | e <;> omega

def batch (lo k : ℕ) : Bool :=
  Nat.rec true (fun n acc => oneModulus (lo+n) && acc) k

def Covered (lo hi : ℕ) : Prop :=
  ∀ p, lo≤p → p<hi → p.Prime → ∀ z, 0<z → z<p → Witness p z

theorem batch_sound {lo count : ℕ} (h : batch lo count = true) : Covered lo (lo+count) := by
  intro p hl hh hp z hz hzp
  induction count with
  | zero => omega
  | succ k ih =>
    simp only [batch,Bool.and_eq_true] at h
    by_cases e : p = lo+k
    · subst p
      have q := h.1
      simp only [oneModulus,no_divisor hp, Bool.false_eq_true,if_false] at q
      exact check_sound q hz hzp
    · exact ih h.2 (by omega)

theorem join {lo mid hi : ℕ} (a : Covered lo mid) (b : Covered mid hi) : Covered lo hi := by
  intro p hl hh hp
  by_cases h : p < mid
  · exact a p hl h hp
  · exact b p (by omega) hh hp

def Part (lo n : ℕ) : Prop := Covered lo (lo+n)
theorem certify {lo n : ℕ} (h : batch lo n = true) : Part lo n := batch_sound h

private def b0 : PLift (Part 1301 48) := ⟨certify (by decide +kernel)⟩
private def b1 : PLift (Part 1349 48) := ⟨certify (by decide +kernel)⟩
private def b2 : PLift (Part 1397 48) := ⟨certify (by decide +kernel)⟩
private def b3 : PLift (Part 1445 48) := ⟨certify (by decide +kernel)⟩
private def b4 : PLift (Part 1493 48) := ⟨certify (by decide +kernel)⟩
private def b5 : PLift (Part 1541 48) := ⟨certify (by decide +kernel)⟩
private def b6 : PLift (Part 1589 48) := ⟨certify (by decide +kernel)⟩
private def b7 : PLift (Part 1637 48) := ⟨certify (by decide +kernel)⟩
private def b8 : PLift (Part 1685 48) := ⟨certify (by decide +kernel)⟩
private def b9 : PLift (Part 1733 48) := ⟨certify (by decide +kernel)⟩
private def b10 : PLift (Part 1781 48) := ⟨certify (by decide +kernel)⟩
private def b11 : PLift (Part 1829 48) := ⟨certify (by decide +kernel)⟩
private def b12 : PLift (Part 1877 48) := ⟨certify (by decide +kernel)⟩
private def b13 : PLift (Part 1925 48) := ⟨certify (by decide +kernel)⟩
private def b14 : PLift (Part 1973 48) := ⟨certify (by decide +kernel)⟩
private def b15 : PLift (Part 2021 48) := ⟨certify (by decide +kernel)⟩
private def b16 : PLift (Part 2069 48) := ⟨certify (by decide +kernel)⟩
private def b17 : PLift (Part 2117 48) := ⟨certify (by decide +kernel)⟩
private def b18 : PLift (Part 2165 48) := ⟨certify (by decide +kernel)⟩
private def b19 : PLift (Part 2213 48) := ⟨certify (by decide +kernel)⟩
private def b20 : PLift (Part 2261 48) := ⟨certify (by decide +kernel)⟩
private def b21 : PLift (Part 2309 48) := ⟨certify (by decide +kernel)⟩
private def b22 : PLift (Part 2357 48) := ⟨certify (by decide +kernel)⟩
private def b23 : PLift (Part 2405 48) := ⟨certify (by decide +kernel)⟩
private def b24 : PLift (Part 2453 48) := ⟨certify (by decide +kernel)⟩
private def b25 : PLift (Part 2501 48) := ⟨certify (by decide +kernel)⟩
private def b26 : PLift (Part 2549 48) := ⟨certify (by decide +kernel)⟩
private def b27 : PLift (Part 2597 48) := ⟨certify (by decide +kernel)⟩
private def b28 : PLift (Part 2645 48) := ⟨certify (by decide +kernel)⟩
private def b29 : PLift (Part 2693 48) := ⟨certify (by decide +kernel)⟩
private def b30 : PLift (Part 2741 48) := ⟨certify (by decide +kernel)⟩
private def b31 : PLift (Part 2789 48) := ⟨certify (by decide +kernel)⟩
private def b32 : PLift (Part 2837 48) := ⟨certify (by decide +kernel)⟩
private def b33 : PLift (Part 2885 48) := ⟨certify (by decide +kernel)⟩
private def b34 : PLift (Part 2933 48) := ⟨certify (by decide +kernel)⟩
private def b35 : PLift (Part 2981 48) := ⟨certify (by decide +kernel)⟩
private def b36 : PLift (Part 3029 48) := ⟨certify (by decide +kernel)⟩
private def b37 : PLift (Part 3077 48) := ⟨certify (by decide +kernel)⟩
private def b38 : PLift (Part 3125 48) := ⟨certify (by decide +kernel)⟩
private def b39 : PLift (Part 3173 48) := ⟨certify (by decide +kernel)⟩
private def b40 : PLift (Part 3221 48) := ⟨certify (by decide +kernel)⟩
private def b41 : PLift (Part 3269 48) := ⟨certify (by decide +kernel)⟩
private def b42 : PLift (Part 3317 48) := ⟨certify (by decide +kernel)⟩
private def b43 : PLift (Part 3365 48) := ⟨certify (by decide +kernel)⟩
private def b44 : PLift (Part 3413 48) := ⟨certify (by decide +kernel)⟩
private def b45 : PLift (Part 3461 48) := ⟨certify (by decide +kernel)⟩
private def b46 : PLift (Part 3509 48) := ⟨certify (by decide +kernel)⟩
private def b47 : PLift (Part 3557 48) := ⟨certify (by decide +kernel)⟩
private def b48 : PLift (Part 3605 48) := ⟨certify (by decide +kernel)⟩
private def b49 : PLift (Part 3653 48) := ⟨certify (by decide +kernel)⟩
private def b50 : PLift (Part 3701 48) := ⟨certify (by decide +kernel)⟩
private def b51 : PLift (Part 3749 48) := ⟨certify (by decide +kernel)⟩
private def b52 : PLift (Part 3797 48) := ⟨certify (by decide +kernel)⟩
private def b53 : PLift (Part 3845 48) := ⟨certify (by decide +kernel)⟩
private def b54 : PLift (Part 3893 48) := ⟨certify (by decide +kernel)⟩
private def b55 : PLift (Part 3941 48) := ⟨certify (by decide +kernel)⟩
private def b56 : PLift (Part 3989 48) := ⟨certify (by decide +kernel)⟩
private def b57 : PLift (Part 4037 48) := ⟨certify (by decide +kernel)⟩
private def b58 : PLift (Part 4085 48) := ⟨certify (by decide +kernel)⟩
private def b59 : PLift (Part 4133 48) := ⟨certify (by decide +kernel)⟩
private def b60 : PLift (Part 4181 48) := ⟨certify (by decide +kernel)⟩
private def b61 : PLift (Part 4229 48) := ⟨certify (by decide +kernel)⟩
private def b62 : PLift (Part 4277 48) := ⟨certify (by decide +kernel)⟩
private def b63 : PLift (Part 4325 48) := ⟨certify (by decide +kernel)⟩
private def b64 : PLift (Part 4373 48) := ⟨certify (by decide +kernel)⟩
private def b65 : PLift (Part 4421 48) := ⟨certify (by decide +kernel)⟩
private def b66 : PLift (Part 4469 48) := ⟨certify (by decide +kernel)⟩
private def b67 : PLift (Part 4517 48) := ⟨certify (by decide +kernel)⟩
private def b68 : PLift (Part 4565 48) := ⟨certify (by decide +kernel)⟩
private def b69 : PLift (Part 4613 48) := ⟨certify (by decide +kernel)⟩
private def b70 : PLift (Part 4661 48) := ⟨certify (by decide +kernel)⟩
private def b71 : PLift (Part 4709 48) := ⟨certify (by decide +kernel)⟩
private def b72 : PLift (Part 4757 48) := ⟨certify (by decide +kernel)⟩
private def b73 : PLift (Part 4805 48) := ⟨certify (by decide +kernel)⟩
private def b74 : PLift (Part 4853 48) := ⟨certify (by decide +kernel)⟩
private def b75 : PLift (Part 4901 48) := ⟨certify (by decide +kernel)⟩
private def b76 : PLift (Part 4949 48) := ⟨certify (by decide +kernel)⟩
private def b77 : PLift (Part 4997 48) := ⟨certify (by decide +kernel)⟩
private def b78 : PLift (Part 5045 48) := ⟨certify (by decide +kernel)⟩
private def b79 : PLift (Part 5093 48) := ⟨certify (by decide +kernel)⟩
private def b80 : PLift (Part 5141 48) := ⟨certify (by decide +kernel)⟩
private def b81 : PLift (Part 5189 48) := ⟨certify (by decide +kernel)⟩
private def b82 : PLift (Part 5237 48) := ⟨certify (by decide +kernel)⟩
private def b83 : PLift (Part 5285 48) := ⟨certify (by decide +kernel)⟩
private def b84 : PLift (Part 5333 48) := ⟨certify (by decide +kernel)⟩
private def b85 : PLift (Part 5381 48) := ⟨certify (by decide +kernel)⟩
private def b86 : PLift (Part 5429 48) := ⟨certify (by decide +kernel)⟩
private def b87 : PLift (Part 5477 48) := ⟨certify (by decide +kernel)⟩
private def b88 : PLift (Part 5525 48) := ⟨certify (by decide +kernel)⟩
private def b89 : PLift (Part 5573 48) := ⟨certify (by decide +kernel)⟩
private def b90 : PLift (Part 5621 48) := ⟨certify (by decide +kernel)⟩
private def b91 : PLift (Part 5669 48) := ⟨certify (by decide +kernel)⟩
private def b92 : PLift (Part 5717 48) := ⟨certify (by decide +kernel)⟩
private def b93 : PLift (Part 5765 48) := ⟨certify (by decide +kernel)⟩
private def b94 : PLift (Part 5813 48) := ⟨certify (by decide +kernel)⟩
private def b95 : PLift (Part 5861 48) := ⟨certify (by decide +kernel)⟩
private def b96 : PLift (Part 5909 48) := ⟨certify (by decide +kernel)⟩
private def b97 : PLift (Part 5957 48) := ⟨certify (by decide +kernel)⟩
private def b98 : PLift (Part 6005 48) := ⟨certify (by decide +kernel)⟩
private def b99 : PLift (Part 6053 48) := ⟨certify (by decide +kernel)⟩
private def b100 : PLift (Part 6101 48) := ⟨certify (by decide +kernel)⟩
private def b101 : PLift (Part 6149 48) := ⟨certify (by decide +kernel)⟩
private def b102 : PLift (Part 6197 48) := ⟨certify (by decide +kernel)⟩
private def b103 : PLift (Part 6245 48) := ⟨certify (by decide +kernel)⟩
private def b104 : PLift (Part 6293 48) := ⟨certify (by decide +kernel)⟩
private def b105 : PLift (Part 6341 48) := ⟨certify (by decide +kernel)⟩
private def b106 : PLift (Part 6389 48) := ⟨certify (by decide +kernel)⟩
private def b107 : PLift (Part 6437 48) := ⟨certify (by decide +kernel)⟩
private def b108 : PLift (Part 6485 48) := ⟨certify (by decide +kernel)⟩
private def b109 : PLift (Part 6533 48) := ⟨certify (by decide +kernel)⟩
private def b110 : PLift (Part 6581 48) := ⟨certify (by decide +kernel)⟩
private def b111 : PLift (Part 6629 48) := ⟨certify (by decide +kernel)⟩
private def b112 : PLift (Part 6677 48) := ⟨certify (by decide +kernel)⟩
private def b113 : PLift (Part 6725 48) := ⟨certify (by decide +kernel)⟩
private def b114 : PLift (Part 6773 48) := ⟨certify (by decide +kernel)⟩
private def b115 : PLift (Part 6821 48) := ⟨certify (by decide +kernel)⟩
private def b116 : PLift (Part 6869 48) := ⟨certify (by decide +kernel)⟩
private def b117 : PLift (Part 6917 48) := ⟨certify (by decide +kernel)⟩
private def b118 : PLift (Part 6965 48) := ⟨certify (by decide +kernel)⟩
private def b119 : PLift (Part 7013 48) := ⟨certify (by decide +kernel)⟩
private def b120 : PLift (Part 7061 48) := ⟨certify (by decide +kernel)⟩
private def b121 : PLift (Part 7109 48) := ⟨certify (by decide +kernel)⟩
private def b122 : PLift (Part 7157 48) := ⟨certify (by decide +kernel)⟩
private def b123 : PLift (Part 7205 48) := ⟨certify (by decide +kernel)⟩
private def b124 : PLift (Part 7253 48) := ⟨certify (by decide +kernel)⟩
private def b125 : PLift (Part 7301 48) := ⟨certify (by decide +kernel)⟩
private def b126 : PLift (Part 7349 48) := ⟨certify (by decide +kernel)⟩
private def b127 : PLift (Part 7397 48) := ⟨certify (by decide +kernel)⟩
private def b128 : PLift (Part 7445 48) := ⟨certify (by decide +kernel)⟩
private def b129 : PLift (Part 7493 48) := ⟨certify (by decide +kernel)⟩
private def b130 : PLift (Part 7541 48) := ⟨certify (by decide +kernel)⟩
private def b131 : PLift (Part 7589 48) := ⟨certify (by decide +kernel)⟩
private def b132 : PLift (Part 7637 48) := ⟨certify (by decide +kernel)⟩
private def b133 : PLift (Part 7685 48) := ⟨certify (by decide +kernel)⟩
private def b134 : PLift (Part 7733 48) := ⟨certify (by decide +kernel)⟩
private def b135 : PLift (Part 7781 48) := ⟨certify (by decide +kernel)⟩
private def b136 : PLift (Part 7829 48) := ⟨certify (by decide +kernel)⟩
private def b137 : PLift (Part 7877 48) := ⟨certify (by decide +kernel)⟩
private def b138 : PLift (Part 7925 48) := ⟨certify (by decide +kernel)⟩
private def b139 : PLift (Part 7973 48) := ⟨certify (by decide +kernel)⟩
private def b140 : PLift (Part 8021 48) := ⟨certify (by decide +kernel)⟩
private def b141 : PLift (Part 8069 48) := ⟨certify (by decide +kernel)⟩
private def b142 : PLift (Part 8117 48) := ⟨certify (by decide +kernel)⟩
private def b143 : PLift (Part 8165 48) := ⟨certify (by decide +kernel)⟩
private def b144 : PLift (Part 8213 48) := ⟨certify (by decide +kernel)⟩
private def b145 : PLift (Part 8261 48) := ⟨certify (by decide +kernel)⟩
private def b146 : PLift (Part 8309 48) := ⟨certify (by decide +kernel)⟩
private def b147 : PLift (Part 8357 48) := ⟨certify (by decide +kernel)⟩
private def b148 : PLift (Part 8405 48) := ⟨certify (by decide +kernel)⟩
private def b149 : PLift (Part 8453 48) := ⟨certify (by decide +kernel)⟩
private def b150 : PLift (Part 8501 48) := ⟨certify (by decide +kernel)⟩
private def b151 : PLift (Part 8549 48) := ⟨certify (by decide +kernel)⟩
private def b152 : PLift (Part 8597 48) := ⟨certify (by decide +kernel)⟩
private def b153 : PLift (Part 8645 48) := ⟨certify (by decide +kernel)⟩
private def b154 : PLift (Part 8693 48) := ⟨certify (by decide +kernel)⟩
private def b155 : PLift (Part 8741 48) := ⟨certify (by decide +kernel)⟩
private def b156 : PLift (Part 8789 48) := ⟨certify (by decide +kernel)⟩
private def b157 : PLift (Part 8837 48) := ⟨certify (by decide +kernel)⟩
private def b158 : PLift (Part 8885 48) := ⟨certify (by decide +kernel)⟩
private def b159 : PLift (Part 8933 48) := ⟨certify (by decide +kernel)⟩
private def b160 : PLift (Part 8981 48) := ⟨certify (by decide +kernel)⟩
private def b161 : PLift (Part 9029 48) := ⟨certify (by decide +kernel)⟩
private def b162 : PLift (Part 9077 48) := ⟨certify (by decide +kernel)⟩
private def b163 : PLift (Part 9125 48) := ⟨certify (by decide +kernel)⟩
private def b164 : PLift (Part 9173 48) := ⟨certify (by decide +kernel)⟩
private def b165 : PLift (Part 9221 48) := ⟨certify (by decide +kernel)⟩
private def b166 : PLift (Part 9269 48) := ⟨certify (by decide +kernel)⟩
private def b167 : PLift (Part 9317 48) := ⟨certify (by decide +kernel)⟩
private def b168 : PLift (Part 9365 48) := ⟨certify (by decide +kernel)⟩
private def b169 : PLift (Part 9413 48) := ⟨certify (by decide +kernel)⟩
private def b170 : PLift (Part 9461 48) := ⟨certify (by decide +kernel)⟩
private def b171 : PLift (Part 9509 48) := ⟨certify (by decide +kernel)⟩
private def b172 : PLift (Part 9557 48) := ⟨certify (by decide +kernel)⟩
private def b173 : PLift (Part 9605 48) := ⟨certify (by decide +kernel)⟩
private def b174 : PLift (Part 9653 48) := ⟨certify (by decide +kernel)⟩
private def b175 : PLift (Part 9701 48) := ⟨certify (by decide +kernel)⟩
private def b176 : PLift (Part 9749 48) := ⟨certify (by decide +kernel)⟩
private def b177 : PLift (Part 9797 48) := ⟨certify (by decide +kernel)⟩
private def b178 : PLift (Part 9845 48) := ⟨certify (by decide +kernel)⟩
private def b179 : PLift (Part 9893 48) := ⟨certify (by decide +kernel)⟩
private def b180 : PLift (Part 9941 48) := ⟨certify (by decide +kernel)⟩
private def b181 : PLift (Part 9989 48) := ⟨certify (by decide +kernel)⟩
private def b182 : PLift (Part 10037 48) := ⟨certify (by decide +kernel)⟩
private def b183 : PLift (Part 10085 48) := ⟨certify (by decide +kernel)⟩
private def b184 : PLift (Part 10133 48) := ⟨certify (by decide +kernel)⟩
private def b185 : PLift (Part 10181 48) := ⟨certify (by decide +kernel)⟩
private def b186 : PLift (Part 10229 48) := ⟨certify (by decide +kernel)⟩
private def b187 : PLift (Part 10277 48) := ⟨certify (by decide +kernel)⟩
private def b188 : PLift (Part 10325 48) := ⟨certify (by decide +kernel)⟩
private def b189 : PLift (Part 10373 48) := ⟨certify (by decide +kernel)⟩
private def b190 : PLift (Part 10421 48) := ⟨certify (by decide +kernel)⟩
private def b191 : PLift (Part 10469 48) := ⟨certify (by decide +kernel)⟩
private def b192 : PLift (Part 10517 48) := ⟨certify (by decide +kernel)⟩
private def b193 : PLift (Part 10565 48) := ⟨certify (by decide +kernel)⟩
private def b194 : PLift (Part 10613 48) := ⟨certify (by decide +kernel)⟩
private def b195 : PLift (Part 10661 48) := ⟨certify (by decide +kernel)⟩
private def b196 : PLift (Part 10709 48) := ⟨certify (by decide +kernel)⟩
private def b197 : PLift (Part 10757 48) := ⟨certify (by decide +kernel)⟩
private def b198 : PLift (Part 10805 48) := ⟨certify (by decide +kernel)⟩
private def b199 : PLift (Part 10853 48) := ⟨certify (by decide +kernel)⟩
private def b200 : PLift (Part 10901 48) := ⟨certify (by decide +kernel)⟩
private def b201 : PLift (Part 10949 48) := ⟨certify (by decide +kernel)⟩
private def b202 : PLift (Part 10997 48) := ⟨certify (by decide +kernel)⟩
private def b203 : PLift (Part 11045 48) := ⟨certify (by decide +kernel)⟩
private def b204 : PLift (Part 11093 48) := ⟨certify (by decide +kernel)⟩
private def b205 : PLift (Part 11141 48) := ⟨certify (by decide +kernel)⟩
private def b206 : PLift (Part 11189 48) := ⟨certify (by decide +kernel)⟩
private def b207 : PLift (Part 11237 48) := ⟨certify (by decide +kernel)⟩
private def b208 : PLift (Part 11285 48) := ⟨certify (by decide +kernel)⟩
private def b209 : PLift (Part 11333 48) := ⟨certify (by decide +kernel)⟩
private def b210 : PLift (Part 11381 48) := ⟨certify (by decide +kernel)⟩
private def b211 : PLift (Part 11429 48) := ⟨certify (by decide +kernel)⟩
private def b212 : PLift (Part 11477 48) := ⟨certify (by decide +kernel)⟩
private def b213 : PLift (Part 11525 48) := ⟨certify (by decide +kernel)⟩
private def b214 : PLift (Part 11573 48) := ⟨certify (by decide +kernel)⟩
private def b215 : PLift (Part 11621 48) := ⟨certify (by decide +kernel)⟩
private def b216 : PLift (Part 11669 48) := ⟨certify (by decide +kernel)⟩
private def b217 : PLift (Part 11717 48) := ⟨certify (by decide +kernel)⟩
private def b218 : PLift (Part 11765 48) := ⟨certify (by decide +kernel)⟩
private def b219 : PLift (Part 11813 48) := ⟨certify (by decide +kernel)⟩
private def b220 : PLift (Part 11861 48) := ⟨certify (by decide +kernel)⟩
private def b221 : PLift (Part 11909 48) := ⟨certify (by decide +kernel)⟩
private def b222 : PLift (Part 11957 48) := ⟨certify (by decide +kernel)⟩
private def b223 : PLift (Part 12005 48) := ⟨certify (by decide +kernel)⟩
private def b224 : PLift (Part 12053 48) := ⟨certify (by decide +kernel)⟩
private def b225 : PLift (Part 12101 48) := ⟨certify (by decide +kernel)⟩
private def b226 : PLift (Part 12149 48) := ⟨certify (by decide +kernel)⟩
private def b227 : PLift (Part 12197 48) := ⟨certify (by decide +kernel)⟩
private def b228 : PLift (Part 12245 48) := ⟨certify (by decide +kernel)⟩
private def b229 : PLift (Part 12293 48) := ⟨certify (by decide +kernel)⟩
private def b230 : PLift (Part 12341 48) := ⟨certify (by decide +kernel)⟩
private def b231 : PLift (Part 12389 48) := ⟨certify (by decide +kernel)⟩
private def b232 : PLift (Part 12437 48) := ⟨certify (by decide +kernel)⟩
private def b233 : PLift (Part 12485 48) := ⟨certify (by decide +kernel)⟩
private def b234 : PLift (Part 12533 48) := ⟨certify (by decide +kernel)⟩
private def b235 : PLift (Part 12581 48) := ⟨certify (by decide +kernel)⟩
private def b236 : PLift (Part 12629 48) := ⟨certify (by decide +kernel)⟩
private def b237 : PLift (Part 12677 48) := ⟨certify (by decide +kernel)⟩
private def b238 : PLift (Part 12725 48) := ⟨certify (by decide +kernel)⟩
private def b239 : PLift (Part 12773 48) := ⟨certify (by decide +kernel)⟩
private def b240 : PLift (Part 12821 48) := ⟨certify (by decide +kernel)⟩
private def b241 : PLift (Part 12869 48) := ⟨certify (by decide +kernel)⟩
private def b242 : PLift (Part 12917 48) := ⟨certify (by decide +kernel)⟩
private def b243 : PLift (Part 12965 48) := ⟨certify (by decide +kernel)⟩
private def b244 : PLift (Part 13013 48) := ⟨certify (by decide +kernel)⟩
private def b245 : PLift (Part 13061 48) := ⟨certify (by decide +kernel)⟩
private def b246 : PLift (Part 13109 48) := ⟨certify (by decide +kernel)⟩
private def b247 : PLift (Part 13157 48) := ⟨certify (by decide +kernel)⟩
private def b248 : PLift (Part 13205 48) := ⟨certify (by decide +kernel)⟩
private def b249 : PLift (Part 13253 48) := ⟨certify (by decide +kernel)⟩
private def b250 : PLift (Part 13301 48) := ⟨certify (by decide +kernel)⟩
private def b251 : PLift (Part 13349 48) := ⟨certify (by decide +kernel)⟩
private def b252 : PLift (Part 13397 48) := ⟨certify (by decide +kernel)⟩
private def b253 : PLift (Part 13445 48) := ⟨certify (by decide +kernel)⟩
private def b254 : PLift (Part 13493 48) := ⟨certify (by decide +kernel)⟩
private def b255 : PLift (Part 13541 48) := ⟨certify (by decide +kernel)⟩
private def b256 : PLift (Part 13589 48) := ⟨certify (by decide +kernel)⟩
private def b257 : PLift (Part 13637 48) := ⟨certify (by decide +kernel)⟩
private def b258 : PLift (Part 13685 48) := ⟨certify (by decide +kernel)⟩
private def b259 : PLift (Part 13733 48) := ⟨certify (by decide +kernel)⟩
private def b260 : PLift (Part 13781 48) := ⟨certify (by decide +kernel)⟩
private def b261 : PLift (Part 13829 48) := ⟨certify (by decide +kernel)⟩
private def b262 : PLift (Part 13877 48) := ⟨certify (by decide +kernel)⟩
private def b263 : PLift (Part 13925 48) := ⟨certify (by decide +kernel)⟩
private def b264 : PLift (Part 13973 48) := ⟨certify (by decide +kernel)⟩
private def b265 : PLift (Part 14021 48) := ⟨certify (by decide +kernel)⟩
private def b266 : PLift (Part 14069 48) := ⟨certify (by decide +kernel)⟩
private def b267 : PLift (Part 14117 48) := ⟨certify (by decide +kernel)⟩
private def b268 : PLift (Part 14165 48) := ⟨certify (by decide +kernel)⟩
private def b269 : PLift (Part 14213 48) := ⟨certify (by decide +kernel)⟩
private def b270 : PLift (Part 14261 48) := ⟨certify (by decide +kernel)⟩
private def b271 : PLift (Part 14309 48) := ⟨certify (by decide +kernel)⟩
private def b272 : PLift (Part 14357 48) := ⟨certify (by decide +kernel)⟩
private def b273 : PLift (Part 14405 48) := ⟨certify (by decide +kernel)⟩
private def b274 : PLift (Part 14453 48) := ⟨certify (by decide +kernel)⟩
private def b275 : PLift (Part 14501 48) := ⟨certify (by decide +kernel)⟩
private def b276 : PLift (Part 14549 48) := ⟨certify (by decide +kernel)⟩
private def b277 : PLift (Part 14597 48) := ⟨certify (by decide +kernel)⟩
private def b278 : PLift (Part 14645 48) := ⟨certify (by decide +kernel)⟩
private def b279 : PLift (Part 14693 48) := ⟨certify (by decide +kernel)⟩
private def b280 : PLift (Part 14741 48) := ⟨certify (by decide +kernel)⟩
private def b281 : PLift (Part 14789 48) := ⟨certify (by decide +kernel)⟩
private def b282 : PLift (Part 14837 48) := ⟨certify (by decide +kernel)⟩
private def b283 : PLift (Part 14885 48) := ⟨certify (by decide +kernel)⟩
private def b284 : PLift (Part 14933 48) := ⟨certify (by decide +kernel)⟩
private def b285 : PLift (Part 14981 48) := ⟨certify (by decide +kernel)⟩
private def b286 : PLift (Part 15029 48) := ⟨certify (by decide +kernel)⟩
private def b287 : PLift (Part 15077 48) := ⟨certify (by decide +kernel)⟩
private def b288 : PLift (Part 15125 48) := ⟨certify (by decide +kernel)⟩
private def b289 : PLift (Part 15173 48) := ⟨certify (by decide +kernel)⟩
private def b290 : PLift (Part 15221 48) := ⟨certify (by decide +kernel)⟩
private def b291 : PLift (Part 15269 48) := ⟨certify (by decide +kernel)⟩
private def b292 : PLift (Part 15317 48) := ⟨certify (by decide +kernel)⟩
private def b293 : PLift (Part 15365 48) := ⟨certify (by decide +kernel)⟩
private def b294 : PLift (Part 15413 48) := ⟨certify (by decide +kernel)⟩
private def b295 : PLift (Part 15461 48) := ⟨certify (by decide +kernel)⟩
private def b296 : PLift (Part 15509 48) := ⟨certify (by decide +kernel)⟩
private def b297 : PLift (Part 15557 48) := ⟨certify (by decide +kernel)⟩
private def b298 : PLift (Part 15605 48) := ⟨certify (by decide +kernel)⟩
private def b299 : PLift (Part 15653 48) := ⟨certify (by decide +kernel)⟩
private def b300 : PLift (Part 15701 48) := ⟨certify (by decide +kernel)⟩
private def b301 : PLift (Part 15749 48) := ⟨certify (by decide +kernel)⟩
private def b302 : PLift (Part 15797 48) := ⟨certify (by decide +kernel)⟩
private def b303 : PLift (Part 15845 48) := ⟨certify (by decide +kernel)⟩
private def b304 : PLift (Part 15893 48) := ⟨certify (by decide +kernel)⟩
private def b305 : PLift (Part 15941 48) := ⟨certify (by decide +kernel)⟩
private def b306 : PLift (Part 15989 48) := ⟨certify (by decide +kernel)⟩
private def b307 : PLift (Part 16037 48) := ⟨certify (by decide +kernel)⟩
private def b308 : PLift (Part 16085 48) := ⟨certify (by decide +kernel)⟩
private def b309 : PLift (Part 16133 48) := ⟨certify (by decide +kernel)⟩
private def b310 : PLift (Part 16181 48) := ⟨certify (by decide +kernel)⟩
private def b311 : PLift (Part 16229 48) := ⟨certify (by decide +kernel)⟩
private def b312 : PLift (Part 16277 48) := ⟨certify (by decide +kernel)⟩
private def b313 : PLift (Part 16325 48) := ⟨certify (by decide +kernel)⟩
private def b314 : PLift (Part 16373 48) := ⟨certify (by decide +kernel)⟩
private def b315 : PLift (Part 16421 48) := ⟨certify (by decide +kernel)⟩
private def b316 : PLift (Part 16469 48) := ⟨certify (by decide +kernel)⟩
private def b317 : PLift (Part 16517 48) := ⟨certify (by decide +kernel)⟩
private def b318 : PLift (Part 16565 48) := ⟨certify (by decide +kernel)⟩
private def b319 : PLift (Part 16613 48) := ⟨certify (by decide +kernel)⟩
private def b320 : PLift (Part 16661 48) := ⟨certify (by decide +kernel)⟩
private def b321 : PLift (Part 16709 48) := ⟨certify (by decide +kernel)⟩
private def b322 : PLift (Part 16757 48) := ⟨certify (by decide +kernel)⟩
private def b323 : PLift (Part 16805 48) := ⟨certify (by decide +kernel)⟩
private def b324 : PLift (Part 16853 48) := ⟨certify (by decide +kernel)⟩
private def b325 : PLift (Part 16901 48) := ⟨certify (by decide +kernel)⟩
private def b326 : PLift (Part 16949 48) := ⟨certify (by decide +kernel)⟩
private def b327 : PLift (Part 16997 48) := ⟨certify (by decide +kernel)⟩
private def b328 : PLift (Part 17045 48) := ⟨certify (by decide +kernel)⟩
private def b329 : PLift (Part 17093 48) := ⟨certify (by decide +kernel)⟩
private def b330 : PLift (Part 17141 48) := ⟨certify (by decide +kernel)⟩
private def b331 : PLift (Part 17189 48) := ⟨certify (by decide +kernel)⟩
private def b332 : PLift (Part 17237 48) := ⟨certify (by decide +kernel)⟩
private def b333 : PLift (Part 17285 48) := ⟨certify (by decide +kernel)⟩
private def b334 : PLift (Part 17333 48) := ⟨certify (by decide +kernel)⟩
private def b335 : PLift (Part 17381 48) := ⟨certify (by decide +kernel)⟩
private def b336 : PLift (Part 17429 48) := ⟨certify (by decide +kernel)⟩
private def b337 : PLift (Part 17477 48) := ⟨certify (by decide +kernel)⟩
private def b338 : PLift (Part 17525 48) := ⟨certify (by decide +kernel)⟩
private def b339 : PLift (Part 17573 48) := ⟨certify (by decide +kernel)⟩
private def b340 : PLift (Part 17621 48) := ⟨certify (by decide +kernel)⟩
private def b341 : PLift (Part 17669 48) := ⟨certify (by decide +kernel)⟩
private def b342 : PLift (Part 17717 48) := ⟨certify (by decide +kernel)⟩
private def b343 : PLift (Part 17765 48) := ⟨certify (by decide +kernel)⟩
private def b344 : PLift (Part 17813 48) := ⟨certify (by decide +kernel)⟩
private def b345 : PLift (Part 17861 48) := ⟨certify (by decide +kernel)⟩
private def b346 : PLift (Part 17909 48) := ⟨certify (by decide +kernel)⟩
private def b347 : PLift (Part 17957 48) := ⟨certify (by decide +kernel)⟩
private def b348 : PLift (Part 18005 48) := ⟨certify (by decide +kernel)⟩
private def b349 : PLift (Part 18053 48) := ⟨certify (by decide +kernel)⟩
private def b350 : PLift (Part 18101 48) := ⟨certify (by decide +kernel)⟩
private def b351 : PLift (Part 18149 48) := ⟨certify (by decide +kernel)⟩
private def b352 : PLift (Part 18197 48) := ⟨certify (by decide +kernel)⟩
private def b353 : PLift (Part 18245 48) := ⟨certify (by decide +kernel)⟩
private def b354 : PLift (Part 18293 48) := ⟨certify (by decide +kernel)⟩
private def b355 : PLift (Part 18341 48) := ⟨certify (by decide +kernel)⟩
private def b356 : PLift (Part 18389 48) := ⟨certify (by decide +kernel)⟩
private def b357 : PLift (Part 18437 48) := ⟨certify (by decide +kernel)⟩
private def b358 : PLift (Part 18485 48) := ⟨certify (by decide +kernel)⟩
private def b359 : PLift (Part 18533 48) := ⟨certify (by decide +kernel)⟩
private def b360 : PLift (Part 18581 48) := ⟨certify (by decide +kernel)⟩
private def b361 : PLift (Part 18629 48) := ⟨certify (by decide +kernel)⟩
private def b362 : PLift (Part 18677 48) := ⟨certify (by decide +kernel)⟩
private def b363 : PLift (Part 18725 48) := ⟨certify (by decide +kernel)⟩
private def b364 : PLift (Part 18773 48) := ⟨certify (by decide +kernel)⟩
private def b365 : PLift (Part 18821 48) := ⟨certify (by decide +kernel)⟩
private def b366 : PLift (Part 18869 48) := ⟨certify (by decide +kernel)⟩
private def b367 : PLift (Part 18917 48) := ⟨certify (by decide +kernel)⟩
private def b368 : PLift (Part 18965 48) := ⟨certify (by decide +kernel)⟩
private def b369 : PLift (Part 19013 48) := ⟨certify (by decide +kernel)⟩
private def b370 : PLift (Part 19061 48) := ⟨certify (by decide +kernel)⟩
private def b371 : PLift (Part 19109 48) := ⟨certify (by decide +kernel)⟩
private def b372 : PLift (Part 19157 48) := ⟨certify (by decide +kernel)⟩
private def b373 : PLift (Part 19205 48) := ⟨certify (by decide +kernel)⟩
private def b374 : PLift (Part 19253 48) := ⟨certify (by decide +kernel)⟩
private def b375 : PLift (Part 19301 48) := ⟨certify (by decide +kernel)⟩
private def b376 : PLift (Part 19349 48) := ⟨certify (by decide +kernel)⟩
private def b377 : PLift (Part 19397 48) := ⟨certify (by decide +kernel)⟩
private def b378 : PLift (Part 19445 48) := ⟨certify (by decide +kernel)⟩
private def b379 : PLift (Part 19493 48) := ⟨certify (by decide +kernel)⟩
private def b380 : PLift (Part 19541 48) := ⟨certify (by decide +kernel)⟩
private def b381 : PLift (Part 19589 48) := ⟨certify (by decide +kernel)⟩
private def b382 : PLift (Part 19637 48) := ⟨certify (by decide +kernel)⟩
private def b383 : PLift (Part 19685 48) := ⟨certify (by decide +kernel)⟩
private def b384 : PLift (Part 19733 48) := ⟨certify (by decide +kernel)⟩
private def b385 : PLift (Part 19781 48) := ⟨certify (by decide +kernel)⟩
private def b386 : PLift (Part 19829 48) := ⟨certify (by decide +kernel)⟩
private def b387 : PLift (Part 19877 48) := ⟨certify (by decide +kernel)⟩
private def b388 : PLift (Part 19925 48) := ⟨certify (by decide +kernel)⟩
private def b389 : PLift (Part 19973 48) := ⟨certify (by decide +kernel)⟩
private def b390 : PLift (Part 20021 48) := ⟨certify (by decide +kernel)⟩
private def b391 : PLift (Part 20069 48) := ⟨certify (by decide +kernel)⟩
private def b392 : PLift (Part 20117 48) := ⟨certify (by decide +kernel)⟩
private def b393 : PLift (Part 20165 48) := ⟨certify (by decide +kernel)⟩
private def b394 : PLift (Part 20213 48) := ⟨certify (by decide +kernel)⟩
private def b395 : PLift (Part 20261 48) := ⟨certify (by decide +kernel)⟩
private def b396 : PLift (Part 20309 48) := ⟨certify (by decide +kernel)⟩
private def b397 : PLift (Part 20357 48) := ⟨certify (by decide +kernel)⟩
private def b398 : PLift (Part 20405 48) := ⟨certify (by decide +kernel)⟩
private def b399 : PLift (Part 20453 48) := ⟨certify (by decide +kernel)⟩
private def b400 : PLift (Part 20501 48) := ⟨certify (by decide +kernel)⟩
private def b401 : PLift (Part 20549 48) := ⟨certify (by decide +kernel)⟩
private def b402 : PLift (Part 20597 48) := ⟨certify (by decide +kernel)⟩
private def b403 : PLift (Part 20645 48) := ⟨certify (by decide +kernel)⟩
private def b404 : PLift (Part 20693 48) := ⟨certify (by decide +kernel)⟩
private def b405 : PLift (Part 20741 48) := ⟨certify (by decide +kernel)⟩
private def b406 : PLift (Part 20789 48) := ⟨certify (by decide +kernel)⟩
private def b407 : PLift (Part 20837 48) := ⟨certify (by decide +kernel)⟩
private def b408 : PLift (Part 20885 48) := ⟨certify (by decide +kernel)⟩
private def b409 : PLift (Part 20933 48) := ⟨certify (by decide +kernel)⟩
private def b410 : PLift (Part 20981 48) := ⟨certify (by decide +kernel)⟩
private def b411 : PLift (Part 21029 48) := ⟨certify (by decide +kernel)⟩
private def b412 : PLift (Part 21077 48) := ⟨certify (by decide +kernel)⟩
private def b413 : PLift (Part 21125 48) := ⟨certify (by decide +kernel)⟩
private def b414 : PLift (Part 21173 48) := ⟨certify (by decide +kernel)⟩
private def b415 : PLift (Part 21221 48) := ⟨certify (by decide +kernel)⟩
private def b416 : PLift (Part 21269 48) := ⟨certify (by decide +kernel)⟩
private def b417 : PLift (Part 21317 48) := ⟨certify (by decide +kernel)⟩
private def b418 : PLift (Part 21365 48) := ⟨certify (by decide +kernel)⟩
private def b419 : PLift (Part 21413 48) := ⟨certify (by decide +kernel)⟩
private def b420 : PLift (Part 21461 48) := ⟨certify (by decide +kernel)⟩
private def b421 : PLift (Part 21509 48) := ⟨certify (by decide +kernel)⟩
private def b422 : PLift (Part 21557 48) := ⟨certify (by decide +kernel)⟩
private def b423 : PLift (Part 21605 48) := ⟨certify (by decide +kernel)⟩
private def b424 : PLift (Part 21653 48) := ⟨certify (by decide +kernel)⟩
private def b425 : PLift (Part 21701 48) := ⟨certify (by decide +kernel)⟩
private def b426 : PLift (Part 21749 48) := ⟨certify (by decide +kernel)⟩
private def b427 : PLift (Part 21797 48) := ⟨certify (by decide +kernel)⟩
private def b428 : PLift (Part 21845 48) := ⟨certify (by decide +kernel)⟩
private def b429 : PLift (Part 21893 48) := ⟨certify (by decide +kernel)⟩
private def b430 : PLift (Part 21941 48) := ⟨certify (by decide +kernel)⟩
private def b431 : PLift (Part 21989 48) := ⟨certify (by decide +kernel)⟩
private def b432 : PLift (Part 22037 48) := ⟨certify (by decide +kernel)⟩
private def b433 : PLift (Part 22085 48) := ⟨certify (by decide +kernel)⟩
private def b434 : PLift (Part 22133 48) := ⟨certify (by decide +kernel)⟩
private def b435 : PLift (Part 22181 48) := ⟨certify (by decide +kernel)⟩
private def b436 : PLift (Part 22229 48) := ⟨certify (by decide +kernel)⟩
private def b437 : PLift (Part 22277 48) := ⟨certify (by decide +kernel)⟩
private def b438 : PLift (Part 22325 48) := ⟨certify (by decide +kernel)⟩
private def b439 : PLift (Part 22373 48) := ⟨certify (by decide +kernel)⟩
private def b440 : PLift (Part 22421 48) := ⟨certify (by decide +kernel)⟩
private def b441 : PLift (Part 22469 48) := ⟨certify (by decide +kernel)⟩
private def b442 : PLift (Part 22517 48) := ⟨certify (by decide +kernel)⟩
private def b443 : PLift (Part 22565 48) := ⟨certify (by decide +kernel)⟩
private def b444 : PLift (Part 22613 48) := ⟨certify (by decide +kernel)⟩
private def b445 : PLift (Part 22661 48) := ⟨certify (by decide +kernel)⟩
private def b446 : PLift (Part 22709 48) := ⟨certify (by decide +kernel)⟩
private def b447 : PLift (Part 22757 48) := ⟨certify (by decide +kernel)⟩
private def b448 : PLift (Part 22805 48) := ⟨certify (by decide +kernel)⟩
private def b449 : PLift (Part 22853 48) := ⟨certify (by decide +kernel)⟩
private def b450 : PLift (Part 22901 48) := ⟨certify (by decide +kernel)⟩
private def b451 : PLift (Part 22949 48) := ⟨certify (by decide +kernel)⟩
private def b452 : PLift (Part 22997 48) := ⟨certify (by decide +kernel)⟩
private def b453 : PLift (Part 23045 48) := ⟨certify (by decide +kernel)⟩
private def b454 : PLift (Part 23093 48) := ⟨certify (by decide +kernel)⟩
private def b455 : PLift (Part 23141 48) := ⟨certify (by decide +kernel)⟩
private def b456 : PLift (Part 23189 48) := ⟨certify (by decide +kernel)⟩
private def b457 : PLift (Part 23237 48) := ⟨certify (by decide +kernel)⟩
private def b458 : PLift (Part 23285 48) := ⟨certify (by decide +kernel)⟩
private def b459 : PLift (Part 23333 48) := ⟨certify (by decide +kernel)⟩
private def b460 : PLift (Part 23381 48) := ⟨certify (by decide +kernel)⟩
private def b461 : PLift (Part 23429 48) := ⟨certify (by decide +kernel)⟩
private def b462 : PLift (Part 23477 48) := ⟨certify (by decide +kernel)⟩
private def b463 : PLift (Part 23525 48) := ⟨certify (by decide +kernel)⟩
private def b464 : PLift (Part 23573 48) := ⟨certify (by decide +kernel)⟩
private def b465 : PLift (Part 23621 48) := ⟨certify (by decide +kernel)⟩
private def b466 : PLift (Part 23669 48) := ⟨certify (by decide +kernel)⟩
private def b467 : PLift (Part 23717 48) := ⟨certify (by decide +kernel)⟩
private def b468 : PLift (Part 23765 48) := ⟨certify (by decide +kernel)⟩
private def b469 : PLift (Part 23813 48) := ⟨certify (by decide +kernel)⟩
private def b470 : PLift (Part 23861 48) := ⟨certify (by decide +kernel)⟩
private def b471 : PLift (Part 23909 48) := ⟨certify (by decide +kernel)⟩
private def b472 : PLift (Part 23957 48) := ⟨certify (by decide +kernel)⟩
private def b473 : PLift (Part 24005 48) := ⟨certify (by decide +kernel)⟩
private def b474 : PLift (Part 24053 48) := ⟨certify (by decide +kernel)⟩
private def b475 : PLift (Part 24101 48) := ⟨certify (by decide +kernel)⟩
private def b476 : PLift (Part 24149 48) := ⟨certify (by decide +kernel)⟩
private def b477 : PLift (Part 24197 48) := ⟨certify (by decide +kernel)⟩
private def b478 : PLift (Part 24245 48) := ⟨certify (by decide +kernel)⟩
private def b479 : PLift (Part 24293 48) := ⟨certify (by decide +kernel)⟩
private def b480 : PLift (Part 24341 48) := ⟨certify (by decide +kernel)⟩
private def b481 : PLift (Part 24389 48) := ⟨certify (by decide +kernel)⟩
private def b482 : PLift (Part 24437 48) := ⟨certify (by decide +kernel)⟩
private def b483 : PLift (Part 24485 48) := ⟨certify (by decide +kernel)⟩
private def b484 : PLift (Part 24533 48) := ⟨certify (by decide +kernel)⟩
private def b485 : PLift (Part 24581 48) := ⟨certify (by decide +kernel)⟩
private def b486 : PLift (Part 24629 48) := ⟨certify (by decide +kernel)⟩
private def b487 : PLift (Part 24677 48) := ⟨certify (by decide +kernel)⟩
private def b488 : PLift (Part 24725 48) := ⟨certify (by decide +kernel)⟩
private def b489 : PLift (Part 24773 48) := ⟨certify (by decide +kernel)⟩
private def b490 : PLift (Part 24821 48) := ⟨certify (by decide +kernel)⟩
private def b491 : PLift (Part 24869 48) := ⟨certify (by decide +kernel)⟩
private def b492 : PLift (Part 24917 48) := ⟨certify (by decide +kernel)⟩
private def b493 : PLift (Part 24965 48) := ⟨certify (by decide +kernel)⟩
private def b494 : PLift (Part 25013 48) := ⟨certify (by decide +kernel)⟩
private def b495 : PLift (Part 25061 48) := ⟨certify (by decide +kernel)⟩
private def b496 : PLift (Part 25109 48) := ⟨certify (by decide +kernel)⟩
private def b497 : PLift (Part 25157 48) := ⟨certify (by decide +kernel)⟩
private def b498 : PLift (Part 25205 48) := ⟨certify (by decide +kernel)⟩
private def b499 : PLift (Part 25253 48) := ⟨certify (by decide +kernel)⟩
private def b500 : PLift (Part 25301 48) := ⟨certify (by decide +kernel)⟩
private def b501 : PLift (Part 25349 48) := ⟨certify (by decide +kernel)⟩
private def b502 : PLift (Part 25397 48) := ⟨certify (by decide +kernel)⟩
private def b503 : PLift (Part 25445 48) := ⟨certify (by decide +kernel)⟩
private def b504 : PLift (Part 25493 48) := ⟨certify (by decide +kernel)⟩
private def b505 : PLift (Part 25541 48) := ⟨certify (by decide +kernel)⟩
private def b506 : PLift (Part 25589 48) := ⟨certify (by decide +kernel)⟩
private def b507 : PLift (Part 25637 48) := ⟨certify (by decide +kernel)⟩
private def b508 : PLift (Part 25685 48) := ⟨certify (by decide +kernel)⟩
private def b509 : PLift (Part 25733 48) := ⟨certify (by decide +kernel)⟩
private def b510 : PLift (Part 25781 48) := ⟨certify (by decide +kernel)⟩
private def b511 : PLift (Part 25829 48) := ⟨certify (by decide +kernel)⟩
private def b512 : PLift (Part 25877 48) := ⟨certify (by decide +kernel)⟩
private def b513 : PLift (Part 25925 48) := ⟨certify (by decide +kernel)⟩
private def b514 : PLift (Part 25973 48) := ⟨certify (by decide +kernel)⟩
private def b515 : PLift (Part 26021 48) := ⟨certify (by decide +kernel)⟩
private def b516 : PLift (Part 26069 48) := ⟨certify (by decide +kernel)⟩
private def b517 : PLift (Part 26117 48) := ⟨certify (by decide +kernel)⟩
private def b518 : PLift (Part 26165 48) := ⟨certify (by decide +kernel)⟩
private def b519 : PLift (Part 26213 48) := ⟨certify (by decide +kernel)⟩
private def b520 : PLift (Part 26261 48) := ⟨certify (by decide +kernel)⟩
private def b521 : PLift (Part 26309 48) := ⟨certify (by decide +kernel)⟩
private def b522 : PLift (Part 26357 48) := ⟨certify (by decide +kernel)⟩
private def b523 : PLift (Part 26405 48) := ⟨certify (by decide +kernel)⟩
private def b524 : PLift (Part 26453 48) := ⟨certify (by decide +kernel)⟩
private def b525 : PLift (Part 26501 48) := ⟨certify (by decide +kernel)⟩
private def b526 : PLift (Part 26549 48) := ⟨certify (by decide +kernel)⟩
private def b527 : PLift (Part 26597 48) := ⟨certify (by decide +kernel)⟩
private def b528 : PLift (Part 26645 48) := ⟨certify (by decide +kernel)⟩
private def b529 : PLift (Part 26693 48) := ⟨certify (by decide +kernel)⟩
private def b530 : PLift (Part 26741 48) := ⟨certify (by decide +kernel)⟩
private def b531 : PLift (Part 26789 48) := ⟨certify (by decide +kernel)⟩
private def b532 : PLift (Part 26837 48) := ⟨certify (by decide +kernel)⟩
private def b533 : PLift (Part 26885 48) := ⟨certify (by decide +kernel)⟩
private def b534 : PLift (Part 26933 48) := ⟨certify (by decide +kernel)⟩
private def b535 : PLift (Part 26981 48) := ⟨certify (by decide +kernel)⟩
private def b536 : PLift (Part 27029 48) := ⟨certify (by decide +kernel)⟩
private def b537 : PLift (Part 27077 48) := ⟨certify (by decide +kernel)⟩
private def b538 : PLift (Part 27125 48) := ⟨certify (by decide +kernel)⟩
private def b539 : PLift (Part 27173 48) := ⟨certify (by decide +kernel)⟩
private def b540 : PLift (Part 27221 48) := ⟨certify (by decide +kernel)⟩
private def b541 : PLift (Part 27269 48) := ⟨certify (by decide +kernel)⟩
private def b542 : PLift (Part 27317 48) := ⟨certify (by decide +kernel)⟩
private def b543 : PLift (Part 27365 48) := ⟨certify (by decide +kernel)⟩
private def b544 : PLift (Part 27413 48) := ⟨certify (by decide +kernel)⟩
private def b545 : PLift (Part 27461 48) := ⟨certify (by decide +kernel)⟩
private def b546 : PLift (Part 27509 48) := ⟨certify (by decide +kernel)⟩
private def b547 : PLift (Part 27557 48) := ⟨certify (by decide +kernel)⟩
private def b548 : PLift (Part 27605 48) := ⟨certify (by decide +kernel)⟩
private def b549 : PLift (Part 27653 48) := ⟨certify (by decide +kernel)⟩
private def b550 : PLift (Part 27701 48) := ⟨certify (by decide +kernel)⟩
private def b551 : PLift (Part 27749 48) := ⟨certify (by decide +kernel)⟩
private def b552 : PLift (Part 27797 48) := ⟨certify (by decide +kernel)⟩
private def b553 : PLift (Part 27845 48) := ⟨certify (by decide +kernel)⟩
private def b554 : PLift (Part 27893 48) := ⟨certify (by decide +kernel)⟩
private def b555 : PLift (Part 27941 48) := ⟨certify (by decide +kernel)⟩
private def b556 : PLift (Part 27989 48) := ⟨certify (by decide +kernel)⟩
private def b557 : PLift (Part 28037 48) := ⟨certify (by decide +kernel)⟩
private def b558 : PLift (Part 28085 48) := ⟨certify (by decide +kernel)⟩
private def b559 : PLift (Part 28133 48) := ⟨certify (by decide +kernel)⟩
private def b560 : PLift (Part 28181 48) := ⟨certify (by decide +kernel)⟩
private def b561 : PLift (Part 28229 48) := ⟨certify (by decide +kernel)⟩
private def b562 : PLift (Part 28277 48) := ⟨certify (by decide +kernel)⟩
private def b563 : PLift (Part 28325 48) := ⟨certify (by decide +kernel)⟩
private def b564 : PLift (Part 28373 48) := ⟨certify (by decide +kernel)⟩
private def b565 : PLift (Part 28421 48) := ⟨certify (by decide +kernel)⟩
private def b566 : PLift (Part 28469 48) := ⟨certify (by decide +kernel)⟩
private def b567 : PLift (Part 28517 48) := ⟨certify (by decide +kernel)⟩
private def b568 : PLift (Part 28565 48) := ⟨certify (by decide +kernel)⟩
private def b569 : PLift (Part 28613 48) := ⟨certify (by decide +kernel)⟩
private def b570 : PLift (Part 28661 48) := ⟨certify (by decide +kernel)⟩
private def b571 : PLift (Part 28709 48) := ⟨certify (by decide +kernel)⟩
private def b572 : PLift (Part 28757 48) := ⟨certify (by decide +kernel)⟩
private def b573 : PLift (Part 28805 48) := ⟨certify (by decide +kernel)⟩
private def b574 : PLift (Part 28853 48) := ⟨certify (by decide +kernel)⟩
private def b575 : PLift (Part 28901 48) := ⟨certify (by decide +kernel)⟩
private def b576 : PLift (Part 28949 48) := ⟨certify (by decide +kernel)⟩
private def b577 : PLift (Part 28997 48) := ⟨certify (by decide +kernel)⟩
private def b578 : PLift (Part 29045 48) := ⟨certify (by decide +kernel)⟩
private def b579 : PLift (Part 29093 48) := ⟨certify (by decide +kernel)⟩
private def b580 : PLift (Part 29141 48) := ⟨certify (by decide +kernel)⟩
private def b581 : PLift (Part 29189 48) := ⟨certify (by decide +kernel)⟩
private def b582 : PLift (Part 29237 48) := ⟨certify (by decide +kernel)⟩
private def b583 : PLift (Part 29285 48) := ⟨certify (by decide +kernel)⟩
private def b584 : PLift (Part 29333 48) := ⟨certify (by decide +kernel)⟩
private def b585 : PLift (Part 29381 48) := ⟨certify (by decide +kernel)⟩
private def b586 : PLift (Part 29429 48) := ⟨certify (by decide +kernel)⟩
private def b587 : PLift (Part 29477 48) := ⟨certify (by decide +kernel)⟩
private def b588 : PLift (Part 29525 48) := ⟨certify (by decide +kernel)⟩
private def b589 : PLift (Part 29573 48) := ⟨certify (by decide +kernel)⟩
private def b590 : PLift (Part 29621 48) := ⟨certify (by decide +kernel)⟩
private def b591 : PLift (Part 29669 48) := ⟨certify (by decide +kernel)⟩
private def b592 : PLift (Part 29717 48) := ⟨certify (by decide +kernel)⟩
private def b593 : PLift (Part 29765 48) := ⟨certify (by decide +kernel)⟩
private def b594 : PLift (Part 29813 48) := ⟨certify (by decide +kernel)⟩
private def b595 : PLift (Part 29861 48) := ⟨certify (by decide +kernel)⟩
private def b596 : PLift (Part 29909 48) := ⟨certify (by decide +kernel)⟩
private def b597 : PLift (Part 29957 44) := ⟨certify (by decide +kernel)⟩

theorem medium_range : Covered 1301 30001 :=
  (join (join (join (join (join (join (join (join (join (join b0.down b1.down) (join b2.down b3.down)) (join (join b4.down b5.down) (join b6.down b7.down))) (join (join (join b8.down b9.down) (join b10.down b11.down)) (join (join b12.down b13.down) (join b14.down b15.down)))) (join (join (join (join b16.down b17.down) (join b18.down b19.down)) (join (join b20.down b21.down) (join b22.down b23.down))) (join (join (join b24.down b25.down) (join b26.down b27.down)) (join (join b28.down b29.down) (join b30.down b31.down))))) (join (join (join (join (join b32.down b33.down) (join b34.down b35.down)) (join (join b36.down b37.down) (join b38.down b39.down))) (join (join (join b40.down b41.down) (join b42.down b43.down)) (join (join b44.down b45.down) (join b46.down b47.down)))) (join (join (join (join b48.down b49.down) (join b50.down b51.down)) (join (join b52.down b53.down) (join b54.down b55.down))) (join (join (join b56.down b57.down) (join b58.down b59.down)) (join (join b60.down b61.down) (join b62.down b63.down)))))) (join (join (join (join (join (join b64.down b65.down) (join b66.down b67.down)) (join (join b68.down b69.down) (join b70.down b71.down))) (join (join (join b72.down b73.down) (join b74.down b75.down)) (join (join b76.down b77.down) (join b78.down b79.down)))) (join (join (join (join b80.down b81.down) (join b82.down b83.down)) (join (join b84.down b85.down) (join b86.down b87.down))) (join (join (join b88.down b89.down) (join b90.down b91.down)) (join (join b92.down b93.down) (join b94.down b95.down))))) (join (join (join (join (join b96.down b97.down) (join b98.down b99.down)) (join (join b100.down b101.down) (join b102.down b103.down))) (join (join (join b104.down b105.down) (join b106.down b107.down)) (join (join b108.down b109.down) (join b110.down b111.down)))) (join (join (join (join b112.down b113.down) (join b114.down b115.down)) (join (join b116.down b117.down) (join b118.down b119.down))) (join (join (join b120.down b121.down) (join b122.down b123.down)) (join (join b124.down b125.down) (join b126.down b127.down))))))) (join (join (join (join (join (join (join b128.down b129.down) (join b130.down b131.down)) (join (join b132.down b133.down) (join b134.down b135.down))) (join (join (join b136.down b137.down) (join b138.down b139.down)) (join (join b140.down b141.down) (join b142.down b143.down)))) (join (join (join (join b144.down b145.down) (join b146.down b147.down)) (join (join b148.down b149.down) (join b150.down b151.down))) (join (join (join b152.down b153.down) (join b154.down b155.down)) (join (join b156.down b157.down) (join b158.down b159.down))))) (join (join (join (join (join b160.down b161.down) (join b162.down b163.down)) (join (join b164.down b165.down) (join b166.down b167.down))) (join (join (join b168.down b169.down) (join b170.down b171.down)) (join (join b172.down b173.down) (join b174.down b175.down)))) (join (join (join (join b176.down b177.down) (join b178.down b179.down)) (join (join b180.down b181.down) (join b182.down b183.down))) (join (join (join b184.down b185.down) (join b186.down b187.down)) (join (join b188.down b189.down) (join b190.down b191.down)))))) (join (join (join (join (join (join b192.down b193.down) (join b194.down b195.down)) (join (join b196.down b197.down) (join b198.down b199.down))) (join (join (join b200.down b201.down) (join b202.down b203.down)) (join (join b204.down b205.down) (join b206.down b207.down)))) (join (join (join (join b208.down b209.down) (join b210.down b211.down)) (join (join b212.down b213.down) (join b214.down b215.down))) (join (join (join b216.down b217.down) (join b218.down b219.down)) (join (join b220.down b221.down) (join b222.down b223.down))))) (join (join (join (join (join b224.down b225.down) (join b226.down b227.down)) (join (join b228.down b229.down) (join b230.down b231.down))) (join (join (join b232.down b233.down) (join b234.down b235.down)) (join (join b236.down b237.down) (join b238.down b239.down)))) (join (join (join (join b240.down b241.down) (join b242.down b243.down)) (join (join b244.down b245.down) (join b246.down b247.down))) (join (join (join b248.down b249.down) (join b250.down b251.down)) (join (join b252.down b253.down) (join b254.down b255.down)))))))) (join (join (join (join (join (join (join (join b256.down b257.down) (join b258.down b259.down)) (join (join b260.down b261.down) (join b262.down b263.down))) (join (join (join b264.down b265.down) (join b266.down b267.down)) (join (join b268.down b269.down) (join b270.down b271.down)))) (join (join (join (join b272.down b273.down) (join b274.down b275.down)) (join (join b276.down b277.down) (join b278.down b279.down))) (join (join (join b280.down b281.down) (join b282.down b283.down)) (join (join b284.down b285.down) (join b286.down b287.down))))) (join (join (join (join (join b288.down b289.down) (join b290.down b291.down)) (join (join b292.down b293.down) (join b294.down b295.down))) (join (join (join b296.down b297.down) (join b298.down b299.down)) (join (join b300.down b301.down) (join b302.down b303.down)))) (join (join (join (join b304.down b305.down) (join b306.down b307.down)) (join (join b308.down b309.down) (join b310.down b311.down))) (join (join (join b312.down b313.down) (join b314.down b315.down)) (join (join b316.down b317.down) (join b318.down b319.down)))))) (join (join (join (join (join (join b320.down b321.down) (join b322.down b323.down)) (join (join b324.down b325.down) (join b326.down b327.down))) (join (join (join b328.down b329.down) (join b330.down b331.down)) (join (join b332.down b333.down) (join b334.down b335.down)))) (join (join (join (join b336.down b337.down) (join b338.down b339.down)) (join (join b340.down b341.down) (join b342.down b343.down))) (join (join (join b344.down b345.down) (join b346.down b347.down)) (join (join b348.down b349.down) (join b350.down b351.down))))) (join (join (join (join (join b352.down b353.down) (join b354.down b355.down)) (join (join b356.down b357.down) (join b358.down b359.down))) (join (join (join b360.down b361.down) (join b362.down b363.down)) (join (join b364.down b365.down) (join b366.down b367.down)))) (join (join (join (join b368.down b369.down) (join b370.down b371.down)) (join (join b372.down b373.down) (join b374.down b375.down))) (join (join (join b376.down b377.down) (join b378.down b379.down)) (join (join b380.down b381.down) (join b382.down b383.down))))))) (join (join (join (join (join (join (join b384.down b385.down) (join b386.down b387.down)) (join (join b388.down b389.down) (join b390.down b391.down))) (join (join (join b392.down b393.down) (join b394.down b395.down)) (join (join b396.down b397.down) (join b398.down b399.down)))) (join (join (join (join b400.down b401.down) (join b402.down b403.down)) (join (join b404.down b405.down) (join b406.down b407.down))) (join (join (join b408.down b409.down) (join b410.down b411.down)) (join (join b412.down b413.down) (join b414.down b415.down))))) (join (join (join (join (join b416.down b417.down) (join b418.down b419.down)) (join (join b420.down b421.down) (join b422.down b423.down))) (join (join (join b424.down b425.down) (join b426.down b427.down)) (join (join b428.down b429.down) (join b430.down b431.down)))) (join (join (join (join b432.down b433.down) (join b434.down b435.down)) (join (join b436.down b437.down) (join b438.down b439.down))) (join (join (join b440.down b441.down) (join b442.down b443.down)) (join (join b444.down b445.down) (join b446.down b447.down)))))) (join (join (join (join (join (join b448.down b449.down) (join b450.down b451.down)) (join (join b452.down b453.down) (join b454.down b455.down))) (join (join (join b456.down b457.down) (join b458.down b459.down)) (join (join b460.down b461.down) (join b462.down b463.down)))) (join (join (join (join b464.down b465.down) (join b466.down b467.down)) (join (join b468.down b469.down) (join b470.down b471.down))) (join (join (join b472.down b473.down) (join b474.down b475.down)) (join (join b476.down b477.down) (join b478.down b479.down))))) (join (join (join (join (join b480.down b481.down) (join b482.down b483.down)) (join (join b484.down b485.down) (join b486.down b487.down))) (join (join (join b488.down b489.down) (join b490.down b491.down)) (join (join b492.down b493.down) (join b494.down b495.down)))) (join (join (join (join b496.down b497.down) (join b498.down b499.down)) (join (join b500.down b501.down) (join b502.down b503.down))) (join (join (join b504.down b505.down) (join b506.down b507.down)) (join (join b508.down b509.down) (join b510.down b511.down))))))))) (join (join (join (join (join (join (join b512.down b513.down) (join b514.down b515.down)) (join (join b516.down b517.down) (join b518.down b519.down))) (join (join (join b520.down b521.down) (join b522.down b523.down)) (join (join b524.down b525.down) (join b526.down b527.down)))) (join (join (join (join b528.down b529.down) (join b530.down b531.down)) (join (join b532.down b533.down) (join b534.down b535.down))) (join (join (join b536.down b537.down) (join b538.down b539.down)) (join (join b540.down b541.down) (join b542.down b543.down))))) (join (join (join (join (join b544.down b545.down) (join b546.down b547.down)) (join (join b548.down b549.down) (join b550.down b551.down))) (join (join (join b552.down b553.down) (join b554.down b555.down)) (join (join b556.down b557.down) (join b558.down b559.down)))) (join (join (join (join b560.down b561.down) (join b562.down b563.down)) (join (join b564.down b565.down) (join b566.down b567.down))) (join (join (join b568.down b569.down) (join b570.down b571.down)) (join (join b572.down b573.down) (join b574.down b575.down)))))) (join (join (join (join (join b576.down b577.down) (join b578.down b579.down)) (join (join b580.down b581.down) (join b582.down b583.down))) (join (join (join b584.down b585.down) (join b586.down b587.down)) (join (join b588.down b589.down) (join b590.down b591.down)))) (join (join (join b592.down b593.down) (join b594.down b595.down)) (join b596.down b597.down)))))
theorem medium_box {p : ℕ} [Fact p.Prime] (hl : 1301≤p) (hh : p<30001)
    (z : ZMod p) (hz : z ≠ 0) :
    ∃ u v : ℕ, 0<u ∧ u<v ∧ v≤p/9 ∧ (u : ZMod p)^2+(u : ZMod p)*v+(v : ZMod p)^2=z := by
  have hp : 0<z.val := Nat.pos_of_ne_zero (fun e => hz ((ZMod.val_eq_zero z).mp e))
  obtain ⟨u,v,hu,huv,hv,e⟩ := medium_range p hl hh Fact.out z.val hp z.val_lt
  refine ⟨u,v,hu,huv,hv,?_⟩
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, pow_two] using
    congrArg (fun n : ℕ => (n : ZMod p)) e

end A356976Medium
end


section
namespace CubicShortGap

def cubic (x : ℕ) : ℕ := x ^ 3 + 3 * x

def ValidRow (q s j x : ℕ) : Prop :=
  0 < j ∧ 900 * j ≤ 91 * q ∧ 0 < x ∧ x ≤ q ∧
  cubic x % q = cubic (x + s * j) % q

instance (q s j x : ℕ) : Decidable (ValidRow q s j x) := by
  unfold ValidRow
  infer_instance

def ShortGap (q : ℕ) : Prop :=
  ∀ s < q, s.Coprime q → ∃ j x, ValidRow q s j x

theorem cubic_congr {d a b : ℕ} (h : a ≡ b [MOD d]) :
    cubic a ≡ cubic b [MOD d] :=
  (h.pow 3).add (h.mul_left 3)

/-- A finite local certificate forces a genuine collision at every
    sufficiently large coprime cofactor, in the interval used by A356976. -/
theorem shortGap_collision {q c n : ℕ} (hq : 0 < q) (hc : 100 ≤ c)
    (hcop : c.Coprime q) (hsize : c * q < 9 * n) (hgap : ShortGap q) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x ^ 3 + 3 * x) % (c * q) = (y ^ 3 + 3 * y) % (c * q) := by
  have hrem : (c % q).Coprime q := by
    change (c % q).gcd q = 1
    rw [← Nat.gcd_rec q c, Nat.gcd_comm]
    exact hcop
  obtain ⟨j, x, hj, hbudget, hx, hxq, hlocal⟩ :=
    hgap (c % q) (Nat.mod_lt c hq) hrem
  have hdiff : 0 < c * j := Nat.mul_pos (by omega) hj
  refine ⟨x, x + c * j, hx, by omega, ?_, ?_⟩
  · have h₁ := Nat.mul_le_mul_left c hbudget
    have h₂ := Nat.mul_le_mul_right q hc
    nlinarith only [h₁, h₂, hxq, hsize]
  · apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · apply cubic_congr
      exact Nat.left_modEq_add_iff.mpr (dvd_mul_right c j)
    · have source : cubic x ≡ cubic (x + c % q * j) [MOD q] := hlocal
      exact source.trans <| cubic_congr <| ((Nat.mod_modEq c q).mul_right j).add_left x

end CubicShortGap

namespace CubicShortGap

private def offsetValid (q d x : ℕ) : Prop :=
  0 < x ∧ x ≤ q ∧ cubic x % q = cubic (x+d) % q

private instance (q d x : ℕ) : Decidable (offsetValid q d x) := by
  unfold offsetValid
  infer_instance

private def offsetsValid (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, bits =>
    decide (offsetValid q (bits%4096) (bits/4096%4096)) &&
      offsetsValid q k (bits/16777216)

private def shortMultiple (q s inverse d : ℕ) : Bool :=
  let j := inverse*d % q
  decide (0 < j ∧ 900*j ≤ 91*q ∧ s*j % q = d % q)

private def offsetHit (q s inverse : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, bits =>
    shortMultiple q s inverse (bits%4096) ||
      offsetHit q s inverse k (bits/16777216)

private theorem offsetHit_sound {q s inv : ℕ} (k : ℕ) {bits : ℕ}
    (hv : offsetsValid q k bits = true) (hw : offsetHit q s inv k bits = true) :
    ∃ j x, ValidRow q s j x := by
  induction k generalizing bits with
  | zero => simp [offsetHit] at hw
  | succ k ih =>
    simp only [offsetsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [offsetHit, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · simp only [shortMultiple, decide_eq_true_eq] at hw
      obtain ⟨hx,hxq,heq⟩ := hv.1
      obtain ⟨hj,hcap,hd⟩ := hw
      refine ⟨_,_,hj,hcap,hx,hxq,?_⟩
      exact (show cubic _ ≡ cubic _ [MOD q] from heq).trans
        (cubic_congr <| Nat.ModEq.add_left _ (show _ ≡ _ [MOD q] from hd.symm))
    · exact ih hv.2 hw

private def allHit (q k bits s : ℕ) : ℕ → Bool
  | 0 => decide (s = q)
  | n+1 =>
    (if s.Coprime q then
      offsetHit q s ((s.gcdA q % (q:ℤ)).toNat) k bits
     else true) && allHit q k bits (s+1) n

private theorem allHit_sound {q k bits : ℕ} (n : ℕ) {s a : ℕ}
    (h : allHit q k bits a n = true) (ha : a ≤ s) (hs : s < q) (hc : s.Coprime q) :
    offsetHit q s ((s.gcdA q % (q:ℤ)).toNat) k bits = true := by
  induction n generalizing a with
  | zero =>
    simp only [allHit, decide_eq_true_eq] at h
    omega
  | succ n ih =>
    simp only [allHit, Bool.and_eq_true] at h
    by_cases he : s=a
    · subst a
      simpa [hc] using h.1
    · exact ih h.2 (by omega)

theorem local_cover {q : ℕ} (k bits : ℕ)
    (h : (offsetsValid q k bits && allHit q k bits 0 q) = true) : ShortGap q := by
  intro s hs hc
  simp only [Bool.and_eq_true] at h
  exact offsetHit_sound k h.1 (allHit_sound q h.2 (Nat.zero_le _) hs hc)

end CubicShortGap

namespace CubicShortGap

private theorem shiftGap {q u v s k l : ℕ} (hv : v ≤ q) (hkl : k < l)
    (h : u+s*k ≡ v+s*l [MOD q]) : u+q-v ≡ s*(l-k) [MOD q] := by
  have hu : u ≡ v+s*(l-k) [MOD q] := by
    apply Nat.ModEq.add_right_cancel' (s*k)
    have eq : (v+s*(l-k))+s*k=v+s*l := by
      calc _ = v+s*((l-k)+k) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hkl.le]
    rwa [eq]
  apply Nat.ModEq.add_right_cancel' v
  rw [Nat.sub_add_cancel (show v ≤ u+q by omega), Nat.add_comm (s*(l-k)) v]
  exact (show u+q ≡ u [MOD q] by simp [Nat.ModEq]).trans hu

/-- Ten marked residues with feasible pairwise gaps supply a short feasible
multiple of *every* residue s, by applying pigeonhole to (i,k) ↦ aᵢ+s k. -/
theorem ten_marks {q : ℕ} (hq : 0 < q) (a : Fin 10 → ℕ)
    (hr : ∀ i, a i < q) (hinj : Function.Injective a)
    (pairs : ∀ i j, ∃ x : ℕ, 0 < x ∧ x ≤ q ∧ cubic x ≡ cubic (x+(a i+q-a j)) [MOD q]) :
    ∀ s : ℕ, ∃ j x, ValidRow q s j x := by
  intro s
  let f : Fin 10 × Fin (q/10+1) → Fin q := fun z => ⟨(a z.1+s*z.2.val)%q, Nat.mod_lt _ hq⟩
  have hc : Fintype.card (Fin q) < Fintype.card (Fin 10 × Fin (q/10+1)) := by simp; omega
  obtain ⟨⟨i,k⟩,⟨j,l⟩,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hmod : a i+s*k.val ≡ a j+s*l.val [MOD q] := congrArg Fin.val heq
  have hkl : k.val ≠ l.val := by
    intro h
    rw [h] at hmod
    have hab := Nat.ModEq.add_right_cancel' (s*l.val) hmod
    have hij := hinj (hab.eq_of_lt_of_lt (hr i) (hr j))
    exact hne (Prod.ext hij (Fin.ext h))
  have go (i j : Fin 10) (k l : Fin (q/10+1)) (hkl : k.val < l.val)
      (hc : a i + s*k.val ≡ a j+s*l.val [MOD q]) : ∃ d x, ValidRow q s d x := by
    obtain ⟨x,hx,hxq,hit⟩ := pairs i j
    have sg := shiftGap (hr j).le hkl hc
    have hsmall := l.isLt
    exact ⟨l.val-k.val,x,by omega,by omega,hx,hxq,hit.trans (cubic_congr <| sg.add_left x)⟩
  rcases lt_or_gt_of_ne hkl with h | h
  · exact go i j k l h hmod
  · exact go j i l k h hmod.symm

private def field (n i : ℕ) : ℕ := n / 4096^i % 4096
private def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

private theorem scan_sound {f : ℕ → Bool} {n i : ℕ} (h : scan f n=true)
    (hi : i< n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at h
    by_cases he : i=n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

private def pairCheck (q marks roots i j : ℕ) : Bool :=
  let mi := field marks i
  let mj := field marks j
  let u := max i j
  let v := min i j
  let x := if i=j then 1 else (field roots (u*(u-1)/2+v)+mj+q-1)%q+1
  decide (mi < q ∧ (mi=mj → i=j) ∧ 0 < x ∧ x ≤ q ∧
    cubic x % q = cubic (x+(mi+q-mj)) % q)

def tenCheck (q marks roots : ℕ) : Bool :=
  scan (fun i => scan (pairCheck q marks roots i) 10) 10

theorem certified_ten_marks {q : ℕ} (marks roots : ℕ) (hq : 0 < q)
    (hc : tenCheck q marks roots = true) : ShortGap q := by
  have hf (i j : Fin 10) : pairCheck q marks roots i.val j.val = true := by
    have ho := @scan_sound (fun t => scan (pairCheck q marks roots t) 10) 10 i.val hc i.isLt
    exact @scan_sound (pairCheck q marks roots i.val) 10 j.val ho j.isLt
  intro s _ _
  apply ten_marks hq (fun i => field marks i.val) ?_ ?_ ?_ s
  · intro i
    have h := hf i i
    simp only [pairCheck,decide_eq_true_eq] at h
    exact h.1
  · intro i j hij
    have h := hf i j
    simp only [pairCheck,decide_eq_true_eq] at h
    exact Fin.ext (h.2.1 hij)
  · intro i j
    have h := hf i j
    simp only [pairCheck,decide_eq_true_eq] at h
    exact ⟨_,h.2.2⟩

end CubicShortGap

namespace CubicSmallModuli

def Collision (m n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
    (x^3+3*x) % m = (y^3+3*y) % m

end CubicSmallModuli

namespace CubicSmallModuli

def level (m : ℕ) : ℕ := if 177147 ≤ m then 11 else if 59049 ≤ m then 10 else if 19683 ≤ m then 9 else if 6561 ≤ m then 8 else if 2187 ≤ m then 7 else if 729 ≤ m then 6 else if 243 ≤ m then 5 else if 81 ≤ m then 4 else if 27 ≤ m then 3 else if 9 ≤ m then 2 else if 3 ≤ m then 1 else 0

def endpoint (m : ℕ) : ℕ := max 15 (3^(level m)/3 + 1)

private theorem level_le {m : ℕ} (hm : 0 < m) : 3^(level m) ≤ m := by
  unfold level
  split_ifs <;> norm_num1 <;> omega

theorem endpoint_le {m n q : ℕ} (hm : 0 < m) (hn : 15 ≤ n)
    (hq : IsLeast {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n ≤ v} q) (hlt : m < q) :
    endpoint m ≤ n := by
  have hl := level_le hm
  have hltp : 3^(level m) < 3*n := by
    by_contra h
    have hc : 3*n ≤ 3^(level m) := by omega
    have hd := hq.2 (show 3^(level m) ∈ {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n ≤ v} from ⟨⟨_,rfl⟩,hc⟩)
    omega
  unfold endpoint
  omega

theorem small_modulus_lt_nine {m n q : ℕ} (hn : 15 ≤ n)
    (hq : IsLeast {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n ≤ v} q) (hlt : m < q) :
    m < 9*n := by
  obtain ⟨⟨j,hj⟩,hqn⟩ := hq.1
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    have hpos : 0 < 3^j := Nat.pow_pos (by decide)
    have hb : 3^j < 3*n := by
      by_contra h
      have hd := hq.2 (show 3^j ∈ {v : ℕ | (∃ k : ℕ, v=3^k) ∧ 3*n ≤ v} from ⟨⟨j,rfl⟩,by omega⟩)
      rw [hj,pow_succ] at hd
      omega
    rw [hj,pow_succ] at hlt
    omega

def floorGap (q : ℕ) := 91*q/900

def handlesSmall (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c < 100 → c.Coprime b →
    b+c*floorGap b ≤ endpoint (c*b) ∨ Collision (c*b) (endpoint (c*b))

private def cofactorLoop (q base c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => decide (c = 100)
  | count+1,bits =>
    if c.Coprime q ∧ endpoint (c*q) < q+c*floorGap q then
      let x := bits%base
      let y := bits/base%base
      let m := c*q
      decide (1 ≤ x ∧ x < y ∧ y ≤ endpoint m ∧
        (x^3+3*x)%m = (y^3+3*y)%m) &&
        cofactorLoop q base (c+1) count (bits/(base*base))
    else cofactorLoop q base (c+1) count bits

private theorem recognized {q base c : ℕ} (count : ℕ) {lo bits : ℕ}
    (h : cofactorLoop q base lo count bits = true) (hl : lo ≤ c) (hc : c < 100) (hcop : c.Coprime q) :
    q+c*floorGap q ≤ endpoint (c*q) ∨ Collision (c*q) (endpoint (c*q)) := by
  induction count generalizing lo bits with
  | zero => simp only [cofactorLoop,decide_eq_true_eq] at h; omega
  | succ count ih =>
    by_cases action : lo.Coprime q ∧ endpoint (lo*q) < q+lo*floorGap q
    · simp only [cofactorLoop, if_pos action, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases he : c=lo
      · subst lo; exact Or.inr ⟨_,_,h.1⟩
      · exact ih h.2 (by omega)
    · simp only [cofactorLoop, if_neg action] at h
      by_cases he : c=lo
      · subst lo
        exact Or.inl (by by_contra! hn; exact action ⟨hcop,hn⟩)
      · exact ih h (by omega)

theorem all_cofactors {q : ℕ} (base bits : ℕ) (hc : cofactorLoop q base 1 99 bits=true) :
    handlesSmall q := by
  intro c hl hh hcop
  exact recognized 99 hc hl hh hcop

end CubicSmallModuli

namespace CubicShortGap.CertifiedMixedComponents

private structure Certificate where
  count : ℕ
  first : ℕ
  second : ℕ
  base : ℕ
  small : ℕ

private def valid (q : ℕ) (r : Certificate) : Bool :=
  (if r.count=0 then decide (0< q) && tenCheck q r.first r.second
   else offsetsValid q r.count r.first && allHit q r.count r.first 0 q) &&
    CubicSmallModuli.cofactorLoop q r.base 1 99 r.small

private def Good (q : ℕ) := ShortGap q ∧ CubicSmallModuli.handlesSmall q

private theorem valid_sound {q : ℕ} {r : Certificate} (h : valid q r=true) : Good q := by
  unfold valid at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_,CubicSmallModuli.all_cofactors r.base r.small h.2⟩
  by_cases hz : r.count=0
  · have hh := h.1
    simp only [if_pos hz,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact certified_ten_marks _ _ hh.1 hh.2
  · have hh := h.1
    rw [if_neg hz] at hh
    exact local_cover _ _ hh

private def batch : List ℕ → List Certificate → Bool
  | [], [] => true
  | q::qs, r::rs => valid q r && batch qs rs
  | _,_ => false

private theorem batch_sound {qs : List ℕ} (rs : List Certificate) (h : batch qs rs=true) :
    ∀ q∈qs, Good q := by
  induction qs generalizing rs with
  | nil => simp
  | cons a as ih =>
    cases rs with
    | nil => simp [batch] at h
    | cons r rs =>
      simp only [batch,Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact valid_sound h.1
      · exact ih _ h.2 q hq

private theorem bundled {qs : List ℕ} (r : {rs : List Certificate // batch qs rs=true}) : ∀ q∈qs, Good q :=
  batch_sound r.val r.property

private theorem joinGood {a b : List ℕ} (ha : ∀ q∈a, Good q) (hb : ∀ q∈b, Good q) :
    ∀ q∈a++b, Good q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact ha q h
  · exact hb q h



set_option maxRecDepth 16000 in
private def g0 : {ds : List Certificate // batch [16,20,22,25,28,31,32,38] ds=true} :=
  ⟨[
    ⟨8,0x300900c00700100b00c00500700d00400300500f004001,0,16,0x93d7937431⟩,
    ⟨6,0xd00b00400900401300300100700e001006,0,32,0xa14c23858738483⟩,
    ⟨10,0xd00c00300a00d00f006007006012002004006013003003003015002001,0,32,0x8b4c3494c230c62⟩,
    ⟨0,0x101000600b01500500a00f014000,0xb01501000600600101501000b01501000600600101501000b01000600600101501000b00600600101501000b00600101501000b01100c00700200c007002007002002,64,0x9072c22c71c22c22032c21c21c2⟩,
    ⟨0,0x1301a01000900201701500e007000,0xa01500000e00700e01501700901500700000e00e01000200701401b00d00c01300000e01b00601501301a00700600e00001a00500c01500700500f016008016001001,16,0xc7c975⟩,
    ⟨14,0x101001100f01f01401400b00d01300100c01401600b00900401501900a00201701900800401d002002,0,32,0x3228b724887bb6872468621685a120882⟩,
    ⟨10,0x701d00400300301e00100201301900c00701101b00c00500501f004001,0,32,0x2e55a6a43958139061⟩,
    ⟨14,0x1401a00800c00f01b00400b01401c00a00a01302200f00400a02400800200a01d00100900801f001007,0,32,0x24b9264950501⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g1 : {ds : List Certificate // batch [40,41,44,46,49,52,53,55] ds=true} :=
  ⟨[
    ⟨0,0x600100a01402300501e00f019000,0x601f01500600600b00600600100b00b00602400b01a01000b01501100200b01a01a00101000700b02001000102401101a01000101601a01000702501600101000c00b,64,0x9c42444cd3011c1103⟩,
    ⟨16,0x701801f01100702500300400301c01f00d01102000800900f01f00500a01002100800801502300f006011028010001,0,128,0x21183e0d917607c7853e1ca85345088820207850e0c8880e0c383⟩,
    ⟨0,0x2400e01202801d00700b021016000,0x1f02b00a02001502402401900e02001502b00a00e00e02400300501b02600602701c01101000501101c02700602600601102701c02701c00601100c02200101700c001,32,0x285814c2414c2⟩,
    ⟨0,0x1002701a00300d02401f008017000,0x802400d02901201f00802200b02400d02901201f00802200b02c00301a01502c01f00800301a01502c01f00800b010027027010010027027010027027010027010001,32,0x807b0c18c15a0c1⟩,
    ⟨14,0x701a02101701501e00201301e02100e01003102502500c00e02800500901a02c01500500902f007002,0,64,0x847682785542385247385247247⟩,
    ⟨0,0x2e00700e00101b02802700d01a000,0x2e00c00602601301a00602000d02d00603301901300002d00d01a01a00d02d00602001301a02702002d00601300d01300602d02002001302d00602800100101b01b001,32,0xf8e0569e0569ca3⟩,
    ⟨18,0xa01d02701800902102a01402002901400c01402200101300402302701201802a00d00b01802d01000800902e00200701003200d003,0,128,0x21184e11014405080d3034c0d1410a01120850420345041208482⟩,
    ⟨18,0x2701d00d01a02402401101301c02900e00e00603300200401c01e00301901102800200f01802200301500d02d00300a009036008001,0,64,0x7d08977525054423014c9442182442182182⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g2 : {ds : List Certificate // batch [56,58,61,64,65,67,68,71] ds=true} :=
  ⟨[
    ⟨0,0x1702502302a01503100e00701c000,0x1401a01502800c03601302800501a01a00500c02f03602800703202400800103200100103202b02b03201d00100800f03200800f02b03202b02401601d00101d01d001,32,0x99e6749589624e5⟩,
    ⟨0,0x2e01101703400602302800b01d000,0x2a02b00e00201f01403101f00202b00e00201f01403101f00200703601902500802500803601902500802500801802000301f00202000301f002030025008025008001,16,0xe682c5e98282⟩,
    ⟨18,0x302002301d01702900301401303b01100202702100b01c00102c02d01101903501100801903701300602203601b00701d03c01c001,0,128,0x98f931a909c991808cc912e0cc931e04781324cb831e04c931e04781⟩,
    ⟨14,0xc02503101b01103b00c00501c02f00b01101f03501400b00503f00400101302e00101201103200300e,0,32,0xda7f488d8388e2c60ca4⟩,
    ⟨12,0x302902c01801a02e00701301d03601200b01303b00d00602103301300e007040006001,0,64,0x7d0853a9f7524834cd6874834cd4831c61c6⟩,
    ⟨18,0x2d02701101c02103401200f01903600c00d01103700500c02103201001100803303b01001e03e01900502303a01a009012041010002,0,64,0xcf1b0d85268634a44578c34a68644534a34a34a⟩,
    ⟨0,0xb03e039017006028022033011000,0x1102003104202002d01c03e01c00f03104203102d02d03e00b02e03f02702701603802700501d00501603800501d02701601600502703803800501203e00103400100b,64,0xe232c540c2442c5141⟩,
    ⟨18,0x1f03a01200d01c03b01000c02104401e00300303703a01000a04000300701604301200402403d01a00a01f03e01600901c04601b001,0,64,0x7d6fe97106477d28486d06476472836476d0592647283283⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g3 : {ds : List Certificate // batch [73,74,76,77,79,83,85,86] ds=true} :=
  ⟨[
    ⟨16,0x2802a00901f02303601001302303c01600d02704202000701604301000601204400d00502803901801000e04700c002,0,128,0x5289190969d1962434b10364c70c2c4090d3024b101c3070c⟩,
    ⟨0,0x2a00501503a03d018028003025000,0x4604502002600102f00a03501004502002600102f00a03501001101703c03b01603501001703c03b01603501003303200d03901403200d03901404802c00702c007001,64,0xac6ad96d1287550349287287⟩,
    ⟨0,0x1e03103b002015028026039013000,0x2301204b04b02502a01703d01701204b03803802a01700400400603802502e02e04100803f02502e01b04101b02c02e01b00800804101b04100801b03a00103a008001,64,0x7549114c42014c44c4201⟩,
    ⟨0,0x404a02c01e02503303f046007000,0x1f04404b03603604b03603604403d03d04b03d03d04b03d03d03d04401c01c02301c00e02a01c01c02a01c01c03602a01501502301c01500701c00904801c01500201c,64,0xbc234670ea543822453824c9245382245245⟩,
    ⟨18,0x603f04501000e02803602700404104500e00b02b03602401002c03c02303203801b01702f04002000f02b04702300801504e014001,0,64,0x9944036c2ac138b554ac138b6c240338b184184⟩,
    ⟨18,0x1204500400e02e04301e01001404800900b03603101402202404601700d00b03a04501902404701800c00202e030025018052017001,0,64,0x917c217c1787509d892c34847c14842c37c12c32c3⟩,
    ⟨16,0x2d02d00502800905000400502b02e00402702603800901d01604a00b00b00c04f00600601604000101501005100c004,0,32,0x3b781acbb0524831864918649124⟩,
    ⟨0,0x4501a01704200102c02e00302b000,0x3d05002501403f04401904901e05002501403f04401904901e01501b04603000504701c01b04603000504701c02b03d01203200703d01203200705403c01103c011001,64,0x7088cf697506446511207⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g4 : {ds : List Certificate // batch [88,89,91,92,94,95,97,101] ds=true} :=
  ⟨[
    ⟨0,0x5102504201604d00b02c037021000,0x3402302301800201802e03902304f04f00d00204f02e04404404301700102d02204300101704e02d02d04300104e03802203800c03802203800102d03800103800c00c,64,0x7dba54245301505245⟩,
    ⟨20,0x504504a01400a05400500501e05101600803d03501902402204c01500d01405501000402505201e00701805301200602904f01f00a027058026001,0,128,0x138c3c58a10bc28f91320cf9130485052840c121414505⟩,
    ⟨14,0x1404d00600e01303504802603a04202101902f04301701801005000500b02a036005025017059015002,0,64,0x4c74c7e933468536874c74c74c76874054c7346346⟩,
    ⟨0,0x4005700804d01f03602e017045000,0x1501502c01504304b01d03401d01502c05a05a00600603401d01004d02705505502701003e02703e01002701003603e05503e01003e055027027046027001018001010,64,0xd68a074cf7052c42042c8204⟩,
    ⟨0,0x3700802705601e04d02f045016000,0x5705b02c05a02b03003600700105b02c05a02b03003600700100905102203803d00e00905102203803d00e00901203501a04900603501a049006033004001049004004,64,0xd0679594968474f6913c3185⟩,
    ⟨14,0x3003700802802f03b00b02401d04a00801500403103502e02205401700b02603d00402201705b013004,0,64,0x8848977484897125424894c4489489489⟩,
    ⟨22,0x703803f02906104704701a01b04d00701403504201601f03404901c01803a03f01802202305201400f01c05601100b01805800f00902a05a02300701005f00e002,0,64,0x7115c26c7bc95c2d1c40e5c26c760f5c240e40e⟩,
    ⟨18,0x2a05c02100903f03e01802702a05501a01002b04d01301804004502002001505600600f00d05a00200b02105e01a00702b061027004,0,64,0xd47aa1aa19d3f57546a47a9a54685a5465465d1546342342⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g5 : {ds : List Certificate // batch [103,104,107,109,113,115,116,118] ds=true} :=
  ⟨[
    ⟨20,0x3204300e02402d05001601702805401501303205c02700b02a06502800206705d05d00a02d05e02400903605f02e00800f060008007013066012001,0,64,0xa95a95cefa15a95b56b64a953c8a954d23c8a953c83c8⟩,
    ⟨0,0x3301901a04004105b04e03400d000,0x5006202902e03b02104806201406204305501402e03b06201403b04204201b03504200103b01402103b00702e00e01b01b05c01b00100105c00103500e00102800104f,64,0x4c74c76c1ac44cd4c74cd347143⟩,
    ⟨20,0x4304501d02600404804c02300205105301a01d05900b01201b05400401700e04e05c01d00105b05c01001206100800a00e05e00100d03206802f003,0,128,0xb028674c90867568d6235b1532409082c08c901c04701⟩,
    ⟨16,0x4105302701a01f06a01c00300105205301b01905500101802b06302100a02805c01701103806603100700d06b00b002,0,128,0x6213e0fa33b8b82a4591f26293853205884505dc042628a911a2c98a1a2c68b⟩,
    ⟨18,0x2e06902600800b06c00600500f04405302d00b05506001c03806602d00b01006500400c02f04300102e02e06001d01102c06e029003,0,128,0x84c3eb85c748045c7509b4c752855270804201058620108041618586⟩,
    ⟨0,0x3b03604a04004500506906e064000,0x3e03903903e03903903903e03e03104303e03103e04303e03e03902f02a03903903102f03403903903404303402f03e03403e02f00b00b03100100b010010015006010,64,0x884f4c8844014066cba1e888401401204401181181⟩,
    ⟨0,0x6802e05703a02806204500b01d000,0x4703c05904e03106b01401f00205903c06b01404e03100201f00100802504205f05800105f00804202501e00101303003005f04206a06a05f02506a02500800800803b,64,0xac96d58c94c85d4305⟩,
    ⟨0,0x5c02101a05502606103b015050000,0x5606f03406302803e06f03400306f03406302803e06f03400302206a02f05f06f03402406a02f05f06f03402401605d06402902205d06402902200d04800102700d00d,64,0x50388d6934023c634c⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g6 : {ds : List Certificate // batch [119,121,125,127,128,131,133,136] ds=true} :=
  ⟨[
    ⟨18,0x1c06000501701506b00900c02705b00b01c05603d01c03a00905005902701a07201500501706c00c00b02305900501e01007300c004,0,256,0x400848098728342d1509210c1601342d1509170c1509100c100c1509100c100c⟩,
    ⟨16,0x1c03f05b03a00804304b03600304104403802406200d01702a06a01b00f02f07102700801007200900703a078039001,0,128,0x2232a6b9d06721888e4e8d20d4c2080938094942239308202488e2024809⟩,
    ⟨0,0x2d02802301e01901400f00a005000,0x5805c06b06c06b07107500700805d06107007107007607a00c06206607507607507b00206706b07a07b07a00306c07000200300207107500700807607a00c07b002003,128,0x401eba44808b8d18090073630703100c708100c403⟩,
    ⟨20,0x3506601c01903f05601602902e06d01c01204106e03001104b04f01b03001707a01200501807c01500300a07700200803507802e00701f07e01e001,0,128,0x823980e366698848212083054f9e2e48b921408c151408502⟩,
    ⟨18,0x3d07703400902707d02400303307902c00701107b00c00500c04505103b02c07502100b00406106501f00106b06c01503c07f03b001,0,64,0xf09d64adcb548d144c4c144c⟩,
    ⟨18,0xd07b00500804904800e03b03d07402e00f03305900902a03d05e01802505204f01e03404805b02002800f06307202002007e01b005,0,256,0x201b990633097e120d052c0e1e130f0223081e131606230816060d0523080d050d05⟩,
    ⟨0,0x4a06904305601500207405f072000,0x6004306008301101504304404404403102004605904b03801d04405905904604304b04b04603305904b03003800001302f01c00801302f01b01c02e02f02f028028015,64,0xc5c9497417097486877486d4542748542201748201201⟩,
    ⟨0,0x607d017033055066077011022000,0x1607601601602701601606b00507205a03802701607c02702705a03800501607c00500503403e01207807100102701207806701c01600b06700107808200506b00b001,64,0xad5757ac45cc2c52442c5141⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g7 : {ds : List Certificate // batch [137,139,143,145,148,149,151,152] ds=true} :=
  ⟨[
    ⟨20,0x1b07100301800105f06002a02d07b01f00e04208303c00603d06b01f01e03905500503404b07703901203d07902d01004007802f01100a088009001,0,128,0x8069b04541969f5004d833a1d506243d506360c90f1424509⟩,
    ⟨20,0x4706802402300107207301901707500101601a07600501502e07e02100d08b05505503601504b06004002408702000401008600b00501608a015001,0,128,0xc2765b47e0cb81b411f8334157217884b81202cd052e0480b202cd05202c80b⟩,
    ⟨0,0xc04d05c00104207604e03401a000,0x4408603808605206f08902e02e08608608601102e04802e02e04f04f03507b06107b07b04f01b04704707b07b06907b00607b00604706106100605d00200207701c002,128,0x3e41e31b6e8f901a18f903a48f90284ce922014f901a18686⟩,
    ⟨0,0x4501d08608b04002806e023069000,0x805100800304d02502003402503000807602502500204d07504e00d03406b02a00c04d05302500707006b02502007005202a00202502006e02507006b02502a00204d,128,0x98884956171c2589736549883654a0f2620d951c24709⟩,
    ⟨0,0x5f03a09104706c02204a02506f000,0x1103c06103c08605a00003501001706106108605a07f03502504e07307300a00a05402f02902907900a05405407307902f05402f07900a07902f02602600102604b001,64,0xd095077183c95503c9349⟩,
    ⟨20,0x4007001b02503a07601b01f05006902402c05d06d03502802d08201a01305407c03b01904308803600d01e08701000e04008f03a00602009401f001,0,256,0x401b9d084f31736a3503431c1e102d1a24211e10201f140224211e10201f140214021402⟩,
    ⟨22,0x1708b00b00c04709404400304d08f04500804405f00c03803707a01a01d00406006403705608204101500608308901405807103202602108500f012008095006002,0,128,0x17849a166235826337508e3372e2d90d508cb8b2e2d4232e2cb8b1018406⟩,
    ⟨0,0x7402800204e08505f039013072000,0x7109704b06708d00800804101b09704b05405401b04104101b04b06707a07a04104101b02e08d01b02e04101b03a06008602701406008603a01408603a01403a001001,128,0x21c1865209436047842610b932610589⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g8 : {ds : List Certificate // batch [157,161,163,167,169,172,173,179] ds=true} :=
  ⟨[
    ⟨0,0x3105008003200104f03308104e000,0x7804301007905401308009c01302a05307308f09a06009301409100506103105e03604d01209b00f04200108402508304c06304100003509007409008e01306204f026,128,0x2141666e09a76b4906749130324192944c0c90624189062418906⟩,
    ⟨0,0x3605706e08505206903b07308a000,0x7208805b06c09300907206c05b03501e08e08e06704b07207201e05007708e07203405b07703908e07205b01d03a03a05606c03f03a05603f055083056056019002002,64,0xf4ce93741f86a07e93a07a07a1ea072c4a072c4a072c42c4⟩,
    ⟨20,0x1805807004b05e06b02603807505c02e04701b0a001800305808303802002508400601f05306001004300607207803104609103401204f0a104d002,0,128,0x13898eee3a1704cd987684d984c7cc8a32293894c7cc8a3660c8a3228c8a⟩,
    ⟨20,0xc07207e03501809700801005c09204701504009302c01404c09403901301d09600c01102408400102300308308602403708201202500b0a600a001,0,128,0x2f377289b925071b9250719063020f0330212013c0cc083020f03162858a⟩,
    ⟨0,0x7506805b04e04103402701a00d000,0x4605306006d07a0870940a100505306006d07a0870940a100506006d07a0870940a100506d07a0870940a100507a0870940a10050870940a10050940a10050a1005005,64,0x9d4e6c745bd5485745752752745745b05745752548745485485⟩,
    ⟨0,0x9e06604800205808308102b056000,0x7106501106709203f09501403f07100408505a02e02e05900301106703c03f09509506a05502a03e03e06901305509409406901303e09406906908205702c082001001,64,0xd09cc7ffc9235115534c3511207⟩,
    ⟨18,0x1208809a02503509501d0180380a50300080570a104b00c00109909a01405e08d03e02000709109801c00a08909302404c0a9048004,0,128,0x2d2552222b024054885220f143c5080a46107072028f14461080a1c1c707⟩,
    ⟨20,0x3108400202f00207e08003506c08804102b06108d03b02604809f03401401c0a600f00d03009601301d03808200703106e06502004e0370b0034003,0,128,0x6ed1c0790de99178667916ed1aaa2c3161a383d61a5868b0c383d61a2c30b0c⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g9 : {ds : List Certificate // batch [181,184,185,187,188,191,193,197] ds=true} :=
  ⟨[
    ⟨0,0x6002f03003f00e03e0b406f06e000,0xaa0600b100405a05506008c02a09509202d0910910af06109609008a0070250600a309001608602a05105709008200c0a701c03709109b05201e07406a010056069016,128,0x528f4a3767a2b98adee1e528e2b9342cd0b3830e0c342cd0b203cd0b203c80f⟩,
    ⟨0,0x9908a0b000f05c02e045017073000,0x8b03c0aa08b08b0740a204607402f05d05d08b09a0a206200102505d08b07405d07400105d0460740a204605d08b0900100790010a70060460010a204602704601d001,128,0x1e8c8844f8b3e6c78c16108871e30584⟩,
    ⟨0,0x2309208203802809705a01006f000,0x9704c0a60a60a60650650a305904c0960a60370650af0a30a30380a60470660b00060060a60370b00b005000609209802905100702902905105106006f01505f015001,128,0x28af94d52957670e184a406892a412901a252901a24689⟩,
    ⟨0,0x920b407d02805b0b0066033088000,0x2b09402e06109405602308908903f00c09409408900103408906206200d00503806b00506209505a00503808d02f08d05a00500500508d00503805705702405708a002,128,0x20085e364be2c2cc8d2e30b8c3234b0b2e30c8d2c2cb0b⟩,
    ⟨0,0x3709501905e0480a607708d02f000,0x2801c08e0a907a07a03008e00101c05f01c04b07a03008e0300a70a401704607801a0780a701a04905f08e0010170750780490490460a701a04907801a04908e030001,64,0xd45905c25ad53c374f7433c3241⟩,
    ⟨20,0x200680880570380b502e00a07108903b0360560a904001600f09a0a90250440ae0330110480bb0440040190ba0140050500b80490070150bc012003,0,256,0x320c3c1e574557233c1e88173105191415120f073105151219140f0715120f070f07⟩,
    ⟨22,0x360ac0210150c10a90a90180520ab03c0160580bd05400404b0be0480030300a501401c0660b405900d0650af05301201a0b701000a05f0b104f0100110bf00f002,0,128,0xcb4efcfa4cd11c96b9c8e344111c223cd104470d10223d11c223c88f⟩,
    ⟨22,0x40a70ab01e0300ac0170190370b202401301f0bf0190060530b504301007a08703c03e05c09c03302900e09b0a902a0430b102f0140210af00b01605a0c4059001,0,128,0xa6bdba4dc05e0ffaad08b5674b043e6559d2c1159d3e64b042c10b04⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g10 : {ds : List Certificate // batch [199,203,209,211,215,221,223,227] ds=true} :=
  ⟨[
    ⟨0,0x9807104a0230c309c07504e027000,0x9b07f0a900f0350730ab0450450c20a600903605c09a00b06c02200603005d0830c103204902d0570840aa02107005407e0ab00a09707b0a500b0be0a200501e002045,128,0xf6ee327c0ceab848761842a2d1012a2d21d4404a8b14191011418506⟩,
    ⟨0,0xb40a806e0170a302f06903a091000,0x7007007002a09e06409303c0020700b60310310140b60b60250b603104e06b0b605f0250a50310c20b60b607c0af0750a404d01306404d04d04d01304d01304d013002,128,0x18acb2956174a4c70946386054638709181518e1814605⟩,
    ⟨0,0xc607a0bc04a0370a9085013072000,0xd06b06b00c07e08108109400f05806b06b0ca05b08100f08108909c09c08f0a20300a203d02a0a20300430a209c0a20a20b50430300430a20b50c0002002061074002,128,0x189e6a9b286365259e445d211445ca081e10d9428211171e10a081e10784⟩,
    ⟨0,0x7804207704007a0b20080430ba000,0x9c07606208d03e00c0b007d02a0b10c50600a50ae0ab0bb02200506f08e0cc00b08101107602209a0a60b90a002805a00202602603209102504602a03e0040a1025026,256,0x5e204512b4435b2f410b3b14260d1b1a16130c042a0716131b1a0c0416130c040c04⟩,
    ⟨0,0x8c00b09c0640460ba0aa029056000,0x4c04e0060a400605805800600604e00604e08705800208700609e09204809704109409409e07403003000600609e0970970940130300b108700602e0c10400c10c1001,128,0x8495987804df1556349834a6958d260d58d2218886⟩,
    ⟨20,0x6e0d106200c06e07c00d06106109d02104002e0b500602805b0a302103a03b0af00d02e0540b702e0260340d602d00705b0b002e02d02d0d7027006,0,128,0xb685a2d421ab3e56110865611a2d42195843a410862414905⟩,
    ⟨0,0x6a04f07b03904a06f06505908a000,0xac07d0d10c60a90ae08e0a600e0c10ab0c90c10950b60700900c50c00c107f0be0c60120ae0ba0d70d70d90390750b10180b40290a008b08c08c0d705a00c0b103008c,128,0x28b15841b9c58418266e71b9c36156106e718263221b9c3220c88⟩,
    ⟨0,0x106b08004f0950ce016079064000,0x950220a70070490120820a703d08b0bb0b603d0a10840940180c807602808007f0a60280630b70a30d20a709c02400d0910b301305203e03202809209203409201d0a2,128,0xe15a40762b482cd8fd0f4d8f363cd0c363cd0c363cd8f3430d0c⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g11 : {ds : List Certificate // batch [229,232,233,235,236,239,241,247] ds=true} :=
  ⟨[
    ⟨0,0x7401f0390af08906f01a0c40aa000,0xcd0ad07207b0e207c0490c202c02703d06309e05206f0d104a0600840180300b706700b0b80c400e0400a70870bc01005d09b06b0d207d07702a02204204608106003c,128,0xaa77417846d291882df27c0fc90c4a44f8a24312914a4490c243090c⟩,
    ⟨0,0x280740ae0cb09c00b09105703a000,0x9905f07c04d0a407c0250d304203b0580b60080580580af00101e05f09901e01e0af00109905f0580920010010300d30080d302507c0b604207c09203b03b075075001,64,0x953907d515d430550f5d4305⟩,
    ⟨0,0x9106703d0130d20a807e05402a000,0x8906a0170920420820bd00b0170b30940410bc06c0ac0e70350dd0be06b0e60960d602801e0e80950270c00170480290bf05100107205300007b09c07d02a0c60a7007,128,0x621d59074d1812621d922a69d01d2a055174074a812a0501d2a04a81⟩,
    ⟨0,0xaf05108d0c406f0a60cd037019000,0xbf09e0b70420850a00b702704009e02a0130850420b708509e05f0e00490240010490010c50a90670b50d800107d01f06701f02401f0d80d304900901f08204b001049,64,0x691743941d06906691743c8f691743691691691⟩,
    ⟨0,0x1503b08b07606109c0d70b1026000,0xbe06208309f0640640480da0480be0b209805d02203c0220010be0da0640290480da00d0d305d0220770d300108c0160980c70980510980c705d09801605d0d303c05d,64,0xd6c9d7b1568e68e9d768e34c⟩,
    ⟨0,0xc507a02f0d308803d0e109604b000,0xa706f05c0a705708306003a03f0030ba0a70030a20ce0ab08504e01600304e0ed02a00709906104e0990490750e40ac0990e40940400080e404008b0530400d609e032,128,0x203278a972dac959a4bd1de2a76999a46691b07669078a66919a41e2878a⟩,
    ⟨0,0x950860a50c005a0cb02c0060e0000,0x790b408207406000901503300106b07d06d08b08101802701905306e04e00e02202906c0d00a103606204a0710440a20200b00ad0ed0ed07b0280ed0380c702f06e02c,128,0x441cc0be3017166a79a9ec414e8e586d4023a38e8e302ce8e302cc0b⟩,
    ⟨0,0x2608e0680420eb01a0830d10a9000,0xd20140bf0bf0140300d407c0d706f06c0bf01408b0bf0d701409503a00100603a05200102703a07802700603a0e307502708803a08803a04f00108f0540a20a2006069,128,0x128b8251687445ed933604d0772a8d073605caa1420508⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g12 : {ds : List Certificate // batch [251,253,256,257,259,263,269,271] ds=true} :=
  ⟨[
    ⟨0,0x8805d0320070d70ac08105602b000,0x850110920320920e50cd0f70020b003c0bd05d0bd0150f80270db0670e80880e804002800b0920180b301806b0360bd0430de0430610e806e00e08c0180990b70430e2,256,0x885b20064d11431f491b1207381a431f3c2b330e381a20063c2b381a12071207⟩,
    ⟨0,0x7d0210540b000f0f505c0450a1000,0xde0af0f40810af0340620620a70530dd0f400e0a70be0060900ab00a00a0d00d005d07404f06601802f07400100a0a20d00d00180d00b90d002f0ba0ba0020ba01905e,128,0x7ed6211501cf9b3e6d4073018f9b3620c063018c06⟩,
    ⟨16,0x650b201704e0490f303c00d04f0e503401b0050bf0c40410150f200700e00d0c70d403903f0d501402b0450ff044001,0,64,0xadc8ccce1f4f5475474c14c1⟩,
    ⟨0,0xde0fb08c01405506f0690b20b8000,0x8f0b206f0c305a02703606109003d0380270960cf01b06a02308c0f80fe00408d05c00402800d0f600f0090220de0ce06c06c0090b50b305e0c90640e700406c09e015,128,0x1d2b4675b22d69b6843e55eb51e2f2213648f951e2cd921e2c78b⟩,
    ⟨0,0x100c607c0a10ee0c90de0910b6000,0x440690690d00f500007e05901503f01a04406900704d06200706406906902c08706200704406902c0870620070f503a07e05301503a07807e01507905400204f05402f,256,0x846f2f072f2c3e062a05151044312515251015101510251015101510⟩,
    ⟨0,0xd40820300e50930410f60a4052000,0xc70640640970d10a20ae06b07f0120b60b60e901c0f41000bd06400100103406e03f04b0b60530530860c00910010a50a50d800b0530f70f70230a50420420f7094042,128,0x1497eee6d06b4199a06680f0f22252a13c3cf0f2224f0f2224889⟩,
    ⟨0,0x6905a0fc00f0ae0b40150c30d4000,0xcc0ad0bd0c010400a0630c70cc0340510d20720070720420cc01f09208604406d09207600c0970570160660190c507b08809206800607206702505306c0290af00e05c,256,0xbc5630183018611c250f3e2928195105160a21143a36160a2819160a160a160a160a⟩,
    ⟨0,0x4b09a01e04d10d01404f07c0dc000,0xcf0460e90180c60360c60340e10fa0d802908a0920e50d10070fd0ff0ff0f309b03905200d0c20e70ce0490160ff00800303502702c0c60480400150fb00b09a009096,256,0x1d111d116316300f6707452185811d111d1133021d110e041d111d110e040e04⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g13 : {ds : List Certificate // batch [277,281,283,289,293,295,296,299] ds=true} :=
  ⟨[
    ⟨0,0x1201000e00c00a008006004002000,0x2e04706901f05a07705503705503004906b02105c07905703903204b06d02305e07b05903404d06f02506007d03604f07102706203805107302903a05307503c05503e,256,0x73726759bb3149392605562351335d24191656234d1319162a113129191619161916⟩,
    ⟨0,0x3c02107d0d90fe0f909d01c041000,0x3011107b03a0f91051100340340b806804f05401a05410b06805c0ac0d70af00c10c0ab0250530b00000500680900a40390f406c03c05404803310d0980b70e2100034,256,0x722c960c582a241c91103612160323206330110a2320361223202320110a110a⟩,
    ⟨0,0xf211405f0f008a0890f1066088000,0x7105d04d04b0eb09305a04d08002806903201e03e0260380310e70010d50c20e61130d00b203c09405604d08b0fb03b0f30b50bc04c0c90fc0980410ec0430fd021034,128,0xc4fb13e62aa1996e52bc468adfb26e518aa68adb94400da2b400d003⟩,
    ⟨0,0x99088077066055044033022011000,0x9d0ae0bf0d00e10f21031140040ae0bf0d00e10f21031140040bf0d00e10f21031140040d00e10f21031140040e10f21031140040f2103114004103114004114004004,256,0xbf9d5a452f0d4815211d2604230b15041710230b211d1504230b15041504⟩,
    ⟨0,0x4311d00606b0b21210da117075000,0xed1210100e703310303d0ff0e402d04b00905b00a01c0d505e00708407a07a07112400e0e90090bf01f00b0bb0780c60800b20b607a08401505704d0bd00b02d0330e5,512,0x93b9164703800c6a0b19894a0040a0384813218b066250a03866251204c280e0a038280e⟩,
    ⟨0,0x3b08b1120900820550d20d7050000,0xd05d09a00e09a0ef0980480ed0640aa0700e50e509f09d0480a50180e006301609f0980a70980e50e00e509a0e20ed05307000e0e50e00e509a0630e50030da098048,128,0x2526524110d882510dba35397200910d4e5d10d2008802⟩,
    ⟨0,0x350100a40ee05a04a094103025000,0xcf0cf0cf0cf03a11803a0f305f08503b0cf0f30a908405f11803b0cf0f30840a91180150cf0f30a90a905f0150ce0a903a03a0150950ba0ba0010700700011040010df,128,0x5eb0f8c9e168b94a546891e24689⟩,
    ⟨0,0x6905c07608310502701a0a900d000,0x2701a08502702d1171241241240920ac02701303a12412400600d0b610a11708811703a0a910a10a07b02d01307b0880881241240691050e11081120760ee083083083,128,0x824dd13744dc9f5a1d3863a41687744dd134e191083a413863a40e90⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g14 : {ds : List Certificate // batch [301,307,311,313,317,319,323,329] ds=true} :=
  ⟨[
    ⟨0,0xee10502e0af08202c0ac103056000,0x5b0050b111d11d0f30460f301c1011011140be09803d03c09810106811411303d04209803d03d0981140ee0920570880ad0de0de0880ad0de0070de02d0830de007083,128,0xba71297661dc1e345e7a3483e7ba345d29a2a4cd172818a06⟩,
    ⟨0,0xde05f1130940150c904a0fe07f000,0x11408610609b0820f90410ff01606010505211a1010450c004b0df0510d106604d0c400c02b0d001d0e50cc0100aa01c09c03101812909b11b0b007511a0670f4066040,256,0xb48f2d187e42504e2d18190f2916250a902a3c116d2b2d182d18250a190f0c08250a0c080c08⟩,
    ⟨0,0xc51140140ab00b07d12e09708e000,0x2c0171120980e00b90da0fa09c0740d305d0dc0a90c604e06c00e0600330420dd03f00c0ae0f40460ac0e20a401f01500d0e60340e50090bf0260c202b0741140220e7,256,0x3c27712acd533c27200c6b583c2716053f345317311a311a3c27200c200c3c2716051605⟩,
    ⟨0,0xde05103c11901507108c0500ac000,0xf20ff0c70970ec0770f30ab0ac00004506010701b0470000740620310d50c70230000751310220b705c0b103f02d01905708f03c0dd11a1340250250cc0cb12b103097,256,0x501e967e542b73673015492d352f84241b0d3015501e1b0d30151b0d1b0d⟩,
    ⟨0,0xf809603410f0ad04b1260c4062000,0x6307d08e0d906105a0d910e0050c50df0f013b0c30bc13b03312700401506012511e06004c0660770c204a0430ae0c80d91240ac11012a13b04903504f0600970b10f9,256,0x5f428b565748c178431563131a086049413357483a022a031a084315261e1a080f0e0f0e⟩,
    ⟨0,0xb407a0dd0fa0e8105117122134000,0x200d02a00201f02a01f00d00206404705903c00d00200d0020470de1180de0de00d0de1180c102a0fb0c10c103c0de0d30de0020fb01f0c10b60a400d0de0de002087,128,0x3040ba2510c26232863e4d30968524063044a8a3e4c9881c18f931c18706⟩,
    ⟨0,0x2603701c05501111b0f910a132000,0x3003a00105608f0a003a06700103f03f13302906108f06105600b03f02c04b03a07106013603f07106001200104f0610b501505604e08f0610b50a00710c60c6060067,128,0x702ea2e6a4dc0b382dc0b242ea2e702ce12382dc0b242c90b⟩,
    ⟨0,0x2306b03c09a0eb08005111a0af000,0xf30f30b308a07009f05b09f12910f0e007c0cc13903310a04d10f0621390fb07c13907c07c10a13904d09d0041160fc0601160600fa0cd0cb0e71160fa1160e703109e,256,0x702c44158e2525091e15321d1d0f54095b411e15320f1d0f1e151d0f1d0f⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g15 : {ds : List Certificate // batch [331,337,343,344,347,349,353,359] ds=true} :=
  ⟨[
    ⟨0,0xc303f1060821490c5041108084000,0x12d0c011300f0b10c410708801506614404c09313514804010c0ea07d0d011706e0810c40231010090500f21050a703a08d0d402b12b0be11100d06414204a0e807b021,512,0xa6445307b57888c4161302cbc15158a500171b0a8780a1302c72010f8244c0b0f8243e09⟩,
    ⟨0,0xec0b501405012e0790190b00f1000,0x9e07a10b0a509a01307d1060220260be0b10b41421420780a61190250fa08d14702501713613813a10413b10102d15004f02507b13b0da08601514207505a0cf0db063,256,0x5134f7cd3d333509624f180c8473250d2c261e1a280e180c180c2221180c180c180c180c⟩,
    ⟨14,0xee0c20590950bb0c602a0910090f30fc06409a0f703a06006b12403803300712812f02f08c15508a002,0,128,0x392a9e3b92a665701c9a5d995421d9956655995421d995421d087⟩,
    ⟨0,0x1020d40a905612a0ac15507e0ff000,0x950eb1030140ad03f0eb06a0010b014102f06a02f0db08503f11605a0c00040db05a01403f0ad03f0c00950010eb02f0db05a03f03f0eb09500110605a01408503f014,256,0x8163330743414f232b0d3c31130314111303⟩,
    ⟨0,0x3f1461310c30e111c0a208e10b000,0x7311e13109115311e03b0b50010c60d00970910350230a20b10f10c80db11e0db09507c0d31171070f30f20ad0cc0ba1350cc0c61050db0cc04000b0520d011600e09e,256,0x850c65023a285b2637106420130b3c2d3a2837103710650237101a16130b3710130b130b⟩,
    ⟨0,0x791460e30cd0161080540de08f000,0x12812909800709002915115804a0970da09a02a08501707202010402e0f70b50920820cb0eb0dd1531340a30440c311c00f0340741270e11180a314a1561110ec089109,256,0x4b255505584fac7744083b193b1944084b256b5344085505440818131813440818131813⟩,
    ⟨0,0xaf0d21530970060c201000a0cc000,0x950f90f90320f50c60e10c10f30ee0930050d70040d70e60a70f903b03e0ac03d0170a60fa1090d315a0af00702905d02c0270510310d710201404701f03800a06300b,512,0x1703f210328806210302e061484c840c240e0822d238bc481921030340112064840c0b8182e06⟩,
    ⟨0,0x1100f001e0de0100870fc067075000,0x9e0cb0c701b0910b90a814d07300911b00612e0a30b11300e00a109103001c05216508d0cb0fc11600214003a0590a900c06301015412701d0f609208103403a12b074,256,0x4d29740a2b11ab8d382c322820104d2934032b11382c725c382c20102010382c20102010⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g16 : {ds : List Certificate // batch [361,367,373,376,377,379,383,389] ds=true} :=
  ⟨[
    ⟨22,0x4215f03800a06916006000902e13c00102d05613a02702f0b414509002403913f00f02a0270c50ec0a40a311b05504e0ac0c700a0a207611902605001e16701c002,0,256,0x2e01a7727c54ef3822135627634c22131e1c5e44301b5e4422132213301b22131e1c1e1c⟩,
    ⟨0,0x15804c0851211370d50ec13809c000,0x13b0310710df0350b30211280b60f113a05f0110a614114c00910407511308c08c01a01a03a0a30920ed0ed0910470a70c60f503b13904f0a101708c0fc01e0ed05a01a,256,0x440f781fab27350d5a23120254453b03781f2b07471e350d350d12022b070c0a0c0a⟩,
    ⟨0,0xdb0c80130010c70c20140af0da000,0x15e0340161230c90b40f810a0bc16a0c711d15502b0dc12404707602c0fd05c01a0b50b10490f20b00190c806f0f701e0cc15f0c80060020b90e50dd03607509e110017,256,0x8975db0f2f1625032c0c724e2c0c89751e06471f2f162f161e061e061e061e06⟩,
    ⟨0,0x5e0eb1330480d50bc02f11a08d000,0x8e0491630a70bd16e05f13f0010491340d60e114a0b20ec0011310a404901a01a1340490a41051050a713404907801a0a71340a702505f1100010b20ec02513f001054,128,0x3381b7055954a048845654e831e0c481⟩,
    ⟨0,0x1390690281050d10dd14509c034000,0x880420420aa0881580f014b0f01560de1120a20470060880130420200060200e30f00f00760131240f00f000604703a02015812409e0e201406a125036002147147147,256,0x7d654026803f49315b212309480623094931150a3117311723094806150a150a⟩,
    ⟨0,0x4515e06b0141070f309c1240b0000,0x14a14a0430c114101f07316905714a0740d80bb06a0bc0d60b505012c0c216715d1670330260a411908a00808811011210c12f0941430df15803a09116701c0eb0bb10b,256,0xbf80262188577765453e40304239453e3a144429743d2621262140301d1a1d1a1d1a⟩,
    ⟨0,0xc0b81570730e503f0b10050ac000,0x170700560370410f909c11d08f04e0210ed0df16f04e1620d904f0d008a06b04e0ef0091420091180051130480dd1160210da03517605010407c01e103022055030023,256,0x804d353049184b214a0c310b4f2b4320160940075a2435303530310b400716091609⟩,
    ⟨0,0x480db0f205c0931820d80ef13a000,0xb116d14216d03301817e1440200be1651120eb1080af1250da17716d0f30c50f10b300710b07e0df09d08c0590510bc14b1330f90dd00a06b05e0c10631180c60e407b,256,0x534e914d270fa791270f6b023d152d06270f321819051c0a190519051c0a19051905⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g17 : {ds : List Certificate // batch [391,397,401,407,409,413,419,421] ds=true} :=
  ⟨[
    ⟨0,0x16b07d13804a017033154066121000,0x13105016401d17b05a14817b14815713e01d0e214814805a14816401017b17b05a08d02717117b17b0e217b11511514814802702706715506700114806703416e034027,256,0x3e345b286b239508342734011c051d10340139321006340110061c05340110061006⟩,
    ⟨0,0xca04b0221150f306105b1240ac000,0x1640001551640c802c0c818405f07f0141640300360a70ed09207e01a13603100d12608c12616a1470d607d02001615b0a31810a00200c80311381761440530890050e7,256,0x3a095f05f467483138202f2d382026116d5e38202b0a3820261138202f2d261126112611⟩,
    ⟨0,0x3d0641160630df0de0b816b16a000,0x17808c0450cc18110402d0330090000400dd13714716e08000c0d311214907e07e09502b18d0de13116116f0071560fd0ea10b11615b03c0eb05807e13d0110ca0a804b,256,0x9880cc995a44a0356116332361163323472e2b255a44472e2b25472e2b252b252b252b25⟩,
    ⟨0,0x1600130bc04a04d09707206f025000,0x5e19400619419404717817800619415319414a02212e15300601b14c10214c12f06506508a15404014f17402717114c06506500712701b04008a065179065002002002,128,0x3de9bcbed9194d6a0794d5505541589f3860f1b627ce183860f1b3218c86⟩,
    ⟨0,0x13310210d0261560c2091097128000,0xab1170dd07815d0750b011b0e214117a0f410418e09712209917e1110fa0c117209a10317712117306007308b05814411f0ce04c11c17a15311718010a00b10d0020f7,256,0x3101ab2b6d2d3e1a771f31013e1a35127a5331014a082e1b290e31012e1b3101290e290e290e⟩,
    ⟨0,0x7b17318814d08713809c1620b1000,0x4413912513007f1390490fa0fa0720ad11806715e14e14e00305215e0ad10309814905d1990ad13e09818409806715e09d0ef06219903e14e14e09814909812903d03d,128,0xe0b16154435c174434d1334397192008d0e58548023438d0e2008802⟩,
    ⟨0,0x11114109017a0d816d0e80e114a000,0xd91340420e61240da1090ad09411a07d07b11a0c513b0b906a11912111a1751430af04a1060c40bd10b0a00481220dd1220670ee1081220a40b21370c30f90720f2063,256,0x6c3e37197027a2213719560e630a2d09594e22122d092212221222122d0922122212⟩,
    ⟨0,0xe204308408d1781470d919319c000,0xef17b13a0d507917f04f0500c716d16c0b20cc17403404c0a802f15e12514302403305b15f0a515b14401b02a0fe0590590890a71100a10800b80590d00120c50910bc,256,0x5914852b64016e28852b6b5b4c0b3d3764012f1b3d372f1b2f1b2f1b3d372f1b2f1b⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g18 : {ds : List Certificate // batch [431,433,437,439,443,449,457,461] ds=true} :=
  ⟨[
    ⟨0,0x10805b15d0b000310505815a0ad000,0xb311f1780170d217b0c711311c16001d0760c417f07917401105e0ca12317107d12607210b17702106f12a0240090750ce11c0280b612217b01a1630200790610cd10e,128,0x24ba76c3ce5ce4f92092e9b232e295a876c1db056a20956c8ddb056a15a82e28b8a⟩,
    ⟨0,0x21560400eb0c60ed027173092000,0xff1800e50080530010911340171ad12b0700731ad0631290d10f00220121ad1931440530ee0dd19411c13a05514103913d1211401191261950ce0ce03e0560a400f049,256,0x3a223918d065ac828d493a2236023602391839183a223918191736023a221917391819171917⟩,
    ⟨0,0x3b0e60c016b14518f08510a05f000,0xf60f606708d19706719708d1970f604b0921970ec1970080ec0710711121121971121970711120670671120ec11211208d08d0081570c81570270ac15701d173027178,256,0x22041b0889723d137e1f271d22041d012d073d131b0822042204130f1d012204130f2204130f130f⟩,
    ⟨0,0x5b1050f700e02a11312112a1ae000,0xc202b17902617a18b1670380ac13e05200c1301190fb10500704e1901270e50f91090600591b00011180b807e0320360d604202512215312f00f0af0e10e60cf0d8022,256,0x944bc6424f25d0031d13413f98574f2582771d1322191d13413f0e0a22190e0a0e0a⟩,
    ⟨0,0xab0e61b710410c18b16501e195000,0x1aa1220be1b509617106a0500430ff0fd18912411a0050380310d20f203206a0430650d20c40e415c01310d0d20f405d1240fb01210a07c04609905f0bf02002d0280da,256,0x2e028c0b462866147e5646284e3473312e0220164628150d4628150d4628150d150d⟩,
    ⟨0,0x17200b0ac0a913c01300e12e019000,0x580a00921020d90f90f50c80d30400310b707d0b80cf0550c201a14713902e11f04704d17806402418601913302c0e50f30c10f308f1b30700a60de0b40600e00f3090,128,0x3f53f39da8ca2938226c978224021697a2910084021b2540210084021008⟩,
    ⟨0,0xc004615209d0e30230d815a092000,0x10b13413110e00919414d17807519305a1af1ab1ae0f201f04f1af16b0bb0791121ac02917b12e19007f03702c0521ba09817003406009a06200515e18604114c0f402b,256,0x751f830ea4522925830e855028056f415754452e28053e20292528053e2028053e2028052805⟩,
    ⟨0,0x5d1860e203e1670c301f1480a4000,0x18a03d1ad17e0081b40c318017d0610e10840550ac08b1670571051851280f915012f03e1a905c1cc19d0270060801000a30740cb1241a41471181c807b01e09f11f143,256,0x35206b19635dcb65bd423520b72833032e242e2433033303352033033303330312111211⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g19 : {ds : List Certificate // batch [463,467,472,473,479,481,487,491] ds=true} :=
  ⟨[
    ⟨0,0x1670af0ce0f014509d0e408918e000,0x16119812613108913219a0e60d71b612215d1b61ce03816f01e1a81481b610e15d12814c1401021a916716712e17c15b1a60d40170ed03609514815c16003b167156043,256,0x524f934a2f1f95414b384b3843025c17230d2f1f3205230d4b383205230d3205230d230d⟩,
    ⟨0,0xb815200817004d09a03702f1bd000,0x1a016b09c1c018000c01415c1540c40c81c70ba0020210bb0c409d06d01f06d06205d0c40030880e808a1120dc06206d01808f0af04200b1890850950c500408b0750ba,256,0x521c532a3b04916aa75bd061150e4639381d3b043b04381d1909150e381d1909381d150e150e⟩,
    ⟨0,0x1720b10fc0c11620100ec07603b000,0x13b0dd15308a1c913b1b11b104f10013b0b201412816319e03c1180c51c91001b11b104f08a02c10017601401404f0ed16300100113b1b11b101416300100119e001001,64,0x914b61d55b61903903b1590334c⟩,
    ⟨0,0x15902c0840031301b10ac12d158000,0x1af0e916a16a0e91090b305d05d03d0be03d0e918a05d05d00712c0ab1570110bd0920111d81d813e13e0920921d813e13e13e01113e0bd13e0bd08308312f0830021b0,256,0x946b330789475e1c34093c313f3c11063f3c2423251a3f3c24233f3c11061106⟩,
    ⟨0,0x771701be1130be1c918c0850b3000,0x1781801db00301d06706418d16d08d14217e0d91070ce1b911004618e07a08006707d0b41750dc0881ae1b10f007213c0241850640e918506f0730b314000f1a800806e,256,0x7822452b6c1e350fa12e5c53452b5c53604739385c53350f4d095c53350f5c53350f350f⟩,
    ⟨0,0x12b0280b619400d0eb0351380de000,0xbc13407b00710a1c00bd10a00707b05610a10a1c01c010a10a1310031651311310540540bc1060531311570541da0fd0fd10a00701f0fd10a10a0af19703a172094006,128,0xa2e6a146835a0d5415a2e5c34a07541570d281d70d281ca07⟩,
    ⟨0,0x1890661910b202d0031231d505f000,0x6c0bb1840150850d40e21bb0c61c601e1831a60f703a01501014f0c007c12b0bd0c30a615606618302005d0660a81bf06e05f08502806a09306612a1960d206005219a,256,0x5733d1aa4532b08525196d588827251945323b12251925196d5825193b122519251925192519⟩,
    ⟨0,0x1011f0431520761850a91b80dc000,0x10001b0ac04d0c518b0bd1e80e01dc0f71881291a107c1990d90cd1d307901a09215808a1a90c41550f616e04909a1a00461d205f1760911220c306716d01314305e034,256,0x3c05b08f956fb0ac3523561a651535233c052612330635234b0e330626122612330626122612⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g20 : {ds : List Certificate // batch [493,499,503,509,512,517,521,523] ds=true} :=
  ⟨[
    ⟨0,0xe81e71c50d71d60ff1dc0dd0ee000,0x811811810713d13d04f04f1b406b0190190b513d0a503e13d11802a0a50600d704f04f01913d1c506014e13d03e14e04f0c604f1011531010f0013101013112013002,256,0x7d651b0a4a103f0ca8315b213f0c260926093f0c2b0913023f0c26092b093f0c13021302⟩,
    ⟨0,0x1a30a81cd19701618110f1b7036000,0x1b00790a00840d114812906a11f0620a806b0771a419b00b16707a0a512512512a07c0a909d1600951140dd0b20230410530a20ee1250901d90b30580e905007d0bb01e,256,0x310a815fb97f50443916652e2013504450443916310a14043916310a39161404310a14041404⟩,
    ⟨0,0x1ea04f17b0250e309418414012c000,0xd81120ef03f04b13804d0d20b808402713e0511041b81000700ba13a19c13b12b13b0c11d907109912a0fd0af1d31521351e711c1951a818918d16c13b0e51430130d3,256,0xc306764c7f5f3b1dbf70402a552d3b1d300430043b1d331446173b1d300430043b1d30043004⟩,
    ⟨0,0x1cc09b0bb0291641441e415d0a2000,0x1801940c30da06306c1080be0510401f20d417c0400f103d00301d15c18f0401ac01c07c02801f0e60120960c91940cc1780ea0df12d1771c50bf0e20950d71d711406a,256,0x901e936e260251202d1c913d26023224512026022d1c3224260251202602260226022602⟩,
    ⟨18,0x4c1f70430090541f904d00713411b04f0e50191f200b00e10b10e0190f209517200708e00d1c71d40391141ab0bf0550bc1ff0bb001,0,128,0x38cc6a9d2844a10f8d322d8833e34c8b⟩,
    ⟨0,0x13819f0161011ec1d60b40eb1ce000,0x1f80d61051f006416b14f0de14f1b509b09b0671530381241521f10d717c18609106c0041061ab18611e18609103309b1ab1b517c03811c1520ed152039123123002038,128,0xbcbef2f6a1785b3411a8548192065655e8e481920656552063410d04⟩,
    ⟨0,0xe80b71de1d41a90e20bd0f219f000,0x3117016b18b15718018b19506707b07f0bf18618212d1b907409f12a17a0921610b405f0940941ab1671340ff09419618b0d40cf1e81c30a605000d19c1881a017608a,256,0xb0624117760d8750716541177165363036304117160f3630363041173630160f160f⟩,
    ⟨0,0x18f1fa0720b31d40a916d15c0a5000,0xba0f30d814f1a01731401f30d204e19803c0740f412d0a70e304c0e41f40f201b01f0420c41e11bb20501102018510514e1c20920de1821a60ad1810e211c1c8131008,256,0x6836772f3a179062ad08772f4a313a17772f2b053a17772f3a172b05772f2b052b05⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g21 : {ds : List Certificate // batch [529,541,547,551,557,559,563,569] ds=true} :=
  ⟨[
    ⟨24,0x719619d07b0a918301b08e02820701e00a0a820409b00d0c320a0bc00707a2090720080321ea00b02708b1ff0790120bc1e709202a0a020209100f0cb1f60b001b02220e01f003,0,256,0xa89b6c4b281e5b3f6c4b51136c4b60081d18221f5113281e221f1d181d18221f1d181d18⟩,
    ⟨0,0xc212710d1630b310a0a1200146000,0x1951c70e01e61fe1c20401711ab1b91af10011e1eb08311002f11a02e1401d006311f12e17e12010a0fa0e20372050101bf18501e1ab04c1cc03a0b521b1a205402810d,256,0x302d5804827167468b7c391a302d5526391a302d4c374c37302d391a280b302d280b280b⟩,
    ⟨0,0x940270721ec01910a1fa131188000,0xf2091a00871ce0c71cc0010072150af0d006509b03b0e20fb1b820d1c20521e50c40c40a91891200930c30bf0480d721f0de0861582141a806204c15f0ae0b102a0c4,256,0x77097a58b32f3735c4296419770964192b1637352b162b16641937352b162b162b16⟩,
    ⟨0,0x1560e212e1a205d0d11ff04c1b3000,0xb510115810115803113607c0d31cc1011cc1011aa03114707c0691cc1010fb0300fb03010115803008703008713a02a1860761d21861dd1d20021bf0fb03003008720b,256,0x99301b0a761355443a1d6a2565063008271b170f4438271b3008170f271b170f170f⟩,
    ⟨0,0x19c18303a06112013421903b200000,0xda1071ed1d312c04513e1130cd20c21b16e10a14721005e0d705906911121305c20e05e20416104d07f2000e417f02012b1111460321051a600c02505d08606001d074,256,0xe404b021b2196d4f892c5243311b2924200e29243426200e29242924200e200e200e⟩,
    ⟨0,0x420c316d1ee12b0820aa0011ae000,0x17215605421b1f41f00460c80470540d516f1f421b1f404704704714b0881cc08808808814b00714b0880880071c119901311706b0130130880070130ec117088088006,256,0x5d1c56498947470799976e413c313e152e133c3114062e133e15382b2e1314061406⟩,
    ⟨0,0x1cd22a17d15a2100930c70ad011000,0x750fa14f0442070a81d812412205418803c06a0b80120220cb0b71471b117500214a0bf0e20011fd1240ea0e002c0340d203a0011b71b909f09119f22b0940501d1096,128,0x5c3303c420760fceaf03c5c324904206597924170c42064904205081⟩,
    ⟨0,0x3a0282070251181a21d40be05a000,0x600d703b03e0b60c201007a0f021608c0670bd2181b208708b2291961281230c106c0e10541410ce00e01405418a1cb12616405414620701502007108b0f620a1be1e4,512,0xf06b550a5484489a646e2852a0c86381b0c45a15168546c31168546c31168545a15168545a15⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g22 : {ds : List Certificate // batch [571,577,587,593,599,601,607,611] ds=true} :=
  ⟨[
    ⟨0,0x1010a50492281cc1701140b805c000,0x1a316a01e1e013e2281fe20b0351ff1c607a00119a04901f02c0202220d605d1f60a507b07c0431320b90171010d809f18e1150731340fb1ea17119015700b1ec1b300d,256,0xc47b92508525d035291abe103126291a291a58301f18291a291a1f18291a1f181f18⟩,
    ⟨0,0x23f08e0d61262040de0351131f1000,0x1d905b01907c1cc0a50980af0651831fd08700002f13c0d70841f91a71a818e21f18005f1a213305f1501651300520df1c20720f101f1b108c08705221a04e1b516a0de,256,0x72617b6637079e7f44264f325b23453d3522332d332d3610332d3522332d332d332d332d⟩,
    ⟨0,0x1f32122461cd2381f21c623f206000,0xab09a0910a00f30ba10514b1001090c604c14a13206e07f07c0d802b0fe00803001e0a809911b0a900e0c101f01401503711b1060fb0f11660d00df05e03908804608d,256,0x401f653772536235b7092b24190e2618401f2b242618401f26182b24401f190e190e⟩,
    ⟨0,0x101c80282481d80801bf00f01f000,0x2801a00f0ee0d70ec0ec01907811712610111b1810200e80fe0460d309f02c2480d007f16007e1070330880f80b809801201010c0930c202109d0ec1200b5069029093,256,0x5412534c60223829e689534c3a2f1d0928041d093a2f28041d091d0928041a0d1a0d⟩,
    ⟨0,0x1a312f0f11ac0630b020f15f233000,0x1781880d21051f706f1ec0d710d1a314002c0140682081cf1601fd05304d0b221b0b904610c1050661490e313b2450d815205c2120672330a404b143057102178117033,256,0x6a4a7b3db57f6c157871271e8a58271e330f7871271e8a58330f271e271e271e⟩,
    ⟨0,0x5511922300109009b1ae2540c5000,0x2150f70bb09b2480f70cd08907508d00d15c15614419325003211f04a06b0f70361ea0720730a10de0fc0101252510fe0091e50061c108907b20b10d1c913e1c405c00b,256,0xb41d6a3052166a302315723c4d013b02231523153b024d0123153b0223152315⟩,
    ⟨0,0x4d0012141c817c1300e409804c000,0x1811721910e1941940ac05d0bc06416300615a1e01e00f80a90b01af0521a622c22c1440fc1fb09e1f20190191482470ea23e06519403413602b1e008018222c0cc019,256,0x490955176633bc9a5d38a7295b27280f3211120a4e403211280f120a3211120a120a⟩,
    ⟨0,0x21509d12b21623c0c41041ef0eb000,0x5405313e0281f405f23513e05313e1cb1f41a02351d71cb13e13e03820e1390a213e05320e1b00a204e1cb13e02d07a1651cd0011651f21791cd1650d61630780d6006,128,0xb22efb8602742eb70711a3a0d8092212dc16024e8322118092210884⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g23 : {ds : List Certificate // batch [613,617,619,625,629,631,641,643] ds=true} :=
  ⟨[
    ⟨0,0x1c024701f20a2290440071e5222000,0x15624b18205f0b81140ad07004524e0260d124e02604b04b0b313e06524e0e20e400e0af10a0bf02608814408425913c0af05c0792292260f402f13112001904b038143,256,0x944dceaf370aa6272019370a8429370a3330381020193330370a2019333020192019⟩,
    ⟨0,0x1e625a0962291f41e50e90da10b000,0x8a25f1220bc1a80fe2322090c103701901a0b90a80970980e009e1f410d1f71ac2080bd0a205d0a40c91a70ed1550962181e60aa0a70a521415f26022d0881680b617f,128,0x9ec29caf61d625a72b12d8ee680b5895625a02e3b9589680b3a28e8a⟩,
    ⟨0,0x1ad0af21c11e02018d08f1fc0fe000,0x1290781ed04013b20b0df0ca17922717608013e23909e1dd1c80ba00917e23c0cc19c0701b81070110cf1ca02f04b20510f1cd05d14909820d0602471960a00da0291d8,256,0xeb9a740b4e144d4b85584e146c1c291d27114d4b291d6c1c2711291d27112711⟩,
    ⟨0,0x2d02802301e01901400f00a005000,0xd25b00705326405801105202101226000c05826905d01605701726501105d26e06201b01c26a01606200206702126f01b06700702600302006c02b00802503000d035,128,0x2b82910dd0e9c850074830b8d743920c2e3520c2e34b8d⟩,
    ⟨0,0x13217c15a11002206c08e04a044000,0x24706c14a25a17c00617c00625a10006c17c21023121000617c2690282531ed23223719e02802823719e2370070e215a17c23825a1ee21015a17c00f0c0247247104059,256,0xc77d5b434a104f055439623b7127512f1c164f054f051c16512f322e1c161c161c16⟩,
    ⟨0,0x1260331b70c42481550621e60f3000,0x3a21321f1912360351b71b009a12d08f09b00d0b212803302c22018218e1001a521b12609c27500a1f302109718f0f10fd06f11400b1e41f01620fe06006c1f115306d,256,0xc76a3d0152355b317904290f760e3d012522290f5b3125223d01290f252218021802⟩,
    ⟨0,0x12108318623912c27b14925120b000,0x3e16817900a01d1da1cb1df0071250f017e0e922a0ca1252181951c60691961a31251b21bb0ae18010809f0d41d727917109d08b08815817113715415a1c911c0390c3,256,0xb718a7162105931e4e478b3f5729331221052105331257292105331221052105⟩,
    ⟨0,0x7d0431631d40be1ea16f2790c0000,0x20b23e0b624714912f01d0a301e24025b07814224708525e1201b51321332151d01d01202751e20df01c1300291cc0200200010591cf0fb11701402013d0811d005e1d6,512,0x1021280a34e843308acac0a488b4c22b26818c22b2e8a4e843308ac9a0614044c22b140445011⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g24 : {ds : List Certificate // batch [647,649,653,659,661,667,673,677] ds=true} :=
  ⟨[
    ⟨0,0xbd0a809307e06905403f02a015000,0x20701b21908e24904f28300409221c03022e0a325e0640110192310452430b827307902624605a2580cd00108e25b06f26d0e20162700842820f72850990100130ae028,128,0x3f968625ea89e43721ed6721c589dea8589dea87aa1627589dea8343cd0f⟩,
    ⟨0,0x18814d03b1012130500c608b24e000,0x13e14918b14918b15020105d10e14918b09823c1c618b1491841aa07808300d08307800208323b1c523b08300d25b0be0830780b327623b0830be2000481e522004803d,128,0x25264431c17949a40d52412035241203480d719480d490480d203443110c⟩,
    ⟨0,0x1b01801501200f00c009006003000,0x901120870a50ec0070910f802509311508a0a80ef00a0940fb09611808d0ab0f200d09709911b0900ae0f501009c11e0930b10f809f1210960b40a21240990a51270a8,256,0x785a785a58013f2f22101b0e850d750f554122103f2f3f2f221055413f2f22101b0e1b0e⟩,
    ⟨0,0x1310db16812d1d80b51e802604c000,0x1f61c500a24821224d18b24d0a70122350d106522f0542510d12131a515b1ff1ac24919d23101a17c0132800941e516f0f40f40d124127701f07a01524d1760f411a093,256,0x8f1b53308472360f261c6c3c360f50285330360f261c5028360f261c261c⟩,
    ⟨0,0xa107624a1d40531231520e8199000,0x24e09b0de0a818514a04a24523e26b0f526b19823c26a13f22304f26b0b71941ca0520da2430c80d41fd12204c06a1a026c25125a1f71d31001b51b122e1c010320e1a2,256,0x6c4f4c2931167d589d435d4531162d0b4c2931164a0d2318311623182318⟩,
    ⟨0,0xc00692561ff0122441050ae057000,0x1dc1dc2701850a41c606c01506c1dc2332330c306c21d0c306c04628a17106c06c11a0302330870a40c30c31710c30150c327411a22b1ee1ee0011971401971ee197245,128,0x288f9ee1a91aa9f6276a453236a467b84c8e69f3e213233e20f88⟩,
    ⟨0,0x25f11205c1a91f315f0f3012097000,0x20508417b18a0450d41271190870271311f41f81cd19222e1be01a1622541e703606405714018a2311ac1271b31f70b117427703a28a0640051b905326121201d0a3243,256,0xec95ec95675bb5a35c3539255c35b3575c353925675b5c35392530075c3530073007⟩,
    ⟨0,0xd421d1f823f20e18d1a0117081000,0xe62461fe0c41631df01e0322151c60fd13408913d23e0f213a0840cc2331550eb26317e1c816109d1e40ee1611d11211950e017d1231df11f16113a2361ad2450040b9,256,0xb46022054b2387365346612037314c442c02351f2c022c024b23351f2c021e0b1e0b⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g25 : {ds : List Certificate // batch [683,691,701,703,709,719,727,731] ds=true} :=
  ⟨[
    ⟨0,0x7229119b1b828e1160b30e8035000,0x6d13802f25a27e2a80080d908611401b1640342211c70320371ac04926f15601215111b0f427926d1d116302c20002b0920460b906b1cb0a91d50452990fa0c52090f8,256,0x96404d213d2b3124854e3d2b36084d213d2b31244d213d2b360831243d2b31243124⟩,
    ⟨0,0x1681401180f00c80a0078050028000,0x1d21fd1d718e02e1bd27007b14c1fa2251ff1b60561e52980a322224d2271de07e20d00d24a27524f2060a623527229d27722e0ce29a01229f25600f03a01403706205f,256,0x733b39308227a7882b1f8b3e66232b1f2b1f54362b1f180418042b1f18041804⟩,
    ⟨0,0x2201051dd24909929f043025171000,0x21910a1762b20fe2882b21ca0be23807628c2151d21c62202161480e203801a0391b400e0f111401514b1cc08e27c05d2b22a40d709404816e0282a229c02a16709601b,256,0x600c413158076d2aa462695db0998147280a41311912280a280a4131280a19121912⟩,
    ⟨0,0x721ee0bc23829724d2aa26004a000,0x710125703107b1e525425700725724419a0e10690d825700727c03103120a1e527c25709719a08e06927c2571e502e0a302f00a0a307800a0791d202512812806f173,512,0x2281b428f4a8142186cae093f0c832062f8d4ae090f83088312b824280a0f830ae090a028280a⟩,
    ⟨0,0x2851f10be13223b1fb16f20604c000,0xf70400771171a108e1c52a40dc1211c31611b321916001416106a22f26a2a30e72c10f424d29124b2201fd1b216619014f0a41610f50f50020440f52900202b50ef04d,256,0xd380be49251896643119834b362ba18c3119311947163119362b2518311925182518⟩,
    ⟨0,0x382611bb11506f2981f214c0a6000,0x12114601905f04e1b61f00a81301c71ec0bf1050f425c29614e26d2921651ab19a03306d04406920b2512400d90ea10f2b10280171901b50880ce23625b12e00d0320b3,256,0x902e7a296c3871357135ec9a8940ac196d3a342383646d3a6d3a34236d3a34233423⟩,
    ⟨0,0x14710900e00f2141cb2d61db10a000,0x2a00b106d1af14d23421a2cd08609c0211fb24d02728128709d0ab0ea05a07212221700817607402a12909b0711781421d91f314c1391352af1281a602e0ba1f404a026,512,0x883d47229208089c0d270352231680bc96472080882021c8a42c082080872291c8a482020b0202c08⟩,
    ⟨0,0xc62ca0ee1c52b30822860d71dc000,0x930502541c721822b22211b24d05005011b22b01424d29e01e26f2090711f401c0b119f2b511d0710c820901c2c226f06718113e0d720b26f15f15f0be00713e08213e,256,0xa44f56495d0869036a3c4f2356385d084f234f233f06563843283f061e0d1e0d⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g26 : {ds : List Certificate // batch [733,739,743,751,757,761,767,769] ds=true} :=
  ⟨[
    ⟨0,0x1ca2c725d27321e0cf0b92aa123000,0x2f1781530dd21b2d91402991320a90340ff2370d60872090f91631b32a12730c809018b0ce25d2a50ea1e40931522301c81c70c902a08d1d80c029a24d2600720a823b,256,0x413c77289548581c8121c08e95489a25413c413c77281e18413c413c1e181e181e18⟩,
    ⟨0,0x732a51f41430922c42131620b1000,0x14010b1ac0ce09827400d06705b1f11bc25d17f1490420be1182a226d02b2301fa0f316f07003b0dc2e12ab1a41210ec18d0af0791d219d23e16028324e00c05101c102,512,0xa43e48c2a4e0e06e1327081027e598d538381b84c8c2a1b84cbc591802c6e131802c600b⟩,
    ⟨0,0x1c22d21671860fb2a30cc11d1d7000,0x1f21e1892091dd18215d1ea0630530ac1f60940cd20f0520da25f2660c10222252b922726c1b82b801f26c06a26d26b28226c22922523418808103f19407826705700a,1024,0xb893e428fe254612b06b1743c1182f1743c19028190280b42c1182f0e035190280b42c0e0350980109801⟩,
    ⟨0,0x5f0012922341d617811a0bc05e000,0x1100e02a504701f2d100107105216e13e0140a507d04005f0cf1cc19c0721030db09e0bd22a1fa0d01611390fc28825812e1bf1972e62b618c21d0550251ea0b3083111,512,0x889bd340b1f0949e4c3c974fe0335988e42627930ac481707c5c1f168405c1f168405a10⟩,
    ⟨0,0x2792f31730821f51790fe1800f7000,0x17108b29a16a23d2951da0fa02823906c0290a00c31f30671222b722322d29621f1aa07e2f11cb21f19c01d0a112814f2141271c12bf1b829f08b29823a21e2250b724d,256,0xc1737756786dcabb877ba25d4b4a7756594f5118433c2c282412594f2c28241224122412⟩,
    ⟨0,0x42a82531fe1a91540ff0aa055000,0x15c1a916715d2370350501340871b11fe1bc1b228c08a0a51892062532112072e10df0fa25b2a826625c03d1342b00042bb2b109200c05901700d0610ae06c0b610310b,128,0x82dac35a32d08a82da103b0d79e0461d187840ec35461e1032e58b96⟩,
    ⟨0,0x25703405b10508f2230d10761ad000,0x2690062cf0bc16c28f28f1310062cd2d12d11b30542de1b30902830350f02aa00628d0062760e22be2231580881582830881582990040c515829d28f0f000629d00613b,128,0xf905f245a87127903723d911ea2e5a84d1352094825a85482344cd13⟩,
    ⟨0,0x562f829923a1db17c11d0be05f000,0x2ca0fd2c01b901f2e20b607513d02815c01e21807e0401150d40871bb07d2770dd09f1740e621a0dc2d613c0fe14527913b03419b1a42d819a0932030361f92620952c1,256,0x67418443771d8651471bd4cb471b6741211f67415c1a471b211f5c1a211f211f⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g27 : {ds : List Certificate // batch [773,787,797,799,809,811,817,821] ds=true} :=
  ⟨[
    ⟨0,0x28b09a1b517b2ba07a0f029a0a9000,0xba24c1c209d2ac24c18e13e1b015b0690690a621a2d707a0262910b715724c16e1761530692ef2732132c91fd08221c18b27d0d42320892ae1362262611050ab00209a,256,0xc7688e8822096c2dc768c0262e04c768c7683c1d2e042e0422093c1d2e0422092209⟩,
    ⟨0,0x16429b06e02c3090e727907e1ec000,0xae2d603401903421b1d42b51e72ca15f0100f011e0a920d0be02f0500da12e2d002f2ab12703410110102f2f328613911014d1872b70cf26126510124c0b92a40d020c,256,0x7539e7a17539744462063716634e3b2bc4783716140c634e37163b2b140c3716140c140c⟩,
    ⟨0,0xc02be19f08027e15f04023e11f000,0x2e62b02fc0f72e70670e42b703b0e80b20fe2160e91862030b92071d121d0182082a50050092f001f13700a0a71280f213e25612924721125d05804901305f168132287,512,0x118674d824ca4d8a1cc743257a6866295c96844160c854c02f1105866290c85444160c8543215⟩,
    ⟨0,0x991e220416b0bb0221c0077149000,0x25800502726831702731722500311f1ce0050271ce0271d92251b729c20311e2472692692030161ce02724509e30024726726909302731709e06f2e01f004904901a038,256,0x9e78670195081a04321d33115627321d2b15321d321d33112b15321d1a041a04⟩,
    ⟨0,0xbe04f30929a22b1bc14d0de06f000,0x32427c2b53241e81f60360e506e06a2eb32406a2572650a51540d903106a0d92c62d41141480a00d914800c01a1b710f1481b707b22617e1b72262951ed22630425c04a,256,0x7f647f647b083923874b612fbc114e3039234f2a4e304e3039234e3039233923⟩,
    ⟨0,0x17f31718431c18932118e326193000,0xa12191c826f22a22a1e01f425d2340810300d709209204805c09c2141c326a2252251db22f07c02b0d208d08d09720f1be26522022a0770260cd09220a1b922507208d,1024,0x1544c8298a1544c1c86d134162d8051704831c970d41a0a4180b4131d81b0d41a134160a4180d41a0a4180a418⟩,
    ⟨0,0x2bd2141a00bc1d92f62f80e411d000,0xdb0772b42ce07a0a21f81d201e21f0c81860a204615c1230030ba1972523150a227d2ef15b27b13b0db0a218603e2ef01e0692dc27d1d21bf0692500fa03f253176217,256,0x8163bb23816389725e1c981781633f063f064341381e3f06422543413f06381e381e⟩,
    ⟨0,0x2981123232431da2ef1c813d11f000,0xd21452240fb0a50f621a2b40f12b20f500a0df29f2d527a27a1231e807f18f0e82190ab1a317d11c11318114107220624c2f917d1762532450562a026804729606f27a,256,0xac6856105e0249284d23583bcd5b2a27ac684d232a27561049282a272a272a27⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g28 : {ds : List Certificate // batch [823,827,829,839,841,851,853,857] ds=true} :=
  ⟨[
    ⟨0,0x1222cb13d2e615830117331c18e000,0x29a06005d2a324d2b621e2650090f11ee1eb0fa0a410d0750bc27f04504228823229b2030d61d31d00df0890f226402a02726d2170bb1b81b50c424900f00c0a019d22e,256,0xc5378a21771b685686325111a2546856604f604f685651115111685651115111⟩,
    ⟨0,0x2651c51250853202801e01400a0000,0x27326231a20417028c1652bf10631330207f2a421032c20502407806711f0092b00912a51181071bf0a90151311b81a725f1490b52582472ff1e92f82e706405d04c0fd,512,0xb550cd2051102dd81e29118d2054310c76384781ca4461d8e054200f83c76380f83c3e0f⟩,
    ⟨0,0xdf00e27a1a90d80072731a20d1000,0x571501ce0bb2ba2f12b308907b12822129f18c04e08504715a1f92f203325d11f1561182ca08610432e1f022705e1571d50c22c112f2282a61932002f903a2d108d065,256,0xac1e93834601491db032491d563a46018776563a4601491d3803460138033803⟩,
    ⟨0,0x11e0a10242ee2711f41770fa07d000,0x2a907a2782a22892aa2960250a73260f72f531f3063273130a205c17402b05503c05d0490d91f10a80d20b90da15626e12514f1361d32eb1a21cc25002121f2cd09e003,256,0x6b25d94fd94f665a331e6b25411b331ecd82331e331e230a411b331e230a230a⟩,
    ⟨0,0x1050e80cb0ae09107405703a01d000,0x26d28a2a72c42e12fe31b33800c28a2a72c42e12fe31b33800c2a72c42e12fe31b33800c2c42e12fe31b33800c2e12fe31b33800c2fe31b33800c31b33800c33800c00c,256,0x6651a24b310f8f612e116651290c684b522e310f290c460c522e290c290c522e290c290c⟩,
    ⟨0,0x18a0972bf27500322b12b2c2197000,0x2cc1d026400d1d02a71942640d709b17904812f30725104009b0df12f17309b0400290df1c31290e51c31bd0df12f1bd0dc1c32ff2ff1c32072e80951d70071c31d71c0,256,0x9a3ef68b5b1156443e067e32361b72284b013e06361b3e063e06361b1e111e11⟩,
    ⟨0,0x17517d34c04721f0500aa1e0339000,0x26624c20c20c0212bf19d20f08d23e23924331a07e1f42720d60e914b04404501e07d0d320c08332a20f03815801633818d09b06100320d15d0e01d630202c074202125,512,0x93c25988847219d8063f870ae181f8ace8612b8618c8d3d02888102b8607e2b1406cae181406c501b⟩,
    ⟨0,0xab2cd02b13b27e24110621631c000,0x19a0760990df1730682ec2af0c20990901542552571501051c904d1352020490170ff06f30827831c29228d01314314a20504914f2661b218c0862cb12705a19d22d068,512,0x6013e86371e0d0e469340ad226b1f83d804f1f83ce4691f83cac4c1e0d07e0f1e0d07834⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g29 : {ds : List Certificate // batch [859,863,877,881,883,887,893,907] ds=true} :=
  ⟨[
    ⟨0,0x2503311b316b113226073309278000,0x672cb16f27c17230624d1e90670480fc05e09114d1302250672db1dd1680581ac2671b333f2c333c2931150e42be27d09b29107614018b2201911110e731b20313d139,512,0x260ee7aeb519dcce3d2785c660d338f4983b260ec9e17338f46c3519834ce3d19834660d⟩,
    ⟨0,0x12b04a2c81e71060252a31c20e1000,0x3430d502507d3441452e60570990c51b610615e0c62260681381a62971e723f1a73071492870192c83202880890090fa04a0a200a0ea1db12b1831cb2bc20c2ac03e02e,512,0xd41a8a930fc5d28810fc5d14804dc633b9d0d41a14804a2043b9d0520114804ee74148045201⟩,
    ⟨0,0x2061f424924315c3100ea1b108d000,0x28c26629e17006d29923018d2301ed20534518f1892bb03c02625533e1912f02f03541b92640691652b114f0792c90902853150ef0822290cd09a2f031d07000823005c,256,0xe21eb6327938980930067938430a3006b63261237e393006300679386123300630063006⟩,
    ⟨0,0x1970a63262351440532d31e20f1000,0x20f0502142002482a925b0641fb3001413052f133902934c1550802320850710b911a0cc1713231761621aa20b2620a326725329b3531943583440d32850d81c40052b5,512,0x26a3d5308a56fd438d4f62e2c0649c363e9549c3629880fa55270d8b019270d89c36270d89c361301c4c07⟩,
    ⟨0,0x23e13a0362a51a109d30c208104000,0x19a15d2422b42e70bd2b328e03829e2613460450781c104401f02f3650d714917c2c51481330f61db24d2800562371fa2df35101133b2fe0700e20cc08f1741d01932d4,512,0x3210d106f2984cc8435d240922197a8cc8438db3492214c848d0063210c8a261b820c8431b8206e08⟩,
    ⟨0,0x2330833631e309720c19f0ae18b000,0x34824e24b2e41b51ef30421b09703a3363101de33f07625c15807f0db0230760c91fe0302fe2243541c32b027d02224835525e0262583542021ae3412081ea1f33002af,256,0xa373714ac9bc81087028301c614e403772107666714a70284037301c301c4037301c301c⟩,
    ⟨0,0x1ec1b52710bc156212141085130000,0x1f810d2c526b2382a030327d0441602a422c2dd33c2fc2b40fa03e2dd17024033c1f82a401e23823d3280440301bf14e22a2f400416e14e26b01e32830332835c067004,256,0x9755d9bf4b1c8e255e2f8e2538252e0a56274b1c543025092e0a382525092e0a25092509⟩,
    ⟨0,0x2221891d409729718b22b24e0e0000,0x33726800419a19318f1a91a704f25308429625d3652c02ca29e24c1c032c2342512c125818f30a03900a09531e12110d26934c10a33420923309b1bc0001d7362095044,512,0xac24b188c8c072301cd8405023c5e265023c9c2e4e1448c0717898862a228cc5e26178985e26⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g30 : {ds : List Certificate // batch [911,919,929,937,941,947,953,961] ds=true} :=
  ⟨[
    ⟨0,0xc20983651df2723602481b0035000,0x3650953081b20f531324103f30132b1ea17b0791dc20e06d1361f604b0d918223d1670981622781d62f31f30950911b515106615805e0c409c1433151bc03a35f274067,256,0x7c3c8f26df1b8f2645095a3445095a34695c4509622a622a450945094509450945094509⟩,
    ⟨0,0x3d30122e15b08834c2791a60d3000,0xa0892ae05c37705d1f62c519e0dd15c38112f0b31302c90011b022f0bd2021862030052833021902d52592d635603e26301132c0921113360e41651e40722382b730b,256,0xab0b9401d8ad9401331098264b2d9a2747454b2d180a180a4b2d331033104b2d180a180a⟩,
    ⟨0,0x8334726a18d0b03742971ba0dd000,0x19d1502763671851e635a3300db27a22d3530a32622c309606c35730a08f18033f3a017309304616c25d07b0dc17012324933a15824d20032607632a2dd062066019143,256,0xcea4af71a164cea458455845420f420f70606c124d364d36420f58455845420f420f420f⟩,
    ⟨0,0x2b725d0050230ff19f1bd2dc0e1000,0x2ba03a20e15b30a26b2962fa18b3a72032e525324118e30b21618207a0362552270e605b0c802001817c0261982ff2f30f10a608139123c31125f15a00a0e110b0ee008,256,0x5127c0a1df656a165127605bc8674111573541116a16512751274111605b4111411141114111⟩,
    ⟨0,0x2831d31230733702c02101600b0000,0x2b02c313c26f2d913e18b13c0453603731ec31f3891ee23b1ec06307629c02208c29e2eb11312634c0d213c34e1c31d604f1821ec2732860ff2323233361af0260390d6,512,0x40892406962afc6e2d7c150de3c378f06e2d53808dc09378f06e2d0d85cde3c0d85c3617⟩,
    ⟨0,0x25b2181d519214f10c0c9086043000,0x1d21921a83ae2d235c00516f2842151d51eb03e31539f0481b225821822e08135802f08b29b25b2710c439b0722de29e2b410702b3212e12f714a36432433a3a7367037,256,0xeb0ec88b9c243a12220f2d2a95901d159c24510b2d2a341a1d152d2a1d151d15⟩,
    ⟨0,0x17a1501260fc0d20a807e05402a000,0x6e03d2f407328701e0092dc01a09806731e09d2b10480333060c20913480c72db07205d0ec0bb3720f130509c1160e539c11b32f14010f00d14516a1390371941631be,256,0xb238650bbc81650b581f48424b3a3d2748424b3a822d484248423d2748423d273d27⟩,
    ⟨26,0x18136812805918838e1550331c62d40d90ed0681e524d1dc1173ad1030140da35506e06c1cb38d19703403e3b603300b19339716902a1163b510a00c0a13b709700a1283b11180101783bf176002,0,1024,0x3545b25480aae203686e254801404c12c3026444170311d804254801f01412c300f83312c3012c300f8330f833⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g31 : {ds : List Certificate // batch [967,971,977,983,989,991,997,1003] ds=true} :=
  ⟨[
    ⟨0,0x602da18d0402ba16d02029a14d000,0xfd3940af36e06a13924a3b804124a11a1fc0f41b728639713e39726734924130400c11d11d3b40cf38e08a15926a13a21c1141d73b728736926113d00d0ef28a15a010,512,0x788e9e04bc8dedfc163b9b0842f1f05d569a298f14c970f0087c171f05c842f0f0087c170f0083c02⟩,
    ⟨0,0x19802728111036a1f90882e2171000,0x421bc2f031434f07d0fd2eb0b01b332d0960ba0f51ee26e0913240d320722b26635f0140ca24437839c00c10523b3b511e14217d3ac15b28f2b31522cc0352c3072069,512,0xfe4396bed182e368c1989333978701610844ce5e39014de4733978701610844ce5e108444211⟩,
    ⟨0,0x5e3b83412ca2531dc1650ee077000,0xe209d1343a207c00a31c04801d1591141ab0480f30813930bf1d018b2220bf16a0f80392472022991361e116f2be2793101ad2583352f03872243ac36702d05200d0c9,256,0xbe0ada9fa369f5114c15974234049742340495264641be0a34044641340434041a191a19⟩,
    ⟨0,0x583530d42531d72113bb39f09a000,0x10c14b01300f1ed1690f30a43a810926b0e70d91f903c1a614d36a0873210a10a40af3503a32c21a02661ab19b34925b07535b0cf29b1db3b806117e3631623960c603e,256,0xc051f3b8412459204404451f59206a264404764f1d16764f59202906412459201d161d16⟩,
    ⟨0,0x33402e3061050d73091301022db000,0x3b02402dc19a3073b02401c52402402d91690d53b024034216919a30a1c52400013350010923db12e3c926b16926b3c915c02c3071d706726b342067067240205001103,512,0x5fa10d43c929e9127214058d43c19870d81819020c65614058460f1183c50161183c460f⟩,
    ⟨0,0xb13321d40762f719903b2bc15e000,0x1b927f0e518f36004f0213d116f3173dd2432ed0df1ad17f15009615c3a106c23d30b2dd1f42ba1201ca39b08a35203927e32811a0d11973dc0a722f2f515b38d07410c,512,0x802294a6e3a0ed08613100c5c2b43929567b2382d0861461c88e0b170ac8e0b0b0385c2b0b0382c0e⟩,
    ⟨0,0x431f60c133a0c01350982a121a000,0x2bb3e01b13d12c80570691d403d3470bf26633809925b32806c1d137a0c611a1681f90883942d41e90f12f41170d006d3d537d0d22b63d63c402336b36b38536b014215,256,0xcc1bb0a4460d3828460d460d8e7638288d6f382857168d6f460d57163828460d38283828⟩,
    ⟨0,0x5531926f3961ed0d70c61fe2c4000,0x2e61a420c20c1a434d3a40e93993331a434d0e03331a40d50e939000c18a3331a412a13e20c1a400c06313e0032d614e20108308332813d1bf2702d61aa08327009833b,256,0x38278d27830c542e8a244b2998832821542e8d278a245d0d14038a2414031403⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g32 : {ds : List Certificate // batch [1009,1013,1019,1021,1024,1031,1033,1039] ds=true} :=
  ⟨[
    ⟨0,0x16d37518c3941ab3b31ca3d21e9000,0x1803d82e62852bd3d70f62cd1213691d00de07d0b51cf2df0c51613b92c726629e3b80d734a1b10bf05e0961b014239a2a824727f32b1920a003f12337b28930c173104,512,0x6292676ed54875148697b1c600c54874dc5e251106e22570a8600c18030944418030600c18030600c⟩,
    ⟨0,0xb5347213397163005279297263000,0x1f01f01263803500592133a800a1f01dd18c04f0ba0be0c20ee2271f225b32133c3110b52a908d2550ae1a01e12a03aa2a01e21422a72a002108734521419335800e297,256,0xd342753c8c87922f753c473822115d5747388c87bc144738473847384738473822112211⟩,
    ⟨0,0x15736717c38c1a13b11c63d61eb000,0x33a31b2e80060ce39d3032c800c12a10b0d81f12b918d0f30b83152f62c33dc0a93782de1050e60b31cc2941682f02d129e3b70840e00c108e1a72cb2ac2790bb09c2a6,512,0x97909387776a48aa283d1a466273d1a542612a8a06022701ac66271989c60221989c6627180886022⟩,
    ⟨0,0x3ad2d31f911f04536828e1b40da000,0x15126e0ac1261001ec0c312d19b22b3481862001da2c619d2073050252602da2b43a02773df0ff33a3b438e07d0bc1d901709106b1962b30f116b27038d1cb34a06a027,512,0xb7b10e2399040c741f2f108741f391948613581acb4533919486131d07ce8152184c741f1d07c741f⟩,
    ⟨16,0xb937202b08e1ab28e0391720412ab2ec15520d3c71d403919527200718e1d423900d1c71bf3551140ab0bc3ff0bb001,0,256,0x87158113544da4274c43493c31031f0d190b⟩,
    ⟨0,0x2873440a136b4040990bd3683e3000,0x27a1d61d604018923b28e20820612625220d14b14911618f00d1d637c1043a43a937d0810453d80e92911370a901014d0ac0531f53c11d011e3b01271320fa02c16b077,256,0xd79e6f45de9c4215be0f421558256f4542155a3e625b4937421542154937421542154215⟩,
    ⟨0,0x3981f53590981f72c6234125282000,0x2721ba3cc30826c0c23a926c0c21010843bf31431e23d3990401d111322412e3a628f18c4033a01f70ed3f03a716635800425405720f3da26c16a2f82820c2400362187,256,0x9c638d5c642d70169c6370167e295b537016362c964e89237016362c3019701630193019⟩,
    ⟨0,0x3cc3602f428821c1b01440d806c000,0x19d1832da2d50e81440db1c40cf2091ef3463411541b014723027525b3b23ad1c021c1b32e12c700f00a22c28834d33307b0762983b939f0e70e201640b1530820680ee,512,0x468e60cfb190a5c49b190a4de6a0d0291a39468e43c04411490452190a462180d02864290d028340a⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g33 : {ds : List Certificate // batch [1049,1051,1061,1063,1069,1073,1081,1087] ds=true} :=
  ⟨[
    ⟨0,0x1e004d2d31403c62330a0326193000,0x2d2d131112233538635e3630fd1c004b08b2b50af1000d80dd3531de21e02f24229326b0cd3713b11c23d500d2600eb12b35514f3f327e2be0cf16d41103830018b07a,512,0x2c8c50277559d6240931951483e2c8c4c6542c8c4da5131950803c31950b231200f0c654200f0803c⟩,
    ⟨0,0xc803d3cd3422b722c1a111608b000,0x36d0f01322433be2a93e23aa3aa3f817b1bd2ce02e33405201a0682062483590b93bf0dd0f32912d33e414402f17e31c35e0541cf2093a73e90df29401705931f0a23aa,512,0x20617572055c817b2316258390d8e841218cce436390d95e3a390d8f62f390d886331c03ce4361c03c700f⟩,
    ⟨0,0xab09808507205f04c039026013000,0x830ad0983913f910e18938f3a50960c00ab3a440c12119c3a20a90d30be3b741f1341af0bc0e60d13ca00d1470cf0f90e43dd0200e210c0f73f00f511f10a10813211b,512,0x2f061c2cfbed218a5d2a8adec3b489cd22730f05cf8622a8acbc182a8acb64d2a8acaa2b0f05c3c17⟩,
    ⟨0,0x23510a4062db1b008538125612b000,0x34c24414e28404529822200a28105036f2793af1703c334d13517b0733a40b329b0c70512a619e0a81de3c61f23d12c91d33090ca0d53f42fe00d2000f800232b22302f,512,0xaeb2d0c5047090e23d288c1605b33158c61849034e23d288c05620288c07c3915880a230158805620⟩,
    ⟨0,0x18e2aa4142b02d402a0dc011362000,0x2d830132316633b38611434430429237223f21b41620921b24d0b51a11a81690d510021d2040383f60541b22a222335d26823624b00b1f321b0bc04e3b312f1fa20612a,512,0x214c92502c7a087fb6237002502d6a122612cd20f2502dc6623483d56872502c9e261e820940b1e8207a08⟩,
    ⟨0,0x1f312816214a0b91840f30cb03a000,0x2442453fa2d82d826a36808901f3192a43a32d805a01f40c0022fb05a26a3690893f93d22ee2f734528806100a2b338814731912a2b405f4011474010f031936d36c010,512,0x1a86564855e25d288b236161605094101a03d342b2408ca22c16050902316050ca43160505814158185606⟩,
    ⟨0,0x4808d26330921e1913f434e1d6000,0x3f50491b329e3f51050493f51052590490493f510516e3b00c004921f3682ac1d732308321c32b1311341c13973680c80493682ac1311c12ac0d63970d60492e60ec0ec,256,0xad41f192830195083e1d95083a2a49043a2a340649043e1d3e1d34063a2a3e1d34063406⟩,
    ⟨0,0x3a3812891910993e02e81f00f8000,0x22509602b04d1e52160d117441931d18e1231452dd30e1c926c41528621b23d3d54062c10ce37e31333508e0bf1c603740b42d1862be12f0c40e63b62271bc06f31f167,512,0x6ab3184232a0d20a723e179ecd42a0d0f85e29888a8345b038f85e3e178a6222a0d0f85e0a0482812⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g34 : {ds : List Certificate // batch [1091,1093,1097,1103,1109,1117,1121,1123] ds=true} :=
  ⟨[
    ⟨0,0x2b11720333371f80b93bd27e13f000,0x1cf29c19b1e73bc0fe2e13c119930e3db2da3260b823d4200bd00a0d74190221f737c11c1492161151613360782883552542a00323c70513933df0c319008f2022cf341,512,0x2f882109e601c196b6429246c2711848aa0f1b09caa0f601c0be205d9b86c271b09c6c272a83c6c27118484612⟩,
    ⟨0,0x25e3110bd39e1f73372570031f1000,0x2f93a30c92fc29e2441f01ea3161551ca19328d2f11a53a50270de05117321410027b04135a1bc2a52213841ff13020c0f127225b2431fc2e413120f21227108005c021,512,0x7f106b0ee8c225024e268a8481e3e9846c06409389a2a6e9b86c06288949a2a120789a2a1b018481e12078481e⟩,
    ⟨0,0x2a41df11a0553d931424f18a0c5000,0x3143b527220437136834921c1cd3d90313372c943642d40e2e10550f63fc38e0b20a908a11a1bb07800a17716e1df28013d0cf23c2a434520219436940a2c742e0860aa,512,0x2a51d428e59ab52c14d9ab51d8c4cc2a6104cc461330a958961d8c476310e864cc2a0e8643a19⟩,
    ⟨0,0x20e1590a443e3892d421f16a0b5000,0x28d24728a30f2633b74413b232b3422fc33f3c431801d0a70183f73b13f402a3cd0d215c05d01705a0df0331871120cc10f1940e81c71811c424927c2362793312eb3e6,512,0x270ce438de2ce337154a84a0f85d32903388cdc554a9d12a742a128a84a0f85d2a740f85c3e17⟩,
    ⟨0,0x3f13603b213207c2fc0ce34505b000,0x7213f0fd0b31cf14b0921e724f2b93551fb3441d421502416b3bb1a10f01a918918f1353703d311d1ac3530e701c1483eb1940603b920d01928e1f510b3d71df230133,512,0x800b14a985aa08e03926870a02e208acfe521a0294a9822854822b2d8ccb633208ac680a1a028680a⟩,
    ⟨0,0x43a3c20993291b802619901c368000,0x1cd1d31c40f917a14a16b2781723e92563090ba33620e0b326a41702b00c0851b44561221ab1ca30425d27c02511b36307437d09834305921d16334740107918513f023,256,0xe01f6f096607fecd6f097f755c388377e01f5c385b5a3f3b3f3b3f3b2a182a182a18⟩,
    ⟨0,0x6116203b08704c0c202609c076000,0x2e1bf19900842e2da29f45402e3002c72c714e02e40d3033004292c728c02e4542c53002b427900842e28c2c73a31d445d1c400345d15e3ee1c43c90221fa184022379,512,0xf8414689cac1b9a260a82e3e105668622024a82e280d49e0322024880921820a0351303c4c0f⟩,
    ⟨0,0x1943d71b73fa1da41d1fd440220000,0x18a4122d73d20500530f60080913aa1cf09418f2702733162281673ef2b43af02d0300d33871ac07116c24d2501443cc29138c00a36418904e1491213a926e3411660fe,512,0x5a208334d425654190fe62228d542562b87c5a2030084cc4f228d48a3516880c021168805a20⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g35 : {ds : List Certificate // batch [1129,1151,1153,1163,1171,1181,1187,1193] ds=true} :=
  ⟨[
    ⟨0,0x1924562b110c3d022b08634a1a5000,0x17530f4570a72790793463340a131a04b19324c41e21e0820700561f03383f115a3c32271fb39507412d2ff0ff3a00d12192d203b0dc2763be00e28141b0fa426157162,512,0x2a11daea41e82f3e601d88daea41d88d826723078a8471d88d6c661e82c7a0b1d88c622e188b8622e⟩,
    ⟨0,0x1e1223f641410930b2872f21aa000,0x1870c808e0152e30911ca0ce1b30c636c41f39d06639909506523c1f81a729c3323680ac09c22d07a1f218c26b00f3803b60800b938d2361f91a53f845f2233a600f150,512,0x1b2b245a2b2ad178aee36ec360c9041261a58b63633864ce1910858fe2933864fe2933864ce19108584216⟩,
    ⟨0,0x2762301ea1a415e1180d208c046000,0x3f32223b403621229723d0173334392683fa07c2582dd28305d47f2ae4400c229e3232c90442f40051082e436908a33a04b14e32a0d03800911941163c60d715c40c1a2,512,0x1b82865af6f15e5586d125a2903902314c8d8a40e420710a793f0d4bc17429e4bc17290390a7929038a40e⟩,
    ⟨0,0x43437f40928b0ad2e225e28a084000,0x1c31e620d1ca0972ce20910c12e17732b15136e2cb2bc1aa2130bc1a92720b924a0b902a06e2d74512cf2e701907700a0440f618a34328d07c1b63070b910027e2ac116,512,0xba53519c9587c6e9fd587c2583ca441850e8960f618d45c2a2583c5c2a170a8960f170a85c2a⟩,
    ⟨0,0x3f61ff0082a40ad3491523ee1f7000,0x3c804232f09d28d3641ca3e61da12c2390932944840c83c114a32343028a48b1e82bf1250871944811ef3df02327e38b1e53e61434750ef3dc14a1d92e61403d004a134,512,0x742863255569361e63622094a9791a1040042b8c0ae303314d5847250455847100109411100104004⟩,
    ⟨0,0x1f044920545e21a47322f488244000,0xea30f08746a0f700911039730e32e0b62cb21133b24d35413e0d52fa0724550e24910fb3190a12b61fc3262380c02e505d4400cd30408c2a11e70ab2d00482ef077096,512,0x1ca52518ad18848f925462b28818ee623796ce00d1780ca20628818a2061780ca206128484a12⟩,
    ⟨0,0x15613010a0e40be09807204c026000,0xe711e3db42342405e49a10a06610d14440144944a08401d13013316a42746f4700aa04315919044d4954960d017f1b64730180191a51dc49903e1cb20201c1f1228217,512,0xc2179665ce5a0968965a258e86d5a258c8523a955665c5ca2498023214898022a140c852170145c05⟩,
    ⟨0,0x7417941a04a0f94070200c20d9000,0x11911948e16b1c409f04913d0bc11939c0e23730a735f0d60660971ac1da2052231020ee12c27b00f0be0151770dc49106b11816e2830d21d50d30110061f10cf1e1008,512,0x6dabcf261c1464e44c3684cf2613684c520d56118b22f6dabcda132c8bcda1314834b22f14834520d⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g36 : {ds : List Certificate // batch [1201,1213,1217,1223,1229,1231,1237,1247] ds=true} :=
  ⟨[
    ⟨0,0x4383c03482d02581e01680f0078000,0xb530b33e3721823dc12312102912d3833b63ea1fa45419b1991a53fb42e46227201b21321d4734a60292ea09329503a06d0a136230d0b20e511938512a15d3fd1a2475,512,0x9f9ec8e177525db41f2e0f88e172e0f89a0e849188e17421e492352385c92351489c8e171489c5227⟩,
    ⟨0,0x4b131e18b4b532218f4b9326193000,0x2ef0741142ee16a19131b0631644822072a74812fd3244ae1f615839a43a1574904b71842eb0701102ea16618d47e2032a347d2f91543964361532e706c10c47a1ff150,512,0x1222b7bb222ae7230654228488ac8c1917885a047321848a3a228e88c19178848a3a178848c19178845e21⟩,
    ⟨0,0x9a32d0ff3921643f71c945c22e000,0xb12d47637516c0af23300e06f23935b1e30e239a2dd46123c4670c841131010704a1ce1d42f617e07d3352784020633ac2ab0a216f29111901839d4bf34710a22c338,512,0x7008492091e4a4201a126f1c0210806280ed34181c0216c11228b070081c0208a2c1c02070081c0207008⟩,
    ⟨0,0x4263b033a2c424e1d81620ec076000,0x2002a42d52a83d119b1da25714a27631a34b31e4472112502cd2ec3903c13944bd2872c636240643740a06c2fd3d847c4ad4800e244e02b05c02f4c40a10d20731170e9,512,0x1dc2eaccaa94a93407530731582cd01d3d8d56617298e0bc480f868a6381582c3e1a1582ca6380f8683e1a⟩,
    ⟨0,0x10d3ed43d2314223923e24cc13a000,0x4213d83d212b46323201706c4182ad15725927a1fb1df49905e38c2b80e122a2a909f02d39d29f33d0242fe2a80d82e617041e05130821e40e1e51ce1a11e00ab1230e3,256,0x510962338e60b78190175109b7814a3cc3a251094a3c5d58262051095d585109262026202620⟩,
    ⟨0,0x22d38e1ee2ce4a91473603cd067000,0x38f01447e30745839a2da4a50f731921808340a25f3431ec07d49f3c547535a19d46e07c10b38e27b3230a02550a20c82dc03a0021f63a415701211f1e01d51d5184480,512,0x508516e5658224661db4a49608948964e4583c00c661d270c4f003110089c3111008f003110084402⟩,
    ⟨0,0x2fa1093ed1fc00b2ef0fe3e21f1000,0x3f72403242942c82443113a30a61134310404854b943502d0bf30414d2311a11d515121e02033e4223923c634221105a13e0ae0e240224b32f29f11e43c04b30f15802b,256,0xae21a68f7b63df9c907a7b63360cba797b63734a7b63360c7b637b635410360c360c360c⟩,
    ⟨0,0x2443710d631a3c812d29b4881ed000,0x9924c2a324c4902a22a22f90071751cc1753b924c24c2a349041017541024c3340080082594101d80080f000811e04224c1d81f51f50080082dd2a238624b05e05e05e,512,0x2410f350f0f46518850f4652703d28033288c6214210949c0f188508425188509c0f188506214⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g37 : {ds : List Certificate // batch [1249,1259,1277,1279,1283,1289,1291,1297] ds=true} :=
  ⟨[
    ⟨0,0x44d2c71d71770de21039744b005000,0x31a3dd37d18f16b20a2b215109826c4de3074262e72e227032538447b47d3603bb00e0664c04273f43d40f60a70f844d24814b00f44237d2e407225f01f1941880e303e,512,0xbdd31ac2d29130e64b8c3fca44c52045ac2d3a14ce64b218f8a44c3992c863e18880a44c188806220⟩,
    ⟨0,0x3332d827d2221c716c1110b605b000,0x2f42744803b34954b54942631d434f2cf4db40e0050250042be3aa32a04b46906008005f4053850a64c40bb0db4603e01010341164bb43b15c08f02b4961b70860060e1,256,0x9a109e3b4216f5819a109e3b5c0f992499244216421699245c0f42164216992442164216⟩,
    ⟨0,0x3073822f14c139824e1ef39e18c000,0x2ee23b2d029e23b4142cb25320e2b42631aa1a71df25938905d36621623b2132e24bf2601fc3e913620619c06c47b2182443c52b331241b03e04e32538140216d1b61b4,256,0xdbb06c30452fdbb0b29d70476c303201b10a6c30452f63046c30452f6304452f6c3032013201⟩,
    ⟨0,0xd02ac4000871b711a0410d90dd000,0x32625343008a46f47645d47b46b18935049f0750ad43207735d28b43820414e4394f52fb0964134bf0fd06e12041b3530cf0de40403b00b11116a00a4590e40f507c164,512,0x1a6364a8b2108fa5bd5064482b712a2c23804b03c419117c1c238046e2e238048e01238046e2e1b8b86e2e⟩,
    ⟨0,0x3201aa0343c124b0d54622ec176000,0x21a26016f33324a3763a121b0563903d62e54a93c04ec01439100304945b11c03315f18a1791bf0ce2921a92d52ef33524440831f4654ab3ba07b0d811e02d24e2943c4,512,0x1244d2790140719d0e1b65d632749e40428088e2d2790140711b0989e401b0986c261b0989e401b0986c26⟩,
    ⟨0,0x1270774d04203702c02101600b0000,0x9b05340746047507806e3ee08514b1034b700701c12811e49e1fb1b305e0b70cc1d81ce2ab26310e16717c28835b3131be21722c40b3c326e2c74bb47331e06201a112,512,0xec6d55995d6928ebf216153b1b45a0a208d15099559945a0a228788234168285a0a208d08a1e168285a0a⟩,
    ⟨0,0x3ec2ed1ee0ef4fb3fc2fd1fe0ff000,0x33b45c44d0182a63fa17348108b43a0500411173a54f927207502e14f1402164a40ed37112d24e23f3150981ec22c34d33e41419732b44c43d00842a04003101e13f11d,256,0x9945a703764b9945a70399457f1d8b099945764b651699453b157f1d65163819994538193819⟩,
    ⟨0,0x1201000e00c00a008006004002000,0x2620f03907f0c61302031cc0d202821103b0810c81322051ce02a21303d0830ca13420702c21503f0850cc13602e2170410870ce03021904308903221b04503421d036,256,0x6a34d06dc241c241e1956a343836cd314919655e5d224919491938365d224919491938363836⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g38 : {ds : List Certificate // batch [1357,1363,1591,1711,1739,2021,2183,2537] ds=true} :=
  ⟨[
    ⟨0,0x3c12ea03b32536039b09c0762c4000,0x3422eb34207e0432852b028c06240d4b21401b64b235c11a11a0df2e60a43a321451324f4771054b23d211a32143c1ee0a43a30df1b32ab3683d236805d11a4d842a28a,256,0xbf849a79f982410feac3260f2c156227632d4b102d2841262c152c152c154126260f260f⟩,
    ⟨0,0x2f819648e1d636c5241672892b8000,0x4463d937e25f26441734c17b3d223c29d3bf47304226b3be17e3f51e82810ce34c29d2b04fb0b146e2812b000246e46e0ce23c29d1ad0a72df1d83ed26b4734732df078,512,0x9043d6c5962af4de1178a08f84d22054d02e4491060252a828aa0a22054881518094aa0a180946025⟩,
    ⟨0,0x4754a016c19740643132e30360c000,0x1cb3036091c51d85d75d72201a66092d81d819a5ac5d71a61f54d44264af4af52908900f4af3fb4fe4af00f05e23a4af33b5f62473104af2475cb33d47214116c472034,256,0x8415632ba565c832841584153409632b5e073409632b5e07632b34095e0718161816⟩,
    ⟨0,0x3da4b153c0c61ed1624262c4588000,0x3792d750a2f75855850380142d84db5eb5830195662202a256621763d17658542342358560f4044042a260b04817b5665660484e428b54f28b0023ed28b0c11290c114d,256,0x3827d4232606c514d997220c4e495d4826065d485d484e4926065d48220c220c⟩,
    ⟨0,0x5f43128a20664c21b5243c2128000,0x4563674d56704b31ac57e5fd3531031c04561284a04a529e29b5fd44564c4421285fd4a045657e35330c4c90050805910de5b32751ab3190de1bc3632750105a40043ea,512,0x13029848aca63449890be2541950bc2f1903cb415298d0640f2d054640f20044b4151903c640f⟩,
    ⟨0,0x1d665f1806b52044892854df78f000,0x1c461013449d1f36203c632049d18a13141c01421862641c1f371641c41c7537a34f33204f96261417a37a33c63605635e43605e63613073602de08505956410730a001,512,0x3e6ee9043cd2599018c561e5919d5a2c771ed200f2f824d2594803cf66d2f825200f15878561e⟩,
    ⟨0,0x3754d714d0b65c82037f047b715000,0x52278e52032709a09a4854855193972d20632ad2ad44a44a3b63382c21da7a241a7483977d87b842e3131c63271c63137a32a600e09a48568b48509e48548540f40f40f,1024,0xa19ff5bc47594d52241a3bc8a30c392683e2085d3b8104f8622202b0d4151502f2202b2241a0d4152202b0d4150d415⟩,
    ⟨0,0x70b4b14058660d71012af65f588000,0x5465468806265f739d2ec46484f54688092657657653b64695124392c5f76a35f25e79d21919e20a592c9d21869617419d287a10e8eb5765a19453c84ca86e56f87a0c0,1024,0x81c691e4241f8432fc8413c241e44f14c181a42e1e44f1e42413c241e44f1e44f14c1813c241e44f0f8030f803⟩], by decide +kernel⟩

set_option maxRecDepth 16000 in
private def g39 : {ds : List Certificate // batch [2773] ds=true} :=
  ⟨[
    ⟨0,0x103eb1629e985c9836fa760289000,0x2271794eb11bac9aca4ee0523ff8157db1790523ff3766ee6ef0ef4b02db2dba649779776fe9c58d621784d0f127d27d7742db2db27d1763892db1792db612466001977,512,0x65afcb82dfdd2996bf2d88108554e03c9a2b421554415380b0e02c4e03cb620268ad380f1f00c7c03⟩], by decide +kernel⟩

def moduli : List ℕ := [16,20,22,25,28,31,32,38,40,41,44,46,49,52,53,55,56,58,61,64,65,67,68,71,73,74,76,77,79,83,85,86,88,89,91,92,94,95,97,101,103,104,107,109,113,115,116,118,119,121,125,127,128,131,133,136,137,139,143,145,148,149,151,152,157,161,163,167,169,172,173,179,181,184,185,187,188,191,193,197,199,203,209,211,215,221,223,227,229,232,233,235,236,239,241,247,251,253,256,257,259,263,269,271,277,281,283,289,293,295,296,299,301,307,311,313,317,319,323,329,331,337,343,344,347,349,353,359,361,367,373,376,377,379,383,389,391,397,401,407,409,413,419,421,431,433,437,439,443,449,457,461,463,467,472,473,479,481,487,491,493,499,503,509,512,517,521,523,529,541,547,551,557,559,563,569,571,577,587,593,599,601,607,611,613,617,619,625,629,631,641,643,647,649,653,659,661,667,673,677,683,691,701,703,709,719,727,731,733,739,743,751,757,761,767,769,773,787,797,799,809,811,817,821,823,827,829,839,841,851,853,857,859,863,877,881,883,887,893,907,911,919,929,937,941,947,953,961,967,971,977,983,989,991,997,1003,1009,1013,1019,1021,1024,1031,1033,1039,1049,1051,1061,1063,1069,1073,1081,1087,1091,1093,1097,1103,1109,1117,1121,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1247,1249,1259,1277,1279,1283,1289,1291,1297,1357,1363,1591,1711,1739,2021,2183,2537,2773]

set_option maxRecDepth 16000 in
private theorem verified : ∀ q ∈ moduli, Good q := (joinGood (joinGood (joinGood (joinGood (joinGood (bundled g0) (bundled g1)) (joinGood (bundled g2) (joinGood (bundled g3) (bundled g4)))) (joinGood (joinGood (bundled g5) (bundled g6)) (joinGood (bundled g7) (joinGood (bundled g8) (bundled g9))))) (joinGood (joinGood (joinGood (bundled g10) (bundled g11)) (joinGood (bundled g12) (joinGood (bundled g13) (bundled g14)))) (joinGood (joinGood (bundled g15) (bundled g16)) (joinGood (bundled g17) (joinGood (bundled g18) (bundled g19)))))) (joinGood (joinGood (joinGood (joinGood (bundled g20) (bundled g21)) (joinGood (bundled g22) (joinGood (bundled g23) (bundled g24)))) (joinGood (joinGood (bundled g25) (bundled g26)) (joinGood (bundled g27) (joinGood (bundled g28) (bundled g29))))) (joinGood (joinGood (joinGood (bundled g30) (bundled g31)) (joinGood (bundled g32) (joinGood (bundled g33) (bundled g34)))) (joinGood (joinGood (bundled g35) (bundled g36)) (joinGood (bundled g37) (joinGood (bundled g38) (bundled g39)))))))

theorem all_gaps (b : ℕ) (h : b∈moduli) : ShortGap b := (verified b h).1
theorem all_small (b : ℕ) (h : b∈moduli) : CubicSmallModuli.handlesSmall b := (verified b h).2
end CubicShortGap.CertifiedMixedComponents

namespace CubicCompleteComponents

private theorem exactGap {q c n : ℕ} (hq : 0 < q) (hc : 0 < c) (hcop : c.Coprime q)
    (hbound : q+c*CubicSmallModuli.floorGap q ≤ n) (hg : CubicShortGap.ShortGap q) :
    CubicSmallModuli.Collision (c*q) n := by
  have hrem : (c%q).Coprime q := by
    change (c%q).gcd q = 1
    rw [← Nat.gcd_rec q c, Nat.gcd_comm]
    exact hcop
  obtain ⟨j,x,hj,hs,hx,hxq,hl⟩ := hg (c%q) (Nat.mod_lt c hq) hrem
  have hb : j ≤ CubicSmallModuli.floorGap q := by unfold CubicSmallModuli.floorGap; omega
  have hmul := Nat.mul_le_mul_left c hb
  have hp := Nat.mul_pos hc hj
  refine ⟨x,x+c*j,hx,by omega,by omega,?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  constructor
  · apply CubicShortGap.cubic_congr
    exact Nat.left_modEq_add_iff.mpr (dvd_mul_right c j)
  · have h : CubicShortGap.cubic x ≡ CubicShortGap.cubic (x+c%q*j) [MOD q] := hl
    exact h.trans <| CubicShortGap.cubic_congr <| ((Nat.mod_modEq c q).mul_right j).add_left x

/-- Each of the 313 listed components now works for every coprime positive
cofactor and every interval allowed by the original problem. -/
theorem collision {b c n q : ℕ}
    (hm : b ∈ CubicShortGap.CertifiedMixedComponents.moduli) (hb : 0 < b)
    (hc : 0 < c) (hcop : c.Coprime b) (hn : 15 ≤ n)
    (hpower : IsLeast {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n ≤ v} q)
    (hlt : c*b < q) : CubicSmallModuli.Collision (c*b) n := by
  have hg := CubicShortGap.CertifiedMixedComponents.all_gaps b hm
  by_cases small : c < 100
  · have row := CubicShortGap.CertifiedMixedComponents.all_small b hm c hc small hcop
    have he := CubicSmallModuli.endpoint_le (Nat.mul_pos hc hb) hn hpower hlt
    rcases row with h | ⟨x,y,hx,hxy,hy,hv⟩
    · exact exactGap hb hc hcop (h.trans he) hg
    · exact ⟨x,y,hx,hxy,hy.trans he,hv⟩
  · exact CubicShortGap.shortGap_collision hb (by omega) hcop
      (CubicSmallModuli.small_modulus_lt_nine hn hpower hlt) hg

end CubicCompleteComponents

namespace CubicTail

def tails : List ℕ := [1,2,4,5,7,8,10,11,13,14,17,19,23,26,29,34,35,37,43,47,59,70]

private def forallBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && forallBelow f k

private theorem below_sound {f : ℕ → Bool} {n i : ℕ}
    (h : forallBelow f n = true) (hi : i< n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [forallBelow,Bool.and_eq_true] at h
    by_cases he : i=n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

private def pair (bits s : ℕ) : ℕ := bits / 65536^s % 65536

private def tailRow (t K bits s : ℕ) : Bool :=
  let x := pair bits s % 256
  let j := pair bits s / 256
  decide (s.Coprime t → 0 < j ∧ j ≤ K ∧ 0 < x ∧ x ≤ t ∧
    (j=K → x=1) ∧ CubicShortGap.cubic x % t=CubicShortGap.cubic (x+s*j) % t)

private def earlyRow (t bits r : ℕ) : Bool :=
  let m := 3^r*t
  let x := bits / 4294967296^r % 65536
  let y := bits / 4294967296^r / 65536 % 65536
  decide (0 < x ∧ x < y ∧ y ≤ CubicSmallModuli.endpoint m ∧
    CubicShortGap.cubic x % m=CubicShortGap.cubic y % m)

private def solution (t : ℕ) : Prop :=
  ∀ (r n q : ℕ), 15 ≤ n →
    IsLeast {v : ℕ | (∃ i : ℕ, v=3^i) ∧ 3*n ≤ v} q →
    3^r*t < q → CubicSmallModuli.Collision (3^r*t) n

private theorem three_shift {D j x : ℕ} (hd : 3∣D) :
    CubicShortGap.cubic x ≡ CubicShortGap.cubic (x+D*j) [MOD 3*D] := by
  obtain ⟨v,rfl⟩ := hd
  apply Nat.ModEq.symm
  change ((x+3*v*j)^3+3*(x+3*v*j)) % (3*(3*v)) = (x^3+3*x) % (3*(3*v))
  have h : (x+3*v*j)^3+3*(x+3*v*j)= x^3+3*x + (3*(3*v))*(j*(x^2+3*v*j*x+3*v^2*j^2+1)) := by ring
  rw [h, Nat.add_mul_mod_self_left]

private theorem certified_tail {t K : ℕ} (a bits early : ℕ) (ht : 0< t ∧ t≤ 81 ∧ Nat.Coprime 3 t)
    (hk : K=3^a ∧ K≤ t) (rows : forallBelow (tailRow t K bits) t=true)
    (earlyRows : forallBelow (earlyRow t early) 5=true) : solution t := by
  intro r n q hn hq hlt
  by_cases hsmall : r < 5
  · have h := @below_sound (earlyRow t early) 5 r earlyRows hsmall
    simp only [earlyRow,decide_eq_true_eq] at h
    have bound := CubicSmallModuli.endpoint_le (Nat.mul_pos (Nat.pow_pos (by decide)) ht.1) hn hq hlt
    exact ⟨_,_,h.1,h.2.1,h.2.2.1.trans bound,h.2.2.2⟩
  · obtain ⟨k,rfl⟩ : ∃ k, r = 5+k := ⟨r-5,by omega⟩
    let D := 3^(4+k)
    have hp : (3:ℕ)^(5+k)=3*D := by dsimp [D]; rw [show 5+k=4+k+1 by omega, pow_succ, Nat.mul_comm]
    have hd : 3 ∣ D := by
      dsimp [D]; rw [show 4+k=k+3+1 by omega,pow_succ]; exact dvd_mul_left 3 _
    have hdge : t ≤ D := by
      have hz : 1 ≤ (3:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      dsimp [D]; rw [pow_add]; change t ≤ 81*3^k; omega
    have hD : 0< D := Nat.pow_pos (by decide)
    have hc : D.Coprime t := ht.2.2.pow_left _
    have hmod : (D%t).Coprime t := by
      change (D%t).gcd t=1
      rw [← Nat.gcd_rec t D, Nat.gcd_comm]
      exact hc
    have raw := @below_sound (tailRow t K bits) t (D%t) rows (Nat.mod_lt _ ht.1)
    simp only [tailRow,decide_eq_true_eq] at raw
    obtain ⟨hj,hjK,hx,hxt,heq,hit⟩ := raw hmod
    let j := pair bits (D%t)/256
    let x := pair bits (D%t)%256
    change 0 < j at hj
    change j ≤ K at hjK
    change 0 < x at hx
    change x ≤ t at hxt
    change (j=K → x=1) at heq
    have hlim : D*K < n := by
      have hform : 3*(D*K) = 3^(5+k+a) := by
        rw [hk.1,pow_add,hp]; ring
      by_contra hnlt
      have hv : 3*n ≤ 3*(D*K) := by omega
      have low := hq.2 (show 3*(D*K) ∈ {v : ℕ | (∃ i : ℕ, v=3^i) ∧ 3*n ≤ v} from ⟨⟨_,hform⟩,hv⟩)
      have bound := Nat.mul_le_mul_left (3*D) hk.2
      rw [hp] at hlt
      rw [← Nat.mul_assoc] at low
      omega
    have hy : x+D*j ≤ n := by
      by_cases he : j=K
      · rw [heq he,he]; omega
      · have hl := Nat.mul_le_mul_left D (show j+1 ≤ K by omega)
        rw [Nat.mul_add_one] at hl
        omega
    refine ⟨x,x+D*j,hx,Nat.lt_add_of_pos_right (Nat.mul_pos hD hj),hy,?_⟩
    rw [hp]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (ht.2.2.mul_left hc)).mp
    refine ⟨three_shift hd,?_⟩
    exact (show CubicShortGap.cubic x ≡ CubicShortGap.cubic (x+(D%t)*j) [MOD t] from hit).trans
      (CubicShortGap.cubic_congr (((Nat.mod_modEq D t).mul_right j).add_left x))

-- Generated finite witnesses.
private theorem tail1 : solution 1 :=
  certified_tail (K := 1) 0 0x101 0x1c0001000a0001000400010004000100020001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail2 : solution 2 :=
  certified_tail (K := 1) 0 0x1010000 0x1c0001000a0001000400010004000100020001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail4 : solution 4 :=
  certified_tail (K := 3) 1 0x101000001030000 0x1c0001000c0003000400010004000100030001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail5 : solution 5 :=
  certified_tail (K := 3) 1 0x1020201020201010000 0x380002000b0002000700010007000100020001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail7 : solution 7 :=
  certified_tail (K := 3) 1 0x202010201050102010502050000 0x380002000e0005000500020005000200050002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail8 : solution 8 :=
  certified_tail (K := 3) 1 0x1040000010400000101000001030000 0x1c0001000c0003000400010004000100030001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail10 : solution 10 :=
  certified_tail (K := 9) 2 0x102000002020000000000000201000001010000 0x380002000b0002000700010007000100020001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail11 : solution 11 :=
  certified_tail (K := 9) 2 0x1030206010601060202020301020103020201020000 0x39000300180006000600030006000300030002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail13 : solution 13 :=
  certified_tail (K := 9) 2 0x107010502060306030501060107030303070207010301060000 0x21000600210006000d0007000d000700050003 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail14 : solution 14 :=
  certified_tail (K := 9) 2 0x2020000010500000105000000000000010200000102000002050000 0x380002000e0005000500020005000200050002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail17 : solution 17 :=
  certified_tail (K := 9) 2 0x4050205020b01050109010b01010301030b010b0105010401010205020104010000 0x1c0001001c0001000b0005000b000500050001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail19 : solution 19 :=
  certified_tail (K := 9) 2 0x20a010a030a01040201020101080104010a0101010f01010208020a010f0301010802080000 0x2a000f000a0001000a0001000a000100080001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail23 : solution 23 :=
  certified_tail (K := 9) 2 0x30b0208010b010801060301010b0101020101100310030601060206011001040306010101040108020403080000 0x1f000400180006000b0008000b000800060001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail26 : solution 26 :=
  certified_tail (K := 9) 2 0x1070000020600000305000001070000030700000103000000000000010500000306000001060000030300000207000001060000 0x21000600210006000d0007000d000700050003 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail29 : solution 29 :=
  certified_tail (K := 27) 3 0x30903080109020e010e0108010c010e020804130113010202060502051302090113010804080213010601050102010902060106030203060000 0x59000800250013000800020008000200080002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail34 : solution 34 :=
  certified_tail (K := 27) 3 0x4050000020b00000109000001010000030b0000010500000101000002010000000000000205000001050000010b000003010000010b0000010400000205000004010000 0x1c0001001c0001000b0005000b000500050001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail35 : solution 35 :=
  certified_tail (K := 27) 3 0x4100210031001100000041a00000202011000000102021a02070000000001020302031501150000000002100202011a000001070215000004020000010c0307020c040c0000 0x38000200100007001000070010000700070002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail37 : solution 37 :=
  certified_tail (K := 27) 3 0x20f010f010a010d0115010f0315021002060114030902070114031506100110020701060119020a01150615031001070214030d010a0219021503100109011001090107010d020d0000 0x2f0014002b0019000a0007000a0007000a0007 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail43 : solution 43 :=
  certified_tail (K := 27) 3 0x108011501140413041c0315021402130215021c0111051e010d0114021e0113011e01150314011c011c0107010803060103010d0103020d0106011e050d010602080203020302060303040804030111011301070000 0x2e001300150003001400110014001100080007 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail47 : solution 47 :=
  certified_tail (K := 27) 3 0x1060409031a02090504020f021d0109011a03240101010f0111011d0224010501060225010903110103011a020502060104011d030401250201012401240206010f010401030125030601110101020f0203051a02010311040101050000 0x620011001a0011000f0003000f000300060005 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail59 : solution 59 :=
  certified_tail (K := 27) 3 0x10d061a030f031a0113021a011a0224010f02020222011a02030110030201240114020f020d0102012201220126040c0129010301060329020c020d03100126012401100422010f010c010d01290222022601030114031001020224010e020c0229010602140113020e010e030e0306060e010c0000 0x410026000f0006000f0006000f0006000d000c (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem tail70 : solution 70 :=
  certified_tail (K := 27) 3 0x41000000310000000000000000000000110000001020000020700000000000003020000011500000000000002020000000000000215000004020000010c0000020c0000000000000210000001100000041a00000202000000000000021a00000000000001020000031500000000000002100000011a000001070000000000000000000003070000040c0000 0x38000200100007001000070010000700070002 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem collision {t r n q : ℕ} (ht : t ∈ tails) (hn : 15 ≤ n)
    (hq : IsLeast {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n ≤ v} q) (hlt : 3^r*t < q) :
    CubicSmallModuli.Collision (3^r*t) n := by
  simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tail1 r n q hn hq hlt
  · exact tail2 r n q hn hq hlt
  · exact tail4 r n q hn hq hlt
  · exact tail5 r n q hn hq hlt
  · exact tail7 r n q hn hq hlt
  · exact tail8 r n q hn hq hlt
  · exact tail10 r n q hn hq hlt
  · exact tail11 r n q hn hq hlt
  · exact tail13 r n q hn hq hlt
  · exact tail14 r n q hn hq hlt
  · exact tail17 r n q hn hq hlt
  · exact tail19 r n q hn hq hlt
  · exact tail23 r n q hn hq hlt
  · exact tail26 r n q hn hq hlt
  · exact tail29 r n q hn hq hlt
  · exact tail34 r n q hn hq hlt
  · exact tail35 r n q hn hq hlt
  · exact tail37 r n q hn hq hlt
  · exact tail43 r n q hn hq hlt
  · exact tail47 r n q hn hq hlt
  · exact tail59 r n q hn hq hlt
  · exact tail70 r n q hn hq hlt

end CubicTail

namespace CubicFactorClassification

open CubicShortGap.CertifiedMixedComponents (moduli)
open CubicTail (tails)

def exceptions : List ℕ := [2,4,5,7,8,11,13,17,19,23,29,37,43,47,59]

def Large (b : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ p≠3 ∧ 0< e ∧ b=p^e ∧ 1300< b

def Component (m : ℕ) : Prop :=
  ∃ b c : ℕ, (Large b ∨ b∈moduli) ∧ m=c*b ∧ c.Coprime b

private def loop (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | lo,n+1 => f lo && loop f (lo+1) n

private theorem loop_sound {f : ℕ→Bool} {i : ℕ} (n : ℕ) {lo : ℕ} (h : loop f lo n=true)
    (hl : lo≤ i) (hh : i< lo+n) : f i=true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [loop,Bool.and_eq_true] at h
    by_cases he : i=lo
    · simpa [he] using h.1
    · exact ih h.2 (by omega) (by omega)

private def smallPrimeClass (b : ℕ) : Bool :=
  decide (IsPrimePow b → ¬3∣b → b ∈ exceptions ∨ b ∈ moduli)

private theorem domains {b : ℕ} (hb : b≤ 1300) (hp : IsPrimePow b) (h3 : ¬3∣b) :
    b ∈ exceptions ∨ b ∈ moduli := by
  have hc : smallPrimeClass b=true := by
    by_cases h0 : b < 325
    · exact @loop_sound smallPrimeClass b 325 0 (by decide +kernel) (Nat.zero_le _) (by omega)
    by_cases h1 : b < 650
    · exact @loop_sound smallPrimeClass b 325 325 (by decide +kernel) (by omega) (by omega)
    by_cases h2 : b < 975
    · exact @loop_sound smallPrimeClass b 325 650 (by decide +kernel) (by omega) (by omega)
    exact @loop_sound smallPrimeClass b 326 975 (by decide +kernel) (by omega) (by omega)
  exact (of_decide_eq_true hc) hp h3

private def smallHit (m d : ℕ) : Bool := decide (m=m/d*d ∧ (m/d).Coprime d)

private def extendCheck (b t : ℕ) : Bool :=
  if b.Coprime t then decide (b*t ∈ tails) || moduli.any (smallHit (b*t)) else true

private theorem all_extensions : exceptions.all (fun b => tails.all (extendCheck b))=true := by
  decide +kernel

private theorem extend {b t : ℕ} (hb : b∈exceptions) (ht : t∈tails) (hc : b.Coprime t) :
    Component (b*t) ∨ b*t ∈ tails := by
  have hout := List.all_eq_true.mp all_extensions b hb
  have hf := List.all_eq_true.mp hout t ht
  simp only [extendCheck,if_pos hc,Bool.or_eq_true,
    decide_eq_true_eq,List.any_eq_true] at hf
  rcases hf with ht' | ⟨d,hd,hh⟩
  · exact Or.inr ht'
  · exact Or.inl ⟨d,b*t/d,Or.inr hd,of_decide_eq_true hh⟩

private theorem lift_component {d m : ℕ} (hd : d.Coprime m) (h : Component m) :
    Component (d*m) := by
  obtain ⟨b,c,hb,rfl,hcb⟩ := h
  exact ⟨b,d*c,hb,(Nat.mul_assoc _ _ _).symm,
    (hd.coprime_dvd_right (dvd_mul_left b c)).mul_left hcb⟩

private theorem three_free (m : ℕ) : ¬3∣m → Component m ∨ m∈tails := by
  induction m using Nat.recOnPrimePow with
  | zero => simp
  | one => exact fun _ => Or.inr (by decide)
  | prime_pow_mul m p e hp hpd he ih =>
    intro h3
    have h3m : ¬3∣m := fun h => h3 (dvd_mul_of_dvd_right h _)
    have h3b : ¬3∣p^e := fun h => h3 (dvd_mul_of_dvd_left h _)
    have hp3 : p≠3 := by
      rintro rfl
      exact h3b (dvd_pow_self _ he.ne')
    have hc : (p^e).Coprime m := (hp.coprime_iff_not_dvd.mpr hpd).pow_left _
    rcases ih h3m with h | ht
    · exact Or.inl (lift_component hc h)
    · by_cases large : 1300 < p^e
      · exact Or.inl ⟨p^e,m,Or.inl ⟨p,e,hp,hp3,he,rfl,large⟩,Nat.mul_comm _ _,hc.symm⟩
      · have pp : IsPrimePow (p^e) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩
        rcases domains (by omega) pp h3b with hex | hg
        · exact extend hex ht hc
        · exact Or.inl ⟨p^e,m,Or.inr hg,Nat.mul_comm _ _,hc.symm⟩

/-- Every positive modulus either has a full useful coprime component, or is
a power of three times one of the 22 tabulated terminal cofactors. -/
theorem classify {m : ℕ} (hm : 0< m) :
    Component m ∨ ∃ r t : ℕ, t∈tails ∧ m=3^r*t := by
  let t := m / 3^(m.factorization 3)
  have hprod : 3^(m.factorization 3)*t=m := Nat.ordProj_mul_ordCompl_eq_self m 3
  have h3 : Nat.Coprime 3 t := Nat.coprime_ordCompl (by decide) hm.ne'
  rcases three_free t (Nat.prime_three.coprime_iff_not_dvd.mp h3) with h | ht
  · exact Or.inl (hprod ▸ lift_component (h3.pow_left _) h)
  · exact Or.inr ⟨_,t,ht,hprod.symm⟩

end CubicFactorClassification

namespace CubicFactorClassification

/-- After the checked small-component and terminal families, the only remaining
case is a coprime factorization with one complete non-three prime power above 1300. -/
theorem reduce_to_large_prime_power {m n q : ℕ} (hm : 0< m) (hn : 15≤ n)
    (hq : IsLeast {v : ℕ | (∃ j : ℕ, v=3^j) ∧ 3*n≤ v} q) (hlt : m< q)
    (large : ∀ p e c : ℕ, p.Prime → p≠3 → 0< e → 1300< p^e → 0< c →
      c.Coprime (p^e) → c*p^e=m → CubicSmallModuli.Collision m n) :
    CubicSmallModuli.Collision m n := by
  rcases classify hm with ⟨b,c,hb,hf,hc⟩ | ⟨r,t,ht,hf⟩
  · rcases hb with ⟨p,e,hp,hp3,he,rfl,hpe⟩ | hgood
    · exact large p e c hp hp3 he hpe (by by_contra! h; simp_all) hc hf.symm
    · have hb : 0< b := by by_contra! h; simp_all
      have hcp : 0< c := by by_contra! h; simp_all
      subst m
      exact CubicCompleteComponents.collision hgood hb hcp hc hn hq hlt
  · subst m; exact CubicTail.collision ht hn hq hlt

end CubicFactorClassification
end


section
/-!
# The prime Kloosterman–Weil bound

Copyright (c) 2026 Charlie Dorsey (Raccoon Labs).
Released under the Apache License 2.0. The complete license is reproduced below.
This memory-profile variant represents helper proofs by ordinary definitions of the same propositions.
Original package: Weil Bounds Toolkit, version 0.1.0, revision 7adcd23667b063ae54cc0e8707c89ce259e8fd31.
Source: https://github.com/charliedorsey/weil-bounds-toolkit/tree/7adcd23667b063ae54cc0e8707c89ce259e8fd31

Adaptation for Lean 4.33.1: concatenate the transitive prime-theorem sources
in dependency order, omit unused declarations and comments for the registry size cap, isolate scopes, omit
upstream audit commands, and apply the compatibility edits recorded with this port.
-/

section

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Polynomial

def hasseRootMultiplicityCriterion {F : Type*} [Field F]
    (h : F[X]) (x : F) (l : ℕ) :
    (X - C x) ^ l ∣ h ↔
      ∀ k < l, (hasseDeriv k h).eval x = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro hd k hk
    have := hd k hk
    simpa only [← taylor_apply, taylor_coeff] using this
  · intro hd k hk
    simpa only [← taylor_apply, taylor_coeff] using hd k hk

def card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

def pow_sub_dvd_hasseDeriv_mul_pow {F : Type*} [Field F]
    (f g : F[X]) {n k : ℕ} (hk : k ≤ n) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k g with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [show g * f ^ (n + 1) = (g * f ^ n) * f by ring]
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : ij.1 ≤ n
      · obtain ⟨u, hu⟩ := ih (g := g) hi
        rw [hu]
        by_cases hj : ij.2 = 0
        · simp only [hj, add_zero] at *
          simp only [hasseDeriv_zero']
          have hsub : n + 1 - ij.1 = (n - ij.1) + 1 := by omega
          rw [← hij]
          rw [hsub, pow_succ]
          refine ⟨u, ?_⟩
          ring
        · have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
          have hle : n + 1 - k ≤ n - ij.1 := by omega
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (pow_dvd_pow f hle) u)
            (hasseDeriv ij.2 f)
      · have hi' : ij.1 = n + 1 := by omega
        have hk' : k = n + 1 := by omega
        simp [hk']

def hasseDeriv_mul_pow_factor_degree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    ∃ u : F[X],
      hasseDeriv k (g * f ^ n) = f ^ (n - k) * u ∧
        u.natDegree + k ≤ g.natDegree + k * f.natDegree := by
  by_cases hD : hasseDeriv k (g * f ^ n) = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hD]
      simp
    simp only [natDegree_zero, zero_add]
    nlinarith
  · obtain ⟨u, hu⟩ := pow_sub_dvd_hasseDeriv_mul_pow f g hk
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hD
      rw [hu, hu0, mul_zero]
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hD
      simp [hg0]
    have hsource : k ≤ (g * f ^ n).natDegree := by
      by_contra hkn
      have hlt : (g * f ^ n).natDegree < k := Nat.lt_of_not_ge hkn
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
    have hdegree0 := natDegree_hasseDeriv_le (g * f ^ n) k
    have hdegree : (hasseDeriv k (g * f ^ n)).natDegree + k ≤
        (g * f ^ n).natDegree := by omega
    rw [hu, natDegree_mul (pow_ne_zero _ hf) hu0, natDegree_pow,
      natDegree_mul hg0 (pow_ne_zero _ hf), natDegree_pow] at hdegree
    have hn : n = (n - k) + k := by omega
    have hnmul : n * f.natDegree =
        (n - k) * f.natDegree + k * f.natDegree := by
      exact (congrArg (fun a : ℕ => a * f.natDegree) hn).trans
        (Nat.add_mul (n - k) k f.natDegree)
    rw [hnmul] at hdegree
    refine ⟨u, hu, ?_⟩
    omega

noncomputable def hassePowerQuotient {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) : F[X] :=
  Classical.choose (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

def hassePowerQuotient_spec {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      f ^ (n - k) * hassePowerQuotient f hk g :=
  Classical.choose_spec (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

noncomputable def hassePowerQuotientLinearMap {F : Type*} [Field F]
    (f : F[X]) (hf : f ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    F[X] →ₗ[F] F[X] where
  toFun := hassePowerQuotient f hk
  map_add' g h := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (g + h) * f ^ n = g * f ^ n + h * f ^ n by ring]
    rw [map_add]
    rw [hassePowerQuotient_spec f hk,
      hassePowerQuotient_spec f hk]
    ring
  map_smul' c g := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (c • g) * f ^ n = c • (g * f ^ n) by
      simp [smul_eq_C_mul]
      ring]
    rw [map_smul]
    rw [hassePowerQuotient_spec f hk]
    simp only [smul_eq_C_mul]
    rw [RingHom.id_apply]
    ring

def hassePowerQuotient_natDegree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    (hassePowerQuotient f hk g).natDegree + k ≤
      g.natDegree + k * f.natDegree := by
  obtain ⟨u, hu, hdeg⟩ := hasseDeriv_mul_pow_factor_degree f g hf hfdeg hk
  have heq : hassePowerQuotient f hk g = u := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk, ← hu]
  simpa only [heq] using hdeg

def prime_dvd_choose_mul_prime_pow
    {p : ℕ} (hp : p.Prime) (n j k : ℕ)
    (hk0 : 0 < k) (hk : k < p ^ n) :
    p ∣ (j * p ^ n).choose k := by
  induction n generalizing j k with
  | zero => simp at hk; omega
  | succ n ih =>
      letI : Fact p.Prime := ⟨hp⟩
      have hp0 : 0 < p := hp.pos
      have hmod := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (j * p ^ (n + 1)) k p inferInstance
      have hNmod : j * p ^ (n + 1) % p = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        rw [pow_succ]
        simpa [mul_assoc] using dvd_mul_left p (j * p ^ n)
      rw [hNmod] at hmod
      by_cases hkmod : k % p = 0
      · have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero hkmod
        have hkdiv0 : 0 < k / p :=
          Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp0
        have hkdiv : k / p < p ^ n := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa [pow_succ] using hk
        have hNdiv : j * p ^ (n + 1) / p = j * p ^ n := by
          calc
            j * p ^ (n + 1) / p = (j * p ^ n) * p / p := by
              simp only [pow_succ, mul_assoc]
            _ = j * p ^ n := by
              rw [mul_comm]
              exact Nat.mul_div_cancel_left _ hp0
        have hd := ih (j := j) (k := k / p) hkdiv0 hkdiv
        rw [hkmod, Nat.choose_zero_right, one_mul, hNdiv] at hmod
        exact Nat.modEq_zero_iff_dvd.mp
          (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
        have hchoose : (0 : ℕ).choose (k % p) = 0 :=
          Nat.choose_eq_zero_of_lt hkmodpos
        rw [hchoose, zero_mul] at hmod
        exact Nat.modEq_zero_iff_dvd.mp hmod

def hasseDeriv_X_mul_prime_pow_eq_zero
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk0 : 0 < k) (hk : k < p ^ n) :
    hasseDeriv k (X ^ (j * p ^ n) : F[X]) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  have hdvd : p ∣ (j * p ^ n).choose k :=
    prime_dvd_choose_mul_prime_pow Fact.out n j k hk0 hk
  have hcast : ((j * p ^ n).choose k : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).2 hdvd
  rw [hcast, zero_mul, monomial_zero_right]

def hasseDeriv_mul_X_mul_prime_pow
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk : k < p ^ n) (g : F[X]) :
    hasseDeriv k (g * X ^ (j * p ^ n)) =
      hasseDeriv k g * X ^ (j * p ^ n) := by
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · intro a ha hane
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases ha2 : a.2 = 0
    · exfalso
      apply hane
      ext <;> omega
    · have ha2pos : 0 < a.2 := Nat.pos_of_ne_zero ha2
      have ha2lt : a.2 < p ^ n := by omega
      rw [hasseDeriv_X_mul_prime_pow_eq_zero ha2pos ha2lt, mul_zero]
  · simp

end RML.ExpSum.Stepanov

end

section

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Module Polynomial

def IsScalarSquare {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ g : F[X], f = C c * g ^ 2

def isScalarSquare_of_sq_mul_eq_sq_mul_C
    {F : Type*} [Field F] {f r s : F[X]} {c : F}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (heq : r ^ 2 * f = s ^ 2 * C c) :
    IsScalarSquare f := by
  have hu : IsUnit (C c : F[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd0 : r ^ 2 ∣ s ^ 2 * C c := ⟨f, heq.symm⟩
  have hd : r ^ 2 ∣ s ^ 2 := (hu.dvd_mul_right).mp hd0
  have hrs : r ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := F[X]) (n := 2) (by norm_num)).mp hd
  obtain ⟨t, rfl⟩ := hrs
  refine ⟨c, hc, t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc
    r ^ 2 * f = (r * t) ^ 2 * C c := heq
    _ = r ^ 2 * (C c * t ^ 2) := by ring

abbrev StepanovCoefficientSpace (F : Type*) [Field F]
    (J d : ℕ) :=
  (Fin J → Polynomial.degreeLT F d) ×
    (Fin J → Polynomial.degreeLT F d)

def finrank_stepanovCoefficientSpace {F : Type*} [Field F]
    (J d : ℕ) :
    finrank F (StepanovCoefficientSpace F J d) = 2 * J * d := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d),
    Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ]
  simp
  ring

def exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

def X_card_pow_dvd_pow_card_sub_C_coeff_zero
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.coeff 0) := by
  rw [← FiniteField.expand_card f]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_expand (Fintype.card_pos) f]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hndvd : ¬ Fintype.card F ∣ n := by
      intro hdvd
      exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd hn)
    rw [if_neg hndvd, zero_sub, coeff_C]
    simp [hn0]

def X_card_pow_dvd_sq_mul_sub_sq_mul_C
    {F : Type*} [Field F] [Fintype F]
    {f r s : F[X]} (hqodd : Odd (Fintype.card F))
    (hd : X ^ Fintype.card F ∣
      r + s * f ^ ((Fintype.card F - 1) / 2)) :
    X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.coeff 0) := by
  let q := Fintype.card F
  let e := (q - 1) / 2
  have he : 2 * e + 1 = q := by
    rcases hqodd with ⟨t, ht⟩
    dsimp [q, e]
    omega
  have h1 : X ^ q ∣ (r + s * f ^ e) * ((r - s * f ^ e) * f) :=
    dvd_mul_of_dvd_left hd _
  have h1' : X ^ q ∣ r ^ 2 * f - s ^ 2 * f ^ q := by
    convert h1 using 1
    rw [← he]
    ring
  have hfrob := X_card_pow_dvd_pow_card_sub_C_coeff_zero f
  have h2 : X ^ q ∣ s ^ 2 * (f ^ q - C (f.coeff 0)) :=
    dvd_mul_of_dvd_right hfrob _
  have htotal := dvd_add h1' h2
  convert htotal using 1
  ring

def eq_zero_of_X_pow_dvd_of_natDegree_lt
    {F : Type*} [Field F] {P : F[X]} {q : ℕ}
    (hd : X ^ q ∣ P) (hdeg : P.natDegree < q) : P = 0 := by
  obtain ⟨u, rfl⟩ := hd
  by_cases hu : u = 0
  · simp [hu]
  have hx : (X ^ q : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul hx hu, natDegree_X_pow] at hdeg
  omega

def sq_mul_eq_sq_mul_C_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) ^ 2 * f - (s : F[X]) ^ 2 * C (f.coeff 0)) :
    (r : F[X]) ^ 2 * f = (s : F[X]) ^ 2 * C (f.coeff 0) := by
  have hrdeg : (r : F[X]).natDegree < d := by
    by_cases hr : (r : F[X]) = 0
    · simp [hr, hd]
    · exact (natDegree_lt_iff_degree_lt hr).2 (mem_degreeLT.1 r.2)
  have hsdeg : (s : F[X]).natDegree < d := by
    by_cases hs : (s : F[X]) = 0
    · simp [hs, hd]
    · exact (natDegree_lt_iff_degree_lt hs).2 (mem_degreeLT.1 s.2)
  have hleft : (((r : F[X]) ^ 2 * f).natDegree) < Fintype.card F := by
    calc
      _ ≤ 2 * (r : F[X]).natDegree + f.natDegree := by
        exact natDegree_mul_le.trans
          (Nat.add_le_add_right
            (natDegree_pow_le : ((r : F[X]) ^ 2).natDegree ≤
              2 * (r : F[X]).natDegree) _)
      _ ≤ 2 * (d - 1) + f.natDegree := by omega
      _ < _ := hsize
  have hright : (((s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) <
      Fintype.card F := by
    calc
      _ ≤ 2 * (s : F[X]).natDegree := by
        calc
          _ = (C (f.coeff 0) * (s : F[X]) ^ 2).natDegree := by rw [mul_comm]
          _ ≤ ((s : F[X]) ^ 2).natDegree := natDegree_C_mul_le _ _
          _ ≤ 2 * (s : F[X]).natDegree := by exact natDegree_pow_le
      _ ≤ 2 * (d - 1) := by omega
      _ ≤ 2 * (d - 1) + f.natDegree := Nat.le_add_right _ _
      _ < _ := hsize
  have hdeg : (((r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hleft hright)
  have hz : (r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0) = 0 :=
    eq_zero_of_X_pow_dvd_of_natDegree_lt hdiv hdeg
  exact sub_eq_zero.mp hz

def stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) + (s : F[X]) *
        f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have hcong := X_card_pow_dvd_sq_mul_sub_sq_mul_C hqodd hdiv
  have heq := sq_mul_eq_sq_mul_C_of_X_card_pow_dvd hd hsize r s hcong
  have hr : (r : F[X]) = 0 := by
    by_contra hr
    exact hnsq (isScalarSquare_of_sq_mul_eq_sq_mul_C hf0 hr heq)
  have hs : (s : F[X]) = 0 := by
    rw [hr, zero_pow (by norm_num), zero_mul] at heq
    have hc : (C (f.coeff 0) : F[X]) ≠ 0 := C_ne_zero.mpr hf0
    exact eq_zero_of_pow_eq_zero
      (mul_eq_zero.mp heq.symm |>.resolve_right hc)
  exact ⟨Subtype.ext hr, Subtype.ext hs⟩

def X_pow_dvd_first_fin_polynomial_block
    {F : Type*} [Field F]
    {J q : ℕ} (P : Fin J → F[X]) (i : Fin J)
    (hprev : ∀ j : Fin J, (j : ℕ) < i → P j = 0)
    (hsum : ∑ j : Fin J, P j * X ^ ((j : ℕ) * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + (i : ℕ) * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j _hj hji
    by_cases hji_lt : (j : ℕ) < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : (i : ℕ) < j := lt_of_le_of_ne
        (Nat.le_of_not_gt hji_lt) (fun h ↦ hji (Fin.ext h.symm))
      have hmul : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + (i : ℕ) * q < (j : ℕ) * q := by
        calc
          n + (i : ℕ) * q < q + (i : ℕ) * q :=
            Nat.add_lt_add_right hn _
          _ = ((i : ℕ) + 1) * q := by ring
          _ ≤ (j : ℕ) * q := hmul
      exact Nat.not_le_of_lt hlt
  · simp

noncomputable def stepanovAuxiliaryCore
    {F : Type*} [Field F] (f : F[X])
    (q J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
      X ^ ((j : ℕ) * q)

noncomputable def stepanovAuxiliary
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  f ^ l * stepanovAuxiliaryCore f q J d v

def stepanovAuxiliary_equation18
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) :
    stepanovAuxiliary f q l J d v =
      f ^ l * ∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
          X ^ ((j : ℕ) * q) := rfl

def stepanovAuxiliary_ne_zero
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {l J d : ℕ} (hf : f ≠ 0) (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (v : StepanovCoefficientSpace F J d) (hv : v ≠ 0) :
    stepanovAuxiliary f (Fintype.card F) l J d v ≠ 0 := by
  intro hzero
  have hcore : stepanovAuxiliaryCore f (Fintype.card F) J d v = 0 := by
    unfold stepanovAuxiliary at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hf)
  have hall : ∀ i : ℕ, (hi : i < J) →
      v.1 ⟨i, hi⟩ = 0 ∧ v.2 ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ii : Fin J := ⟨i, hi⟩
      have hprev : ∀ j : Fin J, (j : ℕ) < ii →
          ((v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) = 0 := by
        intro j hj
        obtain ⟨hr, hs⟩ := ih j hj j.isLt
        rw [hr, hs]
        simp
      have hdiv : X ^ Fintype.card F ∣
          (v.1 ii : F[X]) + (v.2 ii : F[X]) *
            f ^ ((Fintype.card F - 1) / 2) := by
        apply X_pow_dvd_first_fin_polynomial_block
          (fun j : Fin J => (v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) ii hprev
        exact hcore
      exact stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
        hd hqodd hsize hf0 hnsq (v.1 ii) (v.2 ii) hdiv
  apply hv
  apply Prod.ext
  · funext i
    exact (hall i i.isLt).1
  · funext i
    exact (hall i i.isLt).2

def stepanovAuxiliary_equation20
    {F : Type*} [Field F] {p n l J d k : ℕ}
    [Fact p.Prime] [CharP F p]
    (f : F[X]) (v : StepanovCoefficientSpace F J d)
    (hk : k ≤ l) (hkq : k < p ^ n) :
    hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v) =
      f ^ (l - k) * ∑ j : Fin J,
        (hassePowerQuotient f hk (v.1 j) +
          hassePowerQuotient f
            (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
              f ^ ((p ^ n - 1) / 2)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
  let e := (p ^ n - 1) / 2
  have hkle : k ≤ l + e := by omega
  have hsource : stepanovAuxiliary f (p ^ n) l J d v =
      ∑ j : Fin J,
        ((v.1 j : F[X]) * f ^ l + (v.2 j : F[X]) * f ^ (l + e)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
    rw [stepanovAuxiliary_equation18]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp [e]
    ring
  rw [hsource, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hasseDeriv_mul_X_mul_prime_pow hkq]
  rw [map_add]
  rw [hassePowerQuotient_spec f hk]
  rw [hassePowerQuotient_spec f hkle]
  have hexp : l + e - k = (l - k) + e := by omega
  rw [hexp, pow_add]
  dsimp [e]
  ring

def stepanovQuotient_equation21
    {F : Type*} [Field F] (f : F[X])
    (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {d N k : ℕ} (hd : 0 < d) (hk : k ≤ N)
    (g : Polynomial.degreeLT F d) :
    (hassePowerQuotient f hk g).natDegree + k <
      d + k * f.natDegree := by
  have hgdeg : (g : F[X]).natDegree < d := by
    by_cases hg : (g : F[X]) = 0
    · rw [hg, natDegree_zero]
      exact hd
    · exact (natDegree_lt_iff_degree_lt hg).2
        (Polynomial.mem_degreeLT.1 g.2)
  exact (hassePowerQuotient_natDegree f g hf hfdeg hk).trans_lt
    (Nat.add_lt_add_right hgdeg _)

noncomputable def stepanovConstraintPolynomial
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (q l J d k : ℕ) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    (hassePowerQuotient f hk (v.1 j) +
      C a * hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
      X ^ (j : ℕ)

def stepanovConstraintPolynomial_natDegree
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    {q l J d k : ℕ} (hd : 0 < d) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovConstraintPolynomial f a q l J d k hk v).natDegree <
      d + k * (f.natDegree - 1) + J := by
  have hbase : d + k * (f.natDegree - 1) + k =
      d + k * f.natDegree := by
    have hm' : f.natDegree - 1 + 1 = f.natDegree := by omega
    calc
      d + k * (f.natDegree - 1) + k =
          d + (k * (f.natDegree - 1) + k * 1) := by omega
      _ = d + k * ((f.natDegree - 1) + 1) := by rw [Nat.mul_add]
      _ = d + k * f.natDegree := by rw [hm']
  unfold stepanovConstraintPolynomial
  have hsum : (∑ j : Fin J,
      (hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) * X ^ (j : ℕ)).natDegree ≤
      d + k * (f.natDegree - 1) + J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    have hr := stepanovQuotient_equation21 f hf hm hd hk (v.1 j)
    have hs := stepanovQuotient_equation21 f hf hm hd
      (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)
    have hr' : (hassePowerQuotient f hk (v.1 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hs' : (hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hterm : ((hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
        X ^ (j : ℕ)).natDegree < d + k * (f.natDegree - 1) + J := by
      calc
        _ ≤ max (hassePowerQuotient f hk (v.1 j)).natDegree
            (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree + j := by
          exact natDegree_mul_le.trans
            (add_le_add (natDegree_add_le _ _) (by simp))
        _ < d + k * (f.natDegree - 1) + J := by
          have hca : (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
              d + k * (f.natDegree - 1) :=
            (natDegree_C_mul_le _ _).trans_lt hs'
          exact Nat.add_lt_add (max_lt hr' hca) j.isLt
    exact Nat.le_pred_of_lt hterm
  exact hsum.trans_lt (by omega)

noncomputable def stepanovConstraintLinearMap
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d) :
    StepanovCoefficientSpace F J d →ₗ[F]
      ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (f.natDegree - 1) + J)) where
  toFun v k := ⟨stepanovConstraintPolynomial f a q l J d k k.isLt.le v, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : stepanovConstraintPolynomial f a q l J d k k.isLt.le v = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz, Nat.cast_lt]
      exact stepanovConstraintPolynomial_natDegree
        f a hf hm hd k.isLt.le v⟩
  map_add' v w := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (v + w) =
      stepanovConstraintPolynomial f a q l J d k k.isLt.le v +
        stepanovConstraintPolynomial f a q l J d k k.isLt.le w
    unfold stepanovConstraintPolynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((v + w).1 j) =
        hassePowerQuotient f k.isLt.le (v.1 j) +
          hassePowerQuotient f k.isLt.le (w.1 j) := by
      change hassePowerQuotient f k.isLt.le (v.1 j + w.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_add _ _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((v + w).2 j) =
        hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) +
          hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (w.2 j) := by
      change hassePowerQuotient f _ (v.2 j + w.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_add _ _
    rw [hr, hs]
    ring
  map_smul' c v := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (c • v) =
      c • stepanovConstraintPolynomial f a q l J d k k.isLt.le v
    unfold stepanovConstraintPolynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((c • v).1 j) =
        c • hassePowerQuotient f k.isLt.le (v.1 j) := by
      change hassePowerQuotient f k.isLt.le (c • v.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_smul c _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((c • v).2 j) =
        c • hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) := by
      change hassePowerQuotient f _ (c • v.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_smul c _
    rw [hr, hs]
    simp only [smul_eq_C_mul]
    ring

def finrank_stepanovConstraintSystem
    {F : Type*} [Field F] (m l J d : ℕ) :
    finrank F ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa using Module.finrank_eq_card_basis
    (Polynomial.degreeLT.basis F (d + (k : ℕ) * (m - 1) + J))

def exists_stepanovCoefficient_constraints_eq_zero
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    ∃ v : StepanovCoefficientSpace F J d,
      v ≠ 0 ∧ stepanovConstraintLinearMap f a hf hm q l J d hd v = 0 := by
  apply exists_ne_zero_solution_of_finrank_lt
  rw [finrank_stepanovConstraintSystem,
    finrank_stepanovCoefficientSpace]
  exact hdim

def stepanovConstraint_implies_hasse_eval_zero
    {F : Type*} [Field F] [Fintype F]
    {p n l J d k : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a x : F) (v : StepanovCoefficientSpace F J d)
    (hk : k < l) (hlq : l ≤ p ^ n)
    (ha : (f.eval x) ^ ((p ^ n - 1) / 2) = a)
    (hconstraint :
      stepanovConstraintPolynomial f a (p ^ n) l J d k hk.le v = 0) :
    (hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v)).eval x = 0 := by
  rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
  rw [eval_mul]
  suffices hsum : (eval x) (∑ j : Fin J,
      (hassePowerQuotient f hk.le (v.1 j) +
        hassePowerQuotient f
          (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
            f ^ ((p ^ n - 1) / 2)) * X ^ ((j : ℕ) * p ^ n)) = 0 by
    rw [hsum, mul_zero]
  have hc := congrArg (eval x) hconstraint
  unfold stepanovConstraintPolynomial at hc
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] at hc ⊢
  rw [ha]
  have hxq : x ^ (p ^ n) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hjq (j : Fin J) : (j : ℕ) * p ^ n = p ^ n * (j : ℕ) :=
    Nat.mul_comm _ _
  simp_rw [hjq, pow_mul, hxq]
  simpa [mul_comm] using hc

def stepanovAuxiliary_uniform_rootMultiplicity
    {F : Type*} [Field F] [Fintype F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hlq : l ≤ p ^ n)
    (v : StepanovCoefficientSpace F J d)
    (hconstraints :
      stepanovConstraintLinearMap f a hf hm (p ^ n) l J d hd v = 0)
    (x : F)
    (hx : f.eval x = 0 ∨
      (f.eval x) ^ ((p ^ n - 1) / 2) = a) :
    (X - C x) ^ l ∣ stepanovAuxiliary f (p ^ n) l J d v := by
  apply (hasseRootMultiplicityCriterion _ _ _).2
  intro k hk
  rcases hx with hx0 | hxa
  · rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
    rw [eval_mul, eval_pow, hx0]
    have hlk : 0 < l - k := Nat.sub_pos_of_lt hk
    rw [zero_pow hlk.ne', zero_mul]
  · apply stepanovConstraint_implies_hasse_eval_zero
      hcard f a x v hk hlq hxa
    have hkzero := congrFun hconstraints ⟨k, hk⟩
    exact congrArg Subtype.val hkzero

def stepanovAuxiliary_natDegree_lt
    {F : Type*} [Field F] (f : F[X])
    {q l J d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovAuxiliary f q l J d v).natDegree <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  let e := (q - 1) / 2
  have hcore : (stepanovAuxiliaryCore f q J d v).natDegree <
      d + e * f.natDegree + J * q := by
    unfold stepanovAuxiliaryCore
    have hsum : (∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree ≤
        d + e * f.natDegree + J * q - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _hj
      have hr : (v.1 j : F[X]).natDegree < d := by
        by_cases hz : (v.1 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.1 j).2)
      have hs : (v.2 j : F[X]).natDegree < d := by
        by_cases hz : (v.2 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.2 j).2)
      have hterm : (((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree <
          d + e * f.natDegree + J * q := by
        calc
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]) * f ^ e).natDegree + (j : ℕ) * q := by
            exact natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_add_le _ _) (by simp))
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]).natDegree + e * f.natDegree) + (j : ℕ) * q := by
            gcongr
            exact natDegree_mul_le.trans
              (Nat.add_le_add_left natDegree_pow_le _)
          _ < d + e * f.natDegree + J * q := by
            have hmax : max (v.1 j : F[X]).natDegree
                ((v.2 j : F[X]).natDegree + e * f.natDegree) <
                d + e * f.natDegree := by
              apply max_lt
              · exact hr.trans_le (Nat.le_add_right _ _)
              · exact Nat.add_lt_add_right hs _
            exact Nat.add_lt_add hmax
              (Nat.mul_lt_mul_of_pos_right j.isLt hq)
      exact Nat.le_pred_of_lt hterm
    exact hsum.trans_lt (by omega)
  unfold stepanovAuxiliary
  calc
    _ ≤ l * f.natDegree + (stepanovAuxiliaryCore f q J d v).natDegree := by
      exact natDegree_mul_le.trans
        (Nat.add_le_add_right natDegree_pow_le _)
    _ < l * f.natDegree + (d + e * f.natDegree + J * q) :=
      Nat.add_lt_add_left hcore _
    _ = f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
      dsimp [e]
      ring

def stepanov_point_set_cardinality_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hl : 0 < l) (hlq : l ≤ p ^ n)
    (hqodd : Odd (p ^ n))
    (hsize : 2 * (d - 1) + f.natDegree < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card <
      f.natDegree * (l + ((p ^ n - 1) / 2)) + d + J * (p ^ n) := by
  classical
  obtain ⟨v, hv, hconstraints⟩ :=
    exists_stepanovCoefficient_constraints_eq_zero
      f a hf hm (p ^ n) l J d hd hdim
  have hqoddF : Odd (Fintype.card F) := by
    rw [hcard]
    exact hqodd
  have hsizeF : 2 * (d - 1) + f.natDegree < Fintype.card F := by
    rw [hcard]
    exact hsize
  have haux : stepanovAuxiliary f (p ^ n) l J d v ≠ 0 := by
    simpa only [hcard] using
      (stepanovAuxiliary_ne_zero (f := f) (l := l) (J := J) (d := d)
        hf hd hqoddF hsizeF hf0 hnsq v hv)
  have hmul : l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card ≤
      (stepanovAuxiliary f (p ^ n) l J d v).natDegree := by
    apply card_mul_le_natDegree_of_uniform_rootMultiplicity _ haux _ hl
    intro x hx
    exact stepanovAuxiliary_uniform_rootMultiplicity
      hcard f a hf hm hd hlq v hconstraints x (Finset.mem_filter.mp hx).2
  exact hmul.trans_lt (stepanovAuxiliary_natDegree_lt f
    (pow_pos (Fact.out : p.Prime).pos n) hd v)

end RML.ExpSum.Stepanov

end

section

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Polynomial

def stepanov_constraint_sum_eq (l d m J : ℕ) :
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      l * (d + J) + (m - 1) * (l * (l - 1) / 2) := by
  have hconv : (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k ∈ Finset.range l, (d + k * (m - 1) + J) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hconv]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, Finset.sum_range_id]
  rw [Nat.mul_add]
  simp [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

set_option maxHeartbeats 1000000 in

def stepanov_constraint_dimension_bound
    {q m l : ℕ} (hm : 3 < m) (hl : 0 < l)
    (hlsq : l * l ≤ q + 2 * l + 1)
    (hq : 100 * (m + 1) * l < q) :
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  rw [stepanov_constraint_sum_eq]
  have hqm : m < q := by nlinarith
  have hqmsub : q - m + m = q := by omega
  have hdlo : q - m ≤ 2 * ((q - m) ⌈/⌉ 2) := by
    exact (ceilDiv_le_iff_le_mul (by omega)).1 le_rfl
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJlo : l + 20 * (m + 1) ≤
      2 * ((l + 1) / 2 + 10 * (m + 1)) := by omega
  have hJhi : 2 * ((l + 1) / 2 + 10 * (m + 1)) ≤
      l + 1 + 20 * (m + 1) := by omega
  have hmone : m - 1 + 1 = m := by omega
  have hlone : l - 1 + 1 = l := by omega
  have hMpos : 0 < m + 1 := by omega
  have hqM := Nat.mul_lt_mul_of_pos_left hq hMpos
  have hlsqM := Nat.mul_le_mul_left (m + 1) hlsq
  have hlsqm := Nat.mul_le_mul_left (m - 1) hlsq
  have hMMl : (m + 1) * (m + 1) ≤
      (m + 1) * (m + 1) * l := by
    nlinarith
  have hbasele : 100 * (m + 1) ≤ 100 * (m + 1) * l := by
    nlinarith
  have hqbase : 100 * (m + 1) < q := hbasele.trans_lt hq
  have hqsmall : 25 * (m + 1) * l < q := by nlinarith
  have hqscaled := Nat.mul_lt_mul_of_pos_left hqbase
    (by positivity : 0 < 19 * m)
  have hmsmall : 20 * m * (m + 1) + (m - 1) < 19 * m * q := by
    nlinarith
  have hbudget :
      20 * m * (m + 1) + 25 * (m + 1) * l + m <
        (19 * m + 20) * q := by
    nlinarith
  have htri : 2 * (l * (l - 1) / 2) ≤ l * (l - 1) :=
    Nat.mul_div_le _ _
  have hprodLower :
      (l + 20 * (m + 1)) * (q - m) ≤
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) :=
    Nat.mul_le_mul hJlo hdlo
  have hdterm :
      2 * (l * ((q - m) ⌈/⌉ 2)) ≤ l * (q - m + 1) := by
    nlinarith
  have hJterm :
      2 * (l * ((l + 1) / 2 + 10 * (m + 1))) ≤
        l * (l + 1 + 20 * (m + 1)) := by
    nlinarith
  have hmterm :
      2 * ((m - 1) * (l * (l - 1) / 2)) ≤
        (m - 1) * (l * (l - 1)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_left (m - 1) htri)
  have hpoly :
      l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
          (m - 1) * (l * (l - 1)) <
        (l + 20 * (m + 1)) * (q - m) := by
    have hUsimp :
        l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
            (m - 1) * (l * (l - 1)) =
          l * q + m * (l * l) + 18 * m * l + 23 * l := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [Nat.cast_sub hqm.le, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ l)]
      ring
    have hmlsq := Nat.mul_le_mul_left m hlsq
    have hUupper :
        l * q + m * (l * l) + 18 * m * l + 23 * l ≤
          l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l := by
      omega
    rw [hUsimp]
    have hPalgebra :
        (l + 20 * (m + 1)) * (q - m) +
            (l * m + 20 * (m + 1) * m) =
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hqmsub]
    have hstrict :
        (l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l) +
            (l * m + 20 * (m + 1) * m) <
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hbudget]
    omega
  have hdouble :
      2 * (l * (((q - m) ⌈/⌉ 2) +
            ((l + 1) / 2 + 10 * (m + 1))) +
          (m - 1) * (l * (l - 1) / 2)) <
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) := by
    nlinarith only [hdterm, hJterm, hmterm, hpoly, hprodLower]
  nlinarith only [hdouble]

def stepanov_sqrt_parameters
    {q m : ℕ} (hm : 3 < m)
    (hq : 100 * (m + 1) * (Nat.sqrt q + 1) < q) :
    let l := Nat.sqrt q + 1
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    0 < d ∧ 0 < l ∧ l ≤ q ∧
      2 * (d - 1) + m < q ∧
      (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  have hqm : m < q := by nlinarith
  have hspos : 0 < Nat.sqrt q + 1 := by omega
  have hsle : Nat.sqrt q + 1 ≤ q := by
    have hscale : Nat.sqrt q + 1 ≤
        100 * (m + 1) * (Nat.sqrt q + 1) := by
      nlinarith
    exact hscale.trans (Nat.le_of_lt hq)
  have hlsq : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤
      q + 2 * (Nat.sqrt q + 1) + 1 := by
    have hs := Nat.sqrt_le q
    nlinarith
  have hdpos : 0 < (q - m) ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have : 2 ≤ q - m + 1 := by omega
    omega
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  refine ⟨hdpos, hspos, hsle, ?_, ?_⟩
  · omega
  · exact stepanov_constraint_dimension_bound hm hspos hlsq hq

def stepanov_point_set_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hqodd : Odd (p ^ n))
    (hlarge : 100 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((q - 1) / 2) = a).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  obtain ⟨hd, hl, hlq, hsize, hdim⟩ :=
    stepanov_sqrt_parameters hm hlarge
  exact stepanov_point_set_cardinality_bound hcard f a hf (by omega)
    hd hl hlq hqodd hsize hf0 hnsq hdim

def stepanov_raw_bound_to_sqrt
    {q m S : ℕ}
    (hm : 3 < m)
    (hlarge : 100 * (m + 1) * (Nat.sqrt q + 1) < q)
    (hraw : (Nat.sqrt q + 1) * S <
      m * ((Nat.sqrt q + 1) + ((q - 1) / 2)) +
        ((q - m) ⌈/⌉ 2) +
          (((Nat.sqrt q + 2) / 2 + 10 * (m + 1)) * q)) :
    S < (q + 1) / 2 + 40 * (m + 1) * (Nat.sqrt q + 1) := by
  let l := Nat.sqrt q + 1
  let d := (q - m) ⌈/⌉ 2
  let J := (l + 1) / 2 + 10 * (m + 1)
  have hqpos : 0 < q := by nlinarith
  have hlpos : 0 < l := by dsimp [l]; omega
  have hqm : m < q := by nlinarith
  have hsqrt : q < l * l := by
    dsimp [l]
    exact Nat.lt_succ_sqrt q
  have hdhi : 2 * d ≤ q - m + 1 := by
    dsimp [d]
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJhi : 2 * J ≤ l + 1 + 20 * (m + 1) := by
    dsimp [J]
    omega
  have hhalfm : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le _ _
  have hhalfLower : q ≤ 2 * ((q + 1) / 2) := by omega
  have hhalfLowerL := Nat.mul_le_mul_left l hhalfLower
  have hJhiq := Nat.mul_le_mul_right q hJhi
  have hsqrtM := Nat.mul_lt_mul_of_pos_left hsqrt
    (by positivity : 0 < 80 * (m + 1))
  have hRdouble :
      2 * (m * (l + ((q - 1) / 2)) + d + J * q) ≤
        2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q := by
    nlinarith only [hdhi, hJhiq, hhalfm]
  have hBdouble :
      l * q + 80 * (m + 1) * q ≤
        2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by
    have hleft : l * q ≤ 2 * l * ((q + 1) / 2) := by
      calc
        l * q ≤ l * (2 * ((q + 1) / 2)) := hhalfLowerL
        _ = 2 * l * ((q + 1) / 2) := by ring
    have hright : 80 * (m + 1) * q ≤
        80 * (m + 1) * (l * l) := hsqrtM.le
    calc
      l * q + 80 * (m + 1) * q ≤
          2 * l * ((q + 1) / 2) + 80 * (m + 1) * (l * l) :=
        Nat.add_le_add hleft hright
      _ = 2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by ring
  have hRtoB :
      2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q <
        l * q + 80 * (m + 1) * q := by
    have hlq : l ≤ q := by
      dsimp [l] at hlarge ⊢
      have : Nat.sqrt q + 1 ≤
          100 * (m + 1) * (Nat.sqrt q + 1) := by nlinarith
      exact this.trans (Nat.le_of_lt hlarge)
    have hmlq := Nat.mul_le_mul_left (2 * m) hlq
    have hmhalf : m * (q - 1) ≤ m * q :=
      Nat.mul_le_mul_left m (Nat.sub_le q 1)
    have hqsub : q - m + 1 ≤ q := by omega
    have hexpand :
        (l + 1 + 20 * (m + 1)) * q =
          l * q + (20 * m + 21) * q := by ring
    rw [hexpand]
    nlinarith only [hmlq, hmhalf, hqsub, hm]
  have htarget :
      m * (l + ((q - 1) / 2)) + d + J * q ≤
        l * ((q + 1) / 2 + 40 * (m + 1) * l) := by
    have hlarge' : 50 * (m + 1) * l < q := by
      dsimp [l] at hlarge ⊢
      nlinarith
    nlinarith only [hRdouble, hBdouble, hRtoB]
  exact (Nat.mul_lt_mul_left hlpos).mp (hraw.trans_le htarget)

end RML.ExpSum.Stepanov

end

section

open scoped BigOperators
open Classical

namespace RML.ExpSum.Stepanov

open Polynomial

noncomputable def hyperellipticAffinePointFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) : Finset (F × F) :=
  Finset.univ.filter fun z => z.2 ^ 2 = f.eval z.1

def hyperellipticAffinePointFinset_card_fiber {F : Type*}
    [Field F] [Fintype F] (f : F[X]) :
    (hyperellipticAffinePointFinset f).card =
      ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card := by
  classical
  simp only [hyperellipticAffinePointFinset, Finset.card_filter,
    Fintype.sum_prod_type]

def hyperellipticAffinePoints_card {F : Type*}
    [Field F] [Fintype F] (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f.eval x) := by
  rw [hyperellipticAffinePointFinset_card_fiber]
  push_cast
  have hsqrt (x : F) :
      ((Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card : ℤ) =
        quadraticChar F (f.eval x) + 1 := by
    simpa only [Set.toFinset_setOf] using
      quadraticChar_card_sqrts hF (f.eval x)
  simp_rw [hsqrt]
  simp [Finset.sum_add_distrib, add_comm]

noncomputable def quadraticValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F :=
  Finset.univ.filter fun x => quadraticChar F (f.eval x) = a

def sum_quadraticChar_eq_card_one_sub_card_neg_one
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    ∑ x : F, quadraticChar F (f.eval x) =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  classical
  calc
    ∑ x : F, quadraticChar F (f.eval x) =
        ∑ x : F, (
          (if quadraticChar F (f.eval x) = 1 then (1 : ℤ) else 0) -
            (if quadraticChar F (f.eval x) = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rcases quadraticChar_isQuadratic F (f.eval x) with hzero | hsquare
      · simp [hzero]
      · rcases hsquare with hone | hneg
        · simp [hone]
        · simp [hneg]
    _ = (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
      have hind (a : ℤ) :
          (∑ x : F, if quadraticChar F (f.eval x) = a then (1 : ℤ) else 0) =
            ((quadraticValueFinset f a).card : ℤ) := by
        simpa only [quadraticValueFinset] using
          (Finset.sum_boole (R := ℤ)
            (fun x : F => quadraticChar F (f.eval x) = a) Finset.univ)
      rw [Finset.sum_sub_distrib, hind 1, hind (-1)]

def hyperellipticAffinePoint_defect_eq
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) - Fintype.card F =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  rw [hyperellipticAffinePoints_card hF f,
    sum_quadraticChar_eq_card_one_sub_card_neg_one f]
  ring

def quadraticChar_eq_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = 1 ↔
      z ^ ((Fintype.card F - 1) / 2) = 1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp]
    · simp [hp]

def quadraticChar_eq_neg_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = -1 ↔
      z ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    have hone : (1 : F) ≠ -1 :=
      (Ring.neg_one_ne_one_of_char_ne_two hF).symm
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp, hone]
    · have hn := Or.resolve_left (FiniteField.pow_dichotomy hF hz) hp
      simp [hn, Ring.neg_one_ne_one_of_char_ne_two hF]

noncomputable def quadraticZeroOrValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    quadraticChar F (f.eval x) = 0 ∨ quadraticChar F (f.eval x) = a

noncomputable def stepanovValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : F) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    f.eval x = 0 ∨ (f.eval x) ^ ((Fintype.card F - 1) / 2) = a

def quadraticZeroOrValueFinset_card
    {F : Type*} [Field F] [Fintype F]
    (f : F[X]) {a : ℤ} (ha : a ≠ 0) :
    (quadraticZeroOrValueFinset f a).card =
      (quadraticValueFinset f 0).card +
        (quadraticValueFinset f a).card := by
  classical
  have hunion : quadraticZeroOrValueFinset f a =
      quadraticValueFinset f 0 ∪ quadraticValueFinset f a := by
    ext x
    simp only [quadraticZeroOrValueFinset, quadraticValueFinset,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  · intro x hx0 hxa
    simp only [quadraticValueFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx0 hxa
    exact ha (hxa.symm.trans hx0)

def quadraticZeroOrOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f 1 = stepanovValueFinset f 1 := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl (quadraticChar_eq_one_iff_pow_half hF hqodd _)

def quadraticZeroOrNegOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f (-1) = stepanovValueFinset f (-1) := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl
    (quadraticChar_eq_neg_one_iff_pow_half hF hqodd _)

def quadraticValueFinset_card_partition
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    (quadraticValueFinset f 0).card +
      (quadraticValueFinset f 1).card +
        (quadraticValueFinset f (-1)).card = Fintype.card F := by
  classical
  let S0 := quadraticValueFinset f 0
  let S1 := quadraticValueFinset f 1
  let Sm := quadraticValueFinset f (-1)
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx0 hx1
    omega
  have h01m : Disjoint (S0 ∪ S1) Sm := by
    rw [Finset.disjoint_left]
    intro x hx01 hxm
    simp only [Finset.mem_union] at hx01
    simp only [S0, S1, Sm, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx01 hxm
    rcases hx01 with hx0 | hx1 <;> omega
  have hall : S0 ∪ S1 ∪ Sm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases quadraticChar_isQuadratic F (f.eval x) with h0 | hpm
    · left
      left
      simpa [S0, quadraticValueFinset] using h0
    · rcases hpm with h1 | hm
      · left
        right
        simpa [S1, quadraticValueFinset] using h1
      · right
        simpa [Sm, quadraticValueFinset] using hm
  rw [← Finset.card_univ, ← hall, Finset.card_union_of_disjoint h01m,
    Finset.card_union_of_disjoint h01]

end RML.ExpSum.Stepanov

end

section

open Polynomial

namespace RML.ExpSum.Stepanov

def separable_sq_sub_C_of_derivative_eq_neg_one
    {F : Type*} [Field F] (h : F[X]) (k : F)
    (hh : derivative h = -1) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) : (h ^ 2 - C k).Separable := by
  rw [separable_def']
  let A : F[X] := C (-k⁻¹)
  let B : F[X] := C (-(2 * k)⁻¹) * h
  refine ⟨A, B, ?_⟩
  have hk2 : (2 : F) * k ≠ 0 := mul_ne_zero h2 hk
  have hder : derivative (h ^ 2 - C k) = C (-2) * h := by
    rw [derivative_sub, derivative_pow, derivative_C, hh]
    simp only [Nat.cast_ofNat, pow_succ, pow_zero, sub_zero]
    simp [C_neg]
  rw [hder]
  dsimp [A, B]
  have hkinv : k⁻¹ * k = 1 := inv_mul_cancel₀ hk
  have hcoef : (-(2 * k)⁻¹) * (-2) = k⁻¹ := by
    field_simp
  have hneg : (-k⁻¹) * k = -1 := by rw [neg_mul, hkinv]
  calc
    C (-k⁻¹) * (h ^ 2 - C k) +
        C (-(2 * k)⁻¹) * h * (C (-2) * h) =
      C (-k⁻¹) * h ^ 2 - C ((-k⁻¹) * k) +
        C ((-(2 * k)⁻¹) * (-2)) * h ^ 2 := by
          rw [C_mul, C_mul]
          ring
    _ = C (-k⁻¹) * h ^ 2 - C (-1) + C k⁻¹ * h ^ 2 := by
      rw [hcoef, hneg]
    _ = 1 := by
      simp [C_neg]

def not_isScalarSquare_of_separable
    {F : Type*} [Field F] (f : F[X])
    (hsep : f.Separable) (hdeg : 0 < f.natDegree) :
    ¬ IsScalarSquare f := by
  intro hs
  obtain ⟨c, hc, g, rfl⟩ := hs
  have hgunit : IsUnit g := by
    apply isUnit_of_self_mul_dvd_separable hsep
    refine ⟨C c, ?_⟩
    ring
  have hfun : IsUnit (C c * g ^ 2) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).mul
      (hgunit.pow 2)
  have hndeg := natDegree_eq_zero_of_isUnit hfun
  omega

def stepanov_zero_or_one_raw_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f 1).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (1 : F) hf hm hqodd
      hlarge hf0 hnsq

def stepanov_zero_or_neg_one_raw_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f (-1)).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrNegOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (-1 : F) hf hm hqodd
      hlarge hf0 hnsq

def stepanov_zero_or_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f 1).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

def stepanov_zero_or_neg_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f (-1)).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_neg_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

def abs_character_fiber_defect_lt
    {q A B N0 N1 Nm E : ℕ}
    (hqodd : Odd q)
    (hpart : N0 + N1 + Nm = q)
    (hAeq : A = N0 + N1) (hBeq : B = N0 + Nm)
    (hA : A < (q + 1) / 2 + E)
    (hB : B < (q + 1) / 2 + E) :
    |(N1 : ℤ) - (Nm : ℤ)| < (2 * E + 1 : ℕ) := by
  obtain ⟨k, hk⟩ := hqodd
  by_cases hle : N1 ≤ Nm
  · rw [abs_of_nonpos]
    · push_cast
      omega
    · exact sub_nonpos.mpr (by exact_mod_cast hle)
  · rw [abs_of_pos]
    · push_cast
      omega
    · exact sub_pos.mpr (by exact_mod_cast (Nat.lt_of_not_ge hle))

def stepanov_hyperelliptic_defect_high_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    |((hyperellipticAffinePointFinset f).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hcardZ : ((p ^ n : ℕ) : ℤ) = (Fintype.card F : ℤ) := by
    exact_mod_cast hcard.symm
  rw [hcardZ, hyperellipticAffinePoint_defect_eq hF]
  have hpart := quadraticValueFinset_card_partition f
  rw [hcard] at hpart
  have hAeq := quadraticZeroOrValueFinset_card f (by norm_num : (1 : ℤ) ≠ 0)
  have hBeq := quadraticZeroOrValueFinset_card f (by norm_num : (-1 : ℤ) ≠ 0)
  have hA := stepanov_zero_or_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have hB := stepanov_zero_or_neg_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have h := abs_character_fiber_defect_lt hqodd hpart hAeq hBeq hA hB
  have herr : 2 * (40 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1)) + 1 =
      80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 := by
    ring
  rw [herr] at h
  exact h

end RML.ExpSum.Stepanov

end

section

open Polynomial

namespace RML.ExpSum.Stepanov

noncomputable def kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (GaloisField p n)[X] := X ^ p - X

noncomputable def kloostermanCurvePolynomial (p n : ℕ) [Fact p.Prime]
    (c : ZMod p) : (GaloisField p n)[X] :=
  (kloostermanArtinSchreier p n) ^ 2 -
    C (algebraMap (ZMod p) (GaloisField p n) (4 * c))

def derivative_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    derivative (kloostermanArtinSchreier p n) = -1 := by
  unfold kloostermanArtinSchreier
  rw [derivative_sub, derivative_X_pow, derivative_X]
  have hpzero : (p : GaloisField p n) = 0 := CharP.cast_eq_zero _ p
  rw [hpzero]
  simp

def natDegree_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (kloostermanArtinSchreier p n).natDegree = p := by
  unfold kloostermanArtinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow, natDegree_X]
    exact (show p.Prime from Fact.out).one_lt

def natDegree_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    (kloostermanCurvePolynomial p n c).natDegree = 2 * p := by
  unfold kloostermanCurvePolynomial
  rw [natDegree_sub_C, natDegree_pow,
    natDegree_kloostermanArtinSchreier]

def map_four_mul_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    algebraMap (ZMod p) (GaloisField p n) (4 * c) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
  have hpne2 : p ≠ 2 := by omega
  have h4p : ¬ p ∣ 4 := by
    intro hd
    have hp2 : p ∣ 2 := by
      have hpow : p ∣ 2 ^ 2 := by
        simpa [pow_two] using hd
      exact hp.dvd_of_dvd_pow hpow
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  have h4z : (4 : ZMod p) ≠ 0 := by
    exact fun h => h4p ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp h)
  have h4c : (4 : ZMod p) * c ≠ 0 := mul_ne_zero h4z hc
  intro hz
  apply h4c
  apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
  simpa using hz

def coeff_zero_kloostermanCurvePolynomial_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).coeff 0 ≠ 0 := by
  have hmap := map_four_mul_ne_zero p n hpodd c hc
  have hp0 : p ≠ 0 := (show p.Prime from Fact.out).ne_zero
  simpa [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    coeff_zero_eq_eval_zero, hp0] using neg_ne_zero.mpr hmap

def separable_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).Separable := by
  apply separable_sq_sub_C_of_derivative_eq_neg_one
  · exact derivative_kloostermanArtinSchreier p n
  · exact map_four_mul_ne_zero p n hpodd c hc
  · intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq

def not_isScalarSquare_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ¬ IsScalarSquare (kloostermanCurvePolynomial p n c) := by
  apply not_isScalarSquare_of_separable _
    (separable_kloostermanCurvePolynomial p n hpodd c hc)
  rw [natDegree_kloostermanCurvePolynomial]
  have hp : 0 < p := (show p.Prime from Fact.out).pos
  omega

def kloostermanCurve_defect_high_extension
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0)
    (hlarge : 100 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n) :
    letI := Fintype.ofFinite (GaloisField p n)
    |((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  let f := kloostermanCurvePolynomial p n c
  have hdeg : f.natDegree = 2 * p :=
    natDegree_kloostermanCurvePolynomial p n c
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    have hp : 0 < p := (show p.Prime from Fact.out).pos
    omega
  have hm : 3 < f.natDegree := by
    rw [hdeg]
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    omega
  have h := stepanov_hyperelliptic_defect_high_field hcard hpodd f hf hm
    (by simpa [hdeg] using hlarge)
    (coeff_zero_kloostermanCurvePolynomial_ne_zero p n hpodd c hc)
    (not_isScalarSquare_kloostermanCurvePolynomial p n hpodd c hc)
  simpa [f, hdeg] using h

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Dickson

open Polynomial

abbrev Fp (p : ℕ) := ZMod p
abbrev FpPoly (p : ℕ) := Polynomial (Fp p)

noncomputable def baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ :=
  ∑ x : Fp p,
    if x = 0 then 0 else
      ZMod.stdAddChar (x + t * x⁻¹)

noncomputable def etaPoly
    (p : ℕ) [Fact p.Prime] (t : Fp p) (f : FpPoly p) : ℂ :=
  if h0 : f.coeff 0 = 0 then 0
  else ZMod.stdAddChar
    (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0))

def etaPoly_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    etaPoly p t 1 = 1 := by
  have h0 : (1 : FpPoly p).coeff 0 = 1 := by
    rw [Polynomial.coeff_one]
    norm_num
  have h1 : (1 : FpPoly p).coeff 1 = 0 := by
    rw [Polynomial.coeff_one]
    norm_num
  have hn : (1 : FpPoly p).nextCoeff = 0 := by
    simp [Polynomial.nextCoeff]
  rw [etaPoly, dif_neg (by simpa [h0])]
  rw [hn, h1, h0]
  simp

def etaPoly_mul_of_monic
    (p : ℕ) [Fact p.Prime] (t : Fp p)
    {f g : FpPoly p} (hf : f.Monic) (hg : g.Monic) :
    etaPoly p t (f * g) = etaPoly p t f * etaPoly p t g := by
  by_cases hf0 : f.coeff 0 = 0
  · have hfg0 : (f * g).coeff 0 = 0 := by
      rw [mul_coeff_zero, hf0, zero_mul]
    simp [etaPoly, hf0, hfg0]
  · by_cases hg0 : g.coeff 0 = 0
    · have hfg0 : (f * g).coeff 0 = 0 := by
        rw [mul_coeff_zero, hg0, mul_zero]
      simp [etaPoly, hg0, hfg0]
    · have hfg0 : (f * g).coeff 0 ≠ 0 := by
        rw [mul_coeff_zero]
        exact mul_ne_zero hf0 hg0
      rw [etaPoly, dif_neg hfg0,
        etaPoly, dif_neg hf0,
        etaPoly, dif_neg hg0]
      have harg :
          -(f * g).nextCoeff -
              t * ((f * g).coeff 1 / (f * g).coeff 0) =
            (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0)) +
            (-g.nextCoeff - t * (g.coeff 1 / g.coeff 0)) := by
        rw [hf.nextCoeff_mul hg, mul_coeff_zero, mul_coeff_one]
        field_simp [hf0, hg0]
        ring
      rw [harg, AddChar.map_add_eq_mul]

noncomputable def monicFromCoeffs
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) : FpPoly p :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

def monicFromCoeffs_monic
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).Monic := by
  unfold monicFromCoeffs
  apply (monic_X_pow n).add_of_left
  simpa [degree_X_pow] using
    (degree_sum_fin_lt (fun i : Fin n => a i))

noncomputable def A
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) : ℂ :=
  ∑ a : Fin n → Fp p, etaPoly p t (monicFromCoeffs p n a)

def A_one_eq_K
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 1 = baseKloosterman p t := by
  unfold A baseKloosterman monicFromCoeffs
  simp only [Fin.sum_univ_one]
  let e1 : (Fin 1 → Fp p) ≃ Fp p := Equiv.funUnique (Fin 1) (Fp p)
  let e : (Fin 1 → Fp p) ≃ Fp p := e1.trans (Equiv.neg (Fp p))
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (X ^ 1 + C (a 0) * X ^ 0) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  simp only [pow_one, pow_zero, mul_one]
  change etaPoly p t (X + C (a 0)) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  change etaPoly p t (X + C (a 0)) =
    if -a 0 = 0 then 0 else ZMod.stdAddChar (-a 0 + t * (-a 0)⁻¹)
  by_cases ha : a 0 = 0
  · simp [etaPoly, ha, Polynomial.nextCoeff]
  · have hna : -a 0 ≠ 0 := neg_ne_zero.mpr ha
    simp [etaPoly, ha, hna, Polynomial.nextCoeff]
    congr 2
    field_simp [ha]
    ring

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

def A_zero_eq_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 0 = 1 := by
  unfold A monicFromCoeffs
  simp [etaPoly_one]

noncomputable def monicQuadratic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) : FpPoly p :=
  X ^ 2 + C b * X + C c

def monicQuadratic_coeff_zero
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 0 = c := by
  simp [monicQuadratic]

def monicQuadratic_coeff_one
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 1 = b := by
  simp [monicQuadratic]

def monicQuadratic_nextCoeff
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).nextCoeff = b := by
  have hdegD : (monicQuadratic b c).degree = (2 : WithBot ℕ) := by
    unfold monicQuadratic
    rw [add_assoc, degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
      · exact degree_C_le.trans_lt (by norm_num)
  have hdeg : (monicQuadratic b c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some hdegD
  simp [Polynomial.nextCoeff, hdeg, monicQuadratic_coeff_one]

def etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] (t b c : Fp p) :
    etaPoly p t (monicQuadratic b c) =
      if c = 0 then 0
      else ZMod.stdAddChar (-(1 + t / c) * b) := by
  rw [etaPoly]
  rw [monicQuadratic_coeff_zero, monicQuadratic_coeff_one,
    monicQuadratic_nextCoeff]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]
    congr 2
    field_simp [hc]
    ring

def sum_etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] {t c : Fp p} (ht : t ≠ 0) :
    (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      if c = -t then (p : ℂ) else 0 := by
  by_cases hc0 : c = 0
  · have hcnt : c ≠ -t := by
      intro h
      apply ht
      exact neg_eq_zero.mp (h.symm.trans hc0)
    rw [if_neg hcnt]
    simp [etaPoly_monicQuadratic, hc0]
  · rw [show (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      ∑ b : Fp p, ZMod.stdAddChar (-(1 + t / c) * b) by
        apply Fintype.sum_congr
        intro b
        rw [etaPoly_monicQuadratic]
        simp [hc0]]
    by_cases hct : c = -t
    · subst c
      have ht0 : (-t : Fp p) ≠ 0 := neg_ne_zero.mpr ht
      have hcoef : -(1 + t / (-t)) = (0 : Fp p) := by
        have hdiv : t / (-t) = (-1 : Fp p) := by
          field_simp [ht]
        rw [hdiv]
        ring
      simp [hcoef, ZMod.card]
    · have hcoef : -(1 + t / c) ≠ (0 : Fp p) := by
        intro hz
        have hz' : 1 + t / c = 0 := neg_eq_zero.mp hz
        have : c = -t := by
          field_simp [hc0] at hz'
          linear_combination hz'
        exact hct this
      have hnontriv :
          ZMod.stdAddChar.mulShift (-(1 + t / c)) ≠ 1 :=
        ZMod.isPrimitive_stdAddChar p hcoef
      have hsum :=
        AddChar.sum_eq_zero_of_ne_one
          (R := Fp p) (R' := ℂ) hnontriv
      rw [if_neg hct]
      simpa [AddChar.mulShift_apply] using hsum

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

noncomputable def finTwoCoeffEquiv
    (p : ℕ) [Fact p.Prime] :
    (Fin 2 → Fp p) ≃ (Fp p × Fp p) :=
  (Fin.consEquiv (fun _ : Fin 2 => Fp p)).symm |>.trans
    (Equiv.prodCongr (Equiv.refl (Fp p)) (Equiv.funUnique (Fin 1) (Fp p)))

def finTwoCoeffEquiv_apply
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    finTwoCoeffEquiv p a = (a 0, a 1) := by
  rfl

def monicFromCoeffs_two
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    monicFromCoeffs p 2 a = monicQuadratic (a 1) (a 0) := by
  unfold monicFromCoeffs monicQuadratic
  rw [Fin.sum_univ_two]
  norm_num
  ring

def A_two_eq_card
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    A p t 2 = (p : ℂ) := by
  unfold A
  let e := finTwoCoeffEquiv p
  calc
    (∑ a : Fin 2 → Fp p, etaPoly p t (monicFromCoeffs p 2 a)) =
        ∑ z : Fp p × Fp p, etaPoly p t (monicQuadratic z.2 z.1) := by
          apply Fintype.sum_equiv e
          intro a
          rw [monicFromCoeffs_two, finTwoCoeffEquiv_apply]
    _ = ∑ c : Fp p, ∑ b : Fp p, etaPoly p t (monicQuadratic b c) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ c : Fp p, if c = -t then (p : ℂ) else 0 := by
          apply Fintype.sum_congr
          intro c
          exact sum_etaPoly_monicQuadratic p ht
    _ = (p : ℂ) := by
          simpa using
            (Fintype.sum_ite_eq' (-t : Fp p) (fun _ : Fp p => (p : ℂ)))

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

def coeff_fintype_sum
    {R ι : Type*} [Semiring R] [Fintype ι]
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i : ι, f i).coeff j = ∑ i : ι, (f i).coeff j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

def monicFromCoeffs_degree
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).degree = n := by
  unfold monicFromCoeffs
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · rw [degree_X_pow]
    exact degree_sum_fin_lt a

def monicFromCoeffs_coeff_lt
    (p n j : ℕ) [Fact p.Prime] (hj : j < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).coeff j = a ⟨j, hj⟩ := by
  unfold monicFromCoeffs
  rw [coeff_add, coeff_X_pow]
  rw [if_neg (Nat.ne_of_lt hj)]
  rw [zero_add, coeff_fintype_sum]
  simp_rw [coeff_C_mul_X_pow]
  let idx : Fin n := ⟨j, hj⟩
  calc
    (∑ x : Fin n, if j = (x : ℕ) then a x else 0) =
        ∑ x : Fin n, if x = idx then a x else 0 := by
          apply Fintype.sum_congr
          intro x
          by_cases h : x = idx
          · subst x
            simp [idx]
          · have hv : j ≠ (x : ℕ) := by
              intro heq
              apply h
              apply Fin.ext
              exact heq.symm
            simp [h, hv]
    _ = a idx := Fintype.sum_ite_eq' idx a
    _ = a ⟨j, hj⟩ := rfl

noncomputable def lastIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn (by norm_num)⟩

def monicFromCoeffs_nextCoeff
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).nextCoeff = a (lastIndex n hn) := by
  have hd : (monicFromCoeffs p n a).natDegree = n :=
    natDegree_eq_of_degree_eq_some (monicFromCoeffs_degree p n a)
  rw [Polynomial.nextCoeff, hd, if_neg hn.ne']
  exact monicFromCoeffs_coeff_lt p n (n - 1)
    (Nat.sub_lt hn (by norm_num)) a

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

noncomputable def shiftLastEquiv
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p) :
    (Fin n → Fp p) ≃ (Fin n → Fp p) where
  toFun a i :=
    if i = lastIndex n hn then a i + u else a i
  invFun a i :=
    if i = lastIndex n hn then a i - u else a i
  left_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]
  right_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]

def shiftLastEquiv_at_last
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n hn u a (lastIndex n hn) =
      a (lastIndex n hn) + u := by
  simp [shiftLastEquiv]

def shiftLastEquiv_at_zero
    (p n : ℕ) [Fact p.Prime] (hn2 : 2 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn2) u a
        ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ =
      a ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have hne :
      (⟨0, hn⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hn, hne]

def shiftLastEquiv_at_one
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a
        ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ =
      a ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  have hne :
      (⟨1, by omega⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hn, hne]

def etaPoly_shiftLast
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n)
    (t u : Fp p) (a : Fin n → Fp p) :
    etaPoly p t
        (monicFromCoeffs p n
          (shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a)) =
      ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a) := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let sh := shiftLastEquiv p n hn u a
  have h0lt : 0 < n := hn
  have h1lt : 1 < n := by omega
  have hsh0 : sh ⟨0, h0lt⟩ = a ⟨0, h0lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_zero p n (by omega) u a
  have hsh1 : sh ⟨1, h1lt⟩ = a ⟨1, h1lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_one p n hn3 u a
  have hshL :
      sh (lastIndex n hn) = a (lastIndex n hn) + u := by
    dsimp [sh]
    exact shiftLastEquiv_at_last p n hn u a
  have hc0 :
      (monicFromCoeffs p n sh).coeff 0 =
        (monicFromCoeffs p n a).coeff 0 := by
    rw [monicFromCoeffs_coeff_lt p n 0 h0lt,
      monicFromCoeffs_coeff_lt p n 0 h0lt, hsh0]
  have hc1 :
      (monicFromCoeffs p n sh).coeff 1 =
        (monicFromCoeffs p n a).coeff 1 := by
    rw [monicFromCoeffs_coeff_lt p n 1 h1lt,
      monicFromCoeffs_coeff_lt p n 1 h1lt, hsh1]
  have hnxt :
      (monicFromCoeffs p n sh).nextCoeff =
        (monicFromCoeffs p n a).nextCoeff + u := by
    rw [monicFromCoeffs_nextCoeff p n hn sh,
      monicFromCoeffs_nextCoeff p n hn a, hshL]
  change etaPoly p t (monicFromCoeffs p n sh) =
    ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a)
  by_cases hzero : (monicFromCoeffs p n a).coeff 0 = 0
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 = 0 := by
      rwa [hc0]
    simp [etaPoly, hzero, hzero']
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 ≠ 0 := by
      rwa [hc0]
    rw [etaPoly, dif_neg hzero', etaPoly, dif_neg hzero]
    rw [hnxt, hc1, hc0]
    have harg :
        (-( (monicFromCoeffs p n a).nextCoeff + u) -
            t * ((monicFromCoeffs p n a).coeff 1 /
              (monicFromCoeffs p n a).coeff 0)) =
          -u +
            (-(monicFromCoeffs p n a).nextCoeff -
              t * ((monicFromCoeffs p n a).coeff 1 /
                (monicFromCoeffs p n a).coeff 0)) := by
      ring
    rw [harg, AddChar.map_add_eq_mul]

def A_eq_zero_of_three_le
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (t : Fp p) :
    A p t n = 0 := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let e := shiftLastEquiv p n hn (1 : Fp p)
  let S : ℂ := A p t n
  have hperm :
      (∑ a : Fin n → Fp p,
        etaPoly p t (monicFromCoeffs p n (e a))) = S := by
    unfold S A
    exact Equiv.sum_comp e
      (fun a : Fin n → Fp p => etaPoly p t (monicFromCoeffs p n a))
  have hphase :
      S = ZMod.stdAddChar (-1 : Fp p) * S := by
    calc
      S = ∑ a : Fin n → Fp p,
          etaPoly p t (monicFromCoeffs p n (e a)) := hperm.symm
      _ = ∑ a : Fin n → Fp p,
          ZMod.stdAddChar (-1 : Fp p) *
            etaPoly p t (monicFromCoeffs p n a) := by
            apply Fintype.sum_congr
            intro a
            exact etaPoly_shiftLast p n hn3 t 1 a
      _ = ZMod.stdAddChar (-1 : Fp p) *
          (∑ a : Fin n → Fp p,
            etaPoly p t (monicFromCoeffs p n a)) := by
            rw [Finset.mul_sum]
      _ = ZMod.stdAddChar (-1 : Fp p) * S := rfl
  have hne : ZMod.stdAddChar (-1 : Fp p) ≠ 1 := by
    intro h
    have hz :
        (-1 : Fp p) = 0 :=
      ((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (-1)).mp h
    simpa using hz
  have hzero :
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S = 0 := by
    calc
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S =
          ZMod.stdAddChar (-1 : Fp p) * S - S := by ring
      _ = 0 := by rw [← hphase, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

def dickson_one_eval_add_of_mul
    {R : Type*} [CommRing R] (x y a : R) (hxy : x * y = a) :
    ∀ n : ℕ, (Polynomial.dickson 1 a n).eval (x + y) = x ^ n + y ^ n
  | 0 => by norm_num [Polynomial.dickson_zero]
  | 1 => by simp [Polynomial.dickson_one]
  | n + 2 => by
      rw [Polynomial.dickson_add_two, eval_sub, eval_mul, eval_X]
      simp only [eval_mul, eval_C]
      rw [dickson_one_eval_add_of_mul x y a hxy (n + 1),
        dickson_one_eval_add_of_mul x y a hxy n]
      rw [← hxy]
      simp only [pow_succ]
      ring

end RML.ExpSum.Dickson

end

section

namespace RML.ExpSum.Carlitz

open Polynomial
open UniqueFactorizationMonoid

abbrev FpPoly (p : ℕ) := Polynomial (ZMod p)

def MonicDeg (p n : ℕ) [Fact p.Prime] :=
  {f : FpPoly p // f.Monic ∧ f.natDegree = n}

def FactorData (p n : ℕ) [Fact p.Prime] :=
  {s : Multiset (FpPoly p) //
    (∀ q ∈ s, Irreducible q ∧ q.Monic) ∧
    (s.map Polynomial.natDegree).sum = n}

noncomputable def factorDataOf
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → FactorData p n := by
  intro f
  let s := normalizedFactors f.1
  have hfac : ∀ q ∈ s, Irreducible q ∧ q.Monic := by
    intro q hq
    refine ⟨irreducible_of_normalized_factor q hq, ?_⟩
    have hnorm := normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  refine ⟨s, hfac, ?_⟩
  have hprod :
      s.prod = f.1 := by
    dsimp [s]
    rw [prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  calc
    (s.map Polynomial.natDegree).sum =
        s.prod.natDegree := by
          symm
          exact natDegree_multiset_prod_of_monic s
            (fun q hq => (hfac q hq).2)
    _ = f.1.natDegree := by rw [hprod]
    _ = n := f.2.2

noncomputable def monicDegOfFactorData
    (p n : ℕ) [Fact p.Prime] :
    FactorData p n → MonicDeg p n := by
  intro s
  have hmonic : ∀ q ∈ s.1, q.Monic :=
    fun q hq => (s.2.1 q hq).2
  refine ⟨s.1.prod, ?_, ?_⟩
  · simpa using
      (monic_multiset_prod_of_monic s.1 (fun q => q) hmonic)
  · rw [natDegree_multiset_prod_of_monic s.1 hmonic]
    exact s.2.2

def factorData_left_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    monicDegOfFactorData p n (factorDataOf p n f) = f := by
  apply Subtype.ext
  change (normalizedFactors f.1).prod = f.1
  rw [prod_normalizedFactors_eq f.2.1.ne_zero,
    f.2.1.normalize_eq_self]

def factorData_right_inv
    (p n : ℕ) [Fact p.Prime] (s : FactorData p n) :
    factorDataOf p n (monicDegOfFactorData p n s) = s := by
  apply Subtype.ext
  change normalizedFactors s.1.prod = s.1
  rw [normalizedFactors_prod_eq s.1 (fun q hq => (s.2.1 q hq).1)]
  calc
    s.1.map normalize = s.1.map id := by
      apply Multiset.map_congr rfl
      intro q hq
      exact (s.2.1 q hq).2.normalize_eq_self
    _ = s.1 := Multiset.map_id _

noncomputable def monicFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n ≃ FactorData p n where
  toFun := factorDataOf p n
  invFun := monicDegOfFactorData p n
  left_inv := factorData_left_inv p n
  right_inv := factorData_right_inv p n

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

noncomputable def coeffVectorToMonic
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) → MonicDeg p n := by
  intro a
  refine ⟨monicFromCoeffs p n a, monicFromCoeffs_monic p n a, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (monicFromCoeffs_degree p n a)

noncomputable def monicToCoeffVector
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → (Fin n → ZMod p) :=
  fun f i => f.1.coeff i

def coeffVector_left_inv
    (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) :
    monicToCoeffVector p n (coeffVectorToMonic p n a) = a := by
  funext i
  exact monicFromCoeffs_coeff_lt p n i.1 i.2 a

def coeffVector_right_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    coeffVectorToMonic p n (monicToCoeffVector p n f) = f := by
  apply Subtype.ext
  let g := monicFromCoeffs p n (monicToCoeffVector p n f)
  have hgMonic : g.Monic := monicFromCoeffs_monic p n _
  have hgDeg : g.natDegree = n :=
    natDegree_eq_of_degree_eq_some
      (monicFromCoeffs_degree p n (monicToCoeffVector p n f))
  change g = f.1
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · change g.coeff k = f.1.coeff k
    simpa [g, monicToCoeffVector] using
      (monicFromCoeffs_coeff_lt p n k hk (monicToCoeffVector p n f))
  · have hnk : n ≤ k := Nat.le_of_not_gt hk
    by_cases hEq : k = n
    · subst k
      have hfTop : f.1.coeff n = 1 := by
        calc
          f.1.coeff n = f.1.leadingCoeff := by
            rw [Polynomial.leadingCoeff, f.2.2]
          _ = 1 := f.2.1
      have hgTop : g.coeff n = 1 := by
        calc
          g.coeff n = g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hgDeg]
          _ = 1 := hgMonic
      exact hgTop.trans hfTop.symm
    · have hlt : n < k := lt_of_le_of_ne hnk (Ne.symm hEq)
      have hf0 : f.1.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [f.2.2] using hlt)
      have hg0 : g.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [hgDeg] using hlt)
      exact hg0.trans hf0.symm

noncomputable def coeffVectorEquivMonicDeg
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ MonicDeg p n where
  toFun := coeffVectorToMonic p n
  invFun := monicToCoeffVector p n
  left_inv := coeffVector_left_inv p n
  right_inv := coeffVector_right_inv p n

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

def etaPoly_multiset_prod_of_monic
    (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : Multiset (Polynomial (ZMod p)))
    (hs : ∀ f ∈ s, f.Monic) :
    etaPoly p t s.prod =
      (s.map (etaPoly p t)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [etaPoly_one]
  | @cons f s ih =>
      have hf : f.Monic := hs f (Multiset.mem_cons_self _ _)
      have hs' : ∀ g ∈ s, g.Monic :=
        fun g hg => hs g (Multiset.mem_cons_of_mem hg)
      have hprod : s.prod.Monic := by
        simpa using
          (monic_multiset_prod_of_monic s (fun g => g) hs')
      rw [Multiset.prod_cons, etaPoly_mul_of_monic p t hf hprod,
        Multiset.map_cons, Multiset.prod_cons, ih hs']

noncomputable def factorWeight
    (p : ℕ) [Fact p.Prime] (t : ZMod p) {n : ℕ}
    (s : FactorData p n) : ℂ :=
  (s.1.map (etaPoly p t)).prod

def etaPoly_eq_factorWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (f : MonicDeg p n) :
    etaPoly p t f.1 =
      factorWeight p t (factorDataOf p n f) := by
  let s := UniqueFactorizationMonoid.normalizedFactors f.1
  have hmonic : ∀ q ∈ s, q.Monic := by
    intro q hq
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  have hprod : s.prod = f.1 := by
    dsimp [s]
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  unfold factorWeight
  have hval :
      (factorDataOf p n f).1 =
        UniqueFactorizationMonoid.normalizedFactors f.1 := by
    rfl
  rw [hval]
  change etaPoly p t f.1 =
    ((UniqueFactorizationMonoid.normalizedFactors f.1).map
      (etaPoly p t)).prod
  calc
    etaPoly p t f.1 = etaPoly p t s.prod := by
      exact congrArg (etaPoly p t) hprod.symm
    _ = (s.map (etaPoly p t)).prod :=
      etaPoly_multiset_prod_of_monic p t s hmonic
    _ = ((UniqueFactorizationMonoid.normalizedFactors f.1).map
          (etaPoly p t)).prod := by
      rfl

noncomputable def coeffFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ FactorData p n :=
  (coeffVectorEquivMonicDeg p n).trans (monicFactorEquiv p n)

def A_eq_factorData_sum
    (p : ℕ) [Fact p.Prime] (t : ZMod p) (n : ℕ) :
    A p t n =
      letI : Fintype (FactorData p n) :=
        Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)
      ∑ s : FactorData p n, factorWeight p t s := by
  classical
  let e := coeffFactorEquiv p n
  letI : Fintype (FactorData p n) :=
    Fintype.ofEquiv (Fin n → ZMod p) e
  unfold A
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (monicFromCoeffs p n a) =
    factorWeight p t
      (factorDataOf p n (coeffVectorToMonic p n a))
  exact etaPoly_eq_factorWeight p n t
    (coeffVectorToMonic p n a)

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Weil

noncomputable def kloostermanSumPrime (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then 0 else ZMod.stdAddChar (b * x + a * x⁻¹)

noncomputable def zmodInvEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃ ZMod p where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv

def PrimeNondegenerateWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    a ≠ 0 → b ≠ 0 →
      ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p

noncomputable def weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (m n : ZMod p) : ℂ :=
  ∑ x : ZMod p,
    if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)

def kloostermanSumPrime_eq_weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    kloostermanSumPrime p a b = weilKloostermanPrime p b a := by
  rfl

def Weil1948PrimeKloostermanBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m n : ZMod p),
    m ≠ 0 → n ≠ 0 →
      ‖weilKloostermanPrime p m n‖ ≤ 2 * Real.sqrt p

def primeNondegenerateWeil_iff_weil1948 :
    PrimeNondegenerateWeil ↔ Weil1948PrimeKloostermanBound := by
  constructor
  · intro h p _ m n hm hn
    rw [← kloostermanSumPrime_eq_weilKloostermanPrime p n m]
    exact h p n m hn hm
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_eq_weilKloostermanPrime]
    exact h p b a hb ha

def weilKloostermanPrime_scaling
    (p : ℕ) [Fact p.Prime] (m n : ZMod p)
    (hm : m ≠ 0) :
    weilKloostermanPrime p m n =
      weilKloostermanPrime p 1 (m * n) := by
  unfold weilKloostermanPrime
  let e : ZMod p ≃ ZMod p :=
    Equiv.mulLeft₀ m hm
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = 0
  · subst x
    simp [e, Equiv.mulLeft₀]
  · have hmx : m * x ≠ 0 := mul_ne_zero hm hx
    have hminv : m * m⁻¹ = (1 : ZMod p) := mul_inv_cancel₀ hm
    change
      (if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)) =
      (if m * x = 0 then 0
       else ZMod.stdAddChar (1 * (m * x) + (m * n) * (m * x)⁻¹))
    rw [if_neg hx, if_neg hmx, one_mul, mul_inv_rev]
    congr 2
    calc
      n * x⁻¹ = (n * x⁻¹) * 1 := by rw [mul_one]
      _ = (n * x⁻¹) * (m * m⁻¹) := by rw [hminv]
      _ = m * n * (x⁻¹ * m⁻¹) := by ac_rfl

def kloostermanSumPrime_scaling
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hb : b ≠ 0) :
    kloostermanSumPrime p a b =
      kloostermanSumPrime p (b * a) 1 := by
  rw [kloostermanSumPrime_eq_weilKloostermanPrime]
  rw [weilKloostermanPrime_scaling p b a hb]
  rfl

def OneParameterPrimeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
    a ≠ 0 →
      ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p

def primeNondegenerateWeil_iff_oneParameter :
    PrimeNondegenerateWeil ↔ OneParameterPrimeWeil := by
  constructor
  · intro h p _ a ha
    exact h p a 1 ha one_ne_zero
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_scaling p a b hb]
    exact h p (b * a) (mul_ne_zero hb ha)

end RML.ExpSum.Weil

end

section

namespace RML.ExpSum.Carlitz

abbrev Fp (p : ℕ) := ZMod p
abbrev Ext (p n : ℕ) [Fact p.Prime] [NeZero n] := GaloisField p n

noncomputable def psiExt
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    AddChar (Ext p n) ℂ where
  toFun x := ZMod.stdAddChar (Algebra.trace (Fp p) (Ext p n) x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, AddChar.map_add_eq_mul]

noncomputable def Kext
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  exact ∑ x : Ext p n,
    if x = 0 then 0
    else psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)

noncomputable def degreeOneEquiv
    (p : ℕ) [Fact p.Prime] :
    Fp p ≃ₐ[Fp p] Ext p 1 :=
  (GaloisField.equivZmodP p).symm

def trace_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    Algebra.trace (Fp p) (Ext p 1) (degreeOneEquiv p x) = x := by
  rw [Algebra.trace_eq_of_algEquiv (degreeOneEquiv p) x]
  exact Algebra.trace_self_apply x

def psiExt_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    psiExt p 1 (degreeOneEquiv p x) = ZMod.stdAddChar x := by
  simp [psiExt, trace_degreeOneEquiv]

def Kext_one_eq_kloostermanSumPrime
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kext p 1 t = RML.ExpSum.Weil.kloostermanSumPrime p t 1 := by
  classical
  letI := Fintype.ofFinite (Ext p 1)
  let e := degreeOneEquiv p
  unfold Kext RML.ExpSum.Weil.kloostermanSumPrime
  symm
  refine Fintype.sum_equiv e.toEquiv
    (fun x : Fp p =>
      if x = 0 then (0 : ℂ) else
        ZMod.stdAddChar (1 * x + t * x⁻¹))
    (fun y : Ext p 1 =>
      if y = 0 then (0 : ℂ) else
        psiExt p 1 (y + algebraMap (Fp p) (Ext p 1) t * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [e, degreeOneEquiv]
  · have hex : e.toEquiv x ≠ 0 := by
      simpa using ((map_ne_zero e).2 hx)
    simp only [if_neg hx, if_neg hex]
    change ZMod.stdAddChar (1 * x + t * x⁻¹) =
      psiExt p 1
        (e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹)
    have het :
        e t = algebraMap (Fp p) (Ext p 1) t := by
      simpa using e.commutes t
    have harg :
        e (x + t * x⁻¹) =
          e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹ := by
      rw [map_add, map_mul, map_inv₀, het]
    rw [← harg, psiExt_degreeOneEquiv]
    simp

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

def minpoly_coeff_zero_ne_zero_of_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x).coeff 0 ≠ 0 := by
  intro h0
  have hXd : (X : Polynomial K) ∣ minpoly K x :=
    Polynomial.X_dvd_iff.mpr h0
  have hminIrred : Irreducible (minpoly K x) :=
    minpoly.irreducible (IsIntegral.of_finite K x)
  have hrev : minpoly K x ∣ (X : Polynomial K) :=
    (irreducible_X : Irreducible (X : Polynomial K)).dvd_symm hminIrred hXd
  obtain ⟨g, hg⟩ := hrev
  have heval := congrArg (fun f : Polynomial K => Polynomial.aeval x f) hg
  simp at heval
  exact hx heval

def adjoin_inv_eq_adjoin
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : x ≠ 0) :
    IntermediateField.adjoin K ({x⁻¹} : Set L) =
      IntermediateField.adjoin K ({x} : Set L) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (IntermediateField.adjoin K ({x} : Set L)).inv_mem
      (IntermediateField.mem_adjoin_simple_self K x)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    have hxin :
        x⁻¹ ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) :=
      IntermediateField.mem_adjoin_simple_self K x⁻¹
    have hinv :=
      (IntermediateField.adjoin K ({x⁻¹} : Set L)).inv_mem hxin
    simpa [hx] using hinv

def minpoly_inv_natDegree_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  have hxint : IsIntegral K x := IsIntegral.of_finite K x
  have hxinvint : IsIntegral K x⁻¹ := IsIntegral.of_finite K x⁻¹
  calc
    (minpoly K x⁻¹).natDegree =
        Module.finrank K
          (IntermediateField.adjoin K ({x⁻¹} : Set L)) := by
      symm
      exact IntermediateField.adjoin.finrank hxinvint
    _ =
        Module.finrank K
          (IntermediateField.adjoin K ({x} : Set L)) := by
      rw [adjoin_inv_eq_adjoin hx]
    _ = (minpoly K x).natDegree :=
      IntermediateField.adjoin.finrank hxint

noncomputable def invMinpolyCandidate
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (x : L) : Polynomial K :=
  C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse

def invMinpolyCandidate_monic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).Monic := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 := by
    exact minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have htrail : P.trailingCoeff = P.coeff 0 :=
    Polynomial.trailingCoeff_eq_coeff_zero hc
  unfold invMinpolyCandidate
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.reverse_leadingCoeff, htrail]
  exact inv_mul_cancel₀ hc

def invMinpolyCandidate_aeval_inv
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    Polynomial.aeval x⁻¹ (invMinpolyCandidate K L x) = 0 := by
  letI : Invertible x := invertibleOfNonzero hx
  unfold invMinpolyCandidate
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  apply mul_eq_zero_of_right
  change Polynomial.eval₂ (algebraMap K L) x⁻¹ (minpoly K x).reverse = 0
  have h :=
    (Polynomial.eval₂_reverse_eq_zero_iff
      (algebraMap K L) x (minpoly K x)).2
      (by simpa [Polynomial.aeval_def] using minpoly.aeval K x)
  simpa using h

def invMinpolyCandidate_natDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).natDegree =
      (minpoly K x).natDegree := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  unfold invMinpolyCandidate
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  exact hrevdeg

def minpoly_inv_eq_normalized_reverse
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    minpoly K x⁻¹ =
      invMinpolyCandidate K L x := by
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly
  · exact invMinpolyCandidate_monic hx
  · exact invMinpolyCandidate_aeval_inv hx
  · rw [Polynomial.degree_eq_natDegree
          (invMinpolyCandidate_monic hx).ne_zero,
      invMinpolyCandidate_natDegree hx,
      Polynomial.degree_eq_natDegree
        (minpoly.monic (IsIntegral.of_finite K x⁻¹)).ne_zero,
      minpoly_inv_natDegree_eq hx]

def reverse_nextCoeff_eq_coeff_one
    {K : Type*} [Field K] {P : Polynomial K}
    (hdeg : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0) :
    P.reverse.nextCoeff = P.coeff 1 := by
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  rw [Polynomial.nextCoeff_of_natDegree_pos
    (by simpa [hrevdeg] using hdeg)]
  rw [hrevdeg, Polynomial.coeff_reverse]
  rw [Polynomial.revAt_le (Nat.sub_le _ _)]
  have hcalc : P.natDegree - (P.natDegree - 1) = 1 := by omega
  rw [hcalc]

def minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).nextCoeff =
      (minpoly K x).coeff 1 / (minpoly K x).coeff 0 := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hdeg : 0 < P.natDegree :=
    minpoly.natDegree_pos (IsIntegral.of_finite K x)
  rw [minpoly_inv_eq_normalized_reverse hx]
  unfold invMinpolyCandidate
  rw [Polynomial.nextCoeff_C_mul,
    reverse_nextCoeff_eq_coeff_one hdeg hc]
  simp [P, div_eq_mul_inv, mul_comm]

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

def trace_carlitz_arg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (t : K) {x : L} (hx : x ≠ 0) :
    Algebra.trace K L
        (x + algebraMap K L t * x⁻¹) =
      (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L : K) *
        (-(minpoly K x).nextCoeff -
          t * ((minpoly K x).coeff 1 / (minpoly K x).coeff 0)) := by
  have hxtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x
  have hinvtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x⁻¹
  have hfin :
      Module.finrank (IntermediateField.adjoin K ({x⁻¹} : Set L)) L =
        Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L := by
    rw [adjoin_inv_eq_adjoin hx]
  have hnext :=
    minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
      (K := K) (L := L) hx
  rw [map_add]
  rw [show algebraMap K L t * x⁻¹ = t • x⁻¹ by
    rw [Algebra.smul_def]]
  rw [map_smul]
  rw [hxtrace, hinvtrace, hfin, hnext]
  push_cast
  ring

def psiExt_carlitz_arg_eq_etaPoly_pow
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (t : Fp p) {x : Ext p n} (hx : x ≠ 0) :
    psiExt p n
        (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      RML.ExpSum.Dickson.etaPoly p t (minpoly (Fp p) x) ^
        Module.finrank
          (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
          (Ext p n) := by
  have hc :
      (minpoly (Fp p) x).coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  rw [show psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      ZMod.stdAddChar
        (Algebra.trace (Fp p) (Ext p n)
          (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)) by rfl]
  rw [trace_carlitz_arg t hx]
  unfold RML.ExpSum.Dickson.etaPoly
  rw [dif_neg hc]
  simpa [nsmul_eq_mul] using
    (AddChar.map_nsmul_eq_pow
      ZMod.stdAddChar
      (Module.finrank
        (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
        (Ext p n))
      (-(minpoly (Fp p) x).nextCoeff -
        t * ((minpoly (Fp p) x).coeff 1 /
          (minpoly (Fp p) x).coeff 0)))

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

noncomputable def conjSigmaEquiv
    (F L : Type*) [Field F] [Field L] [Algebra F L] :
    (Σ c : ConjRootClass F L, c.carrier) ≃ L where
  toFun z := z.2.1
  invFun x := ⟨ConjRootClass.mk F x, ⟨x, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨c, ⟨x, hx⟩⟩
    have hc : ConjRootClass.mk F x = c :=
      ConjRootClass.mem_carrier.mp hx
    subst c
    rfl
  right_inv x := rfl

def sum_eq_sum_conjRootClass
    {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype L] [Fintype (ConjRootClass F L)]
    [∀ c : ConjRootClass F L, Fintype c.carrier]
    [AddCommMonoid M] (f : L → M) :
    (∑ x : L, f x) =
      ∑ c : ConjRootClass F L, ∑ x : c.carrier, f x.1 := by
  classical
  symm
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (conjSigmaEquiv F L)
    (fun z => f z.2.1) f (fun _ => rfl)

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

def conjCarrier_card_eq_minpoly_natDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n))
    [Fintype c.carrier] :
    Fintype.card c.carrier = c.minpoly.natDegree := by
  let e : c.carrier ≃ c.minpoly.rootSet (Ext p n) := {
    toFun x := ⟨x.1, by
      rw [c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    invFun x := ⟨x.1, by
      rw [← c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    left_inv x := by apply Subtype.ext; rfl
    right_inv x := by apply Subtype.ext; rfl
  }
  calc
    Fintype.card c.carrier =
        Fintype.card (c.minpoly.rootSet (Ext p n)) :=
      Fintype.card_congr e
    _ = c.minpoly.natDegree :=
      Polynomial.card_rootSet_eq_natDegree
        c.separable_minpoly c.splits_minpoly

def minpoly_eq_class_minpoly
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    minpoly (Fp p) (y : Ext p n) = c.minpoly := by
  have hy : ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
    ConjRootClass.mem_carrier.mp y.2
  calc
    minpoly (Fp p) (y : Ext p n) =
        (ConjRootClass.mk (Fp p) (y : Ext p n)).minpoly := by
      symm
      exact ConjRootClass.minpoly_mk (K := Fp p) (y : Ext p n)
    _ = c.minpoly := congrArg ConjRootClass.minpoly hy

def relative_finrank_eq_total_div_classDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    Module.finrank
        (IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n)))
        (Ext p n) =
      n / c.minpoly.natDegree := by
  let M :=
    IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n))
  have hyint : IsIntegral (Fp p) (y : Ext p n) :=
    IsIntegral.of_finite (Fp p) (y : Ext p n)
  have hbase :
      Module.finrank (Fp p) M = c.minpoly.natDegree := by
    calc
      Module.finrank (Fp p) M =
          (minpoly (Fp p) (y : Ext p n)).natDegree :=
        IntermediateField.adjoin.finrank hyint
      _ = c.minpoly.natDegree := by
        rw [minpoly_eq_class_minpoly p n y]
  have htotal :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdegpos : 0 < c.minpoly.natDegree := by
    rw [← minpoly_eq_class_minpoly p n y]
    exact minpoly.natDegree_pos hyint
  have hbase0 : Module.finrank (Fp p) M ≠ 0 := by
    rw [hbase]
    exact hdegpos.ne'
  have hcancel :=
    Module.finrank_div_finrank_cancel_left
      (Fp p) M (Ext p n) hbase0
  calc
    Module.finrank M (Ext p n) =
        Module.finrank (Fp p) (Ext p n) /
          Module.finrank (Fp p) M := hcancel.symm
    _ = n / c.minpoly.natDegree := by
      rw [htotal, hbase]

noncomputable def classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact ∑ c : ConjRootClass (Fp p) (Ext p n),
    if c = 0 then 0
    else (c.minpoly.natDegree : ℂ) *
      RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
        (n / c.minpoly.natDegree)

def Kext_eq_classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = classGhost p n t := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  unfold Kext classGhost
  rw [sum_eq_sum_conjRootClass
    (F := Fp p) (L := Ext p n) (M := ℂ)]
  apply Fintype.sum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl]
    apply Fintype.sum_eq_zero
    intro y
    have hy0 : (y : Ext p n) = 0 :=
      (ConjRootClass.mk_eq_zero_iff (K := Fp p) (y : Ext p n)).mp y.2
    simp [hy0]
  · rw [if_neg hc]
    calc
      (∑ y : c.carrier,
          if (y : Ext p n) = 0 then 0
          else psiExt p n
            ((y : Ext p n) +
              algebraMap (Fp p) (Ext p n) t * (y : Ext p n)⁻¹)) =
        ∑ _y : c.carrier,
          RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          apply Fintype.sum_congr
          intro y
          have hyne : (y : Ext p n) ≠ 0 := by
            intro hy0
            have hyc :
                ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
              ConjRootClass.mem_carrier.mp y.2
            rw [hy0, ConjRootClass.mk_zero] at hyc
            exact hc hyc.symm
          rw [if_neg hyne]
          rw [psiExt_carlitz_arg_eq_etaPoly_pow p n t hyne]
          rw [minpoly_eq_class_minpoly p n y]
          rw [relative_finrank_eq_total_div_classDegree p n y]
      _ =
        (c.minpoly.natDegree : ℂ) *
          RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          rw [← conjCarrier_card_eq_minpoly_natDegree p n c]
          simp [nsmul_eq_mul]

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

def RelevantIrred
    (p n : ℕ) [Fact p.Prime] :=
  {P : Polynomial (Fp p) //
    P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n}

noncomputable def classToRelevant
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n)) :
    RelevantIrred p n := by
  refine ⟨c.minpoly, c.monic_minpoly, c.irreducible_minpoly, ?_⟩
  have hd :
      c.minpoly.natDegree ∣
        Module.finrank (Fp p) (Ext p n) := by
    induction c with
    | h x =>
        simpa [ConjRootClass.minpoly_mk] using
          (minpoly.degree_dvd (IsIntegral.of_finite (Fp p) x))
  rw [GaloisField.finrank p (NeZero.ne n)] at hd
  exact hd

def classToRelevant_injective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Injective (classToRelevant p n) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg Subtype.val h

def classToRelevant_surjective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Surjective (classToRelevant p n) := by
  intro P
  rcases P with ⟨P, hmonic, hirr, hdeg⟩
  letI : Fact (Irreducible P) := ⟨hirr⟩
  let KP := AdjoinRoot P
  have hfinK :
      Module.finrank (Fp p) KP = P.natDegree := by
    exact finrank_quotient_span_eq_natDegree
  have hfinL :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdvd :
      Module.finrank (Fp p) KP ∣
        Module.finrank (Fp p) (Ext p n) := by
    rw [hfinK, hfinL]
    exact hdeg
  obtain ⟨phi⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd
      (F := Fp p) (K := KP) (L := Ext p n) hdvd
  let x : Ext p n := phi (AdjoinRoot.root P)
  have hx : Polynomial.aeval x P = 0 := by
    have htransport :=
      Polynomial.hom_eval₂
        P (AdjoinRoot.of P) phi.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root, map_zero] at htransport
    have hcomp :
        phi.toRingHom.comp (AdjoinRoot.of P) =
          algebraMap (Fp p) (Ext p n) := by
      ext a
      exact phi.commutes a
    rw [hcomp] at htransport
    exact htransport.symm
  let c := ConjRootClass.mk (Fp p) x
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change c.minpoly = P
  rw [ConjRootClass.minpoly_mk]
  exact (minpoly.eq_of_irreducible_of_monic hirr hx hmonic).symm

noncomputable def classRelevantEquiv
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ConjRootClass (Fp p) (Ext p n) ≃ RelevantIrred p n :=
  Equiv.ofBijective (classToRelevant p n)
    ⟨classToRelevant_injective p n,
     classToRelevant_surjective p n⟩

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial

noncomputable def irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n))
      (classRelevantEquiv p n)
  exact ∑ P : RelevantIrred p n,
    (P.1.natDegree : ℂ) *
      RML.ExpSum.Dickson.etaPoly p t P.1 ^
        (n / P.1.natDegree)

def minpoly_zero_class_eq_X
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    (0 : ConjRootClass (Fp p) (Ext p n)).minpoly =
      (X : Polynomial (Fp p)) := by
  change minpoly (Fp p) (0 : Ext p n) = X
  simpa using
    (minpoly.eq_X_sub_C (Ext p n) (0 : Fp p))

def classGhost_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    classGhost p n t = irredGhost p n t := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  let e := classRelevantEquiv p n
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n)) e
  unfold classGhost irredGhost
  refine Fintype.sum_equiv e
    (fun c : ConjRootClass (Fp p) (Ext p n) =>
      if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree))
    (fun P : RelevantIrred p n =>
      (P.1.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t P.1 ^
          (n / P.1.natDegree)) ?_
  intro c
  change
    (if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)) =
      (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl, minpoly_zero_class_eq_X p n]
    simp [RML.ExpSum.Dickson.etaPoly]
    rw [zero_pow (NeZero.ne n)]
  · rw [if_neg hc]

def Kext_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = irredGhost p n t := by
  rw [Kext_eq_classGhost, classGhost_eq_irredGhost]

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

def prod_heq_of_heq
    {α α' β β' : Type}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : a ≍ a') (hb : b ≍ b') :
    (a,b) ≍ (a',b') := by
  cases ha
  cases hb
  rfl

def nested_sigma_heq
    {α : Type}
    {γ : α → Type}
    {δ : (a : α) → γ a → Type}
    {a a' : α} (ha : a = a')
    {q : γ a} {q' : γ a'}
    (hq : q ≍ q')
    {k : δ a q} {k' : δ a' q'}
    (hk : k ≍ k') :
    (Sigma.mk q k : Σ z : γ a, δ a z) ≍
      (Sigma.mk q' k' : Σ z : γ a', δ a' z) := by
  subst a'
  have hqe : q = q' := eq_of_heq hq
  subst q'
  have hke : k = k' := eq_of_heq hk
  subst k'
  rfl

noncomputable instance factorDataFintype
    (p n : ℕ) [Fact p.Prime] :
    Fintype (FactorData p n) :=
  Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)

noncomputable instance relevantIrredFintype
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Fintype (RelevantIrred p n) := by
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact Fintype.ofEquiv
    (ConjRootClass (Fp p) (Ext p n))
    (classRelevantEquiv p n)

abbrev PointedFactorData
    (p n : ℕ) [Fact p.Prime] :=
  Σ s : FactorData p n,
    Σ q : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset},
      Fin (s.1.count q.1)

abbrev PrimePowerDecomp
    (p n : ℕ) [Fact p.Prime] :=
  Σ j : Fin n,
    RelevantIrred p (j.1 + 1) ×
      FactorData p (n - (j.1 + 1))

noncomputable def primePowerToPointed
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n → PointedFactorData p n := by
  rintro ⟨j, P, u⟩
  let d := P.1.natDegree
  have hdpos : 0 < d := P.2.2.1.natDegree_pos
  have hdvd : d ∣ j.1 + 1 := P.2.2.2
  let r := (j.1 + 1) / d
  have hrpos : 0 < r := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
  have hrd : r * d = j.1 + 1 := by
    dsimp [r]
    exact Nat.div_mul_cancel hdvd
  let sm : Multiset (Polynomial (ZMod p)) :=
    Multiset.replicate r P.1 + u.1
  have hfac :
      ∀ q ∈ sm, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · have hqp : q = P.1 :=
        (Multiset.mem_replicate.mp hq).2
      subst q
      exact ⟨P.2.2.1, P.2.1⟩
    · exact u.2.1 q hq
  have hdeg :
      (sm.map Polynomial.natDegree).sum = n := by
    dsimp [sm]
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate]
    rw [Nat.nsmul_eq_mul, u.2.2, hrd]
    have hjle : j.1 + 1 ≤ n := by omega
    omega
  let s : FactorData p n := ⟨sm, hfac, hdeg⟩
  have hmem : P.1 ∈ s.1.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hrne, rfl⟩)
  let qsub : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset} :=
    ⟨P.1, hmem⟩
  have hcount : r - 1 < s.1.count P.1 := by
    dsimp [s, sm]
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  exact ⟨s, qsub, ⟨r - 1, hcount⟩⟩

noncomputable def pointedToPrimePower
    (p n : ℕ) [Fact p.Prime] :
    PointedFactorData p n → PrimePowerDecomp p n := by
  rintro ⟨s, qsub, k⟩
  let q := qsub.1
  have hq : q ∈ s.1 := by
    exact Multiset.mem_toFinset.mp qsub.2
  have hqfac := s.2.1 q hq
  have hdpos : 0 < q.natDegree := hqfac.1.natDegree_pos
  let r := k.1 + 1
  have hrcount : r ≤ s.1.count q := by
    simpa [r, q] using Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate r q ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  let um : Multiset (Polynomial (ZMod p)) :=
    s.1 - Multiset.replicate r q
  have hadd : Multiset.replicate r q + um = s.1 := by
    dsimp [um]
    exact add_tsub_cancel_of_le hrep
  have hjle : r * q.natDegree ≤ n := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    omega
  have hjpos : 0 < r * q.natDegree := Nat.mul_pos (by
    dsimp [r]; omega) hdpos
  let jval := r * q.natDegree
  let j : Fin n := ⟨jval - 1, by
    dsimp [jval]
    omega⟩
  have hj1 : j.1 + 1 = jval := by
    dsimp [j, jval]
    omega
  let P : RelevantIrred p (j.1 + 1) := by
    refine ⟨q, hqfac.2, hqfac.1, ?_⟩
    rw [hj1]
    exact dvd_mul_left q.natDegree r
  have hufac :
      ∀ a ∈ um, Irreducible a ∧ a.Monic := by
    intro a ha
    have ha' : a ∈ s.1 := by
      rw [← hadd]
      exact Multiset.mem_add.mpr (Or.inr ha)
    exact s.2.1 a ha'
  have hudeg :
      (um.map Polynomial.natDegree).sum =
        n - (j.1 + 1) := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    rw [hj1]
    omega
  let u : FactorData p (n - (j.1 + 1)) :=
    ⟨um, hufac, hudeg⟩
  exact ⟨j, P, u⟩

def pointed_primePower_left
    (p n : ℕ) [Fact p.Prime]
    (z : PrimePowerDecomp p n) :
    pointedToPrimePower p n (primePowerToPointed p n z) = z := by
  rcases z with ⟨j, P, u⟩
  let out :=
    pointedToPrimePower p n
      (primePowerToPointed p n ⟨j, (P, u)⟩)
  have hdpos : 0 < P.1.natDegree := P.2.2.1.natDegree_pos
  have hdvd : P.1.natDegree ∣ j.1 + 1 := P.2.2.2
  have hqpos : 0 < (j.1 + 1) / P.1.natDegree := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hqone : 1 ≤ (j.1 + 1) / P.1.natDegree := by omega
  have hmul :
      ((j.1 + 1) / P.1.natDegree) * P.1.natDegree = j.1 + 1 :=
    Nat.div_mul_cancel hdvd
  have hidx :
      (((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1 = j.1 := by
    rw [Nat.sub_add_cancel hqone, hmul]
    omega
  have hidx1 :
      ((((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1) + 1 = j.1 + 1 := by
    rw [hidx]
  have hres :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1) -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 = u.1 := by
    exact add_tsub_cancel_left _ _
  have hrepQ :
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
        P.1 ::ₘ Multiset.replicate
          ((j.1 + 1) / P.1.natDegree - 1) P.1 := by
    calc
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
          Multiset.replicate
            (((j.1 + 1) / P.1.natDegree - 1) + 1) P.1 := by
              rw [Nat.sub_add_cancel hqone]
      _ = _ := Multiset.replicate_succ _ _
  have hres' :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1).erase P.1 -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree - 1) P.1 = u.1 := by
    simpa [hrepQ] using hres
  have hj : out.1 = j := by
    apply Fin.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul] using hidx
  have hPval : out.2.1.1 = P.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1]
  have hUval : out.2.2.1 = u.1 := by
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1] using hres'
  have hjval : out.1.1 = j.1 := congrArg Fin.val hj
  have hpPred :
      ∀ Q : Polynomial (ZMod p),
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ out.1.1 + 1) ↔
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ j.1 + 1) := by
    intro Q
    rw [hjval]
  have huPred :
      ∀ sm : Multiset (Polynomial (ZMod p)),
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (out.1.1 + 1)) ↔
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (j.1 + 1)) := by
    intro sm
    rw [hjval]
  have hP : out.2.1 ≍ P := by
    exact (Subtype.heq_iff_coe_eq hpPred).2 hPval
  have hU : out.2.2 ≍ u := by
    exact (Subtype.heq_iff_coe_eq huPred).2 hUval
  have hsnd : out.2 ≍ (P, u) :=
    prod_heq_of_heq hP hU
  exact Sigma.ext hj hsnd

def primePower_pointed_left
    (p n : ℕ) [Fact p.Prime]
    (z : PointedFactorData p n) :
    primePowerToPointed p n (pointedToPrimePower p n z) = z := by
  rcases z with ⟨s, q, k⟩
  let out :=
    primePowerToPointed p n
      (pointedToPrimePower p n ⟨s, ⟨q, k⟩⟩)
  have hqmem : q.1 ∈ s.1 :=
    Multiset.mem_toFinset.mp q.2
  have hdpos : 0 < q.1.natDegree :=
    (s.2.1 q.1 hqmem).1.natDegree_pos
  have hrcount : k.1 + 1 ≤ s.1.count q.1 :=
    Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate (k.1 + 1) q.1 ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  have hcancel :
      Multiset.replicate (k.1 + 1) q.1 +
          (s.1 - Multiset.replicate (k.1 + 1) q.1) = s.1 :=
    add_tsub_cancel_of_le hrep
  have hprodpos : 0 < (k.1 + 1) * q.1.natDegree :=
    Nat.mul_pos (by omega) hdpos
  have hsubadd :
      (k.1 + 1) * q.1.natDegree - 1 + 1 =
        (k.1 + 1) * q.1.natDegree :=
    Nat.sub_add_cancel (by omega)
  have hdiv :
      ((k.1 + 1) * q.1.natDegree) / q.1.natDegree =
        k.1 + 1 := by
    simpa [Nat.mul_comm] using Nat.mul_div_right (k.1 + 1) hdpos
  have hidx :
      (((k.1 + 1) * q.1.natDegree - 1 + 1) /
          q.1.natDegree) - 1 = k.1 := by
    rw [hsubadd, hdiv]
    omega
  have hsval :
      Multiset.replicate
          (((k.1 + 1) * q.1.natDegree - 1 + 1) /
            q.1.natDegree) q.1 +
        (s.1 - q.1 ::ₘ Multiset.replicate k.1 q.1) = s.1 := by
    rw [hsubadd, hdiv]
    simpa [Multiset.replicate_succ] using hcancel
  have hs : out.1 = s := by
    apply Subtype.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx] using hsval
  have hqval : out.2.1.1 = q.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx]
  have hkval : out.2.2.1 = k.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx]
  have hsvalFD : out.1.1 = s.1 := congrArg Subtype.val hs
  have hqPred :
      ∀ a : Polynomial (ZMod p),
        a ∈ out.1.1.toFinset ↔ a ∈ s.1.toFinset := by
    intro a
    rw [hsvalFD]
  have hQ : out.2.1 ≍ q := by
    exact (Subtype.heq_iff_coe_eq hqPred).2 hqval
  have hcount :
      out.1.1.count out.2.1.1 = s.1.count q.1 := by
    rw [hqval, hsvalFD]
  have hkPred :
      ∀ i : ℕ,
        i < out.1.1.count out.2.1.1 ↔
          i < s.1.count q.1 := by
    intro i
    rw [hcount]
  have hK : out.2.2 ≍ k := by
    exact (Fin.heq_ext_iff hcount).2 hkval
  have hsnd : out.2 ≍
      (⟨q, k⟩ :
        Σ q' : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q'.1)) :=
    @nested_sigma_heq
      (FactorData p n)
      (fun ss => {a : Polynomial (ZMod p) // a ∈ ss.1.toFinset})
      (fun ss qq => Fin (ss.1.count qq.1))
      out.1 s hs
      out.2.1 q hQ
      out.2.2 k hK
  exact Sigma.ext hs hsnd

noncomputable def primePowerPointedEquiv
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n ≃ PointedFactorData p n where
  toFun := primePowerToPointed p n
  invFun := pointedToPrimePower p n
  left_inv := pointed_primePower_left p n
  right_inv := primePower_pointed_left p n

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

noncomputable def primePowerWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) : ℂ :=
  let j := z.1
  let P := z.2.1
  let u := z.2.2
  (P.1.natDegree : ℂ) *
    etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
      factorWeight p t u

noncomputable def pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PointedFactorData p n) : ℂ :=
  (z.2.1.1.natDegree : ℂ) * factorWeight p t z.1

def pointedWeight_primePowerToPointed
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) :
    pointedWeight p n t (primePowerToPointed p n z) =
      primePowerWeight p n t z := by
  rcases z with ⟨j, P, u⟩
  unfold pointedWeight primePowerWeight
  simp [primePowerToPointed, factorWeight,
    Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate,
    mul_assoc]

open Polynomial
open RML.ExpSum.Dickson

def sum_count_natDegree
    {p : ℕ} (s : Multiset (Polynomial (ZMod p))) :
    ∑ q ∈ s.toFinset, s.count q * q.natDegree =
      (s.map Polynomial.natDegree).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a ∈ s
      · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
          ext q
          simp [ha]
        rw [hfin]
        calc
          ∑ q ∈ s.toFinset, (a ::ₘ s).count q * q.natDegree =
              ∑ q ∈ s.toFinset,
                (s.count q + if q = a then 1 else 0) * q.natDegree := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Multiset.count_cons]
          _ = (∑ q ∈ s.toFinset, s.count q * q.natDegree) +
                a.natDegree := by
                  simp only [add_mul]
                  rw [Finset.sum_add_distrib]
                  have hamem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
                  simp [hamem]
          _ = (s.map Polynomial.natDegree).sum + a.natDegree := by
                  rw [ih]
          _ = ((a ::ₘ s).map Polynomial.natDegree).sum := by
                  simp [add_comm]
      · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext q
          simp
        rw [hfin, Finset.sum_insert]
        · have hsum :
              ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x.natDegree =
                ∑ x ∈ s.toFinset, s.count x * x.natDegree := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := by
              intro h
              subst x
              exact ha (Multiset.mem_toFinset.mp hx)
            simp [hxa]
          rw [hsum, ih]
          simp [ha, add_comm]
        · simpa using ha

def pointedFiber_sum
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : FactorData p n) :
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      (n : ℂ) * factorWeight p t s := by
  classical
  have hsplit :
      (∑ z :
          (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
            Fin (s.1.count q.1)),
        (z.1.1.natDegree : ℂ) * factorWeight p t s) =
        ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          ∑ _k : Fin (s.1.count q.1),
            (q.1.natDegree : ℂ) * factorWeight p t s := by
    simpa using
      (Fintype.sum_sigma'
        (fun (q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset})
          (_k : Fin (s.1.count q.1)) =>
            (q.1.natDegree : ℂ) * factorWeight p t s))
  have hqsum :
      (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) = (n : ℂ) := by
    let S := s.1.toFinset
    let f : Polynomial (ZMod p) → ℂ :=
      fun q => (s.1.count q : ℂ) * (q.natDegree : ℂ)
    change (∑ q : S, f q.1) = (n : ℂ)
    rw [show (Finset.univ : Finset S) = S.attach from Finset.univ_eq_attach S]
    rw [Finset.sum_attach]
    dsimp [S, f]
    have hdeg := sum_count_natDegree s.1
    rw [s.2.2] at hdeg
    exact_mod_cast hdeg
  calc
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ∑ _k : Fin (s.1.count q.1),
          (q.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ((s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
          factorWeight p t s := by
            apply Fintype.sum_congr
            intro q
            simp [nsmul_eq_mul]
            ring
    _ = (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
        factorWeight p t s := by
          rw [Finset.sum_mul]
    _ = (n : ℂ) * factorWeight p t s := by rw [hqsum]

open Polynomial
open RML.ExpSum.Dickson

def sum_primePowerWeight_eq_sum_pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ z : PointedFactorData p n, pointedWeight p n t z := by
  classical
  exact Fintype.sum_equiv
    (primePowerPointedEquiv p n)
    (primePowerWeight p n t)
    (pointedWeight p n t)
    (fun z => (pointedWeight_primePowerToPointed p n t z).symm)

def sum_pointedWeight_eq_n_mul_A
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
      (n : ℂ) * A p t n := by
  classical
  have hsplit :
      (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := by
    simpa [pointedWeight] using
      (Fintype.sum_sigma'
        (fun (s : FactorData p n)
          (z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1))) =>
            (z.1.1.natDegree : ℂ) * factorWeight p t s))
  calc
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ = ∑ s : FactorData p n,
          (n : ℂ) * factorWeight p t s := by
          apply Fintype.sum_congr
          intro s
          exact pointedFiber_sum p n t s
    _ = (n : ℂ) *
          (∑ s : FactorData p n, factorWeight p t s) := by
          rw [Finset.mul_sum]
    _ = (n : ℂ) * A p t n := by
          rw [A_eq_factorData_sum]

def sum_primePowerWeight_eq_ghost_convolution
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  classical
  have hsplit :
      (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
        ∑ j : Fin n,
          ∑ pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1)),
            primePowerWeight p n t ⟨j, pu⟩ := by
    simpa using
      (Fintype.sum_sigma'
        (fun (j : Fin n)
          (pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1))) =>
            primePowerWeight p n t ⟨j, pu⟩))
  rw [hsplit]
  apply Fintype.sum_congr
  intro j
  rw [Fintype.sum_prod_type]
  change
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1))
  calc
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      ∑ P : RelevantIrred p (j.1 + 1),
        ((P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
          (∑ u : FactorData p (n - (j.1 + 1)),
            factorWeight p t u) := by
              apply Fintype.sum_congr
              intro P
              rw [Finset.mul_sum]
    _ = (∑ P : RelevantIrred p (j.1 + 1),
          (P.1.natDegree : ℂ) *
            etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
        (∑ u : FactorData p (n - (j.1 + 1)),
          factorWeight p t u) := by
            rw [Finset.sum_mul]
    _ = irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1)) := by
          rw [A_eq_factorData_sum]
          rfl

open Polynomial
open RML.ExpSum.Dickson

def newton_irredGhost
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  calc
    (n : ℂ) * A p t n =
        ∑ z : PointedFactorData p n, pointedWeight p n t z :=
      (sum_pointedWeight_eq_n_mul_A p n t).symm
    _ = ∑ z : PrimePowerDecomp p n, primePowerWeight p n t z :=
      (sum_primePowerWeight_eq_sum_pointedWeight p n t).symm
    _ = ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) :=
      sum_primePowerWeight_eq_ghost_convolution p n t

def newton_Kext
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        Kext p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  rw [newton_irredGhost p n t]
  apply Fintype.sum_congr
  intro j
  rw [Kext_eq_irredGhost]

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open PowerSeries

noncomputable def KSeries (K : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else K n / (n : ℂ)

noncomputable def quadraticL (K1 q : ℂ) : ℂ⟦X⟧ :=
  1 + C K1 * X + C q * X ^ 2

@[simp] def constantCoeff_quadraticL (K1 q : ℂ) :
    constantCoeff (quadraticL K1 q) = 1 := by
  simp [quadraticL]

private def logDerivative_mul_one_add_X :
    d⁄dX ℂ (log ℂ) * (1 + X) = 1 := by
  rw [deriv_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => rw [map_add, coeff_zero_mul_X, coeff_mk]; simp
  | succ n => rw [map_add, coeff_succ_mul_X]; simp [coeff_mk, pow_succ]

def derivative_logOf_mul_self
    {f : ℂ⟦X⟧} (hf : constantCoeff f = 1) :
    d⁄dX ℂ (logOf f) * f = d⁄dX ℂ f := by
  have hg0 : constantCoeff (f - 1) = 0 := by
    simp [hf]
  have hg : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' hg0
  rw [logOf_eq, derivative_subst hg]
  have hlog :=
    congrArg (fun s : ℂ⟦X⟧ => substAlgHom hg s)
      logDerivative_mul_one_add_X
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hlog
  have hlog' :
      ((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f = 1 := by
    simpa [← coe_substAlgHom hg] using hlog
  rw [Derivation.map_sub, derivative_one, sub_zero]
  calc
    ((d⁄dX ℂ (log ℂ)).subst (f - 1) * d⁄dX ℂ f) * f =
        d⁄dX ℂ f * (((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f) := by
          ring
    _ = d⁄dX ℂ f := by rw [hlog', mul_one]

@[simp] def coeff_KSeries_succ (K : ℕ → ℂ) (n : ℕ) :
    coeff (n + 1) (KSeries K) = K (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  simp [KSeries]

def coeff_derivative_KSeries (K : ℕ → ℂ) (n : ℕ) :
    coeff n (d⁄dX ℂ (KSeries K)) = K (n + 1) := by
  rw [coeff_derivative, coeff_KSeries_succ]
  have hcast : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by
    norm_num
  rw [hcast]
  field_simp

def coeff_quadraticL_of_three_le
    (K1 q : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    coeff n (quadraticL K1 q) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [quadraticL, coeff_X, coeff_X_pow, hn0, hn1, hn2]

def coeff_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) (r : ℕ) :
    coeff (r + 2) (D * quadraticL K1 q) =
      coeff (r + 2) D +
        K1 * coeff (r + 1) D +
        q * coeff r D := by
  have h1 :
      coeff (r + 2) (D * (C K1 * X)) =
        coeff (r + 1) D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    rw [show r + 2 = (r + 1) + 1 by omega]
    simpa [coeff_mul_C] using
      (coeff_mul_X_pow (D * C K1) 1 0)
  have h2 :
      coeff (r + 2) (D * (C q * X ^ 2)) =
        coeff r D * q := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow]
    simp [coeff_mul_C]
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

def recurrence_shifted_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ r : ℕ,
      K (r + 3) + K 1 * K (r + 2) + q * K (r + 1) = 0 := by
  intro r
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff (r + 2)) hder
  rw [coeff_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries,
    coeff_derivative_KSeries] at hc
  rw [coeff_derivative, coeff_quadraticL_of_three_le (K 1) q (by omega)] at hc
  simp at hc
  simpa [mul_comm, mul_left_comm, mul_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

def recurrence_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ n : ℕ, 1 ≤ n →
      K (n + 2) + K 1 * K (n + 1) + q * K n = 0 := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    recurrence_shifted_of_generating_identity K q hgen r

open PowerSeries

def coeff_one_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) :
    coeff 1 (D * quadraticL K1 q) =
      coeff 1 D + K1 * coeff 0 D := by
  have h1 :
      coeff 1 (D * (C K1 * X)) =
        coeff 0 D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    simpa [coeff_mul_C] using
      (coeff_mul_X_pow (D * C K1) 1 0)
  have h2 :
      coeff 1 (D * (C q * X ^ 2)) = 0 := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow']
    simp
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

def K_two_eq_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    K 2 = 2 * q - K 1 ^ 2 := by
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff 1) hder
  rw [coeff_one_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries] at hc
  rw [coeff_derivative] at hc
  have hq2 : coeff 2 (quadraticL (K 1) q) = q := by
    simp [quadraticL]
  rw [hq2] at hc
  norm_num at hc ⊢
  linear_combination hc

open Polynomial PowerSeries

noncomputable def spectralPoly (K1 q : ℂ) : ℂ[X] :=
  Polynomial.X ^ 2 +
    (Polynomial.C K1 * Polynomial.X +
      Polynomial.C q)

def spectralPoly_degree (K1 q : ℂ) :
    (spectralPoly K1 q).degree = 2 := by
  unfold spectralPoly
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 2
  · apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_mul_X_le K1).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)

def exists_spectral_roots_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∃ α β : ℂ,
      α + β = -K 1 ∧
      α * β = q ∧
      ∀ n : ℕ, 1 ≤ n →
        K n = -(α ^ n + β ^ n) := by
  have hdeg : 0 < (spectralPoly (K 1) q).degree := by
    rw [spectralPoly_degree]
    norm_num
  obtain ⟨α, hαroot⟩ := Complex.exists_root hdeg
  have hα' :
      α ^ 2 + (K 1 * α + q) = 0 := by
    simpa [spectralPoly, Polynomial.IsRoot] using hαroot
  have hα :
      α ^ 2 + K 1 * α + q = 0 := by
    linear_combination hα'
  let β : ℂ := -K 1 - α
  have hsum : α + β = -K 1 := by
    dsimp [β]
    ring
  have hprod : α * β = q := by
    dsimp [β]
    linear_combination -hα
  have hβ :
      β ^ 2 + K 1 * β + q = 0 := by
    dsimp [β]
    linear_combination hα
  have hK2 := K_two_eq_of_generating_identity K q hgen
  have hrec := recurrence_of_generating_identity K q hgen
  have hSrec :
      ∀ n : ℕ,
        (-(α ^ (n + 2) + β ^ (n + 2))) +
            K 1 * (-(α ^ (n + 1) + β ^ (n + 1))) +
            q * (-(α ^ n + β ^ n)) = 0 := by
    intro n
    rw [show n + 2 = n + 2 by rfl, show n + 1 = n + 1 by rfl]
    rw [pow_add, pow_add, pow_add, pow_add]
    norm_num
    linear_combination
      -(α ^ n) * hα - (β ^ n) * hβ
  have hshift :
      ∀ r : ℕ,
        K (r + 1) = -(α ^ (r + 1) + β ^ (r + 1)) := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero =>
        simpa [hsum]
    | one =>
        rw [hK2]
        have hsquare :
            α ^ 2 + β ^ 2 = (K 1) ^ 2 - 2 * q := by
          calc
            α ^ 2 + β ^ 2 =
                (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = (K 1) ^ 2 - 2 * q := by rw [hsum, hprod]; ring
        rw [hsquare]
        ring
    | more n ih0 ih1 =>
        have hk :=
          hrec (n + 1) (by omega)
        have hs := hSrec (n + 1)
        rw [ih1, ih0] at hk
        linear_combination hk - hs
  refine ⟨α, β, hsum, hprod, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift r

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open PowerSeries
open RML.ExpSum.Dickson

noncomputable def Kseq
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      Kext p (n + 1) t

@[simp] def Kseq_zero
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 0 = 0 := rfl

@[simp] def Kseq_succ
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    Kseq p t (n + 1) = Kext p (n + 1) t := by
  rfl

noncomputable def LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => A p t n

@[simp] def coeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    coeff n (LSeriesA p t) = A p t n := by
  simp [LSeriesA]

@[simp] def constantCoeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    constantCoeff (LSeriesA p t) = 1 := by
  change A p t 0 = 1
  exact A_zero_eq_one p t

def Kseq_one_eq_baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = baseKloosterman p t := by
  rw [Kseq_succ]
  rw [Kext_one_eq_kloostermanSumPrime]
  simp [baseKloosterman, RML.ExpSum.Weil.kloostermanSumPrime]

def LSeriesA_eq_quadratic
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    LSeriesA p t =
      quadraticL (Kseq p t 1) (p : ℂ) := by
  ext n
  rcases n with _ | _ | n
  · simp [LSeriesA, quadraticL, A_zero_eq_one]
  · rw [coeff_LSeriesA, A_one_eq_K]
    simp only [quadraticL, map_add, coeff_one, coeff_C_mul,
      coeff_X, coeff_X_pow]
    simpa using (Kseq_one_eq_baseKloosterman p t).symm
  · rcases n with _ | n
    · rw [coeff_LSeriesA, A_two_eq_card p ht]
      simp only [quadraticL, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
      simp
    · have hn3 : 3 ≤ n + 3 := by omega
      rw [show n + 1 + 1 + 1 = n + 3 by omega]
      rw [coeff_LSeriesA, A_eq_zero_of_three_le p (n + 3) hn3 t]
      simp only [quadraticL, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
      simp

def derivative_KSeries_mul_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    d⁄dX ℂ (KSeries (Kseq p t)) * LSeriesA p t =
      d⁄dX ℂ (LSeriesA p t) := by
  ext n
  rw [coeff_mul]
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 (d⁄dX ℂ (KSeries (Kseq p t))) *
        coeff ij.2 (LSeriesA p t)) =
      ∑ k ∈ Finset.range n.succ,
        coeff k (d⁄dX ℂ (KSeries (Kseq p t))) *
          coeff (n - k) (LSeriesA p t) := by
            exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j =>
                coeff i (d⁄dX ℂ (KSeries (Kseq p t))) *
                  coeff j (LSeriesA p t)) n
    _ = coeff n (d⁄dX ℂ (LSeriesA p t)) := by
      simp only [coeff_derivative_KSeries, coeff_LSeriesA]
      rw [coeff_derivative, coeff_LSeriesA]
      have hnewton := newton_Kext p (n + 1) t
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Kseq_succ, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm, mul_comm] using hnewton.symm

def generating_identity_with_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    KSeries (Kseq p t) = logOf (LSeriesA p t) := by
  have hK :=
    derivative_KSeries_mul_LSeriesA p t
  have hlog :
      d⁄dX ℂ (logOf (LSeriesA p t)) * LSeriesA p t =
        d⁄dX ℂ (LSeriesA p t) :=
    derivative_logOf_mul_self (constantCoeff_LSeriesA p t)
  have hunit : IsUnit (LSeriesA p t) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hder :
      d⁄dX ℂ (KSeries (Kseq p t)) =
        d⁄dX ℂ (logOf (LSeriesA p t)) :=
    hunit.mul_right_cancel (hK.trans hlog.symm)
  ext n
  rcases n with _ | n
  · simp [KSeries, constantCoeff_logOf (constantCoeff_LSeriesA p t)]
  · have hc := congrArg (coeff n) hder
    rw [coeff_derivative, coeff_derivative] at hc
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by
      simpa using hn0
    exact mul_right_cancel₀ hn hc

def carlitz_generating_identity
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    KSeries (Kseq p t) =
      logOf (quadraticL (Kseq p t 1) (p : ℂ)) := by
  rw [generating_identity_with_LSeriesA p t,
    LSeriesA_eq_quadratic p ht]

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Carlitz

open PowerSeries
open RML.ExpSum.Dickson

def carlitz_spectral_roots
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kseq p t 1 ∧
      α * β = (p : ℂ) ∧
      ∀ n : ℕ, 1 ≤ n →
        Kseq p t n = -(α ^ n + β ^ n) := by
  exact exists_spectral_roots_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

def carlitz_spectral_roots_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kext p 1 t ∧
      α * β = (p : ℂ) ∧
      ∀ r : ℕ,
        Kext p (r + 1) t = -(α ^ (r + 1) + β ^ (r + 1)) := by
  obtain ⟨α, β, hsum, hprod, hpow⟩ :=
    carlitz_spectral_roots p ht
  refine ⟨α, β, ?_, hprod, ?_⟩
  · simpa [Kseq_succ] using hsum
  · intro r
    simpa [Kseq_succ] using hpow (r + 1) (by omega)

end RML.ExpSum.Carlitz

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

noncomputable def errorAggregate
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ := by
  classical
  exact -1 +
    ∑ m : {m : ZMod p // m ≠ 0},
      Kseq p (m.1 ^ 2 * c) n

end RML.ExpSum.Stepanov

end

section

open scoped BigOperators

namespace RML.ExpSum.Stepanov

noncomputable def artinSchreierLinear (p n : ℕ) [Fact p.Prime] :
    GaloisField p n →ₗ[ZMod p] GaloisField p n :=
  (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)).toLinearMap -
    LinearMap.id

def artinSchreierLinear_apply (p n : ℕ) [Fact p.Prime]
    (x : GaloisField p n) : artinSchreierLinear p n x = x ^ p - x := by
  simp [artinSchreierLinear]

def artin_trace_zero (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (x : GaloisField p n) :
    Algebra.trace (ZMod p) (GaloisField p n) (x ^ p - x) = 0 := by
  apply (FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n))
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
  rw [GaloisField.finrank p hn, Nat.card_zmod]
  have hterm (i : ℕ) :
      (x ^ p - x) ^ (p ^ i) =
        x ^ (p ^ (i + 1)) - x ^ (p ^ i) := by
    change iterateFrobenius (GaloisField p n) p i (x ^ p - x) = _
    rw [map_sub]
    simp only [iterateFrobenius_def]
    congr 1
    rw [← pow_mul]
    congr 1
    simp [pow_succ, mul_comm]
  have hxp : x ^ p ^ n = x := by
    haveI := Fintype.ofFinite (GaloisField p n)
    have hc : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p n hn
    rw [← hc]
    exact FiniteField.pow_card x
  simp_rw [hterm]
  calc
    (∑ i ∈ Finset.range n,
        (x ^ (p ^ (i + 1)) - x ^ (p ^ i))) =
        x ^ (p ^ n) - x ^ (p ^ 0) :=
      Finset.sum_range_sub (fun i => x ^ (p ^ i)) n
    _ = 0 := by rw [hxp]; simp

noncomputable def artinKernelMap (p n : ℕ) [Fact p.Prime] :
    ZMod p →ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearMap.codRestrict (artinSchreierLinear p n).ker
    (Algebra.linearMap (ZMod p) (GaloisField p n)) (by
      intro r
      rw [LinearMap.mem_ker, artinSchreierLinear_apply,
        show (Algebra.linearMap (ZMod p) (GaloisField p n)) r =
          algebraMap (ZMod p) (GaloisField p n) r from rfl,
        ← (algebraMap (ZMod p) (GaloisField p n)).map_pow]
      simp)

def artinKernelMap_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (artinKernelMap p n) := by
  constructor
  · intro a b hab
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    exact congrArg Subtype.val hab
  · intro x
    have hxpow : (x : GaloisField p n) ^ p = x := by
      have hx := x.property
      rw [LinearMap.mem_ker, artinSchreierLinear_apply, sub_eq_zero] at hx
      exact hx
    have hxbot : (x : GaloisField p n) ∈ (⊥ : Subfield (GaloisField p n)) :=
      (Subfield.mem_bot_iff_pow_eq_self (GaloisField p n) p).mpr hxpow
    obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p (GaloisField p n)).mp hxbot
    refine ⟨(z : ZMod p), ?_⟩
    apply Subtype.ext
    change algebraMap (ZMod p) (GaloisField p n) (z : ZMod p) = x
    simpa using hz

noncomputable def artinKernelEquiv (p n : ℕ) [Fact p.Prime] :
    ZMod p ≃ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearEquiv.ofBijective (artinKernelMap p n)
    (artinKernelMap_bijective p n)

def finrank_artin_ker (p n : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (artinSchreierLinear p n).ker = 1 := by
  rw [← (artinKernelEquiv p n).finrank_eq]
  exact Module.finrank_self (ZMod p)

def artin_range_eq_trace_ker (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) :
    (artinSchreierLinear p n).range =
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
  have hle : (artinSchreierLinear p n).range ≤
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, artinSchreierLinear_apply]
    exact artin_trace_zero p n hn x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hart := LinearMap.finrank_range_add_finrank_ker
    (artinSchreierLinear p n)
  rw [finrank_artin_ker, GaloisField.finrank p hn] at hart
  have htrange : (Algebra.trace (ZMod p) (GaloisField p n)).range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Algebra.trace_surjective (ZMod p) (GaloisField p n))
  have htr := LinearMap.finrank_range_add_finrank_ker
    (Algebra.trace (ZMod p) (GaloisField p n))
  rw [htrange, finrank_top, Module.finrank_self,
    GaloisField.finrank p hn] at htr
  omega

abbrev ArtinSchreierFiber (p n : ℕ) [Fact p.Prime]
    (b : GaloisField p n) :=
  {x : GaloisField p n // artinSchreierLinear p n x = b}

noncomputable def artinFiberEquivKernel (p n : ℕ) [Fact p.Prime]
    (b x₀ : GaloisField p n) (hx₀ : artinSchreierLinear p n x₀ = b) :
    (artinSchreierLinear p n).ker ≃ ArtinSchreierFiber p n b where
  toFun k := ⟨x₀ + k, by
    rw [map_add, hx₀, k.property, add_zero]⟩
  invFun y := ⟨y - x₀, by
    rw [LinearMap.mem_ker, map_sub, y.property, hx₀, sub_self]⟩
  left_inv k := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

def card_artinSchreierFiber_of_trace_eq_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n)
    (hb : Algebra.trace (ZMod p) (GaloisField p n) b = 0) :
    Nat.card (ArtinSchreierFiber p n b) = p := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  have hmem : b ∈ (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    exact (LinearMap.mem_ker).mpr hb
  rw [← artin_range_eq_trace_ker p n hn] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  calc
    Fintype.card (ArtinSchreierFiber p n b) =
      Fintype.card (artinSchreierLinear p n).ker :=
      Fintype.card_congr (artinFiberEquivKernel p n b x₀ hx₀).symm
    _ = Fintype.card (ZMod p) :=
      Fintype.card_congr (artinKernelEquiv p n).toEquiv.symm
    _ = p := ZMod.card p

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open Classical
open Polynomial

abbrev QuadraticArtinCurvePoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × F // z.2 ^ 2 = (z.1 ^ p - z.1) ^ 2 - 4 * c}

abbrev ArtinUnitPoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × Fˣ // z.1 ^ p - z.1 = (z.2 : F) + c / (z.2 : F)}

noncomputable def quadraticArtinCurveEquivUnitPoints
    {F : Type*} [Field F] (p : ℕ) (c : F) (hc : c ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    QuadraticArtinCurvePoints p c ≃ ArtinUnitPoints p c where
  toFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := (u + z.1.2) / 2
    have ht : t ≠ 0 := by
      intro htz
      have hsum : u + z.1.2 = 0 := (div_eq_zero_iff).mp htz |>.resolve_right h2
      have hy : z.1.2 = -u := by linear_combination hsum
      have hz := z.2
      dsimp [u] at hy ⊢
      rw [hy] at hz
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      apply hc
      apply (mul_eq_zero.mp ?_).resolve_left h4
      linear_combination hz
    refine ⟨(z.1.1, Units.mk0 t ht), ?_⟩
    change u = t + c / t
    have hz := z.2
    have hprod : (u + z.1.2) * (u - z.1.2) = 4 * c := by
      dsimp [u] at hz ⊢
      linear_combination -hz
    have hquot : c / t = (u - z.1.2) / 2 := by
      apply (div_eq_iff ht).2
      dsimp [t]
      field_simp [h2]
      dsimp [u] at hprod
      linear_combination -hprod
    rw [hquot]
    dsimp [t]
    field_simp [h2]
    ring
  invFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := z.1.2
    refine ⟨(z.1.1, 2 * t - u), ?_⟩
    change (2 * t - u) ^ 2 = u ^ 2 - 4 * c
    have hz := z.2
    change u = t + c / t at hz
    have ht : t ≠ 0 := z.1.2.ne_zero
    field_simp at hz
    linear_combination -4 * hz
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [h2]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Units.ext
      dsimp
      field_simp [h2]
      ring

noncomputable def artinUnitEquivSigmaFiber
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) :
    ArtinUnitPoints p c ≃
      (t : (GaloisField p n)ˣ) ×
        ArtinSchreierFiber p n ((t : GaloisField p n) + c / (t : GaloisField p n)) where
  toFun z := ⟨z.1.2, ⟨z.1.1, by
    rw [artinSchreierLinear_apply]
    exact z.2⟩⟩
  invFun z := ⟨(z.2.1, z.1), by
    rw [← artinSchreierLinear_apply]
    exact z.2.2⟩
  left_inv z := by rfl
  right_inv z := by rfl

def card_artinSchreierFiber
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n) :
    Nat.card (ArtinSchreierFiber p n b) =
      if Algebra.trace (ZMod p) (GaloisField p n) b = 0 then p else 0 := by
  split_ifs with hb
  · exact card_artinSchreierFiber_of_trace_eq_zero p n hn b hb
  · haveI : IsEmpty (ArtinSchreierFiber p n b) := ⟨by
      intro x
      have hmem : b ∈ (artinSchreierLinear p n).range := ⟨x, x.2⟩
      rw [artin_range_eq_trace_ker p n hn, LinearMap.mem_ker] at hmem
      exact hb hmem⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

def sum_stdAddChar_mul (p : ℕ) [NeZero p] [Fact p.Prime]
    (A : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (m * A)) =
      if A = 0 then (p : ℂ) else 0 := by
  by_cases hA : A = 0
  · subst A
    simp [ZMod.card p]
  · rw [if_neg hA]
    simpa [mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hA))

noncomputable def extensionKloostermanScalarSum
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) (m : ZMod p) : ℂ :=
  by
    letI := Fintype.ofFinite (GaloisField p n)
    exact ∑ t : (GaloisField p n)ˣ,
      ZMod.stdAddChar
        (m * Algebra.trace (ZMod p) (GaloisField p n)
          ((t : GaloisField p n) + c / (t : GaloisField p n)))

def card_quadraticArtinCurve_eq_scalarSums
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p) (hn : n ≠ 0)
    (c : GaloisField p n) (hc : c ≠ 0) :
    (Nat.card (QuadraticArtinCurvePoints p c) : ℂ) =
      ∑ m : ZMod p, extensionKloostermanScalarSum p n c m := by
  letI := Fintype.ofFinite (GaloisField p n)
  letI : NeZero p := ⟨(show p.Prime from Fact.out).ne_zero⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  rw [Nat.card_congr (quadraticArtinCurveEquivUnitPoints p c hc h2)]
  rw [Nat.card_congr (artinUnitEquivSigmaFiber p n c)]
  rw [Nat.card_sigma]
  simp_rw [card_artinSchreierFiber p n hn]
  push_cast
  simp_rw [← sum_stdAddChar_mul p]
  rw [Finset.sum_comm]
  simp [extensionKloostermanScalarSum]

def eval_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (x : GaloisField p n) :
    (kloostermanCurvePolynomial p n c).eval x =
      (x ^ p - x) ^ 2 - 4 * algebraMap (ZMod p) (GaloisField p n) c := by
  simp only [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    eval_sub, eval_pow, eval_X, eval_C]
  rw [map_mul]
  rw [map_ofNat]

def card_quadraticArtinCurve_eq_hyperelliptic
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    letI := Fintype.ofFinite (GaloisField p n)
    Nat.card (QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c)) =
      (hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  let s := hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p n c)
  let e : QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c) ≃ ↑s :=
    { toFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      invFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      left_inv := fun z => by rfl
      right_inv := fun z => by rfl }
  calc
    Fintype.card (QuadraticArtinCurvePoints p
        (algebraMap (ZMod p) (GaloisField p n) c)) = Fintype.card ↑s :=
      Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

noncomputable def extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ u : (GaloisField p n)ˣ,
    psiExt p n
      (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹)

def scalarTraceSum_eq_extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) (m : ZMod p) :
    extensionKloostermanScalarSum p n c m =
      extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m * c) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum extensionKloostermanAB
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg ZMod.stdAddChar
  change m • (Algebra.trace (ZMod p) (GaloisField p n))
      ((u : GaloisField p n) + c / (u : GaloisField p n)) = _
  rw [← LinearMap.map_smul]
  congr 1
  simp only [Algebra.smul_def]
  field_simp

def scale_arg
    {F : Type*} [Field F] (M C U : F) (hM : M ≠ 0) :
    M * U + (M * C) * U⁻¹ =
      M * U + (M ^ 2 * C) * (M * U)⁻¹ := by
  rw [mul_inv_rev]
  have htail :
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
        (M * C) * U⁻¹ := by
    calc
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
          (M * M⁻¹) * ((M * C) * U⁻¹) := by
            ring
      _ = (M * C) * U⁻¹ := by
        rw [mul_inv_cancel₀ hM, one_mul]
  rw [htail]

noncomputable def extensionKloostermanAB0
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ x : GaloisField p n,
    if x = 0 then 0
    else psiExt p n (A * x + B * x⁻¹)

def extensionKloostermanAB_eq_AB0
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) :
    extensionKloostermanAB p n A B =
      extensionKloostermanAB0 p n A B := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanAB extensionKloostermanAB0
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ) else psiExt p n (A * x + B * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n (A * x.1 + B * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n (A * x.1 + B * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  exact Fintype.sum_equiv unitsEquivNeZero
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹))
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n (A * x.1 + B * x.1⁻¹))
    (fun _ => rfl)

def Kext_eq_AB0_one
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB0
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h0]

def extensionKloostermanAB0_scaling
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB0 p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c)) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  let M0 : GaloisField p n :=
    algebraMap (ZMod p) (GaloisField p n) m
  have hM0 : M0 ≠ 0 := by
    intro hzero
    apply hm
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    simpa [M0] using hzero
  let M : (GaloisField p n)ˣ := Units.mk0 M0 hM0
  unfold extensionKloostermanAB0
  refine Fintype.sum_equiv (Units.mulLeft M)
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (algebraMap (ZMod p) (GaloisField p n) m * x +
          (algebraMap (ZMod p) (GaloisField p n) m *
            algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹))
    (fun y : GaloisField p n =>
      if y = 0 then (0 : ℂ)
      else psiExt p n
        (1 * y +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst x
    simp [M, M0]
  · have hMx : M0 * x ≠ 0 := mul_ne_zero hM0 hx
    simp only [if_neg hx]
    have hcoe : ((Units.mulLeft M) x : GaloisField p n) = M0 * x := by
      rfl
    rw [if_neg (by simpa [hcoe] using hMx)]
    apply congrArg (psiExt p n)
    change
      M0 * x +
          (M0 * algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹ =
        1 * (M0 * x) +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) *
            (M0 * x)⁻¹
    rw [one_mul, map_mul, map_pow]
    exact scale_arg M0
      (algebraMap (ZMod p) (GaloisField p n) c) x hM0

def extensionKloostermanAB_scaling
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      Kext p n (m ^ 2 * c) := by
  rw [extensionKloostermanAB_eq_AB0]
  rw [Kext_eq_AB0_one]
  exact extensionKloostermanAB0_scaling p n c m hm

def scalarTraceSum_eq_Kext_sq
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanScalarSum p n
        (algebraMap (ZMod p) (GaloisField p n) c) m =
      Kext p n (m ^ 2 * c) := by
  rw [scalarTraceSum_eq_extensionKloostermanAB]
  exact extensionKloostermanAB_scaling p n c m hm

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

def Kseq_eq_Kext_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) (hn : n ≠ 0) :
    Kseq p t n = by
      letI : NeZero n := ⟨hn⟩
      exact Kext p n t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

def scalarTraceSum_zero
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) :
    extensionKloostermanScalarSum p n c 0 =
      ((p ^ n - 1 : ℕ) : ℂ) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum
  simp
  rw [Fintype.card_units]
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (NeZero.ne n)
  rw [hcard]

def errorAggregate_eq_Kext_sum
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hn : n ≠ 0) :
    errorAggregate p n c =
      -1 +
      ∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c)) := by
  classical
  unfold errorAggregate
  apply congrArg (fun z : ℂ => -1 + z)
  apply Finset.sum_congr rfl
  intro m hm
  exact Kseq_eq_Kext_of_ne_zero p n (m.1 ^ 2 * c) hn

def pointCountError_eq_errorAggregate
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    letI := Fintype.ofFinite (GaloisField p n)
    (((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) -
        (p ^ n : ℕ) =
      errorAggregate p n c := by
  classical
  letI : NeZero n := ⟨hn⟩
  letI := Fintype.ofFinite (GaloisField p n)
  have hcurve :=
    card_quadraticArtinCurve_eq_scalarSums
      p n hpodd hn
      (algebraMap (ZMod p) (GaloisField p n) c)
      (by
        intro hzero
        apply hc
        apply FaithfulSMul.algebraMap_injective
          (ZMod p) (GaloisField p n)
        simpa using hzero)
  have hcard :=
    card_quadraticArtinCurve_eq_hyperelliptic p n c
  have hsplit :
      (∑ m : ZMod p,
          extensionKloostermanScalarSum p n
            (algebraMap (ZMod p) (GaloisField p n) c) m) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun m : ZMod p =>
        extensionKloostermanScalarSum p n
          (algebraMap (ZMod p) (GaloisField p n) c) m) 0]
    rw [scalarTraceSum_zero]
    apply congrArg (fun z : ℂ => ((p ^ n - 1 : ℕ) : ℂ) + z)
    apply Finset.sum_congr rfl
    intro m hm
    exact scalarTraceSum_eq_Kext_sq p n c m.1 m.2
  have hcurveC :
      (((hyperellipticAffinePointFinset
          (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [← hsplit]
    rw [← hcurve]
    exact_mod_cast hcard.symm
  rw [errorAggregate_eq_Kext_sum p n c hn]
  rw [hcurveC]
  have hp_pos : 0 < p ^ n :=
    pow_pos (show 0 < p from (show p.Prime from Fact.out).pos) _
  have hp1 : 1 ≤ p ^ n := by omega
  rw [Nat.cast_sub hp1]
  have hsum :
      (∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c)) =
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (c * m.1 ^ 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_comm]
  rw [hsum]
  push_cast
  ring

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Carlitz

noncomputable def carlitzAlpha
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (carlitz_spectral_roots_Kext p ht)

noncomputable def carlitzBeta
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))

def carlitzAlpha_add_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t + carlitzBeta p t = -Kext p 1 t := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).1

def carlitzAlpha_mul_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t * carlitzBeta p t = (p : ℂ) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.1

def Kext_eq_neg_root_power_sum
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (r : ℕ) :
    Kext p (r + 1) t =
      -(carlitzAlpha p t ^ (r + 1) +
        carlitzBeta p t ^ (r + 1)) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.2 r

def Kext_eq_neg_root_power_sum_pos
    (p n : ℕ) [Fact p.Prime] {t : ZMod p}
    (ht : t ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    RML.ExpSum.Carlitz.Kext p n t =
      -(carlitzAlpha p t ^ n + carlitzBeta p t ^ n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa [Nat.succ_eq_add_one] using
    Kext_eq_neg_root_power_sum p ht r

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators

open Finset

noncomputable section

def evaluated_newton_identity {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map z).esymm k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * (Finset.univ.val.map z).esymm a.1 *
            ∑ i, z i ^ a.2 := by
  have h := congrArg (MvPolynomial.eval z)
    (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
  simpa [MvPolynomial.esymm, MvPolynomial.psum,
    Finset.esymm_map_val] using h

def card_newton_antidiagonal (k : ℕ) :
    #{a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} = k := by
  have heq : {a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} =
      (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hak⟩
      exact ⟨by
        intro hae
        subst a
        simp at hak, ha⟩
    · rintro ⟨hane, ha⟩
      refine ⟨ha, ?_⟩
      have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      have hale : a.1 ≤ k := by omega
      exact lt_of_le_of_ne hale (by
        intro hae
        apply hane
        apply Prod.ext
        · exact hae
        · omega)
  rw [heq, Finset.card_erase_of_mem]
  · simp
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)

def norm_esymm_power_le {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (N k : ℕ) (hN : 0 < N) :
    ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤ C ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : k = 0
      · subst k
        rw [Finset.esymm_map_val]
        simp
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hnewton := evaluated_newton_identity (fun i => z i ^ N) k
      have hterm : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal k, a.1 < k →
          ‖(-1 : ℂ) ^ a.1 *
              (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                ∑ i, (z i ^ N) ^ a.2‖ ≤ C ^ k := by
        intro a ha hak
        have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have ha2 : 0 < a.2 := by omega
        have hpow : ‖∑ i, z i ^ (N * a.2)‖ ≤ C :=
          hpower (N * a.2) (Nat.mul_pos hN ha2)
        have hesymm := ih a.1 hak
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [show (∑ i, (z i ^ N) ^ a.2) = ∑ i, z i ^ (N * a.2) by
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul]]
        calc
          ‖(Finset.univ.val.map fun i => z i ^ N).esymm a.1‖ *
              ‖∑ i, z i ^ (N * a.2)‖
              ≤ C ^ a.1 * C := mul_le_mul hesymm hpow (norm_nonneg _) (by positivity)
          _ = C ^ (a.1 + 1) := by rw [pow_succ]
          _ ≤ C ^ k := by
            exact pow_le_pow_right₀ hC (by omega)
      have hsum :
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖ ≤ k * C ^ k := by
        calc
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖
              ≤ ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  ‖(-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by
                exact norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal k with _a.1 < k, C ^ k := by
                exact Finset.sum_le_sum fun a ha => hterm a
                  (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          _ = k * C ^ k := by
                simp [card_newton_antidiagonal]
      have hleft :
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤
            k * C ^ k := by
        calc
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ =
              ‖(k : ℂ) * (Finset.univ.val.map fun i => z i ^ N).esymm k‖ := by
                simp
          _ = ‖(-1 : ℂ) ^ (k + 1) *
                ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by rw [hnewton]
          _ = ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by simp
          _ ≤ k * C ^ k := hsum
      have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      nlinarith

def norm_le_one_of_power_sums_bounded {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let d := Fintype.card ι
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hpowered : ∀ N : ℕ, 0 < N → ‖z i‖ ^ N < C ^ d + 1 := by
    intro N hN
    let pN : Polynomial ℂ :=
      ∏ j : ι, (Polynomial.X - Polynomial.C (z j ^ N))
    have hpNmonic : pN.Monic := by
      simpa [pN] using
        Polynomial.monic_prod_X_sub_C (fun j => z j ^ N) Finset.univ
    have hpNne : pN ≠ 0 := hpNmonic.ne_zero
    have hpNdegree : pN.natDegree = d := by
      simpa [pN, d] using
        (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
          (R := ℂ) Finset.univ (fun j : ι => z j ^ N))
    have hroot : pN.IsRoot (z i ^ N) := by
      rw [Polynomial.IsRoot.def]
      rw [show pN = ∏ j : ι,
        (Polynomial.X - Polynomial.C (z j ^ N)) by rfl]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hcoeff : ∀ k ∈ Finset.range pN.natDegree,
        ‖pN.coeff k‖₊ ≤ ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      intro k hk
      have hkd : k < d := by simpa [hpNdegree] using hk
      have hkcard : k ≤
          (Finset.univ.val.map fun j : ι => z j ^ N).card := by
        simpa using hkd.le
      have hvieta : pN.coeff k =
          (-1 : ℂ) ^ (Fintype.card ι - k) *
            (Finset.univ.val.map fun j => z j ^ N).esymm
              (Fintype.card ι - k) := by
        simpa [pN] using
          (Multiset.prod_X_sub_C_coeff
            (Finset.univ.val.map fun j => z j ^ N) hkcard)
      rw [hvieta]
      simp only [nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
      exact_mod_cast (calc
          ‖(Finset.univ.val.map fun j => z j ^ N).esymm
                (Fintype.card ι - k)‖
              ≤ C ^ (Fintype.card ι - k) :=
                norm_esymm_power_le z C hC hpower N _ hN
          _ ≤ C ^ d := pow_le_pow_right₀ hC (by simp [d]))
    have hcauchy : pN.cauchyBound ≤
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      rw [Polynomial.cauchyBound, hpNmonic.leadingCoeff, nnnorm_one, div_one]
      simpa [add_comm] using add_le_add_right (Finset.sup_le hcoeff) 1
    have hrootBound := Polynomial.IsRoot.norm_lt_cauchyBound hpNne hroot
    have hnormpow : ‖z i ^ N‖₊ <
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := hrootBound.trans_le hcauchy
    have hnormpowR :
        (‖z i ^ N‖₊ : ℝ) <
          ((1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ : NNReal) : ℝ) :=
      (NNReal.coe_lt_coe).2 hnormpow
    change ‖z i ^ N‖ < 1 + C ^ d at hnormpowR
    simpa [norm_pow, add_comm] using hnormpowR
  by_contra hi
  have hi1 : 1 < ‖z i‖ := lt_of_not_ge hi
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C ^ d + 1) hi1
  have hNpos : 0 < N := by
    by_contra hNzero
    have : N = 0 := Nat.eq_zero_of_not_pos hNzero
    subst N
    simp only [pow_zero] at hN
    nlinarith [pow_nonneg hCnonneg d]
  exact (hpowered N hNpos).asymm hN

def norm_le_one_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let K := n₀ + 1
  have hK : 0 < K := by simp [K]
  have hpowK : ‖z i ^ K‖ ≤ 1 :=
    norm_le_one_of_power_sums_bounded (fun j => z j ^ K) C hC (by
      intro n hn
      rw [show (∑ j, (z j ^ K) ^ n) = ∑ j, z j ^ (K * n) by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul]]
      apply hpower
      have : K ≤ K * n := by
        nth_rewrite 1 [← mul_one K]
        exact Nat.mul_le_mul_left K hn
      exact n₀.le_succ.trans this) i
  rw [norm_pow] at hpowK
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hK.ne').mp hpowK

end

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

abbrev CarlitzRootIndex (p : ℕ) :=
  {m : ZMod p // m ≠ 0} × Bool

noncomputable def normalizedCarlitzSquaredRoot
    (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (x : CarlitzRootIndex p) : ℂ :=
  let t := x.1.1 ^ 2 * c
  let root := if x.2 then carlitzAlpha p t else carlitzBeta p t
  root ^ 2 / (p : ℂ)

def natSqrt_even_primePower (p n : ℕ) :
    Nat.sqrt (p ^ (2 * n)) = p ^ n := by
  rw [show p ^ (2 * n) = (p ^ n) ^ 2 by
    rw [← pow_mul]
    congr 1
    omega]
  exact Nat.sqrt_eq' _

def eventually_kloostermanCurve_large
    (p : ℕ) [Fact p.Prime] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      100 * (2 * p + 1) * (Nat.sqrt (p ^ (2 * n)) + 1) <
        p ^ (2 * n) := by
  have hp1 : 1 < p := (show p.Prime from Fact.out).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (200 * (2 * p + 1)) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  rw [natSqrt_even_primePower]
  have hpowmono : p ^ n₀ ≤ p ^ n := Nat.pow_le_pow_right
    (show 0 < p from (show p.Prime from Fact.out).pos) hn
  have hconst : 200 * (2 * p + 1) < p ^ n := hn₀.trans_le hpowmono
  have hpownz : 0 < p ^ n := pow_pos
    (show 0 < p from (show p.Prime from Fact.out).pos) n
  have hone : 1 ≤ p ^ n := hpownz
  calc
    100 * (2 * p + 1) * (p ^ n + 1)
        ≤ 200 * (2 * p + 1) * p ^ n := by nlinarith
    _ < p ^ n * p ^ n := Nat.mul_lt_mul_of_pos_right hconst hpownz
    _ = p ^ (2 * n) := by rw [← pow_add]; congr 1; omega

def sum_normalizedCarlitzSquaredRoot_pow
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ x : CarlitzRootIndex p,
        normalizedCarlitzSquaredRoot p c x ^ n =
      (∑ m : {m : ZMod p // m ≠ 0},
        (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
          carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))) /
        (p : ℂ) ^ n := by
  rw [Fintype.sum_prod_type]
  simp only [normalizedCarlitzSquaredRoot, Fintype.sum_bool,
    if_pos, Bool.false_eq_true, if_false, div_pow, ← pow_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_div]

def rootPowerSum_eq_neg_errorAggregate_sub_one
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0)
    (hn : n ≠ 0) :
    (∑ m : {m : ZMod p // m ≠ 0},
      (carlitzAlpha p (m.1 ^ 2 * c) ^ n +
        carlitzBeta p (m.1 ^ 2 * c) ^ n)) =
      - errorAggregate p n c - 1 := by
  rw [errorAggregate_eq_Kext_sum p n c hn]
  have hs :
      (∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c))) =
      ∑ m : {m : ZMod p // m ≠ 0},
        -(carlitzAlpha p (m.1 ^ 2 * c) ^ n +
          carlitzBeta p (m.1 ^ 2 * c) ^ n) := by
    apply Finset.sum_congr rfl
    intro m hm
    have ht : m.1 ^ 2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 m.2) hc
    exact Kext_eq_neg_root_power_sum_pos p n ht hn
  rw [hs]
  rw [Finset.sum_neg_distrib]
  ring

def norm_natCast_sub_natCast_eq_intAbs (a b : ℕ) :
    ‖(a : ℂ) - (b : ℂ)‖ =
      ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by
  change ‖((a : ℤ) : ℂ) - ((b : ℤ) : ℂ)‖ = _
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]

def normalizedCarlitzSquaredRoot_powerSum_eventually
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ‖∑ x : CarlitzRootIndex p,
          normalizedCarlitzSquaredRoot p c x ^ n‖ ≤
        (160 * (2 * p + 1) + 2 : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_kloostermanCurve_large p
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₁ 1).trans hn
  have hlarge := hn₁ n hn1
  letI := Fintype.ofFinite (GaloisField p (2 * n))
  have hcurve := kloostermanCurve_defect_high_extension
    p (2 * n) hpodd c hc (by omega) hlarge
  have hpoint := pointCountError_eq_errorAggregate
    p (2 * n) hpodd c hc (by omega)
  let q := p ^ (2 * n)
  let card := (hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p (2 * n) c)).card
  let S : ℂ := ∑ m : {m : ZMod p // m ≠ 0},
    (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
      carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))
  have hS : S = (q : ℂ) - (card : ℂ) - 1 := by
    have hroot :=
      rootPowerSum_eq_neg_errorAggregate_sub_one p (2 * n) c hc (by omega)
    dsimp [S, q, card] at hroot ⊢
    rw [← hpoint] at hroot
    linear_combination hroot
  have hcurve' : |(card : ℤ) - (q : ℤ)| <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    simpa [card, q, natSqrt_even_primePower] using hcurve
  have hcurveR : ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    exact_mod_cast hcurve'
  rw [Int.cast_abs, Int.cast_sub] at hcurveR
  push_cast at hcurveR
  have hSnorm : ‖S‖ ≤
      (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
    rw [hS]
    apply le_of_lt
    calc
      ‖(q : ℂ) - (card : ℂ) - 1‖
          ≤ ‖(q : ℂ) - (card : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ((|(q : ℤ) - (card : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [norm_natCast_sub_natCast_eq_intAbs]
        simp
      _ = ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [abs_sub_comm]
      _ < (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) + 1 := by
        push_cast
        nlinarith [hcurveR]
      _ ≤ (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
        have hpown : (1 : ℝ) ≤ p ^ n := by
          exact_mod_cast (show 1 ≤ p ^ n from
            Nat.one_le_pow n p (show 0 < p from
              (show p.Prime from Fact.out).pos))
        push_cast
        nlinarith
  rw [sum_normalizedCarlitzSquaredRoot_pow]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpownpos : (0 : ℝ) < (p : ℝ) ^ n := by
    exact pow_pos (by exact_mod_cast
      (show 0 < p from (show p.Prime from Fact.out).pos)) n
  exact (div_le_iff₀ hpownpos).2 hSnorm

def normalizedCarlitzSquaredRoot_norm_le_one
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (x : CarlitzRootIndex p) :
    ‖normalizedCarlitzSquaredRoot p c x‖ ≤ 1 := by
  obtain ⟨n₀, hpower⟩ :=
    normalizedCarlitzSquaredRoot_powerSum_eventually p hpodd c hc
  apply norm_le_one_of_power_sums_eventually
    (normalizedCarlitzSquaredRoot p c)
    (160 * (2 * p + 1) + 2 : ℝ)
    (by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith)
    n₀ hpower x

def carlitzAlpha_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, true)
  change ‖carlitzAlpha p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

def carlitzBeta_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, false)
  change ‖carlitzBeta p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Carlitz
open RML.ExpSum.Weil

def carlitzAlpha_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hAsq : ‖A‖ ^ 2 ≤ (p : ℝ) :=
    carlitzAlpha_norm_sq_le_prime p hpodd c hc m
  have hBsq : ‖B‖ ^ 2 ≤ (p : ℝ) :=
    carlitzBeta_norm_sq_le_prime p hpodd c hc m
  have hpR : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos)
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = p :=
    Real.sq_sqrt hpR.le
  have hA : ‖A‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hAsq)
  have hB : ‖B‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg B) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hBsq)
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hp_le : (p : ℝ) ≤ ‖A‖ * Real.sqrt p := by
    calc
      (p : ℝ) = ‖A‖ * ‖B‖ := hAB.symm
      _ ≤ ‖A‖ * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg A)
  have hsqrt_le : Real.sqrt p ≤ ‖A‖ := by
    have hmul :
        Real.sqrt p * Real.sqrt p ≤ ‖A‖ * Real.sqrt p := by
      rw [show Real.sqrt p * Real.sqrt p = (p : ℝ) by
        rw [← pow_two]
        exact hsqrtSq]
      exact hp_le
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hpR)
  exact le_antisymm hA hsqrt_le

def carlitzBeta_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd c hc m
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos))
  rw [show ‖A‖ = Real.sqrt p by simpa [A] using hA] at hAB
  have hsqrtSq : Real.sqrt (p : ℝ) * Real.sqrt p = p := by
    rw [← pow_two]
    exact Real.sq_sqrt (by
      exact_mod_cast (show 0 ≤ p from Nat.zero_le p))
  apply (mul_left_cancel₀ hsqrtpos.ne')
  rw [hAB, hsqrtSq]

def oneParameterPrimeWeil_odd
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p := by
  let m : {m : ZMod p // m ≠ 0} := ⟨1, one_ne_zero⟩
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd a ha m
  have hB := carlitzBeta_norm_eq_sqrt_prime p hpodd a ha m
  have hadd := carlitzAlpha_add_beta p ha
  have hk : Kext p 1 a =
      -(carlitzAlpha p a + carlitzBeta p a) := by
    have hneg := congrArg Neg.neg hadd
    simpa using hneg.symm
  rw [← Kext_one_eq_kloostermanSumPrime] 
  rw [hk]
  rw [norm_neg]
  calc
    ‖carlitzAlpha p a + carlitzBeta p a‖
        ≤ ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p := by
      have hsum :
          ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ =
            Real.sqrt p + Real.sqrt p := by
        simpa [m] using congrArg₂ (fun x y : ℝ => x + y) hA hB
      rw [hsum]
      ring

def oneParameterPrimeWeil_two
    (a : ZMod 2) :
    ‖kloostermanSumPrime 2 a 1‖ ≤ 2 * Real.sqrt 2 := by
  unfold kloostermanSumPrime
  calc
    ‖∑ x : ZMod 2,
        if x = 0 then 0 else
          ZMod.stdAddChar (1 * x + a * x⁻¹)‖
        ≤ ∑ x : ZMod 2,
            ‖if x = 0 then (0 : ℂ) else
              ZMod.stdAddChar (1 * x + a * x⁻¹)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod 2, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      · simp [h0]
    _ = 2 := by norm_num [ZMod.card]
    _ ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]

def oneParameterPrimeWeil_proved :
    OneParameterPrimeWeil := by
  intro p hp a ha
  rcases (show p.Prime from Fact.out).eq_two_or_odd' with rfl | hpodd
  · exact oneParameterPrimeWeil_two a
  · exact oneParameterPrimeWeil_odd p hpodd a ha

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Weil

def primeNondegenerateWeil_proved :
    PrimeNondegenerateWeil :=
  (primeNondegenerateWeil_iff_oneParameter).2
    oneParameterPrimeWeil_proved

end RML.ExpSum.Stepanov

end

section

namespace RML.ExpSum.Weil

theorem prime_bound : PrimeNondegenerateWeil :=
  RML.ExpSum.Stepanov.primeNondegenerateWeil_proved

theorem weil1948_bound : Weil1948PrimeKloostermanBound :=
  primeNondegenerateWeil_iff_weil1948.mp prime_bound

end RML.ExpSum.Weil

end

namespace A356976Analytic

theorem kloosterman_prime {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a≠0) (hb : b≠0) :
    ‖∑ t : ZMod p, if t=0 then 0 else ZMod.stdAddChar (a*t + b*t⁻¹)‖ ≤ 2 * Real.sqrt p :=
  RML.ExpSum.Weil.weil1948_bound p a b ha hb

end A356976Analytic

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
end


section
/-! Finite-field projections for the large-prime-power branch of A356976. -/

namespace A356976Projection

open Finset

/-- A subset larger than half of a finite additive group represents every element as a sum. -/
theorem add_pair_of_large_card {G : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset G) (hs : Fintype.card G < 2 * s.card) (z : G) :
    ∃ x ∈ s, ∃ y ∈ s, x + y = z := by
  classical
  let t := s.image fun g : G => z - g
  have ht : t.card = s.card := by
    apply card_image_of_injective
    intro a b h
    exact sub_right_injective h
  have hu := card_le_univ (s ∪ t)
  have hi := card_inter_add_card_union s t
  have pos : 0 < (s ∩ t).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp pos
  obtain ⟨hxs, hxt⟩ := mem_inter.mp hx
  obtain ⟨y, hys, hxy⟩ := mem_image.mp hxt
  exact ⟨x, hxs, y, hys, by rw [← hxy, sub_add_cancel]⟩

/-- All projective linear directions in two dimensions, with the first coordinate at infinity. -/
def proj {K : Type*} [Field K] : Option K → K × K → K
  | none, v => v.1
  | some t, v => t * v.1 + v.2

/-- Distinct affine points have the same projection in exactly one projective direction. -/
theorem existsUnique_direction {K : Type*} [Field K] {v w : K × K} (h : v ≠ w) :
    ∃! d : Option K, proj d v = proj d w := by
  rcases v with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  by_cases hx : a = c
  · subst c
    have hy : b ≠ d := fun e => h (by simp [e])
    refine ⟨none, rfl, ?_⟩
    rintro (_ | k) hk
    · rfl
    · have : b = d := by simpa [proj] using hk
      exact (hy this).elim
  · have hd : a-c ≠ 0 := sub_ne_zero.mpr hx
    have finite_eq (t : K) :
        proj (some t) (a,b) = proj (some t) (c,d) ↔ t = (d-b)/(a-c) := by
      change t*a+b = t*c+d ↔ _
      rw [eq_div_iff hd]
      constructor <;> intro e <;> linear_combination e
    refine ⟨some ((d-b)/(a-c)), (finite_eq _).2 rfl, ?_⟩
    rintro (_ | k) hk
    · exact (hx hk).elim
    · exact congrArg some ((finite_eq _).1 hk)

/-- Number of ordered pairs in a set of points whose images under a map agree. -/
noncomputable def agreement {α β : Type*} (s : Finset α) (f : α → β) : ℕ := by
  classical
  exact ∑ v ∈ s, ∑ w ∈ s, if f v = f w then 1 else 0

private theorem sum_direction_indicator {K : Type*} [Field K] [Fintype K] [DecidableEq K] (v w : K × K) :
    (∑ d : Option K, (if proj d v = proj d w then 1 else 0 : ℕ)) =
      1 + if v=w then Fintype.card K else 0 := by
  classical
  by_cases h : v=w
  · subst w
    simp [Nat.add_comm]
  · obtain ⟨d, hd, uniq⟩ := existsUnique_direction h
    have eqdir (e : Option K) : proj e v = proj e w ↔ e = d :=
      ⟨uniq e, fun he => he ▸ hd⟩
    simp [eqdir, h]

/-- Exact double counting over the p+1 directions for any finite field of cardinality p. -/
theorem sum_projection_agreements {K : Type*} [Field K] [Fintype K]
    (s : Finset (K × K)) :
    (∑ d : Option K, agreement s (proj d)) = s.card ^ 2 + Fintype.card K * s.card := by
  classical
  calc
    (∑ d : Option K, agreement s (proj d)) =
        ∑ v ∈ s, ∑ w ∈ s, ∑ d : Option K,
          (if proj d v = proj d w then 1 else 0 : ℕ) := by
      unfold agreement
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      rw [sum_comm]
    _ = ∑ v ∈ s, (s.card + Fintype.card K) := by
      apply sum_congr rfl
      intro v hv
      simp_rw [sum_direction_indicator]
      rw [sum_add_distrib]
      simp [hv]
    _ = _ := by simp [pow_two, Nat.mul_add, Nat.mul_comm]

/-- Natural indices in the square from zero to h. Both coordinates are kept as natural numbers. -/
def indexBox (h : ℕ) : Finset (ℕ × ℕ) :=
  (range (h+1)) ×ˢ (range (h+1))

/-- A sum of two projected points yields bounded natural digits solving the lifting equation. -/
theorem bounded_linear_lift {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b : K) (h : ℕ) (target : K)
    (large : Fintype.card K < 2 * ((indexBox h).image
      (fun v : ℕ × ℕ => a * (v.1 : K) + b * (v.2 : K))).card) :
    ∃ i j : ℕ, i ≤ 2*h ∧ j ≤ 2*h ∧ a*(i:K) + b*(j:K) = target := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := add_pair_of_large_card _ large target
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  simp only [indexBox, mem_product, mem_range] at hx hy
  refine ⟨x.1+y.1, x.2+y.2, by omega, by omega, ?_⟩
  simpa only [Nat.cast_add, mul_add] using (by linear_combination huv :
    a*((x.1:K)+(y.1:K)) + b*((x.2:K)+(y.2:K)) = target)

end A356976Projection




/-! The collision-energy argument bounding the number of directions with a small image. -/

namespace A356976Projection

open Finset

/-- The number of agreeing ordered pairs is the sum of the squared fiber sizes. -/
theorem agreement_eq_sum_sq {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    agreement s f = ∑ y ∈ s.image f, ((s.filter fun x => f x=y).card)^2 := by
  classical
  let fiber (y : β) := (s.filter fun x => f x=y).card
  have maps : ∀ x ∈ s, f x ∈ s.image f := fun x hx => mem_image_of_mem f hx
  calc
    agreement s f = ∑ v ∈ s, fiber (f v) := by
      unfold agreement
      apply sum_congr rfl
      intro v hv
      calc
        _ = ∑ w ∈ s, (if f w=f v then 1 else 0 : ℕ) := by
          apply sum_congr rfl
          intro w hw
          split_ifs <;> grind
        _ = fiber (f v) := by simp [fiber]
    _ = ∑ y ∈ s.image f, ∑ _v ∈ s.filter (fun x => f x=y), fiber y :=
      (sum_fiberwise_of_maps_to' maps fiber).symm
    _ = _ := by simp [fiber, pow_two]

/-- Cauchy–Schwarz expressed directly in terms of the image and agreeing pairs of a map. -/
theorem card_sq_le_image_mul_agreement {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) : s.card ^ 2 ≤ (s.image f).card * agreement s f := by
  rw [agreement_eq_sum_sq]
  calc
    s.card ^ 2 = (∑ y ∈ s.image f, (s.filter fun x => f x=y).card)^2 :=
      congrArg (fun n : ℕ => n^2) (card_eq_sum_card_image f s)
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Projective directions whose image contains at most half of the finite field. -/
noncomputable def smallDirections {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Finset (K × K)) : Finset (Option K) :=
  univ.filter fun d => 2 * (s.image (proj d)).card ≤ Fintype.card K

/-- Sharp integral energy bound for the number of small projections of a nonempty planar set. -/
theorem small_directions_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Finset (K × K)) (hs : s.Nonempty) :
    ((smallDirections s).card + 1) * s.card ≤ (Fintype.card K)^2 := by
  classical
  let p := Fintype.card K
  let poor (d : Option K) : Prop := 2 * (s.image (proj d)).card ≤ p
  have term (d : Option K) : s.card^2 + (if poor d then s.card^2 else 0) ≤
      p * agreement s (proj d) := by
    have lower := card_sq_le_image_mul_agreement s (proj d)
    by_cases hd : poor d
    · rw [if_pos hd, ← two_mul]
      calc
        2*s.card^2 ≤ 2*((s.image (proj d)).card*agreement s (proj d)) :=
          Nat.mul_le_mul_left _ lower
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hd
    · rw [if_neg hd, add_zero]
      exact lower.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  have all : (∑ d : Option K, (s.card^2 + (if poor d then s.card^2 else 0))) ≤
      ∑ d : Option K, p * agreement s (proj d) :=
    sum_le_sum (fun d _ => term d)
  have extra : (∑ d : Option K, if poor d then s.card^2 else 0) =
      (smallDirections s).card * s.card^2 := by
    rw [← sum_filter]
    simp [smallDirections, poor, p]
  rw [sum_add_distrib, extra, ← mul_sum, sum_projection_agreements] at all
  simp only [sum_const, card_univ, Fintype.card_option, nsmul_eq_mul] at all
  change (p + 1) * s.card^2 + (smallDirections s).card * s.card^2 ≤
    p * (s.card^2 + p*s.card) at all
  change ((smallDirections s).card+1) * s.card ≤ p^2
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
  nlinarith only [all]

/-- A geometric lower bound on a set of available directions guarantees one large projection. -/
theorem exists_large_projection {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Finset (K × K)) (hs : s.Nonempty) (dirs : Finset (Option K))
    (many : (Fintype.card K)^2 < (dirs.card+1)*s.card) :
    ∃ d ∈ dirs, Fintype.card K < 2*(s.image (proj d)).card := by
  classical
  by_contra! no
  have sub : dirs ⊆ smallDirections s := by
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _, no d hd⟩
  have le := card_le_card sub
  exact (not_lt_of_ge ((Nat.mul_le_mul_right s.card (Nat.add_le_add_right le 1)).trans
    (small_directions_bound s hs))) many

end A356976Projection



/-! Concrete integer-digit form of the projective counting bound for A356976. -/

namespace A356976Projection

open Finset

def residuePair (p : ℕ) (v : ℕ × ℕ) : ZMod p × ZMod p := (v.1, v.2)

noncomputable def residueBox (p h : ℕ) : Finset (ZMod p × ZMod p) :=
  (indexBox h).image (residuePair p)

theorem card_residueBox {p h : ℕ} (hp : h<p) : (residueBox p h).card = (h+1)^2 := by
  have inj : Set.InjOn (residuePair p) (indexBox h) := by
    rintro ⟨u,v⟩ hx ⟨i,j⟩ hy e
    change (u,v) ∈ indexBox h at hx
    change (i,j) ∈ indexBox h at hy
    simp only [indexBox, mem_product, mem_range] at hx hy
    have first := congrArg (fun z : ZMod p × ZMod p => z.1.val) e
    have second := congrArg (fun z : ZMod p × ZMod p => z.2.val) e
    change (u:ZMod p).val = (i:ZMod p).val at first
    change (v:ZMod p).val = (j:ZMod p).val at second
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at first second
    exact Prod.ext first second
  rw [residueBox, card_image_of_injOn inj]
  simp [indexBox, pow_two]

/-- A single available direction works for every last digit. No choice of the target enters
    selection of that direction. The natural digits have the same deterministic bound used in
    the prime-power argument. -/
theorem all_targets_bounded_digits {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (dirs : Finset (Option (ZMod p))) (hdirs : p ≤ 2*dirs.card+3) :
    ∃ d ∈ dirs, ∀ t : ZMod p, ∃ i j : ℕ, i ≤ 2*(p/22) ∧ j ≤ 2*(p/22) ∧
      proj d (residuePair p (i,j)) = t := by
  classical
  let h := p/22
  have hh : h < p := by dsimp [h]; omega
  have hsize := card_residueBox hh
  have nonempty : (residueBox p h).Nonempty := by
    apply card_pos.mp
    rw [hsize]
    positivity
  have linear : p < 22*(h+1) := by dsimp [h]; omega
  have square : p^2 < (22*(h+1))^2 := Nat.pow_lt_pow_left linear (by decide)
  have many : (Fintype.card (ZMod p))^2 < (dirs.card+1)*(residueBox p h).card := by
    rw [ZMod.card, hsize]
    have hd : 484 ≤ dirs.card+1 := by omega
    calc
      p^2 < (22*(h+1))^2 := square
      _ = 484*(h+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  obtain ⟨d, hd, large⟩ := exists_large_projection (residueBox p h) nonempty dirs many
  refine ⟨d, hd, ?_⟩
  intro t
  obtain ⟨r, hr, s, hs, heq⟩ := add_pair_of_large_card _ large t
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
  simp only [indexBox, mem_product, mem_range] at ha hb
  refine ⟨a.1+b.1, a.2+b.2, by change _ ≤ 2*h; omega, by change _ ≤ 2*h; omega, ?_⟩
  cases d with
  | none => simpa [proj, residuePair] using heq
  | some k =>
    simp only [proj, residuePair] at heq ⊢
    push_cast
    linear_combination heq

end A356976Projection





/-! Gradient directions of the nonsingular conic used for A356976. -/

namespace A356976Projection

open Finset

def normForm {K : Type*} [Field K] (v : K × K) : K :=
  v.1^2 + v.1*v.2 + v.2^2

def direction {K : Type*} [Field K] [DecidableEq K] (a b : K) : Option K :=
  if b=0 then none else some (a/b)

def gradientDirection {K : Type*} [Field K] [DecidableEq K] (v : K × K) : Option K :=
  direction (2*v.1+v.2) (v.1+2*v.2)

private theorem cross_of_direction_eq {K : Type*} [Field K] [DecidableEq K]
    {a b c d : K} (h : direction a b = direction c d) : a*d=c*b := by
  by_cases hb : b=0 <;> by_cases hd : d=0
  · simp [hb,hd]
  · simp [direction,hb,hd] at h
  · simp [direction,hb,hd] at h
  · have h' : a/b=c/d := by simpa [direction,hb,hd] using h
    exact (div_eq_div_iff hb hd).1 h'

private theorem proportional_of_cross {K : Type*} [Field K] {v w : K × K}
    (nz : v ≠ 0) (h : v.1*w.2=w.1*v.2) :
    ∃ r : K, w.1=r*v.1 ∧ w.2=r*v.2 := by
  by_cases h1 : v.1=0
  · have h2 : v.2≠0 := fun e => nz (Prod.ext h1 e)
    have hw : w.1=0 := (mul_eq_zero.mp (by simpa [h1] using h.symm)).resolve_right h2
    refine ⟨w.2/v.2, by simp [h1,hw], ?_⟩
    field_simp
  · refine ⟨w.1/v.1, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h

/-- A gradient direction occurs at most at two antipodal points on a nonzero level. -/
theorem antipodal_of_gradient_eq {K : Type*} [Field K] [DecidableEq K]
    (h3 : (3:K)≠0) {z : K} (hz : z≠0) {v w : K × K} (hv : normForm v=z)
    (hw : normForm w=z) (hd : gradientDirection v=gradientDirection w) :
    w=v ∨ w = -v := by
  have nz : v ≠ 0 := by
    rintro rfl
    simp [normForm] at hv
    exact hz hv.symm
  have det := cross_of_direction_eq hd
  have factor : 3*(v.1*w.2-w.1*v.2)=0 := by linear_combination det
  have cross : v.1*w.2=w.1*v.2 := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left h3)
  obtain ⟨r, r1, r2⟩ := proportional_of_cross nz cross
  have scaled : normForm w=r^2*normForm v := by
    simp only [normForm,r1,r2]
    ring
  rw [hw,hv] at scaled
  have unit : (r^2-1)*z=0 := by linear_combination -scaled
  have roots : (r-1)*(r+1)=0 := by
    linear_combination (mul_eq_zero.mp unit).resolve_right hz
  rcases mul_eq_zero.mp roots with h | h
  · have hr : r=1 := sub_eq_zero.mp h
    exact Or.inl (Prod.ext (by simpa [hr] using r1) (by simpa [hr] using r2))
  · have hr : r = -1 := by linear_combination h
    exact Or.inr (Prod.ext (by simpa [hr] using r1) (by simpa [hr] using r2))

/-- Count the available gradient directions on any subset of a nonzero conic. -/
theorem card_le_twice_gradient_image {K : Type*} [Field K] [DecidableEq K]
    (h3 : (3:K)≠0) {z : K} (hz : z≠0) (pts : Finset (K × K))
    (hc : ∀ v ∈ pts, normForm v=z) :
    pts.card ≤ 2*(pts.image gradientDirection).card := by
  classical
  calc
    pts.card = ∑ d ∈ pts.image gradientDirection,
        (pts.filter fun v => gradientDirection v=d).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _d ∈ pts.image gradientDirection, 2 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      have sub : (pts.filter fun w => gradientDirection w=gradientDirection v) ⊆ {v,-v} := by
        intro w hw
        obtain ⟨hwp, hg⟩ := mem_filter.mp hw
        simpa only [mem_insert, mem_singleton] using
          (antipodal_of_gradient_eq h3 hz (hc _ hv) (hc _ hwp) hg.symm)
      exact (card_le_card sub).trans (by exact le_trans (card_insert_le _ _) (by simp))
    _ = _ := by simp [Nat.mul_comm]

/-- The selected projective direction solves the original unnormalized linear equation. -/
theorem conic_gradient_bounded_digits {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {z : ZMod p} (hz : z≠0) (pts : Finset (ZMod p × ZMod p))
    (hc : ∀ v ∈ pts, normForm v=z) (hmany : p ≤ pts.card + 3) :
    ∃ v ∈ pts, ∀ t : ZMod p, ∃ i j : ℕ, i ≤ 2*(p/22) ∧ j ≤ 2*(p/22) ∧
      (2*v.1+v.2)*(i:ZMod p) + (v.1+2*v.2)*(j:ZMod p) = t := by
  classical
  have three : (3:ZMod p)≠0 := by
    intro he
    have val : ((3:ℕ):ZMod p).val = 3 :=
      ZMod.val_natCast_of_lt (by omega)
    rw [show ((3:ℕ):ZMod p) = 0 from he] at val
    simp at val
  have bound := card_le_twice_gradient_image three hz pts hc
  obtain ⟨d,hd,cover⟩ := all_targets_bounded_digits hp (pts.image gradientDirection) (by omega)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  let a := 2*v.1+v.2
  let b := v.1+2*v.2
  have nz : a≠0 ∨ b≠0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    dsimp [a] at h1
    dsimp [b] at h2
    have e : 3*v.1=0 := by linear_combination 2*h1-h2
    have ex := (mul_eq_zero.mp e).resolve_left three
    have ey : v.2=0 := by simpa [ex] using h1
    have hzero := hc v hv
    simp [normForm,ex,ey] at hzero
    exact hz hzero.symm
  refine ⟨v,hv,?_⟩
  intro t
  change ∃ i j : ℕ, _ ∧ _ ∧ a*(i:ZMod p)+b*(j:ZMod p)=t
  by_cases hb : b=0
  · have ha := nz.resolve_right (not_not.mpr hb)
    obtain ⟨i,j,hi,hj,eq⟩ := cover (t/a)
    change proj (direction a b) (residuePair p (i,j)) = t/a at eq
    simp only [direction,hb,if_pos,proj,residuePair] at eq
    refine ⟨i,j,hi,hj,?_⟩
    rw [hb,zero_mul,add_zero,eq]
    field_simp
  · obtain ⟨i,j,hi,hj,eq⟩ := cover (t/b)
    change proj (direction a b) (residuePair p (i,j)) = t/b at eq
    simp only [direction,if_neg hb,proj,residuePair] at eq
    refine ⟨i,j,hi,hj,?_⟩
    field_simp [hb] at eq
    linear_combination eq

end A356976Projection




namespace A356976Projection

open Finset

private def fibers {K : Type*} (R : K → K → Prop) :
    {v : K × K // R v.1 v.2} ≃ (Σ y : K, {x : K // R x y}) where
  toFun v := ⟨v.1.2, v.1.1, v.2⟩
  invFun v := ⟨(v.2.1,v.1), v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem shift_diff_ne {K : Type*} [Field K] {x y c : K}
    (hc : c ≠ 0) (h : x^2 = y^2 - c) : y-x ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  rw [eq] at h
  exact hc (by linear_combination h)

private def hyperbolicEquiv {K : Type*} [Field K] (c : K) (hc : c ≠ 0)
    (h2 : (2:K)≠0) : {v : K × K // v.1^2 = v.2^2 - c} ≃ Kˣ where
  toFun v := Units.mk0 (v.1.2-v.1.1) (shift_diff_ne hc v.2)
  invFun a := ⟨((c/(a:K)-(a:K))/2,(c/(a:K)+(a:K))/2), by
    change ((c/(a:K)-(a:K))/2)^2=((c/(a:K)+(a:K))/2)^2-c
    field_simp
    ring⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    change x^2=y^2-c at h
    have hn := shift_diff_ne hc h
    have hd : c/(y-x)=y+x := (div_eq_iff hn).2 (by linear_combination h)
    apply Subtype.ext
    apply Prod.ext
    · change (c/(y-x)-(y-x))/2=x
      rw [hd]; field_simp; ring
    · change (c/(y-x)+(y-x))/2=y
      rw [hd]; field_simp; ring
  right_inv := by
    intro a
    apply Units.ext
    change (c/(a:K)+(a:K))/2-(c/(a:K)-(a:K))/2=(a:K)
    field_simp
    ring

private theorem count_roots {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ho : ringChar K ≠ 2) (z : K) :
    (Fintype.card {x : K // x^2=z} : ℤ) = quadraticChar K z + 1 := by
  have h := quadraticChar_card_sqrts ho z
  rw [Set.toFinset_card] at h
  convert h using 2
  exact Fintype.card_congr (Equiv.refl _)

/-- The exact quadratic character sum for a monic, nondegenerate translated square. -/
theorem char_shift_square {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ho : ringChar K ≠ 2) (h2 : (2:K)≠0) {c : K} (hc : c≠0) :
    ∑ y : K, quadraticChar K (y^2 - c) = -1 := by
  classical
  have e₁ := Fintype.card_congr (fibers (fun x y : K => x^2=y^2-c))
  have e₂ := Fintype.card_congr (hyperbolicEquiv c hc h2)
  rw [Fintype.card_sigma] at e₁
  rw [Fintype.card_units] at e₂
  have cn : 0 < Fintype.card K := Fintype.card_pos
  have eint : (∑ y : K, (Fintype.card {x : K // x^2=y^2-c} : ℤ)) = (Fintype.card K : ℤ)-1 := by
    rw [← Nat.cast_sum, ← e₁, e₂, Nat.cast_sub (by omega)]
    simp
  simp_rw [count_roots ho] at eint
  rw [sum_add_distrib] at eint
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at eint
  omega

private def squareFiber {K : Type*} [Field K] (z y : K) (h2 : (2:K)≠0) :
    {x : K // x^2+x*y+y^2=z} ≃ {u : K // u^2=4*z-3*y^2} where
  toFun x := ⟨2*x.1+y, by linear_combination 4*x.2⟩
  invFun u := ⟨(u.1-y)/2, by
    have h := u.2
    field_simp
    linear_combination h⟩
  left_inv x := by apply Subtype.ext; change (2*x.1+y-y)/2=x.1; field_simp;ring
  right_inv u := by apply Subtype.ext; change 2*((u.1-y)/2)+y=u.1; field_simp;ring

/-- The nonzero level of the Eisenstein norm has q-χ(−3) points. -/
theorem conic_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ho : ringChar K ≠ 2) (h2 : (2:K)≠0) (h3 : (3:K)≠0) {z : K} (hz : z≠0) :
    (Fintype.card {v : K×K // v.1^2+v.1*v.2+v.2^2=z} : ℤ) =
      (Fintype.card K : ℤ)-quadraticChar K (-3:K) := by
  classical
  have h4 : (4:K)≠0 := by
    rw [show (4:K)=2*2 by ring]
    exact mul_ne_zero h2 h2
  have hc : 4*z/3 ≠ 0 := div_ne_zero (mul_ne_zero h4 hz) h3
  have hd := char_shift_square ho h2 hc
  have factor (y : K) : 4*z-3*y^2 = (-3)*(y^2-4*z/3) := by
    field_simp
    ring
  have fiber (y : K) :
      (Fintype.card {x : K // x^2+x*y+y^2=z} : ℤ) =
        quadraticChar K (-3:K) * quadraticChar K (y^2-4*z/3)+1 := by
    rw [Fintype.card_congr (squareFiber z y h2),count_roots ho,factor,map_mul]
  have hcard := Fintype.card_congr (fibers (fun x y : K => x^2+x*y+y^2=z))
  rw [Fintype.card_sigma] at hcard
  rw [hcard,Nat.cast_sum]
  simp_rw [fiber]
  rw [sum_add_distrib,←mul_sum,hd]
  simp [sub_eq_add_neg,add_comm]

end A356976Projection




namespace A356976Projection

open Finset

private theorem same_diagonal {K : Type*} [Field K] (h3 : (3:K)≠0)
    {u v : K × K} (hu : u.1=u.2) (hv : v.1=v.2) (hq : normForm u=normForm v) :
    u=v ∨ u = -v := by
  simp only [normForm,←hu,←hv] at hq
  have h : 3*(u.1^2-v.1^2)=0 := by linear_combination hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3)) with a|a
  · exact Or.inl (Prod.ext a (hu.symm.trans (a.trans hv)))
  · exact Or.inr (Prod.ext a (by change u.2 = -v.2; rw [←hu,←hv,a]))

/-- At large primes a single non-diagonal point on any prescribed nonzero conic admits
bounded nonnegative last digits for every possible lifting target. -/
theorem good_conic_seed {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {z : ZMod p} (hz : z≠0) :
    ∃ v : ZMod p × ZMod p, normForm v=z ∧ v.1≠v.2 ∧
      ∀ t : ZMod p, ∃ i j : ℕ, i ≤ 2*(p/22) ∧ j ≤ 2*(p/22) ∧
        (2*v.1+v.2)*(i:ZMod p)+(v.1+2*v.2)*(j:ZMod p)=t := by
  classical
  have two : (2 : ZMod p)≠0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2<p))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have three : (3 : ZMod p)≠0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3<p))
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  let S := (univ : Finset (ZMod p × ZMod p)).filter (fun v => normForm v=z)
  let D := S.filter (fun v => v.1=v.2)
  let T := S.filter (fun v => v.1≠v.2)
  have count := conic_count odd two three hz
  rw [Fintype.card_subtype,ZMod.card] at count
  change (S.card:ℤ) = (p:ℤ)-quadraticChar (ZMod p) (-3) at count
  have chars := quadraticChar_dichotomy (neg_ne_zero.mpr three)
  have total : p ≤ S.card+1 := by rcases chars with h|h <;> rw [h] at count <;> omega
  have bound : D.card ≤ 2 := by
    by_cases ex : D.Nonempty
    · obtain ⟨v,hv⟩ := ex
      obtain ⟨hvs,hvd⟩ := mem_filter.mp hv
      have sub : D ⊆ {v,-v} := by
        intro u hu
        obtain ⟨hus,hud⟩ := mem_filter.mp hu
        have eq := (mem_filter.mp hus).2.trans (mem_filter.mp hvs).2.symm
        simpa only [mem_insert,mem_singleton] using same_diagonal three hud hvd eq
      exact (card_le_card sub).trans (le_trans (card_insert_le _ _) (by simp))
    · simp [not_nonempty_iff_eq_empty.mp ex]
  have split : D.card+T.card=S.card := S.card_filter_add_card_filter_not _
  have npts : p ≤ T.card+3 := by omega
  obtain ⟨v,hv,cover⟩ := conic_gradient_bounded_digits hp hz T
    (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2) npts
  exact ⟨v,(mem_filter.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2,cover⟩

end A356976Projection



/-! Natural-number realization of the short positive box at large prime powers. -/
namespace A356976Projection

private def G (c x y : ℕ) := c^2*(x^2+x*y+y^2)+3

private def LiftAt {p : ℕ} (c P : ℕ) (v : ZMod p × ZMod p) (k : ℕ) : Prop :=
  ∃ x y : ℕ, 0<x ∧ 0<y ∧ k*x ≤ P ∧ k*y ≤ P ∧
    (x:ZMod p)=v.1 ∧ (y:ZMod p)=v.2 ∧ P ∣ G c x y

private theorem advance {p c P : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (hc : (c:ZMod p) ≠ 0) (hpP : p ∣ P) {v : ZMod p × ZMod p}
    (cover : ∀ t : ZMod p, ∃ i j : ℕ, i ≤ 2*(p/22) ∧ j ≤ 2*(p/22) ∧
      (2*v.1+v.2)*(i:ZMod p)+(v.1+2*v.2)*(j:ZMod p)=t)
    (input : LiftAt c P v 1) : LiftAt c (p*P) v 9 := by
  obtain ⟨x,y,hx,hy,hxP,hyP,hux,huy,q,hq⟩ := input
  simp only [one_mul] at hxP hyP
  obtain ⟨i,j,hi,hj,heq⟩ := cover (-(q:ZMod p)/(c:ZMod p)^2)
  have ct := (ZMod.natCast_eq_zero_iff P p).2 hpP
  let A := (2*x+y)*i+(x+2*y)*j
  let B := i^2+i*j+j^2
  have hlinear : p ∣ q+c^2*A := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    dsimp [A]
    push_cast
    rw [hux,huy,heq]
    field_simp
    ring
  obtain ⟨w,hw⟩ := hlinear
  have coordBound {s d : ℕ} (hs : s ≤ P) (hd : d ≤ 2*(p/22)) :
      9*(s+P*d) ≤ p*P := by
    have h9 : 9*(1+d) ≤ p := by omega
    calc 9*(s+P*d) ≤ 9*(P+P*d) := by omega
      _ = (9*(1+d))*P := by ring
      _ ≤ p*P := Nat.mul_le_mul_right P h9
  refine ⟨x+P*i,y+P*j,by omega,by omega,coordBound hxP hi,coordBound hyP hj,?_,?_,?_⟩
  · push_cast; rw [ct,zero_mul,add_zero,hux]
  · push_cast; rw [ct,zero_mul,add_zero,huy]
  · obtain ⟨a,ha⟩ := hpP
    refine ⟨w+a*c^2*B,?_⟩
    calc G c (x+P*i) (y+P*j) = G c x y+P*c^2*A+P^2*c^2*B := by
          unfold G A B; ring
      _ = P*(q+c^2*A)+P^2*c^2*B := by rw [hq];ring
      _ = _ := by rw [hw,ha];ring

private theorem weaken_lift {p c P : ℕ} {v : ZMod p × ZMod p}
    (strong : LiftAt c P v 9) : LiftAt c P v 1 := by
  obtain ⟨x,y,hx,hy,hxP,hyP,hux,huy,hd⟩ := strong
  exact ⟨x,y,hx,hy,by omega,by omega,hux,huy,hd⟩

private theorem posrep {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∃ x : ℕ, 0<x ∧ x ≤ p ∧ (x:ZMod p)=a := by
  refine ⟨(a-1).val+1,by omega,?_,?_⟩
  · have h := (a-1).val_lt; omega
  · push_cast; rw [ZMod.natCast_zmod_val]; ring

/-- Uniform positive and distinct representatives for every p^e with e≥2,
for the cubic norm target corresponding to any unit cofactor c. -/
theorem large_prime_power_box {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (c k : ℕ) (hcop : ¬ p ∣ c) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      9*u ≤ p^(k+2) ∧ 9*v ≤ p^(k+2) ∧ p^(k+2) ∣ c^2*(u^2+u*v+v^2)+3 := by
  have hc : (c:ZMod p)≠0 := fun h => hcop ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h3 : (3:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<3)
    (by omega : 3<p)) ((ZMod.natCast_eq_zero_iff 3 p).1 h)
  let z := (-3 : ZMod p)/(c:ZMod p)^2
  have hz : z≠0 := div_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hc)
  obtain ⟨v,hv,hne,cover⟩ := good_conic_seed hp hz
  have start : LiftAt c p v 1 := by
    obtain ⟨x,hx,xb,hex⟩ := posrep v.1
    obtain ⟨y,hy,yb,hey⟩ := posrep v.2
    refine ⟨x,y,hx,hy,by omega,by omega,hex,hey,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).1
    dsimp [G]
    push_cast
    rw [hex,hey]
    change (c:ZMod p)^2 * normForm v+3=0
    rw [hv];dsimp [z];field_simp
    ring
  have weak (r : ℕ) : LiftAt c (p^(r+1)) v 1 := by
    induction r with
    | zero => simpa using start
    | succ r ih =>
      have hd : p ∣ p^(r+1) := dvd_pow_self _ (by omega)
      have strong := advance hp hc hd cover ih
      have eq : p*p^(r+1)=p^(r+1+1) := by ring
      rw [eq] at strong
      exact weaken_lift strong
  have hd : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
  have strong := advance hp hc hd cover (weak k)
  have eq : p*p^(k+1)=p^(k+2) := by ring
  rw [eq] at strong
  obtain ⟨x,y,hx,hy,hx9,hy9,hex,hey,hdiv⟩ := strong
  exact ⟨x,y,hx,hy,fun e => hne (hex.symm.trans ((congrArg (fun t : ℕ => (t:ZMod p)) e).trans hey)),
    hx9,hy9,hdiv⟩

/-- A single norm witness yields an ordered collision for the original cubic in its interval. -/
theorem scaled_collision {u v c P n : ℕ} (hcu : 0<c) (hu : 0<u) (hv : 0<v)
    (hne : u≠v) (hu9 : 9*u ≤ P) (hv9 : 9*v ≤ P)
    (hdiv : P ∣ c^2*(u^2+u*v+v^2)+3) (hm : c*P < 9*n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧
      (a^3+3*a) % (c*P) = (b^3+3*b) % (c*P) := by
  have hu9' := Nat.mul_le_mul_left c hu9
  have hv9' := Nat.mul_le_mul_left c hv9
  have hxa : c*u ≤ n := by nlinarith
  have hyb : c*v ≤ n := by nlinarith
  have hcong : ((c*u)^3+3*(c*u)) ≡ ((c*v)^3+3*(c*v)) [MOD c*P] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨w,hw⟩ := hdiv
    have hz : (c:ℤ)^2*((u:ℤ)^2+(u:ℤ)*v+(v:ℤ)^2)+3 = (P:ℤ)*w := by exact_mod_cast hw
    refine ⟨((v:ℤ)-u)*w,?_⟩
    calc ((c:ℤ)*v)^3+3*((c:ℤ)*v)-(((c:ℤ)*u)^3+3*((c:ℤ)*u)) =
        (c:ℤ)*(v-u)*((c:ℤ)^2*((u:ℤ)^2+(u:ℤ)*v+(v:ℤ)^2)+3) := by ring
      _ = _ := by rw [hz];ring
  rcases lt_or_gt_of_ne hne with lo|hi
  · exact ⟨c*u,c*v,Nat.mul_pos hcu hu,Nat.mul_lt_mul_of_pos_left lo hcu,hyb,hcong⟩
  · exact ⟨c*v,c*u,Nat.mul_pos hcu hv,Nat.mul_lt_mul_of_pos_left hi hcu,hxa,hcong.symm⟩

/-- Every full prime-power factor with p≥1000 and exponent ≥2 gives a collision
on the range 1,…,n whenever c*p^e<9n. -/
theorem large_prime_power_collision {p c e n : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) (he : 2 ≤ e) (hcop : ¬ p ∣ c) (hm : c*p^e < 9*n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧
      (a^3+3*a) % (c*p^e) = (b^3+3*b) % (c*p^e) := by
  obtain ⟨u,v,hu,hv,hne,hu9,hv9,hd⟩ := large_prime_power_box hp c (e-2) hcop
  have ree : e-2+2=e := by omega
  rw [ree] at hu9 hv9 hd
  have hc : 0<c := Nat.pos_of_ne_zero (fun h => hcop (h ▸ dvd_zero p))
  exact scaled_collision hc hu hv hne hu9 hv9 hd hm

end A356976Projection
end


section
namespace A356976Projection

open Finset

private theorem simple_displacement_seed {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    ∃ x d : ZMod p, 3*x^2 + 3*x*d + d^2 + 3 = 0 ∧ 3*(2*x+d) ≠ 0 := by
  have prime : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst p
    exact ⟨0,1,by decide +revert,by decide +revert⟩
  have five : 5 ≤ p := by
    have odd := prime.eq_two_or_odd.resolve_left hp2
    have pos := prime.two_le
    omega
  have two : (2 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
      ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have three : (3 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
      ((ZMod.natCast_eq_zero_iff 3 p).1 h)
  have odd : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let S := (univ : Finset (ZMod p × ZMod p)).filter (fun v => normForm v = -3)
  have cnt := conic_count odd two three (neg_ne_zero.mpr three)
  rw [Fintype.card_subtype,ZMod.card] at cnt
  change (S.card:ℤ) = (p:ℤ) - quadraticChar (ZMod p) (-3) at cnt
  have chi := quadraticChar_dichotomy (neg_ne_zero.mpr three)
  have many : 2 < S.card := by rcases chi with h|h <;> rw [h] at cnt <;> omega
  have regular : ∃ v ∈ S, v.1+v.2 ≠ 0 := by
    by_contra! fail
    have anti {u : ZMod p × ZMod p} (hu : u∈S) : u.2 = -u.1 := by
      linear_combination fail u hu
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have square {u : ZMod p × ZMod p} (hu : u ∈ S) : u.1^2 = -3 := by
      have h := (mem_filter.mp hu).2
      change u.1^2+u.1*u.2+u.2^2 = -3 at h
      rw [anti hu] at h
      linear_combination h
    have sub : S ⊆ {v,-v} := by
      intro u hu
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp ((square hu).trans (square hv).symm)
      simp only [mem_insert,mem_singleton]
      rcases h with h|h
      · left
        exact Prod.ext h (by rw [anti hu,anti hv,h])
      · right
        exact Prod.ext h (by change u.2 = -v.2; rw [anti hu,anti hv,h])
    have bound := (card_le_card sub).trans (le_trans (card_insert_le _ _) (by simp : ({-v} : Finset _).card+1 ≤ 2))
    omega
  obtain ⟨v,hv,hs⟩ := regular
  have eq := (mem_filter.mp hv).2
  change v.1^2 + v.1*v.2 + v.2^2 = -3 at eq
  refine ⟨v.1,v.2-v.1,by linear_combination eq, mul_ne_zero three ?_⟩
  rw [show 2*v.1 + (v.2-v.1) = v.1+v.2 by ring]
  exact hs

private def displacementPolynomial (x d : ℕ) : ℕ :=
  3*x^2+3*x*d+d^2+3

private theorem positive_rep {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ p ∧ (x:ZMod p)=a := by
  refine ⟨(a-1).val+1,by omega,?_,?_⟩
  · have h := (a-1).val_lt
    omega
  · push_cast
    rw [ZMod.natCast_zmod_val]
    ring

private theorem lift_displacement_root {p : ℕ} [Fact p.Prime] (d : ℕ) (u : ZMod p)
    (hroot : 3*u^2 + 3*u*(d:ZMod p) + (d:ZMod p)^2 + 3 = 0)
    (hsimple : 3*(2*u+(d:ZMod p)) ≠ 0) (k : ℕ) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ p^(k+1) ∧ (x:ZMod p) = u ∧
      p^(k+1) ∣ displacementPolynomial x d := by
  induction k with
  | zero =>
    obtain ⟨x,hx,xb,xe⟩ := positive_rep u
    simp only [zero_add,pow_one]
    refine ⟨x,hx,xb,xe,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).1
    dsimp [displacementPolynomial]
    push_cast
    rwa [xe]
  | succ k ih =>
    obtain ⟨x,hx,xb,xe,t,ht⟩ := ih
    let P := p^(k+1)
    have hP : p ∣ P := dvd_pow_self _ (by omega)
    let s := (-(t:ZMod p)/(3*(2*u+(d:ZMod p)))).val
    have sb : s < p := ZMod.val_lt _
    have linear : p ∣ t+3*(2*x+d)*s := by
      apply (ZMod.natCast_eq_zero_iff _ _).1
      dsimp [s]
      push_cast
      rw [xe,ZMod.natCast_zmod_val]
      rw [mul_div_cancel₀ _ hsimple, add_neg_cancel]
    obtain ⟨w,hw⟩ := linear
    have pp : p^(k+1+1) = P*p := by rw [pow_succ]
    rw [pp]
    refine ⟨x+P*s,by omega,?_,?_,?_⟩
    · calc
        x+P*s ≤ P+P*s := Nat.add_le_add_right xb _
        _ = P*(s+1) := by ring
        _ ≤ P*p := Nat.mul_le_mul_left P sb
    · push_cast
      rw [(ZMod.natCast_eq_zero_iff P p).2 hP, zero_mul,add_zero,xe]
    · obtain ⟨a,ha⟩ := hP
      refine ⟨w+3*a*s^2,?_⟩
      calc
        displacementPolynomial (x+P*s) d =
          displacementPolynomial x d+P*(3*(2*x+d)*s)+3*P^2*s^2 := by
            unfold displacementPolynomial
            ring
        _ = P*(t+3*(2*x+d)*s)+3*P^2*s^2 := by rw [ht]; dsimp [P]; ring
        _ = _ := by rw [hw,ha]; ring

/-- Every cofactor at least 18 gives a positive short displacement when the prime period
is at least 18 times its base. The prime 2 is included. -/
theorem large_cofactor_collision_of_period {p c e n : ℕ} [Fact p.Prime]
    (hp3 : p ≠ 3) (hc : 18 ≤ c) (hcop : Nat.Coprime c p) (he : 0 < e)
    (hperiod : 18*p ≤ p^e) (hm : c*p^e < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x^3+3*x) % (c*p^e) = (y^3+3*y) % (c*p^e) := by
  have prime : p.Prime := Fact.out
  have cunit : (c:ZMod p) ≠ 0 := fun h => (prime.coprime_iff_not_dvd.mp hcop.symm)
    ((ZMod.natCast_eq_zero_iff _ _).1 h)
  obtain ⟨u,v,root,hs⟩ := simple_displacement_seed hp3
  obtain ⟨j,hj,jb,je⟩ := positive_rep (v/(c:ZMod p))
  have res : ((c*j:ℕ):ZMod p)=v := by push_cast; rw [je]; field_simp
  rw [← res] at root hs
  obtain ⟨x,hx,xb,_,w,hw⟩ := lift_displacement_root (c*j) u root hs (e-1)
  have re : e-1+1=e := by omega
  rw [re] at xb hw
  refine ⟨x,x+c*j,hx,by have := Nat.mul_pos (by omega : 0<c) hj; omega,?_,?_⟩
  · have hi := Nat.mul_le_mul_right (p^e) hc
    have hjc := Nat.mul_le_mul_left c (show 18*j ≤ p^e by omega)
    nlinarith only [xb,hi,hjc,hm]
  · have eq : (x+c*j)^3+3*(x+c*j) = x^3+3*x+(c*p^e)*(j*w) := by
      calc (x+c*j)^3+3*(x+c*j) = x^3+3*x + (c*j)*displacementPolynomial x (c*j) := by
            unfold displacementPolynomial
            ring
        _ = _ := by rw [hw]; ring
    rw [eq,Nat.add_mul_mod_self_left]

/-- In particular the large-cofactor branch holds at every p^e>1300 with e≥2. -/
theorem large_cofactor_prime_power_collision {p c e n : ℕ} [Fact p.Prime]
    (hp3 : p ≠ 3) (hc : 18 ≤ c) (hcop : Nat.Coprime c p) (he : 2 ≤ e)
    (hP : 1300 < p^e) (hm : c*p^e < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x^3+3*x) % (c*p^e) = (y^3+3*y) % (c*p^e) := by
  have hperiod : 18*p ≤ p^e := by
    by_cases h : 18 ≤ p
    · have mono := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he
      exact (Nat.mul_le_mul_right p h).trans (by simpa [pow_two] using mono)
    · omega
  exact large_cofactor_collision_of_period hp3 hc hcop (by omega) hperiod hm

end A356976Projection
end


section
/-! Size-controlled lifting over a multi-digit block for the conic u²+uv+v². -/
namespace CubicBlock

private theorem positive_rep (a L : ℤ) (hL : 0 < L) :
    ∃ x r : ℤ, 0 < x ∧ x ≤ L ∧ x = a + L*r := by
  refine ⟨(a-1)%L+1, -((a-1)/L), ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (a-1) hL.ne'; omega
  · have := Int.emod_lt_of_pos (a-1) hL; omega
  · linear_combination Int.emod_add_mul_ediv (a-1) L

private theorem top_digit (α K B : ℤ) (hb : 0 < B) (hcop : IsCoprime α B) :
    ∃ t : ℤ, 0 ≤ t ∧ t < B ∧ B ∣ K+α*t := by
  obtain ⟨u,w,hw⟩ := hcop
  let t := (-K*u) % B
  refine ⟨t, Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb, ?_⟩
  have ht : B ∣ -K*u-t := Int.modEq_iff_dvd.mp (Int.mod_modEq (-K*u) B)
  obtain ⟨d,hd⟩ := ht
  exact ⟨K*w-α*d, by linear_combination -K*hw-α*hd⟩

/-- A unit root and a prescribed gradient (s,1) lift to two distinct
positive coordinates bounded by one ninth of B*L. -/
theorem prescribed_gradient_box (c s h L B : ℤ)
    (hs : 10 ≤ s) (hwide : 12*s ≤ B) (hL : 0 < L) (hBL : B ∣ L)
    (hunit : IsCoprime (3*c^2*h) B)
    (hroot : L ∣ c^2*(s^2-s+1)*h^2+1)
    (hdiff : ¬ L ∣ 3*(s-1)*h) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ 9*x ≤ B*L ∧ 9*y ≤ B*L ∧
      B*L ∣ c^2*(x^2+x*y+y^2)+3 := by
  obtain ⟨U,hU⟩ := hBL
  obtain ⟨v,hv⟩ := hroot
  have hB : 0 < B := by omega
  have hspos : 0 < s := by omega
  obtain ⟨a,r,ha,ha',har⟩ := positive_rep ((2*s-1)*h) L hL
  obtain ⟨b,z,hb,hb',hbz⟩ := positive_rep ((2-s)*h) L hL
  let α := 3*c^2*h
  obtain ⟨t,ht,ht',w,hw⟩ := top_digit α (3*v+α*(s*r+z)) B hB hunit
  let i := t/s
  let j := t%s
  have hti : s*i+j=t := Int.mul_ediv_add_emod t s
  have hi : 0 ≤ i := Int.ediv_nonneg ht hspos.le
  have hj : 0 ≤ j := Int.emod_nonneg t hspos.ne'
  have hjs : j < s := Int.emod_lt_of_pos t hspos
  have his := mul_le_mul_of_nonneg_right hs hi
  have hiB : 9*(i+1) ≤ B := by omega
  have hjB : 9*(j+1) ≤ B := by omega
  let x := a+L*i
  let y := b+L*j
  have hxi := mul_nonneg hL.le hi
  have hyj := mul_nonneg hL.le hj
  have hui := mul_le_mul_of_nonneg_left hiB hL.le
  have huj := mul_le_mul_of_nonneg_left hjB hL.le
  refine ⟨x,y,by dsimp [x];omega,by dsimp [y];omega,?_,
    by dsimp [x]; nlinarith,by dsimp [y]; nlinarith,?_⟩
  · have diff : x-y=3*(s-1)*h+L*(r+i-z-j) := by dsimp [x,y]; rw [har,hbz]; ring
    intro heq
    apply hdiff
    rw [heq,sub_self] at diff
    exact ⟨z+j-r-i, by linear_combination -diff⟩
  · let A := r+i
    let C := z+j
    let N := A^2+A*C+C^2
    have expand : c^2*(x^2+x*y+y^2)+3 =
        3*(c^2*(s^2-s+1)*h^2+1)+L*(α*(s*r+z)+α*(s*i+j))+L^2*c^2*N := by
      dsimp [x,y,N,A,C,α]; rw [har,hbz]; ring
    refine ⟨w+U*c^2*N, ?_⟩
    rw [expand,hti,hv]
    calc 3*(L*v)+L*(α*(s*r+z)+α*t)+L^2*c^2*N =
        L*((3*v+α*(s*r+z))+α*t)+L^2*c^2*N := by ring
      _ = _ := by rw [hw,hU]; ring


end CubicBlock
end


section
/-! Hensel lifting with a prescribed gradient on the A356976 norm conic. -/
namespace CubicBlock

private theorem root_units {A h p : ℤ} (hs : p ∣ A*h^2+1) :
    IsCoprime A p ∧ IsCoprime h p := by
  obtain ⟨v,hv⟩ := hs
  exact ⟨⟨-h^2,v,by linear_combination -hv⟩,⟨-A*h,v,by linear_combination -hv⟩⟩

/-- A simple root of A h² + 1 is preserved modulo p through arbitrarily many digits. -/
theorem lift_quadratic_root {A p seed : ℤ} (hs : p ∣ A*seed^2+1)
    (hu : IsCoprime (2*A*seed) p) (k : ℕ) :
    ∃ h : ℤ, h ≡ seed [ZMOD p] ∧ p^(k+1) ∣ A*h^2+1 := by
  induction k with
  | zero => exact ⟨seed,Int.ModEq.refl _,by simpa using hs⟩
  | succ k ih =>
    obtain ⟨h,hmod,v,hv⟩ := ih
    obtain ⟨r,hr⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    obtain ⟨u,w,hw⟩ := hu
    let B := p^(k+1)
    let t := -v*u
    refine ⟨h+B*t, ?_, ?_⟩
    · apply Int.ModEq.symm
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨r+p^k*t, ?_⟩
      dsimp [B]; rw [pow_succ,hr];ring
    · refine ⟨v*w-2*A*r*v*u+p^k*A*t^2, ?_⟩
      rw [pow_succ p (k+1)]
      change A*(h+B*t)^2+1 = (B*p)*(v*w-2*A*r*v*u+p^k*A*t^2)
      have hbase : A*h^2+1=B*v := hv
      calc A*(h+B*t)^2+1 = (A*h^2+1)+B*(2*A*h*t+B*A*t^2) := by ring
        _ = B*(v+2*A*h*t+B*A*t^2) := by rw [hbase];ring
        _ = _ := by
          rw [hr]
          have heq : B = p^k*p := pow_succ p k
          rw [heq]; dsimp [t]
          linear_combination -(p^k*p*v)*hw

private theorem no_div_of_unit {p z : ℤ} (hp : 1 < p) (hu : IsCoprime z p) :
    ¬ p ∣ z := by
  rintro ⟨m,hm⟩
  obtain ⟨u,v,hw⟩ := hu
  have h : p ∣ (1:ℤ) := ⟨u*m+v,by rw [←hw,hm];ring⟩
  have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) h
  omega

/-- A residue square -D and unit hypotheses suffice for all high powers
of p and all units c. Primality itself is not needed by this implication. -/
theorem odd_power_box_of_slope (p s z c : ℤ) (ell k : ℕ)
    (hp : 1 < p) (hs : 10 ≤ s) (hwide : 12*s ≤ p^(ell+1))
    (h2 : IsCoprime 2 p) (h3 : IsCoprime 3 p) (hc : IsCoprime c p)
    (hsep : IsCoprime (s-1) p) (hz : IsCoprime z p)
    (hz2 : p ∣ z^2+(s^2-s+1)) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ 9*x ≤ p^(2*(ell+1)+k) ∧
      9*y ≤ p^(2*(ell+1)+k) ∧ p^(2*(ell+1)+k) ∣ c^2*(x^2+x*y+y^2)+3 := by
  let D := s^2-s+1
  let A := c^2*D
  obtain ⟨u,v,hu⟩ := hc.mul_left hz
  obtain ⟨w,hw⟩ := hz2
  have hcon : p ∣ A*u^2+1 := by
    refine ⟨c^2*u^2*w + v*(1+c*z*u), ?_⟩
    dsimp [A,D]
    linear_combination c^2*u^2*hw -(1+c*z*u)*hu
  obtain ⟨hA,hseed⟩ := root_units hcon
  have hder : IsCoprime (2*A*u) p := (h2.mul_left hA).mul_left hseed
  obtain ⟨h,_,hr⟩ := lift_quadratic_root hcon hder (ell+k)
  let B := p^(ell+1)
  let L := p^(ell+k+1)
  have hroot : L ∣ A*h^2+1 := hr
  have hpd : p ∣ L := ⟨p^(ell+k),by dsimp [L];rw [pow_succ];ring⟩
  have hh := (root_units (hpd.trans hroot)).2
  have hunit : IsCoprime (3*c^2*h) B :=
    ((h3.mul_left (show IsCoprime (c^2) p from hc.pow_left)).mul_left hh).pow_right
  have hdist : ¬ L ∣ 3*(s-1)*h := fun hx =>
    no_div_of_unit hp ((h3.mul_left hsep).mul_left hh) (hpd.trans hx)
  have hL : 0 < L := by dsimp [L]; positivity
  have hBL : B ∣ L := ⟨p^k,by
    dsimp [B,L]
    rw [← pow_add]; congr 1; omega⟩
  have hprod : p^(2*(ell+1)+k)=B*L := by
    dsimp [B,L];rw [←pow_add];congr 1; omega
  rw [hprod]
  exact prescribed_gradient_box c s h L B hs hwide hL hBL hunit hroot hdist


end CubicBlock
end


section
namespace CubicBlock

/-- Seventeen bits per odd argument store the slope, a simple square root, and the excess depth. -/
private def slopeTable : ℕ := 0x158480000000003c500000000000002ba5000000000654b0000000009e1a00000387000000000000000000000000000f4a0000000002216000000000dd2800005e0b0000000000000284a0000000000000000025e500000000000002ca500000a0140000000000000000000000000000000000000025c6800009494614f00000bb2c00000000000000000000000002306000004a98230b00000c82800000000000000000000000000d05000000000000000000b83080960000226519230000000000000000003f942a0a0000000000000000000000d32c000000000000000001f14000000000000000000000000012a28000058ca00000000000001eca000010c280000000024e500000000000001e46000005f16000000000c328000000001126000000000000008c6000000000000000000183000000000000011d28000000000000000001d1400000000000009216000000001003000000cca0000000000000000000000b02840140000000013e28000000001f258000038943f4a00000000000000000194780000000000000000000008b14058c000012c2c000000000fa6800000000100b0f4500000000043ca0000000006994000000000000000001aca00000000072941c8a0000000001a16000000000e72c0000000000000000055140000000010d3000000000000000000000000000000000004b9e374c00000000000000000000007728000000001745800000e9a00000000000000a14000003a6000000000000006050000000000000000000000609600000da6838280000048c00000000000000ecb0000000001494000006c68000000002a8b13658000000000000000003f405c98000000000000000002e0a00000000000001d8b0000069280000000000000c028000000000ae5000005316000000000b92800000000020580000000000000b46800000000240a0000053280814000000000000000001e0a0000000000b98000000000000000000000000007c340000104d04c5800001314000000000000000000000000004a28000000000000000002a981f4b00000622800000000092503a300000000003e50000000001c8b0000000002c96000000000000000001a8a0965800000000074a0000043283014000004050000000000000000000000241400000000000000000000008e6008300000018d0145000000000000000000222c0c940000000002e3000000000072500000069a000000000312c00000000094580430000000000000000001d16808c0000000011716000000c50000000000000000000000000084ca0000225350214000040e6a223400008aca00000000000008a0a0000000010914000041e5000000000890a4066000010f9600000000208410d140000000020b28000000004185000010494838a00002123400000000410520528000000004025000010114814b000020632011c00008025c022800000000

private def row (p : ℕ) : ℕ × ℕ × ℕ :=
  if p%2=0 then (0,0,0) else
  let entry := slopeTable >>> (17*(p/2))
  (entry%64,(entry >>> 6)%512,(entry >>> 15)%4)

/-- Number of last base-p digits used in the final block. -/
def blockExponent (p : ℕ) : ℕ := (row p).2.2 + 1

private def OK (p : ℕ) : Prop :=
  let s := (row p).1
  let z := (row p).2.1
  10 ≤ s ∧ 12*s ≤ p^blockExponent p ∧ Nat.Coprime (s-1) p ∧ Nat.Coprime z p ∧
    p ∣ z^2+(s^2-s+1) ∧ Nat.Coprime 2 p ∧ Nat.Coprime 3 p

private instance (p : ℕ) : Decidable (OK p) := by unfold OK; infer_instance

private def SlopeRange (lo hi : ℕ) : Prop := ∀ p, lo ≤ p → p < hi → 5 ≤ p → p.Prime → OK p

private theorem range_of_check {lo width : ℕ}
    (h : ∀ j : Fin width, 5 ≤ lo+j.val → (lo+j.val).Prime → OK (lo+j.val)) :
    SlopeRange lo (lo+width) := by
  intro p hl hh hp prime
  have eq : lo+(p-lo)=p := by omega
  have H := h ⟨p-lo,by omega⟩
  simpa only [eq] using H (by simpa only [eq] using hp) (by simpa only [eq] using prime)

private theorem combine_ranges {lo mid hi : ℕ} (a : SlopeRange lo mid) (b : SlopeRange mid hi) :
    SlopeRange lo hi := by
  intro p hl hh hp prime
  by_cases h : p < mid
  · exact a p hl h hp prime
  · exact b p (by omega) hh hp prime

set_option maxRecDepth 6000 in
private def slopes0 : SlopeRange 0 40 :=
  range_of_check (lo:=0) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes40 : SlopeRange 40 80 :=
  range_of_check (lo:=40) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes80 : SlopeRange 80 120 :=
  range_of_check (lo:=80) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes120 : SlopeRange 120 160 :=
  range_of_check (lo:=120) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes160 : SlopeRange 160 200 :=
  range_of_check (lo:=160) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes200 : SlopeRange 200 240 :=
  range_of_check (lo:=200) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes240 : SlopeRange 240 280 :=
  range_of_check (lo:=240) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes280 : SlopeRange 280 320 :=
  range_of_check (lo:=280) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes320 : SlopeRange 320 360 :=
  range_of_check (lo:=320) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes360 : SlopeRange 360 400 :=
  range_of_check (lo:=360) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes400 : SlopeRange 400 440 :=
  range_of_check (lo:=400) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes440 : SlopeRange 440 480 :=
  range_of_check (lo:=440) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes480 : SlopeRange 480 520 :=
  range_of_check (lo:=480) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes520 : SlopeRange 520 560 :=
  range_of_check (lo:=520) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes560 : SlopeRange 560 600 :=
  range_of_check (lo:=560) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes600 : SlopeRange 600 640 :=
  range_of_check (lo:=600) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes640 : SlopeRange 640 680 :=
  range_of_check (lo:=640) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes680 : SlopeRange 680 720 :=
  range_of_check (lo:=680) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes720 : SlopeRange 720 760 :=
  range_of_check (lo:=720) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes760 : SlopeRange 760 800 :=
  range_of_check (lo:=760) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes800 : SlopeRange 800 840 :=
  range_of_check (lo:=800) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes840 : SlopeRange 840 880 :=
  range_of_check (lo:=840) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes880 : SlopeRange 880 920 :=
  range_of_check (lo:=880) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes920 : SlopeRange 920 960 :=
  range_of_check (lo:=920) (width:=40) (by decide +kernel)
set_option maxRecDepth 6000 in
private def slopes960 : SlopeRange 960 1000 :=
  range_of_check (lo:=960) (width:=40) (by decide +kernel)

private theorem checked_slopes (i : Fin 1000) (hp : 5 ≤ i.val) (prime : i.val.Prime) : OK i.val :=
  (combine_ranges (combine_ranges (combine_ranges (combine_ranges (combine_ranges slopes0 slopes40) (combine_ranges slopes80 slopes120)) (combine_ranges (combine_ranges slopes160 slopes200) (combine_ranges slopes240 slopes280))) (combine_ranges (combine_ranges (combine_ranges slopes320 slopes360) (combine_ranges slopes400 slopes440)) (combine_ranges (combine_ranges slopes480 slopes520) (combine_ranges slopes560 slopes600)))) (combine_ranges (combine_ranges (combine_ranges (combine_ranges slopes640 slopes680) (combine_ranges slopes720 slopes760)) (combine_ranges (combine_ranges slopes800 slopes840) (combine_ranges slopes880 slopes920))) slopes960)) i.val (Nat.zero_le _) i.isLt hp prime

/-- Short positive integer representatives for all sufficiently high powers
of any prime from 5 through 997, for every unit cofactor c. -/
theorem small_odd_prime_power_box {p c e : ℕ} (h5 : 5 ≤ p) (h1000 : p < 1000)
    (hp : p.Prime) (hc : Nat.Coprime c p) (he : 2*blockExponent p ≤ e) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ 9*u ≤ p^e ∧ 9*v ≤ p^e ∧
      p^e ∣ c^2*(u^2+u*v+v^2)+3 := by
  obtain ⟨hs,hw,hsu,hzu,hz,h2,h3⟩ := checked_slopes ⟨p,h1000⟩ h5 hp
  let s := (row p).1
  let z := (row p).2.1
  let l := (row p).2.2
  change 10 ≤ s at hs
  change 12*s ≤ p^(l+1) at hw
  change (s-1).Coprime p at hsu
  change z.Coprime p at hzu
  change p ∣ z^2+(s^2-s+1) at hz
  have hsep : IsCoprime ((s:ℤ)-1) (p:ℤ) := by
    have hu := hsu.isCoprime
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hu
    exact hu
  have hsq : s ≤ s^2 := by nlinarith
  have hzI : (p:ℤ) ∣ (z:ℤ)^2+((s:ℤ)^2-s+1) := by
    have hz' : (p:ℤ) ∣ ((z^2+(s^2-s+1) : ℕ) : ℤ) := by exact_mod_cast hz
    push_cast [Nat.cast_sub hsq] at hz'
    exact hz'
  have hpi : (1:ℤ) < p := by exact_mod_cast (show 1<p by omega)
  have hsi : (10:ℤ) ≤ s := by exact_mod_cast hs
  have hwi : (12:ℤ)*s ≤ (p:ℤ)^(l+1) := by exact_mod_cast hw
  have hci := hc.isCoprime
  have h2i : IsCoprime (2:ℤ) (p:ℤ) := h2.isCoprime
  have h3i : IsCoprime (3:ℤ) (p:ℤ) := h3.isCoprime
  let k := e-2*(l+1)
  have hek : 2*(l+1)+k=e := by change 2*(l+1) ≤ e at he; dsimp [k];omega
  obtain ⟨x,y,hx,hy,hxy,hx9,hy9,hd⟩ := odd_power_box_of_slope
    (p:ℤ) (s:ℤ) (z:ℤ) (c:ℤ) l k hpi hsi hwi h2i h3i hci hsep hzu.isCoprime hzI
  rw [hek] at hx9 hy9 hd
  have hnx : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx.le
  have hny : (y.toNat:ℤ)=y := Int.toNat_of_nonneg hy.le
  refine ⟨x.toNat,y.toNat,by omega,by omega,by omega,?_,?_,?_⟩
  · zify
    simpa only [hnx] using hx9
  · zify
    simpa only [hny] using hy9
  · zify
    simpa only [hnx,hny] using hd


end CubicBlock
end


section
namespace CubicBlock

private def middleDepth (p : ℕ) := if p=2 then 8 else blockExponent p

/-- The first applicable exponent, the power-of-two radix and packed (u,v) values.
Every entry below is rechecked against the actual integer cubic modulo c*p^e. -/
private def middleTable : ℕ → ℕ × ℕ × ℕ
  | 2 => (15,256,0x750400009b5c0000ad270000fc3d00000000000000000000000000000000000000000000)
  | 11 => (5,1024,0x92d19238492a465794c8364674805b00000861c163572470921f468900b67ed2f8e1247ece959c900000000000)
  | 29 => (3,256,0x3e314f15d0b35c2232150000000000000000000000000000000000000000000000000000)
  | 31 => (3,512,0xc450a1c28ad54f1543752cefd464c2540000000000000000000000000000000000000000000000000)
  | 37 => (3,512,0x810ddc4ad97b9684f83b182bf3a9fc68e2470d0615e8a429804c01000000000000000000000000000)
  | 41 => (3,512,0x82acd9ea6b04386c0eaa0b8680b53a05d27c298073a7a2f834d016389200000000000000000000000)
  | 43 => (3,1024,0x274993f4b8890626a9318699e534d933834464d2424ec48cc43fc72a69b2140310d41b00000000000000000000)
  | 47 => (3,1024,0x7b99d1a8622d49db21bd220865c48937cda92915b0db5350c4c9c0c5d50387dd75648e59cf5000000000000000)
  | 53 => (3,1024,0x1ec52b526a588b8428f21d4691a02271d9284d141fc4a16424851e4340442642f2c84852113000000000000000)
  | 59 => (3,2048,0x1b6078518623ba5a91e1851ec0055c1ef17e089382631421eca30c466e80d0b09d95a0c9461883c65c4a70f900000000000)
  | 61 => (3,1024,0x500c6715883208b428d8915cb9e6761ec01758d92ec93b40cb15448865dc86dde3248c67cd1649180000000000)
  | 67 => (3,2048,0xda75f4cd0cb81ece12699a4602c0ab0065c81a51a10f39002100809934cd15600c20e02dd397b3e2363a72f690ad1400000)
  | 71 => (3,2048,0x3bc554c711262e7ce13a41e792e95226434a22a0999fa167558e224af2c229400d51e454658b7b934e8cb16e658b7000000)
  | 73 => (3,2048,0x880fdc2a80c3c0539e822a894cd1489e24e87890797973c7d05501842071e0f3d538a60885879534944e693b6a2afc00000)
  | 79 => (3,4096,0x19b0cf42323e2b723d3701744180f31bc0bf07a06f9323c944414a57c3351b319037817e26123053423d4ee39d0da0bb1b4176000000)
  | 83 => (3,2048,0xc36dba26088d6089d399162fc41b1e97108c0a61312d55a68ccd91c9cc8b328980e7a6d99b238ea5a673647060470c00000)
  | 89 => (3,2048,0x9c10ba32b8d88cfb4bd8c9304340e39b9370418f793d40c551141cf53a7ad5825770ab4e2839eac12bb571fd1200dc00000)
  | 97 => (3,4096,0x43518c5285134150d73f23913050804ff49e2481866bd2b907901822b1ca60555380b30f0b305226724b10a0a932d2832bd25c000000)
  | 101 => (3,4096,0x80413c5ca48c5d40775bf55a6ae5e413701f2311cc0660012301cb35023b87955026e03e0cc0023a505d4dc07c1340cf26819e000000)
  | 103 => (3,4096,0x6d247d6533f38bb56c7ca41852a3893671873a512449136ca582e2c337d4adf9cb6ce30e59f18ca354952f527b1a50a434a148000000)
  | 107 => (3,8192,0x2c4950d23a4574e79f006082d512087cd0f077d910375908e5f74621f04de618224b0d049742016b633adbcc30432691b88d20c22470994000000)
  | 109 => (3,2048,0x3ac3f0ea0fa68e9ceba49a38e040b9938da77e78ceac13c1719da61d3164c7688af40fee2cba80f002d6399e1f623800000)
  | 113 => (3,4096,0x3071e32f22ab0e30017176358a17bf0c70569036e711c03a12f04d5e45562fd08718e0ac1c70e517b0d62ab1c92f61ac505281000000)
  | 131 => (3,4096,0xdc90543db1c4c045b19af1ff5101c0aaf948b4d6965b049ee11d3b7b63882cb2ac808027b6093ce38b8bf49c458b96bb762193000000)
  | 137 => (2,8192,0x10703f140a0a22378f98f3c68c83eb81886c2646c7ae958b2bd039b1ab4c685ab759b68462a17f2a3874d8d0b563150bf927e47d2d09254000000048002803001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  | _ => (0,1,0)

private def middlePair (p e c : ℕ) : ℕ × ℕ :=
  let table := middleTable p
  let base := table.2.1
  let digit := table.2.2 / (base*base)^(18*(e-table.1)+c)
  (digit%base,digit/base%base)

private def middleValid (p e c : ℕ) : Prop :=
  let (u,v) := middlePair p e c
  0 < u ∧ u < v ∧ 9*v ≤ p^e ∧
    ((c*u)^3+3*(c*u)) % (c*p^e) = ((c*v)^3+3*(c*v)) % (c*p^e)

private instance (p e c : ℕ) : Decidable (middleValid p e c) := by unfold middleValid; infer_instance

private def middleTest (p : ℕ) : Prop :=
  ∀ e : Fin 16, 2 ≤ e.val → e.val < 2*middleDepth p →
    ∀ c : Fin 18, 0 < c.val → c.val.Coprime p →
      300000 < c.val*p^e.val → middleValid p e.val c.val

private instance (p : ℕ) : Decidable (middleTest p) := by unfold middleTest; infer_instance

private theorem middleGroup {xs : List ℕ} (h : xs.all (fun p => decide (middleTest p))=true) :
    ∀ p ∈ xs, middleTest p := by
  intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem middleJoin {a b : List ℕ} (ha : ∀ p∈a, middleTest p)
    (hb : ∀ p∈b, middleTest p) : ∀ p∈a++b, middleTest p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

private def middleG0 : PLift (∀ p ∈ ([2,11,29,31,37,41,43] : List ℕ), middleTest p) :=
  ⟨middleGroup (by decide +kernel)⟩

private def middleG1 : PLift (∀ p ∈ ([47,53,59,61,67,71] : List ℕ), middleTest p) :=
  ⟨middleGroup (by decide +kernel)⟩

private def middleG2 : PLift (∀ p ∈ ([73,79,83,89,97,101] : List ℕ), middleTest p) :=
  ⟨middleGroup (by decide +kernel)⟩

private def middleG3 : PLift (∀ p ∈ ([103,107,109,113,131,137] : List ℕ), middleTest p) :=
  ⟨middleGroup (by decide +kernel)⟩

private def middleActive : List ℕ := [2,11,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,131,137]

private theorem middleAll : ∀ p∈middleActive, middleTest p :=
  middleJoin (middleJoin middleG0.down middleG1.down) (middleJoin middleG2.down middleG3.down)

/-- Outside the actual base primes, the largest possible modulus already lies
below the cutoff. This test also bounds every exponent probed by the finite rows. -/
private def middleSafe (p : ℕ) : Prop :=
  middleDepth p ≤ 8 ∧ (p ∈ middleActive ∨ 17*p^(2*middleDepth p-1) ≤ 300000)
private instance (p : ℕ) : Decidable (middleSafe p) := by unfold middleSafe; infer_instance

private def middleScan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (middleSafe (lo+n)) && middleScan lo n

private theorem middleScanSound {lo p : ℕ} (len : ℕ) (h : middleScan lo len=true)
    (lower : lo ≤ p) (upper : p < lo+len) : middleSafe p := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [middleScan,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases eq : p=lo+k
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

private def middleD0 : PLift (middleScan 0 125=true) := ⟨by decide +kernel⟩
private def middleD1 : PLift (middleScan 125 125=true) := ⟨by decide +kernel⟩
private def middleD2 : PLift (middleScan 250 125=true) := ⟨by decide +kernel⟩
private def middleD3 : PLift (middleScan 375 125=true) := ⟨by decide +kernel⟩
private def middleD4 : PLift (middleScan 500 125=true) := ⟨by decide +kernel⟩
private def middleD5 : PLift (middleScan 625 125=true) := ⟨by decide +kernel⟩
private def middleD6 : PLift (middleScan 750 125=true) := ⟨by decide +kernel⟩
private def middleD7 : PLift (middleScan 875 125=true) := ⟨by decide +kernel⟩

private theorem middleDomain {p : ℕ} (hp : p < 1000) : middleSafe p := by
  by_cases h0 : p < 125
  · exact middleScanSound 125 middleD0.down (by omega) (by omega)
  by_cases h1 : p < 250
  · exact middleScanSound 125 middleD1.down (by omega) (by omega)
  by_cases h2 : p < 375
  · exact middleScanSound 125 middleD2.down (by omega) (by omega)
  by_cases h3 : p < 500
  · exact middleScanSound 125 middleD3.down (by omega) (by omega)
  by_cases h4 : p < 625
  · exact middleScanSound 125 middleD4.down (by omega) (by omega)
  by_cases h5 : p < 750
  · exact middleScanSound 125 middleD5.down (by omega) (by omega)
  by_cases h6 : p < 875
  · exact middleScanSound 125 middleD6.down (by omega) (by omega)
  exact middleScanSound 125 middleD7.down (by omega) (by omega)

/-- All intermediate exponents below the block-lifting threshold for a small
cofactor. Each chosen pair is checked against the original cubic modulo c*p^e. -/
theorem middle_power_collision {p e c n : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hl : p < 1000)
    (he : 2 ≤ e) (het : e < 2*(if p=2 then 8 else blockExponent p))
    (hc0 : 0 < c) (hc : c < 18) (hcop : c.Coprime p) (hlarge : 300000 < c*p^e)
    (hm : c*p^e < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x^3+3*x) % (c*p^e) = (y^3+3*y) % (c*p^e) := by
  change e < 2*middleDepth p at het
  obtain ⟨h8,hit | small⟩ := middleDomain hl
  · obtain ⟨hu,huv,hv,hf⟩ := middleAll p hit ⟨e,by omega⟩ he het ⟨c,hc⟩ hc0 hcop hlarge
    let u := (middlePair p e c).1
    let v := (middlePair p e c).2
    change 0 < u at hu
    change u < v at huv
    change 9*v ≤ p^e at hv
    have hbound := Nat.mul_le_mul_left c hv
    exact ⟨c*u,c*v,Nat.mul_pos hc0 hu,Nat.mul_lt_mul_of_pos_left huv hc0,
      by nlinarith only [hbound,hm],hf⟩
  · have hpw := Nat.pow_le_pow_right hp.pos (show e ≤ 2*middleDepth p-1 by omega)
    have hm' := Nat.mul_le_mul (show c ≤ 17 by omega) hpw
    omega

end CubicBlock
end


section
namespace A356976Components

/-! Kernel-checked witnesses for the previously unneeded small-total-modulus portion of
the middle-exponent case. Witnesses are actual positive indices for the full modulus. -/

private def extraRow : ℕ → ℕ → ℕ × ℕ
  | 2 => fun
    | 199 => (11,25)
    | 201 => (89,92)
    | 203 => (9,59)
    | 205 => (11,25)
    | 207 => (89,92)
    | 209 => (97,115)
    | 211 => (108,147)
    | 213 => (47,221)
    | 215 => (39,164)
    | 217 => (9,59)
    | 219 => (89,92)
    | 221 => (9,59)
    | 223 => (12,163)
    | 225 => (89,92)
    | 227 => (141,159)
    | 229 => (108,147)
    | 231 => (47,221)
    | 233 => (5,311)
    | 235 => (9,59)
    | 237 => (89,92)
    | 239 => (9,59)
    | 241 => (267,281)
    | 243 => (89,92)
    | 245 => (51,172)
    | 247 => (108,147)
    | 249 => (47,221)
    | 251 => (5,311)
    | 253 => (29,111)
    | 255 => (108,147)
    | 257 => (123,329)
    | 259 => (189,399)
    | 261 => (108,147)
    | 263 => (189,399)
    | 265 => (108,147)
    | 267 => (189,399)
    | 269 => (5,311)
    | 271 => (29,111)
    | 273 => (87,165)
    | 275 => (123,329)
    | 277 => (495,628)
    | 279 => (87,165)
    | _ => (0,0)
  | 5 => fun
    | 91 => (27,62)
    | 92 => (27,62)
    | 93 => (47,92)
    | 94 => (28,83)
    | 96 => (47,92)
    | 97 => (27,62)
    | 98 => (28,83)
    | 99 => (47,92)
    | 101 => (28,83)
    | 102 => (47,92)
    | 103 => (148,263)
    | 104 => (27,62)
    | 106 => (28,83)
    | 107 => (38,123)
    | _ => (0,0)
  | 7 => fun
    | 73 => (16,89)
    | 74 => (16,89)
    | 75 => (2,119)
    | 76 => (16,89)
    | 77 => (47,126)
    | 78 => (2,119)
    | 80 => (58,154)
    | 81 => (2,119)
    | 82 => (47,126)
    | 83 => (159,294)
    | 84 => (58,154)
    | 85 => (2,119)
    | 87 => (58,154)
    | 88 => (58,154)
    | 89 => (196,208)
    | 91 => (30,112)
    | 92 => (30,112)
    | 93 => (98,257)
    | 94 => (35,240)
    | 95 => (35,240)
    | 96 => (98,257)
    | 98 => (65,483)
    | 99 => (98,257)
    | 100 => (35,240)
    | 101 => (261,434)
    | 102 => (168,492)
    | 103 => (614,707)
    | 105 => (33,693)
    | 106 => (65,483)
    | 107 => (77,366)
    | _ => (0,0)
  | 11 => fun
    | 55 => (3,50)
    | 56 => (3,50)
    | 57 => (25,112)
    | 58 => (25,112)
    | 59 => (42,52)
    | 60 => (25,112)
    | 61 => (30,119)
    | 62 => (91,123)
    | 63 => (25,112)
    | 64 => (42,52)
    | 66 => (25,112)
    | 67 => (91,123)
    | 68 => (30,119)
    | 69 => (13,193)
    | 70 => (91,123)
    | 71 => (96,130)
    | 73 => (69,200)
    | 74 => (69,200)
    | 75 => (27,405)
    | 76 => (69,200)
    | 77 => (101,322)
    | 78 => (27,405)
    | 79 => (72,278)
    | 80 => (31,225)
    | 81 => (27,405)
    | 82 => (101,322)
    | 84 => (27,405)
    | 85 => (101,322)
    | 86 => (72,278)
    | 87 => (28,454)
    | 88 => (229,327)
    | 89 => (101,322)
    | 91 => (288,718)
    | _ => (0,0)
  | 13 => fun
    | 55 => (8,21)
    | 56 => (8,21)
    | 57 => (6,78)
    | 58 => (8,21)
    | 59 => (86,112)
    | 60 => (6,78)
    | 61 => (44,96)
    | 62 => (6,78)
    | 63 => (6,78)
    | 64 => (86,112)
    | 65 => (57,83)
    | 66 => (6,78)
    | 68 => (44,96)
    | 69 => (125,140)
    | 70 => (57,83)
    | 71 => (140,242)
    | _ => (0,0)
  | 17 => fun
    | 55 => (21,55)
    | 56 => (21,55)
    | 57 => (64,76)
    | 58 => (21,55)
    | 59 => (81,132)
    | 60 => (64,76)
    | 61 => (47,166)
    | 62 => (21,55)
    | 63 => (64,76)
    | 64 => (81,132)
    | 65 => (13,200)
    | 66 => (64,76)
    | 67 => (47,166)
    | 68 => (47,166)
    | 69 => (81,132)
    | 70 => (21,55)
    | _ => (0,0)
  | 19 => fun
    | 55 => (87,104)
    | 56 => (87,104)
    | 57 => (49,379)
    | 58 => (87,104)
    | 59 => (132,332)
    | 60 => (49,379)
    | 61 => (376,418)
    | 62 => (161,220)
    | 63 => (49,379)
    | 64 => (132,332)
    | 65 => (49,379)
    | 66 => (49,379)
    | 67 => (110,228)
    | 68 => (376,418)
    | 69 => (49,379)
    | 70 => (161,220)
    | 71 => (87,104)
    | _ => (0,0)
  | 23 => fun
    | 55 => (247,321)
    | 56 => (247,321)
    | 57 => (323,374)
    | 58 => (247,321)
    | 59 => (247,321)
    | 60 => (323,374)
    | 61 => (104,433)
    | 62 => (247,321)
    | 63 => (323,374)
    | 64 => (247,321)
    | 65 => (380,567)
    | 66 => (100,448)
    | 67 => (98,507)
    | 68 => (104,433)
    | 69 => (323,374)
    | 70 => (397,484)
    | 71 => (323,374)
    | _ => (0,0)
  | 29 => fun
    | 55 => (12,70)
    | 56 => (12,70)
    | 57 => (122,188)
    | 58 => (50,242)
    | 59 => (125,130)
    | 60 => (122,188)
    | 61 => (12,70)
    | 62 => (50,242)
    | 63 => (122,188)
    | 64 => (125,130)
    | 65 => (122,188)
    | 66 => (50,242)
    | _ => (0,0)
  | 31 => fun
    | 55 => (107,359)
    | 56 => (107,359)
    | 57 => (107,359)
    | 58 => (107,359)
    | 59 => (223,399)
    | 60 => (107,359)
    | 61 => (107,359)
    | 62 => (107,359)
    | 63 => (107,359)
    | 64 => (223,399)
    | _ => (0,0)
  | 37 => fun
    | 37 => (6,43)
    | 38 => (6,43)
    | 39 => (6,117)
    | 40 => (24,59)
    | 41 => (24,59)
    | 42 => (6,117)
    | 43 => (24,59)
    | 44 => (31,68)
    | 45 => (6,117)
    | 46 => (24,59)
    | 47 => (6,80)
    | 48 => (15,120)
    | 49 => (31,68)
    | 50 => (24,59)
    | 51 => (6,117)
    | 52 => (31,68)
    | 53 => (6,80)
    | 55 => (80,154)
    | 56 => (80,154)
    | 57 => (6,228)
    | 58 => (43,191)
    | 59 => (269,538)
    | _ => (0,0)
  | 41 => fun
    | 37 => (9,50)
    | 38 => (9,50)
    | 39 => (34,79)
    | 40 => (32,73)
    | 41 => (34,79)
    | 42 => (34,79)
    | 43 => (9,91)
    | 44 => (9,91)
    | 45 => (34,79)
    | 46 => (34,79)
    | 47 => (50,91)
    | 48 => (9,132)
    | 49 => (73,114)
    | 50 => (9,91)
    | 51 => (34,79)
    | 52 => (9,91)
    | 53 => (50,91)
    | 55 => (337,419)
    | 56 => (337,419)
    | 57 => (255,501)
    | 58 => (337,419)
    | _ => (0,0)
  | 43 => fun
    | 37 => (43,56)
    | 38 => (43,56)
    | 39 => (50,71)
    | 40 => (43,56)
    | 41 => (78,79)
    | 42 => (50,71)
    | 43 => (50,71)
    | 44 => (23,123)
    | 45 => (50,71)
    | 46 => (78,79)
    | 47 => (30,185)
    | 48 => (92,149)
    | 49 => (43,56)
    | 50 => (50,71)
    | 51 => (26,152)
    | 52 => (15,164)
    | 53 => (67,169)
    | 55 => (108,212)
    | 56 => (108,212)
    | 57 => (323,470)
    | _ => (0,0)
  | 47 => fun
    | 37 => (46,85)
    | 38 => (46,85)
    | 39 => (46,85)
    | 40 => (11,88)
    | 41 => (73,98)
    | 42 => (46,85)
    | 43 => (11,88)
    | 44 => (41,89)
    | 45 => (46,85)
    | 46 => (73,98)
    | 47 => (11,88)
    | 48 => (41,89)
    | 49 => (46,85)
    | 50 => (11,88)
    | 51 => (138,159)
    | 52 => (41,89)
    | 53 => (135,152)
    | 55 => (179,339)
    | 56 => (179,339)
    | _ => (0,0)
  | 53 => fun
    | 37 => (23,76)
    | 38 => (23,76)
    | 39 => (74,158)
    | 40 => (23,76)
    | 41 => (23,129)
    | 42 => (74,158)
    | 43 => (74,158)
    | 44 => (23,76)
    | 45 => (74,158)
    | 46 => (23,129)
    | 47 => (83,189)
    | 48 => (74,158)
    | 49 => (136,189)
    | 50 => (74,158)
    | 51 => (74,158)
    | 52 => (76,129)
    | 53 => (105,139)
    | 55 => (251,375)
    | 56 => (251,375)
    | _ => (0,0)
  | 59 => fun
    | 37 => (61,75)
    | 38 => (61,75)
    | 39 => (14,137)
    | 40 => (61,75)
    | 41 => (104,158)
    | 42 => (14,137)
    | 43 => (61,75)
    | 44 => (61,75)
    | 45 => (14,137)
    | 46 => (104,158)
    | 47 => (13,270)
    | 48 => (46,202)
    | 49 => (46,202)
    | 50 => (61,75)
    | 51 => (104,158)
    | 52 => (82,98)
    | 53 => (161,234)
    | 55 => (498,668)
    | _ => (0,0)
  | 61 => fun
    | 37 => (11,72)
    | 38 => (11,72)
    | 39 => (46,121)
    | 40 => (11,72)
    | 41 => (11,72)
    | 42 => (46,121)
    | 43 => (72,133)
    | 44 => (11,133)
    | 45 => (46,121)
    | 46 => (11,72)
    | 47 => (97,225)
    | 48 => (19,139)
    | 49 => (227,280)
    | 50 => (72,133)
    | 51 => (46,121)
    | 52 => (19,139)
    | 53 => (119,221)
    | 55 => (504,595)
    | _ => (0,0)
  | 67 => fun
    | 37 => (51,101)
    | 38 => (51,101)
    | 39 => (122,176)
    | 40 => (51,101)
    | 41 => (51,101)
    | 42 => (122,176)
    | 43 => (23,121)
    | 44 => (51,101)
    | 45 => (122,176)
    | 46 => (51,101)
    | 47 => (325,358)
    | 48 => (188,191)
    | 49 => (156,318)
    | 50 => (23,121)
    | 51 => (122,176)
    | 52 => (140,169)
    | 53 => (217,234)
    | _ => (0,0)
  | 71 => fun
    | 37 => (49,111)
    | 38 => (49,111)
    | 39 => (181,220)
    | 40 => (49,111)
    | 41 => (107,151)
    | 42 => (181,220)
    | 43 => (58,152)
    | 44 => (49,111)
    | 45 => (181,220)
    | 46 => (107,151)
    | 47 => (107,151)
    | 48 => (181,220)
    | 49 => (181,220)
    | 50 => (58,152)
    | 51 => (38,254)
    | 52 => (35,329)
    | 53 => (256,328)
    | _ => (0,0)
  | 73 => fun
    | 37 => (27,100)
    | 38 => (27,100)
    | 39 => (91,115)
    | 40 => (27,100)
    | 41 => (40,170)
    | 42 => (91,115)
    | 43 => (40,170)
    | 44 => (27,100)
    | 45 => (91,115)
    | 46 => (40,170)
    | 47 => (27,173)
    | 48 => (91,115)
    | 49 => (40,170)
    | 50 => (40,170)
    | 51 => (148,178)
    | 52 => (91,115)
    | 53 => (186,301)
    | _ => (0,0)
  | 79 => fun
    | 37 => (59,120)
    | 38 => (59,120)
    | 39 => (82,139)
    | 40 => (59,120)
    | 41 => (79,269)
    | 42 => (82,139)
    | 43 => (98,142)
    | 44 => (1,193)
    | 45 => (82,139)
    | 46 => (79,269)
    | 47 => (98,142)
    | 48 => (1,193)
    | 49 => (537,550)
    | 50 => (98,142)
    | 51 => (248,449)
    | 52 => (1,193)
    | 53 => (25,144)
    | _ => (0,0)
  | 83 => fun
    | 37 => (146,157)
    | 38 => (146,157)
    | 39 => (142,226)
    | 40 => (129,173)
    | 41 => (146,157)
    | 42 => (142,226)
    | 43 => (142,226)
    | 44 => (129,173)
    | 45 => (142,226)
    | 46 => (146,157)
    | 47 => (146,157)
    | 48 => (142,226)
    | 49 => (11,401)
    | 50 => (142,226)
    | 51 => (142,226)
    | 52 => (81,284)
    | 53 => (74,278)
    | _ => (0,0)
  | 89 => fun
    | 37 => (34,123)
    | 38 => (34,123)
    | 39 => (109,142)
    | 40 => (59,141)
    | 41 => (34,123)
    | 42 => (109,142)
    | 43 => (212,301)
    | 44 => (59,141)
    | 45 => (109,142)
    | 46 => (34,123)
    | 47 => (109,142)
    | 48 => (61,181)
    | 49 => (199,212)
    | 50 => (212,301)
    | 51 => (61,181)
    | 52 => (61,181)
    | 53 => (199,301)
    | _ => (0,0)
  | 97 => fun
    | 37 => (111,113)
    | 38 => (111,113)
    | 39 => (72,120)
    | 40 => (111,113)
    | 41 => (167,187)
    | 42 => (72,120)
    | 43 => (119,313)
    | 44 => (111,113)
    | 45 => (72,120)
    | 46 => (167,187)
    | 47 => (75,269)
    | 48 => (72,120)
    | 49 => (75,463)
    | 50 => (119,313)
    | 51 => (124,298)
    | 52 => (72,120)
    | 53 => (366,463)
    | _ => (0,0)
  | 101 => fun
    | 37 => (10,111)
    | 38 => (10,111)
    | 39 => (10,313)
    | 40 => (138,170)
    | 41 => (91,192)
    | 42 => (10,313)
    | 43 => (138,170)
    | 44 => (138,170)
    | 45 => (10,313)
    | 46 => (91,192)
    | 47 => (270,277)
    | 48 => (209,356)
    | 49 => (91,293)
    | 50 => (138,170)
    | 51 => (63,519)
    | 52 => (138,170)
    | 53 => (266,409)
    | _ => (0,0)
  | 103 => fun
    | 37 => (101,136)
    | 38 => (101,136)
    | 39 => (121,169)
    | 40 => (101,136)
    | 41 => (101,136)
    | 42 => (121,169)
    | 43 => (101,136)
    | 44 => (121,169)
    | 45 => (121,169)
    | 46 => (101,136)
    | 47 => (14,245)
    | 48 => (121,169)
    | 49 => (414,791)
    | 50 => (101,136)
    | 51 => (355,415)
    | 52 => (121,169)
    | 53 => (227,454)
    | _ => (0,0)
  | 107 => fun
    | 37 => (109,190)
    | 38 => (109,190)
    | 39 => (109,190)
    | 40 => (438,478)
    | 41 => (18,329)
    | 42 => (109,190)
    | 43 => (276,486)
    | 44 => (438,478)
    | 45 => (109,190)
    | 46 => (18,329)
    | 47 => (225,350)
    | 48 => (31,508)
    | 49 => (89,206)
    | 50 => (276,486)
    | 51 => (276,486)
    | 52 => (469,519)
    | 53 => (50,475)
    | _ => (0,0)
  | 109 => fun
    | 37 => (33,142)
    | 38 => (33,142)
    | 39 => (46,241)
    | 40 => (76,185)
    | 41 => (197,201)
    | 42 => (46,241)
    | 43 => (33,142)
    | 44 => (76,185)
    | 45 => (46,241)
    | 46 => (197,201)
    | 47 => (185,294)
    | 48 => (192,243)
    | 49 => (46,241)
    | 50 => (33,142)
    | 51 => (46,241)
    | 52 => (76,185)
    | 53 => (33,142)
    | _ => (0,0)
  | 113 => fun
    | 37 => (15,128)
    | 38 => (15,128)
    | 39 => (41,254)
    | 40 => (15,128)
    | 41 => (98,324)
    | 42 => (41,254)
    | 43 => (98,324)
    | 44 => (15,241)
    | 45 => (41,254)
    | 46 => (98,324)
    | 47 => (324,437)
    | 48 => (227,404)
    | 49 => (310,414)
    | 50 => (98,324)
    | 51 => (324,663)
    | 52 => (60,419)
    | 53 => (437,550)
    | _ => (0,0)
  | 131 => fun
    | 37 => (79,274)
    | 38 => (79,274)
    | 39 => (79,274)
    | 40 => (271,333)
    | 41 => (79,274)
    | 42 => (79,274)
    | 43 => (383,590)
    | 44 => (271,333)
    | 45 => (79,274)
    | 46 => (79,274)
    | 47 => (302,405)
    | 48 => (375,660)
    | 49 => (79,274)
    | 50 => (383,590)
    | 51 => (79,274)
    | 52 => (271,333)
    | 53 => (279,653)
    | _ => (0,0)
  | 137 => fun
    | 37 => (37,174)
    | 38 => (37,174)
    | 39 => (31,319)
    | 40 => (100,237)
    | 41 => (19,264)
    | 42 => (31,319)
    | 43 => (19,264)
    | 44 => (100,237)
    | 45 => (31,319)
    | 46 => (19,264)
    | 47 => (174,448)
    | 48 => (31,319)
    | 49 => (345,488)
    | 50 => (19,264)
    | 51 => (131,596)
    | _ => (0,0)
  | _ => fun _ => (0,0)

private def depth (p : ℕ) := if p=2 then 8 else CubicBlock.blockExponent p

private def good (p e c : ℕ) : Prop :=
  let m := c*p^e
  let xy := extraRow p (e*18+c)
  1 ≤ xy.1 ∧ xy.1 < xy.2 ∧ 9*xy.2 ≤ m ∧
    (xy.1^3+3*xy.1)%m = (xy.2^3+3*xy.2)%m

private instance (p e c : ℕ) : Decidable (good p e c) := by unfold good; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def depth_bound : ∀ i : Fin 1000, depth i.val ≤ 8 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def shallow : ∀ i : Fin 1000, 137 < i.val → depth i.val ≤ 1 := by decide +kernel

private def test (p : ℕ) : Prop :=
  p.Prime → p ≠ 3 →
    ∀ e : Fin 16, 2 ≤ e.val → e.val < 2*depth p → 1300 < p^e.val →
    ∀ c : Fin 18, 0 < c.val → c.val.Coprime p → c.val*p^e.val ≤ 300000 → good p e.val c.val

private instance (p : ℕ) : Decidable (test p) := by unfold test; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group0 : ∀ i : Fin 8, test (0+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group1 : ∀ i : Fin 8, test (8+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group2 : ∀ i : Fin 8, test (16+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group3 : ∀ i : Fin 8, test (24+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group4 : ∀ i : Fin 8, test (32+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group5 : ∀ i : Fin 8, test (40+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group6 : ∀ i : Fin 8, test (48+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group7 : ∀ i : Fin 8, test (56+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group8 : ∀ i : Fin 8, test (64+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group9 : ∀ i : Fin 8, test (72+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group10 : ∀ i : Fin 8, test (80+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group11 : ∀ i : Fin 8, test (88+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group12 : ∀ i : Fin 8, test (96+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group13 : ∀ i : Fin 8, test (104+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group14 : ∀ i : Fin 8, test (112+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group15 : ∀ i : Fin 8, test (120+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group16 : ∀ i : Fin 8, test (128+i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private def group17 : ∀ i : Fin 8, test (136+i.val) := by decide +kernel

private theorem supplied (p : ℕ) (ht : p < 138) : test p := by
  let g : Fin 18 := ⟨p/8,by omega⟩
  let i : Fin 8 := ⟨p%8,by omega⟩
  have eq : 8*g.val + i.val = p := by dsimp [g,i]; omega
  rw [← eq]
  have all (a : Fin 18) : test (8*a.val+i.val) := by
    fin_cases a
    · exact group0 i
    · exact group1 i
    · exact group2 i
    · exact group3 i
    · exact group4 i
    · exact group5 i
    · exact group6 i
    · exact group7 i
    · exact group8 i
    · exact group9 i
    · exact group10 i
    · exact group11 i
    · exact group12 i
    · exact group13 i
    · exact group14 i
    · exact group15 i
    · exact group16 i
    · exact group17 i
  exact all g

theorem lower_middle_collision {p e c n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hl : p < 1000) (he : 2 ≤ e) (het : e < 2*(if p=2 then 8 else CubicBlock.blockExponent p))
    (hc0 : 0 < c) (hc : c < 18) (hcop : c.Coprime p)
    (hP : 1300 < p^e) (hsmall : c*p^e ≤ 300000) (hm : c*p^e < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧ (x^3+3*x) % (c*p^e) = (y^3+3*y) % (c*p^e) := by
  change e < 2*depth p at het
  have db := depth_bound ⟨p,hl⟩
  change depth p ≤ 8 at db
  have below : p < 138 := by
    by_contra! nope
    have ht := shallow ⟨p,hl⟩ (by exact nope)
    change depth p ≤ 1 at ht
    omega
  obtain ⟨hx,xy,by9,eq⟩ := supplied p below hp hp3 ⟨e,by omega⟩ he het hP ⟨c,hc⟩ hc0 hcop hsmall
  change 9*(extraRow p (e*18+c)).2 ≤ c*p^e at by9
  exact ⟨(extraRow p (e*18+c)).1,(extraRow p (e*18+c)).2,hx,xy,by omega,eq⟩

end A356976Components
end


section
/-! A short positive box modulo large powers of two, used for OEIS A356976. -/

namespace CubicBinaryBox

private theorem odd_initial (c : ℤ) (hc : Odd c) : (8 : ℤ) ∣ 111 * c^2 + 1 := by
  obtain ⟨d, hd⟩ := hc
  have hlt := Int.emod_lt_of_pos c (by norm_num : (0:ℤ) < 8)
  have hle := Int.emod_nonneg c (by norm_num : (8:ℤ) ≠ 0)
  have options : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
  have h := ((Int.ModEq.refl 111).mul ((Int.mod_modEq c 8).pow 2)).add (Int.ModEq.refl 1)
  apply Int.modEq_zero_iff_dvd.mp
  apply h.symm.trans
  rcases options with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- An odd root of 111 c² h² + 1 lifts through every subsequent binary digit. -/
theorem binary_root (c : ℤ) (hc : Odd c) (k : ℕ) :
    ∃ h : ℤ, Odd h ∧ (8 * 2^k : ℤ) ∣ 111*c^2*h^2 + 1 := by
  induction k with
  | zero =>
    exact ⟨1, by decide, by simpa using odd_initial c hc⟩
  | succ k ih =>
    obtain ⟨h, hh, v, hv⟩ := ih
    have hA : Odd (111*c^2*h) := ((show Odd (111:ℤ) by decide).mul (show Odd (c^2) from hc.pow)).mul hh
    obtain ⟨t, ht⟩ := hA
    refine ⟨h + 4 * 2^k * v, ?_, v*(t+1) + 111*c^2*2^k*v^2, ?_⟩
    · obtain ⟨b, hb⟩ := hh
      exact ⟨b + 2*2^k*v, by rw [hb]; ring⟩
    · rw [pow_succ]
      linear_combination hv + (8*(2:ℤ)^k*v) * ht

private theorem top_digit (a k : ℤ) (ha : Odd a) :
    ∃ t : ℤ, 0 ≤ t ∧ t < 256 ∧ (256 : ℤ) ∣ k+a*t := by
  obtain ⟨b, hb⟩ := ha
  have hcop : IsCoprime a (2:ℤ) := ⟨1,-b, by rw [hb];ring⟩
  have hbig : IsCoprime a (256:ℤ) := by exact (show IsCoprime a ((2:ℤ)^8) from hcop.pow_right)
  obtain ⟨u,w,hw⟩ := hbig
  let t := (-k*u) % 256
  refine ⟨t, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_⟩
  have ht : 256 ∣ -k*u-t := Int.modEq_iff_dvd.mp (Int.mod_modEq (-k*u) 256)
  obtain ⟨d, hd⟩ := ht
  refine ⟨k*w-a*d, ?_⟩
  linear_combination -k*hw - a*hd

private theorem positive_rep (a L : ℤ) (hL : 0 < L) :
    ∃ x r : ℤ, 0 < x ∧ x ≤ L ∧ x = a + L*r := by
  refine ⟨(a-1)%L+1, -((a-1)/L), ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (a-1) hL.ne'; omega
  · have := Int.emod_lt_of_pos (a-1) hL; omega
  · linear_combination Int.emod_add_mul_ediv (a-1) L

/-- Every odd cofactor and every 2-power of exponent at least 16 admits
two distinct positive scaled inputs in the first ninth of one period. -/
theorem binary_short_box (c : ℤ) (hc : Odd c) (k : ℕ) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ 9*x ≤ 2^(k+16) ∧
      9*y ≤ 2^(k+16) ∧ (2:ℤ)^(k+16) ∣ c^2*(x^2+x*y+y^2)+3 := by
  let U : ℤ := 2^k
  let L : ℤ := 256*U
  have hL : 0 < L := by dsimp [L,U]; positivity
  have hp : (2:ℤ)^(k+16) = 256*L := by dsimp [L,U]; rw [pow_add]; ring
  have hsmall : (8:ℤ)*2^(k+5)=L := by dsimp [L,U]; rw [pow_add]; ring
  rw [hp]
  obtain ⟨h, hh, v, hv⟩ := binary_root c hc (k+5)
  rw [hsmall] at hv
  obtain ⟨a,r,ha,ha',har⟩ := positive_rep (21*h) L hL
  obtain ⟨b,s,hb,hb',hbs⟩ := positive_rep (-9*h) L hL
  let α := 3*c^2*h
  have hodd : Odd α := ((show Odd (3:ℤ) by decide).mul (show Odd (c^2) from hc.pow)).mul hh
  obtain ⟨t, ht, ht', w, hw⟩ := top_digit α (3*v+α*(11*r+s)) hodd
  let i := t/11
  let j := t%11
  have hti : 11*i+j=t := by dsimp [i,j]; omega
  have hi : 0 ≤ i ∧ i ≤ 23 := by dsimp [i]; omega
  have hj : 0 ≤ j ∧ j ≤ 10 := by dsimp [j]; omega
  let x := a+L*i
  let y := b+L*j
  have hxi := mul_nonneg hL.le hi.1
  have hyj := mul_nonneg hL.le hj.1
  have hui := mul_le_mul_of_nonneg_left hi.2 hL.le
  have huj := mul_le_mul_of_nonneg_left hj.2 hL.le
  refine ⟨x,y,by dsimp [x];omega,by dsimp [y];omega,?_,by dsimp [x];omega,
    by dsimp [y];omega,?_⟩
  · have hdiff : x-y=30*h+256*(U*(r+i-s-j)) := by
      dsimp [x,y]; rw [har,hbs]; dsimp [L]; ring
    intro heq
    obtain ⟨v',hv'⟩ := hh
    rw [heq,sub_self,hv'] at hdiff
    omega
  · let A := r+i
    let B := s+j
    let N := A^2+A*B+B^2
    have expand : c^2*(x^2+x*y+y^2)+3 =
        3*(111*c^2*h^2+1)+L*(α*(11*r+s)+α*(11*i+j))+L^2*c^2*N := by
      dsimp [x,y,N,A,B,α]; rw [har,hbs]; ring
    refine ⟨w+U*c^2*N, ?_⟩
    rw [expand, hti, hv]
    calc 3*(L*v)+L*(α*(11*r+s)+α*t)+L^2*c^2*N =
        L*((3*v+α*(11*r+s))+α*t)+L^2*c^2*N := by ring
      _ = _ := by rw [hw]; dsimp [L]; ring

/-- Actual unequal indices in the original natural-number interval. -/
theorem binary_collision (n c e : ℕ) (hc : Odd c) (he : 16 ≤ e)
    (hm : c*2^e < 9*n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a ≠ b ∧
      (a^3+3*a) ≡ (b^3+3*b) [MOD c*2^e] := by
  have hci : Odd (c:ℤ) := by
    obtain ⟨z,hz⟩ := hc
    exact ⟨z, by exact_mod_cast hz⟩
  have hcpos : 0 < c := by obtain ⟨z,hz⟩ := hc; omega
  have hk : e-16+16=e := by omega
  obtain ⟨x,y,hx,hy,hxy,hx9,hy9,hbox⟩ := binary_short_box (c:ℤ) hci (e-16)
  rw [hk] at hx9 hy9 hbox
  let a := x.toNat
  let b := y.toNat
  have ha : (a:ℤ)=x := Int.toNat_of_nonneg hx.le
  have hb : (b:ℤ)=y := Int.toNat_of_nonneg hy.le
  have hca : (0:ℤ) ≤ c := by positivity
  have hmn : (c:ℤ)*2^e < 9*(n:ℤ) := by exact_mod_cast hm
  have hax : (c:ℤ)*(a:ℤ) ≤ n := by
    rw [ha]; nlinarith [mul_le_mul_of_nonneg_left hx9 hca]
  have hby : (c:ℤ)*(b:ℤ) ≤ n := by
    rw [hb]; nlinarith [mul_le_mul_of_nonneg_left hy9 hca]
  have hap : 0 < a := by dsimp [a]; omega
  have hbp : 0 < b := by dsimp [b]; omega
  have hab : a ≠ b := by
    intro h; apply hxy
    exact ha.symm.trans ((congrArg (fun t : ℕ => (t:ℤ)) h).trans hb)
  refine ⟨c*a,c*b,Nat.mul_pos hcpos hap,by exact_mod_cast hax,
    Nat.mul_pos hcpos hbp,by exact_mod_cast hby,?_,?_⟩
  · intro eq; exact hab (Nat.eq_of_mul_eq_mul_left hcpos eq)
  · apply Int.natCast_modEq_iff.mp
    push_cast
    rw [ha,hb,Int.modEq_iff_dvd]
    obtain ⟨v,hv⟩ := hbox
    refine ⟨(y-x)*v, ?_⟩
    calc ((c:ℤ)*y)^3+3*((c:ℤ)*y)-(((c:ℤ)*x)^3+3*((c:ℤ)*x)) =
          (c:ℤ)*(y-x)*((c:ℤ)^2*(x^2+x*y+y^2)+3) := by ring
      _ = _ := by rw [hv];ring




end CubicBinaryBox
end


section
namespace A356976Projection

/-- A complete branch for a maximal prime-power component of a competing modulus.
The component exceeds the range handled by the small-component arithmetic.
The smaller and larger total moduli use separate, exhaustively checked middle-exponent tables. -/
theorem repeated_large_component_collision {p c e n : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (he : 2 ≤ e) (cop : Nat.Coprime c p) (comp : 1300 < p^e)
    (size : c*p^e < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧
      (x^3+3*x) % (c*p^e) = (y^3+3*y) % (c*p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hlarge : 1000 ≤ p
  · exact large_prime_power_collision hlarge he (hp.coprime_iff_not_dvd.mp cop.symm) size
  by_cases hco : 18 ≤ c
  · exact large_cofactor_prime_power_collision hp3 hco cop he comp size
  have pos : 0 < c := Nat.pos_of_ne_zero (fun h => (hp.coprime_iff_not_dvd.mp cop.symm) (h ▸ dvd_zero p))
  by_cases high : 2*(if p=2 then 8 else CubicBlock.blockExponent p) ≤ e
  · by_cases two : p = 2
    · subst p
      have odd : Odd c := Nat.coprime_two_right.mp cop
      have sixteen : 16 ≤ e := by simpa using high
      obtain ⟨x,y,hx,xb,hy,yb,ne,eq⟩ := CubicBinaryBox.binary_collision n c e odd sixteen size
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact ⟨x,y,hx,lt,yb,eq⟩
      · exact ⟨y,x,hy,gt,xb,eq.symm⟩
    · have five : 5 ≤ p := by
        have := hp.eq_two_or_odd.resolve_left two
        have := hp.two_le
        omega
      rw [if_neg two] at high
      obtain ⟨u,v,hu,hv,hn,ub,vb,dd⟩ :=
        CubicBlock.small_odd_prime_power_box five (by omega) hp cop high
      exact scaled_collision pos hu hv hn ub vb dd size
  · by_cases total : 300000 < c*p^e
    · exact CubicBlock.middle_power_collision hp hp3 (by omega) he (by omega) pos (by omega) cop total size
    · exact A356976Components.lower_middle_collision hp hp3 (by omega) he (by omega) pos (by omega) cop comp (by omega) size

/-- Read the maximal component and cofactor directly from a competing natural modulus. -/
theorem repeated_factor_collision {m n p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (pos : 0 < m) (he : 2 ≤ m.factorization p) (hP : 1300 < p^(m.factorization p))
    (size : m < 9*n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧ (x^3+3*x)%m = (y^3+3*y)%m := by
  let c := m / p^(m.factorization p)
  have cop : c.Coprime p := (Nat.coprime_ordCompl hp pos.ne').symm
  have factor : c*p^(m.factorization p)=m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have h := repeated_large_component_collision hp hp3 he cop hP (by rwa [factor])
  simpa only [factor] using h

end A356976Projection
end


section
namespace A356976Spectrum

open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev Quad (w : ZMod p × ZMod p) : ZMod p := w.1 ^ 2 + w.1 * w.2 + w.2 ^ 2
abbrev Dot (u w : ZMod p × ZMod p) : ZMod p := u.1 * w.1 + u.2 * w.2

def dual (u : ZMod p × ZMod p) : ZMod p := (u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2) / 3

noncomputable def coeff (z : ZMod p) (u : ZMod p × ZMod p) : ℂ :=
  ∑ w ∈ univ.filter (fun w => Quad w = z), ZMod.stdAddChar (Dot u w)

private theorem orth (a : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (x * a) = if a = 0 then (p : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)

private theorem orth' (a : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (a*x) = if a = 0 then (p : ℂ) else 0 := by
  simpa only [mul_comm a] using orth a

theorem level_card (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    {z : ZMod p} (hz : z ≠ 0) :
    (((univ : Finset (ZMod p × ZMod p)).filter (fun w => Quad w = z)).card : ℂ) =
    (p : ℂ) - (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ) := by
  have hi := A356976Projection.conic_count (show ringChar (ZMod p) ≠ 2 by simpa only [ZMod.ringChar_zmod_n] using hp2) h2 h3 hz
  rw [Fintype.card_subtype, ZMod.card] at hi
  exact_mod_cast hi

/-- The two-variable Gauss sum from the constant cardinality of nonzero level sets. -/
theorem binary_gauss (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    {h : ZMod p} (hh : h ≠ 0) :
    ∑ w : ZMod p × ZMod p, ZMod.stdAddChar (h * Quad w) =
    (p : ℂ) * (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ) := by
  classical
  let f : ZMod p → ℂ := fun a => ZMod.stdAddChar (h*a)-1
  let c : ℂ := (p : ℂ) - (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ)
  have hm (a : ZMod p) :
      (∑ w ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun w => Quad w = a), f a) = c * f a := by
    by_cases ha : a = 0
    · simp [ha, f]
    · simp only [sum_const, nsmul_eq_mul]
      rw [level_card h2 h3 hp2 ha]
  have hfiber := sum_fiberwise_eq_sum_filter' (univ : Finset (ZMod p × ZMod p)) univ Quad f
  simp only [mem_univ, filter_true] at hfiber
  have hsum : ∑ w : ZMod p × ZMod p, f (Quad w) = c * ∑ a : ZMod p, f a := by
    rw [← hfiber, mul_sum]
    exact sum_congr rfl (fun a _ => hm a)
  have hl : (∑ w : ZMod p × ZMod p, f (Quad w)) =
      (∑ w : ZMod p × ZMod p, ZMod.stdAddChar (h * Quad w)) - (p : ℂ)^2 := by
    simp [f, sum_sub_distrib, Fintype.card_prod, ZMod.card, pow_two]
  have hr : (∑ a : ZMod p, f a) = -(p : ℂ) := by
    simp [f, sum_sub_distrib, orth' h, hh, ZMod.card]
  rw [hl, hr] at hsum
  dsimp [c] at hsum
  linear_combination hsum

private theorem dot_orth {u : ZMod p × ZMod p} (hu : u ≠ 0) :
    ∑ w : ZMod p × ZMod p, ZMod.stdAddChar (Dot u w) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Dot, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  rw [orth', orth']
  by_cases h : u.1 = 0
  · have hn : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    simp [hn]
  · simp [h]

private def center (h : ZMod p) (u : ZMod p × ZMod p) : ZMod p × ZMod p :=
  ((2*u.1-u.2)/(3*h), (2*u.2-u.1)/(3*h))

private theorem complete_quad (h3 : (3 : ZMod p) ≠ 0) {h : ZMod p} (hh : h ≠ 0)
    (u w : ZMod p × ZMod p) :
    h * Quad w + Dot u w = h * Quad (w + center h u) - dual u / h := by
  rcases u with ⟨u,v⟩
  rcases w with ⟨x,y⟩
  dsimp [Quad, Dot, center, dual]
  field_simp
  ring

private theorem translate (h : ZMod p) (a : ZMod p × ZMod p) :
    ∑ w : ZMod p × ZMod p, ZMod.stdAddChar (h * Quad (w+a)) =
    ∑ w : ZMod p × ZMod p, ZMod.stdAddChar (h * Quad w) := by
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem twisted_binary_gauss (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    {h : ZMod p} (hh : h ≠ 0) (u : ZMod p × ZMod p) :
    ∑ w : ZMod p × ZMod p, ZMod.stdAddChar (h * Quad w + Dot u w) =
      ZMod.stdAddChar (-dual u/h) * ((p : ℂ) * (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ)) := by
  simp_rw [complete_quad h3 hh u, sub_eq_add_neg, ← neg_div, AddChar.map_add_eq_mul]
  rw [← sum_mul, translate, binary_gauss h2 h3 hp2 hh, mul_comm]

/-- Orthogonality, translation of the quadratic phase, and the binary Gauss sum give
the exact Kloosterman sum at every nonzero frequency. -/
theorem coeff_exact (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    (z : ZMod p) {u : ZMod p × ZMod p} (hu : u ≠ 0) :
    coeff z u = (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ) *
      ∑ h : ZMod p, if h=0 then 0 else ZMod.stdAddChar ((-z)*h+(-dual u)*h⁻¹) := by
  classical
  let ψ := ZMod.stdAddChar (N := p)
  have indicator (w : ZMod p × ZMod p) :
      (if Quad w=z then (p : ℂ)*ψ (Dot u w) else 0) =
      ∑ h : ZMod p, ψ ((-z)*h) * ψ (h*Quad w+Dot u w) := by
    have ph (h : ZMod p) : (-z)*h+(h*Quad w+Dot u w) = h*(Quad w-z)+Dot u w := by ring
    simp_rw [← AddChar.map_add_eq_mul, ph, AddChar.map_add_eq_mul]
    rw [← sum_mul, show ∑ h : ZMod p, ψ (h*(Quad w-z)) = _ from orth (Quad w-z)]
    by_cases he : Quad w=z <;> simp [he, sub_eq_zero]
  let C : ℂ := (p : ℂ) * (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ)
  have inner (h : ZMod p) :
      (∑ w : ZMod p × ZMod p, ψ ((-z)*h)*ψ (h*Quad w+Dot u w)) =
      C * (if h=0 then 0 else ψ ((-z)*h+(-dual u)*h⁻¹)) := by
    rw [← mul_sum]
    by_cases hh : h=0
    · subst h
      simpa only [mul_zero, zero_mul, zero_add, AddChar.map_zero_eq_one, one_mul,
        if_true] using dot_orth hu
    · rw [if_neg hh, show (∑ w : ZMod p × ZMod p, ψ (h*Quad w+Dot u w)) = _ from
          twisted_binary_gauss h2 h3 hp2 hh u, AddChar.map_add_eq_mul, ← div_eq_mul_inv]
      dsimp [C, ψ]
      ring
  have id : (p : ℂ)*coeff z u = C * ∑ h : ZMod p,
        if h=0 then 0 else ψ ((-z)*h+(-dual u)*h⁻¹) := calc
    _ = ∑ w : ZMod p × ZMod p, if Quad w=z then (p : ℂ)*ψ (Dot u w) else 0 := by
      rw [coeff, mul_sum, sum_filter]
    _ = ∑ w : ZMod p × ZMod p, ∑ h : ZMod p, ψ ((-z)*h)*ψ (h*Quad w+Dot u w) :=
      sum_congr rfl (fun w _ => indicator w)
    _ = ∑ h : ZMod p, ∑ w : ZMod p × ZMod p, ψ ((-z)*h)*ψ (h*Quad w+Dot u w) := sum_comm
    _ = _ := by rw [mul_sum]; exact sum_congr rfl (fun h _ => inner h)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  apply mul_left_cancel₀ hp
  simpa only [C, ψ, mul_assoc] using id

/-- The zero-frequency coefficient is the cardinality of the nonzero level set. -/
theorem coeff_zero (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    {z : ZMod p} (hz : z ≠ 0) :
    coeff z 0 = (p : ℂ) - (quadraticChar (ZMod p) (-3 : ZMod p) : ℤ) := by
  simpa [coeff, Dot] using level_card h2 h3 hp2 hz

theorem degenerate_kloosterman {a : ZMod p} (ha : a ≠ 0) :
    (∑ h : ZMod p, if h=0 then 0 else ZMod.stdAddChar (a*h+(0 : ZMod p)*h⁻¹)) = -1 := by
  classical
  have he := sum_erase_add (univ : Finset (ZMod p)) (fun h => ZMod.stdAddChar (a*h))
    (mem_univ (0 : ZMod p))
  rw [orth', if_neg ha] at he
  have term (h : ZMod p) : (if h=0 then (0 : ℂ) else ZMod.stdAddChar (a*h+0*h⁻¹)) =
      if h≠0 then ZMod.stdAddChar (a*h) else 0 := by by_cases e : h=0 <;> simp [e]
  simp_rw [term]
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun h : ZMod p => h ≠ 0) = univ.erase 0 := by ext h; simp
  rw [hf]
  rw [mul_zero, AddChar.map_zero_eq_one] at he
  linear_combination he

/-- The precise version with a single analytic input. The dual form can vanish
away from the origin in split characteristic, giving the exact degenerate sum −1. -/
theorem coeff_bound (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hp2 : p ≠ 2)
    (weil : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      ‖∑ h : ZMod p, if h=0 then 0 else ZMod.stdAddChar (a*h+b*h⁻¹)‖ ≤ 2*Real.sqrt p)
    {z : ZMod p} (hz : z ≠ 0) {u : ZMod p × ZMod p} (hu : u ≠ 0) :
    ‖coeff z u‖ ≤ 2*Real.sqrt p := by
  rw [coeff_exact h2 h3 hp2 z hu, norm_mul]
  have hn : ‖((quadraticChar (ZMod p) (-3 : ZMod p) : ℤ) : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr h3) with e | e <;> simp [e]
  rw [hn, one_mul]
  by_cases hd : -dual u = 0
  · rw [hd, degenerate_kloosterman (neg_ne_zero.mpr hz)]
    simp only [norm_neg, norm_one]
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
    have hs : 1 ≤ Real.sqrt p := (Real.one_le_sqrt).2 hp
    linarith
  · exact weil _ _ (neg_ne_zero.mpr hz) hd

/-- Prime-field interface with only the characteristic and the genuine Weil bound as hypotheses. -/
theorem spectrum_bound (hp : 3 < p)
    (weil : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      ‖∑ h : ZMod p, if h=0 then 0 else ZMod.stdAddChar (a*h+b*h⁻¹)‖ ≤ 2*Real.sqrt p)
    {z : ZMod p} (hz : z ≠ 0) {u : ZMod p × ZMod p} (hu : u ≠ 0) :
    ‖∑ w ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun w => w.1^2+w.1*w.2+w.2^2=z),
        ZMod.stdAddChar (u.1*w.1+u.2*w.2)‖ ≤ 2*Real.sqrt p := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) hp ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  exact coeff_bound h2 h3 (by omega) weil hz hu

end A356976Spectrum
end


section
namespace A356976Spectrum

/-- Every nonzero Fourier coefficient of a nonzero Eisenstein-norm conic is at
most twice the square root of the prime characteristic. -/
theorem spectrum_bound_unconditional {p : ℕ} [Fact p.Prime] (hp : 3<p)
    {z : ZMod p} (hz : z ≠ 0) {u : ZMod p × ZMod p} (hu : u ≠ 0) :
    ‖∑ w ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun w => w.1^2+w.1*w.2+w.2^2=z), ZMod.stdAddChar (u.1*w.1+u.2*w.2)‖ ≤ 2*Real.sqrt p :=
  spectrum_bound hp (fun _ _ ha hb => A356976Analytic.kloosterman_prime ha hb) hz hu

end A356976Spectrum
end


section
/-! A Fourier incidence bound for differences of a finite planar box. -/
namespace CubicMixing

open Finset
open scoped ComplexConjugate

abbrev Plane (p : ℕ) := ZMod p × ZMod p
variable {p : ℕ} [NeZero p]
noncomputable section

def phase (ξ x : Plane p) : ℂ := ZMod.stdAddChar (ξ.1*x.1+ξ.2*x.2)
def spectrum (C : Finset (Plane p)) (ξ : Plane p) : ℂ := ∑ x ∈ C, phase ξ x
def mass (A : Finset (Plane p)) (ξ : Plane p) : ℝ := ‖∑ x ∈ A, phase ξ x‖^2
def hits (A : Finset (Plane p)) (w : Plane p) : ℕ :=
  ∑ a ∈ A, if a-w ∈ A then 1 else 0

private theorem phase_add (ξ x y : Plane p) : phase ξ (x+y)=phase ξ x*phase ξ y := by
  unfold phase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  change _ * (x.1+y.1) + _ * (x.2+y.2) = _
  ring

private theorem phase_neg (ξ x : Plane p) : phase ξ (-x)=conj (phase ξ x) := by
  have h : ξ.1*(-x).1+ξ.2*(-x).2 = -(ξ.1*x.1+ξ.2*x.2) := by
    change ξ.1*(-x.1)+ξ.2*(-x.2)=_;ring
  unfold phase
  rw [h,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

private theorem phase_neg_left (ξ x : Plane p) : phase (-ξ) x = phase ξ (-x) := by
  unfold phase
  congr 1
  change (-ξ.1)*x.1+(-ξ.2)*x.2=ξ.1*(-x.1)+ξ.2*(-x.2)
  ring

private theorem phase_sub (ξ x y : Plane p) : phase ξ (x-y)=phase ξ x*conj (phase ξ y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

private theorem ortho1 (x : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (t*x) = if x=0 then (p:ℂ) else 0 := by
  by_cases h : x=0
  · simp [h]
  · rw [if_neg h];simp_rw [mul_comm _ x]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem orthogonal (w : Plane p) :
    ∑ ξ : Plane p, phase ξ w = if w=0 then (p:ℂ)^2 else 0 := by
  rcases w with ⟨x,y⟩
  rw [Fintype.sum_prod_type]
  simp only [phase, AddChar.map_add_eq_mul]
  simp_rw [← Finset.mul_sum, ortho1, ← Finset.sum_mul, ortho1]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,Prod.ext_iff,pow_two]

theorem expand_mass (A : Finset (Plane p)) (ξ : Plane p) :
    (mass A ξ : ℂ) = ∑ a ∈ A, ∑ b ∈ A, phase ξ (a-b) := by
  rw [mass,Complex.ofReal_pow,← Complex.mul_conj',map_sum]
  simp only [Finset.sum_mul,Finset.mul_sum,phase_sub]
  exact Finset.sum_comm

omit [NeZero p] in
private theorem hit_iff (a b w : Plane p) : a-b-w=0 ↔ b=a-w := by
  rw [sub_eq_zero,sub_eq_iff_eq_add,eq_sub_iff_add_eq]
  constructor <;> intro h <;> simpa [add_comm] using h.symm

theorem invert_mass (A : Finset (Plane p)) (w : Plane p) :
    ∑ ξ : Plane p, (mass A ξ : ℂ)*phase (-ξ) w = (p:ℂ)^2*(hits A w : ℂ) := by
  calc
    _ = ∑ ξ : Plane p, ∑ a ∈ A, ∑ b ∈ A, phase ξ (a-b-w) := by
      apply Finset.sum_congr rfl; intro ξ _
      rw [expand_mass,phase_neg_left]
      simp only [Finset.sum_mul,sub_eq_add_neg,phase_add]
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ ξ : Plane p, phase ξ (a-b-w) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [orthogonal,hit_iff]
      unfold hits
      push_cast
      simp
      rw [← Finset.sum_filter]
      simp [mul_comm]

theorem parseval_box (A : Finset (Plane p)) :
    ∑ ξ : Plane p, mass A ξ = (p:ℝ)^2*A.card := by
  have h := invert_mass A 0
  simp [phase,hits] at h
  exact_mod_cast h

theorem incidence_fourier (A C : Finset (Plane p)) :
    ∑ ξ : Plane p, (mass A ξ : ℂ)*spectrum C (-ξ) = (p:ℂ)^2*∑ w ∈ C, (hits A w : ℂ) := by
  simp_rw [spectrum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  exact invert_mass A w

theorem spectral_mixing (A C : Finset (Plane p)) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ ξ : Plane p, ξ ≠ 0 → ‖spectrum C ξ‖ ≤ M) :
    (C.card:ℝ)*(A.card:ℝ)^2 - M*((p:ℝ)^2*(A.card:ℝ)) ≤
      (p:ℝ)^2*∑ w ∈ C, (hits A w : ℝ) := by
  have hmass : mass A (0 : Plane p) = (A.card:ℝ)^2 := by simp [mass,phase]
  have hspec : spectrum C (0 : Plane p) = (C.card:ℂ) := by simp [spectrum,phase]
  have hpoint (ξ : Plane p) :
      -M*mass A ξ + (if ξ=0 then (C.card:ℝ)*(A.card:ℝ)^2 else 0) ≤
      mass A ξ * (spectrum C (-ξ)).re := by
    have hnon : 0 ≤ mass A ξ := sq_nonneg _
    by_cases heq : ξ=0
    · subst ξ
      simp only [if_true,neg_zero,hspec,Complex.natCast_re,hmass]
      nlinarith [mul_nonneg hM hnon]
    · rw [if_neg heq,add_zero]
      have h1 := hs (-ξ) (neg_ne_zero.mpr heq)
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (spectrum C (-ξ)))).1
      have h3 : -M ≤ (spectrum C (-ξ)).re := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_right h3 hnon
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun ξ _ => hpoint ξ)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,parseval_box,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at total
  have hidentity := congrArg Complex.re (incidence_fourier A C)
  have hid : ∑ ξ : Plane p, mass A ξ * (spectrum C (-ξ)).re =
      (p:ℝ)^2*∑ w ∈ C, (hits A w : ℝ) := by
    simpa [Complex.mul_re,Complex.re_sum,pow_two] using hidentity
  rw [hid] at total
  linarith



end
end CubicMixing
end


section
namespace CubicMixing
open Finset
variable {p : ℕ} [NeZero p]
noncomputable section

theorem exists_good_difference (A C E : Finset (Plane p)) (M : ℝ)
    (hM : 0≤M) (hs : ∀ ξ : Plane p, ξ≠0 → ‖spectrum C ξ‖≤M)
    (hA : 0<(A.card:ℝ))
    (hsize : (M+E.card)*(p:ℝ)^2 < (C.card:ℝ)*A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a-b ∈ C ∧ a-b ∉ E := by
  classical
  by_contra! bad
  have each (w : Plane p) (hw : w∈C) :
      (hits A w : ℝ) ≤ if w∈E then (A.card:ℝ) else 0 := by
    by_cases he : w∈E
    · rw [if_pos he]
      have bound : hits A w ≤ A.card := by
        calc
          _ ≤ ∑ _a ∈ A, (1:ℕ) := Finset.sum_le_sum (by intro a _; split <;> omega)
          _ = _ := by simp
      exact_mod_cast bound
    · rw [if_neg he]
      have vanish : hits A w=0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply if_neg
        intro hab
        have hdiff : a-(a-w)=w := by abel
        exact he (hdiff ▸ bad a ha (a-w) hab (hdiff.symm ▸ hw))
      simp [vanish]
  have hsum := Finset.sum_le_sum each
  rw [← Finset.sum_filter] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hsub : C.filter (fun w => w∈E) ⊆ E := fun w hw => (Finset.mem_filter.mp hw).2
  have hcap : ∑ w ∈ C, (hits A w:ℝ) ≤ (E.card:ℝ)*A.card := by
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hA))
    exact_mod_cast Finset.card_le_card hsub
  have h1 := spectral_mixing A C M hM hs
  have h2 := mul_le_mul_of_nonneg_left hcap (sq_nonneg (p:ℝ))
  have h3 := mul_lt_mul_of_pos_right hsize hA
  nlinarith only [h1,h2,h3]
end
end CubicMixing
end


section
namespace CubicMixing
/-- A nondegenerate signed point on the Eisenstein conic supplies distinct positive coordinates
within the same bound by permuting the zero-sum triple and, if needed, changing both signs. -/
theorem signed_to_positive {x y B : ℤ} (hx : -B ≤ x ∧ x ≤ B) (hy : -B ≤ y ∧ y ≤ B)
    (hx0 : x≠0) (hy0 : y≠0) (hxy : x+y≠0) (hne : x≠y)
    (h2x : 2*x+y≠0) (h2y : x+2*y≠0) :
    ∃ u v : ℤ, 0<u ∧ u≤B ∧ 0<v ∧ v≤B ∧ u≠v ∧
      u^2+u*v+v^2=x^2+x*y+y^2 := by
  by_cases hxp : 0<x <;> by_cases hyp : 0<y
  · exact ⟨x,y,hxp,hx.2,hyp,hy.2,hne,rfl⟩
  · by_cases hs : 0<x+y
    · exact ⟨-y,x+y,by omega,by omega,by omega,by omega,by omega,by ring⟩
    · exact ⟨x,-(x+y),by omega,by omega,by omega,by omega,by omega,by ring⟩
  · by_cases hs : 0<x+y
    · exact ⟨-x,x+y,by omega,by omega,by omega,by omega,by omega,by ring⟩
    · exact ⟨y,-(x+y),by omega,by omega,by omega,by omega,by omega,by ring⟩
  · exact ⟨-x,-y,by omega,by omega,by omega,by omega,by omega,by ring⟩
end CubicMixing
end


section
namespace CubicMixing
open Finset

section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
noncomputable def scaledRoots (d z : K) : Finset K :=
  Finset.univ.filter (fun t => d*t^2=z)

private theorem card_roots_two {d z : K} (hd : d≠0) : (scaledRoots d z).card ≤ 2 := by
  classical
  by_cases ex : (scaledRoots d z).Nonempty
  · obtain ⟨a,ha⟩ := ex
    have incl : scaledRoots d z ⊆ {a,-a} := by
      intro b hb
      have eq : d*b^2=d*a^2 := (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm
      simpa only [mem_insert,mem_singleton] using
        sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hd eq)
    exact (card_le_card incl).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp ex]

noncomputable def degenerate (z : K) : Finset (K×K) :=
  ((((scaledRoots 1 z).image (fun t => (0,t))) ∪
      ((scaledRoots 1 z).image (fun t => (t,0)))) ∪
      ((scaledRoots 1 z).image (fun t => (t,-t)))) ∪
  ((((scaledRoots 3 z).image (fun t => (t,t))) ∪
      ((scaledRoots 3 z).image (fun t => (t,-2*t)))) ∪
      ((scaledRoots 3 z).image (fun t => (-2*t,t))))

theorem card_degenerate_le {z : K} (h3 : (3:K)≠0) : (degenerate z).card ≤ 12 := by
  classical
  have h1 := card_roots_two (z:=z) (one_ne_zero : (1:K)≠0)
  have h3r := card_roots_two (z:=z) h3
  unfold degenerate
  calc
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) (card_union_le ..)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (card_union_le ..) (card_image_le ..))
                             (Nat.add_le_add (card_union_le ..) (card_image_le ..))
    _ ≤ _ := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (card_image_le ..) (card_image_le ..)) (le_refl _))
      (Nat.add_le_add (Nat.add_le_add (card_image_le ..) (card_image_le ..)) (le_refl _))
    _ ≤ _ := by omega

theorem good_coords {x y z : K} (hq : x^2+x*y+y^2=z) (hn : (x,y)∉degenerate z) :
    x≠0 ∧ y≠0 ∧ x+y≠0 ∧ x≠y ∧ 2*x+y≠0 ∧ x+2*y≠0 := by
  classical
  have root1 (t : K) (h : t^2=z) : t∈scaledRoots 1 z := by simp [scaledRoots,h]
  have root3 (t : K) (h : 3*t^2=z) : t∈scaledRoots 3 z := by simp [scaledRoots,h]
  simp only [degenerate,mem_union] at hn
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact hn (Or.inl (Or.inl (Or.inl (mem_image.mpr ⟨y,root1 y (by simpa using hq),rfl⟩))))
  · rintro rfl
    exact hn (Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨x,root1 x (by simpa using hq),rfl⟩))))
  · intro h
    have e : y= -x := by linear_combination h
    subst y
    exact hn (Or.inl (Or.inr (mem_image.mpr ⟨x,root1 x (by linear_combination hq),rfl⟩)))
  · rintro rfl
    exact hn (Or.inr (Or.inl (Or.inl (mem_image.mpr ⟨x,root3 x (by linear_combination hq),rfl⟩))))
  · intro h
    have e : y= -2*x := by linear_combination h
    subst y
    exact hn (Or.inr (Or.inl (Or.inr (mem_image.mpr ⟨x,root3 x (by linear_combination hq),rfl⟩))))
  · intro h
    have e : x= -2*y := by linear_combination h
    subst x
    exact hn (Or.inr (Or.inr (mem_image.mpr ⟨y,root3 y (by linear_combination hq),rfl⟩)))
end
end CubicMixing
end


section
namespace CubicMixing
open Finset A356976Projection
noncomputable section
private def level {p : ℕ} [Fact p.Prime] (z : ZMod p) : Finset (Plane p) :=
  univ.filter fun v => v.1^2+v.1*v.2+v.2^2=z

private theorem good_box_to_positive {p B : ℕ} [Fact p.Prime] {z : ZMod p}
    {a b : Plane p} (ha : a∈residueBox p B) (hb : b∈residueBox p B)
    (hC : a-b∈level z) (hE : a-b∉degenerate z) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u≠v ∧ u≤B ∧ v≤B ∧
      (u:ZMod p)^2+u*v+(v:ZMod p)^2=z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  simp only [indexBox,mem_product,mem_range] at hi hj
  let x : ℤ := (i.1:ℤ)-j.1
  let y : ℤ := (i.2:ℤ)-j.2
  have ex : (x:ZMod p)=(residuePair p i-residuePair p j).1 := by simp [x,residuePair]
  have ey : (y:ZMod p)=(residuePair p i-residuePair p j).2 := by simp [y,residuePair]
  have heq : (x:ZMod p)^2+(x:ZMod p)*y+(y:ZMod p)^2=z := by
    rw [ex,ey];exact (mem_filter.mp hC).2
  have hh : ((x:ZMod p),(y:ZMod p))∉degenerate z := by rw [ex,ey];exact hE
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := good_coords heq hh
  have nonzero (t : ℤ) (h : (t:ZMod p)≠0) : t≠0 := by rintro rfl;exact h (by simp)
  have xne : x≠y := by rintro e;exact h4 (congrArg (fun k : ℤ => (k:ZMod p)) e)
  obtain ⟨u,v,up,ub,vp,vb,uv,uq⟩ := signed_to_positive (x:=x) (y:=y) (B:=(B:ℤ))
    (by dsimp [x]; omega) (by dsimp [y]; omega)
    (nonzero x h1) (nonzero y h2) (nonzero _ (by simpa using h3)) xne
    (nonzero _ (by simpa using h5)) (nonzero _ (by simpa using h6))
  have eu : (u.toNat:ℤ)=u := Int.toNat_of_nonneg (by omega)
  have ev : (v.toNat:ℤ)=v := Int.toNat_of_nonneg (by omega)
  refine ⟨u.toNat,v.toNat,by omega,by omega,by omega,by omega,by omega,?_⟩
  have uq' := congrArg (fun k : ℤ => (k:ZMod p)) uq
  push_cast at uq'
  have ecu : (u.toNat:ZMod p) = (u:ZMod p) := by exact_mod_cast congrArg (fun k:ℤ => (k:ZMod p)) eu
  have ecv : (v.toNat:ZMod p) = (v:ZMod p) := by exact_mod_cast congrArg (fun k:ℤ => (k:ZMod p)) ev
  rw [ecu,ecv,uq',heq]

/-- The positive, off-diagonal box of side floor(p/9) meets every nonzero norm level
for all primes greater than 30000. -/
theorem large_prime_positive_box {p : ℕ} [Fact p.Prime] (hp : 30000<p)
    {z : ZMod p} (hz : z≠0) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u≠v ∧ 9*u≤p ∧ 9*v≤p ∧
      (u:ZMod p)^2+u*v+(v:ZMod p)^2=z := by
  let A := residueBox p (p/9)
  let C := level z
  let E := degenerate z
  let M := 2*Real.sqrt p
  have h2 : (2:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2)
    (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h3 : (3:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<3)
    (by omega : 3<p)) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have count := conic_count odd h2 h3 hz
  rw [Fintype.card_subtype, ZMod.card] at count
  change (C.card:ℤ)=(p:ℤ)-quadraticChar (ZMod p) (-3) at count
  have chars := quadraticChar_dichotomy (neg_ne_zero.mpr h3)
  have countN : p≤C.card+1 := by rcases chars with h|h <;> rw [h] at count <;> omega
  have countR : (p:ℝ)-1≤C.card := by exact_mod_cast (show (p:ℤ)-1≤C.card by omega)
  have err : (E.card:ℝ)≤12 := by exact_mod_cast card_degenerate_le (z:=z) h3
  have sz : A.card=(p/9+1)^2 := card_residueBox (by omega)
  have asize : 0<(A.card:ℝ) := by rw [sz];positivity
  have pbox : (p:ℝ)^2 ≤ 81*A.card := by
    have tt : p<9*(p/9+1) := by omega
    have ss := Nat.pow_lt_pow_left tt (by decide : (2:ℕ)≠0)
    rw [sz];exact_mod_cast (show p^2≤81*(p/9+1)^2 by nlinarith only [ss])
  have rt := Real.sq_sqrt (show 0≤(p:ℝ) by positivity)
  have rt0 := Real.sqrt_nonneg (p:ℝ)
  have ph : (30000:ℝ)<p := by exact_mod_cast hp
  have lo : 173 < Real.sqrt p := by
    by_contra! h
    nlinarith only [mul_self_le_mul_self rt0 h,rt,ph]
  have coeff : 81*(M+12)<(p:ℝ)-1 := by
    dsimp [M]
    nlinarith only [sq_nonneg (Real.sqrt (p:ℝ)-173),rt,lo]
  have hM : 0≤M := by dsimp [M];positivity
  have hsize : (M+E.card)*(p:ℝ)^2 < (C.card:ℝ)*A.card := by
    calc
      _ ≤ (M+12)*(p:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (M+12)*(81*(A.card:ℝ)) := mul_le_mul_of_nonneg_left pbox (by linarith)
      _ = (81*(M+12))*(A.card:ℝ) := by ring
      _ < ((p:ℝ)-1)*A.card := mul_lt_mul_of_pos_right coeff asize
      _ ≤ _ := mul_le_mul_of_nonneg_right countR asize.le
  have hs (ξ : Plane p) (hξ : ξ≠0) : ‖spectrum C ξ‖≤M :=
    A356976Spectrum.spectrum_bound_unconditional (by omega) hz hξ
  obtain ⟨a,ha,b,hb,cc,ee⟩ := exists_good_difference A C E M hM hs asize hsize
  obtain ⟨u,v,up,vp,hn,ub,vb,hq⟩ := good_box_to_positive ha hb cc ee
  exact ⟨u,v,up,vp,hn,by omega,by omega,hq⟩
end
end CubicMixing
end


section
namespace CubicMixing

/-- Convert a positive conic representative for each nonzero residue to a collision for
the cubic at a prime component with any coprime cofactor. -/
theorem collision_of_positive_box {p c n : ℕ} [Fact p.Prime] (hp : 3<p) (hcop : ¬p∣c)
    (hm : c*p<9*n)
    (boxes : ∀ z:ZMod p, z≠0 → ∃ u v : ℕ, 0<u ∧ 0<v ∧ u≠v ∧
      9*u≤p ∧ 9*v≤p ∧ (u:ZMod p)^2+u*v+(v:ZMod p)^2=z) :
    ∃ a b : ℕ, 1≤a ∧ a<b ∧ b≤n ∧
      (a^3+3*a)%(c*p)=(b^3+3*b)%(c*p) := by
  have hc : (c:ZMod p)≠0 := fun h => hcop ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h3 : (3:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) hp)
    ((ZMod.natCast_eq_zero_iff 3 p).1 h)
  let z := (-3 : ZMod p)/(c:ZMod p)^2
  have hz : z≠0 := div_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hc)
  obtain ⟨u,v,hu,hv,hn,ub,vb,eq⟩ := boxes z hz
  have div : p ∣ c^2*(u^2+u*v+v^2)+3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [eq];unfold z;field_simp
    ring
  exact A356976Projection.scaled_collision (Nat.pos_of_ne_zero (fun h => hcop (h ▸ dvd_zero p)))
    hu hv hn ub vb div hm

theorem very_large_prime_collision {p c n : ℕ} [Fact p.Prime] (hp : 30000<p)
    (hcop : ¬p∣c) (hm : c*p<9*n) :
    ∃ a b : ℕ, 1≤a ∧ a<b ∧ b≤n ∧
      (a^3+3*a)%(c*p)=(b^3+3*b)%(c*p) :=
  collision_of_positive_box (by omega) hcop hm (fun _ hz => large_prime_positive_box hp hz)
end CubicMixing
end


section
/-!
The power-of-three valuation, membership characterization, and least-power bound below
are due to @alecdibble in Left to Solve reduction oeis-a356976.R1, PR #112409.
These selected lemmas are reused under the repository's Apache License 2.0.
Source: https://github.com/lefttosolve2/open-math-agents/pull/112409
The endpoint equivalence and the assembly of the small- and large-modulus branches
are additions for the present formalization.
-/

namespace A356976Assembly

private theorem threeDvdSquarePlusOne (x : ℕ) : ¬ 3 ∣ x ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases hx : x % 3 <;> decide

private theorem congruent_power (j x d : ℕ) :
    (x ^ 3 + 3 * x) ≡ ((x + d) ^ 3 + 3 * (x + d)) [MOD 3 ^ (j + 2)] ↔ 3 ^ (j + 1) ∣ d := by
  have hdif : ((x + d) ^ 3 + 3 * (x + d)) = (x ^ 3 + 3 * x) + d * (3*x^2 + 3*x*d + d^2 + 3) := by
    ring
  have hle : (x ^ 3 + 3 * x) ≤ ((x + d) ^ 3 + 3 * (x + d)) := by rw [hdif]; exact Nat.le_add_right _ _
  rw [Nat.modEq_iff_dvd' hle, hdif, Nat.add_sub_cancel_left]
  have hp : Nat.Prime 3 := Nat.prime_three
  by_cases hd : 3 ∣ d
  · obtain ⟨r, hr⟩ := hd
    have hid : 3*x^2 + 3*x*d + d^2 + 3 = 3*(x^2 + 3*x*r + 3*r^2 + 1) := by
      rw [hr]
      ring
    have hcop : Nat.Coprime (3 ^ (j + 1)) (x^2 + 3*x*r + 3*r^2 + 1) := by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro hh
      apply threeDvdSquarePlusOne x
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hh
      simp [Nat.add_mod, Nat.mul_mod] at hmod ⊢
      omega
    rw [hid, pow_succ]
    rw [show d * (3 * (x^2 + 3*x*r + 3*r^2 + 1)) =
      (d * (x^2 + 3*x*r + 3*r^2 + 1)) * 3 by ring]
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).trans
      ⟨hcop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  · have hleft : ¬ 3 ^ (j+2) ∣ d * (3*x^2 + 3*x*d + d^2 + 3) := by
      intro hh
      have hh' := hp.dvd_mul.mp ((dvd_pow_self 3 (by omega : j+2 ≠ 0)).trans hh)
      rcases hh' with hh' | hh'
      · exact hd hh'
      · apply hd
        have hmod := Nat.dvd_iff_mod_eq_zero.mp hh'
        rw [Nat.dvd_iff_mod_eq_zero]
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hmod
        have hx := Nat.mod_lt d (by decide : 0 < 3)
        interval_cases h : d % 3 <;> simp_all
    have hright : ¬ 3 ^ (j+1) ∣ d :=
      fun hh => hd <| (dvd_pow_self 3 (by omega : j+1 ≠ 0)).trans hh
    simp [hleft, hright]

private theorem power_mem_iff {n : ℕ} (hn : 15 ≤ n) (j : ℕ) :
    3 ^ j ∈ OMA.S_oeis_a356976.S n ↔ 3 * n ≤ 3 ^ j := by
  rcases j with _ | _ | j
  · constructor
    · rintro ⟨_, hi⟩
      have h := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 2 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show (1 ^ 3 + 3 * 1) % 3 ^ 0 = (2 ^ 3 + 3 * 2) % 3 ^ 0 by decide)
      contradiction
    · norm_num
      omega
  · constructor
    · rintro ⟨_, hi⟩
      have h := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 4 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show (1 ^ 3 + 3 * 1) % 3 ^ 1 = (4 ^ 3 + 3 * 4) % 3 ^ 1 by decide)
      contradiction
    · norm_num
      omega
  · change 3 ^ (j+2) ∈ OMA.S_oeis_a356976.S n ↔ 3 * n ≤ 3 ^ (j+2)
    have hpos : 0 < 3 ^ (j+1) := pow_pos (by decide) _
    have hpow : 3 ^ (j+2) = 3 * 3 ^ (j+1) := by rw [pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_le_mul_left_iff (by decide : 0 < 3), ← hpow]
    constructor
    · rintro ⟨_, hi⟩
      by_contra! h
      have hEq := hi (show 1 ∈ Set.Icc 1 n from ⟨by decide, by omega⟩)
        (show 1 + 3^(j+1) ∈ Set.Icc 1 n from ⟨by omega, by omega⟩)
        ((congruent_power j 1 (3 ^ (j+1))).mpr (dvd_refl _))
      omega
    · intro h
      refine ⟨pow_pos (by decide) _, ?_⟩
      intro x hx y hy he
      wlog hxy : x ≤ y generalizing x y
      · exact (this hy hx he.symm (by omega)).symm
      have hd : 3^(j+1) ∣ y-x := (congruent_power j x (y-x)).mp (by simpa only [Nat.add_sub_of_le hxy, Nat.ModEq] using he)
      have hx1 := hx.1
      have hyn := hy.2
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < y-x) hd
      omega

private theorem exists_least_power (n : ℕ) : ∃ q, IsLeast {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} q := by
  have hex : ∃ q, q ∈ {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧ 3 * n ≤ q} := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (3*n) (by decide : 1 < (3 : ℕ))
    exact ⟨3^j, ⟨j, rfl⟩, hj.le⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hq => Nat.find_min' hex hq⟩

private theorem least_power_lt {n q : ℕ} (hn : 0 < n)
    (hq : IsLeast {q : ℕ | (∃ j : ℕ, q = 3^j) ∧ 3*n ≤ q} q) :
    q < 9*n := by
  obtain ⟨⟨j, rfl⟩, hqn⟩ := hq.1
  rcases j with _ | j
  · norm_num at hqn
    omega
  · have hlt : 3^j < 3*n := by
      by_contra! h
      have hle := hq.2 ⟨⟨j, rfl⟩, h⟩
      have hpos : 0 < (3:ℕ)^j := pow_pos (by decide) _
      rw [pow_succ] at hle
      omega
    rw [pow_succ]
    omega

/-- The largest power of three at most the competing modulus determines the smallest n to test. -/
def endpoint (m : ℕ) : ℕ := max 15 (3 ^ Nat.log 3 m / 3 + 1)

abbrev LeastPower (n q : ℕ) : Prop :=
  IsLeast {q : ℕ | (∃ j : ℕ, q = 3^j) ∧ 3*n ≤ q} q

abbrev Collision (m n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧ (x^3+3*x)%m = (y^3+3*y)%m

theorem official_of_smaller_collisions
    (cert : ∀ n q m : ℕ, 15 ≤ n → LeastPower n q → 0 < m → m < q →
      (¬ ∃ j : ℕ, m = 3^j) → Collision m n) :
    type_of% @OMA.S_oeis_a356976.main := by
  intro n m hn hm
  obtain ⟨q,hq⟩ := exists_least_power n
  obtain ⟨⟨j,hj⟩,bound⟩ := hq.1
  have qmem : q ∈ OMA.S_oeis_a356976.S n := by
    rw [hj]
    exact (power_mem_iff hn j).2 (hj ▸ bound)
  have mq := hm.2 qmem
  have qm : q ≤ m := by
    by_contra! hlt
    have nonpow : ¬∃ k : ℕ, m=3^k := by
      rintro ⟨k,rfl⟩
      exact hlt.not_ge (hq.2 ⟨⟨k,rfl⟩,(power_mem_iff hn k).1 hm.1⟩)
    obtain ⟨x,y,pos,xy,yn,eq⟩ := cert n q m hn hq hm.1.1 hlt nonpow
    exact xy.ne (hm.1.2 ⟨pos,by omega⟩ ⟨by omega,yn⟩ eq)
  exact le_antisymm mq qm ▸ hq

/-- Every positive non-power modulus below q satisfies both bounds needed by the
component and endpoint collision constructions. This interface has no finite cutoff. -/
theorem official_of_all_moduli
    (cert : ∀ n q m : ℕ, 15 ≤ n → LeastPower n q → 0 < m → m < q → m < 9*n →
      (¬ ∃ j : ℕ, m = 3^j) → Collision m n) :
    type_of% @OMA.S_oeis_a356976.main := by
  apply official_of_smaller_collisions
  intro n q m hn hq pos mq nonpow
  exact cert n q m hn hq pos mq (mq.trans (least_power_lt (by omega) hq)) nonpow

end A356976Assembly
end


section
namespace A356976Final

/-- Once the explicitly bounded prime interval has its short norm representatives, every
positive competing modulus below the prescribed power of three has an actual cubic collision. -/
theorem root_of_medium_box
    (medium : ∀ (p : ℕ) [Fact p.Prime], 1301≤p → p<30001 →
      ∀ z : ZMod p, z≠0 → ∃ u v : ℕ, 0<u ∧ u<v ∧ v≤p/9 ∧
        (u:ZMod p)^2+(u:ZMod p)*v+(v:ZMod p)^2=z) :
    type_of% @OMA.S_oeis_a356976.main := by
  apply A356976Assembly.official_of_all_moduli
  intro n q m hn hq hm smaller nine _
  apply CubicFactorClassification.reduce_to_large_prime_power hm hn hq smaller
  intro p e c prime nonthree ep component _ cop factor
  subst m
  haveI : Fact p.Prime := ⟨prime⟩
  have pd : p ∣ p^e := dvd_pow_self _ (by omega)
  have cp : c.Coprime p := cop.coprime_dvd_right pd
  have pc : ¬p∣c := prime.coprime_iff_not_dvd.mp cp.symm
  by_cases one : e=1
  · subst e
    simp only [pow_one] at component nine ⊢
    by_cases large : 30000<p
    · exact CubicMixing.very_large_prime_collision large pc nine
    · apply CubicMixing.collision_of_positive_box (by omega) pc nine
      intro z hz
      obtain ⟨u,v,hu,hv,hb,eq⟩ := medium p (by omega) (by omega) z hz
      exact ⟨u,v,hu,by omega,hv.ne,by omega,by omega,eq⟩
  · exact A356976Projection.repeated_large_component_collision prime nonthree (by omega) cp component nine

end A356976Final
end


theorem OMA.solution : type_of% @OMA.S_oeis_a356976.main :=
  A356976Final.root_of_medium_box (fun _ _ hl hh z hz => A356976Medium.medium_box hl hh z hz)
