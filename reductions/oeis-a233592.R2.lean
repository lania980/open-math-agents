import OMAStatements.S_oeis_a233592

/-!
A233592: terminal-digit exclusions of square factors 9 and 25.
Credit: @lania980, reusing the checked lemmas of @Mapika from PR #124488.
Statement registered by Sudharsan Rajendiran (#87575), conjecture by Stanislav Sykora.
The Sykora and SykoraTerminal sections are reproduced from the prior reduction
(git blob c08c48767f6f083f86590b639e2bff659b00a181).
The two positive-density exclusions are in BlazysTerminal; the residual statements
are an odd-tail exclusion and an even-tail integer-square criterion.
-/

namespace Sykora
open OMA.S_oeis_a233592

theorem nonsquare {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    ¬ IsSquare (m^2+d) := by
  rintro ⟨j, hj⟩
  by_cases h : j ≤ m
  · nlinarith [Nat.mul_self_le_mul_self h]
  · have := Nat.mul_self_le_mul_self (show m+1 ≤ j by omega)
    nlinarith

theorem first_digit {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    b (m^2+d) 0 = m := by
  apply Int.floor_eq_iff.mpr
  change (m:ℝ) ≤ Real.sqrt ↑(m^2+d) ∧ Real.sqrt ↑(m^2+d) < m+1
  have H := Real.sq_sqrt (show 0 ≤ ((m^2+d:ℕ):ℝ) by positivity)
  have H' := Real.sqrt_nonneg ((m^2+d:ℕ):ℝ)
  push_cast at H H' ⊢
  have D : (d:ℝ) ≤ 2*m := by exact_mod_cast hle
  constructor <;> nlinarith [show (0:ℝ) < d by exact_mod_cast hd, sq_nonneg (Real.sqrt ((m:ℝ)^2+d) - m)]

theorem orbit {k : ℕ} (hk : 1≤k) (hns : ¬IsSquare k) (i : ℕ) :
    Irrational (r k i) ∧ 1 ≤ r k i := by
  induction i with
  | zero =>
    exact ⟨irrational_sqrt_natCast_iff.mpr hns, (Real.one_le_sqrt.mpr (by exact_mod_cast hk))⟩
  | succ i ih =>
    let a : ℤ := ⌊r k i⌋
    have h1 : 1 ≤ a := Int.le_floor.mpr (by simpa using ih.2)
    have hpos : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
    have hne := ih.1.ne_int a
    have hdiff : 0 < r k i - a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
    have hu : r k i - a < 1 := by have h : r k i < (a:ℝ)+1 := Int.lt_floor_add_one _; linarith
    change Irrational ((a:ℝ)/(r k i-a)) ∧ 1≤(a:ℝ)/(r k i-a)
    refine ⟨?_,(le_div_iff₀ hdiff).mpr ?_⟩
    · simpa using ((ih.1.sub_intCast a).ratCast_div (q:=(a:ℚ)) (by exact_mod_cast (ne_of_gt (by omega : 0<a))))
    · have : (1:ℝ) ≤ a := by exact_mod_cast h1
      linarith

theorem explicit_two {m d j : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) (hj : d*j=2*m^2) :
    b (m^2+d) 0=m ∧ b (m^2+d) 1=j ∧
      (∀ i≥2, b (m^2+d) i=2*j) := by
  let k := m^2+d
  let z : ℝ := Real.sqrt k
  have hm : 0 < m := by omega
  have hJ : 0 < j := by
    by_contra! hn
    have hj0 : j=0 := by omega
    rw [hj0, mul_zero] at hj
    nlinarith
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hJ
  have z2 : z^2=(m:ℝ)^2+d := by simpa [z,k] using Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have h0 := first_digit hd hle
  have fm : (m:ℝ)<z := by have := Real.sqrt_nonneg (k:ℝ); dsimp [z] at *; nlinarith
  have hP : (d:ℝ)*j=2*(m:ℝ)^2 := by exact_mod_cast hj
  have r1 : r k 1 = (m:ℝ)/(z-m) := by change (↑(b k 0):ℝ)/(z-(b k 0))= _; rw [h0]; norm_cast
  have lin : (z+m)*(z-m)=(d:ℝ) := by nlinarith
  have r1' : r k 1=(j:ℝ)+m/(z+m) := by
    rw [r1]; field_simp [ne_of_gt (sub_pos.mpr fm),ne_of_gt (show 0 < z+m by linarith)]
    linear_combination -j*lin-hP
  have δ : 0<(m:ℝ)/(z+m) := by positivity
  have δ1 : (m:ℝ)/(z+m)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have first : b k 1=j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r1']; constructor <;> linarith
  have r2 : r k 2=(j:ℝ)*(z+m)/m := by
    change (↑(b k 1):ℝ)/(r k 1-(b k 1))=_
    rw [first,r1']; push_cast; rw [add_sub_cancel_left]; field_simp
  have r2' : r k 2=(2*j:ℕ)+2*m/(z+m) := by
    rw [r2]; push_cast
    field_simp [ne_of_gt hm', ne_of_gt (show 0 < z+m by linarith)]
    linear_combination j*z2+hP
  have H2 : b k 2=2*j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r2']; push_cast
    constructor
    · have : (0:ℝ) ≤ 2*m/(z+m) := by positivity
      linarith
    · have := (div_lt_one (show (0:ℝ)<z+m by linarith)).mpr (show 2*(m:ℝ)<z+m by linarith)
      linarith
  have fixed : r k 3=r k 2 := by
    change (↑(b k 2):ℝ)/(r k 2-(b k 2))= _
    calc
      _ = (2*(j:ℝ))/(2*m/(z+m)) := by rw [H2,r2'];push_cast;rw [add_sub_cancel_left]
      _ = j*(z+m)/m := by field_simp
      _ = r k 2 := r2.symm
  refine ⟨h0,first,fun i hi=>?_⟩
  have stay : ∀ t, r k (2+t)=r k 2 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      change (↑⌊r k (2+t)⌋:ℝ)/(r k (2+t)-⌊r k (2+t)⌋)=r k 2
      rw [ih]; exact fixed
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  change ⌊r k (2+t)⌋=_
  rw [stay]; exact H2

theorem periodic_fixed {k s : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i ≥ s, b k (i+p)=b k i) : r k (s+1)=r k s := by
  have hmon : Monotone (b k) := monotone_nat_of_le_succ (by
    intro i
    have h := orbit hk hs i
    have de : 0<r k i-(b k i) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (h.1.ne_int _).symm)
    have upper : r k i < (b k i)+1 := Int.lt_floor_add_one _
    have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (show 0≤b k i from Int.le_floor.mpr (by simpa using le_trans zero_le_one h.2))
    apply Int.le_floor.mpr
    change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
    exact (le_div_iff₀ de).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]))
  obtain ⟨p,hp,H⟩ := per
  have seq (j:ℕ) : b k (s+j*p)=b k s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
  have eq (j:ℕ) : b k (s+j)=b k s :=
    le_antisymm (calc b k (s+j) ≤ b k (s+j*p) := hmon (by nlinarith)
                      _ = b k s := seq j) (hmon (by omega))
  let z (j:ℕ) := r k (s+j)
  let A:ℝ := b k s
  have pos (i:ℕ) : 1 ≤ z i := (orbit hk hs _).2
  have bounds (j:ℕ) : A ≤ z j ∧ z j < A+1 := by
    have hh : (b k (s+j):ℝ)=A := by rw [eq]
    exact ⟨hh ▸ Int.floor_le (z j), hh ▸ Int.lt_floor_add_one (z j)⟩
  have step (j:ℕ) : z (j+1)*(z j-A)=A := by
    have gap : z j ≠ (b k (s+j):ℝ) := (orbit hk hs _).1.ne_int _
    rw [eq] at gap
    change ((b k (s+j):ℝ)/(r k (s+j)-(b k (s+j):ℝ)))*(z j-A)=A
    rw [eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr gap)
  let E (i:ℕ) := |z i-z (i+1)|
  have incre (j:ℕ) : 2*E j ≤ E (j+1) := by
    have h0:=step j
    have h1:=step (j+1)
    have rel : (z j-z (j+1))*(z (j+2)+1)= -(z (j+1)-z (j+2)) := by
      apply (mul_right_cancel₀ (ne_of_gt (show 0<z (j+1) by linarith [pos (j+1)])))
      linear_combination (z (j+2)+1)*h0 - (z (j+1)+1)*h1
    have q := congrArg abs rel
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤z (j+2)+1 by linarith [pos (j+2)])] at q
    change 2*|z j-z (j+1)| ≤ |z (j+1)-z (j+2)|
    rw [←q]
    nlinarith [mul_nonneg (abs_nonneg (z j-z (j+1))) (show 0≤z (j+2)-1 by linarith [pos (j+2)])]
  have nz : E 0=0 := by
    by_contra h0
    have h : 0<E 0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have low (j:ℕ) : ((j:ℝ)+1)*E 0 ≤ E j := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        nlinarith [incre j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.le]
    obtain ⟨j,hj⟩:=exists_nat_gt (1/E 0)
    have too := (div_lt_iff₀ h).mp hj
    have hi : E j < 1 := abs_lt.mpr ⟨by linarith [(bounds j).1,(bounds (j+1)).2],by linarith [(bounds j).2,(bounds (j+1)).1]⟩
    linarith [low j]
  exact (sub_eq_zero.mp (abs_eq_zero.mp nz)).symm


theorem fixed_quad {k i : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (P : ∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) :
    (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) 1 (-(b k i)) (-(b k i)) (r k i) := by
  have F := periodic_fixed hk hs P
  change (b k i:ℝ)/(r k i-(b k i:ℝ))=r k i at F
  have h := (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))).mp F
  dsimp only
  push_cast
  linarith only [h]

theorem digit_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) : 0 < b k i := by
  have hh : (1:ℤ) ≤ b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
  omega

theorem digit_mono {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) : Monotone (b k) := by
  apply monotone_nat_of_le_succ
  intro i
  have o := orbit hk hs i
  have de : 0<r k i-(b k i) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (o.1.ne_int _).symm)
  have up : r k i < (b k i)+1 := Int.lt_floor_add_one _
  have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (digit_pos hk hs i).le
  apply Int.le_floor.mpr
  change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
  apply (le_div_iff₀ de).mpr
  nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]

end Sykora

namespace SykoraTerminal
open OMA.S_oeis_a233592

private theorem discriminant {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    ∃ A B C J:ℤ, 0<A ∧ 0<C ∧
      (A:ℝ)*(r k i)^2=(B:ℝ)*r k i+C ∧ B^2+4*A*C=4*(k:ℤ)*J^2 :=by
  induction i with
  | zero=>
    exact ⟨1,0,k,1,by decide,by exact_mod_cast hk,by simp [r,Real.sq_sqrt (show 0≤(k:ℝ) by positivity)],by ring⟩
  | succ i ih=>
    obtain ⟨A,B,C,J,ap,cp,eqn,disc⟩:=ih
    let x:=r k i
    let w:=b k i
    change (A:ℝ)*x^2=(B:ℝ)*x+C at eqn
    have wr:0<w:=Sykora.digit_pos hk hs _
    have wp:0<(w:ℝ):=by exact_mod_cast wr
    have ar:0<(A:ℝ):=by exact_mod_cast ap
    have cr:0<(C:ℝ):=by exact_mod_cast cp
    have xp:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have lo:0<x-w:=sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) ((Sykora.orbit hk hs i).1.ne_int w).symm)
    have xb:0<(A:ℝ)*x-B:=by
      apply (mul_pos_iff_of_pos_left xp).mp
      nlinarith
    have aa:0<(B:ℝ)*w+C-A*w^2:=by
      nlinarith [mul_pos lo (show 0<(A:ℝ)*x-B+A*w by positivity)]
    refine ⟨B*w+C-A*w^2,w*(2*A*w-B),A*w^2,J*w,by exact_mod_cast aa,by positivity,?_,?_⟩
    · change ((B*w+C-A*w^2:ℤ):ℝ)*((w:ℝ)/(x-w))^2=
        ((w*(2*A*w-B):ℤ):ℝ)*((w:ℝ)/(x-w))+↑(A*w^2)
      push_cast
      field_simp [ne_of_gt lo]
      linear_combination -eqn
    · linear_combination w^2*disc

theorem terminal_field {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j) :
    k < (q+1)^2 ∧ IsSquare (k*q*(q+4)) :=by
  let x:=r k n
  have hmon:=Sykora.digit_mono hk hs (Nat.zero_le n)
  change b k 0 ≤ b k n at hmon
  rw [digit] at hmon
  have top:Real.sqrt (k:ℝ)<(q:ℝ)+1:=
    lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      have h:(↑(b k 0):ℝ)≤(q:ℝ):=by exact_mod_cast hmon
      change (↑(b k 0):ℝ)+1≤(q:ℝ)+1;linarith)
  constructor
  · have r0:=Real.sqrt_nonneg (k:ℝ)
    have kk:=Real.sq_sqrt (show 0≤(k:ℝ) by positivity)
    have eq:(k:ℝ)<((q:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((q:ℝ)+1)<Real.sqrt (k:ℝ)) top]
    exact_mod_cast eq
  obtain ⟨A,B,C,J,ap,_,ep,disc⟩:=discriminant hk hs n
  change (A:ℝ)*x^2=(B:ℝ)*x+C at ep
  have eqn:=Sykora.fixed_quad hk hs per
  dsimp only at eqn
  rw [digit] at eqn
  push_cast at eqn
  change 1*x^2+ -(q:ℝ)*x+ -(q:ℝ)=0 at eqn
  have e:(↑(B-A*(q:ℤ)):ℝ)*x+↑(C-A*(q:ℤ))=0:=by
    push_cast
    linear_combination A*eqn-ep
  have b0:B-A*(q:ℤ)=0:=by
    by_contra ne
    apply (Sykora.orbit hk hs n).1.ne_rat (-((C-A*(q:ℤ):ℤ):ℚ)/(B-A*(q:ℤ):ℤ))
    push_cast
    apply (eq_div_iff (by exact_mod_cast ne : (B:ℝ)-A*q≠0)).mpr
    push_cast at e;linarith
  have c0:C-A*(q:ℤ)=0:=by rw [b0] at e;simp only [Int.cast_zero,zero_mul,zero_add] at e;exact_mod_cast e
  rw [sub_eq_zero.mp b0,sub_eq_zero.mp c0] at disc
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(2*(k:ℚ)*J)/A,?_⟩
  have ar:(A:ℚ)≠0:=by exact_mod_cast ap.ne'
  have dr: ((A:ℚ)*q)^2+4*A*(A*q)=4*(k:ℚ)*J^2:=by exact_mod_cast disc
  push_cast
  field_simp [ar]
  linear_combination dr
end SykoraTerminal


namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- An integer square kq/(q+4) is incompatible with any irregular ending,
for either parity and without a bound on the preperiod. -/
theorem square_ratio {k n q M:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (ratio:k*q=M^2*(q+4)) :
    ∃ j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  have qp:0<q:=by have v:=Sykora.digit_pos hk hs n;rw [digit] at v;exact_mod_cast v
  have mp:0<M:=by
    by_contra! e
    have e':M=0:=by omega
    rw [e'] at ratio
    simp [Nat.ne_of_gt qp,show k≠0 by omega] at ratio
  have upper: k<(q+1)^2:=(SykoraTerminal.terminal_field hk hs digit per).1
  have Mq:M<q:=by
    by_contra! ge
    have z:q^2≤M^2:=Nat.pow_le_pow_left ge _
    nlinarith [Nat.mul_le_mul_right (q+4) z,Nat.mul_lt_mul_of_pos_right upper qp]
  have bound (i:ℕ):b k i≤q:=by
    obtain ⟨p,hp,H⟩:=per
    have stable (t:ℕ):b k (n+t*p)=q:=by
      induction t with
      | zero=>simpa using digit
      | succ t ih=>rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
    exact (Sykora.digit_mono hk hs (by nlinarith : i≤n+i*p)).trans (le_of_eq (stable i))
  let z:=r k 0
  have zpos:0<z:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 0).2
  have zs:z^2=(k:ℝ):=Real.sq_sqrt (by positivity)
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have mr:0<(M:ℝ):=by exact_mod_cast mp
  have rat:(k:ℝ)*q=(M:ℝ)^2*(q+4):=by exact_mod_cast ratio
  have sq:(z^2-(M:ℝ)^2)*q=4*M^2:=by rw [zs];linear_combination rat
  have low:(M:ℝ)<z:=by
    by_contra! he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (show z^2-(M:ℝ)^2≤0 by nlinarith [sq_le_sq' (by linarith : -(M:ℝ)≤z) he]) qr.le]
  have near:(q:ℝ)*(z-M)<2*M:=by
    apply (mul_lt_mul_iff_right₀ (show 0<z+(M:ℝ) by linarith)).mp
    nlinarith [mul_pos mr (sub_pos.mpr low)]
  have small:2*M≤q:=by
    by_contra! large
    have gap: q*(M+1)^2<k*q := by nlinarith [Nat.mul_le_mul_left (2*M) large]
    have above:M+1<z:=by
      have gg:(M+1)^2<k:=(Nat.mul_lt_mul_right qp).mp (by simpa [Nat.mul_comm] using gap)
      have gg':((M:ℝ)+1)^2<k:=by exact_mod_cast gg
      nlinarith [sq_nonneg (z-((M:ℝ)+1))]
    have less:z<(M:ℝ)+2:=by
      by_contra! h
      nlinarith [mul_nonneg qr.le (show 0≤z-M-2 by linarith),show (M:ℝ)<q by exact_mod_cast Mq]
    have floor:b k 0=M+1:=by
      apply Int.floor_eq_iff.mpr
      push_cast
      change (M:ℝ)+1≤z ∧ z<(M:ℝ)+1+1
      exact ⟨above.le,by linarith⟩
    have bx:=bound 1
    have bx':r k 1 < (q:ℝ)+1:=lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      change (b k 1:ℝ)+1≤(q:ℝ)+1
      have e:(b k 1:ℝ)≤q:=by exact_mod_cast bx
      linarith)
    change (↑(b k 0):ℝ)/(z-b k 0)<(q:ℝ)+1 at bx'
    rw [floor] at bx'
    push_cast at bx'
    have bxx:=(div_lt_iff₀ (show 0<z-((M:ℝ)+1) by linarith)).mp bx'
    nlinarith [show (M:ℝ)<q by exact_mod_cast Mq]
  have z1:z<(M:ℝ)+1:=by
    by_contra! hn
    nlinarith [mul_nonneg qr.le (show 0≤z-M-1 by linarith),show 2*(M:ℝ)≤q by exact_mod_cast small]
  have f0:b k 0=M:=by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast low.le,by exact_mod_cast z1⟩
  let x:=r k 1
  have fx:x=(M:ℝ)/(z-M):=by
    change (↑(b k 0):ℝ)/(z-b k 0)=_
    rw [f0];norm_cast
  have xx:4*x^2=2*(q:ℝ)*x+q:=by
    rw [fx]
    field_simp [ne_of_gt (sub_pos.mpr low)]
    linear_combination -sq
  have px:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 1).2
  have odd_false:¬Odd q:=by
    rintro ⟨w,hw⟩
    have qw:(q:ℝ)=2*w+1:=by exact_mod_cast hw
    have wp:0<w:=by omega
    have wr:0<(w:ℝ):=by exact_mod_cast wp
    have rel:(x-w)*(4*x+2)=4*x+1:=by rw [qw] at xx;linear_combination xx
    have del:0<x-(w:ℝ):=by
      apply (mul_pos_iff_of_pos_right (show 0<4*x+2 by linarith)).mp
      rw [rel];linarith
    have du:x<(w:ℝ)+1:=by
      by_contra! hn
      nlinarith [mul_nonneg (show 0≤x-w-1 by linarith) (show 0≤4*x+2 by linarith)]
    have digit1:b k 1=w:=Int.floor_eq_iff.mpr ⟨by exact_mod_cast (show (w:ℝ)≤x by linarith),by exact_mod_cast du⟩
    let y:=r k 2
    have yy:y=(w:ℝ)+w/(4*x+1):=by
      change (↑(b k 1):ℝ)/(x-b k 1)=_
      rw [digit1];push_cast;field_simp [ne_of_gt del,ne_of_gt (show 0<4*x+1 by linarith)]
      linear_combination -rel
    have part:0<(w:ℝ)/(4*x+1):=by positivity
    have su:(w:ℝ)/(4*x+1)<1:=(div_lt_one (by linarith)).mpr (by linarith)
    have digit2:b k 2=w:=by
      apply Int.floor_eq_iff.mpr
      change _≤y ∧ y<_
      rw [yy];push_cast;constructor <;> linarith
    have third:r k 3=4*x+1:=by
      change (↑(b k 2):ℝ)/(y-b k 2)=_
      rw [digit2,yy];push_cast;field_simp;ring
    have s3: q < b k 3 := by
      apply Int.add_one_le_iff.mp
      apply Int.le_floor.mpr
      rw [third];push_cast
      have one:(1:ℝ)≤w:=by exact_mod_cast wp
      linarith
    exact (not_lt_of_ge (bound 3)) s3
  obtain ⟨j,jj⟩:=Nat.not_odd_iff_even.mp odd_false
  have qj:q=2*j:=by omega
  let d:=k-M^2
  have g:M^2<k:=by
    have h: (M^2:ℝ)<k:=by nlinarith [mul_pos (sub_pos.mpr low) (show 0<z+(M:ℝ) by linarith)]
    exact_mod_cast h
  have kk:k=M^2+d:=by dsimp [d];omega
  have dpos:0<d:=by dsimp [d];omega
  have cap:d≤2*M:=by
    have e:(k:ℝ)<((M:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((M:ℝ)+1)<z) z1]
    have e':k<(M+1)^2:=by exact_mod_cast e
    nlinarith
  have dj:d*j=2*M^2:=by
    rw [qj,kk] at ratio
    nlinarith
  obtain ⟨h0,h1,tail⟩:=Sykora.explicit_two dpos cap dj
  rw [←kk] at h0 h1 tail
  exact ⟨j,qj,h0,h1,fun t ht=>qj ▸ tail t ht⟩
end SykoraTerminal
namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- Squarefreeness is needed only after canceling the common divisor of
the terminal digit q and q+4. -/
theorem reduced_squarefree_terminal {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (hf:Squarefree ((q+4)/Nat.gcd q 4)) :
    ∃ M j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  let g:=Nat.gcd q 4
  let e:=q/g
  let d:=(q+4)/g
  have dg:g∣q:=Nat.gcd_dvd_left q 4
  have dg':g∣q+4:=dvd_add dg (Nat.gcd_dvd_right q 4)
  have hq:g*e=q:=Nat.mul_div_cancel' dg
  have hd:g*d=q+4:=Nat.mul_div_cancel' dg'
  have gp:0<g:=Nat.gcd_pos_of_pos_right q (by decide)
  have dp:0<d:=by
    apply Nat.pos_of_ne_zero
    intro hd0
    rw [hd0,mul_zero] at hd
    omega
  obtain ⟨W,eqn⟩:=(SykoraTerminal.terminal_field hk hs digit per).2
  have eq':g^2*(k*e*d)=W*W:=by rw [←eqn,←hd,←hq];ring
  have sq:IsSquare (k*e*d):=by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(W:ℚ)/g,?_⟩
    push_cast
    have nz:(g:ℚ)≠0:=by exact_mod_cast gp.ne'
    field_simp [nz]
    exact_mod_cast (by linear_combination eq' : k*e*d*g^2=W^2)
  obtain ⟨s,ss⟩:=sq
  have div:d∣s:=(hf.dvd_pow_iff_dvd (n:=2) (by decide)).mp ⟨k*e,by rw [pow_two,←ss];ring⟩
  obtain ⟨M,hm⟩:=div
  rw [hm] at ss
  have m:k*e=M^2*d:=Nat.eq_of_mul_eq_mul_right dp (by linear_combination ss)
  obtain ⟨j,jq,j0,j1,tail⟩:=square_ratio hk hs digit per (M:=M) (by
    rw [←hd,←hq]
    linear_combination g*m)
  exact ⟨M,j,jq,j0,j1,tail⟩
end SykoraTerminal

/-! Infinite exclusions for terminal digits of square-root Blazys expansions.
The field and monotonicity lemmas come from Mapika's reduction PR 124488. -/

namespace BlazysTerminal

open OMA.S_oeis_a233592


private theorem bounds {k q : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (tail : (∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ))) :
    (∀ i, r k i < (q : ℝ) + 1) ∧ k < (q+1)^2 ∧ IsSquare (k*q*(q+4)) := by
  obtain ⟨N, hN⟩ := tail
  have period : ∃ p > 0, ∀ i ≥ N, b k (i+p) = b k i :=
    ⟨1, by decide, fun i hi => (hN _ (by omega)).trans (hN _ hi).symm⟩
  refine ⟨?_, SykoraTerminal.terminal_field hk hs (hN N le_rfl) period⟩
  intro i
  have hm := Sykora.digit_mono hk hs (Nat.le_max_left i N)
  rw [hN _ (Nat.le_max_right i N)] at hm
  have hm' : ((b k i : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm
  change ((⌊r k i⌋:ℤ):ℝ) ≤ (q:ℝ) at hm'
  linarith [Int.lt_floor_add_one (r k i)]

private theorem candidates {k q c u : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hc : 0 < c)
    (hu : Squarefree u) (factor : q*(q+4) = c^2*u)
    (bound : k < (q+1)^2) (square : IsSquare (k*q*(q+4))) :
    ∃ j : ℕ, 0 < j ∧ j < c ∧ (c : ℝ)*r k 0 = (j : ℝ)*Real.sqrt (q*(q+4) : ℕ) := by
  obtain ⟨w, hw⟩ := square
  have ew : c^2*(k*u)=w*w := by rw [←hw, mul_assoc k q, factor]; ring
  have cs : IsSquare (k*u) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(w : ℚ)/c, ?_⟩
    push_cast
    field_simp [show (c : ℚ) ≠ 0 by exact_mod_cast hc.ne']
    exact_mod_cast (by linear_combination ew : k*u*c^2=w^2)
  obtain ⟨s, es⟩ := cs
  have ud : u ∣ s := (hu.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    ⟨k, by rw [pow_two, ←es]; ring⟩
  obtain ⟨j, ej⟩ := ud
  rw [ej] at es
  have up : 0 < u := by
    by_contra! hz
    have : u=0 := by omega
    rw [this, mul_zero] at factor
    nlinarith
  have kj : k = j^2*u := Nat.eq_of_mul_eq_mul_right up (by linear_combination es)
  have jp : 0 < j := by
    by_contra! hz
    have : j=0 := by omega
    simp [this] at kj
    omega
  have jc : j < c := by
    by_contra! h
    have sq : c^2 ≤ j^2 := Nat.pow_le_pow_left h _
    have le := Nat.mul_le_mul_right u sq
    rw [←factor, ←kj] at le
    nlinarith
  refine ⟨j, jp, jc, ?_⟩
  change (c:ℝ)*Real.sqrt (k:ℕ) = (j:ℝ)*Real.sqrt (q*(q+4) : ℕ)
  rw [kj, factor]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  ring

private theorem discriminant_gap {q : ℕ} (large : 5 ≤ q) :
    ∃ e : ℝ, 0<e ∧ e<1/2 ∧ (q:ℝ)*e<2 ∧
      2*((q:ℝ)+2)*e = 4+e^2 ∧ Real.sqrt (q*(q+4) : ℕ) = (q:ℝ)+2-e := by
  let x := Real.sqrt (q*(q+4) : ℕ)
  have xs : x^2=(q:ℝ)*((q:ℝ)+4) := by
    dsimp [x]; rw [Real.sq_sqrt (by positivity)]; norm_cast
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have qr : (5:ℝ) ≤ q := by exact_mod_cast large
  have xlow : (q:ℝ)+3/2 < x := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (by linarith : 0 ≤ (q:ℝ)+3/2+x)]
  have xhigh : x < (q:ℝ)+2 := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (by linarith : 0 ≤ x+((q:ℝ)+2))]
  let e := (q:ℝ)+2-x
  have ep : 0<e := by dsimp [e]; linarith
  have es : e<1/2 := by dsimp [e]; linarith
  have eqn : 2*((q:ℝ)+2)*e = 4+e^2 := by dsimp [e]; nlinarith
  refine ⟨e, ep, es, ?_, eqn, ?_⟩
  · nlinarith [mul_pos ep (by linarith : 0 < 4-e)]
  · change x = _; dsimp [e]; ring

private theorem next {k i m : ℕ} {f : ℝ} (value : r k i = (m:ℝ)+f)
    (low : 0 ≤ f) (high : f < 1) : r k (i+1) = (m:ℝ)/f := by
  have floor : ⌊r k i⌋ = (m:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  change ((⌊r k i⌋:ℤ):ℝ)/(r k i-⌊r k i⌋) = _
  rw [floor,value]
  push_cast
  ring_nf

/-- If q=18h+5 and the squarefree part of q(q+4) is q(q+4)/9,
no nonsquare positive radicand has constant terminal digit q. -/
theorem square_factor_nine_excluded (h k : ℕ) (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hf : Squarefree ((18*h+5)*(2*h+1))) : ¬(∃ N : ℕ, ∀ i ≥ N, b k i = ((18*h+5:ℕ):ℤ)) := by
  intro tail
  let q := 18*h+5
  have hq : 5 ≤ q := by dsimp [q]; omega
  obtain ⟨cap, kb, sq⟩ := bounds hk hs tail
  obtain ⟨j,jp,jl,r0⟩ := candidates (c:=3) hk (by omega : 1≤q) (by decide) hf
    (by dsimp [q]; ring) kb sq
  obtain ⟨e,ep,el,_,_,xe⟩ := discriminant_gap hq
  rw [xe] at r0
  let m := j*(6*h+2)
  have similar : (3:ℝ)*(m:ℝ)=(j:ℝ)*((q:ℝ)+1) := by dsimp [m,q]; push_cast; ring
  have jpos : (0:ℝ)<j := by exact_mod_cast jp
  have jmax : (j:ℝ)<3 := by exact_mod_cast jl
  have fp : 0 < (j:ℝ)*(1-e)/3 := div_pos (mul_pos jpos (by linarith)) (by norm_num)
  have fs : (j:ℝ)*(1-e)/3 < 1 := by nlinarith [mul_pos jpos ep]
  have val : r k 0=(m:ℝ)+(j:ℝ)*(1-e)/3 := by norm_num at r0; nlinarith
  have ne := next val fp.le fs
  have htop := cap 1
  change r k (0+1) < (q:ℝ)+1 at htop
  rw [ne] at htop
  have wrong := (div_lt_iff₀ fp).mp htop
  have pos : 0 < ((q:ℝ)+1)*j := by positivity
  nlinarith [mul_pos pos ep]


private theorem escape {k i m q : ℕ} {t : ℝ} (lo : (m:ℝ)<r k i)
    (hi : r k i < (m:ℝ)+t) (ts : t≤1) (size : ((q:ℝ)+1)*t ≤ m) :
    (q:ℝ)+1 < r k (i+1) := by
  have positive : 0 < r k i-(m:ℝ) := by linarith
  rw [next (show r k i = (m:ℝ)+(r k i-(m:ℝ)) by ring) positive.le (by linarith)]
  apply (lt_div_iff₀ positive).mpr
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith : r k i-(m:ℝ)<t) (by positivity)) size

/-- A second positive-density family requires two updates for some radicands.
Here q=300h+121, and q(q+4)/25 is squarefree. -/
theorem square_factor_twentyfive_excluded (h k : ℕ) (hk : 1≤k) (hs : ¬IsSquare k)
    (hf : Squarefree ((300*h+121)*(12*h+5))) : ¬(∃ N : ℕ, ∀ i ≥ N, b k i = ((300*h+121:ℕ):ℤ)) := by
  intro tail
  let q := 300*h+121
  have hq : 121 ≤ q := by dsimp [q]; omega
  obtain ⟨cap, kb, sq⟩ := bounds hk hs tail
  obtain ⟨j,jp,jl,r0⟩ := candidates (c:=5) hk (by omega : 1≤q) (by decide) hf
    (by dsimp [q]; ring) kb sq
  obtain ⟨e,ep,es,qe,disc,xe⟩ := discriminant_gap (by omega : 5≤q)
  rw [xe] at r0
  norm_num at r0
  have qr : (121:ℝ) ≤ q := by exact_mod_cast hq
  have eqtr : e<1/4 := by nlinarith only [qe, mul_nonneg (by linarith only [qr] : 0≤(q:ℝ)-8) ep.le]
  have cap1 : r k 1 < (q:ℝ)+1 := cap 1
  have cap2 : r k 2 < (q:ℝ)+1 := cap 2
  have fast (a:ℕ) (apos : 0<a) (asmall : a≤2)
      (h0 : 5*r k 0 = (2*(a:ℝ))*((q:ℝ)+2-e)) : False := by
    let m := a*(120*h+49)
    have rel : (5:ℝ)*(m:ℝ) = (a:ℝ)*(2*(q:ℝ)+3) := by dsimp [q,m]; push_cast; ring
    have ap : (0:ℝ)<a := by exact_mod_cast apos
    have lim : (a:ℝ)≤2 := by exact_mod_cast asmall
    have low : 0 < (a:ℝ)*(1-2*e)/5 := div_pos (mul_pos ap (by linarith)) (by norm_num)
    have high : (a:ℝ)*(1-2*e)/5 < 1 := by nlinarith only [lim, mul_pos ap ep]
    have value : r k 0 = (m:ℝ)+(a:ℝ)*(1-2*e)/5 := by linear_combination (h0-rel)/5
    have y := next value low.le high
    change r k 1 = _ at y
    rw [y] at cap1
    have wrong := (div_lt_iff₀ low).mp cap1
    have aq : 0 < (a:ℝ)*((q:ℝ)+1) := by positivity
    nlinarith only [wrong, rel, mul_pos aq ep, aq, ap]
  have one : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases one with rfl|rfl|rfl|rfl
  · norm_num at r0
    let m0 := 60*h+24
    let m1 := 100*h+40
    have p0 : 5*(m0:ℝ)=(q:ℝ)-1 := by dsimp [q,m0]; push_cast; ring
    have p1 : (q:ℝ)=3*(m1:ℝ)+1 := by dsimp [q,m1]; push_cast; ring
    have mpos : (0:ℝ)<(m1:ℝ) := by dsimp [m1]; positivity
    have s0 : r k 0=(m0:ℝ)+(3-e)/5 := by linarith
    have y := next s0 (by linarith) (by linarith)
    have yp : 0 < 3-e := by linarith
    have y1 : r k 1=((q:ℝ)-1)/(3-e) := by
      change r k (0+1) = _
      rw [y, ←p0]
      field_simp
    have low : (m1:ℝ)<r k 1 := by
      rw [y1]
      apply (lt_div_iff₀ yp).mpr
      rw [p1]
      nlinarith only [mul_pos mpos ep]
    have high : r k 1<(m1:ℝ)+1/4 := by
      rw [y1]
      apply (div_lt_iff₀ yp).mpr
      rw [p1] at qe ⊢
      nlinarith only [qe, ep]
    have beyond := escape (q:=q) low high (by norm_num) (by rw [p1] at qr ⊢; linarith)
    exact (not_lt_of_ge beyond.le) cap2
  · exact fast 1 (by decide) (by decide) (by norm_num at r0 ⊢; linarith)
  · norm_num at r0
    let m0 := 180*h+73
    let m1 := 225*h+92
    have p0 : 5*(m0:ℝ)=3*(q:ℝ)+2 := by dsimp [q,m0]; push_cast; ring
    have p1 : 4*(m1:ℝ)=3*(q:ℝ)+5 := by dsimp [q,m1]; push_cast; ring
    have pe : 4*(m1:ℝ)*e=(3*(q:ℝ)+5)*e := by rw [p1]
    have s0 : r k 0=(m0:ℝ)+(4-3*e)/5 := by linarith
    have y := next s0 (by linarith) (by linarith)
    have yp : 0 < 4-3*e := by linarith
    have y1 : r k 1=(3*(q:ℝ)+2)/(4-3*e) := by
      change r k (0+1) = _
      rw [y, ←p0]
      field_simp
    have low : (m1:ℝ)<r k 1 := by
      rw [y1]
      apply (lt_div_iff₀ yp).mpr
      nlinarith only [p1, pe, disc, es, sq_nonneg e]
    have high : r k 1<(m1:ℝ)+1/2 := by
      rw [y1]
      apply (div_lt_iff₀ yp).mpr
      nlinarith only [p1, pe, disc, eqtr, mul_nonneg ep.le (sub_nonneg.mpr eqtr.le)]
    have beyond := escape (q:=q) low high (by norm_num) (by linarith)
    exact (not_lt_of_ge beyond.le) cap2
  · exact fast 2 (by decide) (by decide) (by norm_num at r0 ⊢; linarith)


end BlazysTerminal

namespace OMA.R_oeis_a233592_R2
open OMA.S_oeis_a233592 BlazysTerminal

/-- A residual odd digit, after the three proven sieves, cannot be an eventual constant. -/
def H1 : Prop := ∀ k q : ℕ, 1 ≤ k → ¬IsSquare k → Odd q →
  ¬Squarefree ((q+4)/Nat.gcd q 4) →
  (∀ h : ℕ, q = 18*h+5 → ¬Squarefree ((18*h+5)*(2*h+1))) →
  (∀ h : ℕ, q = 300*h+121 → ¬Squarefree ((300*h+121)*(12*h+5))) →
  ¬(∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ))

/-- For an even residual terminal digit, its rational square ratio is an integer square. -/
def H2 : Prop := ∀ k q : ℕ, 1 ≤ k → ¬IsSquare k → Even q →
  ¬Squarefree ((q+4)/Nat.gcd q 4) → (∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ)) → ∃ M : ℕ, k*q=M^2*(q+4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233592.main := by
  intro odd_case even_case k hk hs periodic
  obtain ⟨N,p,hp,per⟩ := periodic
  let q := (b k N).toNat
  have digit : b k N = (q:ℤ) := by
    dsimp [q]
    exact (Int.toNat_of_nonneg (Sykora.digit_pos hk hs N).le).symm
  have stable (t:ℕ) : b k (N+t*p)=b k N := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ←Nat.add_assoc, per _ (by omega), ih]
  have tail : (∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ)) := by
    refine ⟨N, fun i hi => ?_⟩
    rw [←digit]
    apply le_antisymm
    · have upper : i≤N+i*p := by nlinarith [Nat.mul_le_mul_left i (show 1 ≤ p by omega)]
      exact (Sykora.digit_mono hk hs upper).trans_eq (stable i)
    · exact Sykora.digit_mono hk hs hi
  have period : ∃ t > 0, ∀ i≥N, b k (i+t)=b k i := ⟨p,hp,per⟩
  have finish (after : ∀ t≥2, b k t=(q:ℤ)) :
      ∃ p > 0, ∀ i≥2, b k (i+p)=b k i :=
    ⟨1, by decide, fun i hi => (after _ (by omega)).trans (after _ hi).symm⟩
  by_cases old : Squarefree ((q+4)/Nat.gcd q 4)
  · obtain ⟨_,_,_,_,_,after⟩ := SykoraTerminal.reduced_squarefree_terminal hk hs digit period old
    exact finish after
  rcases Nat.even_or_odd q with even | odd
  · obtain ⟨M,ratio⟩ := even_case k q hk hs even old tail
    obtain ⟨_,_,_,_,after⟩ := SykoraTerminal.square_ratio hk hs digit period ratio
    exact finish after
  · apply False.elim
    apply odd_case k q hk hs odd old _ _ tail
    · intro h eq sq
      rw [eq] at tail
      exact square_factor_nine_excluded h k hk hs sq tail
    · intro h eq sq
      rw [eq] at tail
      exact square_factor_twentyfive_excluded h k hk hs sq tail

end OMA.R_oeis_a233592_R2

