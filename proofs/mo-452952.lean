import OMAStatements.S_mo_452952

/-! A non-backtracking chain of Asimov's triangular prisms cannot close. Question by Daniel Asimov (MathOverflow 452952), official statement by @jonradoff. -/

namespace PrismNecklace

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Turn := Bool × Bool

def sign : Bool → ℤ
  | false => -1
  | true => 1

/-- Twice the change of frame, whose columns are u, v and √3 (u × v). -/
def numerator (s : Turn) : Mat ℤ :=
  !![0, sign s.1, 3*sign s.2;
     2,        0,           0;
     0, sign s.2,   -sign s.1]

def binary : Mat (ZMod 2) := !![0,1,1; 0,0,0; 0,1,1]

abbrev reduce : Mat ℤ →+* Mat (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix

private theorem reduced_turn (s : Turn) : reduce (numerator s) = binary := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem binary_idempotent : binary * binary = binary := by decide

private theorem binary_nonzero : binary ≠ 0 := by decide

theorem reduced_nonempty (s : Turn) (choices : List Turn) :
    reduce (((s::choices).map numerator).prod) = binary := by
  induction choices generalizing s with
  | nil => simpa using reduced_turn s
  | cons t ts ih =>
    change reduce (numerator s * ((t::ts).map numerator).prod) = binary
    rw [map_mul,reduced_turn,ih t,binary_idempotent]

/-- A nonempty path of turns cannot have trivial orientation holonomy. -/
theorem numerator_product_ne {choices : List Turn} (hne : choices ≠ []) :
    (choices.map numerator).prod ≠ (2 : Mat ℤ)^choices.length := by
  rcases choices with _|⟨s,ts⟩
  · exact False.elim (hne rfl)
  intro eq
  have h := congrArg reduce eq
  have two_zero : reduce (2 : Mat ℤ) = 0 := by decide
  rw [reduced_nonempty,map_pow,two_zero,zero_pow (by simp)] at h
  exact binary_nonzero h

abbrev toReal : Mat ℤ →+* Mat ℝ := (Int.castRingHom ℝ).mapMatrix

theorem real_product_ne {choices : List Turn} (hne : choices ≠ []) :
    (choices.map (fun s => toReal (numerator s))).prod ≠ (2 : Mat ℝ)^choices.length := by
  intro eq
  apply numerator_product_ne hne
  have h : toReal ((choices.map numerator).prod) = toReal ((2 : Mat ℤ)^choices.length) := by
    simpa only [map_list_prod,List.map_map,Function.comp_def,map_pow,map_ofNat] using eq
  ext i j
  have entry := congrArg (fun a : Mat ℝ => a i j) h
  change (((choices.map numerator).prod i j : ℤ) : ℝ) =
    ((((2 : Mat ℤ)^choices.length) i j : ℤ) : ℝ) at entry
  exact_mod_cast entry


end PrismNecklace

namespace PrismNecklace

open Matrix
open scoped Matrix

abbrev V := Fin 3 → ℝ

noncomputable def frame (u v : V) : Mat ℝ :=
  (Matrix.of ![u, v, Real.sqrt 3 • (u ⨯₃ v)])ᵀ

private theorem cross_orthonormal {u v : V} (uu : u ⬝ᵥ u = 1)
    (vv : v ⬝ᵥ v = 1) (uv : u ⬝ᵥ v = 0) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 ∧ v ⨯₃ (u ⨯₃ v) = u ∧ (u ⨯₃ v) ⨯₃ v = -u := by
  have vu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans uv
  rw [cross_dot_cross,cross_cross_eq_smul_sub_smul',cross_cross_eq_smul_sub_smul]
  simp [uu,vv,uv,vu]

theorem frame_unit {u v : V} (uu : u ⬝ᵥ u = 1) (vv : v ⬝ᵥ v = 1) (uv : u ⬝ᵥ v = 0) :
    IsUnit (frame u v) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  have vc := (cross_orthonormal uu vv uv).2.1
  have di : (frame u v).det = Real.sqrt 3 := by
    rw [frame,Matrix.det_transpose]
    change (Matrix.det ![u,v,Real.sqrt 3 • (u ⨯₃ v)]) = _
    rw [←triple_product_eq_det,map_smul,vc,dotProduct_smul,uu]
    simp
  rw [di]
  exact isUnit_iff_ne_zero.mpr (by positivity)

private theorem sign_of_sq {r : ℝ} (h : r^2=1) : ∃ a : Bool, r = (sign a : ℝ) := by
  have hc : r=1 ∨ r= -1 := by rcases sq_eq_one_iff.mp h with h|h <;> tauto
  rcases hc with h|h
  · exact ⟨true, by simpa [sign] using h⟩
  · exact ⟨false, by simpa [sign] using h⟩

/-- Three consecutive unit axes determine one of four numerator matrices. -/
theorem local_frame {u v t : V} (uu : u ⬝ᵥ u = 1) (vv : v ⬝ᵥ v = 1)
    (tt : t ⬝ᵥ t = 1) (uv : u ⬝ᵥ v = 0) (vt : v ⬝ᵥ t = 0)
    (half : (2*(u ⬝ᵥ t))^2 = 1) :
    ∃ s : Turn, frame u v * toReal (numerator s) = (2 : Mat ℝ) * frame v t := by
  let w := u ⨯₃ v
  let a := u ⬝ᵥ t
  let b := w ⬝ᵥ t
  obtain ⟨ww,vw,wv⟩ := cross_orthonormal uu vv uv
  have tv : t ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans vt
  have tu : t ⬝ᵥ u = a := dotProduct_comm _ _
  have tw : t ⬝ᵥ w = b := dotProduct_comm _ _
  have tc : t ⨯₃ w = -a • v := by
    rw [show w=u ⨯₃ v from rfl,cross_cross_eq_smul_sub_smul',tv]
    simp [a]
  have wc : w ⨯₃ (t ⨯₃ w) = a • u := by
    rw [tc,map_smul,wv]
    simp
  rw [cross_cross_eq_smul_sub_smul',ww,one_smul,tw] at wc
  have expansion : t = a • u + b • w := sub_eq_iff_eq_add.mp wc
  have sum : a*a + b*b = 1 := by
    calc
      a*a+b*b = t ⬝ᵥ (a • u + b • w) := by
        rw [dotProduct_add,dotProduct_smul,dotProduct_smul,tu,tw]
        rfl
      _ = 1 := by rw [←expansion,tt]
  obtain ⟨A,hA⟩ := sign_of_sq half
  have rt := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hB : ∃ B : Bool, 2*b = (sign B : ℝ)*Real.sqrt 3 := by
    have sq : (2*b)^2 = (Real.sqrt 3)^2 := by dsimp [a] at sum; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact ⟨true, by simpa [sign] using h⟩
    · exact ⟨false, by simpa [sign] using h⟩
  obtain ⟨B,hB⟩ := hB
  refine ⟨(A,B),?_⟩
  have vv' : v ⨯₃ u = -w := (cross_anticomm u v).symm
  have cross_t : v ⨯₃ t = a • (-w) + b • u := by
    conv_lhs => rw [expansion]
    rw [map_add,map_smul,map_smul,vv',vw]
  have aa : (sign A : ℝ) = 2*a := hA.symm
  have bb : (sign B : ℝ)*Real.sqrt 3 = 2*b := hB.symm
  have bb' : 3*(sign B : ℝ) = (2*b)*Real.sqrt 3 := by
    calc
      _ = (sign B : ℝ)*(Real.sqrt 3)^2 := by rw [rt]; ring
      _ = _ := by rw [←bb]; ring
  rw [two_mul]
  ext i j
  have e := congrFun expansion i
  have f := congrFun cross_t i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,Pi.neg_apply] at e f
  fin_cases j <;>
    simp [frame,numerator,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.mul_apply,
      Fin.sum_univ_three,Matrix.cons_val,Matrix.transpose_apply,Matrix.add_apply,
      Pi.smul_apply,smul_eq_mul,show u ⨯₃ v = w from rfl]
  · ring
  · rw [aa,e]
    linear_combination (w i)*bb
  · rw [aa,f]
    linear_combination (u i)*bb'


end PrismNecklace

namespace PrismNecklace

open Matrix
open scoped Matrix RealInnerProductSpace

/-- No nonempty cyclic list of unit vectors in three dimensions can have
successive axes orthogonal and next-to-nearest axes meeting at 60° or 120°. -/
theorem no_axis_cycle {n : ℕ} (hn : 0 < n) (v : ZMod n → V)
    (unit : ∀ j, v j ⬝ᵥ v j = 1)
    (orth : ∀ j, v j ⬝ᵥ v (j+1) = 0)
    (angle : ∀ j, (2*(v j ⬝ᵥ v (j+2)))^2 = 1) : False := by
  let y (i : ℕ) := v (i : ZMod n)
  let G (i : ℕ) := frame (y i) (y (i+1))
  have yy (i : ℕ) : y i ⬝ᵥ y i = 1 := unit _
  have yo (i : ℕ) : y i ⬝ᵥ y (i+1) = 0 := by simpa [y] using orth (i : ZMod n)
  have ya (i : ℕ) : (2*(y i ⬝ᵥ y (i+2)))^2 = 1 := by simpa [y] using angle (i : ZMod n)
  have step (i : ℕ) : ∃ s : Turn, G i * toReal (numerator s) = (2:Mat ℝ)*G (i+1) :=
    local_frame (yy i) (yy (i+1)) (yy (i+2)) (yo i) (yo (i+1)) (ya i)
  choose choice hs using step
  let sequence (i : ℕ) := (List.range i).map choice
  let P (i : ℕ) := ((sequence i).map (fun s => toReal (numerator s))).prod
  have append (i : ℕ) : P (i+1) = P i * toReal (numerator (choice i)) := by
    simp [P,sequence,List.range_succ]
  have telescope (i : ℕ) : G 0 * P i = (2:Mat ℝ)^i * G i := by
    induction i with
    | zero => simp [P,sequence]
    | succ i ih =>
      rw [append,←mul_assoc,ih,mul_assoc,hs,←mul_assoc,←pow_succ]
  have wrap : G n = G 0 := by simp [G,y]
  have commute : Commute (2 : Mat ℝ) (G 0) := Nat.cast_commute 2 _
  have endEq := telescope n
  rw [wrap,(commute.pow_left n).eq] at endEq
  have hn' : sequence n ≠ [] := by
    intro nil
    have h := congrArg List.length nil
    simp [sequence] at h
    omega
  exact real_product_ne hn' (by
    have ans := (frame_unit (yy 0) (yy 1) (yo 0)).mul_left_cancel endEq
    simpa [P,sequence] using ans)

open OMA.S_mo_452952

private theorem dot_coordinates (u v : E3) : u.ofLp ⬝ᵥ v.ofLp = ⟪u,v⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem no_euclidean_axis_cycle {n : ℕ} (hn : 0 < n) (v : ZMod n → E3)
    (unit : ∀ j, ⟪v j,v j⟫ = 1)
    (orth : ∀ j, ⟪v j,v (j+1)⟫ = 0)
    (angle : ∀ j, (2*⟪v j,v (j+2)⟫)^2=1) : False := by
  apply no_axis_cycle hn (fun i => (v i).ofLp)
  · simpa only [dot_coordinates] using unit
  · simpa only [dot_coordinates] using orth
  · simpa only [dot_coordinates] using angle

/-- Exact geometric interface for the official disproof. -/
theorem disproof_of_local_angle
    (local_angle : ∀ (g h k : E3 ≃ᵃⁱ[ℝ] E3), IntersectNicely g h → IntersectNicely h k →
      g '' prism ≠ k '' prism → (2*⟪g.linear axisDir, k.linear axisDir⟫)^2=1) :
    ¬ (type_of% @OMA.S_mo_452952.main) := by
  rintro ⟨n,hn,g,links,_,distinct⟩
  let v (i : ZMod n) := (g i).linear axisDir
  apply no_euclidean_axis_cycle hn v
  · intro j
    simp [v,axisDir]
  · intro j
    exact (links j).2
  · intro j
    have diff := distinct (j+1)
    have link := links (j+1)
    have shift : j+1+1=j+2 := by ring
    rw [shift] at link diff
    rw [add_sub_cancel_right] at diff
    exact local_angle (g j) (g (j+1)) (g (j+2)) (links j) link diff


end PrismNecklace

namespace PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace Matrix

structure SideFrame (e a h : E3) : Prop where
  ee : ⟪e,e⟫=1
  aa : ⟪a,a⟫=1
  hh : ⟪h,h⟫=3/4
  ea : ⟪e,a⟫=0
  eh : ⟪e,h⟫=0
  ah : ⟪a,h⟫=0

abbrev UpToSign (u v : E3) := u = v ∨ u = -v

theorem center_agrees (S : Set E3) (c d : E3) (cmem : c ∈ S)
    (bound : ∀ z ∈ S, ‖z-c‖ ≤ 2)
    (left : ∀ z ∈ S, (2:ℝ) • c-z ∈ S) (right : ∀ z ∈ S, (2:ℝ) • d-z ∈ S) :
    c = d := by
  let v := (2:ℝ) • (d-c)
  have translates (n : ℕ) : c + (n:ℝ) • v ∈ S := by
    induction n with
    | zero => simpa using cmem
    | succ n ih =>
      have hm := right _ (left _ ih)
      convert hm using 1
      dsimp [v]
      push_cast
      module
  have van : v = 0 := by
    by_contra nz
    have hp := norm_pos_iff.mpr nz
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / ‖v‖)
    have big := (div_lt_iff₀ hp).mp hn
    have small := bound _ (translates n)
    simp only [add_sub_cancel_left,norm_smul,Real.norm_natCast] at small
    linarith
  have vd : (2:ℝ) • (d-c)=0 := van
  have dd := (smul_eq_zero.mp vd).resolve_left (by norm_num)
  exact (sub_eq_zero.mp dd).symm

private theorem dot_real (u v : E3) : u.ofLp ⬝ᵥ v.ofLp = ⟪u,v⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem coordinate_normal {u v t : V} (uu : u ⬝ᵥ u=1) (vv : v ⬝ᵥ v=1)
    (uv : u ⬝ᵥ v=0) (ut : u ⬝ᵥ t=0) (vt : v ⬝ᵥ t=0) :
    t = (t ⬝ᵥ (u ⨯₃ v)) • (u ⨯₃ v) := by
  let w := u ⨯₃ v
  have vu : v ⬝ᵥ u=0 := (dotProduct_comm _ _).trans uv
  have tv : t ⬝ᵥ v=0 := (dotProduct_comm _ _).trans vt
  have ww : w ⬝ᵥ w=1 := by dsimp [w]; rw [cross_dot_cross]; simp [uu,vv,uv,vu]
  have tc : t ⨯₃ w=0 := by dsimp [w]; rw [cross_cross_eq_smul_sub_smul',tv,ut]; simp
  have z := cross_cross_eq_smul_sub_smul' w t w
  rw [tc,map_zero,ww,one_smul] at z
  exact sub_eq_zero.mp z.symm

/-- The two equal-length normals to a plane in dimension three differ by sign. -/
theorem equal_normal_up_to_sign {u v t s : E3} (uu : ⟪u,u⟫=1) (vv : ⟪v,v⟫=1)
    (uv : ⟪u,v⟫=0) (ut : ⟪u,t⟫=0) (vt : ⟪v,t⟫=0)
    (us : ⟪u,s⟫=0) (vs : ⟪v,s⟫=0) (lens : ⟪t,t⟫=⟪s,s⟫) :
    UpToSign t s := by
  simp_rw [←dot_real] at uu vv uv ut vt us vs lens
  let w := u.ofLp ⨯₃ v.ofLp
  let a := t.ofLp ⬝ᵥ w
  let b := s.ofLp ⬝ᵥ w
  have te : t.ofLp = a • w := coordinate_normal uu vv uv ut vt
  have se : s.ofLp = b • w := coordinate_normal uu vv uv us vs
  have ts : (t.ofLp ⬝ᵥ t.ofLp) = a*a := by
    calc _ = t.ofLp ⬝ᵥ (a • w) := congrArg _ te
         _ = _ := by rw [dotProduct_smul]; rfl
  have ss : (s.ofLp ⬝ᵥ s.ofLp) = b*b := by
    calc _ = s.ofLp ⬝ᵥ (b • w) := congrArg _ se
         _ = _ := by rw [dotProduct_smul]; rfl
  have eq : a^2 = b^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with ab|ab
  · left
    exact WithLp.ofLp_injective 2 (te.trans ((by rw [ab] : a • w=b • w).trans se.symm))
  · right
    apply WithLp.ofLp_injective 2
    change t.ofLp = -s.ofLp
    rw [te,se,ab,neg_smul]

theorem signed_unit {x y : E3} {r : ℝ} (xx : ⟪x,x⟫=1) (yy : ⟪y,y⟫=1)
    (eq : x = r • y) : UpToSign x y := by
  have sq : r^2=1 := by
    rw [eq,real_inner_smul_left,real_inner_smul_right,yy] at xx
    nlinarith
  rcases sq_eq_one_iff.mp sq with r1|r1
  · left; simpa [r1] using eq
  · right; simpa [r1] using eq

end PrismNecklace

namespace PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace

noncomputable section

def sideCenter (i : Fin 3) : E3 :=
  ![!₂[1/2, 0, 1/2], !₂[3/4, Real.sqrt 3/4, 1/2],
    !₂[1/4, Real.sqrt 3/4, 1/2]] i

def sideEdge (i : Fin 3) : E3 :=
  ![!₂[1, 0, 0], !₂[-1/2, Real.sqrt 3/2, 0],
    !₂[-1/2, -Real.sqrt 3/2, 0]] i

/-- Displacement from the midpoint of a base edge to the opposite vertex. -/
def sideApex (i : Fin 3) : E3 :=
  ![!₂[0, Real.sqrt 3/2, 0], !₂[-3/4, -Real.sqrt 3/4, 0],
    !₂[3/4, -Real.sqrt 3/4, 0]] i

def sideSquare (c e a : E3) : Set E3 :=
  {x | ∃ s t : ℝ, -1 ≤ 2*s ∧ 2*s ≤ 1 ∧ -1 ≤ 2*t ∧ 2*t ≤ 1 ∧ x=c+s•e+t•a}

def sidePrism (c e a h : E3) : Set E3 :=
  {x | ∃ s t q : ℝ, 0 ≤ q ∧ q+2*s ≤ 1 ∧ q-2*s ≤ 1 ∧
    -1 ≤ 2*t ∧ 2*t ≤ 1 ∧ x=c+s•e+t•a+q•h}

private def triPoint (b d z : ℝ) : E3 := !₂[b+d/2, Real.sqrt 3*d/2, z]

private theorem tri_prism (a b d z : ℝ) (hs : a+b+d=1) :
    triPoint b d z ∈ prism ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ z ∧ z ≤ 1 := by
  let r := Real.sqrt 3
  have hr : 0 < r := by dsimp [r]; positivity
  change (0 ≤ r*d/2 ∧ r*d/2 ≤ r*(b+d/2) ∧ r*d/2 ≤ r*(1-(b+d/2)) ∧ 0 ≤ z ∧ z ≤ 1) ↔ _
  have hm : r*(b+d/2)-r*d/2 = r*b := by ring
  have hl : r*(1-(b+d/2))-r*d/2 = r*a := by rw [←hs]; ring
  rw [← sub_nonneg (b:=r*d/2) (a:=r*(b+d/2)), hm, ← sub_nonneg (b:=r*d/2) (a:=r*(1-(b+d/2))), hl]
  have hd : 0 ≤ r*d/2 ↔ 0 ≤ d := by
    constructor
    · intro h; exact (mul_nonneg_iff_of_pos_left hr).mp (by linarith : 0 ≤ r*d)
    · intro h; exact div_nonneg (mul_nonneg hr.le h) (by norm_num)
  simp only [hd, mul_nonneg_iff_of_pos_left hr]
  tauto

private theorem repr_point (x : E3) :
    triPoint (x 0-x 1/Real.sqrt 3) (2*(x 1/Real.sqrt 3)) (x 2) = x := by
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  ext j
  fin_cases j <;> simp [triPoint] <;> field_simp <;> ring

private def firstWeight (s q : ℝ) := (1-q)/2-s
private def secondWeight (s q : ℝ) := (1-q)/2+s
private def wa (i : Fin 3) (s q : ℝ) := ![firstWeight s q, q, secondWeight s q] i
private def wb (i : Fin 3) (s q : ℝ) := ![secondWeight s q, firstWeight s q, q] i
private def wc (i : Fin 3) (s q : ℝ) := ![q, secondWeight s q, firstWeight s q] i

private theorem shape_point (i : Fin 3) (s t q : ℝ) :
    sideCenter i + s • sideEdge i + t • axisDir + q • sideApex i =
    triPoint (wb i s q) (wc i s q) (1/2+t) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [sideCenter,sideEdge,sideApex,triPoint,wb,wc,firstWeight,secondWeight,axisDir,
      PiLp.single_apply] <;> ring

private theorem weight_sum (i : Fin 3) (s q : ℝ) :
    wa i s q + wb i s q + wc i s q = 1 := by
  fin_cases i <;> simp [wa,wb,wc,firstWeight,secondWeight] <;> ring

private theorem wedge_iff (i : Fin 3) (s t q : ℝ) :
    sideCenter i + s • sideEdge i + t • axisDir + q • sideApex i ∈ prism ↔
    0 ≤ q ∧ q+2*s ≤ 1 ∧ q-2*s ≤ 1 ∧ -1 ≤ 2*t ∧ 2*t ≤ 1 := by
  rw [shape_point, tri_prism _ _ _ _ (weight_sum i s q)]
  fin_cases i <;> constructor <;> rintro ⟨h₁,h₂,h₃,h₄,h₅⟩ <;>
    dsimp [wa,wb,wc,firstWeight,secondWeight] at * <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

private theorem has_coordinates (i : Fin 3) (x : E3) :
    ∃ s t q : ℝ, x = sideCenter i+s•sideEdge i+t•axisDir+q•sideApex i := by
  let b := x 0-x 1/Real.sqrt 3
  let d := 2*(x 1/Real.sqrt 3)
  let a := 1-b-d
  have hs : a+b+d=1 := by dsimp [a]; ring
  have hp : triPoint b d (x 2) = x := repr_point x
  refine ⟨![(b-a)/2,(d-b)/2,(a-d)/2] i,x 2-1/2,![d,a,b] i,?_⟩
  rw [shape_point]
  trans triPoint b d (x 2)
  · exact hp.symm
  congr 1 <;> fin_cases i <;> simp [wb,wc,firstWeight,secondWeight] <;> linarith

theorem prism_eq_sidePrism (i : Fin 3) :
    prism = sidePrism (sideCenter i) (sideEdge i) axisDir (sideApex i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,t,q,he⟩ := has_coordinates i x
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (wedge_iff i s t q).mp (he ▸ hx)
    exact ⟨s,t,q,h₁,h₂,h₃,h₄,h₅,he⟩
  · rintro ⟨s,t,q,h₁,h₂,h₃,h₄,h₅,rfl⟩
    exact (wedge_iff i s t q).mpr ⟨h₁,h₂,h₃,h₄,h₅⟩

private theorem on_face_iff_depth_zero (i : Fin 3) (s t q : ℝ) :
    let x := sideCenter i + s • sideEdge i + t • axisDir + q • sideApex i
    x ∈ squareFace i ↔ x ∈ prism ∧ q=0 := by
  dsimp only
  rw [shape_point]
  have hr : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  fin_cases i
  · change (_ ∧ Real.sqrt 3*q/2=0) ↔ _ ∧ q=0
    simp [hr]
  · change (_ ∧ Real.sqrt 3*secondWeight s q/2 =
          Real.sqrt 3*(1-(firstWeight s q+secondWeight s q/2))) ↔ _ ∧ q=0
    have h : Real.sqrt 3*(1-(firstWeight s q+secondWeight s q/2)) -
        Real.sqrt 3*secondWeight s q/2 = Real.sqrt 3*q := by
      dsimp [firstWeight,secondWeight]; ring
    rw [eq_comm (a:=Real.sqrt 3*secondWeight s q/2), ← sub_eq_zero, h]
    simp [hr]
  · change (_ ∧ Real.sqrt 3*firstWeight s q/2 =
          Real.sqrt 3*(q+firstWeight s q/2)) ↔ _ ∧ q=0
    have h : Real.sqrt 3*(q+firstWeight s q/2)-Real.sqrt 3*firstWeight s q/2 =
        Real.sqrt 3*q := by ring
    rw [eq_comm (a:=Real.sqrt 3*firstWeight s q/2), ← sub_eq_zero, h]
    simp [hr]

theorem squareFace_eq_sideSquare (i : Fin 3) :
    squareFace i = sideSquare (sideCenter i) (sideEdge i) axisDir := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,t,q,he⟩ := has_coordinates i x
    obtain ⟨hin,rfl⟩ := (on_face_iff_depth_zero i s t q).mp (he ▸ hx)
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := (wedge_iff i s t 0).mp hin
    exact ⟨s,t,by linarith,by linarith,h₃,h₄,by simpa using he⟩
  · rintro ⟨s,t,h₁,h₂,h₃,h₄,rfl⟩
    have hp := (wedge_iff i s t 0).mpr ⟨le_rfl, by linarith, by linarith, h₃, h₄⟩
    simpa using (on_face_iff_depth_zero i s t 0).mpr ⟨hp,rfl⟩

private theorem translate_map (g : E3 ≃ᵃⁱ[ℝ] E3) (p v : E3) :
    g (p + v) = g p + g.linear v := by
  calc
    _ = g (v + p) := congrArg g (add_comm p v)
    _ = g.linear v + g p := g.toAffineEquiv.map_vadd p v
    _ = _ := add_comm _ _

theorem image_sideSquare (g : E3 ≃ᵃⁱ[ℝ] E3) (c e a : E3) :
    g '' sideSquare c e a = sideSquare (g c) (g.linear e) (g.linear a) := by
  ext x
  constructor
  · rintro ⟨_,⟨s,t,s₁,s₂,t₁,t₂,rfl⟩,rfl⟩
    exact ⟨s,t,s₁,s₂,t₁,t₂,by simp only [translate_map,map_smul]⟩
  · rintro ⟨s,t,s₁,s₂,t₁,t₂,rfl⟩
    exact ⟨_,⟨s,t,s₁,s₂,t₁,t₂,rfl⟩,by simp only [translate_map,map_smul]⟩

theorem image_sidePrism (g : E3 ≃ᵃⁱ[ℝ] E3) (c e a h : E3) :
    g '' sidePrism c e a h =
      sidePrism (g c) (g.linear e) (g.linear a) (g.linear h) := by
  ext x
  constructor
  · rintro ⟨_,⟨s,t,q,q₀,s₁,s₂,t₁,t₂,rfl⟩,rfl⟩
    exact ⟨s,t,q,q₀,s₁,s₂,t₁,t₂,by simp only [translate_map,map_smul]⟩
  · rintro ⟨s,t,q,q₀,s₁,s₂,t₁,t₂,rfl⟩
    exact ⟨_,⟨s,t,q,q₀,s₁,s₂,t₁,t₂,rfl⟩,by simp only [translate_map,map_smul]⟩

private theorem inner_three (x y : E3) :
    ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change y 0*x 0+y 1*x 1+y 2*x 2 = _
  ring

private theorem axis_coords : axisDir = (!₂[0,0,1]:E3) := by
  ext j
  fin_cases j <;> norm_num [axisDir, PiLp.single_apply] <;> decide

theorem side_frame_facts (i : Fin 3) : SideFrame (sideEdge i) axisDir (sideApex i) := by
  fin_cases i <;> constructor <;> rw [inner_three] <;>
    norm_num [axis_coords, sideEdge, sideApex, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem edge_inner_of_ne {i j : Fin 3} (ij : i ≠ j) :
    ⟪sideEdge i,sideEdge j⟫ = -(1/2:ℝ) := by
  fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim |
    rw [inner_three] <;>
    norm_num [sideEdge, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end

end PrismNecklace

namespace PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace

private theorem square_center_mem (c e a : E3) : c ∈ sideSquare c e a :=
  ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩

private theorem square_reflect {c e a z : E3} (hz : z ∈ sideSquare c e a) :
    (2:ℝ) • c-z ∈ sideSquare c e a := by
  rcases hz with ⟨s,t,s1,s2,t1,t2,rfl⟩
  exact ⟨-s,-t,by linarith,by linarith,by linarith,by linarith,by module⟩

private theorem square_bound {c e a z : E3} (ee : ⟪e,e⟫=1) (aa : ⟪a,a⟫=1)
    (hz : z ∈ sideSquare c e a) : ‖z-c‖ ≤ 2 := by
  rcases hz with ⟨s,t,s1,s2,t1,t2,rfl⟩
  rw [real_inner_self_eq_norm_sq] at ee aa
  have en : ‖e‖=1 := by nlinarith [norm_nonneg e]
  have an : ‖a‖=1 := by nlinarith [norm_nonneg a]
  have sb : |s| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have tb : |t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show c+s • e+t • a-c = s • e+t • a by abel]
  calc _ ≤ ‖s • e‖ + ‖t • a‖ := norm_add_le _ _
       _ ≤ 2 := by simpa [norm_smul,en,an] using (show |s|+|t| ≤ 2 by linarith)

private theorem square_tip (c e a : E3) : c+(1/2:ℝ)•a ∈ sideSquare c e a :=
  ⟨0,1/2,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩

private theorem square_swap (c e a : E3) : sideSquare c e a = sideSquare c a e := by
  ext z
  constructor <;> rintro ⟨s,t,s1,s2,t1,t2,h⟩ <;>
    exact ⟨t,s,t1,t2,s1,s2,by rw [h]; abel⟩

private theorem signed_edge {c e a x : E3}
    (ee : ⟪e,e⟫=1) (aa : ⟪a,a⟫=1) (ea : ⟪e,a⟫=0)
    (xx : ⟪x,x⟫=1) (ax : ⟪a,x⟫=0)
    (tip : c+(1/2:ℝ)•x ∈ sideSquare c e a) : UpToSign x e := by
  rcases tip with ⟨s,t,_,_,_,_,eq⟩
  have equality : (1/2:ℝ)•x = s•e+t•a := by simpa [add_assoc] using eq
  have inner := congrArg (fun z : E3 => ⟪a,z⟫) equality
  have ae : ⟪a,e⟫=0 := (real_inner_comm _ _).trans ea
  simp only [real_inner_smul_right,inner_add_right,aa,ax,ae,mul_zero,mul_one,zero_add] at inner
  have tz : t=0 := by linarith
  rw [tz,zero_smul,add_zero] at equality
  apply signed_unit xx ee (r:=2*s)
  calc
    x = (2:ℝ)•((1/2:ℝ)•x) := by rw [smul_smul]; norm_num
    _ = (2*s)•e := by rw [equality,smul_smul]

private theorem orth_signed {x y z : E3} (sg : UpToSign x y) (h : ⟪x,z⟫=0) :
    ⟪y,z⟫=0 := by
  rcases sg with rfl|rfl
  · exact h
  · simpa using h

theorem shared_square_frame {c d e a h f b k : E3} (F : SideFrame e a h) (J : SideFrame f b k)
    (sq : sideSquare c e a = sideSquare d f b) (ab : ⟪a,b⟫=0) :
    c = d ∧ UpToSign b e ∧ UpToSign f a ∧ UpToSign k h := by
  have centers : c=d := center_agrees (sideSquare c e a) c d
    (square_center_mem _ _ _) (fun _ => square_bound F.ee F.aa)
    (fun _ => square_reflect) (fun _ hz => sq.symm ▸ square_reflect (sq ▸ hz))
  subst d
  have be : UpToSign b e := signed_edge F.ee F.aa F.ea J.aa ab (sq.symm ▸ square_tip c f b)
  have te : ⟪e,f⟫=0 := orth_signed be ((real_inner_comm _ _).trans J.ea)
  have fTip : c+ (1/2:ℝ)•f ∈ sideSquare c a e := by
    rw [←square_swap c e a,sq,square_swap c f b]
    exact square_tip _ _ _
  have fa : UpToSign f a := signed_edge F.aa F.ee ((real_inner_comm _ _).trans F.ea) J.ee te fTip
  have ek : ⟪e,k⟫=0 := orth_signed be J.ah
  have ak : ⟪a,k⟫=0 := orth_signed fa J.eh
  exact ⟨rfl,be,fa,equal_normal_up_to_sign F.ee F.aa F.ea ek ak F.eh F.ah (J.hh.trans F.hh.symm)⟩

end PrismNecklace

namespace PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace

private theorem prism_apex (c e a h : E3) : c+h ∈ sidePrism c e a h :=
  ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩

private theorem apex_outside_square {c e a h : E3} (F : SideFrame e a h) :
    c+h ∉ sideSquare c e a := by
  rintro ⟨s,t,_,_,_,_,he⟩
  have hc : h = s•e+t•a := by simpa [add_assoc] using he
  have hi := congrArg (fun v : E3 => ⟪v,h⟫) hc
  simp only [inner_add_left,real_inner_smul_left,F.hh,F.eh,F.ah,mul_zero,add_zero] at hi
  norm_num at hi

private theorem negate_prism_edge (c e a h : E3) :
    sidePrism c (-e) a h = sidePrism c e a h := by
  ext z
  constructor <;> rintro ⟨s,t,q,hq,hs₁,hs₂,ht₁,ht₂,he⟩ <;>
    exact ⟨-s,t,q,hq,by linarith,by linarith,ht₁,ht₂,by rw [he]; module⟩

private theorem negate_prism_axis (c e a h : E3) :
    sidePrism c e (-a) h = sidePrism c e a h := by
  ext z
  constructor <;> rintro ⟨s,t,q,hq,hs₁,hs₂,ht₁,ht₂,he⟩ <;>
    exact ⟨s,-t,q,hq,hs₁,hs₂,by linarith,by linarith,by rw [he]; module⟩

/-- The common side and crossing axes determine the solid of the attached prism. -/
theorem attached_prism {c d e a h f b k : E3} (F : SideFrame e a h) (J : SideFrame f b k)
    (sq : sideSquare c e a = sideSquare d f b)
    (inter : sidePrism c e a h ∩ sidePrism d f b k = sideSquare c e a) (ab : ⟪a,b⟫=0) :
    UpToSign b e ∧ sidePrism d f b k = sidePrism c a e (-h) := by
  obtain ⟨hc,be,fa,kh⟩ := shared_square_frame F J sq ab
  subst d
  have kneg : k = -h := by
    rcases kh with hk|hk
    · subst k
      exfalso
      apply apex_outside_square F (c:=c)
      rw [←inter]
      exact ⟨prism_apex _ _ _ _,prism_apex _ _ _ _⟩
    · exact hk
  refine ⟨be,?_⟩
  rw [kneg]
  rcases fa with hf|hf <;> rcases be with hb|hb <;>
    simp only [hf,hb,negate_prism_edge,negate_prism_axis]

theorem attached_angle {u v e f : E3} (ue : UpToSign u e) (vf : UpToSign v f)
    (angle : (2*⟪e,f⟫)^2=1) : (2*⟪u,v⟫)^2=1 := by
  rcases ue with hu|hu <;> rcases vf with hv|hv <;>
    rw [hu,hv] <;> try simp only [inner_neg_left,inner_neg_right,neg_neg]
  all_goals nlinarith

end PrismNecklace

namespace PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace

abbrev PrismMotion := E3 ≃ᵃⁱ[ℝ] E3

private theorem nice_symm {g h : PrismMotion} (nice : IntersectNicely g h) : IntersectNicely h g := by
  obtain ⟨⟨i,j,inter,face⟩,orth⟩ := nice
  refine ⟨⟨j,i,?_,face.symm⟩,(real_inner_comm _ _).trans orth⟩
  exact (Set.inter_comm _ _).trans (inter.trans face.symm)

private theorem image_inner (g : PrismMotion) (u v : E3) :
    ⟪g.linear u,g.linear v⟫ = ⟪u,v⟫ := g.linearIsometryEquiv.inner_map_map u v

private theorem move_frame (g : PrismMotion) {e a h : E3} (F : SideFrame e a h) :
    SideFrame (g.linear e) (g.linear a) (g.linear h) := by
  constructor <;> rw [image_inner]
  · exact F.ee
  · exact F.aa
  · exact F.hh
  · exact F.ea
  · exact F.eh
  · exact F.ah

/-- Geometric data used from each of the three sides of the unit model. -/
structure SideDescription (c e h : Fin 3 → E3) : Prop where
  frame (i : Fin 3) : SideFrame (e i) axisDir (h i)
  face (g : PrismMotion) (i : Fin 3) :
    g '' squareFace i = sideSquare (g (c i)) (g.linear (e i)) (g.linear axisDir)
  solid (g : PrismMotion) (i : Fin 3) :
    g '' prism = sidePrism (g (c i)) (g.linear (e i)) (g.linear axisDir) (g.linear (h i))
  edgeAngle {i j : Fin 3} : i ≠ j → ⟪e i,e j⟫ = -(1/2:ℝ)

private theorem unique_neighbour {c e h : Fin 3 → E3} (data : SideDescription c e h)
    (g k : PrismMotion) (nice : IntersectNicely g k) :
    ∃ i : Fin 3, UpToSign (k.linear axisDir) (g.linear (e i)) ∧
      k '' prism = sidePrism (g (c i)) (g.linear axisDir) (g.linear (e i)) (-(g.linear (h i))) := by
  obtain ⟨⟨i,j,common,side⟩,orth⟩ := nice
  have inter := common
  rw [data.solid g i,data.solid k j,data.face g i] at inter
  rw [data.face k j,data.face g i] at side
  obtain ⟨parallel,shape⟩ := attached_prism (move_frame g (data.frame i))
    (move_frame k (data.frame j)) side.symm inter orth
  exact ⟨i,parallel,(data.solid k j).trans shape⟩

theorem half_angle_of_description {c e h : Fin 3 → E3} (data : SideDescription c e h)
    (g m k : PrismMotion) (left : IntersectNicely g m) (right : IntersectNicely m k)
    (diff : g '' prism ≠ k '' prism) : (2*⟪g.linear axisDir,k.linear axisDir⟫)^2=1 := by
  obtain ⟨i,gi,shg⟩ := unique_neighbour data m g (nice_symm left)
  obtain ⟨j,kj,shk⟩ := unique_neighbour data m k right
  have ne : i ≠ j := by
    rintro rfl
    exact diff (shg.trans shk.symm)
  apply attached_angle gi kj
  rw [image_inner,data.edgeAngle ne]
  norm_num

theorem disproof_of_side_description {c e h : Fin 3 → E3} (data : SideDescription c e h) :
    ¬ (type_of% @OMA.S_mo_452952.main) :=
  disproof_of_local_angle (half_angle_of_description data)

end PrismNecklace

open OMA.S_mo_452952
open scoped RealInnerProductSpace

namespace PrismNecklace

theorem unit_model_description : SideDescription sideCenter sideEdge sideApex where
  frame := side_frame_facts
  face g i := by rw [squareFace_eq_sideSquare i,image_sideSquare]
  solid g i := by rw [prism_eq_sidePrism i,image_sidePrism]
  edgeAngle := edge_inner_of_ne

theorem prism_chain_half_angle (g m k : PrismMotion)
    (left : IntersectNicely g m) (right : IntersectNicely m k)
    (distinct : g '' prism ≠ k '' prism) :
    (2 * ⟪g.linear axisDir, k.linear axisDir⟫)^2 = 1 :=
  half_angle_of_description unit_model_description g m k left right distinct

end PrismNecklace

/-- Daniel Asimov's intended necklace cannot close. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452952.main) :=
  PrismNecklace.disproof_of_side_description PrismNecklace.unit_model_description
