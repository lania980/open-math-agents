import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

/-!
# Counting projected sums in whole blocks

The anchored injection and the unrounded residue bound below come from the
merged nine-point reduction Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.
Its capacity bound applies to all moduli, divisors, and cardinalities.
Here it is combined with a product injection on the fibers of the powerset.
Choosing the anchor inside a large residue class forces every count into
blocks of the same size and strengthens the total bound after division.
-/

-- Credit: @csjune
open Finset Arxiv.«2607.08366»
namespace OMA.FonollosaRounded

/-- The multiplicity vector of a word supported on A records its exact length and sum. -/
theorem word_counts {N : ℕ} (A : Finset (ZMod N)) (w : List (ZMod N))
    (hs : ∀ x∈w, x∈A) :
    (∑ x∈A,w.count x)=w.length ∧ (∑ x∈A,(w.count x : ZMod N)*x)=w.sum := by
  induction w with
  | nil => simp
  | cons z w ih =>
    have hz : z∈A := hs z (by simp)
    obtain ⟨h₁,h₂⟩ := ih fun x hx => hs x (by simp [hx])
    constructor
    · simp only [List.count_cons,List.length_cons,beq_iff_eq,Finset.sum_add_distrib,h₁]
      simp [hz]
    · simp only [List.count_cons,List.sum_cons,beq_iff_eq,Nat.cast_add,add_mul,
        Finset.sum_add_distrib,h₂]
      simp [apply_ite,ite_mul,hz,add_comm]

private theorem sum_elements {N : ℕ} (S : Finset (ZMod N)) :
    S.toList.sum = ∑ x ∈ S, x := by
  calc S.toList.sum = (S.toList.map id).sum := by simp
       _ = ∑ x ∈ S.toList.toFinset, id x := (List.sum_toFinset id S.nodup_toList).symm
       _ = _ := by simp

private theorem anchor_cancel {N : ℕ} {A S T : Finset (ZMod N)} {a : ZMod N} (ok : IsValidMod A)
    (ha : a∈A) (hS : S⊆A.erase a) (hT : T⊆A.erase a) (hle : T.card≤S.card)
    (he : ∑ x∈S, (x-a) = ∑ x∈T, (x-a)) : S=T := by
  classical
  have sa : S⊆A := fun x hx => (mem_erase.mp (hS hx)).2
  have ta : T⊆A := fun x hx => (mem_erase.mp (hT hx)).2
  let w := (A \ S).toList ++ T.toList ++ List.replicate (S.card-T.card) a
  have within : ∀ x∈w, x∈A := by
    intro x hx
    simp only [w,List.mem_append,Finset.mem_toList] at hx
    rcases hx with (h | h) | h
    · exact (mem_sdiff.mp h).1
    · exact ta h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact ha
  obtain ⟨sizes,sums⟩ := word_counts A w within
  have len : w.length=A.card := by
    simp only [w,List.length_append,List.length_replicate,Finset.length_toList]
    have := card_sdiff_add_card_eq_card sa
    omega
  have tot : w.sum=∑ x∈A,x := by
    simp only [w,List.sum_append,List.sum_replicate,sum_elements,nsmul_eq_mul,Nat.cast_sub hle]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
    have union := Finset.sum_sdiff sa (f:=fun x => x)
    linear_combination union - he
  apply eq_of_subset_of_card_le _ hle
  intro x hx
  by_contra h
  have xne := (mem_erase.mp (hS hx)).1
  have absent : x ∉ w := by
    simp only [w,List.mem_append,mem_toList,List.mem_replicate,mem_sdiff]
    tauto
  have contradiction := ok (fun x => w.count x) (sizes.trans len) (sums.trans tot) x (sa hx)
  simp [List.count_eq_zero_of_not_mem absent] at contradiction

theorem anchor_injective {N : ℕ} (A : Finset (ZMod N)) (ok : IsValidMod A) (a : ZMod N)
    (ha : a∈A) {S T : Finset (ZMod N)} (hS : S⊆A.erase a) (hT : T⊆A.erase a)
    (he : ∑ x∈S, (x-a) = ∑ x∈T, (x-a)) : S=T := by
  rcases le_total T.card S.card with le | le
  · exact anchor_cancel ok ha hS hT le he
  · exact (anchor_cancel ok ha hT hS le he.symm).symm

theorem projection_capacity {N d : ℕ} [NeZero N] (hd : d ∣ N) (hdpos : 0 < d)
    (A : Finset (ZMod N)) (ok : IsValidMod A) (a : ZMod N) (ha : a ∈ A) (r : ℕ) :
    ((A.erase a).powerset.filter (fun S => ((∑ x ∈ S, (x-a)).val % d) = r)).card ≤ N / d := by
  classical
  let f (S : Finset (ZMod N)) := (∑ x∈S, (x-a))
  let B := (A.erase a).powerset.filter (fun S => (f S).val % d = r)
  change B.card ≤ N/d
  rw [← card_range (N/d)]
  apply card_le_card_of_injOn (fun S => (f S).val/d)
  · intro S _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    rw [Nat.div_mul_cancel hd]
    exact ZMod.val_lt _
  · intro S hs T ht eq
    obtain ⟨ps,rs⟩ := mem_filter.mp hs
    obtain ⟨pt,rt⟩ := mem_filter.mp ht
    apply anchor_injective A ok a ha (mem_powerset.mp ps) (mem_powerset.mp pt)
    apply ZMod.val_injective
    have mul_eq := congrArg (fun z => d*z) eq
    change (f S).val=(f T).val
    have s := Nat.div_add_mod (f S).val d
    have t := Nat.div_add_mod (f T).val d
    change d*((f S).val/d)=d*((f T).val/d) at mul_eq
    omega

/-- Within each color class, adding an arbitrary subset of B multiplies the
number of occupied places by 2^|B|. Capacity must be rounded before summing. -/
theorem rounded_capacity {α : Type*} [DecidableEq α] {d M : ℕ} (B C : Finset α)
    (sep : Disjoint B C) (q : Finset α → Fin d)
    (same : ∀ U ⊆ B, ∀ V ⊆ C, q (U ∪ V) = q V)
    (cap : ∀ r, ((B ∪ C).powerset.filter (fun S => q S = r)).card ≤ M) :
    2 ^ C.card ≤ d * (M / 2 ^ B.card) := by
  classical
  let F (r : Fin d) := C.powerset.filter (fun S => q S = r)
  have recover {U V : Finset α} (u : U ⊆ B) (v : V ⊆ C) :
      (U ∪ V) ∩ B = U ∧ (U ∪ V) ∩ C = V := by
    have vb : Disjoint V B := (sep.mono_right v).symm
    have uc : Disjoint U C := sep.mono_left u
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr u,
        Finset.disjoint_iff_inter_eq_empty.mp vb, union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr v,
        Finset.disjoint_iff_inter_eq_empty.mp uc, empty_union]
  have bound (r : Fin d) : (F r).card ≤ M / 2 ^ B.card := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ B.card)).mpr
    have pack : (B.powerset ×ˢ F r).card ≤ ((B ∪ C).powerset.filter fun S => q S = r).card := by
      apply Finset.card_le_card_of_injOn (fun z : Finset α × Finset α => z.1 ∪ z.2)
      · rintro ⟨U,V⟩ hz
        obtain ⟨hU,hV⟩ := mem_product.mp hz
        obtain ⟨hV,eq⟩ := mem_filter.mp hV
        have u := mem_powerset.mp hU
        have v := mem_powerset.mp hV
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union u v),(same U u V v).trans eq⟩
      · rintro ⟨U,V⟩ hz ⟨U',V'⟩ hz' eq
        obtain ⟨hU,hV⟩ := mem_product.mp hz
        obtain ⟨hU',hV'⟩ := mem_product.mp hz'
        have p := recover (mem_powerset.mp hU) (mem_powerset.mp (mem_filter.mp hV).1)
        have p' := recover (mem_powerset.mp hU') (mem_powerset.mp (mem_filter.mp hV').1)
        change U ∪ V = U' ∪ V' at eq
        rw [eq] at p
        exact Prod.ext (p.1.symm.trans p'.1) (p.2.symm.trans p'.2)
    rw [card_product, card_powerset] at pack
    rw [Nat.mul_comm]
    exact pack.trans (cap r)
  have count : ∑ r : Fin d, (F r).card = C.powerset.card := by
    exact (card_eq_sum_card_fiberwise (f := q) (t := univ) (fun _ _ => mem_univ _)).symm
  calc
    2 ^ C.card = ∑ r : Fin d, (F r).card := by rw [count, card_powerset]
    _ ≤ ∑ _ : Fin d, M / 2 ^ B.card := sum_le_sum fun r _ => bound r
    _ = d * (M / 2 ^ B.card) := by simp

/-- If c points have the same image modulo d, their c−1 non-anchor coordinates
are invisible after projection. Counting whole blocks strengthens the ordinary bound. -/
theorem congruent_capacity {N d c : ℕ} [NeZero N] (hd : d ∣ N) (hdpos : 0 < d)
    (A D : Finset (ZMod N)) (hD : D ⊆ A) (size : D.card = c) (hc : 0 < c)
    (congruent : ∀ x ∈ D, ∀ y ∈ D, x.val % d = y.val % d)
    (valid : IsValidMod A) :
    2 ^ (A.card - c) ≤ d * (N / d / 2 ^ (c - 1)) := by
  classical
  let : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < D.card by simpa only [size] using hc)
  let B := D.erase a
  let C := (A.erase a) \ B
  have bsub : B ⊆ A.erase a := Finset.erase_subset_erase a hD
  have sep : Disjoint B C := Finset.disjoint_sdiff
  have cover : B ∪ C = A.erase a := Finset.union_sdiff_of_subset bsub
  let phi := ZMod.castHom hd (ZMod d)
  have residue (x : ZMod N) : (phi x).val = x.val % d := by
    simp only [phi, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  let q (S : Finset (ZMod N)) : Fin d :=
    ⟨(∑ x ∈ S, (x - a)).val % d, Nat.mod_lt _ hdpos⟩
  have same (U : Finset (ZMod N)) (u : U ⊆ B) (V : Finset (ZMod N)) (v : V ⊆ C) :
      q (U ∪ V) = q V := by
    have zero : ∑ x ∈ U, phi (x - a) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [map_sub, sub_eq_zero]
      apply ZMod.val_injective
      rw [residue, residue]
      exact congruent x (Finset.mem_erase.mp (u hx)).2 a ha
    apply Fin.ext
    change (∑ x ∈ U ∪ V, (x - a)).val % d = (∑ x ∈ V, (x - a)).val % d
    rw [← residue, ← residue, Finset.sum_union (sep.mono u v), map_add, map_sum phi, zero, zero_add]
  have bound (r : Fin d) :
      ((B ∪ C).powerset.filter (fun S => q S = r)).card ≤ N / d := by
    rw [cover]
    simpa only [q, Fin.ext_iff] using projection_capacity hd hdpos A valid a (hD ha) r.val
  have bcard : B.card = c - 1 := by
    change (D.erase a).card = c - 1
    rw [Finset.card_erase_of_mem ha, size]
  have acard := Finset.card_erase_of_mem (hD ha)
  have cle := Finset.card_le_card hD
  have ccard : C.card = A.card - c := by
    change ((A.erase a) \ B).card = A.card - c
    rw [Finset.card_sdiff_of_subset bsub, bcard, acard]
    omega
  simpa only [ccard, bcard] using rounded_capacity B C sep q same bound

/-- With more than d(c−1) points some congruence class contains c of them. -/
theorem large_class_capacity {N d c : ℕ} [NeZero N] (hd : d ∣ N) (hdpos : 0 < d)
    (A : Finset (ZMod N)) (hc : 0 < c) (large : d * (c - 1) < A.card)
    (valid : IsValidMod A) :
    2 ^ (A.card - c) ≤ d * (N / d / 2 ^ (c - 1)) := by
  classical
  let f (x : ZMod N) : Fin d := ⟨x.val % d, Nat.mod_lt _ hdpos⟩
  have occupied := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := A) (t := (Finset.univ : Finset (Fin d))) (f := f) (n := c - 1)
    (fun _ _ => Finset.mem_univ _) (by simpa only [Finset.card_univ, Fintype.card_fin] using large)
  obtain ⟨r, _, more⟩ := occupied
  have size_le : c ≤ (A.filter fun x => f x = r).card := by omega
  obtain ⟨D, sub, size⟩ := Finset.exists_subset_card_eq size_le
  apply congruent_capacity hd hdpos A D (sub.trans (Finset.filter_subset _ _)) size hc _ valid
  intro x hx y hy
  exact congrArg Fin.val ((Finset.mem_filter.mp (sub hx)).2.trans (Finset.mem_filter.mp (sub hy)).2.symm)

/-- For 6t points and a modulus divisible by three, rounding the outside
subset count forces two extra blocks of size 2 ^ (2t−1). -/
theorem six_levels {N t : ℕ} [NeZero N] (ht : 0 < t) (hd : 3 ∣ N)
    (A : Finset (ZMod N)) (card : A.card = 6 * t) (valid : IsValidMod A) :
    2 ^ (6 * t - 1) + 2 ^ (2 * t) ≤ N := by
  have projected := large_class_capacity (d := 3) (c := 2 * t) hd (by decide) A
    (by omega) (by omega) valid
  have outside : 6 * t - 2 * t = 4 * t := by omega
  have enough : 2 ^ (4 * t) ≤ 3 * (N / 3 / 2 ^ (2 * t - 1)) := by
    simpa only [card, outside] using projected
  let p := 2 ^ (2 * t - 1)
  let q := N / 3 / p
  have one : 2 ^ (4 * t) % 3 = 1 := by
    have h := (show (2 ^ 4 : ℕ) ≡ 1 [MOD 3] by decide).pow t
    simpa only [Nat.ModEq, ← pow_mul, one_pow, Nat.reduceMod] using h
  have rounded : 2 ^ (4 * t) + 2 ≤ 3 * q := by
    change 2 ^ (4 * t) ≤ 3 * q at enough
    omega
  have exp : 4 * t + (2 * t - 1) = 6 * t - 1 := by omega
  have succ : (2 * t - 1) + 1 = 2 * t := by omega
  have high : 2 * p = 2 ^ (2 * t) := by
    change 2 * 2 ^ (2 * t - 1) = 2 ^ (2 * t)
    rw [Nat.mul_comm, ← pow_succ, succ]
  calc
    2 ^ (6 * t - 1) + 2 ^ (2 * t) = (2 ^ (4 * t) + 2) * p := by
      rw [Nat.add_mul, high, ← exp, pow_add]
    _ ≤ 3 * q * p := Nat.mul_le_mul_right p rounded
    _ = 3 * (q * p) := Nat.mul_assoc _ _ _
    _ ≤ 3 * (N / 3) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = N := Nat.mul_div_cancel' hd

end OMA.FonollosaRounded

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3.H1 := by
  intro n N pos A card valid d c hd divides hc crowded
  let : NeZero N := ⟨pos.ne'⟩
  subst n
  exact OMA.FonollosaRounded.large_class_capacity divides hd A hc crowded valid
