import OMAStatements.S_mo_207274

-- Problem: mo-207274 (statement written in this run, statements/mo-207274.lean)
-- Credit: @julianibarz

open Finset OMA.S_mo_207274

private theorem pref_succ (a : ℕ → ℝ) (i : ℕ) : pref a (i + 1) = pref a i + a i :=
  Finset.sum_range_succ a i

private theorem pref_mono {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) : Monotone (pref a) :=
  monotone_nat_of_le_succ fun i => by
    rw [pref_succ]
    exact le_add_of_nonneg_right (ha i)

private theorem pref_from_pieces {κ : Type*} (s : Finset κ) (idx : κ → ℕ) (w : κ → ℝ)
    (a : ℕ → ℝ) {N t : ℕ} (ht : t ≤ N)
    (hm : ∀ i < N, ∑ k ∈ s, (if idx k = i then w k else 0) = a i) :
    pref a t = ∑ k ∈ s, (if idx k < t then w k else 0) := by
  unfold pref
  calc
    _ = ∑ i ∈ range t, ∑ k ∈ s, (if idx k = i then w k else 0) :=
      sum_congr rfl fun i hi => (hm i (lt_of_lt_of_le (mem_range.mp hi) ht)).symm
    _ = ∑ k ∈ s, ∑ i ∈ range t, (if idx k = i then w k else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      simp only [sum_ite_eq, mem_range]

private theorem clipped_sub (L U t : ℝ) (hLU : L ≤ U) :
    min U t - min L t = max 0 (min U t - L) := by
  by_cases h : t ≤ L
  · rw [min_eq_right (h.trans hLU), min_eq_right h, sub_self,
      max_eq_left (sub_nonpos.mpr h)]
  · have h' := le_of_not_ge h
    rw [min_eq_left h', max_eq_right (sub_nonneg.mpr (le_min hLU h'))]

-- The length of the intersection of the two intervals, expressed using minima.
private noncomputable def overlap (L U l u : ℝ) : ℝ :=
  (min U u - min L u) - (min U l - min L l)

private theorem overlap_nonneg {L U l u : ℝ} (hLU : L ≤ U) (hlu : l ≤ u) :
    0 ≤ overlap L U l u := by
  unfold overlap
  rw [clipped_sub _ _ _ hLU, clipped_sub _ _ _ hLU]
  exact sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right (min_le_min_left U hlu) L))

private theorem overlap_eq_zero {L U l u : ℝ} (hLU : L ≤ U) (hlu : l ≤ u)
    (h : U ≤ l) : overlap L U l u = 0 := by
  simp [overlap, min_eq_left (h.trans hlu), min_eq_left (hLU.trans (h.trans hlu)),
    min_eq_left h, min_eq_left (hLU.trans h)]

private theorem overlap_swap (L U l u : ℝ) : overlap L U l u = overlap l u L U := by
  unfold overlap
  rw [min_comm u U, min_comm u L, min_comm l U, min_comm l L]
  ring

private theorem sum_steps (c : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (c (j + 1) - c j) = c n - c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

private theorem overlap_sum (b : ℕ → ℝ) (n : ℕ) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ pref b n) :
    ∑ j ∈ range n, overlap L U (pref b j) (pref b (j + 1)) = U - L := by
  have hzero : pref b 0 = 0 := by simp [pref]
  let c (k : ℕ) := min U (pref b k) - min L (pref b k)
  change (∑ j ∈ range n, (c (j + 1) - c j)) = U - L
  rw [sum_steps c n]
  dsimp [c]
  rw [hzero, min_eq_left hU, min_eq_left (hLU.trans hU),
    min_eq_right (hL.trans hLU), min_eq_right hL, sub_self, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_207274.main := by
  classical
  intro m n x y f g hx hy hf hg hxmono hymono D hD
  let a (i : ℕ) := -x i * f i
  let b (j : ℕ) := y j * g j
  change Pieces m n x y f g D ↔ pref a m = pref b n ∧ diameter m n x y a b ≤ D
  constructor
  · rintro ⟨s, I, J, p, q, hpiece, hrows, hcols⟩
    let w (k : ℕ × ℕ) := -x (I k) * p k
    have hw (k : ℕ × ℕ) (hk : k ∈ s) : 0 ≤ w k :=
      mul_nonneg (neg_nonneg.mpr (hx _).le) (hpiece k hk).2.2.1
    have hbalance (k : ℕ × ℕ) (hk : k ∈ s) : w k = y (J k) * q k := by
      dsimp [w]
      linarith only [(hpiece k hk).2.2.2.2.1]
    have ha (i : ℕ) (hi : i < m) : ∑ k ∈ s, (if I k = i then w k else 0) = a i := by
      dsimp only [a]
      rw [← hrows i hi, Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      by_cases h : I k = i <;> simp [h, w]
    have hb (j : ℕ) (hj : j < n) : ∑ k ∈ s, (if J k = j then w k else 0) = b j := by
      dsimp only [b]
      rw [← hcols j hj, Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      by_cases h : J k = j <;> simp [h, hbalance k hk]
    have pa {t : ℕ} (ht : t ≤ m) := pref_from_pieces s I w a ht ha
    have pb {t : ℕ} (ht : t ≤ n) := pref_from_pieces s J w b ht hb
    refine ⟨?_, ?_⟩
    · rw [pa le_rfl, pb le_rfl]
      apply sum_congr rfl
      intro k hk
      simp [(hpiece k hk).1, (hpiece k hk).2.1]
    · have hcut (i j : ℕ) (hi : i < m) (hj : j < n) (hbad : D < y j - x i) :
          pref a (i + 1) ≤ pref b j := by
        rw [pa (Nat.succ_le_of_lt hi), pb (Nat.le_of_lt hj)]
        apply sum_le_sum
        intro k hk
        obtain ⟨hIm, hJn, _, _, _, hdist⟩ := hpiece k hk
        by_cases hI : I k < i + 1
        · have hJ : J k < j := by
            by_contra! hji
            have hxx := hxmono (I k) hIm i hi (by omega)
            have hyy := hymono j hj (J k) hJn hji
            linarith only [hxx, hyy, hdist, hbad]
          simp [hI, hJ]
        · by_cases hJ : J k < j
          · simpa [hI, hJ] using hw k hk
          · simp [hI, hJ]
      unfold diameter
      apply max'_le
      intro u hu
      unfold thresholds at hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hD
      · rcases mem_image.mp hu with ⟨⟨i, j⟩, hij, rfl⟩
        simp only [mem_filter, mem_product, mem_range] at hij
        exact le_of_not_gt fun h => (not_lt_of_ge (hcut i j hij.1.1 hij.1.2 h)) hij.2
  · rintro ⟨htotal, hdiam⟩
    have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (neg_nonneg.mpr (hx i).le) (hf i)
    have hb (j : ℕ) : 0 ≤ b j := mul_nonneg (hy j).le (hg j)
    have hma := pref_mono ha
    have hmb := pref_mono hb
    have hdist (i j : ℕ) (hi : i < m) (hj : j < n) (h : pref b j < pref a (i + 1)) :
        y j - x i ≤ D := by
      have hmem : y j - x i ∈ thresholds m n x y a b := by
        unfold thresholds
        apply mem_insert_of_mem
        exact mem_image.mpr ⟨(i, j), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, h⟩, rfl⟩
      exact (le_max' _ _ hmem).trans hdiam
    let w (k : ℕ × ℕ) :=
      overlap (pref a k.1) (pref a (k.1 + 1)) (pref b k.2) (pref b (k.2 + 1))
    have hwnonneg (k : ℕ × ℕ) : 0 ≤ w k :=
      overlap_nonneg (hma (Nat.le_succ _)) (hmb (Nat.le_succ _))
    have hwzero (i j : ℕ) (hi : i < m) (hj : j < n) (hbad : ¬ y j - x i ≤ D) :
        w (i, j) = 0 :=
      overlap_eq_zero (hma (Nat.le_succ i)) (hmb (Nat.le_succ j))
        (le_of_not_gt fun h => hbad (hdist i j hi hj h))
    have hrow (i : ℕ) (hi : i < m) : ∑ j ∈ range n, w (i, j) = a i := by
      have hL : 0 ≤ pref a i := sum_nonneg fun k _ => ha k
      have hU : pref a (i + 1) ≤ pref b n :=
        htotal ▸ hma (Nat.succ_le_of_lt hi)
      change ∑ j ∈ range n, overlap (pref a i) (pref a (i + 1)) (pref b j)
        (pref b (j + 1)) = a i
      rw [overlap_sum b n hL (hma (Nat.le_succ i)) hU, pref_succ]
      ring
    have hcol (j : ℕ) (hj : j < n) : ∑ i ∈ range m, w (i, j) = b j := by
      have hL : 0 ≤ pref b j := sum_nonneg fun k _ => hb k
      have hU : pref b (j + 1) ≤ pref a m :=
        htotal.symm ▸ hmb (Nat.succ_le_of_lt hj)
      have hswap (i : ℕ) : w (i, j) = overlap (pref b j) (pref b (j + 1))
          (pref a i) (pref a (i + 1)) := overlap_swap _ _ _ _
      simp_rw [hswap]
      rw [overlap_sum a m hL (hmb (Nat.le_succ j)) hU, pref_succ]
      ring
    let s := ((range m) ×ˢ (range n)).filter (fun k => y k.2 - x k.1 ≤ D)
    have hsum (P : ℕ × ℕ → Prop) [DecidablePred P] :
        (∑ k ∈ s, (if P k then w k else 0)) =
          ∑ k ∈ (range m) ×ˢ (range n), (if P k then w k else 0) := by
      apply sum_subset (filter_subset _ _)
      intro k hk hks
      have hk' := mem_product.mp hk
      have hn : ¬ y k.2 - x k.1 ≤ D := fun h => hks (mem_filter.mpr ⟨hk, h⟩)
      simp [hwzero k.1 k.2 (mem_range.mp hk'.1) (mem_range.mp hk'.2) hn]
    refine ⟨s, Prod.fst, Prod.snd, fun k => w k / -x k.1, fun k => w k / y k.2,
      ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ hk
      have hs : (i < m ∧ j < n) ∧ y j - x i ≤ D := by
        simpa only [s, mem_filter, mem_product, mem_range] using hk
      have hxi := neg_pos.mpr (hx i)
      refine ⟨hs.1.1, hs.1.2, div_nonneg (hwnonneg _) hxi.le,
        div_nonneg (hwnonneg _) (hy j).le, ?_, hs.2⟩
      have hp := mul_div_cancel₀ (w (i, j)) hxi.ne'
      have hq := mul_div_cancel₀ (w (i, j)) (hy j).ne'
      change x i * (w (i, j) / -x i) + y j * (w (i, j) / y j) = 0
      linear_combination hq - hp
    · intro i hi
      change (∑ k ∈ s, (if k.1 = i then w k / -x k.1 else 0)) = f i
      have hmarg : ∑ k ∈ s, (if k.1 = i then w k else 0) = a i := by
        rw [hsum (fun k => k.1 = i), sum_product]
        calc
          _ = ∑ r ∈ range m, (if r = i then ∑ j ∈ range n, w (r, j) else 0) := by
            apply sum_congr rfl
            intro r hr
            by_cases he : r = i <;> simp [he]
          _ = _ := by rw [sum_ite_eq', if_pos (mem_range.mpr hi), hrow i hi]
      calc
        _ = (∑ k ∈ s, (if k.1 = i then w k else 0)) / -x i := by
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro k hk
          by_cases he : k.1 = i <;> simp [he]
        _ = _ := by
          rw [hmarg]
          apply (div_eq_iff (neg_pos.mpr (hx i)).ne').2
          dsimp [a]
          ring
    · intro j hj
      change (∑ k ∈ s, (if k.2 = j then w k / y k.2 else 0)) = g j
      have hmarg : ∑ k ∈ s, (if k.2 = j then w k else 0) = b j := by
        rw [hsum (fun k => k.2 = j), sum_product_right]
        calc
          _ = ∑ r ∈ range n, (if r = j then ∑ i ∈ range m, w (i, r) else 0) := by
            apply sum_congr rfl
            intro r hr
            by_cases he : r = j <;> simp [he]
          _ = _ := by rw [sum_ite_eq', if_pos (mem_range.mpr hj), hcol j hj]
      calc
        _ = (∑ k ∈ s, (if k.2 = j then w k else 0)) / y j := by
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro k hk
          by_cases he : k.2 = j <;> simp [he]
        _ = _ := by
          rw [hmarg]
          apply (div_eq_iff (hy j).ne').2
          dsimp [b]
          ring
