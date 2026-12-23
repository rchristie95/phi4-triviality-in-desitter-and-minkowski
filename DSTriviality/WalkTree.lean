import DSTriviality.WalkFacts

/-!
# The tree bound and its one-bubble error

* `walk_tree`: `|U₄| ≤ 6 ∑ λ G G G G`.
* `walk_S`: the difference is at most `18 λ²` times the three one-bubble sums.

Both hold for every finite lattice with symmetric ferromagnetic couplings, with no further hypothesis.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Walk

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J v : Matrix ι ι ℝ}

lemma gE_symm (b : ι → ℝ) (K : Matrix ι ι ℝ) (x y : ι) : gE lam b K x y = gE lam b K y x := by
  unfold gE; rw [S2_symm]

lemma wks_lin (I : ι → ι → ℝ≥0∞) (x y : ι) (c : ι → ℝ≥0∞) {F : ι → (ι → ℝ) → ℝ≥0∞} (hF : ∀ w, Measurable (F w)) :
    wks I x y (fun t => ∑ w, c w * F w t) = ∑ w, c w * wks I x y (F w) := by
  rw [wks_sum I x y _ fun w => (hF w).const_mul _]
  exact Finset.sum_congr rfl fun w _ => wks_mul I x y (hF w) _

section
variable (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm)
include hl hJ hs

lemma gE_shb_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) : gE lam (shb lam b t) J x y ≤ gE lam b J x y :=
  ENNReal.ofReal_le_ofReal (S2_shb_le hl hJ hs b ht x y)

/-- (1) in `[0, ∞]`. -/
lemma dE_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) :
    dE lam b J t x y ≤ ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b J y w) * ENNReal.ofReal (t w) := by
  refine (ENNReal.ofReal_le_ofReal (S2_shb_ge hl hJ hs b ht x y)).trans (le_of_eq ?_)
  have n := S2_nonneg (b := b) hl hJ
  have nn : ∀ w, 0 ≤ lam w * t w * (S2 lam b J x w * S2 lam b J y w) := fun w =>
    mul_nonneg (mul_nonneg (hl w).le (ht w)) (mul_nonneg (n _ _) (n _ _))
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_sum_of_nonneg fun w _ => nn w, Finset.mul_sum, ENNReal.ofReal_ofNat]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold gE
  rw [ENNReal.ofReal_mul (mul_nonneg (hl w).le (ht w)), ENNReal.ofReal_mul (hl w).le, ENNReal.ofReal_mul (n _ _)]
  ring

/-! ### Cutting -/

/-- Local time at `w`, integrated: the walk is cut at `w`. -/
lemma cut_eq (b : ι → ℝ) (x w y : ι) : wks (Je J) x y (fun t => ENNReal.ofReal (t w) * zE lam b J t)
    = wks (Je J) x w (fun t => zE lam b J t * gE lam (shb lam b t) J w y) := by
  rw [wks_cut _ _ _ _ (zE_meas b)]
  exact wks_congr _ _ _ fun t _ => rep2_shift hl hJ hs b t w y

lemma zg_le (b : ι → ℝ) (x w y : ι) : wks (Je J) x w (fun t => zE lam b J t * gE lam (shb lam b t) J w y)
    ≤ gE lam b J x w * gE lam b J w y := by
  rw [rep2 hl hJ hs b x w, mul_comm, ← wks_mul _ _ _ (zE_meas b)]
  refine wks_mono _ _ _ fun t ht => ?_
  rw [mul_comm]
  exact mul_le_mul_left (gE_shb_le hl hJ hs b ht w y) _

lemma cut_le (b : ι → ℝ) (x w y : ι) : wks (Je J) x y (fun t => ENNReal.ofReal (t w) * zE lam b J t)
    ≤ gE lam b J x w * gE lam b J w y := (cut_eq hl hJ hs b x w y).trans_le (zg_le hl hJ hs b x w y)

/-- The lower bound for one cut. -/
lemma cut_ge (b : ι → ℝ) (x w y : ι) : gE lam b J x w * gE lam b J w y
    ≤ wks (Je J) x y (fun t => ENNReal.ofReal (t w) * zE lam b J t)
      + ∑ z, 2 * ENNReal.ofReal (lam z) * (gE lam b J w z * gE lam b J y z) * (gE lam b J x z * gE lam b J z w) := by
  rw [cut_eq hl hJ hs]
  have e : gE lam b J x w * gE lam b J w y = wks (Je J) x w (fun t => gE lam b J w y * zE lam b J t) := by
    rw [wks_mul _ _ _ (zE_meas b), ← rep2 hl hJ hs, mul_comm]
  rw [e]
  have m : ∀ z, Measurable fun t : ι → ℝ => ENNReal.ofReal (t z) * zE lam b J t := fun z => time_meas z (zE_meas b)
  calc _ ≤ wks (Je J) x w (fun t => zE lam b J t * gE lam (shb lam b t) J w y
        + ∑ z, 2 * ENNReal.ofReal (lam z) * (gE lam b J w z * gE lam b J y z) * (ENNReal.ofReal (t z) * zE lam b J t)) := by
        refine wks_mono _ _ _ fun t ht => ?_
        rw [gE_split hl hJ hs b ht w y, add_mul, mul_comm]
        refine add_le_add le_rfl ((mul_le_mul_left (dE_le hl hJ hs b ht w y) _).trans (le_of_eq ?_))
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
        rw [wks_add _ _ _ (F := fun t => zE lam b J t * gE lam (shb lam b t) J w y) ((zE_meas b).mul (gE_meas b w y))
          (Finset.measurable_fun_sum _ fun z _ => (m z).const_mul _), wks_lin _ _ _ _ m]
        exact add_le_add le_rfl (Finset.sum_le_sum fun z _ => mul_le_mul_right (cut_le hl hJ hs b x z w) _)

/-- Two local times. -/
lemma cut_two (b : ι → ℝ) (x w z y : ι) :
    wks (Je J) x y (fun t => ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t))
      ≤ gE lam b J x w * (gE lam b J w z * gE lam b J z y) + gE lam b J x z * gE lam b J z w * gE lam b J w y := by
  rw [wks_cut _ _ _ _ (time_meas z (zE_meas b))]
  have m : Measurable fun t : ι → ℝ => ENNReal.ofReal (t z) * zE lam b J t := time_meas z (zE_meas b)
  calc _ ≤ wks (Je J) x w (fun t => gE lam b J w z * gE lam b J z y * zE lam b J t
        + gE lam b J w y * (ENNReal.ofReal (t z) * zE lam b J t)) := by
        refine wks_mono _ _ _ fun t ht => ?_
        have e : wks (Je J) w y (fun t' => ENNReal.ofReal ((t + t') z) * zE lam b J (t + t'))
            = zE lam b J t * wks (Je J) w y (fun t' => ENNReal.ofReal (t' z) * zE lam (shb lam b t) J t')
              + ENNReal.ofReal (t z) * (zE lam b J t * gE lam (shb lam b t) J w y) := by
          rw [← rep2_shift hl hJ hs b t w y, ← wks_mul _ _ _ (time_meas z (zE_meas _)),
            ← wks_mul _ _ _ (shift_meas' (zE_meas b) t), ← wks_add _ _ _ ((time_meas z (zE_meas _)).const_mul _)
              ((shift_meas' (zE_meas b) t).const_mul _)]
          refine wks_congr _ _ _ fun t' ht' => ?_
          rw [Pi.add_apply, ENNReal.ofReal_add (ht z) (ht' z), zE_add hl]; ring
        rw [e]
        refine add_le_add ?_ ?_
        · rw [mul_comm]
          exact mul_le_mul_left ((cut_le hl hJ hs _ w z y).trans
            (mul_le_mul' (gE_shb_le hl hJ hs b ht w z) (gE_shb_le hl hJ hs b ht z y))) _
        · rw [← mul_assoc, mul_comm]
          exact mul_le_mul_left (gE_shb_le hl hJ hs b ht w y) _
    _ ≤ _ := by
        rw [wks_add _ _ _ ((zE_meas b).const_mul _) (m.const_mul _), wks_mul _ _ _ (zE_meas b), wks_mul _ _ _ m,
          ← rep2 hl hJ hs]
        refine add_le_add (le_of_eq (mul_comm _ _)) ?_
        rw [mul_comm]
        exact mul_le_mul_left (cut_le hl hJ hs b x z w) _

/-! ### The tree bound -/

/-- One channel of the tree bound. -/
lemma tree_channel (b : ι → ℝ) (x j k l : ι) : wks (Je J) x j (fun t => zE lam b J t * dE lam b J t k l)
    ≤ ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * (gE lam b J x w * gE lam b J w j) := by
  have m : ∀ z, Measurable fun t : ι → ℝ => ENNReal.ofReal (t z) * zE lam b J t := fun z => time_meas z (zE_meas b)
  calc _ ≤ wks (Je J) x j (fun t => ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w)
          * (ENNReal.ofReal (t w) * zE lam b J t)) := by
        refine wks_mono _ _ _ fun t ht => ?_
        rw [mul_comm]
        refine (mul_le_mul_left (dE_le hl hJ hs b ht k l) _).trans (le_of_eq ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
        rw [wks_lin _ _ _ _ m]
        exact Finset.sum_le_sum fun w _ => mul_le_mul_right (cut_le hl hJ hs b x w j) _

lemma tree_E (b : ι → ℝ) (x j k l : ι) : uE lam b J x j k l
    ≤ ∑ w, 6 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b J j w * gE lam b J k w * gE lam b J l w) := by
  rw [repU hl hJ hs]
  refine (add_le_add (add_le_add (tree_channel hl hJ hs b x j k l) (tree_channel hl hJ hs b x k j l))
    (tree_channel hl hJ hs b x l j k)).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [gE_symm b J w j, gE_symm b J w k, gE_symm b J w l]; ring

/-- **The tree bound**, `|U₄| ≤ 6 ∑ λ G G G G`. -/
theorem walk_tree (b : ι → ℝ) (x j k l : ι) :
    -U4 lam b J x j k l ≤ ∑ w, 6 * lam w * (S2 lam b J x w * S2 lam b J j w * S2 lam b J k w * S2 lam b J l w) := by
  have n := S2_nonneg (b := b) hl hJ
  have h := tree_E hl hJ hs b x j k l
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (n x y)
  have cl : ∀ w, ((lam w).toNNReal : ℝ) = lam w := fun w => Real.coe_toNNReal _ (hl w).le
  simp only [uE, gE, ENNReal.ofReal] at h
  norm_cast at h
  have h' := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 h)
  push_cast [c, cl] at h'
  exact h'

/-! ### The one-bubble error -/

/-- `G(k,l) - G_t(k,l)` to second order in the local times. -/
lemma second_order (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (k l : ι) :
    ∑ w, 2 * lam w * t w * (S2 lam b J k w * S2 lam b J l w)
      ≤ S2 lam b J k l - S2 lam (shb lam b t) J k l
        + ∑ w, ∑ z, 2 * lam w * lam z * t w * t z * (S2 lam b J k z * S2 lam b J w z * S2 lam b J l w
            + S2 lam b J k w * (S2 lam b J l z * S2 lam b J w z))
        + ∑ w, ∑ z, 6 * lam w * lam z * t w * (S2 lam b J k z * S2 lam b J l z * S2 lam b J w z * S2 lam b J w z) := by
  set g := S2 lam b J with hg
  have n : ∀ x y, 0 ≤ g x y := S2_nonneg (b := b) hl hJ
  -- the coefficients, one `u` at a time
  set K1 := fun u => ∑ z, lam z * t z * (g k z * g u z) with hK1
  set K2 := fun u => ∑ z, lam z * t z * (g l z * g u z) with hK2
  set K3 := fun u => ∑ z, 6 * lam z * (g k z * g l z * g u z * g u z) with hK3
  have eB : ∑ w, ∑ z, 2 * lam w * lam z * t w * t z * (g k z * g w z * g l w + g k w * (g l z * g w z))
      = ∑ u, lam u * t u * (2 * (K1 u * g l u + g k u * K2 u)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hK1, hK2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eE : ∑ w, ∑ z, 6 * lam w * lam z * t w * (g k z * g l z * g w z * g w z) = ∑ u, lam u * t u * K3 u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hK3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eA : ∑ w, 2 * lam w * t w * (g k w * g l w) = ∑ u, lam u * t u * (2 * (g k u * g l u)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [eA, eB, eE]
  set A := ∑ u, lam u * t u * (2 * (g k u * g l u))
  set B := ∑ u, lam u * t u * (2 * (K1 u * g l u + g k u * K2 u))
  set E := ∑ u, lam u * t u * K3 u
  have d : ∀ r, HasDerivAt (fun r => r ^ 2 * B - r * (A - E) - S2 lam (shb lam b (r • t)) J k l)
      (2 * r * B - (A - E) + ∑ u, lam u * t u * tr lam (shb lam b (r • t)) J k l u) r := fun r =>
    ((((hasDerivAt_pow 2 r).mul_const B).sub ((hasDerivAt_id r).mul_const (A - E))).sub
      (S2_time_deriv hl hJ hs b t r k l)).congr_deriv (by push_cast; ring)
  have m : MonotoneOn (fun r => r ^ 2 * B - r * (A - E) - S2 lam (shb lam b (r • t)) J k l) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (d r).continuousAt.continuousWithinAt)
      (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    have hr0 : 0 ≤ r := (mem_Ioi.1 hr).le
    rw [(d r).deriv]
    have e : 2 * r * B - (A - E) + ∑ u, lam u * t u * tr lam (shb lam b (r • t)) J k l u
        = ∑ u, lam u * t u * (2 * r * (2 * (K1 u * g l u + g k u * K2 u)) - (2 * (g k u * g l u) - K3 u)
          + tr lam (shb lam b (r • t)) J k l u) := by
      simp only [A, B, E, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    refine Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hl u).le (ht u)) ?_
    set b' := shb lam b (r • t)
    have n' : ∀ x y, 0 ≤ S2 lam b' J x y := S2_nonneg (b := b') hl hJ
    have le : ∀ x y, S2 lam b' J x y ≤ g x y := S2_time_le hl hJ hs b ht hr0
    have ge1 : g k u - S2 lam b' J k u ≤ r * (2 * K1 u) := S2_time_ge hl hJ hs b ht hr0 k u
    have ge2 : g l u - S2 lam b' J l u ≤ r * (2 * K2 u) := S2_time_ge hl hJ hs b ht hr0 l u
    have tree := walk_tree hl hJ hs b' k l u u
    have tree' : ∑ w, 6 * lam w * (S2 lam b' J k w * S2 lam b' J l w * S2 lam b' J u w * S2 lam b' J u w) ≤ K3 u := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (by have := hl z; positivity)
      have a1 := n' k z; have a2 := n' l z; have a3 := n' u z
      have b1 := n k z; have b2 := n l z; have b3 := n u z
      gcongr <;> exact le _ _
    rw [tr_eq hl hJ hs]
    have p1 := mul_le_mul_of_nonneg_right ge1 (n l u)
    have p2 := mul_le_mul_of_nonneg_left ge2 (n k u)
    have p3 : 0 ≤ (g k u - S2 lam b' J k u) * (g l u - S2 lam b' J l u) :=
      mul_nonneg (sub_nonneg.2 (le _ _)) (sub_nonneg.2 (le _ _))
    nlinarith
  have := m (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  simp only [time_zero hl hJ hs, time_one hl hJ hs] at this
  have z0 : S2 lam b J k l = g k l := rfl
  rw [z0] at this
  linarith

/-- One bubble between `w` and `z`, with legs `a, c` at `w` and `d, e` at `z`. -/
noncomputable def bub (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (a c d e : ι) : ℝ :=
  ∑ w, ∑ z, lam w * lam z * S2 lam b J w z ^ 2 * (S2 lam b J a w * S2 lam b J c w * S2 lam b J d z * S2 lam b J e z)

noncomputable def bE (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (a c d e : ι) : ℝ≥0∞ :=
  ∑ w, ∑ z, ENNReal.ofReal (lam w) * ENNReal.ofReal (lam z) * gE lam b J w z ^ 2
    * (gE lam b J a w * gE lam b J c w * gE lam b J d z * gE lam b J e z)

omit hl hJ hs in
lemma bE_swap (b : ι → ℝ) (a c d e : ι) : bE lam b J a c d e = bE lam b J d e a c := by
  unfold bE
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by rw [gE_symm b J z w]; ring

lemma second_order_E (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (k l : ι) :
    ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * ENNReal.ofReal (t w)
      ≤ dE lam b J t k l
        + ∑ w, ∑ z, 2 * ENNReal.ofReal (lam w) * ENNReal.ofReal (lam z) * (gE lam b J k z * gE lam b J w z * gE lam b J l w
            + gE lam b J k w * (gE lam b J l z * gE lam b J w z)) * (ENNReal.ofReal (t w) * ENNReal.ofReal (t z))
        + ∑ w, ∑ z, 6 * ENNReal.ofReal (lam w) * ENNReal.ofReal (lam z) * (gE lam b J k z * gE lam b J l z * gE lam b J w z
            * gE lam b J w z) * ENNReal.ofReal (t w) := by
  have n := S2_nonneg (b := b) hl hJ
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (n x y)
  have cl : ∀ w, ((lam w).toNNReal : ℝ) = lam w := fun w => Real.coe_toNNReal _ (hl w).le
  have ct : ∀ w, ((t w).toNNReal : ℝ) = t w := fun w => Real.coe_toNNReal _ (ht w)
  have cd : ((S2 lam b J k l - S2 lam (shb lam b t) J k l).toNNReal : ℝ) = S2 lam b J k l - S2 lam (shb lam b t) J k l :=
    Real.coe_toNNReal _ (sub_nonneg.2 (S2_shb_le hl hJ hs b ht k l))
  simp only [gE, dE, ENNReal.ofReal]
  norm_cast
  refine NNReal.coe_le_coe.1 ?_
  push_cast [c, cl, ct, cd]
  refine le_trans (le_of_eq ?_) ((second_order hl hJ hs b ht k l).trans (le_of_eq ?_))
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1600000 in
/-- One channel of the lower bound. -/
lemma bubble_channel (b : ι → ℝ) (x j k l : ι) :
    ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b J j w * gE lam b J k w * gE lam b J l w)
      ≤ wks (Je J) x j (fun t => zE lam b J t * dE lam b J t k l)
        + (10 * bE lam b J x j k l + 4 * bE lam b J x k j l + 4 * bE lam b J x l j k) := by
  have mz := zE_meas (lam := lam) (J := J) b
  have m : ∀ w, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * zE lam b J t := fun w => time_meas w mz
  have m2 : ∀ w z, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t) :=
    fun w z => time_meas w (m z)
  set T := fun w => wks (Je J) x j (fun t => ENNReal.ofReal (t w) * zE lam b J t) with hT
  set q := fun w z => 2 * ENNReal.ofReal (lam w) * ENNReal.ofReal (lam z) * (gE lam b J k z * gE lam b J w z * gE lam b J l w
            + gE lam b J k w * (gE lam b J l z * gE lam b J w z)) with hq
  set p := fun w z => 6 * ENNReal.ofReal (lam w) * ENNReal.ofReal (lam z) * (gE lam b J k z * gE lam b J l z * gE lam b J w z
            * gE lam b J w z) with hp
  -- integrate the second-order bound
  have I : ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * T w
      ≤ wks (Je J) x j (fun t => zE lam b J t * dE lam b J t k l)
        + ∑ w, ∑ z, q w z * wks (Je J) x j (fun t => ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t))
        + ∑ w, ∑ z, p w z * T w := by
    have s2 : ∀ (c : ι → ι → ℝ≥0∞) (F : ι → ι → (ι → ℝ) → ℝ≥0∞), (∀ w z, Measurable (F w z)) →
        ∑ w, ∑ z, c w z * wks (Je J) x j (F w z) = wks (Je J) x j (fun t => ∑ w, ∑ z, c w z * F w z t) := fun c F hF => by
      rw [wks_sum _ _ _ _ fun w => Finset.measurable_fun_sum _ fun z _ => (hF w z).const_mul _]
      exact Finset.sum_congr rfl fun w _ => (wks_lin _ _ _ _ (hF w)).symm
    have M1 : Measurable fun t => zE lam b J t * dE lam b J t k l := mz.mul (dE_meas b k l)
    have M2 : Measurable fun t : ι → ℝ => ∑ w, ∑ z, q w z * (ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t)) :=
      Finset.measurable_fun_sum _ fun w _ => Finset.measurable_fun_sum _ fun z _ => (m2 w z).const_mul _
    have M3 : Measurable fun t : ι → ℝ => ∑ w, ∑ z, p w z * (ENNReal.ofReal (t w) * zE lam b J t) :=
      Finset.measurable_fun_sum _ fun w _ => Finset.measurable_fun_sum _ fun z _ => (m w).const_mul _
    have M12 : Measurable fun t : ι → ℝ => zE lam b J t * dE lam b J t k l
        + ∑ w, ∑ z, q w z * (ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t)) := M1.add M2
    have r1 := wks_lin (Je J) x j (fun w => 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w)) m
    have r2 := s2 q _ m2
    have r3 := s2 p (fun w _ t => ENNReal.ofReal (t w) * zE lam b J t) fun w _ => m w
    rw [show ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * T w = _ from r1.symm, r2,
      show ∑ w, ∑ z, p w z * T w = _ from r3, ← wks_add _ _ _ M1 M2, ← wks_add _ _ _ M12 M3]
    refine wks_mono _ _ _ fun t ht => ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_left (second_order_E hl hJ hs b ht k l) (zE lam b J t)).trans (le_of_eq ?_))
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.sum_mul]
      congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have low : ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b J j w * gE lam b J k w * gE lam b J l w)
      ≤ ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * T w + 4 * bE lam b J x j k l := by
    rw [bE_swap b x j k l, bE, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    calc _ = 2 * ENNReal.ofReal (lam w) * (gE lam b J k w * gE lam b J l w) * (gE lam b J x w * gE lam b J w j) := by
          rw [gE_symm b J w j]; ring
      _ ≤ _ := mul_le_mul_right (cut_ge hl hJ hs b x w j) _
      _ = _ := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun z _ => by rw [gE_symm b J z w]; ring
  have quad : ∑ w, ∑ z, q w z * wks (Je J) x j (fun t => ENNReal.ofReal (t w) * (ENNReal.ofReal (t z) * zE lam b J t))
      ≤ 4 * bE lam b J x k j l + 4 * bE lam b J x l j k := by
    have s1 : 4 * bE lam b J x k j l + 4 * bE lam b J x l j k = 2 * bE lam b J x l j k + 2 * bE lam b J x k j l
        + 2 * bE lam b J j l x k + 2 * bE lam b J j k x l := by
      rw [bE_swap b j l x k, bE_swap b j k x l]; ring
    rw [s1]
    simp only [bE, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul_right (cut_two hl hJ hs b x w z j) _).trans (le_of_eq ?_)
    simp only [hq]
    rw [gE_symm b J z w, gE_symm b J z j, gE_symm b J w j]; ring
  have lin : ∑ w, ∑ z, p w z * T w ≤ 6 * bE lam b J x j k l := by
    simp only [bE, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul_right (cut_le hl hJ hs b x w j) _).trans (le_of_eq ?_)
    simp only [hp]
    rw [gE_symm b J w j]; ring
  calc _ ≤ _ := low.trans (add_le_add (I.trans (add_le_add (add_le_add le_rfl quad) lin)) le_rfl)
    _ = _ := by ring

/-- **(S).**  The tree bound is sharp up to one-bubble terms. -/
theorem walk_S (b : ι → ℝ) (x j k l : ι) :
    ∑ w, 6 * lam w * (S2 lam b J x w * S2 lam b J j w * S2 lam b J k w * S2 lam b J l w) + U4 lam b J x j k l
      ≤ 18 * (bub lam b J x j k l + bub lam b J x k j l + bub lam b J x l j k) := by
  have n := S2_nonneg (b := b) hl hJ
  have h : ∑ w, 6 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b J j w * gE lam b J k w * gE lam b J l w)
      ≤ uE lam b J x j k l + 18 * (bE lam b J x j k l + bE lam b J x k j l + bE lam b J x l j k) := by
    rw [repU hl hJ hs]
    have h1 := bubble_channel hl hJ hs b x j k l
    have h2 := bubble_channel hl hJ hs b x k j l
    have h3 := bubble_channel hl hJ hs b x l j k
    have s : ∀ a c d e, bE lam b J a c d e = bE lam b J a c e d := fun a c d e =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [s x l k j] at h2
    rw [s x j l k, s x k l j] at h3
    refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (n x y)
  have cl : ∀ w, ((lam w).toNNReal : ℝ) = lam w := fun w => Real.coe_toNNReal _ (hl w).le
  have cu : ((-U4 lam b J x j k l).toNNReal : ℝ) = -U4 lam b J x j k l :=
    Real.coe_toNNReal _ (neg_nonneg.2 (lebowitz hl hJ x j k l))
  simp only [uE, gE, bE, ENNReal.ofReal] at h
  norm_cast at h
  have h' := NNReal.coe_le_coe.2 h
  push_cast [c, cl, cu] at h'
  unfold bub
  linarith

end

end DSTriviality.PhiFour
