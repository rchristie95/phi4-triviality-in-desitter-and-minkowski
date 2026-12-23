import DSTriviality.WalkTree

/-!
# Adding a coupling: three random-walk inequalities

`G₀` is the two-point function of the coupling `J`, `G` and `W = -U₄` belong to `J + v`, and `h_w = (G₀ v G)(w, w)`.

* `walk_SL`: `G ≤ G₀ + G₀ v G`.
* `walk_D`: `G₀ + G₀ v G - G ≤ ∑ G₀ λ h (G₀ + G₀ v G) + 2 ∑ G₀ λ h G`.
* `walk_L`: `W ≤ (G₀ v) W + 6 ∑ λ G₀ G G G`, assuming that `W` does not increase when local times are switched on
  (`CJN`, a case of the theorem of Camia, Jiang and Newman).  The other two have no such hypothesis.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Walk

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J v : Matrix ι ι ℝ}

lemma Je_add (hJ : EntryNonneg J) (hv : EntryNonneg v) : Je (J + v) = fun a b => Je J a b + Je v a b := by
  ext a b; exact ENNReal.ofReal_add (hJ a b) (hv a b)

/-- `h_w = (G₀ v G)(w, w)`. -/
noncomputable def hw (lam b : ι → ℝ) (J v : Matrix ι ι ℝ) (w : ι) : ℝ :=
  ∑ z, ∑ z', S2 lam b J w z * v z z' * S2 lam b (J + v) z' w

/-- `|U₄|` does not increase when local times are switched on.  Local times raise the masses, so this is a case of the monotonicity
theorem of Camia, Jiang and Newman.  It is a hypothesis here. -/
def CJN (lam b : ι → ℝ) (K : Matrix ι ι ℝ) : Prop :=
  ∀ t : ι → ℝ, 0 ≤ t → ∀ x y z w, -U4 lam (shb lam b t) K x y z w ≤ -U4 lam b K x y z w

lemma sum3 {F : ι → ι → ι → ℝ≥0∞} : ∑ z, ∑ z', ∑ w, F z z' w = ∑ w, ∑ z, ∑ z', F z z' w :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

section
variable (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm) (hv : EntryNonneg v) (hvs : v.IsSymm)
include hl hJ hs hv hvs

lemma nnK : EntryNonneg (J + v) := fun i j => add_nonneg (hJ i j) (hv i j)

/-- `G` increases with the couplings. -/
lemma S2_le_add (b : ι → ℝ) (x y : ι) : S2 lam b J x y ≤ S2 lam b (J + v) x y := by
  have d := fun s => S2_deriv (b := b) hl J v s x y
  have m : MonotoneOn (fun s : ℝ => S2 lam b (J + s • v) x y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (d r).continuousAt.continuousWithinAt)
      (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    rw [(d r).deriv]
    unfold dG
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => mul_nonneg (hv u u') ?_)
    exact sub_nonneg.2 (griffiths_two hl (fun i j => add_nonneg (hJ i j) (mul_nonneg (mem_Ioi.1 hr).le (hv i j))) x y u u')
  simpa using m (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one

omit hJ hs hv hvs in
lemma wI_time_deriv (b t : ι → ℝ) (r : ℝ) (K : Matrix ι ι ℝ) :
    HasDerivAt (fun r : ℝ => wI lam (shb lam b (r • t)) K (fun _ => 1))
      (-(∑ u, lam u * t u * S2 lam (shb lam b (r • t)) K u u) * wI lam (shb lam b (r • t)) K (fun _ => 1)) r := by
  have h := integral_deriv (b := b) hl K (Matrix.diagonal (fun i => -(2 * lam i * t i))) (Tame.const 1) r
  have e : ∀ r : ℝ, weight lam b (K + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) = weight lam (shb lam b (r • t)) K := by
    intro r
    rw [← Matrix.diagonal_smul, weight_diagonal]
    congr 1; ext i
    simp only [shb, Pi.smul_apply, smul_eq_mul]; ring
  simp only [e] at h
  refine h.congr_deriv ?_
  have a := avg_mul_pair (b := shb lam b (r • t)) hl K (Matrix.diagonal (fun i => -(2 * lam i * t i))) (Tame.const 1)
  have p := (wI_one_pos hl (shb lam b (r • t)) K).ne'
  rw [avg_eq, div_eq_iff p] at a
  change wI lam (shb lam b (r • t)) K (fun φ => 1 * pair _ φ) = _
  rw [a]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_mul]) (by simp),
    Matrix.diagonal_apply_eq]
  simp only [one_mul, S2]; ring

/-- `Z ≤ Z₀`, and `Z₀ - Z ≤ c Z₀` whenever `∑ λ t (G - G₀)(u,u) ≤ c` along the path. -/
lemma ZT_compare (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {c : ℝ}
    (hc : ∀ r : ℝ, 0 ≤ r → ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) (J + v) u u - S2 lam (shb lam b (r • t)) J u u) ≤ c) :
    ZT lam b (J + v) t ≤ ZT lam b J t ∧ ZT lam b J t ≤ ZT lam b (J + v) t + c * ZT lam b J t := by
  set P := fun r : ℝ => wI lam (shb lam b (r • t)) (J + v) (fun _ => 1) with hP
  set P0 := fun r : ℝ => wI lam (shb lam b (r • t)) J (fun _ => 1) with hP0
  have p : ∀ r, 0 < P r := fun r => wI_one_pos hl _ _
  have p0 : ∀ r, 0 < P0 r := fun r => wI_one_pos hl _ _
  set S := fun r : ℝ => ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) (J + v) u u - S2 lam (shb lam b (r • t)) J u u) with hS
  have S0 : ∀ r, 0 ≤ S r := fun r => Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (hl u).le (ht u)) (sub_nonneg.2 (S2_le_add hl hJ hs hv hvs _ u u))
  have d : ∀ r, HasDerivAt (fun r => P r / P0 r) (-(S r) * (P r / P0 r)) r := fun r => by
    refine ((wI_time_deriv hl b t r (J + v)).div (wI_time_deriv hl b t r J) (p0 r).ne').congr_deriv ?_
    have h0 := (p0 r).ne'
    simp only [hS, mul_sub, Finset.sum_sub_distrib]
    change (-_ * P r * P0 r - P r * (-_ * P0 r)) / P0 r ^ 2 = _
    field_simp; ring
  have q : ∀ r, 0 < P r / P0 r := fun r => div_pos (p r) (p0 r)
  have anti : AntitoneOn (fun r => P r / P0 r) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r _ => (d r).continuousAt.continuousWithinAt)
      (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r _ => ?_
    rw [(d r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (S0 r)) (q r).le
  have mono : MonotoneOn (fun r => P r / P0 r + r * (c * (P 0 / P0 0))) (Ici 0) := by
    have d' : ∀ r, HasDerivAt (fun r => P r / P0 r + r * (c * (P 0 / P0 0))) (-(S r) * (P r / P0 r) + c * (P 0 / P0 0)) r :=
      fun r => ((d r).add ((hasDerivAt_id r).mul_const _)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (d' r).continuousAt.continuousWithinAt)
      (fun r _ => (d' r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    have hr0 := (mem_Ioi.1 hr).le
    rw [(d' r).deriv]
    have a1 : P r / P0 r ≤ P 0 / P0 0 := anti (mem_Ici.2 le_rfl) (mem_Ici.2 hr0) hr0
    have a2 : S r * (P r / P0 r) ≤ c * (P 0 / P0 0) := mul_le_mul (hc r hr0) a1 (q r).le ((S0 r).trans (hc r hr0))
    linarith
  have h1 := anti (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  have h2 := mono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  have z0 : shb lam b ((0:ℝ) • t) = b := by ext i; simp [shb]
  have z1 : shb lam b ((1:ℝ) • t) = shb lam b t := by rw [one_smul]
  have u0 := p 0; have u1 := p 1; have w0 := p0 0; have w1 := p0 1
  simp only [hP, hP0, z0, z1] at h1 h2 u0 u1 w0 w1
  unfold ZT
  set a0 := wI lam b (J + v) (fun _ => 1)
  set a1 := wI lam (shb lam b t) (J + v) (fun _ => 1)
  set c0 := wI lam b J (fun _ => 1)
  set c1 := wI lam (shb lam b t) J (fun _ => 1)
  have L := loc_pos lam b t
  have e1 : loc lam b t * a1 / a0 = (loc lam b t * c1 / a0) * (a1 / c1) := by field_simp
  have e2 : loc lam b t * c1 / c0 = (loc lam b t * c1 / a0) * (a0 / c0) := by field_simp
  have k : 0 ≤ loc lam b t * c1 / a0 := by positivity
  rw [e1, e2]
  constructor
  · exact mul_le_mul_of_nonneg_left h1 k
  · have := mul_le_mul_of_nonneg_left h2 k
    simp only [zero_mul, add_zero, one_mul, mul_add] at this
    linarith

lemma zE_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) : zE lam b (J + v) t ≤ zE lam b J t := by
  refine ENNReal.ofReal_le_ofReal (ZT_compare hl hJ hs hv hvs b ht (c := ∑ u, lam u * t u * S2 lam b (J + v) u u) ?_).1
  intro r hr
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hl u).le (ht u))
  have a := S2_time_le hl (nnK hl hJ hs hv hvs) (hs.add hvs) b ht hr u u
  have b := S2_nonneg (b := shb lam b (r • t)) hl hJ u u
  linarith

/-- Splitting at the first `v`-step. -/
lemma split_v (b : ι → ℝ) (x y : ι) : gE lam b (J + v) x y = wks (Je J) x y (zE lam b (J + v))
    + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y) := by
  have hK := nnK hl hJ hs hv hvs
  rw [rep2 hl hK (hs.add hvs), Je_add hJ hv, wks_step _ _ _ _ (zE_meas b)]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  congr 1
  refine wks_congr _ _ _ fun t _ => ?_
  rw [← Je_add hJ hv]
  exact rep2_shift hl hK (hs.add hvs) b t z' y

lemma SL_E (b : ι → ℝ) (x y : ι) :
    gE lam b (J + v) x y ≤ gE lam b J x y + ∑ z, ∑ z', Je v z z' * (gE lam b J x z * gE lam b (J + v) z' y) := by
  rw [split_v hl hJ hs hv hvs]
  refine add_le_add ?_ (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_right ?_ _)
  · rw [rep2 hl hJ hs]; exact wks_mono _ _ _ fun t ht => zE_le hl hJ hs hv hvs b ht
  · rw [rep2 hl hJ hs, mul_comm, ← wks_mul _ _ _ (zE_meas b)]
    refine wks_mono _ _ _ fun t ht => ?_
    rw [mul_comm]
    exact mul_le_mul' (gE_shb_le hl (nnK hl hJ hs hv hvs) (hs.add hvs) b ht z' y) (zE_le hl hJ hs hv hvs b ht)

/-- **(SL).** -/
theorem walk_SL (b : ι → ℝ) (x y : ι) : S2 lam b (J + v) x y
    ≤ S2 lam b J x y + ∑ z, ∑ z', S2 lam b J x z * v z z' * S2 lam b (J + v) z' y := by
  have h := SL_E hl hJ hs hv hvs b x y
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (S2_nonneg hl hJ x y)
  have cK : ∀ x y, ((S2 lam b (J + v) x y).toNNReal : ℝ) = S2 lam b (J + v) x y := fun x y =>
    Real.coe_toNNReal _ (S2_nonneg hl (nnK hl hJ hs hv hvs) x y)
  have cv : ∀ x y, ((v x y).toNNReal : ℝ) = v x y := fun x y => Real.coe_toNNReal _ (hv x y)
  simp only [gE, Je, ENNReal.ofReal] at h
  norm_cast at h
  have h' := NNReal.coe_le_coe.2 h
  push_cast [c, cK, cv] at h'
  refine h'.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma hw_nonneg (b : ι → ℝ) (w : ι) : 0 ≤ hw lam b J v w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (S2_nonneg hl hJ _ _) (hv _ _)) (S2_nonneg hl (nnK hl hJ hs hv hvs) _ _)

/-- `Z₀ ≤ Z + Z₀ ∑ λ t h`. -/
lemma zE_ge (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) : zE lam b J t ≤ zE lam b (J + v) t
    + ∑ w, ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) * (ENNReal.ofReal (t w) * zE lam b J t) := by
  have hK := nnK hl hJ hs hv hvs
  have n := hw_nonneg hl hJ hs hv hvs b
  have h := (ZT_compare hl hJ hs hv hvs b ht (c := ∑ u, lam u * t u * hw lam b J v u) fun r hr => by
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hl u).le (ht u))
    have a := walk_SL hl hJ hs hv hvs (shb lam b (r • t)) u u
    have b' : ∑ z, ∑ z', S2 lam (shb lam b (r • t)) J u z * v z z' * S2 lam (shb lam b (r • t)) (J + v) z' u ≤ hw lam b J v u :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ =>
        mul_le_mul (mul_le_mul_of_nonneg_right (S2_time_le hl hJ hs b ht hr u z) (hv z z'))
          (S2_time_le hl hK (hs.add hvs) b ht hr z' u) (S2_nonneg hl hK _ _) (mul_nonneg (S2_nonneg hl hJ _ _) (hv _ _))
    linarith).2
  have t1 : ∀ w, 0 ≤ lam w * t w * hw lam b J v w := fun w => mul_nonneg (mul_nonneg (hl w).le (ht w)) (n w)
  have z1 := (ZT_pos hl b J t).le
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (ZT_pos hl b _ t).le (mul_nonneg (Finset.sum_nonneg fun w _ => t1 w) z1), ENNReal.ofReal_mul
    (Finset.sum_nonneg fun w _ => t1 w), ENNReal.ofReal_sum_of_nonneg fun w _ => t1 w, Finset.sum_mul]
  unfold zE
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hl w).le (ht w)), ENNReal.ofReal_mul (hl w).le]; ring

lemma hw_E (b : ι → ℝ) (w : ι) : ENNReal.ofReal (hw lam b J v w)
    = ∑ z, ∑ z', gE lam b J w z * Je v z z' * gE lam b (J + v) z' w := by
  have hK := nnK hl hJ hs hv hvs
  have n : ∀ z z', 0 ≤ S2 lam b J w z * v z z' * S2 lam b (J + v) z' w := fun z z' =>
    mul_nonneg (mul_nonneg (S2_nonneg hl hJ _ _) (hv _ _)) (S2_nonneg hl hK _ _)
  unfold hw gE Je
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun z' _ => n z z']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z' _ => n z z']
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (S2_nonneg hl hJ _ _) (hv _ _)), ENNReal.ofReal_mul (S2_nonneg hl hJ _ _)]

/-- Walks without `v`-steps, weighted with the full `Z`, lose at most the `h`-term. -/
lemma g0_le (b : ι → ℝ) (x y : ι) : gE lam b J x y ≤ wks (Je J) x y (zE lam b (J + v))
    + ∑ w, ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) * (gE lam b J x w * gE lam b J w y) := by
  have m : ∀ w, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * zE lam b J t := fun w => time_meas w (zE_meas b)
  calc _ = wks (Je J) x y (zE lam b J) := rep2 hl hJ hs b x y
    _ ≤ _ := wks_mono _ _ _ fun t ht => zE_ge hl hJ hs hv hvs b ht
    _ = _ := wks_add _ _ _ (zE_meas b) (Finset.measurable_fun_sum _ fun w _ => (m w).const_mul _)
    _ ≤ _ := by
        rw [wks_lin _ _ _ _ m]
        exact add_le_add le_rfl (Finset.sum_le_sum fun w _ => mul_le_mul_right (cut_le hl hJ hs b x w y) _)

lemma D_E (b : ι → ℝ) (x y : ι) :
    gE lam b J x y + ∑ z, ∑ z', Je v z z' * (gE lam b J x z * gE lam b (J + v) z' y)
      ≤ gE lam b (J + v) x y
        + (∑ w, ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) * (gE lam b J x w
            * (gE lam b J w y + ∑ z, ∑ z', Je v z z' * (gE lam b J w z * gE lam b (J + v) z' y)))
          + ∑ w, 2 * ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) * (gE lam b J x w * gE lam b (J + v) w y)) := by
  have hK := nnK hl hJ hs hv hvs
  have sK := hs.add hvs
  set H := fun w => ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) with hH
  have m : ∀ w, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * zE lam b J t := fun w => time_meas w (zE_meas b)
  -- the third sum
  have third : ∀ z z', wks (Je J) x z (zE lam b (J + v)) * gE lam b (J + v) z' y
      ≤ wks (Je J) x z (fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y)
        + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) z' w * gE lam b (J + v) y w) * (gE lam b J x w * gE lam b J w z) := by
    intro z z'
    rw [mul_comm, ← wks_mul _ _ _ (zE_meas b)]
    calc _ ≤ wks (Je J) x z (fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y
          + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) z' w * gE lam b (J + v) y w)
            * (ENNReal.ofReal (t w) * zE lam b J t)) := by
          refine wks_mono _ _ _ fun t ht => ?_
          rw [gE_split hl hK sK b ht z' y, add_mul, mul_comm]
          refine add_le_add le_rfl ((mul_le_mul' (dE_le hl hK sK b ht z' y) (zE_le hl hJ hs hv hvs b ht)).trans (le_of_eq ?_))
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ _ := by
          rw [wks_add _ _ _ (F := fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y)
            ((zE_meas b).mul (gE_meas b z' y)) (Finset.measurable_fun_sum _ fun w _ => (m w).const_mul _), wks_lin _ _ _ _ m]
          exact add_le_add le_rfl (Finset.sum_le_sum fun w _ => mul_le_mul_right (cut_le hl hJ hs b x w z) _)
  have second : ∀ z z', Je v z z' * (gE lam b J x z * gE lam b (J + v) z' y)
      ≤ Je v z z' * wks (Je J) x z (fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y)
        + (∑ w, H w * (gE lam b J x w * (Je v z z' * (gE lam b J w z * gE lam b (J + v) z' y)))
          + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J w z * Je v z z' * gE lam b (J + v) z' w)
              * (gE lam b J x w * gE lam b (J + v) w y)) := by
    intro z z'
    calc _ ≤ Je v z z' * ((wks (Je J) x z (zE lam b (J + v)) + ∑ w, H w * (gE lam b J x w * gE lam b J w z)) * gE lam b (J + v) z' y) :=
          mul_le_mul_right (mul_le_mul_left (g0_le hl hJ hs hv hvs b x z) _) _
      _ ≤ Je v z z' * ((wks (Je J) x z (fun t => zE lam b (J + v) t * gE lam (shb lam b t) (J + v) z' y)
            + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) z' w * gE lam b (J + v) y w) * (gE lam b J x w * gE lam b J w z))
            + (∑ w, H w * (gE lam b J x w * gE lam b J w z)) * gE lam b (J + v) z' y) := by
          rw [add_mul]; exact mul_le_mul_right (add_le_add (third z z') le_rfl) _
      _ = _ := by
          have s1 : ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J w z * Je v z z' * gE lam b (J + v) z' w)
              * (gE lam b J x w * gE lam b (J + v) w y) = Je v z z' * ∑ w, 2 * ENNReal.ofReal (lam w)
                * (gE lam b (J + v) z' w * gE lam b (J + v) y w) * (gE lam b J x w * gE lam b J w z) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [gE_symm b (J + v) y w]; ring
          have s2 : ∑ w, H w * (gE lam b J x w * (Je v z z' * (gE lam b J w z * gE lam b (J + v) z' y)))
              = Je v z z' * ((∑ w, H w * (gE lam b J x w * gE lam b J w z)) * gE lam b (J + v) z' y) := by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
          rw [s1, s2]; ring
  refine (add_le_add (g0_le hl hJ hs hv hvs b x y) (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => second z z')).trans
    (le_of_eq ?_)
  rw [split_v hl hJ hs hv hvs b x y]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ z, ∑ z', ∑ w, H w * (gE lam b J x w * (Je v z z' * (gE lam b J w z * gE lam b (J + v) z' y)))
      = ∑ w, H w * (gE lam b J x w * ∑ z, ∑ z', Je v z z' * (gE lam b J w z * gE lam b (J + v) z' y)) := by
    rw [sum3]; simp only [Finset.mul_sum]
  have e2 : ∑ z, ∑ z', ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b J w z * Je v z z' * gE lam b (J + v) z' w)
        * (gE lam b J x w * gE lam b (J + v) w y)
      = ∑ w, 2 * ENNReal.ofReal (lam w) * ENNReal.ofReal (hw lam b J v w) * (gE lam b J x w * gE lam b (J + v) w y) := by
    rw [sum3]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hw_E hl hJ hs hv hvs]; simp only [Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2]
  have e3 : ∀ A : ι → ℝ≥0∞, ∑ w, H w * (gE lam b J x w * (gE lam b J w y + A w))
      = ∑ w, H w * (gE lam b J x w * gE lam b J w y) + ∑ w, H w * (gE lam b J x w * A w) := fun A => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
  rw [e3]
  simp only [hH]
  ring

/-- **(D).** -/
theorem walk_D (b : ι → ℝ) (x y : ι) :
    S2 lam b J x y + ∑ z, ∑ z', S2 lam b J x z * v z z' * S2 lam b (J + v) z' y - S2 lam b (J + v) x y
      ≤ ∑ w, S2 lam b J x w * (lam w * hw lam b J v w)
            * (S2 lam b J w y + ∑ z, ∑ z', S2 lam b J w z * v z z' * S2 lam b (J + v) z' y)
        + 2 * ∑ w, S2 lam b J x w * (lam w * hw lam b J v w) * S2 lam b (J + v) w y := by
  have h := D_E hl hJ hs hv hvs b x y
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (S2_nonneg hl hJ x y)
  have cK : ∀ x y, ((S2 lam b (J + v) x y).toNNReal : ℝ) = S2 lam b (J + v) x y := fun x y =>
    Real.coe_toNNReal _ (S2_nonneg hl (nnK hl hJ hs hv hvs) x y)
  have cv : ∀ x y, ((v x y).toNNReal : ℝ) = v x y := fun x y => Real.coe_toNNReal _ (hv x y)
  have cl : ∀ w, ((lam w).toNNReal : ℝ) = lam w := fun w => Real.coe_toNNReal _ (hl w).le
  have ch : ∀ w, ((hw lam b J v w).toNNReal : ℝ) = hw lam b J v w := fun w => Real.coe_toNNReal _ (hw_nonneg hl hJ hs hv hvs b w)
  simp only [gE, Je, ENNReal.ofReal] at h
  norm_cast at h
  have h' := NNReal.coe_le_coe.2 h
  push_cast [c, cK, cv, cl, ch] at h'
  have r : ∀ x y, ∑ z, ∑ z', v z z' * (S2 lam b J x z * S2 lam b (J + v) z' y)
      = ∑ z, ∑ z', S2 lam b J x z * v z z' * S2 lam b (J + v) z' y := fun x y =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [r] at h'
  have r1 : ∑ w, lam w * hw lam b J v w * (S2 lam b J x w * (S2 lam b J w y + ∑ z, ∑ z', S2 lam b J w z * v z z' * S2 lam b (J + v) z' y))
      = ∑ w, S2 lam b J x w * (lam w * hw lam b J v w)
            * (S2 lam b J w y + ∑ z, ∑ z', S2 lam b J w z * v z z' * S2 lam b (J + v) z' y) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have r2 : ∑ w, 2 * lam w * hw lam b J v w * (S2 lam b J x w * S2 lam b (J + v) w y)
      = 2 * ∑ w, S2 lam b J x w * (lam w * hw lam b J v w) * S2 lam b (J + v) w y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [r1, r2] at h'
  linarith

lemma dE_add (b : ι → ℝ) {t t' : ι → ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (k l : ι) :
    dE lam b (J + v) (t + t') k l = dE lam b (J + v) t k l + dE lam (shb lam b t) (J + v) t' k l := by
  have hK := nnK hl hJ hs hv hvs
  unfold dE
  rw [← ENNReal.ofReal_add (sub_nonneg.2 (S2_shb_le hl hK (hs.add hvs) b ht k l))
    (sub_nonneg.2 (S2_shb_le hl hK (hs.add hvs) _ ht' k l)), shb_add]
  congr 1; ring

/-- The cut walk reassembles into a full walk from `w`. -/
lemma glue (b : ι → ℝ) (x w j : ι) : wks (Je J) x j (fun t => ENNReal.ofReal (t w) * zE lam b (J + v) t)
      + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => ENNReal.ofReal (t w)
          * wks (Je (J + v)) z' j (fun t' => zE lam b (J + v) (t + t')))
      ≤ gE lam b J x w * gE lam b (J + v) w j := by
  have hK := nnK hl hJ hs hv hvs
  have sK := hs.add hvs
  have mz := zE_meas (lam := lam) (J := J + v) b
  set F := fun (z' : ι) (t : ι → ℝ) => wks (Je (J + v)) z' j (fun t' => zE lam b (J + v) (t + t')) with hF
  have mF : ∀ z', Measurable (F z') := fun z' => wks_meas _ z' j (shift_meas mz)
  have cutF : ∀ z z', wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t)
      = wks (Je J) x w (fun t => wks (Je J) w z (fun t' => F z' (t + t'))) := fun z z' => wks_cut (Je J) x w z (mF z')
  change _ + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t) ≤ _
  rw [wks_cut _ _ _ _ mz]
  simp only [cutF]
  have ms : ∀ (y : ι) {f : (ι → ℝ) → ℝ≥0∞}, Measurable f → Measurable fun t => wks (Je J) w y (fun t' => f (t + t')) :=
    fun y f hf => wks_meas _ w y (shift_meas hf)
  have M2 : Measurable fun t => ∑ z, ∑ z', Je v z z' * wks (Je J) w z (fun t' => F z' (t + t')) :=
    Finset.measurable_fun_sum _ fun z _ => Finset.measurable_fun_sum _ fun z' _ => (ms z (mF z')).const_mul _
  have e : ∑ z, ∑ z', Je v z z' * wks (Je J) x w (fun t => wks (Je J) w z (fun t' => F z' (t + t')))
      = wks (Je J) x w (fun t => ∑ z, ∑ z', Je v z z' * wks (Je J) w z (fun t' => F z' (t + t'))) := by
    rw [wks_sum _ _ _ _ fun z => Finset.measurable_fun_sum _ fun z' _ => (ms z (mF z')).const_mul _]
    exact Finset.sum_congr rfl fun z _ => (wks_lin _ _ _ _ fun z' => ms z (mF z')).symm
  rw [e, ← wks_add _ _ _ (ms j mz) M2]
  have e' : ∀ t, wks (Je J) w j (fun t' => zE lam b (J + v) (t + t'))
        + ∑ z, ∑ z', Je v z z' * wks (Je J) w z (fun t' => F z' (t + t'))
      = zE lam b (J + v) t * gE lam (shb lam b t) (J + v) w j := fun t => by
    rw [← rep2_shift hl hK sK b t w j, Je_add hJ hv, wks_step _ _ _ _ (shift_meas' mz t)]
    simp only [hF, Je_add hJ hv, add_assoc]
  simp only [e']
  rw [rep2 hl hJ hs b x w, mul_comm, ← wks_mul _ _ _ (zE_meas b)]
  refine wks_mono _ _ _ fun t ht => ?_
  rw [mul_comm]
  exact mul_le_mul' (gE_shb_le hl hK sK b ht w j) (zE_le hl hJ hs hv hvs b ht)

/-- One channel of (L). -/
lemma L_channel (b : ι → ℝ) (x j k l : ι) : wks (Je (J + v)) x j (fun t => zE lam b (J + v) t * dE lam b (J + v) t k l)
    ≤ ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) k w * gE lam b (J + v) l w) * (gE lam b J x w * gE lam b (J + v) w j)
      + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => zE lam b (J + v) t
          * wks (Je (J + v)) z' j (fun t' => zE lam (shb lam b t) (J + v) t' * dE lam (shb lam b t) (J + v) t' k l)) := by
  have hK := nnK hl hJ hs hv hvs
  have sK := hs.add hvs
  have mz := zE_meas (lam := lam) (J := J + v) b
  have mA : Measurable fun t => zE lam b (J + v) t * dE lam b (J + v) t k l := mz.mul (dE_meas b k l)
  set c := fun w => 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) k w * gE lam b (J + v) l w) with hc
  have m : ∀ w, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * zE lam b (J + v) t := fun w => time_meas w mz
  -- the walk after the `v`-step
  set F := fun (z' : ι) (t : ι → ℝ) => wks (Je (J + v)) z' j (fun t' => zE lam b (J + v) (t + t')) with hF
  have mF : ∀ z', Measurable (F z') := fun z' => wks_meas _ z' j (shift_meas mz)
  set R := fun (z' : ι) (t : ι → ℝ) => zE lam b (J + v) t
      * wks (Je (J + v)) z' j (fun t' => zE lam (shb lam b t) (J + v) t' * dE lam (shb lam b t) (J + v) t' k l) with hR
  have base : ∀ t, 0 ≤ t → zE lam b (J + v) t * dE lam b (J + v) t k l
      ≤ ∑ w, c w * (ENNReal.ofReal (t w) * zE lam b (J + v) t) := fun t ht => by
    rw [mul_comm]
    refine (mul_le_mul_left (dE_le hl hK sK b ht k l) _).trans (le_of_eq ?_)
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by simp only [hc]; ring
  have inner : ∀ z' t, 0 ≤ t → wks (Je (J + v)) z' j (fun t' => zE lam b (J + v) (t + t') * dE lam b (J + v) (t + t') k l)
      ≤ ∑ w, c w * (ENNReal.ofReal (t w) * F z' t) + R z' t := fun z' t ht => by
    have mm : Measurable fun t' => zE lam (shb lam b t) (J + v) t' * dE lam (shb lam b t) (J + v) t' k l :=
      (zE_meas _).mul (dE_meas _ k l)
    have e : wks (Je (J + v)) z' j (fun t' => zE lam b (J + v) (t + t') * dE lam b (J + v) (t + t') k l)
        = dE lam b (J + v) t k l * F z' t + R z' t := by
      simp only [hF, hR]
      rw [← wks_mul _ _ _ (shift_meas' mz t), ← wks_mul _ _ _ mm, ← wks_add _ _ _ ((shift_meas' mz t).const_mul _) (mm.const_mul _)]
      refine wks_congr _ _ _ fun t' ht' => ?_
      rw [dE_add hl hJ hs hv hvs b ht ht', zE_add hl]; ring
    rw [e]
    refine add_le_add ((mul_le_mul_left (dE_le hl hK sK b ht k l) _).trans (le_of_eq ?_)) le_rfl
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by simp only [hc]; ring
  have mT : ∀ z' w, Measurable fun t : ι → ℝ => ENNReal.ofReal (t w) * F z' t := fun z' w => time_meas w (mF z')
  have step := wks_step (Je J) (Je v) x j mA
  rw [← Je_add hJ hv] at step
  rw [step]
  calc _ ≤ ∑ w, c w * wks (Je J) x j (fun t => ENNReal.ofReal (t w) * zE lam b (J + v) t)
        + ∑ z, ∑ z', Je v z z' * (∑ w, c w * wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t) + wks (Je J) x z (R z')) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_right ?_ _)
        · rw [← wks_lin _ _ _ _ m]; exact wks_mono _ _ _ base
        · rw [← wks_lin _ _ _ _ (mT z')]
          refine (wks_mono _ _ _ (inner z')).trans (le_of_eq ?_)
          exact wks_add' _ _ _ (Finset.measurable_fun_sum _ fun w _ => (mT z' w).const_mul _)
    _ = ∑ w, c w * (wks (Je J) x j (fun t => ENNReal.ofReal (t w) * zE lam b (J + v) t)
          + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t))
        + ∑ z, ∑ z', Je v z z' * wks (Je J) x z (R z') := by
        have s : ∑ z, ∑ z', Je v z z' * ∑ w, c w * wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t)
            = ∑ w, c w * ∑ z, ∑ z', Je v z z' * wks (Je J) x z (fun t => ENNReal.ofReal (t w) * F z' t) := by
          simp only [Finset.mul_sum]
          rw [sum3]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
        simp only [mul_add, Finset.sum_add_distrib]
        rw [s]; ring
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_right (glue hl hJ hs hv hvs b x w j) _) le_rfl

lemma L_E (b : ι → ℝ) (cjn : CJN lam b (J + v)) (x j k l : ι) : uE lam b (J + v) x j k l
    ≤ ∑ z, ∑ z', Je v z z' * (gE lam b J x z * uE lam b (J + v) z' j k l)
      + ∑ w, 6 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b (J + v) w j * gE lam b (J + v) w k * gE lam b (J + v) w l) := by
  have hK := nnK hl hJ hs hv hvs
  have sK := hs.add hvs
  set R := fun (j k l z' : ι) (t : ι → ℝ) => zE lam b (J + v) t
      * wks (Je (J + v)) z' j (fun t' => zE lam (shb lam b t) (J + v) t' * dE lam (shb lam b t) (J + v) t' k l) with hR
  have rest : ∀ z z', wks (Je J) x z (R j k l z') + wks (Je J) x z (R k j l z') + wks (Je J) x z (R l j k z')
      ≤ gE lam b J x z * uE lam b (J + v) z' j k l := fun z z' => by
    refine (add_le_add (wks_add_le _ _ _) le_rfl).trans ((wks_add_le _ _ _).trans ?_)
    rw [rep2 hl hJ hs b x z, mul_comm, ← wks_mul _ _ _ (zE_meas b)]
    refine wks_mono _ _ _ fun t ht => ?_
    simp only [hR]
    rw [← mul_add, ← mul_add, ← repU hl hK sK (shb lam b t) z' j k l, mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (cjn t ht _ _ _ _)) (zE_le hl hJ hs hv hvs b ht)
  rw [repU hl hK sK]
  refine (add_le_add (add_le_add (L_channel hl hJ hs hv hvs b x j k l) (L_channel hl hJ hs hv hvs b x k j l))
    (L_channel hl hJ hs hv hvs b x l j k)).trans ?_
  have r := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => Finset.sum_le_sum fun z' (_ : z' ∈ Finset.univ) =>
    mul_le_mul_right (rest z z') (Je v z z')
  simp only [mul_add, Finset.sum_add_distrib] at r
  refine le_trans (le_of_eq ?_) (add_le_add r le_rfl)
  have t6 : ∑ w, 6 * ENNReal.ofReal (lam w) * (gE lam b J x w * gE lam b (J + v) w j * gE lam b (J + v) w k * gE lam b (J + v) w l)
      = ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) k w * gE lam b (J + v) l w) * (gE lam b J x w * gE lam b (J + v) w j)
        + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) j w * gE lam b (J + v) l w) * (gE lam b J x w * gE lam b (J + v) w k)
        + ∑ w, 2 * ENNReal.ofReal (lam w) * (gE lam b (J + v) j w * gE lam b (J + v) k w) * (gE lam b J x w * gE lam b (J + v) w l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [gE_symm b (J + v) w j, gE_symm b (J + v) w k, gE_symm b (J + v) w l]; ring
  rw [t6]; ring

/-- **(L).** -/
theorem walk_L (b : ι → ℝ) (cjn : CJN lam b (J + v)) (x j k l : ι) : -U4 lam b (J + v) x j k l
    ≤ ∑ z, ∑ z', S2 lam b J x z * v z z' * -U4 lam b (J + v) z' j k l
      + 6 * ∑ w, lam w * S2 lam b J x w * (S2 lam b (J + v) w j * S2 lam b (J + v) w k * S2 lam b (J + v) w l) := by
  have hK := nnK hl hJ hs hv hvs
  have h := L_E hl hJ hs hv hvs b cjn x j k l
  have c : ∀ x y, ((S2 lam b J x y).toNNReal : ℝ) = S2 lam b J x y := fun x y => Real.coe_toNNReal _ (S2_nonneg hl hJ x y)
  have cK : ∀ x y, ((S2 lam b (J + v) x y).toNNReal : ℝ) = S2 lam b (J + v) x y := fun x y =>
    Real.coe_toNNReal _ (S2_nonneg hl hK x y)
  have cv : ∀ x y, ((v x y).toNNReal : ℝ) = v x y := fun x y => Real.coe_toNNReal _ (hv x y)
  have cl : ∀ w, ((lam w).toNNReal : ℝ) = lam w := fun w => Real.coe_toNNReal _ (hl w).le
  have cu : ∀ x, ((-U4 lam b (J + v) x j k l).toNNReal : ℝ) = -U4 lam b (J + v) x j k l := fun x =>
    Real.coe_toNNReal _ (neg_nonneg.2 (lebowitz hl hK x j k l))
  simp only [gE, uE, Je, ENNReal.ofReal] at h
  norm_cast at h
  have h' := NNReal.coe_le_coe.2 h
  push_cast [c, cK, cv, cl, cu] at h'
  refine h'.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end

end DSTriviality.PhiFour
