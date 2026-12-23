module

public import DSTriviality.Stereo

/-!
# The Laplace operator of the sphere in the chart

For a function `F` of class `C²` on `ℝ⁵` and `g(y) = W(y) F(st y)`: `Δ g = W³ (Δ_S F - 2F)∘st` (`lap_chart`).  This is the conformal covariance of
`-Δ + 2` on `S⁴`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace DSTriviality.S4

open FlatTriviality

/-- The extension of `F` that is constant on rays. -/
noncomputable def ext (F : E5 → ℝ) (x : E5) : ℝ := F (‖x‖⁻¹ • x)

lemma ext_smooth {F : E5 → ℝ} (hF : ContDiff ℝ 2 F) {x : E5} (hx : x ≠ 0) : ContDiffAt ℝ 2 (ext F) x := by
  unfold ext
  have a : ContDiffAt ℝ 2 (fun x : E5 => ‖x‖⁻¹) x := (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  exact hF.contDiffAt.comp x (a.smul contDiffAt_id)

lemma ext_st (F : E5 → ℝ) (y : Fin 4 → ℝ) : ext F (st y) = F (st y) := by unfold ext; rw [st_norm, inv_one, one_smul]

lemma ext_ray (F : E5 → ℝ) {r : ℝ} (hr : 0 < r) (x : E5) : ext F (r • x) = ext F x := by
  unfold ext
  rw [norm_smul, smul_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv]
  congr 2
  field_simp

section two
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {c : ℝ → E} {c1 : ℝ → E} {c2 : E} {w w1 : ℝ → ℝ} {w2 : ℝ}

/-- The first derivative along a curve. -/
lemma curve_one {s : ℝ} (hf : DifferentiableAt ℝ f (c s)) (hc : HasDerivAt c (c1 s) s) (hw : HasDerivAt w (w1 s) s) :
    HasDerivAt (fun s => w s * f (c s)) (w1 s * f (c s) + w s * fderiv ℝ f (c s) (c1 s)) s :=
  hw.mul (hf.hasFDerivAt.comp_hasDerivAt s hc)

/-- The second derivative along a curve. -/
lemma curve_two (hf : ContDiffAt ℝ 2 f (c 0)) (hc : HasDerivAt c (c1 0) 0) (hw : HasDerivAt w (w1 0) 0) (h1 : HasDerivAt c1 c2 0) (h2 : HasDerivAt w1 w2 0) :
    HasDerivAt (fun s => w1 s * f (c s) + w s * fderiv ℝ f (c s) (c1 s))
      (w2 * f (c 0) + 2 * w1 0 * fderiv ℝ f (c 0) (c1 0) + w 0 * (fderiv ℝ (fderiv ℝ f) (c 0) (c1 0) (c1 0) + fderiv ℝ f (c 0) c2)) 0 := by
  have d1 : DifferentiableAt ℝ f (c 0) := hf.differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) (c 0) := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have a := h2.mul (d1.hasFDerivAt.comp_hasDerivAt 0 hc)
  have b := hw.mul ((d2.hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply h1)
  refine (a.add b).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

end two

/-- The basis vectors. -/
noncomputable def ev (i : Fin 5) : E5 := EuclideanSpace.single i 1

/-- The derivative of `st` in direction `i`. -/
noncomputable def tg (i : Fin 4) (y : Fin 4 → ℝ) : E5 := W y • (ev i.succ - y i • (st y + ev 0))

/-- The derivative of `tg i` in direction `i`. -/
noncomputable def tg2 (i : Fin 4) (y : Fin 4 → ℝ) : E5 :=
  (-(W y ^ 2 * y i)) • (ev i.succ - y i • (st y + ev 0)) + W y • -((st y + ev 0) + y i • tg i y)

section line
variable (y : Fin 4 → ℝ) (i : Fin 4)

/-- The line through `y` in direction `i`. -/
noncomputable def ln (s : ℝ) : Fin 4 → ℝ := y + s • Pi.single i 1

lemma ln_ln (s t : ℝ) : ln (ln y i s) i t = ln y i (s + t) := by unfold ln; rw [add_assoc, ← add_smul]

lemma ln_zero : ln y i 0 = y := by unfold ln; simp

lemma ln_self (s : ℝ) : ln y i s i = y i + s := by unfold ln; simp

/-- A derivative at zero for all base points is a derivative everywhere. -/
lemma shift_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : (Fin 4 → ℝ) → E} (h : ∀ y, HasDerivAt (fun s => f (ln y i s)) (g y) 0) (s : ℝ) :
    HasDerivAt (fun s => f (ln y i s)) (g (ln y i s)) s := by
  have a := h (ln y i s)
  simp only [ln_ln] at a
  have b : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have a' : HasDerivAt (fun t => f (ln y i (s + t))) (g (ln y i s)) (s - s) := by rwa [sub_self]
  have := HasDerivAt.scomp (h := fun t : ℝ => t - s) (g₁ := fun t => f (ln y i (s + t))) s a' b
  simpa [Function.comp_def] using this

lemma W_line : HasDerivAt (fun s => W (ln y i s)) (-(W y ^ 2 * y i)) 0 := by
  have := W_deriv (y := y) (y' := Pi.single i 1)
  simp [Pi.single_apply] at this
  exact this

lemma st_line : HasDerivAt (fun s => st (ln y i s)) (tg i y) 0 := by
  have w := W_line y i
  have : HasDerivAt (fun s => (WithLp.toLp 2 (fun j => st (ln y i s) j) : E5)) (WithLp.toLp 2 fun j => tg i y j) 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun j => ?_)
    refine Fin.cases ?_ (fun k => ?_) j
    · refine (w.sub_const 1).congr_deriv ?_
      simp [tg, ev, st_0]; ring
    · have z : HasDerivAt (fun s => ln y i s k) ((Pi.single i 1 : Fin 4 → ℝ) k) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : Fin 4 → ℝ) k)).const_add (y k)
        simpa [ln] using this
      have := w.mul z
      simp only [st_s]
      refine this.congr_deriv ?_
      simp only [tg, ev, ln_zero, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, st_s, smul_eq_mul, PiLp.single_apply, Pi.single_apply, Fin.succ_inj, Fin.succ_ne_zero, ite_false]
      split_ifs <;> ring
  exact this

lemma tg_line : HasDerivAt (fun s => tg i (ln y i s)) (tg2 i y) 0 := by
  have w := W_line y i
  have z : HasDerivAt (fun s => ln y i s i) 1 0 := by simpa [ln_self] using (hasDerivAt_id (0 : ℝ)).const_add (y i)
  have z' : HasDerivAt (fun s => ln y i s i • (st (ln y i s) + ev 0)) (y i • tg i y + (1 : ℝ) • (st y + ev 0)) 0 := by
    have := z.smul ((st_line y i).add_const (ev 0))
    simp only [ln_zero] at this
    exact this
  have a := w.smul (z'.const_sub (ev i.succ))
  refine a.congr_deriv ?_
  simp only [ln_zero, tg2, one_smul]
  module

lemma dW_line : HasDerivAt (fun s => -(W (ln y i s) ^ 2 * ln y i s i)) (2 * W y ^ 3 * y i ^ 2 - W y ^ 2) 0 := by
  have w := W_line y i
  have z : HasDerivAt (fun s => ln y i s i) 1 0 := by simpa [ln_self] using (hasDerivAt_id (0 : ℝ)).const_add (y i)
  refine (((w.pow 2).mul z).neg).congr_deriv ?_
  simp only [ln_zero, Pi.pow_apply]
  push_cast; ring

end line

/-! ### An orthonormal basis at `st y` -/

lemma W_sum (y : Fin 4 → ℝ) : W y * ∑ i, y i ^ 2 = 2 - W y := by linear_combination W_den y

/-- The point itself and the directions of the chart. -/
noncomputable def fr (y : Fin 4 → ℝ) : Fin 5 → E5 := Fin.cons (st y) fun i => ev i.succ - y i • (st y + ev 0)

lemma st_sq (y : Fin 4 → ℝ) : inner ℝ (st y) (st y) = 1 := by rw [real_inner_self_eq_norm_sq, st_norm]; norm_num

lemma ev_in (v : E5) (i : Fin 5) : inner ℝ v (ev i) = v i := by unfold ev; rw [EuclideanSpace.inner_single_right]; simp

lemma ev_in' (v : E5) (i : Fin 5) : inner ℝ (ev i) v = v i := by rw [real_inner_comm, ev_in]

lemma ev_ap (i j : Fin 5) : ev i j = if j = i then 1 else 0 := by unfold ev; rw [PiLp.single_apply]

lemma fr_on (y : Fin 4 → ℝ) : Orthonormal ℝ (fr y) := by
  rw [orthonormal_iff_ite]
  have s := st_sq y
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simpa [fr] using s
  · simp only [fr, Fin.cons_zero, Fin.cons_succ, inner_sub_right, inner_smul_right, inner_add_right, ev_in, s, st_0, st_s]
    rw [ite_eq_right (Fin.succ_ne_zero j).symm]; ring
  · simp only [fr, Fin.cons_zero, Fin.cons_succ, inner_sub_left, inner_smul_left, inner_add_left, ev_in', s, st_0, st_s]
    rw [ite_eq_right (Fin.succ_ne_zero i)]; simp; ring
  · simp only [fr, Fin.cons_succ, inner_sub_left, inner_smul_left, inner_add_left, inner_sub_right, inner_smul_right, inner_add_right, ev_in, ev_in', s, st_0, st_s, ev_ap,
      Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ite_false, ite_true]
    simp only [conj_trivial, eq_comm (a := j) (b := i)]
    split_ifs with h
    · subst h; ring
    · ring

/-- The basis. -/
noncomputable def frB (y : Fin 4 → ℝ) : OrthonormalBasis (Fin 5) ℝ E5 :=
  (basisOfOrthonormalOfCardEqFinrank (fr_on y) (by simp)).toOrthonormalBasis (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact fr_on y)

lemma frB_ap (y : Fin 4 → ℝ) (i : Fin 5) : frB y i = fr y i := by unfold frB; simp

lemma tg_fr (y : Fin 4 → ℝ) (i : Fin 4) : tg i y = W y • fr y i.succ := by simp [tg, fr]

lemma st_ne (y : Fin 4 → ℝ) : st y ≠ 0 := fun h => by have := st_norm y; rw [h, norm_zero] at this; exact zero_ne_one this

/-- No derivative along a ray on which the function is constant. -/
lemma ray_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E} (hf : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 f (s • p))
    (h : ∀ s : ℝ, 0 < s → f (s • p) = f p) : fderiv ℝ f p p = 0 ∧ fderiv ℝ (fderiv ℝ f) p p p = 0 := by
  have c : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (1 + s) • p) p s := fun s => by simpa using ((hasDerivAt_id s).const_add 1).smul_const p
  have o : ∀ s : ℝ, 0 < 1 + s → ∀ᶠ t in 𝓝 s, 0 < 1 + t := fun s hs => (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hs)
  have D : ∀ s : ℝ, 0 < 1 + s → 0 * f ((1 + s) • p) + 1 * fderiv ℝ f ((1 + s) • p) p = 0 := fun s hs => by
    have a := curve_one (c := fun s : ℝ => (1 + s) • p) (c1 := fun _ => p) (w := fun _ => 1) (w1 := fun _ => 0) ((hf _ hs).differentiableAt (by norm_num)) (c s) (hasDerivAt_const s 1)
    exact a.unique ((hasDerivAt_const s (f p)).congr_of_eventuallyEq ((o s hs).mono fun t ht => by simp [h _ ht]))
  have p0 : (0 : ℝ) < 1 + 0 := by norm_num
  have b := curve_two (c := fun s : ℝ => (1 + s) • p) (c1 := fun _ => p) (w := fun _ => 1) (w1 := fun _ => 0) (hf _ p0) (c 0) (hasDerivAt_const 0 1) (hasDerivAt_const 0 p) (hasDerivAt_const 0 0)
  have e := b.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq ((o 0 p0).mono fun t ht => D t ht))
  have d := D 0 p0
  simp only [add_zero, one_smul] at d e
  constructor
  · simpa using d
  · simpa using e

lemma bil_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (v : E) : B (c • v) (c • v) = c ^ 2 * B v v := by
  rw [map_smul, map_smul]
  change c * (c * B v v) = _
  ring

section lap
variable {F : E5 → ℝ} (hF : ContDiff ℝ 2 F) (y : Fin 4 → ℝ)
include hF

/-- The first derivatives of `W F∘st`. -/
noncomputable def d1 (F : E5 → ℝ) (i : Fin 4) (y : Fin 4 → ℝ) : ℝ := -(W y ^ 2 * y i) * ext F (st y) + W y * fderiv ℝ (ext F) (st y) (tg i y)

/-- The second derivatives of `W F∘st`. -/
noncomputable def d2 (F : E5 → ℝ) (i : Fin 4) (y : Fin 4 → ℝ) : ℝ := (2 * W y ^ 3 * y i ^ 2 - W y ^ 2) * ext F (st y) + 2 * -(W y ^ 2 * y i) * fderiv ℝ (ext F) (st y) (tg i y) +
  W y * (fderiv ℝ (fderiv ℝ (ext F)) (st y) (tg i y) (tg i y) + fderiv ℝ (ext F) (st y) (tg2 i y))

lemma d1_line (i : Fin 4) : HasDerivAt (fun s => W (ln y i s) * ext F (st (ln y i s))) (d1 F i y) 0 := by
  have := curve_one (f := ext F) (c := fun s => st (ln y i s)) (c1 := fun s => tg i (ln y i s)) (w := fun s => W (ln y i s)) (w1 := fun s => -(W (ln y i s) ^ 2 * ln y i s i)) (s := 0)
    ((ext_smooth hF (st_ne _)).differentiableAt (by norm_num)) (by simpa [ln_zero] using st_line y i) (by simpa [ln_zero] using W_line y i)
  simp only [ln_zero] at this
  exact this

lemma d2_line (i : Fin 4) : HasDerivAt (fun s => d1 F i (ln y i s)) (d2 F i y) 0 := by
  have := curve_two (f := ext F) (c := fun s => st (ln y i s)) (c1 := fun s => tg i (ln y i s)) (w := fun s => W (ln y i s)) (w1 := fun s => -(W (ln y i s) ^ 2 * ln y i s i))
    (ext_smooth hF (st_ne _)) (by simpa [ln_zero] using st_line y i) (by simpa [ln_zero] using W_line y i) (tg_line y i) (dW_line y i)
  simp only [ln_zero] at this
  exact this

omit hF in
lemma tg_sum : ∑ i, ((2 * -(W y ^ 2 * y i)) • tg i y + W y • tg2 i y) = (-(4 * W y ^ 3)) • st y := by
  have h := W_sum y
  rw [Fin.sum_univ_four] at h
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.sum_univ_four, tg2, tg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, st_0, ev_ap, smul_eq_mul, (Fin.succ_ne_zero _).symm, ite_false, ite_true]
    linear_combination (4 * W y ^ 3) * h
  · simp only [Fin.sum_univ_four, tg2, tg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, st_s, ev_ap, smul_eq_mul, Fin.succ_ne_zero, Fin.succ_inj, ite_false]
    fin_cases k <;> simp
    · linear_combination (4 * W y ^ 3 * y 0) * h
    · linear_combination (4 * W y ^ 3 * y 1) * h
    · linear_combination (4 * W y ^ 3 * y 2) * h
    · linear_combination (4 * W y ^ 3 * y 3) * h

/-- **Conformal covariance.** -/
theorem lap_chart : ∑ i, d2 F i y = W y ^ 3 * (Laplacian.laplacian (ext F) (st y) - 2 * ext F (st y)) := by
  obtain ⟨r1, r2⟩ := ray_flat (f := ext F) (p := st y) (fun s hs => ext_smooth hF (smul_ne_zero hs.ne' (st_ne y))) fun s hs => ext_ray F hs _
  have L : Laplacian.laplacian (ext F) (st y) * W y ^ 2 = ∑ i, fderiv ℝ (fderiv ℝ (ext F)) (st y) (tg i y) (tg i y) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (frB y)]
    beta_reduce
    rw [Fin.sum_univ_succ (n := 4)]
    simp only [frB_ap, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show fr y 0 = st y from rfl, r2, zero_add, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [tg_fr, bil_smul]; ring
  have G : ∑ i, (2 * -(W y ^ 2 * y i) * fderiv ℝ (ext F) (st y) (tg i y) + W y * fderiv ℝ (ext F) (st y) (tg2 i y)) = 0 := by
    have := congrArg (fderiv ℝ (ext F) (st y)) (tg_sum y)
    rw [map_smul, r1, smul_zero, map_sum] at this
    simpa only [map_add, map_smul, smul_eq_mul] using this
  have S : ∑ i, (2 * W y ^ 3 * y i ^ 2 - W y ^ 2) = -(2 * W y ^ 3) := by
    rw [sum_sub_distrib, ← mul_sum]; simp
    linear_combination 2 * W y ^ 2 * W_sum y
  calc ∑ i, d2 F i y = (∑ i, (2 * W y ^ 3 * y i ^ 2 - W y ^ 2)) * ext F (st y) + W y * (∑ i, fderiv ℝ (fderiv ℝ (ext F)) (st y) (tg i y) (tg i y)) +
        ∑ i, (2 * -(W y ^ 2 * y i) * fderiv ℝ (ext F) (st y) (tg i y) + W y * fderiv ℝ (ext F) (st y) (tg2 i y)) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by unfold d2; ring
    _ = _ := by rw [S, G, ← L]; ring

end lap

end DSTriviality.S4
