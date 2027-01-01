import RealTime.DsMGreenLim
import RealTime.DsMThGamma
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The limit `M² → 0`: the two-point function

`FM_zero`: `FM m b - 3/(8π² m) → (8π²)⁻¹ (1/(1 - b) - log((1 - b)/2) - 7/3)` as `m → 0` from above, for every `b` outside of the cut.
* `J0`: the difference `FM m b - FM m (-1)` converges to an integral (`J0_lim`), which is computed for real `b` by a primitive (`J0_real`) and for the other `b` by analytic continuation (`J0_eq`).
* `FM_m1`: `FM m (-1) - 3/(8π² m) → -11/(48π²)`, from the closed form `Γ(D) Γ(3 - D)/(16π²)`, `D(3 - D) = m`.
-/

open MeasureTheory Filter Topology Set

namespace RealTime.DsM

variable {m : ℝ}

lemma m1_Cut : (-1 : ℂ) ∈ Cut := by have := real_Cut (b := -1) (by norm_num); simpa using this

lemma slit_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : (1 - t : ℝ) * (a : ℂ) + t * z ∈ Complex.slitPlane := by
  rcases t0.eq_or_lt with rfl | t0
  · have : (a : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ha
    simpa using this
  · rw [Complex.mem_slitPlane_iff] at hz ⊢
    rw [← Complex.ofReal_mul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    have h : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.le
    exact hz.imp (fun q => by have := mul_pos t0 q; linarith) fun q => mul_ne_zero t0.ne' q

/-- The segment to `-1`. -/
lemma seg_Cut {b : ℂ} (hb : b ∈ Cut) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : (1 - t : ℝ) * (-1 : ℂ) + t * b ∈ Cut := by
  have := slit_pos two_pos (show 1 - b ∈ Complex.slitPlane from hb) t0 t1
  change 1 - _ ∈ Complex.slitPlane
  convert this using 1; push_cast; ring

/-- The distance to the cut, uniformly on compact sets. -/
lemma Cut_cpt {S : Set ℂ} (hS : IsCompact S) (sub : S ⊆ Cut) : ∃ δ > 0, ∀ b ∈ S, ∀ t : ℝ, δ * Real.cosh t ≤ ‖(Real.cosh t : ℂ) - b‖ := by
  refine hS.induction_on (p := fun S => ∃ δ > 0, ∀ b ∈ S, ∀ t : ℝ, δ * Real.cosh t ≤ ‖(Real.cosh t : ℂ) - b‖) ⟨1, one_pos, fun _ h => h.elim⟩ (fun s t st ⟨δ, d, h⟩ => ⟨δ, d, fun b hb => h b (st hb)⟩)
    (fun s t ⟨δ, d, h⟩ ⟨δ', d', h'⟩ => ⟨min δ δ', lt_min d d', fun b hb u => ?_⟩) fun b hb => ?_
  · have c := Real.cosh_pos u
    rcases hb with hb | hb
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) c.le).trans (h b hb u)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) c.le).trans (h' b hb u)
  · obtain ⟨R, R0, δ, d, -, h⟩ := Cut_low (sub hb)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b R0), δ, d, h⟩

/-- The integrand of the difference. -/
noncomputable def j0 (b : ℂ) (t : ℝ) : ℂ := ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) - ((Real.cosh t : ℂ) - (-1)) ^ ((-(3 / 2) : ℝ) : ℂ)

lemma seg_g (c b : ℂ) (u : ℝ) : HasDerivAt (fun u : ℝ => c - (((1 - u : ℝ) : ℂ) * (-1) + u * b)) (-(b + 1)) u := by
    have a := (hasDerivAt_id u).ofReal_comp
    have : HasDerivAt (fun u : ℝ => c - (-1 + (u : ℂ) * (b + 1))) (-(1 * (b + 1))) u := ((a.mul_const (b + 1)).const_add (-1)).const_sub _
    rw [one_mul] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only; push_cast; ring
lemma cp {g : ℝ → ℂ} {g' : ℂ} {u : ℝ} (h : HasDerivAt g g' u) (k : g u ∈ Complex.slitPlane) : HasDerivAt (fun u => g u ^ ((-(3 / 2) : ℝ) : ℂ)) (((-(3 / 2) : ℝ) : ℂ) * g u ^ ((-(5 / 2) : ℝ) : ℂ) * g') u := by
  have o := (hasDerivAt_id (g u)).cpow_const (c := ((-(3 / 2) : ℝ) : ℂ)) k
  have e : ((-(3 / 2) : ℝ) : ℂ) - 1 = ((-(5 / 2) : ℝ) : ℂ) := by push_cast; ring
  refine (HasDerivAt.comp u o h).congr_deriv ?_
  simp only [id, mul_one, e]

/-- One value of the rapidity. -/
lemma j0_seg {b c : ℂ} {B : ℝ} (h : ∀ u ∈ Icc (0 : ℝ) 1, c - (((1 - u : ℝ) : ℂ) * (-1) + u * b) ∈ Complex.slitPlane ∧ ‖(c - (((1 - u : ℝ) : ℂ) * (-1) + u * b)) ^ ((-(5 / 2) : ℝ) : ℂ)‖ ≤ B) {M : ℝ} (nb : ‖b + 1‖ ≤ M) :
    ‖(c - b) ^ ((-(3 / 2) : ℝ) : ℂ) - (c - (-1)) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤ 3 / 2 * B * M := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩).2
  have n := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu => (cp (seg_g c b u) (h u hu).1).hasDerivWithinAt) (C := 3 / 2 * B * M) (fun u hu => by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, show |(-(3 / 2) : ℝ)| = 3 / 2 by rw [abs_neg, abs_of_pos]; norm_num]
    have := (h u hu).2
    gcongr) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have e1 : ((1 - (1 : ℝ) : ℝ) : ℂ) * (-1) + ((1 : ℝ) : ℂ) * b = b := by simp
  have e0 : ((1 - (0 : ℝ) : ℝ) : ℂ) * (-1) + ((0 : ℝ) : ℂ) * b = -1 := by simp
  rw [e0, e1, sub_zero, norm_one, mul_one] at n
  exact n

/-- The difference decays faster, locally uniformly. -/
lemma j0_bd {b0 : ℂ} (h : b0 ∈ Cut) : ∃ R > 0, ∃ C : ℝ, Metric.ball b0 R ⊆ Cut ∧ ∀ b ∈ Metric.ball b0 R, ∀ t, ‖j0 b t‖ ≤ C * Real.cosh t ^ (-(5 / 2) : ℝ) := by
  obtain ⟨R', R0', hR'⟩ := Metric.isOpen_iff.1 Cut_open b0 h
  have R0 : 0 < R' / 2 := by positivity
  have cb : Metric.closedBall b0 (R' / 2) ⊆ Cut := (Metric.closedBall_subset_ball (by linarith)).trans hR'
  have cS : IsCompact ((fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) * (-1) + p.2 * p.1) '' (Metric.closedBall b0 (R' / 2) ×ˢ Icc 0 1)) := ((isCompact_closedBall b0 _).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨δ, d, low⟩ := Cut_cpt cS (by
    rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    exact seg_Cut (cb hb) ht.1 ht.2)
  refine ⟨R' / 2, R0, 3 / 2 * (δ ^ (-(5 / 2) : ℝ)) * (‖b0‖ + R' / 2 + 1), (Metric.ball_subset_closedBall).trans cb, fun b hb t => ?_⟩
  have hb' := Metric.ball_subset_closedBall hb
  refine (j0_seg (M := ‖b0‖ + R' / 2 + 1) (fun u hu => ⟨Cut_cosh (seg_Cut (cb hb') hu.1 hu.2) t, pw_bd (a := 5 / 2) (by norm_num) d (Real.cosh_pos t) (low _ ⟨(b, u), ⟨hb', hu⟩, rfl⟩ t)⟩) ?_).trans (le_of_eq (by ring))
  have := norm_sub_norm_le b b0
  rw [Metric.mem_closedBall, dist_eq_norm] at hb'
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

/-- The limit of the difference. -/
noncomputable def J0 (b : ℂ) : ℂ := ∫ t : ℝ, (Real.cosh (3 / 2 * t) : ℂ) * j0 b t

lemma j0_cont {b : ℂ} (hb : b ∈ Cut) : Continuous (j0 b) := (pw_cont hb _).sub (pw_cont m1_Cut _)

lemma j0_dom (C : ℝ) : Integrable fun t : ℝ => C * (Real.cosh (3 / 2 * t) * Real.cosh t ^ (-(5 / 2) : ℝ)) := (rap_int (by norm_num) (by norm_num)).const_mul C

lemma J0_holo : DifferentiableOn ℂ J0 Cut := by
  refine holo_int (fun b hb => ((by fun_prop : Continuous fun t : ℝ => (Real.cosh (3 / 2 * t) : ℂ)).mul (j0_cont hb)).aestronglyMeasurable) (fun t b hb => ?_) fun b0 h0 => ?_
  · have a : DifferentiableAt ℂ (fun b : ℂ => (Real.cosh t : ℂ) - b) b := by fun_prop
    exact (((a.cpow_const (Cut_cosh hb t)).sub_const _).const_mul _).differentiableWithinAt
  · obtain ⟨R, R0, C, sub, H⟩ := j0_bd h0
    refine ⟨R, R0, _, j0_dom C, sub, fun b hb t => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (H b hb t) (Real.cosh_pos _).le

lemma cM_le0 (h0 : 0 < m) (t : ℝ) : |cM m t| ≤ Real.cosh (3 / 2 * t) := by
  refine (cM_le m t).trans ?_
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (kap_nonneg m), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact mul_le_mul_of_nonneg_right (kap_lt h0).le (abs_nonneg t)

lemma cM_lim0 (t : ℝ) : Tendsto (fun m => cM m t) (𝓝[>] 0) (𝓝 (Real.cosh (3 / 2 * t))) := by
  have c : Continuous fun m : ℝ => Real.cosh (√(9 / 4 - m) * t) := by fun_prop
  have t0 := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [sub_zero, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at t0
  refine t0.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 9 / 4))] with m hm
  have hm : m < 9 / 4 := hm
  unfold cM; rw [ite_eq_left hm.le]; norm_num

/-- **The difference converges.** -/
theorem J0_lim {b : ℂ} (hb : b ∈ Cut) : Tendsto (fun m => FM m b - FM m (-1)) (𝓝[>] 0) (𝓝 (C3 * J0 b)) := by
  obtain ⟨R, R0, C, sub, H⟩ := j0_bd hb
  have T : Tendsto (fun m => ∫ t : ℝ, (cM m t : ℂ) * j0 b t) (𝓝[>] 0) (𝓝 (J0 b)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun m => ((Complex.continuous_ofReal.comp (cM_cont m)).mul (j0_cont hb)).aestronglyMeasurable) ?_ (j0_dom C) (ae_of_all _ fun t => ?_)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      refine ae_of_all _ fun t => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul (cM_le0 hm t) (H b (Metric.mem_ball_self R0) t) (norm_nonneg _) (Real.cosh_pos _).le
    · exact ((Complex.continuous_ofReal.tendsto _).comp (cM_lim0 t)).mul_const _
  refine (T.const_mul (C3 : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have k := kap_lt (show 0 < m from hm)
  unfold FM Ia
  rw [← mul_sub, ← integral_sub (Ia_int k hb) (Ia_int k m1_Cut)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [j0]; ring)

end RealTime.DsM
