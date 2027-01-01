import RealTime.DsMThNear

/-!
# The two-point function along a world line, in the complex strip

`GM m z = FM m (-cosh z)` is the two-point function at the geodesic "distance" `z + iπ`.  It is holomorphic on `|Im z| < π`, decays at `Re z → ±∞` uniformly on `|Im z| ≤ r < π`, and is unbounded at `z → iπ`.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace RealTime.DsM

variable {m : ℝ}

/-- The two-point function along a world line. -/
noncomputable def GM (m : ℝ) (z : ℂ) : ℂ := FM m (-Complex.cosh z)

lemma ch_norm (u y : ℝ) : ‖Complex.cosh ((u + y * Complex.I) / 2)‖ ^ 2 = (Real.cosh u + Real.cos y) / 2 := by
  have h : ‖Complex.cosh ((u + y * Complex.I) / 2)‖ ^ 2 = Real.cosh (u / 2) ^ 2 * Real.cos (y / 2) ^ 2 + Real.sinh (u / 2) ^ 2 * Real.sin (y / 2) ^ 2 := by
    have e : Complex.cosh ((u + y * Complex.I) / 2) = (Real.cosh (u / 2) * Real.cos (y / 2) : ℝ) + (Real.sinh (u / 2) * Real.sin (y / 2) : ℝ) * Complex.I := by
      rw [add_div, mul_div_right_comm, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
  have a := Real.cosh_sq (u / 2)
  have b := Real.sin_sq_add_cos_sq (y / 2)
  have c := Real.cosh_two_mul (u / 2)
  have d := Real.cos_two_mul (y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at c d
  rw [h, c, d]
  linear_combination ((Real.cos (y / 2)) ^ 2 - 1 / 2) * a + (Real.sinh (u / 2)) ^ 2 * b

/-- The distance of `-cosh z` to the cut. -/
lemma ch_low {r : ℝ} (hr : r < Real.pi) {z : ℂ} (hz : |z.im| ≤ r) (t : ℝ) : (1 + Real.cos r) / 2 * (Real.cosh t + Real.cosh z.re) ≤ ‖(Real.cosh t : ℂ) - -Complex.cosh z‖ := by
  set c := (1 + Real.cos r) / 2 with hc
  have r0 : 0 ≤ r := (abs_nonneg _).trans hz
  have q : Real.cos r ≤ Real.cos z.im := by rw [← Real.cos_abs z.im]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hr.le hz
  have p : -1 < Real.cos r := by rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi r0 le_rfl hr
  have p1 := Real.cos_le_one r
  have c0 : 0 < c := by rw [hc]; linarith
  have e : (Real.cosh t : ℂ) - -Complex.cosh z = 2 * (Complex.cosh (((t + z.re : ℝ) + z.im * Complex.I) / 2) * Complex.cosh (((t - z.re : ℝ) + ((-z.im : ℝ) : ℂ) * Complex.I) / 2)) := by
    have hz' : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
    have e1 : (((t + z.re : ℝ) : ℂ) + z.im * Complex.I) / 2 = t / 2 + z / 2 := by push_cast; linear_combination hz' / 2
    have e2 : (((t - z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) / 2 = t / 2 - z / 2 := by push_cast; linear_combination -hz' / 2
    have a := Complex.cosh_two_mul ((t : ℂ) / 2)
    have b := Complex.cosh_two_mul (z / 2)
    have a' := Complex.cosh_sq ((t : ℂ) / 2)
    have b' := Complex.cosh_sq (z / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at a b
    rw [e1, e2, Complex.cosh_add, Complex.cosh_sub, Complex.ofReal_cosh, a, b]
    linear_combination (1 - 2 * Complex.cosh (z / 2) ^ 2) * a' + (-1 - 2 * Complex.sinh ((t : ℂ) / 2) ^ 2) * b'
  have s : ∀ u : ℝ, c * (Real.cosh u + 1) ≤ Real.cosh u + Real.cos z.im := fun u => by
    have := Real.one_le_cosh u
    rw [hc]; nlinarith
  have pr : Real.cosh t + Real.cosh z.re = 2 * (Real.cosh ((t + z.re) / 2) * Real.cosh ((t - z.re) / 2)) := by
    have e1 := Real.cosh_add ((t + z.re) / 2) ((t - z.re) / 2)
    have e2 := Real.cosh_sub ((t + z.re) / 2) ((t - z.re) / 2)
    rw [show (t + z.re) / 2 + (t - z.re) / 2 = t by ring] at e1
    rw [show (t + z.re) / 2 - (t - z.re) / 2 = z.re by ring] at e2
    linarith
  have half : ∀ u : ℝ, Real.cosh (u / 2) ^ 2 = (Real.cosh u + 1) / 2 := fun u => by
    have a := Real.cosh_two_mul (u / 2)
    have b := Real.cosh_sq (u / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at a; linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ch_norm, ch_norm, pr, mul_pow 2, mul_pow (Real.cosh _), half, half, Real.cos_neg]
  have s1 := s (t + z.re)
  have s2 := s (t - z.re)
  have n : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  rw [n]
  have := mul_le_mul s1 s2 (mul_nonneg c0.le (by linarith [Real.one_le_cosh (t - z.re)])) ((mul_nonneg c0.le (by linarith [Real.one_le_cosh (t + z.re)])).trans s1)
  linarith

lemma ch_cut {z : ℂ} (hz : |z.im| < Real.pi) : -Complex.cosh z ∈ Cut := by
  by_contra k
  have k : ¬(1 - -Complex.cosh z ∈ Complex.slitPlane) := k
  rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at k
  obtain ⟨k1, k2⟩ := k
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.sub_im, Complex.one_im, Complex.neg_im] at k1 k2
  have x1 : 1 ≤ -(Complex.cosh z).re := by linarith
  have h := ch_low hz le_rfl (Real.arcosh (-(Complex.cosh z).re))
  have e : ((-(Complex.cosh z).re : ℝ) : ℂ) - -Complex.cosh z = 0 := by apply Complex.ext <;> simp; linarith
  rw [Real.cosh_arcosh x1, e, norm_zero] at h
  have p : -1 < Real.cos |z.im| := by rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hz
  have := mul_pos (by linarith : 0 < (1 + Real.cos |z.im|) / 2) (by linarith [Real.cosh_pos z.re] : 0 < -(Complex.cosh z).re + Real.cosh z.re)
  linarith

lemma GM_holo (km : kap m < 3 / 2) : DifferentiableOn ℂ (GM m) {z | |z.im| < Real.pi} :=
  (FM_holo km).comp Complex.differentiable_cosh.neg.differentiableOn fun _ hz => ch_cut hz

lemma GM_even (m : ℝ) (z : ℂ) : GM m (-z) = GM m z := by unfold GM; rw [Complex.cosh_neg]

/-- **Uniform decay** in the strip: `cosh(Re z)^{-δ}` for every `δ < 3/2 - Re ν`. -/
theorem GM_le {δ : ℝ} (d0 : 0 ≤ δ) (hd : kap m + δ < 3 / 2) {r : ℝ} (hr : r < Real.pi) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ r → ‖GM m z‖ ≤ C * Real.cosh z.re ^ (-δ) := by
  rcases lt_or_ge r 0 with n | r0
  · exact ⟨0, le_rfl, fun z hz => absurd ((abs_nonneg _).trans hz) (not_le.2 n)⟩
  set c := (1 + Real.cos r) / 2 with hc
  have p : -1 < Real.cos r := by rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi r0 le_rfl hr
  have c0 : 0 < c := by rw [hc]; linarith
  have I := rap_int (kap_nonneg m) (show kap m < 3 / 2 - δ by linarith)
  have J0 : 0 ≤ ∫ t : ℝ, Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2 - δ)) := integral_nonneg fun t => mul_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (Real.cosh_pos _).le _)
  refine ⟨C3 * (c ^ (-(3 / 2) : ℝ) * ∫ t : ℝ, Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2 - δ))), by have := C3_pos; positivity, fun z hz => ?_⟩
  have b : ∀ t : ℝ, ‖(cM m t : ℂ) * ((Real.cosh t : ℂ) - -Complex.cosh z) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤ c ^ (-(3 / 2) : ℝ) * Real.cosh z.re ^ (-δ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2 - δ))) := fun t => by
    have l := ch_low hr hz t
    rw [← hc] at l
    have ct := Real.cosh_pos t
    have cz := Real.cosh_pos z.re
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_real]
    have a := Real.rpow_le_rpow_of_nonpos (by positivity) l (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
    have a' : (c * (Real.cosh t + Real.cosh z.re)) ^ (-(3 / 2) : ℝ) ≤ c ^ (-(3 / 2) : ℝ) * (Real.cosh z.re ^ (-δ) * Real.cosh t ^ (-(3 / 2 - δ))) := by
      rw [Real.mul_rpow c0.le (by positivity), show (-(3 / 2) : ℝ) = -δ + -(3 / 2 - δ) by ring, Real.rpow_add (by positivity : 0 < Real.cosh t + Real.cosh z.re)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
      · exact Real.rpow_le_rpow_of_nonpos cz (by linarith) (by linarith)
      · exact Real.rpow_le_rpow_of_nonpos ct (by linarith) (by linarith [kap_nonneg m])
    calc _ ≤ Real.cosh (kap m * t) * (c ^ (-(3 / 2) : ℝ) * (Real.cosh z.re ^ (-δ) * Real.cosh t ^ (-(3 / 2 - δ)))) :=
          mul_le_mul (cM_le m t) (a.trans a') (Real.rpow_nonneg (norm_nonneg _) _) (Real.cosh_pos _).le
      _ = _ := by ring
  have := norm_integral_le_of_norm_le (I.const_mul _) (ae_of_all _ b)
  rw [integral_const_mul] at this
  unfold GM FM Ia
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg C3_pos.le]
  calc _ ≤ C3 * _ := mul_le_mul_of_nonneg_left this C3_pos.le
    _ = _ := by ring

lemma GM_bdd (km : kap m < 3 / 2) {r : ℝ} (hr : r < Real.pi) : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ r → ‖GM m z‖ ≤ C := by
  obtain ⟨C, -, h⟩ := GM_le (m := m) le_rfl (by simpa using km) hr
  exact ⟨C, fun z hz => by simpa using h z hz⟩

lemma GM_axis (m : ℝ) {y : ℝ} (h0 : 0 < y) (h1 : y < Real.pi) : GM m (Complex.I * y) = ((FM m (-Real.cos y : ℝ)).re : ℂ) := by
  have b : -Real.cos y < 1 := by
    have : -1 < Real.cos y := by rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    linarith
  unfold GM
  rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_neg, FM_kR m b, Complex.ofReal_re]

/-- The singularity at `iπ`. -/
lemma GM_top (km : kap m < 3 / 2) : Tendsto (fun y : ℝ => (FM m (-Real.cos y : ℝ)).re) (𝓝[<] Real.pi) atTop := by
  have pi0 := Real.pi_pos
  refine (FM_top km).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have := (by fun_prop : Continuous fun y : ℝ => -Real.cos y).tendsto Real.pi
    rw [Real.cos_pi, neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT pi0] with y hy
    have : -1 < Real.cos y := by rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hy.1.le le_rfl hy.2
    exact (by linarith : -Real.cos y < 1)

end RealTime.DsM
