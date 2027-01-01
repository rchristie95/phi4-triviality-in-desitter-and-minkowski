import RealTime.DsMThUniq

/-!
# No ground state

If one matrix element of a unitary group is `a/cosh²(s/2)` with `a > 0`, or the exponential of this, then its generator is not bounded below: the function has a singularity at `s = iπ`.

This general file has the same content as `RealTime/KmsGround.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

lemma cosh_half (z : ℂ) : ‖Complex.cosh (z / 2) ^ 2‖ = (Real.cosh z.re + Real.cos z.im) / 2 := by
  have h : ‖Complex.cosh (z / 2)‖ ^ 2 = Real.cosh (z.re / 2) ^ 2 * Real.cos (z.im / 2) ^ 2 + Real.sinh (z.re / 2) ^ 2 * Real.sin (z.im / 2) ^ 2 := by
    have e : Complex.cosh (z / 2) = (Real.cosh (z.re / 2) * Real.cos (z.im / 2) : ℝ) + (Real.sinh (z.re / 2) * Real.sin (z.im / 2) : ℝ) * I := by
      conv_lhs => rw [← re_add_im z, add_div, mul_div_right_comm, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    rw [e, ← normSq_eq_norm_sq, normSq_add_mul_I]; ring
  have a := Real.cosh_sq (z.re / 2)
  have b := Real.sin_sq_add_cos_sq (z.im / 2)
  have c := Real.cosh_two_mul (z.re / 2)
  have d := Real.cos_two_mul (z.im / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at c d
  rw [norm_pow, h, c, d]
  linear_combination ((Real.cos (z.im / 2)) ^ 2 - 1 / 2) * a + (Real.sinh (z.re / 2)) ^ 2 * b

/-- A function with a singularity at `iπ` has no bounded continuation to the upper half-plane. -/
lemma no_ext {G : ℂ → ℂ} (d : DifferentiableOn ℂ G {z | -Real.pi < z.im ∧ z.im < Real.pi}) (b : ∀ r < Real.pi, ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ r → ‖G z‖ ≤ C)
    (u : Tendsto (fun y : ℝ => ‖G (I * y)‖) (𝓝[<] Real.pi) atTop) {𝓕 : ℂ → ℂ} (c : ContinuousOn 𝓕 {z | 0 ≤ z.im}) (h : DifferentiableOn ℂ 𝓕 {z | 0 < z.im}) {C : ℝ}
    (hC : ∀ z, 0 ≤ z.im → ‖𝓕 z‖ ≤ C) (e : ∀ s : ℝ, 𝓕 s = G s) : False := by
  have pi0 := Real.pi_pos
  have eq : ∀ y : ℝ, 0 < y → y < Real.pi → 𝓕 (I * y) = G (I * y) := fun y y0 y1 => by
    obtain ⟨C', hC'⟩ := b y y1
    have s1 : strip y ⊆ {z | 0 ≤ z.im} := fun z hz => hz.1
    have s2 : strip y ⊆ {z | -Real.pi < z.im ∧ z.im < Real.pi} := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have s3 : strip' y ⊆ {z | 0 < z.im} := fun z hz => hz.1
    have := strip_zero (β := y) (f := fun z => 𝓕 z - G z) y0 ((c.mono s1).sub (d.continuousOn.mono s2)) ((h.mono s3).sub (d.mono ((strip'_sub y).trans s2)))
      ⟨C + C', fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz.1) (hC' z hz.1 hz.2))⟩ (fun s => by rw [e, sub_self]) (z := I * y) ⟨by simpa using y0.le, by simp⟩
    exact sub_eq_zero.1 this
  have big := (u.eventually (eventually_gt_atTop C)).and (Ioo_mem_nhdsLT pi0)
  obtain ⟨y, hy, hy'⟩ := big.exists
  rw [← eq y hy'.1 hy'.2] at hy
  exact absurd (hC (I * y) (by simpa using hy'.1.le)) (not_le.2 hy)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The function `a/cosh²(z/2)`. -/
noncomputable def sech (a : ℝ) (z : ℂ) : ℂ := a / Complex.cosh (z / 2) ^ 2

lemma sech_ne {z : ℂ} (h : -Real.pi < z.im ∧ z.im < Real.pi) : Complex.cosh (z / 2) ^ 2 ≠ 0 := by
  rw [← norm_pos_iff, cosh_half]
  have : -1 < Real.cos z.im := by
    rw [← Real.cos_abs, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl (abs_lt.2 h)
  linarith [Real.one_le_cosh z.re]

lemma sech_diff (a : ℝ) : DifferentiableOn ℂ (sech a) {z | -Real.pi < z.im ∧ z.im < Real.pi} := fun z hz => by
  have dc : DifferentiableAt ℂ (fun z => Complex.cosh (z / 2) ^ 2) z := ((Complex.differentiable_cosh.comp (differentiable_id.div_const 2)).pow 2) z
  exact ((differentiableAt_const _).div dc (sech_ne hz)).differentiableWithinAt

lemma sech_bdd {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : r < Real.pi) : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ r → ‖sech a z‖ ≤ C := by
  refine ⟨a / ((1 + Real.cos r) / 2), fun z h0 h1 => ?_⟩
  have q : Real.cos r ≤ Real.cos z.im := Real.cos_le_cos_of_nonneg_of_le_pi h0 hr.le h1
  have p : -1 < Real.cos r := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (h0.trans h1) le_rfl hr
  rw [sech, norm_div, cosh_half, norm_real, Real.norm_of_nonneg ha.le]
  exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith [Real.one_le_cosh z.re])

lemma sech_axis (a y : ℝ) : sech a (I * y) = (a / Real.cos (y / 2) ^ 2 : ℝ) := by
  unfold sech
  rw [show I * (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I, ← ofReal_cos]; push_cast; rfl

lemma sech_top {a : ℝ} (ha : 0 < a) : Tendsto (fun y : ℝ => a / Real.cos (y / 2) ^ 2) (𝓝[<] Real.pi) atTop := by
  have pi0 := Real.pi_pos
  refine Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) |>.congr fun y => (div_eq_mul_inv _ _).symm
  · have : Tendsto (fun y : ℝ => Real.cos (y / 2) ^ 2) (𝓝 Real.pi) (𝓝 (Real.cos (Real.pi / 2) ^ 2)) := (by fun_prop : Continuous fun y : ℝ => Real.cos (y / 2) ^ 2).tendsto _
    rw [Real.cos_pi_div_two, zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT pi0] with y hy
    have : 0 < Real.cos (y / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact pow_pos this 2

lemma fac_norm (c : ℝ) (z : ℂ) : ‖cexp (I * c * z)‖ = Real.exp (-(c * z.im)) := by rw [norm_exp]; congr 1; simp

lemma fac_bdd (c : ℝ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im ≤ Real.pi) : ‖cexp (I * c * z)‖ ≤ Real.exp (|c| * Real.pi) ∧ Real.exp (-(|c| * Real.pi)) ≤ ‖cexp (I * c * z)‖ := by
  rw [fac_norm]
  have a := abs_le.1 (abs_mul c z.im).le
  rw [abs_of_nonneg h0] at a
  have b : |c| * z.im ≤ |c| * Real.pi := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- A singularity at `iπ` is not removed by the factor `e^{icz}`. -/
lemma no_ground_aux {V : ℝ → H →L[ℂ] H} {G : ℂ → ℂ} (d : DifferentiableOn ℂ G {z | -Real.pi < z.im ∧ z.im < Real.pi})
    (b : ∀ r < Real.pi, ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ r → ‖G z‖ ≤ C) (u : Tendsto (fun y : ℝ => ‖G (I * y)‖) (𝓝[<] Real.pi) atTop) {φ : H} (h : ∀ s : ℝ, inner ℂ φ (V s φ) = G s) (c : ℝ) :
    ¬EnergyBelow V c := fun k => by
  have pi0 := Real.pi_pos
  obtain ⟨𝓕, c1, d1, ⟨C, hC⟩, e⟩ := k φ φ
  refine no_ext (G := fun z => cexp (I * c * z) * G z) ((by fun_prop : Differentiable ℂ fun z => cexp (I * c * z)).differentiableOn.mul d) (fun r hr => ?_) ?_ c1 d1 hC fun s => by rw [e, h]
  · obtain ⟨C', hC'⟩ := b r hr
    refine ⟨Real.exp (|c| * Real.pi) * C', fun z h0 h1 => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (fac_bdd c z h0 (h1.trans hr.le)).1 (hC' z h0 h1) (norm_nonneg _) (Real.exp_pos _).le
  · refine tendsto_atTop_mono' _ ?_ (u.const_mul_atTop (Real.exp_pos (-(|c| * Real.pi))))
    filter_upwards [Ioo_mem_nhdsLT pi0] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (fac_bdd c _ (by simpa using hy.1.le) (by simpa using hy.2.le)).2 (norm_nonneg _)

/-- **No lowest energy**, for one particle. -/
theorem no_ground {V : ℝ → H →L[ℂ] H} {a : ℝ} (ha : 0 < a) {φ : H} (h : ∀ s : ℝ, inner ℂ φ (V s φ) = sech a s) (c : ℝ) : ¬EnergyBelow V c :=
  no_ground_aux (sech_diff a) (fun _ hr => sech_bdd ha hr) (by
    refine (sech_top ha).congr fun y => ?_
    rw [sech_axis, norm_real, Real.norm_of_nonneg (by positivity)]) h c

/-- **No lowest energy**, for the field. -/
theorem no_ground_exp {V : ℝ → H →L[ℂ] H} {a : ℝ} (ha : 0 < a) {φ : H} (h : ∀ s : ℝ, inner ℂ φ (V s φ) = Complex.exp (sech a s)) (c : ℝ) : ¬EnergyBelow V c :=
  no_ground_aux (G := fun z => Complex.exp (sech a z)) (sech_diff a).cexp (fun _ hr => by
    obtain ⟨C, hC⟩ := sech_bdd ha hr
    exact ⟨Real.exp C, fun z h0 h1 => by rw [norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm _).trans (hC z h0 h1))⟩) (by
    refine (Real.tendsto_exp_atTop.comp (sech_top ha)).congr fun y => ?_
    rw [sech_axis, norm_exp, ofReal_re]; rfl) h c

end RealTime.DsM.Th
