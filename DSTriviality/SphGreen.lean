module

public import DSTriviality.SphLap

/-!
# The Green function of `-Δ + 2` on `S⁴`

`green_pole`: `∫ W³ (-Δ_S F + 2F)∘st dy = 8π² F(pole)`.  The function `W F∘st` decays like `1/|y|²`, so the integral of its Laplacian over `ℝ⁴` only sees the value
at the pole; the constant is found with `F = 1`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace DSTriviality.S4

open FlatTriviality

lemma st_pole (y : Fin 4 → ℝ) : ‖st y - pole‖ ^ 2 = 2 * W y := by
  have h := W_den y
  rw [EuclideanSpace.norm_sq_eq]
  simp only [st, pole, Fin.sum_univ_five, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h ⊢
  simp
  linear_combination W y * h

lemma sq_sum_ge (y : Fin 4 → ℝ) : ‖y‖ ^ 2 ≤ ∑ i, y i ^ 2 := by
  have h : ‖y‖ ≤ √(∑ i, y i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.abs_le_sqrt (single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  calc _ ≤ √(∑ i, y i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma W_dec (y : Fin 4 → ℝ) : W y ≤ 4 / (1 + ‖y‖) ^ 2 := by
  unfold W
  rw [div_le_div_iff₀ (den_pos y) (by positivity)]
  nlinarith [sq_sum_ge y, sq_nonneg (1 - ‖y‖)]

lemma W3_int : Integrable fun y => W y ^ 3 := by
  have h := (integrable_one_add_norm (E := Fin 4 → ℝ) (μ := volume) (r := 6) (by simp; norm_num)).const_mul 64
  refine h.mono' (W_cont.pow 3).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos (W_pos y) 3)]
  refine (pow_le_pow_left₀ (W_pos y).le (W_dec y) 3).trans (le_of_eq ?_)
  rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp; norm_num

/-- `∫ W³ = 4π²`. -/
lemma W3_val : ∫ y, W y ^ 3 = 4 * Real.pi ^ 2 := by
  have mp := PiLp.volume_preserving_ofLp (Fin 4)
  have e : ∫ y, W y ^ 3 = ∫ x : EuclideanSpace ℝ (Fin 4), (fun r : ℝ => (2 / (1 + r ^ 2)) ^ 3) ‖x‖ := by
    rw [← mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [W, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have pol := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 4))) fun r : ℝ => (2 / (1 + r ^ 2)) ^ 3
  rw [fr] at pol
  refine e.trans (pol.trans ?_)
  have v : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
    unfold Measure.real
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [fr])]
    simp; positivity
  have g : ∫ r in Set.Ioi (0 : ℝ), r ^ (4 - 1) • (2 / (1 + r ^ 2)) ^ 3 = 2 - 2 * (0 : ℝ) ^ 4 / (1 + 0 ^ 2) ^ 2 := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun r : ℝ => 2 * r ^ 4 / (1 + r ^ 2) ^ 2) (fun r _ => ?_) (fun r hr => ?_) ?_
    · have a : HasDerivAt (fun r : ℝ => 2 * r ^ 4) (2 * (4 * r ^ 3)) r := by simpa using (hasDerivAt_pow 4 r).const_mul 2
      have b : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ 2) (2 * (1 + r ^ 2) * (2 * r)) r := by
        have := ((hasDerivAt_pow 2 r).const_add 1).pow 2
        refine this.congr_deriv ?_
        simp
      refine (a.div b (by positivity)).congr_deriv ?_
      simp only [smul_eq_mul]
      field_simp; ring
    · have : (0 : ℝ) < r := hr
      simp only [smul_eq_mul]; positivity
    · have l : Tendsto (fun r : ℝ => 2 * (1 - (1 + r ^ 2)⁻¹) ^ 2) atTop (𝓝 (2 * (1 - 0) ^ 2)) := by
        have : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
        exact ((this.inv_tendsto_atTop.const_sub 1).pow 2).const_mul 2
      rw [show (2 : ℝ) * (1 - 0) ^ 2 = 2 by norm_num] at l
      refine l.congr fun r => ?_
      have : (1 + r ^ 2) ≠ 0 := by positivity
      field_simp; ring
  rw [v, g]
  simp only [nsmul_eq_mul, smul_eq_mul]
  norm_num

/-! ### Integration by parts -/

/-- The derivative in direction `i`. -/
noncomputable def D (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := fderiv ℝ f y (Pi.single i 1)

lemma D_line {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) (y : Fin 4 → ℝ) : HasLineDerivAt ℝ f (D i f y) y (Pi.single i 1) :=
  ((hf.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt _

lemma D_smooth {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (D i f) := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma D_supp {f : (Fin 4 → ℝ) → ℝ} (hf : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (D i f) := hf.fderiv_apply ℝ _

lemma D_scale {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 4) (c : ℝ) : D i (fun y => f (c • y)) = fun y => c * D i f (c • y) := by
  funext y
  have a := (((hf.differentiable (by simp)) (c • y)).hasFDerivAt).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c)
  unfold D
  have : fderiv ℝ (fun y => f (c • y)) y = _ := a.fderiv
  rw [this]
  simp

section green
variable {F : E5 → ℝ} (hF : ContDiff ℝ 2 F)
include hF

lemma d_cont (i : Fin 4) : Continuous (d1 F i) ∧ Continuous (d2 F i) := by
  have w := W_cont
  have s := st_cont
  have t : Continuous (tg i) := by unfold tg; fun_prop
  have t2 : Continuous (tg2 i) := by unfold tg2; fun_prop
  have a : ∀ y, ContDiffAt ℝ 1 (fderiv ℝ (ext F)) (st y) := fun y => (ext_smooth hF (st_ne y)).fderiv_right (by norm_num)
  have e0 : Continuous fun y => ext F (st y) := by simp only [ext_st]; exact hF.continuous.comp s
  have e1 : Continuous fun y => fderiv ℝ (ext F) (st y) := continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := fderiv ℝ (ext F)) (a y).continuousAt s.continuousAt
  have e2 : Continuous fun y => fderiv ℝ (fderiv ℝ (ext F)) (st y) := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ (ext F))) ((a y).fderiv_right (m := 0) (by norm_num)).continuousAt s.continuousAt
  constructor
  · unfold d1; fun_prop
  · unfold d2; fun_prop

lemma parts {χ : (Fin 4 → ℝ) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ) (i : Fin 4) :
    ∫ y, χ y * d2 F i y = ∫ y, D i (D i χ) y * (W y * F (st y)) := by
  obtain ⟨c1, c2⟩ := d_cont hF i
  have g0 : Continuous fun y => W y * F (st y) := W_cont.mul (hF.continuous.comp st_cont)
  have I : ∀ {u v : (Fin 4 → ℝ) → ℝ}, Continuous u → HasCompactSupport u → Continuous v → Integrable fun y => ContinuousLinearMap.mul ℝ ℝ (u y) (v y) := fun a b c =>
    (a.mul c).integrable_of_hasCompactSupport b.mul_right
  have s1 := D_smooth h1 i
  have l1 : ∀ y, HasLineDerivAt ℝ (d1 F i) (d2 F i y) y (Pi.single i 1) := fun y => d2_line hF y i
  have l0 : ∀ y, HasLineDerivAt ℝ (fun y => W y * F (st y)) (d1 F i y) y (Pi.single i 1) := fun y => by
    have := d1_line hF y i
    simp only [ext_st] at this
    exact this
  have a := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := χ) (f' := D i χ) (g := d1 F i) (g' := d2 F i)
    (I s1.continuous (D_supp h2 i) c1) (I h1.continuous h2 c2) (I h1.continuous h2 c1) (fun y _ => D_line h1 i y) fun y _ => l1 y
  have b := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := D i χ) (f' := D i (D i χ)) (g := fun y => W y * F (st y)) (g' := d1 F i)
    (I (D_smooth s1 i).continuous (D_supp (D_supp h2 i) i) g0) (I s1.continuous (D_supp h2 i) c1) (I s1.continuous (D_supp h2 i) g0) (fun y _ => D_line s1 i y) fun y _ => l0 y
  simp only [ContinuousLinearMap.mul_apply'] at a b
  rw [a, b, neg_neg]

lemma lap_cont : Continuous fun p : S4 => sphLap F p := by
  have : ∀ p : S4, ContinuousAt (Laplacian.laplacian (ext F)) (p : E5) := fun p => by
    have p0 : (p : E5) ≠ 0 := fun h => by have := p.2; rw [h] at this; simp at this
    have a : ContDiffAt ℝ 1 (fderiv ℝ (ext F)) (p : E5) := (ext_smooth hF p0).fderiv_right (by norm_num)
    have b : ContinuousAt (fderiv ℝ (fderiv ℝ (ext F))) (p : E5) := (a.fderiv_right (m := 0) (by norm_num)).continuousAt
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (b.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := Laplacian.laplacian (ext F)) (this p) continuous_subtypeVal.continuousAt

lemma d2_sum (y : Fin 4 → ℝ) : ∑ i, d2 F i y = -(W y ^ 3 * (-sphLap F (stereo y) + 2 * F (stereo y))) := by
  rw [lap_chart hF, ext_st]
  change W y ^ 3 * (sphLap F (stereo y) - 2 * F (st y)) = -(W y ^ 3 * (-sphLap F (stereo y) + 2 * F (st y)))
  ring

lemma d2_int : Integrable fun y => ∑ i, d2 F i y := by
  have c : Continuous fun p : S4 => -sphLap F p + 2 * F p := (lap_cont hF).neg.add (continuous_const.mul (hF.continuous.comp continuous_subtypeVal))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  simp only [d2_sum hF]
  refine Integrable.neg ((W3_int.mul_bdd (c := M) (c.comp sp_cont).aestronglyMeasurable (ae_of_all _ fun y => hM _ (Set.mem_univ _))))

/-- Without a value at the pole the integral of the Laplacian is zero. -/
lemma zero_pole (h0 : F pole = 0) : ∫ y, ∑ i, d2 F i y = 0 := by
  let ψ : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have ps : ContDiff ℝ (⊤ : ℕ∞) (ψ : (Fin 4 → ℝ) → ℝ) := ψ.contDiff
  have pc : HasCompactSupport (ψ : (Fin 4 → ℝ) → ℝ) := ψ.hasCompactSupport
  set Q : (Fin 4 → ℝ) → ℝ := fun z => ∑ i, D i (D i ψ) z with hQ
  have Qc : Continuous Q := continuous_finsetSum _ fun i _ => (D_smooth (D_smooth ps i) i).continuous
  have Qi : ∀ i, Integrable (D i (D i ψ)) := fun i => (D_smooth (D_smooth ps i) i).continuous.integrable_of_hasCompactSupport (D_supp (D_supp pc i) i)
  have QI : Integrable Q := integrable_finsetSum _ fun i _ => Qi i
  have Q0 : ∀ z, ‖z‖ < 1 → Q z = 0 := fun z hz => by
    refine sum_eq_zero fun i _ => ?_
    have n : ∀ᶠ x in 𝓝 z, ‖x‖ < 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
    have a : ∀ᶠ x in 𝓝 z, D i ψ x = 0 := n.mono fun x hx => by
      have : (ψ : (Fin 4 → ℝ) → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
        refine (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun u hu => ψ.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff]; exact hu.le
      unfold D; rw [this.fderiv_eq]; simp
    have b : D i ψ =ᶠ[𝓝 z] fun _ => 0 := a
    unfold D at b ⊢
    rw [b.fderiv_eq]; simp
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E5) 1).exists_bound_of_continuousOn hF.continuous.continuousOn
  set R : ℕ → ℝ := fun n => (n : ℝ) + 1 with hR
  have R0 : ∀ n, 0 < R n := fun n => by positivity
  have Rt : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  -- the left-hand sides
  have l1 : Tendsto (fun n => ∫ y, ψ ((R n)⁻¹ • y) * ∑ i, d2 F i y) atTop (𝓝 (∫ y, ∑ i, d2 F i y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖∑ i, d2 F i y‖) (fun n => ?_) (d2_int hF).norm (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · exact ((ps.continuous.comp (continuous_const_smul _)).aestronglyMeasurable).mul (d2_int hF).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ψ.nonneg]; exact ψ.le_one
    · have : Tendsto (fun n => ψ ((R n)⁻¹ • y)) atTop (𝓝 (ψ ((0 : ℝ) • y))) :=
        (ps.continuous.tendsto _).comp ((tendsto_inv_atTop_zero.comp Rt).smul_const y)
      rw [zero_smul, ψ.one_of_mem_closedBall (by simpa using ψ.rIn_pos.le)] at this
      simpa using this.mul_const (∑ i, d2 F i y)
  -- the right-hand sides
  have eq : ∀ n, ∫ y, ψ ((R n)⁻¹ • y) * ∑ i, d2 F i y = ∫ z, Q z * (R n ^ 2 * W (R n • z) * F (st (R n • z))) := fun n => by
    have r0 := (R0 n).ne'
    have s : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => ψ ((R n)⁻¹ • y) := ps.comp (contDiff_const_smul _)
    have k : HasCompactSupport fun y : Fin 4 → ℝ => ψ ((R n)⁻¹ • y) := pc.comp_smul (inv_ne_zero r0)
    have dd : ∀ i, D i (D i fun y => ψ ((R n)⁻¹ • y)) = fun y => (R n)⁻¹ ^ 2 * D i (D i ψ) ((R n)⁻¹ • y) := fun i => by
      rw [D_scale ps]
      have a : D i (fun y => (R n)⁻¹ * D i ψ ((R n)⁻¹ • y)) = fun y => (R n)⁻¹ * D i (fun y => D i ψ ((R n)⁻¹ • y)) y := by
        funext y
        have d : DifferentiableAt ℝ (fun y => D i ψ ((R n)⁻¹ • y)) y := ((D_smooth ps i).comp (contDiff_const_smul _)).differentiable (by simp) y
        unfold D at d ⊢
        rw [fderiv_const_mul d]; rfl
      rw [a, D_scale (D_smooth ps i)]
      funext y; ring
    have g0 : Continuous fun y => W y * F (st y) := W_cont.mul (hF.continuous.comp st_cont)
    have h1 : ∫ y, ψ ((R n)⁻¹ • y) * ∑ i, d2 F i y = ∑ i, ∫ y, ψ ((R n)⁻¹ • y) * d2 F i y := by
      simp only [mul_sum]
      exact integral_finsetSum _ fun i _ => (s.continuous.mul (d_cont hF i).2).integrable_of_hasCompactSupport k.mul_right
    have h2 : ∑ i, ∫ y, ψ ((R n)⁻¹ • y) * d2 F i y = ∫ y, (fun z => (R n)⁻¹ ^ 2 * Q z * (W (R n • z) * F (st (R n • z)))) ((R n)⁻¹ • y) := by
      simp only [parts hF s k]
      have ii : ∀ i ∈ univ, Integrable fun y => D i (D i fun y => ψ ((R n)⁻¹ • y)) y * (W y * F (st y)) := fun i _ =>
        ((D_smooth (D_smooth s i) i).continuous.mul g0).integrable_of_hasCompactSupport (D_supp (D_supp k i) i).mul_right
      rw [← integral_finsetSum _ ii]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [dd, smul_smul, mul_inv_cancel₀ r0, one_smul, hQ, mul_sum, sum_mul]
    have h3 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) (fun z => (R n)⁻¹ ^ 2 * Q z * (W (R n • z) * F (st (R n • z)))) (R0 n).le
    refine (h1.trans h2).trans (h3.trans ?_)
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    field_simp
  have l2 : Tendsto (fun n => ∫ z, Q z * (R n ^ 2 * W (R n • z) * F (st (R n • z)))) atTop (𝓝 (∫ _z : Fin 4 → ℝ, (0 : ℝ))) := by
    have key : ∀ n z, 1 ≤ ‖z‖ → R n ^ 2 * W (R n • z) ≤ 2 := fun n z hz => by
      unfold W
      have a := sq_sum_ge z
      have b : ∑ i, (R n • z) i ^ 2 = R n ^ 2 * ∑ i, z i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i _ => by simp [mul_pow]
      rw [b, mul_div_assoc', div_le_iff₀ (by positivity)]
      have c : 1 ≤ ∑ i, z i ^ 2 := by nlinarith
      nlinarith [pow_pos (R0 n) 2]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖Q z‖ * (2 * M)) (fun n => ?_) (QI.norm.mul_const _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · have a : Continuous fun z : Fin 4 → ℝ => W (R n • z) := W_cont.comp (continuous_const_smul _)
      have b : Continuous fun z : Fin 4 → ℝ => F (st (R n • z)) := hF.continuous.comp (st_cont.comp (continuous_const_smul _))
      exact (Qc.mul ((continuous_const.mul a).mul b)).aestronglyMeasurable
    · by_cases hz : ‖z‖ < 1
      · rw [Q0 z hz]; simp
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have w := W_pos (R n • z)
        have := hM (st (R n • z)) (by simp [st_norm])
        rw [Real.norm_eq_abs, abs_of_pos (by have := R0 n; positivity)]
        exact mul_le_mul (key n z (not_lt.1 hz)) this (norm_nonneg _) zero_le_two
    · by_cases hz : ‖z‖ < 1
      · rw [Q0 z hz]; simp
      · have hz := not_lt.1 hz
        have w0 : Tendsto (fun n => W (R n • z)) atTop (𝓝 0) := by
          refine squeeze_zero (fun n => (W_pos _).le) (fun n => ?_) (((tendsto_pow_atTop two_ne_zero).comp Rt).const_div_atTop 2)
          rw [Function.comp_apply, le_div_iff₀ (pow_pos (R0 n) 2), mul_comm]; exact key n z hz
        have p0 : Tendsto (fun n => st (R n • z)) atTop (𝓝 pole) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have := (w0.const_mul 2).sqrt
          rw [mul_zero, Real.sqrt_zero] at this
          refine this.congr fun n => ?_
          rw [← st_pole, Real.sqrt_sq (norm_nonneg _)]
        have f0 := (hF.continuous.tendsto _).comp p0
        rw [h0] at f0
        have : Tendsto (fun n => ‖Q z‖ * (2 * ‖F (st (R n • z))‖)) atTop (𝓝 (‖Q z‖ * (2 * ‖(0 : ℝ)‖))) := (f0.norm.const_mul 2).const_mul _
        rw [norm_zero, mul_zero, mul_zero] at this
        refine squeeze_zero_norm (fun n => ?_) this
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
        have w := W_pos (R n • z)
        rw [Real.norm_eq_abs, abs_of_pos (by have := R0 n; positivity)]
        exact key n z hz
  rw [integral_zero] at l2
  exact tendsto_nhds_unique l1 (l2.congr fun n => (eq n).symm)

/-- **The Green identity at the pole.** -/
theorem green_pole : ∫ y, W y ^ 3 * (-sphLap F (stereo y) + 2 * F (stereo y)) = 8 * Real.pi ^ 2 * F pole := by
  set G : E5 → ℝ := fun x => F x - F pole with hG
  have Gs : ContDiff ℝ 2 G := hF.sub contDiff_const
  have z := zero_pole Gs (by simp [hG])
  have l : ∀ p : S4, sphLap G p = sphLap F p := fun p => by
    have p0 : (p : E5) ≠ 0 := fun h => by have := p.2; rw [h] at this; simp at this
    have e : ext G = ext F - fun _ => F pole := rfl
    change Laplacian.laplacian (ext G) (p : E5) = Laplacian.laplacian (ext F) (p : E5)
    rw [e, (ext_smooth hF p0).laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const]; simp
  simp only [d2_sum Gs, l] at z
  have i1 := (d2_int hF).neg
  simp only [d2_sum hF] at i1
  have e : ∀ y, -(W y ^ 3 * (-sphLap F (stereo y) + 2 * G (stereo y))) = 2 * F pole * W y ^ 3 - W y ^ 3 * (-sphLap F (stereo y) + 2 * F (stereo y)) := fun y => by
    simp only [hG]; ring
  simp only [e] at z
  rw [integral_sub (W3_int.const_mul _) (by simpa [Pi.neg_def] using i1), integral_const_mul, W3_val] at z
  linarith

end green

end DSTriviality.S4
