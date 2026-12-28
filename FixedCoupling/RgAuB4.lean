import FixedCoupling.RgAuStatement
import FixedCoupling.RgBxF0
/-! Audit, part 4: the variance of the free field in the text (chart, gradient, smooth functions) is that of the project (`-Δ`, `C²` functions). -/
open MeasureTheory Filter Topology FlatTriviality
open scoped Convolution
namespace RgAu
open Rg DSTriviality
open DSTriviality.S4 (W st tg fr frB sp ext W_pos W_two W_cont st_cont)

/-! ### `C²` functions are limits of smooth functions, with the first derivative -/

lemma two_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

lemma dens {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) {ε : ℝ} (e0 : 0 < ε) :
    ∃ G : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ p : R5, ‖p‖ = 1 → |G p - F p| ≤ ε ∧ ‖fderiv ℝ G p - fderiv ℝ F p‖ ≤ ε := by
  let χ : ContDiffBump (0 : R5) := ⟨2, 3, by norm_num, by norm_num⟩
  set H : R5 → ℝ := fun x => χ x * F x with hH
  have cH : ContDiff ℝ 1 H := (χ.contDiff.mul hF).of_le (by norm_num)
  have sH : HasCompactSupport H := χ.hasCompactSupport.mul_right
  have cd : Continuous (fderiv ℝ H) := cH.continuous_fderiv (by norm_num)
  have u1 : UniformContinuous H := cH.continuous.uniformContinuous_of_tendsto_cocompact (x := 0) sH.is_zero_at_infty
  have u2 : UniformContinuous (fderiv ℝ H) := cd.uniformContinuous_of_tendsto_cocompact (x := 0) (sH.fderiv (𝕜 := ℝ)).is_zero_at_infty
  obtain ⟨δ1, d1, h1⟩ := Metric.uniformContinuous_iff.1 u1 ε e0
  obtain ⟨δ2, d2, h2⟩ := Metric.uniformContinuous_iff.1 u2 ε e0
  set δ := min δ1 δ2 with hδ
  have d0 : 0 < δ := lt_min d1 d2
  let ρ : ContDiffBump (0 : R5) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set G : R5 → ℝ := (ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H with hG
  have lρ : LocallyIntegrable (ρ.normed volume) (volume : Measure R5) := ρ.continuous_normed.locallyIntegrable
  have dG : ∀ p, fderiv ℝ G p = ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ H) p := fun p => by
    rw [(sH.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) lρ cH p).fderiv]
    rfl
  refine ⟨G, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed cH.continuous.locallyIntegrable, fun p hp => ?_⟩
  have ev : H =ᶠ[𝓝 p] F := by
    have p2 : p ∈ Metric.ball (0 : R5) (2 : ℝ) := by rw [mem_ball_zero_iff, hp]; exact one_lt_two
    have : ∀ᶠ x in 𝓝 p, x ∈ Metric.ball (0 : R5) (2 : ℝ) := Metric.isOpen_ball.mem_nhds p2
    filter_upwards [this] with x hx
    rw [hH]
    dsimp only
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  constructor
  · have := ρ.dist_normed_convolution_le (μ := volume) (x₀ := p) (ε := ε) cH.continuous.aestronglyMeasurable fun x hx => (h1 (lt_of_lt_of_le hx (min_le_left _ _))).le
    rw [Real.dist_eq, ev.eq_of_nhds] at this
    exact this
  · have := ρ.dist_normed_convolution_le (μ := volume) (x₀ := p) (ε := ε) cd.aestronglyMeasurable fun x hx => (h2 (lt_of_lt_of_le hx (min_le_right _ _))).le
    rw [dist_eq_norm, ev.fderiv_eq, ← dG] at this
    exact this

/-! ### Green's identity in the chart -/

lemma lap_sq_eq {f : R5 → ℝ} {x : R5} (h : ContDiffAt ℝ 2 f x) (B : OrthonormalBasis (Fin 5) ℝ R5) :
    Laplacian.laplacian (fun y => f y ^ 2) x = 2 * (f x * Laplacian.laplacian f x) + 2 * ∑ i, fderiv ℝ f x (B i) ^ 2 := by
  have near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := (h.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have d : fderiv ℝ (fun y => f y ^ 2) =ᶠ[𝓝 x] fun y => (2 * f y) • fderiv ℝ f y := near.mono fun y hy => by
    have := (hy.hasFDerivAt.pow 2).fderiv
    simpa using this
  have g : DifferentiableAt ℝ (fderiv ℝ f) x := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k := (((h.differentiableAt (by norm_num)).hasFDerivAt.const_mul 2).smul g.hasFDerivAt).fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [d.fderiv_eq]
  change fderiv ℝ (fun y => (2 * f y) • fderiv ℝ f y) x = _ at k
  rw [k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The gradient in the chart. -/
noncomputable def gr (F : R5 → ℝ) (y : Fin 4 → ℝ) : ℝ := ∑ i, fderiv ℝ F (st y) (tg i y) ^ 2

lemma ext_fd {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (y : Fin 4 → ℝ) (i : Fin 4) : fderiv ℝ (ext F) (st y) (tg i y) = fderiv ℝ F (st y) (tg i y) := by
  have z : S4.ln y i 0 = y := S4.ln_zero y i
  have a := ((S4.ext_smooth hF (S4.st_ne y)).differentiableAt (by norm_num)).hasFDerivAt
  have b := (hF.differentiable (by norm_num) (st y)).hasFDerivAt
  rw [← z] at a b
  have a' := a.comp_hasDerivAt (0 : ℝ) (S4.st_line y i)
  have b' := b.comp_hasDerivAt (0 : ℝ) (S4.st_line y i)
  have e : (ext F ∘ fun s => st (S4.ln y i s)) = (F ∘ fun s => st (S4.ln y i s)) := funext fun s => S4.ext_st F _
  rw [e] at a'
  have := a'.unique b'
  simpa only [z] using this

lemma green_pt {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (y : Fin 4 → ℝ) :
    W y ^ 2 * (1 / 2 * sphLap (fun x => F x ^ 2) (sp y) + F (sp y) * -sphLap F (sp y)) = gr F y := by
  have h := lap_sq_eq (S4.ext_smooth hF (S4.st_ne y)) (frB y)
  have r1 := (S4.ray_flat (f := ext F) (p := st y) (fun s hs => S4.ext_smooth hF (smul_ne_zero hs.ne' (S4.st_ne y))) fun s hs => S4.ext_ray F hs _).1
  rw [Fin.sum_univ_succ, S4.frB_ap, show fr y 0 = st y from rfl, r1] at h
  have e1 : sphLap (fun x => F x ^ 2) (sp y) = Laplacian.laplacian (fun z => ext F z ^ 2) (st y) := rfl
  have e2 : sphLap F (sp y) = Laplacian.laplacian (ext F) (st y) := rfl
  have e3 : F (sp y) = ext F (st y) := (S4.ext_st F y).symm
  rw [e1, e2, e3, h]
  unfold gr
  have : ∀ i, fderiv ℝ F (st y) (tg i y) = W y * fderiv ℝ (ext F) (st y) (frB y i.succ) := fun i => by
    rw [← ext_fd hF, S4.frB_ap, S4.tg_fr, map_smul, smul_eq_mul]
  simp only [this, mul_pow, ← Finset.mul_sum]
  ring

/-- **`∫ F (-Δ F) = ∫ |∇F|²`** in the chart. -/
lemma green_ch {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) : ∫ p : S4, F p * -sphLap F p ∂area = ∫ y, W y ^ 2 * gr F y := by
  have h2 : ContDiff ℝ 2 fun x => F x ^ 2 := hF.pow 2
  have c2 : Continuous fun p : S4 => sphLap (fun x => F x ^ 2) p := S4.lap_cont h2
  have c1 : Continuous fun p : S4 => F p * -sphLap F p := (c_sph hF).mul (S4.lap_cont hF).neg
  have m := lap_mean h2
  rw [integral_neg, neg_eq_zero] at m
  have a : ∫ p : S4, (1 / 2 * sphLap (fun x => F x ^ 2) p + F p * -sphLap F p) ∂area = ∫ p : S4, F p * -sphLap F p ∂area := by
    rw [int_ad (g := fun p : S4 => 1 / 2 * sphLap (fun x => F x ^ 2) p) (by fun_prop) c1, integral_const_mul, m]; ring
  rw [← a, S4.area_chart (h := fun p : S4 => 1 / 2 * sphLap (fun x => F x ^ 2) p + F p * -sphLap F p) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← green_pt hF]; ring

/-! ### The two forms of the supremum -/

/-- The functional of the project. -/
noncomputable def fn (M2 : ℝ) (h : S4 → ℝ) (F : R5 → ℝ) : ℝ := 2 * ∫ p : S4, h p * F p ∂area - ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area

lemma fn_ch (M2 : ℝ) {h : S4 → ℝ} (ch : Continuous h) {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) :
    fn M2 h F = 2 * (∫ y, W y ^ 4 * (h (sp y) * F (st y))) - ((∫ y, W y ^ 2 * gr F y) + M2 * ∫ y, W y ^ 4 * F (st y) ^ 2) := by
  have cF := c_sph hF
  have c1 : Continuous fun p : S4 => F p * -sphLap F p := cF.mul (S4.lap_cont hF).neg
  unfold fn
  have e : ∀ p : S4, F p * (-sphLap F p + M2 * F p) = F p * -sphLap F p + M2 * F p ^ 2 := fun p => by ring
  simp only [e]
  rw [int_ad c1 (by fun_prop), green_ch hF, integral_const_mul, S4.area_chart (h := fun p : S4 => h p * F p) (ch.mul cF).measurable, S4.area_chart (h := fun p : S4 => F p ^ 2) (cF.pow 2).measurable]
  rfl

lemma W4_int : Integrable fun y => W y ^ 4 := by
  have := (S4.W3_int.mul_bdd (c := 2) (g := W) W_cont.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (W_pos y)]; exact W_two y))
  exact this.congr (ae_of_all _ fun y => by dsimp only; ring)

lemma tg_norm (i : Fin 4) (y : Fin 4 → ℝ) : ‖tg i y‖ = W y := by
  rw [S4.tg_fr, norm_smul, (S4.fr_on y).1, mul_one, Real.norm_eq_abs, abs_of_pos (W_pos y)]

set_option maxHeartbeats 1000000 in
/-- Smooth functions are enough. -/
lemma fn_dens (M2 : ℝ) {h : S4 → ℝ} (ch : Continuous h) {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ G : ℕ → R5 → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n)) ∧ Tendsto (fun n => fn M2 h (G n)) atTop (𝓝 (fn M2 h F)) := by
  have ep : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose G hG hh using fun n => dens hF (ep n)
  have e1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have z : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hG2 : ∀ n, ContDiff ℝ 2 (G n) := fun n => (hG n).of_le two_top
  refine ⟨G, hG, ?_⟩
  simp only [fun n => fn_ch M2 ch (hG2 n)]
  rw [fn_ch M2 ch hF]
  have l0 : ∀ y, Tendsto (fun n => G n (st y)) atTop (𝓝 (F (st y))) := fun y =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hh n _ (S4.st_norm y)).1) z)
  have l1 : ∀ y, Tendsto (fun n => fderiv ℝ (G n) (st y)) atTop (𝓝 (fderiv ℝ F (st y))) := fun y =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact (hh n _ (S4.st_norm y)).2) z)
  obtain ⟨A, A0, hA⟩ := c_bd (c_sph hF)
  obtain ⟨D, D0, hD⟩ := c_bd ch
  have cf' : Continuous fun p : S4 => ‖fderiv ℝ F p‖ := ((hF.continuous_fderiv (by norm_num)).comp continuous_subtypeVal).norm
  obtain ⟨B, B0, hB⟩ := c_bd cf'
  have b0 : ∀ n y, |G n (st y)| ≤ A + 1 := fun n y => by
    have := (hh n _ (S4.st_norm y)).1.trans (e1 n)
    have q : |F (st y)| ≤ A := hA (sp y)
    have := abs_sub_abs_le_abs_sub (G n (st y)) (F (st y))
    linarith
  have b1 : ∀ n y, ‖fderiv ℝ (G n) (st y)‖ ≤ B + 1 := fun n y => by
    have := (hh n _ (S4.st_norm y)).2.trans (e1 n)
    have q : |‖fderiv ℝ F (st y)‖| ≤ B := hB (sp y)
    rw [abs_of_nonneg (norm_nonneg _)] at q
    have := norm_sub_norm_le (fderiv ℝ (G n) (st y)) (fderiv ℝ F (st y))
    linarith
  have mW := W_cont
  have ms : Continuous sp := S4.sp_cont
  have mt : ∀ i, Continuous (tg i) := fun i => by have := st_cont; unfold tg; fun_prop
  have mg : ∀ n, Continuous (gr (G n)) := fun n => by
    unfold gr
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((((hG2 n).continuous_fderiv (by norm_num)).comp st_cont).clm_apply (mt i)).pow 2
  have cG : ∀ n, Continuous fun y => G n (st y) := fun n => (hG2 n).continuous.comp st_cont
  have w4 : ∀ y, 0 < W y ^ 4 := fun y => pow_pos (W_pos y) 4
  refine Tendsto.sub (Tendsto.const_mul 2 ?_) (Tendsto.add ?_ (Tendsto.const_mul _ ?_))
  · refine tendsto_integral_of_dominated_convergence (fun y => W y ^ 4 * (D * (A + 1))) (fun n => ?_) (W4_int.mul_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ((l0 y).const_mul _).const_mul _)
    · exact ((mW.pow 4).mul ((ch.comp ms).mul (cG n))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (w4 y)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hD _) (b0 n y) (abs_nonneg _) D0) (w4 y).le
  · refine tendsto_integral_of_dominated_convergence (fun y => W y ^ 4 * (4 * (B + 1) ^ 2)) (fun n => ?_) (W4_int.mul_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · exact ((mW.pow 2).mul (mg n)).aestronglyMeasurable
    · have g0 : 0 ≤ gr (G n) y := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) g0)]
      have : gr (G n) y ≤ 4 * ((B + 1) * W y) ^ 2 := by
        unfold gr
        refine (Finset.sum_le_card_nsmul _ _ (((B + 1) * W y) ^ 2) fun i _ => ?_).trans (by simp)
        refine sq_le_sq' ?_ ?_ <;> [apply neg_le_of_abs_le; apply le_of_abs_le] <;>
        · refine ((fderiv ℝ (G n) (st y)).le_opNorm _).trans ?_
          rw [tg_norm]
          exact mul_le_mul_of_nonneg_right (b1 n y) (W_pos y).le
      calc _ ≤ W y ^ 2 * (4 * ((B + 1) * W y) ^ 2) := by gcongr
        _ = _ := by ring
    · refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
      exact (((ContinuousLinearMap.apply ℝ ℝ (tg i y)).continuous.tendsto _).comp (l1 y)).pow 2
  · refine tendsto_integral_of_dominated_convergence (fun y => W y ^ 4 * (A + 1) ^ 2) (fun n => ?_) (W4_int.mul_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ((l0 y).pow 2).const_mul _)
    · exact ((mW.pow 4).mul ((cG n).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w4 y), abs_pow]
      have := b0 n y
      gcongr

/-! ### The supremum is finite -/

lemma bdd_pos {M2 : ℝ} (hM : 0 < M2) {h : S4 → ℝ} (ch : Continuous h) : BddAbove {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = fn M2 h F} := by
  refine ⟨M2⁻¹ * ∫ p, h p ^ 2 ∂area, ?_⟩
  rintro v ⟨F, hF, rfl⟩
  have cF := c_sph hF
  have lF : Continuous fun p : S4 => sphLap F p := S4.lap_cont hF
  have p1 := lap_pos hF
  have p2 : 0 ≤ ∫ p : S4, M2⁻¹ * (h p - M2 * F p) ^ 2 ∂area := integral_nonneg fun p => by positivity
  have e : ∀ p : S4, M2⁻¹ * (h p - M2 * F p) ^ 2 = M2⁻¹ * h p ^ 2 + ((-2) * (h p * F p) + M2 * F p ^ 2) := fun p => by field_simp; ring
  have e' : ∀ p : S4, F p * (-sphLap F p + M2 * F p) = F p * -sphLap F p + M2 * F p ^ 2 := fun p => by ring
  simp only [e] at p2
  rw [int_ad (by fun_prop) (by fun_prop), int_ad (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul] at p2
  unfold fn
  simp only [e']
  rw [int_ad (by fun_prop) (by fun_prop)]
  linarith

lemma bdd_zero {H : R5 → ℝ} (hH : ContDiff ℝ 2 H) (h0 : ∫ p : S4, H p ∂area = 0) : BddAbove {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = fn 0 (fun p => H p) F} := by
  obtain ⟨F, hF, c, hc⟩ := S4.lap_onto (n := 2) le_rfl hH
  have hF' : ContDiff ℝ 2 F := hF
  have c0 : c = 0 := by
    have := solve_c (f := fun p => H p) hF' hc
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right area_p.ne'
  subst c0
  refine ⟨∫ p : S4, F p * -sphLap F p ∂area, ?_⟩
  rintro v ⟨G, hG, rfl⟩
  have cF := c_sph hF'
  have cG := c_sph hG
  have lF : Continuous fun p : S4 => sphLap F p := S4.lap_cont hF'
  have lG : Continuous fun p : S4 => sphLap G p := S4.lap_cont hG
  have s := lap_symm hF' hG
  have nn := lap_pos (hF'.add ((contDiff_const (c := (-1 : ℝ))).mul hG))
  have e : ∀ p : S4, (F p + (-1) * G p) * -sphLap (fun x => F x + (-1) * G x) p
      = F p * -sphLap F p + (G p * -sphLap G p + ((-1) * (F p * -sphLap G p) + (-1) * (G p * -sphLap F p))) := fun p => by
    rw [lap_add hF' (contDiff_const.mul hG), lap_smul hG]; ring
  simp only [e] at nn
  rw [int_ad (by fun_prop) (by fun_prop), int_ad (by fun_prop) (by fun_prop), int_ad (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul, s] at nn
  unfold fn
  have e1 : ∀ p : S4, H p * G p = G p * -sphLap F p := fun p => by rw [hc p]; ring
  simp only [e1, zero_mul, add_zero]
  linarith

/-- The supremum over the smooth functions is `bx_sobo`. -/
lemma lub {M2 : ℝ} {h : S4 → ℝ} (ch : Continuous h) (B : BddAbove {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = fn M2 h F}) :
    IsLUB {v | ∃ F : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ v = fn M2 h F} (bx_sobo M2 h) := by
  have L : IsLUB {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = fn M2 h F} (bx_sobo M2 h) := isLUB_csSup ⟨_, 0, contDiff_const, rfl⟩ B
  refine ⟨?_, fun u hu => L.2 ?_⟩
  · rintro v ⟨F, hF, rfl⟩
    exact L.1 ⟨F, hF.of_le two_top, rfl⟩
  · rintro v ⟨F, hF, rfl⟩
    obtain ⟨G, hG, l⟩ := fn_dens M2 ch hF
    exact le_of_tendsto' l fun n => hu ⟨G n, hG n, rfl⟩

lemma sobo_nn {M2 : ℝ} {h : S4 → ℝ} (ch : Continuous h) (B : BddAbove {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = fn M2 h F}) : 0 ≤ bx_sobo M2 h := by
  refine (lub ch B).1 ⟨fun _ => 0, contDiff_const, ?_⟩
  unfold fn; simp

/-! ### From the project's sphere to that of the text -/

/-- The orientation: the last coordinate of the text is minus the first of the project. -/
noncomputable def Ro (v : R5) : R5 := WithLp.toLp 2 (Fin.snoc (fun i : Fin 4 => v i.succ) (-v 0) : Fin 5 → ℝ)
noncomputable def Ri (v : R5) : R5 := WithLp.toLp 2 (Fin.cons (-v (Fin.last 4)) (fun i : Fin 4 => v i.castSucc) : Fin 5 → ℝ)
lemma Ro_Ri (v : R5) : Ro (Ri v) = v := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change (Fin.snoc (fun i : Fin 4 => Ri v i.succ) (-Ri v 0) : Fin 5 → ℝ) (Fin.last 4) = _
    rw [Fin.snoc_last]; exact neg_neg _
  · change (Fin.snoc (fun i : Fin 4 => Ri v i.succ) (-Ri v 0) : Fin 5 → ℝ) i.castSucc = _
    rw [Fin.snoc_castSucc]; rfl
lemma Ri_Ro (v : R5) : Ri (Ro v) = v := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change -(Fin.snoc (fun i : Fin 4 => v i.succ) (-v 0) : Fin 5 → ℝ) (Fin.last 4) = _
    rw [Fin.snoc_last]; exact neg_neg _
  · change (Fin.snoc (fun i : Fin 4 => v i.succ) (-v 0) : Fin 5 → ℝ) i.castSucc = _
    rw [Fin.snoc_castSucc]
lemma Ro_smooth : ContDiff ℝ (⊤ : ℕ∞) Ro := by
  refine contDiff_euclidean.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Ro, Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop
lemma Ri_smooth : ContDiff ℝ (⊤ : ℕ∞) Ri := by
  refine contDiff_euclidean.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Ri, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

lemma Om_W (x : E4) : Om x = W (WithLp.ofLp x) := by
  unfold Om W; rw [EuclideanSpace.norm_sq_eq]; simp
lemma sig_st (x : E4) : sig x = Ro (st (WithLp.ofLp x)) := by
  unfold sig Ro
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last, S4.st_0, Om_W]; ring
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, S4.st_s, Om_W]

/-- The function on the sphere of the project. -/
noncomputable def pull (F : E5 → ℝ) (hF : Smooth F) : C(S4, ℝ) := ⟨fun p => F (Ro p), hF.continuous.comp (Ro_smooth.continuous.comp continuous_subtypeVal)⟩
lemma pull_smooth (F : E5 → ℝ) (hF : Smooth F) : bx_Smooth (pull F hF) := ⟨fun x => F (Ro x), hF.comp Ro_smooth, fun _ => rfl⟩

lemma int_ofLp (f : (Fin 4 → ℝ) → ℝ) : ∫ x : E4, f (WithLp.ofLp x) = ∫ y, f y :=
  (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding f

lemma sphInt_eq (F : E5 → ℝ) (hF : Continuous F) : sphInt F = ∫ p : S4, F (Ro p) ∂area := by
  unfold sphInt
  simp only [Om_W, sig_st]
  rw [int_ofLp fun y => W y ^ 4 * F (Ro (st y)), S4.area_chart (h := fun p : S4 => F (Ro p)) (hF.comp (Ro_smooth.continuous.comp continuous_subtypeVal)).measurable]
  rfl

lemma grad_eq {U : R5 → ℝ} (hU : ContDiff ℝ 2 U) (x : E4) : ‖fderiv ℝ (fun y : E4 => U (st (WithLp.ofLp y))) x‖ ^ 2 = gr U (WithLp.ofLp x) := by
  rw [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_dual]
  unfold gr
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have ds : DifferentiableAt ℝ (fun y : E4 => st (WithLp.ofLp y)) x := by
    refine (differentiableAt_euclidean).2 fun j => ?_
    have dW : DifferentiableAt ℝ (fun y : E4 => W (WithLp.ofLp y)) x := by
      have : (fun y : E4 => W (WithLp.ofLp y)) = fun y : E4 => 2 / (1 + ‖y‖ ^ 2) := funext fun y => (Om_W y).symm
      rw [this]
      have p : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
      have d1 : DifferentiableAt ℝ (fun y : E4 => (1 : ℝ) + ‖y‖ ^ 2) x := (differentiableAt_id.norm_sq ℝ).const_add 1
      simp only [div_eq_mul_inv]
      exact (d1.fun_inv p).const_mul 2
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [S4.st_0]; exact dW.sub_const 1
    · simp only [S4.st_s]
      exact dW.mul (by fun_prop)
  have dU := (hU.differentiable (by norm_num) (st (WithLp.ofLp x))).hasFDerivAt
  have dd := (dU.comp x ds.hasFDerivAt).hasLineDerivAt (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have z : S4.ln (WithLp.ofLp x) i 0 = WithLp.ofLp x := S4.ln_zero _ i
  have b := dU
  rw [← z] at b
  have b' := b.comp_hasDerivAt (0 : ℝ) (S4.st_line (WithLp.ofLp x) i)
  have e : (fun t : ℝ => (U ∘ fun y : E4 => st (WithLp.ofLp y)) (x + t • EuclideanSpace.basisFun (Fin 4) ℝ i)) = U ∘ fun s => st (S4.ln (WithLp.ofLp x) i s) := by
    funext t
    simp only [Function.comp_apply]
    congr 2
    unfold S4.ln
    ext j; simp [Pi.single_apply]
  unfold HasLineDerivAt at dd
  rw [e] at dd
  have q := dd.unique b'
  rw [z] at q
  rw [← q]
  congr 1
  exact (dU.comp x ds.hasFDerivAt).fderiv

/-- The functional of the text at `r V` is `r` times that of the project. -/
lemma fun_eq {r M2 : ℝ} (r0 : 0 < r) {F V : E5 → ℝ} (hF : Smooth F) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    2 * sphInt (fun y => F y * (r * V (Ri y))) - r⁻¹ * sphEnergy M2 (fun y => r * V (Ri y)) = r * fn M2 (pull F hF) V := by
  have hV2 : ContDiff ℝ 2 V := hV.of_le two_top
  have cV := hV.continuous
  rw [fn_ch M2 (pull F hF).continuous hV2, sphInt_eq (fun y => F y * (r * V (Ri y))) (hF.continuous.mul (continuous_const.mul (cV.comp Ri_smooth.continuous)))]
  have a : ∫ p : S4, F (Ro p) * (r * V (Ri (Ro p))) ∂area = r * ∫ y, W y ^ 4 * (pull F hF (sp y) * V (st y)) := by
    have : ∀ p : S4, F (Ro p) * (r * V (Ri (Ro p))) = r * (pull F hF p * V p) := fun p => by rw [Ri_Ro]; simp only [pull, ContinuousMap.coe_mk]; ring
    simp only [this]
    rw [integral_const_mul, S4.area_chart (h := fun p : S4 => pull F hF p * V p) ((pull F hF).continuous.mul (c_sph hV2)).measurable]
    rfl
  have g1 : Integrable fun y => W y ^ 2 * gr V y := by
    have c : Continuous fun p : S4 => 1 / 2 * sphLap (fun x => V x ^ 2) p + V p * -sphLap V p := by
      have := c_sph hV2; have := S4.lap_cont hV2; have := S4.lap_cont (hV2.pow 2); fun_prop
    refine ((S4.area_chart_int (h := fun p : S4 => 1 / 2 * sphLap (fun x => V x ^ 2) p + V p * -sphLap V p) c.measurable).1 (c_intg c)).congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← green_pt hV2]; ring
  have g2 : Integrable fun y => W y ^ 4 * V (st y) ^ 2 :=
    (S4.area_chart_int (h := fun p : S4 => V p ^ 2) ((c_sph hV2).pow 2).measurable).1 (c_intg ((c_sph hV2).pow 2))
  have b : sphEnergy M2 (fun y => r * V (Ri y)) = r ^ 2 * ((∫ y, W y ^ 2 * gr V y) + M2 * ∫ y, W y ^ 4 * V (st y) ^ 2) := by
    unfold sphEnergy
    have e : ∀ x : E4, (Om x ^ 2 * ‖fderiv ℝ (fun y => r * V (Ri (sig y))) x‖ ^ 2 + M2 * Om x ^ 4 * (r * V (Ri (sig x))) ^ 2)
        = r ^ 2 * (W (WithLp.ofLp x) ^ 2 * gr V (WithLp.ofLp x) + M2 * (W (WithLp.ofLp x) ^ 4 * V (st (WithLp.ofLp x)) ^ 2)) := fun x => by
      have : (fun y : E4 => r * V (Ri (sig y))) = fun y => (r • V) (st (WithLp.ofLp y)) := funext fun y => by rw [sig_st, Ri_Ro]; rfl
      have hrV : ContDiff ℝ 2 (r • V) := hV2.const_smul r
      rw [this, grad_eq hrV, sig_st, Ri_Ro, Om_W]
      have k : gr (r • V) (WithLp.ofLp x) = r ^ 2 * gr V (WithLp.ofLp x) := by
        unfold gr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fderiv_const_smul (hV2.differentiable (by norm_num) _)]
        simp; ring
      rw [k]; ring
    simp only [e]
    rw [int_ofLp fun y => r ^ 2 * (W y ^ 2 * gr V y + M2 * (W y ^ 4 * V (st y) ^ 2)), integral_const_mul, integral_add g1 (g2.const_mul _), integral_const_mul]
  rw [a, b]
  field_simp

/-- **The variances agree.** -/
theorem free_var {r M2 : ℝ} (r0 : 0 < r) {F : E5 → ℝ} (hF : Smooth F) (H : 0 < M2 ∨ M2 = 0 ∧ sphInt F = 0) :
    IsFreeVar r M2 F (r * bx_sobo M2 (pull F hF)).toNNReal := by
  have cp := (pull F hF).continuous
  have B : BddAbove {v | ∃ G : R5 → ℝ, ContDiff ℝ 2 G ∧ v = fn M2 (pull F hF) G} := by
    rcases H with h | ⟨rfl, h⟩
    · exact bdd_pos h cp
    · rw [sphInt_eq F hF.continuous] at h
      exact bdd_zero (H := fun x => F (Ro x)) ((hF.comp Ro_smooth).of_le two_top) h
  have L := lub cp B
  rw [Real.coe_toNNReal _ (mul_nonneg r0.le (sobo_nn cp B))]
  unfold IsFreeVar
  constructor
  · rintro v ⟨U, hU, rfl⟩
    have hV : ContDiff ℝ (⊤ : ℕ∞) fun x => r⁻¹ * U (Ro x) := contDiff_const.mul (ContDiff.comp hU Ro_smooth)
    have e := fun_eq (M2 := M2) r0 hF hV
    have : (fun y => r * (r⁻¹ * U (Ro (Ri y)))) = U := funext fun y => by rw [Ro_Ri, mul_inv_cancel_left₀ r0.ne']
    have e2 : (fun y => F y * (r * (r⁻¹ * U (Ro (Ri y))))) = fun y => F y * U y := funext fun y => by rw [Ro_Ri, mul_inv_cancel_left₀ r0.ne']
    rw [this, e2] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left (L.1 ⟨_, hV, rfl⟩) r0.le
  · intro u hu
    rw [← le_div_iff₀' r0]
    refine L.2 ?_
    rintro v ⟨V, hV, rfl⟩
    rw [le_div_iff₀' r0, ← fun_eq r0 hF hV]
    exact hu ⟨fun y => r * V (Ri y), contDiff_const.mul (hV.comp Ri_smooth), rfl⟩
end RgAu
