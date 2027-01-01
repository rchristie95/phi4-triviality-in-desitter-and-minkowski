import RealTime.DsMM0c

/-!
# The limit `M² → 0`: the covariance on the sphere

`cvM_zero`: `cvM m f g - 3/(8π² m) ∫f ∫g → ∬ f g W0`.  `W0_green`: `∫ W0(p·q) (-ΔF)(p) dp = F q - 3/(8π²) ∫ F`, so that `W0` is the Green function of `-Δ` on the functions with mean zero.
-/

open MeasureTheory Filter Topology Set FlatTriviality

namespace RealTime.DsM

variable {m : ℝ}

lemma J0_int {b : ℂ} (hb : b ∈ Cut) : Integrable fun t : ℝ => (Real.cosh (3 / 2 * t) : ℂ) * j0 b t := by
  obtain ⟨R, R0, C, sub, H⟩ := j0_bd hb
  refine (j0_dom C).mono' ((by fun_prop : Continuous fun t : ℝ => (Real.cosh (3 / 2 * t) : ℂ)).mul (j0_cont hb)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H b (Metric.mem_ball_self R0) t) (Real.cosh_pos _).le

lemma j0_nn {b : ℝ} (h1 : b < 1) (h0 : -1 ≤ b) (t : ℝ) : j0 b t = (‖j0 b t‖ : ℂ) := by
  have c1 := Real.one_le_cosh t
  have e : j0 b t = (((Real.cosh t - b) ^ (-(3 / 2) : ℝ) - (Real.cosh t - (-1)) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
    unfold j0
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by linarith), Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  have n : 0 ≤ (Real.cosh t - b) ^ (-(3 / 2) : ℝ) - (Real.cosh t - (-1)) ^ (-(3 / 2) : ℝ) := sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num))
  rw [e, Complex.norm_real, Real.norm_of_nonneg n]

/-- **The difference is bounded by its limit.** -/
lemma FM_dif (h0 : 0 < m) {b : ℝ} (b1 : b < 1) (b0 : -1 ≤ b) : ‖FM m b - FM m (-1)‖ ≤ (W0 b - W0 (-1)).re := by
  have hb := real_Cut b1
  have k := kap_lt h0
  have e : FM m b - FM m (-1) = C3 * ∫ t : ℝ, (cM m t : ℂ) * j0 b t := by
    unfold FM Ia
    rw [← mul_sub, ← integral_sub (Ia_int k hb) (Ia_int k m1_Cut)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [j0]; ring)
  have v : J0 b = ((∫ t : ℝ, ‖(Real.cosh (3 / 2 * t) : ℂ) * j0 b t‖ : ℝ) : ℂ) := by
    unfold J0
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, Complex.ofReal_mul, ← j0_nn b1 b0 t]
  rw [e, ← J0_eq hb, v, ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg C3_pos.le]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (J0_int hb).norm (ae_of_all _ fun t => ?_)) C3_pos.le
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact mul_le_mul_of_nonneg_right (cM_le0 h0 t) (norm_nonneg _)

lemma W0_re {b : ℝ} (b1 : b < 1) : W0 b = (((1 / (1 - b) - Real.log ((1 - b) / 2) - 7 / 3) / (8 * Real.pi ^ 2) : ℝ) : ℂ) := by
  unfold W0
  have l1 : Complex.log ((1 - (b : ℂ)) / 2) = ((Real.log ((1 - b) / 2) : ℝ) : ℂ) := by rw [Complex.ofReal_log (by linarith)]; push_cast; rfl
  rw [l1]; push_cast; rfl

lemma W0_dif {b : ℝ} (b1 : b < 1) : (W0 b - W0 (-1)).re ≤ 3 * (1 / (8 * Real.pi ^ 2 * (1 - b))) := by
  have s0 : 0 < 1 - b := by linarith
  have pi0 := Real.pi_pos
  have a := W0_re (b := -1) (by norm_num)
  rw [show (((-1 : ℝ)) : ℂ) = -1 by norm_num] at a
  rw [W0_re b1, a, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  have l := Real.log_le_sub_one_of_pos (show 0 < 2 / (1 - b) by positivity)
  have l3 : Real.log (2 / (1 - b)) = -Real.log ((1 - b) / 2) := by rw [← Real.log_inv, inv_div]
  have l0 : Real.log ((1 - (-1 : ℝ)) / 2) = 0 := by norm_num
  rw [l0, ← sub_div, show 3 * (1 / (8 * Real.pi ^ 2 * (1 - b))) = 3 * (1 / (1 - b)) / (8 * Real.pi ^ 2) by field_simp]
  have : 2 / (1 - b) = 2 * (1 / (1 - b)) := by ring
  gcongr
  linarith

/-- The kernel at `M² = 0`. -/
noncomputable def gW (p q : S4) : ℝ := (W0 (inner ℝ (p : R5) (q : R5) : ℝ)).re

lemma gW_meas : Measurable fun z : S4 × S4 => gW z.1 z.2 := by
  have c : Measurable fun z : S4 × S4 => ((inner ℝ (z.1 : R5) (z.2 : R5) : ℝ) : ℂ) := (by fun_prop : Continuous fun z : S4 × S4 => ((inner ℝ (z.1 : R5) (z.2 : R5) : ℝ) : ℂ)).measurable
  unfold gW W0
  exact Complex.measurable_re.comp ((((measurable_const.div (measurable_const.sub c)).sub (Complex.measurable_log.comp ((measurable_const.sub c).div_const _))).sub_const _).div_const _)

lemma ip_ge (p q : S4) : -1 ≤ inner ℝ (p : R5) (q : R5) := by
  have := abs_real_inner_le_norm (p : R5) (q : R5)
  rw [nrm, nrm, mul_one] at this; exact (abs_le.1 this).1

/-- **Domination.** -/
lemma gM_dom : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ p q : S4, p ≠ q → |gM m p q - 3 / (8 * Real.pi ^ 2 * m)| ≤ K + 3 * green p q := by
  refine ⟨‖W0 (-1)‖ + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, FM_m1_lim.norm.eventually (gt_mem_nhds (lt_add_one _))] with m hm h p q ne
  have l := ip_lt ne
  have a := FM_dif hm l (ip_ge p q)
  have b := W0_dif l
  rw [← green_ip] at b
  have c : ((3 / (8 * Real.pi ^ 2 * m) : ℝ) : ℂ) = 3 / (8 * (Real.pi : ℂ) ^ 2 * m) := by push_cast; rfl
  rw [← c] at h
  have e : gM m p q - 3 / (8 * Real.pi ^ 2 * m) = ((FM m (inner ℝ (p : R5) (q : R5) : ℝ) - FM m (-1)) + (FM m (-1) - ((3 / (8 * Real.pi ^ 2 * m) : ℝ) : ℂ))).re := by
    unfold gM; rw [Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re]; ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  linarith

lemma gM_lim {p q : S4} (ne : p ≠ q) : Tendsto (fun m : ℝ => gM m p q - 3 / (8 * Real.pi ^ 2 * m)) (𝓝[>] 0) (𝓝 (gW p q)) := by
  have t := (Complex.continuous_re.tendsto _).comp (FM_zero (real_Cut (ip_lt ne)))
  refine t.congr fun m => ?_
  have c : 3 / (8 * (Real.pi : ℂ) ^ 2 * m) = ((3 / (8 * Real.pi ^ 2 * m) : ℝ) : ℂ) := by push_cast; rfl
  simp only [Function.comp]
  rw [c, Complex.sub_re, Complex.ofReal_re]; rfl

lemma ae_ne2 : ∀ᵐ z ∂area.prod area, z.1 ≠ z.2 := by
  have ms : MeasurableSet {z : S4 × S4 | z.1 = z.2} := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have h := (Measure.measure_prod_null ms (μ := area) (ν := area)).2 (ae_of_all _ fun p => by
    have e : Prod.mk p ⁻¹' {z : S4 × S4 | z.1 = z.2} = {p} := by ext x; simp [eq_comm]
    simp only [e]; exact DSTriviality.S4.pt_null p)
  rw [ae_iff]; simpa using h

lemma c_le (f : C(S4, ℝ)) (p : S4) : |f p| ≤ ‖f‖ := f.norm_coe_le_norm p

/-- **The covariance of a light field.** -/
theorem cvM_zero (f g : C(S4, ℝ)) : Integrable (fun z : S4 × S4 => f z.1 * g z.2 * gW z.1 z.2) (area.prod area) ∧
    Tendsto (fun m : ℝ => cvM m f g - 3 / (8 * Real.pi ^ 2 * m) * ((∫ p, f p ∂area) * ∫ p, g p ∂area)) (𝓝[>] 0) (𝓝 (∫ z : S4 × S4, f z.1 * g z.2 * gW z.1 z.2 ∂area.prod area)) := by
  obtain ⟨K, K0, H⟩ := gM_dom
  have D : Integrable (fun z : S4 × S4 => ‖f‖ * ‖g‖ * (K + 3 * green z.1 z.2)) (area.prod area) := ((integrable_const K).add (DSTriviality.S4.green_int.const_mul 3)).const_mul _
  have cfg : Continuous fun z : S4 × S4 => f z.1 * g z.2 := by fun_prop
  have bd : ∀ (z : S4 × S4) (x : ℝ), |x| ≤ K + 3 * green z.1 z.2 → ‖f z.1 * g z.2 * x‖ ≤ ‖f‖ * ‖g‖ * (K + 3 * green z.1 z.2) := fun z x hx => by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (c_le f _) (c_le g _) (norm_nonneg _) (norm_nonneg _)) hx (norm_nonneg _) (by positivity)
  constructor
  · refine D.mono' (cfg.measurable.mul gW_meas).aestronglyMeasurable (ae_ne2.mono fun z hz => bd z _ ?_)
    exact le_of_tendsto (gM_lim hz).abs (H.mono fun m h => h _ _ hz)
  · have T : Tendsto (fun m : ℝ => ∫ z : S4 × S4, f z.1 * g z.2 * (gM m z.1 z.2 - 3 / (8 * Real.pi ^ 2 * m)) ∂area.prod area) (𝓝[>] 0) (𝓝 (∫ z : S4 × S4, f z.1 * g z.2 * gW z.1 z.2 ∂area.prod area)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun m => (cfg.measurable.mul ((gM_meas m).sub_const _)).aestronglyMeasurable) ?_ D (ae_ne2.mono fun z hz => (gM_lim hz).const_mul _)
      filter_upwards [H] with m h using ae_ne2.mono fun z hz => bd z _ (h _ _ hz)
    refine T.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    have i0 : Integrable (fun z : S4 × S4 => f z.1 * g z.2) (area.prod area) := cfg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [mul_sub]
    rw [integral_sub (cvM_int (kap_lt hm) f g) (i0.mul_const _), integral_mul_const, integral_prod_mul (fun p => f p) fun p => g p, mul_comm (3 / _)]; rfl

lemma gW_ipq (q p : S4) : gW p q = (W0 (ipq q p : ℝ)).re := rfl

lemma gM_meas1 (m : ℝ) (q : S4) : Measurable fun p : S4 => gM m p q := by
  have g := gM_meas m
  generalize gM m = G at g
  exact g.comp (by fun_prop : Measurable fun p : S4 => (p, q))

/-- **The Green function of `-Δ` on the functions of mean zero.** -/
theorem W0_green {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (q : S4) : Integrable (fun p : S4 => gW p q * -sphLap F p) area ∧ ∫ p : S4, sphLap F p ∂area = 0 ∧
    ∫ p : S4, gW p q * -sphLap F p ∂area = F q - 3 / (8 * Real.pi ^ 2) * ∫ p : S4, F p ∂area := by
  have pi0 := Real.pi_pos
  obtain ⟨K, K0, H⟩ := gM_dom
  have lF : Continuous fun p : S4 => sphLap F p := DSTriviality.S4.lap_cont hF
  have cF := c_sph hF
  obtain ⟨L, L0, hL⟩ := c_bd lF
  obtain ⟨N, N0, hN⟩ := c_bd cF
  have D : Integrable (fun p : S4 => (K + 3 * green p q) * (L + N)) area := ((integrable_const K).add ((DSTriviality.S4.green_one q).1.const_mul 3)).mul_const _
  have gWm : Measurable fun p : S4 => gW p q := by
    have g := gW_meas
    generalize gW = G at g
    exact g.comp (by fun_prop : Measurable fun p : S4 => (p, q))
  have gn : ∀ p, 0 ≤ K + 3 * green p q := fun p => by have := DSTriviality.S4.green_nonneg p q; positivity
  have I0 : Integrable (fun p : S4 => gW p q * -sphLap F p) area := by
    refine D.mono' (gWm.mul lF.neg.measurable).aestronglyMeasurable ((ae_ne q).mono fun p hp => ?_)
    rw [norm_mul, norm_neg]
    exact mul_le_mul (le_of_tendsto (gM_lim hp).abs (H.mono fun m h => h _ _ hp)) ((hL p).trans (by linarith)) (norm_nonneg _) (gn p)
  have T : Tendsto (fun m : ℝ => ∫ p : S4, (gM m p q - 3 / (8 * Real.pi ^ 2 * m)) * LL m F p ∂area) (𝓝[>] 0) (𝓝 (∫ p : S4, gW p q * -sphLap F p ∂area)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun m => (((gM_meas1 m q).sub_const _).mul (LL_cont m hF).measurable).aestronglyMeasurable) ?_ D ((ae_ne q).mono fun p hp => (gM_lim hp).mul ?_)
    · filter_upwards [H, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with m h hm
      refine (ae_ne q).mono fun p hp => ?_
      rw [norm_mul]
      refine mul_le_mul (h _ _ hp) ?_ (norm_nonneg _) (gn p)
      unfold LL
      refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hL p) ?_)
      rw [norm_mul, Real.norm_of_nonneg hm.1.le]
      exact (mul_le_mul hm.2.le (hN p) (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
    · have c : Continuous fun m : ℝ => -sphLap F p + m * F p := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_mul, add_zero] at this; exact this
  have E : ∀ m : ℝ, 0 < m → ∫ p : S4, (gM m p q - 3 / (8 * Real.pi ^ 2 * m)) * LL m F p ∂area = F q - 3 / (8 * Real.pi ^ 2 * m) * (-∫ p : S4, sphLap F p ∂area) - 3 / (8 * Real.pi ^ 2) * ∫ p : S4, F p ∂area := fun m hm => by
    obtain ⟨i, v⟩ := green_mass (kap_lt hm) hF q
    simp only [sub_mul]
    rw [integral_sub i ((c_intg (LL_cont m hF)).const_mul _), v, integral_const_mul]
    have a : ∫ p : S4, LL m F p ∂area = -(∫ p : S4, sphLap F p ∂area) + m * ∫ p : S4, F p ∂area := by
      have i1 : Integrable (fun p : S4 => -sphLap F p) area := c_intg lF.neg
      have i2 : Integrable (fun p : S4 => m * F p) area := (c_intg cF).const_mul m
      unfold LL
      rw [integral_add i1 i2, integral_neg, integral_const_mul]
    rw [a]
    field_simp; ring
  have m0 : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Z : ∫ p : S4, sphLap F p ∂area = 0 := by
    have a := m0.mul T
    have b : Tendsto (fun m : ℝ => m * (F q - 3 / (8 * Real.pi ^ 2) * ∫ p : S4, F p ∂area) + 3 / (8 * Real.pi ^ 2) * ∫ p : S4, sphLap F p ∂area) (𝓝[>] 0) (𝓝 (0 * (F q - 3 / (8 * Real.pi ^ 2) * ∫ p : S4, F p ∂area) + 3 / (8 * Real.pi ^ 2) * ∫ p : S4, sphLap F p ∂area)) :=
      (m0.mul_const _).add_const _
    have c := tendsto_nhds_unique a (b.congr' ?_)
    · rw [zero_mul, zero_mul, zero_add] at c
      have : 3 / (8 * Real.pi ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.1 c.symm).resolve_left this
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hm : 0 < m := hm
      rw [E m hm]; field_simp; ring
  refine ⟨I0, Z, tendsto_nhds_unique T (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [E m hm, Z]; ring

lemma lap_one (p : S4) : sphLap (fun _ => (1 : ℝ)) p = 0 := by
  unfold sphLap; rw [InnerProductSpace.laplacian_const]; rfl

/-- The volume of the sphere. -/
theorem area_val : area.real (univ : Set S4) = 8 * Real.pi ^ 2 / 3 := by
  have pi0 := Real.pi_pos
  obtain ⟨-, -, h⟩ := W0_green (F := fun _ => (1 : ℝ)) contDiff_const DSTriviality.S4.po
  simp only [lap_one, neg_zero, mul_zero, integral_zero, integral_const, smul_eq_mul, mul_one] at h
  field_simp at h ⊢; linarith

end RealTime.DsM
