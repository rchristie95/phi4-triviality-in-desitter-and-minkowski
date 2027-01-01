import RealTime.DsMGreen

/-!
# The Green function of `-Δ + M²` on the sphere: the limit `ε → 0`

`green_mass`, and `cvM_solve`: the covariance of `-ΔF + mF` with itself is `∫ F (-ΔF + mF)`.
-/

open MeasureTheory Filter Topology FlatTriviality

namespace RealTime.DsM

variable {m : ℝ} {F : R5 → ℝ}

lemma ae_ne (q : S4) : ∀ᵐ p ∂area, p ≠ q := by
  rw [ae_iff]; simpa using DSTriviality.S4.pt_null q

lemma ip1 {q p : S4} (h : p ≠ q) : ipq q p < 1 := ip_lt h

lemma grn (q p : S4) : 1 / (1 - ipq q p) = 8 * Real.pi ^ 2 * green p q := by
  have := Real.pi_pos
  rw [green_ip]; unfold ipq
  by_cases h : 1 - inner ℝ (p : R5) (q : R5) = 0
  · rw [h]; simp
  · field_simp

lemma grn_int (q : S4) : Integrable (fun p : S4 => 1 / (1 - ipq q p)) area := by
  simp only [grn]; exact (DSTriviality.S4.green_one q).1.const_mul _

lemma half_lim {f : ℝ → ℝ} (c : Continuous f) (i : Integrable f) (ev : ∀ t, f (-t) = f t) : Tendsto (fun ε => ∫ t in Set.Ioi ε, f t) (𝓝[>] 0) (𝓝 ((∫ t, f t) / 2)) := by
  have h2 : ∫ t, f t = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← integral_comp_abs (f := f)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    rcases abs_cases t with h | h <;> simp only [h.1, ev]
  have e : ∀ ε, ∫ t in Set.Ioi ε, f t = (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..ε, f t := fun ε => by
    rw [← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := ε) i.integrableOn i.integrableOn]; ring
  have l : Tendsto (fun ε => ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
    have := (intervalIntegral.continuous_primitive (μ := volume) (fun a b => c.intervalIntegrable a b) 0).tendsto (0 : ℝ)
    rw [intervalIntegral.integral_same] at this; exact this.mono_left nhdsWithin_le_nhds
  rw [h2, mul_div_cancel_left₀ _ two_ne_zero]
  have := l.const_sub (∫ t in Set.Ioi (0 : ℝ), f t)
  rw [sub_zero] at this
  exact this.congr fun ε => (e ε).symm

/-- The left side. -/
lemma lim_left (km : kap m < 3 / 2) (hF : ContDiff ℝ 2 F) (q : S4) :
    Tendsto (fun ε => ∫ p, LL m F p * (∫ t in Set.Ioi ε, cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)) ∂area) (𝓝[>] 0) (𝓝 (∫ p, LL m F p * (kR m (ipq q p) / 2) ∂area)) := by
  obtain ⟨C, C0, hC⟩ := kR_le' km
  obtain ⟨L, L0, hL⟩ := c_bd (LL_cont m hF)
  refine tendsto_integral_filter_of_dominated_convergence (fun p => L * (C * (1 + 1 / (1 - ipq q p)))) ?_ ?_ ((((integrable_const 1).add (grn_int q)).const_mul C).const_mul L) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε h
    obtain ⟨D, D0, H⟩ := ray m h
    have mc : Measurable fun z : S4 × ℝ => cM m z.2 := ((cM_cont m).comp continuous_snd).measurable
    have f := (fub km (ε := ε) (C := D) (G := fun t p => cM m t * (Real.cosh t - ipq q p) ^ (-(3 / 2) : ℝ)) (mc.mul (meas_pow _ q)) fun t ht p => (H t ht _ (ipq_le q p)).1).2
    exact (LL_cont m hF).aestronglyMeasurable.mul f.aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [ae_ne q] with p hp
    rw [norm_mul]
    have i := kR_int km (ip1 hp)
    refine mul_le_mul (hL p) ?_ (norm_nonneg _) L0
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (hC _ (ip1 hp)))
    exact setIntegral_le_integral i.norm (ae_of_all _ fun t => norm_nonneg _)
  · filter_upwards [ae_ne q] with p hp
    exact (half_lim (kR_cont m (ip1 hp)) (kR_int km (ip1 hp)) fun t => by rw [cM_neg, Real.cosh_neg]).const_mul _

lemma sM_lin (m : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → |sM m ε| ≤ K * ε := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) (continuous_const.mul (cM_cont m) : Continuous fun t => (9 / 4 - m) * cM m t).continuousOn
  refine ⟨|M|, abs_nonneg _, fun ε h0 h1 => ?_⟩
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := sM m) (C := |M|) (fun t _ => (sM_der m t).hasDerivWithinAt) (fun t ht => (hM t ht).trans (le_abs_self _))
    (Set.left_mem_Icc.2 zero_le_one) (Set.mem_Icc.2 ⟨h0, h1⟩)
  rw [sM_zero, sub_zero, sub_zero] at this
  simpa [abs_of_nonneg h0] using this

lemma half_pow {X : ℝ} (h : 0 < X) : X ^ (-(3 / 2) : ℝ) = (√X)⁻¹ * X⁻¹ := by
  rw [pw32 h]; have := Real.sq_sqrt h.le; have s := Real.sqrt_pos.2 h
  rw [← mul_inv]; congr 1; rw [pow_succ, this]; ring

/-- The part of the boundary term that tends to zero. -/
lemma lim_rest (m : ℝ) (hF : ContDiff ℝ 2 F) (q : S4) : Tendsto (fun ε => ∫ p : S4, F p * (sM m ε * (Real.cosh ε - ipq q p) ^ (-(3 / 2) : ℝ)) ∂area) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, M0, hM⟩ := c_bd (c_sph hF)
  obtain ⟨K, K0, hK⟩ := sM_lin m
  suffices k : Tendsto (fun ε => ∫ p : S4, F p * (sM m ε * (Real.cosh ε - ipq q p) ^ (-(3 / 2) : ℝ)) ∂area) (𝓝[>] 0) (𝓝 (∫ _ : S4, (0 : ℝ) ∂area)) by
    rwa [integral_zero] at k
  refine tendsto_integral_filter_of_dominated_convergence (fun p => M * (K * √2 * (1 / (1 - ipq q p)))) ?_ ?_ (((grn_int q).const_mul _).const_mul M) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε h
    have c : Continuous fun p : S4 => (Real.cosh ε - ipq q p) ^ (-(3 / 2) : ℝ) := (continuous_const.sub (ipq_cont q)).rpow_const fun p => Or.inl (X_pos h (ipq_le q p)).ne'
    exact ((c_sph hF).mul (continuous_const.mul c)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he
    filter_upwards [ae_ne q] with p hp
    have h1 := ip1 hp
    have X0 := X_pos he.1 (ipq_le q p)
    have s0 : 0 < 1 - ipq q p := by linarith
    have ch : 1 + ε ^ 2 / 2 ≤ Real.cosh ε := by
      have := Real.self_le_sinh_iff.2 (show 0 ≤ ε / 2 by linarith [he.1])
      rw [cosh_half]; nlinarith [he.1]
    have c1 : 1 ≤ Real.cosh ε := Real.one_le_cosh ε
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg X0.le _), half_pow X0]
    have a : ε ≤ √2 * √(Real.cosh ε - ipq q p) := by
      rw [← Real.sqrt_mul (by norm_num)]; refine Real.le_sqrt_of_sq_le ?_; nlinarith
    have sX := Real.sqrt_pos.2 X0
    have b : ε * (√(Real.cosh ε - ipq q p))⁻¹ ≤ √2 := by rw [← div_eq_mul_inv, div_le_iff₀ sX]; exact a
    have d : (Real.cosh ε - ipq q p)⁻¹ ≤ 1 / (1 - ipq q p) := by rw [one_div]; exact inv_anti₀ s0 (by linarith)
    refine mul_le_mul (hM p) ?_ (by positivity) M0
    calc ‖sM m ε‖ * ((√(Real.cosh ε - ipq q p))⁻¹ * (Real.cosh ε - ipq q p)⁻¹) ≤ (K * ε) * ((√(Real.cosh ε - ipq q p))⁻¹ * (Real.cosh ε - ipq q p)⁻¹) := mul_le_mul_of_nonneg_right (hK ε he.1.le he.2.le) (by positivity)
      _ = K * ((ε * (√(Real.cosh ε - ipq q p))⁻¹) * (Real.cosh ε - ipq q p)⁻¹) := by ring
      _ ≤ K * (√2 * (1 / (1 - ipq q p))) := mul_le_mul_of_nonneg_left (mul_le_mul b d (by positivity) (by positivity)) K0
      _ = _ := by ring
  · filter_upwards [ae_ne q] with p hp
    have h1 := ip1 hp
    have a : Tendsto (sM m) (𝓝[>] 0) (𝓝 0) := by have := (sM_cont m).tendsto 0; rw [sM_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have b : Tendsto (fun ε => (Real.cosh ε - ipq q p) ^ (-(3 / 2) : ℝ)) (𝓝[>] 0) (𝓝 ((Real.cosh 0 - ipq q p) ^ (-(3 / 2) : ℝ))) :=
      (((Real.continuous_cosh.sub continuous_const).rpow_const fun t => Or.inl (cosh_sub_pos h1 t).ne').tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (a.mul b).const_mul (F p)

/-- The boundary term that stays. -/
noncomputable def St (F : R5 → ℝ) (q : S4) (ε : ℝ) : ℝ := ∫ p : S4, F p * (3 / 2 * Real.sinh ε * (Real.cosh ε - ipq q p) ^ (-(5 / 2) : ℝ)) ∂area

/-- It has the same limit for all masses. -/
lemma lim_St (km : kap m < 3 / 2) (hF : ContDiff ℝ 2 F) (q : S4) : Tendsto (St F q) (𝓝[>] 0) (𝓝 (∫ p, LL m F p * (kR m (ipq q p) / 2) ∂area)) := by
  have c : Tendsto (cM m) (𝓝[>] 0) (𝓝 1) := by have := (cM_cont m).tendsto 0; rw [cM_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have l := ((lim_left km hF q).sub (lim_rest m hF q)).div c one_ne_zero
  rw [sub_zero, div_one] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin, c.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε h hc
  simp only [Pi.div_apply]
  rw [div_eq_iff hc.ne', at_eps km hF q h, St, ← integral_mul_const]
  have p : ∀ a : ℝ, Continuous fun p : S4 => (Real.cosh ε - ipq q p) ^ a := fun a => (continuous_const.sub (ipq_cont q)).rpow_const fun p => Or.inl (X_pos h (ipq_le q p)).ne'
  have p3 := p (-(3 / 2)); have p5 := p (-(5 / 2))
  have cF := c_sph hF
  have i1 : Integrable (fun p : S4 => F p * -BB m ε (ipq q p)) area := c_intg (by
    unfold BB; exact cF.mul ((continuous_const.mul (continuous_const.mul p5)).sub (continuous_const.mul p3)).neg)
  have i2 : Integrable (fun p : S4 => F p * (sM m ε * (Real.cosh ε - ipq q p) ^ (-(3 / 2) : ℝ))) area := c_intg (cF.mul (continuous_const.mul p3))
  rw [← integral_sub i1 i2]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [BB]; ring)

lemma gM_ne (m : ℝ) {p q : S4} (h : p ≠ q) : gM m p q = C3 * kR m (ipq q p) := by unfold gM; rw [FM_re m (ip_lt h)]; rfl

/-- **The Green function of `-Δ + m` on the sphere.** -/
theorem green_mass (km : kap m < 3 / 2) (hF : ContDiff ℝ 2 F) (q : S4) : Integrable (fun p : S4 => gM m p q * LL m F p) area ∧ ∫ p : S4, gM m p q * LL m F p ∂area = F q := by
  constructor
  · obtain ⟨C, C0, h⟩ := gM_le km
    obtain ⟨L, L0, hL⟩ := c_bd (LL_cont m hF)
    have mg : Measurable fun p : S4 => gM m p q := by
      have g := gM_meas m
      generalize gM m = G at g
      exact g.comp (by fun_prop : Measurable fun p : S4 => (p, q))
    have i : Integrable (fun p : S4 => C * (1 + green p q) * L) area := (((integrable_const 1).add (DSTriviality.S4.green_one q).1).const_mul C).mul_const L
    refine i.mono' (mg.mul (LL_cont m hF).measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul]; exact mul_le_mul (h p q) (hL p) (norm_nonneg _) (mul_nonneg C0 (by have := DSTriviality.S4.green_nonneg p q; positivity))
  · have a := tendsto_nhds_unique (lim_St km hF q) (lim_St kap_two hF q)
    have e : ∀ {n : ℝ}, ∫ p : S4, gM n p q * LL n F p ∂area = 2 * C3 * ∫ p, LL n F p * (kR n (ipq q p) / 2) ∂area := fun {n} => by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne q] with p hp
      rw [gM_ne n hp]; ring
    rw [e, a, ← e, ← (DSTriviality.S4.green_all hF q).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne q] with p hp
    unfold gM LL; rw [FM_two (ip_lt hp), ← green_ip]

/-- **The covariance of the solution.** -/
theorem cvM_solve (km : kap m < 3 / 2) (hF : ContDiff ℝ 2 F) {h : C(S4, ℝ)} (e : ∀ p : S4, h p = -sphLap F p + m * F p) : cvM m h h = ∫ p : S4, F p * (-sphLap F p + m * F p) ∂area := by
  have a : ∀ x q : S4, h x * h q * gM m x q = h q * (gM m x q * LL m F x) := fun x q => by rw [e x]; unfold LL; ring
  have i := cvM_int km h h
  unfold cvM
  rw [integral_prod_symm _ i]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [a]
  rw [integral_const_mul, (green_mass km hF q).2, e q, mul_comm]

end RealTime.DsM
