import RealTime.KmsDom

/-!
# The Reeh–Schlieder property for one particle

`rs0`: the vectors of the test functions supported in any open set of `ℝ⁴` are total.  The reason is that the energy is positive: translations in timelike directions continue to the upper half-plane
(`trans_all`), so a function of them that vanishes for a short time vanishes always (`strip_seg`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix RealInnerProductSpace

namespace RealTime.Kms

open DSTriviality.Mink

/-- The comparison factor of `seg_axis`. -/
noncomputable def qf (t : ℝ) (z : ℂ) : ℂ := I * t / (z + I * t)

lemma qf_ne {β t : ℝ} (t0 : 0 < t) {z : ℂ} (hz : z ∈ strip β) : z + I * t ≠ 0 := norm_pos_iff.1 (t0.trans_le (im_le_norm_add hz.1 t0).2)

lemma qf_cont {β t : ℝ} (t0 : 0 < t) : ContinuousOn (qf t) (strip β) := by
  have a : ContinuousOn (fun z : ℂ => z + I * t) (strip β) := by fun_prop
  have b : ContinuousOn (fun _ : ℂ => I * (t : ℂ)) (strip β) := continuousOn_const
  exact b.div a fun z hz => qf_ne t0 hz

lemma qf_diff {β t : ℝ} (t0 : 0 < t) : DifferentiableOn ℂ (qf t) (strip' β) := by
  have a : DifferentiableOn ℂ (fun z : ℂ => z + I * t) (strip' β) := by fun_prop
  have b : DifferentiableOn ℂ (fun _ : ℂ => I * (t : ℂ)) (strip' β) := differentiableOn_const _
  exact b.div a fun z hz => qf_ne t0 (strip'_sub β hz)

lemma qf_norm {t : ℝ} (t0 : 0 < t) (z : ℂ) : ‖qf t z‖ = t / ‖z + I * t‖ := by
  unfold qf; rw [norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg t0.le]

lemma qf_le {β t : ℝ} (t0 : 0 < t) {z : ℂ} (hz : z ∈ strip β) : ‖qf t z‖ ≤ 1 := by
  rw [qf_norm t0]; exact (div_le_one (t0.trans_le (im_le_norm_add hz.1 t0).2)).2 (im_le_norm_add hz.1 t0).2

lemma qf_far {β t ρ : ℝ} (t0 : 0 < t) (ρ0 : 0 < ρ) {z : ℂ} (hz : z ∈ strip β) (h : ρ ≤ ‖z‖) : ‖qf t z‖ ≤ t / ρ := by
  rw [qf_norm t0]; exact div_le_div_of_nonneg_left t0.le ρ0 (h.trans (im_le_norm_add hz.1 t0).1)

lemma qf_it {t : ℝ} (t0 : 0 < t) : ‖qf t (I * t)‖ = 1 / 2 := by
  have e1 : ‖I * (t : ℂ) + I * t‖ = 2 * t := by rw [← two_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg t0.le]; simp
  rw [qf_norm t0, e1]; field_simp

lemma seg_bd {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C) {ρ : ℝ} (ρ0 : 0 < ρ) (ρβ : ρ ≤ β)
    (h0 : ∀ s : ℝ, |s| < ρ → f s = 0) {t : ℝ} (t0 : 0 < t) (tρ : t < ρ / 2) (n : ℕ) : ‖f (I * t) * qf t (I * t) ^ n‖ ≤ C * (t / ρ) ^ n := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hβ.le⟩)
  have q0 : 0 ≤ C * (t / ρ) ^ n := by positivity
  have it : I * (t : ℂ) ∈ strip β := ⟨by simpa using t0.le, by simp; linarith⟩
  have far : ∀ z ∈ strip β, ρ ≤ ‖z‖ → ‖f z * qf t z ^ n‖ ≤ C * (t / ρ) ^ n := fun z hz h => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hC z hz) (pow_le_pow_left₀ (norm_nonneg _) (qf_far t0 ρ0 hz h) n) (by positivity) C0
  refine strip_max (f := fun z => f z * qf t z ^ n) (C := C) (M := C * (t / ρ) ^ n) hβ (c.mul ((qf_cont t0).pow n)) (d.mul ((qf_diff t0).pow n)) (fun z hz => ?_) (fun s => ?_) (fun s => ?_) it
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul (hC z hz) (pow_le_one₀ (norm_nonneg _) (qf_le t0 hz)) (by positivity) C0).trans (mul_one C).le
  · by_cases hs : |s| < ρ
    · simp only [h0 s hs, zero_mul, norm_zero]; exact q0
    · exact far _ ⟨by simp, by simpa using hβ.le⟩ (by rw [norm_real, Real.norm_eq_abs]; exact not_lt.1 hs)
  · refine far _ ⟨by simpa using hβ.le, by simp⟩ (ρβ.trans ?_)
    have := abs_im_le_norm ((s : ℂ) + I * β)
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add, abs_of_pos hβ] at this
    exact this

lemma seg_axis {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C) {ρ : ℝ} (ρ0 : 0 < ρ) (ρβ : ρ ≤ β)
    (h0 : ∀ s : ℝ, |s| < ρ → f s = 0) {t : ℝ} (t0 : 0 < t) (tρ : t < ρ / 2) : f (I * t) = 0 := by
  have est : ∀ n : ℕ, ‖f (I * t)‖ ≤ C * (2 * t / ρ) ^ n := fun n => by
    have m := seg_bd hβ c d hC ρ0 ρβ h0 t0 tρ n
    rw [norm_mul, norm_pow, qf_it t0] at m
    calc ‖f (I * t)‖ = ‖f (I * t)‖ * (1 / 2) ^ n * 2 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C * (t / ρ) ^ n * 2 ^ n := mul_le_mul_of_nonneg_right m (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring
  have q : 2 * t / ρ < 1 := by rw [div_lt_one ρ0]; linarith
  have lim : Tendsto (fun n : ℕ => C * (2 * t / ρ) ^ n) atTop (𝓝 (C * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q).const_mul C
  rw [mul_zero] at lim
  exact norm_le_zero_iff.1 (ge_of_tendsto' lim est)

/-- **A bounded function on a strip that vanishes on an interval of the lower edge is zero.** -/
theorem strip_seg {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C) {r : ℝ} (r0 : 0 < r)
    (h0 : ∀ s : ℝ, |s| < r → f s = 0) {z : ℂ} (hz : z ∈ strip β) : f z = 0 := by
  obtain ⟨ρ, ρ0, ρr, ρβ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ρ ≤ β := ⟨min r β, lt_min r0 hβ, min_le_left _ _, min_le_right _ _⟩
  have ax : ∀ t : ℝ, 0 < t → t < ρ / 2 → f (I * t) = 0 := fun t => seg_axis hβ c d hC ρ0 ρβ fun s hs => h0 s (hs.trans_le ρr)
  -- the open strip
  have op : EqOn f 0 (strip' β) := by
    have an : AnalyticOnNhd ℂ f (strip' β) := d.analyticOnNhd (strip'_open β)
    have i0 : I * ((ρ / 4 : ℝ) : ℂ) ∈ strip' β := ⟨by simp; linarith, by simp; linarith⟩
    refine an.eqOn_zero_of_preconnected_of_frequently_eq_zero (strip'_conv β).isPreconnected i0 ?_
    have t : Tendsto (fun n : ℕ => I * ((ρ / 4 + ρ / 8 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] (I * ((ρ / 4 : ℝ) : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n hn => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ρ / 8) |>.const_add (ρ / 4)
        rw [mul_zero, add_zero] at this
        exact ((continuous_ofReal.tendsto _).comp this).const_mul I
      · have hn : I * ((ρ / 4 + ρ / 8 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) = I * ((ρ / 4 : ℝ) : ℂ) := hn
        have := ofReal_injective (mul_left_cancel₀ I_ne_zero hn)
        have p : 0 < ρ / 8 * (1 / ((n : ℝ) + 1)) := by positivity
        linarith
    refine t.frequently (Frequently.of_forall fun n => ax _ (by positivity) ?_)
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have cl : EqOn f 0 (closure (strip' β)) := by
    refine EqOn.of_subset_closure (s := strip' β) op ?_ continuousOn_const subset_closure le_rfl
    rw [strip'_closure hβ]; exact c
  rw [strip'_closure hβ] at cl
  exact cl hz

/-! ### Translations in forward directions -/

/-- The energy in the direction `a`. -/
noncomputable def en (a : Fin 4 → ℝ) (p : P) : ℝ := a 0 * ‖p‖ - ⟪sp a, p⟫

lemma en_nonneg {a : Fin 4 → ℝ} (ha : ‖sp a‖ ≤ a 0) (p : P) : 0 ≤ en a p := by
  have := real_inner_le_norm (sp a) p
  have := mul_le_mul_of_nonneg_right ha (norm_nonneg p)
  unfold en; linarith

lemma en_cont (a : Fin 4 → ℝ) : Continuous (en a) := by unfold en; fun_prop

/-- The translates of `φ(h)Ω`. -/
noncomputable def tr (a : Fin 4 → ℝ) (h : 𝓢(R4, ℝ)) (z : ℂ) (p : P) : ℂ := cexp (I * z * en a p) * (c0 * wf h p)

lemma tr_norm {a : Fin 4 → ℝ} (ha : ‖sp a‖ ≤ a 0) (h : 𝓢(R4, ℝ)) {z : ℂ} (hz : z ∈ strip 1) (p : P) : ‖tr a h z p‖ ≤ ‖(c0 : ℂ) * wf h p‖ := by
  unfold tr
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : (I * z * (en a p : ℂ)).re = -(z.im * en a p) := by simp
  rw [this]; exact neg_nonpos.2 (mul_nonneg hz.1 (en_nonneg ha p))

lemma tr_fam {a : Fin 4 → ℝ} (ha : ‖sp a‖ ≤ a 0) (h : 𝓢(R4, ℝ)) : Fam cone 1 (tr a h) where
  meas z _ := by
    have c := en_cont a
    exact (by fun_prop : Continuous fun p : P => cexp (I * z * en a p)).aestronglyMeasurable.mul ((wf_mem h).aestronglyMeasurable.const_mul _)
  cont p := by unfold tr; fun_prop
  holo p := by unfold tr; fun_prop
  bound _ := ⟨fun p => ‖(c0 : ℂ) * wf h p‖, (memLp_two_iff_integrable_sq_norm ((wf_mem h).aestronglyMeasurable.const_mul _)).1 ((wf_mem h).const_mul _), fun _ hz _ p => tr_norm ha h hz p⟩

lemma tr_vec {a : Fin 4 → ℝ} (ha : ‖sp a‖ ≤ a 0) (h : 𝓢(R4, ℝ)) (s : ℝ) : vec cone (tr a h) s = U (s • a) 1 (wv h) := by
  refine Lp.ext ?_
  filter_upwards [vec_ae ((tr_fam ha h).mem (z := s) ⟨by simp, by simp⟩), lor_one' (s • a) (wv h), wv_ae h] with p h1 h2 h3
  rw [h1, h2, h3, tr, ph, sp_smul, inner_smul_left]
  congr 2
  simp [en]; ring

/-- A matrix element of the translations in a forward direction that vanishes for a short time vanishes always. -/
theorem trans_all {a : Fin 4 → ℝ} (ha : ‖sp a‖ ≤ a 0) (h : 𝓢(R4, ℝ)) (ψ : OneP) {r : ℝ} (r0 : 0 < r) (z : ∀ s : ℝ, |s| < r → inner ℂ ψ (U (s • a) 1 (wv h)) = 0) (s : ℝ) :
    inner ℂ ψ (U (s • a) 1 (wv h)) = 0 := by
  have F := tr_fam ha h
  rw [← tr_vec ha h]
  refine strip_seg (f := fun z => inner ℂ ψ (vec cone (tr a h) z)) (C := ‖ψ‖ * ‖wv h‖) one_pos (continuousOn_const.inner F.cont_vec) (F.holo_vec ψ) (fun z hz => ?_) r0 (fun s hs => ?_) ⟨by simp, by simp⟩
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (norm_nonneg _))
    filter_upwards [vec_ae (F.mem hz), wv_ae h] with p h1 h2
    rw [h1, h2]; exact tr_norm ha h hz p
  · rw [tr_vec ha h]; exact z s hs

/-- The same for all translations. -/
theorem trans_everywhere (h : 𝓢(R4, ℝ)) (ψ : OneP) (z : ∀ᶠ v in 𝓝 (0 : Fin 4 → ℝ), inner ℂ ψ (U v 1 (wv h)) = 0) (v : Fin 4 → ℝ) : inner ℂ ψ (U v 1 (wv h)) = 0 := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Fin 4 → ℝ), Z = {v | inner ℂ ψ (U v 1 (wv h)) = 0} := ⟨_, rfl⟩
  have mZ : ∀ v, v ∈ Z ↔ inner ℂ ψ (U v 1 (wv h)) = 0 := fun v => by rw [hZ]; rfl
  have step : ∀ a : Fin 4 → ℝ, ‖sp a‖ ≤ a 0 → ∀ t : ℝ, ∀ v ∈ interior Z, v + t • a ∈ interior Z := fun a ha t => by
    have sub : (fun v => v + t • a) '' interior Z ⊆ Z := by
      rintro _ ⟨v, hv, rfl⟩
      have e : ∀ s : ℝ, U (v + s • a) 1 (wv h) = U (s • a) 1 (wv (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 v) h)) := fun s => by
        rw [← U_wv]
        have := U_mul lor_one lor_one (s • a) v
        rw [Matrix.one_mulVec, Matrix.mul_one, add_comm] at this
        exact congrArg (fun A : OneP →L[ℂ] OneP => A (wv h)) this.symm
      have c : Tendsto (fun s : ℝ => v + s • a) (𝓝 0) (𝓝 v) := by
        have := (by fun_prop : Continuous fun s : ℝ => v + s • a).tendsto 0
        rwa [zero_smul, add_zero] at this
      obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (c.eventually (isOpen_interior.mem_nhds hv))
      rw [mZ, e]
      refine trans_all ha _ ψ r0 (fun s hs => ?_) t
      rw [← e]
      exact (mZ _).1 (interior_subset (hr (by simpa using hs)))
    have o : IsOpen ((fun v => v + t • a) '' interior Z) := (Homeomorph.addRight (t • a)).isOpenMap _ isOpen_interior
    exact fun v hv => interior_maximal sub o ⟨v, hv, rfl⟩
  have i0 : (0 : Fin 4 → ℝ) ∈ interior Z := mem_interior_iff_mem_nhds.2 (by filter_upwards [z] with v hv using (mZ v).2 hv)
  have nm : ∀ a : Fin 4 → ℝ, 0 ≤ a 0 → a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 ≤ a 0 ^ 2 → ‖sp a‖ ≤ a 0 := fun a h0 h1 => le_of_sq_le_sq (by rw [sp_norm]; exact h1) h0
  have s0 := step ![1, 0, 0, 0] (nm _ (by simp) (by simp)) (v 0 - v 1 - v 2 - v 3) _ i0
  have s1 := step ![1, 1, 0, 0] (nm _ (by simp) (by simp)) (v 1) _ s0
  have s2 := step ![1, 0, 1, 0] (nm _ (by simp) (by simp)) (v 2) _ s1
  have s3 := step ![1, 0, 0, 1] (nm _ (by simp) (by simp)) (v 3) _ s2
  refine (mZ v).1 (interior_subset ?_)
  convert s3 using 1
  ext i; fin_cases i <;> simp
  ring

lemma inv_mono {m n : ℕ} (h : m ≤ n) : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma sbs_ne' (N : ℕ) (p : P) : ∃ n, N ≤ n ∧ wf (sbs n) p ≠ 0 := by
  have c : Continuous fun x => ph x p := ph_c1 p
  have l : 0 < (ph 0 p).re := by rw [ph_zero]; exact one_pos
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 (((Complex.continuous_re.comp c).tendsto 0).eventually (lt_mem_nhds l))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  obtain ⟨n, hn, nN⟩ : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε ∧ N ≤ n := ⟨max m N, (inv_mono (le_max_left m N)).trans_lt hm, le_max_right _ _⟩
  refine ⟨n, nN, fun k => ?_⟩
  have fc : Continuous (cr (sbs n)) := cr_cont _
  have nn : ∀ x, 0 ≤ cr (sbs n) x := fun x => (sb n).nonneg
  have near : ∀ x, cr (sbs n) x ≠ 0 → 0 < (ph x p).re := fun x hx => h (by
    have a : WithLp.toLp 2 x ∈ Function.support (sb n) := hx
    rw [(sb n).support_eq] at a
    have a : ‖WithLp.toLp 2 x‖ < 1 / ((n : ℝ) + 1) := by simpa [sb] using a
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i) (a.trans hn))
  have cs : HasCompactSupport (cr (sbs n)) := (sb n).hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ).symm
  have cc : Continuous fun x => (cr (sbs n) x : ℂ) * ph x p := (Complex.continuous_ofReal.comp fc).mul c
  have cs' : HasCompactSupport fun x => (cr (sbs n) x : ℂ) * ph x p := (cs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right
  have re : (wf (sbs n) p).re = ∫ x, cr (sbs n) x * (ph x p).re := by
    have := integral_re (cc.integrable_of_hasCompactSupport (μ := volume) cs')
    unfold wf
    refine (this.symm).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact Complex.re_ofReal_mul _ _
  have pos : 0 < ∫ x, cr (sbs n) x * (ph x p).re := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) (fc.mul (Complex.continuous_re.comp c)) cs.mul_right (fun y => ?_) ?_
    · by_cases hy : cr (sbs n) y = 0
      · simp [hy]
      · exact mul_nonneg (nn y) (near y hy).le
    · refine mul_ne_zero ?_ l.ne'
      have : (sb n) (0 : R4) ≠ 0 := ((sb n).pos_of_mem_ball (by simp [(sb n).rOut_pos])).ne'
      exact this
  rw [← re, k] at pos
  simp at pos

/-- **Reeh–Schlieder for one particle.**  A vector that is orthogonal to `φ(h)Ω` for all test functions `h` with support in a fixed ball is zero. -/
theorem rs_ball (x₀ : Fin 4 → ℝ) {r : ℝ} (r0 : 0 < r) {ψ : OneP} (h : ∀ h : 𝓢(R4, ℝ), (∀ x, cr h x ≠ 0 → ‖x - x₀‖ < r) → inner ℂ ψ (wv h) = 0) : ψ = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos r0)
  have sup : ∀ n : ℕ, N ≤ n → ∀ x, cr (sbs n) x ≠ 0 → ‖x‖ < r / 2 := fun n hn x hx => by
    have a : WithLp.toLp 2 x ∈ Function.support (sb n) := hx
    rw [(sb n).support_eq] at a
    have a : ‖WithLp.toLp 2 x‖ < 1 / ((n : ℝ) + 1) := by simpa [sb] using a
    have b : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := inv_mono hn
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i) (a.trans (b.trans_lt hN))
  have all : ∀ n : ℕ, N ≤ n → ∀ v, inner ℂ ψ (U v 1 (wv (sbs n))) = 0 := fun n hn v => by
    obtain ⟨g, hg⟩ : ∃ g, g = SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 x₀) (sbs n) := ⟨_, rfl⟩
    have tr : ∀ v, U v 1 (wv g) = U (v + x₀) 1 (wv (sbs n)) := fun v => by
      have := U_mul lor_one lor_one v x₀
      rw [Matrix.one_mulVec, Matrix.mul_one] at this
      rw [hg, ← U_wv]; exact congrArg (fun A : OneP →L[ℂ] OneP => A (wv (sbs n))) this
    have k := trans_everywhere g ψ (by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) (half_pos r0)] with v hv
      rw [tr, U_wv]
      refine h _ fun x hx => ?_
      have e : cr (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 (v + x₀)) (sbs n)) x = cr (sbs n) (x - (v + x₀)) := by
        simp only [cr, SchwartzMap.compSubConstCLM_apply, WithLp.toLp_sub]
      rw [e] at hx
      have a := sup n hn _ hx
      have b : ‖v‖ < r / 2 := by simpa using hv
      calc ‖x - x₀‖ = ‖(x - (v + x₀)) + v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < r := by linarith) (v - x₀)
    rwa [tr, sub_add_cancel] at k
  have z : ∀ n : {n : ℕ // N ≤ n}, ∀ᵐ p : P, conj (wf (sbs n) p) * ψ p = 0 := fun n => by
    have I : Integrable (fun p => conj (wf (sbs n) p) * ψ p) cone := ((Lp.memLp ψ).integrable_mul (wf_mem (sbs n)).star).congr (ae_of_all _ fun p => mul_comm _ _)
    refine re_inj I fun v => ?_
    have k : inner ℂ (U (-v) 1 (wv (sbs n))) ψ = 0 := by rw [← inner_conj_symm, all n n.2 (-v), map_zero]
    have e : inner ℂ (U (-v) 1 (wv (sbs n))) ψ = (c0 : ℂ) * ∫ p, conj (wf (sbs n) p) * ψ p * ph v p ∂cone := by
      rw [ip_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [lor_one' (-v) (wv (sbs n)), wv_ae (sbs n)] with p h1 h2
      rw [h1, h2, map_mul, map_mul, Complex.conj_ofReal, ph_conj, neg_neg]; ring
    rw [e] at k
    rw [(mul_eq_zero.1 k).resolve_left (by exact_mod_cast c0_pos.ne')]; rfl
  refine Lp.ext ?_
  have a1 : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [ae_all_iff.2 z] with p hp
    obtain ⟨n, nN, hn⟩ := sbs_ne' N p
    exact (mul_eq_zero.1 (hp ⟨n, nN⟩)).resolve_left ((map_ne_zero _).2 hn)
  have a2 : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le a1
  filter_upwards [a2, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := cone)] with p h1 h2
  rw [h1, h2]; rfl

end RealTime.Kms
