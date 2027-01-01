import RealTime.DsMThHv4

/-!
# The ringing does not vanish

`ovC_ex`: in every static patch there is a test function whose overlaps with the modes are not zero.  `ring_ne`: then the leading terms of `particle_ring` do not tend to zero.
-/

open Set Filter Topology Complex MeasureTheory
open scoped Matrix ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

/-- A power near one. -/
lemma cpow_re_pos {b : ℝ} (b0 : 0 < b) {c : ℂ} (h : |c.im| * |Real.log b| < Real.pi / 2) : 0 < ((b : ℂ) ^ c).re := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 b0.ne'), ← ofReal_log b0.le, exp_re, re_ofReal_mul, im_ofReal_mul]
  have k : |Real.log b * c.im| < Real.pi / 2 := by rwa [abs_mul, mul_comm]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 k))

/-- A positive function against a weight with positive real part. -/
lemma int_ne {g : (Fin 4 → ℝ) → ℝ} {w : (Fin 4 → ℝ) → ℂ} (h : Tf g) (cw : ContinuousOn w (tsupport g)) (w0 : ∀ x, g x ≠ 0 → 0 < (w x).re) (g0 : ∀ x, 0 ≤ g x) (ne : ∃ x, g x ≠ 0) : ∫ x, (g x : ℂ) * w x ≠ 0 := by
  have i : Integrable fun x => (g x : ℂ) * w x := by
    have a : IntegrableOn (fun x => (g x : ℂ) * w x) (tsupport g) := ((continuous_ofReal.comp h.1.continuous).continuousOn.mul cw).integrableOn_compact h.2.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => subset_tsupport _ ?_).1 a
    exact ofReal_ne_zero.1 (left_ne_zero_of_mul hx)
  have e : (∫ x, (g x : ℂ) * w x).re = ∫ x, g x * (w x).re := by
    have := reCLM.integral_comp_comm i
    rw [show (∫ x, (g x : ℂ) * w x).re = reCLM (∫ x, (g x : ℂ) * w x) from rfl, ← this]
    exact integral_congr_ae (ae_of_all _ fun x => re_ofReal_mul _ _)
  have i' : Integrable fun x => g x * (w x).re := i.re.congr (ae_of_all _ fun x => re_ofReal_mul _ _)
  have nn : ∀ x, 0 ≤ g x * (w x).re := fun x => by
    by_cases k : g x = 0
    · simp [k]
    · exact mul_nonneg (g0 x) (w0 x k).le
  have o : IsOpen {x | g x ≠ 0} := isOpen_ne_fun h.1.continuous continuous_const
  have P : 0 < ∫ x, g x * (w x).re := (integral_pos_iff_support_of_nonneg nn i').2
    ((o.measure_pos volume ne).trans_le (measure_mono fun x hx => mul_ne_zero hx (w0 x hx).ne'))
  intro z
  rw [← e, z, Complex.zero_re] at P
  exact lt_irrefl _ P

/-- The observer `1`. -/
lemma ovC_ex1 (μ : ℝ) : ∃ f ∈ patch 1, ∀ ν : ℂ, |ν.im| ≤ μ → overlapC 1 (3 / 2 - ν) 1 f ≠ 0 ∧ overlapC 1 (3 / 2 - ν) (-1) f ≠ 0 := by
  have pi0 := Real.pi_pos
  set E : Fin 5 → ℝ := fun i => if i = 4 then 1 else 0 with hE
  set s : Set (Fin 5 → ℝ) := {X | |X 0| < X 4} ∩ ({X | |μ| * |Real.log (X 4 + 1 * X 0)| < Real.pi / 2} ∩ {X | |μ| * |Real.log (X 4 + -1 * X 0)| < Real.pi / 2}) with hs
  have e0 : E 0 = 0 := by simp [hE]
  have e4 : E 4 = 1 := by simp [hE]
  have n : ∀ σ : ℝ, {X : Fin 5 → ℝ | |μ| * |Real.log (X 4 + σ * X 0)| < Real.pi / 2} ∈ 𝓝 E := fun σ => by
    have b : E 4 + σ * E 0 = 1 := by rw [e0, e4]; ring
    have c : ContinuousAt (fun X : Fin 5 → ℝ => |μ| * |Real.log (X 4 + σ * X 0)|) E :=
      continuousAt_const.mul ((ContinuousAt.log (by fun_prop : Continuous fun X : Fin 5 → ℝ => X 4 + σ * X 0).continuousAt (by rw [b]; exact one_ne_zero)).abs)
    exact c.eventually (gt_mem_nhds (by beta_reduce; rw [b, Real.log_one, abs_zero, mul_zero]; positivity))
  have n0 : {X : Fin 5 → ℝ | |X 0| < X 4} ∈ 𝓝 E := (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by rw [mem_ofPred_eq, e0, e4, abs_zero]; exact one_pos)
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (inter_mem n0 (inter_mem (n 1) (n (-1))))
  have T : f ∈ TestFn := ⟨f3, f2⟩
  have S : ∀ X ∈ tsupport f, |X 0| < X 4 := fun X hX => (f1 hX).1
  have c : InCh .dS f := ⟨T, fun X hX => by
    have := (abs_lt.1 (S X hX)).1
    change X 0 + X 4 ≠ 0
    linarith⟩
  have ic := patch_chart c S
  obtain ⟨t, x0⟩ := gch_tf c
  have ptE : Pt .dS E := by simp [Pt, form, hE, Space.sgn]
  have g0 : ∀ x, 0 ≤ gch f x := fun x => by rw [gch_val]; exact mul_nonneg (by positivity) (f4 (mem_range_self _)).1
  have g1 : ∃ x, gch f x ≠ 0 := by
    have u : rlc .dS E ≠ 0 := by change E 0 + E 4 ≠ 0; rw [e0, e4]; norm_num
    refine ⟨rch .dS E, ?_⟩
    have q : rel .dS (rch .dS E) ≠ 0 := fun h => by
      have := rlc_rhc .dS (rch .dS E)
      rw [rhc_rch ptE u, h, inv_zero] at this; exact u this
    rw [gch_val, rhc_rch ptE u, f5]
    positivity
  have m0 : ∀ x ∈ tsupport (gch f), 0 < -x 0 := fun x hx => ic.neg hx
  have sup : ∀ x, gch f x ≠ 0 → rhc .dS x ∈ tsupport f := fun x hx => by
    rw [gch_val] at hx; exact subset_tsupport _ (right_ne_zero_of_mul hx)
  refine ⟨⟨f, T⟩, fun X hX _ => ⟨X, by rw [Matrix.one_mulVec], S X hX⟩, fun ν hν => ?_⟩
  have im : |(3 / 2 - ν : ℂ).im| ≤ |μ| := by
    have : (3 / 2 - ν : ℂ).im = -ν.im := by rw [sub_im, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_im, zero_sub]
    rw [this, abs_neg]; exact hν.trans (le_abs_self μ)
  have h1 : ∀ x ∈ tsupport (gch f), 0 < -x 0 := m0
  have h2 : ∀ x ∈ tsupport (gch f), 0 < qr x / -x 0 := fun x hx => qr_div_pos ic hx
  obtain ⟨a, b⟩ := ov_chartC (3 / 2 - ν) (f := ⟨f, T⟩) (f' := ⟨f, T⟩) (fun X _ => rfl) ic
  rw [a, b]
  constructor
  · refine int_ne t (ContinuousOn.cpow_const (by fun_prop) fun x hx => ofReal_mem_slitPlane.2 (h1 x hx)) (fun x hx => ?_) g0 g1
    have p := h1 x (subset_tsupport _ hx)
    refine cpow_re_pos p (lt_of_le_of_lt (mul_le_mul_of_nonneg_right im (abs_nonneg _)) ?_)
    have l := (f1 (sup x hx)).2.1
    have n := (neg_pos.1 p).ne
    have e : (rhc .dS x) 4 + 1 * (rhc .dS x) 0 = (-x 0)⁻¹ := by simp only [rhc, Matrix.cons_val]; field_simp; ring
    rwa [mem_ofPred_eq, e, Real.log_inv, abs_neg] at l
  · refine int_ne t (ContinuousOn.cpow_const ?_ fun x hx => ofReal_mem_slitPlane.2 (h2 x hx)) (fun x hx => ?_) g0 g1
    · refine continuous_ofReal.comp_continuousOn ?_
      unfold qr
      exact (by fun_prop : Continuous fun x : Fin 4 → ℝ => x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2).continuousOn.div₀ (by fun_prop : Continuous fun x : Fin 4 → ℝ => -x 0).continuousOn fun x hx => (h1 x hx).ne'
    · have p := h2 x (subset_tsupport _ hx)
      have im' : |(-(3 / 2 - ν) : ℂ).im| ≤ |μ| := by rw [neg_im, abs_neg]; exact im
      refine cpow_re_pos p (lt_of_le_of_lt (mul_le_mul_of_nonneg_right im' (abs_nonneg _)) ?_)
      have l := (f1 (sup x hx)).2.2
      have n := (neg_pos.1 (h1 x (subset_tsupport _ hx))).ne
      have e : (rhc .dS x) 4 + -1 * (rhc .dS x) 0 = qr x / -x 0 := by simp only [rhc, qr, Matrix.cons_val]; field_simp; ring
      rwa [mem_ofPred_eq, e] at l

/-- **There are test functions with overlaps that are not zero**, in the static patch of every observer. -/
theorem ovC_ex {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (μ : ℝ) : ∃ f ∈ patch Λ, ∀ ν : ℂ, |ν.im| ≤ μ → overlapC Λ (3 / 2 - ν) 1 f ≠ 0 ∧ overlapC Λ (3 / 2 - ν) (-1) f ≠ 0 := by
  obtain ⟨f, f1, H⟩ := ovC_ex1 μ
  obtain ⟨m, a, b⟩ := inv_isom l
  obtain ⟨t1, t2⟩ := test_comp Λ⁻¹ b a f.2
  have c : Carried .dS Λ f ⟨_, t1⟩ := fun X _ => by
    change f.1 (Λ⁻¹ *ᵥ (Λ *ᵥ X)) = f.1 X
    rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
  refine ⟨⟨_, t1⟩, fun X hX hp => ?_, fun ν hν => ?_⟩
  · obtain ⟨Y, e, h⟩ := f1 _ (t2 X hX) (isom_pt m hp)
    rw [Matrix.one_mulVec] at e
    exact ⟨Y, by rw [← e, Matrix.mulVec_mulVec, a, Matrix.one_mulVec], h⟩
  · rw [ov_pullC l _ _ c, ov_pullC l _ _ c]; exact H ν hν

/-- Two oscillations do not cancel. -/
lemma osc_zero {μ : ℝ} (m0 : 0 < μ) {a b : ℂ} (h : Tendsto (fun s : ℝ => cexp (I * μ * s) * a + cexp (-(I * μ) * s) * b) atTop (𝓝 0)) : a = 0 ∧ b = 0 := by
  have mc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 m0.ne'
  have h' := h.comp (tendsto_atTop_add_const_right atTop (Real.pi / (2 * μ)) tendsto_id)
  have e1 : ∀ s : ℝ, cexp (I * μ * ((s + Real.pi / (2 * μ) : ℝ) : ℂ)) = I * cexp (I * μ * s) := fun s => by
    rw [show I * μ * ((s + Real.pi / (2 * μ) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * I + I * μ * s by push_cast; field_simp; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have e2 : ∀ s : ℝ, cexp (-(I * μ) * ((s + Real.pi / (2 * μ) : ℝ) : ℂ)) = -I * cexp (-(I * μ) * s) := fun s => by
    rw [show -(I * μ) * ((s + Real.pi / (2 * μ) : ℝ) : ℂ) = (-Real.pi / 2 : ℂ) * I + -(I * μ) * s by push_cast; field_simp; ring, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
  have sq := I_mul_I
  have n1 : ∀ s : ℝ, ‖cexp (I * μ * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal]; simp
  have n2 : ∀ s : ℝ, ‖cexp (-(I * μ) * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal]; simp
  have A := (h.sub (h'.const_mul I)).norm
  have B := (h.add (h'.const_mul I)).norm
  constructor
  · have : Tendsto (fun _ : ℝ => ‖2 * a‖) atTop (𝓝 ‖(0 : ℂ) - I * 0‖) := A.congr fun s => by
      simp only [Function.comp, id]
      rw [e1, e2, show cexp (I * μ * s) * a + cexp (-(I * μ) * s) * b - I * (I * cexp (I * μ * s) * a + -I * cexp (-(I * μ) * s) * b) = cexp (I * μ * s) * (2 * a) by linear_combination (-(cexp (I * μ * s) * a) + cexp (-(I * μ) * s) * b) * sq,
        norm_mul, n1, one_mul]
    have := tendsto_nhds_unique tendsto_const_nhds this
    simpa using this
  · have : Tendsto (fun _ : ℝ => ‖2 * b‖) atTop (𝓝 ‖(0 : ℂ) + I * 0‖) := B.congr fun s => by
      simp only [Function.comp, id]
      rw [e1, e2, show cexp (I * μ * s) * a + cexp (-(I * μ) * s) * b + I * (I * cexp (I * μ * s) * a + -I * cexp (-(I * μ) * s) * b) = cexp (-(I * μ) * s) * (2 * b) by linear_combination (cexp (I * μ * s) * a - cexp (-(I * μ) * s) * b) * sq,
        norm_mul, n2, one_mul]
    have := tendsto_nhds_unique tendsto_const_nhds this
    simpa using this

lemma CH_ne {ν : ℂ} (hν : ν.re = 0) (n0 : ν ≠ 0) : CH ν ≠ 0 := by
  have pi0 := Real.pi_pos
  refine div_ne_zero (mul_ne_zero (Gamma_ne_zero fun n h => ?_) (Gamma_ne_zero_of_re_pos ?_)) (ofReal_ne_zero.2 (by positivity))
  · rw [h, neg_re, natCast_re, neg_eq_zero] at hν
    rw [h] at n0
    have : n = 0 := by exact_mod_cast hν
    simp [this] at n0
  · rw [sub_re, hν, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]; norm_num

end RealTime.DsM.Th
