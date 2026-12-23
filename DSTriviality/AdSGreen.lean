module

public import DSTriviality.StatementAdS3
public import DSTriviality.BridgeAdS
public import DSTriviality.BridgeCrit

/-!
# The covariances of the free fields with `M² = -2` in anti-de Sitter space

`greens`: the statement `Greens` of `StatementAdS3.lean`.  For the uniqueness, `sinh² · G` is a combination of `cosh` and `1` for every solution `G` of the equation (`solve`).
`fc_image`: for `F = z⁻³ f` and `H = z⁻³ h` the massless free covariance on `ℝ⁴` satisfies `C(F, H) ± C(F, H∘θ) = covH green1/2 f h`, and `C(F, H) = covH ½(green1 + green2) f h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal CompactlySupported
open DSTriviality DSTriviality.Flat

namespace FlatTriviality

/-! ### The two functions -/

lemma sinh_eq (d : ℝ) : Real.cosh d ^ 2 - 1 = Real.sinh d ^ 2 := by rw [Real.cosh_sq]; ring

lemma sinh_div : Tendsto (fun d : ℝ => Real.sinh d / d) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_sinh 0)).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => (show (0 : ℝ) < x from hx).ne'))
  rw [Real.cosh_zero] at h
  refine h.congr fun d => ?_
  rw [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul]; ring

lemma sq_sinh : Tendsto (fun d : ℝ => d ^ 2 / Real.sinh d ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have := (sinh_div.pow 2).inv₀ (by norm_num)
  rw [one_pow, inv_one] at this
  refine this.congr fun d => ?_
  rw [div_pow, inv_div]

lemma hyp (d : ℝ) : Real.cosh d = (1 + Real.exp (-d) ^ 2) / (2 * Real.exp (-d)) ∧ Real.sinh d = (1 - Real.exp (-d) ^ 2) / (2 * Real.exp (-d)) := by
  have p := Real.exp_pos (-d)
  have e : Real.exp d = (Real.exp (-d))⁻¹ := by rw [Real.exp_neg, inv_inv]
  constructor
  · rw [Real.cosh_eq, e]; field_simp
  · rw [Real.sinh_eq, e]; field_simp

/-- The decay of `green1`: no part that falls off like `exp(-2d)`. -/
lemma fall1 : ∃ c : ℝ, 0 < c ∧ Tendsto (fun d => Real.exp (1 * d) * green1 (Real.cosh d)) atTop (𝓝 c) ∧
    Tendsto (fun d => Real.exp ((3 - 1) * d) * (green1 (Real.cosh d) - c * Real.exp (-(1 * d)))) atTop (𝓝 0) := by
  have pi0 := Real.pi_pos
  have z : Tendsto (fun d : ℝ => Real.exp (-d)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have lim : ∀ F : ℝ → ℝ, ContinuousAt F 0 → Tendsto (fun d : ℝ => F (Real.exp (-d))) atTop (𝓝 (F 0)) := fun F h => h.tendsto.comp z
  refine ⟨1 / (2 * Real.pi ^ 2), by positivity, ?_, ?_⟩
  · have := lim (fun x => (4 * Real.pi ^ 2)⁻¹ * (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2)) (by fun_prop (disch := norm_num))
    rw [show (4 * Real.pi ^ 2)⁻¹ * (2 * (1 + (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2) ^ 2) = 1 / (2 * Real.pi ^ 2) by field_simp; norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    obtain ⟨c, s⟩ := hyp d
    have p := Real.exp_pos (-d)
    have q : Real.exp (-d) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have e : Real.exp (1 * d) = (Real.exp (-d))⁻¹ := by rw [one_mul, Real.exp_neg, inv_inv]
    unfold green1
    rw [sinh_eq, c, s, e]
    generalize Real.exp (-d) = x at *
    have : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
  · have := lim (fun x => (4 * Real.pi ^ 2)⁻¹ * (2 * x * (3 - x ^ 2) / (1 - x ^ 2) ^ 2)) (by fun_prop (disch := norm_num))
    rw [show (4 * Real.pi ^ 2)⁻¹ * (2 * (0 : ℝ) * (3 - (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2) ^ 2) = 0 by simp] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    obtain ⟨c, s⟩ := hyp d
    have p := Real.exp_pos (-d)
    have q : Real.exp (-d) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have e : Real.exp ((3 - 1) * d) = (Real.exp (-d) ^ 2)⁻¹ := by rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    unfold green1
    rw [sinh_eq, c, s, e, one_mul]
    generalize Real.exp (-d) = x at *
    have : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring

/-- The decay of `green2`: no part that falls off like `exp(-d)`. -/
lemma fall2 : ∃ c : ℝ, 0 < c ∧ Tendsto (fun d => Real.exp (2 * d) * green2 (Real.cosh d)) atTop (𝓝 c) ∧
    Tendsto (fun d => Real.exp ((3 - 2) * d) * (green2 (Real.cosh d) - c * Real.exp (-(2 * d)))) atTop (𝓝 0) := by
  have pi0 := Real.pi_pos
  have z : Tendsto (fun d : ℝ => Real.exp (-d)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have lim : ∀ F : ℝ → ℝ, ContinuousAt F 0 → Tendsto (fun d : ℝ => F (Real.exp (-d))) atTop (𝓝 (F 0)) := fun F h => h.tendsto.comp z
  refine ⟨1 / Real.pi ^ 2, by positivity, ?_, ?_⟩
  · have := lim (fun x => (4 * Real.pi ^ 2)⁻¹ * (4 / (1 - x ^ 2) ^ 2)) (by fun_prop (disch := norm_num))
    rw [show (4 * Real.pi ^ 2)⁻¹ * (4 / (1 - (0 : ℝ) ^ 2) ^ 2) = 1 / Real.pi ^ 2 by field_simp; norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    obtain ⟨c, s⟩ := hyp d
    have p := Real.exp_pos (-d)
    have q : Real.exp (-d) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have e : Real.exp (2 * d) = (Real.exp (-d) ^ 2)⁻¹ := by rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    unfold green2
    rw [sinh_eq, s, e]
    generalize Real.exp (-d) = x at *
    have : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
    norm_num
  · have := lim (fun x => (4 * Real.pi ^ 2)⁻¹ * (4 * x ^ 3 * (2 - x ^ 2) / (1 - x ^ 2) ^ 2)) (by fun_prop (disch := norm_num))
    rw [show (4 * Real.pi ^ 2)⁻¹ * (4 * (0 : ℝ) ^ 3 * (2 - (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2) ^ 2) = 0 by simp] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    obtain ⟨c, s⟩ := hyp d
    have p := Real.exp_pos (-d)
    have q : Real.exp (-d) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have e : Real.exp ((3 - 2) * d) = (Real.exp (-d))⁻¹ := by rw [Real.exp_neg, inv_inv]; congr 1; ring
    have e' : Real.exp (-(2 * d)) = Real.exp (-d) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    unfold green2
    rw [sinh_eq, s, e, e']
    generalize Real.exp (-d) = x at *
    have : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring

lemma is_green1 : IsGreen 1 green1 := by
  have pi0 := Real.pi_pos
  have e : ∀ r, green1 (Real.cosh r) = (4 * Real.pi ^ 2)⁻¹ * (Real.cosh r / Real.sinh r ^ 2) := fun r => by unfold green1; rw [sinh_eq, div_mul_eq_div_div_swap, div_eq_inv_mul]
  simp only [IsGreen, e]
  refine ⟨⟨fun r => (4 * Real.pi ^ 2)⁻¹ * ((Real.sinh r * Real.sinh r ^ 2 - Real.cosh r * (2 * Real.sinh r * Real.cosh r)) / (Real.sinh r ^ 2) ^ 2),
    fun r => (4 * Real.pi ^ 2)⁻¹ * ((Real.sinh r ^ 4 * Real.cosh r + 6 * Real.cosh r * (Real.sinh r ^ 2)) / Real.sinh r ^ 6), fun d hd => ?_⟩, ?_, ?_⟩
  · have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
    have hs := Real.hasDerivAt_sinh d
    have hc := Real.hasDerivAt_cosh d
    have cs := Real.cosh_sq d
    refine ⟨?_, ?_, ?_⟩
    · have := (hc.div (hs.pow 2) (pow_pos s0 2).ne').const_mul (4 * Real.pi ^ 2)⁻¹
      refine this.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring_nf
    · have a := ((hs.mul (hs.pow 2)).sub (hc.mul ((hs.const_mul 2).mul hc))).div ((hs.pow 2).pow 2) (pow_pos (pow_pos s0 2) 2).ne'
      refine (a.const_mul (4 * Real.pi ^ 2)⁻¹).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      congr 1
      rw [div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      generalize Real.sinh d = s at *
      generalize Real.cosh d = c at *
      have c3 : c ^ 3 = c * (s ^ 2 + 1) := by rw [pow_succ, cs]; ring
      ring_nf
      simp only [c3]
      ring
    · beta_reduce
      generalize Real.sinh d = s at *
      generalize Real.cosh d = c at *
      have c3 : c ^ 3 = c * (s ^ 2 + 1) := by rw [pow_succ, cs]; ring
      field_simp
      ring_nf
      simp only [c3]
      ring
  · have c1 : Tendsto (fun d : ℝ => Real.cosh d) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); rwa [Real.cosh_zero] at this
    have := (c1.mul sq_sinh).const_mul (4 * Real.pi ^ 2)⁻¹
    rw [mul_one, mul_one] at this
    rw [one_div]
    exact this.congr fun d => by ring
  · simpa only [e] using fall1

lemma is_green2 : IsGreen 2 green2 := by
  have pi0 := Real.pi_pos
  have e : ∀ r, green2 (Real.cosh r) = (4 * Real.pi ^ 2)⁻¹ * (Real.sinh r ^ 2)⁻¹ := fun r => by unfold green2; rw [sinh_eq, one_div, mul_inv]
  simp only [IsGreen, e]
  refine ⟨⟨fun r => (4 * Real.pi ^ 2)⁻¹ * (-(2 * Real.sinh r * Real.cosh r) / (Real.sinh r ^ 2) ^ 2),
    fun r => (4 * Real.pi ^ 2)⁻¹ * ((4 * Real.sinh r ^ 2 + 6) / Real.sinh r ^ 4), fun d hd => ?_⟩, ?_, ?_⟩
  · have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
    have hs := Real.hasDerivAt_sinh d
    have hc := Real.hasDerivAt_cosh d
    have cs := Real.cosh_sq d
    refine ⟨?_, ?_, ?_⟩
    · have := ((hs.pow 2).inv (pow_pos s0 2).ne').const_mul (4 * Real.pi ^ 2)⁻¹
      refine this.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring_nf
    · have a := (((hs.const_mul 2).mul hc).neg).div ((hs.pow 2).pow 2) (pow_pos (pow_pos s0 2) 2).ne'
      refine (a.const_mul (4 * Real.pi ^ 2)⁻¹).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
      congr 1
      rw [div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      generalize Real.sinh d = s at *
      generalize Real.cosh d = c at *
      ring_nf
      simp only [cs]
      ring
    · beta_reduce
      generalize Real.sinh d = s at *
      generalize Real.cosh d = c at *
      field_simp
      ring_nf
      simp only [cs]
      ring
  · have := sq_sinh.const_mul (4 * Real.pi ^ 2)⁻¹
    rw [mul_one] at this
    rw [one_div]
    exact this.congr fun d => by ring
  · simpa only [e] using fall2

/-! ### Uniqueness -/

lemma const_on {f : ℝ → ℝ} (h : ∀ d, 0 < d → HasDerivAt f 0 d) : ∃ A, ∀ d, 0 < d → f d = A :=
  ⟨f 1, fun _ hd => IsOpen.is_const_of_deriv_eq_zero (isOpen_Ioi (a := (0 : ℝ))) isPreconnected_Ioi (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) (Set.mem_Ioi.2 hd) (Set.mem_Ioi.2 one_pos)⟩

/-- The solutions of the equation with `M² = -2` are the combinations of `green1` and `green2`. -/
lemma solve {u u' u'' : ℝ → ℝ} (H : ∀ d, 0 < d → HasDerivAt u (u' d) d ∧ HasDerivAt u' (u'' d) d ∧ u'' d + 3 * (Real.cosh d / Real.sinh d) * u' d = -2 * u d) :
    ∃ A B : ℝ, ∀ d, 0 < d → u d = A * green1 (Real.cosh d) + B * green2 (Real.cosh d) := by
  have pi0 := Real.pi_pos
  obtain ⟨A, hA⟩ := const_on (f := fun d => u' d * Real.sinh d + 2 * u d * Real.cosh d) fun d hd => by
    obtain ⟨h1, h2, h3⟩ := H d hd
    have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
    refine ((h2.mul (Real.hasDerivAt_sinh d)).add ((h1.const_mul 2).mul (Real.hasDerivAt_cosh d))).congr_deriv ?_
    have e : u'' d = -2 * u d - 3 * (Real.cosh d / Real.sinh d) * u' d := by linarith
    rw [e]; field_simp; ring
  obtain ⟨B, hB⟩ := const_on (f := fun d => u d * Real.sinh d ^ 2 - A * Real.cosh d) fun d hd => by
    obtain ⟨h1, -, -⟩ := H d hd
    refine ((h1.mul ((Real.hasDerivAt_sinh d).pow 2)).sub ((Real.hasDerivAt_cosh d).const_mul A)).congr_deriv ?_
    rw [← hA d hd]; simp only [Pi.pow_apply]; push_cast; ring
  refine ⟨4 * Real.pi ^ 2 * A, 4 * Real.pi ^ 2 * B, fun d hd => ?_⟩
  have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
  have := hB d hd
  unfold green1 green2
  rw [sinh_eq]
  field_simp
  linarith

/-- The short-distance condition fixes the sum of the two coefficients. -/
lemma sum_one {u : ℝ → ℝ} {A B : ℝ} (h : ∀ d, 0 < d → u d = A * green1 (Real.cosh d) + B * green2 (Real.cosh d)) (l : Tendsto (fun d => d ^ 2 * u d) (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi ^ 2)))) : A + B = 1 := by
  have pi0 := Real.pi_pos
  have t := (is_green1.2.1.const_mul A).add (is_green2.2.1.const_mul B)
  have := tendsto_nhds_unique (l.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => by rw [h d hd]; ring)) t
  field_simp at this
  linarith

lemma exp_two (d : ℝ) : Real.exp (-d) * Real.exp (2 * d) = Real.exp (1 * d) := by rw [← Real.exp_add]; congr 1; ring

lemma uniq1 {g : ℝ → ℝ} (h : IsGreen 1 g) (d : ℝ) (hd : 0 < d) : g (Real.cosh d) = green1 (Real.cosh d) := by
  obtain ⟨⟨G', G'', H⟩, h2, c, -, h3, h4⟩ := h
  obtain ⟨A, B, s⟩ := solve fun d hd => (H d hd).imp_right fun k => ⟨k.1, by rw [k.2]; norm_num⟩
  have ab := sum_one s h2
  obtain ⟨a, -, k1, k2⟩ := fall1
  obtain ⟨b, b0, m1, -⟩ := fall2
  have z : Tendsto (fun d : ℝ => Real.exp (-d)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have ca : c = A * a := by
    have := (k1.const_mul A).add ((z.mul m1).const_mul B)
    rw [zero_mul, mul_zero, add_zero] at this
    refine tendsto_nhds_unique h3 (this.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [s d hd]
    linear_combination (B * green2 (Real.cosh d)) * exp_two d
  have Bb : B * b = 0 := by
    have := (k2.const_mul A).add (m1.const_mul B)
    rw [mul_zero, zero_add] at this
    refine tendsto_nhds_unique (this.congr' ?_) h4
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [s d hd, ca, show ((3 : ℝ) - 1) * d = 2 * d by ring]; ring
  have B0 : B = 0 := (mul_eq_zero.1 Bb).resolve_right b0.ne'
  rw [s d hd, B0, show A = 1 by linarith]; ring

lemma uniq2 {g : ℝ → ℝ} (h : IsGreen 2 g) (d : ℝ) (hd : 0 < d) : g (Real.cosh d) = green2 (Real.cosh d) := by
  obtain ⟨⟨G', G'', H⟩, h2, c, -, h3, -⟩ := h
  obtain ⟨A, B, s⟩ := solve fun d hd => (H d hd).imp_right fun k => ⟨k.1, by rw [k.2]; norm_num⟩
  have ab := sum_one s h2
  obtain ⟨a, a0, k1, -⟩ := fall1
  obtain ⟨b, -, m1, -⟩ := fall2
  have z : Tendsto (fun d : ℝ => Real.exp (-d)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have Aa : A * a = 0 := by
    have := (z.mul h3).sub ((z.mul m1).const_mul B)
    rw [zero_mul, zero_mul, mul_zero, sub_zero] at this
    refine tendsto_nhds_unique (k1.const_mul A) (this.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [s d hd]
    linear_combination (A * green1 (Real.cosh d)) * exp_two d
  have A0 : A = 0 := (mul_eq_zero.1 Aa).resolve_right a0.ne'
  rw [s d hd, A0, show B = 1 by linarith]; ring

/-! ### The method of images -/

/-- `z⁻³ f` as a test function on `ℝ⁴`. -/
noncomputable def WW {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : Test := ⟨⟨ww f, ww_cont hf⟩, ww_supp hf⟩

/-- The reflection of `ℝ⁴`. -/
def th : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := cubeSym 1 (Function.update 1 3 (-1))

lemma th_app (y : Fin 4 → ℝ) (i : Fin 4) : th y i = if i = 3 then -y 3 else y i := by
  change ((Function.update (1 : Fin 4 → ℤˣ) 3 (-1) i : ℤ) : ℝ) * y i = _
  by_cases h : i = 3
  · subst h; simp
  · simp [h]

lemma th_th' (y : Fin 4 → ℝ) : th (th y) = y := by
  ext i; rw [th_app]
  split_ifs with h
  · subst h; rw [th_app, ite_eq_left rfl, neg_neg]
  · rw [th_app, ite_eq_right h]

lemma th_vol : MeasurePreserving th (volume : Measure (Fin 4 → ℝ)) volume := by
  have := volume_preserving_pi (α' := fun _ : Fin 4 => ℝ) (β' := fun _ : Fin 4 => ℝ) (f := fun i r => if i = 3 then -r else r) fun i => by
    by_cases h : i = 3
    · simp only [h, ite_true]; exact Measure.measurePreserving_neg _
    · simp only [h, ite_false]; exact MeasurePreserving.id _
  refine (congrArg (fun F => MeasurePreserving F (volume : Measure (Fin 4 → ℝ)) volume) ?_).mpr this
  ext y i; rw [th_app]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma ww_in {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {y : Fin 4 → ℝ} (h : ww f y ≠ 0) : 0 < y 3 := hf.2.2 (ww_ts f (subset_tsupport _ h))

lemma diag_null : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), z.1 ≠ z.2 := by
  rw [ae_iff]
  simp only [not_not]
  change (volume.prod volume) {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.1 = z.2} = 0
  rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
  refine ae_of_all _ fun x => ?_
  have : (Prod.mk x ⁻¹' {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.1 = z.2}) = {x} := by ext y; simp [eq_comm]
  change volume (Prod.mk x ⁻¹' {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.1 = z.2}) = 0
  rw [this]; exact measure_singleton x

/-- The kernel on `ℝ⁴` and its image, for test functions inside. -/
lemma ker_eq {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (ne : z.1 ≠ z.2) :
    ww f z.1 * ww h z.2 * invSq z = 2 * Real.pi ^ 2 * (dens green1 f h z + dens green2 f h z) ∧
    ww f z.1 * ww h z.2 * invSq (z.1, th z.2) = 2 * Real.pi ^ 2 * (dens green1 f h z - dens green2 f h z) := by
  have pi0 := Real.pi_pos
  obtain ⟨x, y⟩ := z
  dsimp only at ne ⊢
  by_cases k : ww f x = 0 ∨ ww h y = 0
  · have : f x * h y * ((x 3 ^ 4)⁻¹ * (y 3 ^ 4)⁻¹) = 0 := by
      have a : ∀ (u : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ), ww u y = 0 → u y * (y 3 ^ 4)⁻¹ = 0 := fun u y h => by
        unfold ww at h
        rcases mul_eq_zero.1 h with h | h
        · have : y 3 = 0 := by simpa using h
          simp [this]
        · simp [h]
      rcases k with k | k
      · rw [show f x * h y * ((x 3 ^ 4)⁻¹ * (y 3 ^ 4)⁻¹) = (f x * (x 3 ^ 4)⁻¹) * (h y * (y 3 ^ 4)⁻¹) by ring, a f x k, zero_mul]
      · rw [show f x * h y * ((x 3 ^ 4)⁻¹ * (y 3 ^ 4)⁻¹) = (f x * (x 3 ^ 4)⁻¹) * (h y * (y 3 ^ 4)⁻¹) by ring, a h y k, mul_zero]
    have d : ∀ g, dens g f h (x, y) = 0 := fun g => by
      unfold dens; dsimp only
      rw [show f x * h y * g (coshD x y) * ((x 3 ^ 4)⁻¹ * (y 3 ^ 4)⁻¹) = f x * h y * ((x 3 ^ 4)⁻¹ * (y 3 ^ 4)⁻¹) * g (coshD x y) by ring, this, zero_mul]
    have w : ww f x * ww h y = 0 := by rcases k with k | k <;> simp [k]
    rw [w, d, d]; simp
  · obtain ⟨k1, k2⟩ := not_or.1 k
    have x0 := ww_in hf k1
    have y0 := ww_in hh k2
    set s := ∑ i, (x i - y i) ^ 2 with hs
    have s0 : 0 < s := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have := sub_ne_zero.2 hi; positivity⟩
    have s1 : ∑ i, (x i - th y i) ^ 2 = s + 4 * x 3 * y 3 := by
      rw [hs, Fin.sum_univ_four, Fin.sum_univ_four]; simp only [th_app]
      simp only [show ((0 : Fin 4) = 3) = False from by decide, show ((1 : Fin 4) = 3) = False from by decide, show ((2 : Fin 4) = 3) = False from by decide, ite_false, ite_true]; ring
    have c : coshD x y = 1 + s / (2 * x 3 * y 3) := rfl
    have q : coshD x y ^ 2 - 1 = s * (s + 4 * x 3 * y 3) / (4 * x 3 ^ 2 * y 3 ^ 2) := by rw [c]; field_simp; ring
    unfold dens green1 green2 invSq ww
    dsimp only
    rw [s1, q, c, ← hs]
    constructor <;> field_simp <;> ring

lemma fc_image {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) :
    (Integrable (dens green1 f h) ∧ Integrable (dens green2 f h)) ∧ freeCov (WW hf) (WW hh) = covH greenHalf f h ∧
    freeCov (WW hf) ((WW hh).comp th) = (covH green1 f h - covH green2 f h) / 2 ∧ covH greenHalf f h = (covH green1 f h + covH green2 f h) / 2 := by
  have pi0 := Real.pi_pos
  have i1 := tens_int (WW hf) (WW hh)
  have i2 := tens_int (WW hf) ((WW hh).comp th)
  -- change of variables in the second point
  have mp : MeasurePreserving (Prod.map id th) (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) volume := (MeasurePreserving.id _).prod th_vol
  have em : MeasurableEmbedding (Prod.map id th : (Fin 4 → ℝ) × (Fin 4 → ℝ) → _) := ((Homeomorph.refl _).prodCongr th).measurableEmbedding
  have e2 : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), (WW hf) (Prod.map id th z).1 * ((WW hh).comp th) (Prod.map id th z).2 * invSq (Prod.map id th z) = ww f z.1 * ww h z.2 * invSq (z.1, th z.2) := fun z => by
    change ww f z.1 * ww h (th (th z.2)) * _ = _
    rw [th_th']; rfl
  have i2' : Integrable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ww f z.1 * ww h z.2 * invSq (z.1, th z.2) := by
    have := (mp.integrable_comp_emb em).2 i2
    exact this.congr (ae_of_all _ e2)
  have ae1 : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), ww f z.1 * ww h z.2 * invSq z = 2 * Real.pi ^ 2 * (dens green1 f h z + dens green2 f h z) := diag_null.mono fun z hz => (ker_eq hf hh z hz).1
  have ae2 : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), ww f z.1 * ww h z.2 * invSq (z.1, th z.2) = 2 * Real.pi ^ 2 * (dens green1 f h z - dens green2 f h z) := diag_null.mono fun z hz => (ker_eq hf hh z hz).2
  have d1 : Integrable (dens green1 f h) := by
    refine ((i1.add i2').const_mul (4 * Real.pi ^ 2)⁻¹).congr ?_
    filter_upwards [ae1, ae2] with z h1 h2
    change (4 * Real.pi ^ 2)⁻¹ * (ww f z.1 * ww h z.2 * invSq z + ww f z.1 * ww h z.2 * invSq (z.1, th z.2)) = _
    rw [h1, h2]; field_simp; ring
  have d2 : Integrable (dens green2 f h) := by
    refine ((i1.sub i2').const_mul (4 * Real.pi ^ 2)⁻¹).congr ?_
    filter_upwards [ae1, ae2] with z h1 h2
    change (4 * Real.pi ^ 2)⁻¹ * (ww f z.1 * ww h z.2 * invSq z - ww f z.1 * ww h z.2 * invSq (z.1, th z.2)) = _
    rw [h1, h2]; field_simp; ring
  have b0 := box_int_pos
  have half : covH greenHalf f h = (covH green1 f h + covH green2 f h) / 2 := by
    unfold covH
    have : dens greenHalf f h = fun z => (dens green1 f h z + dens green2 f h z) / 2 := by ext z; unfold dens greenHalf; ring
    rw [this, integral_div, integral_add d1 d2]; ring
  refine ⟨⟨d1, d2⟩, ?_, ?_, half⟩
  · rw [half]
    unfold freeCov covH unit
    have : ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), (WW hf) z.1 * (WW hh) z.2 * invSq z = 2 * Real.pi ^ 2 * ((∫ z, dens green1 f h z) + ∫ z, dens green2 f h z) := by
      rw [← integral_add d1 d2, ← integral_const_mul]; exact integral_congr_ae ae1
    rw [this]; field_simp; ring
  · unfold freeCov covH unit
    have : ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), (WW hf) z.1 * ((WW hh).comp th) z.2 * invSq z = 2 * Real.pi ^ 2 * ((∫ z, dens green1 f h z) - ∫ z, dens green2 f h z) := by
      rw [← integral_sub d1 d2, ← integral_const_mul, ← integral_congr_ae ae2, ← mp.integral_comp em]
      exact integral_congr_ae (ae_of_all _ e2)
    rw [this]; field_simp; ring

/-- **The covariances of the two free fields.** -/
theorem greens : Greens := ⟨⟨is_green1, fun _ h => uniq1 h⟩, ⟨is_green2, fun _ h => uniq2 h⟩, by unfold unit; have := Real.pi_pos; have := box_int_pos; positivity, fun _ _ hf hh => (fc_image hf hh).1⟩

end FlatTriviality
