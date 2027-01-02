import RealTime.LatWConc2
import RealTime.LatOne

/-!
# The field at the sharp time zero in the free theory on anti-de Sitter space

`sharp_ip`: the one-particle vector of the field at Poincaré time zero, smeared with `h` over space, is given by the two-point function at the real points of anti-de Sitter space with `x₀ = 0`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix ENNReal
open FlatTriviality

namespace RealTime.Lat

open RealTime.AdsT (HTest PosT HalfCov slide tvec hvec trefl)
open DSTriviality.Mink (hp quart)

/-- The real point of anti-de Sitter space with the Poincaré coordinates `(0, y₀, y₁, y₂)`, at time zero. -/
noncomputable def pt0 (y : Fin 3 → ℝ) : Fin 5 → ℝ := ![0, y 0 / y 2, y 1 / y 2, (1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) / (2 * y 2), (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) / (2 * y 2)]

lemma pt0_pt {y : Fin 3 → ℝ} (h : 0 < y 2) : Pt .adS (pt0 y) := by
  unfold Pt form pt0
  simp only [Matrix.cons_val, Space.sgn]
  field_simp; ring

lemma hpc_zero (y : Fin 3 → ℝ) : hpc (Fin.cons 0 y) 0 = real (pt0 y) := by
  ext i; fin_cases i <;> simp [hpc, pt0, real]
  all_goals rfl

/-- The point with the coordinates `(i t, y₀, y₁, y₂)`, where `t` is cut off at zero. -/
noncomputable def hz (x : ℝ × (Fin 3 → ℝ)) : Fin 5 → ℂ := hpc (Fin.cons 0 x.2) (max x.1 0 : ℝ)

lemma hz_sq {V : Fin 5 → ℂ} (hV : Tube .adS V) {x : ℝ × (Fin 3 → ℝ)} (h : 0 < x.2 2) : formC .adS (hz x) (bar V) ^ 2 ≠ 1 := by
  have h3 : 0 < (Fin.cons 0 x.2 : Fin 4 → ℝ) 3 := h
  rcases (le_max_right x.1 0).eq_or_lt with h0 | h0
  · unfold hz
    rw [← h0, Complex.ofReal_zero, hpc_zero]
    intro k
    have a := DSTriviality.Mink.wrr_ne hV (pt0_pt h)
    have b := DSTriviality.Mink.wrr_ne hV (DSTriviality.Mink.isom_pt DSTriviality.Mink.neg_isom (pt0_pt h))
    rw [DSTriviality.Mink.neg_vec] at b
    have f : formC .adS (DSTriviality.Mink.cx (-pt0 x.2)) (DSTriviality.Mink.cj V) = -formC .adS (real (pt0 x.2)) (bar V) := by
      simp only [formC, DSTriviality.Mink.cj, bar, DSTriviality.Mink.cx, real, Pi.neg_apply, Complex.ofReal_neg]; ring
    rw [f] at b
    simp only [Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at a b
    exact mul_ne_zero a b (by change (-1 - formC .adS (real (pt0 x.2)) (bar V)) * _ = 0; linear_combination -k)
  · exact ker_sq hV (hpc_tube h3 (by simpa using h0))

lemma hz_form (V : Fin 5 → ℂ) : ContinuousOn (fun x : ℝ × (Fin 3 → ℝ) => formC .adS (hz x) (bar V)) {x | 0 < x.2 2} := by
  have e : (fun x : ℝ × (Fin 3 → ℝ) => formC .adS (hz x) (bar V)) = fun x => -(Complex.I * ((max x.1 0 : ℝ) / x.2 2) * bar V 0) + x.2 0 / x.2 2 * bar V 1 + x.2 1 / x.2 2 * bar V 2
      + (1 - (((max x.1 0 : ℝ) : ℂ) ^ 2 + x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2)) / (2 * x.2 2) * bar V 3 + (Space.adS.sgn : ℂ) * ((1 + (((max x.1 0 : ℝ) : ℂ) ^ 2 + x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2)) / (2 * x.2 2) * bar V 4) := rfl
  rw [e]
  intro x hx
  have hx' : (x.2 2 : ℂ) ≠ 0 := by exact_mod_cast (hx : 0 < x.2 2).ne'
  have hx2 : (2 * x.2 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hx'
  have c : ∀ i : Fin 3, ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => (x.2 i : ℂ)) x := fun i => by fun_prop
  have m : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => ((max x.1 0 : ℝ) : ℂ)) x := by fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := assumption)

/-- The integrand on the half-line of times times space. -/
noncomputable def Psi (W : ℂ → ℂ) (V : Fin 5 → ℂ) (h : SpaceTest) (t : ℝ) (y : Fin 3 → ℝ) : ℂ := (h.1 y : ℂ) * (((y 2 ^ 4)⁻¹ : ℝ) * W (formC .adS (hz (t, y)) (bar V)))

section part
variable {W : ℂ → ℂ} {Δ : ℤ} {g : ℝ → ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : ((Fin 4 → ℝ) → ℝ) → K}
  (KG : KleinGordon .adS W) (P : Particle .adS W Δ (halfE g) k w U q)

include KG in
lemma psi_cont {V : Fin 5 → ℂ} (hV : Tube .adS V) (h : SpaceTest) : Continuous (Function.uncurry (Psi W V h)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.2 ∈ tsupport h.1
  · have x2 : 0 < x.2 2 := h.2 hx
    have o : IsOpen {x : ℝ × (Fin 3 → ℝ) | 0 < x.2 2} := isOpen_lt continuous_const (by fun_prop)
    have a : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => W (formC .adS (hz x) (bar V))) x :=
      ContinuousAt.comp (f := fun x : ℝ × (Fin 3 → ℝ) => formC .adS (hz x) (bar V)) (W_diff KG (hz_sq hV x2)).continuousAt ((hz_form V).continuousAt (o.mem_nhds x2))
    have b : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => (((x.2 2 ^ 4)⁻¹ : ℝ) : ℂ)) x := by
      have c4 : Continuous fun x : ℝ × (Fin 3 → ℝ) => x.2 2 := by fun_prop
      have : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => (x.2 2 ^ 4)⁻¹) x := (c4.pow 4).continuousAt.inv₀ (pow_ne_zero 4 x2.ne')
      exact Complex.continuous_ofReal.continuousAt.comp this
    have c : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) => (h.1 x.2 : ℂ)) x := by have := h.1.continuous; fun_prop
    exact c.mul (b.mul a)
  · have : Function.uncurry (Psi W V h) =ᶠ[𝓝 x] fun _ => 0 := by
      have o : IsOpen {x : ℝ × (Fin 3 → ℝ) | x.2 ∉ tsupport h.1} := (isClosed_tsupport h.1).isOpen_compl.preimage continuous_snd
      filter_upwards [o.mem_nhds hx] with z hz
      change (h.1 z.2 : ℂ) * _ = 0
      rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
    exact continuousAt_const.congr this.symm

include KG in
/-- The integral over space is continuous in the time. -/
lemma psi_int {V : Fin 5 → ℂ} (hV : Tube .adS V) (h : SpaceTest) : Continuous fun t => ∫ y, Psi W V h t y := by
  have c := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Fin 3 → ℝ))) (psi_cont KG hV h) h.1.hasCompactSupport.isCompact
  refine c.congr fun t => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  unfold Psi
  rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]

omit [CompleteSpace K] in
include P in
lemma q_pt {V : Fin 5 → ℂ} (hV : Tube .adS V) (h : SpaceTest) {ε : ℝ} (ε0 : 0 < ε) (z : ℝ × (Fin 3 → ℝ)) : (fun y : Fin 4 → ℝ => (DSTriviality.Mink.wt (y + hvec (tvec ε))).toReal • (((slide (tvec ε) (tenA ε h)).1 (y + hvec (tvec ε)) : ℂ) * inner ℂ (k V) (k (hp (y + hvec (tvec ε)))))) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z)
    = (bump ε z.1 : ℂ) * Psi W V h (z.1 + ε) z.2 := by
  have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z = (Fin.cons z.1 z.2 : Fin 4 → ℝ) := Fin.insertNth_zero (α := fun _ => ℝ) z.1 z.2
  have e1 : (Fin.cons z.1 z.2 : Fin 4 → ℝ) + hvec (tvec ε) = Fin.cons (z.1 + ε) z.2 := by ext i; fin_cases i <;> simp [hvec, tvec, Matrix.vecHead, Matrix.vecTail] <;> rfl
  dsimp only
  rw [e0, AdsT.slide_val, add_sub_cancel_right, e1]
  change _ • (((ten ε h.1 (Fin.cons z.1 z.2) : ℝ) : ℂ) * _) = _
  rw [ten_apply, Fin.cons_zero, Fin.tail_cons]
  by_cases b : bump ε z.1 = 0
  · simp [b]
  by_cases b2 : h.1 z.2 = 0
  · simp [b2, Psi]
  have t0 : 0 < z.1 + ε := by have := (bump_ne b).1; linarith
  have y2 : 0 < z.2 2 := h.2 (subset_tsupport _ b2)
  have y3 : (Fin.cons (z.1 + ε) z.2 : Fin 4 → ℝ) 3 = z.2 2 := rfl
  have qq : (Fin.cons (z.1 + ε) z.2 : Fin 4 → ℝ) ∈ quart := ⟨t0, y2⟩
  have hh : hp (Fin.cons (z.1 + ε) z.2) = hz (z.1 + ε, z.2) := by
    rw [hp_hpc]; unfold hz
    have : (Fin.cons (z.1 + ε) z.2 : Fin 4 → ℝ) = Function.update (Fin.cons 0 z.2) 0 (z.1 + ε) := by rw [Fin.update_cons_zero]
    rw [this, hpc_update, max_eq_left t0.le]; simp
  rw [P.k_inner V _ hV (DSTriviality.Mink.hp_tube qq), hh, DSTriviality.Mink.wt, y3, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Psi]
  push_cast; ring

/-- Fubini. -/
lemma psi_fub {V : Fin 5 → ℂ} {h : SpaceTest} (c : Continuous (Function.uncurry (Psi W V h))) (ε : ℝ) :
    ∫ z : ℝ × (Fin 3 → ℝ), (bump ε z.1 : ℂ) * Psi W V h (z.1 + ε) z.2 = ∫ t, (bump ε t : ℂ) * ∫ y, Psi W V h (t + ε) y := by
  have cs : Continuous fun z : ℝ × (Fin 3 → ℝ) => Function.uncurry (Psi W V h) (z.1 + ε, z.2) := c.comp (by fun_prop)
  have cb : Continuous fun z : ℝ × (Fin 3 → ℝ) => (bump ε z.1 : ℂ) := Complex.continuous_ofReal.comp ((bump_cont ε).comp continuous_fst)
  have cI : Integrable (fun z : ℝ × (Fin 3 → ℝ) => (bump ε z.1 : ℂ) * Psi W V h (z.1 + ε) z.2) volume := by
    refine (cb.mul cs).integrable_of_hasCompactSupport (HasCompactSupport.intro ((bump_supp ε).isCompact.prod h.1.hasCompactSupport.isCompact) fun z hz => ?_)
    rw [Set.mem_prod, not_and_or] at hz
    change (bump ε z.1 : ℂ) * ((h.1 z.2 : ℂ) * _) = 0
    rcases hz with hz | hz
    · rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [Measure.volume_eq_prod] at cI ⊢
  rw [integral_prod _ cI]
  congr 1; funext t
  dsimp only
  rw [integral_const_mul]

include KG P in
/-- The smeared fields, as an average over times. -/
lemma q_avg {V : Fin 5 → ℂ} (hV : Tube .adS V) (h : SpaceTest) {ε : ℝ} (ε0 : 0 < ε) :
    inner ℂ (k V) (q (slide (tvec ε) (tenA ε h)).1) = ∫ t, (bump ε t : ℂ) * ∫ y, Psi W V h (t + ε) y := by
  have hS := str_slide (tenA_pos ε h) ε0
  rw [q_ip P hS]
  have f : ∀ x, DSTriviality.Mink.wt x < ⊤ := fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul DSTriviality.Mink.wt_meas (ae_of_all _ f), ← integral_add_right_eq_self _ (hvec (tvec ε))]
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine (integral_congr_ae (ae_of_all _ fun z => q_pt P hV h ε0 z)).trans ?_
  exact psi_fub (psi_cont KG hV h) ε

/-- Averages with the weights `bump ε`. -/
lemma bump_avg {J : ℝ → ℂ} (c : Continuous J) : Tendsto (fun ε : ℝ => ∫ t, (bump ε t : ℂ) * J (t + ε)) (𝓝[>] 0) (𝓝 (J 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η η0
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuous_iff.1 c 0 (η / 2) (by positivity)
  refine ⟨δ / 2, by positivity, fun ε ε0 hε => ?_⟩
  have ε0 : 0 < ε := ε0
  rw [Real.dist_eq, sub_zero, abs_of_pos ε0] at hε
  have i1 : Integrable fun t => (bump ε t : ℂ) * J (t + ε) := by
    refine Continuous.integrable_of_hasCompactSupport (by have := bump_cont ε; fun_prop) (HasCompactSupport.intro (bump_supp ε).isCompact fun t ht => ?_)
    rw [image_eq_zero_of_notMem_tsupport ht]; simp
  have i2 : Integrable fun t => (bump ε t : ℂ) * J 0 := (bump_int ε).ofReal.mul_const _
  have e : J 0 = ∫ t, (bump ε t : ℂ) * J 0 := by rw [integral_mul_const, integral_complex_ofReal, bump_one ε0]; simp
  rw [dist_eq_norm]
  rw [e]
  rw [← integral_sub i1 i2]
  have : ‖∫ t, ((bump ε t : ℂ) * J (t + ε) - (bump ε t : ℂ) * J 0)‖ ≤ ∫ t, bump ε t * (η / 2) := by
    refine norm_integral_le_of_norm_le ((bump_int ε).mul_const _) (ae_of_all _ fun t => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _ _)]
    by_cases b : bump ε t = 0
    · simp [b]
    refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg _ _)
    have h := hδ (t + ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by have := (bump_ne b).1; linarith)]; have := (bump_ne b).2; linarith)
    rw [dist_eq_norm] at h; exact h.le
  rw [integral_mul_const, bump_one ε0, one_mul] at this
  linarith

variable {E₁ : ℂ → K →L[ℂ] K} {kk : HTest → K} {W₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (D : AdsT.Dynamics kk E₁ W₁) (hk : ∀ f, Str f → kk f = q f.1)

include KG P D hk in
/-- **The field at time zero**: `⟨k V, φ(h) Ω⟩ = ∫ h(y) W(X(y)·V̄) y₂⁻⁴ dy`, where `X(y)` are the real points at time zero. -/
theorem sharp_ip {h : SpaceTest} {ψ : K} (hψ : IsAdsSharp kk h ψ) {V : Fin 5 → ℂ} (hV : Tube .adS V) :
    inner ℂ (k V) ψ = ∫ y : Fin 3 → ℝ, (h.1 y : ℂ) * (((y 2 ^ 4)⁻¹ : ℝ) * W (formC .adS (real (pt0 y)) (bar V))) := by
  have l1 := bump_avg (psi_int KG hV h)
  have sh : Tendsto (fun ε : ℝ => q (slide (tvec ε) (tenA ε h)).1) (𝓝[>] 0) (𝓝 ψ) := by
    have m : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.re}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact (ht : (0 : ℝ) < t).le
    have a : Tendsto (fun ε : ℝ => E₁ ε ψ) (𝓝[>] 0) (𝓝 ψ) := by
      have := (D.cont ψ 0 (by simp)).tendsto.comp m
      rw [D.zero] at this; exact this
    have b : Tendsto (fun ε : ℝ => E₁ ε (kk (tenA ε h)) - E₁ ε ψ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 hψ)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← map_sub]; exact D.contr _ (show (0 : ℝ) ≤ ((ε : ℝ) : ℂ).re from (hε : (0 : ℝ) < ε).le) _
    have c := b.add a
    rw [zero_add] at c
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : (0 : ℝ) < ε := hε
    rw [sub_add_cancel, D.euclid ε hε.le _ (tenA_pos ε h), hk _ (str_slide (tenA_pos ε h) hε)]
  have l2 : Tendsto (fun ε : ℝ => inner ℂ (k V) (q (slide (tvec ε) (tenA ε h)).1)) (𝓝[>] 0) (𝓝 (inner ℂ (k V) ψ)) := (continuous_const.inner continuous_id).continuousAt.tendsto.comp sh
  have := tendsto_nhds_unique l2 (l1.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using (q_avg KG P hV h hε).symm))
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have : hz (0, y) = real (pt0 y) := by unfold hz; rw [max_self, Complex.ofReal_zero, hpc_zero]
  dsimp only [Psi]; rw [this]

end part

end RealTime.Lat
