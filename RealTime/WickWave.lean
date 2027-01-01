import RealTime.WickBox
import DSTriviality.CurvWave

/-!
# The Klein–Gordon equation on de Sitter and anti-de Sitter space

Integration by parts along the flows of isometries (`parts`), and `∫ (□f) W(X·Z̄) = M² ∫ f W(X·Z̄)` for every `W` that solves `KleinGordon S W` (`wave_int`).
-/

open Filter Topology FlatTriviality MeasureTheory
open scoped Matrix ContDiff ComplexConjugate

namespace RealTime.Wick

open DSTriviality.Mink

variable {S : Space} {M : Matrix (Fin 5) (Fin 5) ℝ}

/-- The hyperboloid. -/
def hyp (S : Space) : Set (Fin 5 → ℝ) := {X | Pt S X}

lemma hyp_closed (S : Space) : IsClosed (hyp S) := isClosed_eq (form_cont S) continuous_const

lemma meas_on {u : (Fin 5 → ℝ) → ℂ} (h : ContinuousOn u (hyp S)) : AEStronglyMeasurable u (vol S) := by
  have := h.aestronglyMeasurable (μ := vol S) (hyp_closed S).measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ X ∂vol S, X ∈ hyp S from vol_pt S)] at this

/-- Products of a function with compact support and a function that is continuous on the hyperboloid are integrable. -/
lemma int_on {f : (Fin 5 → ℝ) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) {u : (Fin 5 → ℝ) → ℂ} (h : ContinuousOn u (hyp S)) : Integrable (fun X => (f X : ℂ) * u X) (vol S) := by
  have c : ContinuousOn (fun X => (f X : ℂ) * u X) (hyp S) := (Complex.continuous_ofReal.comp hf).continuousOn.mul h
  have K : IsCompact (tsupport f ∩ hyp S) := hc.isCompact.inter_right (hyp_closed S)
  obtain ⟨C, hC⟩ := K.exists_bound_of_continuousOn (c.mono Set.inter_subset_right)
  have i : Integrable ((tsupport f).indicator fun _ => |C|) (vol S) := (integrable_indicator_iff (isClosed_tsupport f).measurableSet).2 (integrableOn_const (vol_fin S hc.isCompact).ne)
  refine i.mono' (meas_on c) ?_
  filter_upwards [vol_pt S] with X hX
  by_cases k : X ∈ tsupport f
  · rw [Set.indicator_of_mem k]; exact (hC X ⟨k, hX⟩).trans (le_abs_self C)
  · rw [Set.indicator_of_notMem k, image_eq_zero_of_notMem_tsupport k]; simp

/-- **Integration by parts** along the flow of a generator of isometries. -/
theorem parts (hM : Mᵀ * gm S + gm S * M = 0) (f : TestFn) {u u' : (Fin 5 → ℝ) → ℂ} (hu : ContinuousOn u (hyp S)) (hu' : ContinuousOn u' (hyp S))
    (hd : ∀ X, Pt S X → HasDerivAt (fun s => u (flow M s *ᵥ X)) (u' X) 0) :
    ∫ X, ((along M f).1 X : ℂ) * u X ∂vol S = -∫ X, (f.1 X : ℂ) * u' X ∂vol S := by
  have fc := f.2.1.continuous
  have ac := (along M f).2.1.continuous
  have pt : ∀ s X, Pt S X → Pt S (flow M s *ᵥ X) := fun s X hX => isom_pt (flow_isom hM s) hX
  set G : (Fin 5 → ℝ) → ℂ := fun X => ((along M f).1 X : ℂ) * u X + (f.1 X : ℂ) * u' X with hG
  have Gc : ContinuousOn G (hyp S) := ((Complex.continuous_ofReal.comp ac).continuousOn.mul hu).add ((Complex.continuous_ofReal.comp fc).continuousOn.mul hu')
  have Gz : ∀ X, X ∉ tsupport f.1 → G X = 0 := fun X hX => by
    have a : (along M f).1 X = 0 := by
      change fderiv ℝ f.1 X (M *ᵥ X) = 0
      rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ f.1) fun h => hX (tsupport_fderiv_subset ℝ h)]; rfl
    simp only [hG, a, image_eq_zero_of_notMem_tsupport hX, Complex.ofReal_zero, zero_mul, add_zero]
  -- derivative along the flow at time zero, and at any time
  have d0 : ∀ X, Pt S X → HasDerivAt (fun s => (f.1 (flow M s *ᵥ X) : ℂ) * u (flow M s *ᵥ X)) (G X) 0 := fun X hX => by
    have a : HasDerivAt (fun s => f.1 (flow M s *ᵥ X)) (fderiv ℝ f.1 X (M *ᵥ X)) 0 := by
      have h1 : HasFDerivAt f.1 (fderiv ℝ f.1 X) (flow M 0 *ᵥ X) := by
        rw [flow_zero, Matrix.one_mulVec]; exact (f.2.1.differentiable (by simp) X).hasFDerivAt
      have := h1.comp_hasDerivAt (0 : ℝ) (flow_vec M 0 X)
      rwa [flow_zero, Matrix.one_mulVec] at this
    have b := (a.ofReal_comp).mul (hd X hX)
    rw [flow_zero, Matrix.one_mulVec] at b
    exact b
  have d1 : ∀ X, Pt S X → ∀ t, HasDerivAt (fun s => (f.1 (flow M s *ᵥ X) : ℂ) * u (flow M s *ᵥ X)) (G (flow M t *ᵥ X)) t := fun X hX t => by
    have a := HasDerivAt.comp_sub_const (x := t) (a := t) (f := fun s => (f.1 (flow M s *ᵥ (flow M t *ᵥ X)) : ℂ) * u (flow M s *ᵥ (flow M t *ᵥ X))) (by simpa using d0 _ (pt t X hX))
    refine a.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Matrix.mulVec_mulVec, ← flow_add, sub_add_cancel]
  -- a compact set that contains the supports for all times in `[-1, 1]`
  set Kt : Set (Fin 5 → ℝ) := (fun z : ℝ × (Fin 5 → ℝ) => flow M z.1 *ᵥ z.2) '' (Set.Icc (-1) 1 ×ˢ tsupport f.1) with hKt
  have Ktc : IsCompact Kt := (isCompact_Icc.prod f.2.2.isCompact).image (flow_joint M)
  have out : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ X, X ∉ Kt → flow M s *ᵥ X ∉ tsupport f.1 := fun s hs X hX h => hX ⟨(-s, flow M s *ᵥ X), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, h⟩, by
    simp only [Matrix.mulVec_mulVec, flow_inv, Matrix.one_mulVec]⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod (Ktc.inter_right (hyp_closed S))).exists_bound_of_continuousOn (f := fun z : ℝ × (Fin 5 → ℝ) => G (flow M z.1 *ᵥ z.2))
    (Gc.comp (flow_joint M).continuousOn fun z hz => pt _ _ hz.2.2)
  have bi : Integrable (Kt.indicator fun _ => |C|) (vol S) := (integrable_indicator_iff Ktc.isClosed.measurableSet).2 (integrableOn_const (vol_fin S Ktc).ne)
  have fl : ∀ s, ContinuousOn (fun X => flow M s *ᵥ X) (hyp S) := fun s => (by fun_prop : Continuous fun X => flow M s *ᵥ X).continuousOn
  have mt : ∀ s, Set.MapsTo (fun X => flow M s *ᵥ X) (hyp S) (hyp S) := fun s X hX => pt s X hX
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := vol S) (F := fun s X => (f.1 (flow M s *ᵥ X) : ℂ) * u (flow M s *ᵥ X)) (F' := fun s X => G (flow M s *ᵥ X)) (x₀ := (0 : ℝ))
    (bound := Kt.indicator fun _ => |C|) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun s => meas_on (((Complex.continuous_ofReal.comp fc).continuousOn.mul hu).comp (fl s) (mt s)))
    (by simpa only [flow_zero, Matrix.one_mulVec] using int_on fc f.2.2 hu) (meas_on (Gc.comp (fl 0) (mt 0)))
    (by
      filter_upwards [vol_pt S] with X hX s hs
      have hs' : s ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Real.ball_eq_Ioo] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      by_cases k : X ∈ Kt
      · rw [Set.indicator_of_mem k]; exact (hC (s, X) ⟨hs', k, hX⟩).trans (le_abs_self C)
      · rw [Set.indicator_of_notMem k, Gz _ (out s hs' X k), norm_zero]) bi
    (by filter_upwards [vol_pt S] with X hX s _ using d1 X hX s)).2
  have cs : ∀ s, ∫ X, (f.1 (flow M s *ᵥ X) : ℂ) * u (flow M s *ᵥ X) ∂vol S = ∫ X, (f.1 X : ℂ) * u X ∂vol S := fun s => by
    have em : MeasurableEmbedding fun X : Fin 5 → ℝ => flow M s *ᵥ X := by
      refine Continuous.measurableEmbedding (by fun_prop) fun X Y h => ?_
      have := congrArg (fun V => flow M (-s) *ᵥ V) h
      simpa only [Matrix.mulVec_mulVec, flow_inv, Matrix.one_mulVec] using this
    exact (vol_inv (flow_isom hM s)).integral_comp em fun X => (f.1 X : ℂ) * u X
  have z := D.unique ((hasDerivAt_const (0 : ℝ) (∫ X, (f.1 X : ℂ) * u X ∂vol S)).congr_of_eventuallyEq (Eventually.of_forall cs))
  simp only [flow_zero, Matrix.one_mulVec, hG] at z
  rw [integral_add (int_on ac (along M f).2.2 hu) (int_on fc f.2.2 hu')] at z
  exact eq_neg_of_add_eq_zero_left z

/-! ### Functions of `X·Z` -/

lemma formC_real (z : Fin 5 → ℂ) (X : Fin 5 → ℝ) : formC S (real X) z = ∑ i, ((gm S i i * X i : ℝ) : ℂ) * z i := by
  cases S <;> simp [formC, real, gm, Fin.sum_univ_five, Space.sgn]

/-- `X ↦ X·z` as a linear map. -/
noncomputable def Bl (S : Space) (z : Fin 5 → ℂ) : (Fin 5 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun X => formC S (real X) z
    map_add' := fun X Y => by simp only [formC_real, Pi.add_apply]; push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    map_smul' := fun c X => by simp only [formC_real, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring }

lemma Bl_app (z X) : Bl S z X = formC S (real X) z := rfl

/-- The two sums over planes. -/
lemma casimir (S : Space) {z : Fin 5 → ℂ} (hz : formC S z z = S.sgn) {X : Fin 5 → ℝ} (hX : Pt S X) (p q : ℂ) :
    ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, ((gm S a a * gm S b b : ℝ) : ℂ) * (q * Bl S z (planeGen S a b *ᵥ X) ^ 2 + p * Bl S z (planeGen S a b *ᵥ (planeGen S a b *ᵥ X)))
      = (1 - Bl S z X ^ 2) * q - 4 * Bl S z X * p := by
  have hX' : ((form S X X : ℝ) : ℂ) = S.sgn := congrArg _ hX
  have i0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have i1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
  have i2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
  have i3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have i4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  cases S
  · simp only [formC, form, Space.sgn, Complex.ofReal_one, one_mul] at hz hX'
    push_cast at hX'
    simp [Fin.sum_univ_five, i0, i1, i2, i3, i4, plane_vec, Bl_app, formC, real, gm, Space.sgn]
    linear_combination q * (hz + ((z 0 * z 0 * (-1)) + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4) * hX')
  · simp only [formC, form, Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at hz hX'
    push_cast at hX'
    simp [Fin.sum_univ_five, i0, i1, i2, i3, i4, plane_vec, Bl_app, formC, real, gm, Space.sgn]
    linear_combination (-q) * (hz - ((z 0 * z 0 * (-1)) + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 - z 4 * z 4) * hX')

/-- On the hyperboloid `X·Z̄` is not `±1`. -/
lemma ne_sing {Z : Fin 5 → ℂ} (hZ : Tube S Z) {X : Fin 5 → ℝ} (hX : Pt S X) : Bl S (bar Z) X ^ 2 ≠ 1 := fun h => by
  have s2 : (S.sgn : ℂ) ^ 2 = 1 := by cases S <;> simp [Space.sgn]
  have a := wrr_ne hZ hX
  have b := wrr_ne hZ (X := -X) (by unfold Pt at hX ⊢; rw [← hX]; simp [form])
  have b' : formC S (cx (-X)) (cj Z) = -Bl S (bar Z) X := by rw [Bl_app]; simp only [formC, cj, bar, cx, real, Pi.neg_apply, Complex.ofReal_neg]; ring
  rw [b'] at b
  exact mul_ne_zero a b (by change ((S.sgn : ℂ) - Bl S (bar Z) X) * (S.sgn - -Bl S (bar Z) X) = 0; linear_combination s2 - h)

/-- `X ↦ W(X·Z̄)` is continuous on the hyperboloid. -/
lemma W_cont {W : ℂ → ℂ} (kg : KleinGordon S W) {Z : Fin 5 → ℂ} (hZ : Tube S Z) : ContinuousOn (fun X => W (formC S (real X) (bar Z))) (hyp S) := by
  obtain ⟨W1, W2, H⟩ := kg
  have c0 : ContinuousOn W {b | b ^ 2 ≠ 1} := fun b hb => (H b hb).1.continuousAt.continuousWithinAt
  exact c0.comp (Bl S (bar Z)).continuous.continuousOn fun X hX => ne_sing hZ hX

/-- The Klein–Gordon operator on test functions, tested with a function `W(X·Z̄)`: the operator can be moved to `W`. -/
theorem wave_int {W : ℂ → ℂ} (kg : KleinGordon S W) {Z : Fin 5 → ℂ} (hZ : Tube S Z) (f : TestFn) :
    ∫ X, ((dAl S f).1 X : ℂ) * W (formC S (real X) (bar Z)) ∂vol S = (2 * S.sgn : ℝ) * ∫ X, (f.1 X : ℂ) * W (formC S (real X) (bar Z)) ∂vol S := by
  obtain ⟨W1, W2, H⟩ := kg
  have s2 : (S.sgn : ℂ) ^ 2 = 1 := by cases S <;> simp [Space.sgn]
  have hz : formC S (bar Z) (bar Z) = S.sgn := by
    have := congrArg conj hZ.1
    simpa [formC, bar] using this
  set B := Bl S (bar Z) with hB
  have ne : ∀ X, Pt S X → B X ^ 2 ≠ 1 := fun X hX => ne_sing hZ hX
  have c0 : ContinuousOn W {b | b ^ 2 ≠ 1} := fun b hb => (H b hb).1.continuousAt.continuousWithinAt
  have c1 : ContinuousOn W1 {b | b ^ 2 ≠ 1} := fun b hb => (H b hb).2.1.continuousAt.continuousWithinAt
  have c2 : ContinuousOn W2 {b | b ^ 2 ≠ 1} := by
    have i : ContinuousOn (fun b : ℂ => (1 - b ^ 2)⁻¹) {b | b ^ 2 ≠ 1} := ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun b hb => sub_ne_zero.2 (Ne.symm hb)
    have g : ContinuousOn (fun b : ℂ => (2 * W b + 4 * b * W1 b) * (1 - b ^ 2)⁻¹) {b | b ^ 2 ≠ 1} :=
      ((c0.const_mul 2).add ((Continuous.continuousOn (by fun_prop : Continuous fun b : ℂ => 4 * b)).mul c1)).mul i
    refine g.congr fun b hb => ?_
    have n : (1 - b ^ 2 : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    simp only
    rw [eq_mul_inv_iff_mul_eq₀ n]
    linear_combination (S.sgn : ℂ) * (H b hb).2.2 + (2 * W b - ((1 - b ^ 2) * W2 b - 4 * b * W1 b)) * s2
  have Bc : ContinuousOn (fun X => B X) (hyp S) := B.continuous.continuousOn
  have mt : Set.MapsTo (fun X => B X) (hyp S) {b | b ^ 2 ≠ 1} := fun X hX => ne X hX
  have C0 := c0.comp Bc mt
  have C1 := c1.comp Bc mt
  have C2 := c2.comp Bc mt
  have mc : ∀ M : Matrix (Fin 5) (Fin 5) ℝ, Continuous fun X : Fin 5 → ℝ => B (M *ᵥ X) := fun M => B.continuous.comp (by fun_prop)
  -- the derivative of a function of `X·Z̄` along a flow
  have dB : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (X : Fin 5 → ℝ) (L : (Fin 5 → ℝ) →L[ℝ] ℂ), HasDerivAt (fun s => L (flow M s *ᵥ X)) (L (M *ᵥ X)) 0 := fun M X L => by
    have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_vec M 0 X)
    rwa [flow_zero, Matrix.one_mulVec] at this
  have d1 : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (X : Fin 5 → ℝ), Pt S X → ∀ {V V' : ℂ → ℂ}, (HasDerivAt V (V' (B X)) (B X)) → HasDerivAt (fun s => V (B (flow M s *ᵥ X))) (V' (B X) * B (M *ᵥ X)) 0 := fun M X hX V V' h => by
    have h' : HasDerivAt V (V' (B X)) (B (flow M 0 *ᵥ X)) := by rwa [flow_zero, Matrix.one_mulVec]
    exact h'.comp (0 : ℝ) (dB M X B)
  -- one plane
  have pl : ∀ a b, ∫ X, ((along (planeGen S a b) (along (planeGen S a b) f)).1 X : ℂ) * W (B X) ∂vol S
      = ∫ X, (f.1 X : ℂ) * (W2 (B X) * B (planeGen S a b *ᵥ X) ^ 2 + W1 (B X) * B (planeGen S a b *ᵥ (planeGen S a b *ᵥ X))) ∂vol S := fun a b => by
    set M := planeGen S a b
    have k1 : ContinuousOn (fun X => W1 (B X) * B (M *ᵥ X)) (hyp S) := C1.mul (mc M).continuousOn
    have k2 : ContinuousOn (fun X => W2 (B X) * B (M *ᵥ X) ^ 2 + W1 (B X) * B (M *ᵥ (M *ᵥ X))) (hyp S) :=
      (C2.mul ((mc M).pow 2).continuousOn).add (C1.mul ((mc M).comp (by fun_prop : Continuous fun X : Fin 5 → ℝ => M *ᵥ X)).continuousOn)
    rw [parts (plane_gen S a b) (along M f) (u := fun X => W (B X)) C0 k1 fun X hX => d1 M X hX (H _ (ne X hX)).1,
      parts (plane_gen S a b) f k1 k2 fun X hX => ?_, neg_neg]
    have e1 := d1 M X hX (H _ (ne X hX)).2.1
    have LM : HasDerivAt (fun s => B (M *ᵥ (flow M s *ᵥ X))) (B (M *ᵥ (M *ᵥ X))) 0 :=
      dB M X (B.comp (LinearMap.toContinuousLinearMap (Matrix.toLin' M)))
    have := e1.mul LM
    rw [flow_zero, Matrix.one_mulVec] at this
    exact this.congr_deriv (by ring)
  have i0 : ∀ g : TestFn, Integrable (fun X => (g.1 X : ℂ) * W (B X)) (vol S) := fun g => int_on g.2.1.continuous g.2.2 C0
  have i2 : ∀ a b, Integrable (fun X => (f.1 X : ℂ) * (W2 (B X) * B (planeGen S a b *ᵥ X) ^ 2 + W1 (B X) * B (planeGen S a b *ᵥ (planeGen S a b *ᵥ X)))) (vol S) := fun a b => by
    refine int_on f.2.1.continuous f.2.2 ((C2.mul ((mc _).pow 2).continuousOn).add (C1.mul (Continuous.continuousOn ?_)))
    exact (mc _).comp (by fun_prop : Continuous fun X : Fin 5 → ℝ => planeGen S a b *ᵥ X)
  have vd : ∀ X, ((dAl S f).1 X : ℂ) * W (B X) = S.sgn * ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, ((gm S a a * gm S b b : ℝ) : ℂ) * (((along (planeGen S a b) (along (planeGen S a b) f)).1 X : ℂ) * W (B X)) := fun X => by
    have : (dAl S f).1 X = S.sgn * ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, (gm S a a * gm S b b) * (along (planeGen S a b) (along (planeGen S a b) f)).1 X := by
      unfold dAl
      simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [this]; push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  change ∫ X, ((dAl S f).1 X : ℂ) * W (B X) ∂vol S = (2 * S.sgn : ℝ) * ∫ X, (f.1 X : ℂ) * W (B X) ∂vol S
  refine (integral_congr_ae (ae_of_all _ vd)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (i0 _).const_mul _]
  have e1 : ∀ a : Fin 5, ∫ X, ∑ b ∈ Finset.Ioi a, ((gm S a a * gm S b b : ℝ) : ℂ) * (((along (planeGen S a b) (along (planeGen S a b) f)).1 X : ℂ) * W (B X)) ∂vol S
      = ∫ X, ∑ b ∈ Finset.Ioi a, ((gm S a a * gm S b b : ℝ) : ℂ) * ((f.1 X : ℂ) * (W2 (B X) * B (planeGen S a b *ᵥ X) ^ 2 + W1 (B X) * B (planeGen S a b *ᵥ (planeGen S a b *ᵥ X)))) ∂vol S := fun a => by
    rw [integral_finsetSum _ fun b _ => (i0 _).const_mul _, integral_finsetSum _ fun b _ => (i2 a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul, pl]
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (i2 a b).const_mul _, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt S] with X hX
  have q := casimir S hz hX (W1 (B X)) (W2 (B X))
  have r : ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, ((gm S a a * gm S b b : ℝ) : ℂ) * ((f.1 X : ℂ) * (W2 (B X) * B (planeGen S a b *ᵥ X) ^ 2 + W1 (B X) * B (planeGen S a b *ᵥ (planeGen S a b *ᵥ X))))
      = (f.1 X : ℂ) * ((1 - B X ^ 2) * W2 (B X) - 4 * B X * W1 (B X)) := by
    rw [← q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine (congrArg (fun z : ℂ => (S.sgn : ℂ) * z) r).trans ?_
  change (S.sgn : ℂ) * ((f.1 X : ℂ) * ((1 - B X ^ 2) * W2 (B X) - 4 * B X * W1 (B X))) = ((2 * S.sgn : ℝ) : ℂ) * ((f.1 X : ℂ) * W (B X))
  have := (H _ (ne X hX)).2.2
  push_cast
  linear_combination (f.1 X : ℂ) * this

end RealTime.Wick
