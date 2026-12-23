module

public import DSTriviality.SphGreen
public import DSTriviality.Cells

/-!
# Rotations of the sphere, and the covariance in the chart

The surface measure and the Laplace operator are invariant under all orthogonal maps, so the Green identity holds at every point (`green_all`).
`chart_cov` writes the covariance on the sphere as an integral over pairs of points of `ℝ⁴`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Pointwise

namespace DSTriviality.S4

open FlatTriviality

/-- An orthogonal map on the sphere. -/
def tm (R : E5 ≃ₗᵢ[ℝ] E5) (p : S4) : S4 := ⟨R p, by simp⟩

lemma tm_cont (R : E5 ≃ₗᵢ[ℝ] E5) : Continuous (tm R) := by unfold tm; fun_prop

/-- The map as a homeomorphism. -/
noncomputable def tmH (R : E5 ≃ₗᵢ[ℝ] E5) : S4 ≃ₜ S4 where
  toFun := tm R
  invFun := tm R.symm
  left_inv p := Subtype.ext (by simp [tm])
  right_inv p := Subtype.ext (by simp [tm])
  continuous_toFun := tm_cont R
  continuous_invFun := tm_cont R.symm

lemma area_turn (R : E5 ≃ₗᵢ[ℝ] E5) : MeasurePreserving (tm R) area area := by
  refine ⟨(tm_cont R).measurable, Measure.ext fun s hs => ?_⟩
  have ms := (tm_cont R).measurable hs
  unfold area
  rw [Measure.map_apply (tm_cont R).measurable hs, Measure.toSphere_apply' _ ms, Measure.toSphere_apply' _ hs]
  congr 1
  have e : Set.Ioo (0 : ℝ) 1 • ((↑) '' (tm R ⁻¹' s) : Set E5) = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E5)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hp, rfl⟩, (map_smul R r (p : E5)).symm⟩
    · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨tm R.symm p, ?_, rfl⟩, ?_⟩
      · change tm R (tm R.symm p) ∈ s
        have : tm R (tm R.symm p) = p := (tmH R).right_inv p
        rwa [this]
      · apply R.injective
        rw [← h]
        change R (r • R.symm p) = r • (p : E5)
        rw [map_smul, R.apply_symm_apply]
  rw [e]
  exact R.measurePreserving.measure_preimage_equiv (f := R.toHomeomorph.toMeasurableEquiv) _

lemma area_int (R : E5 ≃ₗᵢ[ℝ] E5) (h : S4 → ℝ) : ∫ p, h (tm R p) ∂area = ∫ p, h p ∂area := (area_turn R).integral_comp (tmH R).measurableEmbedding h

lemma lap_turn (R : E5 ≃ₗᵢ[ℝ] E5) {F : E5 → ℝ} (hF : ContDiff ℝ 2 F) (p : S4) : sphLap (fun x => F (R x)) p = sphLap F (tm R p) := by
  have p0 : ((tm R p : S4) : E5) ≠ 0 := fun h => by have := (tm R p).2; rw [h] at this; simp at this
  have S : ContDiffAt ℝ 2 (ext F) (R p) := ext_smooth hF p0
  have e : ext (fun x => F (R x)) = ext F ∘ R := by funext x; simp [ext]
  change Laplacian.laplacian (ext fun x => F (R x)) (p : E5) = Laplacian.laplacian (ext F) (R p)
  set b := stdOrthonormalBasis ℝ E5
  rw [e, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map R)]
  refine sum_congr rfl fun i _ => ?_
  simp only [iteratedFDeriv_two_apply, OrthonormalBasis.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- both sides are second derivatives along the same line
  have c : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (p : E5) + s • b i) (b i) s := fun s => by simpa using ((hasDerivAt_id s).smul_const (b i)).const_add (p : E5)
  have T : ContDiffAt ℝ 2 (ext F ∘ R) (p : E5) := ContDiffAt.comp _ S R.contDiff.contDiffAt
  have near : ∀ᶠ x in 𝓝 (p : E5), DifferentiableAt ℝ (ext F) (R x) := by
    have : ∀ᶠ z in 𝓝 (R p), DifferentiableAt ℝ (ext F) z := (S.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
    exact R.continuous.continuousAt.eventually this
  have d : fderiv ℝ (ext F ∘ R) =ᶠ[𝓝 (p : E5)] fun x => (fderiv ℝ (ext F) (R x)).comp (R : E5 →L[ℝ] E5) := near.mono fun x hx =>
    (hx.hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [d.fderiv_eq]
  have g : DifferentiableAt ℝ (fderiv ℝ (ext F)) (R p) := (S.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k := ((g.hasFDerivAt.comp (p : E5) R.toContinuousLinearEquiv.hasFDerivAt).clm_comp (hasFDerivAt_const (R : E5 →L[ℝ] E5) (p : E5))).fderiv
  change fderiv ℝ (fun x => (fderiv ℝ (ext F) (R x)).comp (R : E5 →L[ℝ] E5)) (p : E5) = _ at k
  rw [k]
  simp

/-- There is an orthogonal map from the pole to any other point. -/
lemma to_pole (q : S4) : ∃ R : E5 ≃ₗᵢ[ℝ] E5, R pole = q := by
  have n : ‖pole‖ = ‖(q : E5)‖ := by
    rw [mem_sphere_zero_iff_norm.1 q.2, EuclideanSpace.norm_eq]; simp [pole, Fin.sum_univ_five]
  exact ⟨_, Submodule.reflection_sub n⟩

/-! ### Integrals over the sphere in the chart -/

lemma area_eq : area = (volume.withDensity fun y => ENNReal.ofReal (W y ^ 4)).map sp := st_map.symm

lemma W4_meas : Measurable fun y => ENNReal.ofReal (W y ^ 4) := (W_cont.pow 4).measurable.ennreal_ofReal

lemma green_meas : Measurable fun z : S4 × S4 => green z.1 z.2 := by
  have : Continuous fun z : S4 × S4 => ‖(z.1 : E5) - z.2‖ := by fun_prop
  have := this.measurable
  unfold green; fun_prop

lemma green_meas1 (q : S4) : Measurable fun p : S4 => green p q := by
  have : Continuous fun p : S4 => ‖(p : E5) - q‖ := by fun_prop
  have := this.measurable
  unfold green; fun_prop

lemma green_nonneg (p q : S4) : 0 ≤ green p q := by unfold green; positivity

lemma area_chart {h : S4 → ℝ} (hm : Measurable h) : ∫ p, h p ∂area = ∫ y, W y ^ 4 * h (sp y) := by
  rw [area_eq, integral_map sp_cont.measurable.aemeasurable hm.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul W4_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by have := W_pos y; positivity)]

lemma area_chart_int {h : S4 → ℝ} (hm : Measurable h) : Integrable h area ↔ Integrable fun y => W y ^ 4 * h (sp y) := by
  rw [area_eq, integrable_map_measure hm.aestronglyMeasurable sp_cont.measurable.aemeasurable, integrable_withDensity_iff_integrable_smul' W4_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (by have := W_pos y; positivity)]

/-- The pole as a point of the sphere. -/
noncomputable def po : S4 := ⟨pole, by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [pole, Fin.sum_univ_five]⟩

lemma green_po (y : Fin 4 → ℝ) : W y ^ 4 * green (sp y) po = (8 * Real.pi ^ 2)⁻¹ * W y ^ 3 := by
  have := W_pos y
  have := Real.pi_pos
  change W y ^ 4 * (1 / (4 * Real.pi ^ 2 * ‖st y - pole‖ ^ 2)) = _
  rw [st_pole]; field_simp; norm_num

/-- **`1/(4π²|p - q|²)` is the inverse of `-Δ + 2` on the sphere.** -/
theorem green_all {F : E5 → ℝ} (hF : ContDiff ℝ 2 F) (q : S4) :
    Integrable (fun p => green p q * (-sphLap F p + 2 * F p)) area ∧ ∫ p, green p q * (-sphLap F p + 2 * F p) ∂area = F q := by
  -- at the pole
  have P : ∀ {F : E5 → ℝ}, ContDiff ℝ 2 F → Integrable (fun p => green p po * (-sphLap F p + 2 * F p)) area ∧ ∫ p, green p po * (-sphLap F p + 2 * F p) ∂area = F pole := fun {F} hF => by
    have m : Measurable fun p : S4 => green p po * (-sphLap F p + 2 * F p) := by
      have a := green_meas1 po
      have b := (lap_cont hF).measurable
      have c := (hF.continuous.comp continuous_subtypeVal : Continuous fun p : S4 => F p).measurable
      exact a.mul (b.neg.add (c.const_mul 2))
    have e : ∀ y, W y ^ 4 * (green (sp y) po * (-sphLap F (sp y) + 2 * F (sp y))) = (8 * Real.pi ^ 2)⁻¹ * (W y ^ 3 * (-sphLap F (stereo y) + 2 * F (stereo y))) := fun y => by
      rw [← mul_assoc, green_po, mul_assoc]; rfl
    rw [area_chart_int m, area_chart m]
    simp only [e]
    have i := (d2_int hF).neg
    simp only [d2_sum hF] at i
    refine ⟨Integrable.const_mul (by simpa [Pi.neg_def] using i) _, ?_⟩
    rw [integral_const_mul, green_pole hF]
    have := Real.pi_pos
    field_simp
  obtain ⟨R, hR⟩ := to_pole q
  obtain ⟨a, b⟩ := P (hF.comp R.contDiff)
  have e : ∀ p, green p po * (-sphLap (F ∘ R) p + 2 * (F ∘ R) p) = (fun p => green p q * (-sphLap F p + 2 * F p)) (tm R p) := fun p => by
    have g : green p po = green (tm R p) q := by
      unfold green
      change 1 / (4 * Real.pi ^ 2 * ‖(p : E5) - pole‖ ^ 2) = 1 / (4 * Real.pi ^ 2 * ‖R p - q‖ ^ 2)
      rw [← hR, ← map_sub, R.norm_map]
    have l : sphLap (F ∘ R) p = sphLap F (tm R p) := lap_turn R hF p
    rw [g, l]; rfl
  simp only [e] at a b
  refine ⟨((area_turn R).integrable_comp_emb (tmH R).measurableEmbedding).1 a, ?_⟩
  rw [area_int R fun p => green p q * (-sphLap F p + 2 * F p)] at b
  rw [b, Function.comp_apply, hR]

/-- `∫ green(p, q) dp = 1/2`. -/
lemma green_one (q : S4) : Integrable (fun p => green p q) area ∧ ∫ p, green p q ∂area = 1 / 2 := by
  obtain ⟨a, b⟩ := green_all (F := fun _ => 1) contDiff_const q
  have l : ∀ p : S4, sphLap (fun _ => 1) p = 0 := fun p => by
    unfold sphLap; rw [InnerProductSpace.laplacian_const]; rfl
  simp only [l, neg_zero, zero_add, mul_one] at a b
  rw [integral_mul_const] at b
  exact ⟨by simpa using a.mul_const (2 : ℝ)⁻¹, by linarith⟩

instance : IsFiniteMeasure area := by unfold area; infer_instance

lemma green_symm (p q : S4) : green p q = green q p := by unfold green; rw [norm_sub_rev]

lemma green_int : Integrable (fun z : S4 × S4 => green z.1 z.2) (area.prod area) := by
  rw [integrable_prod_iff green_meas.aestronglyMeasurable]
  have a : ∀ p, Integrable (fun q => green p q) area := fun p => by simp only [green_symm p]; exact (green_one p).1
  refine ⟨ae_of_all _ a, ?_⟩
  have : ∀ p, ∫ q, ‖green p q‖ ∂area = 1 / 2 := fun p => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (green_nonneg _ _), green_symm p]; exact (green_one p).2
  simp only [this]
  exact integrable_const _

lemma green_pos : 0 < ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area := by
  rw [integral_prod _ green_int]
  have : ∀ p, ∫ q, green p q ∂area = 1 / 2 := fun p => by simp only [green_symm p]; exact (green_one p).2
  simp only [this]
  rw [integral_const, smul_eq_mul]
  refine mul_pos ?_ (by norm_num)
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  exact Measure.toSphere_ne_zero (volume : Measure E5) (Measure.measure_univ_eq_zero.1 h)

lemma sphCov_turn (R : E5 ≃ₗᵢ[ℝ] E5) (f g : C(S4, ℝ)) : sphCov (turn R f) (turn R g) = sphCov f g := by
  unfold sphCov
  congr 1
  have m := (area_turn R).prod (area_turn R)
  have em : MeasurableEmbedding (Prod.map (tm R) (tm R)) := ((tmH R).prodCongr (tmH R)).measurableEmbedding
  refine Eq.trans ?_ (m.integral_comp em fun z : S4 × S4 => f z.1 * g z.2 * green z.1 z.2)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : green z.1 z.2 = green (tm R z.1) (tm R z.2) := by
    unfold green
    change _ = 1 / (4 * Real.pi ^ 2 * ‖R z.1 - R z.2‖ ^ 2)
    rw [← map_sub, R.norm_map]
  change _ * green z.1 z.2 = _ * green (tm R z.1) (tm R z.2)
  rw [← e]; rfl

lemma sphCov_symm (f g : C(S4, ℝ)) : sphCov f g = sphCov g f := by
  unfold sphCov
  congr 1
  rw [← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [green_symm]; ring

/-- **The covariance in the chart.** -/
theorem chart_cov (f g : C(S4, ℝ)) : ∫ z : S4 × S4, f z.1 * g z.2 * green z.1 z.2 ∂area.prod area = ∫ z : Flat.PP, (W z.1 ^ 3 * f (sp z.1)) * (W z.2 ^ 3 * g (sp z.2)) ∂Flat.kmu := by
  have m : Measurable fun z : S4 × S4 => f z.1 * g z.2 * green z.1 z.2 := by
    have := green_meas
    have := f.continuous.measurable
    have := g.continuous.measurable
    fun_prop
  have m2 : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ENNReal.ofReal (W z.1 ^ 4) * ENNReal.ofReal (W z.2 ^ 4) := (W4_meas.comp measurable_fst).mul (W4_meas.comp measurable_snd)
  have : SFinite (volume.withDensity fun y => ENNReal.ofReal (W y ^ 4)) := inferInstance
  rw [area_eq, Measure.map_prod_map _ _ sp_cont.measurable sp_cont.measurable, integral_map (sp_cont.measurable.prodMap sp_cont.measurable).aemeasurable m.aestronglyMeasurable,
    prod_withDensity W4_meas W4_meas, integral_withDensity_eq_integral_toReal_smul m2 (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  unfold Flat.kmu
  rw [integral_withDensity_eq_integral_toReal_smul Flat.kf_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have a := W_pos z.1
  have b := W_pos z.2
  simp only [smul_eq_mul, Prod.map_fst, Prod.map_snd]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Flat.kf_nonneg z)]
  have e : green (sp z.1) (sp z.2) = (W z.1)⁻¹ * (W z.2)⁻¹ * Flat.kf z := by
    unfold green Flat.kf
    change 1 / (4 * Real.pi ^ 2 * ‖st z.1 - st z.2‖ ^ 2) = _
    rw [st_dist]
    simp only [one_div, mul_inv]; ring
  rw [e]; field_simp

end DSTriviality.S4
