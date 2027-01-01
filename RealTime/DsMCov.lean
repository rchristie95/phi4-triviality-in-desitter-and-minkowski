import RealTime.DsMGr
import RealTime.DsMDefs

/-!
# The covariance on the sphere

The function `gM m p q = FM m (p·q)` on pairs of points of `S⁴`: integrable, symmetric, invariant.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m : ℝ}

lemma dSW_eq (m r : ℝ) (b : ℂ) : dSW m r b = r * FM m b := rfl

/-- The kernel on the sphere. -/
noncomputable def gM (m : ℝ) (p q : FlatTriviality.S4) : ℝ := (FM m (inner ℝ (p : R5) (q : R5) : ℝ)).re

lemma dSW_re (m r : ℝ) (p q : FlatTriviality.S4) : (dSW m r (inner ℝ (p : R5) (q : R5) : ℝ)).re = r * gM m p q := by rw [dSW_eq, Complex.re_ofReal_mul]; rfl

lemma nrm (p : FlatTriviality.S4) : ‖(p : R5)‖ = 1 := by simp

lemma green_ip (p q : FlatTriviality.S4) : green p q = 1 / (8 * Real.pi ^ 2 * (1 - inner ℝ (p : R5) (q : R5))) := by
  rw [green, norm_sub_sq_real, nrm, nrm]; congr 1; ring

lemma ip_lt {p q : FlatTriviality.S4} (h : p ≠ q) : inner ℝ (p : R5) (q : R5) < 1 :=
  inner_lt_one_iff_real_of_norm_eq_one (nrm p) (nrm q) |>.2 fun k => h (Subtype.ext k)

lemma gM_symm (m : ℝ) (p q : FlatTriviality.S4) : gM m p q = gM m q p := by unfold gM; rw [real_inner_comm]

lemma gM_meas (m : ℝ) : Measurable fun z : FlatTriviality.S4 × FlatTriviality.S4 => gM m z.1 z.2 :=
  Complex.measurable_re.comp ((FM_meas m).comp (Complex.measurable_ofReal.comp (by fun_prop : Continuous fun z : FlatTriviality.S4 × FlatTriviality.S4 => inner ℝ (z.1 : R5) (z.2 : R5)).measurable))

/-- **The bound**: the kernel of mass `√m` by the kernel at `M² = 2`. -/
lemma gM_le (km : kap m < 3 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : FlatTriviality.S4, |gM m p q| ≤ C * (1 + green p q) := by
  obtain ⟨C, C0, h⟩ := kR_le km
  have p0 := Real.pi_pos
  refine ⟨max (C3 * C * (1 + 8 * Real.pi ^ 2)) |(FM m 1).re|, le_max_of_le_right (abs_nonneg _), fun p q => ?_⟩
  by_cases k : p = q
  · subst k
    have : green p p = 0 := by simp [green]
    rw [this, add_zero, mul_one, gM, real_inner_self_eq_norm_sq, nrm]; simp
  · have l := ip_lt k
    have s0 : 0 < 1 - inner ℝ (p : R5) (q : R5) := by linarith
    have g0 : 0 ≤ green p q := by rw [green_ip]; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    rw [gM, FM_re m l, abs_mul, abs_of_pos C3_pos]
    have e : 1 / (1 - inner ℝ (p : R5) (q : R5)) = 8 * Real.pi ^ 2 * green p q := by rw [green_ip]; field_simp
    have a := mul_le_mul_of_nonneg_left (h _ l) C3_pos.le
    rw [e] at a
    refine a.trans ?_
    have c0 : 0 ≤ C3 * C := mul_nonneg C3_pos.le C0
    rw [← mul_assoc, mul_assoc (C3 * C)]
    refine mul_le_mul_of_nonneg_left ?_ c0
    nlinarith [sq_nonneg Real.pi]

lemma gM_int (km : kap m < 3 / 2) : Integrable (fun z : FlatTriviality.S4 × FlatTriviality.S4 => gM m z.1 z.2) (area.prod area) := by
  obtain ⟨C, C0, h⟩ := gM_le km
  exact (((integrable_const (1 : ℝ)).add DSTriviality.S4.green_int).const_mul C).mono' (gM_meas m).aestronglyMeasurable (ae_of_all _ fun z => h z.1 z.2)

/-- The form. -/
noncomputable def cvM (m : ℝ) (f g : C(FlatTriviality.S4, ℝ)) : ℝ := ∫ z : FlatTriviality.S4 × FlatTriviality.S4, f z.1 * g z.2 * gM m z.1 z.2 ∂area.prod area

lemma cov_eq (m r : ℝ) (f g : C(FlatTriviality.S4, ℝ)) : (sphereM m r).cov f g = r * cvM m f g := by
  change ∫ z : FlatTriviality.S4 × FlatTriviality.S4, f z.1 * g z.2 * (dSW m r (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re ∂area.prod area = _
  rw [cvM, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [dSW_re]; ring)

lemma cvM_int (km : kap m < 3 / 2) (f g : C(FlatTriviality.S4, ℝ)) : Integrable (fun z : FlatTriviality.S4 × FlatTriviality.S4 => f z.1 * g z.2 * gM m z.1 z.2) (area.prod area) := by
  have c : Continuous fun z : FlatTriviality.S4 × FlatTriviality.S4 => f z.1 * g z.2 := (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact (gM_int km).bdd_mul (c := M) c.aestronglyMeasurable (ae_of_all _ fun z => hM z trivial)

lemma cvM_sub (km : kap m < 3 / 2) (f h g : C(FlatTriviality.S4, ℝ)) : cvM m (f - h) g = cvM m f g - cvM m h g := by
  unfold cvM
  rw [← integral_sub (cvM_int km f g) (cvM_int km h g)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [sub_apply]; ring)

lemma cvM_symm (m : ℝ) (f g : C(FlatTriviality.S4, ℝ)) : cvM m f g = cvM m g f := by
  unfold cvM
  rw [← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [gM_symm]; ring)

lemma gM_turn (m : ℝ) (R : R5 ≃ₗᵢ[ℝ] R5) (p q : FlatTriviality.S4) : gM m (DSTriviality.S4.tm R p) (DSTriviality.S4.tm R q) = gM m p q := by
  unfold gM
  change (FM m (inner ℝ (R (p : R5)) (R (q : R5)) : ℝ)).re = _
  rw [R.inner_map_map]

lemma cvM_turn (m : ℝ) (R : R5 ≃ₗᵢ[ℝ] R5) (f g : C(FlatTriviality.S4, ℝ)) : cvM m (turn R f) (turn R g) = cvM m f g := by
  have mp := (DSTriviality.S4.area_turn R).prod (DSTriviality.S4.area_turn R)
  have em : MeasurableEmbedding (Prod.map (DSTriviality.S4.tm R) (DSTriviality.S4.tm R)) := (DSTriviality.S4.tmH R).measurableEmbedding.prodMap (DSTriviality.S4.tmH R).measurableEmbedding
  unfold cvM
  rw [← mp.integral_comp em fun z : FlatTriviality.S4 × FlatTriviality.S4 => f z.1 * g z.2 * gM m z.1 z.2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, gM_turn]; rfl

lemma cvM_alg (km : kap m < 3 / 2) (f g : C(FlatTriviality.S4, ℝ)) : cvM m (g - turn flipS f) (g - turn flipS f) = cvM m g g + cvM m f f - 2 * cvM m (turn flipS f) g := by
  rw [cvM_sub km, cvM_symm m g, cvM_symm m (turn flipS f) (g - _), cvM_sub km, cvM_sub km, cvM_turn, cvM_symm m g (turn flipS f)]; ring

lemma form_pt (p q : FlatTriviality.S4) : formC .dS (sphereE.pt q) (bar (sphereE.pt p)) = ((inner ℝ (DSTriviality.S4.tm flipS p : R5) (q : R5) : ℝ) : ℂ) := by
  have e : inner ℝ (DSTriviality.S4.tm flipS p : R5) (q : R5) = -((p : R5) 0 * (q : R5) 0) + (p : R5) 1 * (q : R5) 1 + (p : R5) 2 * (q : R5) 2 + (p : R5) 3 * (q : R5) 3 + (p : R5) 4 * (q : R5) 4 := by
    change inner ℝ (flipS (p : R5)) (q : R5) = _
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp only [flipS_app, Fin.isValue, RCLike.inner_apply, conj_trivial]
    simp; ring
  rw [e]
  simp [formC, bar, sphereE, Space.sgn]
  linear_combination ((p : R5) 0 : ℂ) * ((q : R5) 0 : ℂ) * Complex.I_sq

lemma flip_lt {p q : FlatTriviality.S4} (hp : 0 < (p : R5) 0) (hq : 0 < (q : R5) 0) : inner ℝ (DSTriviality.S4.tm flipS p : R5) (q : R5) < 1 := by
  refine ip_lt fun k => ?_
  have : (DSTriviality.S4.tm flipS p : R5) 0 = (q : R5) 0 := by rw [k]
  change flipS (p : R5) 0 = _ at this
  rw [flipS_app] at this; simp at this; linarith

/-- The reflected covariance. -/
lemma cvM_refl (m : ℝ) {f g : C(FlatTriviality.S4, ℝ)} (hf : tsupport f ⊆ {p | 0 < (p : R5) 0}) (hg : tsupport g ⊆ {p | 0 < (p : R5) 0}) :
    ∫ z : FlatTriviality.S4 × FlatTriviality.S4, ((f z.1 * g z.2 : ℝ) : ℂ) * FM m (formC .dS (sphereE.pt z.2) (bar (sphereE.pt z.1))) ∂area.prod area = (cvM m (turn flipS f) g : ℂ) := by
  have mp := (DSTriviality.S4.area_turn flipS).prod (MeasurePreserving.id area)
  have em : MeasurableEmbedding (Prod.map (DSTriviality.S4.tm flipS) (id : FlatTriviality.S4 → FlatTriviality.S4)) := (DSTriviality.S4.tmH flipS).measurableEmbedding.prodMap MeasurableEmbedding.id
  rw [cvM, ← mp.integral_comp em fun z : FlatTriviality.S4 × FlatTriviality.S4 => turn flipS f z.1 * g z.2 * gM m z.1 z.2, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, id]
  have t : turn flipS f (DSTriviality.S4.tm flipS z.1) = f z.1 := congrArg f (flip_flip z.1)
  rw [t, form_pt, gM]
  by_cases h1 : f z.1 = 0
  · simp [h1]
  by_cases h2 : g z.2 = 0
  · simp [h2]
  have l := flip_lt (hf (subset_tsupport _ h1)) (hg (subset_tsupport _ h2))
  conv_rhs => rw [Complex.ofReal_mul, FM_real m l]

end RealTime.DsM
