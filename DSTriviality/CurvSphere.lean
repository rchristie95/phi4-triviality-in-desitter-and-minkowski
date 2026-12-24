module

public import DSTriviality.CurvCont
public import DSTriviality.BridgeSphere

/-!
# De Sitter space: the link with the sphere

The covariance `sphCov` of the limit on the sphere continues to the free field with `M² = 2` on de Sitter space (`dS_free`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

instance : TopologicalSpace sphereE.Y := inferInstanceAs (TopologicalSpace FlatTriviality.S4)
instance : BorelSpace sphereE.Y := inferInstanceAs (BorelSpace FlatTriviality.S4)
instance : SecondCountableTopology sphereE.Y := inferInstanceAs (SecondCountableTopology FlatTriviality.S4)
instance : LocallyCompactSpace sphereE.Y := inferInstanceAs (LocallyCompactSpace FlatTriviality.S4)
instance : T2Space sphereE.Y := inferInstanceAs (T2Space FlatTriviality.S4)
instance : CompactSpace sphereE.Y := inferInstanceAs (CompactSpace FlatTriviality.S4)
instance : IsFiniteMeasure sphereE.ν := inferInstanceAs (IsFiniteMeasure (volume : Measure R5).toSphere)
instance : sphereE.ν.IsOpenPosMeasure := inferInstanceAs ((volume : Measure R5).toSphere.IsOpenPosMeasure)

/-- The normalisation. -/
noncomputable def NS : ℝ := ∫ z : FlatTriviality.S4 × FlatTriviality.S4, green z.1 z.2 ∂area.prod area

lemma NS_pos : 0 < NS := S4.green_pos

lemma wDS_eq : wDS = ws NS 0 .dS := by
  funext b; unfold wDS ws wight NS; simp [Space.sgn]

lemma sq_sum (p : FlatTriviality.S4) : (p : R5) 0 ^ 2 + (p : R5) 1 ^ 2 + (p : R5) 2 ^ 2 + (p : R5) 3 ^ 2 + (p : R5) 4 ^ 2 = 1 := by
  have h : ‖(p : R5)‖ = 1 := by simpa using p.2
  have := EuclideanSpace.norm_sq_eq (p : R5)
  rw [h, Fin.sum_univ_five] at this
  simpa using this.symm

lemma flipS_app (p : R5) (i : Fin 5) : flipS p i = if i = 0 then -p 0 else p i := by
  unfold flipS
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = 0
  · subst h; simp
  · simp [h]

/-- The point of complex de Sitter space. -/
lemma sph_tube {p : FlatTriviality.S4} (h : 0 < (p : R5) 0) : Tube .dS (sphereE.pt p) := by
  have s := sq_sum p
  have s' : ((p : R5) 0 : ℂ) ^ 2 + ((p : R5) 1 : ℂ) ^ 2 + ((p : R5) 2 : ℂ) ^ 2 + ((p : R5) 3 : ℂ) ^ 2 + ((p : R5) 4 : ℂ) ^ 2 = 1 := by exact_mod_cast s
  refine ⟨?_, ?_, ?_⟩
  · simp only [formC, sphereE, Matrix.cons_val, Space.sgn, Complex.ofReal_one, one_mul]
    linear_combination s' - ((p : R5) 0 : ℂ) ^ 2 * Complex.I_sq
  · simp [form, sphereE, Space.sgn]; positivity
  · simpa [sphereE] using h

lemma sph_orth {N : ℝ} (hN : 0 < N) {ψ : OneP} (h : ∀ p : FlatTriviality.S4, 0 < (p : R5) 0 → inner ℂ ψ (kc N .dS (sphereE.pt p)) = 0) : ψ = 0 := by
  refine sphere_orth fun a y a0 a1 y0 hy => ?_
  have y0' : (y 0 : ℂ) ≠ 0 := by exact_mod_cast y0.ne'
  set v : R5 := !₂[Real.sin a / y 0, -y 1 / y 0, -y 2 / y 0, -y 3 / y 0, -Real.cos a / y 0] with hv
  have nv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_five]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [hv, PiLp.toLp_apply, Matrix.cons_val]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq a - hy
  have k := h ⟨v, by simpa using nv⟩ (by simpa [hv] using div_pos (Real.sin_pos_of_pos_of_lt_pi a0 a1) y0)
  set Z := sphereE.pt ⟨v, by simpa using nv⟩ with hZ
  have ex : Complex.exp (Complex.I * a) = Real.cos a + Real.sin a * Complex.I := by rw [mul_comm, Complex.exp_mul_I]; simp
  have cs : (Real.sin a : ℂ) ^ 2 + (Real.cos a : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq a
  have L : lc .dS Z * (Complex.exp (Complex.I * a) * y 0) = -1 := by
    rw [ex]
    simp only [lc, hZ, sphereE, hv, PiLp.toLp_apply, Matrix.cons_val, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp
    linear_combination -cs + (Real.sin a : ℂ) ^ 2 * Complex.I_sq
  have l0 : lc .dS Z ≠ 0 := left_ne_zero_of_mul (by rw [L]; norm_num)
  have L' : (lc .dS Z)⁻¹ = -(Complex.exp (Complex.I * a) * y 0) := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination -L)
  have c : ch .dS Z = fun i => Complex.exp (Complex.I * a) * y i := by
    funext i
    fin_cases i <;> simp only [ch, div_eq_mul_inv, L'] <;> simp [hZ, sphereE, hv] <;> field_simp
  rw [kc, c, inner_smul_right] at k
  refine (mul_eq_zero.1 k).resolve_left (mul_ne_zero (by exact_mod_cast (cn_pos hN).ne') (inv_ne_zero l0))

lemma sph_ker (p q : FlatTriviality.S4) : ws NS 0 .dS (formC .dS (sphereE.pt q) (bar (sphereE.pt p))) = (green (S4.tm flipS p) q / NS : ℝ) := by
  have sp := sq_sum p
  have sq := sq_sum q
  have n : ‖((S4.tm flipS p : FlatTriviality.S4) : R5) - q‖ ^ 2 = 2 * (1 - (-((p : R5) 0 * (q : R5) 0) + (p : R5) 1 * (q : R5) 1 + (p : R5) 2 * (q : R5) 2 + (p : R5) 3 * (q : R5) 3 + (p : R5) 4 * (q : R5) 4)) := by
    change ‖flipS (p : R5) - q‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [PiLp.sub_apply, flipS_app, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination sp + sq
  have f : formC .dS (sphereE.pt q) (bar (sphereE.pt p)) = ((-((p : R5) 0 * (q : R5) 0) + (p : R5) 1 * (q : R5) 1 + (p : R5) 2 * (q : R5) 2 + (p : R5) 3 * (q : R5) 3 + (p : R5) 4 * (q : R5) 4 : ℝ) : ℂ) := by
    simp [formC, bar, sphereE, Space.sgn]
    linear_combination ((p : R5) 0 : ℂ) * ((q : R5) 0 : ℂ) * Complex.I_sq
  rw [green, n, f, ws, wight]
  simp only [Space.sgn]
  push_cast
  rw [zero_mul, add_zero, ← mul_assoc (4 * (Real.pi : ℂ) ^ 2)]
  congr 3; ring

lemma sphCov_int (f g : C(FlatTriviality.S4, ℝ)) : Integrable (fun z : FlatTriviality.S4 × FlatTriviality.S4 => f z.1 * g z.2 * green z.1 z.2) (area.prod area) := by
  have c : Continuous fun z : FlatTriviality.S4 × FlatTriviality.S4 => f z.1 * g z.2 := (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact S4.green_int.bdd_mul (c := M) c.aestronglyMeasurable (ae_of_all _ fun z => hM z trivial)

lemma sphCov_sub (f h g : C(FlatTriviality.S4, ℝ)) : sphCov (f - h) g = sphCov f g - sphCov h g := by
  unfold sphCov
  rw [← sub_div, ← integral_sub (sphCov_int f g) (sphCov_int h g)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [sub_apply]; ring)

lemma flip_flip (p : FlatTriviality.S4) : S4.tm flipS (S4.tm flipS p) = p := Subtype.ext (by
  ext i
  change flipS (flipS (p : R5)) i = (p : R5) i
  rw [flipS_app, flipS_app, flipS_app]
  by_cases h : i = 0
  · subst h; simp
  · simp [h])

lemma sph_cov (f g : C(FlatTriviality.S4, ℝ)) : ∫ z : FlatTriviality.S4 × FlatTriviality.S4, ((f z.1 * g z.2 : ℝ) : ℂ) * ws NS 0 .dS (formC .dS (sphereE.pt z.2) (bar (sphereE.pt z.1))) ∂area.prod area = ((sphCov (turn flipS f) g : ℝ) : ℂ) := by
  have m := (S4.area_turn flipS).prod (MeasurePreserving.id area)
  have em : MeasurableEmbedding (Prod.map (S4.tm flipS) (id : FlatTriviality.S4 → FlatTriviality.S4)) := (S4.tmH flipS).measurableEmbedding.prodMap MeasurableEmbedding.id
  rw [sphCov, ← m.integral_comp em fun z : FlatTriviality.S4 × FlatTriviality.S4 => turn flipS f z.1 * g z.2 * green z.1 z.2, ← integral_div, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, id]
  rw [sph_ker]
  have : turn flipS f (S4.tm flipS z.1) = f z.1 := congrArg f (flip_flip z.1)
  rw [this]; change _ = ((_ / NS : ℝ) : ℂ); push_cast; ring

lemma sph_pt : Continuous sphereE.pt := by
  have c : ∀ i : Fin 5, Continuous fun p : FlatTriviality.S4 => ((p : R5) i : ℂ) := fun i => Complex.continuous_ofReal.comp (by fun_prop)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.mul (c 0)
  · exact c 1
  · exact c 2
  · exact c 3
  · exact c 4

lemma sph_alg (f g : C(FlatTriviality.S4, ℝ)) : sphCov (g - turn flipS f) (g - turn flipS f) = sphCov g g + sphCov f f - 2 * sphCov (turn flipS f) g := by
  rw [sphCov_sub, S4.sphCov_symm g, S4.sphCov_symm (turn flipS f) (g - _), sphCov_sub, sphCov_sub, S4.sphCov_turn, S4.sphCov_symm g (turn flipS f)]; ring

/-- The half-sphere. -/
def half : Set sphereE.Y := {p : FlatTriviality.S4 | 0 < (p : R5) 0}

theorem dS_free : FlatTriviality.DeSitterFree := by
  have hN := NS_pos
  have o : IsOpen {p : FlatTriviality.S4 | 0 < (p : R5) 0} := isOpen_lt continuous_const (by fun_prop)
  have Q : Quot NS 0 .dS (ContinuousLinearMap.id ℂ OneP) (US NS .dS) := ⟨Function.surjective_id, fun φ ψ => by simp, fun _ _ _ => rfl⟩
  have hT : ∀ f : sphereE.T, sphereE.pos f ↔ Tst half (sphereE.val f) := fun f => ⟨fun h => ⟨ContinuousMap.continuous (X := FlatTriviality.S4) f, HasCompactSupport.of_compactSpace _, h⟩, fun h => h.2.2⟩
  rw [DeSitterFree, wDS_eq]
  exact continues hN (Or.inl rfl) Q (Δ := 0) sphereE (fun h => by cases h) o (fun C _ _ => measure_lt_top _ C) (fun V Vo _ ne => (Vo.measure_pos sphereE.ν ne).ne') hT
    (fun f hf => ⟨(⟨f, hf.1⟩ : C(FlatTriviality.S4, ℝ)), rfl⟩) sph_pt.continuousOn (fun p hp => sph_tube hp) (fun ψ h => sph_orth hN h) (fun f g _ _ => sph_cov f g) (fun f g _ _ => sph_alg f g)

end DSTriviality.Mink
