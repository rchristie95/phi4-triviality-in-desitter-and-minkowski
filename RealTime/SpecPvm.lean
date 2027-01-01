import RealTime.SpecCm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The joint spectral measure of translations that act as multiplication by waves

`pvm`: let `J` be an isometry of `H` into `L²(ν)` and `T a` operators on `H` that act in `L²(ν)` as multiplication by `exp(i (a₀p₀ - 𝐚·𝐩))`, where `p` is a function with values in
energy-momentum space.  Then the multiplication by the indicator function of `p⁻¹(B)` maps the image of `H` to itself, and it gives a joint spectral measure.
`JointSpectrum.uniq`: there is only one.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RealTime.Spec

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : (Fin 4 → ℝ) → H →L[ℂ] H} {P P' : Set (Fin 4 → ℝ) → H →L[ℂ] H}

lemma JointSpectrum.ip (h : JointSpectrum T P) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) (x : H) : inner ℂ x (P B x) = ((‖P B x‖ ^ 2 : ℝ) : ℂ) := by
  have e : P B x = P B (P B x) := by
    have := congrArg (fun A => A x) (h.inter B B hB hB)
    rw [Set.inter_self] at this; exact this.symm
  rw [e, ← h.symm B hB, ← e, inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- **The joint spectral measure is unique.** -/
theorem JointSpectrum.uniq (h : JointSpectrum T P) (h' : JointSpectrum T P') {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) : P' B = P B := by
  have e : ∀ x, inner ℂ x (P' B x) = inner ℂ x (P B x) := fun x => by
    obtain ⟨m, f, a, b⟩ := h.diag x
    obtain ⟨m', f', a', b'⟩ := h'.diag x
    have mm : m = m' := ft_ext fun c => (b c).symm.trans (b' c)
    have := a B hB; rw [mm, a' B hB, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at this
    rw [h.ip hB, h'.ip hB, this]
  have := (ext_inner_map (P' B).toLinearMap (P B).toLinearMap).1 fun x => by
    have := congrArg conj (e x)
    rwa [inner_conj_symm, inner_conj_symm] at this
  exact ContinuousLinearMap.coe_injective this
end

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

lemma l2_ip (u v : Lp ℂ 2 ν) : inner ℂ u v = ∫ ω, conj (u ω) * v ω ∂ν := by
  rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun ω => by simp only [RCLike.inner_apply]; rw [mul_comm])

lemma l2_int (u v : Lp ℂ 2 ν) : Integrable (fun ω => conj (u ω) * v ω) ν :=
  (L2.integrable_inner (𝕜 := ℂ) u v).congr (ae_of_all _ fun ω => by simp only [RCLike.inner_apply]; rw [mul_comm])

/-- Multiplication by a function bounded by 1. -/
lemma exists_mul (ν : Measure Ω) {F : Ω → ℂ} (hF : Measurable F) (b : ∀ ω, ‖F ω‖ ≤ 1) : ∃ M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ∀ f, M f =ᵐ[ν] fun ω => F ω * f ω := by
  have le : ∀ (f : Lp ℂ 2 ν) ω, ‖F ω * f ω‖ ≤ ‖f ω‖ := fun f ω => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (b ω)
  have m : ∀ f : Lp ℂ 2 ν, MemLp (fun ω => F ω * f ω) 2 ν := fun f => (Lp.memLp f).of_le (hF.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ (le f))
  refine ⟨LinearMap.mkContinuous { toFun := fun f => (m f).toLp _, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ } 1 fun f => ?_, fun f => (m f).coeFn_toLp⟩
  · rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with ω h
    simp only [Pi.add_apply, h]; ring
  · rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with ω h
    simp only [Pi.smul_apply, h, smul_eq_mul]; ring
  · rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(m f).coeFn_toLp] with ω h
    change ‖((m f).toLp _ : Lp ℂ 2 ν) ω‖ ≤ _
    rw [h]; exact le f ω

/-- Multiplication by an indicator function. -/
lemma exists_ind (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) : ∃ M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ∀ f, M f =ᵐ[ν] S.indicator f := by
  obtain ⟨M, h⟩ := exists_mul ν (F := S.indicator 1) (measurable_one.indicator hS) fun ω => by
    refine (norm_indicator_le_norm_self _ _).trans ?_; simp
  refine ⟨M, fun f => (h f).trans (ae_of_all _ fun ω => ?_)⟩
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
  · simp only [Set.indicator_of_notMem hω, zero_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : (Fin 4 → ℝ) → H →L[ℂ] H} {J : H →ₗᵢ[ℂ] Lp ℂ 2 ν} {p : Ω → Fin 4 → ℝ}

/-- The image of `H` is invariant. -/
lemma inv_range (hp : Measurable p) (hT : ∀ a x, J (T a x) =ᵐ[ν] fun ω => wv a (p ω) * J x ω) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) {u : Lp ℂ 2 ν} (x : H)
    (hu : u =ᵐ[ν] (p ⁻¹' B).indicator (J x)) : ∃ y, J y = u := by
  have cl : IsClosed (LinearMap.range J.toLinearMap : Set (Lp ℂ 2 ν)) := by
    rw [LinearMap.coe_range]; exact J.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace (LinearMap.range J.toLinearMap) := cl.completeSpace_coe
  have key : u ∈ (LinearMap.range J.toLinearMap)ᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
    have z0 : ∀ y, inner ℂ z (J y) = 0 := fun y => by
      have := (Submodule.mem_orthogonal _ _).1 hz (J y) ⟨y, rfl⟩
      rw [← inner_conj_symm, this, map_zero]
    have := ft_zero hp (l2_int z (J x)) (fun a => by
      rw [← z0 (T a x), l2_ip]
      refine integral_congr_ae ?_
      filter_upwards [hT a x] with ω h
      simp only [h]; ring) hB
    rw [l2_ip, ← this, ← integral_indicator (hp hB)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with ω h
    simp only [h]
    by_cases hω : ω ∈ p ⁻¹' B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  rw [Submodule.orthogonal_orthogonal] at key
  exact key

/-- **The joint spectral measure of translations that act as multiplication by waves.** -/
theorem pvm (hp : Measurable p) (hT : ∀ a x, J (T a x) =ᵐ[ν] fun ω => wv a (p ω) * J x ω) :
    ∃ P : Set (Fin 4 → ℝ) → H →L[ℂ] H, JointSpectrum T P ∧ ∀ B, MeasurableSet B → ∀ x, J (P B x) =ᵐ[ν] (p ⁻¹' B).indicator (J x) := by
  classical
  have ex : ∀ B, MeasurableSet B → ∃ A : H →L[ℂ] H, ∀ x, J (A x) =ᵐ[ν] (p ⁻¹' B).indicator (J x) := fun B hB => by
    obtain ⟨M, hM⟩ := exists_ind ν (hp hB)
    refine ⟨J.toContinuousLinearMap.adjoint.comp (M.comp J.toContinuousLinearMap), fun x => ?_⟩
    obtain ⟨y, hy⟩ := inv_range hp hT hB x (hM (J x))
    have : (J.toContinuousLinearMap.adjoint.comp (M.comp J.toContinuousLinearMap)) x = y := by
      refine ext_inner_left ℂ fun z => ?_
      change inner ℂ z (J.toContinuousLinearMap.adjoint (M (J x))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, ← hy]
      exact J.inner_map_map z y
    rw [this, hy]; exact hM (J x)
  choose A hA using ex
  obtain ⟨P, E⟩ : ∃ P : Set (Fin 4 → ℝ) → H →L[ℂ] H, ∀ B, MeasurableSet B → ∀ x, J (P B x) =ᵐ[ν] (p ⁻¹' B).indicator (J x) :=
    ⟨fun B => if h : MeasurableSet B then A B h else 0, fun B hB x => by simp only [hB, dite_true]; exact hA B hB x⟩
  have ip : ∀ B, MeasurableSet B → ∀ x y, inner ℂ x (P B y) = ∫ ω in p ⁻¹' B, conj (J x ω) * J y ω ∂ν := fun B hB x y => by
    rw [← J.inner_map_map, l2_ip, ← integral_indicator (hp hB)]
    refine integral_congr_ae ?_
    filter_upwards [E B hB y] with ω h
    simp only [h]
    by_cases hω : ω ∈ p ⁻¹' B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have symm : ∀ B, MeasurableSet B → ∀ x y, inner ℂ (P B x) y = inner ℂ x (P B y) := fun B hB x y => by
    rw [← inner_conj_symm, ip B hB, ip B hB, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [map_mul, Complex.conj_conj]; ring
  have TT : ∀ a x y, inner ℂ x (T a y) = ∫ ω, wv a (p ω) * (conj (J x ω) * J y ω) ∂ν := fun a x y => by
    rw [← J.inner_map_map, l2_ip]
    refine integral_congr_ae ?_
    filter_upwards [hT a y] with ω h
    simp only [h]; ring
  have inter : ∀ B C, MeasurableSet B → MeasurableSet C → P B * P C = P (B ∩ C) := fun B C hB hC => by
    ext x
    refine J.injective (Lp.ext ?_)
    change J (P B (P C x)) =ᵐ[ν] _
    filter_upwards [E B hB (P C x), E C hC x, E _ (hB.inter hC) x] with ω h1 h2 h3
    rw [h1, h3, Set.preimage_inter, ← Set.indicator_indicator]
    by_cases hω : ω ∈ p ⁻¹' B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h2]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  refine ⟨P, ⟨symm, inter, ?_, fun x => ?_, fun x y => ?_⟩, E⟩
  · ext x
    refine J.injective (Lp.ext ?_)
    filter_upwards [E _ MeasurableSet.univ x] with ω h
    rw [h, Set.preimage_univ, Set.indicator_univ]; rfl
  · have e : ∀ ω, conj (J x ω) * J x ω = ((‖J x ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have i : Integrable (fun ω => ‖J x ω‖ ^ 2) ν := (l2_int (J x) (J x)).re.congr (ae_of_all _ fun ω => by simp only [e]; exact Complex.ofReal_re _)
    have f : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (‖J x ω‖ ^ 2)) := isFiniteMeasure_withDensity_ofReal i.2
    refine ⟨(ν.withDensity fun ω => ENNReal.ofReal (‖J x ω‖ ^ 2)).map p, inferInstance, fun B hB => ?_, fun a => ?_⟩
    · rw [Measure.map_apply hp hB, withDensity_apply _ (hp hB), ← ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_of_all _ fun _ => sq_nonneg _)]
      congr 1
      have a : inner ℂ x (P B x) = ((‖P B x‖ ^ 2 : ℝ) : ℂ) := by
        have e : P B x = P B (P B x) := by
          have := congrArg (fun A => A x) (inter B B hB hB)
          rw [Set.inter_self] at this; exact this.symm
        rw [e, ← symm B hB, ← e, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [ip B hB] at a
      simp only [e] at a
      rw [integral_complex_ofReal] at a
      exact_mod_cast a
    · change _ = ∫ q, wv a q ∂_
      rw [TT, integral_map hp.aemeasurable (wv_cont a).aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀ i.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [e, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]; rw [mul_comm]
  · refine ⟨cmeas ν p fun ω => conj (J x ω) * J y ω, fun B hB => ?_, fun a => ?_⟩
    · rw [cmeas_apply hp (l2_int _ _) hB, ip B hB]
    · rw [TT]; exact (cmeas_int hp (l2_int _ _) (wv_cont a).stronglyMeasurable zero_le_one fun q => (wv_norm a q).le).symm

end

end RealTime.Spec
