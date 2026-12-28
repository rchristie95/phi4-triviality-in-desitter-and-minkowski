import DSTriviality.BridgePaper
import FixedCoupling.SphSolve
import FixedCoupling.StatementSphereLaw

/-!
# All smooth test functions, and convergence in law: the statements of `StatementSphereLaw.lean`

The equation `f = -Δ F + c` is solved by `S4.lap_onto`.  `Δ` is symmetric because its resolvent has the symmetric kernel `green` (`lap_symm`), and `∫ F (-Δ F) ≥ 0` because `Δ(F²) ≥ 2 F Δ F` (`lap_pos`).
`ψ` is linear in `f`, so `cosU` gives the characteristic function of the vector (`char_reg`), and Lévy's theorem gives the convergence in law (`vec_unif`).
On the infinite lattice the characteristic functions converge at a fixed `n`, and the limit is continuous at zero because the second moments are bounded (`near_one`), so it belongs to a law (`vec_inf`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-! ### Lévy's theorem on `ℝ × ℝ^k` -/

section levy
variable {k : ℕ}

/-- `ℝ × ℝ^k` as a Hilbert space. -/
abbrev VH (k : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k))

/-- The law on the Hilbert space. -/
noncomputable def toH (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))) : ProbabilityMeasure (VH k) :=
  ⟨(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (WithLp.toLp 2), (Measure.isProbabilityMeasure_map_iff (WithLp.prod_continuous_toLp 2 ℝ _).measurable.aemeasurable).2 inferInstance⟩

lemma toH_int (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))) (G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ) :
    ∫ x, G.compContinuous ⟨_, WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin k))⟩ x ∂(toH μ : Measure (VH k)) = ∫ x, G x ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) := by
  change ∫ x, _ ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (WithLp.toLp 2) = _
  rw [integral_map (WithLp.prod_continuous_toLp 2 ℝ _).measurable.aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
  rfl

/-- Lévy's theorem. -/
lemma vec_levy {μ : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))} {ν : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))}
    (h : ∀ t : VH k, Tendsto (fun n => charFun (toH (μ n) : Measure (VH k)) t) atTop (𝓝 (charFun (toH ν : Measure (VH k)) t))) (G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ) :
    Tendsto (fun n => ∫ x, G x ∂(μ n : Measure (ℝ × EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (∫ x, G x ∂(ν : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) := by
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (ProbabilityMeasure.tendsto_of_tendsto_charFun h) (G.compContinuous ⟨_, WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin k))⟩)
  simpa only [toH_int] using this

/-- The characteristic function. -/
lemma toH_char (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))) (t : VH k) : charFun (toH μ : Measure (VH k)) t =
    ((∫ x, Real.cos (t.fst * x.1 + ∑ i, t.snd i * x.2 i) ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) : ℝ) : ℂ) +
      ((∫ x, Real.sin (t.fst * x.1 + ∑ i, t.snd i * x.2 i) ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) : ℝ) : ℂ) * Complex.I := by
  have ct : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin k) => t.fst * x.1 + ∑ i, t.snd i * x.2 i := by fun_prop
  rw [charFun_apply]
  change ∫ x, _ ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (WithLp.toLp 2) = _
  rw [integral_map (WithLp.prod_continuous_toLp 2 ℝ _).measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have i1 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin k) => ((Real.cos (t.fst * x.1 + ∑ i, t.snd i * x.2 i) : ℝ) : ℂ)) (μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) :=
    ((integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp ct).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).ofReal
  have i2 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin k) => ((Real.sin (t.fst * x.1 + ∑ i, t.snd i * x.2 i) : ℝ) : ℂ) * Complex.I) (μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) :=
    ((integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp ct).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).ofReal.mul_const _
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have e : inner ℝ (WithLp.toLp 2 x : VH k) t = t.fst * x.1 + ∑ i, t.snd i * x.2 i := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp [mul_comm]
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- A limit law from the limits of the characteristic functions, continuous at zero. -/
lemma vec_exist {μ : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))} {X : VH k → ℂ} (X0 : ContinuousAt X 0)
    (h : ∀ t : VH k, Tendsto (fun n => charFun (toH (μ n) : Measure (VH k)) t) atTop (𝓝 (X t))) :
    ∃ ν : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)), ∀ t : VH k, charFun (toH ν : Measure (VH k)) t = X t := by
  have T := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (toH (μ n) : Measure (VH k))) X0 h
  have T' : IsTightMeasureSet {((ρ : ProbabilityMeasure (VH k)) : Measure (VH k)) | ρ ∈ Set.range fun n => toH (μ n)} := by
    convert T using 1
    ext m; simp
  obtain ⟨ν, -, ψ, hψ, Lm⟩ := (isCompact_closure_of_isTightMeasureSet T').tendsto_subseq (x := fun n => toH (μ n)) fun m => subset_closure ⟨m, rfl⟩
  have mm : Measurable (WithLp.ofLp : VH k → _) := (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin k))).measurable
  refine ⟨⟨(ν : Measure (VH k)).map WithLp.ofLp, (Measure.isProbabilityMeasure_map_iff mm.aemeasurable).2 inferInstance⟩, fun t => ?_⟩
  have e : (toH ⟨(ν : Measure (VH k)).map WithLp.ofLp, (Measure.isProbabilityMeasure_map_iff mm.aemeasurable).2 inferInstance⟩ : Measure (VH k)) = ν := by
    change ((ν : Measure (VH k)).map WithLp.ofLp).map (WithLp.toLp 2) = _
    rw [Measure.map_map (WithLp.prod_continuous_toLp 2 ℝ _).measurable mm]
    exact Measure.map_id
  rw [e]
  exact tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 Lm) t) ((h t).comp hψ.tendsto_atTop)

end levy

/-! ### The covariance `(-Δ)⁻¹` -/

lemma c_sph {F : R5 → ℝ} (h : ContDiff ℝ 2 F) : Continuous fun p : S4 => F p := h.continuous.comp continuous_subtypeVal

lemma c_intg {h : S4 → ℝ} (hc : Continuous h) : Integrable h area := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma c_bd {h : S4 → ℝ} (hc : Continuous h) : ∃ D : ℝ, 0 ≤ D ∧ ∀ p, |h p| ≤ D := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨|M|, abs_nonneg _, fun p => (hM p (Set.mem_univ p)).trans (le_abs_self _)⟩

lemma int_ad {g h : S4 → ℝ} (cg : Continuous g) (ch : Continuous h) : ∫ p, (g p + h p) ∂area = ∫ p, g p ∂area + ∫ p, h p ∂area := integral_add (c_intg cg) (c_intg ch)

/-- **The Laplace operator is symmetric.** -/
lemma lap_symm {F G : R5 → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) : ∫ p : S4, F p * -sphLap G p ∂area = ∫ p : S4, G p * -sphLap F p ∂area := by
  set φ : S4 → ℝ := fun p => -sphLap F p + 2 * F p with hφ
  set ψ : S4 → ℝ := fun p => -sphLap G p + 2 * G p with hψ
  have cF := c_sph hF; have cG := c_sph hG
  have lF : Continuous fun p : S4 => sphLap F p := S4.lap_cont hF
  have lG : Continuous fun p : S4 => sphLap G p := S4.lap_cont hG
  have cφ : Continuous φ := lF.neg.add (cF.const_mul 2)
  have cψ : Continuous ψ := lG.neg.add (cG.const_mul 2)
  obtain ⟨A, A0, hA⟩ := c_bd cφ
  obtain ⟨B, B0, hB⟩ := c_bd cψ
  have I : Integrable (fun z : S4 × S4 => green z.1 z.2 * φ z.1 * ψ z.2) (area.prod area) := by
    refine (S4.green_int.mul_const (A * B)).mono' ((S4.green_meas.mul (cφ.comp continuous_fst).measurable).mul (cψ.comp continuous_snd).measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (S4.green_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hB _) (abs_nonneg _) A0) (S4.green_nonneg _ _)
  have a : ∫ q : S4, F q * ψ q ∂area = ∫ q : S4, ∫ p : S4, green p q * φ p * ψ q ∂area ∂area := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    rw [integral_mul_const, (S4.green_all hF q).2]
  have b : ∫ p : S4, G p * φ p ∂area = ∫ p : S4, ∫ q : S4, green p q * φ p * ψ q ∂area ∂area := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← (S4.green_all hG p).2, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    rw [S4.green_symm q p]; ring
  have c := integral_integral_swap (f := fun p q : S4 => green p q * φ p * ψ q) I
  have e1 : ∫ q : S4, F q * ψ q ∂area = ∫ p : S4, F p * -sphLap G p ∂area + ∫ p : S4, 2 * (F p * G p) ∂area := by
    exact (integral_congr_ae (ae_of_all _ fun q => by simp only [hψ]; ring)).trans (int_ad (g := fun p : S4 => F p * -sphLap G p) (h := fun p : S4 => 2 * (F p * G p)) (by fun_prop) (by fun_prop))
  have e2 : ∫ q : S4, G q * φ q ∂area = ∫ p : S4, G p * -sphLap F p ∂area + ∫ p : S4, 2 * (F p * G p) ∂area := by
    exact (integral_congr_ae (ae_of_all _ fun q => by simp only [hφ]; ring)).trans (int_ad (g := fun p : S4 => G p * -sphLap F p) (h := fun p : S4 => 2 * (F p * G p)) (by fun_prop) (by fun_prop))
  linarith

lemma lap_const (c : ℝ) (p : S4) : sphLap (fun _ => c) p = 0 := by unfold sphLap; simp

/-- The integral of `Δ F` is zero. -/
lemma lap_mean {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) : ∫ p : S4, -sphLap F p ∂area = 0 := by
  have h := lap_symm hF (contDiff_const (c := (1:ℝ)))
  simp only [lap_const, neg_zero, mul_zero, integral_zero, one_mul] at h
  exact h.symm

lemma ne0 (p : S4) : (p : R5) ≠ 0 := fun h => by have := p.2; rw [h] at this; simp at this

lemma lap_add {F G : R5 → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (p : S4) : sphLap (fun x => F x + G x) p = sphLap F p + sphLap G p :=
  (S4.ext_smooth hF (ne0 p)).laplacian_add (S4.ext_smooth hG (ne0 p))

lemma lap_smul {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (c : ℝ) (p : S4) : sphLap (fun x => c * F x) p = c * sphLap F p :=
  InnerProductSpace.laplacian_smul c (S4.ext_smooth hF (ne0 p))

lemma lap_sum {k : ℕ} {F : Fin k → R5 → ℝ} (hF : ∀ i, ContDiff ℝ 2 (F i)) (t : Fin k → ℝ) (p : S4) : sphLap (fun x => ∑ i, t i * F i x) p = ∑ i, t i * sphLap (F i) p := by
  have : ∀ s : Finset (Fin k), sphLap (fun x => ∑ i ∈ s, t i * F i x) p = ∑ i ∈ s, t i * sphLap (F i) p := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [lap_const]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [lap_add (contDiff_const.mul (hF i)) (ContDiff.sum fun j _ => contDiff_const.mul (hF j)), lap_smul (hF i), ih]
  exact this _

lemma area_p : 0 < area.real Set.univ := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  exact Measure.toSphere_ne_zero (volume : Measure R5) (Measure.measure_univ_eq_zero.1 h)

/-- The constant is the mean. -/
lemma solve_c {f : S4 → ℝ} {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) {c : ℝ} (h : ∀ p : S4, f p = -sphLap F p + c) : ∫ p, f p ∂area = c * area.real Set.univ := by
  have lF : Continuous fun p : S4 => sphLap F p := S4.lap_cont hF
  simp only [h]
  rw [int_ad (g := fun p => -sphLap F p) (by fun_prop) continuous_const, lap_mean hF, integral_const, smul_eq_mul]; ring

/-- `Δ F` is determined by `f`. -/
lemma solve_u {f : S4 → ℝ} {F F' : R5 → ℝ} (h : Solves f F) (h' : Solves f F') (p : S4) : -sphLap F p = -sphLap F' p := by
  obtain ⟨hF, c, hc⟩ := h
  obtain ⟨hF', c', hc'⟩ := h'
  have e := mul_right_cancel₀ area_p.ne' ((solve_c hF hc).symm.trans (solve_c hF' hc'))
  have := hc p; have := hc' p
  linarith

/-- **`invL` does not depend on the choice.** -/
theorem invL_eq {f g : S4 → ℝ} {F G : R5 → ℝ} (hF : Solves f F) (hG : Solves g G) : invL f g = ∫ p : S4, F p * -sphLap G p ∂area := by
  have h : (∃ F, Solves f F) ∧ ∃ G, Solves g G := ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
  unfold invL
  rw [dite_eq_left h]
  have a := h.1.choose_spec; have b := h.2.choose_spec
  have e1 : ∀ p : S4, h.1.choose p * -sphLap h.2.choose p = h.1.choose p * -sphLap G p := fun p => by rw [solve_u b hG p]
  have e2 : ∀ p : S4, G p * -sphLap h.1.choose p = G p * -sphLap F p := fun p => by rw [solve_u a hF p]
  simp only [e1]
  rw [lap_symm a.1 hG.1]
  simp only [e2]
  exact lap_symm hG.1 hF.1

lemma invL_symm (f g : S4 → ℝ) : invL f g = invL g f := by
  by_cases h : (∃ F, Solves f F) ∧ ∃ G, Solves g G
  · obtain ⟨⟨F, hF⟩, ⟨G, hG⟩⟩ := h
    rw [invL_eq hF hG, invL_eq hG hF, lap_symm hF.1 hG.1]
  · unfold invL
    rw [dite_eq_right h, dite_eq_right fun k => h k.symm]

/-- `Δ(f²) ≥ 2 f Δf`. -/
lemma lap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    2 * (f x * Laplacian.laplacian f x) ≤ Laplacian.laplacian (fun y => f y ^ 2) x := by
  have near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := (h.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have d : fderiv ℝ (fun y => f y ^ 2) =ᶠ[𝓝 x] fun y => (2 * f y) • fderiv ℝ f y := near.mono fun y hy => by
    have := (hy.hasFDerivAt.pow 2).fderiv
    simpa using this
  have g : DifferentiableAt ℝ (fderiv ℝ f) x := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k := (((h.differentiableAt (by norm_num)).hasFDerivAt.const_mul 2).smul g.hasFDerivAt).fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [d.fderiv_eq]
  change fderiv ℝ (fun y => (2 * f y) • fderiv ℝ f y) x = _ at k
  rw [k, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp
  nlinarith [sq_nonneg (fderiv ℝ f x (stdOrthonormalBasis ℝ E i))]

/-- **`∫ F (-Δ F) ≥ 0`.** -/
lemma lap_pos {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) : 0 ≤ ∫ p : S4, F p * -sphLap F p ∂area := by
  have h2 : ContDiff ℝ 2 fun x => F x ^ 2 := hF.pow 2
  have a : ∀ p : S4, -sphLap (fun x => F x ^ 2) p ≤ 2 * (F p * -sphLap F p) := fun p => by
    have h := lap_sq (S4.ext_smooth hF (ne0 p))
    have e : S4.ext F p = F p := by unfold S4.ext; rw [mem_sphere_zero_iff_norm.1 p.2, inv_one, one_smul]
    rw [e] at h
    change 2 * (F p * sphLap F p) ≤ sphLap (fun x => F x ^ 2) p at h
    linarith
  have m : ∫ p : S4, -sphLap (fun x => F x ^ 2) p ∂area ≤ ∫ p : S4, 2 * (F p * -sphLap F p) ∂area := integral_mono (c_intg (S4.lap_cont h2).neg) (c_intg (((c_sph hF).mul (S4.lap_cont hF).neg).const_mul 2)) a
  rw [lap_mean h2, integral_const_mul] at m
  linarith

lemma invL_nn {f : S4 → ℝ} {F : R5 → ℝ} (h : Solves f F) : 0 ≤ invL f f := by
  rw [invL_eq h h]; exact lap_pos h.1

lemma solve_sum {k : ℕ} {f : Fin k → R5 → ℝ} {F : Fin k → R5 → ℝ} (h : ∀ i, Solves (fun p => f i p) (F i)) (t : Fin k → ℝ) :
    Solves (fun p : S4 => ∑ i, t i * f i p) fun x => ∑ i, t i * F i x := by
  choose hF c hc using h
  refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (hF i), ∑ i, t i * c i, fun p => ?_⟩
  rw [lap_sum hF, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by have := hc i p; dsimp only at this; rw [this]; ring

/-- `invL` of a linear combination. -/
lemma invL_sum {k : ℕ} {f : Fin k → R5 → ℝ} (hf : ∀ i, ∃ F, Solves (fun p => f i p) F) (t : Fin k → ℝ) :
    invL (fun p => ∑ i, t i * f i p) (fun p => ∑ i, t i * f i p) = dotProduct t (Matrix.mulVec (covL f) t) := by
  choose F h using hf
  have S := solve_sum h t
  rw [invL_eq S S]
  have hF := fun i => (h i).1
  have e : ∀ p : S4, (∑ i, t i * F i p) * -sphLap (fun x => ∑ i, t i * F i x) p = ∑ i, ∑ j, t i * t j * (F i p * -sphLap (F j) p) := fun p => by
    rw [lap_sum hF, ← Finset.sum_neg_distrib, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ii : ∀ i j, Integrable (fun p : S4 => t i * t j * (F i p * -sphLap (F j) p)) area := fun i j => c_intg (((c_sph (hF i)).mul (S4.lap_cont (hF j)).neg).const_mul _)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
  unfold dotProduct Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ii i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ← invL_eq (h i) (h j)]
  change _ = t i * (invL _ _ * t j)
  ring

lemma solves_ex {f : R5 → ℝ} (hf : ContDiff ℝ 2 f) : ∃ F, Solves (fun p => f p) F := by
  obtain ⟨F, hF, h⟩ := S4.lap_onto (n := 2) le_rfl hf
  exact ⟨F, hF, h⟩

lemma covL_pos {k : ℕ} {f : Fin k → R5 → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) : (covL f).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext i j; exact invL_symm _ _
  · rw [star_trivial, ← invL_sum fun i => solves_ex (hf i)]
    choose F h using fun i => solves_ex (hf i)
    exact invL_nn (solve_sum h t)

/-- A function with `∫ F (-Δ F) = 0` is constant on the sphere. -/
lemma lap_zero {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (z : ∫ p : S4, F p * -sphLap F p ∂area = 0) : ∃ d : ℝ, ∀ p : S4, F p = d := by
  -- the form vanishes against every `G`
  have b : ∀ {G : R5 → ℝ}, ContDiff ℝ 2 G → ∫ p : S4, F p * -sphLap G p ∂area = 0 := fun {G} hG => by
    set β := ∫ p : S4, F p * -sphLap G p ∂area with hβ
    set γ := ∫ p : S4, G p * -sphLap G p ∂area with hγ
    have q : ∀ t : ℝ, 0 ≤ 2 * t * β + t ^ 2 * γ := fun t => by
      have h := lap_pos (hF.add (contDiff_const.mul hG) : ContDiff ℝ 2 fun x => F x + t * G x)
      have e : ∀ p : S4, (F p + t * G p) * -sphLap (fun x => F x + t * G x) p = F p * -sphLap F p + (t * (F p * -sphLap G p) + (t * (G p * -sphLap F p) + t ^ 2 * (G p * -sphLap G p))) := fun p => by
        rw [lap_add hF (contDiff_const.mul hG), lap_smul hG]; ring
      have cF := c_sph hF; have cG := c_sph hG
      have lF : Continuous fun p : S4 => sphLap F p := S4.lap_cont hF
      have lG : Continuous fun p : S4 => sphLap G p := S4.lap_cont hG
      simp only [e] at h
      rw [int_ad (g := fun p : S4 => F p * -sphLap F p) (h := fun p : S4 => t * (F p * -sphLap G p) + (t * (G p * -sphLap F p) + t ^ 2 * (G p * -sphLap G p))) (by fun_prop) (by fun_prop),
        int_ad (g := fun p : S4 => t * (F p * -sphLap G p)) (h := fun p : S4 => t * (G p * -sphLap F p) + t ^ 2 * (G p * -sphLap G p)) (by fun_prop) (by fun_prop),
        int_ad (g := fun p : S4 => t * (G p * -sphLap F p)) (h := fun p : S4 => t ^ 2 * (G p * -sphLap G p)) (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul, integral_const_mul, z, ← lap_symm hF hG] at h
      linarith
    have g0 : 0 ≤ γ := lap_pos hG
    by_contra hb
    have h := q (-β / (γ + 1))
    have e : 2 * (-β / (γ + 1)) * β + (-β / (γ + 1)) ^ 2 * γ = -(β ^ 2 * (γ + 2) / (γ + 1) ^ 2) := by field_simp; ring
    rw [e] at h
    have : 0 < β ^ 2 * (γ + 2) / (γ + 1) ^ 2 := by positivity
    linarith
  -- now `G` with `F = -Δ G + d`
  obtain ⟨G, hG, d, hd⟩ := solves_ex hF
  have hd : ∀ p : S4, F p = -sphLap G p + d := hd
  have cL : Continuous fun p : S4 => -sphLap G p := (S4.lap_cont hG).neg
  have s : ∫ p : S4, (-sphLap G p) ^ 2 ∂area = 0 := by
    have e : ∀ p : S4, F p * -sphLap G p = (-sphLap G p) ^ 2 + d * -sphLap G p := fun p => by rw [hd p]; ring
    have h := b hG
    simp only [e] at h
    rw [int_ad (g := fun p : S4 => (-sphLap G p) ^ 2) (h := fun p : S4 => d * -sphLap G p) (cL.pow 2) (cL.const_mul d), integral_const_mul, lap_mean hG, mul_zero, add_zero] at h
    exact h
  have ae := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) (c_intg (cL.pow 2))).1 s
  have : IsFiniteMeasure (area) := inferInstance
  have op : area.IsOpenPosMeasure := by unfold area; infer_instance
  have ev := (Continuous.ae_eq_iff_eq area (cL.pow 2) continuous_const).1 ae
  refine ⟨d, fun p => ?_⟩
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (congrFun ev p)
  rw [hd p]; linarith

/-- **The covariance is well defined.** -/
theorem inv_facts : InvFacts := by
  refine ⟨fun n hn f hf => S4.lap_onto (n := (n : ℕ∞)) (by exact_mod_cast hn) hf, fun f g F G => invL_eq, invL_symm, fun k f => covL_pos, fun f hf => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨F, hF, c, hc⟩ := solves_ex hf
    rw [invL_eq ⟨hF, c, hc⟩ ⟨hF, c, hc⟩] at h
    obtain ⟨d, hd⟩ := lap_zero hF h
    refine ⟨c, fun p => ?_⟩
    have e : sphLap F p = sphLap (fun _ => d) p := by
      unfold sphLap
      refine InnerProductSpace.laplacian_congr_nhds ?_ |>.eq_of_nhds
      filter_upwards [isOpen_ne.mem_nhds (ne0 p)] with x hx
      exact hd ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
    have := hc p
    rw [e, lap_const] at this
    simpa using this
  · have s : Solves (fun p => f p) fun _ => (0:ℝ) := ⟨contDiff_const, c, fun p => by have := hc p; rw [lap_const]; dsimp only; rw [this]; ring⟩
    rw [invL_eq s s]; simp

/-! ### The law of the vector in a region -/

section region
variable {k : ℕ}

/-- The law of a function of the field with values in any space. -/
lemma site_lawG {l b : ℝ} (hl : 0 < l) (V : Finset Site) (K : Site → Site → ℝ) {X : Type*} [MeasurableSpace X] {Y : (Site → ℝ) → X} (hY : Measurable Y) :
    ∃ μ : ProbabilityMeasure X, ∀ g : X → ℝ, Measurable g → ∫ y, g y ∂(μ : Measure X) = gibbsK (phiSpin l b) K V fun φ => g (Y φ) := by
  refine ⟨⟨(Dom.law (nphi_law (mu := 2 * b) hl) K V : Measure (Site → ℝ)).map Y, (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance⟩, fun g hg => ?_⟩
  change ∫ y, g y ∂(Dom.law (nphi_law (mu := 2 * b) hl) K V : Measure (Site → ℝ)).map Y = _
  rw [integral_map hY.aemeasurable hg.aestronglyMeasurable, ← (good_phi hl b).same.1]
  exact Dom.law_ev _ _ (F := fun φ => g (Y φ)) (hg.comp hY)

/-- The combination `∑ t_i f_i`. -/
noncomputable def mix (f : Fin k → R5 → ℝ) (t : VH k) (p : R5) : ℝ := ∑ i, t.snd i * f i p

lemma psi_mix (J a : ℝ) (V : Finset Site) (u : Site → ℝ) (f : Fin k → R5 → ℝ) (t : VH k) (φ : Site → ℝ) :
    ∑ i, t.snd i * psiL J a V u (fun p => f i p) φ = psiL J a V u (fun p => mix f t p) φ := by
  unfold psiL mix
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

lemma ampY_meas (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) : Measurable (ampY l J a V u) := by
  unfold ampY ampL chiL; fun_prop

lemma psiL_meas (J a : ℝ) (V : Finset Site) (u : Site → ℝ) (f : S4 → ℝ) : Measurable (psiL J a V u f) := by
  unfold psiL ampL chiL; fun_prop

lemma vecU_meas (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) (f : Fin k → R5 → ℝ) : Measurable (vecU l J a V u f) :=
  (ampY_meas l J a V u).prodMk ((WithLp.measurable_toLp 2 (Fin k → ℝ)).comp (measurable_pi_iff.2 fun _ => psiL_meas J a V u _))

/-- `sinU` is zero for all `f`. -/
lemma sinU_zero {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (V : Finset Site) : sinU l b J a m u s f V = 0 := by
  unfold sinU
  simp only [obsU]
  have := site_sin (b := b) hl J0 a0 V (2 - m) (rhoU l J a V u s f)
  rwa [sub_sub_cancel] at this

/-- `μ` is the law of the vector in the region `V`. -/
def IsLawV (l b J a m : ℝ) (u : Site → ℝ) (f : Fin k → R5 → ℝ) (V : Finset Site) (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ, Measurable g → ∫ y, g y ∂(μ : Measure (ℝ × EuclideanSpace ℝ (Fin k))) = meanU l b J a m u f g V

/-- The characteristic function of the vector is `cosU` of the combination. -/
lemma char_reg {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) {u : Site → ℝ} {f : Fin k → R5 → ℝ} {V : Finset Site} {μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))}
    (h : IsLawV l b J a m u f V μ) (t : VH k) : charFun (toH μ : Measure (VH k)) t = ((cosU l b J a m u t.fst (fun p => mix f t p) V : ℝ) : ℂ) := by
  have e : ∀ φ, t.fst * (vecU l J a V u f φ).1 + ∑ i, t.snd i * (vecU l J a V u f φ).2 i = t.fst * ampY l J a V u φ + psiL J a V u (fun p => mix f t p) φ := fun φ => by
    rw [← psi_mix]; rfl
  rw [toH_char, h _ (by fun_prop), h _ (by fun_prop)]
  unfold meanU
  simp only [e]
  have s := sinU_zero (b := b) (m := m) hl J0 a0 u t.fst (fun p => mix f t p) V
  unfold sinU at s
  rw [s, Complex.ofReal_zero, zero_mul, add_zero]
  rfl

end region

/-! ### The limit law -/

instance quartP_prob (κ : ℝ) : IsProbabilityMeasure (quartP κ) := inferInstanceAs (IsProbabilityMeasure (muL κ))

instance limitP_prob (κ : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) : IsProbabilityMeasure (limitP κ f) := by unfold limitP; infer_instance

lemma muL_sin (κ r : ℝ) : ∫ y, Real.sin (r * y) ∂muL κ = 0 := by
  have h : ∫ y, Real.sin (r * y) * quartL κ y = 0 := by
    have e := integral_neg_eq_self (fun y => Real.sin (r * y) * quartL κ y) volume
    have o : ∀ y, Real.sin (r * -y) * quartL κ (-y) = -(Real.sin (r * y) * quartL κ y) := fun y => by
      have : quartL κ (-y) = quartL κ y := by unfold quartL; congr 2; ring
      rw [this, mul_neg, Real.sin_neg, neg_mul]
    simp only [o, integral_neg] at e
    linarith
  rw [muL_int]; unfold meanL; rw [h, zero_div]

lemma quartP_char (κ r : ℝ) : charFun (quartP κ) r = ((meanL κ fun y => Real.cos (r * y) : ℝ) : ℂ) := by
  change charFun (muL κ) r = _
  have c1 : Continuous fun y : ℝ => Real.cos (r * y) := by fun_prop
  have c2 : Continuous fun y : ℝ => Real.sin (r * y) := by fun_prop
  have i1 : Integrable (fun y : ℝ => ((Real.cos (r * y) : ℝ) : ℂ)) (muL κ) :=
    ((integrable_const (1:ℝ)).mono' c1.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).ofReal
  have i2 : Integrable (fun y : ℝ => ((Real.sin (r * y) : ℝ) : ℂ) * Complex.I) (muL κ) :=
    ((integrable_const (1:ℝ)).mono' c2.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).ofReal.mul_const _
  have e : ∀ y : ℝ, Complex.exp (r * y * Complex.I) = ((Real.cos (r * y) : ℝ) : ℂ) + ((Real.sin (r * y) : ℝ) : ℂ) * Complex.I := fun y => by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [charFun_apply_real]
  simp only [e]
  rw [integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, muL_sin, muL_int]
  simp

/-- The characteristic function of the limit law. -/
lemma limitP_char (κ : ℝ) {k : ℕ} {f : Fin k → R5 → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (t : VH k) :
    charFun (toH ⟨limitP κ f, inferInstance⟩ : Measure (VH k)) t = ((Real.exp (-(invL (fun p => mix f t p) fun p => mix f t p) / 2) * meanL κ fun y => Real.cos (t.fst * y) : ℝ) : ℂ) := by
  change charFun (((quartP κ).prod (multivariateGaussian 0 (covL f))).map (WithLp.toLp 2)) t = _
  rw [charFun_prod, charFun_multivariateGaussian (covL_pos hf), Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
  have e : invL (fun p : S4 => mix f t p) (fun p => mix f t p) = dotProduct t.ofLp.2.ofLp (Matrix.mulVec (covL f) t.ofLp.2.ofLp) := invL_sum (fun i => solves_ex (hf i)) fun i => t.snd i
  rw [e]
  change _ * charFun (quartP κ) t.fst = _
  rw [quartP_char]
  congr 2
  rw [inner_zero_right]
  push_cast
  ring

/-! ### All test functions, from `LawU` -/

theorem lawAll_of {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {u : ℕ → Site → ℝ} {m : ℕ → ℝ} {κ : ℝ} (h : LawU l b J a N u m κ) : LawAll l b J a N u m κ := by
  intro f hf s
  obtain ⟨F, hF, c, hc⟩ := S4.lap_onto (n := 3) (by norm_num) hf
  have S : Solves (fun p => f p) F := ⟨hF.of_le (by norm_num), c, hc⟩
  have e : (fun p : S4 => f p) = fun p : S4 => -sphLap F p + c := funext hc
  rw [invL_eq S S, e]
  exact h F hF c s

/-- **Convergence in law, uniformly in the region.** -/
theorem vec_unif {l b J a : ℕ → ℝ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) {N : ℕ → ℕ} {u : ℕ → Site → ℝ} {m : ℕ → ℝ} {κ : ℝ} (h : LawAll l b J a N u m κ)
    {k : ℕ} {f : Fin k → R5 → ℝ} (hf : ∀ i, ContDiff ℝ 3 (f i)) (G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |meanU (l n) (b n) (J n) (a n) (m n) (u n) f G Λ - ∫ x, G x ∂limitP κ f| < ε := by
  refine unif (N := N) (F := fun n Λ => meanU (l n) (b n) (J n) (a n) (m n) (u n) f G Λ) (fun Λ sub => ?_) ε0
  choose μ hμ using fun n => site_lawG (b := b n) (hl n) (Λ n) (siteK (J n) (a n) (m n)) (vecU_meas (l n) (J n) (a n) (Λ n) (u n) f)
  refine (vec_levy (μ := μ) (ν := ⟨limitP κ f, inferInstance⟩) (fun t => ?_) G).congr fun n => hμ n _ G.continuous.measurable
  rw [limitP_char κ (fun i => (hf i).of_le (by norm_num))]
  simp only [fun n => char_reg (hl n) (J0 n) (a0 n) (hμ n) t]
  refine (Complex.continuous_ofReal.tendsto _).comp (Metric.tendsto_nhds.2 fun ε ε0 => ?_)
  have M : ContDiff ℝ 3 (mix f t) := ContDiff.sum fun i _ => contDiff_const.mul (hf i)
  filter_upwards [(h _ M t.fst).1 ε ε0] with n hn
  exact (hn (Λ n) (sub n)).1

/-! ### The infinite lattice at a fixed `n` -/

/-- What is needed at a fixed `n`: `cosU` converges for all bounded functions, and the second moments are bounded. -/
def LimD (l b J a m : ℝ) (w : Site → ℝ) : Prop :=
  ∃ (U K v : ℝ) (V0 : Finset Site), 0 ≤ U ∧ 0 < v ∧ m ≤ 2 ∧ (∀ x, |w x| ≤ U) ∧ (∀ V, V0 ⊆ V → v ≤ volL a V ∧ SV l b J a (2 - m) V ≤ K) ∧
    ∀ (f : S4 → ℝ) (D : ℝ), 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ s : ℝ, ∃ X : ℝ, Tendsto (cosU l b J a m w s f) atTop (𝓝 X)

/-- The characteristic function is close to one near zero. -/
lemma near_one {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (hm : m ≤ 2) {w : Site → ℝ} {U K v : ℝ} (U0 : 0 ≤ U) (v0 : 0 < v) (hw : ∀ x, |w x| ≤ U) {V : Finset Site} (hv : v ≤ volL a V) (hK : SV l b J a (2 - m) V ≤ K)
    {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (s : ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    |cosU l b J a m w s f V - 1| ≤ (|s| * (√√(lamL l J) / v) * U + D * (1 + U * U)) ^ 2 * K / δ + δ := by
  have V1 : 0 < volL a V := v0.trans_le hv
  have m0 : ∀ x, 0 ≤ vS a x := fun x => by rw [vS_ms]; exact (ms_pos a0 x).le
  have q0 := Real.sqrt_nonneg √(lamL l J)
  have r : ∀ x, |rhoU l J a V w s f x - 0| ≤ |s| * (√√(lamL l J) / v) * U + D * (1 + U * U) := fun x => by
    have e : rhoU l J a V w s f x - 0 = s * (√√(lamL l J) / volL a V) * w x + (f (stereo fun i => a * x i) + -((∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * w z)) / volL a V * w x)) := by unfold rhoU rhoL; ring
    have s1 : |∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * w z)| ≤ D * U * volL a V := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : volL a V = ∑ z ∈ V, vS a z := rfl
      rw [this, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (m0 z), mul_comm (D * U)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _) (hw z) (abs_nonneg _) D0) (m0 z)
    have s2 : |(∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * w z)) / volL a V| ≤ D * U := by
      rw [abs_div, abs_of_pos V1, div_le_iff₀ V1]; exact s1
    have s3 : |s * (√√(lamL l J) / volL a V) * w x| ≤ |s| * (√√(lamL l J) / v) * U := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg q0 V1.le)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left q0 v0 hv) (abs_nonneg s)) (hw x) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg q0 v0.le))
    have s4 : |-((∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * w z)) / volL a V * w x)| ≤ D * U * U := by
      rw [abs_neg, abs_mul]; exact mul_le_mul s2 (hw x) (abs_nonneg _) (mul_nonneg D0 U0)
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add s3 ((abs_add_le _ _).trans ((add_le_add (hf _) s4).trans (le_of_eq (by ring)))))
  have k := site_cos (b := b) hl J0 a0 V (2 - m) (rhoU l J a V w s f) (fun _ => 0) δ0
  have k2 := QM_abs (b := b) hl J0 a0 (ρ := fun x => rhoU l J a V w s f x - 0) r (A := 2 - m) (by linarith) V
  unfold QM at k2
  have one : gibbsK (phiSpin l b) (siteK J a (2 - (2 - m))) V (fun φ => Real.cos (Lf J a V (fun _ => 0) φ)) = 1 := by
    obtain ⟨μ, hμ⟩ := site_lawG (b := b) hl V (siteK J a (2 - (2 - m))) (measurable_id (α := Site → ℝ))
    have h := hμ (fun _ => 1) measurable_const
    have z : ∀ φ, Lf J a V (fun _ => 0) φ = 0 := fun φ => by unfold Lf; simp
    simp only [z, Real.cos_zero, ← h]; simp
  rw [one] at k
  rw [sub_sub_cancel] at k k2
  unfold cosU
  simp only [obsU]
  exact k.trans (add_le_add (div_le_div_of_nonneg_right (k2.trans (mul_le_mul_of_nonneg_left hK (sq_nonneg _))) δ0.le) le_rfl)

/-- **The laws converge on the infinite lattice.** -/
theorem vec_inf {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) {w : Site → ℝ} (H : LimD l b J a m w) {k : ℕ} {f : Fin k → R5 → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∃ ν : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)), ∀ G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (meanU l b J a m w f G) atTop (𝓝 (∫ x, G x ∂(ν : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) := by
  obtain ⟨U, K, v, V0, U0, v0, hm, hw, hV, ex⟩ := H
  choose D D0 hD using fun i => c_bd ((hf i).comp continuous_subtypeVal : Continuous fun p : S4 => f i p)
  set Dt : VH k → ℝ := fun t => ∑ i, |t.snd i| * D i with hDt
  have Dt0 : ∀ t, 0 ≤ Dt t := fun t => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (D0 i)
  have Db : ∀ t (p : S4), |mix f t p| ≤ Dt t := fun t p => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD i p) (abs_nonneg _)
  choose X hX using fun t : VH k => ex (fun p => mix f t p) (Dt t) (Dt0 t) (Db t) t.fst
  set η : VH k → ℝ := fun t => |t.fst| * (√√(lamL l J) / v) * U + Dt t * (1 + U * U) with hη
  have near : ∀ (t : VH k) {δ : ℝ}, 0 < δ → |X t - 1| ≤ η t ^ 2 * K / δ + δ := fun t δ δ0 => by
    refine le_of_tendsto ((hX t).sub_const 1).abs ?_
    filter_upwards [eventually_ge_atTop V0] with V h
    exact near_one hl J0 a0 hm U0 v0 hw (hV V h).1 (hV V h).2 (Dt0 t) (Db t) t.fst δ0
  have ηc : Continuous η := by simp only [hη, hDt]; fun_prop
  have η0 : η 0 = 0 := by simp [hη, hDt]
  have X0 : X 0 = 1 := by
    have : |X 0 - 1| ≤ 0 := le_of_forall_pos_le_add fun δ δ0 => by simpa [η0] using near 0 δ0
    linarith [abs_nonpos_iff.1 this]
  have Xc : ContinuousAt X 0 := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    have c : Continuous fun t => η t ^ 2 * K / (ε / 2) + ε / 2 := by fun_prop
    have h := c.tendsto 0
    rw [η0] at h
    filter_upwards [h.eventually_lt_const (show (0:ℝ) ^ 2 * K / (ε / 2) + ε / 2 < ε by simp; linarith)] with t ht
    rw [Real.dist_eq, X0]
    exact (near t (half_pos ε0)).trans_lt ht
  choose μ hμ using fun V : Finset Site => site_lawG (b := b) hl V (siteK J a m) (vecU_meas l J a V w f)
  have ch : ∀ {Λ : ℕ → Finset Site}, Tendsto Λ atTop atTop → ∀ t : VH k, Tendsto (fun j => charFun (toH (μ (Λ j)) : Measure (VH k)) t) atTop (𝓝 ((X t : ℝ) : ℂ)) := fun {Λ} hΛ t => by
    simp only [fun j => char_reg hl J0 a0 (hμ (Λ j)) t]
    exact (Complex.continuous_ofReal.tendsto _).comp ((hX t).comp hΛ)
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  obtain ⟨ν, hν⟩ := vec_exist (μ := fun j => μ (Λ j)) (X := fun t => ((X t : ℝ) : ℂ)) (Complex.continuous_ofReal.continuousAt.comp Xc) (ch hΛ)
  refine ⟨ν, fun G => tendsto_of_seq_tendsto fun Λ hΛ => ?_⟩
  refine (vec_levy (μ := fun j => μ (Λ j)) (ν := ν) (fun t => ?_) G).congr fun j => hμ (Λ j) _ G.continuous.measurable
  rw [hν t]; exact ch hΛ t

/-- **Convergence in law**, from the characteristic functions. -/
theorem lawVec_of {l b J a : ℕ → ℝ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) {N : ℕ → ℕ} {u : ℕ → Site → ℝ} {m : ℕ → ℝ} {κ : ℝ} (h : LawAll l b J a N u m κ)
    (H : ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (m n) (u n)) : LawVec l b J a N u m κ := by
  classical
  intro k f hf
  have cl := fun G ε (ε0 : 0 < ε) => vec_unif hl J0 a0 h hf G ε0
  refine ⟨inferInstance, cl, ?_⟩
  set P : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)) → Prop := fun n ν =>
    ∀ G : BoundedContinuousFunction (ℝ × EuclideanSpace ℝ (Fin k)) ℝ, Tendsto (meanU (l n) (b n) (J n) (a n) (m n) (u n) f G) atTop (𝓝 (∫ x, G x ∂(ν : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) with hP
  have ev : ∀ᶠ n in atTop, ∃ ν, P n ν := H.mono fun n hn => vec_inf (hl n) (J0 n) (a0 n) hn fun i => (hf i).continuous
  set ν : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)) := fun n => if h : ∃ ν, P n ν then h.choose else ⟨limitP κ f, inferInstance⟩ with hν
  have hP' : ∀ᶠ n in atTop, P n (ν n) := ev.mono fun n hn => by
    have e : ν n = hn.choose := dite_eq_left hn
    rw [e]; exact hn.choose_spec
  refine ⟨ν, hP', fun G => Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  filter_upwards [hP', cl G (ε / 2) (half_pos ε0)] with n h1 h2
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ((h1 G).sub_const _).abs ?_) (half_lt_self ε0)
  filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le

/-! ### The theorem -/

/-- `light_paper` together with what is needed for the infinite lattice at a fixed `n`.  The proof is the one of `light_paper`, with the last part of each step kept for all test functions at once. -/
theorem paper_lim {l b J a : ℕ → ℝ} (s : SeqInf l b J a) : ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    -- (b), the lowest mode tends to one
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
    -- (a) and (b), the masses and the laws
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ (LawU l b J a N u M2 κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (M2 n) (u n))) ∧
    -- (c)
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ κ : ℝ, LawU l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) ((c n + κ) * √(lamL (l n) (J n))) (u n) := by
  have I0 := I4_pos
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (L0 n)
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp (inf_lam s).1; rw [Real.sqrt_zero] at h; exact h
  obtain ⟨N, w, σ, U, e, size, s1, B1, U0, ev, σt, et, one, core⟩ := full_core s
  have m0 : ∀ n x, 0 ≤ vS (a n) x := fun n x => by rw [vS_ms]; exact (ms_pos (a0 n) x).le
  have t0 : ∀ n x, 0 ≤ vS (a n) x * (w n x - 1) ^ 2 := fun n x => mul_nonneg (m0 n x) (sq_nonneg _)
  have sone : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (w n x - 1) ^ 2 := one.mono fun n h => summable_of_sum_le (t0 n) h
  -- in `L¹`
  set δ : ℕ → ℝ := fun n => √((I4 + 1) * e n) with hδ
  have dt : Tendsto δ atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto _).comp (et.const_mul (I4 + 1)); rw [mul_zero, Real.sqrt_zero] at h; exact h
  have one1 : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n := by
    obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
    filter_upwards [one, s.lim.eventually_le_const a20] with n h1 h2 S
    refine Real.le_sqrt_of_sq_le ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => √(vS (a n) x)) fun x => √(vS (a n) x) * |w n x - 1|
    have c1 : ∀ x, √(vS (a n) x) * (√(vS (a n) x) * |w n x - 1|) = vS (a n) x * |w n x - 1| := fun x => by rw [← mul_assoc, Real.mul_self_sqrt (m0 n x)]
    have c2 : ∀ x, (√(vS (a n) x) * |w n x - 1|) ^ 2 = vS (a n) x * (w n x - 1) ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (m0 n x), sq_abs]
    simp only [c1, c2, Real.sq_sqrt (m0 n _)] at cs
    refine cs.trans ?_
    have h3 : ∑ x ∈ S, vS (a n) x ≤ I4 + 1 := by simp only [vS_ms]; exact (hv (a n) (a0 n) h2 S).1
    exact mul_le_mul h3 (h1 S) (Finset.sum_nonneg fun x _ => t0 n x) (by positivity)
  have wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U := ev.mono fun n h => h.2
  -- the laws
  have lawU : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → LawU l b J a N w m κ := fun κ m mt law F hF c t => by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    obtain ⟨D, D0, hD⟩ := gLap_bd hF
    have fD : ∀ p : S4, |(fun p : S4 => -sphLap F p + c) p| ≤ D + |c| := fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)
    have D0' : 0 ≤ D + |c| := by positivity
    set X := Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (t * y) with hX
    have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - X| < ε := fun ε ε0 => by
      filter_upwards [(H.modes F hF c t).1 (ε / 2) (half_pos ε0), close_seq s1 B1 U0 wU dt one1 mt hS (d := (ε / 4) ^ 2 / (t ^ 2 + 1)) (by positivity)] with n h1 h2 Λ hΛ
      have q1 := (h1 Λ hΛ).1
      have q2 := site_cos (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (rhoL (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (by positivity : 0 < ε / 4)
      have e1 : (fun x => rhoU (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x - rhoL (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x) = fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1) := by
        ext x; unfold rhoU; ring
      rw [e1] at q2
      change _ ≤ QM (l n) (b n) (J n) (a n) (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1)) (2 - m n) Λ / (ε / 4) + ε / 4 at q2
      rw [QM_smul (hl n) (J0 n) (a0 n), sub_sub_cancel] at q2
      have e2 : (t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) ^ 2 = t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2) := by rw [mul_pow, div_pow, Real.sq_sqrt (r0 n).le]
      rw [e2, mul_assoc] at q2
      have q3 : t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ) / (ε / 4) ≤ ε / 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left (h2 Λ hΛ) (sq_nonneg t)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε / 4)]
      have q4 : |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ| ≤ ε / 4 + ε / 4 := by
        unfold cosU cosL
        simp only [obsU, obs]
        linarith
      have := abs_sub_le (cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) (cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) X
      linarith
    have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c) atTop (𝓝 L) := by
      filter_upwards [lim_all' s1 B1 mt hS, ev, mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1] with n h1 h2 h3 h4 h5
      refine limU (V0 := cube (N n)) (K := ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n))) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2 (fun V hV => ?_) (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2) D0' fD t
      have v0 : 0 < volL (a n) V := by linarith [(h5 V hV).1]
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V hV).2 2) (sq_nonneg _) kp.le) (r0 n).le
    refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
    · unfold sinU
      simp only [obsU]
      have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c)
      rwa [sub_sub_cancel] at this
    · refine ⟨fun n => limUnder atTop (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
      have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
      filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le
  -- the same, with what is needed at a fixed `n`
  have lawU' : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) →
      LawU l b J a N w m κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (m n) (w n) := fun κ m mt law => ⟨lawU κ m mt law, by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    filter_upwards [lim_all' s1 B1 mt hS, ev, mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1] with n h1 h2 h3 h4 h5
    have hK : ∀ V, cube (N n) ⊆ V → SV (l n) (b n) (J n) (a n) (2 - m n) V ≤ ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n)) := fun V hV => by
      have v0 : 0 < volL (a n) V := by linarith [(h5 V hV).1]
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V hV).2 2) (sq_nonneg _) kp.le) (r0 n).le
    exact ⟨U, _, I4 / 2, cube (N n), U0, half_pos I0, h3, h2.2, fun V hV => ⟨(h5 V hV).1, hK V hV⟩, fun f D D0 hf t =>
      limU (V0 := cube (N n)) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2 hK (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2) D0 hf t⟩⟩
  refine ⟨N, w, σ, size, ev.mono fun n h => h.1, σt, sone, squeeze_zero' (.of_forall fun n => tsum_nonneg (t0 n)) (by filter_upwards [one, sone] with n h1 h2 using h2.tsum_le_of_sum_le h1) et,
    fun r ε ε0 => lowInf_unif s U0 ev σt dt one1 r ε0, fun κ => ?_, ?_⟩
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 κ
    have mt : ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using Mt.add (rt.const_mul θ)
    obtain ⟨C, I⟩ := ir_unif
    obtain ⟨R, a₁, R0, a10, lip⟩ := mass_lip I
    have sm := fun θ : ℝ => (core (κ + θ) _ (mt θ) (law θ)).avg (fun y => y ^ 2) (by fun_prop) sq_growth
    have smW : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqU (l n) (b n) (J n) (a n) (M n + θ * √(lamL (l n) (J n))) (w n) Λ - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 => by
      set ς := meanL (κ + θ) fun y => y ^ 2 with hς
      have ς0 : 0 < ς := by rw [hς, meanL_eq]; exact qav_pos I0 _
      -- `η` and `d`
      set η := min 1 (ε / (16 * (ς + 1))) with hη
      have η0 : 0 < η := lt_min one_pos (by positivity)
      have η1 : η ≤ 1 := min_le_left _ _
      have η2 : η * (ς + 1) ≤ ε / 16 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
        field_simp
      have hS := (law θ (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
      set d := min 1 (ε / 16) / (1 + 1 / η) with hd
      have i0 : 0 < 1 + 1 / η := by positivity
      have d0 : 0 < d := div_pos (lt_min one_pos (by positivity)) i0
      have dd : (1 + 1 / η) * d = min 1 (ε / 16) := by rw [hd]; field_simp
      filter_upwards [sm θ (min 1 (ε / 4)) (lt_min one_pos (by positivity)), close_seq s1 B1 U0 wU dt one1 (mt θ) hS d0] with n h1 h2 Λ hΛ
      have k1 := h1 Λ hΛ; have k2 := h2 Λ hΛ
      set m := M n + θ * √(lamL (l n) (J n)) with hm
      change |sqL (l n) (b n) (J n) (a n) m Λ - ς| < _ at k1
      have g0 : 0 ≤ √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 := by positivity
      have e1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m) (hl n) (J0 n) (a0 n) Λ
      have e2 := sqU_QM (b := b n) (A := 2 - m) (hl n) (J0 n) (a0 n) (w n) Λ
      rw [sub_sub_cancel] at e1 e2
      have p1 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (fun _ => 1) (fun x => w n x - 1) η0) g0
      have p2 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (w n) (fun x => -1 * (w n x - 1)) η0) g0
      have f1 : (fun x => (1:ℝ) + (w n x - 1)) = w n := by ext x; ring
      have f2 : (fun x => w n x + -1 * (w n x - 1)) = fun _ => 1 := by ext x; ring
      rw [f1] at p1
      rw [f2, QM_smul (hl n) (J0 n) (a0 n)] at p2
      change _ ≤ _ * ((1 + η) * SV (l n) (b n) (J n) (a n) (2 - m) Λ + _) at p1
      change _ * SV (l n) (b n) (J n) (a n) (2 - m) Λ ≤ _ at p2
      set g := √(lamL (l n) (J n)) / volL (a n) Λ ^ 2
      set S := SV (l n) (b n) (J n) (a n) (2 - m) Λ
      set Q := QM (l n) (b n) (J n) (a n) (w n) (2 - m) Λ
      set q := QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m) Λ
      have k3 : (1 + 1 / η) * (g * q) ≤ min 1 (ε / 16) := dd ▸ mul_le_mul_of_nonneg_left k2 i0.le
      have j1 := min_le_left 1 (ε / 16); have j2 := min_le_right 1 (ε / 16)
      have j3 := min_le_left 1 (ε / 4); have j4 := min_le_right 1 (ε / 4)
      rw [e1] at k1
      rw [e2]
      have k4 := abs_lt.1 k1
      have p1' : g * Q ≤ g * S + η * (g * S) + (1 + 1 / η) * (g * q) := by linarith
      have p2' : g * S ≤ g * Q + η * (g * Q) + (1 + 1 / η) * (g * q) := by linarith
      have S1 : g * S ≤ ς + 1 := by linarith
      have S2 := mul_le_mul_of_nonneg_left S1 η0.le
      have Q1 : g * Q ≤ 3 * (ς + 1) := by
        have := mul_le_mul_of_nonneg_right η1 (by linarith : 0 ≤ ς + 1)
        linarith
      have Q2 := mul_le_mul_of_nonneg_left Q1 η0.le
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨m, ex, near⟩ := exact_coreW (b := b) (N := N) hl J0 a0 s.lim (fun θ => (mt θ).eventually_le_const two_pos) (by
      filter_upwards [s.lim.eventually_le_const a10, (mt (-1)).eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n h1 h2
      exact ⟨R, 3, R0, by linarith, fun V A0 h h3 => lip V (hl n) (s.crit n) (a0 n) h1 A0 h h3⟩) sm (ev.mono fun n h x => ⟨h.1.nonneg x, (le_abs_self _).trans (h.2 x)⟩) smW
    obtain ⟨m0, h⟩ := near_seq s1 rt Mt law near
    refine ⟨m, m0, ex, lawU' κ m m0 ?_⟩
    simpa only [zero_mul, add_zero] using (h 0).2
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 0
    have e1 : ∀ (κ : ℝ) n, (M n / √(lamL (l n) (J n)) + κ) * √(lamL (l n) (J n)) = M n + κ * √(lamL (l n) (J n)) := fun κ n => by have := r0 n; field_simp
    refine ⟨fun n => M n / √(lamL (l n) (J n)), Mt.congr fun n => (div_mul_cancel₀ _ (r0 n).ne').symm, fun κ => ?_⟩
    simp only [e1]
    refine lawU' κ _ (by simpa using Mt.add (rt.const_mul κ)) ?_
    have := law κ
    rwa [zero_add] at this

/-- **Theorem `thm:light`, for all test functions of class `C³` and with convergence in law.** -/
theorem light_all : LightAll := by
  intro l b J a s
  obtain ⟨N, u, τ, h1, h2, h3, h4, h5, h6, h7, c, h8, h9⟩ := paper_lim s
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have V : ∀ {m : ℕ → ℝ} {κ : ℝ}, (LawU l b J a N u m κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (m n) (u n)) → LawAll l b J a N u m κ ∧ LawVec l b J a N u m κ := fun h =>
    ⟨lawAll_of h.1, lawVec_of s.quartic J0 s.pos (lawAll_of h.1) h.2⟩
  refine ⟨N, u, τ, h1, h2, h3, h4, h5, h6, fun κ => ?_, c, h8, fun κ => V (h9 κ)⟩
  obtain ⟨M2, a1, a2, a3⟩ := h7 κ
  exact ⟨M2, a1, a2, V a3⟩

/-- `LightPaper` for all test functions of class `C³`, from the theorem `light_paper` alone. -/
theorem light_paper_all : ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧ (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawAll l b J a N u M2 κ) ∧
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ κ : ℝ, LawAll l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ := by
  intro l b J a s
  obtain ⟨N, u, τ, h1, h2, -, -, -, -, h7, c, h8, h9⟩ := light_paper l b J a s
  refine ⟨N, u, τ, h1, h2, fun κ => ?_, c, h8, fun κ => lawAll_of (h9 κ)⟩
  obtain ⟨M2, a1, a2, a3⟩ := h7 κ
  exact ⟨M2, a1, a2, lawAll_of a3⟩

end FlatTriviality
