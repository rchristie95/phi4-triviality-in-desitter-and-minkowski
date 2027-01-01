import RealTime.KmsDSF
import RealTime.KmsMinkF

/-!
# The vectors of test functions are in the domain of the generator

`strong_deriv`: weak differentiability on a total set gives strong differentiability.  `ds_gen`, `mink_gen`: `s ↦ U(s) φ(f)Ω` is differentiable at `0`, for the observer in de Sitter space and the boosts of a
wedge of Minkowski space and `f` in the patch or wedge.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix

namespace RealTime.Kms

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem strong_deriv {V : ℝ → K →L[ℂ] K} (hV : UGroup V) {x y : K} (c : Continuous fun s => V s y) {A : Set K} (d : Dense (Submodule.span ℂ A : Set K))
    (h : ∀ a ∈ A, ∀ s, HasDerivAt (fun s => inner ℂ a (V s x)) (inner ℂ a (V s y)) s) : HasDerivAt (fun s => V s x) y 0 := by
  have e : ∀ s, V s x = x + ∫ r in (0 : ℝ)..s, V r y := fun s => by
    rw [← sub_eq_iff_eq_add']
    refine d.eq_of_inner_right ℂ fun a ha => ?_
    have k : ∀ a ∈ A, inner ℂ a (V s x - x) = inner ℂ a (∫ r in (0 : ℝ)..s, V r y) := fun a ha => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun r _ => h a ha r) ((continuous_const.inner c).intervalIntegrable _ _)
      have h2 := (innerSL ℂ a).intervalIntegral_comp_comm (c.intervalIntegrable (μ := volume) 0 s)
      simp only [innerSL_apply_apply] at h2
      rw [inner_sub_right, ← h2, h1, hV.zero]; rfl
    have ha' : a ∈ Submodule.span ℂ A := ha
    induction ha' using Submodule.span_induction with
    | mem x hx => exact k x hx
    | zero => simp
    | add x y hx' hy' hx hy => rw [inner_add_left, inner_add_left, hx hx', hy hy']
    | smul c x hx' hx => rw [inner_smul_left, inner_smul_left, hx hx']
  have i := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ := volume) 0 0) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have z : V 0 y = y := by rw [hV.zero]; rfl
  rw [z] at i
  exact (i.const_add x).congr_of_eventuallyEq (Eventually.of_forall e)

end

section
variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {a : ℝ}

/-- Weak derivatives of a family of vectors. -/
theorem fam_deriv {g g' : ℂ → P → ℂ} (ha : 0 ≤ a) (F : Fam μ a g) (F' : Fam μ a g') (d : ∀ p, ∀ s : ℝ, HasDerivAt (fun s : ℝ => g s p) (g' s p) s) (χ : Lp ℂ 2 μ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => inner ℂ χ (vec μ g s)) (inner ℂ χ (vec μ g' s)) s := by
  have st : ∀ s : ℝ, (s : ℂ) ∈ strip a := fun s => ⟨by simp, by simpa using ha⟩
  have e : ∀ s : ℝ, inner ℂ χ (vec μ g s) = ∫ p, g s p * conj (χ p) ∂μ := fun s => vec_ip χ (F.mem (st s))
  simp only [e]
  rw [vec_ip χ (F'.mem (st s))]
  have mc : AEStronglyMeasurable (fun p => conj (χ p)) μ := continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable χ)
  have c2 : Integrable (fun p => ‖χ p‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable χ)).1 (Lp.memLp χ)
  obtain ⟨M, hM, b⟩ := F.bound |s|
  obtain ⟨M', hM', b'⟩ := F'.bound (|s| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ) (F := fun (s : ℝ) p => g s p * conj (χ p)) (F' := fun (s : ℝ) p => g' s p * conj (χ p))
    (bound := fun p => M' p ^ 2 + ‖χ p‖ ^ 2) (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun r => (F.meas r (st r)).mul mc) ?_ ((F'.meas s (st s)).mul mc)
    (ae_of_all _ fun p r hr => ?_) (hM'.add c2) (ae_of_all _ fun p r _ => (d p r).mul_const _)).2
  · refine (hM.add c2).mono' ((F.meas s (st s)).mul mc) (ae_of_all _ fun p => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact amgm (norm_nonneg _) (b s (st s) (by simp) p) (norm_nonneg _) le_rfl
  · rw [norm_mul, RCLike.norm_conj]
    refine amgm (norm_nonneg _) (b' r (st r) ?_ p) (norm_nonneg _) le_rfl
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have := abs_sub_abs_le_abs_sub r s
    simp only [ofReal_re]; linarith

end

/-! ### Derivatives of Laplace transforms -/

/-- Multiplication by the coordinate `i`. -/
noncomputable def mx (i : Fin 4) (v : 𝓢(Fin 4 → ℝ, ℝ)) : 𝓢(Fin 4 → ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun x : Fin 4 → ℝ => x i) v

lemma mx_app (i : Fin 4) (v : 𝓢(Fin 4 → ℝ, ℝ)) (x : Fin 4 → ℝ) : mx i v x = x i * v x :=
  SchwartzMap.smulLeftCLM_apply_apply (g := fun x : Fin 4 → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasTemperateGrowth v x

lemma mx_supp (i : Fin 4) (v : 𝓢(Fin 4 → ℝ, ℝ)) : tsupport (mx i v) ⊆ tsupport v := closure_mono fun x hx k => hx (by rw [mx_app, k, mul_zero])

variable (u : 𝓢(Fin 4 → ℝ, ℝ))

lemma lap_deriv {q q' : ℝ → Fin 4 → ℂ} (d : ∀ s i, HasDerivAt (fun s => q s i) (q' s i) s) (c : ∀ i, Continuous fun s => q' s i) (h : ∀ s, Good u (q s)) (s : ℝ) :
    HasDerivAt (fun s => lap u (q s)) (∑ i, I * q' s i * lap (mx i u) (q s)) s := by
  set M : Fin 4 → ℝ := fun i => ‖q' s i‖ + 1 with hM
  have ev : ∀ᶠ z in 𝓝 s, ∀ i, ‖q' z i‖ ≤ M i := eventually_all.2 fun i => ((c i).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun z hz => hz.le
  have dq : ∀ z, ∀ x, HasDerivAt (fun z => (u x : ℂ) * cexp (I * dt (q z) x)) ((u x : ℂ) * (cexp (I * dt (q z) x) * (I * dt (q' z) x))) z := fun z x => by
    have : HasDerivAt (fun z => dt (q z) x) (dt (q' z) x) z := by
      unfold dt
      exact HasDerivAt.fun_sum fun i _ => (d z i).mul_const _
    exact ((this.const_mul I).cexp).const_mul _
  have bi : Integrable fun x : Fin 4 → ℝ => (∑ i, M i) * (‖x‖ ^ 1 * ‖u x‖) := (u.integrable_pow_mul volume 1).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := fun z x => (u x : ℂ) * cexp (I * dt (q z) x))
    (F' := fun z x => (u x : ℂ) * (cexp (I * dt (q z) x) * (I * dt (q' z) x))) (bound := fun x => (∑ i, M i) * (‖x‖ ^ 1 * ‖u x‖)) ev
    (Eventually.of_forall fun z => (lap_meas u _).aestronglyMeasurable) (lap_int u (h s) subset_rfl) ?_ (ae_of_all _ fun x z hz => ?_) bi
    (ae_of_all _ fun x z _ => dq z x)).2.congr_deriv ?_
  · have c1 := dt_cont (q s)
    have c2 := dt_cont (q' s)
    exact ((continuous_ofReal.comp u.continuous).mul (by fun_prop)).aestronglyMeasurable
  · rw [← mul_assoc, norm_mul, norm_mul I, norm_I, one_mul, pow_one]
    have a := good_le (v := u) (h z) subset_rfl x
    have b : ‖dt (q' z) x‖ ≤ (∑ i, M i) * ‖x‖ := by
      unfold dt
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_real]
      exact mul_le_mul (hz i) (norm_le_pi_norm x i) (norm_nonneg _) ((norm_nonneg _).trans (hz i))
    refine (mul_le_mul a b (norm_nonneg _) (abs_nonneg _)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs]; ring
  · simp only [lap]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (lap_int u (h s) (mx_supp i u)).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dt, mx_app, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring

lemma lap_add {q : Fin 4 → ℂ} (h : Good u q) {v v' : 𝓢(Fin 4 → ℝ, ℝ)} (s : tsupport v ⊆ tsupport u) (s' : tsupport v' ⊆ tsupport u) : lap (v + v' : 𝓢(Fin 4 → ℝ, ℝ)) q = lap v q + lap v' q := by
  unfold lap
  rw [← integral_add (lap_int u h s) (lap_int u h s')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_apply]; push_cast; ring

lemma lap_neg (q : Fin 4 → ℂ) (v : 𝓢(Fin 4 → ℝ, ℝ)) : lap (-v : 𝓢(Fin 4 → ℝ, ℝ)) q = -lap v q := by
  unfold lap
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [neg_apply]; push_cast; ring

end RealTime.Kms
