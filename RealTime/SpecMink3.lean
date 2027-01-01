import RealTime.SpecMink2

/-!
# The vectors of one particle in the Fock space over `L²(μ)`

`J` is an isometry of the Fock space into `L²` of the configurations.  `one_ex`: the function of one particle `ψ` is in its image.  `one_iff`: a vector is in the span of the vacuum and the
one-particle vectors exactly if its function vanishes for two or more particles.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RealTime.Spec

open DSTriviality.Mink

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω} {M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

lemma ind_sym (h : ∀ f, M f =ᵐ[ν] S.indicator f) (f g : Lp ℂ 2 ν) : inner ℂ (M f) g = inner ℂ f (M g) := by
  rw [l2_ip, l2_ip]; refine integral_congr_ae ?_
  filter_upwards [h f, h g] with ω h1 h2
  rw [h1, h2]
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]; simp

lemma ind_fix (h : ∀ f, M f =ᵐ[ν] S.indicator f) {f : Lp ℂ 2 ν} (hf : ∀ᵐ ω ∂ν, ω ∉ S → f ω = 0) : M f = f := by
  refine Lp.ext ?_
  filter_upwards [h f, hf] with ω h1 h2
  rw [h1]
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, h2 hω]

lemma ind_sq (h : ∀ f, M f =ᵐ[ν] S.indicator f) (f : Lp ℂ 2 ν) : M (M f) = M f :=
  ind_fix h ((h f).mono fun ω e hω => by rw [e, Set.indicator_of_notMem hω])
end

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {N : Lp ℂ 2 (cm μ) →L[ℂ] Lp ℂ 2 (cm μ)}

/-- The inner product of the parts with one particle. -/
lemma n1_ip (hN : ∀ f, N f =ᵐ[cm μ] {y | y.1 ∈ ({1} : Set ℕ)}.indicator f) (χ ψ : Lp ℂ 2 μ) : inner ℂ (jv μ χ) (N (jv μ ψ)) = inner ℂ χ ψ := by
  have mS := num_meas (X := X) {1}
  have m := (Lp.stronglyMeasurable ψ).measurable
  have m' := (Lp.stronglyMeasurable χ).measurable
  set g : X → ℂ := fun x => conj (χ x) * ψ x with hg
  have gm : Measurable g := by fun_prop
  have I := (pr_integral μ gm (l2_int χ ψ)).1
  have e : inner ℂ (jv μ χ) (N (jv μ ψ)) = ∫ y, {y : Conf X | y.1 ∈ ({1} : Set ℕ)}.indicator (pr g) y ∂cm μ := by
    rw [l2_ip]; refine integral_congr_ae ?_
    filter_upwards [hN (jv μ ψ), jv_ae μ χ, jv_ae μ ψ] with y h1 h2 h3
    rw [h1, h2]
    by_cases hy : y ∈ {y : Conf X | y.1 ∈ ({1} : Set ℕ)}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h3, hg, pr_mul]; congr 1; simp only [pr, map_prod]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [e]
  have s := hasSum_integral_measure (I.indicator mS)
  have v : ∀ n, n ≠ 1 → ∫ y, {y : Conf X | y.1 ∈ ({1} : Set ℕ)}.indicator (pr g) y ∂cmn μ n = 0 := fun n hn => by
    rw [cmn, integral_smul_measure, (mk_emb n).integral_map]
    have : ∀ p : Fin n → X, {y : Conf X | y.1 ∈ ({1} : Set ℕ)}.indicator (pr g) ⟨n, p⟩ = 0 := fun p => Set.indicator_of_notMem (by simpa using hn) _
    simp only [this, integral_zero, smul_zero]
  have v1 : ∫ y, {y : Conf X | y.1 ∈ ({1} : Set ℕ)}.indicator (pr g) y ∂cmn μ 1 = inner ℂ χ ψ := by
    have t := pr_integral_n μ gm 1
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at t
    rw [l2_ip, ← t, cmn, integral_smul_measure, integral_smul_measure, (mk_emb 1).integral_map, (mk_emb 1).integral_map]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun p => Set.indicator_of_mem (by simp) _)
  have := hasSum_single 1 v
  rw [v1] at this
  exact s.unique this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : Lp ℂ 2 μ → H} {J : H →ₗᵢ[ℂ] Lp ℂ 2 (cm μ)}

lemma jv0_n1 (hN : ∀ f, N f =ᵐ[cm μ] {y | y.1 ∈ ({1} : Set ℕ)}.indicator f) (ψ : Lp ℂ 2 μ) : inner ℂ (N (jv μ ψ)) (N (jv μ ψ)) = inner ℂ ψ ψ := by
  rw [ind_sym hN, ind_sq hN, n1_ip hN]

/-- **The function of one particle is in the image.** -/
theorem one_ex (hJ : ∀ φ, J (e φ) = jv μ φ) (hN : ∀ f, N f =ᵐ[cm μ] {y | y.1 ∈ ({1} : Set ℕ)}.indicator f) (ψ : Lp ℂ 2 μ) : ∃ v, J v = N (jv μ ψ) := by
  have cl : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  set a := ‖ψ‖ ^ 2 with ha
  have a0 : 0 ≤ a := sq_nonneg _
  have aa : inner ℂ ψ ψ = (a : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; push_cast; rfl
  set u := N (jv μ ψ) with hu
  have D : ∀ t : ℝ, ‖J (e ((t : ℂ) • ψ)) - J (e 0) - (t : ℂ) • u‖ ^ 2 = Real.exp (t ^ 2 * a) - 1 - t ^ 2 * a := fun t => by
    have c1 : inner ℂ (jv μ ((t : ℂ) • ψ)) u = ((t * a : ℝ) : ℂ) := by rw [hu, n1_ip hN, inner_smul_left, aa, Complex.conj_ofReal]; push_cast; rfl
    have c2 : inner ℂ u (jv μ ((t : ℂ) • ψ)) = ((t * a : ℝ) : ℂ) := by rw [← inner_conj_symm, c1, Complex.conj_ofReal]
    have c3 : inner ℂ (jv μ 0) u = 0 := by rw [hu, n1_ip hN, inner_zero_left]
    have c4 : inner ℂ u (jv μ 0) = 0 := by rw [← inner_conj_symm, c3, map_zero]
    have c5 : inner ℂ u u = (a : ℂ) := by rw [hu, jv0_n1 hN, aa]
    have c6 : inner ℂ (jv μ ((t : ℂ) • ψ)) (jv μ ((t : ℂ) • ψ)) = ((Real.exp (t ^ 2 * a) : ℝ) : ℂ) := by
      rw [jv_ip, inner_smul_left, inner_smul_right, aa, Complex.conj_ofReal]; push_cast; congr 1; ring
    have c7 : ∀ φ, inner ℂ (jv μ φ) (jv μ 0) = 1 := fun φ => by rw [jv_ip, inner_zero_right, Complex.exp_zero]
    have c8 : ∀ φ, inner ℂ (jv μ 0) (jv μ φ) = 1 := fun φ => by rw [jv_ip, inner_zero_left, Complex.exp_zero]
    have q : inner ℂ (jv μ ((t : ℂ) • ψ) - jv μ 0 - (t : ℂ) • u) (jv μ ((t : ℂ) • ψ) - jv μ 0 - (t : ℂ) • u) = ((Real.exp (t ^ 2 * a) - 1 - t ^ 2 * a : ℝ) : ℂ) := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, c1, c2, c3, c4, c5, c6, c7, c8, Complex.conj_ofReal]
      push_cast; ring
    rw [inner_self_eq_norm_sq_to_K] at q
    rw [hJ, hJ]; refine Complex.ofReal_injective ?_
    rw [← q]; push_cast; rfl
  have lim : Tendsto (fun t : ℝ => J ((t⁻¹ : ℂ) • (e ((t : ℂ) • ψ) - e 0))) (𝓝[≠] 0) (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t0 : Tendsto (fun t : ℝ => |t| * a) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => |t| * a) (𝓝 0) (𝓝 (|(0 : ℝ)| * a)) := (continuous_abs.mul continuous_const).tendsto 0
      rw [abs_zero, zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    have sm : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ^ 2 * a < 1 := by
      have : Tendsto (fun t : ℝ => t ^ 2 * a) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * a)) := ((continuous_pow 2).mul continuous_const).tendsto 0
      rw [zero_pow two_ne_zero, zero_mul] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t0
    filter_upwards [self_mem_nhdsWithin, sm] with t ht ht'
    have t1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    have e1 : J ((t⁻¹ : ℂ) • (e ((t : ℂ) • ψ) - e 0)) - u = (t⁻¹ : ℂ) • (J (e ((t : ℂ) • ψ)) - J (e 0) - (t : ℂ) • u) := by
      rw [map_smul, map_sub, smul_sub _ _ ((t : ℂ) • u), smul_smul, inv_mul_cancel₀ t1, one_smul]
    have b : ‖J (e ((t : ℂ) • ψ)) - J (e 0) - (t : ℂ) • u‖ ≤ t ^ 2 * a := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [D]
      have := Real.abs_exp_sub_one_sub_id_le (x := t ^ 2 * a) (by rw [abs_of_nonneg (by positivity)]; exact ht'.le)
      exact (le_abs_self _).trans this
    rw [e1, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    rw [← sq_abs t]; field_simp [abs_ne_zero.2 ht]
  exact cl.mem_of_tendsto lim (Eventually.of_forall fun t => ⟨_, rfl⟩)

/-- **The vectors without two or more particles** are the sums of a multiple of the vacuum and a one-particle vector. -/
theorem one_iff (F : Fock e) (hJ : ∀ φ, J (e φ) = jv μ φ) (x : H) : (∀ᵐ y ∂cm μ, ¬ y.1 ≤ 1 → J x y = 0) ↔
    ∃ (c : ℂ) (ψ : Lp ℂ 2 μ) (v : H), (∀ χ, inner ℂ (e χ) v = inner ℂ χ ψ) ∧ x = c • e 0 + v := by
  obtain ⟨N, hN⟩ := exists_ind (cm μ) (num_meas (X := X) {1})
  have j0 : ∀ᵐ y ∂cm μ, J (e 0) y = if y.1 = 0 then 1 else 0 := by
    have z : ((0 : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun _ => 0 := Lp.coeFn_zero _ _ _
    rw [hJ]
    filter_upwards [jv_ae μ 0, pr_ae z] with y h1 h2
    rw [h1, h2]; obtain ⟨n, p⟩ := y
    rcases n with _ | n <;> simp [pr]
  constructor
  · intro h
    obtain ⟨I, hI⟩ := exists_iso (a := fun ψ : Lp ℂ 2 μ => ψ) (b := fun ψ => N (jv μ ψ)) (by simp) fun χ ψ => by rw [ind_sym hN, ind_sq hN, n1_ip hN]
    set c : ℂ := J x ⟨0, Fin.elim0⟩ with hc
    have f : N (J (x - c • e 0)) = J (x - c • e 0) := ind_fix hN (by
      have l : J (x - c • e 0) = J x - c • J (e 0) := by rw [map_sub, map_smul]
      rw [l]
      have c0 : ∀ᵐ y ∂cm μ, y.1 = 0 → J x y = c := ae_of_all _ fun ⟨n, p⟩ hn => by
        have hn' : n = 0 := hn
        subst hn'; rw [hc]; congr 2; exact Subsingleton.elim _ _
      filter_upwards [h, j0, c0, Lp.coeFn_sub (J x) (c • J (e 0)), Lp.coeFn_smul c (J (e 0))] with y h1 h2 h3 h4 h5 hy
      rw [h4, Pi.sub_apply, h5, Pi.smul_apply, h2]
      have hy' : y.1 ≠ 1 := hy
      by_cases y0 : y.1 = 0
      · rw [h3 y0, ite_eq_left y0, smul_eq_mul, mul_one, sub_self]
      · rw [h1 (by omega), ite_eq_right y0, smul_zero, sub_zero])
    refine ⟨c, I.toContinuousLinearMap.adjoint (J (x - c • e 0)), x - c • e 0, fun χ => ?_, by abel⟩
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = inner ℂ (I χ) _
    rw [hI, ind_sym hN, f, ← hJ, J.inner_map_map]
  · rintro ⟨c, ψ, v, hv, rfl⟩
    obtain ⟨v', h'⟩ := one_ex hJ hN ψ
    have : v = v' := F.dense.eq_of_inner_right (𝕜 := ℂ) fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨χ, rfl⟩ := hy; rw [hv, ← J.inner_map_map, h', hJ, n1_ip hN]
      | zero => simp
      | add y z _ _ h1 h2 => rw [inner_add_left, inner_add_left, h1, h2]
      | smul c y _ h1 => rw [inner_smul_left, inner_smul_left, h1]
    have l : J (c • e 0 + v) = c • J (e 0) + N (jv μ ψ) := by rw [map_add, map_smul, this, h']
    rw [l]
    filter_upwards [j0, hN (jv μ ψ), Lp.coeFn_add (c • J (e 0)) (N (jv μ ψ)), Lp.coeFn_smul c (J (e 0))] with y h2 h3 h4 h5 hy
    rw [h4, Pi.add_apply, h5, Pi.smul_apply, h2, h3, ite_eq_right (by omega), Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega)]
    simp

end RealTime.Spec
