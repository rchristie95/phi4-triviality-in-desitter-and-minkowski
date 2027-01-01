import RealTime.WickNucE

/-!
# The nuclear theorem of Schwartz

`nuclear`: for every continuous multilinear function `M` of `n` Schwartz functions on `ℝ^ι` there is exactly one continuous linear functional `W` on the Schwartz functions of `n` variables in `ℝ^ι` with
`W(h₁ ⊗ ⋯ ⊗ h_n) = M(h₁, …, h_n)`.  The functional is given by the expansion in wave packets, `W F = ∑ cc a F · M(aa ∘ spl a)`.
-/

open Filter Topology MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff

namespace RealTime.Wick

/-! ### Products of Schwartz functions of different variables -/

section ten
variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ten_bound (h : κ → 𝓢(E, ℂ)) (k n : ℕ) : ∃ C : ℝ, ∀ x : κ → E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : κ → E => ∏ i, h i (x i)) x‖ ≤ C := by
  classical
  refine ⟨∑ p ∈ (Finset.univ : Finset κ).sym n, ((p : Multiset κ).countPerms : ℝ) * ∏ j, (2 ^ (k + n) * nn (k + n) (h j)), fun x => ?_⟩
  have sm : ∀ j ∈ (Finset.univ : Finset κ), ContDiff ℝ ∞ fun x : κ → E => h j (x j) := fun j _ => ((h j).smooth ⊤).comp (contDiff_apply ℝ (fun _ : κ => E) j)
  have b := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (N := ∞) sm (x := x) (n := n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases isEmpty_or_nonempty κ with K | K
  · have : n = 0 := by
      by_contra n0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
      have := p.card_coe
      rw [Multiset.eq_zero_of_forall_notMem (s := (p : Multiset κ)) fun i => K.elim i, Multiset.card_zero] at this; omega
    subst this
    have : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, this]
    exact pow_le_one₀ le_rfl zero_le_one
  have d : ∀ j, ‖iteratedFDeriv ℝ ((p : Multiset κ).count j) (fun x : κ → E => h j (x j)) x‖ ≤ ‖iteratedFDeriv ℝ ((p : Multiset κ).count j) (h j) (x j)‖ := fun j => by
    have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => E) j).iteratedFDeriv_comp_right (f := h j) ((h j).smooth ⊤) x (i := (p : Multiset κ).count j) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ _ (h j ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => E) j)) x‖ ≤ _
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => E) j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm x j
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => this) (norm_nonneg _)).trans (by rw [mul_one]; rfl)
  have xk : ‖x‖ ^ k ≤ ∏ j, (1 + ‖x j‖) ^ k := by
    obtain ⟨j, hj⟩ : ∃ j, ‖x‖ = ‖x j‖ := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := κ)) fun j => ‖x j‖
      refine ⟨j, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) (norm_le_pi_norm x j)⟩
      rw [← hj]; exact Finset.le_sup' (fun j => ‖x j‖) (Finset.mem_univ i)
    rw [hj]
    calc ‖x j‖ ^ k ≤ (1 + ‖x j‖) ^ k := by gcongr; linarith
      _ = ∏ j ∈ {j}, (1 + ‖x j‖) ^ k := (Finset.prod_singleton _ _).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun _ _ => by positivity) fun i _ _ => one_le_pow₀ (by linarith [norm_nonneg (x i)])
  calc _ ≤ (∏ j, (1 + ‖x j‖) ^ k) * ∏ j, ‖iteratedFDeriv ℝ ((p : Multiset κ).count j) (h j) (x j)‖ :=
        mul_le_mul xk (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => d j) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = ∏ j, (1 + ‖x j‖) ^ k * ‖iteratedFDeriv ℝ ((p : Multiset κ).count j) (h j) (x j)‖ := Finset.prod_mul_distrib.symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
      have c : (p : Multiset κ).count j ≤ n := by
        have := Multiset.count_le_card j (p : Multiset κ)
        rwa [p.card_coe] at this
      exact nn_weight (Nat.le_add_right _ _) (by omega) _ _

/-- **The tensor product** `h₁ ⊗ ⋯ ⊗ h_n` of Schwartz functions, `(h₁ ⊗ ⋯ ⊗ h_n)(x₁, …, x_n) = h₁(x₁) ⋯ h_n(x_n)`. -/
noncomputable def ten (h : κ → 𝓢(E, ℂ)) : 𝓢(κ → E, ℂ) where
  toFun x := ∏ i, h i (x i)
  smooth' := contDiff_prod fun j _ => ((h j).smooth ⊤).comp (contDiff_apply ℝ (fun _ : κ => E) j)
  decay' := ten_bound h

lemma ten_app (h : κ → 𝓢(E, ℂ)) (x : κ → E) : ten h x = ∏ i, h i (x i) := rfl

end ten

/-! ### The functional -/

section
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The variables as one vector. -/
noncomputable def flt (n : ℕ) (ι : Type*) [Fintype ι] : EuclideanSpace ℝ (Fin n × ι) ≃L[ℝ] (Fin n → EuclideanSpace ℝ ι) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y i => row i y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => WithLp.toLp 2 fun p => z p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma flt_app (y : EuclideanSpace ℝ (Fin n × ι)) (i : Fin n) : flt n ι y i = row i y := rfl

/-- The pull-back of functions to one vector. -/
noncomputable def pul (n : ℕ) (ι : Type*) [Fintype ι] : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flt n ι)

/-- The inverse of `pul`. -/
noncomputable def psh (n : ℕ) (ι : Type*) [Fintype ι] : 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ) →L[ℂ] 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flt n ι).symm

lemma psh_pul (F : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ)) : psh n ι (pul n ι F) = F := by
  ext x; change F (flt n ι ((flt n ι).symm x)) = F x; rw [ContinuousLinearEquiv.apply_symm_apply]

lemma pul_ten (h : Fin n → 𝓢(EuclideanSpace ℝ ι, ℂ)) (y : EuclideanSpace ℝ (Fin n × ι)) : pul n ι (ten h) y = ∏ i, h i (row i y) := rfl

lemma psh_aa (a : (Fin n × ι → ℤ) × (Fin n × ι → ℤ)) : psh n ι (aa a) = ten fun i => aa (spl a i) := by
  ext x
  change aa a ((flt n ι).symm x) = _
  rw [aa_prod, ten_app]; rfl

/-- **Expansion in products of wave packets.** -/
lemma expand_ten (F : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ)) : HasSum (fun a => cc a (pul n ι F) • ten fun i => aa (spl a i)) F := by
  have := (expand (pul n ι F)).mapL (psh n ι)
  rw [psh_pul] at this
  refine this.congr_fun fun a => ?_
  rw [map_smul, psh_aa]

/-- A multilinear function of the wave packets increases at most like a power. -/
lemma mult_aa (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(EuclideanSpace ℝ ι, ℂ)) ℂ) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : (Fin n × ι → ℤ) × (Fin n × ι → ℤ),
    ‖M fun i => aa (spl a i)‖ ≤ C * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p) := by
  obtain ⟨N, C, C0, h⟩ := nn_mult M
  obtain ⟨p, C', C0', h'⟩ := aa_le (ι := ι) N
  refine ⟨p * n, C * C' ^ n, by positivity, fun a => (h _).trans ?_⟩
  have r : ∀ i, nn N (aa (spl a i)) ≤ C' * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p) := fun i => by
    refine (h' _).trans ?_
    have r1 : ‖lat (spl a i).1‖ ≤ ‖lat a.1‖ := row_norm i (lat a.1)
    have r2 : ‖mom (spl a i).2‖ ≤ ‖mom a.2‖ := row_norm i (mom a.2)
    gcongr
  calc _ ≤ C * ∏ _i : Fin n, C' * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun i _ => r i) C0
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow, pow_mul, pow_mul]; ring

lemma cc_add (a : (Fin n × ι → ℤ) × (Fin n × ι → ℤ)) (F G : 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ)) : cc a (F + G) = cc a F + cc a G := by
  simp only [cc, coe]
  rw [map_add, FourierTransform.fourier_add]; rfl

lemma cc_smul (a : (Fin n × ι → ℤ) × (Fin n × ι → ℤ)) (c : ℂ) (F : 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ)) : cc a (c • F) = c * cc a F := by
  simp only [cc, coe]
  rw [map_smul, FourierTransform.fourier_smul]; rfl

/-- The functional of a multilinear function. -/
lemma nuc_exists (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(EuclideanSpace ℝ ι, ℂ)) ℂ) : ∃ W : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ) →L[ℂ] ℂ,
    ∀ F, HasSum (fun a => cc a (pul n ι F) * M fun i => aa (spl a i)) (W F) := by
  obtain ⟨p, C, C0, h⟩ := mult_aa M
  obtain ⟨N, C', C0', h'⟩ := cc_le (ι := Fin n × ι) p
  have b : ∀ (F : 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ)) a, ‖cc a F * M fun i => aa (spl a i)‖ ≤ C * (C' * nn N F) * wgt a := fun F a => by
    rw [norm_mul]
    calc _ ≤ ‖cc a F‖ * (C * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p)) := by gcongr; exact h a
      _ = C * (‖cc a F‖ * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p)) := by ring
      _ ≤ C * (C' * nn N F * wgt a) := mul_le_mul_of_nonneg_left (h' a F) C0
      _ = _ := by ring
  have s : ∀ F, Summable fun a => cc a F * M fun i => aa (spl a i) := fun F => Summable.of_norm_bounded ((wgt_sum (ι := Fin n × ι)).mul_left _) (b F)
  let W : 𝓢(EuclideanSpace ℝ (Fin n × ι), ℂ) →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace (fun F => ∑' a, cc a F * M fun i => aa (spl a i))
    (fun F G => by rw [← (s F).tsum_add (s G)]; exact tsum_congr fun a => by rw [cc_add]; ring)
    (fun c F => by rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]; exact tsum_congr fun a => by rw [cc_smul]; ring)
    ⟨Finset.Iic (N, N), C * C' * ∑' a, wgt (ι := Fin n × ι) a, mul_nonneg (mul_nonneg C0 C0') (tsum_nonneg fun a => by rw [wgt]; positivity), fun F => by
      refine (tsum_of_norm_bounded ((wgt_sum (ι := Fin n × ι)).mul_left (C * (C' * nn N F))).hasSum (b F)).trans (le_of_eq ?_)
      rw [tsum_mul_left, nn]; ring⟩
  exact ⟨W.comp (pul n ι), fun F => (s (pul n ι F)).hasSum⟩

/-- The functional on products. -/
lemma nuc_ten (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(EuclideanSpace ℝ ι, ℂ)) ℂ) {W : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ) →L[ℂ] ℂ}
    (hW : ∀ F, HasSum (fun a => cc a (pul n ι F) * M fun i => aa (spl a i)) (W F)) (h : Fin n → 𝓢(EuclideanSpace ℝ ι, ℂ)) : W (ten h) = M h := by
  classical
  have s := (sple (κ := Fin n) (ι := ι)).hasSum_iff.2 (hW (ten h))
  have e : ∀ b : Fin n → (ι → ℤ) × (ι → ℤ), ((fun a => cc a (pul n ι (ten h)) * M fun i => aa (spl a i)) ∘ sple) b = M fun i => cc (b i) (h i) • aa (b i) := fun b => by
    simp only [Function.comp_apply]
    rw [cc_prod _ (pul_ten h), spl_sple, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  have t : Tendsto (fun u : Finset ((ι → ℤ) × (ι → ℤ)) => Fintype.piFinset fun _ : Fin n => u) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun u v huv => Fintype.piFinset_subset _ _ fun _ => huv) fun b => ⟨Finset.univ.image b, ?_⟩
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have l1 : Tendsto (fun u : Finset ((ι → ℤ) × (ι → ℤ)) => ∑ b ∈ Fintype.piFinset fun _ : Fin n => u, M fun i => cc (b i) (h i) • aa (b i)) atTop (𝓝 (W (ten h))) := by
    have := Tendsto.comp (show Tendsto _ atTop _ from s) t
    exact this.congr fun u => Finset.sum_congr rfl fun b _ => e b
  have l2 : Tendsto (fun u : Finset ((ι → ℤ) × (ι → ℤ)) => M fun i => ∑ a ∈ u, cc a (h i) • aa a) atTop (𝓝 (M h)) :=
    (M.cont.tendsto h).comp (tendsto_pi_nhds.2 fun i => expand (h i))
  refine tendsto_nhds_unique l1 (l2.congr fun u => ?_)
  exact M.map_sum_finset (fun i a => cc a (h i) • aa a) fun _ => u

/-- **The nuclear theorem**: a continuous multilinear function of `n` Schwartz functions is given by exactly one tempered distribution in all variables. -/
theorem nuclear (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(EuclideanSpace ℝ ι, ℂ)) ℂ) : ∃! W : 𝓢(Fin n → EuclideanSpace ℝ ι, ℂ) →L[ℂ] ℂ, ∀ h, W (ten h) = M h := by
  obtain ⟨W, hW⟩ := nuc_exists M
  refine ⟨W, nuc_ten M hW, fun W' h' => ?_⟩
  ext F
  have s := (expand_ten F).mapL W'
  refine (s.congr_fun fun a => ?_).unique (hW F)
  rw [map_smul, h', smul_eq_mul]

end

end RealTime.Wick
