import FixedCoupling.RgNw6
/-!
# Gaussian vectors satisfy Wick's rule, and (N) for independent noise

* `nw_wick_std`, `nw_wick_gauss`: independent standard normal variables and `multivariateGaussian 0 S` satisfy `nw_Wick`; the hypothesis on the noise in `nw_local` is that of a centred Gaussian vector.
* `nw_local_indep`: (N) for `χ_i = ∑ a_i(x) φ_x + ξ_i` on one probability space, `φ` and `ξ` independent.
* `nw_local_gauss`: (N) with noise of covariance `D`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped MatrixOrder
namespace Rg

/-! ### One variable -/

/-- The moments of the standard normal law. -/
noncomputable def nw_g (n : ℕ) : ℝ := ∫ x, x ^ n ∂gaussianReal 0 1

lemma nw_g_int (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

lemma nw_g_density (f : ℝ → ℝ) : ∫ x, f x ∂gaussianReal 0 1 = (√(2 * Real.pi))⁻¹ * ∫ x, f x * Real.exp (-(1 / 2) * x ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]; ring

/-- `E ζ^(n+2) = (n+1) E ζ^n`. -/
lemma nw_g_step (n : ℕ) : nw_g (n + 2) = (n + 1) * nw_g n := by
  have i : ∀ k : ℕ, Integrable fun x : ℝ => x ^ k * Real.exp (-(1 / 2) * x ^ 2) := fun k => by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    simpa only [Real.rpow_natCast] using this
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x ^ (n + 1)) (u' := fun x => ((n + 1 : ℕ) : ℝ) * x ^ n)
    (v := fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (v' := fun x => Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x)))
    (fun x _ => by simpa using hasDerivAt_pow (n + 1) x) (fun x _ => by
      have := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp
      simpa using this)
    ((i (n + 2)).neg.congr (ae_of_all _ fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (((i n).const_mul ((n + 1 : ℕ) : ℝ)).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)) (i (n + 1))
  unfold nw_g
  rw [nw_g_density, nw_g_density, mul_left_comm]
  congr 1
  have e1 : ∫ x : ℝ, x ^ (n + 1) * (Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x))) = -∫ x : ℝ, x ^ (n + 2) * Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
  have e2 : ∫ x : ℝ, ((n + 1 : ℕ) : ℝ) * x ^ n * Real.exp (-(1 / 2) * x ^ 2) = (n + 1) * ∫ x : ℝ, x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by push_cast; ring)
  rw [e1, e2] at h
  exact neg_injective h

lemma nw_g_zero : nw_g 0 = 1 := by simp [nw_g]
lemma nw_g_one : nw_g 1 = 0 := by simp [nw_g]

/-! ### Independent standard variables -/
section std
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nw_mono {κ : Type*} (I : Finset κ) (p : κ → V) (x : V → ℝ) : ∏ i ∈ I, x (p i) = ∏ v, x v ^ #{i ∈ I | p i = v} := by
  rw [← prod_fiberwise I p fun i => x (p i)]
  refine prod_congr rfl fun v _ => ?_
  rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const]

omit [DecidableEq V] in
lemma nw_std_pow (m : V → ℕ) : ∫ x : V → ℝ, ∏ v, x v ^ m v ∂Measure.pi (fun _ : V => gaussianReal 0 1) = ∏ v, nw_g (m v) :=
  integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : V => gaussianReal 0 1) fun v (t : ℝ) => t ^ m v

/-- **Wick's rule for independent standard normal variables.** -/
theorem nw_wick_std : nw_Wick (Measure.pi fun _ : V => gaussianReal 0 1) fun (v : V) x => x v where
  prob := inferInstance
  int n p := by
    simp only [nw_mono]
    exact Integrable.fintype_prod (μ := fun _ : V => gaussianReal 0 1) (f := fun v (t : ℝ) => t ^ #{i ∈ (univ : Finset (Fin n)) | p i = v}) fun v => nw_g_int _
  eq n a p := by
    -- the numbers of factors
    have cons : ∀ (I : Finset (Fin n)) (x : V → ℝ), x a * ∏ i ∈ I, x (p i) = ∏ v, x v ^ (#{i ∈ I | p i = v} + if v = a then 1 else 0) := fun I x => by
      simp only [pow_add, prod_mul_distrib, ← nw_mono]
      rw [mul_comm]; congr 1
      simp [pow_ite]
    set c : V → ℕ := fun v => #{i | p i = v} with hc
    set R := ∏ v ∈ univ.erase a, nw_g (c v) with hR
    have L : ∫ x : V → ℝ, x a * ∏ i, x (p i) ∂Measure.pi (fun _ : V => gaussianReal 0 1) = nw_g (c a + 1) * R := by
      simp only [cons, nw_std_pow]
      rw [← mul_prod_erase univ _ (mem_univ a)]
      simp only [ite_true]
      congr 1
      exact prod_congr rfl fun v hv => by rw [ite_eq_right (mem_erase.1 hv).1]; rfl
    have T : ∀ i, (∫ x : V → ℝ, x a * x (p i) ∂Measure.pi (fun _ : V => gaussianReal 0 1)) * ∫ x : V → ℝ, ∏ j ∈ univ.erase i, x (p j) ∂Measure.pi (fun _ : V => gaussianReal 0 1)
        = if p i = a then nw_g (c a - 1) * R else 0 := fun i => by
      have e2 : ∫ x : V → ℝ, x a * x (p i) ∂Measure.pi (fun _ : V => gaussianReal 0 1) = if p i = a then 1 else 0 := by
        have q := fun x => cons {i} x
        simp only [prod_singleton] at q
        simp only [q, nw_std_pow]
        split_ifs with h
        · rw [prod_eq_single a (fun v _ hv => by simp [h, hv, Ne.symm hv, nw_g_zero, filter_singleton]) (by simp)]
          simp [h, filter_singleton, nw_g_step 0, nw_g_zero]
        · exact prod_eq_zero (mem_univ a) (by simp [h, filter_singleton, nw_g_one])
      rw [e2]
      split_ifs with h
      · rw [one_mul]
        simp only [nw_mono, nw_std_pow]
        rw [← mul_prod_erase univ _ (mem_univ a)]
        congr 1
        · congr 1
          rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨mem_univ i, h⟩)]
        · refine prod_congr rfl fun v hv => ?_
          congr 1
          rw [filter_erase, erase_eq_of_notMem fun k => (mem_erase.1 hv).1 ((mem_filter.1 k).2.symm.trans h)]
      · rw [zero_mul]
    rw [L, sum_congr rfl fun i _ => T i, ← sum_filter, sum_const, nsmul_eq_mul]
    change _ = (c a : ℝ) * _
    rcases c a with _ | k
    · rw [zero_add, nw_g_one]; simp
    · rw [nw_g_step, Nat.add_sub_cancel]; push_cast; ring

end std

/-! ### Change of the space, and Gaussian vectors -/
section maps
variable {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}

lemma nw_Wick.of_map {g : Ω → Ω'} (hg : Measurable g) {Y : S → Ω' → ℝ} (hY : ∀ x, Measurable (Y x)) (h : nw_Wick P fun x ω => Y x (g ω)) : nw_Wick (P.map g) Y := by
  have E : ∀ {F : Ω' → ℝ}, Measurable F → ∫ ω, F ω ∂P.map g = ∫ ω, F (g ω) ∂P := fun hF => integral_map hg.aemeasurable hF.aestronglyMeasurable
  have m : ∀ {n : ℕ} (I : Finset (Fin n)) (p : Fin n → S), Measurable fun ω => ∏ i ∈ I, Y (p i) ω := fun I p => by fun_prop
  have e1 : ∀ {n : ℕ} (I : Finset (Fin n)) (p : Fin n → S), ∫ ω, ∏ i ∈ I, Y (p i) ω ∂P.map g = ∫ ω, ∏ i ∈ I, Y (p i) (g ω) ∂P := fun I p => E (m I p)
  have e2 : ∀ x y, ∫ ω, Y x ω * Y y ω ∂P.map g = ∫ ω, Y x (g ω) * Y y (g ω) ∂P := fun x y => E ((hY x).mul (hY y))
  have e3 : ∀ {n : ℕ} x (p : Fin n → S), ∫ ω, Y x ω * ∏ i, Y (p i) ω ∂P.map g = ∫ ω, Y x (g ω) * ∏ i, Y (p i) (g ω) ∂P := fun x p => E ((hY x).mul (m univ p))
  exact ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 h.prob, fun n p => (integrable_map_measure (m univ p).aestronglyMeasurable hg.aemeasurable).2 (h.int n p),
    fun n x p => by rw [e3 x p, sum_congr rfl fun i _ => by rw [e2, e1]]; exact h.eq n x p⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A centred Gaussian vector satisfies Wick's rule.** -/
theorem nw_wick_gauss (S : Matrix V V ℝ) : nw_Wick (multivariateGaussian 0 S) fun (v : V) x => x v := by
  have h := (nw_wick_std (V := V)).lin (s := fun _ : V => univ) (w := fun v u => CFC.sqrt S v u)
  unfold multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  refine nw_Wick.of_map (by fun_prop) (fun v => by fun_prop) ?_
  convert h using 2 with v x
  simp only [Function.comp_apply, zero_add, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct]
  rfl

lemma nw_cov_gauss {S : Matrix V V ℝ} (hS : S.PosSemidef) (u v : V) : ∫ x, x u * x v ∂multivariateGaussian 0 S = S u v := by
  have h := covariance_eval_multivariateGaussian (μ := 0) hS u v
  have m : ∀ v : V, ∫ x, x v ∂multivariateGaussian 0 S = 0 := fun v => by
    have := (nw_wick_gauss S).eq 0 v Fin.elim0
    simpa using this
  rw [covariance] at h
  simpa [m] using h

end maps

/-! ### (N) with independent noise -/
section indep
variable {Ω Ω₁ Ω₂ S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [DecidableEq ι] {R : Measure Ω} {φ : S → Ω₁ → ℝ} {ξ : ι → Ω₂ → ℝ}

/-- **(N) on one space**: `φ` is a function of `A`, the noise a function of `B`, and `A`, `B` are independent. -/
theorem nw_local_indep [IsProbabilityMeasure R] {A : Ω → Ω₁} {B : Ω → Ω₂} (hA : Measurable A) (hB : Measurable B) (hI : IndepFun A B R) (mφ : ∀ x, Measurable (φ x)) (mξ : ∀ i, Measurable (ξ i))
    (hφ : nw_New (R.map A) φ) (hξ : nw_Wick (R.map B) ξ) (s : ι → Finset S) (a : ι → S → ℝ) {G : Sym2 ι → ℝ}
    (hG : ∀ i j, ∑ x ∈ s i, ∑ y ∈ s j, |a i x| * |a j y| * ∫ ω, φ x (A ω) * φ y (A ω) ∂R + |∫ ω, ξ i (B ω) * ξ j (B ω) ∂R| ≤ G s(i, j)) (I : Finset ι) :
    |∫ ω, ∏ i ∈ I, (∑ x ∈ s i, a i x * φ x (A ω) + ξ i (B ω)) ∂R| ≤ nw_W G I := by
  have h := nw_local hφ hξ s a (G := G) (fun i j => ?_) I
  · rw [← (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hI, integral_map (hA.prodMk hB).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at h
    exact h
  · have e1 : ∀ x y, ∫ ω, φ x ω * φ y ω ∂R.map A = ∫ ω, φ x (A ω) * φ y (A ω) ∂R := fun x y => integral_map hA.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
    have e2 : ∫ ω, ξ i ω * ξ j ω ∂R.map B = ∫ ω, ξ i (B ω) * ξ j (B ω) ∂R := integral_map hB.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
    simp only [e1, e2]; exact hG i j

variable {P : Measure Ω₁} {U : Type*} [Fintype U] [DecidableEq U]

/-- **(N) of `annulus.md`, section 2**: `χ_y = ∑_x k(y,x) φ_x + ξ_y`, `ξ` Gaussian with covariance `D`, `χ(f_i) = ∑_y f_i(y) χ_y`, `Ḡ = |k| G |k|ᵀ + |D|`:
`|⟨∏ χ(f_i)⟩| ≤ ∑_{pairings} ∏ Ḡ(|f_i|, |f_j|)`. -/
theorem nw_local_gauss (hφ : nw_New P φ) {D : Matrix U U ℝ} (hD : D.PosSemidef) (s : Finset S) (k : U → S → ℝ) (f : ι → U → ℝ) {G : Sym2 ι → ℝ}
    (hG : ∀ i j, ∑ y, ∑ z, |f i y| * |f j z| * (∑ x ∈ s, ∑ x' ∈ s, |k y x| * |k z x'| * ∫ ω, φ x ω * φ x' ω ∂P + |D y z|) ≤ G s(i, j)) (I : Finset ι) :
    |∫ ω, ∏ i ∈ I, ∑ y, f i y * (∑ x ∈ s, k y x * φ x ω.1 + ω.2 y) ∂P.prod (multivariateGaussian 0 D)| ≤ nw_W G I :=
  nw_local_smear hφ (nw_wick_gauss D) s univ k f (fun y z => by rw [nw_cov_gauss hD]) hG I

end indep
end Rg
