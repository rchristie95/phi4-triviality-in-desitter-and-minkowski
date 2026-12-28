import FixedCoupling.RgMom9
/-!
Checked bridges for `new/digest_gauss.md`: what the Gaussian files do not state but the step needs first.

* `st_Gam_add`: a piece of the covariance is additive in the cuts.
* `st_gauss_iindep`: families of values on sets between which the covariance vanishes are independent.
* `st_gauss_prod`: the expectation of a product of functions of these families is the product.
* `st_cov_zero`: `mom_cov` vanishes at graph distance at least `T`.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Rg

theorem st_Gam_add {G ι : Type*} [AddCommGroup G] [Fintype ι] {N : ℕ} {h f : ℝ → ℝ} (H : cov_Cut N h f)
    (e : ι → G) (aD a : ℝ) {T1 T2 T3 : ℝ} (h1 : 0 ≤ T1) (h12 : T1 ≤ T2) (h23 : T2 ≤ T3) (x : G) :
    cov_Gam h f e aD a T1 T3 x = cov_Gam h f e aD a T1 T2 x + cov_Gam h f e aD a T2 T3 x := by
  have hu := setIntegral_union (μ := volume) (Set.Ioc_disjoint_Ioc_of_le (a := T1) (d := T3) (le_refl T2))
    measurableSet_Ioc (cov_Gam_int H e (1/7) (a / (1 + aD)) (T2 := T2) h1 x)
    (cov_Gam_int H e (1/7) (a / (1 + aD)) (T2 := T3) (h1.trans h12) x)
  rw [Set.Ioc_union_Ioc_eq_Ioc h12 h23] at hu
  simp only [cov_Gam]
  rw [hu, mul_add]

section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem st_gauss_process (S : Matrix V V ℝ) :
    IsGaussianProcess (fun (v : V) (w : EuclideanSpace ℝ V) => w v) (multivariateGaussian 0 S) := by
  refine ⟨fun I => ?_⟩
  have h1 : HasGaussianLaw (id : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
      (multivariateGaussian 0 S) := ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
  exact h1.map (ContinuousLinearMap.pi fun i : I => (EuclideanSpace.proj (i : V) : EuclideanSpace ℝ V →L[ℝ] ℝ))

theorem st_gauss_iindep {κ : Type*} {S : Matrix V V ℝ} (hS : S.PosSemidef) (Y : κ → Set V)
    (h : ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, S x y = 0) :
    iIndepFun (fun i (w : EuclideanSpace ℝ V) (x : Y i) => w x) (multivariateGaussian 0 S) := by
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun i => Y i)
    (X := fun i x (w : EuclideanSpace ℝ V) => w x) ?_ (fun i x => ?_) fun i j hij x y => ?_
  · exact (st_gauss_process S).comp_right fun p : (Σ i, Y i) => (p.2 : V)
  · exact (st_gauss_process S).aemeasurable _
  · rw [covariance_eval_multivariateGaussian hS]; exact h i j hij x x.2 y y.2

/-- `𝔼 ∏ Fᵢ = ∏ 𝔼 Fᵢ` when `Fᵢ` depends on the field in `Yᵢ` only. -/
theorem st_gauss_prod {κ : Type*} [Fintype κ] {S : Matrix V V ℝ} (hS : S.PosSemidef) (Y : κ → Set V)
    (h : ∀ i j, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, S x y = 0) (F : ∀ i, (Y i → ℝ) → ℂ) (hF : ∀ i, Measurable (F i)) :
    ∫ w, ∏ i, F i (fun x => w x) ∂(multivariateGaussian 0 S) =
      ∏ i, ∫ w, F i (fun x => w x) ∂(multivariateGaussian 0 S) := by
  have h1 := (st_gauss_iindep hS Y h).comp F hF
  exact h1.integral_fun_prod_eq_prod_integral fun i =>
    ((hF i).comp (by fun_prop)).aestronglyMeasurable
end

theorem st_cov_zero {h f : ℝ → ℝ} {L Nt j : ℕ} [NeZero (L ^ Nt)] {σ aD a T s : ℝ} (hT : 0 ≤ cov_Tj L σ j)
    (x y : norm_Site 4 (L ^ Nt)) (hxy : T ≤ cov_len (y - x)) : mom_cov h f L Nt j σ aD a T s x y = 0 := by
  rw [mom_cov, cov_Gam_range cov_len_ok aD a hT _ hxy, mul_zero]

/-- **Step 1 of the proof of prop:step, the factorisation of `𝔼₊` over separated sets**, for the covariance of one scale.
The sets `Yᵢ` have pairwise graph distance at least `T`; in the text `T = σ L^(j+1)/2`. -/
theorem st_E_prod {N : ℕ} {h f : ℝ → ℝ} (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {P L Nt j jm : ℕ} [NeZero L]
    {σ aD a T s : ℝ} (K : mom_Scale P L Nt j jm σ aD a T s) {κ : Type*} [Fintype κ]
    (Y : κ → Set (norm_Site 4 (L ^ Nt)))
    (hY : ∀ i i', i ≠ i' → ∀ x ∈ Y i, ∀ y ∈ Y i', T ≤ cov_len (y - x))
    (F : ∀ i, (Y i → ℝ) → ℂ) (hF : ∀ i, Measurable (F i)) :
    ∫ w, ∏ i, F i (fun x => w x) ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) =
      ∏ i, ∫ w, F i (fun x => w x) ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) :=
  st_gauss_prod (K.psd H hN h0) Y (fun i i' hi x hx y hy =>
    st_cov_zero (mom_Tj_nonneg (Nat.cast_nonneg L) K.σ0.le j) x y (hY i i' hi x hx y hy)) F hF
end Rg
