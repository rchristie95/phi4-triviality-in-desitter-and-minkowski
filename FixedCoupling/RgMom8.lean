import FixedCoupling.RgMom7

/-!
`notes/t3_covariance.md`, Proposition 6, first part: on polynomials the Gaussian expectation is the exponential of
the Laplacian, `E F(φ + ζ) = (e^(Δ_S/2) F)(φ)` for a centred Gaussian vector `ζ` with covariance `S` on a finite
index set: `mom_heat`.

* A polynomial of degree at most `k` is a smooth function with `D^(k+1) F = 0` (`mom_pol (k+1) F`); for honest
  polynomials this is `norm_poly_deriv` of `RgNorm3`. The values are in any real Banach space.
* `mom_Dl S F φ = ∑_(x,y) S(x,y) ∂_x ∂_y F(φ)` is `Δ_S`, `mom_eDl c S K F = ∑_(m < K) (c^m/m!) Δ_S^m F` the
  exponential series; it is finite: `Δ_S^m F = 0` for `2m > k` (`mom_Dl_iter_zero`).

The text says "`E₊ θ = e^((1/2)Δ_Γ)` on polynomials" without proof. The proof here: `E F(φ + √t ζ)` is a polynomial
`∑ t^m L_m F(φ)` in `t`, it is a semigroup in `t`, so `m L_m = L_1 L_(m-1)`, and `L_1 = Δ_S/2`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace Rg

/-! ### Polynomials -/

section pol
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Polynomials of degree below `K`. -/
def mom_pol (K : ℕ) (F : E → A) : Prop := ContDiff ℝ ∞ F ∧ ∀ ψ, iteratedFDeriv ℝ K F ψ = 0

lemma mom_le (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma mom_taylor1 : ∀ (K : ℕ) (u : ℕ → ℝ → A) (_ : ∀ m t, HasDerivAt (u m) (u (m + 1) t) t)
    (_ : ∀ t, u K t = 0) (t : ℝ), u 0 t = ∑ m ∈ range K, (t ^ m / m.factorial) • u m 0 := by
  intro K
  induction K with
  | zero => intro u _ h0 t; simpa using h0 t
  | succ K ih =>
    intro u hu h0 t
    have h1 := ih (fun m => u (m + 1)) (fun m t => hu (m + 1) t) h0
    simp only [zero_add] at h1
    set g : ℝ → A := fun t => u 0 t - ∑ m ∈ range (K + 1), (t ^ m / m.factorial) • u m 0 with hg
    have hd : ∀ t, HasDerivAt g 0 t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => ∑ m ∈ range (K + 1), (t ^ m / m.factorial) • u m 0)
          (∑ m ∈ range (K + 1), ((m : ℝ) * t ^ (m - 1) / m.factorial) • u m 0) t :=
        HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow m t).div_const _).smul_const _
      have h3 := (hu 0 t).sub h2
      have h4 : u (0 + 1) t - ∑ m ∈ range (K + 1), ((m : ℝ) * t ^ (m - 1) / m.factorial) • u m 0 = 0 := by
        rw [zero_add, h1 t, Finset.sum_range_succ', sub_eq_zero]
        simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        have : ((m:ℝ) + 1) ≠ 0 := by positivity
        have : (m.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [h4] at h3; exact h3
    have h5 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    have h6 : g 0 = 0 := by
      simp only [hg]
      rw [Finset.sum_range_succ']
      simp
    rw [h6] at h5
    exact sub_eq_zero.1 h5

lemma mom_line {F : E → A} (hF : ContDiff ℝ ∞ F) (φ x : E) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m F (φ + s • x) (fun _ => x))
      (iteratedFDeriv ℝ (m + 1) F (φ + t • x) (fun _ => x)) t := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) (φ + t • x) :=
    (hF.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m)) _
  have h2 : HasDerivAt (fun s : ℝ => φ + s • x) x t := by
    simpa using ((hasDerivAt_id t).smul_const x).const_add φ
  have h3 := h1.hasFDerivAt.comp_hasDerivAt t h2
  have h4 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) A fun _ => x).hasFDerivAt).comp_hasDerivAt
    t h3
  rw [iteratedFDeriv_succ_apply_left]
  exact h4

/-- Taylor's formula for polynomials. -/
lemma mom_taylor {K : ℕ} {F : E → A} (hF : mom_pol K F) (φ x : E) (s : ℝ) :
    F (φ + s • x) = ∑ m ∈ range K, (s ^ m / m.factorial) • iteratedFDeriv ℝ m F φ (fun _ => x) := by
  have := mom_taylor1 K (fun m t => iteratedFDeriv ℝ m F (φ + t • x) (fun _ => x))
    (fun m t => mom_line hF.1 φ x m t) (fun t => by simp [hF.2]) s
  simpa using this

lemma mom_iso_zero {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (g : B ≃ₗᵢ[ℝ] C) {G : E → B} {K : ℕ} (hG : ∀ ψ, iteratedFDeriv ℝ K G ψ = 0) (ψ : E) :
    iteratedFDeriv ℝ K (g ∘ G) ψ = 0 := by
  rw [← norm_eq_zero, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, hG ψ, norm_zero]

lemma mom_iter_zero {F : E → A} (n : ℕ) : ∀ K, (∀ ψ, iteratedFDeriv ℝ (K + n) F ψ = 0) →
    ∀ ψ, iteratedFDeriv ℝ K (iteratedFDeriv ℝ n F) ψ = 0 := by
  induction n with
  | zero => intro K h ψ; rw [iteratedFDeriv_zero_eq_comp]; exact mom_iso_zero (continuousMultilinearCurryFin0 ℝ E A).symm h ψ
  | succ n ih =>
    intro K h ψ
    rw [iteratedFDeriv_succ_eq_comp_left]
    refine mom_iso_zero (B := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) A)
      (C := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) A)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) A).symm (fun ψ => ?_) ψ
    rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, ih (K + 1) (fun ψ => by
      have := h ψ; rwa [show K + 1 + n = K + (n + 1) by ring]) ψ, norm_zero]

lemma mom_pol_iter {K : ℕ} {F : E → A} (hF : mom_pol K F) (n : ℕ) :
    ∀ ψ, iteratedFDeriv ℝ K (iteratedFDeriv ℝ n F) ψ = 0 :=
  mom_iter_zero n K (norm_deriv_zero hF.2 _ (Nat.le_add_right _ _))

lemma mom_pol.comp_iter {K : ℕ} {F : E → A} (hF : mom_pol K F) (n : ℕ) {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (l : (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) A) →L[ℝ] B) :
    mom_pol K fun φ => l (iteratedFDeriv ℝ n F φ) := by
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ n F) := hF.1.iteratedFDeriv_right (by simp)
  refine ⟨l.contDiff.comp h1, fun ψ => ?_⟩
  have := l.iteratedFDeriv_comp_left (h1.contDiffAt (x := ψ)) (i := K) (by exact_mod_cast le_top)
  rw [show (fun φ => l (iteratedFDeriv ℝ n F φ)) = l ∘ iteratedFDeriv ℝ n F from rfl, this,
    mom_pol_iter hF n ψ]
  ext; simp

lemma mom_pol.smul {K : ℕ} {F : E → A} (hF : mom_pol K F) (c : ℝ) : mom_pol K fun φ => c • F φ := by
  refine ⟨hF.1.const_smul c, fun ψ => ?_⟩
  have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) (f := F) (i := K) (x := ψ)
    (hF.1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun φ => c • F φ) = c • F from rfl, this, hF.2 ψ, smul_zero]

/-- A polynomial in one real variable with values in a normed space that vanishes on `[0, ∞)` is zero. -/
lemma mom_coeff {K : ℕ} (c : ℕ → A) (h : ∀ t : ℝ, 0 ≤ t → ∑ m ∈ range K, t ^ m • c m = 0) :
    ∀ m < K, c m = 0 := by
  intro m hm
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) (c m)).2 fun g => ?_
  set p : Polynomial ℝ := ∑ m ∈ range K, Polynomial.C (g (c m)) * Polynomial.X ^ m with hp
  have h1 : ∀ t : ℝ, 0 ≤ t → p.IsRoot t := fun t ht => by
    have := congrArg g (h t ht)
    rw [map_sum, map_zero] at this
    rw [Polynomial.IsRoot, hp, Polynomial.eval_finsetSum]
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_smul,
        smul_eq_mul]
      ring
  have h2 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ici_infinite (0:ℝ)).mono fun t ht => h1 t ht)
  have h3 : p.coeff m = g (c m) := by
    rw [hp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hm)]
  rw [← h3, h2, Polynomial.coeff_zero]

end pol

/-! ### The Gaussian measure on `V → ℝ` -/

section ga
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The centred Gaussian measure with covariance `S` on `V → ℝ`. -/
noncomputable def mom_ga (S : Matrix V V ℝ) : Measure (V → ℝ) :=
  (multivariateGaussian 0 S).map (PiLp.continuousLinearEquiv 2 ℝ fun _ : V => ℝ)

lemma mom_ga_eq (S : Matrix V V ℝ) : mom_ga S = (multivariateGaussian 0 S).map WithLp.ofLp := rfl

instance (S : Matrix V V ℝ) : IsGaussian (mom_ga S) := by unfold mom_ga; infer_instance

instance (S : Matrix V V ℝ) : IsProbabilityMeasure (mom_ga S) := by unfold mom_ga; infer_instance

lemma mom_ga_integral {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (S : Matrix V V ℝ) {G : (V → ℝ) → A}
    (hG : Continuous G) : ∫ x, G x ∂(mom_ga S) = ∫ ζ, G (WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) := by
  rw [mom_ga_eq, integral_map (by fun_prop) hG.aestronglyMeasurable]

lemma mom_ga_int (S : Matrix V V ℝ) (n : ℕ) : Integrable (fun x : V → ℝ => ‖x‖ ^ n) (mom_ga S) := by
  have h := IsGaussian.memLp_id (mom_ga S) (n : ENNReal) (ENNReal.natCast_ne_top n)
  simpa using h.integrable_norm_pow'

lemma mom_smul_psd {S : Matrix V V ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (t • S).PosSemidef :=
  hS.smul ht

lemma mom_ga_scale {S : Matrix V V ℝ} (hS : S.PosSemidef) (c : ℝ) :
    (mom_ga S).map (fun x => c • x) = mom_ga ((c * c) • S) := by
  have h1 := mom_gauss_map hS (c • (1 : Matrix V V ℝ))
  have h2 : (c • (1 : Matrix V V ℝ)) * S * (c • (1 : Matrix V V ℝ)).transpose = (c * c) • S := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  rw [h2] at h1
  rw [mom_ga_eq, mom_ga_eq, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x v
  simp [Matrix.smul_apply, Matrix.one_apply]

lemma mom_ga_add {S₁ S₂ : Matrix V V ℝ} (h1 : S₁.PosSemidef) (h2 : S₂.PosSemidef) :
    ((mom_ga S₁).prod (mom_ga S₂)).map (fun p => p.1 + p.2) = mom_ga (S₁ + S₂) := by
  rw [mom_ga_eq, mom_ga_eq, mom_ga_eq, ← cov_gauss_add h1 h2,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma mom_ga_cov {S : Matrix V V ℝ} (hS : S.PosSemidef) (v w : V) :
    ∫ x, x v * x w ∂(mom_ga S) = S v w := by
  rw [mom_ga_integral S (by fun_prop), ← covariance_eval_multivariateGaussian (μ := 0) hS v w, covariance]
  have h0 : ∀ u : V, ∫ x : EuclideanSpace ℝ V, x u ∂(multivariateGaussian 0 S) = 0 := fun u => by
    have := ((EuclideanSpace.proj u : EuclideanSpace ℝ V →L[ℝ] ℝ)).integral_comp_id_comm
      (μ := multivariateGaussian 0 S) IsGaussian.integrable_id
    simpa using this
  simp only [h0, sub_zero]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma mom_ga_ml (S : Matrix V V ℝ) {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => V → ℝ) A) :
    Integrable (fun x : V → ℝ => T fun _ => x) (mom_ga S) := by
  have hc : Continuous fun x : V → ℝ => T fun _ => x := T.cont.comp (continuous_pi fun _ => continuous_id)
  refine ((mom_ga_int S n).const_mul ‖T‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simpa using T.le_opNorm fun _ => x

/-- `T ↦ E T(ζ, …, ζ)`. -/
noncomputable def mom_I (S : Matrix V V ℝ) (n : ℕ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin n => V → ℝ) A) →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun T => ∫ x, T (fun _ => x) ∂(mom_ga S)
      map_add' := fun T T' => integral_add (mom_ga_ml S T) (mom_ga_ml S T')
      map_smul' := fun c T => integral_smul c _ } (∫ x : V → ℝ, ‖x‖ ^ n ∂(mom_ga S)) fun T => by
    refine (norm_integral_le_of_norm_le ((mom_ga_int S n).const_mul ‖T‖)
      (Filter.Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · simpa using T.le_opNorm fun _ => x
    · rw [integral_const_mul, mul_comm]

lemma mom_I_apply (S : Matrix V V ℝ) {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => V → ℝ) A) :
    mom_I S n T = ∫ x, T (fun _ => x) ∂(mom_ga S) := rfl

/-- Odd moments vanish. -/
lemma mom_I_odd {S : Matrix V V ℝ} (hS : S.PosSemidef) {n : ℕ} (hn : Odd n)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => V → ℝ) A) : mom_I S n T = 0 := by
  have h1 := mom_ga_scale hS (-1)
  rw [show (-1 : ℝ) * -1 = 1 by norm_num, one_smul] at h1
  have hc : Continuous fun x : V → ℝ => T fun _ => x := T.cont.comp (continuous_pi fun _ => continuous_id)
  have h2 : mom_I S n T = -mom_I S n T := by
    conv_lhs => rw [mom_I_apply, ← h1, integral_map (by fun_prop) hc.aestronglyMeasurable]
    rw [mom_I_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have := T.map_smul_univ (fun _ => (-1:ℝ)) (fun _ => x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow] at this
    simpa using this
  have h3 : (2:ℝ) • mom_I S n T = 0 := by rw [two_smul]; nth_rw 1 [h2]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- The coefficients in the expansion of `E F(φ + √t ζ)`. -/
noncomputable def mom_Lb (S : Matrix V V ℝ) (b : ℕ) (F : (V → ℝ) → A) (φ : V → ℝ) : A :=
  ((2 * b).factorial : ℝ)⁻¹ • mom_I S (2 * b) (iteratedFDeriv ℝ (2 * b) F φ)

variable {K : ℕ} {F : (V → ℝ) → A} {S : Matrix V V ℝ}

lemma mom_Lb_pol (hF : mom_pol K F) (b : ℕ) : mom_pol K (mom_Lb S b F) :=
  (hF.comp_iter (2 * b) (mom_I S (2 * b))).smul _

lemma mom_Lb_zero (hF : mom_pol K F) {b : ℕ} (hb : K ≤ 2 * b) : mom_Lb S b F = 0 := by
  ext φ
  rw [mom_Lb, norm_deriv_zero hF.2 _ hb, map_zero, smul_zero]; rfl

lemma mom_Lb_smul (hF : mom_pol K F) (b : ℕ) (c : ℝ) :
    mom_Lb S b (fun φ => c • F φ) = fun φ => c • mom_Lb S b F φ := by
  ext φ
  have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) (f := F) (i := 2 * b) (x := φ)
    (hF.1.contDiffAt.of_le (mom_le _))
  rw [mom_Lb, mom_Lb, show (fun φ => c • F φ) = c • F from rfl, this, map_smul, smul_comm]

lemma mom_sum_even (a : ℕ → A) (K : ℕ) (h : ∀ m, a (2 * m + 1) = 0) :
    ∑ n ∈ range (2 * K), a n = ∑ m ∈ range K, a (2 * m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h, add_zero,
      Finset.sum_range_succ _ K]

lemma mom_pol_int (hF : mom_pol K F) (φ : V → ℝ) (c : ℝ) :
    Integrable (fun x : V → ℝ => F (φ + c • x)) (mom_ga S) := by
  simp only [mom_taylor hF]
  exact integrable_finsetSum _ fun m _ => (mom_ga_ml S _).smul _

/-- `E F(φ + √t ζ) = ∑ t^m L_m F(φ)`. -/
lemma mom_expand (hS : S.PosSemidef) (hF : mom_pol K F) (φ : V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, F (φ + √t • x) ∂(mom_ga S) = ∑ m ∈ range K, t ^ m • mom_Lb S m F φ := by
  have hF2 : mom_pol (2 * K) F := ⟨hF.1, norm_deriv_zero hF.2 _ (by omega)⟩
  simp only [mom_taylor hF2]
  have hi : ∀ m ∈ range (2 * K), Integrable (fun x : V → ℝ => (√t ^ m / (m.factorial : ℝ)) •
      iteratedFDeriv ℝ m F φ fun _ => x) (mom_ga S) := fun m _ => (mom_ga_ml S (iteratedFDeriv ℝ m F φ)).smul _
  rw [integral_finsetSum _ hi]
  simp only [integral_smul, ← mom_I_apply]
  rw [mom_sum_even _ K fun m => by rw [mom_I_odd hS ⟨m, rfl⟩, smul_zero]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mom_Lb, smul_smul, pow_mul, Real.sq_sqrt ht, div_eq_mul_inv]

/-- The semigroup property. -/
lemma mom_semi (hS : S.PosSemidef) (hF : mom_pol K F) (φ : V → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ x, ∫ y, F (φ + √s • x + √t • y) ∂(mom_ga S) ∂(mom_ga S) = ∫ x, F (φ + √(s + t) • x) ∂(mom_ga S) := by
  have hFc := hF.1.continuous
  have e : ∀ r : ℝ, 0 ≤ r → (mom_ga S).map (fun x => √r • x) = mom_ga (r • S) := fun r hr => by
    rw [mom_ga_scale hS, Real.mul_self_sqrt hr]
  have h1 := mom_ga_add (mom_smul_psd hS hs) (mom_smul_psd hS ht)
  have hi : Integrable (fun p : (V → ℝ) × (V → ℝ) => F (φ + (p.1 + p.2)))
      ((mom_ga (s • S)).prod (mom_ga (t • S))) := by
    have h2 := mom_pol_int (S := s • S + t • S) hF φ 1
    simp only [one_smul] at h2
    rw [← h1, integrable_map_measure (by fun_prop) (by fun_prop)] at h2
    exact h2
  have h3 := integral_prod _ hi
  have h4 : ∫ x, F (φ + √(s + t) • x) ∂(mom_ga S) = ∫ z, F (φ + z) ∂(mom_ga (s • S + t • S)) := by
    rw [← add_smul, ← e (s + t) (by positivity), integral_map (by fun_prop) (by fun_prop)]
  rw [h4, ← h1, integral_map (by fun_prop) (by fun_prop), h3]
  have h5 := hi.integral_prod_left.aestronglyMeasurable
  rw [← e s hs] at h5 ⊢
  rw [integral_map (by fun_prop) h5]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [← e t ht, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_assoc]


/-- The recursion for the coefficients. -/
lemma mom_rec (hS : S.PosSemidef) (hF : mom_pol K F) (φ : V → ℝ) {m : ℕ} (hK : 1 < K) (hm : m < K) :
    ((m : ℝ) + 1) • mom_Lb S (m + 1) F φ = mom_Lb S 1 (mom_Lb S m F) φ := by
  have h1 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∑ m ∈ range K, (s + t) ^ m • mom_Lb S m F φ =
      ∑ b ∈ range K, t ^ b • ∑ a ∈ range K, s ^ a • mom_Lb S a (mom_Lb S b F) φ := by
    intro s t hs ht
    rw [← mom_expand hS hF φ (add_nonneg hs ht), ← mom_semi hS hF φ hs ht]
    simp only [mom_expand hS hF _ ht]
    have hi : ∀ b ∈ range K, Integrable (fun x : V → ℝ => t ^ b • mom_Lb S b F (φ + √s • x)) (mom_ga S) :=
      fun b _ => (mom_pol_int (mom_Lb_pol hF b) φ (√s)).smul _
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul, mom_expand hS (mom_Lb_pol hF b) φ hs]
  have hp : ∀ (c : ℕ → A) (t s : ℝ), HasDerivAt (fun s : ℝ => ∑ m ∈ range K, (s + t) ^ m • c m)
      (∑ m ∈ range K, ((m : ℝ) * (s + t) ^ (m - 1)) • c m) s := fun c t s =>
    HasDerivAt.fun_sum fun m _ => by
      have := ((hasDerivAt_id s).add_const t).pow m
      simpa using this.smul_const (c m)
  have h2 : ∀ t : ℝ, 0 ≤ t → ∑ m ∈ range K, ((m : ℝ) * t ^ (m - 1)) • mom_Lb S m F φ =
      ∑ b ∈ range K, t ^ b • mom_Lb S 1 (mom_Lb S b F) φ := by
    intro t ht
    have a1 := (hp (fun m => mom_Lb S m F φ) t 0).hasDerivWithinAt (s := Set.Ici 0)
    have a2 : HasDerivAt (fun s : ℝ => ∑ b ∈ range K, t ^ b • ∑ a ∈ range K,
        s ^ a • mom_Lb S a (mom_Lb S b F) φ) (∑ b ∈ range K, t ^ b • mom_Lb S 1 (mom_Lb S b F) φ) 0 := by
      refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_const_smul _ ?_
      have := hp (fun a => mom_Lb S a (mom_Lb S b F) φ) 0 0
      simp only [add_zero] at this
      convert this using 1
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 hK)]
      · simp
      · intro a _ ha
        rcases Nat.lt_or_gt_of_ne ha with h | h
        · obtain rfl : a = 0 := by omega
          simp
        · rw [zero_pow (by omega), mul_zero, zero_smul]
    have a3 := a1.congr_of_mem (f₁ := fun s : ℝ => ∑ b ∈ range K, t ^ b • ∑ a ∈ range K,
        s ^ a • mom_Lb S a (mom_Lb S b F) φ) (fun s hs => (h1 s t hs ht).symm) Set.self_mem_Ici
    have := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ a3 a2.hasDerivWithinAt
    simpa using this
  have h3 := mom_coeff (K := K) (fun m => ((m : ℝ) + 1) • mom_Lb S (m + 1) F φ - mom_Lb S 1 (mom_Lb S m F) φ)
    (fun t ht => by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero, ← h2 t ht]
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [Finset.sum_range_succ, mom_Lb_zero hF (b := K' + 1) (by omega), Finset.sum_range_succ']
      simp only [Pi.zero_apply, smul_zero, add_zero, Nat.cast_zero, zero_mul, zero_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul]; congr 1; push_cast; ring) m hm
  exact sub_eq_zero.1 h3

/-! ### The Laplacian -/

/-- `Δ_S F(φ) = ∑ S(x,y) ∂_x ∂_y F(φ)`. -/
noncomputable def mom_Dl (S : Matrix V V ℝ) (F : (V → ℝ) → A) (φ : V → ℝ) : A :=
  ∑ x, ∑ y, S x y • iteratedFDeriv ℝ 2 F φ ![Pi.single x 1, Pi.single y 1]

variable [CompleteSpace A]

lemma mom_I_two (hS : S.PosSemidef) (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V → ℝ) A) :
    mom_I S 2 T = ∑ x, ∑ y, S x y • T ![Pi.single x 1, Pi.single y 1] := by
  have h1 : ∀ z : V → ℝ, T (fun _ => z) = ∑ x, ∑ y, (z x * z y) • T ![Pi.single x 1, Pi.single y 1] := by
    intro z
    have e1 : (fun _ : Fin 2 => z) = fun _ => ∑ x, z x • (Pi.single x (1:ℝ) : V → ℝ) := by
      funext _
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e1, T.map_sum]
    rw [← (finTwoArrowEquiv V).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have := T.map_smul_univ ![z x, z y] ![Pi.single x 1, Pi.single y 1]
    rw [Fin.prod_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hi : ∀ x y : V, Integrable (fun z : V → ℝ => z x * z y) (mom_ga S) := fun x y => by
    refine (mom_ga_int S 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, pow_two]
    exact mul_le_mul (norm_le_pi_norm z x) (norm_le_pi_norm z y) (norm_nonneg _) (norm_nonneg _)
  rw [mom_I_apply]
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y).smul_const _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hi x y).smul_const _]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_smul_const, mom_ga_cov hS]

lemma mom_Lb_one (hS : S.PosSemidef) (F : (V → ℝ) → A) (φ : V → ℝ) :
    mom_Lb S 1 F φ = (1 / 2 : ℝ) • mom_Dl S F φ := by
  rw [mom_Lb, mom_Dl, ← mom_I_two hS]
  norm_num

/-- `Δ_S F(φ) = E D²F(φ)(ζ, ζ)`. -/
lemma mom_Dl_eq (hS : S.PosSemidef) (F : (V → ℝ) → A) (φ : V → ℝ) :
    mom_Dl S F φ = mom_I S 2 (iteratedFDeriv ℝ 2 F φ) := by rw [mom_Dl, ← mom_I_two hS]

lemma mom_Dl_pol (hS : S.PosSemidef) (hF : mom_pol K F) : mom_pol K (mom_Dl S F) := by
  have := hF.comp_iter 2 (mom_I S 2)
  have e : mom_Dl S F = fun φ => mom_I S 2 (iteratedFDeriv ℝ 2 F φ) := funext fun φ => mom_Dl_eq hS F φ
  rwa [e]

/-- `Δ_S` lowers the degree by two. -/
lemma mom_Dl_deg (hS : S.PosSemidef) (hF : mom_pol (K + 2) F) : mom_pol K (mom_Dl S F) := by
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 F) := hF.1.iteratedFDeriv_right (by simp)
  have e : mom_Dl S F = mom_I S 2 ∘ iteratedFDeriv ℝ 2 F := funext fun φ => mom_Dl_eq hS F φ
  rw [e]
  refine ⟨(mom_I S 2).contDiff.comp h1, fun ψ => ?_⟩
  rw [(mom_I S 2).iteratedFDeriv_comp_left (h1.contDiffAt (x := ψ)) (i := K) (mom_le _), mom_iter_zero 2 K hF.2 ψ]
  ext; simp

lemma mom_Dl_iter_pol (hS : S.PosSemidef) (hF : mom_pol K F) (m : ℕ) : mom_pol K ((mom_Dl S)^[m] F) := by
  induction m with
  | zero => exact hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact mom_Dl_pol hS ih

/-- The exponential series is finite: `Δ_S^m F = 0` if `F` has degree below `2m`. -/
lemma mom_Dl_iter_zero (hS : S.PosSemidef) : ∀ (m : ℕ) {F : (V → ℝ) → A}, mom_pol (2 * m) F →
    (mom_Dl S)^[m] F = 0
  | 0, F, hF => by
    ext φ
    have := hF.2 φ
    rw [← norm_eq_zero, Nat.mul_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at this
    simpa using this
  | m + 1, F, hF => by
    rw [Function.iterate_succ_apply]
    exact mom_Dl_iter_zero hS m (mom_Dl_deg hS hF)

lemma mom_Lb_iter (hS : S.PosSemidef) (hF : mom_pol K F) : ∀ m < K, ∀ φ,
    mom_Lb S m F φ = ((1 / 2 : ℝ) ^ m / m.factorial) • (mom_Dl S)^[m] F φ := by
  intro m
  induction m with
  | zero =>
    intro _ φ
    have h1 := mom_expand hS hF φ le_rfl
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun m _ hm => by
      rw [zero_pow hm, zero_smul]] at h1
    simpa using h1.symm
  | succ m ih =>
    intro hm φ
    have h1 := mom_rec hS hF φ (m := m) (by omega) (by omega)
    have h2 : mom_Lb S m F = fun φ => ((1 / 2 : ℝ) ^ m / m.factorial) • (mom_Dl S)^[m] F φ :=
      funext fun φ => ih (by omega) φ
    rw [h2, mom_Lb_smul (mom_Dl_iter_pol hS hF m)] at h1
    simp only at h1
    rw [mom_Lb_one hS, ← Function.iterate_succ_apply' (mom_Dl S),
      smul_smul] at h1
    have h3 : ((m:ℝ) + 1) ≠ 0 := by positivity
    rw [← inv_smul_smul₀ h3 (mom_Lb S (m + 1) F φ), h1, smul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp

/-- `e^(c Δ_S)` on polynomials of degree below `K`. -/
noncomputable def mom_eDl (c : ℝ) (S : Matrix V V ℝ) (K : ℕ) (F : (V → ℝ) → A) (φ : V → ℝ) : A :=
  ∑ m ∈ range K, (c ^ m / m.factorial) • (mom_Dl S)^[m] F φ

/-- The value does not depend on `K`, if `F` has degree below `K`. -/
lemma mom_eDl_ext (hS : S.PosSemidef) (hF : mom_pol K F) (c : ℝ) {K' : ℕ} (hK : K ≤ K') :
    mom_eDl c S K' F = mom_eDl c S K F := by
  ext φ
  refine (Finset.sum_subset (Finset.range_mono hK) fun m _ hm => ?_).symm
  have h1 : K ≤ m := by simpa using hm
  rw [mom_Dl_iter_zero hS m ⟨hF.1, norm_deriv_zero hF.2 _ (by omega)⟩, Pi.zero_apply, smul_zero]

/-- **`E₊ θ F = e^(Δ_S/2) F` on polynomials.** -/
theorem mom_heat (hS : S.PosSemidef) (hF : mom_pol K F) (φ : V → ℝ) :
    ∫ ζ, F (φ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) = mom_eDl (1 / 2) S K F φ := by
  have h1 := mom_expand hS hF φ zero_le_one
  have hc := hF.1.continuous
  rw [Real.sqrt_one, mom_ga_integral S (by fun_prop)] at h1
  simp only [one_smul, one_pow] at h1
  rw [h1, mom_eDl]
  exact Finset.sum_congr rfl fun m hm => mom_Lb_iter hS hF m (Finset.mem_range.1 hm) φ

end ga
end Rg
