import FixedCoupling.RgMom8

/-!
`notes/t3_covariance.md`, **Proposition 6**, the bounds. `F` is a polynomial of degree at most `A` in the field.

* `mom_Dl_T`: if `E p(ζ)² ≤ e`, then `‖Δ_S F‖_T(φ) ≤ A² e ‖F‖_T(φ)` for the Taylor norm with the seminorm `p`, at every
  `φ` (the text: at `φ = 0`): one contraction costs `A² e`.
* `mom_eDl_T`: `‖e^(c Δ_S) F‖_T ≤ exp(|c| A² e) ‖F‖_T`.
* `mom_second`: `E ‖ζ‖²_(l,Φ(b^□)) ≤ C l₀⁻² σ^(-2P-10)` for `ζ` of covariance `Γ_(j+1)`.
* `mom_prop6`: for `l₀ ≥ L^(2P+9)`, `L ≥ L₀`, `𝔥 ≥ l = l₀ L^(-j)`, `F` depending on the field on `Y ⊆ b^□` only: each
  contraction costs at most `A² (l/𝔥)²`, and `‖E₊ θ F‖`, `‖e^(± Δ_Γ/2) F‖ ≤ exp(A²/2) ‖F‖`, in `‖·‖_(𝔥, T(φ))`. So
  `C_A = exp(A²/2)`, independent of `L`.

Differences from the text. Torus, and the hypotheses of `mom_Scale`, as in `RgMom6` (`sΓ`, `s ≤ 1/d_j`, in
place of `Γ`). `Y` is any set of sites in the cube `b^□` enlarged as in Lemma 3. Any `φ`, not only `φ = 0`.
The Taylor norm is the one with product directions `f₁, …, f_n` (`norm_T`); the norm (2.29) of [P] with test functions of
`n` variables is not treated. The values of `F` are in any real Banach space.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace Rg

local notation "ℝ≥0∞" => ENNReal

section dir
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The derivatives of a directional derivative. -/
lemma mom_dir {F : E → A} (hF : ContDiff ℝ ∞ F) (n : ℕ) (φ v : E) (f : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ F y v) φ f =
      iteratedFDeriv ℝ (n + 1) F φ (Fin.snoc f v : Fin (n + 1) → E) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  rw [iteratedFDeriv_succ_apply_right, Fin.snoc_last, Fin.init_snoc]
  have := (ContinuousLinearMap.apply ℝ A v).iteratedFDeriv_comp_left (h1.contDiffAt (x := φ)) (i := n) (mom_le _)
  have h2 := congrArg (fun T => T f) this
  exact h2

lemma mom_dir2 {F : E → A} (hF : ContDiff ℝ ∞ F) (n : ℕ) (φ v : E) (f : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => iteratedFDeriv ℝ 2 F y fun _ => v) φ f =
      iteratedFDeriv ℝ (n + 2) F φ (Fin.snoc (Fin.snoc f v : Fin (n + 1) → E) v : Fin (n + 2) → E) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have h2 : (fun y => iteratedFDeriv ℝ 2 F y fun _ => v) = fun y => fderiv ℝ (fun z => fderiv ℝ F z v) y v := by
    funext y
    rw [iteratedFDeriv_two_apply]
    have := (ContinuousLinearMap.apply ℝ A v).hasFDerivAt.comp y
      ((h1.differentiable (by simp)) y).hasFDerivAt
    have h3 : HasFDerivAt (fun z => fderiv ℝ F z v) _ y := this
    rw [h3.fderiv]
    rfl
  rw [h2, mom_dir (h1.clm_apply contDiff_const) n φ v f, mom_dir hF]

lemma mom_T_smul (p : Seminorm ℝ E) {F : E → A} (hF : ContDiff ℝ ∞ F) (c : ℝ) (φ : E) :
    norm_T p (fun y => c • F y) φ ≤ ENNReal.ofReal |c| * norm_T p F φ := by
  rw [norm_T, norm_T, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [norm_A, norm_A, mul_left_comm]
  refine mul_le_mul_right (norm_D_le fun f hf => ?_) _
  have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) (f := F) (i := n) (x := φ)
    (hF.contDiffAt.of_le (mom_le _))
  rw [show (fun y => c • F y) = c • F from rfl, this, _root_.smul_apply, eNorm_smul]
  refine mul_le_mul' (le_of_eq ?_) (norm_le_D p F φ f hf)
  rw [← ofReal_norm, Real.norm_eq_abs]

lemma mom_T_sum (p : Seminorm ℝ E) (φ : E) {F : ℕ → E → A} (hF : ∀ m, ContDiff ℝ ∞ (F m)) (K : ℕ) :
    norm_T p (fun y => ∑ m ∈ range K, F m y) φ ≤ ∑ m ∈ range K, norm_T p (F m) φ := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [norm_T_const]; simp
  | succ K ih =>
    simp only [Finset.sum_range_succ]
    exact (norm_T_add_le p (ContDiff.sum fun m _ => hF m) (hF K) φ).trans (add_le_add ih le_rfl)

end dir

section lap
variable {V A : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {S : Matrix V V ℝ} {F : (V → ℝ) → A} {p : Seminorm ℝ (V → ℝ)} {e : ℝ}

/-- `Dⁿ(Δ_S F)(φ)(f) = E Dⁿ⁺²F(φ)(f, ζ, ζ)`. -/
lemma mom_D_Dl (hS : S.PosSemidef) (hF : ContDiff ℝ ∞ F) (n : ℕ) (φ : V → ℝ) (f : Fin n → V → ℝ) :
    iteratedFDeriv ℝ n (mom_Dl S F) φ f = ∫ z, iteratedFDeriv ℝ (n + 2) F φ
      (Fin.snoc (Fin.snoc f z : Fin (n + 1) → V → ℝ) z : Fin (n + 2) → V → ℝ) ∂(mom_ga S) := by
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 F) := hF.iteratedFDeriv_right (by simp)
  have e1 : mom_Dl S F = mom_I S 2 ∘ iteratedFDeriv ℝ 2 F := funext fun φ => mom_Dl_eq hS F φ
  rw [e1, (mom_I S 2).iteratedFDeriv_comp_left (h1.contDiffAt (x := φ)) (i := n) (mom_le _)]
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, mom_I_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← mom_dir2 hF n φ z f]
  have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V → ℝ) A fun _ => z).iteratedFDeriv_comp_left
    (h1.contDiffAt (x := φ)) (i := n) (mom_le _)
  exact (congrArg (fun T => T f) this).symm

/-- One contraction. -/
lemma mom_D_le (hS : S.PosSemidef) (hF : ContDiff ℝ ∞ F) (he : 0 < e)
    (hi : Integrable (fun z => p z ^ 2) (mom_ga S)) (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ e) (n : ℕ) (φ : V → ℝ) :
    norm_D p (mom_Dl S F) n φ ≤ ENNReal.ofReal e * norm_D p F (n + 2) φ := by
  by_cases ht : norm_D p F (n + 2) φ = ⊤
  · rw [ht, ENNReal.mul_top (by simpa using he)]; exact le_top
  refine norm_D_le fun f hf => ?_
  rw [mom_D_Dl hS hF, ← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul he.le, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (norm_integral_le_of_norm_le (hi.mul_const (norm_D p F (n + 2) φ).toReal)
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · refine (norm_apply_le p F φ ht _ (Fin.snoc (Fin.snoc (fun _ => 1) (p z) : Fin (n + 1) → ℝ) (p z)) ?_).trans
      (le_of_eq ?_)
    · intro i
      refine Fin.lastCases (by simp) (fun i => ?_) i
      refine Fin.lastCases (by simp) (fun i => ?_) i
      simpa using hf i
    · rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp [pow_two]
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg

lemma mom_fac {n k : ℕ} {e : ℝ} (hn : n + 2 ≤ k) (he : 0 < e) :
    ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal e * ((n + 2).factorial : ℕ) ≤ ENNReal.ofReal (k ^ 2 * e) := by
  rw [show ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n.factorial : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_natCast (n + 2).factorial, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ((n + 2).factorial : ℝ) = (n + 2) * ((n + 1) * n.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h6 : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [h5]
  have h7 : ((n:ℝ) + 2) ≤ k := by exact_mod_cast hn
  calc _ = ((n:ℝ) + 2) * (n + 1) * e := by field_simp
    _ ≤ (k:ℝ) * k * e := by gcongr; linarith
    _ = _ := by ring

/-- `‖Δ_S F‖ ≤ A² e ‖F‖`. -/
theorem mom_Dl_T (hS : S.PosSemidef) {k : ℕ} (hF : mom_pol (k + 1) F) (he : 0 < e)
    (hi : Integrable (fun z => p z ^ 2) (mom_ga S)) (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ e) (φ : V → ℝ) :
    norm_T p (mom_Dl S F) φ ≤ ENNReal.ofReal (k ^ 2 * e) * norm_T p F φ := by
  have h1 : ∀ n, norm_A p (mom_Dl S F) n φ ≤ ENNReal.ofReal (k ^ 2 * e) * norm_A p F (n + 2) φ := by
    intro n
    by_cases hn : k + 1 ≤ n + 2
    · have h2 : norm_D p F (n + 2) φ = 0 := le_antisymm (norm_D_le fun f _ => by
        rw [norm_deriv_zero hF.2 _ hn]; simp) zero_le
      have h3 := mom_D_le hS hF.1 he hi hp n φ
      rw [h2, mul_zero, nonpos_iff_eq_zero] at h3
      rw [norm_A, h3, mul_zero]; exact zero_le
    · rw [norm_A]
      refine (mul_le_mul_right (mom_D_le hS hF.1 he hi hp n φ) _).trans ?_
      rw [norm_D_eq p F (n + 2), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left (mom_fac (by omega) he) _
  rw [norm_T, norm_T]
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 2) (fun a b h => Nat.add_right_cancel h)
    (fun n => norm_A p F n φ)

theorem mom_Dl_T_iter (hS : S.PosSemidef) {k : ℕ} (hF : mom_pol (k + 1) F) (he : 0 < e)
    (hi : Integrable (fun z => p z ^ 2) (mom_ga S)) (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ e) (φ : V → ℝ) (m : ℕ) :
    norm_T p ((mom_Dl S)^[m] F) φ ≤ ENNReal.ofReal ((k ^ 2 * e) ^ m) * norm_T p F φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine (mom_Dl_T hS (mom_Dl_iter_pol hS hF m) he hi hp φ).trans ?_
    refine (mul_le_mul_right ih _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ']

/-- `‖e^(c Δ_S) F‖ ≤ exp(|c| A² e) ‖F‖`. -/
theorem mom_eDl_T (hS : S.PosSemidef) {k : ℕ} (hF : mom_pol (k + 1) F) (he : 0 < e)
    (hi : Integrable (fun z => p z ^ 2) (mom_ga S)) (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ e) (φ : V → ℝ) (c : ℝ)
    (K : ℕ) :
    norm_T p (mom_eDl c S K F) φ ≤ ENNReal.ofReal (Real.exp (|c| * (k ^ 2 * e))) * norm_T p F φ := by
  have h0 := fun m => mom_Dl_iter_pol hS hF m
  refine (mom_T_sum p φ (F := fun m y => (c ^ m / m.factorial) • (mom_Dl S)^[m] F y)
    (fun m => (h0 m).1.const_smul _) K).trans ?_
  have h1 : ∀ m ∈ range K, norm_T p (fun y => (c ^ m / m.factorial) • (mom_Dl S)^[m] F y) φ ≤
      ENNReal.ofReal ((|c| * (k ^ 2 * e)) ^ m / m.factorial) * norm_T p F φ := fun m _ => by
    refine (mom_T_smul p (h0 m).1 _ φ).trans ((mul_le_mul_right (mom_Dl_T_iter hS hF he hi hp φ m) _).trans
      (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 2
    rw [abs_div, abs_pow, Nat.abs_cast, mul_pow]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sum_le_exp_of_nonneg (by positivity) K)) _

end lap

/-! ### The scales -/

variable {N : ℕ} {h f : ℝ → ℝ}

/-- The second moment of the norm of the field on one block. -/
lemma mom_second (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ l₀ : ℝ≥0, l₀ ≠ 0 →
      ∀ b ∈ (mom_grid (L ^ j) : Set (norm_Site 4 (L ^ Nt))), ∀ Y : Set (norm_Site 4 (L ^ Nt)),
      Y ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ)) →
      Integrable (fun ζ => mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2)
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
            C * (((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) := by
  classical
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_lemma3 H h0 P hN
  refine ⟨2 * C + 1, by positivity, fun L Nt j jm _ σ aD a T s K l₀ hl₀ b hb Y hY => ?_⟩
  have hσ := K.σ0
  have hL : (0:ℝ) < L := by have := K.hL; exact_mod_cast (by omega : 0 < L)
  have hl : (0:ℝ) < l₀ := by exact_mod_cast pos_iff_ne_zero.2 hl₀
  set κ : ℝ := ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set τ : ℝ := c₁ * l₀ ^ 2 * σ ^ (2 * P + 10) * ((L:ℝ) ^ 4)⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨h1, h2, h3⟩ := hC L Nt j jm σ aD a T s K l₀ τ hl₀ hτ0.le (le_of_eq (by rw [hτ]; field_simp)) {b}
    (by simpa using hb) (fun _ => Y) (by simpa using hY)
  simp only [Finset.sum_singleton, Finset.card_singleton, pow_one, Nat.cast_one, mul_one] at h1 h2 h3
  rw [show C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) = C * (τ * κ) by rw [hκ]; ring] at h2 h3
  set G : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)) → ℝ := fun ζ => mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2 with hG
  have hG0 : ∀ ζ, 0 ≤ G ζ := fun ζ => sq_nonneg _
  have hle : ∀ ζ, G ζ ≤ τ⁻¹ * (Real.exp (τ * G ζ) - 1) := fun ζ => by
    have := Real.add_one_le_exp (τ * G ζ)
    rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith
  have hi2 := (h1.sub (integrable_const (1:ℝ))).const_mul τ⁻¹
  have hi : Integrable G (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) := by
    refine hi2.mono' ((mom_cont _).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 ζ)]
    exact hle ζ
  refine ⟨hi, (integral_mono hi hi2 hle).trans ?_⟩
  have h4 : ∫ ζ, τ⁻¹ * (Real.exp (τ * G ζ) - 1) ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
      τ⁻¹ * (Real.exp (C * (τ * κ)) - 1) := by
    rw [integral_const_mul, integral_sub h1 (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
  refine h4.trans ?_
  set u := C * (τ * κ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : Real.exp u - 1 ≤ 2 * u := by
    -- `1 - u ≤ exp(-u)`, so `exp u - 1 ≤ u exp u ≤ 2u`
    have a1 := Real.add_one_le_exp (-u)
    have a2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have a3 := mul_le_mul_of_nonneg_right a1 (Real.exp_pos u).le
    have a4 := mul_le_mul_of_nonneg_left h3 hu0
    nlinarith
  calc _ ≤ τ⁻¹ * (2 * u) := by gcongr
    _ = 2 * C * κ := by rw [hu]; field_simp
    _ ≤ _ := by nlinarith

/-- **Proposition 6** of the T3 note. -/
theorem mom_prop6 (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → L₀ ≤ L → ∀ l₀ : ℝ≥0, (L:ℝ) ^ (2 * P + 9) ≤ l₀ →
      ∀ b ∈ (mom_grid (L ^ j) : Set (norm_Site 4 (L ^ Nt))), ∀ Y : Set (norm_Site 4 (L ^ Nt)),
      Y ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ)) →
      ∀ 𝔥 : ℝ≥0, mom_l l₀ L j ≤ 𝔥 →
      ∀ {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] (k : ℕ)
        (F : (norm_Site 4 (L ^ Nt) → ℝ) → A), mom_pol (k + 1) F → norm_Dep F Y → ∀ φ,
      let S := mom_cov h f L Nt j σ aD a T s
      let p : Seminorm ℝ (norm_Site 4 (L ^ Nt) → ℝ) := norm_Phi 𝔥 ((L ^ j : ℕ) : ℝ≥0) P
      norm_T p (mom_Dl S F) φ ≤ ENNReal.ofReal (k ^ 2 * ((mom_l l₀ L j / 𝔥 : ℝ≥0) : ℝ) ^ 2) * norm_T p F φ ∧
      (∀ ψ, ∫ ζ, F (ψ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) = mom_eDl (1 / 2) S (k + 1) F ψ) ∧
      norm_T p (fun ψ => ∫ ζ, F (ψ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 S)) φ ≤
        ENNReal.ofReal (Real.exp (k ^ 2 / 2)) * norm_T p F φ ∧
      norm_T p (mom_eDl (1 / 2) S (k + 1) F) φ ≤ ENNReal.ofReal (Real.exp (k ^ 2 / 2)) * norm_T p F φ ∧
      norm_T p (mom_eDl (-(1 / 2)) S (k + 1) F) φ ≤ ENNReal.ofReal (Real.exp (k ^ 2 / 2)) * norm_T p F φ := by
  classical
  obtain ⟨C, hC0, hC⟩ := mom_second H h0 P hN
  refine ⟨⌈C⌉₊, fun L Nt j jm _ σ aD a T s K hL l₀ hl₀ b hb Y hY 𝔥 h𝔥 A _ _ _ k F hF hdep φ => ?_⟩
  have hS : (mom_cov h f L Nt j σ aD a T s).PosSemidef := K.psd H (by omega) h0
  have hσ := K.σ0
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hLC : C ≤ L := (Nat.le_ceil C).trans (by exact_mod_cast hL)
  have hl : (0:ℝ) < l₀ := lt_of_lt_of_le (by positivity) hl₀
  have hl0 : l₀ ≠ 0 := by rintro rfl; simp at hl
  have hlj := mom_l_ne hl0 (L := L) (by have := K.hL; omega) j
  have h𝔥0 : 𝔥 ≠ 0 := fun h => hlj (by rw [h] at h𝔥; exact le_antisymm h𝔥 zero_le)
  obtain ⟨i1, i2⟩ := hC L Nt j jm σ aD a T s K l₀ hl0 b hb Y hY
  have hκ : C * (((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) ≤ 1 := by
    have a1 : (σ ^ (2 * P + 10))⁻¹ ≤ (L:ℝ) ^ (2 * P + 10) := by
      rw [← inv_pow]
      have : σ⁻¹ ≤ L := by
        rw [inv_le_comm₀ K.σ0 (by linarith)]; exact K.hσ.le
      exact pow_le_pow_left₀ (inv_nonneg.2 K.σ0.le) this _
    have a2 : ((l₀:ℝ) ^ 2)⁻¹ ≤ (((L:ℝ) ^ (2 * P + 9)) ^ 2)⁻¹ := by gcongr
    have a3 : (L:ℝ) ^ (2 * P + 10) * L ≤ ((L:ℝ) ^ (2 * P + 9)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc _ ≤ (L:ℝ) * ((((L:ℝ) ^ (2 * P + 9)) ^ 2)⁻¹ * (L:ℝ) ^ (2 * P + 10)) := by gcongr
      _ = ((L:ℝ) ^ (2 * P + 10) * L) / ((L:ℝ) ^ (2 * P + 9)) ^ 2 := by field_simp
      _ ≤ 1 := div_le_one_of_le₀ a3 (by positivity)
  set θ : ℝ≥0 := mom_l l₀ L j / 𝔥 with hθ
  have hθ0 : θ ≠ 0 := div_ne_zero hlj h𝔥0
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ h𝔥 zero_le
  set q := (norm_PhiY 𝔥 ((L ^ j : ℕ) : ℝ≥0) P Y : Seminorm ℝ (norm_Site 4 (L ^ Nt) → ℝ)) with hq
  have hqc : Continuous fun z => q z ^ 2 := (q.convexOn.locallyLipschitz.continuous).pow 2
  have hqle : ∀ z, q z ^ 2 ≤ (θ:ℝ) ^ 2 * mom_nrm P l₀ L j Y z ^ 2 := fun z => by
    have := norm_PhiY_le (d := 4) (M := L ^ Nt) h𝔥0 hlj (le_refl ((L ^ j : ℕ) : ℝ≥0)) P Y z
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at this
    rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) this 2
  have i3 : Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)) => q (WithLp.ofLp ζ) ^ 2)
      (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) := by
    refine (i1.const_mul ((θ:ℝ) ^ 2)).mono' ((mom_cont q).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hqle _
  have i4 : Integrable (fun z => q z ^ 2) (mom_ga (mom_cov h f L Nt j σ aD a T s)) := by
    rw [mom_ga_eq, integrable_map_measure hqc.aestronglyMeasurable (by fun_prop)]
    exact i3
  have i5 : ∫ z, q z ^ 2 ∂(mom_ga (mom_cov h f L Nt j σ aD a T s)) ≤ (θ:ℝ) ^ 2 := by
    rw [mom_ga_integral _ hqc]
    refine (integral_mono i3 (i1.const_mul ((θ:ℝ) ^ 2)) fun ζ => hqle _).trans ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (i2.trans hκ)
  have he : (0:ℝ) < (θ:ℝ) ^ 2 := by have : (0:ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.2 hθ0
                                    positivity
  have he1 : (θ:ℝ) ^ 2 ≤ 1 := pow_le_one₀ θ.2 (by exact_mod_cast hθ1)
  -- dependence on the field on `Y`
  have hd := norm_Dep_van hdep
  have hD : ∀ m, norm_Dep ((mom_Dl (mom_cov h f L Nt j σ aD a T s))^[m] F) Y := fun m => by
    induction m with
    | zero => exact hdep
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro φ ψ hφ
      simp only [mom_Dl]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      congr 2
      have e1 : (fun z => (mom_Dl (mom_cov h f L Nt j σ aD a T s))^[m] F (z + (ψ - φ))) =
          (mom_Dl (mom_cov h f L Nt j σ aD a T s))^[m] F := funext fun z =>
        norm_Dep_van ih z (ψ - φ) fun x hx => by simp [hφ x hx]
      have e2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := (mom_Dl (mom_cov h f L Nt j σ aD a T s))^[m] F) 2 (ψ - φ) φ
      rw [e1] at e2
      rw [e2, add_sub_cancel]
  have hDe : ∀ c, norm_Dep (mom_eDl c (mom_cov h f L Nt j σ aD a T s) (k + 1) F) Y := fun c φ ψ hφ => by
    simp only [mom_eDl]
    exact Finset.sum_congr rfl fun m _ => by rw [hD m φ ψ hφ]
  have hP := fun m => mom_Dl_iter_pol hS hF m
  have hPe : ∀ c, ContDiff ℝ ∞ (mom_eDl c (mom_cov h f L Nt j σ aD a T s) (k + 1) F) := fun c =>
    ContDiff.sum fun m _ => (hP m).1.const_smul _
  have hexp : ∀ c : ℝ, |c| = 1 / 2 → norm_T (norm_Phi 𝔥 ((L ^ j : ℕ) : ℝ≥0) P)
      (mom_eDl c (mom_cov h f L Nt j σ aD a T s) (k + 1) F) φ ≤
      ENNReal.ofReal (Real.exp (k ^ 2 / 2)) * norm_T (norm_Phi 𝔥 ((L ^ j : ℕ) : ℝ≥0) P) F φ := fun c hc => by
    rw [← norm_T_quot _ (hPe c) (norm_Dep_van (hDe c)), ← norm_T_quot _ hF.1 hd]
    refine (mom_eDl_T hS hF he i4 i5 φ c (k + 1)).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    rw [hc]
    have : (0:ℝ) ≤ (k:ℝ) ^ 2 := by positivity
    nlinarith
  have hheat := fun ψ => mom_heat hS hF ψ
  refine ⟨?_, hheat, ?_, hexp _ (by norm_num), hexp _ (by norm_num)⟩
  · have hP1 := hP 1
    have hD1 := hD 1
    simp only [Function.iterate_one] at hP1 hD1
    rw [← norm_T_quot _ hP1.1 (norm_Dep_van hD1), ← norm_T_quot _ hF.1 hd]
    exact mom_Dl_T hS hF he i4 i5 φ
  · rw [show (fun ψ => ∫ ζ, F (ψ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 _)) = _ from funext hheat]
    exact hexp _ (by norm_num)

end Rg
