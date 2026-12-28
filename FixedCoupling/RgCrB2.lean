import FixedCoupling.RgCrB1
import FixedCoupling.RgCrI6
import FixedCoupling.RgCrDef2
/-!
# Package C8, part 2: the lattice model as a Gaussian law with covariance `(1+z₀)(-Δ+m²)⁻¹` and a weight

* `crB_U`: the quartic part `V₀(Λ)` of the action for `φ/√(1+z₀)`; `crB_U_VX`: it is `st_VX (crit_V (g,z,ν)) univ`.
* `crB_S`: the two-point function `crit_S` in terms of the law `N(0,(-Δ+m²)⁻¹)` with the weight `e^{-V₀(Λ)}`.
* `crB_quot`: the relative error is at most `2B/(a |Λ| F(0))`, `a = λ(k)+m²`, if the second differences of `F(ψ) = E e^{-V₀(Λ)}(ψ+ζ)` along `cos`, `sin`
  are at most `B t²` for small `t`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

/-- The second moment, with a bound for small `t` only and in the direction of an eigenvector. -/
theorem crB_second2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {f : ι → ℝ} {a : ℝ} (ha : 0 < a) (hf : A *ᵥ f = a • f)
    {Z : (ι → ℝ) → ℝ} (mZ : Measurable Z) {Cb : ℝ} (hZ : ∀ φ, |Z φ| ≤ Cb) {B t₀ : ℝ} (ht₀ : 0 < t₀)
    (hB : ∀ t : ℝ, |t| ≤ t₀ → |∫ ζ, Z (t • f + WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) +
      ∫ ζ, Z ((-t) • f + WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) - 2 * ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹)| ≤ B * t ^ 2) :
    |∫ ζ, Z (WithLp.ofLp ζ) * (f ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 A⁻¹) -
      (f ⬝ᵥ f) / a * ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹)| ≤ B / a ^ 2 := by
  have h := crB_second hA (c := (a * t₀) • f) (v := t₀ • f) (by rw [mulVec_smul, hf, smul_smul, mul_comm]) mZ hZ (B := B * t₀ ^ 2) fun t ht => by
    have := hB (t * t₀) (by rw [abs_mul, abs_of_pos ht₀]; exact mul_le_of_le_one_left ht₀.le ht)
    simp only [smul_smul, neg_mul] at this ⊢
    refine this.trans (le_of_eq (by ring))
  have e : ∫ ζ, Z (WithLp.ofLp ζ) * (((a * t₀) • f) ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 A⁻¹) =
      (a * t₀) ^ 2 * ∫ ζ, Z (WithLp.ofLp ζ) * (f ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 A⁻¹) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [smul_dotProduct, smul_eq_mul]; ring
  rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hp : 0 < (a * t₀) ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < t₀ ^ 2)
  set I1 := ∫ ζ, Z (WithLp.ofLp ζ) * (f ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 A⁻¹)
  set I2 := ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹)
  have e3 : (a * t₀) ^ 2 * I1 - a * t₀ * (t₀ * f ⬝ᵥ f) * I2 = (I1 - f ⬝ᵥ f / a * I2) * (a * t₀) ^ 2 := by field_simp
  rw [e3, abs_mul, abs_of_pos hp] at h
  rw [mul_assoc, ← mul_pow]; exact h

lemma crB_quad (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [sq_abs] at h
  rcases le_total 0 x with c | c
  · rw [abs_of_nonneg c] at h; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos c] at h; linarith [Real.exp_pos x]

section
variable {M : ℕ} [NeZero M]

/-- `V₀(Λ)`. -/
noncomputable def crB_U (g z ν : ℝ) (φ : norm_Site 4 M → ℝ) : ℝ :=
  ∑ x, (g / 4 * φ x ^ 4 + ν / 2 * φ x ^ 2 + z / 2 * ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2)

/-- `∑ f(-Δf) = ∑ |∇f|²`. -/
lemma crB_grad (φ : norm_Site 4 M → ℝ) : ∑ x, φ x * ∑ μ : Fin 4, (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1)) =
    ∑ x, ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 := by
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  have e : ∀ g : norm_Site 4 M → ℝ, ∑ x, g (x + Pi.single μ 1) = ∑ x, g x := fun g => by simpa using Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) g
  have e1 : ∑ x, φ x * φ (x - Pi.single μ 1) = ∑ x, φ (x + Pi.single μ 1) * φ x := by
    have h := e fun x => φ x * φ (x - Pi.single μ 1)
    simp only [add_sub_cancel_right] at h; exact h.symm
  have e2 := e fun x => φ x ^ 2
  have l : ∑ x, φ x * (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1)) =
      2 * ∑ x, φ x ^ 2 - ∑ x, φ (x + Pi.single μ 1) * φ x - ∑ x, φ x * φ (x - Pi.single μ 1) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have r : ∑ x : norm_Site 4 M, (φ (x + Pi.single μ 1) - φ x) ^ 2 = ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) ^ 2 + ∑ x, φ x ^ 2 - 2 * ∑ x : norm_Site 4 M, φ (x + Pi.single μ 1) * φ x := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [l, r, e1, e2]; ring

/-- The quadratic form of `-Δ+m²`. -/
lemma crB_form (m2 : ℝ) (φ : norm_Site 4 M → ℝ) : φ ⬝ᵥ cov_lam (cov_unit M) 1 m2 *ᵥ φ =
    ∑ x, (∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2 + m2 * φ x ^ 2) := by
  rw [sum_add_distrib, ← crB_grad, ← sum_add_distrib, dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [cov_lam, one_smul, add_mulVec, Pi.add_apply, cov_lap_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [cov_unit]; ring

/-- The action for `φ = √r φ'`. -/
lemma crB_H {lam m2 g z ν : ℝ} (hr : 0 < 1 + z) (hg : g = lam * (1 + z) ^ 2) (φ : norm_Site 4 M → ℝ) :
    crit_H lam ((m2 + ν) / (1 + z)) (√(1 + z) • φ) = crB_U g z ν φ + 1 / 2 * (φ ⬝ᵥ cov_lam (cov_unit M) 1 m2 *ᵥ φ) := by
  rw [crB_form, crit_H, crB_U, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have s2 : √(1 + z) ^ 2 = 1 + z := Real.sq_sqrt hr.le
  have s4 : √(1 + z) ^ 4 = (1 + z) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, s2]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← mul_sum, s2, s4]
  rw [hg]; field_simp; ring

/-- `V₀(Λ)` as a potential. -/
lemma crB_U_VX {L N : ℕ} [NeZero L] (v : ℝ × ℝ × ℝ) (φ : st_Fld L N) : st_VX (crit_V v : st_Pot L N) univ φ = (crB_U v.1 v.2.1 v.2.2 φ : ℂ) := by
  have h : crB_U v.1 v.2.1 v.2.2 φ = ∑ x, (v.1 / 4 * φ x ^ 4 + v.2.2 / 2 * φ x ^ 2 + v.2.1 / 2 * (φ x * ∑ μ : Fin 4, (2 * φ x - φ (x + Pi.single μ 1) - φ (x - Pi.single μ 1)))) := by
    rw [crB_U]; simp only [sum_add_distrib, ← mul_sum, crB_grad]
  rw [h, st_VX, Finset.sum_apply]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  have hd : ∑ S : sY_Idx 4, (crit_V v : st_Pot L N) x S * (st_mon S φ x : ℂ) =
    (v.1 / 4 : ℝ) * ((φ x ^ 4 : ℝ) : ℂ) + (v.2.2 / 2 : ℝ) * ((φ x ^ 2 : ℝ) : ℂ) + (-v.2.1 / 2 : ℝ) * ((φ x * ∑ μ : Fin 4, st_L μ φ x : ℝ) : ℂ) := by
    rw [← (sY_idxEquiv 4).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h2 : ∑ p : sY_Pr 4, (if p.1.1 = p.1.2 then (st_L p.1.1 φ x : ℝ) else 0) = ∑ μ : Fin 4, st_L μ φ x := by
      rw [← sum_filter]
      refine sum_nbij' (fun p => p.1.1) (fun μ => ⟨(μ, μ), le_rfl⟩) (by simp) (by simp) ?_ (by simp) (by simp)
      intro p hp
      have := (mem_filter.1 hp).2
      exact Subtype.ext (Prod.ext rfl this)
    simp only [sY_idxEquiv, Equiv.coe_fn_mk, crit_V, st_mon, Fin.sum_univ_three, zero_mul, sum_const_zero, add_zero]
    simp only [← h2, mul_sum, Complex.ofReal_sum]
    congr 1
    · simp; ring
    · refine sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
  rw [st_Vx, hd]
  simp only [st_L]
  push_cast
  simp only [Fin.sum_univ_four]; ring

/-- `cos` and `sin` of the phase are eigenvectors. -/
lemma crB_eig (k : Fin 4 → ℤ) (m2 α : ℝ) : cov_lam (cov_unit M) 1 m2 *ᵥ (fun x => Real.cos (crit_ph k x + α)) =
    (crit_sy M k + m2) • fun x => Real.cos (crit_ph k x + α) := by
  funext x
  rw [cov_lam, one_smul, add_mulVec, Pi.add_apply, cov_lap_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    crit_sy, add_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun μ _ => crI_eig k x μ α

/-- **The two-point function in terms of the Gaussian law with a weight.** -/
theorem crB_S {lam m2 g z ν : ℝ} (hm : 0 < m2) (hr : 0 < 1 + z) (hg : g = lam * (1 + z) ^ 2) (k : Fin 4 → ℤ) :
    crit_S M lam ((m2 + ν) / (1 + z)) k = (1 + z) *
      (∫ ζ, Real.exp (-crB_U g z ν (WithLp.ofLp ζ)) * ((fun x : norm_Site 4 M => Real.cos (crit_ph k x)) ⬝ᵥ WithLp.ofLp ζ) ^ 2 +
          Real.exp (-crB_U g z ν (WithLp.ofLp ζ)) * ((fun x : norm_Site 4 M => Real.sin (crit_ph k x)) ⬝ᵥ WithLp.ofLp ζ) ^ 2
        ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹)) /
      (∫ ζ, Real.exp (-crB_U g z ν (WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹)) / (M : ℝ) ^ 4 := by
  obtain ⟨κ, hκ, hd⟩ := crB_dens (cov_lam_pos (cov_unit M) one_pos hm)
  set A := cov_lam (cov_unit M) 1 m2
  have s0 : 0 < √(1 + z) := Real.sqrt_pos.2 hr
  have s2 : √(1 + z) ^ 2 = 1 + z := Real.sq_sqrt hr.le
  set J := |((√(1 + z)) ^ Module.finrank ℝ (norm_Site 4 M → ℝ))⁻¹| with hJ
  have J0 : 0 < J := by rw [hJ]; positivity
  have key : ∀ f f' : (norm_Site 4 M → ℝ) → ℝ, (∀ φ, f (√(1 + z) • φ) = f' φ) →
      ∫ φ : norm_Site 4 M → ℝ, f φ * Real.exp (-crit_H lam ((m2 + ν) / (1 + z)) φ) =
        J⁻¹ * κ⁻¹ * ∫ ζ, Real.exp (-crB_U g z ν (WithLp.ofLp ζ)) * f' (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) := by
    intro f f' hf
    have h1 := Measure.integral_comp_smul (volume : Measure (norm_Site 4 M → ℝ)) (fun φ => f φ * Real.exp (-crit_H lam ((m2 + ν) / (1 + z)) φ)) (√(1 + z))
    rw [← hJ, smul_eq_mul] at h1
    rw [hd fun φ => Real.exp (-crB_U g z ν φ) * f' φ, mul_assoc, inv_mul_cancel_left₀ hκ.ne', eq_inv_mul_iff_mul_eq₀ J0.ne', ← h1]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [hf, crB_H hr hg, neg_add, Real.exp_add]
    rw [show -(1 / 2 * (φ ⬝ᵥ A *ᵥ φ)) = -(1 / 2) * (φ ⬝ᵥ A *ᵥ φ) by ring]; ring
  unfold crit_S
  rw [key (fun φ => (∑ x, Real.cos (crit_ph k x) * φ x) ^ 2 + (∑ x, Real.sin (crit_ph k x) * φ x) ^ 2)
    (fun φ => (1 + z) * (((fun x : norm_Site 4 M => Real.cos (crit_ph k x)) ⬝ᵥ φ) ^ 2 + ((fun x : norm_Site 4 M => Real.sin (crit_ph k x)) ⬝ᵥ φ) ^ 2)) fun φ => by
      have e : ∀ c : norm_Site 4 M → ℝ, ∑ x, c x * (√(1 + z) • φ) x = √(1 + z) * (c ⬝ᵥ φ) := fun c => by
        rw [dotProduct, mul_sum]; exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      simp only [e, mul_pow, s2]; ring]
  have h1 := key (fun _ => 1) (fun _ => 1) fun _ => rfl
  simp only [one_mul, mul_one] at h1
  rw [h1, mul_div_mul_left _ _ (by positivity)]
  congr 2
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ζ => by dsimp only; ring)

lemma crB_U_meas (g z ν : ℝ) : Measurable (crB_U (M := M) g z ν) := by unfold crB_U; fun_prop

/-- **The relative error.** -/
theorem crB_quot {lam m2 g z ν Cb : ℝ} (hm : 0 < m2) (hr : 0 < 1 + z) (hg : g = lam * (1 + z) ^ 2) (hC : ∀ φ : norm_Site 4 M → ℝ, Real.exp (-crB_U g z ν φ) ≤ Cb) (k : Fin 4 → ℤ)
    {B t₀ F0 : ℝ} (ht₀ : 0 < t₀) (hF0 : F0 = ∫ ζ, Real.exp (-crB_U g z ν (WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹)) (F0p : 0 < F0)
    (hB : ∀ α t : ℝ, |t| ≤ t₀ → |∫ ζ, Real.exp (-crB_U g z ν (t • (fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) +
      ∫ ζ, Real.exp (-crB_U g z ν ((-t) • (fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) - 2 * F0| ≤ B * t ^ 2) :
    |(crit_sy M k + m2) / (1 + z) * crit_S M lam ((m2 + ν) / (1 + z)) k - 1| ≤ 2 * B / ((crit_sy M k + m2) * (M : ℝ) ^ 4 * F0) := by
  have hA := cov_lam_pos (cov_unit M) one_pos hm
  have a0 : 0 < crit_sy M k + m2 := by linarith [crI_sy0 (M := M) k]
  have M0 : (0 : ℝ) < (M : ℝ) ^ 4 := by have : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M); positivity
  set a := crit_sy M k + m2
  set Z : (norm_Site 4 M → ℝ) → ℝ := fun φ => Real.exp (-crB_U g z ν φ) with hZ
  have mZ : Measurable Z := (crB_U_meas g z ν).neg.exp
  have bZ : ∀ φ, |Z φ| ≤ Cb := fun φ => by rw [abs_of_pos (Real.exp_pos _)]; exact hC φ
  have key : ∀ α, |∫ ζ, Z (WithLp.ofLp ζ) * ((fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) -
      ((fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) ⬝ᵥ (fun x : norm_Site 4 M => Real.cos (crit_ph k x + α))) / a * F0| ≤ B / a ^ 2 := fun α => by
    have := crB_second2 hA a0 (crB_eig k m2 α) mZ bZ ht₀ (B := B) fun t ht => by rw [← hF0]; exact hB α t ht
    rwa [← hF0] at this
  have int : ∀ f : norm_Site 4 M → ℝ, Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 M) => Z (WithLp.ofLp ζ) * (f ⬝ᵥ WithLp.ofLp ζ) ^ 2) (multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹) := fun f => by
    refine Integrable.bdd_mul (c := Cb) ?_ (mZ.comp (WithLp.measurable_ofLp 2 _)).aestronglyMeasurable (ae_of_all _ fun ζ => bZ _)
    refine (((crB_expint hA.inv.posSemidef f 1).add (crB_expint hA.inv.posSemidef f (-1))).const_mul 2).mono' (by simp only [dotProduct]; fun_prop) (ae_of_all _ fun ζ => ?_)
    have := crB_quad (f ⬝ᵥ WithLp.ofLp ζ)
    simpa using this
  have k0 := key 0
  have k1 := key (-(Real.pi / 2))
  simp only [← sub_eq_add_neg, Real.cos_sub_pi_div_two, add_zero] at k0 k1
  rw [crB_S hm hr hg k, integral_add (int _) (int _), ← hF0]
  set Ec := ∫ ζ, Z (WithLp.ofLp ζ) * ((fun x : norm_Site 4 M => Real.cos (crit_ph k x)) ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹)
  set Es := ∫ ζ, Z (WithLp.ofLp ζ) * ((fun x : norm_Site 4 M => Real.sin (crit_ph k x)) ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 (cov_lam (cov_unit M) 1 m2)⁻¹)
  have tot : ((fun x : norm_Site 4 M => Real.cos (crit_ph k x)) ⬝ᵥ fun x => Real.cos (crit_ph k x)) + ((fun x : norm_Site 4 M => Real.sin (crit_ph k x)) ⬝ᵥ fun x => Real.sin (crit_ph k x)) = (M : ℝ) ^ 4 := by
    simp only [dotProduct]
    rw [← sum_add_distrib, sum_congr rfl fun x _ => show _ = (1 : ℝ) by linarith [Real.cos_sq_add_sin_sq (crit_ph k x)]]
    simp [norm_Site, ZMod.card]
  set cc := (fun x : norm_Site 4 M => Real.cos (crit_ph k x)) ⬝ᵥ fun x => Real.cos (crit_ph k x)
  set ss := (fun x : norm_Site 4 M => Real.sin (crit_ph k x)) ⬝ᵥ fun x => Real.sin (crit_ph k x)
  have e : a / (1 + z) * ((1 + z) * (Ec + Es) / F0 / (M : ℝ) ^ 4) - 1 = a / ((M : ℝ) ^ 4 * F0) * ((Ec - cc / a * F0) + (Es - ss / a * F0)) := by
    rw [← tot]; rw [← tot] at M0
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ a / ((M : ℝ) ^ 4 * F0) * (B / a ^ 2 + B / a ^ 2) := by gcongr; exact (abs_add_le _ _).trans (add_le_add k0 k1)
    _ = _ := by field_simp; ring
end
end Rg
