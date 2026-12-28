import FixedCoupling.RgLsA24
import FixedCoupling.RgStB2
import FixedCoupling.RgStE5
/-!
Package S4b (first half), part 29: moments and cumulants of polynomials are polynomials (field `poly` of `sh_LastStep'`).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section X
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma lsA_pol_clm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (l : A →L[ℝ] B) {k : ℕ} {F : X → A} (hF : mom_pol k F) : mom_pol k fun x => l (F x) := by
  refine ⟨l.contDiff.comp hF.1, fun ψ => ?_⟩
  have h := l.iteratedFDeriv_comp_left (hF.1.contDiffAt (x := ψ)) (i := k) (mom_le _)
  have h2 : iteratedFDeriv ℝ k (l ∘ F) ψ = 0 := by rw [h, hF.2]; ext; simp
  exact h2
lemma lsA_pol_re {k : ℕ} {F : X → ℂ} (hF : mom_pol k F) : mom_pol k fun x => (F x).re := lsA_pol_clm Complex.reCLM hF
lemma lsA_pol_oR {k : ℕ} {F : X → ℝ} (hF : mom_pol k F) : mom_pol k fun x => (F x : ℂ) := lsA_pol_clm Complex.ofRealCLM hF
lemma lsA_pol_mul {a b k : ℕ} (hk : a + b + 1 ≤ k) {F G : X → ℝ} (hF : mom_pol (a + 1) F) (hG : mom_pol (b + 1) G) : mom_pol k fun x => F x * G x := stA_mul hk hF hG
lemma lsA_pol_pow {d : ℕ} {F : X → ℝ} (hF : mom_pol (d + 1) F) (n : ℕ) : mom_pol (d * n + 1) fun x => F x ^ n := by
  induction n with
  | zero => simpa using stA_pol_const (E := X) (1:ℝ)
  | succ n ih =>
    simp only [pow_succ]
    exact lsA_pol_mul (by rw [mul_add, mul_one]) ih hF
lemma lsA_pol_sum {ι : Type*} (s : Finset ι) {k : ℕ} {F : ι → X → ℝ} (h : ∀ i ∈ s, mom_pol k (F i)) : mom_pol k fun x => ∑ i ∈ s, F i x := by
  have := stA_pol_sum s h
  convert this using 1; funext x; simp
lemma lsA_pol_sub {k : ℕ} {F G : X → ℝ} (hF : mom_pol k F) (hG : mom_pol k G) : mom_pol k fun x => F x - G x := by
  have := stA_pol_add hF (hG.smul (-1))
  convert this using 1; funext x; simp [sub_eq_add_neg]
lemma lsA_pol_cm {k : ℕ} {F : X → ℝ} (hF : mom_pol k F) (c : ℝ) : mom_pol k fun x => c * F x := hF.smul c
/-- A polynomial that vanishes on an open set is zero. -/
lemma lsA_pol_zero {k : ℕ} {F : X → ℝ} (hF : mom_pol k F) {U : Set X} (hU : IsOpen U) {x₀ : X} (hx : x₀ ∈ U) (h : ∀ x ∈ U, F x = 0) : F = 0 := by
  have h1 : F =ᶠ[nhds x₀] fun _ => 0 := by filter_upwards [hU.mem_nhds hx] with x hx using h x hx
  funext y
  have := mom_taylor hF x₀ (y - x₀) 1
  rw [one_smul, add_sub_cancel] at this
  rw [this]
  refine sum_eq_zero fun m _ => ?_
  have h2 := (h1.iteratedFDeriv ℝ m).eq_of_nhds
  rw [h2]
  rcases m with _ | m
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
/-- Cumulants. -/
lemma lsA_pol_cum {μ : X → ℕ → ℝ} {d : ℕ} (h : ∀ n, mom_pol (d * n + 1) fun x => μ x n) (n : ℕ) : mom_pol (d * n + 1) fun x => sh_cum (μ x) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have : (fun x => sh_cum (μ x) 0) = 0 := by funext x; simp [sh_cum]
      rw [this]; exact stA_pol_z _
    · have e : (fun x => sh_cum (μ x) (n + 1)) = fun x => μ x (n + 1) - ∑ k : Fin n, (n.choose k : ℝ) * (sh_cum (μ x) (k + 1) * μ x (n - k)) := by
        funext x; rw [sh_cum]; simp only [mul_assoc]
      rw [e]
      refine lsA_pol_sub (h _) (lsA_pol_sum _ fun k _ => lsA_pol_cm (lsA_pol_mul ?_ (ih (k + 1) (by omega)) (h (n - k))) _)
      have hk := k.2
      rw [← mul_add]
      have : (k:ℕ) + 1 + (n - k) = n + 1 := by omega
      rw [this]
end X
section ga
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℝ}
lemma lsA_pol_E (hS : S.PosSemidef) {k : ℕ} {F : (V → ℝ) → ℝ} (hF : mom_pol k F) : mom_pol k (fun χ => ∫ ζ, F (χ + ζ) ∂(mom_ga S)) ∧ ∀ χ, Integrable (fun ζ => F (χ + ζ)) (mom_ga S) := by
  have h1 := lsA_pol_oR hF
  have i1 : ∀ χ, Integrable (fun ζ => (F (χ + ζ) : ℂ)) (mom_ga S) := fun χ => by simpa only [one_smul] using mom_pol_int (S := S) h1 χ 1
  have i2 : ∀ χ, Integrable (fun ζ => F (χ + ζ)) (mom_ga S) := fun χ => by simpa using (i1 χ).re
  refine ⟨?_, i2⟩
  have e : (fun χ => ∫ ζ, F (χ + ζ) ∂(mom_ga S)) = fun χ => (mom_eDl (1 / 2) S k (fun x => (F x : ℂ)) χ).re := by
    funext χ
    have hc : Continuous fun ζ : V → ℝ => (F (χ + ζ) : ℂ) := h1.1.continuous.comp (continuous_const.add continuous_id)
    rw [← mom_heat hS h1 χ]
    have : ∫ ζ, (F (χ + WithLp.ofLp ζ) : ℂ) ∂(multivariateGaussian 0 S) = ∫ ζ, (F (χ + ζ) : ℂ) ∂(mom_ga S) := by
      rw [mom_ga_eq, integral_map (by fun_prop) hc.aestronglyMeasurable]
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  rw [e]
  exact lsA_pol_re (stB_eDl_pol hS h1 _ _)
/-- The moments of `e(χ) + f(χ + ζ)`. -/
lemma lsA_pol_mom (hS : S.PosSemidef) {d : ℕ} {e f : (V → ℝ) → ℝ} (he : mom_pol (d + 1) e) (hf : mom_pol (d + 1) f) (n : ℕ) :
    mom_pol (d * n + 1) (fun χ => ∫ ζ, (e χ + f (χ + ζ)) ^ n ∂(mom_ga S)) := by
  have h1 : (fun χ => ∫ ζ, (e χ + f (χ + ζ)) ^ n ∂(mom_ga S)) = fun χ => ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (e χ ^ k * ∫ ζ, f (χ + ζ) ^ (n - k) ∂(mom_ga S)) := by
    funext χ
    simp only [add_pow]
    rw [integral_finsetSum _ fun k _ => (((lsA_pol_E hS (lsA_pol_pow hf (n - k))).2 χ).const_mul (e χ ^ k)).mul_const _]
    exact sum_congr rfl fun k _ => by rw [integral_mul_const, integral_const_mul]; ring
  rw [h1]
  refine lsA_pol_sum _ fun k hk => lsA_pol_cm (lsA_pol_mul ?_ (lsA_pol_pow he k) (lsA_pol_E hS (lsA_pol_pow hf (n - k))).1) _
  have : k + (n - k) = n := by have := mem_range.1 hk; omega
  rw [← mul_add, this]
/-- They are even. -/
lemma lsA_mom_even (hS : S.PosSemidef) {e f : (V → ℝ) → ℝ} (he : ∀ x, e (-x) = e x) (hf : ∀ x, f (-x) = f x) (hc : Continuous f) (n : ℕ) (χ : V → ℝ) :
    ∫ ζ, (e (-χ) + f (-χ + ζ)) ^ n ∂(mom_ga S) = ∫ ζ, (e χ + f (χ + ζ)) ^ n ∂(mom_ga S) := by
  have c1 : ∀ χ : V → ℝ, Continuous fun ζ : V → ℝ => (((e χ + f (χ + ζ)) ^ n : ℝ) : ℂ) := fun χ => by fun_prop
  have h1 := stE_inv_neg hS fun ζ => (((e χ + f (χ + ζ)) ^ n : ℝ) : ℂ)
  have h2 : ∀ χ : V → ℝ, ∫ ζ, (((e χ + f (χ + WithLp.ofLp ζ)) ^ n : ℝ) : ℂ) ∂(multivariateGaussian 0 S) = ((∫ ζ, (e χ + f (χ + ζ)) ^ n ∂(mom_ga S) : ℝ) : ℂ) := fun χ => by
    rw [← integral_complex_ofReal, mom_ga_eq, integral_map (by fun_prop) (c1 χ).aestronglyMeasurable]
  have h3 := h2 (-χ)
  have e3 : ∀ ζ : EuclideanSpace ℝ V, (((e (-χ) + f (-χ + WithLp.ofLp ζ)) ^ n : ℝ) : ℂ) = (((e χ + f (χ + -WithLp.ofLp ζ)) ^ n : ℝ) : ℂ) := fun ζ => by
    rw [he, ← hf (-χ + WithLp.ofLp ζ), neg_add, neg_neg]
  simp only [e3] at h3
  rw [h1, h2 χ] at h3
  exact_mod_cast h3.symm
end ga
end Rg
