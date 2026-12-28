import FixedCoupling.RgLsB6
import FixedCoupling.RgMom8
/-!
Package S4b (second half), part 7: the derivative of an even polynomial of degree `≤ 66`: Taylor's formula at `0` (`lsB_taylor`), and its multilinear expansion.
-/
open Finset
open scoped ContDiff
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `D^nF(0)` vanishes for odd `n`. -/
lemma lsB_odd {F : E → ℝ} (he : ∀ x, F (-x) = F x) (hF : ContDiff ℝ ∞ F) {n : ℕ} (hn : Odd n) : iteratedFDeriv ℝ n F 0 = 0 := by
  have h1 : F ∘ (-ContinuousLinearMap.id ℝ E) = F := by funext x; simp [he]
  have h2 := (-ContinuousLinearMap.id ℝ E).iteratedFDeriv_comp_right hF 0 (i := n) (by exact_mod_cast le_top)
  rw [h1] at h2
  ext v
  have h3 := congrArg (fun T => T v) h2
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at h3
  have h4 : (fun i => (-ContinuousLinearMap.id ℝ E) (v i)) = fun i => (-1 : ℝ) • v i := by funext i; simp
  rw [h4, ContinuousMultilinearMap.map_smul_univ, prod_const, card_univ, Fintype.card_fin, hn.neg_one_pow] at h3
  simp only [ContinuousMultilinearMap.zero_apply, smul_eq_mul] at h3 ⊢
  linarith

/-- `(v₁…v_n) ↦ D^{n+1}F(0)[v₁,…,v_n,f]`. -/
noncomputable def lsB_M (F : E → ℝ) (n : ℕ) (f : E) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ f).compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ F) 0)
lemma lsB_M_apply (F : E → ℝ) (n : ℕ) (f : E) (v : Fin n → E) : lsB_M F n f v = iteratedFDeriv ℝ (n + 1) F 0 (Fin.snoc v f) := by
  rw [iteratedFDeriv_succ_apply_right]; simp [lsB_M]

lemma lsB_oddsum (g : ℕ → ℝ) (h : ∀ i, g (2 * i) = 0) (n : ℕ) : ∑ m ∈ range (2 * n + 1), g m = ∑ i : Fin n, g (2 * i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (2 * i + 1)) n]
  induction n with
  | zero => simpa using h 0
  | succ n ih => rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, h, add_zero]

theorem lsB_taylor {F : E → ℝ} (hF : mom_pol 67 F) (he : ∀ x, F (-x) = F x) (χ f : E) :
    fderiv ℝ F χ f = ∑ i : Fin 33, ((2 * (i:ℕ) + 1).factorial : ℝ)⁻¹ * lsB_M F (2 * i + 1) f fun _ => χ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.1.fderiv_right (by simp)
  set G : E → ℝ := fun x => fderiv ℝ F x f with hG
  have hGs : ContDiff ℝ ∞ G := hd.clm_apply contDiff_const
  have h1 : ∀ n x v, iteratedFDeriv ℝ n G x v = iteratedFDeriv ℝ (n + 1) F x (Fin.snoc v f) := fun n x v => by
    have : G = (ContinuousLinearMap.apply ℝ ℝ f) ∘ fderiv ℝ F := rfl
    rw [this, ContinuousLinearMap.iteratedFDeriv_comp_left _ hd.contDiffAt (by exact_mod_cast le_top), iteratedFDeriv_succ_apply_right]
    simp
  have hp : mom_pol 67 G := ⟨hGs, fun ψ => by
    ext v; rw [h1, norm_deriv_zero hF.2 68 (by norm_num)]; simp⟩
  have h2 := mom_taylor hp 0 χ 1
  rw [zero_add, one_smul] at h2
  change G χ = _
  rw [h2]
  simp only [one_pow, one_div, smul_eq_mul, h1]
  rw [show 67 = 2 * 33 + 1 by norm_num, lsB_oddsum _ (fun i => ?_) 33]
  · exact sum_congr rfl fun i _ => by rw [lsB_M_apply]
  · rw [lsB_odd he hF.1 ⟨i, rfl⟩]; simp

/-- Expansion of all arguments. -/
theorem lsB_expand {κ : Type*} [Fintype κ] {n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (a : κ → ℝ) (e : κ → E) :
    (A fun _ => ∑ k, a k • e k) = ∑ r : Fin n → κ, (∏ j, a (r j)) * A fun j => e (r j) := by
  classical
  have h := A.toMultilinearMap.map_sum (fun _ k => a k • e k)
  simp only [ContinuousMultilinearMap.coe_coe] at h
  rw [h]
  exact sum_congr rfl fun r _ => by rw [ContinuousMultilinearMap.map_smul_univ]; rfl

lemma lsB_pairs {κ κ' : Type*} [Fintype κ] [Fintype κ'] {n : ℕ} (g : (Fin n → κ × κ') → ℝ) :
    ∑ r, g r = ∑ β : Fin n → κ, ∑ y : Fin n → κ', g fun j => (β j, y j) := by
  classical
  rw [← sum_product', univ_product_univ]
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => κ) (fun _ => κ')) _ (fun p => g fun j => (p.1 j, p.2 j)) fun r => rfl)
end Rg
