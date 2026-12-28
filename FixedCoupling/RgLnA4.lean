import FixedCoupling.RgLnA3
import FixedCoupling.RgLnP6
import FixedCoupling.RgLnG2
/-!
Package S4a, **Lemma 4** of `laststep.md`, part 1: random functions of the field whose Taylor norm has a majorant with an `L^q` bound, uniformly in `χ`.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {n : ℕ} [NeZero n]

/-- `‖Φ_ζ‖_{T(χ)} ≤ X(ζ) (1 + ‖χ‖)⁴` with `‖X‖_q ≤ ε`. -/
def ln_OK (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (p : Seminorm ℝ (norm_Site 4 n → ℝ)) (q : ℝ) (Φ : (norm_Site 4 n → ℝ) → (norm_Site 4 n → ℝ) → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ (∀ ζ, ContDiff ℝ ∞ (Φ ζ)) ∧ ∃ X : (norm_Site 4 n → ℝ) → ℝ, Continuous X ∧ (∀ ζ, 0 ≤ X ζ) ∧
    (∀ ζ χ, norm_T p (Φ ζ) χ ≤ ENNReal.ofReal (X ζ) * (1 + ENNReal.ofReal (p χ)) ^ 4) ∧ eLpNorm X (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal ε

variable {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {p : Seminorm ℝ (norm_Site 4 n → ℝ)} {q : ℝ}

lemma ln_OK.mono {Φ : (norm_Site 4 n → ℝ) → (norm_Site 4 n → ℝ) → ℝ} {ε ε' : ℝ} (h : ln_OK Γ p q Φ ε) (he : ε ≤ ε') : ln_OK Γ p q Φ ε' := by
  obtain ⟨h0, h1, X, h2, h3, h4, h5⟩ := h
  exact ⟨h0.trans he, h1, X, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal he)⟩

lemma ln_OK.add (hq : 1 ≤ q) {Φ Ψ : (norm_Site 4 n → ℝ) → (norm_Site 4 n → ℝ) → ℝ} {ε ε' : ℝ} (h : ln_OK Γ p q Φ ε) (h' : ln_OK Γ p q Ψ ε') :
    ln_OK Γ p q (fun ζ χ => Φ ζ χ + Ψ ζ χ) (ε + ε') := by
  obtain ⟨h0, h1, X, h2, h3, h4, h5⟩ := h
  obtain ⟨g0, g1, Y, g2, g3, g4, g5⟩ := h'
  refine ⟨add_nonneg h0 g0, fun ζ => (h1 ζ).add (g1 ζ), X + Y, h2.add g2, fun ζ => add_nonneg (h3 ζ) (g3 ζ), fun ζ χ => ?_, ?_⟩
  · refine (ln_T_add isOpen_univ p (Set.mem_univ χ) (h1 ζ).contDiffOn (g1 ζ).contDiffOn).trans ?_
    rw [Pi.add_apply, ENNReal.ofReal_add (h3 ζ) (g3 ζ), add_mul]
    exact add_le_add (h4 ζ χ) (g4 ζ χ)
  · rw [ENNReal.ofReal_add h0 g0]
    refine (eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)).trans (add_le_add h5 g5)

lemma ln_OK.const_mul (c : ℝ) {Φ : (norm_Site 4 n → ℝ) → (norm_Site 4 n → ℝ) → ℝ} {ε : ℝ} (h : ln_OK Γ p q Φ ε) :
    ln_OK Γ p q (fun ζ χ => c * Φ ζ χ) (|c| * ε) := by
  obtain ⟨h0, h1, X, h2, h3, h4, h5⟩ := h
  refine ⟨by positivity, fun ζ => contDiff_const.mul (h1 ζ), |c| • X, h2.const_smul _, fun ζ => mul_nonneg (abs_nonneg _) (h3 ζ), fun ζ χ => ?_, ?_⟩
  · refine (ln_T_lin isOpen_univ p (Set.mem_univ χ) ⊤ (by simp) (c • ContinuousLinearMap.id ℝ ℝ) (abs_nonneg c) (fun f _ => ?_) (h1 ζ).contDiffOn fun _ _ => trivial).trans ?_
    · change ‖c * f‖ ≤ _; rw [norm_mul, Real.norm_eq_abs]
    · rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
      exact mul_le_mul_right (h4 ζ χ) _
  · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right h5 _

lemma ln_OK_zero : ln_OK Γ p q (fun _ _ => 0) 0 :=
  ⟨le_rfl, fun _ => contDiff_const, fun _ => 0, continuous_const, fun _ => le_rfl, fun ζ χ => by rw [norm_T_const]; simp, by simp⟩

lemma ln_OK_sum (hq : 1 ≤ q) {ι : Type*} (s : Finset ι) {Φ : ι → (norm_Site 4 n → ℝ) → (norm_Site 4 n → ℝ) → ℝ} {ε : ι → ℝ} (h : ∀ i ∈ s, ln_OK Γ p q (Φ i) (ε i)) :
    ln_OK Γ p q (fun ζ χ => ∑ i ∈ s, Φ i ζ χ) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ln_OK_zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add hq (ih fun j hj => h j (mem_insert_of_mem hj))

lemma ln_poly_smul {m : ℕ} (l : Fin m → List (Fin 4 × Bool)) (G : ℝ) (c : norm_Site 4 n → ℝ) : ln_poly Γ l (fun x => G * c x) = G • ln_poly Γ l c := by
  funext ζ
  simp only [ln_poly, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- One term of the expansion. -/
theorem ln_OK_Fz {j m : ℕ} (hj : j ≤ 4) (z : norm_Site 4 n) {S : ℕ} (hS : 1 ≤ S) (hSn : S ≤ n) {v : norm_Site 4 n → ℝ} {G : ℝ} (hv : ∀ x, |v x| ≤ G)
    (l : Fin j → List (Fin 4 × Bool)) (l' : Fin m → List (Fin 4 × Bool)) {h : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (hP : ∀ k, (l k).length + 4 ≤ P)
    (hq : 1 ≤ q) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ c : norm_Site 4 n → ℝ, (∀ x, |c x| ≤ 1) → (∀ x ∉ ln_box z S, c x = 0) → eLpNorm (ln_poly Γ l' c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal K) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v l l') (16 ^ j * (h ^ j * (S : ℝ)⁻¹ ^ (∑ k, (l k).length)) * (16 * (G * K))) := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hv z)
  set c0 : ℝ := 16 ^ j * (h ^ j * (S : ℝ)⁻¹ ^ (∑ k, (l k).length)) with hc0
  have h00 : 0 ≤ c0 := by positivity
  refine ⟨by positivity, fun ζ => ?_, fun ζ => c0 * ln_maj Γ z S v l' ζ, ?_, fun ζ => mul_nonneg h00 (ln_maj_nonneg _ _ _ _ _ _), fun ζ χ => ?_, ?_⟩
  · unfold ln_Fz
    refine ContDiff.sum fun x _ => (contDiff_const.mul (contDiff_prod fun k _ => ?_)).mul contDiff_const
    exact (ln_ev (l k) x).contDiff
  · refine continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul ln_poly_cont.abs)
  · refine (ln_Fz_T Γ z hS hSn v l l' hh hP ζ χ).trans (mul_le_mul_right ?_ _)
    exact pow_le_pow_right₀ (by simp) hj
  · have h1 : eLpNorm (ln_maj Γ z S v l') (ENNReal.ofReal q) (mom_ga Γ) ≤ 16 * (ENNReal.ofReal G * ENNReal.ofReal K) := by
      refine ln_maj_Lp hS hq fun y => ?_
      have e : ln_cut z S v y = fun x => G * (G⁻¹ * ln_cut z S v y x) := by
        funext x
        by_cases hG0 : G = 0
        · have := ln_cut_le (z := z) (S := S) hG hv y x
          rw [hG0] at this ⊢
          rw [abs_nonpos_iff.1 this]; ring
        · field_simp
      rw [e, ln_poly_smul, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hG]
      refine mul_le_mul_right (hK _ (fun x => ?_) fun x hx => by rw [ln_cut_zero y hx, mul_zero]) _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hG)]
      have := ln_cut_le (z := z) (S := S) hG hv y x
      by_cases hG0 : G = 0
      · rw [hG0]; simp
      · rw [inv_mul_le_iff₀ (lt_of_le_of_ne hG (Ne.symm hG0)), mul_one]; exact this
    have e2 : (fun ζ => c0 * ln_maj Γ z S v l' ζ) = c0 • ln_maj Γ z S v l' := rfl
    rw [e2, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg h00, ENNReal.ofReal_mul h00, ENNReal.ofReal_mul (show (0:ℝ) ≤ 16 by norm_num), ENNReal.ofReal_mul hG, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h1 _

/-- The table for the cube `□`, `T = 4S`. -/
lemma ln_Set_box {C r : ℝ} (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) {S : ℕ} (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (z : norm_Site 4 n)
    {c : norm_Site 4 n → ℝ} (hc : ∀ x, |c x| ≤ 1) (hc0 : ∀ x ∉ ln_box z S, c x = 0) : ln_Set Γ C r (4 * S) S (ln_box z S) c where
  psd := hΓ
  hC := hC
  hr := hr
  hrT := by linarith [Nat.cast_nonneg (α := ℝ) S]
  dec := hD
  hS := by positivity
  card := by exact_mod_cast ln_box_card z S
  dist := ln_box_dist z S
  hc := hc
  hc0 := hc0
end
end Rg
