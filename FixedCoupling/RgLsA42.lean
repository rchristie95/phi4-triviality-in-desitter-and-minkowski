import FixedCoupling.RgLsA41
import FixedCoupling.RgClos3
/-!
Package S4b (first half), part 42: the sum over the polymers, typical fields, comparison of the moments of `ξ_b`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot}
/-- `∑_{Y ∋ b} α(Y) e^{9|Y|} ≤ A₁`. -/
theorem lsA_bA {C lam : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ lam) (hρ : 0 < E.q.ρ) (hρ1 : 12800 * (Real.exp 10 * lam * E.q.ρ) ≤ 1) (b : E.Blk E.J) :
    ∑ Y ∈ (open Classical in (univ : Finset (Finset (E.Blk E.J))).filter fun Y => Conn (st_G E.L E.N E.J) Y ∧ b ∈ Y), lsA_al E C lam Y * Real.exp (9 * Y.card) ≤
      C * (Real.exp 10 * lam) ^ 16 * 6400 ^ 17 := by
  classical
  set Q := Real.exp 10 * lam with hQ
  have Q1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hl
  have h1 : ∀ Y ∈ (univ : Finset (Finset (E.Blk E.J))).filter (fun Y => Conn (st_G E.L E.N E.J) Y ∧ b ∈ Y), lsA_al E C lam Y * Real.exp (9 * Y.card) ≤ C * Q ^ 16 * (Q * E.q.ρ) ^ (Y.card - 16) := fun Y hY => by
    have hc := (mem_filter.1 hY).2.1
    unfold lsA_al st_A
    rw [Real.rpow_one, clos_wt _ _ _ hc, mul_pow]
    have e1 : Real.exp Y.card * Real.exp (9 * Y.card) = Real.exp 10 ^ Y.card := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    have e2 : Q ^ Y.card ≤ Q ^ 16 * Q ^ (Y.card - 16) := by rw [← pow_add]; exact pow_le_pow_right₀ Q1 (by omega)
    calc _ = C * E.q.ρ ^ (Y.card - 16) * (Real.exp Y.card * Real.exp (9 * Y.card) * lam ^ Y.card) := by ring
      _ = C * E.q.ρ ^ (Y.card - 16) * Q ^ Y.card := by rw [e1, ← mul_pow]
      _ ≤ C * E.q.ρ ^ (Y.card - 16) * (Q ^ 16 * Q ^ (Y.card - 16)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (clos_sum_fin (st_G E.L E.N E.J) (fun a => (ln_deg80 _ a).choose) (fun x y h => (ln_deg80 _ x).choose_spec.2 y h) (fun x => (ln_deg80 _ x).choose_spec.1) b _ (by positivity) hρ1 _ fun Y hY => (mem_filter.1 hY).2) (by positivity)

lemma lsA_Mξ_mono {M : ℝ} {n n' : ℕ} (h : n ≤ n') {χ : E.Fld} (H : lsA_Mξ E m M n' χ) : lsA_Mξ E m M n χ := fun b =>
  (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by have := lsA_ξn b (χ + ζ); linarith) h)).trans (H b)

/-- Typical fields. -/
theorem lsA_mkAt0 {h₁ h' : ℝ} (h0 : 0 < h₁) (h1 : h₁ ≤ h') (h2 : h' ≤ E.ℓ E.J) {χ : E.Fld} (hχ : sh_Ph E m h₁ χ < 1) : lsA_At0 E (sh_Ph E m h') χ := by
  have L1 : (1:ℝ≥0) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have hR : ((E.L ^ E.J : ℕ) : ℝ≥0) ≤ ((E.L ^ (E.J + m) : ℕ) : ℝ≥0) := by push_cast; exact pow_le_pow_right₀ L1 (by omega)
  have p0 : 0 < h' := h0.trans_le h1
  have ne1 : h₁.toNNReal ≠ 0 := by simpa using h0
  have ne' : h'.toNNReal ≠ 0 := by simpa using p0
  have le1 : h₁.toNNReal ≤ h'.toNNReal := Real.toNNReal_le_toNNReal h1
  have le2 : h'.toNNReal ≤ E.ℓ E.J := by rw [Real.toNNReal_le_iff_le_coe]; exact h2
  have neℓ : E.ℓ E.J ≠ 0 := fun e => by rw [e] at le2; exact ne' (le_antisymm le2 zero_le)
  have sm : ∀ {h h' R R' : ℝ≥0}, h ≠ 0 → h' ≠ 0 → h' ≤ h → R ≤ R' → norm_Phi h' R' E.q.P χ ≤ 1 → norm_Phi h R E.q.P χ ≤ 1 := fun {h h' R R'} a b c d e => by
    refine (norm_Phi_le a b d E.q.P χ).trans ?_
    rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
    have h3 : ((h' / h : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast div_le_one_of_le₀ c zero_le
    exact mul_le_one₀ h3 (apply_nonneg _ _) e
  have a1 : norm_Phi h'.toNNReal ((E.L ^ (E.J + m) : ℕ) : ℝ≥0) E.q.P χ ≤ 1 := sm ne' ne1 le1 le_rfl hχ.le
  have a2 : norm_Phi (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P χ ≤ 1 := sm neℓ ne' le2 hR a1
  exact ⟨lsA_Ph_cont _, lsA_Ph_C p0, fun F x => norm_T_mono_Phi neℓ ne' le2 hR _ F x, a1, fun b => (lsA_D_le b χ).trans a2, fun b => (lsA_ξ_le b χ).trans a2⟩

/-- `‖V(b)‖ ≤ C g (1+ξ)⁴`. -/
theorem lsA_Vb_T {B Cp g : ℝ} (hg : 0 < g) (hl : 1 ≤ E.q.l₀) (hP : 2 ≤ E.q.P) (hV : st_DB E.J g B Cp V) (hCp : 0 ≤ Cp) (hB : 0 ≤ B) (hJ : E.J ≤ E.N) (b : E.Blk E.J) (φ : E.Fld) :
    E.T E.J (st_Vb V b) φ ≤ ENNReal.ofReal (54 * (4 * (E.q.l₀ : ℝ) ^ 4 * (1 + B * Cp + Cp)) * g * (1 + E.ξ b φ) ^ 4) := by
  refine (stA_Vb_T_phi (lsA_ℓ_ne (by intro e; rw [e] at hl; exact absurd hl (by norm_num))) hP _ hJ V b (k := 4) (fun x => stA_Vx_pol V x) φ).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : norm_PhiY (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ ≤ E.ξ b φ := sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) φ
  have h2 : 0 ≤ norm_PhiY (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ := apply_nonneg _ _
  have h3 := lsA_nV hg hl hV hCp hB
  have h4 := stD_nV_nonneg E.J (E.ℓ E.J : ℝ) V
  calc _ ≤ 54 * (4 * (E.q.l₀ : ℝ) ^ 4 * (1 + B * Cp + Cp) * g) * (1 + E.ξ b φ) ^ 4 := by gcongr
    _ = _ := by ring
end Rg
