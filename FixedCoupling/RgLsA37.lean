import FixedCoupling.RgLsA36
import FixedCoupling.RgLsA13
/-!
Package S4b (first half), part 37: the moments of the terms with small polymers (M4).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a₀ s δ g G lam A₁ τ₀ : ℝ}
/-- `K1`: the bound of `K_X` by `g³ ∑_b (1+ξ_b)⁹`. -/
noncomputable def lsA_K1 (E : fl_Par) (C g : ℝ) (X : Finset (E.Blk E.J)) (φ : E.Fld) : ℝ :=
  C * Real.exp X.card * st_A E.q 1 X * g ^ 3 * ((∑ b ∈ X, (1 + E.ξ b φ) ^ 9) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))
lemma lsA_ξ_cont (b : E.Blk E.J) : Continuous (E.ξ b) :=
  continuousOn_univ.1 ((norm_PhiY (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) : Seminorm ℝ E.Fld).convexOn.continuousOn isOpen_univ)
lemma lsA_ξn (b : E.Blk E.J) (χ : E.Fld) : 0 ≤ E.ξ b χ := apply_nonneg _ _

lemma lsA_K1_bd (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) {g' : ℝ} (g0 : 0 < g')
    (hK : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, E.ξ b' φ ≤ E.ξ b φ) ∧
        E.T E.J (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ)) ≤
        ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g' (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2)))
    (X : Finset (E.Blk E.J)) (hX : Conn (st_G E.L E.N E.J) X) (φ : E.Fld) : E.T E.J (K X) φ ≤ ENNReal.ofReal (lsA_K1 E C g' X φ) := by
  obtain ⟨b, hb, -, h⟩ := hK X hX φ
  have Q0 : 0 ≤ ∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ := sum_nonneg fun b _ => lsA_Q0 E H.G0 b φ
  refine le_trans (le_mul_of_one_le_right zero_le ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp Q0)
  · have A0 := (lsA_A0 (q := E.q) H.ρ0 1 X).le
    have C0 := H.C0
    have h1 : sh_m g' (E.ξ b φ) ≤ g' ^ 3 * ∑ b ∈ X, (1 + E.ξ b φ) ^ 9 := by
      refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact single_le_sum (f := fun b => (1 + E.ξ b φ) ^ 9) (fun b _ => by have := lsA_ξn b φ; positivity) hb
    unfold lsA_K1
    calc _ ≤ C * Real.exp X.card * st_A E.q 1 X * (g' ^ 3 * ∑ b ∈ X, (1 + E.ξ b φ) ^ 9) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2) := by gcongr
      _ = _ := by ring

variable (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) {χ : E.Fld} (hD : ∀ b : E.Blk E.J, E.D b χ ≤ 1)
include H hD
/-- One polymer: `‖K1(X)‖₄ ≤ C g³ M |X| e^{3|X|} A(X)`. -/
lemma lsA_K1_mom {g' : ℝ} (g0 : 0 < g') (hτ : 8 ≤ τ₀) {M : ℝ} (hM : 1 ≤ M) (hξ : ∀ b : E.Blk E.J, ∫⁻ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 72) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal M) (X : Finset (E.Blk E.J)) :
    lsA_N (mom_ga (sh_Γ E m)) 4 (fun ζ => ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ))) ≤ ENNReal.ofReal (C * st_A E.q 1 X * g' ^ 3 * M * Real.exp (4 * X.card)) := by
  have A0 := (lsA_A0 (q := E.q) H.ρ0 1 X).le
  have C0 := H.C0
  have cξ : ∀ b : E.Blk E.J, Continuous fun ζ => E.ξ b (χ + ζ) := fun b => (lsA_ξ_cont b).comp (continuous_const.add continuous_id)
  have cD : ∀ b : E.Blk E.J, Continuous (E.D b) := fun b => lsA_D_cont b
  have ξ0 : ∀ b ζ, 0 ≤ E.ξ b (χ + ζ) := fun b ζ => lsA_ξn (E := E) b _
  have h1 : ∀ ζ, ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ)) ≤ ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * g' ^ 3 * Real.exp X.card) *
      ((∑ b ∈ X, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 9)) * ENNReal.ofReal (Real.exp (∑ b ∈ X, E.D b ζ ^ 2))) := fun ζ => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by have := ξ0 b ζ; positivity, ← ENNReal.ofReal_mul (sum_nonneg fun b _ => by have := ξ0 b ζ; positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold lsA_K1
    have e1 : 1 / 2 * ∑ b ∈ X, E.D b (χ + ζ) ^ 2 ≤ X.card + ∑ b ∈ X, E.D b ζ ^ 2 := by
      rw [mul_sum]
      have : (X.card : ℝ) + ∑ b ∈ X, E.D b ζ ^ 2 = ∑ b ∈ X, (1 + E.D b ζ ^ 2) := by rw [sum_add_distrib]; simp
      rw [this]
      refine sum_le_sum fun b _ => ?_
      have := lsA_D_add b χ ζ; have := hD b; have := lsA_Dn b ζ; have := lsA_Dn b χ; have := lsA_Dn b (χ + ζ)
      nlinarith [sq_nonneg (1 - E.D b ζ)]
    have e2 := Real.exp_le_exp.2 e1
    rw [Real.exp_add] at e2
    have s0 : 0 ≤ ∑ b ∈ X, (1 + E.ξ b (χ + ζ)) ^ 9 := sum_nonneg fun b _ => by have := ξ0 b ζ; positivity
    calc _ ≤ C * Real.exp X.card * st_A E.q 1 X * g' ^ 3 * ((∑ b ∈ X, (1 + E.ξ b (χ + ζ)) ^ 9) * (Real.exp X.card * Real.exp (∑ b ∈ X, E.D b ζ ^ 2))) := by gcongr
      _ = _ := by ring
  have m1 : ∀ b : E.Blk E.J, Measurable fun ζ => ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 9) := fun b => by have := (cξ b).measurable; fun_prop
  have m2 : Measurable fun ζ => ENNReal.ofReal (Real.exp (∑ b ∈ X, E.D b ζ ^ 2)) := by have := fun b => (cD b).measurable; fun_prop
  refine (lsA_N_mono (by norm_num) h1).trans ?_
  rw [lsA_N_const_mul (by norm_num) ENNReal.ofReal_ne_top]
  have n1 : lsA_N (mom_ga (sh_Γ E m)) (2 * 4) (fun ζ => ∑ b ∈ X, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 9)) ≤ ENNReal.ofReal (X.card * M) := by
    refine (lsA_N_sum (by norm_num) X m1).trans ?_
    rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul]
    refine sum_le_card_nsmul _ _ _ fun b _ => ?_
    unfold lsA_N
    have e : ∀ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 9) ^ (2 * 4 : ℝ) = ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 72) := fun ζ => by
      have := ξ0 b ζ
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    simp only [e]
    refine (ENNReal.rpow_le_rpow (hξ b) (by norm_num)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (by norm_num : (1 / (2 * 4) : ℝ) ≤ 1)).trans (le_of_eq (ENNReal.rpow_one _))
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hM
  have n2 : lsA_N (mom_ga (sh_Γ E m)) (2 * 4) (fun ζ => ENNReal.ofReal (Real.exp (∑ b ∈ X, E.D b ζ ^ 2))) ≤ ENNReal.ofReal (Real.exp X.card) := by
    unfold lsA_N
    have e : ∀ ζ, ENNReal.ofReal (Real.exp (∑ b ∈ X, E.D b ζ ^ 2)) ^ (2 * 4 : ℝ) = ENNReal.ofReal (Real.exp (8 * ∑ b ∈ X, E.D b ζ ^ 2)) := fun ζ => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]; congr 2; ring
    simp only [e]
    refine (ENNReal.rpow_le_rpow (H.bD 8 (by norm_num) hτ X) (by norm_num)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (by norm_num : (1 / (2 * 4) : ℝ) ≤ 1)).trans (le_of_eq (ENNReal.rpow_one _))
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  refine (mul_le_mul_right (lsA_N_mulQ (by norm_num) (Finset.measurable_fun_sum _ fun b _ => m1 b) m2 n1 n2) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e3 : (X.card : ℝ) ≤ Real.exp X.card := by linarith [Real.add_one_le_exp (X.card : ℝ)]
  have e4 : Real.exp (4 * X.card) = Real.exp X.card * Real.exp X.card * Real.exp X.card * Real.exp X.card := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e4]
  calc _ = (C * st_A E.q 1 X * g' ^ 3 * M * (Real.exp X.card * Real.exp X.card * Real.exp X.card)) * X.card := by ring
    _ ≤ (C * st_A E.q 1 X * g' ^ 3 * M * (Real.exp X.card * Real.exp X.card * Real.exp X.card)) * Real.exp X.card := by gcongr
    _ = _ := by ring
end Rg
