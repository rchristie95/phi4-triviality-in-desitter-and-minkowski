import FixedCoupling.RgLsA9
import FixedCoupling.RgShDef2
/-!
Package S4b (first half), part 10: **Lemma 5 (ii), (iii)** for the output of the flow: `I_b = e^{-V_b}(1+W_b)` and `K_X` in the Taylor norm at `ℓ_J`.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg

/-- `𝒱(b)`. -/
noncomputable abbrev lsA_Q (E : fl_Par) (δ g G : ℝ) (b : E.Blk E.J) (φ : E.Fld) : ℝ := sh_Qb G (sh_M E δ g) b φ
lemma lsA_Q0 (E : fl_Par) {δ g G : ℝ} (hG : 0 ≤ G) (b : E.Blk E.J) (φ : E.Fld) : 0 ≤ lsA_Q E δ g G b φ :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => conv_q_nonneg _ _)

/-- `e^{-θ𝒱}(1+a)(1+a e^{4D²})`. -/
noncomputable def lsA_Ih (E : fl_Par) (a δ g G : ℝ) (b : E.Blk E.J) (φ : E.Fld) : ℝ :=
  Real.exp (-(1/64) * lsA_Q E δ g G b φ) * ((1 + a) * (1 + a * Real.exp (4 * E.D b φ ^ 2)))
/-- The bound of `K_X`. -/
noncomputable def lsA_Kh (E : fl_Par) (C a s δ g G : ℝ) (X : Finset (E.Blk E.J)) (φ : E.Fld) : ℝ :=
  Real.exp (-∑ b ∈ X, lsA_Q E δ g G b φ) * ((C * Real.exp X.card * st_A E.q 1 X) * (s * ∑ b ∈ X, lsA_Q E δ g G b φ + a * Real.exp (4 * ∑ b ∈ X, E.D b φ ^ 2)))

lemma lsA_A0 {L N j : ℕ} {q : st_Prm} (hρ : 0 < q.ρ) (a : ℝ) (X : Finset (st_Blk L N j)) : 0 < st_A q a X := by
  unfold st_A wt; exact Real.rpow_pos_of_pos (prod_pos fun _ _ => pow_pos hρ _) _

theorem lsA_IK (P : ℕ) (hP2 : 2 ≤ P) (l₀ : ℝ≥0) (hl : 1 ≤ l₀) (B Cp C δ : ℝ) (hB : 0 ≤ B) (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ C₁ gs : ℝ, 1 ≤ C₁ ∧ 0 < gs ∧ gs ≤ 1 ∧
    ∀ (E : fl_Par), E.q.P = P → E.q.l₀ = l₀ → 34 ≤ E.L → 1 ≤ E.J → E.J + 1 < E.N → 0 < E.q.ρ → ∀ (g G : ℝ), 0 < g → g ≤ gs → g / 2 ≤ G → G ≤ 2 * g →
    ∀ (w : st_Cov E.L E.N) (V : E.Pot) (K : E.Act E.J), st_DB E.J g B Cp V → (∀ (b : E.Blk E.J) φ, E.T E.J (st_WB w V b) φ ≤ ENNReal.ofReal (C * g ^ 2 * (1 + E.ξ b φ) ^ 6)) →
      (∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, E.ξ b' φ ≤ E.ξ b φ) ∧
        E.T E.J (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ)) ≤
        ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))) →
      (∀ (b : E.Blk E.J) φ, E.T E.J (fun ψ => Complex.exp (-st_Vb V b ψ)) φ * (1 + E.T E.J (st_WB w V b) φ) ≤ ENNReal.ofReal (lsA_Ih E (C₁ * g) δ g G b φ)) ∧
      ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, E.T E.J (K X) φ ≤ ENNReal.ofReal (lsA_Kh E C (C₁ * g) (C₁ * √g) δ g G X φ) := by
  obtain ⟨C₂, hC2, h1⟩ := lsA_eV P hP2 l₀ hl B Cp hB hCp
  obtain ⟨C₅, hC5, h2⟩ := lsA_sob1 P
  obtain ⟨C₃, gs, hC3, gs0, gs1, h3⟩ := lsA_Ireal (C₁ := C) (C₂ := C₂) (C₅ := C₅) hC (by linarith) hC5
  obtain ⟨C₄, hC4, h4⟩ := lsA_Kreal (C₅ := C₅) (c := δ ^ 4 / 8) hC5 (by positivity) (by have := pow_le_one₀ (n := 4) hδ.le hδ1; linarith)
  refine ⟨max C₃ C₄, gs, hC3.trans (le_max_left _ _), gs0, gs1, ?_⟩
  intro E hP hl0 hL hJ hN hρ g G hg hgs hG1 hG2 w V K hV hW hK
  have g1 := hgs.trans gs1
  have hG0 : 0 ≤ G := by linarith
  have mpos : 0 ≤ sh_M E δ g := by unfold sh_M; positivity
  have hsob := fun b φ => h2 E.L E.N E.J E.q hP (by rw [hl0]; exact hl) hL hJ hN b φ
  refine ⟨fun b φ => ?_, fun X hX φ => ?_⟩
  · obtain ⟨Λ, L0, L4, Lξ, -⟩ := hsob b φ
    have k1 := h1 E.L E.N E.J E.q hP hl0 hL hJ hN g hg g1 V hV b φ
    have ξ0 : 0 ≤ E.ξ b φ := apply_nonneg _ _
    have D0 : 0 ≤ E.D b φ := apply_nonneg _ _
    have k2 : 1 + E.T E.J (st_WB w V b) φ ≤ ENNReal.ofReal (1 + C * g ^ 2 * (1 + E.ξ b φ) ^ 6) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; gcongr; exact hW b φ
    refine (mul_le_mul' k1 k2).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ((h3 g Λ (E.D b φ) (E.ξ b φ) _ hg hgs L0 D0 ξ0 Lξ L4).trans ?_)
    have q1 : lsA_Q E δ g G b φ ≤ g / 2 * ∑ x ∈ st_bl b, φ x ^ 4 := by
      unfold lsA_Q sh_Qb
      refine mul_le_mul (by linarith) (sum_le_sum fun x _ => conv_q_le_pow mpos _) (sum_nonneg fun _ _ => conv_q_nonneg _ _) (by positivity)
    unfold lsA_Ih
    have m1 : C₃ * g ≤ max C₃ C₄ * g := mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le
    have m0 : 0 ≤ C₃ * g := by positivity
    have m2 : 0 ≤ max C₃ C₄ * g := m0.trans m1
    have m3 := Real.exp_pos (4 * E.D b φ ^ 2)
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right m1 m3.le
    linarith
  · obtain ⟨b, hb, -, k⟩ := hK X hX φ
    obtain ⟨Λ, L0, -, Lξ, LQ⟩ := hsob b φ
    have ξ0 : 0 ≤ E.ξ b φ := apply_nonneg _ _
    have D0 : 0 ≤ E.D b φ := apply_nonneg _ _
    have kQ : δ ^ 4 / 8 * min (g * Λ ^ 4) 1 ≤ ∑ b ∈ X, lsA_Q E δ g G b φ :=
      (LQ g G δ hg hG1 hδ hδ1).trans (single_le_sum (f := fun b => lsA_Q E δ g G b φ) (fun b _ => lsA_Q0 E hG0 b φ) hb)
    have kD : E.D b φ ^ 2 ≤ ∑ b ∈ X, E.D b φ ^ 2 := single_le_sum (f := fun b => E.D b φ ^ 2) (fun _ _ => sq_nonneg _) hb
    have k3 := h4 g Λ (E.D b φ) (E.ξ b φ) _ _ hg g1 L0 D0 ξ0 Lξ kQ kD
    have A0 := (lsA_A0 (q := E.q) hρ 1 X).le
    set S := ∑ b ∈ X, lsA_Q E δ g G b φ with hS
    have S0 : 0 ≤ S := sum_nonneg fun b _ => lsA_Q0 E hG0 b φ
    have e0 : ENNReal.ofReal (Real.exp S) ≠ 0 := by simp [Real.exp_pos]
    have k4 : E.T E.J (K X) φ ≤ ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2) * Real.exp (-S)) := by
      have k' : E.T E.J (K X) φ * ENNReal.ofReal (Real.exp S) ≤ ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2)) := k
      have := mul_le_mul_left k' (ENNReal.ofReal (Real.exp (-S)))
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_mul' (Real.exp_pos _).le] at this
      exact this
    refine k4.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold lsA_Kh
    rw [← hS]
    have CA : 0 ≤ C * Real.exp X.card * st_A E.q 1 X := by positivity
    calc _ = Real.exp (-S) * (C * Real.exp X.card * st_A E.q 1 X * (sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))) := by ring
      _ ≤ Real.exp (-S) * (C * Real.exp X.card * st_A E.q 1 X * (C₄ * (√g * S + g * Real.exp (4 * ∑ b ∈ X, E.D b φ ^ 2)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 CA) (Real.exp_pos _).le
      _ ≤ Real.exp (-S) * (C * Real.exp X.card * st_A E.q 1 X * (max C₃ C₄ * (√g * S + g * Real.exp (4 * ∑ b ∈ X, E.D b φ ^ 2)))) := by gcongr; exact le_max_right _ _
      _ = _ := by ring
end Rg
