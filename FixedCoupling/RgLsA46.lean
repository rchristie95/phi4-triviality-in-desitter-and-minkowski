import FixedCoupling.RgLsA45
import FixedCoupling.RgLsA10
/-!
Package S4b (first half), part 46: one system. The analytic inputs (Lemma 1, moments of `D_b` and `ξ_b`, stability) are hypotheses with their constants; the frame inserts them.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
/-- `A₁`. -/
noncomputable def lsA_A1 (C lam : ℝ) : ℝ := C * (Real.exp 10 * lam) ^ 16 * 6400 ^ 17
/-- The marking parameter. -/
noncomputable def lsA_lam : ℝ := 4 * (Real.exp 1 * Real.exp 1) / lsA_x0
lemma lsA_lam1 : 1 ≤ lsA_lam := by
  have h : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : 1 ≤ Real.exp 1 * Real.exp 1 := one_le_mul_of_one_le_of_one_le h h
  unfold lsA_lam
  rw [le_div_iff₀ (by unfold lsA_x0; positivity)]
  have : lsA_x0 ≤ 1 := by unfold lsA_x0; norm_num
  linarith

lemma lsA_bD_of {E : fl_Par} {m : ℕ} (h : lsA_Sc E) (hNc : 2 ≤ E.Nc) (hJm : E.J + m + 2 ≤ E.N) {τ₀ : ℝ}
    (H : ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ X : Finset (E.Blk E.J), ∫⁻ ζ, ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, E.D b (WithLp.ofLp ζ) ^ 2)) ∂(st_P (lsA_Gam E.Nc E.L E.N E.J m E.σ E.aD E.a)) ≤ ENNReal.ofReal (Real.exp X.card))
    (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ τ₀) (X : Finset (E.Blk E.J)) : ∫⁻ ζ, ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, E.D b ζ ^ 2)) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal (Real.exp X.card) := by
  have c : Measurable fun ζ : E.Fld => ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, E.D b ζ ^ 2)) := by
    have := fun b : E.Blk E.J => (lsA_D_cont b).measurable
    fun_prop
  rw [lsA_Γ_eq h hNc hJm, mom_ga_eq, lintegral_map c (by fun_prop)]
  exact H τ h0 h1 X

theorem lsA_sysE {E : fl_Par} {m : ℕ} {V₀ V : E.Pot} {K : E.Act E.J} (hSc : lsA_Sc E) (hP : 4 ≤ E.q.P) (hNc : 2 * E.q.P + 15 ≤ 2 * E.Nc) (k0 : 0 < E.q.k₀) (k1 : E.q.k₀ ≤ 1) (κ0 : 0 < E.q.κ)
    (l0 : (E.L : ℝ) ^ (2 * E.q.P + 9) ≤ E.q.l₀) (ρ0 : 0 < E.q.ρ) (ρ1 : E.q.ρ < 1) (ρ2 : 12800 * (Real.exp 10 * lsA_lam * E.q.ρ) ≤ 1) (Cp0 : 0 ≤ E.Cp) (hJ : 1 ≤ E.J) (hJm : E.J + m + 2 ≤ E.N) (hm : 72 ≤ (E.L : ℝ) ^ m)
    {B C δ g G M : ℝ} (B0 : 0 ≤ B) (c0 : 0 < C) (g0 : 0 < g) (g1 : g ≤ 1) (G0 : 0 ≤ G) (O : sh_One E C B δ g G (E.w E.J) V₀ V K) (hr : ∀ x S, (V₀ x S).im = 0)
    (hDm : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 16 * 8000 → ∀ X : Finset (E.Blk E.J), ∫⁻ ζ, ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, E.D b ζ ^ 2)) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal (Real.exp X.card))
    {CD : ℝ} (hCD : 1 ≤ CD) (hDec : ln_Dec (sh_Γ E m) CD ((E.L : ℝ) ^ E.J) 4)
    {Mx : ℝ} (hM : 1 ≤ Mx) (hMx : ∀ χ : E.Fld, (∀ b : E.Blk E.J, E.ξ b χ ≤ 1) → lsA_Mξ E m Mx (6 * 8000) χ)
    {C₁ : ℝ} (hC1 : 1 ≤ C₁) (hI : ∀ (b : E.Blk E.J) φ, E.T E.J (fun ψ => Complex.exp (-st_Vb V b ψ)) φ * (1 + E.T E.J (st_WB (E.w E.J) V b) φ) ≤ ENNReal.ofReal (lsA_Ih E (C₁ * g) δ g G b φ))
    (hKh : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, E.T E.J (K X) φ ≤ ENNReal.ofReal (lsA_Kh E C (C₁ * g) (C₁ * √g) δ g G X φ))
    (hu1 : 1 ≤ sh_u M g) (huX : sh_u M g ≤ (E.L : ℝ) ^ m) {Kl : ℝ} (hKl : 0 ≤ Kl) (hlog : √(1 + Real.log (4 * (E.L : ℝ) ^ m)) ≤ Kl * sh_u M g)
    (t1 : 54 * (4 * (E.q.l₀ : ℝ) ^ 4 * (1 + B * E.Cp + E.Cp)) * Mx * (g * ((E.L : ℝ) ^ m) ^ 4) ≤ 1) (t2 : (1 + Real.exp 9 + lsA_A1 C lsA_lam) * C₁ * (g * ((E.L : ℝ) ^ m) ^ 4) ≤ 1) (t3 : C₁ * √g * lsA_A1 C lsA_lam ≤ 1 / 64)
    {D κc C' : ℝ} (D1 : 1 ≤ D) (hD1 : 16 * (2 ^ 31 * ln_Kq 8000 CD * (1 + B * E.Cp + E.Cp)) ≤ D) (hD2 : 16 * (2 ^ 28 * (1 + Kl) * ln_Kq 8000 CD * (1 + B * E.Cp + E.Cp)) ≤ D) (hD3 : C * Mx ≤ D) (κc0 : 0 < κc)
    (num : let X := (E.L : ℝ) ^ m; let u := sh_u M g; let e := D * g * X ^ 3; let e₁ := D * g * (X ^ 2 * u); let w := D * g ^ 2 * X ^ 4; let κ := κc * g ^ 3 * X ^ 4
      e ≤ 1 ∧ w ≤ e ∧ 144 * e + (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (Real.exp 1 * Real.exp 1) + 144 * 3 ^ 9) ≤ lsA_x0 / 2 ∧ (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (Real.exp 1 * Real.exp 1) + 144 * 3 ^ 9) ≤ κ * (lsA_x0 / 2) ∧
      g ^ 3 * (Mx * lsA_A1 C lsA_lam) * X ^ 4 ≤ κ ∧ 2 * κ ≤ 1 / 2 ∧ 144 / lsA_x0 * e₁ ≤ 1 ∧ 144 / lsA_x0 * w ≤ 1 ∧ 144 / lsA_x0 * e ≤ 1 / 2 ∧
      144 * ((144 / lsA_x0 * e₁) ^ 3 + 144 / lsA_x0 * e₁ * (144 / lsA_x0 * w) + (144 / lsA_x0 * w) ^ 2) ≤ C' * g ^ 3 * X ^ 6 * u ^ 6 ∧
      2 * (2 * κ) + 2 * (144 / lsA_x0 * e) ^ 12 ≤ C' * g ^ 3 * X ^ 4 * u ^ 9) :
    sh_LastStep' E m (C' + 10 ^ 5 * D) M g V₀ V K (lsA_oW E m V) (lsA_o3 E m V) (lsA_oE E m V K) := by
  have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have L0 : (0:ℝ) < E.L := by linarith
  have hl1 : 1 ≤ E.q.l₀ := by exact_mod_cast (one_le_pow₀ L1).trans l0
  have x00 : 0 < lsA_x0 := by unfold lsA_x0; positivity
  have A0 : 0 ≤ lsA_A1 C lsA_lam := by have := lsA_lam1; unfold lsA_A1; positivity
  have e4 : (E.L : ℝ) ^ (4 * m) = ((E.L : ℝ) ^ m) ^ 4 := by rw [← pow_mul]; ring_nf
  have e6 : (E.L : ℝ) ^ (6 * m) = ((E.L : ℝ) ^ m) ^ 6 := by rw [← pow_mul]; ring_nf
  have hmN : 72 ≤ E.L ^ m := by exact_mod_cast hm
  have hPr : lsA_Pr E m V K := lsA_mkPr hSc (by omega) hNc k0 k1 κ0 l0 ρ0 ρ1 hJ hJm hmN O.dom.real O.adm O.real
  have H : lsA_Bd E m V K C (C₁ * g) (C₁ * √g) δ g G lsA_lam (lsA_A1 C lsA_lam) (16 * 8000) :=
    ⟨hPr, c0.le, by positivity, by positivity, G0, ρ0, lsA_lam1, hI, hKh, fun b => lsA_bA c0.le lsA_lam1 ρ0 ρ2 b, t3, by norm_num, hDm⟩
  set X := (E.L : ℝ) ^ m with hX
  set u := sh_u M g with hu
  have X0 : 0 < X := by positivity
  have u0 : 0 < u := by linarith
  have GV0 : 0 ≤ 1 + B * E.Cp + E.Cp := by positivity
  have R1 : 1 ≤ (E.L : ℝ) ^ E.J := one_le_pow₀ L1
  have R0 : 0 < (E.L : ℝ) ^ E.J := by linarith
  have cS : ((E.L ^ (E.J + m) : ℕ) : ℝ) = (E.L : ℝ) ^ E.J * X := by push_cast; rw [pow_add]
  have Sr : ((E.L ^ (E.J + m) : ℕ) : ℝ) / (E.L : ℝ) ^ E.J = X := by rw [cS]; field_simp
  have hrS : (E.L : ℝ) ^ E.J ≤ ((E.L ^ (E.J + m) : ℕ) : ℝ) := by rw [cS]; exact le_mul_of_one_le_right R0.le (one_le_pow₀ L1)
  have hSn : E.L ^ (E.J + m) ≤ E.L ^ E.N := Nat.pow_le_pow_right (NeZero.pos E.L) (by omega)
  have cof := lsA_Cof g0 O.dom Cp0 B0
  have Kq0 := ln_Kq_nonneg 8000 CD
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := num
  have w0 : 0 < D * g ^ 2 * X ^ 4 := by positivity
  have hC' : 0 ≤ 10 ^ 5 * D := by positivity
  refine lsA_fin H hl1 (fun b φ => (lsA_Wreg hSc (by omega) hNc k0 k1 κ0 l0 ρ0 ρ1 (by omega) V b).2.even φ) c0.le g0 O le_rfl hr (lsA_w_psd hSc (by omega) (by omega)) A0 hu1 huX hM hMx
    (CV := 54 * (4 * (E.q.l₀ : ℝ) ^ 4 * (1 + B * E.Cp + E.Cp))) (by positivity) (fun b φ => lsA_Vb_T g0 hl1 (by omega) O.dom Cp0 B0 (by omega) b φ) ?_ ?_ ?_
    (e := D * g * X ^ 3) (e₁ := D * g * (X ^ 2 * u)) (w := D * g ^ 2 * X ^ 4) (κ := κc * g ^ 3 * X ^ 4) (by positivity) (by positivity) w0 (by positivity) ?_ ?_ ?_ n0 n1 n2 n3 ?_ n5 n6 n7 n8 ?_ ?_ ?_
  · rw [e4]; refine le_trans (le_of_eq ?_) t1; ring
  · rw [e4]; refine le_trans (le_of_eq ?_) t2; ring
  · refine le_of_eq ?_
    unfold lsA_lam; field_simp; ring
  · intro χ hχ a
    have S0 : 0 < sh_S E m := by unfold sh_S; positivity
    have eS : sh_S E m = ((E.L ^ (E.J + m) : ℕ) : ℝ) := by unfold sh_S; push_cast; rfl
    have ok := lsA_lemma4_h1 (Γ := sh_Γ E m) hPr.psd hCD (by linarith) hrS hDec hSn (st_cor a) (h := (u / sh_S E m).toNNReal) (P := E.q.P) (u := u) (K := Kl)
      (by rw [Real.coe_toNNReal _ (by positivity), eS]) hu1 (by rw [Sr]; exact huX) hKl (by unfold ln_lam; rw [show 4 * ((E.L ^ (E.J + m) : ℕ) : ℝ) / (E.L : ℝ) ^ E.J = 4 * X by rw [mul_div_assoc, Sr]]; exact hlog)
      hP (q := 8000) (by norm_num) (by positivity) cof
    refine (lsA_TA_N O.dom.real a (by norm_num) ok hχ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Sr]
    calc _ = 16 * (2 ^ 28 * (1 + Kl) * ln_Kq 8000 CD * (1 + B * E.Cp + E.Cp)) * g * (X ^ 2 * u) := by ring
      _ ≤ _ := by gcongr
  · intro χ hχ a
    have ok := lsA_lemma4_h2 (Γ := sh_Γ E m) hPr.psd hCD (by linarith) hrS hDec hSn (st_cor a) (h := ((E.L : ℝ) ^ E.J)⁻¹.toNNReal) (P := E.q.P)
      (Real.coe_toNNReal _ (by positivity)) hP (q := 8000) (by norm_num) (by positivity) cof
    refine (lsA_TA_N O.dom.real a (by norm_num) ok hχ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Sr]
    calc _ = 16 * (2 ^ 31 * ln_Kq 8000 CD * (1 + B * E.Cp + E.Cp)) * g * X ^ 3 := by ring
      _ ≤ _ := by gcongr
  · rw [e4]
    calc C * g ^ 2 * Mx * X ^ 4 = C * Mx * g ^ 2 * X ^ 4 := by ring
      _ ≤ _ := by gcongr
  · rw [e4]; refine le_trans (le_of_eq ?_) n4; ring
  · rw [e6]; refine n9.trans ?_; gcongr; linarith
  · rw [e4]; refine n10.trans ?_; gcongr; linarith
  · rw [e4]
    have C'0 : 0 ≤ C' := by
      by_contra h
      have h1 : 0 < 2 * (2 * (κc * g ^ 3 * X ^ 4)) + 2 * (144 / lsA_x0 * (D * g * X ^ 3)) ^ 12 := by positivity
      have h2 : C' * g ^ 3 * X ^ 4 * u ^ 9 ≤ 0 := by
        rw [mul_assoc, mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    calc 10 ^ 5 * (D * g ^ 2 * X ^ 4) = (0 + 10 ^ 5 * D) * g ^ 2 * X ^ 4 := by ring
      _ ≤ _ := by gcongr
end Rg
