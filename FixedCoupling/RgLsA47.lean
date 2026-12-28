import FixedCoupling.RgLsA46
/-!
Package S4b (first half), part 47: **the main theorem**: `sh_LastStep'` in the frame of `sh_LastThm`, from `sh_Out`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx
/-- The statement: the first component of `sh_LastThm`, with the same quantifiers. -/
def lsA_LastStepThm : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ Cb Cω B' B C k M : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → 1 ≤ B → 0 < C → 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ (C' gs : ℝ), 0 < C' ∧ 0 < gs ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (s g G p : ℝ) (t ω : E.Site → ℝ) (Vb0 Vb V : E.Pot) (Kb K : E.Act J), g ≤ gs → fl_Lump E s Cω t ω → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g ^ (-k) →
    sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K →
    ∃ QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ, sh_LastStep' E m C' M g (fl_V0 Vb0 t) V K QW Q3 EY

theorem lsA_LastStep : lsA_LastStepThm := by
  intro P hP Nc hNc k₀ hk hk1
  refine ⟨1, one_pos, fun κ hκ _ => ?_⟩
  obtain ⟨Ls, hDm⟩ := lsA_Dmom (P := P) (Nc := Nc) (by omega) hNc (16 * 8000)
  refine ⟨max Ls 50, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  have lam0 : 0 < lsA_lam := by linarith [lsA_lam1]
  refine ⟨min (1 / 2) (1 / (12800 * (Real.exp 10 * lsA_lam))), by positivity, fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ hP4 => ⟨1, one_pos, fun δ hδ hδ1 Cb Cω B' B C k M _ _ _ hB hC hk0 hk2 hM => ?_⟩⟩⟩
  have hP4' : 4 ≤ P := hP4
  have L50 : 50 ≤ L := (le_max_right _ _).trans hL
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hl1 : 1 ≤ l₀ := by exact_mod_cast (one_le_pow₀ L1).trans hl₀
  have hl1' : (1:ℝ) ≤ l₀ := by exact_mod_cast hl1
  have Cp0 : 0 ≤ Cp := by linarith
  have B0 : 0 ≤ B := by linarith
  obtain ⟨CD, hCD, hDec⟩ := lsA_Dec (P := P) (Nc := Nc) (by omega) hNc L L50
  obtain ⟨Mx, hMx1, hXi⟩ := lsA_xi P CD hCD (6 * 8000)
  obtain ⟨C₁, g₁, hC1, g10, g11, hIK⟩ := lsA_IK P (by omega) l₀ hl1 B Cp C δ B0 Cp0 hC.le hδ hδ1
  have A0 : 0 ≤ lsA_A1 C lsA_lam := by unfold lsA_A1; positivity
  set GV := 1 + B * Cp + Cp with hGV
  have GV0 : 0 < GV := by positivity
  set Kl := 2 + Real.log (4 * L) with hKl
  have Kl0 : 0 ≤ Kl := by have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 4 * L); linarith
  have Kq0 := ln_Kq_nonneg 8000 CD
  set D := 1 + 16 * (2 ^ 31 * ln_Kq 8000 CD * GV) + 16 * (2 ^ 28 * (1 + Kl) * ln_Kq 8000 CD * GV) + C * Mx with hD
  have q1 : 0 ≤ 16 * (2 ^ 31 * ln_Kq 8000 CD * GV) := by positivity
  have q2 : 0 ≤ 16 * (2 ^ 28 * (1 + Kl) * ln_Kq 8000 CD * GV) := by positivity
  have q3 : 0 ≤ C * Mx := by positivity
  have x00 : 0 < lsA_x0 := by unfold lsA_x0; positivity
  have x01 : lsA_x0 ≤ 1 := by unfold lsA_x0; norm_num
  obtain ⟨η₀, κc, C', η0, η1, κc0, C'0, num⟩ := lsA_num (D := D) (Dc := 15 + 2 * (Real.exp 1 * Real.exp 1) + 144 * 3 ^ 9) (A := Mx * lsA_A1 C lsA_lam) x00 x01 (by linarith) (by positivity) (by positivity)
  set c₁ := 54 * (4 * (l₀ : ℝ) ^ 4 * GV) * Mx with hc₁
  set c₂ := (1 + Real.exp 9 + lsA_A1 C lsA_lam) * C₁ with hc₂
  set c₃ := 64 * C₁ * lsA_A1 C lsA_lam with hc₃
  have c10 : 0 ≤ c₁ := by positivity
  have c20 : 0 ≤ c₂ := by positivity
  have c30 : 0 ≤ c₃ := by positivity
  obtain ⟨g₂, g20, g21, hsm⟩ := lsA_small (η := min η₀ (1 / (1 + c₁ + c₂ + c₃))) L1 hk0 hk2 hM (lt_min η0 (by positivity)) hC.le
  refine ⟨C' + 10 ^ 5 * D, min g₁ g₂, by positivity, lt_min g10 g20, ?_⟩
  intro N J m σ aD a hJ hJm E E' hOk _ _ s g G p t ω Vb0 Vb V Kb K hg _ _ hq1 hq2 O
  have g0 := O.g0
  have gg1 : g ≤ g₁ := hg.trans (min_le_left _ _)
  have gg2 : g ≤ g₂ := hg.trans (min_le_right _ _)
  obtain ⟨sq, hG, hX⟩ := hsm g g0 gg2
  have e2 : (L : ℝ) ^ (2 * m) = ((L : ℝ) ^ m) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e2] at hq1 hq2
  obtain ⟨h72, ht, hu1, huX, hlog⟩ := hX _ (one_le_pow₀ L1) hq1 hq2
  have g1 : g ≤ 1 := gg2.trans g21
  have hη : ∀ {c z : ℝ}, 0 ≤ z → c ≤ 1 + c₁ + c₂ + c₃ → z ≤ min η₀ (1 / (1 + c₁ + c₂ + c₃)) → c * z ≤ 1 := fun {c z} z0 hc h => by
    have h1 := h.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hGg : |G - g| ≤ g / 2 := by
    refine O.G_g.trans ?_
    calc C * g ^ 2 * (1 + |Real.log g|) = g * (C * g * (1 + |Real.log g|)) := by ring
      _ ≤ g * (1 / 2) := by gcongr
      _ = _ := by ring
  have hG1 : g / 2 ≤ G := by linarith [(abs_le.1 hGg).1]
  have hG2 : G ≤ 2 * g := by linarith [(abs_le.1 hGg).2]
  have hSc : lsA_Sc E := fun j hj => hOk.sc j (show j ≤ N - 2 by have : j < N - 1 := hj; omega)
  have hSc' : ∀ j < N - 1, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1 := hSc
  have hNc2 : 2 ≤ Nc := by omega
  have hbD := lsA_bD_of (E := E) (m := m) (τ₀ := 16 * 8000) hSc hNc2 hJm (hDm L ((le_max_left _ _).trans hL) l₀ hl₀ N J m σ aD a hJ hJm hSc')
  obtain ⟨psd, hdec⟩ := hDec N J m σ aD a hJ hJm hSc'
  rw [show lsA_Gam Nc L N J m σ aD a = sh_Γ E m from (lsA_Γ_eq (E := E) hSc hNc2 hJm).symm] at psd hdec
  have hMx : ∀ χ : E.Fld, (∀ b : E.Blk E.J, E.ξ b χ ≤ 1) → lsA_Mξ E m Mx (6 * 8000) χ := fun χ hχ b => by
    refine hXi L N J E.q rfl hl1 (by omega) hJ (by omega) (sh_Γ E m) psd hdec b ?_ χ (hχ b)
    have := hbD 1 zero_le_one (by norm_num) {b}
    simp only [sum_singleton, one_mul, card_singleton, Nat.cast_one] at this; exact this
  obtain ⟨hI, hKh⟩ := hIK E rfl rfl (show 34 ≤ L by omega) hJ (show J + 1 < N by omega) hρ g G g0 gg1 hG1 hG2 (E.w E.J) V K O.sys.dom O.sys.Wl O.sys.rbX
  have hr : ∀ x S, (fl_V0 (E := E) Vb0 t x S).im = 0 := fun x S => by
    unfold fl_V0
    have h1 := O.real0 x S
    split_ifs
    · have h2 : ((t x : ℂ) / 2).im = 0 := by
        rw [show (t x : ℂ) / 2 = ((t x / 2 : ℝ) : ℂ) by push_cast; rfl]; exact Complex.ofReal_im _
      rw [Complex.add_im, h1, h2, add_zero]
    · rw [add_zero]; exact h1
  have hρ2 : 12800 * (Real.exp 10 * lsA_lam * ρ) ≤ 1 := by
    have h := hρ'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have t0 : 0 ≤ g * ((L : ℝ) ^ m) ^ 4 := by positivity
  exact ⟨_, _, _, lsA_sysE (E := E) hSc hP4 hNc hk hk1 hκ hl₀ hρ (by have := hρ'.trans (min_le_left _ _); show ρ < 1; linarith) hρ2 Cp0 hJ hJm h72 B0 hC g0 g1 (by linarith) O.sys hr
    hbD hCD hdec hMx1 hMx hC1 hI hKh hu1 huX Kl0 hlog (hη t0 (by linarith) ht) (hη t0 (by linarith) ht)
    (by have := hη (Real.sqrt_nonneg g) (show c₃ ≤ 1 + c₁ + c₂ + c₃ by linarith) sq
        show C₁ * √g * lsA_A1 C lsA_lam ≤ 1 / 64
        have e : c₃ * √g = 64 * (C₁ * √g * lsA_A1 C lsA_lam) := by rw [hc₃]; ring
        linarith)
    (D := D) (by linarith) (by linarith) (by linarith) (by linarith) κc0 (num g _ _ g0 g1 (one_le_pow₀ L1) hu1 huX (ht.trans (min_le_left _ _)))⟩
end Rg
