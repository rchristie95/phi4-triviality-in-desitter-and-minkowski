import FixedCoupling.RgFlB4
import FixedCoupling.RgFlB14
import FixedCoupling.RgShDef2
/-! # Packages F5b, F6, part 2: `sh_One` for one system -/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- What is used of the constants. -/
theorem flD_WS : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => (0 < q.k₀ ∧ 0 < q.κ ∧ 1 ≤ q.l₀ ∧ 0 < q.ρ) ∧ ∃ C gs : ℝ, 1 ≤ C ∧ 0 < gs ∧
    ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 → ∀ g : ℝ, 0 < g → g ≤ gs → ∀ (V : st_Pot L N) (b : st_Blk L N j) φ,
      norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_WB (st_wj Nc L N j σ aD a) V b) φ ≤
        ENNReal.ofReal (C * st_nV j (mom_l q.l₀ L j) V ^ 2 * (1 + flB_ξ q b φ) ^ 6) := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A⟩ := flB_WS P hP Nc hNc k₀ hk hk1
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A⟩ := A κ hκ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨CW, ρa, hCW, a2, A⟩ := A L hL l₀ hl₀
  refine ⟨ρa, a2, fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ => ?_⟩⟩
  obtain ⟨ga, a4, A⟩ := A ρ hρ hρ'
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  exact ⟨⟨hk, hκ, by exact_mod_cast (one_le_pow₀ L1).trans hl₀, hρ⟩, CW, ga, hCW, a4, fun N j σ aD a T h g h1 h2 V b φ => (A N j σ aD a T h g h1 h2 V b).2 φ⟩

theorem flD_T0 {L N : ℕ} [NeZero L] (p : Seminorm ℝ (st_Fld L N)) (φ) : norm_T p (0 : st_Fn L N) φ = 0 := (norm_T_const p (0 : ℂ) φ).trans (by simp)

theorem flD_flow0 {E : fl_Par} (h : E.J = 0) {γ : ℕ → ℂ} {V₀ : E.Pot} : (E.flow γ V₀ E.J).2 = 0 := by
  obtain ⟨Nc, L, N, J, ne, q, Cp, σ, aD, a⟩ := E
  dsimp only at h; subst h; rfl

/-- **`sh_One` from its parts.** At `J = 0` the activity is zero, and the bounds of `K` are trivial. -/
theorem flD_one (E : fl_Par) {C B δ g G C₁ C₂ CW CK : ℝ} {γ : ℕ → ℂ} {V₀ V : E.Pot} {K : E.Act E.J}
    (hρ : 0 < E.q.ρ) (hV : V = (E.flow γ V₀ E.J).1) (hK : K = (E.flow γ V₀ E.J).2) (hg : 0 < g) (hC₁ : 1 ≤ C₁) (hg1 : C₁ * g ≤ 1) (hG0 : 0 ≤ G) (hG : G ≤ 4 * g) (hCW : 1 ≤ CW)
    (c2 : 1 ≤ C₂) (h1 : CK ≤ C) (h2 : CW * (C₁ + 5 * (E.q.l₀ : ℝ) ^ 4) ^ 2 ≤ C) (h3 : C₂ ≤ C)
    (int : (∀ φ : E.Fld, Integrable (fun ζ => Complex.exp (-st_VX V₀ univ (φ + WithLp.ofLp ζ))) (st_P (E.w E.J))) ∧
      (flB_u E γ V₀ E.J).im = 0 ∧ ∀ φ, st_E (E.w E.J) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ =
        Complex.exp (-flB_u E γ V₀ E.J) * st_Z (E.w E.J) (E.flow γ V₀ E.J).1 (E.flow γ V₀ E.J).2 φ)
    (dom : st_DB E.J g B E.Cp V) (adm : st_Adm K) (real : ∀ X φ, (K X φ).im = 0) (bdK : st_nK E.q 1 g K ≤ ENNReal.ofReal (CK * g ^ 3))
    (hVB : flB_VB E.q E.J g G C₁ V)
    (hW : ∀ (b : E.Blk E.J) φ, norm_T (st_Ph E.q E.N E.J (mom_l E.q.l₀ E.L E.J)) (st_WB (E.w E.J) V b) φ ≤
        ENNReal.ofReal (CW * st_nV E.J (mom_l E.q.l₀ E.L E.J) V ^ 2 * (1 + flB_ξ E.q b φ) ^ 6))
    (hT : 1 ≤ E.J → flB_Typ E.q g G δ C₂ (E.w E.J) V K) : sh_One E C B δ g G (E.w E.J) V₀ V K := by
  have K00 : ¬ 1 ≤ E.J → ∀ X, K X = 0 := fun h X => by
    rw [hK, flD_flow0 (by omega)]; rfl
  have C0 : 1 ≤ C := c2.trans h3
  refine ⟨int.1, ⟨_, int.2.1, fun φ => by rw [hV, hK]; exact int.2.2 φ⟩, dom, adm, real, bdK.trans (ENNReal.ofReal_le_ofReal (by gcongr)), fun b φ => ?_, fun X hX φ => ?_, fun X hX φ => ?_⟩
  · refine (hW b φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have n0 := stD_nV_nonneg E.J (mom_l E.q.l₀ E.L E.J : ℝ) V
    have n1 := flB_VB_nV hC₁ hg hg1 hG0 hG hVB
    have ξ0 : 0 ≤ E.ξ b φ := apply_nonneg _ _
    show CW * st_nV E.J (mom_l E.q.l₀ E.L E.J) V ^ 2 * (1 + E.ξ b φ) ^ 6 ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ CW * ((C₁ + 5 * (E.q.l₀ : ℝ) ^ 4) * g) ^ 2 := by gcongr
      _ = CW * (C₁ + 5 * (E.q.l₀ : ℝ) ^ 4) ^ 2 * g ^ 2 := by ring
      _ ≤ _ := by gcongr
  · by_cases hJ : 1 ≤ E.J
    · refine ((hT hJ).Kt X hX φ).trans (ENNReal.ofReal_le_ofReal ?_)
      have ξ0 : 0 ≤ E.ξX X φ := apply_nonneg _ _
      have a0 : 0 ≤ st_A E.q 1 X := (stH_A_pos hρ 1 X).le
      show C₂ * g ^ 3 * st_A E.q 1 X * (1 + E.ξX X φ) ^ 9 * Real.exp (1 / 2 * flB_DD E.q X φ) ≤ _
      show _ ≤ C * g ^ 3 * st_A E.q 1 X * (1 + E.ξX X φ) ^ 9 * Real.exp (1 / 2 * flB_DD E.q X φ)
      gcongr
    · rw [K00 hJ X]; unfold fl_Par.T; rw [flD_T0]; exact zero_le
  · by_cases hJ : 1 ≤ E.J
    · obtain ⟨b, hb, m1, m2⟩ := (hT hJ).rbX X hX φ
      refine ⟨b, hb, m1, m2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have a0 : 0 ≤ st_A E.q 1 X := (stH_A_pos hρ 1 X).le
      have ξ0 : 0 ≤ E.ξ b φ := apply_nonneg _ _
      have m0 := (sh_m_bd hg ξ0).1
      show C₂ * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * flB_DD E.q X φ) ≤
        C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * flB_DD E.q X φ)
      gcongr
    · obtain ⟨b, hb, hm⟩ := X.exists_max_image (fun b => E.ξ b φ) (bnd_conn_nonempty hX)
      refine ⟨b, hb, hm, ?_⟩
      rw [K00 hJ X]; unfold fl_Par.T; rw [flD_T0, zero_mul]; exact zero_le
end Rg
