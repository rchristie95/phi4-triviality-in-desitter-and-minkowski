import FixedCoupling.RgCrDef2
import FixedCoupling.RgCrO1
import FixedCoupling.RgCrO5
import FixedCoupling.RgStRep
/-!
# Package OWN, part 6: `crit_own`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- `V₊` on a real background, with its own `γ`, is given by its coordinates. -/
theorem crO_crd {L N j : ℕ} [NeZero L] {w Γ : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j} (h : st_BgU (crit_gam w Γ V K) (st_U w Γ V (st_K0 K)))
    (hV : ∀ x S, (V x S).im = 0) (hK : ∀ X φ, (K X φ).im = 0) : ct_V w Γ V K = crit_V (ct_crd (ct_V w Γ V K)) := by
  have re : ∀ S, st_U w Γ V (st_K0 K) 0 S = (((st_U w Γ V (st_K0 K) 0 S).re : ℝ) : ℂ) := fun S =>
    Complex.ext (by simp) (by simpa using st_real_gam hV hK 0 S)
  have rg : crit_gam w Γ V K = (((crit_gam w Γ V K).re : ℝ) : ℂ) := re _
  have e := fun x => st_bgV_of h x
  have e4 : ct_V w Γ V K 0 four = (((st_U w Γ V (st_K0 K) 0 four).re : ℝ) : ℂ) := (congrFun (e 0) _).trans (re _)
  have e2 : ct_V w Γ V K 0 two = (((st_U w Γ V (st_K0 K) 0 two).re : ℝ) : ℂ) := (congrFun (e 0) _).trans (re _)
  have ed : ct_V w Γ V K 0 (dd ⟨(0, 0), le_rfl⟩) = (((st_U w Γ V (st_K0 K) 0 (dd ⟨(0, 0), le_rfl⟩)).re - (crit_gam w Γ V K).re : ℝ) : ℂ) := by
    refine (congrFun (e 0) _).trans ?_
    simp only [ite_true]
    conv_lhs => rw [re (dd ⟨(0, 0), le_rfl⟩)]
    push_cast; rw [← rg]
  funext x S
  have ex : ct_V w Γ V K x = ct_V w Γ V K 0 := (e x).trans (e 0).symm
  rw [ex]
  cases S with
  | four => simp only [crit_V, ct_crd]; rw [e4, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]; push_cast; ring
  | two => simp only [crit_V, ct_crd]; rw [e2, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]; push_cast; ring
  | one => exact congrFun (e 0) one
  | d1 μ => exact congrFun (e 0) (d1 μ)
  | gg p => exact congrFun (e 0) (gg p)
  | dd p =>
    by_cases hp : p.1.1 = p.1.2
    · have e' : ct_V w Γ V K 0 (dd p) = ct_V w Γ V K 0 (dd ⟨(0, 0), le_rfl⟩) := by
        refine (congrFun (e 0) _).trans (Eq.trans ?_ (congrFun (e 0) _).symm)
        simp only [hp, ite_true]
      simp only [crit_V, ct_crd, hp, ite_true]
      rw [e', ed, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; push_cast; ring
    · refine (congrFun (e 0) _).trans ?_
      simp only [crit_V, hp, ite_false]

/-- **`crit_own`**: the Lipschitz bounds of the step with the pair's own `γ`. -/
theorem crO_own : crit_own := by
  obtain ⟨h1f, h1g, h2a, h2e, h2g, h3g, h4a, h4b, h6g, h7a, h7b, h7i, h7j, h8b, h8l, hT_adm, hT_bdD, hT_contr, hT_bg⟩ := crO_specs
  have A := st_comp_a h4a h7j
  have B := crO_step h1f h1g h2a h2e h2g h3g h4a h4b h6g h7a h7b h7i h8b h8l hT_bdD hT_contr
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, a1, A⟩ := A P Nc k₀
  obtain ⟨κs', b1, B⟩ := B P Nc k₀
  refine ⟨min κs κs', lt_min a1 b1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, A⟩ := A κ (hκ'.trans (min_le_left _ _))
  obtain ⟨Ls', B⟩ := B κ (hκ'.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρs, a2, A⟩ := A L ((le_max_left _ _).trans hL) l₀ Cp 1
  obtain ⟨ρs', b2, B⟩ := B L ((le_max_right _ _).trans hL) l₀ Cp 1
  refine ⟨min (min ρs ρs') (1 / 2), lt_min (lt_min a2 b2) (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨D, hD, es, a3, A⟩ := A ρ (hρ'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨es', b3, B⟩ := B ρ (hρ'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨64 * D, by linarith, fun CL CR Cc _ hR _ Mc _ => ?_⟩
  have R0 : 0 < CR := by linarith
  set e := min (min es es') 1 with he
  obtain ⟨gs, a4, A⟩ := A e ((min_le_left _ _).trans (min_le_left _ _)) CR 1
  obtain ⟨C, hC, gs', b4, B⟩ := B e ((min_le_left _ _).trans (min_le_right _ _)) CR 1
  refine ⟨C, min (min gs gs') 1, by linarith, lt_min (lt_min a4 b4) one_pos, ?_⟩
  intro N j σ m2 hsc g gp hg hgs hgp hgp' w Γ ad kp vp nv
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, e, CR, 1, g, gp, σ, 0, m2, cov_Tj L σ (j + 1)⟩
  have hE : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num),
    lt_min (lt_min a3 b3) one_pos, min_le_right _ _, R0, le_rfl, hg, hgs.trans (min_le_right _ _), hgp, hgp'.trans (by linarith)⟩
  have F := A E ⟨hE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have G := B E ⟨hE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have bg : ∀ V K, ad V K → st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ (crit_V V) K (crit_gam w Γ (crit_V V) K) := fun V K h =>
    (crit_Ad.mono h hg.le (by linarith : 4 * CR ≤ 8 * CR)).1
  refine ⟨fun V h => ?_, fun V K h => crO_crd (hT_bg E hE _ _ _ (bg V K h)) h.1.dom.real h.2, fun V K V' K' h h' => G _ _ _ _ _ _ (bg V K h) (bg V' K' h')⟩
  have H := stH_nK_a hE (F _ _ _ _ _ (crO_Dat hE (bg V 0 h) (bg V 0 h)))
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  show D * ((1 + 1) ^ 3 * g ^ 3 + (st_nK E.q 1 E.g (0 : E.Act)).toReal) ≤ CR * gp ^ 3
  rw [stH_nK_zero, ENNReal.toReal_zero, add_zero]
  have hp0 : 0 < gp := by linarith
  have h2 : g ^ 3 ≤ 8 * gp ^ 3 := by
    calc g ^ 3 ≤ (2 * gp) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  calc D * ((1 + 1) ^ 3 * g ^ 3) = 8 * D * g ^ 3 := by ring
    _ ≤ 8 * D * (8 * gp ^ 3) := by gcongr
    _ = 64 * D * gp ^ 3 := by ring
    _ ≤ _ := by gcongr
end Rg
