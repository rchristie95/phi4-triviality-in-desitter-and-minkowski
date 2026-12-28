import FixedCoupling.RgFlC16
/-! # Packages F3, F4, part 17: `fl_FlowThm` -/
open Finset MeasureTheory
open scoped NNReal
namespace Rg
/-- **prop:flow** (packages F3, F4). -/
theorem flC_FlowThm : fl_FlowThm := by
  unfold fl_FlowThm fl_Pre2
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, h1, EV⟩ := flC_2i P Nc k₀
  obtain ⟨L0, hL0⟩ := exists_nat_ge (3906250 : ℝ)
  refine ⟨κs, h1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, EV⟩ := EV κ hκ'
  refine ⟨max Ls L0, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρs, h2, EV⟩ := EV L ((le_max_left _ _).trans hL) l₀ Cp
  refine ⟨min ρs (1 / 2), lt_min h2 (by norm_num), fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ c2 _ Mc ST => ?_⟩⟩
  have L1 : (3906250 : ℝ) ≤ L := hL0.trans (Nat.cast_le.2 ((le_max_right _ _).trans hL))
  have Q : flC_Q Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp := ⟨hP, hNc, hk, hk1, hκ, hl₀, hCp, hρ, hρ'.trans (min_le_right _ _)⟩
  have a1 : 4 * 25 ^ 9 ≤ (L : ℝ) ^ 2 := (by norm_num : (4 * 25 ^ 9 : ℝ) ≤ 3906250 ^ 2).trans (pow_le_pow_left₀ (by norm_num) L1 2)
  intro Cb Cω B' hCb hCω hB'
  exact flC_core Q a1 (by linarith) (by linarith) (EV ρ (hρ'.trans (min_le_left _ _))) ST Cb Cω B' hCb hCω hB'
end Rg
