import RealTime.SoftPa
import FixedCoupling.RgCrDef2
/-!
# The product of the `m_l` along the backgrounds
-/
open Finset MeasureTheory
namespace RealTime.Soft.P
open Rg

/-- **The product beyond the scale `i`**, uniformly in the size of the torus. -/
theorem P_tail : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ Cb : ℝ, 1 ≤ Cb → ∃ C gs : ℝ, 0 < C ∧ 0 < gs ∧ ∀ (N : ℕ) (σ aD a : ℝ), 2 ≤ N →
    let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
    E'.Ok → a * (L : ℝ) ^ (2 * N) ≤ Cb → ∀ (g : ℕ → ℝ) (Vb : ℕ → E'.Pot) (Kb : ∀ j, E'.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E' CR Cb g Vb Kb γ →
      ∀ i j, i ≤ j → j ≤ N - 2 → |E'.p γ Vb Kb j / (g j / g 0) ^ (1 / 3 : ℝ) - E'.p γ Vb Kb i / (g i / g 0) ^ (1 / 3 : ℝ)| ≤ C * eta (g i) ∧
        1 / 5 ≤ E'.p γ Vb Kb j / (g j / g 0) ^ (1 / 3 : ℝ) ∧ E'.p γ Vb Kb j / (g j / g 0) ^ (1 / 3 : ℝ) ≤ 3 := by
  refine fl_mono flP_pack ?_
  intro Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H Cb hCb
  obtain ⟨⟨hNc, hl⟩, gs, C, hgs, hC, hP⟩ := H
  by_cases hL : 81 ≤ L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun N σ aD a hN Ok _ => absurd (Ok.sc 0 (Nat.zero_le _)).hL hL⟩
  obtain ⟨A, hA, hup⟩ := flP_up hNc hL
  obtain ⟨c, hc, hlow⟩ := flP_low (by omega : 2 ≤ Nc) hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (162 * Cb) (by linarith : (1:ℝ) < L)
  set C0 := L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) + 6 * A + C + C ^ 3 + Cb + c⁻¹ with hC0
  have ci : 0 < c⁻¹ := inv_pos.2 hc
  have x1 : 0 ≤ L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) := by positivity
  have x2 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  obtain ⟨gt, C1, hgt, S⟩ := flP_tail (L := (L:ℝ)) (C0 := C0) (by linarith) (by linarith) n0
  refine ⟨max C1 1, min gt (min gs 1), by positivity, lt_min hgt (lt_min hgs one_pos), ?_⟩
  intro N σ aD a hN E' Ok hab g Vb Kb γ hg hb i j hij hj
  have T := flP_toSeq hNc hl hC hA hc hCb hup hlow hn0.le hC0.ge hN (min_le_right gs 1) Ok hab (hg.trans (min_le_right _ _)) hb
    (fun N j σ aD a T h g gp h1 h2 => hP N j σ aD a T h g gp h1 (h2.trans (min_le_left _ _)))
  have r := S T (hg.trans (min_le_left _ _)) i j hij hj
  have e0 : 0 ≤ eta (g i) := (hb.g0 i (hij.trans hj)).le.trans (eta_ge (hb.g0 i (hij.trans hj)))
  exact ⟨r.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) e0), r.2⟩
end RealTime.Soft.P
