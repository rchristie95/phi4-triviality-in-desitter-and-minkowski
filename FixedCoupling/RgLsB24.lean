import FixedCoupling.RgLsB23
/-!
Package S4b (second half), part 24: **`lsB_main : lsB_StepThm → sh_LastThm`**.
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg

set_option maxHeartbeats 1000000 in
theorem lsB_main (h : lsB_StepThm) : sh_LastThm := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := h P hP Nc hNc k₀ hk hk1
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ hκ'
  refine ⟨max La 2, fun L _ hL l₀ hl₀ => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Ca, a2, S⟩ := S L ((le_max_left _ _).trans hL) l₀ hl₀
  refine ⟨Ca, a2, fun Cp hCp => ?_⟩
  obtain ⟨ρa, a3, S⟩ := S Cp hCp
  refine ⟨ρa, a3, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ra, a4, S⟩ := S ρ hρ hρ'
  refine ⟨ra, a4, fun CL CR Cc c1 c2 c3 Mc hOK hP4 => ?_⟩
  obtain ⟨δs, δ0, S⟩ := S CL CR Cc c1 c2 c3 Mc hOK hP4
  refine ⟨δs, δ0, fun δ hδ hδ' Cb Cω B' B C k M hCb hCω hB' hB hC k0 k1 M1 => ?_⟩
  obtain ⟨C1, gs, C10, gs0, S⟩ := S δ hδ hδ' Cb Cω B' B C k M hCb hCω hB' hB hC k0 k1 M1
  have hNc5 : 5 ≤ Nc := by omega
  have hNc2 : 2 ≤ Nc := by omega
  have hNc11 : 11 ≤ 2 * Nc := by omega
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hl1 : 1 ≤ l₀ := by
    have : (1 : ℝ) ≤ l₀ := (one_le_pow₀ L1).trans hl₀
    exact_mod_cast this
  obtain ⟨Cg, hCg, hGd⟩ := lsB_gd hNc11 L
  obtain ⟨Ad, Ad0, hAd⟩ := lsB_diag hNc11 L
  obtain ⟨Ac, Ac0, hAc⟩ := lsB_c1 hNc5 L (Cb := Cb) (by linarith)
  obtain ⟨AJ, AJ0, hJ⟩ := lsB_FJ_ex P hL2
  obtain ⟨A2, A20, h2⟩ := lsB_F2_ex P
  have lL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg L1
  set A0 := Ad + Ac with hA0
  have A00 : 0 ≤ A0 := by positivity
  set Ce := 2 * C + A0 + 12 * C * A0 with hCe
  set Kc := 1 + 2 * Ce + 3 * (1 + 2 * C) * Ce + (1 + 2 * C) + Ce * B' with hKc
  set AQ := (4 + 6 * (Fintype.card (sY_Idx 4 × Fin 4) : ℝ) + 4 * (Fintype.card (sY_Idx 4 × Fin 4) : ℝ) ^ 2) *
      (5000 * Real.exp (|(5:ℝ)| / 100) * (96 * (9 * (L : ℝ) ^ 4 * (Kc * (Cω * 6 ^ 4)) ^ 2) * ((2 + Real.log L) * Cg) ^ 3)) with hAQ
  have Ce0 : 0 ≤ Ce := by rw [hCe]; positivity
  have AQ0 : 0 ≤ AQ := by rw [hAQ]; positivity
  refine ⟨1 + C1 + Ce + AQ + C1 * (L : ℝ) ^ 4 * AJ + C1 * (L : ℝ) ^ 4 * AJ + A2 * C1, min gs (Real.exp (-1)), 6, by positivity, lt_min gs0 (Real.exp_pos _), ?_⟩
  intro N J m σ aD a hJ1 hN E E' hOk ha1 ha2 s g G p t ω Vb0 Vb V Kb K hg HL hs hq1 hq2 O
  obtain ⟨QW, Q3, EY, H⟩ := S N J m σ aD a hJ1 hN hOk ha1 ha2 s g G p t ω Vb0 Vb V Kb K (hg.trans (min_le_left _ _)) HL hs hq1 hq2 O
  have hg' := hg.trans (min_le_right _ _)
  have s0 := hOk.sc 0 (Nat.zero_le _)
  have R : lsB_Rg L N J m σ aD a := ⟨s0.hL, hJ1, hN, s0.hσ, s0.hσ1, s0.hD, s0.ha, s0.ha1⟩
  have eΓ : sh_Γ E m = lsA_Gam Nc L N J m σ aD a := lsA_cov hNc2 R.σ0.le aD a
  have hpsd : (sh_Γ E m).PosSemidef := by
    exact lsA_psd (P := P) (N := N) (J := J) (m := m) hNc2 fun j hj => hOk.sc j (show j ≤ N - 2 from by omega)
  obtain ⟨g1, hu, hlog, hC3⟩ := lsB_small (J := J) L1 O.g0 hg' k0 k1 M1 hq2
  have Gd := hGd N J m σ aD a R (sh_u M g) (2 + Real.log L) hu (by linarith) hlog
  rw [← eΓ] at Gd
  have hd := hAd N J m σ aD a R
  have hc := hAc N J m σ aD a R ha1
  have L0 : (0 : ℝ) < L := by linarith
  have hM3 : 3 ≤ L ^ N := by
    have h1 : 81 ≤ L := s0.hL
    have h2 : L ^ 1 ≤ L ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h2
    exact le_trans (by omega) h2
  exact lsB_sys (E := E) (m := m) (A0 := A0) (Cg := (2 + Real.log L) * Cg) (AJ := AJ) (A2 := A2) (C1 := C1) (Cω := Cω) (k := k) (Ce := Ce) (Kc := Kc) (AQ := AQ)
    (γ := lsA_Gam Nc L N J m σ aD a 0 0) hM3 (show J + m ≤ N by omega) (show 2 ≤ P by omega) hl1 hpsd (fun x y => by rw [eΓ]; exact lsB_G_symm _ _ _ _ _ _ _ _ x y)
    (fun x => by rw [eΓ]; exact hd.1 x) (hd.2.trans (by gcongr; linarith)) (hc.trans (by change _ ≤ A0 / ((L : ℝ) ^ (J + m)) ^ 2; gcongr; linarith)) A00
    (one_le_mul_of_one_le_of_one_le (by linarith) hCg) Gd hJ AJ0 h2 A20 hg' k0 k1 M1 hq2 hC.le (by linarith) hCω HL hs O C10 H rfl rfl rfl rfl
end Rg
