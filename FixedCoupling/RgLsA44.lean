import FixedCoupling.RgLsA42
/-!
Package S4b (first half), part 44: the qualitative hypotheses `lsA_Pr`, the covariance and the moments, from the conditions of the scales.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ}
/-- The conditions on the scales. -/
def lsA_Sc (E : fl_Par) : Prop := ∀ j < E.N - 1, mom_Scale E.q.P E.L E.N j j E.σ E.aD E.a (cov_Tj E.L E.σ (j + 1)) 1

lemma lsA_Γ_eq (h : lsA_Sc E) (hNc : 2 ≤ E.Nc) (hJm : E.J + m + 2 ≤ E.N) : sh_Γ E m = lsA_Gam E.Nc E.L E.N E.J m E.σ E.aD E.a :=
  lsA_cov hNc (h E.J (by omega)).σ0.le E.aD E.a

lemma lsA_rng (h : lsA_Sc E) (hNc : 2 ≤ E.Nc) (hJ : 1 ≤ E.J) (hJm : E.J + m + 2 ≤ E.N) (x y : E.Site) (hd : (E.L : ℝ) ^ (E.J + m) / 2 ≤ cov_len (y - x)) : sh_Γ E m x y = 0 := by
  have s := h E.J (by omega)
  have L0 : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  rw [lsA_Γ_eq h hNc hJm]
  have hT : 0 ≤ cov_Tj E.L E.σ E.J := mom_Tj_nonneg L0.le s.σ0.le _
  have := ln_cov_zero (h := st_cuth E.Nc) (f := cov_f0 E.Nc) (E.L ^ E.N) E.aD E.a hT [] [] x y (T2 := cov_Tj E.L E.σ (E.J + m)) (by
    refine le_trans ?_ hd
    rw [cov_Tj, ite_eq_right (by omega)]
    have h1 := s.hσ1
    have h2 : (0:ℝ) < (E.L:ℝ) ^ (E.J + m) := by positivity
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    nlinarith)
  simpa [mom_DD, mom_D, lsA_Gam] using this

/-- The regularity of `W`. -/
theorem lsA_Wreg (h : lsA_Sc E) (hP : 3 ≤ E.q.P) (hNc : 2 * E.q.P + 15 ≤ 2 * E.Nc) (k0 : 0 < E.q.k₀) (k1 : E.q.k₀ ≤ 1) (κ0 : 0 < E.q.κ) (l0 : (E.L : ℝ) ^ (2 * E.q.P + 9) ≤ E.q.l₀) (ρ0 : 0 < E.q.ρ) (ρ1 : E.q.ρ < 1)
    (hJ : E.J < E.N - 1) (V : E.Pot) (b : E.Blk E.J) : mom_pol 7 (st_WB (E.w E.J) V b) ∧ st_Reg (st_WB (E.w E.J) V b) (st_nb 15 b) := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  let E' : st_Env := ⟨E.Nc, E.L, E.N, E.J, inferInstance, E.q, 1, 1, 1, 1, 1, 1, 1, E.σ, E.aD, E.a, cov_Tj E.L E.σ (E.J + 1)⟩
  have hE : E'.Ok := ⟨hP, hNc, k0, k1, κ0, h E.J hJ, l0, le_rfl, le_rfl, ρ0, ρ1, one_pos, le_rfl, one_pos, le_rfl, one_pos, le_rfl, by show (1:ℝ) / 2 ≤ 1; norm_num, by show (1:ℝ) ≤ 2 * 1; norm_num⟩
  exact ⟨stG_wpol h2e hE V b, stH_Wsum_reg h2e hE V V b⟩

theorem lsA_mkPr (h : lsA_Sc E) (hP : 3 ≤ E.q.P) (hNc : 2 * E.q.P + 15 ≤ 2 * E.Nc) (k0 : 0 < E.q.k₀) (k1 : E.q.k₀ ≤ 1) (κ0 : 0 < E.q.κ) (l0 : (E.L : ℝ) ^ (2 * E.q.P + 9) ≤ E.q.l₀) (ρ0 : 0 < E.q.ρ) (ρ1 : E.q.ρ < 1)
    (hJ : 1 ≤ E.J) (hJm : E.J + m + 2 ≤ E.N) (hm : 72 ≤ E.L ^ m) {V : E.Pot} {K : E.Act E.J} (hV : ∀ x S, (V x S).im = 0) (hK : st_Adm K) (hKR : ∀ X φ, (K X φ).im = 0) : lsA_Pr E m V K where
  hJ := hJ
  hJm := hJm
  hL := by have := (h E.J (by omega)).hL; omega
  hm := hm
  psd := lsA_psd (J := E.J) (m := m) (by omega) fun j hj => h j (by omega)
  rng := fun x y => lsA_rng h (by omega) hJ hJm x y
  VR := fun x S => st_q_im.2 (hV x S)
  WP := fun b => (lsA_Wreg h hP hNc k0 k1 κ0 l0 ρ0 ρ1 (by omega) V b).1
  Wd := fun b φ ψ e => (lsA_Wreg h hP hNc k0 k1 κ0 l0 ρ0 ρ1 (by omega) V b).2.dep φ ψ fun x hx => e x (stD_nb_mono b (by norm_num) hx)
  Kad := hK
  KR := hKR

lemma lsA_w_psd (h : lsA_Sc E) (hNc : 2 ≤ E.Nc) (hJ : E.J < E.N) : (E.w E.J).PosSemidef := by
  show (∑ i ∈ range E.J, E.Γ i).PosSemidef
  refine Matrix.posSemidef_sum _ fun i hi => (h i ?_).psd (cov_cut_f0 hNc) hNc (cov_f0_zero E.Nc)
  have := mem_range.1 hi; omega
end Rg
