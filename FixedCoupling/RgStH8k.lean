import FixedCoupling.RgStH8j
import FixedCoupling.RgStG4
import FixedCoupling.RgStG3b
/-!
# Package 8, file 8k: one term of Map 3 with a small polymer `W = Y` and no `δI`, with constants independent of `L` (`stH_one_Y`)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
theorem stH_nb_step {L N j : ℕ} [NeZero L] (hj : j + 1 ≤ N) {k m : ℕ} (hL : m + k ≤ k * L) {b b' : st_Blk L N j} (h1 : b' ∈ bnd_box m b) : (st_nb k b' : Set (norm_Site 4 (L ^ N))) ⊆ st_nb k (st_up b) :=
  fun _ hx => stF_nb_up hj hL b (stF_nb_box (Nat.le_of_succ_le hj) h1 hx)
theorem stH_sq_nb' {L N j : ℕ} [NeZero L] (hj : j + 1 ≤ N) (hL : 15 + 15 ≤ 15 * L) {Y : Finset (st_Blk L N j)} (hY : Conn (st_G L N j) Y) (hc : Y.card - 1 ≤ 15) {b : st_Blk L N j}
    (hb : b ∈ Y) : (st_sq Y : Set (norm_Site 4 (L ^ N))) ⊆ st_nb 15 (st_up b) := by
  rintro x ⟨b', hb', hx⟩
  exact stH_nb_step hj hL (bnd_box_mono hc b (bnd_conn_box (bnd_step_torus _) hY hb hb')) hx
theorem stH_sq_nb (hE : E.Ok) {Y : Finset E.Bk} (hY : Conn E.G Y) (hc : Y.card ≤ 16) {b : E.Bk} (hb : b ∈ Y) : (st_sq Y : Set E.Site) ⊆ st_nb 15 (st_up b) :=
  stH_sq_nb' (stG_hj hE) (by have := hE.sc.hL; omega) hY (by omega) hb
theorem stH_R_Sup (_ : E.Ok) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (Y : Finset E.Bk) (φ ζ : E.Fld) : ENNReal.ofReal (E.R true q Y (φ + ζ)) ≤ E.Sup q r Y φ ζ := by
  unfold st_Env.Sup
  refine le_iSup_of_le (fun _ => (1 : unitInterval)) (ENNReal.ofReal_le_ofReal ?_)
  have e : E.R true q Y (φ + ζ) = ∏ b ∈ Y, E.R true q {b} (φ + ζ) := by simp only [st_Env.R, ite_true]; exact stG_RcG_prod _ _ _ _ _
  rw [e]
  refine prod_le_prod₀ (fun b _ => (stG_R_pos E true q {b} _).le) fun b _ => ?_
  have h0 := (stG_R_pos E true q {b} (φ + ζ)).le
  have h1 := stE_nz_nn E E.j b ζ
  have h2 := stE_nz_nn E (E.j + 1) b ζ
  simp only [Set.Icc.coe_one, one_smul]
  have a1 : 1 ≤ Real.exp (q * E.nz E.j b ζ ^ 2) := Real.one_le_exp (by positivity)
  have a2 : 1 ≤ (1 + E.nz E.j b ζ) ^ r := Real.one_le_rpow (by linarith) hr
  have a3 : 1 ≤ (1 + E.nz (E.j + 1) b ζ) ^ r := Real.one_le_rpow (by linarith) hr
  calc E.R true q {b} (φ + ζ) = E.R true q {b} (φ + ζ) * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr
/-- What depends on the field only. -/
noncomputable def stH_U (E : st_Env) (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : ℝ := (1 + E.php s (st_sq Y) φ) ^ 50 * if s then E.R true 4 Y φ else 1
theorem stH_U_nn (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : 0 ≤ stH_U E s Y φ := by
  have : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
  have := (stG_R_pos E true 4 Y φ).le
  unfold stH_U; split_ifs <;> positivity
/-- The regulator at `φ + ζ`. -/
theorem stH_shift (hE : E.Ok) (hs : E.q.κ * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1) (hh : E.Hp false ≤ E.Hp true) (s : Bool) (Y : Finset E.Bk) (φ ζ : E.Fld) (h0 : s = false → φ = 0) :
    (1 + E.php s (st_sq Y) (φ + ζ)) ^ 50 * E.R s 2 Y (φ + ζ) ≤ stH_U E s Y φ * ((1 + E.php false (st_sq Y) ζ) ^ 50 * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b ζ ^ 2)) := by
  have n1 : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
  have n2 : 0 ≤ E.php s (st_sq Y) ζ := apply_nonneg _ _
  have n3 : 0 ≤ E.php s (st_sq Y) (φ + ζ) := apply_nonneg _ _
  have n4 : 0 ≤ E.php false (st_sq Y) ζ := apply_nonneg _ _
  have a1 : E.php s (st_sq Y) (φ + ζ) ≤ E.php s (st_sq Y) φ + E.php s (st_sq Y) ζ := map_add_le_add _ _ _
  have a2 : E.php s (st_sq Y) ζ ≤ E.php false (st_sq Y) ζ := by
    cases s
    · exact le_rfl
    · have hp := (st_H_pos hE false).2; have hq := (st_H_pos hE true).2
      have := norm_PhiY_le (d := 4) (M := E.L ^ E.N) (R := ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0)) (R' := ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0)) hq.ne' hp.ne' le_rfl E.q.P (st_sq Y) ζ
      rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at this
      refine this.trans (mul_le_of_le_one_left n4 ?_)
      exact_mod_cast (div_le_one hq).2 hh
  have a3 : (1 + E.php s (st_sq Y) (φ + ζ)) ^ 50 ≤ (1 + E.php s (st_sq Y) φ) ^ 50 * (1 + E.php false (st_sq Y) ζ) ^ 50 := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by linarith) ?_ _
    nlinarith
  have R0 := (stG_R_pos E s 2 Y (φ + ζ)).le
  have a4 : E.R s 2 Y (φ + ζ) ≤ (if s then E.R true 4 Y φ else 1) * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b ζ ^ 2) := by
    cases s
    · rw [h0 rfl, zero_add]
      simp only [st_Env.R, Bool.false_eq_true, ite_false, one_mul]
      rw [stE_RG, ← mul_sum]
      refine Real.exp_le_exp.2 ?_
      change 2 * ∑ b ∈ Y, E.nz E.j b ζ ^ 2 ≤ _
      have : 0 ≤ ∑ b ∈ Y, E.nz E.j b ζ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · simp only [ite_true]
      have := (stH_R_Sup hE (q := 2) (r := 0) (by norm_num) le_rfl Y φ ζ).trans (stE_Sup_le hE hs 0 (by norm_num) Y φ ζ)
      have p4 := (stG_R_pos E true (2 * 2) Y φ).le
      rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg p4 (stE_W_nn _ _ _ _ _))] at this
      refine this.trans (le_of_eq ?_)
      rw [show (2 * 2 : ℝ) = 4 by norm_num, show (4 + 1 : ℝ) = 5 by norm_num, stE_W, mul_sum, Real.exp_sum]
      simp
  have i0 : 0 ≤ if s then E.R true 4 Y φ else 1 := by have := (stG_R_pos E true 4 Y φ).le; split_ifs <;> positivity
  calc _ ≤ ((1 + E.php s (st_sq Y) φ) ^ 50 * (1 + E.php false (st_sq Y) ζ) ^ 50) * ((if s then E.R true 4 Y φ else 1) * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b ζ ^ 2)) := by gcongr
    _ = _ := by unfold stH_U; ring
/-- The bound of the activity at `Y` that comes from 8e, 8f. -/
def stH_FY (E : st_Env) (M : Bool → ℝ) (Y : Finset E.Bk) (F : E.Fn) : Prop := ContDiff ℝ ∞ F ∧ (∀ s, 0 ≤ M s) ∧
  (∀ s ψ, E.Tp s F ψ ≤ ENNReal.ofReal (M s * ((1 + E.php s (st_sq Y) ψ) ^ 50 * E.R s 2 Y ψ))) ∧ ∃ c, 0 ≤ c ∧ ∀ ψ, E.T' true F ψ ≤ ENNReal.ofReal (c * E.R true 1 Y ψ)
theorem stH_intY (hE : E.Ok) (hs : E.q.κ * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1) (hh : E.Hp false ≤ E.Hp true) {C : ℝ} {Y : Finset E.Bk}
    (h5c : ∀ (Y : Finset E.Bk) (M : E.Fld → ℝ) (H : E.Fld → E.Fld → ℂ), Continuous M → (∀ φ, 0 ≤ M φ) → ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => H p.1 p.2) →
      (∀ φ ζ, E.T' true (fun ψ => H ψ ζ) φ ≤ ENNReal.ofReal (M φ) * E.Sup 1 0 Y φ ζ) →
      (∀ φ, Integrable (fun ζ => H φ (WithLp.ofLp ζ)) (st_P E.Γ)) ∧ ContDiff ℝ ∞ (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) ∧
      ∀ (s : Bool) (φ : E.Fld), E.T' s (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ∫⁻ ζ, E.T' s (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ) ∧
        E.Tp s (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ∫⁻ ζ, E.Tp s (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ))
    (hN : ∫⁻ ζ, ENNReal.ofReal ((1 + E.php false (st_sq Y) (WithLp.ofLp ζ)) ^ 50 * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2)) ∂(st_P E.Γ) ≤ ENNReal.ofReal C)
    {M : Bool → ℝ} {F : E.Fn} (hF : stH_FY E M Y F) :
    ContDiff ℝ ∞ (fun φ => ∫ ζ, F (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)) ∧ ∀ s φ, (s = false → φ = 0) →
      E.Tp s (fun φ => ∫ ζ, F (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ENNReal.ofReal (M s * stH_U E s Y φ) * ENNReal.ofReal C := by
  obtain ⟨sF, M0, hF, c, c0, hc⟩ := hF
  obtain ⟨-, a2, a3⟩ := h5c Y (fun _ => c) (fun φ ζ => F (φ + ζ)) continuous_const (fun _ => c0) (sF.comp (contDiff_fst.add contDiff_snd)) fun φ ζ => by
    have e : E.T' true (fun ψ => F (ψ + ζ)) φ = E.T' true F (φ + ζ) := stG_T_shift _ F ζ φ
    rw [e]
    refine (hc _).trans ?_
    rw [ENNReal.ofReal_mul c0]
    exact mul_le_mul_right (stH_R_Sup hE zero_le_one le_rfl Y φ ζ) _
  refine ⟨a2, fun s φ h0 => (a3 s φ).2.trans ?_⟩
  have U0 := stH_U_nn s Y φ
  have m0 := M0 s
  refine le_trans (lintegral_mono fun ζ => ?_) ((lintegral_const_mul' (ENNReal.ofReal (M s * stH_U E s Y φ)) (fun ζ : EuclideanSpace ℝ E.Site => ENNReal.ofReal ((1 + E.php false (st_sq Y) (WithLp.ofLp ζ)) ^ 50 * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2)))
    ENNReal.ofReal_ne_top).trans_le (mul_le_mul_right hN _))
  have e : E.Tp s (fun ψ => F (ψ + WithLp.ofLp ζ)) φ = E.Tp s F (φ + WithLp.ofLp ζ) := stG_T_shift _ F _ φ
  change E.Tp s (fun ψ => F (ψ + WithLp.ofLp ζ)) φ ≤ _
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  refine (hF s _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (stH_shift hE hs hh s Y φ _ h0) m0
end Rg
