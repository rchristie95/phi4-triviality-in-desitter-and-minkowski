import RealTime.ScaleAll
import RealTime.ScaleZeta
import FixedCoupling.RgValDef
import FixedCoupling.RgBxF0

/-!
# No exceptional scales, from the value of `r` in the renormalisation group analysis

`no_exceptional_of`: `Rg.sh_MainClaimV` (proved in `FixedCoupling/RgVal1.lean`) implies `NoExceptionalScales`.
Only its last part is used: at `M² = 2` the variance of the average over the sphere tends to `r 𝗏/2` along every sequence of spacings.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat
open DSTriviality.GS (nphi nphi_law lieb_phi)
open FlatTriviality

/-- The profile of the critical two-point function, with the constant `r` of the renormalisation group. -/
theorem prof_rg {l b r : ℝ} (l0 : 0 < l) (r0 : 0 < r) (hc : Critical (phiSpin (l / 4) b) 1)
    (H : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, Rg.bx_IsSt l b (a n) 0 (σ n)) → Rg.bx_Case1 r 2 fun n => Rg.bx_latSys (a n) (σ n)) :
    Jc (nphi (l / 4) (2 * b)) = 1 ∧ r ≤ 1 ∧ Prof (GJ (nphi (l / 4) (2 * b)) 1) r := by
  have hl : 0 < l / 4 := by positivity
  have hJ : Jc (nphi (l / 4) (2 * b)) = 1 := by
    have := (crit_Jc hl b 1).1 hc
    exact_mod_cast this.symm
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l / 4) (mu := 2 * b) (J := 1) (t := 0) (a := 1) hl le_rfl
  have C3 := mono_crit (nphi_law (mu := 2 * b) hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  have s0 : 0 < r * Rg.bx_vv / 2 := by have := Rg.bx_vv_pos; positivity
  obtain ⟨Z, P, JZ, e⟩ := id_Z hl (2 * b) s0 fun a a0 ha => by
    have h := (H a a0 ha (fun _ => μ) fun n => (phi_stateK hl fun x y => by have h := siteK_cp 1 0 (a n) x y; rw [NNReal.coe_one] at h; exact h).2 (ph_state (a n) hμ)).1
    refine h.congr' ?_
    rw [hJ] at C3 ⊢
    filter_upwards [ha.eventually_le_const one_pos] with n a1
    have k := S4.phi_var hl (2 * b) C3 (a0 n) a1 hμ (h := 1) (M := 1) fun x => by simp
    have k2 := S4.phi_S hl (2 * b) (a0 n) a1 le_rfl (ph_state (a n) hμ)
    rw [← Phi4.S_eq (a0 n) a1 le_rfl (ph_state (a n) hμ), k, S4.sq_unit, NNReal.coe_one, mul_one, one_mul] at k2
    rw [k2, ← integral_const_mul]
    unfold Rg.bx_Sys.S Rg.bx_latSys
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    ring
  rw [green_area, Rg.bx_area] at e
  have v0 := Rg.bx_vv_pos
  have rZ : Z = r := by
    have : Z * Rg.bx_vv = r * Rg.bx_vv := by linarith
    exact mul_right_cancel₀ v0.ne' this
  subst rZ
  rw [hJ] at P JZ
  exact ⟨hJ, by simpa using JZ, P⟩

theorem no_exceptional_of (H : Rg.sh_MainClaimV) : NoExceptionalScales := by
  obtain ⟨ls, ls0, Cr, H⟩ := H
  refine ⟨ls / 4, by positivity, 4 * Cr, fun l l0 hl => ?_⟩
  have e : l = 4 * l / 4 := by ring
  obtain ⟨un, H⟩ := H (4 * l) (by positivity) (by linarith)
  rw [← e] at un
  refine ⟨un, fun b hb => ?_⟩
  obtain ⟨r, r0, r1, -, h⟩ := H b (by rw [← e]; exact hb)
  obtain ⟨hJ, rle, P⟩ := prof_rg (l := 4 * l) (by positivity) r0 (by rw [← e]; exact hb) h
  rw [← e] at hJ P
  refine ⟨r, r0, ?_, rle, all_scales l0 hJ P (zeta_all l0 hJ r0 P.dec)⟩
  have := (abs_le.1 r1).1
  linarith

end RealTime.Scale
