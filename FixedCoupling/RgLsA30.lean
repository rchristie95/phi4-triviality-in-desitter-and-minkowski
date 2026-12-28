import FixedCoupling.RgLsA29
import FixedCoupling.RgLsA23
import FixedCoupling.RgLsA25
import FixedCoupling.RgLnG12
import FixedCoupling.RgStA4
/-!
Package S4b (first half), part 30: the polynomials `QW Y`, `Q3 Y`: degree, parity, locality, sums (fields `poly`, `dep`, `sumW`, `sumQ`).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
/-- An order of the blocks (any). -/
noncomputable instance lsA_lo (L N j : ℕ) [NeZero L] : LinearOrder (st_Blk L N j) :=
  letI o := LinearOrder.lift' (Fintype.equivFin (st_Blk L N j)) (Fintype.equivFin (st_Blk L N j)).injective
  { o with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b => by
      rw [o.compare_eq_compareOfLessAndEq]; unfold compareOfLessAndEq; congr }
section mo
variable {α X Ω : Type*} [LinearOrder α] [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma lsA_mb_pol {μ : X → Finset α → ℕ → ℝ} {d : ℕ} {Y : Finset α} (h : ∀ V ⊆ Y, ∀ n, mom_pol (d * n + 1) fun x => μ x V n) (n : ℕ) : mom_pol (d * n + 1) fun x => lsA_mb (μ x) Y n := by
  unfold lsA_mb
  refine lsA_pol_sum _ fun V hV => lsA_pol_cm ?_ _
  have := lsA_pol_cm (lsA_pol_cum (h V (mem_powerset.1 hV)) n) (n ! : ℝ)⁻¹
  simpa only [div_eq_inv_mul] using this
lemma lsA_cum_congr {μ ν : ℕ → ℝ} (h : ∀ n, μ n = ν n) (n : ℕ) : sh_cum μ n = sh_cum ν n := by rw [funext h]
lemma lsA_mb_congr {μ ν : Finset α → ℕ → ℝ} {Y : Finset α} (h : ∀ V ⊆ Y, ∀ n, μ V n = ν V n) (n : ℕ) : lsA_mb μ Y n = lsA_mb ν Y n := by
  unfold lsA_mb
  exact sum_congr rfl fun V hV => by rw [lsA_cum_congr (h V (mem_powerset.1 hV))]
end mo

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J}
/-- `EV + ` its real part, `(-V + v)` summed over `T`. -/
noncomputable def lsA_e1 (E : fl_Par) (m : ℕ) (V : E.Pot) (T : Finset (E.Blk (E.J + m))) (χ : E.Fld) : ℝ := ∑ a ∈ T, (st_E (sh_Γ E m) (st_VX V (st_bl a)) χ).re
noncomputable def lsA_f1 (E : fl_Par) (m : ℕ) (V : E.Pot) (c c' : ℝ) (T : Finset (E.Blk (E.J + m))) (ψ : E.Fld) : ℝ :=
  ∑ a ∈ T, (c * (st_VX V (st_bl a) ψ).re + c' * ∑ b ∈ lsA_pre (lsA_up m) {a}, (st_WB (E.w E.J) V b ψ).re)

lemma lsA_mo_gen (c c' : ℝ) (χ : E.Fld) (T : Finset (E.Blk (E.J + m))) (n : ℕ) {X : E.Blk (E.J + m) → E.Fld → E.Fld → ℂ}
    (h : ∀ a ζ, (X a χ ζ).re = -c * (st_E (sh_Γ E m) (st_VX V (st_bl a)) χ).re + (c * (st_VX V (st_bl a) (χ + ζ)).re + c' * ∑ b ∈ lsA_pre (lsA_up m) {a}, (st_WB (E.w E.J) V b (χ + ζ)).re)) :
    lsA_mo (mom_ga (sh_Γ E m)) X χ T n = ∫ ζ, (-c * lsA_e1 E m V T χ + lsA_f1 E m V c c' T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) := by
  unfold lsA_mo
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [h, sum_add_distrib, lsA_e1, lsA_f1, mul_sum]
lemma lsA_mo_A (χ : E.Fld) (T : Finset (E.Blk (E.J + m))) (n : ℕ) :
    lsA_mo (mom_ga (sh_Γ E m)) (lsA_Af E m V) χ T n = ∫ ζ, (-(-1) * lsA_e1 E m V T χ + lsA_f1 E m V (-1) 0 T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) :=
  lsA_mo_gen _ _ χ T n fun a ζ => by simp only [lsA_Af, Complex.sub_re]; ring
lemma lsA_mo_v (χ : E.Fld) (T : Finset (E.Blk (E.J + m))) (n : ℕ) :
    lsA_mo (mom_ga (sh_Γ E m)) (lsA_vf E m V) χ T n = ∫ ζ, (-0 * lsA_e1 E m V T χ + lsA_f1 E m V 0 1 T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) :=
  lsA_mo_gen _ _ χ T n fun a ζ => by simp only [lsA_vf, Complex.re_sum]; ring
lemma lsA_mo_Av (χ : E.Fld) (T : Finset (E.Blk (E.J + m))) (n : ℕ) :
    lsA_mo (mom_ga (sh_Γ E m)) (fun a χ ζ => lsA_Af E m V a χ ζ + lsA_vf E m V a χ ζ) χ T n = ∫ ζ, (-(-1) * lsA_e1 E m V T χ + lsA_f1 E m V (-1) 1 T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) :=
  lsA_mo_gen _ _ χ T n fun a ζ => by simp only [lsA_Af, lsA_vf, Complex.re_sum, Complex.sub_re, Complex.add_re]; ring

variable (H : lsA_Pr E m V K)
include H
lemma lsA_e1_pol (T : Finset (E.Blk (E.J + m))) (c : ℝ) : mom_pol (6 + 1) fun χ => -c * lsA_e1 E m V T χ :=
  lsA_pol_cm (lsA_pol_sum _ fun a _ => lsA_pol_re (stA_pol_mono (by norm_num) (stA_E_pol H.psd (by norm_num) (stA_VX_pol V (st_bl a))))) _
lemma lsA_f1_pol (T : Finset (E.Blk (E.J + m))) (c c' : ℝ) : mom_pol (6 + 1) (lsA_f1 E m V c c' T) := by
  unfold lsA_f1
  refine lsA_pol_sum _ fun a _ => ?_
  have h1 := lsA_pol_cm (lsA_pol_re (stA_pol_mono (by norm_num : 5 ≤ 6 + 1) (stA_VX_pol V (st_bl a)))) c
  have h2 := lsA_pol_cm (lsA_pol_sum (lsA_pre (lsA_up m) {a}) fun b _ => lsA_pol_re (H.WP b)) c'
  exact stA_pol_add h1 h2
lemma lsA_mo_pol (c c' : ℝ) (T : Finset (E.Blk (E.J + m))) (n : ℕ) : mom_pol (6 * n + 1) fun χ => ∫ ζ, (-c * lsA_e1 E m V T χ + lsA_f1 E m V c c' T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) :=
  lsA_pol_mom H.psd (lsA_e1_pol H T c) (lsA_f1_pol H T c c') n
theorem lsA_Q_pol (Y : Finset (E.Blk (E.J + m))) : mom_pol 67 (lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y) ∧ mom_pol 67 (lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y) ∧
    mom_pol 67 (lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y) := by
  refine ⟨stA_pol_mono (by norm_num) (lsA_mb_pol (d := 6) (fun T _ n => ?_) 1), stA_pol_mono (by norm_num) (lsA_mb_pol (d := 6) (fun T _ n => ?_) 2), ?_⟩
  · simp only [lsA_mo_v]; exact lsA_mo_pol H _ _ T n
  · simp only [lsA_mo_A]; exact lsA_mo_pol H _ _ T n
  · unfold lsA_QT
    refine lsA_pol_sum _ fun n hn => stA_pol_mono (by have := (mem_Icc.1 hn).2; omega) (lsA_mb_pol (d := 6) (fun T _ n => ?_) n)
    simp only [lsA_mo_Av]; exact lsA_mo_pol H _ _ T n

lemma lsA_e1_even (T : Finset (E.Blk (E.J + m))) (χ : E.Fld) : lsA_e1 E m V T (-χ) = lsA_e1 E m V T χ := by
  unfold lsA_e1
  refine sum_congr rfl fun a _ => congrArg Complex.re ?_
  have hv : ∀ ψ : E.Fld, st_VX V (st_bl a) (-ψ) = st_VX V (st_bl a) ψ := fun ψ => by
    simp only [st_VX, Finset.sum_apply]; exact sum_congr rfl fun x _ => (stA_Vx_reg V x).even ψ
  unfold st_E
  have := stE_inv_neg H.psd fun ζ => st_VX V (st_bl a) (-χ + ζ)
  refine this.symm.trans (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  change st_VX V (st_bl a) (-χ + -WithLp.ofLp ζ) = _
  rw [← neg_add, hv]
theorem lsA_Q_even (hW : ∀ (b : E.Blk E.J) ψ, st_WB (E.w E.J) V b (-ψ) = st_WB (E.w E.J) V b ψ) (Y : Finset (E.Blk (E.J + m))) (χ : E.Fld) :
    lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y (-χ) = lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y χ ∧ lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y (-χ) = lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y χ ∧
    lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y (-χ) = lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y χ := by
  have key : ∀ (c c' : ℝ) (T : Finset (E.Blk (E.J + m))) (n : ℕ), ∫ ζ, (-c * lsA_e1 E m V T (-χ) + lsA_f1 E m V c c' T (-χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) =
      ∫ ζ, (-c * lsA_e1 E m V T χ + lsA_f1 E m V c c' T (χ + ζ)) ^ n ∂(mom_ga (sh_Γ E m)) := fun c c' T n =>
    lsA_mom_even H.psd (e := fun χ => -c * lsA_e1 E m V T χ) (fun x => by rw [lsA_e1_even H]) (fun x => by
      unfold lsA_f1
      refine sum_congr rfl fun a _ => ?_
      have hv : st_VX V (st_bl a) (-x) = st_VX V (st_bl a) x := by
        simp only [st_VX, Finset.sum_apply]; exact sum_congr rfl fun y _ => (stA_Vx_reg V y).even x
      simp only [hv, hW]) (lsA_f1_pol H T c c').1.continuous n χ
  refine ⟨lsA_mb_congr (fun T _ n => ?_) 1, lsA_mb_congr (fun T _ n => ?_) 2, sum_congr rfl fun k _ => lsA_mb_congr (fun T _ n => ?_) k⟩
  · rw [lsA_mo_v, lsA_mo_v]; exact key _ _ T n
  · rw [lsA_mo_A, lsA_mo_A]; exact key _ _ T n
  · rw [lsA_mo_Av, lsA_mo_Av]; exact key _ _ T n

theorem lsA_Q_dep (Y : Finset (E.Blk (E.J + m))) : norm_Dep (lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y) (lsA_YU Y) ∧ norm_Dep (lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y) (lsA_YU Y) ∧
    norm_Dep (lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y) (lsA_YU Y) := by
  refine ⟨fun χ χ' h => ?_, fun χ χ' h => ?_, fun χ χ' h => ?_⟩
  · exact lsA_mb_congr (fun T hT n => integral_congr_ae (ae_of_all _ fun ζ => congrArg (· ^ n) (sum_congr rfl fun a ha => by
      rw [lsA_v_dep H a (fun x hx => h x ⟨a, hT ha, hx⟩) fun _ _ => rfl]))) 1
  · exact lsA_mb_congr (fun T hT n => integral_congr_ae (ae_of_all _ fun ζ => congrArg (· ^ n) (sum_congr rfl fun a ha => by
      rw [lsA_A_dep H a (fun x hx => h x ⟨a, hT ha, hx⟩) fun _ _ => rfl]))) 2
  · exact sum_congr rfl fun k _ => lsA_mb_congr (fun T hT n => integral_congr_ae (ae_of_all _ fun ζ => congrArg (· ^ n) (sum_congr rfl fun a ha => by
      dsimp only
      rw [lsA_v_dep H a (fun x hx => h x ⟨a, hT ha, hx⟩) fun _ _ => rfl, lsA_A_dep H a (fun x hx => h x ⟨a, hT ha, hx⟩) fun _ _ => rfl]))) k
lemma lsA_YU_sub (Y : Finset (E.Blk (E.J + m))) : lsA_YU Y ⊆ norm_nbU (st_nb 1) Y := fun _ ⟨a, ha, hx⟩ => ⟨a, ha, lsA_Y_sub H a hx⟩
end Rg
