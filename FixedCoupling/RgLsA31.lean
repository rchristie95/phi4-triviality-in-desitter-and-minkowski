import FixedCoupling.RgLsA30
import FixedCoupling.RgLsA26
import FixedCoupling.RgStE6
/-!
Package S4b (first half), part 31: the sums of `QW`, `Q3` (fields `sumW`, `sumQ`), and the hypotheses `lsA_Hyp` of the gas theorem.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} (H : lsA_Pr E m V K)
include H
lemma lsA_VX_univ (φ : E.Fld) : ∑ a : E.Blk (E.J + m), (st_VX V (st_bl a) φ).re = (st_VX V univ φ).re := by
  have h := stE_sites (L := E.L) (N := E.N) H.hj (univ : Finset (E.Blk (E.J + m))) fun x => (st_Vx V x φ).re
  rw [st_sites_univ] at h
  simp only [st_VX, Finset.sum_apply, Complex.re_sum]
  exact h.symm
lemma lsA_EV_univ (χ : E.Fld) : ∑ a : E.Blk (E.J + m), (st_E (sh_Γ E m) (st_VX V (st_bl a)) χ).re = (st_E (sh_Γ E m) (st_VX V univ) χ).re := by
  have i1 : ∀ s, Integrable (fun ζ => st_VX V s (χ + ζ)) (mom_ga (sh_Γ E m)) := fun s => by
    simpa only [one_smul] using mom_pol_int (S := sh_Γ E m) (stA_VX_pol V s) χ 1
  have e : ∀ s, (st_E (sh_Γ E m) (st_VX V s) χ).re = ∫ ζ, (st_VX V s (χ + ζ)).re ∂(mom_ga (sh_Γ E m)) := fun s => by
    rw [lsA_ga_E _ _ (stA_VX_pol V s).1.continuous]; exact (integral_re (i1 s)).symm
  have i1' : ∀ s, Integrable (fun ζ => (st_VX V s (χ + ζ)).re) (mom_ga (sh_Γ E m)) := fun s => (i1 s).re
  simp only [e]
  rw [← integral_finsetSum _ fun a _ => i1' _]
  exact integral_congr_ae (ae_of_all _ fun ζ => lsA_VX_univ H _)
omit H in
lemma lsA_pre_sum (f : E.Blk E.J → ℝ) : ∑ a : E.Blk (E.J + m), ∑ b ∈ lsA_pre (lsA_up m) {a}, f b = ∑ b, f b := by
  have : ∀ a : E.Blk (E.J + m), lsA_pre (lsA_up (L := E.L) (N := E.N) (J := E.J) m) {a} = univ.filter fun b => lsA_up m b = a := fun a => by ext b; simp [lsA_mem_pre]
  simp only [this]
  exact sum_fiberwise _ _ _

/-- The sum of `-V + v` over all big blocks. -/
lemma lsA_f1_univ (c c' : ℝ) (φ : E.Fld) : lsA_f1 E m V c c' univ φ = c * (st_VX V univ φ).re + c' * (sh_WS E V φ).re := by
  unfold lsA_f1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, lsA_VX_univ H, lsA_pre_sum fun b => (st_WB (E.w E.J) V b φ).re]
  simp [sh_WS]
lemma lsA_e1_univ (χ : E.Fld) : lsA_e1 E m V univ χ = (st_E (sh_Γ E m) (st_VX V univ) χ).re := lsA_EV_univ H χ

lemma lsA_WS_pol : mom_pol 7 (sh_WS E V) := stA_pol_sum _ fun b _ => H.WP b

/-- `∑ QW = E ∑ W`. -/
theorem lsA_sumW (χ : E.Fld) : ∑ Y : Finset (E.Blk (E.J + m)), lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y χ = (st_E (sh_Γ E m) (sh_WS E V) χ).re := by
  simp only [lsA_QV]
  rw [lsA_mb_sum, sh_cum_one, lsA_mo_v, lsA_ga_E _ _ (lsA_WS_pol H).1.continuous]
  have i1 : Integrable (fun ζ => sh_WS E V (χ + ζ)) (mom_ga (sh_Γ E m)) := by
    simpa only [one_smul] using mom_pol_int (S := sh_Γ E m) (lsA_WS_pol H) χ 1
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, lsA_f1_univ H]
  have k : ∫ ζ, (sh_WS E V (χ + ζ)).re ∂(mom_ga (sh_Γ E m)) = (∫ ζ, sh_WS E V (χ + ζ) ∂(mom_ga (sh_Γ E m))).re := integral_re i1
  rw [← k]
  exact integral_congr_ae (ae_of_all _ fun ζ => by simp)

omit H in
lemma lsA_mom_E (f : E.Fld → ℝ) (hf : Continuous f) : ∫ ζ, f (WithLp.ofLp ζ) ∂(st_P (sh_Γ E m)) = ∫ ζ, f ζ ∂(mom_ga (sh_Γ E m)) := by
  rw [mom_ga_eq, integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma lsA_mo_univ (χ : E.Fld) (n : ℕ) : lsA_mo (mom_ga (sh_Γ E m)) (fun a χ ζ => lsA_Af E m V a χ ζ + lsA_vf E m V a χ ζ) χ univ n = sh_mom E m V χ n := by
  have c1 : Continuous fun ζ : E.Fld => sh_AA E m V χ ζ ^ n := by
    have a1 : Continuous fun ζ : E.Fld => st_VX V univ (χ + ζ) := (stA_VX_pol V univ).1.continuous.comp (continuous_const.add continuous_id)
    have a2 : Continuous fun ζ : E.Fld => sh_WS E V (χ + ζ) := (lsA_WS_pol H).1.continuous.comp (continuous_const.add continuous_id)
    unfold sh_AA
    exact ((((Complex.continuous_re.comp a1).sub continuous_const).neg).add (Complex.continuous_re.comp a2)).pow n
  rw [lsA_mo_Av, sh_mom, lsA_mom_E (fun ζ => sh_AA E m V χ ζ ^ n) c1]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [lsA_f1_univ H, lsA_e1_univ H, sh_AA]
  congr 1; ring

theorem lsA_sumT (χ : E.Fld) : ∑ Y : Finset (E.Blk (E.J + m)), lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y χ = ∑ i ∈ Icc 1 11, sh_cum (sh_mom E m V χ) i / i.factorial := by
  simp only [lsA_QT]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [lsA_mb_sum, lsA_cum_congr (lsA_mo_univ H χ)]

/-- `∑ QA = Q2`. -/
theorem lsA_sumA (χ : E.Fld) : ∑ Y : Finset (E.Blk (E.J + m)), lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y χ = sh_Q2 E m V χ := by
  simp only [lsA_QA]
  have pV := stA_VX_pol V (univ : Finset E.Site)
  have rV : ∀ φ : E.Fld, st_VX V univ φ = ((st_VX V univ φ).re : ℂ) := fun φ => Complex.ext rfl (by simpa using st_q_im.1 (st_q_VX H.VR univ φ))
  obtain ⟨-, i1⟩ := lsA_pol_E H.psd (lsA_pol_re pV)
  obtain ⟨-, i2⟩ := lsA_pol_E H.psd (lsA_pol_pow (d := 4) (lsA_pol_re pV) 2)
  have e1 : st_E (sh_Γ E m) (st_VX V univ) χ = ((∫ ζ, (st_VX V univ (χ + ζ)).re ∂(mom_ga (sh_Γ E m)) : ℝ) : ℂ) := by
    rw [lsA_ga_E _ _ pV.1.continuous, ← integral_complex_ofReal]; exact integral_congr_ae (ae_of_all _ fun ζ => rV _)
  have e2 : st_E (sh_Γ E m) (st_VX V univ * st_VX V univ) χ = ((∫ ζ, (st_VX V univ (χ + ζ)).re ^ 2 ∂(mom_ga (sh_Γ E m)) : ℝ) : ℂ) := by
    rw [lsA_ga_E _ _ (pV.1.continuous.mul pV.1.continuous), ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [Pi.mul_apply]
    rw [rV (χ + ζ)]; push_cast; simp only [Complex.ofReal_re]; ring
  set M := ∫ ζ, (st_VX V univ (χ + ζ)).re ∂(mom_ga (sh_Γ E m)) with hM
  rw [lsA_mb_sum, sh_cum_two, lsA_mo_A, lsA_mo_A, sh_Q2, st_Cv]
  simp only [Pi.sub_apply, Pi.mul_apply, e1, e2, lsA_f1_univ H, lsA_e1_univ H, pow_one, Complex.ofReal_re]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  have q1 : ∫ ζ, (- -1 * M + (-1 * (st_VX V univ (χ + ζ)).re + 0 * (sh_WS E V (χ + ζ)).re)) ∂(mom_ga (sh_Γ E m)) = 0 := by
    have : ∀ ζ, - -1 * M + (-1 * (st_VX V univ (χ + ζ)).re + 0 * (sh_WS E V (χ + ζ)).re) = M - (st_VX V univ (χ + ζ)).re := fun ζ => by ring
    simp only [this]
    rw [integral_sub (integrable_const _) (i1 χ)]; simp [hM]
  have q2 : ∫ ζ, (- -1 * M + (-1 * (st_VX V univ (χ + ζ)).re + 0 * (sh_WS E V (χ + ζ)).re)) ^ 2 ∂(mom_ga (sh_Γ E m)) = ∫ ζ, (st_VX V univ (χ + ζ)).re ^ 2 ∂(mom_ga (sh_Γ E m)) - M * M := by
    have : ∀ ζ, (- -1 * M + (-1 * (st_VX V univ (χ + ζ)).re + 0 * (sh_WS E V (χ + ζ)).re)) ^ 2 = ((st_VX V univ (χ + ζ)).re ^ 2 - 2 * M * (st_VX V univ (χ + ζ)).re) + M ^ 2 := fun ζ => by ring
    simp only [this]
    have j2 : Integrable (fun ζ => (st_VX V univ (χ + ζ)).re ^ 2) (mom_ga (sh_Γ E m)) := i2 χ
    have j1 : Integrable (fun ζ => 2 * M * (st_VX V univ (χ + ζ)).re) (mom_ga (sh_Γ E m)) := (i1 χ).const_mul _
    have j3 : Integrable (fun ζ => (st_VX V univ (χ + ζ)).re ^ 2 - 2 * M * (st_VX V univ (χ + ζ)).re) (mom_ga (sh_Γ E m)) := j2.sub j1
    rw [integral_add j3 (integrable_const _), integral_sub j2 j1, integral_const_mul, ← hM]; simp; ring
  rw [q1, q2]; norm_num [Nat.factorial]

/-- The hypotheses of the gas theorem. -/
theorem lsA_hyp {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) : lsA_Hyp (st_G E.L E.N (E.J + m)) p (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) where
  hG b V f A x hA hx hx' hf := ln_sum_geo _ b V hA hx hx' hf
  hdeg b := ln_deg80 _ b
  hp := hp
  hC := hC
  hA a := lsA_A_tame H hp hC a
  hv a := lsA_v_tame H hp hC a
  iA a χ ζ := lsA_A_im H a χ ζ
  iv a χ ζ := lsA_v_im H a χ ζ
  mean a χ := lsA_A_mean H a χ
  hmul t t' χ A B h := lsA_P_mul H t t' χ A B h
end Rg
