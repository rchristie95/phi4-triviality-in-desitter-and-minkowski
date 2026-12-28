import FixedCoupling.RgLsA15
import FixedCoupling.RgLsA3
import FixedCoupling.RgLsA18
import FixedCoupling.RgLsA16
import FixedCoupling.RgShDef3
import FixedCoupling.RgStRep
import FixedCoupling.RgStF4
import FixedCoupling.RgStD3
/-!
Package S4b (first half), part 24: the functions of one big block: `A_□`, `v_□ = ∑_{b ∈ □} W_b(χ+ζ)`, `d_□`, and their qualitative properties.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section pre
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma lsA_pol_fin {p : Seminorm ℝ X} (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) {K : ℕ} {F : X → ℂ} (hF : mom_pol K F) (χ : X) : norm_T p F χ ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hC
  have hb : ∀ n, norm_A p F n χ ≠ ⊤ := fun n => by
    unfold norm_A norm_D
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero)) ?_
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖iteratedFDeriv ℝ n F χ‖ * |C| ^ n)) (iSup_le fun f => iSup_le fun hf => ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    refine (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_).trans (by simp : ∏ _i : Fin n, |C| ≤ |C| ^ n)
    calc ‖f i‖ ≤ C * p (f i) := hC _
      _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) (hf i) (apply_nonneg _ _) (abs_nonneg _)
      _ = _ := mul_one _
  have hz : ∀ n, n ∉ range K → norm_A p F n χ = 0 := fun n hn => by
    have h0 : iteratedFDeriv ℝ n F χ = 0 := norm_deriv_zero hF.2 _ (by simpa using hn) χ
    simp [norm_A, norm_D, h0]
  rw [norm_T, tsum_eq_sum hz]
  exact ENNReal.sum_ne_top.2 fun n _ => hb n
end pre

section ga
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma lsA_ga_pow (S : Matrix V V ℝ) {p : Seminorm ℝ (V → ℝ)} (hp : Continuous p) (q : ℕ) : Integrable (fun ζ => p ζ ^ q) (mom_ga S) := by
  obtain ⟨C, hC, h⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  have hG : IsGaussian (mom_ga S) := by
    rw [mom_ga_eq]
    exact isGaussian_map (EuclideanSpace.equiv V ℝ).toContinuousLinearMap
  have h1 := (IsGaussian.memLp_id (mom_ga S) q (by simp)).integrable_norm_pow'
  refine (h1.const_mul (C ^ q)).mono' (hp.pow q).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (apply_nonneg p ζ) q), ← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg p ζ) (h ζ) q
end ga

lemma lsA_Phi_cont {d M : ℕ} [NeZero M] (h R : ℝ≥0) (P : ℕ) : Continuous (norm_Phi h R P : Seminorm ℝ (norm_Site d M → ℝ)) :=
  continuousOn_univ.1 ((norm_Phi h R P : Seminorm ℝ (norm_Site d M → ℝ)).convexOn.continuousOn isOpen_univ)

variable (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J)
/-- `A_□(χ,ζ) = E V(□; χ+·) - V(□; χ+ζ)`. -/
noncomputable def lsA_Af (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : ℂ := st_E (sh_Γ E m) (st_VX V (st_bl a)) χ - st_VX V (st_bl a) (χ + ζ)
/-- `v_□(χ,ζ) = ∑_{b ⊂ □} W_b(χ+ζ)`. -/
noncomputable def lsA_vf (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : ℂ := ∑ b ∈ lsA_pre (lsA_up m) {a}, st_WB (E.w E.J) V b (χ + ζ)
/-- `d_□(χ) = e^{E V(□; χ+·)}`. -/
noncomputable def lsA_df (a : E.Blk (E.J + m)) (χ : E.Fld) : ℂ := Complex.exp (st_E (sh_Γ E m) (st_VX V (st_bl a)) χ)
/-- `x_□`. -/
noncomputable def lsA_xf (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : ℂ :=
  Complex.exp (lsA_Af E m V a χ ζ) * ∏ b ∈ lsA_pre (lsA_up m) {a}, (1 + st_WB (E.w E.J) V b (χ + ζ)) - 1
/-- The sites on which the functions of `□` depend. -/
def lsA_Yf (a : E.Blk (E.J + m)) : Set E.Site := {x | ∃ b : E.Blk E.J, lsA_up m b = a ∧ x ∈ st_nb 17 b}

/-- The qualitative hypotheses. -/
structure lsA_Pr : Prop where
  hJ : 1 ≤ E.J
  hJm : E.J + m + 2 ≤ E.N
  hL : 34 ≤ E.L
  hm : 72 ≤ E.L ^ m
  psd : (sh_Γ E m).PosSemidef
  rng : ∀ x y : E.Site, (E.L : ℝ) ^ (E.J + m) / 2 ≤ cov_len (y - x) → sh_Γ E m x y = 0
  VR : st_q_V V
  WP : ∀ b : E.Blk E.J, mom_pol 7 (st_WB (E.w E.J) V b)
  Wd : ∀ b : E.Blk E.J, norm_Dep (st_WB (E.w E.J) V b) (st_nb 17 b)
  Kad : st_Adm K
  KR : ∀ X φ, (K X φ).im = 0

variable {E m V K} (H : lsA_Pr E m V K)

lemma lsA_ga_E (Γ : st_Cov E.L E.N) (F : st_Fn E.L E.N) (hF : Continuous F) (χ : E.Fld) : st_E Γ F χ = ∫ ζ, F (χ + ζ) ∂(mom_ga Γ) := by
  have hF' : Continuous fun ζ : E.Fld => F (χ + ζ) := hF.comp (continuous_const.add continuous_id)
  rw [mom_ga_eq, integral_map (by fun_prop) hF'.aestronglyMeasurable]; rfl

lemma lsA_Vb_dep (b : E.Blk E.J) : norm_Dep (st_Vb V b) (st_nb 17 b) := fun φ ψ e => by
  simp only [st_Vb, st_VX, Finset.sum_apply]
  refine sum_congr rfl fun x hx => (stA_Vx_reg V x).dep φ ψ fun y hy => e y ?_
  obtain ⟨n, hn, h⟩ := lsA_mem_nb.1 (stA_near_nb (h := 1) (P := 2) one_ne_zero le_rfl hx hy)
  refine lsA_mem_nb.2 ⟨n, fun i => ?_, h⟩
  have := hn i
  push_cast at this ⊢
  have h0 : (0:ℤ) ≤ (E.L:ℤ) ^ E.J := by positivity
  constructor <;> nlinarith [this.1, this.2]

include H
lemma lsA_Pr.hj : E.J + m ≤ E.N := by have := H.hJm; omega
lemma lsA_VXb (a : E.Blk (E.J + m)) (φ : E.Fld) : st_VX V (st_bl a) φ = ∑ b ∈ lsA_pre (lsA_up m) {a}, st_Vb V b φ := by
  simp only [st_Vb, st_VX, Finset.sum_apply]
  exact lsA_bl_up H.hj a fun x => st_Vx V x φ

/-- `d_□ ∏_{b ⊂ □} I_b(χ+ζ) = 1 + x_□`. -/
lemma lsA_hx (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : lsA_df E m V a χ * ∏ b ∈ lsA_pre (lsA_up m) {a}, st_I (E.w E.J) V b (χ + ζ) = 1 + lsA_xf E m V a χ ζ := by
  simp only [st_I, prod_mul_distrib]
  rw [← Complex.exp_sum, sum_neg_distrib, ← lsA_VXb H, lsA_df, ← mul_assoc, ← Complex.exp_add, lsA_xf, lsA_Af, sub_eq_add_neg]; ring

lemma lsA_VX_shift_tame {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (a : E.Blk (E.J + m)) : lsA_Tame p (mom_ga (sh_Γ E m)) fun χ ζ => st_VX V (st_bl a) (χ + ζ) :=
  lsA_Tame.shift hp (lsA_ga_pow _ hp) (stA_VX_pol V (st_bl a)) (lsA_pol_fin hC (stA_VX_pol V (st_bl a)) 0)
lemma lsA_v_tame {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (a : E.Blk (E.J + m)) : lsA_Tame p (mom_ga (sh_Γ E m)) (lsA_vf E m V a) :=
  lsA_Tame.sum _ fun b _ => lsA_Tame.shift hp (lsA_ga_pow _ hp) (H.WP b) (lsA_pol_fin hC (H.WP b) 0)
lemma lsA_EV_eq (a : E.Blk (E.J + m)) : st_E (sh_Γ E m) (st_VX V (st_bl a)) = fun χ => ∫ ζ, st_VX V (st_bl a) (χ + ζ) ∂(mom_ga (sh_Γ E m)) :=
  funext fun χ => lsA_ga_E _ _ (stA_VX_pol V (st_bl a)).1.continuous χ
lemma lsA_EV_det {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (a : E.Blk (E.J + m)) :
    ContDiff ℝ ∞ (st_E (sh_Γ E m) (st_VX V (st_bl a))) ∧ ∃ B : E.Fld → ℝ, Continuous B ∧ (∀ x, 0 ≤ B x) ∧ ∀ x, norm_T p (st_E (sh_Γ E m) (st_VX V (st_bl a))) x ≤ ENNReal.ofReal (B x) := by
  have h := lsA_VX_shift_tame (V := V) H hp hC a
  obtain ⟨-, h2, h3⟩ := h.ex hp hC
  obtain ⟨B, W, hB, B0, hW, b⟩ := h.bd
  rw [lsA_EV_eq H]
  refine ⟨h2, fun x => B x * ∫ ζ, W ζ ∂(mom_ga (sh_Γ E m)), hB.mul continuous_const, fun x => mul_nonneg (B0 x) (integral_nonneg hW.nn), fun x => (h3 x).trans ((lintegral_mono fun o => b o x).trans (le_of_eq ?_))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.int1.const_mul _) (ae_of_all _ fun o => mul_nonneg (B0 x) (hW.nn o)), integral_const_mul]
lemma lsA_A_tame {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (a : E.Blk (E.J + m)) : lsA_Tame p (mom_ga (sh_Γ E m)) (lsA_Af E m V a) := by
  obtain ⟨h1, B, hB, B0, b⟩ := lsA_EV_det (V := V) H hp hC a
  have := (lsA_Tame.det (μ := mom_ga (sh_Γ E m)) h1 hB B0 b).add ((lsA_VX_shift_tame (V := V) H hp hC a).cmul (-1))
  have e : lsA_Af E m V a = fun χ ζ => st_E (sh_Γ E m) (st_VX V (st_bl a)) χ + -1 * st_VX V (st_bl a) (χ + ζ) := by funext χ ζ; rw [lsA_Af]; ring
  rw [e]; exact this

lemma lsA_A_im (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : (lsA_Af E m V a χ ζ).im = 0 := by
  rw [← st_q_im]
  exact sub_mem (st_q_E _ (st_q_VX H.VR _) χ) (st_q_VX H.VR _ _)
lemma lsA_v_im (a : E.Blk (E.J + m)) (χ ζ : E.Fld) : (lsA_vf E m V a χ ζ).im = 0 := by
  rw [← st_q_im]
  exact sum_mem fun b _ => st_q_WB H.VR b _

lemma lsA_A_mean (a : E.Blk (E.J + m)) (χ : E.Fld) : ∫ ζ, (lsA_Af E m V a χ ζ).re ∂(mom_ga (sh_Γ E m)) = 0 := by
  have h1 : Integrable (fun ζ => st_VX V (st_bl a) (χ + ζ)) (mom_ga (sh_Γ E m)) := by
    have := mom_pol_int (S := sh_Γ E m) (stA_VX_pol V (st_bl a)) χ 1
    simpa only [one_smul] using this
  have h2 : ∫ ζ, lsA_Af E m V a χ ζ ∂(mom_ga (sh_Γ E m)) = 0 := by
    simp only [lsA_Af]
    rw [integral_sub (integrable_const _) h1, lsA_EV_eq H]; simp
  have h4 : Integrable (lsA_Af E m V a χ) (mom_ga (sh_Γ E m)) := (integrable_const _).sub h1
  have h3 : ∫ ζ, (lsA_Af E m V a χ ζ).re ∂(mom_ga (sh_Γ E m)) = (∫ ζ, lsA_Af E m V a χ ζ ∂(mom_ga (sh_Γ E m))).re := integral_re h4
  rw [h3, h2]; rfl
end Rg
