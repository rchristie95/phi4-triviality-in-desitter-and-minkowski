import FixedCoupling.RgStG7
import FixedCoupling.RgStF4
/-!
# Package 7: 7d. The exact identities (one) and (two)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

section ident
variable {E : st_Env}

/-- `E₊θV̂(b) = U(b) + P(b)`. -/
theorem stG_E_Vb (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld) :
    ∫ ζ, st_Vb A b (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) = st_Vb (E.fU A) b φ + st_Vb (st_PP E.w E.Γ A) b φ := by
  have h := congrFun (stB_E_VX h1a h1c h1d h1f hE A (st_bl b)) φ
  have e : st_EV E.Γ A = (1 : ℂ) • E.fU A + (1 : ℂ) • st_PP E.w E.Γ A := by rw [one_smul, one_smul, fU]; abel
  have := stG_Vb_lin 1 1 (E.fU A) (st_PP E.w E.Γ A) b φ
  rw [← e, one_mul, one_mul] at this
  rw [← this]; exact h

theorem stG_pol_Vb (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : mom_pol 5 (st_Vb A b) := stB_VX_pol h1a hE A (st_bl b)

theorem stG_d_int (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld) : Integrable (fun ζ => stG_d E A b (WithLp.ofLp ζ) φ) (st_P E.Γ) :=
  (stF_pol_int E.Γ (stG_pol_Vb h1a hE A b) φ).sub (integrable_const _)
theorem stG_Ed (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld) :
    ∫ ζ, stG_d E A b (WithLp.ofLp ζ) φ ∂(st_P E.Γ) = st_Vb (st_PP E.w E.Γ A) b φ := by
  unfold stG_d
  rw [integral_sub (stF_pol_int E.Γ (stG_pol_Vb h1a hE A b) φ) (integrable_const _), stG_E_Vb h1a h1c h1d h1f hE]
  simp

theorem stG_dd_int (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (b b' : E.Bk) (φ : E.Fld) :
    Integrable (fun ζ => stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b' (WithLp.ofLp ζ) φ) (st_P E.Γ) := by
  have e : (fun ζ => stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b' (WithLp.ofLp ζ) φ) = fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) =>
      st_Vb A b (φ + WithLp.ofLp ζ) * st_Vb A b' (φ + WithLp.ofLp ζ) - st_Vb (E.fU A) b' φ * st_Vb A b (φ + WithLp.ofLp ζ) - st_Vb (E.fU A) b φ * stG_d E A b' (WithLp.ofLp ζ) φ := by
    funext ζ; unfold stG_d; ring
  rw [e]
  exact ((stF_pol_mul_int E.Γ (stG_pol_Vb h1a hE A b) (stG_pol_Vb h1a hE A b') φ).sub ((stF_pol_int E.Γ (stG_pol_Vb h1a hE A b) φ).const_mul _)).sub ((stG_d_int h1a hE A b' φ).const_mul _)

/-- `E₊[δV(b) δV(b')] = Cov + P(b)P(b')`. -/
theorem stG_Edd (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A : E.Pot) (b b' : E.Bk) (φ : E.Fld) :
    ∫ ζ, stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b' (WithLp.ofLp ζ) φ ∂(st_P E.Γ) =
      st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) φ + st_Vb (st_PP E.w E.Γ A) b φ * st_Vb (st_PP E.w E.Γ A) b' φ := by
  have e : (fun ζ => stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b' (WithLp.ofLp ζ) φ) = fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) =>
      st_Vb A b (φ + WithLp.ofLp ζ) * st_Vb A b' (φ + WithLp.ofLp ζ) - st_Vb (E.fU A) b' φ * st_Vb A b (φ + WithLp.ofLp ζ) - st_Vb (E.fU A) b φ * stG_d E A b' (WithLp.ofLp ζ) φ := by
    funext ζ; unfold stG_d; ring
  have i1 := stF_pol_mul_int E.Γ (stG_pol_Vb h1a hE A b) (stG_pol_Vb h1a hE A b') φ
  have i2 := (stF_pol_int E.Γ (stG_pol_Vb h1a hE A b) φ).const_mul (st_Vb (E.fU A) b' φ)
  have i3 := (stG_d_int h1a hE A b' φ).const_mul (st_Vb (E.fU A) b φ)
  have i12 : Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) => st_Vb A b (φ + WithLp.ofLp ζ) * st_Vb A b' (φ + WithLp.ofLp ζ) - st_Vb (E.fU A) b' φ * st_Vb A b (φ + WithLp.ofLp ζ)) (st_P E.Γ) := i1.sub i2
  rw [e, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, stG_Ed h1a h1c h1d h1f hE, stG_E_Vb h1a h1c h1d h1f hE]
  have ec : st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) φ = ∫ ζ, st_Vb A b (φ + WithLp.ofLp ζ) * st_Vb A b' (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) -
      (∫ ζ, st_Vb A b (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)) * ∫ ζ, st_Vb A b' (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) := rfl
  rw [ec, stG_E_Vb h1a h1c h1d h1f hE, stG_E_Vb h1a h1c h1d h1f hE]
  ring

theorem stG_wpol (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) : mom_pol 7 (st_WB E.w A b) := stA_pol_sum _ fun x _ => (h2e E hE A A x).1

/-- (pert), summed over the sites of `b`. -/
theorem stG_pert (h1a : Spec1a) (h1i : Spec1i) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld) :
    ∫ ζ, st_WB E.w A b (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) + 1 / 2 * st_Cv E.Γ (st_Vb A b) (st_VX A univ) φ - st_Vb (st_PP E.w E.Γ A) b φ =
      st_WB (E.w + E.Γ) (st_EV E.Γ A) b φ := by
  obtain ⟨hΓ, hw, iΓ, iw, RΓ, -⟩ := st_2a E hE
  have e1 : ∫ ζ, st_WB E.w A b (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) = ∑ x ∈ st_bl b, st_E E.Γ (st_Wb E.w A A x) φ := by
    simp only [st_WB, st_W, Finset.sum_apply]
    rw [integral_finsetSum _ fun x _ => stF_pol_int E.Γ (h2e E hE A A x).1 φ]; rfl
  have e2 : st_Cv E.Γ (st_Vb A b) (st_VX A univ) φ = ∑ x ∈ st_bl b, st_Cv E.Γ (st_Vx A x) (st_VX A univ) φ := by
    have : st_Vb A b = ∑ x ∈ st_bl b, st_Vx A x := rfl
    rw [this, stF_Cv_sum_left E.Γ _ (stB_VX_pol h1a hE A univ) _ fun x => (h1a E hE A x).1, Finset.sum_apply]
  have e3 : st_Vb (st_PP E.w E.Γ A) b φ = ∑ x ∈ st_bl b, st_Vx (st_PP E.w E.Γ A) x φ := by simp only [st_Vb, st_VX, Finset.sum_apply]
  rw [e1, e2, e3, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [st_WB, st_W, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  have := congrFun (h1i E hE E.w E.Γ hw hΓ iw iΓ A A x) φ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

theorem stG_Cv_split (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (S T : Finset E.Site) (h : Disjoint S T) :
    st_Cv E.Γ (st_Vb A b) (st_VX A (S ∪ T)) = st_Cv E.Γ (st_Vb A b) (st_VX A S) + st_Cv E.Γ (st_Vb A b) (st_VX A T) := by
  have p := fun T => stF_Cv_sum_right E.Γ T (stG_pol_Vb h1a hE A b) (fun x => st_Vx A x) fun x => (h1a E hE A x).1
  unfold st_VX
  rw [p, p, p, sum_union h]

theorem stG_w_int (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld) : Integrable (fun ζ => st_WB E.w A b (φ + WithLp.ofLp ζ)) (st_P E.Γ) :=
  stF_pol_int E.Γ (stG_wpol h2e hE A b) φ

/-- **(one).** -/
theorem stG_one (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1i : Spec1i) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (b : E.Bk) (φ : E.Fld)
    (hH : Integrable (fun ζ => stG_H1 E A b (WithLp.ofLp ζ) φ) (st_P E.Γ)) :
    ∫ ζ, E.dI A b φ (WithLp.ofLp ζ) ∂(st_P E.Γ) = ∫ ζ, stG_H1 E A b (WithLp.ofLp ζ) φ ∂(st_P E.Γ) - 1 / 2 * E.fIt A b φ * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) φ := by
  set G := stG_e0 E A b φ * (1 / 2 * (st_WB (E.w + E.Γ) (E.fU A) b φ * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) φ) +
    1 / 2 * st_Vb (st_PP E.w E.Γ A) b φ ^ 2 + stG_DW E A b φ) with hG
  set W := st_WB (E.w + E.Γ) (E.fU A) b φ with hW
  have e : (fun ζ => E.dI A b φ (WithLp.ofLp ζ)) = fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) => stG_H1 E A b (WithLp.ofLp ζ) φ +
      stG_e0 E A b φ * (1 / 2 * (stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b (WithLp.ofLp ζ) φ) - stG_d E A b (WithLp.ofLp ζ) φ + st_WB E.w A b (φ + WithLp.ofLp ζ)) -
      (stG_e0 E A b φ * W + G) := by
    funext ζ; simp only [stG_H1, stG_R1, ← hW, ← hG]; ring
  have i1 := (stG_dd_int h1a hE A b b φ).const_mul (1 / 2)
  have i2 := stG_d_int h1a hE A b φ
  have i3 := stG_w_int h2e hE A b φ
  have i4 := ((i1.sub i2).add i3).const_mul (stG_e0 E A b φ)
  rw [e]
  refine (integral_sub (hH.add i4) (integrable_const _)).trans ?_
  refine (congrArg (· - _) (integral_add hH i4)).trans ?_
  have t : ∫ ζ, stG_e0 E A b φ * (1 / 2 * (stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b (WithLp.ofLp ζ) φ) - stG_d E A b (WithLp.ofLp ζ) φ + st_WB E.w A b (φ + WithLp.ofLp ζ)) ∂(st_P E.Γ) =
      stG_e0 E A b φ * (1 / 2 * (st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b)) φ + st_Vb (st_PP E.w E.Γ A) b φ * st_Vb (st_PP E.w E.Γ A) b φ) - st_Vb (st_PP E.w E.Γ A) b φ +
        ∫ ζ, st_WB E.w A b (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)) := by
    have i12 : Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) => 1 / 2 * (stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b (WithLp.ofLp ζ) φ) - stG_d E A b (WithLp.ofLp ζ) φ) (st_P E.Γ) := i1.sub i2
    rw [integral_const_mul, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, stG_Edd h1a h1c h1d h1f hE, stG_Ed h1a h1c h1d h1f hE]
  have t' := stG_pert h1a h1i h2e hE A b φ
  have sp : st_Cv E.Γ (st_Vb A b) (st_VX A univ) φ = st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b)) φ + st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) φ := by
    have := stG_Cv_split h1a hE A b (st_bl b) (univ \ st_bl b) disjoint_sdiff
    rw [union_sdiff_of_subset (subset_univ _)] at this
    rw [this]; rfl
  rw [sp] at t'
  have dw : stG_DW E A b φ = st_WB (E.w + E.Γ) (st_EV E.Γ A) b φ - W := rfl
  have fi : E.fIt A b φ = stG_e0 E A b φ * (1 + W) := rfl
  simp only [Pi.add_apply]
  refine (congrArg (_ + · - _) t).trans ?_
  rw [integral_const, probReal_univ, one_smul, hG, dw, ← t', fi]
  ring

/-- **(two).** -/
theorem stG_two (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A : E.Pot) (b b' : E.Bk) (φ : E.Fld)
    (hH : Integrable (fun ζ => stG_H2 E A b b' (WithLp.ofLp ζ) φ) (st_P E.Γ)) :
    ∫ ζ, E.dI A b φ (WithLp.ofLp ζ) * E.dI A b' φ (WithLp.ofLp ζ) ∂(st_P E.Γ) =
      ∫ ζ, stG_H2 E A b b' (WithLp.ofLp ζ) φ ∂(st_P E.Γ) + E.fIt A b φ * E.fIt A b' φ * st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) φ := by
  set W := st_WB (E.w + E.Γ) (E.fU A) b φ with hW
  set W' := st_WB (E.w + E.Γ) (E.fU A) b' φ with hW'
  set G := stG_e0 E A b φ * stG_e0 E A b' φ * (st_Vb (st_PP E.w E.Γ A) b φ * st_Vb (st_PP E.w E.Γ A) b' φ - (W + W' + W * W') * st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) φ) with hG
  have e : (fun ζ => E.dI A b φ (WithLp.ofLp ζ) * E.dI A b' φ (WithLp.ofLp ζ)) = fun ζ : EuclideanSpace ℝ (norm_Site 4 (E.L ^ E.N)) => stG_H2 E A b b' (WithLp.ofLp ζ) φ +
      stG_e0 E A b φ * stG_e0 E A b' φ * (stG_d E A b (WithLp.ofLp ζ) φ * stG_d E A b' (WithLp.ofLp ζ) φ) - G := by
    funext ζ; simp only [stG_H2, stG_r, ← hW, ← hW', ← hG]; ring
  have i1 := (stG_dd_int h1a hE A b b' φ).const_mul (stG_e0 E A b φ * stG_e0 E A b' φ)
  rw [e]
  refine (integral_sub (hH.add i1) (integrable_const _)).trans ?_
  refine (congrArg (· - _) (integral_add hH i1)).trans ?_
  have fi : E.fIt A b φ = stG_e0 E A b φ * (1 + W) := rfl
  have fi' : E.fIt A b' φ = stG_e0 E A b' φ * (1 + W') := rfl
  rw [integral_const_mul, stG_Edd h1a h1c h1d h1f hE, integral_const, probReal_univ, one_smul, fi, fi', hG]
  ring
end ident
end Rg
