import FixedCoupling.RgStA4
/-!
# Package 1, part 5: (Wrec), (pert), constants drop out of `W`. Spec1h, Spec1i, Spec1k
The identities are `lat_F_add` and `lat_pert` in the algebra of polynomials `stA_R L N`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N : ℕ} [NeZero L] (x : norm_Site 4 (L ^ N))
lemma stA_Rsm (F : stA_R L N) : ContDiffAt ℝ ∞ F.1 0 := F.2.choose_spec.1.contDiffAt
lemma stA_rsmul (a : ℝ) (F : st_Fn L N) : a • F = (a : ℂ) • F := by funext φ; simp
/-- `Loc_x` on the algebra of polynomials. -/
noncomputable def stA_Lo : stA_R L N →ₗ[ℝ] stA_R L N where
  toFun F := stA_mk (stA_Vx_pol (fun _ => st_locx x F.1) x)
  map_add' F G := Subtype.ext (by
    have := stA_locx_lin x 1 (stA_Rsm F) (stA_Rsm G)
    simp only [one_smul] at this
    change st_Vx (fun _ => st_locx x (F.1 + G.1)) x = st_Vx (fun _ => st_locx x F.1) x + st_Vx (fun _ => st_locx x G.1) x
    rw [this]
    have h := stA_Vx_lin x 1 (fun _ => st_locx x F.1) (fun _ => st_locx x G.1)
    simp only [one_smul] at h; exact h)
  map_smul' a F := Subtype.ext (by
    have := stA_locx_lin x (a : ℂ) (stA_Rsm F) (stA_Rsm 0)
    change st_Vx (fun _ => st_locx x (a • F.1)) x = a • st_Vx (fun _ => st_locx x F.1) x
    have z : st_locx x (0 : st_Fn L N) = 0 := by
      have := stA_locx_lin x (1 : ℂ) (stA_Rsm 0) (stA_Rsm 0)
      change st_locx x ((1 : ℂ) • (0 : st_Fn L N) + 0) = (1 : ℂ) • st_locx x (0 : st_Fn L N) + st_locx x (0 : st_Fn L N) at this
      rw [one_smul, one_smul, add_zero] at this; exact left_eq_add.1 this
    change st_locx x ((a : ℂ) • F.1 + 0) = (a : ℂ) • st_locx x F.1 + st_locx x (0 : st_Fn L N) at this
    rw [z, add_zero, add_zero] at this
    rw [stA_rsmul, this, stA_rsmul]
    funext φ; simp [st_Vx, mul_sum, mul_assoc])
lemma stA_Lo_val (F : stA_R L N) : (stA_Lo x F).1 = st_Vx (fun _ => st_locx x F.1) x := rfl
lemma stA_oml_val (F : stA_R L N) : st_oml x F.1 = (F - stA_Lo x F).1 := rfl
variable (hM : 3 ≤ L ^ N) {w Γ : st_Cov L N} (hw : w.PosSemidef) (hΓ : Γ.PosSemidef)
lemma stA_Te_val (F : stA_R L N) (hF : mom_pol 20 F.1) : (stA_Te Γ F).1 = st_heat (1 / 2) Γ F.1 := stA_Th_heat _ Γ F hF
include hΓ in
lemma stA_Te_E (F : stA_R L N) (hF : mom_pol 20 F.1) : (stA_Te Γ F).1 = st_E Γ F.1 := by rw [stA_Te_val F hF, st_E_heat hΓ hF]
include hM in
/-- `(1 - Loc_x) e^{½Δ} Loc_x = 0`. -/
lemma stA_hL (a : stA_R L N) : stA_Te Γ (stA_Lo x a) = stA_Lo x (stA_Te Γ (stA_Lo x a)) := by
  have e : (stA_Te Γ (stA_Lo x a)).1 = st_Vx (fun _ => stA_hV Γ x (1 / 2) (st_locx x a.1)) x := by
    have h5 : mom_pol 5 (stA_Lo x a).1 := stA_Vx_pol (fun _ => st_locx x a.1) x
    rw [stA_Te_val (stA_Lo x a) (stA_pol_mono (by norm_num) h5), stA_Lo_val, stA_heat_Vx]
  apply Subtype.ext
  rw [stA_Lo_val x (stA_Te Γ (stA_Lo x a)), e, stA_locx_Vx x hM]
include hM hΓ in
lemma stA_VX_EV (V : st_Pot L N) (Y) : st_VX (st_EV Γ V) Y = (stA_Te Γ (stA_mk (stA_VX_pol V Y))).1 := by
  have e : (stA_mk (stA_VX_pol V Y) : stA_R L N) = ∑ y ∈ Y, stA_mk (stA_Vx_pol V y) :=
    Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum]; rfl)
  rw [e, map_sum]
  simp only [AddSubmonoidClass.coe_finsetSum, st_VX]
  refine sum_congr rfl fun y _ => ?_
  rw [stA_Te_E hΓ _ (stA_pol_mono (by omega) (stA_Vx_pol V y)), stA_Vx_EV y hM hΓ]; rfl
include hM hΓ in
lemma stA_Vx_EV' (V : st_Pot L N) : st_Vx (st_EV Γ V) x = (stA_Te Γ (stA_mk (stA_Vx_pol V x))).1 := by
  rw [stA_Te_E hΓ _ (stA_pol_mono (by omega) (stA_Vx_pol V x)), stA_Vx_EV x hM hΓ]; rfl
lemma stA_Te_trans : (stA_Te w).trans (stA_Te Γ) = stA_Te (w + Γ) := by rw [add_comm w, stA_Te_add]
lemma stA_abs {M : Type*} [AddCommGroup M] [Module ℝ M] (T L : M →ₗ[ℝ] M) (f g : M) (h : T (L f) = L (T (L f))) :
    (T f + g) - L (T f + g) = (T (f - L f) + g) - L (T (f - L f) + g) := by
  simp only [map_add, map_sub]; rw [← h]; abel
/-- **Spec1h, (Wrec).** -/
theorem st_1h : Spec1h := fun E hE w Γ _ hΓ _ _ A A' x Y => by
  have hM := stA_big hE
  set a : stA_R E.L E.N := stA_mk (stA_Vx_pol A x) with ha
  set a' : stA_R E.L E.N := stA_mk (stA_VX_pol A' Y) with ha'
  have p1 : mom_pol 5 a.1 := stA_Vx_pol A x
  have p2 : mom_pol 5 a'.1 := stA_VX_pol A' Y
  have q1 : mom_pol 5 (stA_Te Γ a).1 := stA_Th_deg _ Γ _ p1
  have q2 : mom_pol 5 (stA_Te Γ a').1 := stA_Th_deg _ Γ _ p2
  rw [stA_Vx_EV' x hM hΓ, stA_VX_EV hM hΓ, ← ha, ← ha', ← stA_FC_val _ q1 q2, ← stA_FC_val _ q1 q2, ← stA_Te_trans, lat_F_add,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have f1 : (lat_F (stA_Te w) a a').1 = st_FC w (st_Vx A x) (st_VX A' Y) := stA_FC_val w p1 p2
  have f2 : mom_pol 20 (lat_F (stA_Te w) a a' - stA_Lo x (lat_F (stA_Te w) a a')).1 := by
    rw [← stA_oml_val, f1]; exact stA_pol_mono (by omega) (stA_oml_pol x (k := 9) (by omega) (stA_FC_pol w p1 p2))
  rw [← f1, stA_oml_val x (lat_F (stA_Te w) a a'), ← stA_Te_E hΓ _ f2]
  have h := stA_hL x hM (Γ := Γ) (lat_F (stA_Te w) a a')
  exact congrArg Subtype.val (stA_abs (stA_Te Γ).toLinearMap (stA_Lo x) (lat_F (stA_Te w) a a') (lat_F (stA_Te Γ) (stA_Te Γ a) (stA_Te Γ a')) h)
lemma stA_W_val (C : st_Cov L N) (b b' : stA_R L N) (h : mom_pol 5 b.1) (h' : mom_pol 5 b'.1) :
    (lat_W (stA_Te C) (stA_Lo x) b b').1 = (1 / 2 : ℂ) • st_oml x (st_FC C b.1 b'.1) := by
  rw [← stA_FC_val C h h', stA_oml_val]
  change (1 / 2 : ℝ) • (_ : st_Fn _ _) = _
  rw [stA_rsmul]; push_cast; rfl
lemma stA_PPb_val (w Γ : st_Cov L N) (A A' : st_Pot L N) : st_Vx (st_PPb w Γ A A') x =
    st_Vx (fun _ => st_locx x (st_E Γ (st_Wb w A A' x) + (1 / 2 : ℂ) • st_Cv Γ (st_Vx A x) (st_VX A' univ))) x := stA_Vx_congr x rfl
/-- **Spec1i, (pert).** -/
theorem st_1i : Spec1i := fun E hE w Γ _ hΓ _ _ A A' x => by
  have hM := stA_big hE
  set a : stA_R E.L E.N := stA_mk (stA_Vx_pol A x) with ha
  set a' : stA_R E.L E.N := stA_mk (stA_VX_pol A' univ) with ha'
  have p1 : mom_pol 5 a.1 := stA_Vx_pol A x
  have p2 : mom_pol 5 a'.1 := stA_VX_pol A' univ
  have q1 : mom_pol 5 (stA_Te Γ a).1 := stA_Th_deg _ Γ _ p1
  have q2 : mom_pol 5 (stA_Te Γ a').1 := stA_Th_deg _ Γ _ p2
  have hW := fun (C : st_Cov E.L E.N) (b b' : stA_R E.L E.N) => stA_W_val x C b b'
  have h1 : (lat_W (stA_Te w) (stA_Lo x) a a').1 = st_Wb w A A' x := hW w a a' p1 p2
  have h2 : (lat_Cv (stA_Te Γ) a a').1 = st_Cv Γ (st_Vx A x) (st_VX A' univ) := by
    change (stA_Te Γ (a * a')).1 - (stA_Te Γ a).1 * (stA_Te Γ a').1 = _
    rw [stA_Te_E hΓ _ (stA_mul (a := 4) (b := 4) (by omega) p1 p2), stA_Te_E hΓ _ (stA_pol_mono (by omega) p1), stA_Te_E hΓ _ (stA_pol_mono (by omega) p2)]; rfl
  have h3 : (stA_Te Γ (lat_W (stA_Te w) (stA_Lo x) a a') + (1 / 2 : ℝ) • lat_Cv (stA_Te Γ) a a').1 =
      st_E Γ (st_Wb w A A' x) + (1 / 2 : ℂ) • st_Cv Γ (st_Vx A x) (st_VX A' univ) := by
    change (stA_Te Γ (lat_W (stA_Te w) (stA_Lo x) a a')).1 + (1 / 2 : ℝ) • (lat_Cv (stA_Te Γ) a a').1 = _
    rw [stA_Te_E hΓ _ (by rw [h1]; exact stA_pol_mono (by omega) (stA_Wb_pol x w A A')), h1, h2, stA_rsmul]; push_cast; rfl
  have key := congrArg Subtype.val (lat_pert (stA_Te w) (stA_Te Γ) (stA_Lo x) (stA_hL x hM) a a')
  rw [stA_Te_trans, hW _ _ _ q1 q2] at key
  change (_ : stA_R E.L E.N).1 - (stA_Lo x _).1 = _ at key
  rw [stA_Lo_val, h3] at key
  conv_rhs => rw [st_Wb, stA_Vx_EV' x hM hΓ, stA_VX_EV hM hΓ, ← ha, ← ha', ← key]
  rw [stA_PPb_val]

/-! ### Constants -/
lemma stA_heat_const (c : ℝ) (C : st_Cov L N) (a : ℂ) : st_heat c C (fun _ => a) = fun _ => a := by
  have h : mom_pol 1 (fun _ : st_Fld L N => a) := stA_pol_const a
  have := stA_Th_heat c C (stA_mk h) (stA_pol_mono (by omega) h)
  change _ = st_heat c C (fun _ => a) at this
  rw [← this, stA_Th, lat_exp_eq (stA_nil C c) (stA_cLp_zero C c (m := 1) (k := 1) (by omega) _ h)]
  simp [lat_eN]; rfl
lemma stA_FC_const (C : st_Cov L N) (a : ℂ) {A : st_Fn L N} (hA : mom_pol 5 A) : st_FC C (fun _ => a) A = 0 := by
  have h1 := stA_heat_deg (-(1 / 2)) C (by omega) hA
  have h20 : mom_pol 20 A := stA_pol_mono (by omega) hA
  have z : st_heat (1 / 2) C (0 : st_Fn L N) = 0 := stA_heat_const (1 / 2) C 0
  have := stA_heat_lin (1 / 2) C a (stA_pol_mono (by omega : 5 ≤ 20) h1) (stA_pol_z 20)
  rw [z, add_zero, add_zero, stA_heat_inv _ C h20] at this
  rw [st_FC, stA_heat_const, show (fun _ : st_Fld L N => a) * st_heat (-(1 / 2)) C A = a • st_heat (-(1 / 2)) C A from rfl, this]
  exact sub_self _
lemma stA_drop_eq (A : st_Pot L N) : st_Vx A x = (1 : ℂ) • (fun _ => A x one) + st_Vx (st_drop A) x := by
  have e : A = st_cst A + st_drop A := by funext y S; simp only [st_cst, st_drop, Pi.add_apply]; split_ifs with h <;> simp [h]
  conv_lhs => rw [e, st_Vx_add, st_Vx_cst]
  rw [one_smul]
lemma stA_FC_drop (C : st_Cov L N) (A A' : st_Pot L N) (Y) : st_FC C (st_Vx (st_drop A) x) (st_VX (st_drop A') Y) = st_FC C (st_Vx A x) (st_VX A' Y) := by
  have c5 : ∀ a : ℂ, mom_pol 5 (fun _ : st_Fld L N => a) := fun a => stA_pol_mono (by omega : 1 ≤ 5) (stA_pol_const a)
  have e : st_VX A' Y = (1 : ℂ) • (fun _ => ∑ y ∈ Y, A' y one) + st_VX (st_drop A') Y := by
    simp only [st_VX]
    rw [sum_congr rfl fun y _ => stA_drop_eq y A', sum_add_distrib, ← smul_sum]
    congr 2; funext φ; simp
  rw [e, stA_FC_comm C (st_Vx A x), stA_FC_lin C 1 (c5 _) (stA_VX_pol _ _) (stA_Vx_pol _ _), stA_FC_const C _ (stA_Vx_pol _ _), smul_zero, zero_add,
    stA_FC_comm C _ (st_Vx A x), stA_drop_eq x A, stA_FC_lin C 1 (c5 _) (stA_Vx_pol _ _) (stA_VX_pol _ _), stA_FC_const C _ (stA_VX_pol _ _), smul_zero, zero_add]
/-- **Spec1k.** -/
theorem st_1k : Spec1k := fun _ _ w _ A A' x => by rw [st_Wb, stA_FC_drop]; rfl
end
end Rg
