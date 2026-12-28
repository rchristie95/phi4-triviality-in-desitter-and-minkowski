import FixedCoupling.RgCrS6
/-!
# Second-order map, part 7: the identity `(EV - P_V) + B_(w+Γ)(EV) = E (V + B_w(V))`

`B_C(V)_x = Loc_x ½ F_C[V_x; V(Λ)]`. `crS_U` is this identity for the actual `st_U` at `K = 0`; `crS_Vp` is the resulting `V₊` with the pair's own `γ`,
for a potential of the symmetric class.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section seven
variable {L N : ℕ} [NeZero L]
/-- `½ E F_w[A;A'] + ½ Cov_Γ[A;A'] = ½ F_(w+Γ)[E A; E A']`. -/
lemma crS_semi (w : st_Cov L N) {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) {A A' : st_Fn L N} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') :
    st_E Γ (st_FC w A A') + st_Cv Γ A A' = st_FC (w + Γ) (st_E Γ A) (st_E Γ A') := by
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have d : ∀ {F G : st_Fn L N}, mom_pol 5 F → mom_pol 5 G → mom_pol 20 (F * G) := fun h h' => stA_mul (a := 4) (b := 4) (by omega) h h'
  have q : ∀ {F : st_Fn L N} (c : ℝ) (C : st_Cov L N), mom_pol 5 F → mom_pol 5 (st_heat c C F) := fun c C h => stA_heat_deg c C (by omega) h
  have r : ∀ {F : st_Fn L N}, mom_pol 5 F → st_heat (-(1 / 2)) (w + Γ) (st_heat (1 / 2) Γ F) = st_heat (-(1 / 2)) w F := fun {F} h => by
    have := stA_heat_inv (-(1 / 2)) Γ (m h)
    rw [neg_neg] at this
    rw [stA_heat_add _ _ _ (m (q _ _ h)), this]
  have p := d (q (-(1 / 2)) w hA) (q (-(1 / 2)) w hA')
  have p' : mom_pol 20 (st_heat (1 / 2) w (st_heat (-(1 / 2)) w A * st_heat (-(1 / 2)) w A')) := stA_heat_deg _ _ le_rfl p
  have e : st_FC w A A' = (-1 : ℂ) • (A * A') + st_heat (1 / 2) w (st_heat (-(1 / 2)) w A * st_heat (-(1 / 2)) w A') := by rw [st_FC]; module
  rw [e, stA_E_lin hΓ _ (d hA hA') p', st_E_heat hΓ p', st_Cv, st_FC, st_E_heat hΓ (m hA), st_E_heat hΓ (m hA'), r hA, r hA', add_comm w Γ, stA_heat_add _ _ _ p]
  module
lemma crS_locx_smul (x : norm_Site 4 (L ^ N)) (a : ℂ) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) : st_locx x (a • F) = a • st_locx x F := by
  have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
  have h1 := stA_locx_lin x 1 h0.contDiffAt h0.contDiffAt
  have h2 := stA_locx_lin x a hF.contDiffAt h0.contDiffAt
  rw [one_smul, one_smul, add_zero] at h1
  rwa [left_eq_add.1 h1, add_zero, add_zero] at h2
lemma crS_VX_EV (hM : 3 ≤ L ^ N) {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) (V : st_Pot L N) : st_VX (st_EV Γ V) univ = st_E Γ (st_VX V univ) := by
  have h := st_fl_heat_sum (univ : Finset (norm_Site 4 (L ^ N))) (1 / 2) Γ (F := fun x => st_Vx V x) (fun x => stA_Vx_pol V x) 1
  simp only [one_smul] at h
  rw [st_E_heat hΓ (stA_pol_mono (by omega) (stA_VX_pol V univ)), st_VX, st_VX, h]
  exact sum_congr rfl fun x _ => by rw [stA_Vx_EV x hM hΓ, stA_E_Vx x hΓ]
/-- The second-order part of `st_U` through `Loc_x F`. -/
theorem crS_P (hM : 3 ≤ L ^ N) (w : st_Cov L N) {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) (V : st_Pot L N) (x : norm_Site 4 (L ^ N)) :
    st_PP w Γ V x = (1 / 2 : ℂ) • st_locx x (st_FC (w + Γ) (st_Vx (st_EV Γ V) x) (st_VX (st_EV Γ V) univ)) -
      stA_hV Γ x (1 / 2) ((1 / 2 : ℂ) • st_locx x (st_FC w (st_Vx V x) (st_VX V univ))) := by
  have m9 : ∀ {F : st_Fn L N}, mom_pol 9 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have pA := stA_Vx_pol V x
  have pA' := stA_VX_pol V univ
  have pF := stA_FC_pol w pA pA'
  rw [stA_Vx_EV x hM hΓ, crS_VX_EV hM hΓ, ← crS_semi w hΓ pA pA']
  set F := st_FC w (st_Vx V x) (st_VX V univ) with hF
  set c := (1 / 2 : ℂ) • st_locx x F with hc
  have pC : mom_pol 9 (st_Cv Γ (st_Vx V x) (st_VX V univ)) := stA_Cv_pol x hΓ V V univ
  have pE := stA_E_pol hΓ (by omega) pF
  have pB : mom_pol 5 (st_Vx (fun _ => c) x : st_Fn L N) := stA_Vx_pol (fun _ => c) x
  have eB : (st_Vx (fun _ => c) x : st_Fn L N) = (1 / 2 : ℂ) • st_Vx (fun _ => st_locx x F) x := by
    funext φ; simp only [st_Vx, hc, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  have eW : st_Wb w V V x = (-1 : ℂ) • (st_Vx (fun _ => c) x : st_Fn L N) + (1 / 2 : ℂ) • F := by
    rw [st_Wb, st_oml, ← hF, eB]; module
  have eH : st_E Γ ((1 / 2 : ℂ) • F) = (1 / 2 : ℂ) • st_E Γ F := by
    have h1 := stA_E_lin hΓ (1 / 2) (m9 pF) (stA_pol_z 20)
    have h2 := stA_E_lin hΓ 1 (stA_pol_z (E := st_Fld L N) (A := ℂ) 20) (stA_pol_z 20)
    rw [one_smul, one_smul, add_zero] at h2
    rwa [left_eq_add.1 h2, add_zero, add_zero] at h1
  have eT : st_E Γ (st_Wb w V V x) + (1 / 2 : ℂ) • st_Cv Γ (st_Vx V x) (st_VX V univ) =
      (-1 : ℂ) • st_Vx (fun _ => stA_hV Γ x (1 / 2) c) x + (1 / 2 : ℂ) • (st_E Γ F + st_Cv Γ (st_Vx V x) (st_VX V univ)) := by
    rw [eW, stA_E_lin hΓ _ (stA_pol_mono (by omega) pB) (m9 (stA_pol_smul pF _)), eH, stA_E_Vx x hΓ, stA_heat_Vx]; module
  have sS : ContDiff ℝ ∞ (st_E Γ F + st_Cv Γ (st_Vx V x) (st_VX V univ)) := pE.1.add pC.1
  rw [st_PP, st_PPb, eT, stA_locx_lin x _ (stA_Vx_pol _ x).1.contDiffAt (st_fl_smul_sm _ sS).contDiffAt, stA_locx_Vx x hM, crS_locx_smul x _ sS]
  module
variable {j : ℕ}
lemma crS_K0 : st_K0 (0 : st_Act L N j) = 0 := by unfold st_K0; split_ifs <;> rfl
/-- **The identity**, for `K = 0`. -/
theorem crS_U (hM : 3 ≤ L ^ N) (w : st_Cov L N) {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) (V : st_Pot L N) (x : norm_Site 4 (L ^ N)) :
    st_U w Γ V (st_K0 (0 : st_Act L N j)) x = st_EV Γ V x - (1 / 2 : ℂ) • st_locx x (st_FC (w + Γ) (st_Vx (st_EV Γ V) x) (st_VX (st_EV Γ V) univ)) +
      stA_hV Γ x (1 / 2) ((1 / 2 : ℂ) • st_locx x (st_FC w (st_Vx V x) (st_VX V univ))) := by
  have h : st_Vh w V (0 : st_Act L N j) = V := by rw [st_Vh, stF_Q_zero, sub_zero]
  rw [crS_K0, st_U, h, Pi.sub_apply, crS_P hM w hΓ]; abel
/-- `E₊θV` for the symmetric class. -/
lemma crS_EV (hM : 3 ≤ L ^ N) {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) (τ : ℝ) (hτ : ∀ x, Γ x x = τ) (a4 a2 b : ℝ) (u) :
    st_EV Γ (crS_V a4 a2 b u) = crS_V a4 (a2 + 6 * τ * a4) b fun x => st_EV Γ (crS_V a4 a2 b u) x one := by
  funext x S
  by_cases h1 : S = one
  · subst h1; rfl
  by_cases h2 : S = two
  · subst h2; rw [stA_EV_eq x hM hΓ, stA_hV_two, hτ]; simp only [crS_V]; push_cast; ring
  · rw [stA_EV_eq x hM hΓ, stA_hV_other _ _ _ _ _ h1 h2]; cases S <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- **`V₊` at `K = 0` with the pair's own `γ`**, for the symmetric class: no remainder. `s = w + Γ`, `f = w(0,·)`, `f' = s(0,·)`. -/
theorem crS_Vp (hM : 4 < L ^ N) {w Γ : st_Cov L N} (hΓ : Γ.PosSemidef) {f f' : norm_Site 4 (L ^ N) → ℝ} (hf : ∀ x y, w x y = f (y - x))
    (hf' : ∀ x y, (w + Γ) x y = f' (y - x)) (hG : crS_Good f) (hG' : crS_Good f') (τ : ℝ) (hτ : ∀ x, Γ x x = τ) (a4 a2 b : ℝ) :
    let V : st_Pot L N := crS_V a4 a2 b 0
    let a2' := a2 + 6 * τ * a4
    let S1 := ∑ z, f z; let S1' := ∑ z, f' z
    let S2 := ∑ z, f z ^ 2; let S2' := ∑ z, f' z ^ 2
    let S3 := ∑ z, f z ^ 3; let S3' := ∑ z, f' z ^ 3
    let T1 := ∑ z, f z * (crS_co 0 z : ℝ) ^ 2; let T1' := ∑ z, f' z * (crS_co 0 z : ℝ) ^ 2
    let T3 := ∑ z, f z ^ 3 * (crS_co 0 z : ℝ) ^ 2; let T3' := ∑ z, f' z ^ 3 * (crS_co 0 z : ℝ) ^ 2
    let D := ∑ z, f z * crS_lap f z; let D' := ∑ z, f' z * crS_lap f' z
    st_oV w Γ (st_U w Γ V (st_K0 (0 : st_Act L N j)) 0 (gg ⟨(0, 0), le_rfl⟩)) V (0 : st_Act L N j) =
      crS_V (a4 - (36 * a4 ^ 2 * S2' + 8 * a4 * a2' * S1') + (36 * a4 ^ 2 * S2 + 8 * a4 * a2 * S1))
        (a2' - (48 * a4 ^ 2 * S3' + 12 * a4 * (a2' * S2' + b * D') + 2 * a2' ^ 2 * S1') + (48 * a4 ^ 2 * S3 + 12 * a4 * (a2 * S2 + b * D) + 2 * a2 ^ 2 * S1) +
          6 * τ * (36 * a4 ^ 2 * S2 + 8 * a4 * a2 * S1))
        (b - (24 * a4 ^ 2 * T3' + a2' ^ 2 * T1' + 4 * a2' * b * S1') + (24 * a4 ^ 2 * T3 + a2 ^ 2 * T1 + 4 * a2 * b * S1)) 0 := by
  intro V a2' S1 S1' S2 S2' S3 S3' T1 T1' T3 T3' D D'
  have hM3 : 3 ≤ L ^ N := by omega
  let R := ∑ z, f z * crS_A a2 b f z * (crS_co 0 z : ℝ) ^ 2
  let R' := ∑ z, f' z * crS_A a2' b f' z * (crS_co 0 z : ℝ) ^ 2
  have l : ∀ x, st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) four = ((72 * a4 ^ 2 * S2 + 16 * a4 * a2 * S1 : ℝ) : ℂ) ∧
      st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) two = ((96 * a4 ^ 2 * S3 + 24 * a4 * (a2 * S2 + b * D) + 4 * a2 ^ 2 * S1 : ℝ) : ℂ) ∧ (∀ μ, st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) (d1 μ) = 0) ∧
      (∀ p, st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) (dd p) = if p.1.1 = p.1.2 then ((48 * a4 ^ 2 * T3 + 12 * a4 * R + 2 * a2 ^ 2 * T1 + 8 * a2 * b * S1 : ℝ) : ℂ) else 0) ∧
      ∀ p, st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) (gg p) = if p.1.1 = p.1.2 then ((12 * a4 * R : ℝ) : ℂ) else 0 := fun x => crS_Loc hf hG hM a4 a2 b 0 x
  let V' : st_Pot L N := crS_V a4 a2' b (fun x => st_EV Γ V x one)
  have l' : ∀ x, st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) four = ((72 * a4 ^ 2 * S2' + 16 * a4 * a2' * S1' : ℝ) : ℂ) ∧
      st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) two = ((96 * a4 ^ 2 * S3' + 24 * a4 * (a2' * S2' + b * D') + 4 * a2' ^ 2 * S1' : ℝ) : ℂ) ∧ (∀ μ, st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) (d1 μ) = 0) ∧
      (∀ p, st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) (dd p) = if p.1.1 = p.1.2 then ((48 * a4 ^ 2 * T3' + 12 * a4 * R' + 2 * a2' ^ 2 * T1' + 8 * a2' * b * S1' : ℝ) : ℂ) else 0) ∧
      ∀ p, st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) (gg p) = if p.1.1 = p.1.2 then ((12 * a4 * R' : ℝ) : ℂ) else 0 :=
    fun x => crS_Loc hf' hG' hM a4 a2' b (fun x => st_EV Γ V x one) x
  have hU := fun x => crS_U (j := j) hM3 w hΓ V x
  have hE : st_EV Γ V = V' := crS_EV hM3 hΓ τ hτ a4 a2 b 0
  have hU2 : ∀ x, st_U w Γ V (st_K0 (0 : st_Act L N j)) x = V' x -
      (1 / 2 : ℂ) • st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) +
      stA_hV Γ x (1 / 2) ((1 / 2 : ℂ) • st_locx x (st_FC w (st_Vx V x) (st_VX V univ))) := fun x => by rw [← hE]; exact hU x
  have other : ∀ x S, S ≠ one → S ≠ two → st_U w Γ V (st_K0 (0 : st_Act L N j)) x S = V' x S -
      1 / 2 * st_locx x (st_FC (w + Γ) (st_Vx V' x) (st_VX V' univ)) S +
      1 / 2 * st_locx x (st_FC w (st_Vx V x) (st_VX V univ)) S := fun x S h1 h2 => by
    rw [hU2 x, Pi.add_apply, Pi.sub_apply, stA_hV_other _ _ _ _ _ h1 h2]; rfl
  set γ := st_U w Γ V (st_K0 (0 : st_Act L N j)) 0 (gg ⟨(0, 0), le_rfl⟩) with hγ
  have hgg : ∀ x (p : sY_Pr 4), st_U w Γ V (st_K0 (0 : st_Act L N j)) x (gg p) = if p.1.1 = p.1.2 then γ else 0 := fun x p => by
    rw [hγ, other x _ (by simp) (by simp), other 0 _ (by simp) (by simp), (l x).2.2.2.2 p, (l' x).2.2.2.2 p, (l 0).2.2.2.2, (l' 0).2.2.2.2]
    by_cases h : p.1.1 = p.1.2
    · simp only [h, ite_true, crS_V, V']
    · simp only [h, ite_false, crS_V, V']; simp
  funext x S
  rw [st_oV, st_Vp]
  simp only [Pi.sub_apply, st_cst]
  cases S with
  | one => simp [st_gN, crS_V]
  | two =>
    rw [hU2 x, Pi.add_apply, Pi.sub_apply, stA_hV_two, hτ]
    simp only [Pi.smul_apply, (l x).1, (l x).2.1, (l' x).2.1, smul_eq_mul, st_gN, crS_V, V', reduceCtorEq, ite_false]
    push_cast; ring
  | four =>
    rw [other x _ (by simp) (by simp), (l x).1, (l' x).1]
    simp only [st_gN, crS_V, V', reduceCtorEq, ite_false]; push_cast; ring
  | d1 μ =>
    rw [other x _ (by simp) (by simp), (l x).2.2.1, (l' x).2.2.1]
    simp only [st_gN, crS_V, V', reduceCtorEq, ite_false]; ring
  | gg p =>
    rw [hgg]; simp only [st_gN, crS_V, V', reduceCtorEq, ite_false]; ring
  | dd p =>
    have g0 := hγ
    rw [other 0 _ (by simp) (by simp), (l 0).2.2.2.2, (l' 0).2.2.2.2] at g0
    simp only [ite_true, crS_V, V'] at g0
    rw [other x _ (by simp) (by simp), (l x).2.2.2.1, (l' x).2.2.2.1]
    simp only [st_gN, crS_V, V', reduceCtorEq, ite_false]
    by_cases h : p.1.1 = p.1.2
    · simp only [h, ite_true]; rw [g0]; push_cast; ring
    · simp only [h, ite_false]; ring
end seven
end Rg
