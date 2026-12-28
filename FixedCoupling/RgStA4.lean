import FixedCoupling.RgStA3
/-!
# Package 1, part 4: the span of the monomials at a site is closed under the heat operator (Spec1f); linearity in the potentials (Spec1g)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N : ℕ} [NeZero L] (C : st_Cov L N) (x : norm_Site 4 (L ^ N))
/-- The contraction of a quadratic monomial. -/
noncomputable def stA_ct (S : sY_Idx 4) : ℂ := ∑ u, ∑ v, (C u v : ℂ) * stA_pol S x (Pi.single u 1) (Pi.single v 1)
/-- `Δ_C` on the coefficients at `x`. -/
noncomputable def stA_DV (c : sY_Idx 4 → ℂ) : sY_Idx 4 → ℂ
  | one => ∑ S, c S * stA_ct C x S
  | two => 12 * (C x x : ℂ) * c four
  | _ => 0
/-- `Δ_C V_x` is again in the span. -/
theorem stA_Dl_Vx (c : sY_Idx 4 → ℂ) : mom_Dl C (st_Vx (fun _ => c) x : st_Fn L N) = st_Vx (fun _ => stA_DV C x c) x := by
  funext φ
  have hd : ∀ v, iteratedFDeriv ℝ 2 (st_Vx (fun _ => c) x : st_Fn L N) φ v = ∑ S, c S * iteratedFDeriv ℝ 2 (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) φ v := fun v => by
    rw [stA_Vx_eq, show (∑ S, c S • (fun φ : st_Fld L N => (st_mon S φ x : ℂ))) = fun φ => ∑ S, (c S • (fun φ : st_Fld L N => (st_mon S φ x : ℂ))) φ by
      funext φ; rw [Finset.sum_apply], iteratedFDeriv_sum fun S _ => ((stA_pol_smul (stA_mon_pol S x) _).1.of_le (mom_le 2))]
    simp only [Finset.sum_apply, _root_.sum_apply]
    refine sum_congr rfl fun S _ => ?_
    rw [iteratedFDeriv_const_smul_apply ((stA_mon_pol S x).1.of_le (mom_le 2)).contDiffAt]; rfl
  have h4 : ∑ u, ∑ v, (C u v : ℂ) * (12 * (φ x : ℂ) ^ 2 * (((Pi.single u 1 : st_Fld L N) x : ℂ) * ((Pi.single v 1 : st_Fld L N) x : ℂ))) = 12 * (C x x : ℂ) * (φ x : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
    · simp; ring
    · intro b _ hb; simp [hb.symm]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  have e1 : mom_Dl C (st_Vx (fun _ => c) x : st_Fn L N) φ = ∑ S, c S * (stA_ct C x S + if S = four then 12 * (C x x : ℂ) * (φ x : ℂ) ^ 2 else 0) := by
    simp only [mom_Dl, hd, stA_mon_two, Complex.real_smul]
    have : ∀ S : sY_Idx 4, (stA_ct C x S + if S = four then 12 * (C x x : ℂ) * (φ x : ℂ) ^ 2 else 0) =
        ∑ u, ∑ v, (C u v : ℂ) * (stA_pol S x (Pi.single u 1) (Pi.single v 1) + if S = four then 12 * (φ x : ℂ) ^ 2 * (((Pi.single u 1 : st_Fld L N) x : ℂ) * ((Pi.single v 1 : st_Fld L N) x : ℂ)) else 0) := fun S => by
      simp only [mul_add, sum_add_distrib, stA_ct]
      split_ifs
      · rw [h4]
      · simp
    simp only [this, mul_sum]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    exact sum_congr rfl fun S _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e1]
  simp only [mul_add, sum_add_distrib, st_Vx]
  rw [sY_sum_idx (fun S => stA_DV C x c S * (st_mon S φ x : ℂ))]
  simp only [stA_DV, zero_mul, sum_const_zero, add_zero, st_mon, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  push_cast; ring
theorem stA_Dl_iter (c : sY_Idx 4 → ℂ) (m : ℕ) : (mom_Dl C)^[m] (st_Vx (fun _ => c) x : st_Fn L N) = st_Vx (fun _ => (stA_DV C x)^[m] c) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, stA_Dl_Vx, Function.iterate_succ_apply']
/-- The coefficients of `e^{tΔ_C} V_x`. -/
noncomputable def stA_hV (t : ℝ) (c : sY_Idx 4 → ℂ) : sY_Idx 4 → ℂ := ∑ m ∈ range 10, ((t ^ m / m.factorial : ℝ) : ℂ) • (stA_DV C x)^[m] c
lemma stA_Vx_congr {V W : st_Pot L N} (h : V x = W x) : st_Vx V x = st_Vx W x := by funext φ; simp only [st_Vx, h]
theorem stA_heat_Vx (t : ℝ) (V : st_Pot L N) : st_heat t C (st_Vx V x) = st_Vx (fun _ => stA_hV C x t (V x)) x := by
  rw [stA_Vx_congr x (V := V) (W := fun _ => V x) rfl]
  funext φ
  simp only [st_heat, mom_eDl, stA_Dl_iter, stA_hV, st_Vx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, Complex.real_smul]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
lemma stA_hV_other (t : ℝ) (c) (S) (h1 : S ≠ one) (h2 : S ≠ two) : stA_hV C x t c S = c S := by
  have h : ∀ m, (stA_DV C x)^[m + 1] c S = 0 := fun m => by
    rw [Function.iterate_succ_apply']; cases S <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  simp only [stA_hV, Finset.sum_apply, Pi.smul_apply, sum_range_succ', h]; simp
lemma stA_hV_two (t : ℝ) (c) : stA_hV C x t c two = c two + 12 * t * (C x x : ℂ) * c four := by
  have h : ∀ m, (stA_DV C x)^[m + 2] c two = 0 := fun m => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; simp [stA_DV]
  simp only [stA_hV, Finset.sum_apply, Pi.smul_apply, sum_range_succ', h]; simp [stA_DV]; ring

variable {C}
lemma stA_E_Vx (hC : C.PosSemidef) (V : st_Pot L N) : st_E C (st_Vx V x) = st_heat (1 / 2) C (st_Vx V x) :=
  st_E_heat hC (stA_pol_mono (by omega) (stA_Vx_pol V x))
theorem stA_EV_eq (hM : 3 ≤ L ^ N) (hC : C.PosSemidef) (V : st_Pot L N) : st_EV C V x = stA_hV C x (1 / 2) (V x) := by
  rw [st_EV, stA_E_Vx x hC, stA_heat_Vx, stA_locx_Vx x hM]
theorem stA_Vx_EV (hM : 3 ≤ L ^ N) (hC : C.PosSemidef) (V : st_Pot L N) : st_Vx (st_EV C V) x = st_E C (st_Vx V x) := by
  rw [stA_E_Vx x hC, stA_heat_Vx]; exact stA_Vx_congr x (stA_EV_eq x hM hC V)
/-- **Spec1f.** Neither positivity nor invariance is needed for the first clause; invariance is never used. -/
theorem st_1f : Spec1f := fun _ hE Γ hΓ _ V x => by
  have hM := stA_big hE
  refine ⟨fun c => ?_, stA_Vx_EV x hM hΓ V, fun S h1 h2 => ?_, ?_⟩
  · rw [stA_heat_Vx, stA_locx_Vx x hM]
  · rw [stA_EV_eq x hM hΓ, stA_hV_other _ _ _ _ _ h1 h2]
  · rw [stA_EV_eq x hM hΓ, stA_hV_two]; push_cast; ring

/-! ### Linearity in the potentials -/
lemma stA_Vx_lin (a : ℂ) (A B : st_Pot L N) : st_Vx (a • A + B) x = a • st_Vx A x + st_Vx B x := by
  funext φ; simp only [st_Vx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
lemma stA_VX_lin (a : ℂ) (A B : st_Pot L N) (s) : st_VX (a • A + B) s = a • st_VX A s + st_VX B s := by
  simp only [st_VX, stA_Vx_lin, sum_add_distrib, smul_sum]
variable {F G : st_Fn L N}
lemma stA_oml_lin (a : ℂ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) : st_oml x (a • F + G) = a • st_oml x F + st_oml x G := by
  have e : st_Vx (fun _ => st_locx x (a • F + G)) x = a • st_Vx (fun _ => st_locx x F) x + st_Vx (fun _ => st_locx x G) x := by
    rw [← stA_Vx_lin]; exact stA_Vx_congr x (stA_locx_lin x a hF.contDiffAt hG.contDiffAt)
  simp only [st_oml, e]; module
lemma stA_oml_pol {k : ℕ} (hk : 5 ≤ k) (hF : mom_pol k F) : mom_pol k (st_oml x F) := by
  have := stA_pol_add hF (stA_pol_smul (stA_pol_mono hk (stA_Vx_pol (fun _ => st_locx x F) x)) (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this
lemma stA_E_lin (hC : C.PosSemidef) (a : ℂ) (hF : mom_pol 20 F) (hG : mom_pol 20 G) : st_E C (a • F + G) = a • st_E C F + st_E C G := by
  rw [st_E_heat hC hF, st_E_heat hC hG, st_E_heat hC (stA_pol_add (stA_pol_smul hF a) hG), stA_heat_lin _ C a hF hG]
lemma stA_E_pol (hC : C.PosSemidef) {k : ℕ} (hk : k ≤ 20) (hF : mom_pol k F) : mom_pol k (st_E C F) := by
  rw [st_E_heat hC (stA_pol_mono hk hF)]; exact stA_heat_deg _ C hk hF
lemma stA_Wb_pol (w : st_Cov L N) (A A' : st_Pot L N) : mom_pol 9 (st_Wb w A A' x) :=
  stA_pol_smul (stA_oml_pol x (by omega) (stA_FC_pol w (stA_Vx_pol A x) (stA_VX_pol A' _))) _
lemma stA_Cv_pol (hC : C.PosSemidef) (A A' : st_Pot L N) (s) : mom_pol 9 (st_Cv C (st_Vx A x) (st_VX A' s)) := by
  have h1 := stA_Vx_pol A x
  have h2 := stA_VX_pol A' s
  have := stA_pol_add (stA_E_pol hC (by omega) (stA_mul (a := 4) (b := 4) (k := 9) (by omega) h1 h2))
    (stA_pol_smul (stA_mul (a := 4) (b := 4) (k := 9) (by omega) (stA_E_pol hC (by omega) h1) (stA_E_pol hC (by omega) h2)) (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this
lemma stA_Cv_comm (A A' : st_Fn L N) : st_Cv C A A' = st_Cv C A' A := by unfold st_Cv; rw [mul_comm A, mul_comm (st_E C A)]
lemma stA_Cv_lin (hC : C.PosSemidef) (a : ℂ) {A : st_Fn L N} (hF : mom_pol 5 F) (hG : mom_pol 5 G) (hA : mom_pol 5 A) :
    st_Cv C (a • F + G) A = a • st_Cv C F A + st_Cv C G A := by
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have d : ∀ {F G : st_Fn L N}, mom_pol 5 F → mom_pol 5 G → mom_pol 20 (F * G) := fun h h' => stA_mul (a := 4) (b := 4) (by omega) h h'
  unfold st_Cv
  rw [add_mul, smul_mul_assoc, stA_E_lin hC a (d hF hA) (d hG hA), stA_E_lin hC a (m hF) (m hG), add_mul, smul_mul_assoc]; module
lemma stA_Wb_lin1 (w : st_Cov L N) (a : ℂ) (A B D : st_Pot L N) : st_Wb w (a • A + B) D x = a • st_Wb w A D x + st_Wb w B D x := by
  have p := fun A : st_Pot L N => stA_Vx_pol A x
  have q := stA_VX_pol D univ
  simp only [st_Wb, stA_Vx_lin]
  rw [stA_FC_lin w a (p A) (p B) q, stA_oml_lin x a (stA_FC_pol w (p A) q).1 (stA_FC_pol w (p B) q).1]; module
lemma stA_Wb_lin2 (w : st_Cov L N) (a : ℂ) (A B D : st_Pot L N) : st_Wb w D (a • A + B) x = a • st_Wb w D A x + st_Wb w D B x := by
  have p := stA_Vx_pol D x
  have q := fun A : st_Pot L N => stA_VX_pol A univ
  simp only [st_Wb, stA_VX_lin, stA_FC_comm w (st_Vx D x)]
  rw [stA_FC_lin w a (q A) (q B) p, stA_oml_lin x a (stA_FC_pol w (q A) p).1 (stA_FC_pol w (q B) p).1]; module
/-- **Spec1g.** -/
theorem st_1g : Spec1g := fun E _ w Γ _ hΓ a A B D => by
  have p := fun (A : E.Pot) x => stA_Vx_pol A x
  have q := fun A : E.Pot => stA_VX_pol A univ
  have t : ∀ {F : E.Fn}, mom_pol 9 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have t5 : ∀ {F : E.Fn}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have key : ∀ x (W₁ W₂ K₁ K₂ : E.Fn), mom_pol 9 W₁ → mom_pol 9 W₂ → mom_pol 9 K₁ → mom_pol 9 K₂ →
      st_locx x (st_E Γ (a • W₁ + W₂) + (1 / 2 : ℂ) • (a • K₁ + K₂)) =
        a • st_locx x (st_E Γ W₁ + (1 / 2 : ℂ) • K₁) + st_locx x (st_E Γ W₂ + (1 / 2 : ℂ) • K₂) := fun x W₁ W₂ K₁ K₂ h1 h2 h3 h4 => by
    have e : st_E Γ (a • W₁ + W₂) + (1 / 2 : ℂ) • (a • K₁ + K₂) = a • (st_E Γ W₁ + (1 / 2 : ℂ) • K₁) + (st_E Γ W₂ + (1 / 2 : ℂ) • K₂) := by
      rw [stA_E_lin hΓ a (t h1) (t h2)]; module
    rw [e]
    exact stA_locx_lin x a (stA_pol_add (stA_E_pol hΓ (by omega) h1) (stA_pol_smul h3 _)).1.contDiffAt (stA_pol_add (stA_E_pol hΓ (by omega) h2) (stA_pol_smul h4 _)).1.contDiffAt
  refine ⟨funext fun x => stA_Wb_lin1 x w a A B D, funext fun x => stA_Wb_lin2 x w a A B D, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have := key x _ _ _ _ (stA_Wb_pol x w A D) (stA_Wb_pol x w B D) (stA_Cv_pol x hΓ A D univ) (stA_Cv_pol x hΓ B D univ)
    simp only [st_PPb, Pi.add_apply, Pi.smul_apply]
    rw [← this, stA_Wb_lin1, stA_Vx_lin, stA_Cv_lin hΓ a (p A x) (p B x) (q D)]
  · have := key x _ _ _ _ (stA_Wb_pol x w D A) (stA_Wb_pol x w D B) (stA_Cv_pol x hΓ D A univ) (stA_Cv_pol x hΓ D B univ)
    simp only [st_PPb, Pi.add_apply, Pi.smul_apply]
    rw [← this, stA_Wb_lin2, stA_VX_lin, stA_Cv_comm, stA_Cv_lin hΓ a (q A) (q B) (p D x), stA_Cv_comm (st_VX A univ), stA_Cv_comm (st_VX B univ)]
  · change st_locx x _ = a • st_locx x _ + st_locx x _
    rw [stA_Vx_lin, stA_E_lin hΓ a (t5 (p A x)) (t5 (p B x))]
    exact stA_locx_lin x a (stA_E_pol hΓ (by omega) (p A x)).1.contDiffAt (stA_E_pol hΓ (by omega) (p B x)).1.contDiffAt
end
end Rg
