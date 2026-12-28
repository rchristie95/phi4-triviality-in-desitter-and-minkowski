import FixedCoupling.RgStH2c
import FixedCoupling.RgStE4
import FixedCoupling.RgStF5
/-!
# Package 8, file 6: 8b. Analyticity of the maps 3 to 6
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N j : ℕ} [NeZero L] {n : ℕ} {O : Set (Fin n → ℂ)}
/-- A linear map of the potential in the basis. -/
theorem stH_lin_exp {M : Type*} [AddCommGroup M] [Module ℂ M] {f : st_Pot L N → M} (h : ∀ (a : ℂ) A B, f (a • A + B) = a • f A + f B) (A : st_Pot L N) :
    f A = ∑ p : norm_Site 4 (L ^ N) × sY_Idx 4, A p.1 p.2 • f (stH_e p) := by
  obtain ⟨l, hl⟩ := stH_lin h
  rw [← hl]; conv_lhs => rw [stH_e_sum A]
  rw [map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, hl]
theorem stH_lin_an {A : (Fin n → ℂ) → st_Pot L N} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) {f : st_Pot L N → ℂ}
    (h : ∀ (a : ℂ) A B, f (a • A + B) = a • f A + f B) : AnalyticOnNhd ℂ (fun z => f (A z)) O := by
  rw [show (fun z => f (A z)) = _ from funext fun z => stH_lin_exp h (A z)]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => (hA _ _).mul analyticOnNhd_const
theorem stH_bil_an {A : (Fin n → ℂ) → st_Pot L N} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) {f : st_Pot L N → st_Pot L N → ℂ}
    (h : ∀ (a : ℂ) A B C, f (a • A + B) C = a • f A C + f B C) (h' : ∀ (a : ℂ) A B C, f C (a • A + B) = a • f C A + f C B) :
    AnalyticOnNhd ℂ (fun z => f (A z) (A z)) O := by
  rw [show (fun z => f (A z) (A z)) = _ from funext fun z => stH_lin_exp (f := fun B => f B (A z)) (fun a B C => h a B C _) (A z)]
  refine Finset.analyticOnNhd_fun_sum _ fun p _ => (hA _ _).mul ?_
  exact stH_lin_an hA fun a B C => h' a B C _
theorem stH_Cv_smul (Γ : st_Cov L N) (a : ℂ) (F G : st_Fn L N) : st_Cv Γ (a • F) G = a • st_Cv Γ F G := by
  funext φ
  simp only [st_Cv, st_E, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring
end
section env
variable {E : st_Env} {n : ℕ} {O : Set (Fin n → ℂ)}
theorem stH_Cv_bil (h1a : Spec1a) (hE : E.Ok) (x y : E.Site) (a : ℂ) (A B C : E.Pot) :
    st_Cv E.Γ (st_Vx (a • A + B) x) (st_Vx C y) = a • st_Cv E.Γ (st_Vx A x) (st_Vx C y) + st_Cv E.Γ (st_Vx B x) (st_Vx C y) := by
  have p : ∀ A x, mom_pol 5 (st_Vx A x : E.Fn) := fun A x => (h1a E hE A x).1
  have e : st_Vx (a • A + B) x = ∑ i : Bool, (if i then a • st_Vx A x else st_Vx B x) := by
    rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [st_Vx_add]; congr 1; funext φ; simp only [st_Vx, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  have ps : a • st_Vx A x = st_Vx (a • A) x := by funext φ; simp only [st_Vx, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  rw [e, stF_Cv_sum_left E.Γ univ (p C y) (fun i : Bool => if i then a • st_Vx A x else st_Vx B x) (fun i => by cases i <;> simp [ps, p]), Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, stH_Cv_smul]
/-- `Cov[θA(s);θA(t)]` is analytic in the coefficients. -/
theorem stH_Cv_an (h1a : Spec1a) (hE : E.Ok) {A : (Fin n → ℂ) → E.Pot} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) (s t : Finset E.Site) (φ : E.Fld) :
    AnalyticOnNhd ℂ (fun z => st_Cv E.Γ (st_VX (A z) s) (st_VX (A z) t) φ) O := by
  simp only [stF_Cv_VX h1a hE, Finset.sum_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun x _ => Finset.analyticOnNhd_fun_sum _ fun y _ => ?_
  refine stH_bil_an hA (f := fun A B => st_Cv E.Γ (st_Vx A x) (st_Vx B y) φ) (fun a A B C => ?_) fun a A B C => ?_
  · rw [stH_Cv_bil h1a hE]; rfl
  · rw [stF_Cv_symm, stH_Cv_bil h1a hE, stF_Cv_symm _ _ (st_Vx C x), stF_Cv_symm _ _ (st_Vx C x)]; rfl
theorem stH_vpi_an (h1a : Spec1a) (hE : E.Ok) {A : (Fin n → ℂ) → E.Pot} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) (B : E.Bp) (X) (φ : E.Fld) :
    AnalyticOnNhd ℂ (fun z => st_vpi E.Γ (A z) B X φ) O := by
  unfold st_vpi st_Vb
  split_ifs
  · exact (analyticOnNhd_const.mul (stH_Cv_an h1a hE hA _ _ φ)).neg
  · exact analyticOnNhd_const.mul (stH_Cv_an h1a hE hA _ _ φ)
  · exact analyticOnNhd_const
/-- `U` is analytic. -/
theorem stH_fU_an (h1g : Spec1g) (h2a : Spec2a) (hE : E.Ok) {A : (Fin n → ℂ) → E.Pot} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) :
    ∀ x S, AnalyticOnNhd ℂ (fun z => E.fU (A z) x S) O := fun x S => by
  have h := fun a A B C => h1g E hE E.w E.Γ (h2a E hE).2.1 (h2a E hE).1 a A B C
  refine (stH_lin_an hA (f := fun B => st_EV E.Γ B x S) fun a A B => ?_).sub (stH_bil_an hA (f := fun A B => st_PPb E.w E.Γ A B x S) (fun a A B C => ?_) fun a A B C => ?_)
  · rw [(h a A B B).2.2.2.2]; rfl
  · rw [(h a A B C).2.2.1]; rfl
  · rw [(h a A B C).2.2.2.1]; rfl
/-- `W_{w+Γ}`. -/
theorem stH_Wfacts' (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) :
    (∀ (a : ℂ) (A B C : E.Pot), st_Wb (E.w + E.Γ) (a • A + B) C = a • st_Wb (E.w + E.Γ) A C + st_Wb (E.w + E.Γ) B C ∧
      st_Wb (E.w + E.Γ) C (a • A + B) = a • st_Wb (E.w + E.Γ) C A + st_Wb (E.w + E.Γ) C B) ∧ ∀ (A A' : E.Pot) x, ContDiff ℝ ∞ (st_Wb (E.w + E.Γ) A A' x) :=
  ⟨fun a A B C => by
    obtain ⟨u, v, -⟩ := h1g E hE (E.w + E.Γ) E.Γ ((h2a E hE).2.1.add (h2a E hE).1) (h2a E hE).1 a A B C
    exact ⟨u, v⟩, fun A A' x => (h2e E hE A A' x).2.2.2.smooth⟩
theorem stH_ext_an {i : ℕ} {K : (Fin n → ℂ) → Finset (st_Blk E.L E.N i) → ℂ}
    (hK : ∀ X, Conn (st_G E.L E.N i) X → AnalyticOnNhd ℂ (fun z => K z X) O) (X) : AnalyticOnNhd ℂ (fun z => ext (st_G E.L E.N i) (K z) X) O := by
  classical
  unfold ext
  exact Finset.analyticOnNhd_fun_prod _ fun W hW => hK W (mem_filter.1 hW).2.1

/-- An integrable majorant of `Sup`, for all `ζ`. -/
theorem stH_dom {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) : st_lvl0 fun E _ => ∀ (Y : Finset E.Bk) (φ : E.Fld), ∃ g : EuclideanSpace ℝ E.Site → ℝ,
    Integrable g (st_P E.Γ) ∧ (∀ ζ, 0 ≤ g ζ) ∧ ∀ ζ, E.Sup q r Y φ (WithLp.ofLp ζ) ≤ ENNReal.ofReal (g ζ) := stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨L₀, H⟩ := stE_W_int P Nc hNc (show 0 ≤ 2 * q + 1 by linarith) hr
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ κ hκ.le
  refine ⟨1, le_rfl, L₀, fun _ l => gs l, fun _ l => hgs l, ?_⟩
  intro E hE h1 h2 h3 h4 hL hg Y φ
  have hs := (Hg E hE h3 hg).1
  rw [← h4] at hs
  exact ⟨_, (H E hE h1 h2 hL Y).const_mul (E.R true (2 * q) Y φ), fun ζ => mul_nonneg (stE_RcG_pos _ _ _ _ _).le (stE_W_nn _ _ _ _ _),
    fun ζ => stE_Sup_le hE hs r hq Y φ _⟩
end env
theorem stH_val_le {E : st_Env} {s : Bool} {F : E.Fn} {φ : E.Fld} {M g : ℝ} {S : ℝ≥0∞} (hM : 0 ≤ M) (hg : 0 ≤ g) (h : E.T' s F φ ≤ ENNReal.ofReal M * S)
    (h' : S ≤ ENNReal.ofReal g) : ‖F φ‖ ≤ M * g := by
  have h1 := (norm_enorm_le_T _ F φ).trans (h.trans (mul_le_mul_right h' _))
  rw [← ENNReal.ofReal_mul hM, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hg)] at h1
  exact h1
/-- One term of Map 3. -/
theorem stH_m3_an {E : st_Env} {n : ℕ} {O : Set (Fin n → ℂ)} (hO : IsOpen O) {A : (Fin n → ℂ) → E.Pot} {k : (Fin n → ℂ) → E.Act} (X Y W) (φ : E.Fld)
    (aIt : ∀ b, AnalyticOnNhd ℂ (fun z => E.fIt (A z) b φ) O) (aH : ∀ ζ : E.Fld, AnalyticOnNhd ℂ (fun z => stF_H (A z) (k z) Y W φ ζ) O)
    (hi : ∀ z ∈ O, Integrable (fun ζ => stF_H (A z) (k z) Y W φ (WithLp.ofLp ζ)) (st_P E.Γ)) {M : ℝ} {g : EuclideanSpace ℝ E.Site → ℝ} (hg : Integrable g (st_P E.Γ))
    (hb : ∀ z ∈ O, ∀ ζ : EuclideanSpace ℝ E.Site, ‖stF_H (A z) (k z) Y W φ (WithLp.ofLp ζ)‖ ≤ M * g ζ) : AnalyticOnNhd ℂ (fun z => E.m3 (A z) (k z) X Y W φ) O := by
  simp only [stF_m3_eq]
  exact (Finset.analyticOnNhd_fun_prod _ fun b _ => aIt b).mul (stH_int_an hO (fun z hz => (hi z hz).aestronglyMeasurable) (fun ζ => aH _) (hg.const_mul M) hb)
/-- The factors of Map 3. -/
theorem stH_facs_an (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) {n : ℕ} {O : Set (Fin n → ℂ)} (hO : IsOpen O) {A : (Fin n → ℂ) → E.Pot}
    (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) : (∀ (b : E.Bk) (φ : E.Fld), AnalyticOnNhd ℂ (fun z => E.fIt (A z) b φ) O) ∧
    ∀ (b : E.Bk) (φ : E.Fld), AnalyticOnNhd ℂ (fun z => st_I E.w (A z) b φ) O := by
  obtain ⟨hl, hs⟩ := stH_Wfacts h1g h2a h2e E hE
  obtain ⟨hl', hs'⟩ := stH_Wfacts' h1g h2a h2e hE
  have aU := stH_fU_an h1g h2a hE hA
  exact ⟨fun b φ => (stH_I_An (m := 0) hl' hs' hO aU b).an, fun b φ => (stH_I_An (m := 0) hl hs hO hA b).an⟩
theorem stH_H_an (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) {n : ℕ} {O : Set (Fin n → ℂ)} (hO : IsOpen O) {A : (Fin n → ℂ) → E.Pot}
    {k : (Fin n → ℂ) → E.Act} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O)
    (hk : ∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z => k z X φ) O) (Y W : Finset E.Bk) (φ ζ : E.Fld) :
    AnalyticOnNhd ℂ (fun z => stF_H (A z) (k z) Y W φ ζ) O := by
  obtain ⟨u, v⟩ := stH_facs_an h1g h2a h2e hE hO hA
  simp only [stF_H, st_Env.dI, ← st_ext_eval]
  exact (Finset.analyticOnNhd_fun_prod _ fun b _ => (v b _).sub (u b φ)).mul (stH_ext_an (fun X hX => hk X hX _) W)
/-- The maps 4 to 6, once Map 3 is analytic. -/
theorem stH_fp_an (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) {n : ℕ} {O : Set (Fin n → ℂ)} (hO : IsOpen O) {A : (Fin n → ℂ) → E.Pot}
    {k : (Fin n → ℂ) → E.Act} (hA : ∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) (φ : E.Fld)
    (a3 : ∀ X, Conn E.Gp X → AnalyticOnNhd ℂ (fun z => E.f3 (A z) (k z) X φ) O) (γ : ℂ) (X) :
    AnalyticOnNhd ℂ (fun z => E.f4 (A z) (k z) X φ) O ∧ AnalyticOnNhd ℂ (fun z => E.fp γ (A z) (k z) X φ) O := by
  obtain ⟨hl', hs'⟩ := stH_Wfacts' h1g h2a h2e hE
  have aU := stH_fU_an h1g h2a hE hA
  have aIB : ∀ (B : E.Bp), AnalyticOnNhd ℂ (fun z => E.fItB (A z) B φ) O := fun B => by
    simp only [st_Env.fItB, Finset.prod_apply]; exact Finset.analyticOnNhd_fun_prod _ fun b _ => (stH_facs_an h1g h2a h2e hE hO hA).1 b φ
  have a4 : ∀ X, AnalyticOnNhd ℂ (fun z => E.f4 (A z) (k z) X φ) O := fun X => by
    simp only [st_Env.f4, stH_Rp_eval]
    exact stH_Rp_an (fun B => aIB B) (fun Y hY => a3 Y hY) (fun B Y => stH_vpi_an h1a hE hA B Y φ) X
  have aIp : ∀ (B : E.Bp), AnalyticOnNhd ℂ (fun z => st_I (E.w + E.Γ) (E.fU (A z)) B φ) O := fun B => (stH_I_An (m := 0) hl' hs' hO aU B).an
  have a5 : ∀ X, AnalyticOnNhd ℂ (fun z => E.f5 (A z) (k z) X φ) O := fun X => by
    simp only [st_Env.f5, ← st_circ_eval]
    exact stH_circ_an (I := fun z B => (E.fItB (A z) B - st_I (E.w + E.Γ) (E.fU (A z)) B) φ) (fun B => (aIB B).sub (aIp B)) (fun Y _ => a4 Y) X
  have aC : ∀ x S, AnalyticOnNhd ℂ (fun z => st_cst (E.fU (A z)) x S) O := fun x S => by
    unfold st_cst; split_ifs
    · exact aU x one
    · exact analyticOnNhd_const
  have aV : ∀ x S, AnalyticOnNhd ℂ (fun z => E.fV γ (A z) x S) O := fun x S => ((aU x S).sub (aC x S)).sub analyticOnNhd_const
  have aD : ∀ (B : E.Bp), AnalyticOnNhd ℂ (fun z => E.fD γ (A z) B φ) O := fun B =>
    ((stH_VX_An (m := 0) (φ₀ := φ) hO aV (st_bl B)).an.neg.cexp).mul ((stH_WB_An (m := 0) hl' hs' hO aU B).an.sub (stH_WB_An (m := 0) hl' hs' hO aV B).an)
  have aK : ∀ X, AnalyticOnNhd ℂ (fun z => E.fKt γ (A z) (k z) X φ) O := fun X =>
    ((stH_VX_An (m := 0) (φ₀ := φ) (V := fun z => st_cst (E.fU (A z)) + st_gN γ) hO (fun x S => (aC x S).add analyticOnNhd_const) (st_sites X)).an.cexp).mul (a5 X)
  refine ⟨a4 X, ?_⟩
  simp only [st_Env.fp, ← st_circ_eval]
  exact stH_circ_an (fun B => aD B) (fun Y _ => aK Y) X
/-- 8b. -/
theorem st_8b (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h7b : Spec7b) (h7p : Spec7p) : Spec8b := by
  obtain ⟨q, r, hq, hr, h7p⟩ := h7p
  refine st_lvl3_imp ?_ (st_lvl3_and h7b (st_lvl23 (st_lvl12 (st_lvl1_and (st_lvl01 (stH_dom hq hr)) h7p))))
  rintro E hE C hC ⟨⟨_, _, _, F⟩, _, _, _, ⟨_, _, _, D⟩, _, _, _, H⟩ n O l γ A k hO hz hA hk
  have a3 : ∀ X (φ : E.Fld), AnalyticOnNhd ℂ (fun z => E.f3 (A z) (k z) X φ) O := fun X φ => by
    have e : ∀ z ∈ O, (∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X), ∑ W ∈ Y.powerset, E.m3 (A z) (k z) X Y W) φ = E.f3 (A z) (k z) X φ := fun z hzO => by
      rw [stF_f3_eq (A z) (k z) X fun Y W hY hW => (F l γ _ _ (hz z hzO).1 (hz z hzO).2 X Y W hY hW).2]
    refine AnalyticOnNhd.congr hO ?_ e
    simp only [Finset.sum_apply]
    refine Finset.analyticOnNhd_fun_sum _ fun Y hY => Finset.analyticOnNhd_fun_sum _ fun W hW => ?_
    have hY' := (mem_filter.1 hY).2
    have hW' := mem_powerset.1 hW
    obtain ⟨⟨M, m1, m2, m3⟩, -⟩ := H l Y W hW'
    obtain ⟨g, g1, g2, g3⟩ := D Y φ
    refine stH_m3_an hO X Y W φ (fun b => (stH_facs_an h1g h2a h2e hE hO hA).1 b φ) (fun ζ => stH_H_an h1g h2a h2e hE hO hA hk Y W φ ζ)
      (fun z hzO => (F l γ _ _ (hz z hzO).1 (hz z hzO).2 X Y W hY' hW').2 φ) g1 (M := M φ) fun z hzO ζ => ?_
    have h1 := (m3 γ (A z) (k z) (hz z hzO).1 (hz z hzO).2).2 φ (WithLp.ofLp ζ)
    have h2 := stH_val_le (m2 φ) (g2 ζ) h1 (g3 ζ)
    unfold stF_H; exact h2
  exact fun X _ φ => ⟨a3 X φ, (stH_fp_an h1a h1g h2a h2e hE hO hA φ (fun X _ => a3 X φ) γ X).2⟩
end Rg
