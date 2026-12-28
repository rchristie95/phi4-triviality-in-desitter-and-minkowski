import FixedCoupling.RgStF6b
import FixedCoupling.RgStF5
/-! # Package 6: 6h, symmetry of `W`, `P`, `E₊θV`, `Q`, `K⁽²⁾` -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section pots
variable {E : st_Env} (T : sY_Sym 4)
theorem stF_E_R (h5d : Spec5d) (hE : E.Ok) (F : E.Fn) : st_E E.Γ (stF_th T F) = stF_th T (st_E E.Γ F) := by
  funext φ
  exact (h5d E hE fun ζ => F ((stF_R T φ) + ζ)).2 T
theorem stF_Cv_R (h5d : Spec5d) (hE : E.Ok) (F G : E.Fn) : st_Cv E.Γ (stF_th T F) (stF_th T G) = stF_th T (st_Cv E.Γ F G) := by
  unfold st_Cv
  rw [← map_mul, stF_E_R T h5d hE, stF_E_R T h5d hE, stF_E_R T h5d hE, ← map_mul, map_sub]
theorem stF_Wb_FC {L N : ℕ} [NeZero L] (C : st_Cov L N) (A A' : st_Pot L N) (x) : st_FC C (st_Vx A x) (st_VX A' univ) =
    (2 : ℂ) • st_Wb C A A' x + st_Vx (fun _ => st_locx x (st_FC C (st_Vx A x) (st_VX A' univ))) x := by
  rw [st_Wb, smul_smul, st_oml]; norm_num
/-- `W` commutes with the symmetries. -/
theorem stF_W_sym (h1a : Spec1a) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : st_CovInv C) {V V' : E.Pot} (hV : st_SymV T V V') (x : E.Site)
    (hW : ContDiff ℝ ∞ (st_Wb C V V x)) (hd : norm_Dep (st_Wb C V V x) (stF_near x)) : st_W C V' (st_act T x) = stF_th T (st_W C V x) := by
  have hv := (h1a E hE (fun _ => st_locx x (st_FC C (st_Vx V x) (st_VX V univ))) x)
  have hv2 : st_Reg _ (stF_near x) := stF_Reg_mono hv.2 fun y hy => stF_nb_near hE (by norm_num) x (stF_near_nb hE.sc.hj.le hy)
  have s : ContDiff ℝ ∞ (st_FC C (st_Vx V x) (st_VX V univ)) := by
    rw [stF_Wb_FC]; exact (contDiff_const.mul hW).add hv.1.1
  have d : norm_Dep (st_FC C (st_Vx V x) (st_VX V univ)) (stF_near x) := by
    rw [stF_Wb_FC]; intro φ ψ h
    simp only [Pi.add_apply, Pi.smul_apply, hd φ ψ h, hv2.dep φ ψ h]
  unfold st_W st_Wb
  rw [stF_SymV_Vx T hV, stF_SymV_univ T hV, stF_FC_R T hC, stF_oml_act T s d, stF_th_smul]
theorem stF_Cvx_reg (h1a : Spec1a) (h2a : Spec2a) (h5d : Spec5d) (hE : E.Ok) (A : E.Pot) (x : E.Site) :
    st_Reg (st_Cv E.Γ (st_Vx A x) (st_VX A univ)) (st_nb 15 (st_bk (E.j + 1) x : E.Bp)) := by
  have hj : E.j + 1 ≤ E.N := hE.sc.hj.le
  have hΓ := (h2a E hE).1
  rw [st_VX, stF_Cv_sum_right E.Γ _ (h1a E hE A x).1 (st_Vx A) fun y => (h1a E hE A y).1]
  refine stF_Reg_sum _ _ fun y _ => ?_
  by_cases h : y ∈ st_nb 1 (st_bk (E.j + 1) x : E.Bp)
  · have rx := h1a E hE A x
    have ry := h1a E hE A y
    have dx := stF_dep_mono (stF_Vx_reg h1a hE hj A x).dep (stF_nb_mono (by norm_num : 1 ≤ 15) _)
    have dy : norm_Dep (st_Vx A y) (st_nb 15 (st_bk (E.j + 1) x : E.Bp)) :=
      stF_dep_mono (stF_Vx_reg h1a hE hj A y).dep ((stF_nb_box hj ((st_mem_nb hj 1).1 h)).trans (stF_nb_mono (by norm_num) _))
    have exy : ∀ φ, (st_Vx A x * st_Vx A y) (-φ) = (st_Vx A x * st_Vx A y) φ := fun φ => by simp [rx.2.even φ, ry.2.even φ]
    refine ⟨?_, fun φ => ?_, stF_Cv_dep dx dy⟩
    · exact (stF_E_smooth hΓ (stF_pol_mul rx.1 ry.1 (by norm_num))).sub
        ((stF_E_smooth hΓ (stF_pol_le rx.1 (by norm_num))).mul (stF_E_smooth hΓ (stF_pol_le ry.1 (by norm_num))))
    · simp only [st_Cv, Pi.sub_apply, Pi.mul_apply]
      rw [stF_E_even h5d hE exy, stF_E_even h5d hE rx.2.even, stF_E_even h5d hE ry.2.even]
  · rw [stF_Cv_far h1a h2a hE A A h]; exact stF_Reg_zero
theorem stF_EV_sym (h1a : Spec1a) (h2a : Spec2a) (h5d : Spec5d) (hE : E.Ok) {V V' : E.Pot} (hV : st_SymV T V V') :
    st_SymV T (st_EV E.Γ V) (st_EV E.Γ V') := fun x S => by
  unfold st_EV
  rw [stF_SymV_Vx T hV, stF_E_R T h5d hE]
  refine stF_locx_act T (stF_E_smooth (h2a E hE).1 (stF_pol_le (h1a E hE V x).1 (by norm_num))) ?_ S
  exact stF_E_dep (stF_dep_mono (stF_Vx_reg h1a hE hE.sc.hj.le V x).dep (stF_nb_near hE (by norm_num) x))
theorem stF_nbj_near (hE : E.Ok) (x : E.Site) : st_nb 15 (st_bk E.j x : E.Bk) ⊆ stF_near x := fun y hy =>
  stF_nb_near hE (k := 1) (by norm_num) x (by
    have := stF_nb_up hE.sc.hj.le (k := 15) (m := 1) (by have := hE.sc.hL; omega) _ hy
    rwa [st_up_bk hE.sc.hj.le] at this)
theorem stF_PP_sym (h1a : Spec1a) (h2a : Spec2a) (h2e : Spec2e) (h5d : Spec5d) (hE : E.Ok) {V V' : E.Pot} (hV : st_SymV T V V') :
    st_SymV T (st_PP E.w E.Γ V) (st_PP E.w E.Γ V') := fun x S => by
  have h2 := h2e E hE V V x
  have hW := stF_W_sym T h1a hE (h2a E hE).2.2.2.1 hV x h2.1.1 (stF_dep_mono h2.2.2.1.dep (stF_nbj_near hE x))
  have hC := stF_Cvx_reg h1a h2a h5d hE V x
  unfold st_W at hW
  unfold st_PP st_PPb
  rw [hW, stF_SymV_Vx T hV, stF_SymV_univ T hV, stF_E_R T h5d hE, stF_Cv_R T h5d hE, ← stF_th_smul, ← map_add]
  refine stF_locx_act T ((stF_E_smooth (h2a E hE).1 (stF_pol_le h2.1 (by norm_num))).add (stF_Reg_smul _ hC).smooth) ?_ S
  intro φ ψ h
  have h' := stF_dep_mono (stF_Reg_smul (1 / 2 : ℂ) hC).dep (stF_nb_near hE le_rfl x) φ ψ h
  have h'' := stF_E_dep (Γ := E.Γ) (stF_dep_mono h2.2.2.1.dep (stF_nbj_near hE x)) φ ψ h
  dsimp only; rw [h', h'']
theorem stF_SymV_sub {L N : ℕ} {V V' A A' : st_Pot L N} (h : st_SymV T V V') (h' : st_SymV T A A') : st_SymV T (V - A) (V' - A') := fun x S => by
  simp only [Pi.sub_apply, h x S, h' x S]; ring
theorem stF_gN_sym {L N : ℕ} (γ : ℂ) : st_SymV T (st_gN γ : st_Pot L N) (st_gN γ) := fun x S => by
  have hs := fun μ => T.s_sq μ
  cases S with
  | one => simp [st_gN, sY_Sym.lab, sY_Sym.sg]
  | two => simp [st_gN, sY_Sym.lab, sY_Sym.sg]
  | four => simp [st_gN, sY_Sym.lab, sY_Sym.sg]
  | d1 μ => simp [st_gN, sY_Sym.lab, sY_Sym.sg]
  | dd p =>
    have e : (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.1 = (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.2 ↔ p.1.1 = p.1.2 := by
      unfold sY_sP; split_ifs <;> simp [eq_comm]
    simp only [st_gN, sY_Sym.lab, sY_Sym.sg, e]
    split_ifs with h
    · rw [h, hs]; simp
    · simp
  | gg p =>
    have e : (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.1 = (sY_sP (T.σ p.1.1) (T.σ p.1.2)).1.2 ↔ p.1.1 = p.1.2 := by
      unfold sY_sP; split_ifs <;> simp [eq_comm]
    simp only [st_gN, sY_Sym.lab, sY_Sym.sg, e]
    split_ifs with h
    · rw [h, hs]; simp
    · simp
end pots

section germ
variable {L N j : ℕ} [NeZero L]
theorem stF_W_zero (w : st_Cov L N) (V : st_Pot L N) (x) : st_W w V x 0 = 0 := by
  have h : ∀ c : sY_Idx 4 → ℂ, st_Vx (L := L) (N := N) (fun _ => c) x 0 = c one := fun c => by
    unfold st_Vx
    rw [sum_eq_single one]
    · simp [st_mon]
    · intro S _ hS; cases S <;> simp [st_mon, st_D, st_L] at hS ⊢
    · simp
  simp [st_W, st_Wb, st_oml, h, st_locx, st_loc]
theorem stF_I_ne (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) : st_I w V b 0 ≠ 0 := by
  have : st_WB w V b 0 = 0 := by simp only [st_WB, Finset.sum_apply]; exact sum_eq_zero fun x _ => stF_W_zero w V x
  simp [st_I, this]
theorem stF_KI_germ {Y : Set (norm_Site 4 (L ^ N))} {w : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j} {X : Finset (st_Blk L N j)}
    (hK : st_Reg (K X) Y) (hI : ∀ b ∈ X, st_Reg (st_I w V b) Y) : st_Germ (st_KI w V K X) Y := by
  have hP : st_Reg (∏ b ∈ X, st_I w V b) Y := stF_Reg_prod _ _ hI
  have e : st_KI w V K X = fun φ => K X φ / (∏ b ∈ X, st_I w V b) φ := by funext φ; simp [st_KI]
  rw [e]
  refine ⟨?_, fun φ => by rw [hK.even, hP.even], fun φ ψ h => by rw [hK.dep φ ψ h, hP.dep φ ψ h]⟩
  have h0 : (∏ b ∈ X, st_I w V b) 0 ≠ 0 := by rw [Finset.prod_apply]; exact prod_ne_zero_iff.2 fun b _ => stF_I_ne w V b
  filter_upwards [hP.smooth.continuous.continuousAt.eventually_ne h0] with φ h
  simp only [div_eq_mul_inv]
  exact hK.smooth.contDiffAt.mul (hP.smooth.contDiffAt.inv h)
end germ
end Rg
