import FixedCoupling.RgStC5
import FixedCoupling.RgStC3b
import FixedCoupling.RgStF4c
import FixedCoupling.RgStF2
/-!
# Package 3, part 6: tools for the bounds of `Q` and `J`
* `stC_T_exp_sub`: `‖e^F - 1‖_T ≤ 2 a e^a` for `‖F‖_T ≤ a`. `stC_T_prod_sub`: difference of two products.
* `stC_card_small`, `stC_nv_sum`: at most `N₀` small polymers contain a block; norm of `∑_X A_X`, `A_X` supported on `X`.
* `stC_K_small`: `‖K(X)‖_{ℓ,T(0)} ≤ ‖K‖` for small `X`. `stC_LocX_lin`, `stC_KI_germ`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

section norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E)

theorem stC_T_sub_const {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℂ) (φ : E) :
    norm_T p (fun y => F y - c) φ + ‖F φ‖ₑ = norm_T p F φ + ‖F φ - c‖ₑ := by
  have h : ∀ n, norm_A p (fun y => F y - c) (n + 1) φ = norm_A p F (n + 1) φ := fun n => by
    have : iteratedFDeriv ℝ (n + 1) (fun y => F y - c) φ = iteratedFDeriv ℝ (n + 1) F φ := by
      have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n + 1) (f := F) (g := fun _ => c) (x := φ) (hF.contDiffAt.of_le (con_le _)) contDiffAt_const
      rw [show (fun y => F y - c) = F - fun _ => c from rfl, h1, iteratedFDeriv_const_of_ne (by omega)]; simp
    simp only [norm_A, norm_D, this]
  rw [norm_T, norm_T, tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' (f := fun n => norm_A p F n φ) CompleteLattice.summable]
  simp only [h, norm_A_zero]; ring

theorem stC_T_exp_sub {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (φ : E) {a : ℝ} (ha : 0 ≤ a) (h : norm_T p F φ ≤ ENNReal.ofReal a) :
    norm_T p (fun y => Complex.exp (F y) - 1) φ ≤ ENNReal.ofReal (2 * a * Real.exp a) := by
  have hE : ContDiff ℝ ∞ fun y => Complex.exp (F y) := Complex.contDiff_exp.comp hF
  have ht : norm_T p F φ ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := norm_T_exp p hF φ ht
  have h2 : (norm_T p F φ).toReal ≤ a := ENNReal.toReal_le_of_le_ofReal ha h
  have h3 : ‖F φ‖ ≤ (norm_T p F φ).toReal := by
    have := ENNReal.toReal_mono ht (norm_enorm_le_T p F φ); rwa [toReal_eNorm] at this
  have key := stC_T_sub_const p hE 1 φ
  have hv : ‖Complex.exp (F φ)‖ = Real.exp (F φ).re := Complex.norm_exp _
  set u := (norm_T p F φ).toReal - ‖F φ‖ with hu
  have hu0 : 0 ≤ u := by linarith
  have hre : (F φ).re ≤ ‖F φ‖ := Complex.re_le_norm _
  -- the zeroth order
  have h5 : ‖Complex.exp (F φ) - 1‖ ≤ a * Real.exp a := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp (F φ) 1).trans' (by simp) |>.trans ?_
    rw [pow_one]
    have : ‖F φ‖ ≤ a := h3.trans h2
    gcongr
  have h6 : Real.exp ((F φ).re + (norm_T p F φ).toReal - ‖F φ‖) ≤ Real.exp (F φ).re + a * Real.exp a := by
    have e1 : (F φ).re + (norm_T p F φ).toReal - ‖F φ‖ = (F φ).re + u := by rw [hu]; ring
    rw [e1, Real.exp_add]
    have e2 : Real.exp u ≤ 1 + u * Real.exp u := by
      have := Real.add_one_le_exp (-u)
      rw [Real.exp_neg] at this
      have hp := Real.exp_pos u
      have : (-u + 1) * Real.exp u ≤ 1 := by
        calc _ ≤ (Real.exp u)⁻¹ * Real.exp u := by gcongr
          _ = 1 := inv_mul_cancel₀ hp.ne'
      linarith
    have e3 : Real.exp (F φ).re * Real.exp u ≤ Real.exp a := by rw [← Real.exp_add]; gcongr; linarith
    have e4 : u ≤ a := by have := norm_nonneg (F φ); linarith
    calc Real.exp (F φ).re * Real.exp u ≤ Real.exp (F φ).re * (1 + u * Real.exp u) := by gcongr
      _ = Real.exp (F φ).re + u * (Real.exp (F φ).re * Real.exp u) := by ring
      _ ≤ _ := by gcongr
  have h7 : norm_T p (fun y => Complex.exp (F y) - 1) φ + ENNReal.ofReal (Real.exp (F φ).re) ≤
      ENNReal.ofReal (2 * a * Real.exp a) + ENNReal.ofReal (Real.exp (F φ).re) := by
    have e1 : ENNReal.ofReal (Real.exp (F φ).re) = ‖Complex.exp (F φ)‖ₑ := by rw [← hv, ofReal_norm]
    have e2 : ‖Complex.exp (F φ) - 1‖ₑ ≤ ENNReal.ofReal (a * Real.exp a) := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h5
    have h0 : 0 ≤ a * Real.exp a := by positivity
    conv_lhs => rw [e1]
    rw [key]
    refine (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal h6)) e2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h7

theorem stC_T_mul {F G : E → ℂ} {φ : E} (hF : ContDiffAt ℝ ∞ F φ) (hG : ContDiffAt ℝ ∞ G φ) {a b : ℝ} (ha : 0 ≤ a)
    (h1 : norm_T p F φ ≤ ENNReal.ofReal a) (h2 : norm_T p G φ ≤ ENNReal.ofReal b) : norm_T p (F * G) φ ≤ ENNReal.ofReal (a * b) :=
  (st_T_germ_mul p hF hG).trans ((mul_le_mul' h1 h2).trans (le_of_eq (ENNReal.ofReal_mul ha).symm))
theorem stC_T_add {F G : E → ℂ} {φ : E} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : norm_T p F φ ≤ ENNReal.ofReal a) (h2 : norm_T p G φ ≤ ENNReal.ofReal b) : norm_T p (F + G) φ ≤ ENNReal.ofReal (a + b) :=
  (norm_T_add_le p hF hG φ).trans ((add_le_add h1 h2).trans (le_of_eq (ENNReal.ofReal_add ha hb).symm))

theorem stC_T_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) {F G : ι → E → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (φ : E)
    {A D : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D) (h1 : ∀ i ∈ s, norm_T p (F i) φ ≤ ENNReal.ofReal A) (h2 : ∀ i ∈ s, norm_T p (G i) φ ≤ ENNReal.ofReal A)
    (h3 : ∀ i ∈ s, norm_T p (F i - G i) φ ≤ ENNReal.ofReal D) :
    norm_T p (∏ i ∈ s, F i - ∏ i ∈ s, G i) φ ≤ ENNReal.ofReal (s.card * A ^ s.card * D) := by
  have cF : ∀ t : Finset ι, ContDiff ℝ ∞ (∏ i ∈ t, F i) := fun t => by
    have : (∏ i ∈ t, F i) = fun y => ∏ i ∈ t, F i y := by funext y; simp
    rw [this]; exact contDiff_prod fun i _ => hF i
  have cG : ∀ t : Finset ι, ContDiff ℝ ∞ (∏ i ∈ t, G i) := fun t => by
    have : (∏ i ∈ t, G i) = fun y => ∏ i ∈ t, G i y := by funext y; simp
    rw [this]; exact contDiff_prod fun i _ => hG i
  have hA0 : 0 ≤ A := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sub_self]
    exact ((norm_T_const p (0 : ℂ) φ).trans (by simp)).le.trans zero_le
  | insert a s ha ih =>
    have i1 := ih (fun i hi => h1 i (mem_insert_of_mem hi)) (fun i hi => h2 i (mem_insert_of_mem hi)) fun i hi => h3 i (mem_insert_of_mem hi)
    have i2 : norm_T p (∏ i ∈ s, G i) φ ≤ ENNReal.ofReal (A ^ s.card) := by
      have e : (∏ i ∈ s, G i) = fun y => ∏ i ∈ s, G i y := by funext y; simp
      rw [e]
      refine (norm_T_prod_le p s (fun i _ => hG i) φ).trans ((prod_le_prod fun i hi => h2 i (mem_insert_of_mem hi)).trans ?_)
      rw [prod_const, ENNReal.ofReal_pow hA0]
    have e : ∏ i ∈ insert a s, F i - ∏ i ∈ insert a s, G i = F a * (∏ i ∈ s, F i - ∏ i ∈ s, G i) + (F a - G a) * ∏ i ∈ s, G i := by
      rw [prod_insert ha, prod_insert ha]; ring
    rw [e, card_insert_of_notMem ha]
    have cd := (cF s).sub (cG s)
    refine (stC_T_add p ((hF a).mul cd) (((hF a).sub (hG a)).mul (cG s)) (a := A * (s.card * A ^ s.card * D)) (b := D * A ^ s.card) (by positivity) (by positivity)
      (stC_T_mul p (hF a).contDiffAt cd.contDiffAt hA0 (h1 a (mem_insert_self _ _)) i1)
      (stC_T_mul p ((hF a).sub (hG a)).contDiffAt (cG s).contDiffAt hD (h3 a (mem_insert_self _ _)) i2)).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    have : A ^ s.card ≤ A ^ (s.card + 1) := pow_le_pow_right₀ hA (by omega)
    calc A * (s.card * A ^ s.card * D) + D * A ^ s.card = s.card * A ^ (s.card + 1) * D + D * A ^ s.card := by rw [pow_succ]; ring
      _ ≤ s.card * A ^ (s.card + 1) * D + D * A ^ (s.card + 1) := by gcongr
      _ = _ := by ring
end norm

section count
variable {L N j : ℕ} [NeZero L]
open Classical in
/-- At most `2^(31^4)` small polymers contain a block. -/
theorem stC_card_small (b : st_Blk L N j) : (univ.filter fun X => Small (st_G L N j) X ∧ b ∈ X).card ≤ 2 ^ (31 ^ 4) := by
  have h : (univ.filter fun X => Small (st_G L N j) X ∧ b ∈ X) ⊆ (bnd_box 15 b).powerset := fun X hX => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
    exact mem_powerset.2 ((bnd_conn_box (bnd_step_torus _) h1.1 h2).trans (bnd_box_mono (by have := h1.2; omega) b))
  refine (card_le_card h).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (bnd_card_box 15 b)
/-- The constant. -/
noncomputable def stC_N0 : ℝ := 2 ^ (31 ^ 4)
theorem stC_N0_one : 1 ≤ stC_N0 := one_le_pow₀ (by norm_num)
attribute [irreducible] stC_N0

open Classical in
/-- Norm of a sum of potentials supported on small polymers. -/
theorem stC_nv_sum {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D) (A : Finset (st_Blk L N j) → st_Pot L N) (hA : ∀ X x S, (st_bk j x : st_Blk L N j) ∉ X → A X x S = 0)
    (hb : ∀ X, Small (st_G L N j) X → st_nV j h (A X) ≤ D) (T : Finset (Finset (st_Blk L N j))) (hT : ∀ X ∈ T, Small (st_G L N j) X) :
    st_nV j h (∑ X ∈ T, A X) ≤ stC_N0 * D := by
  have h1 := stC_N0_one
  refine stC_nv_le (by positivity) hh fun x S => ?_
  have hw : 0 ≤ st_w L j h S := by unfold st_w st_fac; cases S <;> simp only <;> positivity
  have e : (∑ X ∈ T, A X) x S = ∑ X ∈ T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X), A X x S := by
    rw [sum_filter]; simp only [Finset.sum_apply]
    exact sum_congr rfl fun X _ => by split_ifs with hX; exacts [rfl, hA X x S hX]
  have hc : ((T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X)).card : ℝ) ≤ stC_N0 := by
    have : (T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X)).card ≤ 2 ^ (31 ^ 4) := by
      refine (card_le_card fun X hX => ?_).trans (stC_card_small (st_bk j x : st_Blk L N j))
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨mem_univ _, hT X h1, h2⟩
    unfold stC_N0
    exact_mod_cast this
  rw [e]
  calc _ ≤ st_w L j h S * ∑ X ∈ T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X), ‖A X x S‖ := by gcongr; exact norm_sum_le _ _
    _ = ∑ X ∈ T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X), st_w L j h S * ‖A X x S‖ := mul_sum _ _ _
    _ ≤ ∑ X ∈ T.filter (fun X => (st_bk j x : st_Blk L N j) ∈ X), D := sum_le_sum fun X hX => (stC_nv_ge hh _ x S).trans (hb X (hT X (mem_filter.1 hX).1))
    _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

theorem stC_LocX_supp (F : Finset (st_Blk L N j) → st_Fn L N) (X x S) (h : (st_bk j x : st_Blk L N j) ∉ X) : st_LocX X (F X) x S = 0 := by
  simp [st_LocX, h]
theorem stC_LocX_lin (X : Finset (st_Blk L N j)) {F G : st_Fn L N} (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) :
    st_LocX X (a • F + G) = a • st_LocX X F + st_LocX X G := by
  funext x S
  simp only [st_LocX, stC_loc_lin a hF hG, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem stC_K_small {q : st_Prm} {g : ℝ} {K : st_Act L N j} {X : Finset (st_Blk L N j)} (hX : Small (st_G L N j) X) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) 0 ≤ st_nK q 1 g K := by
  have h1 : norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) 0 / ENNReal.ofReal (st_A q 1 X * st_RG q X 0) ≤ st_nl q 1 K :=
    le_iSup_of_le X (le_iSup_of_le hX.1 (le_iSup (fun φ => norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ / ENNReal.ofReal (st_A q 1 X * st_RG q X φ)) 0))
  have h2 : st_A q 1 X = 1 := by
    rw [st_A, wt, bnd_comps_conn hX.1, prod_singleton, Nat.sub_eq_zero_of_le hX.2, pow_zero, Real.one_rpow]
  have h3 : st_RG q X (0 : st_Fld L N) = 1 := by simp [st_RG, norm_G]
  rw [h2, h3, mul_one, ENNReal.ofReal_one, div_one] at h1
  exact h1.trans le_self_add

theorem stC_KI_germ {w : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j} (hK : st_Adm K) {X : Finset (st_Blk L N j)} (hX : Small (st_G L N j) X)
    (hI : ∀ b : st_Blk L N j, st_Reg (st_I w V b : st_Fn L N) (st_nb 15 b : Set (norm_Site 4 (L ^ N)))) (h0 : ∀ b : st_Blk L N j, st_I w V b 0 ≠ 0) :
    st_Germ (fun φ => (∏ b ∈ X, st_I w V b φ)⁻¹) (st_sq X) ∧ st_Germ (st_KI w V K X) (st_sq X) := by
  have hP : st_Reg (∏ b ∈ X, st_I w V b) (st_sq X) := stF_Reg_prod _ _ fun b hb => stF_Reg_mono (hI b) (stF_nb_sq hb)
  have e : (∏ b ∈ X, st_I w V b) = fun φ => ∏ b ∈ X, st_I w V b φ := by funext φ; simp
  rw [e] at hP
  have h1 : st_Germ (fun φ => (∏ b ∈ X, st_I w V b φ)⁻¹) (st_sq X) := by
    refine ⟨?_, fun φ => congrArg _ (hP.even φ), fun φ ψ h => congrArg _ (hP.dep φ ψ h)⟩
    have h2 : ∏ b ∈ X, st_I w V b 0 ≠ 0 := prod_ne_zero_iff.2 fun b _ => h0 b
    filter_upwards [hP.smooth.continuous.continuousAt.eventually_ne h2] with φ hφ
    exact hP.smooth.contDiffAt.inv hφ
  refine ⟨h1, ?_⟩
  have h2 : st_KI w V K X = K X * fun φ => (∏ b ∈ X, st_I w V b φ)⁻¹ := by funext φ; simp [st_KI, div_eq_mul_inv]
  rw [h2]; exact st_Germ_mul (stF_adm_reg hK hX.1).germ h1
end count
end Rg
