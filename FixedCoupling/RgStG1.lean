import FixedCoupling.RgStG2b
import FixedCoupling.RgStF4c
import FixedCoupling.RgStD1c
/-!
# Package 7: 7a, tools and Map 1
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env
open sY_Idx

/-- `e` small depending on the constant and on `ϱ`, `L`, at level 1. -/
theorem stG_lvl1_e {Φ : st_Env → ℝ → Prop} (δ : ℝ → ℝ → ℕ → ℝ) (hδ : ∀ C ρ L, 0 < δ C ρ L) (h : st_lvl1 Φ) : st_lvl1 fun E C => Φ E C ∧ E.e ≤ δ C E.q.ρ E.L :=
  fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨C, hC, ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨min es (δ C ρ L), lt_min h3 (hδ _ _ _), fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, ?_⟩⟩
  obtain ⟨-, a2, -, a4, -, -, a7, -⟩ := hE
  rw [a2, a4, a7]; exact he.trans (min_le_right _ _)

/-- Good potentials form a convex set. -/
theorem stG_Gd_convex {E : st_Env} {c : ℝ} {A A' : E.Pot} (h : E.Gd c A) (h' : E.Gd c A') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.Gd c (((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • A') := by
  have k : 0 ≤ 1 - t := by linarith
  have e : ∀ x, 4 * (((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • A') x four = ((1 - t : ℝ) : ℂ) * (4 * A x four) + ((t : ℝ) : ℂ) * (4 * A' x four) := fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have re : ∀ x, (4 * (((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • A') x four).re = (1 - t) * (4 * A x four).re + t * (4 * A' x four).re := fun x => by
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have no : ∀ x, ‖4 * (((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • A') x four‖ ≤ (1 - t) * ‖4 * A x four‖ + t * ‖4 * A' x four‖ := fun x => by
    rw [e]; refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul (((1 - t : ℝ) : ℂ)), norm_mul ((t : ℝ) : ℂ), Complex.norm_of_nonneg k, Complex.norm_of_nonneg h0]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [re]; nlinarith [mul_le_mul_of_nonneg_left (h.re x) k, mul_le_mul_of_nonneg_left (h'.re x) h0]
  · rw [re]; refine (no x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (h.arg x) k, mul_le_mul_of_nonneg_left (h'.arg x) h0]
  · refine (no x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (h.up x) k, mul_le_mul_of_nonneg_left (h'.up x) h0]
  · refine (stD_nV_add _ _ _ _).trans ?_
    rw [stD_nV_smul, stD_nV_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg k, Real.norm_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left h.nrm k, mul_le_mul_of_nonneg_left h'.nrm h0]

theorem stG_Ba {E : st_Env} {s : Bool} {M : ℝ} {X : Finset E.Bk} {F : E.Fn} : E.Ba s M 1 X F ↔ ∀ φ, E.T' s F φ ≤ ENNReal.ofReal (M * ∏ b ∈ X, E.R s 1 {b} φ) := by
  have : ∀ φ, E.R s 1 X φ = ∏ b ∈ X, E.R s 1 {b} φ := fun φ => by
    cases s
    · simp only [R, Bool.false_eq_true, ite_false, Real.rpow_one, st_RG, norm_G, sum_singleton, Real.exp_sum]
    · simp only [R, ite_true]; rw [stG_RcG_prod]
  unfold Ba; simp only [this]

/-- The activity in the two norms. -/
theorem stG_K_ge {E : st_Env} (hE : E.Ok) {l : ℝ} (l0 : 0 ≤ l) {K : E.Act} (h : st_nK E.q 1 E.g K ≤ ENNReal.ofReal l) (s : Bool) {X} (hX : Conn E.G X) :
    E.Ba s (E.lam s l * st_A E.q 1 X) 1 X (K X) := fun φ => by
  have := stH_nK_ge hE.ρ0 hE.g0 l0 h hX φ
  cases s
  · refine LE.le.trans this.1 (le_of_eq ?_)
    simp only [lam, R, Bool.false_eq_true, ite_false, Real.rpow_one, mul_assoc]
  · refine LE.le.trans this.2 (le_of_eq ?_)
    simp only [lam, R, ite_true, mul_assoc]

theorem stG_ginv {E : st_Env} (hE : E.Ok) (s : Bool) {l : ℝ} (l0 : 0 ≤ l) : (if s then E.g⁻¹ else 1) * l ≤ E.lam s l := by
  unfold lam; split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ l0
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hE.g0 hE.g1 (by norm_num)
  · rw [one_mul]

theorem stG_I_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (V : E.Pot) (b : E.Bk) : ContDiff ℝ ∞ (st_I E.w V b) :=
  ((h6f E hE 0 V (st_up b)).2.2.2.2.2 b).1.smooth

/-- `ofReal(x) T(F) ≤ ofReal y` bounds products with functions of size `K x`. -/
theorem stG_absorb {E : st_Env} {s : Bool} {F G : E.Fn} {φ : E.Fld} (sF : ContDiff ℝ ∞ F) (sG : ContDiff ℝ ∞ G) {K x y : ℝ} (hK : 0 ≤ K)
    (h : E.T' s G φ ≤ ENNReal.ofReal (K * x)) (h' : ENNReal.ofReal x * E.T' s F φ ≤ ENNReal.ofReal y) : E.T' s (F * G) φ ≤ ENNReal.ofReal (K * y) := by
  refine (norm_T_mul_le _ sF sG φ).trans ((mul_le_mul_right h _).trans ?_)
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK, mul_left_comm, mul_comm (norm_T _ _ _)]
  exact mul_le_mul_right h' _

set_option maxHeartbeats 800000 in
/-- **Map 1**, `j ≥ 1`. -/
theorem stG_K1 (h3h : Spec3h) (h4e : Spec4e) (h6f : Spec6f) : st_lvl1 fun E C =>
    1 ≤ E.j → ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → E.Gd E.c V → ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s l * st_A E.q (1 - 1 / 5000) X) 1 X (st_K1 E.w V K X) := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and (h4e 0) (h4e 4))) h3h
  have a1 := stG_rho (fun C _ => 4 * C) (c := 1 / 5000) (by norm_num) a0
  have a2 := stG_lvl1_e (fun C ρ _ => if 0 < C ∧ 0 < ρ then ρ ^ (4 * (1 : ℝ) * (31 ^ 4 : ℕ)) / (17 * C ^ 17) else 1) (fun C ρ _ => by
    by_cases h : 0 < C ∧ 0 < ρ
    · rw [ite_eq_left h]; obtain ⟨h1, h2⟩ := h; positivity
    · rw [ite_eq_right h]; exact one_pos) a1
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => (4 * C) ^ 16 * (18 * C ^ 17)) (fun _ _ _ _ _ _ _ _ C h =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith [one_le_pow₀ (n := 17) h])) ?_ a2
  rintro E hE C hC ⟨⟨⟨⟨D, d, d', ⟨C₁, c1, c1', f4e0⟩, C₂, c2, c2', f4e4⟩, C₃, c3, c3', f3h⟩, hρ⟩, he⟩
  clear a0 a1
  intro hj l V K hIn hV X hX s
  have hC0 : 0 < C := by linarith
  have ρ0 := hE.ρ0
  rw [ite_eq_left ⟨hC0, ρ0⟩] at he
  have lm0 := stG_lam_nonneg hE s hIn.l0
  have lme : E.lam s l ≤ E.e := stG_lam_le hE s hIn.l0 hIn.l1
  have R0 : ∀ b φ, 0 ≤ E.R s 1 {b} φ := fun b φ => (stG_R_pos E s 1 {b} φ).le
  have C17 : 1 ≤ C ^ 17 := one_le_pow₀ hC
  have small : 17 * C ^ 17 * E.lam s l ≤ E.q.ρ ^ (4 * (1 : ℝ) * (31 ^ 4 : ℕ)) := by
    calc _ ≤ 17 * C ^ 17 * (E.q.ρ ^ (4 * (1 : ℝ) * (31 ^ 4 : ℕ)) / (17 * C ^ 17)) := by gcongr; exact lme.trans he
      _ = _ := by field_simp
  have small1 : E.q.ρ ^ (4 * (1 : ℝ) * (31 ^ 4 : ℕ)) ≤ 1 := Real.rpow_le_one ρ0.le hE.ρ1.le (by positivity)
  have sI := stG_I_smooth h6f hE V
  have bI : ∀ b φ, E.T' s (st_I E.w V b) φ ≤ ENNReal.ofReal (C * E.R s 1 {b} φ) := fun b φ => by
    have := f4e0 hj V hV b s φ
    rw [pow_zero, ENNReal.ofReal_one, one_mul] at this
    exact (le_self_add.trans this).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (c1'.trans d') (R0 b φ)))
  have J3 : ∀ W, Small E.G W → ∀ b ∈ W, st_Reg (st_J E.w V K b W) (st_nb 15 b) ∧ ∀ φ, E.T' s (st_J E.w V K b W) φ ≤
      ENNReal.ofReal (C * E.lam s l * (1 + E.ph s (st_nb 15 b) φ) ^ 4) := fun W hW b hb => by
    obtain ⟨u, v⟩ := (f3h V hIn.V K hIn.adm l hIn.l0 hIn.bd b).2 W hW hb
    refine ⟨u, fun φ => (v s φ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := stG_ph0 E s (st_nb 15 b) φ
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul c3' (stG_ginv hE s hIn.l0) (mul_nonneg (by have := hE.g0; split_ifs <;> positivity) hIn.l0) hC0.le
  have hJ : ∀ W, Small E.G W → ∀ b ∈ W, ∀ φ, E.T' s ((∏ c ∈ W, st_I E.w V c) * st_J E.w V K b W) φ ≤ ENNReal.ofReal (C ^ 17 * E.lam s l * ∏ c ∈ W, E.R s 1 {c} φ) := by
    intro W hW b hb φ
    have e : (∏ c ∈ W, st_I E.w V c) * st_J E.w V K b W = (∏ c ∈ W.erase b, st_I E.w V c) * (st_I E.w V b * st_J E.w V K b W) := by
      rw [← mul_prod_erase W _ hb]; ring
    rw [e]
    obtain ⟨u, v⟩ := J3 W hW b hb
    have ph0 := stG_ph0 E s (st_nb 15 b) φ
    have q1 : E.T' s (st_I E.w V b * st_J E.w V K b W) φ ≤ ENNReal.ofReal (C * E.lam s l * (C * E.R s 1 {b} φ)) := by
      refine stG_absorb (sI b) u.smooth (by positivity) (v φ) ?_
      have := f4e4 hj V hV b s φ
      exact ((mul_le_mul_right le_self_add _).trans this).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (c2'.trans d') (R0 b φ)))
    have q2 : E.T' s (∏ c ∈ W.erase b, st_I E.w V c) φ ≤ ENNReal.ofReal (∏ c ∈ W.erase b, (C * E.R s 1 {c} φ)) := by
      have : (∏ c ∈ W.erase b, st_I E.w V c : E.Fn) = fun ψ => ∏ c ∈ W.erase b, st_I E.w V c ψ := by funext ψ; exact Finset.prod_apply _ _ _
      rw [this]
      exact (norm_T_prod_le _ _ (fun c _ => sI c) φ).trans (stG_ofReal_prod_le _ (fun c _ => by have := R0 c φ; positivity) fun c _ => bI c φ)
    have card : (W.erase b).card ≤ 15 := by rw [card_erase_of_mem hb]; have := hW.2; omega
    refine (norm_T_mul_le _ (stG_prod_smooth _ fun c _ => sI c) ((sI b).mul u.smooth) φ).trans ((mul_le_mul' q2 q1).trans ?_)
    have p0 : 0 ≤ ∏ c ∈ W.erase b, E.R s 1 {c} φ := prod_nonneg fun c _ => R0 c φ
    rw [← ENNReal.ofReal_mul (prod_nonneg fun c _ => by have := R0 c φ; positivity), prod_mul_distrib, prod_const]
    refine ENNReal.ofReal_le_ofReal ?_
    have := R0 b φ
    rw [← mul_prod_erase W _ hb]
    calc _ = C ^ (W.erase b).card * (C ^ 2 * E.lam s l * (E.R s 1 {b} φ * ∏ c ∈ W.erase b, E.R s 1 {c} φ)) := by ring
      _ ≤ C ^ 15 * (C ^ 2 * E.lam s l * (E.R s 1 {b} φ * ∏ c ∈ W.erase b, E.R s 1 {c} φ)) := by gcongr
      _ = _ := by ring
  rw [stG_Ba]
  intro φ
  have p0 : ∀ W : Finset E.Bk, 0 ≤ ∏ c ∈ W, E.R s 1 {c} φ := fun W => prod_nonneg fun c _ => R0 c φ
  have key := (st_T_Rp (p := st_Ph E.q E.N E.j (E.H s)) (φ := φ) (I := st_I E.w V) (K := K) (J := st_J E.w V K) (g := fun b => E.R s 1 {b} φ)
    (fun b => R0 b φ) (ρ := E.q.ρ) (a := 1) (δ := 1 / 5000) (C := C) (α₁ := C ^ 17 * E.lam s l) (α₂ := 17 * C ^ 17 * E.lam s l) ρ0 hE.ρ1 one_pos hC (by rw [one_mul]; exact hρ)
    (by positivity) (le_trans (by gcongr; linarith) small) (by positivity) (small.trans (Real.rpow_le_rpow_of_exponent_ge ρ0 hE.ρ1.le (by norm_num)))
    sI (fun b => bI b φ) (fun W hW b hb => ⟨(J3 W hW b hb).1.smooth, ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((J3 W hW b hb).2 φ)⟩)
    (fun W hW b hb => hJ W hW b hb φ)
    (fun W hW => ⟨hIn.adm.smooth W hW, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (stG_Ba.1 (stG_K_ge hE hIn.l0 hIn.bd s hW) φ)⟩) ?_ hX).1
  · refine LE.le.trans key (ENNReal.ofReal_le_ofReal ?_)
    rw [show (1 : ℝ) * (1 - 1 / 5000) = 1 - 1 / 5000 by norm_num]
    change _ * st_A E.q (1 - 1 / 5000) X * _ ≤ _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (stG_A_pos ρ0 _ X).le) (p0 X)
    have h1 : (C ^ 17 * E.lam s l) ^ (3 / 2 : ℝ) ≤ C ^ 17 * E.lam s l := by
      have h0 : 0 ≤ C ^ 17 * E.lam s l := by positivity
      have h1 : C ^ 17 * E.lam s l ≤ 1 := le_trans (by gcongr; linarith) (small.trans small1)
      calc _ ≤ (C ^ 17 * E.lam s l) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    calc _ ≤ (4 * C) ^ 16 * (C ^ 17 * E.lam s l + 17 * C ^ 17 * E.lam s l) := by gcongr
      _ = _ := by ring
  · intro W hW
    have A0 := (stG_A_pos (q := E.q) ρ0 1 W).le
    have q1 := stG_Ba.1 (stG_K_ge hE hIn.l0 hIn.bd s hW) φ
    have sJ : ContDiff ℝ ∞ (alg_J (Small E.G) (st_I E.w V) (st_J E.w V K) W) := by
      unfold alg_J; split_ifs with h
      · exact stG_sum_smooth _ fun b hb => (stG_prod_smooth _ fun c _ => sI c).mul (J3 W h b hb).1.smooth
      · exact contDiff_const
    have q2 : E.T' s (alg_J (Small E.G) (st_I E.w V) (st_J E.w V K) W) φ ≤ ENNReal.ofReal (16 * (C ^ 17 * E.lam s l) * st_A E.q 1 W * ∏ c ∈ W, E.R s 1 {c} φ) := by
      unfold alg_J; split_ifs with h
      · have e : (∑ b ∈ W, (∏ c ∈ W, st_I E.w V c) * st_J E.w V K b W : E.Fn) = fun ψ => ∑ b ∈ W, ((∏ c ∈ W, st_I E.w V c) * st_J E.w V K b W) ψ := by
          funext ψ; exact Finset.sum_apply _ _ _
        rw [e]
        refine (stD_T_sum _ W (fun b hb => (stG_prod_smooth _ fun c _ => sI c).mul (J3 W h b hb).1.smooth) φ).2.trans ?_
        refine (sum_le_sum fun b hb => hJ W h b hb φ).trans ?_
        rw [sum_const, stG_A_small 1 h.1 h.2, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (W.card : ℝ) ≤ 16 := by exact_mod_cast h.2
        have := p0 W
        calc _ ≤ 16 * (C ^ 17 * E.lam s l * ∏ c ∈ W, E.R s 1 {c} φ) := by gcongr
          _ = _ := by ring
      · refine (show _ = (0 : ℝ≥0∞) from ?_).trans_le (zero_le (a := ENNReal.ofReal _))
        exact (norm_T_const _ (0 : ℂ) φ).trans (by simp)
    have := p0 W
    refine (norm_sub_T_le _ (hIn.adm.smooth W hW) sJ φ).trans ((add_le_add q1 q2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ 17 * C ^ 17 * E.lam s l * st_A E.q 1 W * ∏ c ∈ W, E.R s 1 {c} φ
    have h1 : E.lam s l ≤ C ^ 17 * E.lam s l := le_mul_of_one_le_left lm0 C17
    calc _ = (E.lam s l + 16 * (C ^ 17 * E.lam s l)) * (st_A E.q 1 W * ∏ c ∈ W, E.R s 1 {c} φ) := by ring
      _ ≤ (C ^ 17 * E.lam s l + 16 * (C ^ 17 * E.lam s l)) * (st_A E.q 1 W * ∏ c ∈ W, E.R s 1 {c} φ) := by gcongr
      _ = _ := by ring
end Rg
