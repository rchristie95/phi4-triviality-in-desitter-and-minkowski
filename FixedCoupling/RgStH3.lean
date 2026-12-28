import FixedCoupling.RgStH2e
import FixedCoupling.RgStE1
import FixedCoupling.RgStD1c
/-!
# Package 8, file 3: tools for 8e, 8f, 8l
Regulators, weights, size of good potentials at both scales with a constant that depends on nothing, products of Taylor norms.
-/
open Finset
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
/-- `g` may be taken small depending on everything (level 0, no constant). -/
theorem stH_g (δ : st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hδ : ∀ q L Cp c e r B, 0 < δ q L Cp c e r B) :
    st_lvl0 fun E _ => E.g ≤ δ E.q E.L E.Cp E.c E.e E.r E.B :=
  st_lvl3_free (st_lvl23 (st_lvl12 (st_lvl1_imp (fun _ _ _ _ h => h.2) (st_lvl1_g (fun _ => δ) (fun _ => hδ) st_lvl1_true))))

section mul
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Seminorm ℝ F} {φ : F}
theorem stH_T_mul {f g : F → ℂ} (hf : ContDiffAt ℝ ∞ f φ) (hg : ContDiffAt ℝ ∞ g φ) {a b : ℝ} (ha : 0 ≤ a)
    (h : norm_T p f φ ≤ ENNReal.ofReal a) (h' : norm_T p g φ ≤ ENNReal.ofReal b) [FiniteDimensional ℝ F] : norm_T p (fun ψ => f ψ * g ψ) φ ≤ ENNReal.ofReal (a * b) := by
  refine (st_T_germ_mul p hf hg).trans ?_
  rw [ENNReal.ofReal_mul ha]; exact mul_le_mul' h h'
theorem stH_T_add {f g : F → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : norm_T p f φ ≤ ENNReal.ofReal a) (h' : norm_T p g φ ≤ ENNReal.ofReal b) : norm_T p (fun ψ => f ψ + g ψ) φ ≤ ENNReal.ofReal (a + b) := by
  refine (norm_T_add_le p hf hg φ).trans ?_
  rw [ENNReal.ofReal_add ha hb]; exact add_le_add h h'
theorem stH_T_sub {f g : F → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : norm_T p f φ ≤ ENNReal.ofReal a) (h' : norm_T p g φ ≤ ENNReal.ofReal b) : norm_T p (fun ψ => f ψ - g ψ) φ ≤ ENNReal.ofReal (a + b) := by
  have := stH_T_add (φ := φ) (p := p) hf hg.neg ha hb h ((norm_T_neg p g φ).le.trans h')
  simpa only [sub_eq_add_neg] using this
theorem stH_T_const (c : ℂ) : norm_T p (fun _ => c) φ = ENNReal.ofReal ‖c‖ := by rw [norm_T_const, ofReal_norm]
theorem stH_T_cmul {f : F → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) {a : ℝ} (h : norm_T p f φ ≤ ENNReal.ofReal a) :
    norm_T p (fun ψ => c * f ψ) φ ≤ ENNReal.ofReal (‖c‖ * a) := by
  refine (norm_T_mul_le p contDiff_const hf φ).trans ?_
  rw [stH_T_const, ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul_right h _
theorem stH_T_sum {ι : Type*} (s : Finset ι) {f : ι → F → ℂ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, norm_T p (f i) φ ≤ ENNReal.ofReal (a i)) : norm_T p (fun ψ => ∑ i ∈ s, f i ψ) φ ≤ ENNReal.ofReal (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact stH_T_add (h x (by simp)) (ContDiff.sum fun i hi => h i (by simp [hi])) (ha x (by simp)) (sum_nonneg fun i hi => ha i (by simp [hi]))
      (hb x (by simp)) (ih (fun i hi => h i (by simp [hi])) (fun i hi => ha i (by simp [hi])) fun i hi => hb i (by simp [hi]))
/-- A product with weights. -/
theorem stH_T_prod {ι : Type*} (s : Finset ι) {f : ι → F → ℂ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) {w a : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, ENNReal.ofReal (w i) * norm_T p (f i) φ ≤ ENNReal.ofReal (a i)) :
    ENNReal.ofReal (∏ i ∈ s, w i) * norm_T p (fun ψ => ∏ i ∈ s, f i ψ) φ ≤ ENNReal.ofReal (∏ i ∈ s, a i) := by
  rw [ENNReal.ofReal_prod_of_nonneg hw, ENNReal.ofReal_prod_of_nonneg ha]
  refine (mul_le_mul_right (norm_T_prod_le p s h φ) _).trans ?_
  rw [← prod_mul_distrib]
  exact prod_le_prod hb
end mul

section reg
variable (E : st_Env)
/-- The growing part of the regulator, power 1. -/
noncomputable def stH_Gr (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : ℝ :=
  if s then Real.exp (∑ b ∈ Y, 1 / 2 * norm_PhiA (mom_l E.q.l₀ E.L E.j) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ ^ 2)
  else Real.exp (∑ b ∈ Y, 1 * norm_PhiY (mom_l E.q.l₀ E.L E.j) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) φ ^ 2)
variable {E}
theorem stH_Gr_one (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : 1 ≤ stH_Gr E s Y φ := by
  unfold stH_Gr
  split_ifs <;> exact Real.one_le_exp (sum_nonneg fun _ _ => by positivity)
theorem stH_semi_le {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Seminorm ℝ F) (t : unitInterval) (φ : F) : p ((t : ℝ) • φ) ≤ p φ := by
  rw [map_smul_eq_mul, Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (apply_nonneg _ _) t.2.2
theorem stH_R_seg (hE : E.Ok) (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) (t : unitInterval) : E.R s 1 Y ((t : ℝ) • φ) ≤ stH_Gr E s Y φ := by
  unfold st_Env.R stH_Gr
  split_ifs
  · rw [stE_RcG]
    refine Real.exp_le_exp.2 (sum_le_sum fun b _ => ?_)
    have h1 := stE_avg_nn (st_bl b) (st_h E.q.k₀ E.L E.j E.g) ((t : ℝ) • φ)
    have h2 : 0 ≤ E.q.κ / 1 * norm_avg (st_bl b) (st_h E.q.k₀ E.L E.j E.g) ((t : ℝ) • φ) := mul_nonneg (by linarith [hE.κ0]) h1
    have h3 := stH_semi_le (norm_PhiA (mom_l E.q.l₀ E.L E.j) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b)) t φ
    have h4 := pow_le_pow_left₀ (apply_nonneg _ _) h3 2
    linarith
  · rw [stE_RG]
    exact Real.exp_le_exp.2 (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (stH_semi_le _ t φ) 2) zero_le_one)
theorem stH_Gr_mul (hE : E.Ok) (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : stH_Gr E s Y φ * E.R s 1 Y φ ≤ E.R s 2 Y φ := by
  unfold st_Env.R stH_Gr
  split_ifs
  · rw [stE_RcG, stE_RcG, ← Real.exp_add, ← sum_add_distrib]
    refine Real.exp_le_exp.2 (sum_le_sum fun b _ => ?_)
    have h1 := mul_nonneg hE.κ0.le (stE_avg_nn (st_bl b) (st_h E.q.k₀ E.L E.j E.g) φ)
    have : E.q.κ / 2 * norm_avg (st_bl b) (st_h E.q.k₀ E.L E.j E.g) φ ≤ E.q.κ / 1 * norm_avg (st_bl b) (st_h E.q.k₀ E.L E.j E.g) φ := by linarith
    linarith
  · rw [stE_RG, stE_RG, ← Real.exp_add, ← sum_add_distrib]
    exact Real.exp_le_exp.2 (sum_le_sum fun b _ => by linarith)
theorem stH_R_prod (s : Bool) (γ : ℝ) (Y : Finset E.Bk) (φ : E.Fld) : E.R s γ Y φ = ∏ b ∈ Y, E.R s γ {b} φ := by
  unfold st_Env.R
  split_ifs
  · simp only [stE_RcG, sum_singleton, Real.exp_sum]
  · simp only [stE_RG, sum_singleton, Real.exp_sum]
theorem stH_R_zero (s : Bool) (γ : ℝ) (Y : Finset E.Bk) : E.R s γ Y 0 = 1 := by
  unfold st_Env.R
  split_ifs
  · simp [stE_RcG, norm_avg]
  · simp [stE_RG]
theorem stH_R_pos (s : Bool) (γ : ℝ) (Y : Finset E.Bk) (φ : E.Fld) : 0 < E.R s γ Y φ := by
  unfold st_Env.R
  split_ifs
  · exact stE_RcG_pos _ _ _ _ _
  · exact stE_RG_pos _ _ _ _

/-! ### Weights -/
theorem stH_wt_small {α : Type*} [DecidableEq α] {G : SimpleGraph α} {X : Finset α} (h : Small G X) (ρ : ℝ) : wt G ρ X = 1 := by
  have := h.2
  rw [wt, bnd_comps_conn h.1, prod_singleton, Nat.sub_eq_zero_of_le this, pow_zero]
theorem stH_A_small {L N j : ℕ} {q : st_Prm} (a : ℝ) {X : Finset (st_Blk L N j)} (h : Small (st_G L N j) X) : st_A q a X = 1 := by
  rw [st_A, stH_wt_small h, Real.one_rpow]
theorem stH_wt_le {α : Type*} [DecidableEq α] (G : SimpleGraph α) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (X : Finset α) : wt G ρ X ≤ 1 :=
  prod_le_one₀ (fun _ _ => by positivity) fun _ _ => pow_le_one₀ h0 h1
theorem stH_wt_pos {α : Type*} [DecidableEq α] (G : SimpleGraph α) {ρ : ℝ} (h0 : 0 < ρ) (X : Finset α) : 0 < wt G ρ X := prod_pos fun _ _ => by positivity
theorem stH_A_anti (hE : E.Ok) {a a' : ℝ} (h : a ≤ a') {j : ℕ} (X : Finset (st_Blk E.L E.N j)) : st_A E.q a' X ≤ st_A E.q a X :=
  Real.rpow_le_rpow_of_exponent_ge (stH_wt_pos _ hE.ρ0 X) (stH_wt_le _ hE.ρ0.le hE.ρ1.le X) h

theorem stH_lam_nn (hE : E.Ok) (s : Bool) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ E.lam s l := by have := hE.g0; unfold st_Env.lam; split_ifs <;> positivity
theorem stH_lam_mul (s : Bool) (l : ℝ) : E.lam s l = l * E.lam s 1 := by unfold st_Env.lam; split_ifs <;> ring
/-- The bounds of `k` from its norm. -/
theorem stH_k_T (hE : E.Ok) {k : E.Act} {l : ℝ} (hl : 0 ≤ l) (h : st_nK E.q 1 E.g k ≤ ENNReal.ofReal l) {X} (hX : Conn E.G X) (s : Bool) (φ : E.Fld) :
    E.T' s (k X) φ ≤ ENNReal.ofReal (E.lam s l * st_A E.q 1 X * E.R s 1 X φ) := by
  obtain ⟨h1, h2⟩ := stH_nK_ge hE.ρ0 hE.g0 hl h hX φ
  cases s
  · simp only [st_Env.T', st_Env.H, st_Env.lam, st_Env.R, Bool.false_eq_true, ite_false, Real.rpow_one, mul_assoc]; exact h1
  · simp only [st_Env.T', st_Env.H, st_Env.lam, st_Env.R, ite_true, mul_assoc] at h2 ⊢; exact h2
/-- From such bounds to the norm. -/
theorem stH_k_nK (hE : E.Ok) {k : E.Act} {l : ℝ} (hl : 0 ≤ l) (h : ∀ X, Conn E.G X → ∀ s φ, E.T' s (k X) φ ≤ ENNReal.ofReal (E.lam s l * st_A E.q 1 X * E.R s 1 X φ)) :
    st_nK E.q 1 E.g k ≤ ENNReal.ofReal (l + l) := by
  refine stH_nK_le hE.ρ0 hE.g0 hl hl (fun X hX φ => ?_) fun X hX φ => ?_
  · have := h X hX false φ
    simp only [st_Env.T', st_Env.H, st_Env.lam, st_Env.R, Bool.false_eq_true, ite_false, Real.rpow_one, mul_assoc] at this; exact this
  · have := h X hX true φ
    simp only [st_Env.T', st_Env.H, st_Env.lam, st_Env.R, ite_true, mul_assoc] at this ⊢; exact this
end reg

/-! ### Good potentials: the norm at both scales is at most `17` -/
theorem stH_Hr {E : st_Env} (hE : E.Ok) : ((E.H true : ℝ) / E.H false) ^ 2 ≤ E.g ^ (-(1 / 2) : ℝ) := by
  have h1 := stE_l0 hE
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have hg := hE.g0
  rw [stE_H_true hE, stE_H_false, mul_div_mul_right _ _ (by positivity), div_pow, mul_pow, ← Real.rpow_natCast (E.g ^ (-1 / 4 : ℝ)), ← Real.rpow_mul hg.le]
  rw [show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num, div_le_iff₀ (by positivity)]
  have a : E.q.k₀ ^ 2 ≤ 1 := pow_le_one₀ hE.k0.le hE.k1
  have b : (1:ℝ) ≤ E.q.l₀ ^ 2 := one_le_pow₀ h1
  have c : 0 < E.g ^ (-(1 / 2) : ℝ) := by positivity
  nlinarith
theorem stH_nv : st_lvl0 fun E _ => ∀ V : E.Pot, E.Gd E.c V → ∀ s, E.nv s V ≤ 17 := by
  refine st_lvl0_mono (fun C => C) (fun _ h => h) (fun E hE C _ hg V hV => ?_)
    (stH_g (fun _ _ _ c _ _ B => ((|c| + 1) * (1 + |B|)) ^ (-(2 : ℝ))) fun _ _ _ _ _ _ _ => by positivity)
  have hg0 := hE.g0
  have hB := hE.B1
  have hc := hE.c1
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : (0:ℝ) ≤ E.B)] at hg
  have h1 : E.g ^ (1 / 2 : ℝ) * ((E.c + 1) * (1 + E.B)) ≤ 1 := by
    have := Real.rpow_le_rpow hg0.le hg (show (0:ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_mul (by positivity), show -(2:ℝ) * (1 / 2) = -1 by norm_num, Real.rpow_neg_one] at this
    rw [← le_div_iff₀ (by positivity), one_div ((E.c + 1) * (1 + E.B))]; exact this
  have hs : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hg0.le hE.g1 (by norm_num)
  have e : E.g ^ (1 / 2 : ℝ) * E.g ^ (1 / 2 : ℝ) = E.g := by rw [← Real.rpow_add hg0]; norm_num
  have e' : E.g ^ (-(1 / 2) : ℝ) * E.g = E.g ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add_one hg0.ne']; norm_num
  have p0 : 0 < E.g ^ (1 / 2 : ℝ) := by positivity
  have h2 : E.c * ((1 + E.B) * E.g) ≤ 1 := by
    calc E.c * ((1 + E.B) * E.g) ≤ (E.c + 1) * ((1 + E.B) * E.g) := by gcongr <;> linarith
      _ = E.g ^ (1 / 2 : ℝ) * (E.g ^ (1 / 2 : ℝ) * ((E.c + 1) * (1 + E.B))) := by nth_rewrite 1 [← e]; ring
      _ ≤ 1 := (mul_le_mul hs h1 (by positivity) zero_le_one).trans (by norm_num)
  have hl := stE_H_pos hE false
  intro s
  cases s
  · exact hV.nrm.trans (h2.trans (by norm_num))
  refine stD_nV_le (stE_H_pos hE true).le (by norm_num) fun x S => ?_
  by_cases hS : S = .four
  · subst hS
    have h3 := hV.up x
    have e4 : (E.H true : ℝ) ^ 4 * (E.L : ℝ) ^ (4 * E.j) = E.q.k₀ ^ 4 * E.g⁻¹ := by
      rw [stE_H_true hE, mul_pow, mul_pow, ← Real.rpow_natCast (E.g ^ (-1 / 4 : ℝ)), ← Real.rpow_mul hg0.le, show (-1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, pow_mul', inv_pow]
      field_simp
    have h4 : st_w E.L E.j (E.H true) .four * ‖V x .four‖ = E.q.k₀ ^ 4 * E.g⁻¹ * ‖4 * V x .four‖ := by
      rw [← e4, norm_mul]; simp only [st_w, st_fac, sY_deg, sY_dif, pow_zero, div_one]; norm_num; ring
    rw [h4]
    have a : E.q.k₀ ^ 4 ≤ 1 := pow_le_one₀ hE.k0.le hE.k1
    calc E.q.k₀ ^ 4 * E.g⁻¹ * ‖4 * V x .four‖ ≤ 1 * E.g⁻¹ * (16 * E.g) := by gcongr
      _ = 16 := by field_simp
      _ ≤ 17 := by norm_num
  · have h5 : (E.H false : ℝ) ≤ E.H true ∨ (E.H true : ℝ) ≤ E.H false := le_total _ _
    rcases h5 with h5 | h5
    · refine (stD_coef_h hl h5 V x S hS).trans ?_
      calc _ ≤ E.g ^ (-(1 / 2) : ℝ) * (E.c * ((1 + E.B) * E.g)) := by exact mul_le_mul (stH_Hr hE) hV.nrm (stD_nV_nonneg _ _ _) (by positivity)
        _ = E.g ^ (1 / 2 : ℝ) * (E.c * (1 + E.B)) := by rw [← e']; ring
        _ ≤ E.g ^ (1 / 2 : ℝ) * ((E.c + 1) * (1 + E.B)) := by gcongr <;> linarith
        _ ≤ 17 := h1.trans (by norm_num)
    · refine (le_trans ?_ (stD_coef E.j hl.le V x S)).trans (hV.nrm.trans (h2.trans (by norm_num)))
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      unfold st_w st_fac; cases S <;> gcongr
theorem stH_drop_Gd {E : st_Env} (hE : E.Ok) {C : ℝ} {V : E.Pot} (h : E.Gd C V) : E.Gd C (st_drop V) := by
  refine ⟨h.re, h.arg, h.up, (stD_nV_le (stE_H_pos hE false).le (stD_nV_nonneg _ _ V) fun x S => ?_).trans h.nrm⟩
  by_cases hS : S = .one
  · simp [st_drop, hS, stD_nV_nonneg]
  · simp only [st_drop, hS, ite_false]; exact stD_coef _ (stE_H_pos hE false).le V x S
end Rg
