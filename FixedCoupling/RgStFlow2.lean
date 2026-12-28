import FixedCoupling.RgStA3
import FixedCoupling.RgStF4c
import FixedCoupling.RgStB1
import FixedCoupling.RgStSane
import FixedCoupling.RgStA4
/-!
# The second-order flow of the actual map

Input `V = (g/4) φ⁴`, `K = 0`, any `γ̄`, the actual covariances `w = w_j` and `Γ = Γ_{j+1}` at every scale; `s = w + Γ`, `τ = Γ(x,x)`.
* `st_flow_four`: `4 V₊(φ⁴) = g - 9 g² ∑_y (s² - w²) - 12 g² τ ∑_y s`.
* `st_flow_two`: `2 V₊(φ²) = 3 g τ - g² ∑_y (6 (s³ - w³) + 9 τ (s² - 3 w²) + 9 τ² s)`.
Both are identities, not bounds. The other coefficients (`φΔφ`, constant) are not computed.

Method: a linear functional `st_flq d` (the coefficient of `t^d` on the constant field `t`), the heat operator on the monomials `φ_x^i φ_y^j`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section two
variable {L N : ℕ} [NeZero L] (x y : norm_Site 4 (L ^ N))
/-- `φ_x^i φ_y^j`. -/
noncomputable def st_flB (i j : ℕ) : st_Fn L N := fun φ => (φ x : ℂ) ^ i * (φ y : ℂ) ^ j
lemma st_flB_eq (i j : ℕ) : st_flB x y i j = (fun φ => 1 * (stA_ev x φ) ^ i) * (fun φ => 1 * (stA_ev y φ) ^ j) := by
  funext φ; simp [st_flB]
lemma st_flB_sm (i j : ℕ) : ContDiff ℝ ∞ (st_flB x y i j) := by
  rw [st_flB_eq]
  exact (contDiff_const.mul ((stA_ev x).contDiff.pow i)).mul (contDiff_const.mul ((stA_ev y).contDiff.pow j))
lemma st_flP_dd (z : norm_Site 4 (L ^ N)) (k : ℕ) (v) : stA_dd v (fun φ : st_Fld L N => 1 * (stA_ev z φ) ^ k) =
    fun φ => (k : ℂ) * (v z : ℂ) * (φ z : ℂ) ^ (k - 1) := by
  rcases k with _ | k
  · have := stA_dd_const (L := L) (N := N) 1 v
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul]; exact this
  · rw [stA_dd_pow]; funext φ; simp
lemma st_flB_dd (i j : ℕ) (v) : stA_dd v (st_flB x y i j) =
    ((i : ℂ) * v x) • st_flB x y (i - 1) j + ((j : ℂ) * v y) • st_flB x y i (j - 1) := by
  rw [st_flB_eq, stA_dd_mul (contDiff_const.mul ((stA_ev x).contDiff.pow i)) (contDiff_const.mul ((stA_ev y).contDiff.pow j)), st_flP_dd, st_flP_dd]
  funext φ; simp [st_flB]; ring
lemma st_flDl_eq (S : st_Cov L N) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) :
    mom_Dl S F = ∑ a, ∑ b, (S a b : ℂ) • stA_dd (Pi.single a 1) (stA_dd (Pi.single b 1) F) := by
  funext φ
  simp only [mom_Dl, Finset.sum_apply, Pi.smul_apply, stA_two hF, Complex.real_smul, smul_eq_mul]
lemma st_flDl_lin (S : st_Cov L N) (a : ℂ) {F G : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    mom_Dl S (a • F + G) = a • mom_Dl S F + mom_Dl S G := by
  have hs : ContDiff ℝ ∞ (a • F) := contDiff_const.mul hF
  have hd : ∀ v, ContDiff ℝ ∞ (a • stA_dd v F) := fun v => contDiff_const.mul (stA_dd_smooth hF v)
  rw [st_flDl_eq S (stA_sma hs hG), st_flDl_eq S hF, st_flDl_eq S hG]
  simp only [stA_dd_add hs hG, stA_dd_csmul hF, stA_dd_add (hd _) (stA_dd_smooth hG _), stA_dd_csmul (stA_dd_smooth hF _), smul_add, sum_add_distrib, smul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
lemma st_fl_sum {ι : Type*} (s : Finset ι) {F : ι → st_Fn L N} (h : ∀ i, ContDiff ℝ ∞ (F i)) : ContDiff ℝ ∞ (∑ i ∈ s, F i) := by
  have : (∑ i ∈ s, F i) = fun φ => ∑ i ∈ s, F i φ := by funext φ; simp
  rw [this]; exact ContDiff.sum fun i _ => h i
lemma st_flDl_sm (S : st_Cov L N) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (mom_Dl S F) := by
  rw [st_flDl_eq S hF]
  exact st_fl_sum _ fun a => st_fl_sum _ fun b => contDiff_const.mul (stA_dd_smooth (stA_dd_smooth hF _) _)
lemma st_flB_Dl (S : st_Cov L N) (i j : ℕ) : mom_Dl S (st_flB x y i j) =
    ((i : ℂ) * (i - 1 : ℕ) * S x x) • st_flB x y (i - 1 - 1) j + (((i : ℂ) * j * (S x y + S y x)) • st_flB x y (i - 1) (j - 1) +
      ((j : ℂ) * (j - 1 : ℕ) * S y y) • st_flB x y i (j - 1 - 1)) := by
  have h : ∀ a b, stA_dd (Pi.single a 1) (stA_dd (Pi.single b 1) (st_flB x y i j)) =
      ((i : ℂ) * (Pi.single b 1 : st_Fld L N) x) • (((i - 1 : ℕ) : ℂ) * (Pi.single a 1 : st_Fld L N) x) • st_flB x y (i - 1 - 1) j +
      ((i : ℂ) * (Pi.single b 1 : st_Fld L N) x) • ((j : ℂ) * (Pi.single a 1 : st_Fld L N) y) • st_flB x y (i - 1) (j - 1) +
      (((j : ℂ) * (Pi.single b 1 : st_Fld L N) y) • ((i : ℂ) * (Pi.single a 1 : st_Fld L N) x) • st_flB x y (i - 1) (j - 1) +
      ((j : ℂ) * (Pi.single b 1 : st_Fld L N) y) • (((j - 1 : ℕ) : ℂ) * (Pi.single a 1 : st_Fld L N) y) • st_flB x y i (j - 1 - 1)) := fun a b => by
    have s : ∀ (c : ℂ) k l, ContDiff ℝ ∞ (c • st_flB x y k l) := fun c k l => contDiff_const.mul (st_flB_sm x y k l)
    rw [st_flB_dd, stA_dd_add (s _ _ _) (s _ _ _), stA_dd_csmul (st_flB_sm _ _ _ _), stA_dd_csmul (st_flB_sm _ _ _ _), st_flB_dd, st_flB_dd]
    simp only [smul_add]
  rw [st_flDl_eq S (st_flB_sm x y i j)]
  simp only [h]
  funext φ
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, Pi.single_apply]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  simp
  ring
variable (d : ℕ)
/-- The coefficient of `t^d` on constant fields. -/
noncomputable def st_flq (F : st_Fn L N) : ℂ := (d.factorial : ℂ)⁻¹ * iteratedFDeriv ℝ d F 0 (fun _ => (1 : st_Fld L N))
lemma st_flq_four (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) : st_locx x F four = st_flq 4 F := by
  rw [stA_locx_four, st_flq, div_eq_inv_mul]; norm_num [Nat.factorial]; rfl
lemma st_flq_two (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) : st_locx x F two = st_flq 2 F := by
  have : (fun _ => (1 : st_Fld L N) : Fin 2 → st_Fld L N) = ![1, 1] := by funext i; fin_cases i <;> rfl
  rw [stA_locx_two, st_flq, div_eq_inv_mul, this]; norm_num [Nat.factorial]; rfl
lemma st_flq_lin (a : ℂ) {F G : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) : st_flq d (a • F + G) = a * st_flq d F + st_flq d G := by
  unfold st_flq
  rw [stA_iter_lin d a hF.contDiffAt hG.contDiffAt]; ring
lemma st_fl_iter (n : ℕ) : ∀ k : ℕ, iteratedDeriv n (fun t : ℝ => ((t ^ k : ℝ) : ℂ)) = fun t : ℝ => ((k.descFactorial n * t ^ (k - n) : ℝ) : ℂ) := by
  induction n with
  | zero => intro k; funext t; simp
  | succ n ih =>
    intro k; funext t
    rw [iteratedDeriv_succ, ih k]
    have := ((hasDerivAt_pow (k - n) t).const_mul (k.descFactorial n : ℝ)).ofReal_comp
    rw [this.deriv, Nat.descFactorial_succ, show k - (n + 1) = k - n - 1 by omega]; push_cast; ring
lemma st_flq_B (i j : ℕ) : st_flq d (st_flB x y i j) = if i + j = d then 1 else 0 := by
  have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N)).iteratedFDeriv_comp_right
      ((st_flB_sm x y i j).of_le (mom_le d)) (0 : ℝ) (i := d) le_rfl
  have h2 := congrFun (congrArg DFunLike.coe h1) fun _ => 1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  have e : (st_flB x y i j ∘ (ContinuousLinearMap.toSpanSingleton ℝ (1 : st_Fld L N))) = fun t : ℝ => ((t ^ (i + j) : ℝ) : ℂ) := by
    ext t; simp [st_flB, ContinuousLinearMap.toSpanSingleton_apply, pow_add]
  rw [st_flq, ← h2, ← iteratedDeriv_eq_iteratedFDeriv, e, st_fl_iter]
  have hd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  rcases lt_trichotomy (i + j) d with h | h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, ite_eq_right h.ne]; simp
  · rw [ite_eq_left h, h, Nat.descFactorial_self]; simp [hd]
  · have h0 : i + j - d ≠ 0 := by omega
    rw [ite_eq_right h.ne']; simp [h0]
/-- `Δ^m` of the monomials at order `d`. -/
noncomputable def st_flR (S : st_Cov L N) : ℕ → ℕ → ℕ → ℂ
  | 0, i, j => if i + j = d then 1 else 0
  | m + 1, i, j => (i : ℂ) * (i - 1 : ℕ) * S x x * st_flR S m (i - 1 - 1) j + ((i : ℂ) * j * (S x y + S y x) * st_flR S m (i - 1) (j - 1) +
      (j : ℂ) * (j - 1 : ℕ) * S y y * st_flR S m i (j - 1 - 1))
lemma st_flq_it (S : st_Cov L N) (m : ℕ) : ∀ (a : ℂ) {F G : st_Fn L N}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    st_flq d ((mom_Dl S)^[m] (a • F + G)) = a * st_flq d ((mom_Dl S)^[m] F) + st_flq d ((mom_Dl S)^[m] G) := by
  induction m with
  | zero => intro a F G hF hG; exact st_flq_lin d a hF hG
  | succ m ih =>
    intro a F G hF hG
    simp only [Function.iterate_succ_apply]
    rw [st_flDl_lin S a hF hG, ih a (st_flDl_sm S hF) (st_flDl_sm S hG)]
lemma st_flq_R (S : st_Cov L N) (m : ℕ) : ∀ i j, st_flq d ((mom_Dl S)^[m] (st_flB x y i j)) = st_flR x y d S m i j := by
  induction m with
  | zero => intro i j; exact st_flq_B x y d i j
  | succ m ih =>
    intro i j
    have s : ∀ (c : ℂ) k l, ContDiff ℝ ∞ (c • st_flB x y k l) := fun c k l => contDiff_const.mul (st_flB_sm x y k l)
    have z : ∀ (c : ℂ) k l, st_flq d ((mom_Dl S)^[m] (c • st_flB x y k l)) = c * st_flR x y d S m k l := fun c k l => by
      have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
      have h1 := st_flq_it d S m 1 h0 h0
      have h2 := st_flq_it d S m c (st_flB_sm x y k l) h0
      have h3 : st_flq d ((mom_Dl S)^[m] (0 : st_Fn L N)) = 0 := by simpa using h1
      rw [add_zero, h3, add_zero, ih] at h2; exact h2
    rw [Function.iterate_succ_apply, st_flB_Dl, st_flq_it d S m _ (st_flB_sm _ _ _ _) (stA_sma (s _ _ _) (s _ _ _)), st_flq_it d S m _ (st_flB_sm _ _ _ _) (s _ _ _), z, ih, ih]
    rfl
lemma st_flR_zero (S : st_Cov L N) (m : ℕ) : ∀ i j, i + j ≠ d + 2 * m → st_flR x y d S m i j = 0 := by
  induction m with
  | zero => intro i j h; simp only [st_flR]; rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro i j h
    simp only [st_flR]
    have a1 : (i : ℂ) * (i - 1 : ℕ) * S x x * st_flR x y d S m (i - 1 - 1) j = 0 := by
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i <;> simp
      · rw [ih _ _ (by omega), mul_zero]
    have a2 : (i : ℂ) * j * (S x y + S y x) * st_flR x y d S m (i - 1) (j - 1) = 0 := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; simp
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simp
      · rw [ih _ _ (by omega), mul_zero]
    have a3 : (j : ℂ) * (j - 1 : ℕ) * S y y * st_flR x y d S m i (j - 1 - 1) = 0 := by
      rcases Nat.lt_or_ge j 2 with hi | hi
      · interval_cases j <;> simp
      · rw [ih _ _ (by omega), mul_zero]
    rw [a1, a2, a3]; ring
lemma st_fl_heat_q (c : ℝ) (S : st_Cov L N) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) :
    st_flq d (st_heat c S F) = ∑ m ∈ range 10, ((c ^ m / m.factorial : ℝ) : ℂ) * st_flq d ((mom_Dl S)^[m] F) := by
  have sm : ∀ m, ContDiff ℝ ∞ ((mom_Dl S)^[m] F) := fun m => by
    induction m with
    | zero => exact hF
    | succ m ih => rw [Function.iterate_succ_apply']; exact st_flDl_sm S ih
  have e : st_heat c S F = ∑ m ∈ range 10, ((c ^ m / m.factorial : ℝ) : ℂ) • (mom_Dl S)^[m] F := by
    funext φ; simp only [st_heat, mom_eDl, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have z : st_flq d (0 : st_Fn L N) = 0 := by
    have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
    simpa using st_flq_lin d 1 h0 h0
  rw [e]
  have : ∀ s : Finset ℕ, ContDiff ℝ ∞ (∑ m ∈ s, ((c ^ m / m.factorial : ℝ) : ℂ) • (mom_Dl S)^[m] F) ∧
      st_flq d (∑ m ∈ s, ((c ^ m / m.factorial : ℝ) : ℂ) • (mom_Dl S)^[m] F) = ∑ m ∈ s, ((c ^ m / m.factorial : ℝ) : ℂ) * st_flq d ((mom_Dl S)^[m] F) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨by rw [sum_empty]; exact contDiff_const, by simpa using z⟩
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact ⟨stA_sma (contDiff_const.mul (sm a)) ih.1, by rw [st_flq_lin d _ (sm a) ih.1, ih.2]⟩
  exact (this _).2
/-- The coefficient of `t^d` in `e^{½Δ_S} φ_x^i φ_y^j`, `i + j = d + 2m`. -/
lemma st_fl_heat_B (S : st_Cov L N) {m i j : ℕ} (hm : m < 10) (h : i + j = d + 2 * m) :
    st_flq d (st_heat (1 / 2) S (st_flB x y i j)) = (((1 / 2) ^ m / m.factorial : ℝ) : ℂ) * st_flR x y d S m i j := by
  rw [st_fl_heat_q d _ _ (st_flB_sm x y i j), sum_eq_single_of_mem m (mem_range.2 hm)]
  · rw [st_flq_R]
  · intro k _ hk; rw [st_flq_R, st_flR_zero x y d S k i j (by omega), mul_zero]
lemma st_flDl_smul (S : st_Cov L N) (a : ℂ) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) : mom_Dl S (a • F) = a • mom_Dl S F := by
  have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
  have h1 := st_flDl_lin S 1 h0 h0
  have h2 := st_flDl_lin S a hF h0
  have h3 : mom_Dl S (0 : st_Fn L N) = 0 := by simpa using h1
  rwa [h3, add_zero, add_zero] at h2
lemma st_fl_smul_sm (a : ℂ) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (a • F) := contDiff_const.mul hF
lemma st_fl_Dl0 (S : st_Cov L N) : mom_Dl S (0 : st_Fn L N) = 0 := by
  have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
  simpa using st_flDl_lin S 1 h0 h0
lemma st_fl_it0 (S : st_Cov L N) (m : ℕ) : (mom_Dl S)^[m] (0 : st_Fn L N) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, st_fl_Dl0, ih]
lemma st_fl_heat_three (c : ℝ) (S : st_Cov L N) {F : st_Fn L N} (h : (mom_Dl S)^[3] F = 0) :
    st_heat c S F = F + (c : ℂ) • mom_Dl S F + ((c ^ 2 / 2 : ℝ) : ℂ) • mom_Dl S (mom_Dl S F) := by
  have z : ∀ m, 3 ≤ m → (mom_Dl S)^[m] F = 0 := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, h, st_fl_it0]
  funext φ
  rw [st_heat, mom_eDl, ← sum_subset (range_mono (show 3 ≤ 10 by norm_num)) (fun m _ hm => by rw [z m (by simpa using hm)]; simp)]
  simp [sum_range_succ, Complex.real_smul]
lemma st_fl_hx (c : ℝ) (S : st_Cov L N) : st_heat c S (st_flB x y 4 0) =
    st_flB x y 4 0 + (12 * c * S x x : ℂ) • st_flB x y 2 0 + (12 * c ^ 2 * S x x ^ 2 : ℂ) • st_flB x y 0 0 := by
  have e1 : mom_Dl S (st_flB x y 4 0) = (12 * S x x : ℂ) • st_flB x y 2 0 := by rw [st_flB_Dl]; norm_num
  have e2 : mom_Dl S (st_flB x y 2 0) = (2 * S x x : ℂ) • st_flB x y 0 0 := by rw [st_flB_Dl]; norm_num
  have e3 : mom_Dl S (st_flB x y 0 0) = 0 := by rw [st_flB_Dl]; norm_num
  have d := fun a k l => st_flDl_smul S a (st_flB_sm x y k l)
  rw [st_fl_heat_three c S (by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; rw [e1, d, e2, smul_smul, d, e3, smul_zero]), e1, d, e2]
  funext φ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
lemma st_fl_hy (c : ℝ) (S : st_Cov L N) : st_heat c S (st_flB x y 0 4) =
    st_flB x y 0 4 + (12 * c * S y y : ℂ) • st_flB x y 0 2 + (12 * c ^ 2 * S y y ^ 2 : ℂ) • st_flB x y 0 0 := by
  have e : ∀ i, st_flB x y 0 i = st_flB y x i 0 := fun i => by funext φ; simp [st_flB]
  rw [e, e, st_fl_hx, show st_flB x y 0 0 = st_flB y x 0 0 from by funext φ; simp [st_flB]]
/-- `e^{½Δ_S}` followed by the coefficient of `t^d`. -/
noncomputable def st_flH (S : st_Cov L N) (F : st_Fn L N) : ℂ := st_flq d (st_heat (1 / 2) S F)
lemma st_flH_lin (S : st_Cov L N) (a : ℂ) {F G : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    st_flH d S (a • F + G) = a * st_flH d S F + st_flH d S G := by
  unfold st_flH
  rw [st_fl_heat_q d _ _ (stA_sma (st_fl_smul_sm a hF) hG), st_fl_heat_q d _ _ hF, st_fl_heat_q d _ _ hG, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [st_flq_it d S m a hF hG]; ring
lemma st_fl_lin_comb (Q : st_Fn L N → ℂ) (h : ∀ (a : ℂ) {F G : st_Fn L N}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → Q (a • F + G) = a * Q F + Q G)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (F : ι → st_Fn L N) (hF : ∀ i, ContDiff ℝ ∞ (F i)) : Q (∑ i ∈ s, a i • F i) = ∑ i ∈ s, a i * Q (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ContDiff ℝ ∞ (0 : st_Fn L N) := contDiff_const
    simpa using h 1 h0 h0
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, h _ (hF i) (st_fl_sum s fun i => st_fl_smul_sm _ (hF i)), ih]
/-- A product of two polynomials of the form of `st_fl_hx`, `st_fl_hy`, under a linear functional. -/
lemma st_fl_prod (Q : st_Fn L N → ℂ) (h : ∀ (a : ℂ) {F G : st_Fn L N}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → Q (a • F + G) = a * Q F + Q G) (a b a' b' : ℂ) :
    Q ((st_flB x y 4 0 + a • st_flB x y 2 0 + b • st_flB x y 0 0) * (st_flB x y 0 4 + a' • st_flB x y 0 2 + b' • st_flB x y 0 0)) =
      Q (st_flB x y 4 4) + a' * Q (st_flB x y 4 2) + b' * Q (st_flB x y 4 0) + a * Q (st_flB x y 2 4) + a * a' * Q (st_flB x y 2 2) + a * b' * Q (st_flB x y 2 0) +
      b * Q (st_flB x y 0 4) + b * a' * Q (st_flB x y 0 2) + b * b' * Q (st_flB x y 0 0) := by
  have e := st_fl_lin_comb Q h univ ![1, a', b', a, a * a', a * b', b, b * a', b * b']
    ![st_flB x y 4 4, st_flB x y 4 2, st_flB x y 4 0, st_flB x y 2 4, st_flB x y 2 2, st_flB x y 2 0, st_flB x y 0 4, st_flB x y 0 2, st_flB x y 0 0]
    (fun i => by fin_cases i <;> exact st_flB_sm x y _ _)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, univ_unique, Fin.default_eq_zero, sum_singleton] at e
  refine Eq.trans (congrArg Q ?_) (e.trans ?_)
  · funext φ; simp [st_flB]; ring
  · ring
/-- `e^{½Δ_S}` of the nine monomials that occur, at order 4. -/
lemma st_flH_B4 (S : st_Cov L N) (h : S y x = S x y) : st_flH 4 S (st_flB x y 4 4) = 72 * (S x y : ℂ) ^ 2 + 48 * S x y * (S x x + S y y) + 3 * S x x ^ 2 + 3 * S y y ^ 2 + 36 * S x x * S y y ∧
    st_flH 4 S (st_flB x y 4 2) = 6 * S x x + S y y + 8 * S x y ∧ st_flH 4 S (st_flB x y 2 4) = S x x + 6 * S y y + 8 * S x y ∧
    st_flH 4 S (st_flB x y 4 0) = 1 ∧ st_flH 4 S (st_flB x y 0 4) = 1 ∧ st_flH 4 S (st_flB x y 2 2) = 1 ∧ st_flH 4 S (st_flB x y 2 0) = 0 ∧ st_flH 4 S (st_flB x y 0 2) = 0 ∧ st_flH 4 S (st_flB x y 0 0) = 0 := by
  have z : ∀ i j, i + j < 4 → st_flH 4 S (st_flB x y i j) = 0 := fun i j hij => by
    rw [st_flH, st_fl_heat_q 4 _ _ (st_flB_sm x y i j)]
    exact sum_eq_zero fun m _ => by rw [st_flq_R, st_flR_zero x y 4 S m i j (by omega), mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, z _ _ (by norm_num), z _ _ (by norm_num), z _ _ (by norm_num)⟩
  · rw [st_flH, st_fl_heat_B x y 4 S (m := 2) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 4 S (m := 1) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 4 S (m := 1) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  all_goals rw [st_flH, st_fl_heat_B x y 4 S (m := 0) (by norm_num) (by norm_num)]; simp [st_flR]
/-- The same at order 2. -/
lemma st_flH_B2 (S : st_Cov L N) (h : S y x = S x y) : st_flH 2 S (st_flB x y 4 4) = 96 * (S x y : ℂ) ^ 3 + 72 * (S x x + S y y) * S x y ^ 2 + 144 * S x x * S y y * S x y +
      18 * S x x * S y y ^ 2 + 18 * S x x ^ 2 * S y y ∧
    st_flH 2 S (st_flB x y 4 2) = 3 * (S x x : ℂ) ^ 2 + 6 * S x x * S y y + 12 * S x y ^ 2 + 24 * S x x * S x y ∧
    st_flH 2 S (st_flB x y 2 4) = 3 * (S y y : ℂ) ^ 2 + 6 * S x x * S y y + 12 * S x y ^ 2 + 24 * S y y * S x y ∧
    st_flH 2 S (st_flB x y 4 0) = 6 * S x x ∧ st_flH 2 S (st_flB x y 0 4) = 6 * S y y ∧ st_flH 2 S (st_flB x y 2 2) = S x x + S y y + 4 * S x y ∧
    st_flH 2 S (st_flB x y 2 0) = 1 ∧ st_flH 2 S (st_flB x y 0 2) = 1 ∧ st_flH 2 S (st_flB x y 0 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 3) (by norm_num) (by norm_num)]; simp [st_flR, h, Nat.factorial]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 2) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 2) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 1) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 1) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 1) (by norm_num) (by norm_num)]; simp [st_flR, h]; ring
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 0) (by norm_num) (by norm_num)]; simp [st_flR]
  · rw [st_flH, st_fl_heat_B x y 2 S (m := 0) (by norm_num) (by norm_num)]; simp [st_flR]
  · rw [st_flH, st_fl_heat_q 2 _ _ (st_flB_sm x y 0 0)]
    exact sum_eq_zero fun m _ => by rw [st_flq_R, st_flR_zero x y 2 S m 0 0 (by omega), mul_zero]
/-- One pair `x, y`, with the counterterm `D`: what `2P` has at order `d` for `φ_x⁴`, `φ_y⁴`. -/
noncomputable def st_flG (w Γ : st_Cov L N) : ℂ :=
  st_flH d (Γ + w) (st_heat (-(1 / 2)) w (st_flB x y 4 0) * st_heat (-(1 / 2)) w (st_flB x y 0 4)) -
    st_flH d w (st_heat (-(1 / 2)) w (st_flB x y 4 0) * st_heat (-(1 / 2)) w (st_flB x y 0 4)) + st_flq d (st_flB x y 4 0 * st_flB x y 0 4) -
    st_flq d (st_heat (1 / 2) Γ (st_flB x y 4 0) * st_heat (1 / 2) Γ (st_flB x y 0 4))
lemma st_flG_four (w Γ : st_Cov L N) (hw : w y x = w x y) (hΓ : Γ y x = Γ x y) : st_flG x y 4 w Γ =
    72 * (((w x y + Γ x y) ^ 2 - w x y ^ 2 : ℝ) : ℂ) + 48 * ((Γ x x + Γ y y) * (w x y + Γ x y) : ℝ) := by
  have e : st_flB x y 4 0 * st_flB x y 0 4 = st_flB x y 4 4 := by funext φ; simp [st_flB]
  rw [st_flG, e, st_fl_hx, st_fl_hy, st_fl_hx, st_fl_hy, st_fl_prod x y _ (st_flH_lin 4 _), st_fl_prod x y _ (st_flH_lin 4 _), st_fl_prod x y _ (fun a _ _ => st_flq_lin 4 a)]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := st_flH_B4 x y w hw
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := st_flH_B4 x y (Γ + w) (by simp [hw, hΓ])
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  simp only [st_flq_B]
  simp only [Matrix.add_apply]; push_cast; norm_num; ring
lemma st_flG_two (w Γ : st_Cov L N) (hw : w y x = w x y) (hΓ : Γ y x = Γ x y) (hd : Γ y y = Γ x x) :
    st_flG x y 2 w Γ - 6 * Γ x x * (st_flH 4 w (st_heat (-(1 / 2)) w (st_flB x y 4 0) * st_heat (-(1 / 2)) w (st_flB x y 0 4)) - st_flq 4 (st_flB x y 4 0 * st_flB x y 0 4)) =
    ((96 * ((w x y + Γ x y) ^ 3 - w x y ^ 3) + 144 * Γ x x * ((w x y + Γ x y) ^ 2 - 3 * w x y ^ 2) + 144 * Γ x x ^ 2 * (w x y + Γ x y) : ℝ) : ℂ) := by
  have e : st_flB x y 4 0 * st_flB x y 0 4 = st_flB x y 4 4 := by funext φ; simp [st_flB]
  rw [st_flG, e, st_fl_hx, st_fl_hy, st_fl_hx, st_fl_hy, st_fl_prod x y _ (st_flH_lin 2 _), st_fl_prod x y _ (st_flH_lin 2 _), st_fl_prod x y _ (fun a _ _ => st_flq_lin 2 a),
    st_fl_prod x y _ (st_flH_lin 4 _)]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := st_flH_B2 x y w hw
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := st_flH_B2 x y (Γ + w) (by simp [hw, hΓ])
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := st_flH_B4 x y w hw
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  simp only [st_flq_B]
  simp only [Matrix.add_apply, hd]; push_cast; norm_num; ring
end two

section main
variable {L N : ℕ} [NeZero L]
lemma st_fl_heat_sum {ι : Type*} (s : Finset ι) (c : ℝ) (C : st_Cov L N) {F : ι → st_Fn L N} (hF : ∀ i, mom_pol 5 (F i)) (a : ℂ) :
    st_heat c C (∑ i ∈ s, a • F i) = ∑ i ∈ s, a • st_heat c C (F i) := by
  classical
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  induction s using Finset.induction_on with
  | empty =>
    have := stA_heat_lin c C 1 (stA_pol_z (E := st_Fld L N) (A := ℂ) 20) (stA_pol_z 20)
    simpa using this
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, stA_heat_lin c C a (m (hF i)) (m (stA_pol_sum s fun i _ => stA_pol_smul (hF i) a)), ih]

set_option maxHeartbeats 1600000 in
/-- The coefficients of `φ⁴` and `φ²` of the actual `P_V`, `V = (g/4) φ⁴`, as sums over the second vertex. -/
theorem st_fl_P {E : st_Env} (hE : E.Ok) (g : ℝ) (x : E.Site) :
    st_PP E.w E.Γ (st_V4 g) x four = 1 / 2 * (((g / 4 : ℝ) : ℂ) * ((g / 4 : ℝ) : ℂ)) * ∑ y, st_flG x y 4 E.w E.Γ ∧
    st_PP E.w E.Γ (st_V4 g) x two = 1 / 2 * (((g / 4 : ℝ) : ℂ) * ((g / 4 : ℝ) : ℂ)) * ∑ y, (st_flG x y 2 E.w E.Γ - 6 * E.Γ x x *
      (st_flH 4 E.w (st_heat (-(1 / 2)) E.w (st_flB x y 4 0) * st_heat (-(1 / 2)) E.w (st_flB x y 0 4)) - st_flq 4 (st_flB x y 4 0 * st_flB x y 0 4))) := by
  obtain ⟨hΓ, hw, iΓ, iw, -⟩ := st_2a E hE
  have sΓ : ∀ y, E.Γ y x = E.Γ x y := fun y => by have := hΓ.1.apply x y; simpa using this
  have sw : ∀ y, E.w y x = E.w x y := fun y => by have := hw.1.apply x y; simpa using this
  have up : ∀ {k : ℕ} {F : E.Fn}, k ≤ 20 → mom_pol k F → mom_pol 20 F := fun hk h => stA_pol_mono hk h
  set k : ℂ := ((g / 4 : ℝ) : ℂ) with hk
  have v4 : ∀ z φ, st_Vx (st_V4 g : E.Pot) z φ = k * (φ z : ℂ) ^ 4 := fun z φ => by
    rw [st_Vx, sum_eq_single four (fun S _ hS => by simp [st_V4, hS]) (fun h => absurd (mem_univ _) h)]; simp [st_V4, st_mon, hk]
  have eA : st_Vx (st_V4 g : E.Pot) x = k • st_flB x x 4 0 := by
    funext φ; rw [v4]; simp only [st_flB, Pi.smul_apply, smul_eq_mul]; ring
  have eA' : st_VX (st_V4 g : E.Pot) univ = ∑ y, k • st_flB x y 0 4 := by
    funext φ; simp only [st_VX, Finset.sum_apply, v4]
    exact sum_congr rfl fun y _ => by simp only [st_flB, Pi.smul_apply, smul_eq_mul]; ring
  have pB : ∀ y, mom_pol 5 (st_flB x y 0 4 : E.Fn) := fun y => by
    have := stA_mon_pol (four : sY_Idx 4) y
    have e : ∀ F : E.Fn, F = (fun φ => (st_mon four φ _ : ℂ)) → mom_pol 5 F := fun F h => h ▸ this
    exact e _ (by funext φ; simp [st_flB, st_mon])
  have pA : ∀ y, mom_pol 5 (st_flB x y 4 0 : E.Fn) := fun y => by
    have := stA_mon_pol (four : sY_Idx 4) x
    have e : ∀ F : E.Fn, F = (fun φ => (st_mon four φ _ : ℂ)) → mom_pol 5 F := fun F h => h ▸ this
    exact e _ (by funext φ; simp [st_flB, st_mon])
  set A := st_Vx (st_V4 g : E.Pot) x with hA
  set A' := st_VX (st_V4 g : E.Pot) univ with hA'
  have qA : mom_pol 5 A := stA_Vx_pol _ x
  have qA' : mom_pol 5 A' := stA_VX_pol _ _
  set F := st_FC E.w A A' with hF
  have qF : mom_pol 9 F := stA_FC_pol E.w qA qA'
  set a := st_heat (-(1 / 2)) E.w A with ha
  set a' := st_heat (-(1 / 2)) E.w A' with ha'
  have qa : mom_pol 5 a := stA_heat_deg _ _ (by norm_num) qA
  have qa' : mom_pol 5 a' := stA_heat_deg _ _ (by norm_num) qA'
  have qaa : mom_pol 9 (a * a') := stA_mul (a := 4) (b := 4) le_rfl qa qa'
  have qAA : mom_pol 9 (A * A') := stA_mul (a := 4) (b := 4) le_rfl qA qA'
  have qH : mom_pol 9 (st_heat (1 / 2) E.w (a * a')) := stA_heat_deg _ _ (by norm_num) qaa
  have eF : F = (-1 : ℂ) • (A * A') + st_heat (1 / 2) E.w (a * a') := by rw [hF, st_FC]; module
  obtain ⟨W, hWd⟩ : ∃ W : E.Pot, W = fun _ => st_locx x F := ⟨_, rfl⟩
  clear_value F a a' A A'
  have qW : mom_pol 5 (st_Vx W x) := stA_Vx_pol W x
  have eW : st_Wb E.w (st_V4 g) (st_V4 g) x = (1 / 2 : ℂ) • ((-1 : ℂ) • st_Vx W x + F) := by
    rw [st_Wb, ← hA, ← hA', ← hF, st_oml, ← hWd]; congr 1; module
  have qWb : mom_pol 9 (st_Wb E.w (st_V4 g : E.Pot) (st_V4 g) x) := by
    rw [eW]; exact stA_pol_smul (stA_pol_add (stA_pol_smul (stA_pol_mono (by norm_num) qW) _) qF) _
  -- `E₊θ` on a potential: the quartic coefficient stays, the quadratic one gets a tadpole
  have hW4 : st_flH 4 E.Γ (st_Vx W x) = st_flq 4 F := by
    have h1 := (st_1f E hE E.Γ hΓ iΓ W x).2.2.1 four (by decide) (by decide)
    rw [st_EV, st_flq_four, st_E_heat hΓ (up (by norm_num) qW)] at h1
    rw [st_flH, h1, hWd]; exact st_flq_four x F
  have hW2 : st_flH 2 E.Γ (st_Vx W x) = st_flq 2 F + 6 * E.Γ x x * st_flq 4 F := by
    have h1 := (st_1f E hE E.Γ hΓ iΓ W x).2.2.2
    rw [st_EV, st_flq_two, st_E_heat hΓ (up (by norm_num) qW)] at h1
    rw [st_flH, h1, hWd, ← st_flq_four x F, ← st_flq_two x F]
  have hF1 : ∀ d, st_flH d E.Γ F = st_flH d (E.Γ + E.w) (a * a') - st_flH d E.Γ (A * A') := fun d => by
    rw [eF, st_flH_lin d E.Γ (-1) qAA.1 qH.1]
    have : st_flH d E.Γ (st_heat (1 / 2) E.w (a * a')) = st_flH d (E.Γ + E.w) (a * a') := by
      unfold st_flH; rw [stA_heat_add _ E.Γ E.w (up (by norm_num) qaa)]
    rw [this]; ring
  have hF2 : ∀ d, st_flq d F = st_flH d E.w (a * a') - st_flq d (A * A') := fun d => by
    rw [eF, st_flq_lin d (-1) qAA.1 qH.1]; unfold st_flH; ring
  have qEA : mom_pol 5 (st_heat (1 / 2) E.Γ A) := stA_heat_deg _ _ (by norm_num) qA
  have qEA' : mom_pol 5 (st_heat (1 / 2) E.Γ A') := stA_heat_deg _ _ (by norm_num) qA'
  have eC : st_Cv E.Γ A A' = (-1 : ℂ) • (st_heat (1 / 2) E.Γ A * st_heat (1 / 2) E.Γ A') + st_heat (1 / 2) E.Γ (A * A') := by
    rw [st_Cv, st_E_heat hΓ (up (by norm_num) qAA), st_E_heat hΓ (up (by norm_num) qA), st_E_heat hΓ (up (by norm_num) qA')]; module
  have hEAA : ContDiff ℝ ∞ (st_heat (1 / 2) E.Γ (A * A')) := (stA_heat_deg _ _ (by norm_num) qAA).1
  have hC : ∀ d, st_flq d (st_Cv E.Γ A A') = st_flH d E.Γ (A * A') - st_flq d (st_heat (1 / 2) E.Γ A * st_heat (1 / 2) E.Γ A') := fun d => by
    rw [eC, st_flq_lin d (-1) (stA_sm qEA.1 qEA'.1) hEAA]; unfold st_flH; ring
  have hCs : ContDiff ℝ ∞ (st_Cv E.Γ A A') := by rw [eC]; exact stA_sma (st_fl_smul_sm _ (stA_sm qEA.1 qEA'.1)) hEAA
  have hEs : ContDiff ℝ ∞ (st_E E.Γ (st_Wb E.w (st_V4 g : E.Pot) (st_V4 g) x)) := by
    rw [st_E_heat hΓ (up (by norm_num) qWb)]; exact (stA_heat_deg _ _ (by norm_num) qWb).1
  have core : ∀ (d : ℕ) (D : ℂ), st_flH d E.Γ (st_Vx W x) = st_flq d F + D →
      st_flq d (st_E E.Γ (st_Wb E.w (st_V4 g) (st_V4 g) x) + (1 / 2 : ℂ) • st_Cv E.Γ A A') = 1 / 2 * (st_flH d (E.Γ + E.w) (a * a') - st_flH d E.w (a * a') +
        st_flq d (A * A') - st_flq d (st_heat (1 / 2) E.Γ A * st_heat (1 / 2) E.Γ A') - D) := fun d D hD => by
    have hEW : st_flq d (st_E E.Γ (st_Wb E.w (st_V4 g) (st_V4 g) x)) = 1 / 2 * (st_flH d E.Γ F - st_flq d F - D) := by
      rw [st_E_heat hΓ (up (by norm_num) qWb), eW]
      change st_flH d E.Γ _ = _
      have h0 : ContDiff ℝ ∞ (0 : E.Fn) := contDiff_const
      have z : st_flH d E.Γ (0 : E.Fn) = 0 := by simpa using st_flH_lin d E.Γ 1 h0 h0
      have h1 := st_flH_lin d E.Γ (1 / 2) (stA_sma (st_fl_smul_sm (-1) qW.1) qF.1) h0
      rw [add_zero, z, add_zero] at h1
      rw [h1, st_flH_lin d E.Γ (-1) qW.1 qF.1, hD]; ring
    rw [add_comm, st_flq_lin d _ hCs hEs, hEW, hC, hF1, hF2]; ring
  -- bilinearity in the two vertices
  have hh : ∀ (c : ℝ) (C : st_Cov E.L E.N), st_heat c C A * st_heat c C A' = ∑ y, (k * k) • (st_heat c C (st_flB x y 4 0) * st_heat c C (st_flB x y 0 4)) := fun c C => by
    have h1 : st_heat c C A = k • st_heat c C (st_flB x x 4 0) := by
      have := st_fl_heat_sum (univ : Finset (Fin 1)) c C (F := fun _ => st_flB x x 4 0) (fun _ => pA x) k
      simpa [eA] using this
    rw [h1, eA', st_fl_heat_sum univ c C pB k, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [show st_flB x x 4 0 = st_flB x y 4 0 from by funext φ; simp [st_flB], smul_mul_smul_comm]
  have hAA : A * A' = ∑ y, (k * k) • (st_flB x y 4 0 * st_flB x y 0 4) := by
    rw [eA, eA', mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [show st_flB x x 4 0 = st_flB x y 4 0 from by funext φ; simp [st_flB], smul_mul_smul_comm]
  have s1 : ∀ (c : ℝ) (C : st_Cov E.L E.N) y, ContDiff ℝ ∞ (st_heat c C (st_flB x y 4 0) * st_heat c C (st_flB x y 0 4)) := fun c C y =>
    stA_sm (stA_heat_deg _ _ (by norm_num) (pA y)).1 (stA_heat_deg _ _ (by norm_num) (pB y)).1
  have sH : ∀ d (S : st_Cov E.L E.N), st_flH d S (a * a') = ∑ y, k * k * st_flH d S (st_heat (-(1 / 2)) E.w (st_flB x y 4 0) * st_heat (-(1 / 2)) E.w (st_flB x y 0 4)) :=
    fun d S => by rw [ha, ha', hh, st_fl_lin_comb _ (st_flH_lin d _) _ _ _ (s1 _ _)]
  have sA : ∀ d, st_flq d (A * A') = ∑ y, k * k * st_flq d (st_flB x y 4 0 * st_flB x y 0 4) :=
    fun d => by rw [hAA, st_fl_lin_comb _ (fun a _ _ => st_flq_lin d a) _ _ _ (fun y => stA_sm (pA y).1 (pB y).1)]
  have sG : ∀ d, st_flq d (st_heat (1 / 2) E.Γ A * st_heat (1 / 2) E.Γ A') = ∑ y, k * k * st_flq d (st_heat (1 / 2) E.Γ (st_flB x y 4 0) * st_heat (1 / 2) E.Γ (st_flB x y 0 4)) :=
    fun d => by rw [hh, st_fl_lin_comb _ (fun a _ _ => st_flq_lin d a) _ _ _ (s1 _ _)]
  constructor
  · rw [st_PP, st_PPb, st_flq_four, ← hA, ← hA', core 4 0 (by rw [hW4, add_zero]), sH, sH, sA, sG, sub_zero,
      ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by rw [st_flG]; ring
  · rw [st_PP, st_PPb, st_flq_two, ← hA, ← hA', core 2 _ hW2, hF2 4, sH, sH, sH, sA, sA, sG, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by rw [st_flG]; ring

/-- The potential `V₊` for `K = 0`: the coefficients of `φ⁴` and `φ²`. -/
theorem st_fl_oV {E : st_Env} (g : ℝ) (γ : ℂ) (x : E.Site) (S : sY_Idx 4) (hS : S = four ∨ S = two) :
    st_oV E.w E.Γ γ (st_V4 g) (0 : E.Act) x S = st_EV E.Γ (st_V4 g) x S - st_PP E.w E.Γ (st_V4 g) x S := by
  have h0 : st_K0 (0 : E.Act) = 0 := by unfold st_K0; split_ifs <;> rfl
  have h2 : st_Vh E.w (st_V4 g) (0 : E.Act) = st_V4 g := by rw [st_Vh, stF_Q_zero, sub_zero]
  rw [st_oV, h0, st_Vp, st_U, h2]
  rcases hS with rfl | rfl <;> simp [st_cst, st_gN]

/-- **The second-order flow of the coupling, for the actual map**: input `V = (g/4) φ⁴`, `K = 0`, any `γ̄`. -/
theorem st_flow_four {E : st_Env} (hE : E.Ok) (g : ℝ) (γ : ℂ) (x : E.Site) :
    4 * st_oV E.w E.Γ γ (st_V4 g) (0 : E.Act) x four =
      ((g - 9 * g ^ 2 * ∑ y, ((E.w x y + E.Γ x y) ^ 2 - E.w x y ^ 2) - 12 * g ^ 2 * E.Γ x x * ∑ y, (E.w x y + E.Γ x y) : ℝ) : ℂ) := by
  obtain ⟨hΓ, hw, iΓ, iw, -⟩ := st_2a E hE
  have sΓ : ∀ y, E.Γ y x = E.Γ x y := fun y => by have := hΓ.1.apply x y; simpa using this
  have sw : ∀ y, E.w y x = E.w x y := fun y => by have := hw.1.apply x y; simpa using this
  have d : ∀ y, E.Γ y y = E.Γ x x := fun y => by simp [st_Gam, mom_cov]
  have hEV : st_EV E.Γ (st_V4 g) x four = ((g / 4 : ℝ) : ℂ) := by
    rw [(st_1f E hE E.Γ hΓ iΓ (st_V4 g) x).2.2.1 four (by decide) (by decide)]; simp [st_V4]
  rw [st_fl_oV g γ x four (Or.inl rfl), hEV, (st_fl_P hE g x).1, sum_congr rfl fun y _ => st_flG_four x y E.w E.Γ (sw y) (sΓ y)]
  simp only [d]
  push_cast
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

/-- **The second-order flow of the mass, for the actual map**, same input. `2 V₊(φ²)` is the `ν` of the text. The first term is the tadpole;
`6 (s³ - w³)` is the sunset diagram; the term `-27 τ w²` comes from the subtraction `1 - Loc_x` in `W`. -/
theorem st_flow_two {E : st_Env} (hE : E.Ok) (g : ℝ) (γ : ℂ) (x : E.Site) :
    2 * st_oV E.w E.Γ γ (st_V4 g) (0 : E.Act) x two =
      ((3 * g * E.Γ x x - g ^ 2 * ∑ y, (6 * ((E.w x y + E.Γ x y) ^ 3 - E.w x y ^ 3) + 9 * E.Γ x x * ((E.w x y + E.Γ x y) ^ 2 - 3 * E.w x y ^ 2) +
        9 * E.Γ x x ^ 2 * (E.w x y + E.Γ x y)) : ℝ) : ℂ) := by
  obtain ⟨hΓ, hw, iΓ, iw, -⟩ := st_2a E hE
  have sΓ : ∀ y, E.Γ y x = E.Γ x y := fun y => by have := hΓ.1.apply x y; simpa using this
  have sw : ∀ y, E.w y x = E.w x y := fun y => by have := hw.1.apply x y; simpa using this
  have d : ∀ y, E.Γ y y = E.Γ x x := fun y => by simp [st_Gam, mom_cov]
  have hEV : st_EV E.Γ (st_V4 g) x two = 6 * (E.Γ x x : ℂ) * ((g / 4 : ℝ) : ℂ) := by
    rw [(st_1f E hE E.Γ hΓ iΓ (st_V4 g) x).2.2.2]; simp [st_V4]
  rw [st_fl_oV g γ x two (Or.inr rfl), hEV, (st_fl_P hE g x).2, sum_congr rfl fun y _ => st_flG_two x y E.w E.Γ (sw y) (sΓ y) (d y), ← Complex.ofReal_sum]
  have e : ∑ y, (96 * ((E.w x y + E.Γ x y) ^ 3 - E.w x y ^ 3) + 144 * E.Γ x x * ((E.w x y + E.Γ x y) ^ 2 - 3 * E.w x y ^ 2) +
      144 * E.Γ x x ^ 2 * (E.w x y + E.Γ x y)) = 16 * ∑ y, (6 * ((E.w x y + E.Γ x y) ^ 3 - E.w x y ^ 3) + 9 * E.Γ x x * ((E.w x y + E.Γ x y) ^ 2 - 3 * E.w x y ^ 2) +
        9 * E.Γ x x ^ 2 * (E.w x y + E.Γ x y)) := by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]; push_cast; ring
end main
end Rg
