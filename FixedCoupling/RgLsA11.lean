import FixedCoupling.RgStH1
import FixedCoupling.RgLsA1
/-!
Package S4b (first half), part 11: Taylor norms as functions of the noise, the exponential series, and one big block (algebra).
* `lsA_T_meas`: `ζ ↦ ‖Φ(·,ζ)‖_{T(χ)}` is measurable;
* `lsA_Rn_T`: `‖e^G - ∑_{k ≤ n} G^k/k!‖ ≤ ‖G‖^{n+1} e^{‖G‖}`;
* `lsA_block`: `‖x - P‖` for `x = e^A ∏(1+W_b) - 1`, `P = ∑_{1 ≤ i+j ≤ 11} A^i ω^j/(i! j!)`, `ω = ∑ W_b`.
-/
open Finset MeasureTheory
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lsA_T_sum (p : Seminorm ℝ E) {ι : Type*} (s : Finset ι) {F : ι → E → ℂ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (χ : E) :
    ContDiff ℝ ∞ (fun y => ∑ i ∈ s, F i y) ∧ norm_T p (fun y => ∑ i ∈ s, F i y) χ ≤ ∑ i ∈ s, norm_T p (F i) χ := by
  classical
  refine ⟨ContDiff.sum h, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (norm_T_add_le p (h a (by simp)) (ContDiff.sum fun i hi => h i (by simp [hi])) χ).trans (add_le_add le_rfl (ih fun i hi => h i (by simp [hi])))

section meas
variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
/-- The Taylor norm is a measurable function of the parameter. -/
theorem lsA_T_meas (p : Seminorm ℝ E) {Φ : E × Ω → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (χ : E) : Measurable fun ζ => norm_T p (fun x => Φ (x, ζ)) χ := by
  unfold norm_T
  refine Measurable.tsum fun n => ?_
  unfold norm_A
  refine Measurable.const_mul ?_ _
  refine LowerSemicontinuous.measurable ?_
  unfold norm_D
  refine lowerSemicontinuous_iSup fun f => lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
  have e : ∀ ζ, iteratedFDeriv ℝ n (fun x => Φ (x, ζ)) χ f = iteratedFDeriv ℝ n Φ (χ, ζ) (fun i => (f i, 0)) := fun ζ => by
    have h1 : (fun x => Φ (x, ζ)) = (fun y => Φ (y + (0, ζ))) ∘ (ContinuousLinearMap.inl ℝ E Ω) := by funext x; simp
    have h2 : ContDiff ℝ ∞ fun y : E × Ω => Φ (y + (0, ζ)) := by fun_prop
    rw [h1, (ContinuousLinearMap.inl ℝ E Ω).iteratedFDeriv_comp_right h2 χ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
    simp
  simp only [e]
  have h3 : Continuous (iteratedFDeriv ℝ n Φ) := hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h4 : Continuous fun ζ => iteratedFDeriv ℝ n Φ (χ, ζ) (fun i => (f i, 0)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × Ω) ℂ (fun i => (f i, 0))).continuous.comp (h3.comp (by fun_prop))
  exact h4.enorm
end meas

/-- `e^z` minus the terms of order `< n`. -/
noncomputable def lsA_Rn (n : ℕ) (z : ℂ) : ℂ := Complex.exp z - ∑ k ∈ range n, z ^ k / k !

lemma lsA_Rn_int (n : ℕ) (z : ℂ) : lsA_Rn (n + 1) z = ∫ s in Set.Icc (0:ℝ) 1, z * lsA_Rn n (s * z) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => lsA_Rn (n + 1) (t * z)) (z * lsA_Rn n (t * z)) t := fun t => by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have h1 := h0.cexp
    have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ range (n + 1), ((t : ℂ) * z) ^ k / k !) (z * ∑ k ∈ range n, ((t:ℂ) * z) ^ k / k !) t := by
      have := HasDerivAt.fun_sum (u := range (n + 1)) fun k _ => (h0.fun_pow k).div_const (k ! : ℂ)
      refine this.congr_deriv ?_
      rw [sum_range_succ', mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun k _ => ?_
      have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      rw [Nat.factorial_succ]; push_cast; field_simp
    refine (h1.sub h2).congr_deriv ?_
    rw [lsA_Rn]; ring
  have hc : Continuous fun t : ℝ => z * lsA_Rn n (t * z) := by unfold lsA_Rn; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one (α := ℝ)), this]
  simp [lsA_Rn, sum_range_succ']

lemma lsA_Rn_smooth (n : ℕ) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun x => lsA_Rn n (G x) := by
  unfold lsA_Rn
  exact (Complex.contDiff_exp.comp hG).sub (ContDiff.sum fun k _ => (hG.pow k).div_const _)

lemma lsA_T_exp_le (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {x : E} {b : ℝ} (hb : 0 ≤ b) (h : norm_T p G x ≤ ENNReal.ofReal b) :
    norm_T p (fun y => Complex.exp (G y)) x ≤ ENNReal.ofReal (Real.exp b) := by
  refine (norm_T_exp p hG x (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 := ENNReal.toReal_le_of_le_ofReal hb h
  have h2 := Complex.re_le_norm (G x)
  linarith

/-- The remainder of the exponential series in the Taylor norm. -/
theorem lsA_Rn_T (p : Seminorm ℝ E) (n : ℕ) : ∀ {G : E → ℂ}, ContDiff ℝ ∞ G → ∀ {B : E → ℝ}, Continuous B → (∀ x, 0 ≤ B x) → (∀ x, norm_T p G x ≤ ENNReal.ofReal (B x)) →
    ∀ (x : E) (b : ℝ), 0 ≤ b → norm_T p G x ≤ ENNReal.ofReal b → norm_T p (fun y => lsA_Rn n (G y)) x ≤ ENNReal.ofReal (b ^ n * Real.exp b) := by
  induction n with
  | zero =>
    intro G hG B _ _ _ x b hb h
    simp only [lsA_Rn, range_zero, sum_empty, sub_zero, pow_zero, one_mul]
    exact lsA_T_exp_le p hG hb h
  | succ n ih =>
    intro G hG B hB B0 hGB x b hb h
    haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
    -- the family, with the parameter cut to `[0,1]`
    set τ : ℝ → ℝ := fun s => max 0 (min 1 s) with hτ
    have τ0 : ∀ s, 0 ≤ τ s := fun s => le_max_left _ _
    have τ1 : ∀ s, τ s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
    have τe : ∀ s ∈ Set.Icc (0:ℝ) 1, τ s = s := fun s hs => by simp [hτ, hs.1, hs.2]
    have τc : Continuous τ := by fun_prop
    have sG : ∀ s, ContDiff ℝ ∞ fun y => (τ s : ℂ) * G y := fun s => contDiff_const.mul hG
    have key : ∀ (s : ℝ) (x : E) (b : ℝ), 0 ≤ b → norm_T p G x ≤ ENNReal.ofReal b → norm_T p (fun y => G y * lsA_Rn n (τ s * G y)) x ≤ ENNReal.ofReal (b ^ (n + 1) * Real.exp b) := by
      intro s x b hb h
      have hs : ∀ (x : E) (b : ℝ), 0 ≤ b → norm_T p G x ≤ ENNReal.ofReal b → norm_T p (fun y => (τ s : ℂ) * G y) x ≤ ENNReal.ofReal b := fun x b hb h => by
        refine (norm_T_mul_le p contDiff_const hG x).trans ?_
        rw [norm_T_const]
        have : ‖(τ s : ℂ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (τ0 s)]; exact ENNReal.ofReal_le_one.2 (τ1 s)
        exact (mul_le_mul' this h).trans (by rw [one_mul])
      refine (norm_T_mul_le p hG (lsA_Rn_smooth n (sG s)) x).trans ?_
      refine (mul_le_mul' h (ih (sG s) hB B0 (fun x => hs x _ (B0 x) (hGB x)) x b hb (hs x b hb h))).trans ?_
      rw [← ENNReal.ofReal_mul hb]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have e : (fun y => lsA_Rn (n + 1) (G y)) = fun y => ∫ s in Set.Icc (0:ℝ) 1, G y * lsA_Rn n (τ s * G y) := by
      funext y; rw [lsA_Rn_int]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [τe s hs]
    rw [e]
    have H := stH_int (μ := volume.restrict (Set.Icc (0:ℝ) 1)) p (F := fun y s => G y * lsA_Rn n (τ s * G y))
      (fun y => by unfold lsA_Rn; exact Continuous.aestronglyMeasurable (by fun_prop)) (fun s => hG.mul (lsA_Rn_smooth n (sG s)))
      (R := fun x => B x ^ (n + 1) * Real.exp (B x)) (by fun_prop) fun s x => key s x _ (B0 x) (hGB x)
    refine (H.2 x).trans ((lintegral_mono fun s => key s x b hb h).trans ?_)
    simp

/-- The case distinction `‖A‖ ≤ 1`, `‖A‖ > 1`. -/
theorem lsA_Rn_T' (p : Seminorm ℝ E) (n : ℕ) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {B : E → ℝ} (hB : Continuous B) (B0 : ∀ x, 0 ≤ B x) (hGB : ∀ x, norm_T p G x ≤ ENNReal.ofReal (B x))
    (x : E) {S : ℝ≥0∞} (hS : norm_T p (fun y => Complex.exp (G y)) x ≤ S) :
    norm_T p (fun y => lsA_Rn n (G y)) x ≤ norm_T p G x ^ n * (3 + n + S) := by
  have hf : norm_T p G x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGB x)
  set a := norm_T p G x with ha
  rcases le_total a 1 with h | h
  · have h1 : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hf).symm
    have h2 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
    refine (lsA_Rn_T p n hG hB B0 hGB x a.toReal ENNReal.toReal_nonneg h1.le).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← h1, add_assoc]
    refine mul_le_mul_right (le_trans ?_ le_self_add) _
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 h2).trans ?_)
    have := Real.exp_one_lt_d9; linarith
  · have sm : ∀ k ∈ range n, ContDiff ℝ ∞ fun y => G y ^ k / (k ! : ℂ) := fun k _ => (hG.pow k).div_const _
    have h1 : norm_T p (fun y => lsA_Rn n (G y)) x ≤ S + ∑ k ∈ range n, a ^ k := by
      unfold lsA_Rn
      have e : (fun y => Complex.exp (G y) - ∑ k ∈ range n, G y ^ k / (k ! : ℂ)) = fun y => Complex.exp (G y) + ∑ k ∈ range n, (-(1 / (k ! : ℂ))) * G y ^ k := by
        funext y; rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1; exact sum_congr rfl fun k _ => by ring
      rw [e]
      have sm' : ∀ k ∈ range n, ContDiff ℝ ∞ fun y => (-(1 / (k ! : ℂ))) * G y ^ k := fun k _ => contDiff_const.mul (hG.pow k)
      refine (norm_T_add_le p (Complex.contDiff_exp.comp hG) (ContDiff.sum sm') x).trans (add_le_add hS ?_)
      refine (lsA_T_sum p _ sm' x).2.trans (sum_le_sum fun k _ => ?_)
      refine (norm_T_mul_le p contDiff_const (hG.pow k) x).trans ?_
      rw [norm_T_const]
      have q1 : ‖-(1 / (k ! : ℂ))‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_neg, norm_div, norm_one, Complex.norm_natCast]
        exact ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (by exact_mod_cast k.factorial_pos) (by positivity))
      have q2 : norm_T p (fun y => G y ^ k) x ≤ a ^ k := by
        have := norm_T_prod_le p (range k) (F := fun _ => G) (fun _ _ => hG) x
        simpa using this
      exact (mul_le_mul' q1 q2).trans (by rw [one_mul])
    refine h1.trans ?_
    have h2 : 1 ≤ a ^ n := one_le_pow₀ h
    have h3 : ∑ k ∈ range n, a ^ k ≤ a ^ n * n := by
      refine (sum_le_card_nsmul _ _ (a ^ n) fun k hk => pow_le_pow_right₀ h (mem_range.1 hk).le).trans ?_
      rw [card_range, nsmul_eq_mul, mul_comm]
    calc S + ∑ k ∈ range n, a ^ k ≤ a ^ n * S + a ^ n * n := add_le_add (le_mul_of_one_le_left' h2) h3
      _ = a ^ n * (n + S) := by ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- `∏(1+W) - 1 - ∑W` is of second order. -/
theorem lsA_prod2 {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι) {W : ι → E → ℂ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) (x : E) :
    norm_T p (fun y => ∏ i ∈ s, (1 + W i y) - 1 - ∑ i ∈ s, W i y) x ≤ (∑ i ∈ s, norm_T p (W i) x) ^ 2 * ∏ i ∈ s, (1 + norm_T p (W i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    have e : (fun y => ∏ i ∈ insert a s, (1 + W i y) - 1 - ∑ i ∈ insert a s, W i y) =
        fun y => (1 + W a y) * (∏ i ∈ s, (1 + W i y) - 1 - ∑ i ∈ s, W i y) + W a y * ∑ i ∈ s, W i y := by
      funext y; rw [prod_insert ha, sum_insert ha]; ring
    have s1 : ContDiff ℝ ∞ fun y => 1 + W a y := contDiff_const.add (hW a)
    have s2 : ContDiff ℝ ∞ fun y => ∑ i ∈ s, W i y := ContDiff.sum fun i _ => hW i
    have s3 : ContDiff ℝ ∞ fun y => ∏ i ∈ s, (1 + W i y) - 1 - ∑ i ∈ s, W i y :=
      ((contDiff_prod fun i _ => contDiff_const.add (hW i)).sub contDiff_const).sub s2
    rw [e, prod_insert ha, sum_insert ha]
    refine (norm_T_add_le p (s1.mul s3) ((hW a).mul s2) x).trans ?_
    set w := norm_T p (W a) x
    set σ := ∑ i ∈ s, norm_T p (W i) x
    set π := ∏ i ∈ s, (1 + norm_T p (W i) x)
    have π1 : 1 ≤ π := one_le_prod₀ fun i _ => le_self_add
    have h1 : norm_T p (fun y => 1 + W a y) x ≤ 1 + w := by
      refine (norm_T_add_le p contDiff_const (hW a) x).trans ?_
      rw [norm_T_const]; simp [w]
    calc _ ≤ (1 + w) * (σ ^ 2 * π) + w * σ :=
          add_le_add ((norm_T_mul_le p s1 s3 x).trans (mul_le_mul' h1 ih))
            ((norm_T_mul_le p (hW a) s2 x).trans (mul_le_mul_right (lsA_T_sum p _ (fun i _ => hW i) x).2 _))
      _ ≤ (1 + w) * (σ ^ 2 * π) + (w * σ) * ((1 + w) * π) := add_le_add le_rfl (le_mul_of_one_le_right' (one_le_mul le_self_add π1))
      _ ≤ (1 + w) * (σ ^ 2 * π) + (w * σ) * ((1 + w) * π) + (w * σ + w ^ 2) * ((1 + w) * π) := le_self_add
      _ = _ := by ring
end Rg
