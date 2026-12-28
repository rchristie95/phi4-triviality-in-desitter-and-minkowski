import FixedCoupling.RgFlow

/-!
# The second-order flow in the new variables

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, "(A2) and the third-order error": "`T_j` is invertible
near 0, uniformly in `j`. The error of the second-order flow is `T_{j+1} ∘ V_pt ∘ T_j⁻¹ - φ̄_j` ... it is `O(d_j |V|³)`,
and its derivatives of order `m ≤ 3` in `V` are `O(d_j |V|^(3-m))`."

Proved:
* `flow_T_inv`, `flow_inv_T`, `flow_Tinv_norm`: an explicit inverse `flow_Tinv` of the change of variables on a ball whose
  radius `flow_rad A` depends only on the bound `A` of `w̄^(1)`, `½ w̄^(**)`, with `‖T⁻¹ U‖ ≤ 2 ‖U‖`;
* `flow_err_deriv`: the statement quoted, for derivatives of every order `n` (with `3 - n` cut off at 0).

Difference from the text: the smallness of the seven coefficients (`flow_Adm`) is a hypothesis; in the text it is derived
from the covariance bounds. The text says "analytic"; here: infinitely differentiable with the bounds.
-/

open Finset

namespace Rg

/-- change of variables as a map -/
noncomputable def flow_T (a b : ℝ) (V : flow_E) : flow_E :=
  (flow_Tg a V.1 V.2.2, flow_Tz a b V.2.1 V.2.2, flow_Tm a V.2.2)

/-- explicit second-order map -/
noncomputable def flow_pt (c : flow_Coef ℝ) (V : flow_E) : flow_E :=
  (flow_ptg c V.1 V.2.2, flow_ptz c V.1 V.2.1 V.2.2, flow_ptm c V.1 V.2.1 V.2.2)

/-- triangular map -/
noncomputable def flow_tri (c : flow_Coef ℝ) (V : flow_E) : flow_E :=
  (flow_trig c V.1, flow_triz c V.1 V.2.1, flow_trim c V.1 V.2.1 V.2.2)

theorem flow_R_eq (c : flow_Coef ℝ) (V : flow_E) :
    flow_R c V = flow_T c.a' c.b' (flow_pt c V) - flow_tri c (flow_T c.a c.b V) := rfl

/-- inverse in the variable `μ` -/
noncomputable def flow_im (a u : ℝ) : ℝ := 2 * u / (1 + √(1 + 4 * a * u))

/-- inverse of the change of variables -/
noncomputable def flow_Tinv (a b : ℝ) (U : flow_E) : flow_E :=
  (U.1 / (1 + 4 * flow_im a U.2.2 * a),
   (U.2.1 + flow_im a U.2.2 ^ 2 * b) / (1 + 2 * flow_im a U.2.2 * a), flow_im a U.2.2)

/-- radius on which the inverse is used -/
noncomputable def flow_rad (A : ℝ) : ℝ := 1 / (16 * (A + 1))

theorem flow_rad_pos {A : ℝ} (hA : 0 ≤ A) : 0 < flow_rad A := by unfold flow_rad; positivity

theorem flow_rad_mul {A : ℝ} (hA : 0 ≤ A) : 16 * (A * flow_rad A) ≤ 1 := by
  unfold flow_rad; field_simp; linarith

theorem flow_au {A a u : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hu : |u| ≤ flow_rad A) : |a * u| ≤ 1 / 16 := by
  rw [abs_mul]
  have := mul_le_mul ha hu (abs_nonneg _) hA
  linarith [flow_rad_mul hA]

theorem flow_im_le (a u : ℝ) : |flow_im a u| ≤ 2 * |u| := by
  have h := Real.sqrt_nonneg (1 + 4 * a * u)
  rw [flow_im, abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 + √(1 + 4 * a * u))]
  exact div_le_self (by positivity) (by linarith)

theorem flow_im_a {A a u : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hu : |u| ≤ flow_rad A) :
    |flow_im a u * a| ≤ 1 / 8 := by
  rw [abs_mul]
  have h1 := flow_im_le a u
  have h2 := flow_au hA ha hu
  rw [abs_mul] at h2
  nlinarith [abs_nonneg a, abs_nonneg u]

/-- `T ∘ T⁻¹ = 1` on the ball. -/
theorem flow_T_inv {A a b : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) {U : flow_E} (hU : ‖U‖ ≤ flow_rad A) :
    flow_T a b (flow_Tinv a b U) = U := by
  have hu : |U.2.2| ≤ flow_rad A := ((norm_snd_le U.2).trans (norm_snd_le U)).trans hU
  have h1 := abs_le.1 (flow_im_a hA ha hu)
  have h2 := abs_le.1 (flow_au hA ha hu)
  have hs : √(1 + 4 * a * U.2.2) ^ 2 = 1 + 4 * a * U.2.2 := Real.sq_sqrt (by nlinarith)
  have hs0 := Real.sqrt_nonneg (1 + 4 * a * U.2.2)
  have e3 : flow_Tm a (flow_im a U.2.2) = U.2.2 := by
    rw [flow_Tm, flow_im]
    set s := √(1 + 4 * a * U.2.2)
    have : 1 + s ≠ 0 := by positivity
    field_simp
    linear_combination (-U.2.2) * hs
  have n1 : 1 + 4 * flow_im a U.2.2 * a ≠ 0 := by nlinarith
  have n2 : 1 + 2 * flow_im a U.2.2 * a ≠ 0 := by nlinarith
  refine Prod.ext ?_ (Prod.ext ?_ e3)
  · simp only [flow_T, flow_Tinv, flow_Tg]
    set m := flow_im a U.2.2
    field_simp
  · simp only [flow_T, flow_Tinv, flow_Tz]
    linear_combination div_mul_cancel₀ (U.2.1 + flow_im a U.2.2 ^ 2 * b) n2

/-- `T⁻¹ ∘ T = 1` near zero, so `T` is injective there. -/
theorem flow_inv_T {A a b : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) {V : flow_E} (hV : ‖V‖ ≤ flow_rad A) :
    flow_Tinv a b (flow_T a b V) = V := by
  have hu : |V.2.2| ≤ flow_rad A := ((norm_snd_le V.2).trans (norm_snd_le V)).trans hV
  have h2 := abs_le.1 (flow_au hA ha hu)
  have e3 : flow_im a (flow_Tm a V.2.2) = V.2.2 := by
    have : 1 + 4 * a * flow_Tm a V.2.2 = (1 + 2 * a * V.2.2) ^ 2 := by rw [flow_Tm]; ring
    rw [flow_im, this, Real.sqrt_sq (by nlinarith), flow_Tm, div_eq_iff (by nlinarith)]
    ring
  have n1 : 1 + 4 * V.2.2 * a ≠ 0 := by nlinarith
  have n2 : 1 + 2 * V.2.2 * a ≠ 0 := by nlinarith
  refine Prod.ext ?_ (Prod.ext ?_ e3)
  · simp only [flow_T, flow_Tinv, e3]
    rw [div_eq_iff n1, flow_Tg]; ring
  · simp only [flow_T, flow_Tinv, e3]
    rw [div_eq_iff n2, flow_Tz]; ring

theorem flow_Tinv_norm {A a b : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ A) {U : flow_E}
    (hU : ‖U‖ ≤ flow_rad A) : ‖flow_Tinv a b U‖ ≤ 2 * ‖U‖ := by
  have hu' : |U.2.2| ≤ ‖U‖ := (norm_snd_le U.2).trans (norm_snd_le U)
  have hz : |U.2.1| ≤ ‖U‖ := (norm_fst_le U.2).trans (norm_snd_le U)
  have hg : |U.1| ≤ ‖U‖ := norm_fst_le U
  have hu := hu'.trans hU
  have h1 := abs_le.1 (flow_im_a hA ha hu)
  have h3 := flow_im_le a U.2.2
  have n0 := norm_nonneg U
  have p1 : 1 / 2 ≤ 1 + 4 * flow_im a U.2.2 * a := by nlinarith
  have p2 : 3 / 4 ≤ 1 + 2 * flow_im a U.2.2 * a := by nlinarith
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · simp only [flow_Tinv, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + 4 * flow_im a U.2.2 * a), div_le_iff₀ (by linarith)]
    nlinarith
  · simp only [flow_Tinv, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + 2 * flow_im a U.2.2 * a), div_le_iff₀ (by linarith)]
    have q : |flow_im a U.2.2 ^ 2 * b| ≤ 1 / 4 * ‖U‖ := by
      rw [abs_mul, abs_pow]
      have q1 : |flow_im a U.2.2| ^ 2 ≤ (2 * ‖U‖) ^ 2 := by gcongr; linarith
      calc _ ≤ (2 * ‖U‖) ^ 2 * A := mul_le_mul q1 hb (abs_nonneg _) (by positivity)
        _ = 4 * (A * ‖U‖) * ‖U‖ := by ring
        _ ≤ 4 * (A * flow_rad A) * ‖U‖ := by gcongr
        _ ≤ _ := by nlinarith [flow_rad_mul hA]
    have := abs_add_le U.2.1 (flow_im a U.2.2 ^ 2 * b)
    nlinarith
  · exact h3.trans (by linarith)

/-- The inverse is smooth in `U` and in the coefficients together. -/
theorem flow_Tinv_smooth {A : ℝ} (hA : 0 ≤ A) {p : flow_E × ℝ × ℝ} (hU : ‖p.1‖ ≤ flow_rad A)
    (ha : |p.2.1| ≤ A) : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => flow_Tinv p.2.1 p.2.2 p.1) p := by
  have hu : |p.1.2.2| ≤ flow_rad A := ((norm_snd_le p.1.2).trans (norm_snd_le p.1)).trans hU
  have h1 := abs_le.1 (flow_im_a hA ha hu)
  have h2 := abs_le.1 (flow_au hA ha hu)
  have hs0 := Real.sqrt_nonneg (1 + 4 * p.2.1 * p.1.2.2)
  have hsq : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => √(1 + 4 * p.2.1 * p.1.2.2)) p := by
    refine ContDiffAt.sqrt (by fun_prop) ?_
    nlinarith
  have him : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => flow_im p.2.1 p.1.2.2) p :=
    ContDiffAt.div (by fun_prop) (contDiffAt_const.add hsq) (by positivity)
  have hA' : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => p.2.1) p := by fun_prop
  have hB' : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => p.2.2) p := by fun_prop
  have hG' : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => p.1.1) p := by fun_prop
  have hZ' : ContDiffAt ℝ ⊤ (fun p : flow_E × ℝ × ℝ => p.1.2.1) p := by fun_prop
  refine ContDiffAt.prodMk (hG'.div (contDiffAt_const.add ((contDiffAt_const.mul him).mul hA')) ?_)
    (ContDiffAt.prodMk ((hZ'.add ((him.pow 2).mul hB')).div
      (contDiffAt_const.add ((contDiffAt_const.mul him).mul hA')) ?_) him)
  · nlinarith
  · nlinarith

/-- Uniform bounds of the derivatives of the inverse. -/
theorem flow_Tinv_deriv (A : ℝ) (hA : 0 ≤ A) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a b, |a| ≤ A → |b| ≤ A →
    ∀ U : flow_E, ‖U‖ < flow_rad (A + 1) / 2 → ∀ i ≤ n, ‖iteratedFDeriv ℝ i (flow_Tinv a b) U‖ ≤ M := by
  have hA1 : 0 ≤ A + 1 := by linarith
  have r0 := flow_rad_pos hA1
  set r := flow_rad (A + 1)
  let F : flow_E × ℝ × ℝ → flow_E := fun p => flow_Tinv p.2.1 p.2.2 p.1
  let O : Set (flow_E × ℝ × ℝ) := Metric.ball 0 r ×ˢ (Metric.ball 0 (A + 1) ×ˢ Metric.ball 0 (A + 1))
  let K : Set (flow_E × ℝ × ℝ) :=
    Metric.closedBall 0 (r / 2) ×ˢ (Metric.closedBall 0 A ×ˢ Metric.closedBall 0 A)
  have hO : IsOpen O := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKO : K ⊆ O := Set.prod_mono (Metric.closedBall_subset_ball (by linarith))
    (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith)))
  have hF : ContDiffOn ℝ ⊤ F O := by
    rintro p ⟨h1, h2, -⟩
    refine (flow_Tinv_smooth hA1 ?_ ?_).contDiffWithinAt
    · exact (mem_ball_zero_iff.1 h1).le
    · exact (mem_ball_zero_iff.1 h2).le
  have hB : ∀ i : ℕ, ∃ M, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ i F O p‖ ≤ M := fun i =>
    hK.exists_bound_of_continuousOn
      ((hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn).mono hKO)
  choose M hM using hB
  let C := ∑ i ∈ range (n + 1), |M i|
  have hC : ∀ i ≤ n, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ i F O p‖ ≤ C := fun i hi p hp =>
    (hM i p hp).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (mem_range.2 (by omega))))
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + n.factorial * C, by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) hC0; linarith,
    fun a b ha hb U hU i hi => ?_⟩
  let j : flow_E → flow_E × ℝ × ℝ := fun U => (U, a, b)
  have hj : ContDiff ℝ ⊤ j := by fun_prop
  let s : Set flow_E := Metric.ball 0 (r / 2)
  have hs : IsOpen s := Metric.isOpen_ball
  have hUs : U ∈ s := mem_ball_zero_iff.2 hU
  have hst : Set.MapsTo j s K := fun x hx =>
    ⟨Metric.ball_subset_closedBall hx, mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 hb⟩
  have hD : ∀ k, 1 ≤ k → k ≤ i → ‖iteratedFDerivWithin ℝ k j s U‖ ≤ (1 : ℝ) ^ k := by
    intro k hk _
    rw [iteratedFDerivWithin_of_isOpen k hs hUs, one_pow]
    have e : j = fun U => (ContinuousLinearMap.inl ℝ flow_E (ℝ × ℝ)) U + ((0 : flow_E), a, b) := by
      funext U; simp [j]
    have e1 : ∀ x, HasFDerivAt j (ContinuousLinearMap.inl ℝ flow_E (ℝ × ℝ)) x := fun x => by
      rw [e]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _
    rcases k with _ | _ | k
    · omega
    · rw [zero_add, norm_iteratedFDeriv_one, (e1 U).fderiv]
      exact ContinuousLinearMap.norm_inl_le_one ..
    · have : iteratedFDeriv ℝ (k + 1 + 1) j U = 0 := by
        refine ContinuousMultilinearMap.ext fun v => ?_
        rw [iteratedFDeriv_succ_apply_right]
        have : fderiv ℝ j = fun _ => ContinuousLinearMap.inl ℝ flow_E (ℝ × ℝ) := by
          ext1 x; exact (e1 x).fderiv
        rw [this, iteratedFDeriv_const_of_ne (by omega)]; rfl
      rw [this]; simp
  have := norm_iteratedFDerivWithin_comp_le (n := i) (N := ⊤) hF hj.contDiffOn (by exact_mod_cast le_top)
    hO.uniqueDiffOn hs.uniqueDiffOn (hst.mono_right hKO) hUs (C := C) (D := 1)
    (fun k hk => hC k (hk.trans hi) _ (hst hUs)) hD
  rw [iteratedFDerivWithin_of_isOpen i hs hUs, one_pow, mul_one] at this
  refine (show ‖iteratedFDeriv ℝ i (flow_Tinv a b) U‖ ≤ i.factorial * C from this).trans ?_
  have hf : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  nlinarith

/-- **The second-order flow is triangular up to third order, in the new variables.** For all data with bounds `A, d`,
`‖D^n (T_{j+1} ∘ V_pt ∘ T_j⁻¹ - φ̄_j)(U)‖ ≤ C d ‖U‖^(3-n)` for `‖U‖ < r`; `C` depends on `A, n` and `r` on `A`. -/
theorem flow_err_deriv (A : ℝ) (hA : 0 ≤ A) : ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ d c, flow_Adm A d c → ∀ U : flow_E, ‖U‖ < r →
      flow_T c.a c.b (flow_Tinv c.a c.b U) = U ∧
      ‖iteratedFDeriv ℝ n (fun U => flow_T c.a' c.b' (flow_pt c (flow_Tinv c.a c.b U)) - flow_tri c U) U‖
        ≤ C * d * ‖U‖ ^ (3 - n) := by
  have hA1 : 0 ≤ A + 1 := by linarith
  have r0 := flow_rad_pos hA1
  have hrr : flow_rad (A + 1) ≤ flow_rad A := by
    unfold flow_rad; gcongr; linarith
  have hr1 : flow_rad (A + 1) ≤ 1 := by
    unfold flow_rad; rw [div_le_one (by positivity)]; linarith
  refine ⟨flow_rad (A + 1) / 2, by positivity, fun n => ?_⟩
  choose C hC hR using flow_rem_deriv A hA
  obtain ⟨M, hM1, hM⟩ := flow_Tinv_deriv A hA n
  let S := ∑ i ∈ range (n + 1), C i
  have hS : ∀ i ≤ n, C i ≤ S := fun i hi =>
    single_le_sum (f := C) (fun i _ => hC i) (mem_range.2 (by omega))
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hC i
  refine ⟨n.factorial * (S * 2 ^ 3) * M ^ n, by positivity, fun d c hc U hU => ?_⟩
  have hU' : ‖U‖ ≤ flow_rad A := by linarith
  refine ⟨flow_T_inv hA hc.ha hU', ?_⟩
  let s : Set flow_E := Metric.ball 0 (flow_rad (A + 1) / 2)
  have hs : IsOpen s := Metric.isOpen_ball
  have hUs : U ∈ s := mem_ball_zero_iff.2 hU
  have ev : (fun U => flow_T c.a' c.b' (flow_pt c (flow_Tinv c.a c.b U)) - flow_tri c U)
      =ᶠ[nhds U] flow_R c ∘ flow_Tinv c.a c.b := by
    filter_upwards [hs.mem_nhds hUs] with W hW
    have hW' : ‖W‖ ≤ flow_rad A := by have := mem_ball_zero_iff.1 hW; linarith
    rw [Function.comp, flow_R_eq, flow_T_inv hA hc.ha hW']
  rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
  have hTs : ContDiffOn ℝ ⊤ (flow_Tinv c.a c.b) s := fun W hW => by
    have hW' : ‖W‖ ≤ flow_rad A := by have := mem_ball_zero_iff.1 hW; linarith
    have := (flow_Tinv_smooth (p := (W, c.a, c.b)) hA hW' hc.ha).comp W
      (show ContDiffAt ℝ ⊤ (fun U : flow_E => (U, c.a, c.b)) W by fun_prop)
    exact this.contDiffWithinAt
  have hV := flow_Tinv_norm hA hc.ha hc.hb hU'
  have hV1 : ‖flow_Tinv c.a c.b U‖ ≤ 1 := by linarith
  have d0 := hc.d0
  have n0 := norm_nonneg U
  have := norm_iteratedFDerivWithin_comp_le (n := n) (N := ⊤) (t := Set.univ)
    (flow_R_contDiff c).contDiffOn hTs (by exact_mod_cast le_top) uniqueDiffOn_univ hs.uniqueDiffOn
    (Set.mapsTo_univ _ _) hUs (C := S * 2 ^ 3 * d * ‖U‖ ^ (3 - n)) (D := M) (fun i hi => ?_) (fun i h1 hi => ?_)
  · rw [iteratedFDerivWithin_of_isOpen n hs hUs] at this
    refine this.trans (le_of_eq (by ring))
  · rw [iteratedFDerivWithin_univ]
    refine (hR i d c hc _ hV1).trans ?_
    have h1 : ‖flow_Tinv c.a c.b U‖ ^ (3 - i) ≤ 2 ^ 3 * ‖U‖ ^ (3 - n) := by
      calc _ ≤ (2 * ‖U‖) ^ (3 - i) := by gcongr
        _ = 2 ^ (3 - i) * ‖U‖ ^ (3 - i) := mul_pow _ _ _
        _ ≤ 2 ^ 3 * ‖U‖ ^ (3 - n) := by
          refine mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
            (pow_le_pow_of_le_one n0 (by linarith) (by omega)) (by positivity) (by positivity)
    calc _ ≤ S * d * (2 ^ 3 * ‖U‖ ^ (3 - n)) := by
          have := hS i hi
          gcongr
      _ = _ := by ring
  · rw [iteratedFDerivWithin_of_isOpen i hs hUs]
    exact (hM _ _ hc.ha hc.hb U hU i hi).trans (le_self_pow₀ hM1 (by omega))

end Rg
