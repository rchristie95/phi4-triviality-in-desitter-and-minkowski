import RealTime.AdsMHe
/-!
# A smooth convex cutoff from below

`Ph δ u`: zero for `u ≤ δ`, smooth, convex, `0 ≤ Ph' ≤ 1`, `u - 2δ ≤ Ph δ u ≤ u Ph'(u)` for `u ≥ 0`, and `Ph''` vanishes outside `[δ, 2δ]` and is at most `C/δ`.
For `u` smooth in the half-space and small at its boundary and at infinity, `Ph δ ∘ u` is smooth with compact support in the half-space.
-/
open Filter Topology MeasureTheory FlatTriviality
namespace RealTime.AdsM
open RealTime.Soft

noncomputable def dPh (δ s : ℝ) : ℝ := Real.smoothTransition (s / δ - 1)
noncomputable def Ph (δ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, dPh δ s
/-- The second derivative. -/
noncomputable def ddPh (δ s : ℝ) : ℝ := deriv (dPh δ) s

variable {δ : ℝ}

lemma dPh_smooth (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (dPh δ) := Real.smoothTransition.contDiff.comp (by fun_prop)
lemma dPh_nn (δ s : ℝ) : 0 ≤ dPh δ s := Real.smoothTransition.nonneg _
lemma dPh_le (δ s : ℝ) : dPh δ s ≤ 1 := Real.smoothTransition.le_one _
lemma dPh_mono (δ0 : 0 < δ) : Monotone (dPh δ) := fun s t h => Real.smoothTransition.monotone (by gcongr)
lemma dPh_zero (δ0 : 0 < δ) {s : ℝ} (h : s ≤ δ) : dPh δ s = 0 := Real.smoothTransition.zero_of_nonpos (by have := (div_le_one δ0).2 h; linarith)
lemma dPh_one (δ0 : 0 < δ) {s : ℝ} (h : 2 * δ ≤ s) : dPh δ s = 1 := Real.smoothTransition.one_of_one_le (by have := (le_div_iff₀ δ0).2 h; linarith)

lemma Ph_der (δ u : ℝ) : HasDerivAt (Ph δ) (dPh δ u) u := by
  have c := (dPh_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

lemma Ph_deriv (δ : ℝ) : deriv (Ph δ) = dPh δ := funext fun u => (Ph_der δ u).deriv

lemma Ph_smooth (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Ph δ) := by
  rw [contDiff_infty_iff_deriv, Ph_deriv]
  exact ⟨fun u => (Ph_der δ u).differentiableAt, dPh_smooth δ⟩

lemma Ph_zero (δ0 : 0 < δ) {u : ℝ} (h : u ≤ δ) : Ph δ u = 0 := by
  unfold Ph
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => dPh_zero δ0 ?_]
  · simp
  · rcases Set.mem_uIcc.1 hs with q | q <;> linarith [q.1, q.2]

lemma Ph_nn (δ0 : 0 < δ) (u : ℝ) : 0 ≤ Ph δ u := by
  rcases le_total u δ with h | h
  · rw [Ph_zero δ0 h]
  · exact intervalIntegral.integral_nonneg (δ0.le.trans h) fun s _ => dPh_nn δ s

lemma Ph_low (δ0 : 0 < δ) (u : ℝ) : u - 2 * δ ≤ Ph δ u := by
  rcases le_total u (2 * δ) with h | h
  · linarith [Ph_nn δ0 u]
  · have c := (dPh_smooth δ).continuous
    have e : Ph δ u = Ph δ (2 * δ) + ∫ s in (2 * δ)..u, dPh δ s := (intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)).symm
    have e2 : ∫ s in (2 * δ)..u, dPh δ s = u - 2 * δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1) fun s hs => dPh_one δ0 ?_]
      · simp
      · rw [Set.uIcc_of_le h] at hs; exact hs.1
    rw [e, e2]; linarith [Ph_nn δ0 (2 * δ)]

lemma Ph_up (δ0 : 0 < δ) {u : ℝ} (u0 : 0 ≤ u) : Ph δ u ≤ u * dPh δ u := by
  have c := (dPh_smooth δ).continuous
  have := intervalIntegral.integral_mono_on (μ := volume) u0 (c.intervalIntegrable 0 u) (intervalIntegrable_const (c := dPh δ u)) fun s hs => dPh_mono δ0 hs.2
  simpa [Ph] using this

lemma Ph_le (δ0 : 0 < δ) {u : ℝ} (u0 : 0 ≤ u) : Ph δ u ≤ u := (Ph_up δ0 u0).trans (mul_le_of_le_one_right u0 (dPh_le _ _))

lemma ddPh_nn (δ0 : 0 < δ) (s : ℝ) : 0 ≤ ddPh δ s := (dPh_mono δ0).deriv_nonneg
lemma ddPh_cont (δ : ℝ) : Continuous (ddPh δ) := (dPh_smooth δ).continuous_deriv (by simp)
lemma ddPh_out (δ0 : 0 < δ) {s : ℝ} (h : s < δ ∨ 2 * δ < s) : ddPh δ s = 0 := by
  unfold ddPh
  rcases h with h | h
  · have : dPh δ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [gt_mem_nhds h] with t ht using dPh_zero δ0 ht.le
    rw [this.deriv_eq, deriv_const]
  · have : dPh δ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [lt_mem_nhds h] with t ht using dPh_one δ0 ht.le
    rw [this.deriv_eq, deriv_const]

lemma ddPh_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ s, ddPh δ s ≤ C / δ := by
  have h : ∀ {s : ℝ}, s < 1 ∨ 2 * 1 < s → ddPh 1 s = 0 := fun h => ddPh_out one_pos h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1 : ℝ) 2) (ddPh_cont 1).continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 ⟨le_rfl, one_le_two⟩)
  refine ⟨C, C0, fun δ δ0 s => ?_⟩
  have b : ∀ t, ddPh 1 t ≤ C := fun t => by
    by_cases k : t ∈ Set.Icc (1 : ℝ) 2
    · exact (le_abs_self _).trans (hC t k)
    · rw [h (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at k; simpa using k)]; exact C0
  have e : dPh δ = fun s => dPh 1 (s / δ) := by ext s; unfold dPh; rw [div_one]
  have d : HasDerivAt (dPh δ) (ddPh 1 (s / δ) * (1 / δ)) s := by
    rw [e]
    have i : HasDerivAt (fun s : ℝ => s / δ) (1 / δ) s := (hasDerivAt_id s).div_const δ
    exact HasDerivAt.comp (h₂ := dPh 1) s (((dPh_smooth 1).differentiable (by simp)) (s / δ)).hasDerivAt i
  unfold ddPh
  rw [d.deriv, mul_one_div]
  exact div_le_div_of_nonneg_right (b _) δ0.le

/-- The superlevel sets of `wb` are compact in the half-space. -/
lemma wb_sup {c : ℝ} (c0 : 0 < c) : ∃ d R : ℝ, 0 < d ∧ 0 < R ∧ ∀ y : E4, c ≤ wb y → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R := by
  refine ⟨c, 1 / c, c0, by positivity, fun y h => ?_⟩
  set N := ∑ i, y i ^ 2 with hN
  have N0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p : 0 < (1 + N) ^ 2 := by positivity
  unfold wb at h
  rw [← hN, ← div_eq_mul_inv, le_div_iff₀ p] at h
  have y0 : 0 < y 3 := lt_of_lt_of_le (by positivity) h
  have y1 : y 3 ≤ 1 + N := by
    have : y 3 ^ 2 ≤ N := Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
    nlinarith [sq_nonneg (y 3 - 1)]
  have h1 : 1 ≤ (1 + N) ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ c0]
  have : c * (1 + N) * (1 + N) ≤ 1 * (1 + N) := by nlinarith
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

/-- **The cutoff of a potential.** -/
lemma Ph_comp {u : E4 → ℝ} (su : ∀ y : E4, 0 < y 3 → ContDiffAt ℝ (⊤ : ℕ∞) u y) {C : ℝ} (C0 : 0 ≤ C) (hu : ∀ y : E4, 0 < y 3 → u y ≤ C * wb y) (hu' : ∀ y : E4, y 3 ≤ 0 → u y = 0) (δ0 : 0 < δ) :
    ∃ d R : ℝ, 0 < d ∧ 0 < R ∧ (∀ y : E4, δ ≤ u y → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun y => Ph δ (u y)) ∧ Inside fun y => Ph δ (u y) := by
  obtain ⟨d, R, d0, R0, h⟩ := wb_sup (show 0 < δ / (C + 1) by positivity)
  have H : ∀ y : E4, δ ≤ u y → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R := fun y hy => by
    have y0 : 0 < y 3 := by by_contra k; rw [hu' y (not_lt.1 k)] at hy; linarith
    refine h y ?_
    rw [div_le_iff₀ (by positivity)]
    have := hu y y0
    have := wb_pos y0
    nlinarith
  have cl : IsClosed {y : E4 | d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R} := (isClosed_le continuous_const (continuous_apply 3)).inter (isClosed_le (show Continuous fun y : E4 => ∑ i, y i ^ 2 by fun_prop) continuous_const)
  have ts : tsupport (fun y => Ph δ (u y)) ⊆ {y : E4 | d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R} := closure_minimal (fun y hy => H y (by by_contra k; exact hy (Ph_zero δ0 (not_le.1 k).le))) cl
  have sm : ContDiff ℝ (⊤ : ℕ∞) fun y => Ph δ (u y) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases y0 : 0 < y 3
    · exact (Ph_smooth δ).contDiffAt.comp y (su y y0)
    · have : (fun y => Ph δ (u y)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport fun y => Ph δ (u y)).isOpen_compl.mem_nhds fun k => y0 (d0.trans_le (ts k).1)] with z hz
        exact image_eq_zero_of_notMem_tsupport (f := fun y => Ph δ (u y)) hz
      exact contDiffAt_const.congr_of_eventuallyEq this
  refine ⟨d, R, d0, R0, H, sm, sm.continuous, ?_, fun y hy => d0.trans_le (ts hy).1⟩
  refine HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall 0 (R + 1)) (isCompact_closedBall _ _) fun y hy => ?_
  have q := (ts (subset_tsupport _ hy)).2
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have : y i ^ 2 ≤ ∑ i, y i ^ 2 := Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

/-- The Laplacian of a composition, at a point where `F` is smooth. -/
lemma lap_Ph {u : E4 → ℝ} (su : ∀ y : E4, 0 < y 3 → ContDiffAt ℝ (⊤ : ℕ∞) u y) {y : E4} (y0 : 0 < y 3) :
    lap (fun z => Ph δ (u z)) y = dPh δ (u y) * lap u y + ddPh δ (u y) * ∑ i, pd i u y ^ 2 := by
  set χ := chI (y 3) (∑ i, y i ^ 2 + 1) with hχ
  have sv : ContDiff ℝ (⊤ : ℕ∞) fun z => χ z * u z := cut_smooth (chI_smooth _ _) (chI_in y0 _).2.2 su
  have near : (fun z => χ z * u z) =ᶠ[𝓝 y] u := by
    have h1 : ∀ᶠ z : E4 in 𝓝 y, y 3 / 2 < z 3 := (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (by show y 3 / 2 < y 3; linarith)
    have h2 : ∀ᶠ z : E4 in 𝓝 y, ∑ i, z i ^ 2 < ∑ i, y i ^ 2 + 1 := (isOpen_lt (show Continuous fun y : E4 => ∑ i, y i ^ 2 by fun_prop) continuous_const).mem_nhds (lt_add_one (∑ i, y i ^ 2))
    filter_upwards [h1, h2] with z h1 h2
    rw [hχ, chI_one y0 h1.le h2.le, one_mul]
  have L := lap_comp (Ph_smooth δ) sv y
  have n2 : (fun z => Ph δ (χ z * u z)) =ᶠ[𝓝 y] fun z => Ph δ (u z) := near.fun_comp (Ph δ)
  have n3 : ∀ i, pd i (fun z => χ z * u z) y = pd i u y := fun i => by unfold pd; rw [near.fderiv_eq]
  rw [lap_near n2, lap_near near] at L
  simp only [n3, Ph_deriv, near.eq_of_nhds] at L
  exact L

end RealTime.AdsM
