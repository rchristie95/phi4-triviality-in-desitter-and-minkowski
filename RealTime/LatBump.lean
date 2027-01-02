import RealTime.LatStatement

/-!
# Smearing in time

`bump ε`: a continuous function `≥ 0` on `ℝ`, zero outside `(0, ε)`, with integral one.  `riemann`: its Riemann sums.  `ten h ε = bump ε ⊗ h` as a test function on `ℝ⁴`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

/-- A tent on `(0, ε)`. -/
noncomputable def tent (ε t : ℝ) : ℝ := max 0 (min t (ε - t))

lemma tent_cont (ε : ℝ) : Continuous (tent ε) := by unfold tent; fun_prop
lemma tent_nonneg (ε t : ℝ) : 0 ≤ tent ε t := le_max_left _ _
lemma tent_ne {ε t : ℝ} (h : tent ε t ≠ 0) : 0 < t ∧ t < ε := by
  unfold tent at h
  have h : 0 < min t (ε - t) := by
    by_contra k; exact h (max_eq_left (not_lt.1 k))
  rw [lt_min_iff] at h; exact ⟨h.1, by linarith [h.2]⟩

lemma tent_supp (ε : ℝ) : HasCompactSupport (tent ε) := HasCompactSupport.intro (isCompact_Icc (a := 0) (b := ε)) fun t ht => by
  by_contra h; exact ht ⟨(tent_ne h).1.le, (tent_ne h).2.le⟩

lemma tent_int {ε : ℝ} (ε0 : 0 < ε) : 0 < ∫ t, tent ε t :=
  (tent_cont ε).integral_pos_of_hasCompactSupport_nonneg_ne_zero (tent_supp ε) (tent_nonneg ε) (x := ε / 2) (by unfold tent; rw [show ε - ε / 2 = ε / 2 by ring, min_self, max_eq_right (by linarith)]; linarith)

/-- The normalised tent. -/
noncomputable def bump (ε t : ℝ) : ℝ := tent ε t / ∫ t, tent ε t

lemma bump_cont (ε : ℝ) : Continuous (bump ε) := (tent_cont ε).div_const _
lemma bump_nonneg (ε t : ℝ) : 0 ≤ bump ε t := div_nonneg (tent_nonneg _ _) (integral_nonneg fun _ => tent_nonneg _ _)
lemma bump_ne {ε t : ℝ} (h : bump ε t ≠ 0) : 0 < t ∧ t < ε := tent_ne fun k => h (by unfold bump; rw [k, zero_div])
lemma bump_supp (ε : ℝ) : HasCompactSupport (bump ε) := HasCompactSupport.intro (isCompact_Icc (a := 0) (b := ε)) fun t ht => by
  by_contra h; exact ht ⟨(bump_ne h).1.le, (bump_ne h).2.le⟩
lemma bump_int (ε : ℝ) : Integrable (bump ε) := (bump_cont ε).integrable_of_hasCompactSupport (bump_supp ε)
lemma bump_one {ε : ℝ} (ε0 : 0 < ε) : ∫ t, bump ε t = 1 := by unfold bump; rw [integral_div, div_self (tent_int ε0).ne']

/-- **Riemann sums.** -/
theorem riemann {ε : ℝ} (ε0 : 0 < ε) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) {K : ℕ → ℕ} (hK : ∀ n, ε ≤ a n * K n) (hK' : ∀ n, a n * K n ≤ ε + a n) :
    Tendsto (fun n => ∑ j ∈ range (K n), a n * bump ε (a n * j)) atTop (𝓝 1) := by
  have uc : UniformContinuous (bump ε) := (bump_supp ε).uniformContinuous_of_continuous (bump_cont ε)
  refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc (δ / (2 * (ε + 1))) (by positivity)
  filter_upwards [a0.eventually_lt_const η0, a0.eventually_lt_const one_pos] with n h1 h2
  have p := ap n
  have I : ∀ x y : ℝ, IntervalIntegrable (bump ε) volume x y := fun x y => (bump_cont ε).intervalIntegrable _ _
  have e1 : (1 : ℝ) = ∫ t in (0 : ℝ)..(a n * K n), bump ε t := by
    rw [← bump_one ε0, intervalIntegral.integral_of_le (by have := hK n; linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    by_contra h
    exact ht ⟨(bump_ne h).1, by linarith [(bump_ne h).2, hK n]⟩
  have e2 : ∑ j ∈ range (K n), ∫ t in (a n * (j : ℕ))..(a n * ((j + 1 : ℕ) : ℝ)), bump ε t = ∫ t in (0 : ℝ)..(a n * K n), bump ε t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := bump ε) (μ := volume) (a := fun j : ℕ => a n * (j : ℝ)) (n := K n) fun _ _ => I _ _
    simpa using this
  have e3 : ∀ j : ℕ, a n * bump ε (a n * j) = ∫ _ in (a n * (j : ℕ))..(a n * ((j + 1 : ℕ) : ℝ)), bump ε (a n * j) := fun j => by
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  rw [Real.dist_eq, e1, ← e2, ← sum_sub_distrib]
  have b : ∀ j ∈ range (K n), |a n * bump ε (a n * j) - ∫ t in (a n * (j : ℕ))..(a n * ((j + 1 : ℕ) : ℝ)), bump ε t| ≤ δ / (2 * (ε + 1)) * a n := fun j _ => by
    rw [e3, ← intervalIntegral.integral_sub intervalIntegrable_const (I _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a n * (j : ℕ)) (b := a n * ((j + 1 : ℕ) : ℝ)) (f := fun t => bump ε (a n * j) - bump ε t) (C := δ / (2 * (ε + 1))) fun t ht => by
      rw [Set.uIoc_of_le (by push_cast; nlinarith)] at ht
      push_cast at ht
      refine (hη ?_).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.1])]
      nlinarith [ht.2]
    rw [Real.norm_eq_abs] at this
    refine this.trans_eq ?_
    congr 1; push_cast; rw [show a n * ((j : ℝ) + 1) - a n * j = a n by ring, abs_of_pos p]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum b)).trans_lt ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have : (K n : ℝ) * (δ / (2 * (ε + 1)) * a n) = δ / (2 * (ε + 1)) * (a n * K n) := by ring
  rw [this]
  calc _ ≤ δ / (2 * (ε + 1)) * (ε + 1) := by gcongr; linarith [hK' n]
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

/-- Test functions on space vanish outside a cube. -/
lemma test3_sup (h : Test3) : ∃ R : ℝ, 1 ≤ R ∧ (∀ y, R ≤ ‖y‖ → h y = 0) ∧ ∀ y, |h y| ≤ R := by
  obtain ⟨R, hR⟩ := h.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := h.hasCompactSupport.exists_bound_of_continuous h.continuous
  have m1 := (le_max_left R C).trans (le_max_left (max R C) 0)
  have m2 := (le_max_right R C).trans (le_max_left (max R C) 0)
  refine ⟨max (max R C) 0 + 1, by linarith [le_max_right (max R C) 0], fun y hy => ?_, fun y => (hC y).trans (by linarith)⟩
  by_contra k
  linarith [hR y (subset_tsupport _ k)]

/-- `bump ε ⊗ h`. -/
noncomputable def ten (ε : ℝ) (h : Test3) : Test :=
  ⟨⟨fun y => bump ε (y 0) * h (Fin.tail y), by have := bump_cont ε; have := h.continuous; unfold Fin.tail; fun_prop⟩, by
    obtain ⟨R, -, hR, -⟩ := test3_sup h
    refine HasCompactSupport.intro (isCompact_closedBall 0 (max (max R |ε|) 0)) fun y hy => ?_
    rw [mem_closedBall_zero_iff] at hy
    by_contra k
    obtain ⟨k1, k2⟩ := mul_ne_zero_iff.1 k
    refine hy ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => Fin.cases ?_ (fun i => ?_) i)
    · rw [Real.norm_eq_abs, abs_of_pos (bump_ne k1).1]
      exact ((bump_ne k1).2.le.trans (le_abs_self ε)).trans ((le_max_right R _).trans (le_max_left _ _))
    · have : ‖Fin.tail y‖ < R := by by_contra l; exact k2 (hR _ (not_lt.1 l))
      exact ((norm_le_pi_norm (Fin.tail y) i).trans this.le).trans ((le_max_left R _).trans (le_max_left _ _))⟩

lemma ten_apply (ε : ℝ) (h : Test3) (y : Fin 4 → ℝ) : ten ε h y = bump ε (y 0) * h (Fin.tail y) := rfl

lemma ten_pos (ε : ℝ) (h : Test3) : PosTime (ten ε h) := fun _ hy => (bump_ne (mul_ne_zero_iff.1 hy).1).1

end RealTime.Lat
