import RealTime.DsMGr

/-!
# The kernels `(cosh t - c)^(-3/2)` for `t ≥ ε`

`DD m t c` is `(-Δ + m)` applied to the kernel, `(∂_t² - (9/4 - m)) (cosh t - c)^(-3/2)`.  Multiplied by `cM m t` it is the derivative of `BB m t c` (`BB_int`).
-/

open MeasureTheory Filter Topology

namespace RealTime.DsM

variable {m : ℝ}

noncomputable def DD (m t c : ℝ) : ℝ := 15 / 4 * Real.sinh t ^ 2 * (Real.cosh t - c) ^ (-(7 / 2) : ℝ) - 3 / 2 * Real.cosh t * (Real.cosh t - c) ^ (-(5 / 2) : ℝ)
  - (9 / 4 - m) * (Real.cosh t - c) ^ (-(3 / 2) : ℝ)

noncomputable def BB (m t c : ℝ) : ℝ := cM m t * (-(3 / 2) * Real.sinh t * (Real.cosh t - c) ^ (-(5 / 2) : ℝ)) - sM m t * (Real.cosh t - c) ^ (-(3 / 2) : ℝ)

/-- The dominating function. -/
noncomputable def gg (m t : ℝ) : ℝ := Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ)

lemma gg_int (km : kap m < 3 / 2) : Integrable (gg m) := rap_int (kap_nonneg m) km

lemma X_pos {t c : ℝ} (ht : 0 < t) (hc : c ≤ 1) : 0 < Real.cosh t - c := by linarith [Real.one_lt_cosh.2 ht.ne']

lemma pow_der (a : ℝ) {t c : ℝ} (h : 0 < Real.cosh t - c) : HasDerivAt (fun t : ℝ => (Real.cosh t - c) ^ (-a)) (-a * Real.sinh t * (Real.cosh t - c) ^ (-(a + 1))) t := by
  have := ((Real.hasDerivAt_cosh t).sub_const c).rpow_const (p := -a) (Or.inl h.ne')
  refine this.congr_deriv ?_
  rw [show -a - 1 = -(a + 1) by ring]; ring

lemma BB_der (m : ℝ) {t c : ℝ} (h : 0 < Real.cosh t - c) : HasDerivAt (fun t => BB m t c) (cM m t * DD m t c) t := by
  have p1 := pow_der (5 / 2) h
  have p2 := pow_der (3 / 2) h
  refine (((cM_der m t).mul (((Real.hasDerivAt_sinh t).const_mul (-(3 / 2) : ℝ)).mul p1)).sub ((sM_der m t).mul p2)).congr_deriv ?_
  rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num, show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num]
  simp only [Pi.mul_apply, DD]; ring

lemma sh_le (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by rw [← Real.cosh_abs, Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le

lemma ch_up (a t : ℝ) : Real.cosh t * Real.cosh t ^ (-(a + 1)) = Real.cosh t ^ (-a) := by
  have c := Real.cosh_pos t
  nth_rewrite 1 [← Real.rpow_one (Real.cosh t)]; rw [← Real.rpow_add c]; congr 1; ring

/-- The bounds for `t ≥ ε`. -/
lemma ray (m : ℝ) {ε : ℝ} (h : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ε ≤ t → ∀ c, c ≤ 1 →
    |cM m t * (Real.cosh t - c) ^ (-(3 / 2) : ℝ)| ≤ C * gg m t ∧ |cM m t * DD m t c| ≤ C * gg m t ∧ |BB m t c| ≤ C * gg m t := by
  set δ : ℝ := 1 - (Real.cosh ε)⁻¹ with hδ
  have c1 : 1 < Real.cosh ε := Real.one_lt_cosh.2 h.ne'
  have δ0 : 0 < δ := sub_pos.2 (inv_lt_one_of_one_lt₀ c1)
  set d3 := δ ^ (-(3 / 2) : ℝ) with h3
  set d5 := δ ^ (-(5 / 2) : ℝ) with h5
  set d7 := δ ^ (-(7 / 2) : ℝ) with h7
  have p3 : 0 < d3 := Real.rpow_pos_of_pos δ0 _
  have p5 : 0 < d5 := Real.rpow_pos_of_pos δ0 _
  have p7 : 0 < d7 := Real.rpow_pos_of_pos δ0 _
  refine ⟨15 / 4 * d7 + 3 / 2 * d5 + |9 / 4 - m| * d3 + √|9 / 4 - m| * d3 + d3, by positivity, fun t ht c hc => ?_⟩
  have t0 : 0 < t := h.trans_le ht
  have C0 := Real.cosh_pos t
  have X0 := X_pos t0 hc
  have a : δ * Real.cosh t ≤ Real.cosh t - c := by
    have h1 : Real.cosh ε ≤ Real.cosh t := by rw [Real.cosh_le_cosh, abs_of_pos h, abs_of_pos t0]; exact ht
    have h2 : 1 ≤ (Real.cosh ε)⁻¹ * Real.cosh t := by rw [inv_mul_eq_div, le_div_iff₀ (by linarith), one_mul]; exact h1
    rw [hδ, sub_mul, one_mul]; linarith
  have q : ∀ a' : ℝ, 0 ≤ a' → (Real.cosh t - c) ^ (-a') ≤ δ ^ (-a') * Real.cosh t ^ (-a') := fun a' ha => by
    rw [← Real.mul_rpow δ0.le C0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos δ0 C0) a (by linarith)
  have q3 := q (3 / 2) (by norm_num)
  have q5 := q (5 / 2) (by norm_num)
  have q7 := q (7 / 2) (by norm_num)
  have n3 : 0 ≤ (Real.cosh t - c) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg X0.le _
  have n5 : 0 ≤ (Real.cosh t - c) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg X0.le _
  have n7 : 0 ≤ (Real.cosh t - c) ^ (-(7 / 2) : ℝ) := Real.rpow_nonneg X0.le _
  have u := ch_up (3 / 2) t
  have u' := ch_up (5 / 2) t
  rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num] at u
  rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num] at u'
  rw [← h3] at q3; rw [← h5] at q5; rw [← h7] at q7
  set w := Real.cosh t ^ (-(3 / 2) : ℝ) with hw
  have w0 : 0 < w := Real.rpow_pos_of_pos C0 _
  set k := Real.cosh (kap m * t) with hk
  have k0 : 0 < k := Real.cosh_pos _
  have cb := cM_le m t
  have sb := sM_le m t
  -- the pieces
  have b1 : |15 / 4 * Real.sinh t ^ 2 * (Real.cosh t - c) ^ (-(7 / 2) : ℝ)| ≤ 15 / 4 * d7 * w := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg n7, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have s2 : |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (sh_le t) 2
    calc _ ≤ 15 / 4 * Real.cosh t ^ 2 * (d7 * Real.cosh t ^ (-(7 / 2) : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left s2 (by norm_num)) q7 n7 (by positivity)
      _ = _ := by rw [← u, ← u']; ring
  have b2 : |3 / 2 * Real.cosh t * (Real.cosh t - c) ^ (-(5 / 2) : ℝ)| ≤ 3 / 2 * d5 * w := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 3 / 2 * Real.cosh t * (d5 * Real.cosh t ^ (-(5 / 2) : ℝ)) := mul_le_mul_of_nonneg_left q5 (by positivity)
      _ = _ := by rw [← u]; ring
  have b3 : |(9 / 4 - m) * (Real.cosh t - c) ^ (-(3 / 2) : ℝ)| ≤ |9 / 4 - m| * d3 * w := by
    rw [abs_mul, abs_of_nonneg n3, mul_assoc]; exact mul_le_mul_of_nonneg_left q3 (abs_nonneg _)
  have b4 : |-(3 / 2) * Real.sinh t * (Real.cosh t - c) ^ (-(5 / 2) : ℝ)| ≤ 3 / 2 * d5 * w := by
    rw [abs_mul, abs_mul, abs_of_nonneg n5, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    calc _ ≤ 3 / 2 * Real.cosh t * (d5 * Real.cosh t ^ (-(5 / 2) : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left (sh_le t) (by norm_num)) q5 n5 (by positivity)
      _ = _ := by rw [← u]; ring
  have kw : 0 ≤ k * w := (mul_pos k0 w0).le
  have e7 : 0 ≤ 15 / 4 * d7 * (k * w) := by positivity
  have e5 : 0 ≤ 3 / 2 * d5 * (k * w) := by positivity
  have e3 : 0 ≤ |9 / 4 - m| * d3 * (k * w) := by positivity
  have e3' : 0 ≤ √|9 / 4 - m| * d3 * (k * w) := by positivity
  have e0 : 0 ≤ d3 * (k * w) := by positivity
  have gt : gg m t = k * w := rfl
  rw [gt]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg n3]
    have := mul_le_mul cb q3 n3 k0.le
    nlinarith
  · have : |DD m t c| ≤ (15 / 4 * d7 + 3 / 2 * d5 + |9 / 4 - m| * d3) * w := by
      unfold DD
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      calc _ ≤ _ := add_le_add (add_le_add b1 b2) b3
        _ = _ := by ring
    rw [abs_mul]
    have := mul_le_mul cb this (abs_nonneg _) k0.le
    nlinarith
  · unfold BB
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (sM m t), abs_of_nonneg n3]
    have a1 := mul_le_mul cb b4 (abs_nonneg _) k0.le
    have a2 := mul_le_mul sb q3 n3 (by positivity)
    nlinarith

lemma DD_cont (m c : ℝ) (hc : c ≤ 1) : ContinuousOn (fun t => cM m t * DD m t c) (Set.Ioi 0) := by
  have p : ∀ a : ℝ, ContinuousOn (fun t : ℝ => (Real.cosh t - c) ^ a) (Set.Ioi 0) := fun a =>
    (by fun_prop : Continuous fun t : ℝ => Real.cosh t - c).continuousOn.rpow_const fun t ht => Or.inl (X_pos ht hc).ne'
  have a := p (-(7 / 2)); have b := p (-(5 / 2)); have d := p (-(3 / 2))
  have e := (cM_cont m).continuousOn (s := Set.Ioi 0)
  unfold DD
  exact e.mul (((Continuous.continuousOn (by fun_prop)).mul a |>.sub ((Continuous.continuousOn (by fun_prop)).mul b)).sub (continuousOn_const.mul d))

/-- **The integral over `t > ε`.** -/
lemma BB_int (km : kap m < 3 / 2) {ε c : ℝ} (h : 0 < ε) (hc : c ≤ 1) : ∫ t in Set.Ioi ε, cM m t * DD m t c = -BB m ε c := by
  obtain ⟨C, C0, H⟩ := ray m h
  have I : IntegrableOn (fun t => cM m t * DD m t c) (Set.Ioi ε) := by
    refine ((gg_int km).const_mul C).integrableOn.mono' (((DD_cont m c hc).mono (Set.Ioi_subset_Ioi h.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (H t ht.le c hc).2.1
  have l : Tendsto (fun t => BB m t c) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C * gg m t) ?_ (by simpa [gg] using (rap_zero (kap_nonneg m) km).1.const_mul C)
    filter_upwards [eventually_ge_atTop ε] with t ht using (H t ht c hc).2.2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => BB_der m (X_pos (h.trans_le ht) hc)) I l, zero_sub]

end RealTime.DsM
