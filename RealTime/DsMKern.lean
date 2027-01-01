import RealTime.DsMBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integrals `∫ c(t) (cosh t - b)^{-a} dt`

Here `c = cM m`.  They are holomorphic for `b ∉ [1, ∞)`, and for `a = 3/2` they solve the Klein–Gordon equation with `M² = m` (`Ia_ode`).
-/

open MeasureTheory Filter Topology

namespace RealTime.DsM

/-- `∫ c(t) (cosh t - b)^{-a} dt` -/
noncomputable def Ia (m a : ℝ) (b : ℂ) : ℂ := ∫ t : ℝ, (cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ)

/-- The plane without the cut `[1, ∞)`. -/
def Cut : Set ℂ := {b | 1 - b ∈ Complex.slitPlane}

lemma Cut_open : IsOpen Cut := Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun b : ℂ => 1 - b)

lemma Cut_iff {b : ℂ} : b ∈ Cut ↔ ¬(b.im = 0 ∧ 1 ≤ b.re) := by
  change 1 - b ∈ Complex.slitPlane ↔ _
  rw [Complex.mem_slitPlane_iff]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, ne_eq, neg_eq_zero]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · linarith
    · exact h h1
  · intro h
    by_cases k : b.im = 0
    · left; by_contra q; exact h ⟨k, by linarith⟩
    · exact Or.inr k

lemma Cut_cosh {b : ℂ} (h : b ∈ Cut) (t : ℝ) : (Real.cosh t : ℂ) - b ∈ Complex.slitPlane := by
  have c := Real.one_le_cosh t
  rw [Cut_iff] at h
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub, ne_eq, neg_eq_zero]
  by_cases k : b.im = 0
  · left; by_contra q; exact h ⟨k, by linarith⟩
  · exact Or.inr k

lemma Cut_ne {b : ℂ} (h : b ∈ Cut) (t : ℝ) : (Real.cosh t : ℂ) - b ≠ 0 := Complex.slitPlane_ne_zero (Cut_cosh h t)

/-- A lower bound for `|cosh t - b|` that is uniform near a point. -/
lemma Cut_low {b0 : ℂ} (h : b0 ∈ Cut) : ∃ R > 0, ∃ δ > 0, Metric.ball b0 R ⊆ Cut ∧ ∀ b ∈ Metric.ball b0 R, ∀ t : ℝ, δ * Real.cosh t ≤ ‖(Real.cosh t : ℂ) - b‖ := by
  obtain ⟨R, R0, hR⟩ := Metric.isOpen_iff.1 Cut_open b0 h
  have Kc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall b0 (R / 2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have c : Continuous fun z : ℝ × ℂ => ‖1 - (z.1 : ℂ) * z.2‖ := by fun_prop
  obtain ⟨z, hz, mz⟩ := Kc.exists_isMinOn ⟨(0, b0), ⟨⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self (by positivity)⟩⟩ c.continuousOn
  have sub : ∀ b ∈ Metric.closedBall b0 (R / 2), b ∈ Cut := fun b hb => hR (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hb).trans_lt (by linarith)))
  refine ⟨R / 2, by positivity, ‖1 - (z.1 : ℂ) * z.2‖, norm_pos_iff.2 fun k => ?_, fun b hb => sub b (Metric.ball_subset_closedBall hb), fun b hb t => ?_⟩
  · have q := Cut_iff.1 (sub _ hz.2)
    have k1 := congrArg Complex.re k
    have k2 := congrArg Complex.im k
    simp at k1 k2
    have l0 := hz.1.1; have l1 := hz.1.2
    rcases k2 with k2 | k2
    · rw [k2] at k1; simp at k1
    · refine q ⟨k2, ?_⟩
      by_contra n; push Not at n
      by_cases w : 0 ≤ z.2.re
      · nlinarith
      · nlinarith
  · have ct := Real.one_le_cosh t
    have c0 := Real.cosh_pos t
    have := mz (show ((Real.cosh t)⁻¹, b) ∈ _ from ⟨⟨by positivity, inv_le_one_of_one_le₀ ct⟩, Metric.ball_subset_closedBall hb⟩)
    simp only at this
    have e : (Real.cosh t : ℂ) - b = Real.cosh t * (1 - ((Real.cosh t)⁻¹ : ℝ) * b) := by
      have : (Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
      push_cast [-Complex.ofReal_cosh]; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg c0.le, mul_comm]
    exact mul_le_mul_of_nonneg_left this c0.le

lemma pw_bd {a δ x : ℝ} (ha : 0 ≤ a) (δ0 : 0 < δ) (x0 : 0 < x) {z : ℂ} (h : δ * x ≤ ‖z‖) : ‖z ^ ((-a : ℝ) : ℂ)‖ ≤ δ ^ (-a) * x ^ (-a) := by
  rw [Complex.norm_cpow_real, ← Real.mul_rpow δ0.le x0.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)

lemma pw_cont {b : ℂ} (h : b ∈ Cut) (a : ℝ) : Continuous fun t : ℝ => ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ) :=
  Continuous.cpow (by fun_prop) continuous_const fun t => Cut_cosh h t

lemma cc_cont {m : ℝ} {b : ℂ} (h : b ∈ Cut) (a : ℝ) : Continuous fun t : ℝ => (cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (cM_cont m)).mul (pw_cont h a)

lemma cc_bd {m a δ : ℝ} (ha : 0 ≤ a) (δ0 : 0 < δ) {b : ℂ} {t : ℝ} (h : δ * Real.cosh t ≤ ‖(Real.cosh t : ℂ) - b‖) :
    ‖(cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ)‖ ≤ δ ^ (-a) * (Real.cosh (kap m * t) * Real.cosh t ^ (-a)) := by
  rw [norm_mul, Complex.norm_real]
  calc _ ≤ Real.cosh (kap m * t) * (δ ^ (-a) * Real.cosh t ^ (-a)) := mul_le_mul (cM_le m t) (pw_bd ha δ0 (Real.cosh_pos t) h) (norm_nonneg _) (Real.cosh_pos _).le
    _ = _ := by ring

lemma Ia_int {m a : ℝ} (h : kap m < a) {b : ℂ} (hb : b ∈ Cut) : Integrable fun t : ℝ => (cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ) := by
  obtain ⟨R, R0, δ, δ0, -, hd⟩ := Cut_low hb
  have a0 : 0 ≤ a := (kap_nonneg m).trans h.le
  exact ((rap_int (kap_nonneg m) h).const_mul (δ ^ (-a))).mono' (cc_cont hb a).aestronglyMeasurable (ae_of_all _ fun t => cc_bd a0 δ0 (hd b (Metric.mem_ball_self R0) t))

theorem Ia_der {m a : ℝ} (h : kap m < a) {b : ℂ} (hb : b ∈ Cut) : HasDerivAt (Ia m a) (a * Ia m (a + 1) b) b := by
  obtain ⟨R, R0, δ, δ0, sub, hd⟩ := Cut_low hb
  have a0 : 0 ≤ a := (kap_nonneg m).trans h.le
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (bound := fun t : ℝ => a * (δ ^ (-(a + 1)) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(a + 1)))))
    (F := fun (b : ℂ) (t : ℝ) => (cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ)) (F' := fun (b : ℂ) (t : ℝ) => a * ((cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(a + 1) : ℝ) : ℂ))) (Metric.ball_mem_nhds b R0)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds b R0) fun z hz => (cc_cont (sub hz) a).aestronglyMeasurable) (Ia_int h hb)
    (continuous_const.mul (cc_cont hb (a + 1))).aestronglyMeasurable (ae_of_all _ fun t z hz => ?_) (((rap_int (kap_nonneg m) (by linarith)).const_mul _).const_mul _) (ae_of_all _ fun t z hz => ?_)
  · have := k.2
    rw [integral_const_mul] at this
    exact this
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0]
    exact mul_le_mul_of_nonneg_left (cc_bd (by linarith) δ0 (hd z hz t)) a0
  · have d : HasDerivAt (fun b : ℂ => (Real.cosh t : ℂ) - b) (-1) z := (hasDerivAt_id z).const_sub _
    refine ((d.cpow_const (c := ((-a : ℝ) : ℂ)) (Cut_cosh (sub hz) t)).const_mul (cM m t : ℂ)).congr_deriv ?_
    push_cast; rw [show -(a : ℂ) - 1 = -(a + 1) by ring]; ring_nf

lemma Ia_holo {m a : ℝ} (h : kap m < a) : DifferentiableOn ℂ (Ia m a) Cut := fun _ hb => (Ia_der h hb).differentiableAt.differentiableWithinAt

lemma Ia_cont {m a : ℝ} (h : kap m < a) : ContinuousOn (Ia m a) Cut := (Ia_holo h).continuousOn

/-- Real values. -/
lemma Ia_real (m a : ℝ) {b : ℝ} (hb : b < 1) : Ia m a b = ((∫ t : ℝ, cM m t * (Real.cosh t - b) ^ (-a) : ℝ) : ℂ) := by
  unfold Ia
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have := Real.one_le_cosh t
  simp only
  rw [← Complex.ofReal_sub, ← Complex.ofReal_cpow (by linarith)]; push_cast; rfl

lemma real_Cut {b : ℝ} (hb : b < 1) : (b : ℂ) ∈ Cut := Cut_iff.2 fun h => by have := h.2; rw [Complex.ofReal_re] at this; linarith

/-- Decay at both ends. -/
lemma rap_zero {k a : ℝ} (hk : 0 ≤ k) (h : k < a) : Tendsto (fun t : ℝ => Real.cosh (k * t) * Real.cosh t ^ (-a)) atTop (𝓝 0) ∧ Tendsto (fun t : ℝ => Real.cosh (k * t) * Real.cosh t ^ (-a)) atBot (𝓝 0) := by
  have b : ∀ t : ℝ, Real.cosh (k * t) * Real.cosh t ^ (-a) ≤ 2 ^ a * Real.exp (-(a - k) * |t|) := fun t => by
    have c := Real.cosh_pos t
    calc _ ≤ Real.exp (k * |t|) * (2 ^ a * Real.exp (-a * |t|)) := mul_le_mul (cosh_le_exp k t hk) (cosh_rpow_le (by linarith) t) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have n : ∀ t : ℝ, 0 ≤ Real.cosh (k * t) * Real.cosh t ^ (-a) := fun t => by have := Real.cosh_pos t; positivity
  have e : Tendsto (fun x : ℝ => 2 ^ a * Real.exp (-(a - k) * x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -(a - k) * x) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (2 ^ a)
  exact ⟨squeeze_zero n b (e.comp tendsto_abs_atTop_atTop), squeeze_zero n b (e.comp tendsto_abs_atBot_atTop)⟩

/-- Integration by parts in the rapidity: `∫ c (P'' - ν² P) = 0` for `P = (cosh t - b)^{-3/2}`. -/
lemma Ia_parts {m : ℝ} (h : kap m < 3 / 2) {b : ℂ} (hb : b ∈ Cut) :
    ∫ t : ℝ, (cM m t : ℂ) * (-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
      - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) = 0 ∧
    Integrable fun t : ℝ => (cM m t : ℂ) * (-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
      - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) := by
  obtain ⟨R, R0, δ, δ0, -, hd⟩ := Cut_low hb
  have hd := hd b (Metric.mem_ball_self R0)
  have k0 := kap_nonneg m
  have E : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ) - b) (Real.sinh t : ℂ) t := fun t => by
    have := (Real.hasDerivAt_cosh t).ofReal_comp
    exact this.sub_const b
  have pd : ∀ (a t : ℝ), HasDerivAt (fun t : ℝ => ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ)) (-a * Real.sinh t * ((Real.cosh t : ℂ) - b) ^ ((-(a + 1) : ℝ) : ℂ)) t := fun a t => by
    have := ((hasDerivAt_id ((Real.cosh t : ℂ) - b)).cpow_const (c := ((-a : ℝ) : ℂ)) (Cut_cosh hb t)).comp t (E t)
    refine this.congr_deriv ?_
    simp only [id]; push_cast; rw [show -(a : ℂ) - 1 = -(a + 1) by ring]; ring
  have shb : ∀ t, |Real.sinh t| ≤ Real.cosh t := fun t => by rw [← Real.cosh_abs, Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le
  have up : ∀ (a t : ℝ), Real.cosh t * Real.cosh t ^ (-(a + 1)) = Real.cosh t ^ (-a) := fun a t => by
    have c := Real.cosh_pos t
    nth_rewrite 1 [← Real.rpow_one (Real.cosh t)]; rw [← Real.rpow_add c]; congr 1; ring
  set G : ℝ → ℂ := fun t => (cM m t : ℂ) * (-(3 / 2) * Real.sinh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ)) - (sM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) with hG
  have Gd : ∀ t, HasDerivAt G ((cM m t : ℂ) * (-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
      - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ))) t := fun t => by
    have p1 := pd (5 / 2) t
    have p2 := pd (3 / 2) t
    have s := (Real.hasDerivAt_sinh t).ofReal_comp
    have c1 := (cM_der m t).ofReal_comp
    have c2 := (sM_der m t).ofReal_comp
    refine ((c1.mul ((s.const_mul (-(3 / 2) : ℂ)).mul p1)).sub (c2.mul p2)).congr_deriv ?_
    rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num, show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num]
    simp only [Pi.mul_apply]; push_cast; ring
  have bd1 : ∀ t, ‖(-(3 / 2) * Real.sinh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) : ℂ)‖ ≤ 3 / 2 * δ ^ (-(5 / 2) : ℝ) * Real.cosh t ^ (-(3 / 2) : ℝ) := fun t => by
    have c := Real.cosh_pos t
    have q := pw_bd (a := 5 / 2) (by norm_num) δ0 c (hd t)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have n : ‖(-(3 / 2) : ℂ)‖ = 3 / 2 := by rw [norm_neg]; norm_num
    rw [n]
    have u := up (3 / 2) t
    rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num] at u
    calc _ ≤ 3 / 2 * Real.cosh t * (δ ^ (-(5 / 2) : ℝ) * Real.cosh t ^ (-(5 / 2) : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left (shb t) (by norm_num)) q (norm_nonneg _) (by positivity)
      _ = _ := by rw [← u]; ring
  have Gb : ∀ t, ‖G t‖ ≤ (3 / 2 * δ ^ (-(5 / 2) : ℝ) + √|9 / 4 - m| * δ ^ (-(3 / 2) : ℝ)) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ)) := fun t => by
    have c := Real.cosh_pos t
    have c' := Real.cosh_pos (kap m * t)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (cM m t : ℂ), norm_mul (sM m t : ℂ), Complex.norm_real, Complex.norm_real]
    have a1 := mul_le_mul (cM_le m t) (bd1 t) (norm_nonneg _) c'.le
    have a2 := mul_le_mul (sM_le m t) (pw_bd (a := 3 / 2) (by norm_num) δ0 c (hd t)) (norm_nonneg _) (by positivity)
    calc _ ≤ _ := add_le_add a1 a2
      _ = _ := by ring
  obtain ⟨l1, l2⟩ := rap_zero k0 h
  have G1 : Tendsto G atTop (𝓝 0) := squeeze_zero_norm Gb (by simpa using l1.const_mul _)
  have G2 : Tendsto G atBot (𝓝 0) := squeeze_zero_norm Gb (by simpa using l2.const_mul _)
  have I : Integrable fun t : ℝ => (cM m t : ℂ) * (-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
      - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) := by
    have cs : Continuous fun t : ℝ => (Real.cosh t : ℂ) := by fun_prop
    have ss : Continuous fun t : ℝ => (Real.sinh t : ℂ) := by fun_prop
    refine ((rap_int k0 h).const_mul (3 / 2 * δ ^ (-(5 / 2) : ℝ) + 15 / 4 * δ ^ (-(7 / 2) : ℝ) + |9 / 4 - m| * δ ^ (-(3 / 2) : ℝ))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((Complex.continuous_ofReal.comp (cM_cont m)).mul ((((continuous_const.mul cs).mul (pw_cont hb _)).add ((continuous_const.mul (ss.pow 2)).mul (pw_cont hb _))).sub
        (continuous_const.mul (pw_cont hb _)))).aestronglyMeasurable
    · have c := Real.cosh_pos t
      have q5 := pw_bd (a := 5 / 2) (by norm_num) δ0 c (hd t)
      have q7 := pw_bd (a := 7 / 2) (by norm_num) δ0 c (hd t)
      have q3 := pw_bd (a := 3 / 2) (by norm_num) δ0 c (hd t)
      have u := up (3 / 2) t
      have u' := up (5 / 2) t
      rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num] at u
      rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num] at u'
      have n1 : ‖(-(3 / 2) : ℂ)‖ = 3 / 2 := by rw [norm_neg]; norm_num
      have n2 : ‖(15 / 4 : ℂ)‖ = 15 / 4 := by norm_num
      have n3 : ‖(9 / 4 - m : ℂ)‖ = |9 / 4 - m| := by rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
      have s2 : |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (shb t) 2
      rw [norm_mul, Complex.norm_real]
      have key : ‖(-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
          - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) : ℂ)‖ ≤ (3 / 2 * δ ^ (-(5 / 2) : ℝ) + 15 / 4 * δ ^ (-(7 / 2) : ℝ) + |9 / 4 - m| * δ ^ (-(3 / 2) : ℝ)) * Real.cosh t ^ (-(3 / 2) : ℝ) := by
        refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2, n3, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos c]
        have a1 := mul_le_mul_of_nonneg_left q5 (show 0 ≤ 3 / 2 * Real.cosh t by positivity)
        have a2 := mul_le_mul (mul_le_mul_of_nonneg_left s2 (by norm_num : (0 : ℝ) ≤ 15 / 4)) q7 (norm_nonneg _) (by positivity)
        have a3 := mul_le_mul_of_nonneg_left q3 (abs_nonneg (9 / 4 - m))
        calc _ ≤ _ := add_le_add (add_le_add a1 a2) a3
          _ = _ := by rw [← u, ← u']; ring
      calc _ ≤ _ := mul_le_mul (cM_le m t) key (norm_nonneg _) (Real.cosh_pos _).le
        _ = _ := by ring
  exact ⟨by simpa using integral_of_hasDerivAt_of_tendsto Gd I G2 G1, I⟩

/-- **The Klein–Gordon equation.** -/
theorem Ia_ode {m : ℝ} (h : kap m < 3 / 2) {b : ℂ} (hb : b ∈ Cut) :
    (1 - b ^ 2) * (3 / 2 * (5 / 2 * Ia m (7 / 2) b)) - 4 * b * (3 / 2 * Ia m (5 / 2) b) = m * Ia m (3 / 2) b := by
  obtain ⟨z, I⟩ := Ia_parts h hb
  have i3 := Ia_int h hb
  have i5 := Ia_int (m := m) (a := 5 / 2) (by linarith) hb
  have i7 := Ia_int (m := m) (a := 7 / 2) (by linarith) hb
  have e : ∀ t : ℝ, (1 - b ^ 2) * (3 / 2 * (5 / 2 * ((cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)))) - 4 * b * (3 / 2 * ((cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ)))
      = m * ((cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) - (cM m t : ℂ) * (-(3 / 2) * Real.cosh t * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) + 15 / 4 * Real.sinh t ^ 2 * ((Real.cosh t : ℂ) - b) ^ ((-(7 / 2) : ℝ) : ℂ)
      - (9 / 4 - m) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) := fun t => by
    have n := Cut_ne hb t
    have p : ∀ a : ℝ, ((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ) = ((Real.cosh t : ℂ) - b) * ((Real.cosh t : ℂ) - b) ^ ((-(a + 1) : ℝ) : ℂ) := fun a => by
      rw [show ((-a : ℝ) : ℂ) = 1 + ((-(a + 1) : ℝ) : ℂ) by push_cast; ring, Complex.cpow_add _ _ n, Complex.cpow_one]
    rw [p (3 / 2), show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num, p (5 / 2), show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num]
    have s : (Real.sinh t : ℂ) ^ 2 = (Real.cosh t : ℂ) ^ 2 - 1 := by have := Real.sinh_sq t; exact_mod_cast this
    rw [s]; ring
  unfold Ia
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub (((i7.const_mul _).const_mul _).const_mul _) ((i5.const_mul _).const_mul _)]
  rw [integral_congr_ae (ae_of_all _ e), integral_sub (i3.const_mul _) I, z, sub_zero]

end RealTime.DsM
