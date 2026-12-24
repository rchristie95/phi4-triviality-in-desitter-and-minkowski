module

public import DSTriviality.LightGreen
public import DSTriviality.AdSGreen

/-!
# The comparison function as a function of the distance

`FL_scale`: homogeneity.  `FL_der`: the derivative in `S`.  `FL_ode`: the radial equation.  `FL_short`: the behaviour at short distance, for `p = 1 + α` and `p = 3 + α`.
-/

@[expose] public section

open Filter Topology MeasureTheory

set_option maxHeartbeats 1000000

namespace Light

variable {α : ℝ}

lemma Qs_pos {S : ℝ} (hS : 2 < S) : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * 1 * s := fun s hs => by linarith [hs.2]

lemma FL_scale (α : ℝ) {p S w l : ℝ} (hl : 0 < l) (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) : FL α p (l * S) (l * w) = l ^ (-p) * FL α p S w := by
  unfold FL
  rw [← avs_mul]
  refine avs_congr fun s hs => ?_
  have p0 := h s hs
  have e : ∀ q, qp (l * S) (l * w) q s = l ^ (-q) * qp S w q s := fun q => by
    unfold qp; rw [show l * S - 2 * (l * w) * s = l * (S - 2 * w * s) by ring, Real.mul_rpow hl.le p0.le]
  have e2 : l ^ (-p) = l ^ 2 * l ^ (-(p + 2)) := by rw [← Real.rpow_two, ← Real.rpow_add hl]; congr 1; ring
  unfold jd; rw [e, e, e2]; ring

/-- The derivative in `S`. -/
lemma FL_der (hα : -1 < α) {p S : ℝ} (hp : 0 < p) (hS : 2 < S) : HasDerivAt (fun S => FL α p S 1) (-FL α (p + 1) S 1) S := by
  set m := (S - 2) / 2 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  have near : ∀ x ∈ Metric.ball S m, ∀ s ∈ Set.Icc (-1:ℝ) 1, m ≤ x - 2 * 1 * s := fun x hx s hs => by
    have := abs_lt.1 (by rwa [Metric.mem_ball, Real.dist_eq] at hx : |x - S| < m)
    linarith [hs.2, this.1, hm]
  have near2 : ∀ x ∈ Metric.ball S m, 2 < x := fun x hx => by have := near x hx 1 (by constructor <;> norm_num); linarith
  have dq : ∀ q x s, x ∈ Metric.ball S m → s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun x => qp x 1 q s) (-q * qp x 1 (q + 1) s) x := fun q x s hx hs => by
    have := near x hx s hs
    refine (((hasDerivAt_id' x).sub_const (2 * 1 * s)).rpow_const (p := -q) (Or.inl (by linarith))).congr_deriv ?_
    unfold qp; rw [show -(q + 1) = -q - 1 by ring]; ring
  have dj : ∀ x s, x ∈ Metric.ball S m → s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun x => (1 - s ^ 2) ^ α * jd α p x 1 s) ((1 - s ^ 2) ^ α * -jd α (p + 1) x 1 s) x := fun x s hx hs => by
    have h1 := (dq p x s hx hs).const_mul (Ap α p)
    have h2 := ((dq (p + 2) x s hx hs).const_mul (1 ^ 2 * (1 - s ^ 2))).const_mul (Bp p)
    refine ((h1.add h2).const_mul ((1 - s ^ 2) ^ α)).congr_deriv ?_
    unfold jd; rw [Ap_one α hp, Bp_one hp, show p + 2 + 1 = p + 1 + 2 by ring]; ring
  have cj : ∀ q x, x ∈ Metric.ball S m → ContinuousOn (jd α q x 1) (Set.Icc (-1) 1) := fun q x hx => jd_cont (Qs_pos (near2 x hx))
  set M := |Ap α (p + 1)| * m ^ (-(p + 1)) + |Bp (p + 1)| * m ^ (-(p + 1 + 2)) with hM
  have io : ∀ {s : ℝ}, s ∈ Set.uIoc (-1:ℝ) 1 → s ∈ Set.Icc (-1:ℝ) 1 := fun hs => by rw [Set.uIoc_of_le (by norm_num)] at hs; exact ⟨hs.1.le, hs.2⟩
  have S0 := Metric.mem_ball_self (x := S) m0
  have := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := -1) (b := 1) (x₀ := S) (s := Metric.ball S m) (F := fun x s => (1 - s ^ 2) ^ α * jd α p x 1 s) (F' := fun x s => (1 - s ^ 2) ^ α * -jd α (p + 1) x 1 s)
    (bound := fun s => (1 - s ^ 2) ^ α * M) (Metric.ball_mem_nhds S m0)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds S m0) fun x hx => (intervalIntegrable_iff.1 (avs_int hα (cj p x hx))).aestronglyMeasurable)
    (avs_int hα (cj p S S0)) (intervalIntegrable_iff.1 (avs_int hα (cj (p + 1) S S0).neg)).aestronglyMeasurable
    (ae_of_all _ fun s hs x hx => by
      have hs := io hs
      have w := Real.rpow_nonneg (one_sub_nn hs) α
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg w, norm_neg, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ w
      have Q := near x hx s hs
      have b : ∀ q, 0 < q → |qp x 1 q s| ≤ m ^ (-q) := fun q hq => by
        unfold qp; rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]; exact Real.rpow_le_rpow_of_nonpos m0 Q (by linarith)
      unfold jd
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, hM]
      have s2 : |(1:ℝ) ^ 2 * (1 - s ^ 2)| ≤ 1 := by rw [one_pow, one_mul, abs_of_nonneg (one_sub_nn hs)]; nlinarith [sq_nonneg s]
      refine add_le_add (mul_le_mul_of_nonneg_left (b _ (by linarith)) (abs_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      calc _ ≤ 1 * m ^ (-(p + 1 + 2)) := mul_le_mul s2 (b _ (by linarith)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _)
    ((wt_int hα).mul_const M) (ae_of_all _ fun s hs x hx => dj x s hx (io hs))).2
  refine this.congr_deriv ?_
  unfold FL
  unfold avs
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ => by ring

lemma FL_cont1 (hα : -1 < α) {p : ℝ} (hp : 0 < p) : ContinuousOn (fun S => FL α p S 1) (Set.Ioi 2) := fun _ hS => (FL_der hα hp hS).continuousAt.continuousWithinAt

/-- Joint continuity. -/
lemma FL_cont (hα : -1 < α) {p : ℝ} (hp : 0 < p) : ContinuousOn (fun q : ℝ × ℝ => FL α p q.1 q.2) {q | 0 < q.2 ∧ 2 * q.2 < q.1} := by
  have e : ∀ q ∈ {q : ℝ × ℝ | 0 < q.2 ∧ 2 * q.2 < q.1}, FL α p q.1 q.2 = q.2 ^ (-p) * FL α p (q.1 / q.2) 1 := fun q ⟨h1, h2⟩ => by
    rw [← FL_scale α h1 (Qs_pos ((lt_div_iff₀ h1).2 h2)), mul_one, mul_div_cancel₀ _ h1.ne']
  refine ContinuousOn.congr ?_ e
  refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_snd fun q hq => Or.inl hq.1.ne') ?_
  exact (FL_cont1 hα hp).comp (continuousOn_fst.div continuousOn_snd fun q hq => hq.1.ne') fun q hq => (lt_div_iff₀ hq.1).2 hq.2

/-- **The radial equation.** -/
lemma FL_ode (hα : -(1 / 2) < α) {S : ℝ} (hS : 2 < S) :
    (S ^ 2 - 4) * FL α (1 + α + 2) S 1 - 4 * S * FL α (1 + α + 1) S 1 = (α + 1) * (α - 2) * FL α (1 + α) S 1 := by
  have α1 : -1 < α := by linarith
  have h := Qs_pos hS
  have p0 : 0 < 1 + α := by linarith
  set p := 1 + α with hp
  have i1 := I0_zero α1 h (p + 1)
  have i2 := I1_zero α1 h (p + 3)
  have c1 := I0_cont (α := α) h (p + 1)
  have c2 := I1_cont (α := α) h (p + 3)
  have l := (avs_list α1 [(S ^ 2 - 4, jd α (p + 2) S 1), (-(4 * S), jd α (p + 1) S 1), (-((α + 1) * (α - 2)), jd α p S 1), (-(4 * p * (p - 1) * Ap α p), fun s => I0 α 1 (p + 1) s (qp S 1 (p + 1) s) (qp S 1 (p + 1 + 1) s)),
    (-(4 * (p + 1) * (p + 2) * Bp p), fun s => I1 α 1 (p + 3) s (qp S 1 (p + 3) s) (qp S 1 (p + 3 + 1) s))] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨jd_cont h, jd_cont h, jd_cont h, c1, c2⟩)).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at l
  rw [i1, i2] at l
  have z : avs α (fun s => (S ^ 2 - 4) * jd α (p + 2) S 1 s + (-(4 * S) * jd α (p + 1) S 1 s + (-((α + 1) * (α - 2)) * jd α p S 1 s + (-(4 * p * (p - 1) * Ap α p) * I0 α 1 (p + 1) s (qp S 1 (p + 1) s) (qp S 1 (p + 1 + 1) s)
      + (-(4 * (p + 1) * (p + 2) * Bp p) * I1 α 1 (p + 3) s (qp S 1 (p + 3) s) (qp S 1 (p + 3 + 1) s) + 0))))) = 0 := by
    refine (avs_congr (h := fun _ => 0) fun s hs => ?_).trans (by simp [avs])
    have Q := h s hs
    set R := S - 2 * 1 * s with hR
    have st : ∀ q, qp S 1 q s = R * qp S 1 (q + 1) s := fun q => by unfold qp; rw [← hR, show -q = 1 + -(q + 1) by ring, Real.rpow_add Q, Real.rpow_one]
    unfold jd I0 I1
    rw [show p + 2 = p + 1 + 1 by ring, Ap_one α (by linarith : 0 < p + 1), Bp_one (by linarith : 0 < p + 1), Ap_one α p0, Bp_one p0]
    have e1 := st (p + 1); have e2 := st (p + 2); have e3 := st (p + 3); have e0 := st p
    rw [show p + 1 + 1 = p + 2 by ring] at *
    rw [show p + 2 + 1 = p + 3 by ring] at *
    rw [show p + 3 + 1 = p + 4 by ring] at *
    rw [show p + 2 + 2 = p + 4 by ring, show p + 1 + 2 = p + 3 by ring, e0, e1, e2, e3, Bp_eq p0]
    unfold Ap
    generalize qp S 1 (p + 4) s = X
    have S' : S = R + 2 * s := by rw [hR]; ring
    rw [S']
    have a1 : α + 1 ≠ 0 := by linarith
    have a2 : α + 2 ≠ 0 := by linarith
    rw [hp]
    field_simp
    ring
  rw [z] at l
  unfold FL; linarith

/-! ### Short distance -/

/-- `∫ t^(α+1) (1+2t)^(-(p+2)) dt`, the constant at short distance. -/
noncomputable def Jc (α p : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))

lemma fr_der {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t : ℝ => t / (1 + 2 * t)) ((1 + 2 * t) ^ 2)⁻¹ t := by
  have q : 1 + 2 * t ≠ 0 := by positivity
  refine ((hasDerivAt_id' t).div (((hasDerivAt_id' t).const_mul 2).const_add 1) q).congr_deriv ?_
  field_simp; ring

lemma fr_lim : Tendsto (fun t : ℝ => t / (1 + 2 * t)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun t : ℝ => (t⁻¹ + 2)⁻¹) atTop (𝓝 (0 + 2)⁻¹) := (tendsto_inv_atTop_zero.add_const 2).inv₀ (by norm_num)
  rw [zero_add, ← one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp

lemma fr_cont {q : ℝ} (hq : 0 < q) : ContinuousWithinAt (fun t : ℝ => (t / (1 + 2 * t)) ^ q) (Set.Ici 0) 0 := by
  have : ContinuousAt (fun t : ℝ => (t / (1 + 2 * t)) ^ q) 0 := by
    have h : ContinuousAt (fun t : ℝ => t / (1 + 2 * t)) 0 := by
      have a : ContinuousAt (fun t : ℝ => 1 + 2 * t) 0 := by fun_prop
      have n : (1:ℝ) + 2 * 0 ≠ 0 := by norm_num
      exact continuousAt_id.div a n
    exact h.rpow_const (Or.inr hq.le)
  exact this.continuousWithinAt

/-- The integrand in the variable `t/(1+2t)`. -/
lemma fr_eq {t : ℝ} (ht : 0 < t) (q : ℝ) : (t / (1 + 2 * t)) ^ (α + 1) * (1 + 2 * t) ^ (-q) * ((1 + 2 * t) ^ 2)⁻¹ = t ^ (α + 1) * (1 + 2 * t) ^ (-(α + 3 + q)) := by
  have p : 0 < 1 + 2 * t := by positivity
  rw [Real.div_rpow ht.le p.le, div_eq_mul_inv, ← Real.rpow_neg p.le, ← Real.rpow_two, ← Real.rpow_neg p.le, mul_assoc, mul_assoc, ← Real.rpow_add p, ← Real.rpow_add p]
  congr 2; ring

lemma pw_der' {t q : ℝ} (ht : 0 < t) (_hq : 0 < q) : HasDerivAt (fun t : ℝ => (t / (1 + 2 * t)) ^ q) (q * (t / (1 + 2 * t)) ^ (q - 1) * ((1 + 2 * t) ^ 2)⁻¹) t := by
  have p : 0 < t / (1 + 2 * t) := by positivity
  refine ((fr_der ht).rpow_const (p := q) (Or.inl p.ne')).congr_deriv ?_
  ring

lemma Jc1 (hα : -1 < α) : IntegrableOn (fun t : ℝ => t ^ (α + 1) * (1 + 2 * t) ^ (-(1 + α + 2))) (Set.Ioi 0) ∧ Jc α (1 + α) = (1 / 2) ^ (α + 2) / (α + 2) := by
  have a2 : 0 < α + 2 := by linarith
  have d : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt (fun t : ℝ => (t / (1 + 2 * t)) ^ (α + 2) / (α + 2)) (t ^ (α + 1) * (1 + 2 * t) ^ (-(1 + α + 2))) t := fun t ht => by
    refine ((pw_der' ht a2).div_const _).congr_deriv ?_
    have := fr_eq (α := α) ht 0
    rw [neg_zero, Real.rpow_zero, mul_one, add_zero] at this
    rw [show α + 2 - 1 = α + 1 by ring, show 1 + α + 2 = α + 3 by ring, ← this]; field_simp
  have n : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ t ^ (α + 1) * (1 + 2 * t) ^ (-(1 + α + 2)) := fun t (ht : 0 < t) => by positivity
  have l : Tendsto (fun t : ℝ => (t / (1 + 2 * t)) ^ (α + 2) / (α + 2)) atTop (𝓝 ((1 / 2) ^ (α + 2) / (α + 2))) := (fr_lim.rpow_const (Or.inr a2.le)).div_const _
  have c : ContinuousWithinAt (fun t : ℝ => (t / (1 + 2 * t)) ^ (α + 2) / (α + 2)) (Set.Ici 0) 0 := (fr_cont a2).div_const _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg c d n l, ?_⟩
  unfold Jc
  rw [integral_Ioi_of_hasDerivAt_of_nonneg c d n l]
  simp [Real.zero_rpow a2.ne']

lemma Jc3 (hα : -1 < α) : IntegrableOn (fun t : ℝ => t ^ (α + 1) * (1 + 2 * t) ^ (-(3 + α + 2))) (Set.Ioi 0) ∧
    Jc α (3 + α) = (1 / 2) ^ (α + 2) / (α + 2) - 4 * ((1 / 2) ^ (α + 3) / (α + 3)) + 4 * ((1 / 2) ^ (α + 4) / (α + 4)) := by
  have a2 : 0 < α + 2 := by linarith
  have a3 : 0 < α + 3 := by linarith
  have a4 : 0 < α + 4 := by linarith
  set G := fun t : ℝ => (t / (1 + 2 * t)) ^ (α + 2) / (α + 2) - 4 * ((t / (1 + 2 * t)) ^ (α + 3) / (α + 3)) + 4 * ((t / (1 + 2 * t)) ^ (α + 4) / (α + 4)) with hG
  have d : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt G (t ^ (α + 1) * (1 + 2 * t) ^ (-(3 + α + 2))) t := fun t (ht : 0 < t) => by
    refine ((((pw_der' ht a2).div_const _).sub (((pw_der' ht a3).div_const _).const_mul 4)).add (((pw_der' ht a4).div_const _).const_mul 4)).congr_deriv ?_
    have := fr_eq (α := α) ht 2
    have p : 0 < 1 + 2 * t := by positivity
    have v : 0 < t / (1 + 2 * t) := by positivity
    rw [show 3 + α + 2 = α + 3 + 2 by ring, ← this, show α + 2 - 1 = α + 1 by ring, show α + 3 - 1 = α + 1 + 1 by ring, show α + 4 - 1 = α + 1 + 1 + 1 by ring, Real.rpow_add v (α + 1 + 1), Real.rpow_add v (α + 1), Real.rpow_one, Real.rpow_neg p.le, Real.rpow_two]
    generalize (t / (1 + 2 * t)) ^ (α + 1) = X
    field_simp; ring
  have n : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ t ^ (α + 1) * (1 + 2 * t) ^ (-(3 + α + 2)) := fun t (ht : 0 < t) => by positivity
  have l : Tendsto G atTop (𝓝 ((1 / 2) ^ (α + 2) / (α + 2) - 4 * ((1 / 2) ^ (α + 3) / (α + 3)) + 4 * ((1 / 2) ^ (α + 4) / (α + 4)))) :=
    (((fr_lim.rpow_const (Or.inr a2.le)).div_const _).sub (((fr_lim.rpow_const (Or.inr a3.le)).div_const _).const_mul 4)).add (((fr_lim.rpow_const (Or.inr a4.le)).div_const _).const_mul 4)
  have c : ContinuousWithinAt G (Set.Ici 0) 0 := (((fr_cont a2).div_const _).sub (((fr_cont a3).div_const _).const_mul 4)).add (((fr_cont a4).div_const _).const_mul 4)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg c d n l, ?_⟩
  unfold Jc
  rw [integral_Ioi_of_hasDerivAt_of_nonneg c d n l]
  simp [hG, Real.zero_rpow a2.ne', Real.zero_rpow a3.ne', Real.zero_rpow a4.ne']

/-- The second part of the comparison function at short distance. -/
lemma short2 (hα : -1 < α) {p : ℝ} (_hp : 0 < p) (hi : IntegrableOn (fun t : ℝ => t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) (Set.Ioi 0)) :
    Tendsto (fun δ => δ ^ (p - α) * avs α (fun s => (1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s)) (𝓝[>] 0) (𝓝 (2 ^ (α + 1) * Jc α p)) := by
  have a1 : 0 < α + 1 := by linarith
  set F : ℝ → ℝ → ℝ := fun δ t => (Set.Ioc 0 (2 / δ)).indicator (fun t => t ^ (α + 1) * (2 - δ * t) ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) t with hF
  have e : ∀ δ : ℝ, 0 < δ → δ ^ (p - α) * avs α (fun s => (1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s) = ∫ t in Set.Ioi (0:ℝ), F δ t := fun δ d0 => by
    have h2 : 0 < 2 / δ := by positivity
    rw [hF]; dsimp only
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self), ← intervalIntegral.integral_of_le h2.le]
    have cv := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 2 / δ) (fun s => (1 - s ^ 2) ^ α * ((1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s)) d0.ne' 1
    rw [mul_zero, sub_zero, mul_div_cancel₀ _ d0.ne', show (1:ℝ) - 2 = -1 by norm_num, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ d0.ne'] at cv
    unfold avs
    rw [← cv, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le h2.le] at ht
    have t0 := ht.1
    have t2 : δ * t ≤ 2 := (le_div_iff₀' d0).1 ht.2
    have s1 : 1 - (1 - δ * t) ^ 2 = δ * (t * (2 - δ * t)) := by ring
    have s0 : 0 ≤ t * (2 - δ * t) := mul_nonneg t0.le (by linarith)
    have s2 : qp (2 + δ) 1 (p + 2) (1 - δ * t) = δ ^ (-(p + 2)) * (1 + 2 * t) ^ (-(p + 2)) := by
      unfold qp; rw [← Real.mul_rpow d0.le (by positivity)]; congr 1; ring
    rcases s0.eq_or_lt with z | z
    · rw [s1, s2, ← z, mul_zero, zero_mul, mul_zero, mul_zero]
      rcases mul_eq_zero.1 z.symm with z | z
      · exact absurd z t0.ne'
      · rw [z, Real.zero_rpow a1.ne', mul_zero, zero_mul]
    · have s3 : (1 - (1 - δ * t) ^ 2) ^ α * (1 - (1 - δ * t) ^ 2) = δ ^ (α + 1) * (t ^ (α + 1) * (2 - δ * t) ^ (α + 1)) := by
        rw [s1, ← Real.mul_rpow t0.le (by linarith), ← Real.mul_rpow d0.le z.le, Real.rpow_add (by positivity), Real.rpow_one]
      have s4 : δ ^ (p - α) * δ * (δ ^ (α + 1) * δ ^ (-(p + 2))) = 1 := by
        nth_rw 2 [← Real.rpow_one δ]
        rw [← Real.rpow_add d0, ← Real.rpow_add d0, ← Real.rpow_add d0]; ring_nf; exact Real.rpow_zero δ
      rw [← mul_assoc ((1 - (1 - δ * t) ^ 2) ^ α), s3, s2]
      calc _ = δ ^ (p - α) * δ * (δ ^ (α + 1) * δ ^ (-(p + 2))) * (t ^ (α + 1) * (2 - δ * t) ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) := by ring
        _ = _ := by rw [s4, one_mul]
  have lim : Tendsto (fun δ => ∫ t in Set.Ioi (0:ℝ), F δ t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0:ℝ), 2 ^ (α + 1) * (t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 ^ (α + 1) * (t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2)))) ?_ ?_ (hi.const_mul _) ?_
    · refine Eventually.of_forall fun δ => ?_
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.indicator ?_ measurableSet_Ioc
      fun_prop
    · refine eventually_nhdsWithin_of_forall fun δ (d0 : 0 < δ) => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (t0 : 0 < t) => ?_)
      have n : 0 ≤ (2:ℝ) ^ (α + 1) * (t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) := by positivity
      rw [hF]; dsimp only
      by_cases k : t ∈ Set.Ioc 0 (2 / δ)
      · rw [Set.indicator_of_mem k]
        have t2 : δ * t ≤ 2 := (le_div_iff₀' d0).1 k.2
        have r0 : 0 ≤ (2 - δ * t) ^ (α + 1) := Real.rpow_nonneg (by linarith) _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : (2 - δ * t) ^ (α + 1) ≤ 2 ^ (α + 1) := Real.rpow_le_rpow (by linarith) (by nlinarith) a1.le
        calc _ ≤ t ^ (α + 1) * 2 ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2)) := by gcongr
          _ = _ := by ring
      · rw [Set.indicator_of_notMem k, norm_zero]; exact n
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (t0 : 0 < t) => ?_)
      have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioc 0 (2 / t) := Ioc_mem_nhdsGT (by positivity)
      have l : Tendsto (fun δ : ℝ => t ^ (α + 1) * (2 - δ * t) ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) (𝓝[>] 0) (𝓝 (2 ^ (α + 1) * (t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))))) := by
        have a : ContinuousAt (fun δ : ℝ => t ^ (α + 1) * (2 - δ * t) ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) 0 := by
          have : ContinuousAt (fun δ : ℝ => (2 - δ * t) ^ (α + 1)) 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inr a1.le)
          exact (continuousAt_const.mul this).mul continuousAt_const
        have := a.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [zero_mul, sub_zero] at this
        exact this.trans (le_of_eq (by congr 1; ring))
      refine l.congr' ?_
      filter_upwards [ev] with δ hδ
      rw [hF]; dsimp only
      have mm : t ∈ Set.Ioc 0 (2 / δ) := ⟨t0, by rw [le_div_iff₀ hδ.1, mul_comm]; exact (le_div_iff₀ t0).1 hδ.2⟩
      rw [Set.indicator_of_mem mm]
  rw [integral_const_mul] at lim
  refine lim.congr' ?_
  exact eventually_nhdsWithin_of_forall fun δ d0 => (e δ d0).symm

/-- The first part is smaller. -/
lemma short1 (hα : -(1 / 2) < α) {p : ℝ} (hp : 1 + α ≤ p) : Tendsto (fun δ => δ ^ (p - α) * avs α (qp (2 + δ) 1 p)) (𝓝[>] 0) (𝓝 0) := by
  have α1 : -1 < α := by linarith
  set I := ∫ s in (-1:ℝ)..1, ((1 - s ^ 2) ^ α + 2 ^ |α| * (1 - s) ^ (-(1 / 2) : ℝ)) with hI
  have i2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(1 / 2) : ℝ)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 2) (b := 0) (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
    norm_num at this ⊢; exact this
  have ii := (wt_int α1).add (i2.const_mul (2 ^ |α|))
  have bd : ∀ δ : ℝ, 0 < δ → 0 ≤ δ ^ (p - α) * avs α (qp (2 + δ) 1 p) ∧ δ ^ (p - α) * avs α (qp (2 + δ) 1 p) ≤ δ ^ (1 / 2 : ℝ) * I := fun δ d0 => by
    have Q := Qs_pos (S := 2 + δ) (by linarith)
    have cq := qp_cont Q p
    constructor
    · refine mul_nonneg (Real.rpow_nonneg d0.le _) ?_
      have := avs_mono α1 (g := fun _ => 0) continuousOn_const cq fun s hs => Real.rpow_nonneg (Q s hs).le _
      rwa [avs_const, zero_mul] at this
    · rw [hI, ← intervalIntegral.integral_const_mul]
      unfold avs
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) ((avs_int α1 cq).const_mul _) (ii.const_mul _) fun s hs => ?_
      have s1 : 0 < 1 - s := by linarith [hs.2]
      have s2 : 0 < 1 + s := by linarith [hs.1]
      have p0 := Q s ⟨hs.1.le, hs.2.le⟩
      have w0 := Real.rpow_nonneg (one_sub_nn (Set.Ioo_subset_Icc_self hs)) α
      have h1 : qp (2 + δ) 1 p s ≤ δ ^ (-(p - α - 1 / 2)) * (1 - s) ^ (-(α + 1 / 2)) := by
        unfold qp
        rw [show -p = -(p - α - 1 / 2) + -(α + 1 / 2) by ring, Real.rpow_add p0]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos d0 (by linarith [hs.2]) (by linarith)) (Real.rpow_le_rpow_of_nonpos s1 (by linarith [hs.2]) (by linarith)) (Real.rpow_nonneg p0.le _) (Real.rpow_nonneg d0.le _)
      have h2 : δ ^ (p - α) * δ ^ (-(p - α - 1 / 2)) = δ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add d0]; congr 1; ring
      have h3 : (1 - s ^ 2) ^ α * (1 - s) ^ (-(α + 1 / 2)) ≤ (1 - s ^ 2) ^ α + 2 ^ |α| * (1 - s) ^ (-(1 / 2) : ℝ) := by
        have r0 := Real.rpow_nonneg s1.le (-(1 / 2) : ℝ)
        have t0 := Real.rpow_nonneg two_pos.le |α|
        rcases le_total s 0 with k | k
        · have : (1 - s) ^ (-(α + 1 / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          nlinarith [mul_nonneg t0 r0]
        · have a : (1 - s ^ 2) ^ α = (1 + s) ^ α * (1 - s) ^ α := by rw [← Real.mul_rpow s2.le s1.le]; congr 1; ring
          have b : (1 - s) ^ α * (1 - s) ^ (-(α + 1 / 2)) = (1 - s) ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add s1]; congr 1; ring
          have c : (1 + s) ^ α ≤ 2 ^ |α| := (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self α)).trans (Real.rpow_le_rpow s2.le (by linarith [hs.2]) (abs_nonneg α))
          have : (1 - s ^ 2) ^ α * (1 - s) ^ (-(α + 1 / 2)) = (1 + s) ^ α * (1 - s) ^ (-(1 / 2) : ℝ) := by rw [a, mul_assoc, b]
          rw [this]; nlinarith [mul_le_mul_of_nonneg_right c r0]
      have dp := Real.rpow_nonneg d0.le (p - α)
      have dh := Real.rpow_nonneg d0.le (1 / 2 : ℝ)
      calc _ ≤ δ ^ (p - α) * ((1 - s ^ 2) ^ α * (δ ^ (-(p - α - 1 / 2)) * (1 - s) ^ (-(α + 1 / 2)))) := by gcongr
        _ = δ ^ (p - α) * δ ^ (-(p - α - 1 / 2)) * ((1 - s ^ 2) ^ α * (1 - s) ^ (-(α + 1 / 2))) := by ring
        _ ≤ _ := by rw [h2]; exact mul_le_mul_of_nonneg_left h3 dh
  have z : Tendsto (fun δ : ℝ => δ ^ (1 / 2 : ℝ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun δ : ℝ => δ ^ (1 / 2 : ℝ) * I) 0 := (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).mul continuousAt_const
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow (by norm_num), zero_mul] at this
  exact squeeze_zero' (eventually_nhdsWithin_of_forall fun δ d0 => (bd δ d0).1) (eventually_nhdsWithin_of_forall fun δ d0 => (bd δ d0).2) z

/-- **Short distance.** -/
lemma FL_short (hα : -(1 / 2) < α) {p : ℝ} (hp : 1 + α ≤ p) (hi : IntegrableOn (fun t : ℝ => t ^ (α + 1) * (1 + 2 * t) ^ (-(p + 2))) (Set.Ioi 0)) :
    Tendsto (fun δ => δ ^ (p - α) * FL α p (2 + δ) 1) (𝓝[>] 0) (𝓝 (Bp p * (2 ^ (α + 1) * Jc α p))) := by
  have α1 : -1 < α := by linarith
  have l := ((short1 hα hp).const_mul (Ap α p)).add ((short2 α1 (by linarith) hi).const_mul (Bp p))
  rw [mul_zero, zero_add] at l
  refine l.congr' (eventually_nhdsWithin_of_forall fun δ (d0 : 0 < δ) => ?_)
  have Q := Qs_pos (S := 2 + δ) (by linarith)
  have c2 : ContinuousOn (fun s => (1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s) (Set.Icc (-1) 1) := (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s ^ 2) _).mul (qp_cont Q _)
  have e := avs_add α1 (g := fun s => Ap α p * qp (2 + δ) 1 p s) (h := fun s => Bp p * ((1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s)) (continuousOn_const.mul (qp_cont Q p)) (continuousOn_const.mul c2)
  rw [avs_mul, avs_mul] at e
  have : FL α p (2 + δ) 1 = avs α fun s => Ap α p * qp (2 + δ) 1 p s + Bp p * ((1 - s ^ 2) * qp (2 + δ) 1 (p + 2) s) := avs_congr fun s _ => by unfold jd; ring
  dsimp only
  rw [this, e]; ring

/-- The constant at short distance, for `p = 1 + α`. -/
noncomputable def L1 (α : ℝ) : ℝ := Real.Gamma (α + 2) / 2

lemma L1_pos (hα : -1 < α) : 0 < L1 α := by have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 2); unfold L1; positivity

lemma half_pow (n : ℕ) : (2:ℝ) ^ (α + 1) * (1 / 2) ^ (α + 1 + n) = (1 / 2) ^ n := by
  rw [Real.rpow_add (by norm_num) (α + 1), Real.rpow_natCast, ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

/-- `FL α (1 + α) (2 + δ) 1 ≈ L1/δ`. -/
lemma short_one (hα : -(1 / 2) < α) : Tendsto (fun δ => δ * FL α (1 + α) (2 + δ) 1) (𝓝[>] 0) (𝓝 (L1 α)) := by
  have α1 : -1 < α := by linarith
  obtain ⟨i, v⟩ := Jc1 α1
  have := FL_short hα le_rfl i
  rw [v, add_sub_cancel_right] at this
  simp only [Real.rpow_one] at this
  refine this.trans (le_of_eq ?_)
  have h := half_pow (α := α) 1
  rw [Nat.cast_one, show α + 1 + 1 = α + 2 by ring, pow_one] at h
  have g : Bp (1 + α) = (α + 2) * Real.Gamma (α + 2) := by unfold Bp; rw [show 1 + α + 2 = α + 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have a2 : α + 2 ≠ 0 := by linarith
  congr 1
  rw [g, mul_div_assoc', h]; unfold L1; field_simp

/-- `FL α (3 + α) (2 + δ) 1 ≈ 2 L1/δ³`. -/
lemma short_three (hα : -(1 / 2) < α) : Tendsto (fun δ => δ ^ 3 * FL α (3 + α) (2 + δ) 1) (𝓝[>] 0) (𝓝 (2 * L1 α)) := by
  have α1 : -1 < α := by linarith
  obtain ⟨i, v⟩ := Jc3 α1
  have := FL_short hα (by linarith) i
  rw [v, add_sub_cancel_right] at this
  have e3 : ∀ δ : ℝ, δ ^ (3:ℝ) = δ ^ 3 := fun δ => by rw [← Real.rpow_natCast]; norm_num
  simp only [e3] at this
  refine this.trans (le_of_eq ?_)
  have h1 := half_pow (α := α) 1
  have h2 := half_pow (α := α) 2
  have h3 := half_pow (α := α) 3
  rw [Nat.cast_one, show α + 1 + 1 = α + 2 by ring] at h1
  rw [Nat.cast_ofNat, show α + 1 + 2 = α + 3 by ring] at h2
  rw [Nat.cast_ofNat, show α + 1 + 3 = α + 4 by ring] at h3
  have a2 : α + 2 ≠ 0 := by linarith
  have a3 : α + 3 ≠ 0 := by linarith
  have a4 : α + 4 ≠ 0 := by linarith
  have g : Bp (3 + α) = (α + 4) * ((α + 3) * ((α + 2) * Real.Gamma (α + 2))) := by
    unfold Bp; rw [show 3 + α + 2 = α + 2 + 1 + 1 + 1 by ring, Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith), Real.Gamma_add_one a2]; ring
  congr 1
  rw [g, mul_add, mul_sub, mul_div_assoc', h1, mul_left_comm (2 ^ (α + 1)) (4:ℝ) ((1 / 2) ^ (α + 3) / (α + 3)), mul_div_assoc' (2 ^ (α + 1)), h2, mul_left_comm (2 ^ (α + 1)) (4:ℝ) ((1 / 2) ^ (α + 4) / (α + 4)), mul_div_assoc' (2 ^ (α + 1)), h3]
  unfold L1; field_simp; ring

/-! ### Large distance -/

lemma binom {q : ℝ} (hq : 0 < q) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ u, |u| ≤ η → |(1 + u) ^ (-q) - (1 - q * u)| ≤ (4 * q ^ 2 + 2 * q) * u ^ 2 := by
  refine ⟨min (1 / 2) (1 / (2 * q)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun u hu => ?_⟩
  have h1 := hu.trans (min_le_left _ _)
  have h2 := hu.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  obtain ⟨a, b⟩ := abs_le.1 h1
  have p : 0 < 1 + u := by linarith
  have l1 := Real.log_le_sub_one_of_pos p
  have l2 := Real.one_sub_inv_le_log_of_pos p
  have l3 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    have : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by field_simp; ring
    have : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) p.le
    linarith
  set L := Real.log (1 + u) with hL
  have l4 : |L| ≤ 2 * |u| := by
    rw [abs_le]
    have : u ^ 2 ≤ |u| / 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    constructor <;> linarith [neg_abs_le u, le_abs_self u, abs_nonneg u]
  have e : (1 + u) ^ (-q) = Real.exp (-q * L) := by rw [Real.rpow_def_of_pos p, mul_comm]
  have y1 : |-q * L| ≤ 1 := by rw [abs_mul, abs_neg, abs_of_pos hq]; nlinarith
  have y2 := Real.abs_exp_sub_one_sub_id_le y1
  have y3 : (-q * L) ^ 2 ≤ 4 * q ^ 2 * u ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) l4 2
    rw [sq_abs, mul_pow, sq_abs] at this
    nlinarith [sq_nonneg q]
  have y4 : |-q * L + q * u| ≤ 2 * q * u ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  rw [e, show Real.exp (-q * L) - (1 - q * u) = (Real.exp (-q * L) - 1 - -q * L) + (-q * L + q * u) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma avs_odd (α : ℝ) : avs α (fun s => s) = 0 := by
  unfold avs
  have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun s : ℝ => (1 - s ^ 2) ^ α * s)
  rw [neg_neg] at this
  have e : ∫ s in (-1:ℝ)..1, (1 - (-s) ^ 2) ^ α * -s = -∫ s in (-1:ℝ)..1, (1 - s ^ 2) ^ α * s := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ => by simp
  rw [e] at this; linarith

/-- **Large distance**, in the variable `x = exp(-d)`. -/
lemma FL_far (hα : -(1 / 2) < α) : ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ x, 0 < x → x ≤ η → |FL α (1 + α) (1 + x ^ 2) x - Ap α (1 + α) * tw α| ≤ C * x ^ 2 := by
  have α1 : -1 < α := by linarith
  set q := 1 + α with hq
  have q0 : 0 < q := by linarith
  obtain ⟨η, η0, η1, H⟩ := binom q0
  have A0 := Ap_nn hα q0
  have B0 := Bp_nn q0
  have t0 := tw_pos α1
  set C0 := Ap α q * ((4 * q ^ 2 + 2 * q) * 9 + q) + Bp q * 2 ^ (q + 2) with hC0
  have C00 : 0 ≤ C0 := by positivity
  refine ⟨C0 * tw α, η / 3, by positivity, by positivity, fun x x0 hx => ?_⟩
  have x1 : x ≤ 1 := by linarith
  have Q : ∀ s ∈ Set.Icc (-1:ℝ) 1, |x ^ 2 - 2 * x * s| ≤ 3 * x := fun s hs => by
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, mul_nonneg x0.le (by linarith [hs.2] : 0 ≤ 1 - s), mul_nonneg x0.le (by linarith [hs.1] : 0 ≤ 1 + s)]
  have Qp : ∀ s ∈ Set.Icc (-1:ℝ) 1, 1 / 2 ≤ 1 + x ^ 2 - 2 * x * s := fun s hs => by have := (abs_le.1 (Q s hs)).1; linarith
  have Q0 : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < 1 + x ^ 2 - 2 * x * s := fun s hs => by linarith [Qp s hs]
  have cj := jd_cont (α := α) (p := q) Q0
  have cl : ContinuousOn (fun s : ℝ => Ap α q + Ap α q * (2 * q * x) * s) (Set.Icc (-1) 1) := by fun_prop
  have e : FL α q (1 + x ^ 2) x - Ap α q * tw α = avs α fun s => jd α q (1 + x ^ 2) x s + -1 * (Ap α q + Ap α q * (2 * q * x) * s) := by
    have e1 := avs_add α1 (g := jd α q (1 + x ^ 2) x) (h := fun s => -1 * (Ap α q + Ap α q * (2 * q * x) * s)) cj (continuousOn_const.mul cl)
    have e2 := avs_add α1 (g := fun _ => Ap α q) (h := fun s => Ap α q * (2 * q * x) * s) continuousOn_const (by fun_prop)
    rw [e1, avs_mul, e2, avs_const, avs_mul, avs_odd]; unfold FL; ring
  rw [e]
  have cc : ContinuousOn (fun s => jd α q (1 + x ^ 2) x s + -1 * (Ap α q + Ap α q * (2 * q * x) * s)) (Set.Icc (-1) 1) := cj.add (continuousOn_const.mul cl)
  refine (avs_abs α1 cc (h := fun _ => C0 * x ^ 2) continuousOn_const fun s hs => ?_).trans (le_of_eq (by rw [avs_const]; ring))
  have h := H (x ^ 2 - 2 * x * s) ((Q s hs).trans (by linarith))
  have u2 : (x ^ 2 - 2 * x * s) ^ 2 ≤ 9 * x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (Q s hs) 2
    rw [sq_abs] at this; linarith
  have r1 : |qp (1 + x ^ 2) x q s - (1 + 2 * q * x * s)| ≤ ((4 * q ^ 2 + 2 * q) * 9 + q) * x ^ 2 := by
    have : qp (1 + x ^ 2) x q s - (1 + 2 * q * x * s) = ((1 + (x ^ 2 - 2 * x * s)) ^ (-q) - (1 - q * (x ^ 2 - 2 * x * s))) + -(q * x ^ 2) := by unfold qp; rw [add_sub_assoc]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ q * x ^ 2)]
    have := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ 4 * q ^ 2 + 2 * q)
    linarith
  have r2 : |x ^ 2 * (1 - s ^ 2) * qp (1 + x ^ 2) x (q + 2) s| ≤ x ^ 2 * 2 ^ (q + 2) := by
    have a := Real.rpow_nonneg (Q0 s hs).le (-(q + 2))
    have b : qp (1 + x ^ 2) x (q + 2) s ≤ 2 ^ (q + 2) := by
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num) (Qp s hs) (by linarith)).trans (le_of_eq ?_)
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    have c := one_sub_nn hs
    have a' : 0 ≤ qp (1 + x ^ 2) x (q + 2) s := a
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ x ^ 2 * 1 * 2 ^ (q + 2) := by gcongr; nlinarith [sq_nonneg s]
      _ = _ := by ring
  have : jd α q (1 + x ^ 2) x s + -1 * (Ap α q + Ap α q * (2 * q * x) * s) = Ap α q * (qp (1 + x ^ 2) x q s - (1 + 2 * q * x * s)) + Bp q * (x ^ 2 * (1 - s ^ 2) * qp (1 + x ^ 2) x (q + 2) s) := by unfold jd; ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos A0, abs_of_pos B0, hC0]
  have := mul_le_mul_of_nonneg_left r1 A0.le
  have := mul_le_mul_of_nonneg_left r2 B0.le
  linarith

/-! ### The covariance of the free field -/

/-- The covariance of the free field with `M² = Δ(Δ - 3)` and `Δ = α + 1`, as a function of `cosh d`. -/
noncomputable def greenA (α c : ℝ) : ℝ := (4 * Real.pi ^ 2 * L1 α)⁻¹ * FL α (1 + α) (2 * c) 1

/-- `greenA α` is that covariance. -/
theorem is_greenA (hα : -(1 / 2) < α) : FlatTriviality.IsGreen (α + 1) (greenA α) := by
  have α1 : -1 < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos α1
  set k := (4 * Real.pi ^ 2 * L1 α)⁻¹ with hk
  have k0 : 0 < k := by positivity
  refine ⟨⟨fun d => k * (-FL α (1 + α + 1) (2 * Real.cosh d) 1 * (2 * Real.sinh d)),
    fun d => k * (-(-FL α (1 + α + 1 + 1) (2 * Real.cosh d) 1 * (2 * Real.sinh d)) * (2 * Real.sinh d) + -FL α (1 + α + 1) (2 * Real.cosh d) 1 * (2 * Real.cosh d)), fun d hd => ?_⟩, ?_, ?_⟩
  · have c1 : 2 < 2 * Real.cosh d := by linarith [Real.one_lt_cosh.2 hd.ne']
    have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
    have hs := (Real.hasDerivAt_sinh d).const_mul 2
    have hc := (Real.hasDerivAt_cosh d).const_mul 2
    have f1 := HasDerivAt.comp d (FL_der α1 (by linarith : 0 < 1 + α) c1) hc
    have f2 := HasDerivAt.comp d (FL_der α1 (by linarith : 0 < 1 + α + 1) c1) hc
    refine ⟨f1.const_mul k, ((f2.neg.mul hs).const_mul k).congr_deriv ?_, ?_⟩
    · simp only [Function.comp_def, Pi.neg_apply]
    · have o := FL_ode hα c1
      have cs := Real.cosh_sq d
      unfold greenA
      rw [← hk, show 1 + α + 1 + 1 = 1 + α + 2 by ring, show (α + 1) * (α + 1 - 3) * (k * FL α (1 + α) (2 * Real.cosh d) 1) = k * ((α + 1) * (α - 2) * FL α (1 + α) (2 * Real.cosh d) 1) by ring, ← o]
      field_simp
      linear_combination (-4 * FL α (1 + α + 2) (2 * Real.cosh d) 1) * cs
  · have l := short_one hα
    have h1 : Tendsto (fun d : ℝ => 2 * Real.cosh d - 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_⟩
      · have : ContinuousAt (fun d : ℝ => 2 * Real.cosh d - 2) 0 := by fun_prop
        have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      · have := Real.one_lt_cosh.2 hd.ne'; simp only [Set.mem_Ioi]; linarith
    have h2 : Tendsto (fun d : ℝ => d ^ 2 / (2 * Real.cosh d - 2)) (𝓝[>] 0) (𝓝 1) := by
      have a := FlatTriviality.sq_sinh
      have b : Tendsto (fun d : ℝ => (Real.cosh d + 1) / 2) (𝓝[>] 0) (𝓝 1) := by
        have : ContinuousAt (fun d : ℝ => (Real.cosh d + 1) / 2) 0 := by fun_prop
        have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [Real.cosh_zero] at this; norm_num at this; exact this
      have := a.mul b
      rw [mul_one] at this
      refine this.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_)
      have c1 := Real.one_lt_cosh.2 hd.ne'
      have s0 : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
      have cs := Real.cosh_sq d
      have n : 2 * Real.cosh d - 2 ≠ 0 := by linarith
      field_simp
      linear_combination (2:ℝ) * cs - cs
    have := ((l.comp h1).mul h2).const_mul k
    have v : k * (L1 α * 1) = 1 / (4 * Real.pi ^ 2) := by rw [hk]; field_simp
    rw [v] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_)
    have c1 := Real.one_lt_cosh.2 hd.ne'
    have n : 2 * Real.cosh d - 2 ≠ 0 := by linarith
    simp only [Function.comp_def, greenA]
    rw [← hk, add_sub_cancel]; field_simp
  · obtain ⟨C, η, C0, η0, H⟩ := FL_far hα
    set c := k * (Ap α (1 + α) * tw α) with hc
    have c0 : 0 < c := by have := Ap_nn hα (by linarith : 0 < 1 + α); have := tw_pos α1; positivity
    have z : Tendsto (fun d : ℝ => Real.exp (-d)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have e : ∀ d : ℝ, 0 < d → Real.exp ((α + 1) * d) * greenA α (Real.cosh d) = k * FL α (1 + α) (1 + Real.exp (-d) ^ 2) (Real.exp (-d)) := fun d hd => by
      have x0 := Real.exp_pos (-d)
      have c1 : 2 < 2 * Real.cosh d := by linarith [Real.one_lt_cosh.2 hd.ne']
      have s := FL_scale α (p := 1 + α) x0 (Qs_pos c1)
      have e1 : Real.exp (-d) * (2 * Real.cosh d) = 1 + Real.exp (-d) ^ 2 := by
        rw [Real.cosh_eq]
        have : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
        linear_combination this
      have e2 : Real.exp (-d) ^ (-(1 + α)) = Real.exp ((α + 1) * d) := by rw [← Real.exp_mul]; congr 1; ring
      rw [e1, mul_one, e2] at s
      unfold greenA; rw [← hk, s]; ring
    have B : ∀ᶠ d : ℝ in atTop, |Real.exp ((α + 1) * d) * greenA α (Real.cosh d) - c| ≤ k * C * Real.exp (-d) ^ 2 := by
      filter_upwards [eventually_gt_atTop 0, z.eventually_le_const η0] with d hd h
      have := mul_le_mul_of_nonneg_left (H _ (Real.exp_pos (-d)) h) k0.le
      rw [e d hd, hc, ← mul_sub, abs_mul, abs_of_pos k0]; linarith
    refine ⟨c, c0, ?_, ?_⟩
    · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) B ?_)
      have := (z.pow 2).const_mul (k * C); simpa using this
    · refine squeeze_zero_norm' (a := fun d => k * C * Real.exp (-((2 * α + 1) * d))) ?_ ?_
      · filter_upwards [B] with d h
        have e1 : Real.exp ((3 - (α + 1)) * d) * (greenA α (Real.cosh d) - c * Real.exp (-((α + 1) * d))) = Real.exp ((3 - 2 * (α + 1)) * d) * (Real.exp ((α + 1) * d) * greenA α (Real.cosh d) - c) := by
          have a1 : Real.exp ((3 - (α + 1)) * d) = Real.exp ((3 - 2 * (α + 1)) * d) * Real.exp ((α + 1) * d) := by rw [← Real.exp_add]; congr 1; ring
          have a2 : Real.exp ((α + 1) * d) * Real.exp (-((α + 1) * d)) = 1 := by rw [← Real.exp_add]; simp
          rw [a1]; linear_combination (-(Real.exp ((3 - 2 * (α + 1)) * d) * c)) * a2
        rw [Real.norm_eq_abs, e1, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (le_of_eq ?_)
        have : Real.exp (-((2 * α + 1) * d)) = Real.exp ((3 - 2 * (α + 1)) * d) * Real.exp (-d) ^ 2 := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      · have : Tendsto (fun d : ℝ => (2 * α + 1) * d) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
        have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul (k * C)
        rw [mul_zero] at this; exact this

end Light
