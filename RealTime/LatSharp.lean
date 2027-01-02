import RealTime.LatNear

/-!
# The field at a sharp time

`slice_diff`: the covariance of the normalised field at time `0` with the field at time `j a` is close to the variance at time `0` if `j a` is small, uniformly in the spacing.
`slice_bdd`: the variances at time `0` are bounded.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

section crit
variable {S : Z4 → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} (c : Crit S J ζ a)
include c

lemma Crit.dn0 : ∀ᶠ n in atTop, ∀ x, 0 ≤ dn S J ζ (a n) x := c.za.mono fun n hn x => by
  have := c.Jp; have := c.S0 x; have := c.ap n
  unfold dn; positivity

omit c in
lemma Kf_cont {u : Fin 4 → ℝ} (u0 : u ≠ 0) : ContinuousAt Kf u := by
  have p : 0 < ∑ j, u j ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by have : u i ≠ 0 := hi; positivity⟩
  have e : Continuous fun u : Fin 4 → ℝ => 4 * Real.pi ^ 2 * ∑ j, u j ^ 2 := by fun_prop
  have q : 4 * Real.pi ^ 2 * ∑ j, u j ^ 2 ≠ 0 := by have := Real.pi_pos; positivity
  exact ContinuousAt.div continuousAt_const e.continuousAt q

/-- **Uniform convergence** away from the origin. -/
theorem Crit.unif {r R : ℝ} (r0 : 0 < r) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ n in atTop, ∀ x : Z4, r ≤ ‖Gap.ptr (a n) x‖ → ‖Gap.ptr (a n) x‖ ≤ R → |dn S J ζ (a n) x - Kf (Gap.ptr (a n) x)| ≤ δ := by
  by_contra H
  rw [not_eventually] at H
  obtain ⟨φ, hφ, bad⟩ := extraction_of_frequently_atTop H
  push Not at bad
  choose x h1 h2 h3 using bad
  obtain ⟨u, -, ψ, hψ, lim⟩ := tendsto_subseq_of_bounded (x := fun n => Gap.ptr (a (φ n)) (x n)) (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := R)) fun n => by
    rw [mem_closedBall_zero_iff]; exact h2 n
  have u0 : u ≠ 0 := fun h => by
    have := ge_of_tendsto' lim.norm fun n => h1 (ψ n)
    rw [h, norm_zero] at this; linarith
  have t1 := c.pt (φ ∘ ψ) (hφ.comp hψ) (fun n => x (ψ n)) u u0 fun j => (tendsto_pi_nhds.1 lim) j
  have t2 := (Kf_cont u0).tendsto.comp lim
  have t3 := (t1.sub t2).abs
  rw [sub_self, abs_zero] at t3
  obtain ⟨n, hn⟩ := (t3.eventually_lt_const δ0).exists
  exact absurd (h3 (ψ n)) (not_lt.2 hn.le)

omit c in
lemma ptr_cons (b : ℝ) (j : ℤ) (z : Fin 3 → ℤ) : Gap.ptr b (Fin.cons j z : Z4) = Fin.cons (b * j) fun i => b * z i := by
  ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Gap.ptr]

omit c in
/-- The kernel at a small distance in time. -/
lemma Kf_time {r t : ℝ} (r0 : 0 < r) (v : Fin 3 → ℝ) (hv : ∃ i, r ≤ |v i|) : |Kf (Fin.cons 0 v) - Kf (Fin.cons t v)| ≤ t ^ 2 / r ^ 4 ∧ Kf (Fin.cons 0 v) ≤ 1 / r ^ 2 := by
  obtain ⟨i, hi⟩ := hv
  have pi3 := Real.pi_gt_three
  set w := ∑ j, v j ^ 2 with hw
  have w1 : r ^ 2 ≤ w := by
    have : r ^ 2 ≤ v i ^ 2 := by rw [← sq_abs (v i)]; gcongr
    exact this.trans (single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have e0 : Kf (Fin.cons 0 v) = 1 / (4 * Real.pi ^ 2 * w) := by unfold Kf; rw [Fin.sum_univ_succ]; simp [hw]
  have e1 : Kf (Fin.cons t v) = 1 / (4 * Real.pi ^ 2 * (t ^ 2 + w)) := by unfold Kf; rw [Fin.sum_univ_succ]; simp [hw]
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) w1
  have p1 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith
  rw [e0, e1]
  constructor
  · have e : 1 / (4 * Real.pi ^ 2 * w) - 1 / (4 * Real.pi ^ 2 * (t ^ 2 + w)) = t ^ 2 / (4 * Real.pi ^ 2 * (w * (t ^ 2 + w))) := by
      have : t ^ 2 + w ≠ 0 := by positivity
      field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
    have : r ^ 2 * r ^ 2 ≤ w * (t ^ 2 + w) := mul_le_mul w1 (by nlinarith [sq_nonneg t]) (by positivity) w0.le
    nlinarith
  · refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith

/-- The covariance of two slices. -/
noncomputable def sl (S : Z4 → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a : ℝ) (h : (Fin 3 → ℝ) → ℝ) (Y : Finset (Fin 3 → ℤ)) (j : ℤ) : ℝ :=
  ∑ y ∈ Y, ∑ y' ∈ Y, a ^ 6 * (h (fun i => a * y i) * h (fun i => a * y' i)) * dn S J ζ a (Fin.cons j (y - y'))

variable {h : (Fin 3 → ℝ) → ℝ} {H R : ℝ} (hH : ∀ y, |h y| ≤ H) (R1 : 1 ≤ R)
include hH R1

/-- Split into short and long distances. -/
lemma slice_gen {D : ℕ → ℤ → (Fin 3 → ℤ) → ℝ} {P : ℕ → ℤ → Prop} {r δ₁ δ₂ : ℝ} (d1 : 0 ≤ δ₁) (d2 : 0 ≤ δ₂)
    (near : ∀ᶠ n in atTop, ∀ j, P n j → ∀ A : Finset (Fin 3 → ℤ), (∀ z ∈ A, ∀ i, a n * |(z i : ℝ)| ≤ r) → ∑ z ∈ A, a n ^ 3 * |D n j z| ≤ δ₁)
    (far : ∀ᶠ n in atTop, ∀ j, P n j → ∀ z : Fin 3 → ℤ, (∃ i, r < a n * |(z i : ℝ)|) → (∀ i, a n * |(z i : ℝ)| ≤ 2 * R) → |D n j z| ≤ δ₂) :
    ∀ᶠ n in atTop, ∀ j, P n j → ∀ Y : Finset (Fin 3 → ℤ), (∀ y ∈ Y, ∀ i, a n * |(y i : ℝ)| ≤ R) →
      |∑ y ∈ Y, ∑ y' ∈ Y, a n ^ 6 * (h (fun i => a n * y i) * h (fun i => a n * y' i)) * D n j (y - y')| ≤ 27 * R ^ 3 * H ^ 2 * (δ₁ + 27 * R ^ 3 * δ₂) := by
  classical
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  filter_upwards [near, far, c.a0.eventually_le_const one_pos] with n hn hf a1 j Pj Y hY
  have ap := c.ap n
  have cd : a n ^ 3 * #Y ≤ 27 * R ^ 3 := by
    have k := slice_card ⌊R / a n⌋₊ Y fun z hz i => by
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ ap, mul_comm]; exact hY z hz i
    have f := Nat.floor_le (show 0 ≤ R / a n by positivity)
    have : a n * (2 * ⌊R / a n⌋₊ + 1) ≤ 3 * R := by
      rw [le_div_iff₀ ap] at f; nlinarith
    calc a n ^ 3 * #Y ≤ a n ^ 3 * (2 * ⌊R / a n⌋₊ + 1) ^ 3 := by gcongr
      _ = (a n * (2 * ⌊R / a n⌋₊ + 1)) ^ 3 := by ring
      _ ≤ (3 * R) ^ 3 := by gcongr
      _ = _ := by ring
  -- one row
  have row : ∀ y ∈ Y, ∑ y' ∈ Y, a n ^ 3 * |D n j (y - y')| ≤ δ₁ + 27 * R ^ 3 * δ₂ := fun y hy => by
    rw [← sum_filter_add_sum_filter_not Y (fun y' => ∀ i, a n * |((y - y') i : ℝ)| ≤ r)]
    refine add_le_add ?_ ?_
    · have inj : Set.InjOn (fun y' => y - y') ({y' ∈ Y | ∀ i, a n * |((y - y') i : ℝ)| ≤ r} : Finset _) := fun u _ v _ e => sub_right_injective e
      have := hn j Pj (({y' ∈ Y | ∀ i, a n * |((y - y') i : ℝ)| ≤ r} : Finset _).image fun y' => y - y') fun z hz i => by
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hz
        have := (mem_filter.1 hy').2 i
        simpa using this
      rwa [sum_image inj] at this
    · calc _ ≤ ∑ y' ∈ ({y' ∈ Y | ¬ ∀ i, a n * |((y - y') i : ℝ)| ≤ r} : Finset _), a n ^ 3 * δ₂ := sum_le_sum fun y' hy' => by
            obtain ⟨m1, m2⟩ := mem_filter.1 hy'
            refine mul_le_mul_of_nonneg_left (hf j Pj _ ?_ fun i => ?_) (by positivity)
            · push Not at m2; simpa using m2
            · have e1 := hY y hy i
              have e2 := hY y' m1 i
              have e3 := abs_sub (y i : ℝ) (y' i)
              have : ((y - y') i : ℝ) = y i - y' i := by simp
              push_cast [Pi.sub_apply]
              nlinarith
        _ ≤ ∑ y' ∈ Y, a n ^ 3 * δ₂ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = a n ^ 3 * #Y * δ₂ := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by gcongr
  calc _ ≤ ∑ y ∈ Y, ∑ y' ∈ Y, a n ^ 3 * H ^ 2 * (a n ^ 3 * |D n j (y - y')|) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y' _ => ?_))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < a n ^ 6 by positivity)]
        have : |h fun i => a n * y i| * |h fun i => a n * y' i| ≤ H * H := mul_le_mul (hH _) (hH _) (abs_nonneg _) H0
        calc _ ≤ a n ^ 6 * (H * H) * |D n j (y - y')| := by gcongr
          _ = _ := by ring
    _ = ∑ y ∈ Y, a n ^ 3 * H ^ 2 * ∑ y' ∈ Y, a n ^ 3 * |D n j (y - y')| := by simp only [mul_sum]
    _ ≤ ∑ y ∈ Y, a n ^ 3 * H ^ 2 * (δ₁ + 27 * R ^ 3 * δ₂) := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (row y hy) (by positivity)
    _ = a n ^ 3 * #Y * (H ^ 2 * (δ₁ + 27 * R ^ 3 * δ₂)) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 27 * R ^ 3 * (H ^ 2 * (δ₁ + 27 * R ^ 3 * δ₂)) := by gcongr
    _ = _ := by ring

omit c hH R1 in
lemma far_norm {b r R : ℝ} (b0 : 0 < b) (z : Fin 3 → ℤ) (j : ℤ) (h1 : ∃ i, r < b * |(z i : ℝ)|) (h2 : ∀ i, b * |(z i : ℝ)| ≤ R) (hj : |b * j| ≤ R) :
    r ≤ ‖Gap.ptr b (Fin.cons j z : Z4)‖ ∧ ‖Gap.ptr b (Fin.cons j z : Z4)‖ ≤ R := by
  constructor
  · obtain ⟨i, hi⟩ := h1
    have := norm_le_pi_norm (Gap.ptr b (Fin.cons j z : Z4)) i.succ
    rw [Real.norm_eq_abs, Gap.ptr, Fin.cons_succ, abs_mul, abs_of_pos b0] at this
    linarith
  · rw [pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hj)]
    refine fun i => Fin.cases ?_ (fun i => ?_) i
    · rw [Real.norm_eq_abs, Gap.ptr, Fin.cons_zero]; exact hj
    · rw [Real.norm_eq_abs, Gap.ptr, Fin.cons_succ, abs_mul, abs_of_pos b0]; exact h2 i

/-- **The variances at time zero are bounded.** -/
theorem slice_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ Y : Finset (Fin 3 → ℤ), (∀ y ∈ Y, ∀ i, a n * |(y i : ℝ)| ≤ R) → |sl S J ζ (a n) h Y 0| ≤ C := by
  obtain ⟨r, r0, near⟩ := c.near one_pos
  have := slice_gen c hH R1 (D := fun n j z => dn S J ζ (a n) (Fin.cons j z)) (P := fun _ j => j = 0) (r := r) (δ₁ := 1) (δ₂ := 1 + 1 / r ^ 2) zero_le_one (by positivity) ?_ ?_
  · exact ⟨_, this.mono fun n hn Y hY => hn 0 rfl Y hY⟩
  · filter_upwards [near, c.dn0] with n h1 h2 j _ A hA
    simpa only [abs_of_nonneg (h2 _)] using h1 j A hA
  · filter_upwards [c.unif (R := 2 * R) r0 one_pos, c.dn0] with n h1 h2 j hj z hz hz'
    subst hj
    obtain ⟨e1, e2⟩ := far_norm (c.ap n) z 0 hz hz' (by simp; linarith)
    have e3 := h1 _ e1 e2
    have e4 := (Kf_time (t := 0) r0 (fun i => a n * z i) (by
      obtain ⟨i, hi⟩ := hz; exact ⟨i, by rw [abs_mul, abs_of_pos (c.ap n)]; exact hi.le⟩)).2
    rw [ptr_cons, Int.cast_zero, mul_zero] at e3
    rw [abs_of_nonneg (h2 _)]
    linarith [(abs_le.1 e3).2]

/-- **The field is continuous in time**, uniformly in the spacing. -/
theorem slice_diff {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ j : ℤ, a n * |(j : ℝ)| ≤ ε → ∀ Y : Finset (Fin 3 → ℤ), (∀ y ∈ Y, ∀ i, a n * |(y i : ℝ)| ≤ R) →
    |sl S J ζ (a n) h Y 0 - sl S J ζ (a n) h Y j| ≤ δ := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  set A := 27 * R ^ 3 * (H ^ 2 + 1) with hA
  have A0 : 0 < A := by positivity
  have Q0 : 0 < 27 * R ^ 3 := by positivity
  set δ₁ := δ / (2 * A) with hd1
  set δ₂ := δ / (2 * A * (27 * R ^ 3)) with hd2
  have d1 : 0 < δ₁ := by positivity
  have d2 : 0 < δ₂ := by positivity
  obtain ⟨r, r0, near⟩ := c.near (half_pos d1)
  set ε := min 1 (√(δ₂ / 3) * r ^ 2) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨ε, ε0, ?_⟩
  have := slice_gen c hH R1 (D := fun n j z => dn S J ζ (a n) (Fin.cons 0 z) - dn S J ζ (a n) (Fin.cons j z)) (P := fun n j => a n * |(j : ℝ)| ≤ ε) (r := r) d1.le d2.le ?_ ?_
  · filter_upwards [this] with n hn j hj Y hY
    have t := hn j hj Y hY
    have e : sl S J ζ (a n) h Y 0 - sl S J ζ (a n) h Y j = ∑ y ∈ Y, ∑ y' ∈ Y, a n ^ 6 * (h (fun i => a n * y i) * h (fun i => a n * y' i)) * (dn S J ζ (a n) (Fin.cons 0 (y - y')) - dn S J ζ (a n) (Fin.cons j (y - y'))) := by
      unfold sl; simp only [mul_sub, sum_sub_distrib]
    rw [e]
    refine t.trans ?_
    have s : δ₁ + 27 * R ^ 3 * δ₂ = δ / A := by rw [hd1, hd2]; field_simp; norm_num
    rw [s]
    calc 27 * R ^ 3 * H ^ 2 * (δ / A) ≤ A * (δ / A) := by rw [hA]; gcongr; nlinarith
      _ = δ := by field_simp
  · filter_upwards [near, c.dn0] with n h1 h2 j _ B hB
    calc _ ≤ ∑ z ∈ B, (a n ^ 3 * dn S J ζ (a n) (Fin.cons 0 z) + a n ^ 3 * dn S J ζ (a n) (Fin.cons j z)) := sum_le_sum fun z _ => by
          have p : 0 ≤ a n ^ 3 := by have := c.ap n; positivity
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) p
          rw [abs_of_nonneg (h2 _), abs_of_nonneg (h2 _)]
      _ ≤ δ₁ / 2 + δ₁ / 2 := by rw [sum_add_distrib]; exact add_le_add (h1 0 B hB) (h1 j B hB)
      _ = δ₁ := by ring
  · filter_upwards [c.unif (R := 2 * R) r0 (show 0 < δ₂ / 3 by positivity)] with n h1 j hj z hz hz'
    have ap := c.ap n
    have j1 : |a n * j| ≤ ε := by rw [abs_mul, abs_of_pos ap]; exact hj
    obtain ⟨e1, e2⟩ := far_norm ap z 0 hz hz' (by simp; linarith)
    obtain ⟨f1, f2⟩ := far_norm ap z j hz hz' (by have := min_le_left 1 (√(δ₂ / 3) * r ^ 2); linarith)
    have e3 := h1 _ e1 e2
    have f3 := h1 _ f1 f2
    have e4 := (Kf_time (t := a n * j) r0 (fun i => a n * z i) (by
      obtain ⟨i, hi⟩ := hz; exact ⟨i, by rw [abs_mul, abs_of_pos ap]; exact hi.le⟩)).1
    rw [ptr_cons] at e3 f3
    rw [Int.cast_zero, mul_zero] at e3
    have g : (a n * j) ^ 2 / r ^ 4 ≤ δ₂ / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have : |a n * j| ^ 2 ≤ (√(δ₂ / 3) * r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (j1.trans (min_le_right _ _)) 2
      rw [sq_abs, mul_pow _ (r ^ 2), Real.sq_sqrt (by positivity)] at this
      linarith
    rw [abs_le] at e3 f3 e4 ⊢
    constructor <;> linarith [e3.1, e3.2, f3.1, f3.2, e4.1, e4.2]

end crit

end RealTime.Lat
