module

public import DSTriviality.BubGrow

/-!
# The susceptibility near the critical point: two estimates

* `bub_pow`: if `0 ≤ G(v) ≤ K/|v|²`, then `(∑ G²)^100 ≤ C ∑ G`.  This replaces the logarithm in the bound for the bubble.
* `trick`: let `X(s)` be the susceptibility at distance `s` from the critical point.  If `((s - s') X(s))^100 ≤ C X(s')` for `s' < s`, then `s^50 X(s)^49 ≤ A`, with `A`
  that depends only on `C` and the range of `s`.  So `X(s) ≤ A' s^(-50/49)`.
-/

@[expose] public section

open Finset Filter Topology

namespace DSTriviality.Flat

open Current

/-- The weight `|v|^(-398/99)`, and one at `v = 0`. -/
noncomputable def wv (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ) ^ (-(398/99) : ℝ)

lemma wv_pos (n : ℕ) : 0 < wv n := by
  unfold wv; split_ifs with h
  · exact one_pos
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

lemma wv_sum : ∃ W : ℝ, 0 < W ∧ ∀ F : Finset Z4, ∑ v ∈ F, wv (nrm v) ≤ W := by
  have su : Summable fun n : ℕ => (n : ℝ) ^ (-(101/99) : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  set f : ℕ → ℝ := fun n => 216 * ((n + 1 : ℕ) : ℝ) ^ (-(101/99) : ℝ) with hf
  have sf : Summable f := ((summable_nat_add_iff 1).2 su).mul_left _
  have f0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have ind : ∀ N, ∑ v ∈ zb N, wv (nrm v) ≤ 1 + ∑ n ∈ range N, f n := fun N => by
    induction N with
    | zero =>
      have : zb 0 = {0} := by
        ext v
        rw [mem_zb, mem_singleton, nrm_le]
        exact ⟨fun h => funext fun i => by have := h i; simp only [Pi.zero_apply]; omega, fun h i => by simp [h]⟩
      have z : nrm (0 : Z4) = 0 := Nat.le_zero.1 (nrm_le.2 fun i => by simp)
      rw [this, sum_singleton, z]; simp [wv]
    | succ N ih =>
      rw [← sum_sdiff (zb_sub (Nat.le_succ N)), sum_range_succ]
      have : ∑ v ∈ zb (N + 1) \ zb N, wv (nrm v) ≤ f N := by
        have e : ∀ v ∈ zb (N + 1) \ zb N, wv (nrm v) = ((N + 1 : ℕ) : ℝ) ^ (-(398/99) : ℝ) := fun v hv => by
          rw [Finset.mem_sdiff, mem_zb, mem_zb] at hv
          have : nrm v = N + 1 := by omega
          rw [this]; simp [wv]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
        have p : (0:ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        calc _ ≤ 216 * ((N:ℝ) + 1) ^ 3 * ((N + 1 : ℕ) : ℝ) ^ (-(398/99) : ℝ) := mul_le_mul_of_nonneg_right (shell_card N) (Real.rpow_nonneg p.le _)
          _ = f N := by
            simp only [hf]
            rw [show (-(101/99) : ℝ) = (3 : ℕ) + (-(398/99)) by norm_num, Real.rpow_add p, Real.rpow_natCast]
            push_cast; ring
      linarith
  refine ⟨1 + ∑' n, f n, by have t0 : 0 ≤ ∑' n, f n := tsum_nonneg f0; linarith, fun F => ?_⟩
  have sub : F ⊆ zb (F.sup nrm) := fun v hv => mem_zb.2 (le_sup hv)
  calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => (wv_pos _).le
    _ ≤ _ := ind _
    _ ≤ _ := by have := sf.sum_le_tsum (range (F.sup nrm)) fun n _ => f0 n; linarith

/-- **A power bound for the bubble.** -/
theorem bub_pow {K : ℝ} (K0 : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ G : Z4 → ℝ, (∀ v, 0 ≤ G v) → G 0 ≤ K → (∀ v, v ≠ 0 → G v ≤ K / (nrm v : ℝ) ^ 2) →
    ∀ F : Finset Z4, (∑ v ∈ F, G v ^ 2) ^ 100 ≤ C * ∑ v ∈ F, G v := by
  obtain ⟨W, W0, hW⟩ := wv_sum
  refine ⟨W ^ 99 * K ^ 199 + 1, by positivity, fun G G0 g0 gv F => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  set T := ∑ v ∈ F, wv (nrm v) with hT
  have T0 : 0 < T := sum_pos (fun v _ => wv_pos _) hF
  have j := Real.pow_arith_mean_le_arith_mean_pow F (fun v => wv (nrm v) / T) (fun v => G v ^ 2 / wv (nrm v)) (fun v _ => div_nonneg (wv_pos _).le T0.le)
    (by rw [← sum_div, ← hT, div_self T0.ne']) (fun v _ => div_nonneg (sq_nonneg _) (wv_pos _).le) 100
  have e1 : ∑ v ∈ F, wv (nrm v) / T * (G v ^ 2 / wv (nrm v)) = (∑ v ∈ F, G v ^ 2) / T := by
    rw [sum_div]; exact sum_congr rfl fun v _ => by have := (wv_pos (nrm v)).ne'; field_simp
  have pt : ∀ v, wv (nrm v) * (G v ^ 2 / wv (nrm v)) ^ 100 ≤ K ^ 199 * G v := fun v => by
    have w0 := wv_pos (nrm v)
    have key : G v ^ 199 ≤ K ^ 199 * wv (nrm v) ^ 99 := by
      by_cases h : v = 0
      · have z : nrm (0 : Z4) = 0 := Nat.le_zero.1 (nrm_le.2 fun i => by simp)
        subst h
        rw [z]
        simp only [wv, ite_true, one_pow, mul_one]
        exact pow_le_pow_left₀ (G0 0) g0 _
      · have n0 : nrm v ≠ 0 := fun k => h (funext fun i => by have := nrm_le.1 k.le i; simp only [Pi.zero_apply]; omega)
        have p : (0:ℝ) < nrm v := by exact_mod_cast Nat.pos_of_ne_zero n0
        have e : wv (nrm v) ^ 99 = 1 / ((nrm v : ℝ) ^ 2) ^ 199 := by
          unfold wv
          rw [ite_eq_right n0, ← Real.rpow_mul_natCast p.le, show (-(398/99) : ℝ) * (99 : ℕ) = -((398 : ℕ) : ℝ) by norm_num, Real.rpow_neg p.le, Real.rpow_natCast, ← pow_mul, one_div]
        rw [e, mul_one_div, ← div_pow]
        exact pow_le_pow_left₀ (G0 v) (gv v h) _
    rw [div_pow, ← pow_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc _ = wv (nrm v) * G v * G v ^ 199 := by ring
      _ ≤ wv (nrm v) * G v * (K ^ 199 * wv (nrm v) ^ 99) := mul_le_mul_of_nonneg_left key (mul_nonneg w0.le (G0 v))
      _ = _ := by ring
  have e2 : ∑ v ∈ F, wv (nrm v) / T * (G v ^ 2 / wv (nrm v)) ^ 100 ≤ K ^ 199 * (∑ v ∈ F, G v) / T := by
    rw [mul_sum, sum_div]
    refine sum_le_sum fun v _ => ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (pt v) T0.le
  rw [e1] at j
  have q := j.trans e2
  rw [div_pow, div_le_div_iff₀ (by positivity) T0] at q
  have s0 : 0 ≤ ∑ v ∈ F, G v := sum_nonneg fun v _ => G0 v
  have q2 : (∑ v ∈ F, G v ^ 2) ^ 100 ≤ K ^ 199 * (∑ v ∈ F, G v) * T ^ 99 := by
    refine le_of_mul_le_mul_right (q.trans_eq ?_) T0
    ring
  calc _ ≤ _ := q2
    _ ≤ K ^ 199 * (∑ v ∈ F, G v) * W ^ 99 := by gcongr; exact hW F
    _ ≤ _ := by linarith

/-- **An upper bound for the susceptibility.** -/
theorem trick {S C : ℝ} (S0 : 0 < S) (C0 : 0 < C) : ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ → ℝ, (∀ s ∈ Set.Ioc 0 S, 0 ≤ X s) →
    (∀ s' s, 0 < s' → s' < s → s ≤ S → ((s - s') * X s) ^ 100 ≤ C * X s') → ∀ s ∈ Set.Ioc 0 S, s ^ 50 * X s ^ 49 ≤ A := by
  -- the function `w(x) = x^(-49/50)`
  set w : ℝ → ℝ := fun x => x ^ (-(49/50) : ℝ) with hw
  have w0 : ∀ x, 0 < x → 0 < w x := fun x hx => Real.rpow_pos_of_pos hx _
  have w50 : ∀ x, 0 < x → w x ^ 50 * x ^ 49 = 1 := fun x hx => by
    simp only [hw]
    rw [← Real.rpow_mul_natCast hx.le, show (-(49/50) : ℝ) * (50 : ℕ) = -((49 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have wm : ∀ x y, 0 < x → x ≤ y → w y ≤ w x := fun x y hx h => Real.rpow_le_rpow_of_nonpos hx h (by norm_num)
  have w2 : ∀ x, 0 < x → w (x ^ 2) = w x ^ 2 := fun x hx => by
    simp only [hw]; rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_mul_natCast hx.le]; ring_nf
  set x0 : ℝ := 4 with hx0
  have half : ∀ x, x0 ≤ x → w x ≤ 1 / 2 := fun x hx => by
    refine (wm x0 x (by norm_num) hx).trans ?_
    have p : w x0 ^ 50 ≤ (1/2 : ℝ) ^ 50 := by
      have := w50 x0 (by norm_num)
      have e : w x0 ^ 50 = 1 / x0 ^ 49 := by field_simp; linarith
      rw [e, hx0]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) p
  set a := max C 1 with ha
  have a1 : 1 ≤ a := le_max_right _ _
  have ca : C ≤ a ^ 100 := (le_max_left C 1).trans (le_self_pow₀ a1 (by norm_num))
  refine ⟨(4 * a) ^ 50 + S ^ 50 * x0 ^ 49, by positivity, fun X X0 H s hs => ?_⟩
  -- the first step
  have one : ∀ s' s, 0 < s' → s' < s → s ≤ S → x0 ≤ X s → X s' ≤ X s ^ 2 → s - s' ≤ a * w (X s) := fun s' s h0 h1 h2 h3 h4 => by
    have x : 0 < X s := by linarith
    have h := H s' s h0 h1 h2
    have wp := w50 _ x
    refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (mul_nonneg (by linarith) (w0 _ x).le) ?_
    have q : (s - s') ^ 100 * X s ^ 98 ≤ a ^ 100 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X s ^ 2)
      calc _ = ((s - s') * X s) ^ 100 := by ring
        _ ≤ C * X s' := h
        _ ≤ a ^ 100 * X s ^ 2 := mul_le_mul ca h4 (X0 _ ⟨h0, h1.le.trans h2⟩) (by positivity)
    calc _ = (s - s') ^ 100 * X s ^ 98 * w (X s) ^ 100 := by
          have : X s ^ 98 * w (X s) ^ 100 = 1 := by
            calc _ = (w (X s) ^ 50 * X s ^ 49) ^ 2 := by ring
              _ = 1 := by rw [wp, one_pow]
          rw [mul_assoc, this, mul_one]
      _ ≤ a ^ 100 * w (X s) ^ 100 := mul_le_mul_of_nonneg_right q (by have := w0 _ x; positivity)
      _ = _ := by ring
  -- all steps
  have all : ∀ k : ℕ, ∀ s' s, 0 < s' → s' < s → s ≤ S → x0 ≤ X s → X s' ≤ X s ^ 2 ^ (k + 1) → s - s' ≤ 4 * a * w (X s) := by
    intro k
    induction k with
    | zero =>
      intro s' s h0 h1 h2 h3 h4
      have := one s' s h0 h1 h2 h3 (by simpa using h4)
      have := mul_pos (by linarith : 0 < a) (w0 (X s) (by linarith))
      linarith
    | succ k ih =>
      intro s' s h0 h1 h2 h3 h4
      have x : 0 < X s := by linarith
      by_contra hn
      push Not at hn
      have wa := mul_pos (by linarith : 0 < a) (w0 (X s) x)
      set u := s - 2 * (a * w (X s)) with hu
      have u1 : s' < u := by rw [hu]; linarith
      have u2 : u < s := by rw [hu]; linarith
      have big : X s ^ 2 < X u := by
        by_contra q
        have := one u s (h0.trans u1) u2 h2 h3 (not_lt.1 q)
        rw [hu] at this; linarith
      have xx : x0 ≤ X s ^ 2 := by
        have : (4:ℝ) ≤ X s := h3
        nlinarith
      have r := ih s' u h0 u1 (u2.le.trans h2) (xx.trans big.le) (by
        refine h4.trans ?_
        rw [show 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) by ring, pow_mul]
        exact pow_le_pow_left₀ (by positivity) big.le _)
      have b1 : w (X u) ≤ w (X s) ^ 2 := by rw [← w2 _ x]; exact wm _ _ (by positivity) big.le
      have b2 : w (X s) ^ 2 ≤ w (X s) / 2 := by
        have := mul_le_mul_of_nonneg_left (half _ h3) (w0 _ x).le
        rw [sq]; linarith
      have b3 := mul_le_mul_of_nonneg_left (b1.trans b2) (by linarith : 0 ≤ 4 * a)
      rw [hu] at r
      linarith
  rcases le_or_gt x0 (X s) with h | h
  · have x : 0 < X s := by linarith
    have lim : s ≤ 4 * a * w (X s) := by
      refine le_of_forall_pos_le_add fun ε ε0 => ?_
      set s' := min ε (s / 2) with hs'
      have p0 : 0 < s' := lt_min ε0 (by linarith [hs.1])
      have p1 : s' < s := (min_le_right _ _).trans_lt (by linarith [hs.1])
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (X s') (by linarith : 1 < X s)
      have := all k s' s p0 p1 hs.2 h (hk.le.trans (pow_le_pow_right₀ (by linarith) ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))))
      have := min_le_left ε (s / 2)
      linarith
    calc s ^ 50 * X s ^ 49 ≤ (4 * a * w (X s)) ^ 50 * X s ^ 49 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1.le lim _) (pow_nonneg x.le _)
      _ = (4 * a) ^ 50 * (w (X s) ^ 50 * X s ^ 49) := by ring
      _ = (4 * a) ^ 50 := by rw [w50 _ x, mul_one]
      _ ≤ _ := by have : 0 ≤ S ^ 50 * x0 ^ 49 := by positivity
                  linarith
  · have := X0 s hs
    calc s ^ 50 * X s ^ 49 ≤ S ^ 50 * x0 ^ 49 := mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (pow_le_pow_left₀ this h.le _) (by positivity) (by positivity)
      _ ≤ _ := by have : 0 ≤ (4 * a) ^ 50 := by positivity
                  linarith

/-- The bounds for `s = q^100` and `s = q^110`. -/
lemma pow_use {A x : ℝ} (A0 : 0 < A) (x0 : 0 ≤ x) {q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1) {N R : ℕ} (hN : N * 50 ≤ R * 49) (h : (q ^ N) ^ 50 * x ^ 49 ≤ A) : x ≤ (A + 1) / q ^ R := by
  refine le_of_pow_le_pow_left₀ (n := 49) (by norm_num) (by positivity) ?_
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc x ^ 49 * (q ^ R) ^ 49 ≤ x ^ 49 * (q ^ N) ^ 50 := by
        rw [← pow_mul, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0.le q1 hN) (by positivity)
    _ ≤ A + 1 := by linarith
    _ ≤ (A + 1) ^ 49 := le_self_pow₀ (by linarith) (by norm_num)

end DSTriviality.Flat
