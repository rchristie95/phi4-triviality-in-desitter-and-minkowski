import Mathlib

/-!
# Sequences with positive Hankel forms

`Hk w`: `∑ c_a c_b w(e_a + e_b + n) ≥ 0` for all finite families.  If `w` is also summable, then `f(p) = w_0 + 2 ∑_{n ≥ 1} w_n cos(np)` is nonnegative and
decreasing on `[0, π]`, and `(1 - cos p) f(p)` is increasing (`four_nonneg`, `four_anti`, `four_mono`; Aizenman and Duminil-Copin, Proposition 5.4).
The paper uses the spectral representation `w_n = ∫ λ^n dμ(λ)`; here the measure is replaced by its Bernstein approximations.
-/

open Finset Filter Topology

namespace DSTriviality.Hankel

/-- Positivity of all Hankel forms. -/
def Hk (w : ℕ → ℝ) : Prop := ∀ (ι : Type) [Fintype ι] (e : ι → ℕ) (c : ι → ℝ) (n : ℕ), 0 ≤ ∑ a, ∑ b, c a * c b * w (e a + e b + n)

/-- The difference operator. -/
def D (w : ℕ → ℝ) (n : ℕ) : ℝ := w n - w (n + 1)

variable {w : ℕ → ℝ}

lemma Hk.nonneg (h : Hk w) (n : ℕ) : 0 ≤ w n := by
  have := h Unit (fun _ => 0) (fun _ => 1) n
  simpa using this

/-- A log-convex sequence that tends to zero is decreasing. -/
lemma anti_of_conv {a : ℕ → ℝ} (a0 : ∀ n, 0 ≤ a n) (h : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (l : Tendsto a atTop (𝓝 0)) (k : ℕ) : a (k + 1) ≤ a k := by
  by_contra hk
  push Not at hk
  have P : ∀ m, a k < a (k + 1 + m) ∧ a (k + m) < a (k + 1 + m) ∧ a (k + 1) ≤ a (k + 1 + m) := fun m => by
    induction m with
    | zero => exact ⟨hk, hk, le_rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have q := h (k + m)
      have e1 : k + m + 1 = k + 1 + m := by omega
      have e2 : k + m + 2 = k + 1 + (m + 1) := by omega
      have e3 : k + (m + 1) = k + 1 + m := by omega
      rw [e1, e2] at q
      rw [e3]
      have p := (a0 k).trans_lt h1
      have : a (k + 1 + m) < a (k + 1 + (m + 1)) := by
        by_contra hn
        push Not at hn
        have := mul_le_mul_of_nonneg_left hn (a0 (k + m))
        have := mul_lt_mul_of_pos_right h2 p
        nlinarith
      exact ⟨h1.trans this, this, h3.trans this.le⟩
  have t : Tendsto (fun m => a (k + 1 + m)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat (k + 1)).2 l
    refine this.congr fun m => by rw [add_comm]
  have := ge_of_tendsto' t fun m => (P m).2.2
  linarith [a0 k]

lemma Hk.diff (h : Hk w) (l : Tendsto w atTop (𝓝 0)) : Hk (D w) := fun ι _ e c n => by
  set a : ℕ → ℝ := fun k => ∑ x, ∑ y, c x * c y * w (e x + e y + k) with ha
  have cs : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := fun k => by
    have q : ∀ t : ℝ, 0 ≤ a (k + 2) * (t * t) + 2 * a (k + 1) * t + a k := fun t => by
      have := h (ι ⊕ ι) (Sum.elim e fun x => e x + 1) (Sum.elim c fun x => t * c x) k
      refine this.trans_eq ?_
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, ha, mul_sum, sum_mul]
      have e1 : ∀ x y, e x + (e y + 1) + k = e x + e y + (k + 1) := fun x y => by ring
      have e2 : ∀ x y, e x + 1 + e y + k = e x + e y + (k + 1) := fun x y => by ring
      have e3 : ∀ x y, e x + 1 + (e y + 1) + k = e x + e y + (k + 2) := fun x y => by ring
      simp only [e1, e2, e3, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    have := discrim_le_zero q
    unfold discrim at this
    nlinarith
  have lim : Tendsto a atTop (𝓝 0) := by
    have : Tendsto a atTop (𝓝 (∑ x, ∑ y, c x * c y * 0)) := tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      (l.comp (tendsto_add_atTop_nat (e x + e y)) |>.congr fun k => by simp only [Function.comp_apply, add_comm]).const_mul _
    simpa using this
  have := anti_of_conv (fun k => h ι e c k) cs lim n
  have e : ∑ x, ∑ y, c x * c y * D w (e x + e y + n) = a n - a (n + 1) := by
    simp only [ha, ← sum_sub_distrib, D]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [add_assoc _ n 1]; ring
  rw [e]; linarith

lemma D_lim (l : Tendsto w atTop (𝓝 0)) : Tendsto (D w) atTop (𝓝 0) := by
  have := l.sub ((tendsto_add_atTop_iff_nat 1).2 l)
  rw [sub_zero] at this
  exact this

lemma Hk.iter (h : Hk w) (l : Tendsto w atTop (𝓝 0)) (k : ℕ) : Hk (D^[k] w) ∧ Tendsto (D^[k] w) atTop (𝓝 0) := by
  induction k with
  | zero => exact ⟨h, l⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.diff ih.2, D_lim ih.2⟩

lemma D_nonneg (h : Hk w) (l : Tendsto w atTop (𝓝 0)) (k n : ℕ) : 0 ≤ D^[k] w n := (h.iter l k).1.nonneg n

/-- `1 = (λ + (1 - λ))^N`. -/
lemma bern (w : ℕ → ℝ) (N n : ℕ) : w n = ∑ i ∈ range (N + 1), (N.choose i : ℝ) * D^[N - i] w (n + i) := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    have s : ∀ k m, D^[k + 1] w m = D^[k] w m - D^[k] w (m + 1) := fun k m => by rw [Function.iterate_succ_apply']; rfl
    have a : ∑ i ∈ range (N + 1), (N.choose i : ℝ) * D^[N + 1 - i] w (n + i) = w n - w (n + 1) := by
      rw [ih n, ih (n + 1), ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : N + 1 - i = N - i + 1 := by have := mem_range.1 hi; omega
      rw [this, s, show n + 1 + i = n + i + 1 by ring]; ring
    rw [sum_range_succ' _ (N + 1)]
    have b : ∀ i, ((N + 1).choose (i + 1) : ℝ) * D^[N + 1 - (i + 1)] w (n + (i + 1))
        = (N.choose i : ℝ) * D^[N - i] w (n + 1 + i) + (N.choose (i + 1) : ℝ) * D^[N + 1 - (i + 1)] w (n + (i + 1)) := fun i => by
      rw [Nat.choose_succ_succ, show N + 1 - (i + 1) = N - i by omega, show n + (i + 1) = n + 1 + i by ring]; push_cast; ring
    simp only [b, sum_add_distrib]
    rw [← ih (n + 1), add_assoc]
    have c := sum_range_succ' (fun i => (N.choose i : ℝ) * D^[N + 1 - i] w (n + i)) (N + 1)
    simp only [Nat.choose_zero_right] at c ⊢
    rw [← c, sum_range_succ, a]
    simp

/-- The weights of the Bernstein approximation. -/
noncomputable def W (w : ℕ → ℝ) (N j : ℕ) : ℝ := (N.choose j : ℝ) * D^[N - j] w j

lemma W_nonneg (h : Hk w) (l : Tendsto w atTop (𝓝 0)) (N j : ℕ) : 0 ≤ W w N j := mul_nonneg (Nat.cast_nonneg _) (D_nonneg h l _ _)

/-- The ratio of binomial coefficients that replaces `(j/N)^n`. -/
noncomputable def rh (N j n : ℕ) : ℝ := (j.choose n : ℝ) / N.choose n

lemma w_eq (w : ℕ → ℝ) {N n : ℕ} (h : n ≤ N) : w n = ∑ j ∈ range (N + 1), W w N j * rh N j n := by
  have b := bern w (N - n) n
  have z : ∑ j ∈ range n, W w N j * rh N j n = 0 := sum_eq_zero fun j hj => by
    unfold rh; rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj)]; simp
  rw [show N + 1 = n + (N - n + 1) by omega, sum_range_add, z, zero_add, b]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have c : ((N.choose (n + i) * (n + i).choose n : ℕ) : ℝ) = (N.choose n * (N - n).choose i : ℕ) := by
    rw [Nat.choose_mul (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have p : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  push_cast at c
  unfold W rh
  rw [show N - (n + i) = N - n - i by omega]
  field_simp
  linear_combination -(D^[N - n - i] w (n + i)) * c

lemma rh_close {N j : ℕ} (hj : j ≤ N) (n : ℕ) (hn : n < N) : 0 ≤ rh N j n ∧ rh N j n ≤ 1 ∧ |rh N j n - ((j : ℝ) / N) ^ n| ≤ n * (n / (N - n)) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have x0 : 0 ≤ (j : ℝ) / N := by positivity
  have x1 : (j : ℝ) / N ≤ 1 := by rw [div_le_one N0]; exact_mod_cast hj
  have p0 : ∀ n, 0 ≤ rh N j n := fun n => by unfold rh; positivity
  have p1 : ∀ n, n < N → rh N j n ≤ 1 := fun n hn => by
    unfold rh
    rw [div_le_one (by exact_mod_cast Nat.choose_pos hn.le)]
    exact_mod_cast Nat.choose_le_choose n hj
  refine ⟨p0 n, p1 n hn, ?_⟩
  induction n with
  | zero => simp [rh]
  | succ n ih =>
    have ih := ih (by omega)
    have nN : (n : ℝ) + 1 < N := by exact_mod_cast hn
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have d1 : (0 : ℝ) < N - (n + 1) := by linarith
    set y : ℝ := ((j - n : ℕ) : ℝ) / (N - n) with hy
    have s : rh N j (n + 1) = rh N j n * y := by
      have a : ((j.choose (n + 1) * (n + 1) : ℕ) : ℝ) = (j.choose n * (j - n) : ℕ) := by rw [Nat.choose_succ_right_eq]
      have b : ((N.choose (n + 1) * (n + 1) : ℕ) : ℝ) = (N.choose n * (N - n) : ℕ) := by rw [Nat.choose_succ_right_eq]
      push_cast [Nat.cast_sub (show n ≤ N by omega)] at a b
      have c1 : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : n ≤ N)).ne'
      have c2 : (N.choose (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn.le).ne'
      have c3 : (N : ℝ) - n ≠ 0 := by linarith
      have c4 : (n : ℝ) + 1 ≠ 0 := by linarith
      unfold rh
      rw [hy, div_mul_div_comm, ← b, ← a, mul_div_mul_right _ _ c4]
    have y0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have y1 : y ≤ 1 := by
      rw [hy, div_le_one (by linarith), ← Nat.cast_sub (by omega : n ≤ N)]
      exact_mod_cast Nat.sub_le_sub_right hj n
    have dy : |y - (j : ℝ) / N| ≤ (n + 1) / (N - (n + 1)) := by
      have big : (n : ℝ) / (N - n) ≤ (n + 1) / (N - (n + 1)) := div_le_div₀ (by linarith) (by linarith) d1 (by linarith)
      refine le_trans ?_ big
      have k3 : (0 : ℝ) < N - n := by linarith
      rcases le_total n j with k | k
      · have e : y - (j : ℝ) / N = -(n / (N - n) * ((N - j) / N)) := by
          rw [hy, Nat.cast_sub k]; field_simp; ring
        have q : ((N : ℝ) - j) / N ≤ 1 := by rw [div_le_one N0]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        have q0 : 0 ≤ ((N : ℝ) - j) / N := div_nonneg (by have : (j : ℝ) ≤ N := by exact_mod_cast hj
                                                          linarith) N0.le
        rw [e, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) q
      · have : y = 0 := by rw [hy, Nat.sub_eq_zero_of_le k]; simp
        rw [this, zero_sub, abs_neg, abs_of_nonneg x0]
        exact div_le_div₀ n0 (by exact_mod_cast k) k3 (by linarith)
    have e : rh N j (n + 1) - ((j : ℝ) / N) ^ (n + 1) = (rh N j n - ((j : ℝ) / N) ^ n) * y + ((j : ℝ) / N) ^ n * (y - (j : ℝ) / N) := by rw [s, pow_succ]; ring
    rw [e]
    have big : (n : ℝ) * (n / (N - n)) ≤ n * ((n + 1) / (N - (n + 1))) := by
      gcongr
      · linarith
      · linarith
    calc _ ≤ |rh N j n - ((j : ℝ) / N) ^ n| * 1 + 1 * |y - (j : ℝ) / N| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg y0]; exact mul_le_mul_of_nonneg_left y1 (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (pow_nonneg x0 n)]; exact mul_le_mul_of_nonneg_right (pow_le_one₀ x0 x1) (abs_nonneg _)
      _ ≤ n * ((n + 1) / (N - (n + 1))) * 1 + 1 * ((n + 1) / (N - (n + 1))) := by gcongr; exact ih.trans big
      _ = _ := by push_cast; ring

/-- **Positivity of the functional `λ^n ↦ w_n` on power series that are nonnegative on `[0, 1)`.** -/
theorem pos_func (h : Hk w) (s : Summable w) {g : ℕ → ℝ} {G : ℝ} (hg : ∀ n, |g n| ≤ G) (P : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ ∑' n, g n * x ^ n) :
    0 ≤ ∑' n, g n * w n := by
  have l := s.tendsto_atTop_zero
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  have sg : ∀ {x : ℝ}, 0 ≤ x → x < 1 → Summable fun n => g n * x ^ n := fun {x} x0 x1 =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one x0 x1).mul_left G) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg x0 n)]; gcongr; exact hg n
  have step : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 ≤ ∑' n, g n * (r ^ n * w n) := fun r r0 r1 => by
    set m : ℕ → ℕ → ℝ := fun N n => ∑ j ∈ range (N + 1), W w N j * ((j : ℝ) / N) ^ n with hm
    have tot : ∀ N, ∑ j ∈ range (N + 1), W w N j = w 0 := fun N => by
      rw [w_eq w (Nat.zero_le N)]; exact sum_congr rfl fun j _ => by simp [rh]
    have q : ∀ N j, j ∈ range (N + 1) → 0 ≤ (j : ℝ) / N ∧ (j : ℝ) / N ≤ 1 := fun N j hj => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)) (Nat.cast_nonneg _)⟩
    have m1 : ∀ N n, |m N n| ≤ w 0 := fun N n => by
      rw [abs_of_nonneg (sum_nonneg fun j hj => mul_nonneg (W_nonneg h l N j) (pow_nonneg (q N j hj).1 n)), ← tot N]
      exact sum_le_sum fun j hj => mul_le_of_le_one_right (W_nonneg h l N j) (pow_le_one₀ (q N j hj).1 (q N j hj).2)
    have pos : ∀ N, 0 ≤ ∑' n, g n * (r ^ n * m N n) := fun N => by
      have e : ∑' n, g n * (r ^ n * m N n) = ∑ j ∈ range (N + 1), W w N j * ∑' n, g n * (r * ((j : ℝ) / N)) ^ n := by
        simp only [← tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun j hj => ?_]
        · refine tsum_congr fun n => ?_
          simp only [hm, mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
        · exact (sg (mul_nonneg r0 (q N j hj).1) ((mul_le_of_le_one_right r0 (q N j hj).2).trans_lt r1)).mul_left _
      rw [e]
      exact sum_nonneg fun j hj => mul_nonneg (W_nonneg h l N j) (P _ (mul_nonneg r0 (q N j hj).1) ((mul_le_of_le_one_right r0 (q N j hj).2).trans_lt r1))
    have lim : ∀ n, Tendsto (fun N => m N n) atTop (𝓝 (w n)) := fun n => by
      have z : Tendsto (fun N : ℕ => w 0 * ((n : ℝ) * (n / ((N : ℝ) - n)))) atTop (𝓝 0) := by
        have : Tendsto (fun N : ℕ => (n : ℝ) / ((N : ℝ) - n)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-(n : ℝ)) tendsto_natCast_atTop_atTop)
        simpa using (this.const_mul (n : ℝ)).const_mul (w 0)
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z)
      filter_upwards [eventually_gt_atTop n] with N hN
      rw [w_eq w hN.le, hm, ← sum_sub_distrib, ← tot N, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg h l N j), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (rh_close (Nat.lt_succ_iff.1 (mem_range.1 hj)) n hN).2.2 (W_nonneg h l N j)
    refine ge_of_tendsto' (tendsto_tsum_of_dominated_convergence (bound := fun n => G * (r ^ n * w 0)) (((summable_geometric_of_lt_one r0 r1).mul_right _).mul_left G)
      (fun n => ((lim n).const_mul (r ^ n)).const_mul (g n)) (Eventually.of_forall fun N n => ?_)) pos
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg r0 n)]
    have := pow_nonneg r0 n
    gcongr
    · exact hg n
    · exact m1 N n
  have r : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have := h1.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [sub_zero] at this
  have rk : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 1) ∧ 1 - 1 / ((k : ℝ) + 1) < 1 := fun k => by
    have p : (0 : ℝ) < k + 1 := by positivity
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one p]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    constructor <;> linarith
  suffices L : Tendsto (fun k : ℕ => ∑' n, g n * ((1 - 1 / ((k : ℝ) + 1)) ^ n * w n)) atTop (𝓝 (∑' n, g n * w n)) from ge_of_tendsto' L fun k => step _ (rk k).1 (rk k).2
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => G * w n) (s.mul_left G) (fun n => ?_) (Eventually.of_forall fun k n => ?_)
  · have := ((r.pow n).mul_const (w n)).const_mul (g n)
    simpa using this
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (rk k).1 n), abs_of_nonneg (h.nonneg n)]
    exact mul_le_mul (hg n) (mul_le_of_le_one_left (h.nonneg n) (pow_le_one₀ (rk k).1 (rk k).2.le)) (mul_nonneg (pow_nonneg (rk k).1 n) (h.nonneg n)) G0

/-! ### Cosine series -/

/-- The coefficients of the cosine series. -/
noncomputable def co (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else 2 * Real.cos (n * p)

lemma co_le (p : ℝ) (n : ℕ) : |co p n| ≤ 2 := by
  unfold co
  split_ifs
  · norm_num
  · rw [abs_mul]; have := Real.abs_cos_le_one (n * p); norm_num; linarith

lemma den_pos {x : ℝ} (x1 : |x| < 1) (p : ℝ) : 0 < 1 - 2 * x * Real.cos p + x ^ 2 := by
  have a := abs_lt.1 x1
  have c1 := Real.neg_one_le_cos p
  have c2 := Real.cos_le_one p
  nlinarith [Real.sin_sq_add_cos_sq p, sq_nonneg (x - Real.cos p), mul_pos (by linarith [a.1] : 0 < 1 + x) (by linarith [a.2] : 0 < 1 - x), sq_nonneg (x * Real.cos p - 1), sq_nonneg (x * Real.sin p)]

/-- The Poisson kernel. -/
lemma co_sum {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (p : ℝ) : HasSum (fun n => co p n * x ^ n) ((1 - x ^ 2) / (1 - 2 * x * Real.cos p + x ^ 2)) := by
  have ax : |x| < 1 := by rwa [abs_of_nonneg x0]
  set z : ℂ := x * Complex.exp (p * Complex.I) with hz
  have nz : ‖z‖ < 1 := by rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; exact ax
  have h := (hasSum_geometric_of_norm_lt_one nz)
  have h2 := (Complex.hasSum_re h).mul_left 2
  have h3 := h2.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have D0 := den_pos ax p
  convert h3 using 1
  · ext n
    have e : (z ^ n).re = x ^ n * Real.cos (n * p) := by
      rw [hz, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [e]; unfold co
    by_cases k : n = 0
    · subst k; norm_num
    · simp only [k, ite_false]; ring
  · have r : z.re = x * Real.cos p := by rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have i : z.im = x * Real.sin p := by rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have ns : Complex.normSq (1 - z) = 1 - 2 * x * Real.cos p + x ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, r, i, Complex.one_re, Complex.one_im]
      linear_combination x ^ 2 * Real.sin_sq_add_cos_sq p
    rw [Complex.inv_re, ns, Complex.sub_re, r, Complex.one_re, eq_sub_iff_add_eq, div_add_one D0.ne', mul_div_assoc']
    congr 1; ring

/-- `f(p) = w_0 + 2 ∑ w_n cos(np)`. -/
noncomputable def four (w : ℕ → ℝ) (p : ℝ) : ℝ := ∑' n, co p n * w n

lemma four_summable (h : Hk w) (s : Summable w) (p : ℝ) : Summable fun n => co p n * w n :=
  Summable.of_norm_bounded (s.mul_left 2) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg n)]; exact mul_le_mul_of_nonneg_right (co_le p n) (h.nonneg n)

theorem four_nonneg (h : Hk w) (s : Summable w) (p : ℝ) : 0 ≤ four w p :=
  pos_func h s (co_le p) fun x x0 x1 => by
    rw [(co_sum x0 x1 p).tsum_eq]
    exact div_nonneg (by nlinarith) (den_pos (by rwa [abs_of_nonneg x0]) p).le

/-- `f` is a decreasing function of `-cos p`. -/
theorem four_anti (h : Hk w) (s : Summable w) {p q : ℝ} (hc : Real.cos q ≤ Real.cos p) : four w q ≤ four w p := by
  have k := pos_func h s (g := fun n => co p n - co q n) (G := 4) (fun n => (abs_sub _ _).trans (by linarith [co_le p n, co_le q n])) fun x x0 x1 => by
    have ax : |x| < 1 := by rwa [abs_of_nonneg x0]
    have a := (co_sum x0 x1 p).sub (co_sum x0 x1 q)
    simp only [← sub_mul] at a
    rw [a.tsum_eq, div_sub_div _ _ (den_pos ax p).ne' (den_pos ax q).ne']
    refine div_nonneg ?_ (mul_pos (den_pos ax p) (den_pos ax q)).le
    have : (1 - x ^ 2) * (1 - 2 * x * Real.cos q + x ^ 2) - (1 - 2 * x * Real.cos p + x ^ 2) * (1 - x ^ 2) = 2 * x * (1 - x ^ 2) * (Real.cos p - Real.cos q) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  simp only [sub_mul] at k
  rw [(four_summable h s p).tsum_sub (four_summable h s q)] at k
  unfold four; linarith

/-- `(1 - cos p) f(p)` is an increasing function of `-cos p`. -/
theorem four_mono (h : Hk w) (s : Summable w) {p q : ℝ} (hc : Real.cos q ≤ Real.cos p) : (1 - Real.cos p) * four w p ≤ (1 - Real.cos q) * four w q := by
  have p1 := Real.neg_one_le_cos p
  have p2 := Real.cos_le_one p
  have q1 := Real.neg_one_le_cos q
  have q2 := Real.cos_le_one q
  have k := pos_func h s (g := fun n => (1 - Real.cos q) * co q n - (1 - Real.cos p) * co p n) (G := 8) (fun n => (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos q), abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos p)]
      nlinarith [co_le p n, co_le q n, abs_nonneg (co p n), abs_nonneg (co q n)])) fun x x0 x1 => by
    have ax : |x| < 1 := by rwa [abs_of_nonneg x0]
    have a := ((co_sum x0 x1 q).mul_left (1 - Real.cos q)).sub ((co_sum x0 x1 p).mul_left (1 - Real.cos p))
    simp only [← mul_assoc, ← sub_mul] at a
    rw [a.tsum_eq, mul_div_assoc', mul_div_assoc', div_sub_div _ _ (den_pos ax q).ne' (den_pos ax p).ne']
    refine div_nonneg ?_ (mul_pos (den_pos ax q) (den_pos ax p)).le
    have : (1 - Real.cos q) * (1 - x ^ 2) * (1 - 2 * x * Real.cos p + x ^ 2) - (1 - 2 * x * Real.cos q + x ^ 2) * ((1 - Real.cos p) * (1 - x ^ 2))
        = (1 - x ^ 2) * (1 - x) ^ 2 * (Real.cos p - Real.cos q) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (by nlinarith) (by positivity)) (by linarith)
  have e : ∀ n, ((1 - Real.cos q) * co q n - (1 - Real.cos p) * co p n) * w n = (1 - Real.cos q) * (co q n * w n) - (1 - Real.cos p) * (co p n * w n) := fun n => by ring
  simp only [e] at k
  rw [((four_summable h s q).mul_left _).tsum_sub ((four_summable h s p).mul_left _), tsum_mul_left, tsum_mul_left] at k
  unfold four; linarith

end DSTriviality.Hankel
