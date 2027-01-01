import RealTime.GapSti
import DSTriviality.Fourier4

/-!
# Cosine series of positive Hankel forms are Stieltjes functions

`Dir_sti`: for a family that is reflection positive in the first variable, the Fourier transform is a Stieltjes function of `2 (1 - cos p)`.
-/

open Finset Filter Topology

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel

lemma sum_c_nonneg {s : Finset ℝ} {c : ℝ → ℝ} (hc : ∀ u, 0 ≤ u → 0 ≤ ∑ z ∈ s, c z / (z + u)) : 0 ≤ ∑ z ∈ s, c z := by
  have l : Tendsto (fun u : ℝ => ∑ z ∈ s, c z * (u / (z + u))) atTop (𝓝 (∑ z ∈ s, c z * 1)) := tendsto_finsetSum _ fun z _ => by
    refine Tendsto.const_mul _ ?_
    have : Tendsto (fun u : ℝ => 1 - z / (z + u)) atTop (𝓝 (1 - 0)) := (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ z tendsto_id)).const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (-z)] with u hu
    have : z + u ≠ 0 := by linarith
    field_simp; ring
  simp only [mul_one] at l
  refine ge_of_tendsto l ?_
  filter_upwards [eventually_ge_atTop 0] with u hu
  have := mul_nonneg hu (hc u hu)
  rw [mul_sum] at this
  refine this.trans_eq (sum_congr rfl fun z _ => by ring)

theorem four_sti {w : ℕ → ℝ} (h : Hk w) (sm : Summable w) {s : Finset ℝ} {c : ℝ → ℝ} (hc : ∀ u, 0 ≤ u → 0 ≤ ∑ z ∈ s, c z / (z + u)) {t : ℝ} (t0 : 0 < t)
    {θ : ℝ → ℝ} (hθ : ∀ z ∈ s, Real.cos (θ z) = 1 - t * z / 2) : 0 ≤ ∑ z ∈ s, c z * four w (θ z) := by
  have k := pos_func h sm (g := fun n => ∑ z ∈ s, c z * co (θ z) n) (G := ∑ z ∈ s, |c z| * 2) (fun n => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (co_le _ _) (abs_nonneg _))) fun x x0 x1 => by
    have a := hasSum_sum (s := s) fun z _ => (co_sum x0 x1 (θ z)).mul_left (c z)
    have e : ∀ n, ∑ z ∈ s, c z * (co (θ z) n * x ^ n) = (∑ z ∈ s, c z * co (θ z) n) * x ^ n := fun n => by rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
    simp only [e] at a
    rw [a.tsum_eq]
    have x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    rcases x0.eq_or_lt with rfl | x0
    · refine (sum_c_nonneg hc).trans_eq (sum_congr rfl fun z _ => by simp)
    · have := mul_nonneg (div_nonneg x2 (by positivity : 0 ≤ x * t)) (hc ((1 - x) ^ 2 / (x * t)) (by positivity))
      rw [mul_sum] at this
      refine this.trans_eq (sum_congr rfl fun z hz => ?_)
      have d := den_pos (x := x) (by rwa [abs_of_pos x0]) (θ z)
      have e2 : 1 - 2 * x * Real.cos (θ z) + x ^ 2 = x * t * (z + (1 - x) ^ 2 / (x * t)) := by rw [hθ z hz]; field_simp; ring
      rw [e2] at d ⊢
      have d2 : z + (1 - x) ^ 2 / (x * t) ≠ 0 := (pos_of_mul_pos_right d (by positivity)).ne'
      rw [div_mul_div_comm, mul_div_assoc']
      rw [mul_comm (1 - x ^ 2)]
  refine k.trans_eq ?_
  simp only [sum_mul]
  rw [Summable.tsum_finsetSum fun z _ => by simpa only [mul_assoc] using (four_summable h sm (θ z)).mul_left (c z)]
  refine sum_congr rfl fun z _ => ?_
  unfold four
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by ring

theorem Dir_sti {k : ℕ} {T : ℤ → (Fin k → ℤ) → ℝ} (h : Dir T) (q : Fin k → ℝ) {s : Finset ℝ} {c : ℝ → ℝ} (hc : ∀ u, 0 ≤ u → 0 ≤ ∑ z ∈ s, c z / (z + u)) {t : ℝ} (t0 : 0 < t)
    {θ : ℝ → ℝ} (hθ : ∀ z ∈ s, Real.cos (θ z) = 1 - t * z / 2) : 0 ≤ ∑ z ∈ s, c z * TF T (θ z) q := by
  simp only [h.eq_four]; exact four_sti (h.hk q) (h.wv_sum q) hc t0 hθ

/-- The angle with `2 (1 - cos) = a² z`. -/
noncomputable def ang (a z : ℝ) : ℝ := 2 * Real.arcsin (a * √z / 2)

lemma ang_cos {a z : ℝ} (a0 : 0 ≤ a) (z0 : 0 ≤ z) (h : a * √z ≤ 2) : Real.cos (ang a z) = 1 - a ^ 2 * z / 2 := by
  have p : 0 ≤ a * √z := mul_nonneg a0 (Real.sqrt_nonneg z)
  have e := Real.sin_arcsin (x := a * √z / 2) (by linarith) (by linarith)
  have c := Real.cos_sq' (Real.arcsin (a * √z / 2))
  have q := Real.sq_sqrt z0
  unfold ang
  rw [Real.cos_two_mul, c, e, div_pow, mul_pow, q]; ring

lemma ang_lim {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (z : ℝ) : Tendsto (fun n => ang (a n) z / a n) atTop (𝓝 √z) := by
  have d : HasDerivAt (fun x : ℝ => 2 * Real.arcsin (x * √z / 2)) √z 0 := by
    have i : HasDerivAt (fun x : ℝ => x * √z / 2) (√z / 2) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const √z).div_const 2
    have o := Real.hasDerivAt_arcsin (x := 0 * √z / 2) (by simp) (by simp)
    have j : HasDerivAt (Real.arcsin ∘ fun x : ℝ => x * √z / 2) (1 / √(1 - (0 * √z / 2) ^ 2) * (√z / 2)) 0 := HasDerivAt.comp (h₂ := Real.arcsin) (h := fun x : ℝ => x * √z / 2) 0 o i
    have k := j.const_mul 2
    have e : 2 * (1 / √(1 - (0 * √z / 2) ^ 2) * (√z / 2)) = √z := by rw [zero_mul, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]; ring
    rw [e] at k
    exact k
  have := (hasDerivAt_iff_tendsto_slope_zero.1 d).comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall fun n => (ap n).ne'⟩)
  refine this.congr fun n => ?_
  simp [ang]; field_simp

end RealTime.Gap
