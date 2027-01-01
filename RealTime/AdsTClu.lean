import RealTime.AdsTVac
import RealTime.AdsTPart

/-!
# Decay of correlations by comparison
-/

open MeasureTheory Filter Topology
open FlatTriviality

namespace RealTime.AdsT

/-- The absolute value of a test function. -/
def absH (f : HTest) : HTest := ⟨⟨⟨fun y => |f.1 y|, f.1.continuous.abs⟩, f.1.hasCompactSupport.comp_left (g := fun x : ℝ => |x|) abs_zero⟩, by
  have e : Function.support (fun y => |f.1 y|) = Function.support f.1 := by ext y; simp
  change tsupport (fun y => |f.1 y|) ⊆ _
  unfold tsupport; rw [e]; exact f.2⟩

lemma absH_val (f : HTest) (y) : (absH f).1 y = |f.1 y| := rfl

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

lemma cov_mono {f f' g g' : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (g0 : ∀ y, 0 ≤ g.1 y) (hf : ∀ y, f.1 y ≤ f'.1 y) (hg : ∀ y, g.1 y ≤ g'.1 y) : C f g ≤ C f' g' := by
  refine (h.mono g0 hf).trans ?_
  rw [h.symm f' g, h.symm f' g']
  exact h.mono (fun y => (f0 y).trans (hf y)) hg

lemma cov_abs (f g : HTest) : |C f g| ≤ C (absH f) (absH g) := by
  have a := h.pos (absH f + f) (absH g - g) (fun y => by rw [add_val, absH_val]; linarith [neg_abs_le (f.1 y)]) fun y => by rw [sub_val, absH_val]; linarith [le_abs_self (g.1 y)]
  have b := h.pos (absH f - f) (absH g + g) (fun y => by rw [sub_val, absH_val]; linarith [le_abs_self (f.1 y)]) fun y => by rw [add_val, absH_val]; linarith [neg_abs_le (g.1 y)]
  have c := h.pos (absH f + f) (absH g + g) (fun y => by rw [add_val, absH_val]; linarith [neg_abs_le (f.1 y)]) fun y => by rw [add_val, absH_val]; linarith [neg_abs_le (g.1 y)]
  have d := h.pos (absH f - f) (absH g - g) (fun y => by rw [sub_val, absH_val]; linarith [le_abs_self (f.1 y)]) fun y => by rw [sub_val, absH_val]; linarith [le_abs_self (g.1 y)]
  rw [h.add, sub_r h, sub_r h] at a
  rw [sub_l h, add_r h, add_r h] at b
  rw [h.add, add_r h, add_r h] at c
  rw [sub_l h, sub_r h, sub_r h] at d
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit h in
lemma abs_slide (b) (f : HTest) : absH (slide b f) = slide b (absH f) := ext_val fun y => by rw [absH_val, slide_val, slide_val, absH_val]

/-- It is enough to see the decay of `C (θ a) (a_t)`, `a ≥ 0`. -/
lemma cluster_of (H : ∀ a : HTest, (∀ y, 0 ≤ a.1 y) → PosT a → ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ C (trefl a) (slide (tvec t₀) a) ≤ ε) : Cluster C := fun f g => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, T⟩ := real_time_half h
  obtain ⟨s, hs⟩ := exists_pos_slide (absH g)
  obtain ⟨s', hs'⟩ := exists_pos_slide (trefl (absH f))
  set a := slide (tvec s) (absH g) with ha
  set a' := slide (tvec s') (trefl (absH f)) with ha'
  have n : ∀ y, 0 ≤ a.1 y := fun y => by rw [ha, slide_val]; exact abs_nonneg _
  have n' : ∀ y, 0 ≤ a'.1 y := fun y => by rw [ha', slide_val, trefl_val]; exact abs_nonneg _
  set w := a + a' with hw
  have w0 : ∀ y, 0 ≤ w.1 y := fun y => by rw [hw, add_val]; exact add_nonneg (n y) (n' y)
  have wp : PosT w := posT_add hs hs'
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨t₀, t0, ht⟩ := H w w0 wp (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (t₀ + s + s')] with t h1
  rw [Real.dist_eq, sub_zero]
  have e : C (absH f) (slide (tvec t) (absH g)) = C (trefl a') (slide (tvec (t - s' - s)) a) := by
    have x1 : trefl a' = slide (tvec (-s')) (absH f) := by rw [ha', trefl_slide_time, trefl_trefl]
    have x2 : slide (tvec (t - s' - s)) a = slide (tvec (-s')) (slide (tvec t) (absH g)) := by
      rw [ha, slide_slide, slide_slide, ← tvec_add, ← tvec_add]; congr 2; ring
    rw [x1, x2, h.transl]
  calc _ ≤ C (absH f) (absH (slide (tvec t) g)) := cov_abs h _ _
    _ = C (trefl a') (slide (tvec (t - s' - s)) a) := by rw [abs_slide, e]
    _ ≤ C (trefl w) (slide (tvec (t - s' - s)) w) := cov_mono h (fun y => by rw [trefl_val]; exact n' _) (fun y => by rw [slide_val]; exact n _) (fun y => by rw [trefl_val, trefl_val, hw, add_val]; linarith [n (Function.update y 0 (-y 0))])
        fun y => by rw [slide_val _ a, slide_val _ w, hw, add_val]; linarith [n' (y - hvec (tvec (t - s' - s)))]
    _ ≤ C (trefl w) (slide (tvec t₀) w) := cov_anti T wp t0 (by linarith)
    _ ≤ ε / 2 := ht
    _ < ε := by linarith

/-- The variance of a sum of `N` translates with distance `T` is at most of order `N + ε N²`. -/
lemma sum_bound (cl : Cluster C) (b : HTest) {ε : ℝ} (ε0 : 0 < ε) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (m N : ℕ),
    C (∑ i ∈ Finset.range N, slide (tvec ((m + i : ℕ) * T)) b) (∑ i ∈ Finset.range N, slide (tvec ((m + i : ℕ) * T)) b) ≤ N * C b b + N * N * ε := by
  obtain ⟨T₀, h0⟩ := eventually_atTop.1 ((cl b b).eventually_le_const ε0)
  refine ⟨max T₀ 0, fun T hT m N => ?_⟩
  have T0 : 0 ≤ T := (le_max_right _ _).trans hT
  have T1 : T₀ ≤ T := (le_max_left _ _).trans hT
  have val : ∀ i j : ℕ, C (slide (tvec ((m + i : ℕ) * T)) b) (slide (tvec ((m + j : ℕ) * T)) b) = C b (slide (tvec (((j : ℝ) - i) * T)) b) := fun i j => by
    rw [← h.transl (tvec ((m + i : ℕ) * T)) b, slide_slide, ← tvec_add]; congr 3; push_cast; ring
  have far : ∀ i j : ℕ, i < j → C (slide (tvec ((m + i : ℕ) * T)) b) (slide (tvec ((m + j : ℕ) * T)) b) ≤ ε := fun i j hij => by
    rw [val]
    refine h0 _ (T1.trans (le_mul_of_one_le_left T0 ?_))
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  rw [sum_l h]
  simp only [sum_r h]
  have le : ∀ i j : ℕ, C (slide (tvec ((m + i : ℕ) * T)) b) (slide (tvec ((m + j : ℕ) * T)) b) ≤ (if i = j then C b b else 0) + ε := fun i j => by
    rcases lt_trichotomy i j with k | k | k
    · rw [ite_eq_right k.ne, zero_add]; exact far i j k
    · subst k; rw [ite_eq_left rfl, h.transl]; linarith
    · rw [ite_eq_right k.ne', zero_add, h.symm]; exact far j i k
  calc _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ((if i = j then C b b else 0) + ε) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_ite_eq_of_mem (Finset.range N) i (fun _ => C b b) hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Decay by comparison of the variances** for nonnegative functions. -/
theorem cluster_le {D : HTest → HTest → ℝ} (hD : HalfCov D) (cl : Cluster D) {c : ℝ} (c0 : 0 ≤ c) (le : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → C f f ≤ c * D f f) : Cluster C := by
  refine cluster_of h fun a a0 ap ε ε0 => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, Th⟩ := real_time_half h
  set η : ℝ := ε / (2 * (c + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨T₁, h1⟩ := sum_bound hD cl (trefl a) η0
  obtain ⟨T₂, h2⟩ := sum_bound hD cl a η0
  set T := max (max T₁ T₂) 0 with hT
  have T0 : 0 ≤ T := le_max_right _ _
  have h1 := h1 T ((le_max_left _ _).trans (le_max_left _ _))
  have h2 := h2 T ((le_max_right _ _).trans (le_max_left _ _))
  set A := D (trefl a) (trefl a) + D a a with hA
  have A0 : 0 ≤ A := add_nonneg (hD.nonneg _) (hD.nonneg _)
  obtain ⟨n, hn⟩ := exists_nat_ge (c * A / ε)
  set N := n + 1 with hN
  have N0 : (0 : ℝ) < N := by positivity
  refine ⟨(2 * N : ℕ) * T, by positivity, ?_⟩
  set φ := C (trefl a) (slide (tvec ((2 * N : ℕ) * T)) a) with hφ
  have t0 : ∀ y, 0 ≤ (trefl a).1 y := fun y => by rw [trefl_val]; exact a0 _
  have sl : ∀ (b : HTest), (∀ y, 0 ≤ b.1 y) → ∀ (s : Finset ℕ) (τ : ℕ → ℝ) y, 0 ≤ (∑ i ∈ s, slide (tvec (τ i)) b).1 y := fun b hb s τ y => by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, add_val, slide_val]; exact add_nonneg (hb _) ih
  have low : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, φ ≤ C (slide (tvec ((0 + i : ℕ) * T)) (trefl a)) (slide (tvec ((N + j : ℕ) * T)) a) := fun i hi j hj => by
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have e : slide (tvec ((N + j : ℕ) * T)) a = slide (tvec ((0 + i : ℕ) * T)) (slide (tvec ((N + j - i : ℕ) * T)) a) := by
      rw [slide_slide, ← tvec_add]; congr 2; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, h.transl]
    refine cov_anti Th ap (by positivity) (mul_le_mul_of_nonneg_right ?_ T0)
    exact_mod_cast (show N + j - i ≤ 2 * N by omega)
  have s1 : (N * N : ℝ) * φ ≤ C (∑ i ∈ Finset.range N, slide (tvec ((0 + i : ℕ) * T)) (trefl a)) (∑ j ∈ Finset.range N, slide (tvec ((N + j : ℕ) * T)) a) := by
    rw [sum_l h]
    simp only [sum_r h]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => low i hi j hj)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have s2 := cov_le h (∑ i ∈ Finset.range N, slide (tvec ((0 + i : ℕ) * T)) (trefl a)) (∑ j ∈ Finset.range N, slide (tvec ((N + j : ℕ) * T)) a)
  have u1 := (le _ (sl _ t0 (Finset.range N) fun i => ((0 + i : ℕ) * T))).trans (mul_le_mul_of_nonneg_left (h1 0 N) c0)
  have u2 := (le _ (sl _ a0 (Finset.range N) fun i => ((N + i : ℕ) * T))).trans (mul_le_mul_of_nonneg_left (h2 N N) c0)
  have fin : (N * N : ℝ) * φ ≤ N * (c * A) / 2 + N * N * (c * η) := by
    refine (s1.trans s2).trans ?_
    have : N * (c * A) / 2 + N * N * (c * η) = (c * (N * D (trefl a) (trefl a) + N * N * η) + c * (N * D a a + N * N * η)) / 2 := by rw [hA]; ring
    rw [this]; linarith
  have k1 : c * A ≤ N * ε := by
    rw [div_le_iff₀ ε0] at hn
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ ε0.le)
    rw [hN]; push_cast; linarith
  have k2 : c * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have NN : (0 : ℝ) < N * N := by positivity
  refine le_of_mul_le_mul_left (fin.trans ?_) NN
  have := mul_le_mul_of_nonneg_left k1 N0.le
  have := mul_le_mul_of_nonneg_left k2 NN.le
  nlinarith

end cov

end RealTime.AdsT
