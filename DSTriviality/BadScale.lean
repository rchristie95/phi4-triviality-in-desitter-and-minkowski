module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slowly growing functions vary little at most scales

If `w` is increasing on `ℕ` and `w j ≤ C + log (1 + j)`, then outside a set of density zero `w(j + r) - w(j - r) → 0` for every fixed `r` (`slow`).
-/

@[expose] public section

open Finset Filter Topology

namespace DSTriviality.Flat

/-- Density zero. -/
def Thin (E : Set ℕ) : Prop := Tendsto (fun N : ℕ => ((E ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0)

lemma thin_of {E : Set ℕ} {c : ℕ → ℕ} (h : ∀ N, (E ∩ Set.Iio N).ncard ≤ c N) (l : Tendsto (fun N => (c N : ℝ) / N) atTop (𝓝 0)) : Thin E :=
  squeeze_zero (fun N => by positivity) (fun N => div_le_div_of_nonneg_right (by exact_mod_cast h N) (Nat.cast_nonneg N)) l

lemma win_sum {w : ℕ → ℝ} (hw : Monotone w) (N : ℕ) (ρ : ℕ) : ∑ j ∈ range N, (w (j + ρ) - w (j - ρ)) ≤ 2 * ρ * (w (N + ρ) - w 0) := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    have a : ∑ j ∈ range N, (w (j + 1 + ρ) - w (j + ρ)) = w (N + ρ) - w (0 + ρ) := sum_range_sub (fun j => w (j + ρ)) N
    have b : ∑ j ∈ range N, (w (j + 1 - (ρ + 1)) - w (j - (ρ + 1))) = w (N - (ρ + 1)) - w (0 - (ρ + 1)) := sum_range_sub (fun j => w (j - (ρ + 1))) N
    have e : ∑ j ∈ range N, (w (j + (ρ + 1)) - w (j - (ρ + 1))) = ∑ j ∈ range N, (w (j + ρ) - w (j - ρ)) + ∑ j ∈ range N, (w (j + 1 + ρ) - w (j + ρ)) + ∑ j ∈ range N, (w (j + 1 - (ρ + 1)) - w (j - (ρ + 1))) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [show j + 1 - (ρ + 1) = j - ρ by omega, show j + 1 + ρ = j + (ρ + 1) by omega]; ring
    have h0 : ∀ i, w 0 ≤ w i := fun i => hw (Nat.zero_le i)
    have h1 : w (N + ρ) ≤ w (N + (ρ + 1)) := hw (by omega)
    have h2 : w (N - (ρ + 1)) ≤ w (N + (ρ + 1)) := hw (by omega)
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (w 0)) (by positivity : (0 : ℝ) ≤ 2 * ρ)
    have c1 := h0 (0 + ρ)
    have c2 := h0 (0 - (ρ + 1))
    rw [e, a, b, show (2 : ℝ) * (ρ + 1 : ℕ) = 2 * ρ + 2 by push_cast; ring, add_mul]
    linarith

/-- The window at scale `j`. -/
def win (j : ℕ) : ℕ := Nat.log 2 (j + 2)

lemma win_pos (j : ℕ) : 1 ≤ win j := Nat.log_pos one_lt_two (by omega)

lemma win_mono : Monotone win := fun _ _ h => Nat.log_mono_right (by omega)

lemma win_lim : Tendsto win atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le one_lt_two (by omega)⟩

theorem slow {w : ℕ → ℝ} (hw : Monotone w) {C : ℝ} (hC : ∀ j : ℕ, w j ≤ C + Real.log (1 + j)) :
    ∃ E : Set ℕ, Thin E ∧ ∀ j : ℕ → ℕ, Tendsto j atTop atTop → (∀ n, j n ∉ E) → ∀ r, Tendsto (fun n => w (j n + r) - w (j n - r)) atTop (𝓝 0) := by
  refine ⟨{j | 1 / (win j : ℝ) < w (j + win j) - w (j - win j)}, thin_of (c := fun N => ⌊2 * (win N : ℝ) ^ 2 * (w (N + win N) - w 0)⌋₊) (fun N => ?_) ?_, fun j hj hE r => ?_⟩
  · classical
    have W0 : (0 : ℝ) < win N := by exact_mod_cast win_pos N
    set F := (range N).filter fun j => 1 / (win j : ℝ) < w (j + win j) - w (j - win j) with hF
    have e : {j | 1 / (win j : ℝ) < w (j + win j) - w (j - win j)} ∩ Set.Iio N = (F : Set ℕ) := by ext j; simp [hF, and_comm]
    rw [e, Set.ncard_coe_finset]
    refine Nat.le_floor ?_
    have a : (#F : ℝ) * (1 / win N) ≤ ∑ j ∈ F, (w (j + win N) - w (j - win N)) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun j hj => ?_
      have h := mem_filter.1 hj
      have l : win j ≤ win N := win_mono (mem_range.1 h.1).le
      have p : (0 : ℝ) < win j := by exact_mod_cast win_pos j
      have q : (1 : ℝ) / win N ≤ 1 / win j := one_div_le_one_div_of_le p (by exact_mod_cast l)
      have u : w (j + win j) ≤ w (j + win N) := hw (by omega)
      have v : w (j - win N) ≤ w (j - win j) := hw (by omega)
      linarith [h.2]
    have b : ∑ j ∈ F, (w (j + win N) - w (j - win N)) ≤ ∑ j ∈ range N, (w (j + win N) - w (j - win N)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sub_nonneg.2 (hw (by omega))
    have c := (a.trans b).trans (win_sum hw N (win N))
    rw [mul_one_div, div_le_iff₀ W0] at c
    linarith
  · have l0 : Tendsto (fun N : ℕ => Real.log ((N + 2 : ℕ) : ℝ) ^ 3 / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
      exact this.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have l1 := l0.const_mul (24 * (|C| + |w 0| + 4))
    rw [mul_zero] at l1
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ l1
    filter_upwards [eventually_ge_atTop 2] with N hN
    have N0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    set l := Real.log ((N + 2 : ℕ) : ℝ) with hl
    have cs : ((N + 2 : ℕ) : ℝ) = N + 2 := by push_cast; ring
    have lp : 1 ≤ l := by
      rw [hl, Real.le_log_iff_exp_le (by positivity), cs]
      linarith [Real.exp_one_lt_d9]
    have w1 : (win N : ℝ) ≤ 2 * l := by
      have := Real.natLog_le_logb (N + 2) 2
      unfold win
      refine this.trans ?_
      rw [Real.logb, ← hl, Nat.cast_ofNat, div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith [Real.log_two_gt_d9]
    have w2 : win N ≤ N + 2 := Nat.log_le_self _ _
    have w3 : w (N + win N) - w 0 ≤ (|C| + |w 0| + 4) * l := by
      have h := hC (N + win N)
      have : Real.log (1 + ((N + win N : ℕ) : ℝ)) ≤ 1 + l := by
        have h1 : 1 + ((N + win N : ℕ) : ℝ) ≤ Real.exp 1 * ((N + 2 : ℕ) : ℝ) := by
          have : (win N : ℝ) ≤ N + 2 := by exact_mod_cast w2
          have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          push_cast; nlinarith
        have := Real.log_le_log (by positivity) h1
        rwa [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, ← hl] at this
      have c1 := le_abs_self C
      have c2 := neg_abs_le (w 0)
      nlinarith [abs_nonneg C, abs_nonneg (w 0)]
    have w4 : 0 ≤ w (N + win N) - w 0 := sub_nonneg.2 (hw (Nat.zero_le _))
    have k : (⌊2 * (win N : ℝ) ^ 2 * (w (N + win N) - w 0)⌋₊ : ℝ) ≤ 8 * (|C| + |w 0| + 4) * l ^ 3 := by
      refine (Nat.floor_le (by positivity)).trans ?_
      calc _ ≤ 2 * (2 * l) ^ 2 * ((|C| + |w 0| + 4) * l) := by gcongr
        _ = _ := by ring
    rw [cs, div_le_iff₀ (by linarith)]
    have q : (1 : ℝ) / 3 ≤ N / (N + 2) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have K : 0 ≤ (|C| + |w 0| + 4) * l ^ 3 := by positivity
    calc _ ≤ 24 * ((|C| + |w 0| + 4) * l ^ 3) * (1 / 3) := by linarith
      _ ≤ 24 * ((|C| + |w 0| + 4) * l ^ 3) * (N / (N + 2)) := by gcongr
      _ = _ := by ring
  · have T : Tendsto (fun n => 1 / (win (j n) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (win_lim.comp hj))
    refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.2 (hw (by omega))) ?_ T
    filter_upwards [(win_lim.comp hj).eventually_ge_atTop r] with n hn
    have h := fun k => hE n (Set.mem_ofPred_eq ▸ k)
    have u : w (j n + r) ≤ w (j n + win (j n)) := hw (Nat.add_le_add_left hn _)
    have v : w (j n - win (j n)) ≤ w (j n - r) := hw (Nat.sub_le_sub_left hn _)
    linarith [not_lt.1 h]

end DSTriviality.Flat
