module

public import DSTriviality.SphCov

/-!
# The covariance of the averages on the sphere, for two-point functions that change with the spacing

`sph_limS` is `sph_lim` of `SphCov.lean` for a sequence `G n` of two-point functions.  The proofs are the same.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.S4

open FlatTriviality Flat Current
open Spin (Om Om_pos)

section seq
variable {G : ℕ → Z4 → ℝ} (T : ∀ n, Two (G n)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
  (H : ∀ f g : Test, Tendsto (fun n => cov (G n) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g)))
include T ha a0 H

/-- The spacing `a` in place of `1/⌊1/a⌋`. -/
lemma na_limS (f : Test) : Tendsto (fun n => na (G n) (a n) f / sg (G n) ⌊1 / a n⌋₊) atTop (𝓝 (free f f)) := by
  obtain ⟨R, hR⟩ := test_box f
  have s0 : ∀ n L, 0 < sg (G n) L := fun n L => sg_pos (T n)
  suffices D : Tendsto (fun n => na (G n) (a n) f / sg (G n) ⌊1 / a n⌋₊ - cov (G n) ⌊1 / a n⌋₊ f f) atTop (𝓝 0) by
    have := D.add (H f f)
    rw [zero_add] at this
    exact this.congr fun n => by ring
  set M := free (ct (2 * R)) (ct (2 * R)) + 1 with hM
  have B := (H (ct (2 * R)) (ct (2 * R))).eventually_lt_const (show free (ct (2 * R)) (ct (2 * R)) < M by linarith)
  have M0 : 0 < M := by
    have : 0 ≤ free (ct (2 * R)) (ct (2 * R)) := ge_of_tendsto (H _ _) ((fl_ev ha a0).mono fun n h => cov_nonneg (T n) _ h)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨δ, d0, hδ⟩ := Metric.uniformContinuous_iff.1 (tens_uc f f) (ε / (2 * M)) (by positivity)
  have sm : ∀ᶠ n in atTop, 2 * R * a n < δ := by
    have := ha.const_mul (2 * (R : ℝ))
    rw [mul_zero] at this
    exact this.eventually_lt_const d0
  filter_upwards [B, sm, ha.eventually_le_const one_pos] with n hB hs h1
  have a0 := a0 n
  have T := T n
  have s0 := s0 n
  set b := a n
  set G := G n
  set L := ⌊1 / b⌋₊ with hL
  have L1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ a0]; linarith)
  have Lp : (0 : ℝ) < L := by exact_mod_cast L1
  have l1 : b * L ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / b by positivity)
    rw [← hL, le_div_iff₀ a0] at this; linarith
  have l2 : 1 < b * L + b := by
    have := Nat.lt_floor_add_one (1 / b)
    rw [← hL, div_lt_iff₀ a0] at this; linarith
  have l3 : 1 ≤ 2 * (b * L) := by
    have : b * 1 ≤ b * L := mul_le_mul_of_nonneg_left (by exact_mod_cast L1) a0.le
    linarith
  set V := zb (2 * R * L) with hV
  have mV : ∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ 2 * R * L) → x ∈ V := fun x h => mem_zb.2 (nrm_le.2 fun i => by
    have := h i
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this)
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have v1 : ∀ x ∉ V, f (pa b x) = 0 := fun x hx => by
    by_contra h
    refine hx (mV x fun i => ?_)
    have := hR _ h i
    unfold pa at this
    rw [abs_mul, abs_of_pos a0] at this
    have p := abs_nonneg (x i : ℝ)
    nlinarith
  have v2 : ∀ x ∉ V, f (Flat.pt L x) = 0 := fun x hx => by
    by_contra h
    refine hx (mV x fun i => ?_)
    have := hR _ h i
    unfold Flat.pt at this
    rw [abs_div, abs_of_pos Lp, div_le_iff₀ Lp] at this
    nlinarith
  have near : ∀ x ∈ V, dist (pa b x) (Flat.pt L x) < δ := fun x hx => by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) hs
    have p := nrm_le.1 (mem_zb.1 hx) i
    have p : |(x i : ℝ)| ≤ 2 * R * L := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast p
    unfold pa Flat.pt
    rw [Real.dist_eq, show b * (x i : ℝ) - x i / L = -(x i * ((1 - b * L) / L)) by field_simp; ring, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith) Lp.le : 0 ≤ (1 - b * L) / L)]
    calc _ ≤ 2 * R * L * ((1 - b * L) / L) := mul_le_mul_of_nonneg_right p (div_nonneg (by linarith) Lp.le)
      _ = 2 * R * (1 - b * L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : na G b f = ∑ x ∈ V, ∑ y ∈ V, f (pa b x) * f (pa b y) * G (x - y) := by
    unfold na
    rw [tsum_eq_sum (s := V ×ˢ V) fun q hq => ?_, sum_product]
    rw [mem_product, not_and_or] at hq
    rcases hq with h | h
    · rw [v1 _ h]; ring
    · rw [v1 _ h]; ring
  have e2 : ∑ x ∈ V, ∑ y ∈ V, G (x - y) ≤ nu G L (ct (2 * R)) (ct (2 * R)) := by
    classical
    obtain ⟨U, hU⟩ := supp L1 (ct (2 * R))
    have v : ∀ x ∉ U ∪ V, ct (2 * R) (Flat.pt L x) = 0 := fun x hx => hU x fun k => hx (mem_union_left _ k)
    have o : ∀ x ∈ V, ct (2 * R) (Flat.pt L x) = 1 := fun x hx => by
      refine cut_one ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      have p := nrm_le.1 (mem_zb.1 hx) i
      have p : |(x i : ℝ)| ≤ 2 * R * L := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast p
      unfold Flat.pt
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Lp, div_le_iff₀ Lp]; push_cast; exact p
    have nn : ∀ x y, 0 ≤ ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := fun x y => mul_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)) (T.pos _).le
    rw [nu_sum v v]
    calc _ = ∑ x ∈ V, ∑ y ∈ V, ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [o x hx, o y hy, one_mul, one_mul]
      _ ≤ ∑ x ∈ V, ∑ y ∈ U ∪ V, ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => nn x y
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => sum_nonneg fun y _ => nn x y
  have e3 : |na G b f - nu G L f f| ≤ ε / (2 * M) * ∑ x ∈ V, ∑ y ∈ V, G (x - y) := by
    rw [e1, nu_sum v2 v2, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sub_mul, abs_mul, abs_of_pos (T.pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (T.pos _).le
    have := hδ (a := (pa b x, pa b y)) (b := (Flat.pt L x, Flat.pt L y)) (max_lt (near x hx) (near y hy))
    rw [Real.dist_eq] at this
    exact this.le
  have s := s0 L
  have c : cov G L f f = nu G L f f / sg G L := rfl
  have hB : nu G L (ct (2 * R)) (ct (2 * R)) / sg G L < M := hB
  rw [Real.dist_eq, sub_zero, c, ← sub_div, abs_div, abs_of_pos s]
  calc _ ≤ ε / (2 * M) * nu G L (ct (2 * R)) (ct (2 * R)) / sg G L := div_le_div_of_nonneg_right (e3.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) s.le
    _ = ε / (2 * M) * (nu G L (ct (2 * R)) (ct (2 * R)) / sg G L) := by ring
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hB.le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end seq

section final
variable {G : ℕ → Z4 → ℝ} (T : ∀ n, Two (G n)) (C3 : ∀ n, Mono4 (G n)) {B : ℕ → ℝ} (GB : ∀ n v, G n v ≤ B n) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
  (H : ∀ f g : Test, Tendsto (fun n => cov (G n) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g)))
include T C3 GB ha a0 H

lemma qa_limS {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (hh : ∀ y, |h y| ≤ M) :
    Tendsto (fun n => qa (G n) (a n) (fun x => h (pa (a n) x)) / sg (G n) ⌊1 / a n⌋₊) atTop (𝓝 (KK h)) := by
  have s0 : ∀ n L, 0 < sg (G n) L := fun n L => sg_pos (T n)
  have G0 := fun n v => ((T n).pos v).le
  have cp := cSl_pos
  have e1 : ∀ᶠ n in atTop, a n ≤ 1 := ha.eventually_le_const one_pos
  set d : ℕ → ℝ := fun R => 40000 * (500000000000000 * cSl) * (2 / (1 + (R : ℝ) ^ 2)) with hd
  have dt : Tendsto d atTop (𝓝 0) := by
    have a1 : Tendsto (fun R : ℕ => 1 + (R : ℝ) ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have := (a1.const_div_atTop 2).const_mul (40000 * (500000000000000 * cSl))
    rwa [mul_zero] at this
  have dn : ∀ R, 0 ≤ d R := fun R => by positivity
  have D : ∀ {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (_ : ∀ y, |h y| ≤ M) (R n : ℕ), a n ≤ 1 →
      |qa (G n) (a n) (fun x => h (pa (a n) x)) / sg (G n) ⌊1 / a n⌋₊ - na (G n) (a n) (tst R hc) / sg (G n) ⌊1 / a n⌋₊| ≤ 2 * M ^ 2 * d R * (qa (G n) (a n) 1 / sg (G n) ⌊1 / a n⌋₊) := fun hc M hh R n h1 => by
    have := cut_diff (J := 1) one_pos (a0 n) h1 (T n).pos (GB n) (S_neg (T n)) cp.le (C3 n) (T n).slide hc hh R
    rw [← sub_div, abs_div, abs_of_pos (s0 n _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this (s0 n _).le
  -- the total variance is bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ n in atTop, qa (G n) (a n) 1 / sg (G n) ⌊1 / a n⌋₊ ≤ K := by
    obtain ⟨R, hR⟩ := (dt.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).exists
    have c1 : Continuous fun _ : Fin 4 → ℝ => (1 : ℝ) := continuous_const
    refine ⟨2 * (free (tst R c1) (tst R c1) + 1), ?_⟩
    filter_upwards [e1, (na_limS T ha a0 H (tst R c1)).eventually_lt_const (lt_add_one _)] with n h1 h2
    have k := D c1 (M := 1) (fun y => by simp) R n h1
    have q0 : 0 ≤ qa (G n) (a n) 1 / sg (G n) ⌊1 / a n⌋₊ := div_nonneg (tsum_nonneg fun q => by simpa using ph_nonneg (G0 n) q) (s0 n _).le
    change |qa (G n) (a n) 1 / sg (G n) ⌊1 / a n⌋₊ - _| ≤ _ at k
    have k2 := (abs_le.1 k).2
    nlinarith
  refine tri (y := fun R n => na (G n) (a n) (tst R hc) / sg (G n) ⌊1 / a n⌋₊) (d := fun R => 2 * M ^ 2 * d R * K) (fun R => ?_) (fun R => na_limS T ha a0 H (tst R hc)) (free_cut hc hh) ?_
  · filter_upwards [e1, hK] with n h1 h2
    exact (D hc hh R n h1).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (dn R)))
  · have := (dt.const_mul (2 * M ^ 2)).mul_const K
    rwa [mul_zero, zero_mul] at this

/-- **The covariance of the averages on the sphere.** -/
theorem sph_limS (f : C(S4, ℝ)) : Tendsto (fun n => qa (G n) (a n) (fun x => f (sp (pa (a n) x))) / qa (G n) (a n) 1) atTop (𝓝 (sphCov f f)) := by
  have s0 : ∀ n L, 0 < sg (G n) L := fun n L => sg_pos (T n)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have A := qa_limS T C3 GB ha a0 H (h := fun y => f (sp y)) (f.continuous.comp sp_cont) (M := M) fun y => hM _ (Set.mem_univ _)
  have O := qa_limS T C3 GB ha a0 H (h := 1) continuous_const (M := 1) fun y => by simp
  have p : KK 1 ≠ 0 := by
    have b := bx_pos
    have g := green_pos
    have e := chart_cov 1 1
    simp only [_root_.one_apply, one_mul] at e
    rw [e] at g
    exact (div_pos g b).ne'
  rw [← KK_sph]
  refine (A.div O p).congr fun n => ?_
  rw [Pi.div_apply]
  exact div_div_div_cancel_right₀ (s0 n _).ne' _ _

end final

end DSTriviality.S4
