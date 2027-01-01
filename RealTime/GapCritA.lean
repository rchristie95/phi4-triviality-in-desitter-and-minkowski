import RealTime.GapCrit
import DSTriviality.PointLim

/-!
# The criterion at the critical coupling

`zc g k = 2 (1 - cos k) g(k, 0, 0, 0)` is the constant `ζ(k)` of the paper without the factor `J`.
`crit_a`: if `ζ(k a_n) / ζ(a_n) → 1` for all `k > 0`, with `a_n = 1 / L_n`, then the critical two-point function at scale `L_n`, divided by `ζ(a_n)`, tends to
`1 / (4 π² |u|²)`, at points and as a distribution.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

/-- `ζ(k)` without the factor `J`. -/
noncomputable def zc (g : (Fin 4 → ℝ) → ℝ) (k : ℝ) : ℝ := 2 * (1 - Real.cos k) * g (ax1 k)

lemma cos_lt_one {k : ℝ} (k0 : 0 < k) (k1 : k ≤ Real.pi) : 0 < 1 - Real.cos k := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl k1 k0
  rw [Real.cos_zero] at this; linarith

/-- `2 (1 - cos k) ≥ 4 k²/π²`. -/
lemma two_cos_low {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ Real.pi) : 4 / Real.pi ^ 2 * k ^ 2 ≤ 2 * (1 - Real.cos k) := by
  have pi0 := Real.pi_pos
  have k1 := Real.mul_le_sin (x := k / 2) (by positivity) (by linarith)
  have k2 := pow_le_pow_left₀ (by positivity) k1 2
  have k3 := Real.cos_sq (k / 2)
  have k4 := Real.sin_sq_add_cos_sq (k / 2)
  have e : (2 / Real.pi * (k / 2)) ^ 2 = 1 / 4 * (4 / Real.pi ^ 2 * k ^ 2) := by field_simp
  rw [show 2 * (k / 2) = k by ring] at k3
  rw [e] at k2; linarith

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
  {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p)))
  (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x)
include hρ hL fin bd gl

omit hρ hL fin bd in
lemma Th_lim {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : Tendsto (fun J => Th (GJ ρ J) k) (𝓝[<] (Jc ρ)) (𝓝 (zc g k)) := (gl _ (D0_ax k0 k1)).const_mul _

include hg in
lemma zc_pos {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : 0 < zc g k := mul_pos (by linarith [cos_lt_one k0 k1.le]) (g_pos hρ hL fin bd gl hg k0 k1)

/-- `ζ` is non-decreasing. -/
lemma zc_mono {k k' : ℝ} (k0 : 0 < k) (h : k ≤ k') (k1 : k' < Real.pi) : zc g k ≤ zc g k' := by
  have := nb hρ hL fin bd gl
  exact le_of_tendsto_of_tendsto (Th_lim gl k0 (h.trans_lt k1)) (Th_lim gl (k0.trans_le h) k1)
    ((ev_fld hρ hL fin bd gl).mono fun J hJ => Th_mono hJ.1 k0.le h k1.le)

/-- `ζ` is bounded. -/
lemma zc_bd {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : zc g k ≤ 131072 * GJ ρ (Jc ρ) 0 := by
  have := nb hρ hL fin bd gl
  refine le_of_tendsto (Th_lim gl k0 k1) ?_
  filter_upwards [self_mem_nhdsWithin] with J hJ
  exact TJ_bd hρ hL fin bd hJ k0.le k1.le

/-- `ζ(2k) ≤ 4 ζ(k)`. -/
lemma zc_two {k : ℝ} (k0 : 0 < k) (k1 : 2 * k < Real.pi) : zc g (2 * k) ≤ 4 * zc g k := by
  have := nb hρ hL fin bd gl
  refine le_of_tendsto_of_tendsto (Th_lim gl (by linarith) k1) ((Th_lim gl k0 (by linarith)).const_mul 4) ((ev_fld hρ hL fin bd gl).mono fun J hJ => ?_)
  have a := cos_ratio k0.le one_le_two k1.le
  have b := Fh_ax hJ.1 (p := ax1 (2 * k)) (d := k) 0 k0.le (by change k ≤ |2 * k|; rw [abs_of_pos (by linarith)]; linarith) (by change |2 * k| ≤ _; rw [abs_of_pos (by linarith)]; exact k1.le)
  have c := cos_lt_one (k := 2 * k) (by linarith) k1.le
  have F := Fh_nonneg hJ.1 (ax1 k)
  unfold Th
  calc 2 * (1 - Real.cos (2 * k)) * Fh (GJ ρ J) (ax1 (2 * k)) ≤ 2 * (1 - Real.cos (2 * k)) * Fh (GJ ρ J) (ax1 k) := mul_le_mul_of_nonneg_left b (by linarith)
    _ ≤ 2 * (2 ^ 2 * (1 - Real.cos k)) * Fh (GJ ρ J) (ax1 k) := mul_le_mul_of_nonneg_right (by linarith) F
    _ = _ := by ring

lemma g_anti {k k' : ℝ} (k0 : 0 < k) (h : k ≤ k') (k1 : k' < Real.pi) : g (ax1 k') ≤ g (ax1 k) := by
  have := nb hρ hL fin bd gl
  exact le_of_tendsto_of_tendsto (gl _ (D0_ax (k0.trans_le h) k1)) (gl _ (D0_ax k0 (h.trans_lt k1))) ((ev_fld hρ hL fin bd gl).mono fun J hJ =>
    Fh_ax hJ.1 (p := ax1 k') 0 k0.le (by change k ≤ |k'|; rwa [abs_of_pos (k0.trans_le h)]) (by change |k'| ≤ _; rw [abs_of_pos (k0.trans_le h)]; exact k1.le))

include hg in
/-- The criterion implies that the transform is large at the scale `a_n`, that is `a_n² / ζ(a_n) → 0`. -/
lemma g_big {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (h2 : Tendsto (fun n => zc g (2 * a n) / zc g (a n)) atTop (𝓝 1)) : Tendsto (fun n => g (ax1 (a n))) atTop atTop := by
  have pi3 := Real.pi_gt_three
  by_contra hn
  rw [tendsto_atTop] at hn
  push Not at hn
  obtain ⟨M, hM⟩ := hn
  have hM : ∃ᶠ n in atTop, g (ax1 (a n)) < M := by simpa [Filter.Frequently] using hM
  have bdd : ∀ k, 0 < k → k < Real.pi → g (ax1 k) ≤ M := fun k k0 k1 => by
    obtain ⟨n, h1, h2⟩ := (hM.and_eventually (a0.eventually_lt_const k0)).exists
    exact (g_anti hρ hL fin bd gl (ap n) h2.le k1).trans h1.le
  set V := (fun k => g (ax1 k)) '' Set.Ioo 0 Real.pi with hV
  have Vb : BddAbove V := ⟨M, by rintro _ ⟨k, hk, rfl⟩; exact bdd k hk.1 hk.2⟩
  have V1 : g (ax1 1) ∈ V := ⟨1, ⟨one_pos, by linarith⟩, rfl⟩
  have s0 : 0 < sSup V := (g_pos hρ hL fin bd gl hg one_pos (by linarith)).trans_le (le_csSup Vb V1)
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := exists_lt_of_lt_csSup ⟨_, V1⟩ (half_lt_self s0)
  have ev : ∀ᶠ n in atTop, zc g (2 * a n) / zc g (a n) < 3 / 2 ∧ 1 / 2 < zc g (2 * a n) / zc g (a n) ∧ 2 * a n < k ∧ a n < 1 / 10 := by
    have t : Tendsto (fun n => 2 * a n) atTop (𝓝 0) := by simpa using a0.const_mul 2
    filter_upwards [h2.eventually_lt_const (by norm_num : (1 : ℝ) < 3 / 2), h2.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1), t.eventually_lt_const hk.1, a0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10)] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨n, r1, -, h3, h4⟩ := ev.exists
  have an := ap n
  have g2 : sSup V / 2 < g (ax1 (2 * a n)) := h.trans_le (g_anti hρ hL fin bd gl (by linarith) h3.le hk.2)
  have g1 : g (ax1 (a n)) ≤ sSup V := le_csSup Vb ⟨a n, ⟨an, by linarith⟩, rfl⟩
  have z1 := zc_pos hρ hL fin bd gl hg an (by linarith)
  rw [div_lt_iff₀ z1] at r1
  unfold zc at r1
  -- `1 - cos 2a ≥ 3 (1 - cos a)` for small `a`
  have c : 3 * (1 - Real.cos (a n)) ≤ 1 - Real.cos (2 * a n) := by
    have e := Real.one_sub_sq_div_two_le_cos (x := a n)
    have c1 : 1 / 2 ≤ Real.cos (a n) := by nlinarith
    rw [Real.cos_two_mul]
    nlinarith [mul_nonneg (sub_nonneg.2 (Real.cos_le_one (a n))) (sub_nonneg.2 c1)]
  have c0 := cos_lt_one an (by linarith)
  have g10 := g_pos hρ hL fin bd gl hg an (by linarith)
  have q1 : 2 * (3 * (1 - Real.cos (a n))) * (sSup V / 2) < 2 * (1 - Real.cos (2 * a n)) * g (ax1 (2 * a n)) :=
    calc _ ≤ 2 * (1 - Real.cos (2 * a n)) * (sSup V / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < _ := mul_lt_mul_of_pos_left g2 (by linarith)
  have q2 : 3 / 2 * (2 * (1 - Real.cos (a n)) * g (ax1 (a n))) ≤ 3 / 2 * (2 * (1 - Real.cos (a n)) * sSup V) := by gcongr
  nlinarith

include hg in
/-- **Block averages under the criterion.** -/
theorem blocks_a {L : ℕ → ℕ} (L1 : ∀ n, 1 ≤ L n) (hLt : Tendsto L atTop atTop) (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc g ((L n : ℝ)⁻¹ * k) / zc g (L n : ℝ)⁻¹) atTop (𝓝 1))
    {m : ℕ} (hm : 1 ≤ m) (k : Z4) : Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / (zc g (L n : ℝ)⁻¹ * L n ^ 6)) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * Flat.IK fun j => k j)) := by
  classical
  have := nb hρ hL fin bd gl
  have ev := ev_fld hρ hL fin bd gl
  have pi3 := Real.pi_gt_three
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  set a : ℕ → ℝ := fun n => (L n : ℝ)⁻¹ with ha
  have ap : ∀ n, 0 < a n := fun n => inv_pos.2 (L0 n)
  have a1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLt)
  have zp : ∀ n, 0 < zc g (a n) := fun n => zc_pos hρ hL fin bd gl hg (ap n) (by linarith [a1 n])
  -- couplings that are close enough to the critical one
  have ex : ∀ n, ∃ J : ℝ≥0, Fld (GJ ρ J) ∧ 0 < GJ ρ J 0 ∧ J < Jc ρ ∧ |Th (GJ ρ J) (a n) / zc g (a n) - 1| < 1 / (n + 2) ∧
      (∀ i ≤ n, ∀ q ∈ (Encodable.decode i : Option ℚ), 0 < q → a n * q < Real.pi → |Th (GJ ρ J) (a n * q) / Th (GJ ρ J) (a n) - zc g (a n * q) / zc g (a n)| < 1 / (n + 2)) ∧
      ∀ x ∈ zb (n * L n), |GJ ρ (Jc ρ) x - GJ ρ J x| ≤ GJ ρ J x / (n + 1) := fun n => by
    have nn : (0 : ℝ) < 1 / (n + 2) := by positivity
    have t1 := Th_lim gl (ap n) (by linarith [a1 n])
    have e1 : ∀ᶠ J in 𝓝[<] (Jc ρ), |Th (GJ ρ J) (a n) / zc g (a n) - 1| < 1 / (n + 2) := by
      have t := ((t1.div_const (zc g (a n))).sub_const 1).abs
      rw [div_self (zp n).ne', sub_self, abs_zero] at t
      exact t.eventually_lt_const nn
    have e2 : ∀ᶠ J in 𝓝[<] (Jc ρ), ∀ i ∈ Finset.range (n + 1), ∀ q ∈ (Encodable.decode i : Option ℚ), 0 < q → a n * q < Real.pi →
        |Th (GJ ρ J) (a n * q) / Th (GJ ρ J) (a n) - zc g (a n * q) / zc g (a n)| < 1 / (n + 2) := by
      refine (eventually_all_finset _).2 fun i _ => ?_
      rcases hd : (Encodable.decode i : Option ℚ) with _ | q
      · exact Eventually.of_forall fun J q hq => by simp at hq
      · by_cases k : 0 < q ∧ a n * q < Real.pi
        · have q0 : (0 : ℝ) < q := by exact_mod_cast k.1
          have t := (((Th_lim gl (mul_pos (ap n) q0) k.2).div t1 (zp n).ne').sub_const (zc g (a n * q) / zc g (a n))).abs
          rw [sub_self, abs_zero] at t
          filter_upwards [t.eventually_lt_const nn] with J hJ q' hq' _ _
          obtain rfl : q = q' := by simpa using hq'
          exact hJ
        · refine Eventually.of_forall fun J q' hq' h1 h2 => ?_
          obtain rfl : q = q' := by simpa using hq'
          exact absurd ⟨h1, h2⟩ k
    have e3 : ∀ᶠ J in 𝓝[<] (Jc ρ), ∀ x ∈ zb (n * L n), |GJ ρ (Jc ρ) x - GJ ρ J x| ≤ GJ ρ J x / (n + 1) := (eventually_all_finset _).2 fun x _ => by
      have l := SS_left hρ hL fin bd x
      have l1 := (l.const_sub (GJ ρ (Jc ρ) x)).abs
      rw [sub_self, abs_zero] at l1
      exact (l1.eventually_lt (l.div_const _) (div_pos (GJ_pos hρ hL fin bd x) (by positivity))).mono fun J h => h.le
    have e0 : ∀ᶠ J in 𝓝[<] (Jc ρ), J < Jc ρ := self_mem_nhdsWithin
    obtain ⟨J, h1, h2, h3, h4, h5⟩ := (ev.and (e0.and (e1.and (e2.and e3)))).exists
    exact ⟨J, h1.1, h1.2, h2, h3, fun i hi => h4 i (Finset.mem_range.2 (by omega)), h5⟩
  choose J F s0 Jlt c1 c2 c3 using ex
  set S : ℕ → Z4 → ℝ := fun n => GJ ρ (J n) with hS
  have inv2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have tp : ∀ n, 0 < Th (S n) (a n) := fun n => Th_pos (F n) (s0 n) (ap n) (by linarith [a1 n])
  have r1 : Tendsto (fun n => Th (S n) (a n) / zc g (a n)) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (c1 n).le) inv2)
  have sm : ∀ k : ℝ, ∀ᶠ n in atTop, a n * k < Real.pi := fun k => (ev_small a0 k 1 one_pos).mono fun n h => by linarith
  have tq : ∀ q : ℚ, 0 < q → Tendsto (fun n => Th (S n) (a n * q) / Th (S n) (a n)) atTop (𝓝 1) := fun q q0 => by
    refine (cr q (by exact_mod_cast q0)).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ inv2)
    filter_upwards [eventually_ge_atTop (Encodable.encode q), sm q] with n h1 h2
    rw [dist_comm]
    exact (c2 n _ h1 q (Encodable.encodek q) q0 h2).le
  have tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := fun k k0 => by
    obtain ⟨q1, h1, h2⟩ := exists_rat_btwn k0
    obtain ⟨q2, h3, h4⟩ := exists_rat_btwn (lt_add_one k)
    have q1p : 0 < q1 := by exact_mod_cast h1
    have q2p : 0 < q2 := by exact_mod_cast (k0.trans h3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tq q1 q1p) (tq q2 q2p) ?_ ?_
    · filter_upwards [sm k] with n hn
      exact div_le_div_of_nonneg_right (Th_mono (F n) (mul_pos (ap n) h1).le (mul_le_mul_of_nonneg_left h2.le (ap n).le) hn.le) (tp n).le
    · filter_upwards [sm q2] with n hn
      exact div_le_div_of_nonneg_right (Th_mono (F n) (mul_pos (ap n) k0).le (mul_le_mul_of_nonneg_left h3.le (ap n).le) hn.le) (tp n).le
  -- the lattice term
  have gb := g_big hρ hL fin bd gl hg ap a0 ((cr 2 two_pos).congr fun n => by rw [mul_comm])
  have te : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 2 / Th (S n) (L n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    set A := 131072 * GJ ρ (Jc ρ) 0 with hA
    have A0 : 0 < A := mul_pos (by norm_num) (GJ_pos hρ hL fin bd 0)
    have u : Tendsto (fun n => Real.pi ^ 2 / 4 * (g (ax1 (a n)))⁻¹ * (Th (S n) (a n) / zc g (a n))⁻¹ * (A / 2)) atTop (𝓝 0) := by
      have := (((tendsto_inv_atTop_zero.comp gb).const_mul (Real.pi ^ 2 / 4)).mul (r1.inv₀ one_ne_zero)).mul_const (A / 2)
      simpa using this
    refine squeeze_zero (fun n => mul_nonneg (div_nonneg (sq_nonneg _) (tp n).le) (Fh_nonneg (F n) _)) (fun n => ?_) u
    have b1 : Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ A / 2 := by
      have := TJ_bd hρ hL fin bd (Jlt n) (k := Real.pi / 2) (by positivity) (by linarith)
      unfold Th at this
      rw [Real.cos_pi_div_two] at this
      linarith
    refine mul_le_mul ?_ b1 (Fh_nonneg (F n) _) (by have := g_pos hρ hL fin bd gl hg (ap n) (by linarith [a1 n]); have := tp n; have := zp n; positivity)
    have g0 := g_pos hρ hL fin bd gl hg (ap n) (by linarith [a1 n])
    have t0 := tp n
    have low := two_cos_low (ap n).le (by linarith [a1 n])
    have e : Real.pi ^ 2 / 4 * (g (ax1 (a n)))⁻¹ * (Th (S n) (a n) / zc g (a n))⁻¹ = Real.pi ^ 2 / 4 * (2 * (1 - Real.cos (a n))) / Th (S n) (a n) := by unfold zc; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ t0.le
    have := mul_le_mul_of_nonneg_left low (show 0 ≤ Real.pi ^ 2 / 4 by positivity)
    refine le_trans (le_of_eq ?_) this
    change a n ^ 2 = _
    field_simp
  have B := scale_lim F s0 L1 hLt tk te hm k
  have N0 : ∀ n, 0 < nrmL (S n) (L n) := fun n => mul_pos (tp n) (by have := L0 n; positivity)
  have err : Tendsto (fun n => BB (S n) (L n / m) k / nrmL (S n) (L n) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := B.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [mul_zero] at this
  have d : Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / nrmL (S n) (L n) - BB (S n) (L n / m) k / nrmL (S n) (L n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ err
    filter_upwards [eventually_ge_atTop (nrm k + 1)] with n hn
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (N0 n), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (N0 n).le
    unfold BB
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [mul_one_div]
    refine c3 n _ (mem_zb.2 (nrm_le.2 fun i => ?_))
    have p := mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
    have q := mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
    have ki := le_nrm k i
    have ML : L n / m ≤ L n := Nat.div_le_self _ _
    set M := L n / m
    change (y i - z i + (M : ℤ) * k i).natAbs ≤ _
    have t1 : (y i - z i).natAbs ≤ M := by omega
    have t2 : ((M : ℤ) * k i).natAbs ≤ M * nrm k := by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ ki
    calc _ ≤ M + M * nrm k := (Int.natAbs_add_le _ _).trans (add_le_add t1 t2)
      _ = (nrm k + 1) * M := by ring
      _ ≤ n * L n := Nat.mul_le_mul hn ML
  have := (B.add d).mul r1
  rw [add_zero, mul_one] at this
  have gen : ∀ A B t z l : ℝ, t ≠ 0 → z ≠ 0 → l ≠ 0 → (B / (t * l) + (A / (t * l) - B / (t * l))) * (t / z) = A / (z * l) := fun A B t z l h1 h2 h3 => by field_simp; ring
  exact this.congr fun n => gen _ _ _ _ _ (tp n).ne' (zp n).ne' (pow_ne_zero 6 (L0 n).ne')

end crit
end RealTime.Gap
