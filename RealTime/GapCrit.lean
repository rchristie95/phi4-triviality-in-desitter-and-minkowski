import RealTime.GapRad
import RealTime.GapHat

/-!
# Rotation invariance on all scales at the critical coupling

`crit_rot`: for the transform `g` of the critical two-point function and every sequence `a_n → 0` there is a subsequence along which `g(a_n p) / g(a_n, 0, 0, 0)` converges for
all `p ≠ 0`, to a function of `|p|` only.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

lemma D0_ax {k : ℝ} (k0 : 0 < k) (k1 : k < Real.pi) : ax1 k ∈ D0 := ⟨ax1_ne k0.ne', fun i => by
  fin_cases i
  · change |k| < _; rwa [abs_of_pos k0]
  all_goals (change |(0 : ℝ)| < _; rw [abs_zero]; exact Real.pi_pos)⟩

lemma D0_sm {a : ℝ} (a0 : 0 < a) {p : Fin 4 → ℝ} (p0 : p ≠ 0) (hp : ∀ l, a * |p l| ≤ 1) : (fun l => a * p l) ∈ D0 := by
  refine ⟨fun h => p0 (funext fun i => ?_), fun i => ?_⟩
  · have : a * p i = 0 := congrFun h i
    exact (mul_eq_zero.1 this).resolve_left a0.ne'
  · rw [abs_mul, abs_of_pos a0]; linarith [hp i, Real.pi_gt_three]

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
  {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p)))
include hρ hL fin bd gl

lemma ev_fld : ∀ᶠ J in 𝓝[<] (Jc ρ), Fld (GJ ρ J) ∧ 0 < GJ ρ J 0 := by
  have sp := (SS_left hρ hL fin bd 0).eventually_const_lt (GJ_pos hρ hL fin bd 0)
  filter_upwards [self_mem_nhdsWithin, sp] with J h1 h2
  exact ⟨fld_J hρ hL fin bd h1, h2⟩

lemma nb : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩

lemma g_nonneg {p : Fin 4 → ℝ} (hp : p ∈ D0) : 0 ≤ g p := by
  have := nb hρ hL fin bd gl
  exact ge_of_tendsto (gl p hp) ((ev_fld hρ hL fin bd gl).mono fun J h => Fh_nonneg h.1 p)

/-- The transform is strictly positive on the axis. -/
lemma g_pos (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x) {a : ℝ} (a0 : 0 < a) (a1 : a < Real.pi) : 0 < g (ax1 a) := by
  have := nb hρ hL fin bd gl
  have ev := ev_fld hρ hL fin bd gl
  refine lt_of_le_of_ne (g_nonneg hρ hL fin bd gl (D0_ax a0 a1)) fun z => ?_
  have ze : ∀ k, 0 < k → k < Real.pi → g (ax1 k) ≤ 0 := fun k k0 k1 => by
    rcases le_total a k with h | h
    · refine le_of_tendsto_of_tendsto (gl _ (D0_ax k0 k1)) (z ▸ gl _ (D0_ax a0 a1)) (ev.mono fun J hJ => ?_)
      exact Fh_ax hJ.1 (p := ax1 k) 0 a0.le (by change a ≤ |k|; rwa [abs_of_pos k0]) (by change |k| ≤ _; rw [abs_of_pos k0]; exact k1.le)
    · have l := (gl _ (D0_ax a0 a1)).const_mul ((a / k) ^ 2)
      rw [← z, mul_zero] at l
      refine le_of_tendsto_of_tendsto (gl _ (D0_ax k0 k1)) l (ev.mono fun J hJ => ?_)
      exact Fh_ratio hJ.1 (p := ax1 k) (q := ax1 a) 0 k0 h a1.le fun l hl => by fin_cases l; exacts [absurd rfl hl, rfl, rfl, rfl]
  have all : ∀ p ∈ D0, g p = 0 := fun p hp => by
    obtain ⟨j, hj⟩ := ne_coord hp.1
    refine le_antisymm (le_trans ?_ (ze _ hj (hp.2 j))) (g_nonneg hρ hL fin bd gl hp)
    exact le_of_tendsto_of_tendsto (gl _ hp) (gl _ (D0_ax hj (hp.2 j))) (ev.mono fun J hJ => Fh_ax hJ.1 j hj.le le_rfl (hp.2 j).le)
  have := hg 0
  rw [integral_eq_zero_of_ae (tor_ae.mono fun p hp => by simp [all p hp.1])] at this
  have p := GJ_pos hρ hL fin bd 0
  have pi0 := Real.pi_pos
  exact absurd this (by positivity)

/-- **All scales.**  Every sequence of spacings has a subsequence along which the rescaled critical transform converges, to a function that depends only on the length. -/
theorem crit_rot (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (S : ℕ → Z4 → ℝ) (K : (Fin 4 → ℝ) → ℝ), LimK S (fun n => a (φ n)) K ∧
      ∀ p, p ≠ 0 → Tendsto (fun n => g (fun l => a (φ n) * p l) / g (ax1 (a (φ n)))) atTop (𝓝 (K p)) := by
  classical
  have := nb hρ hL fin bd gl
  have ev := ev_fld hρ hL fin bd gl
  set Kc : ℕ → (Fin 4 → ℝ) → ℝ := fun n p => g (fun l => a n * p l) / g (ax1 (a n)) with hKc
  set c : (Fin 4 → ℚ) → Fin 4 → ℝ := fun q j => q j with hc
  have c0 : ∀ {q}, q ≠ 0 → c q ≠ 0 := fun {q} q0 h => q0 (funext fun i => by simpa [hc] using congrFun h i)
  have conv : ∀ n, a n ≤ 1 → ∀ p, p ≠ 0 → (∀ l, a n * |p l| ≤ 1) → Tendsto (fun J => Kn (GJ ρ J) (a n) p) (𝓝[<] (Jc ρ)) (𝓝 (Kc n p)) := fun n h1 p p0 hp =>
    (gl _ (D0_sm (ap n) p0 hp)).div (gl _ (D0_ax (ap n) (by linarith [Real.pi_gt_three]))) (g_pos hρ hL fin bd gl hg (ap n) (by linarith [Real.pi_gt_three])).ne'
  -- couplings that are close enough to the critical one
  have ex : ∀ n, ∃ J : ℝ≥0, Fld (GJ ρ J) ∧ 0 < GJ ρ J 0 ∧ ∀ i ≤ n, ∀ q ∈ (Encodable.decode i : Option (Fin 4 → ℚ)), a n ≤ 1 → q ≠ 0 → (∀ l, a n * |c q l| ≤ 1) → |Kn (GJ ρ J) (a n) (c q) - Kc n (c q)| < 1 / (n + 1) := fun n => by
    have e2 : ∀ᶠ J in 𝓝[<] (Jc ρ), ∀ i ∈ Finset.range (n + 1), ∀ q ∈ (Encodable.decode i : Option (Fin 4 → ℚ)), a n ≤ 1 → q ≠ 0 → (∀ l, a n * |c q l| ≤ 1) → |Kn (GJ ρ J) (a n) (c q) - Kc n (c q)| < 1 / (n + 1) := by
      refine (eventually_all_finset _).2 fun i _ => ?_
      rcases hd : (Encodable.decode i : Option (Fin 4 → ℚ)) with _ | q
      · exact Eventually.of_forall fun J q hq => by simp at hq
      · by_cases k : a n ≤ 1 ∧ q ≠ 0 ∧ ∀ l, a n * |c q l| ≤ 1
        · have t := ((conv n k.1 _ (c0 k.2.1) k.2.2).sub_const (Kc n (c q))).abs
          rw [sub_self, abs_zero] at t
          filter_upwards [t.eventually_lt_const (show (0 : ℝ) < 1 / (n + 1) by positivity)] with J hJ q' hq' _ _ _
          obtain rfl : q = q' := by simpa using hq'
          exact hJ
        · refine Eventually.of_forall fun J q' hq' h1 h2 h3 => ?_
          obtain rfl : q = q' := by simpa using hq'
          exact absurd ⟨h1, h2, h3⟩ k
    obtain ⟨J, h1, h2⟩ := (ev.and e2).exists
    exact ⟨J, h1.1, h1.2, fun i hi => h2 i (Finset.mem_range.2 (by omega))⟩
  choose J F s0 close using ex
  obtain ⟨φ, mono, K, L⟩ := Kn_sub F s0 ap a0
  refine ⟨φ, mono, _, K, L, fun p p0 => ?_⟩
  have rat : ∀ q : Fin 4 → ℚ, q ≠ 0 → Tendsto (fun n => Kc (φ n) (c q)) atTop (𝓝 (K (c q))) := fun q q0 => by
    refine (L.lim _ (c0 q0)).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop))
    have big : ∀ᶠ n in atTop, ∀ k, a (φ n) * |c q k| ≤ 1 := eventually_all.2 fun k => L.ev _ 1 one_pos
    filter_upwards [L.ev1, big, mono.tendsto_atTop.eventually_ge_atTop (Encodable.encode q)] with n h1 h2 h3
    exact (close (φ n) _ h3 q (Encodable.encodek q) h1 q0 h2).le
  refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
  obtain ⟨j, hj⟩ := ne_coord p0
  set d := min (|p j| / 2) 1 with hd
  have d0 : 0 < d := lt_min (by positivity) one_pos
  have hd2 : d ≤ |p j| / 2 := min_le_left _ _
  have d1 : d ≤ 1 := min_le_right _ _
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((Wm_lim d).eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨r', r'0, hr'⟩ := Metric.continuousAt_iff.1 (L.cont.continuousAt (isOpen_ne.mem_nhds p0)) (ε / 4) (by positivity)
  set e := min (min (r / 2) (r' / 2)) d with he
  have e0 : 0 < e := lt_min (lt_min (by positivity) (by positivity)) d0
  have ed : e ≤ d := min_le_right _ _
  have We : Wm d e < ε / 4 := hr (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos e0]; linarith [(min_le_left (min (r / 2) (r' / 2)) d).trans (min_le_left _ _)])
  have er' : e < r' := by linarith [(min_le_left (min (r / 2) (r' / 2)) d).trans (min_le_right _ _)]
  choose q hq using fun l => exists_rat_btwn (show p l - e < p l by linarith)
  have pq : ∀ l, |p l - c q l| ≤ e := fun l => abs_le.2 ⟨by linarith [(hq l).2], by linarith [(hq l).1]⟩
  have q0 : q ≠ 0 := fun h => by
    have := pq j
    rw [h] at this; simp only [hc, Pi.zero_apply, Rat.cast_zero, sub_zero] at this; linarith
  have kq := hr' (x := c q) (lt_of_le_of_lt ((dist_pi_le_iff e0.le).2 fun l => by rw [dist_comm, Real.dist_eq]; exact pq l) er')
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (rat q q0) (ε / 4) (by positivity)
  have big1 : ∀ᶠ n in atTop, ∀ k, a (φ n) * |p k| ≤ 1 := eventually_all.2 fun k => L.ev _ 1 one_pos
  have big2 : ∀ᶠ n in atTop, ∀ k, a (φ n) * |c q k| ≤ 1 := eventually_all.2 fun k => L.ev _ 1 one_pos
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (L.ev1.and (big1.and big2))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN2 n ((le_max_right _ _).trans hn.le)
  have m : |Kc (φ n) p - Kc (φ n) (c q)| ≤ Wm d e :=
    le_of_tendsto ((conv _ h1 p p0 h2).sub (conv _ h1 _ (c0 q0) h3)).abs (ev.mono fun J hJ => Kn_mod hJ.1 hJ.2 (ap _) d0 d1 h1 (ed.trans d1) j (by linarith) pq h2 h3)
  have a1 := abs_le.1 m
  have a2 := abs_lt.1 (hN1 n ((le_max_left _ _).trans hn.le))
  have a3 := abs_lt.1 kq
  change |Kc (φ n) p - K p| < ε
  rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end crit
end RealTime.Gap
