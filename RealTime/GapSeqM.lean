import RealTime.GapMom

/-!
# Critical models that change with the spacing: momentum space

`crit_rot_seq`, `mom_all_seq`, `mom_cr_seq`: the theorems `crit_rot`, `mom_all`, `mom_cr` for a sequence of models.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

/-- **All scales**, for models that change with the scale. -/
theorem crit_rot_seq {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (hL : ∀ n, LiebLaw (ρ n)) (fin : ∀ n J x, SS (ρ n) J x ≠ ∞) (bd : ∀ n, BddAbove (Sub (ρ n)))
    {g : ℕ → (Fin 4 → ℝ) → ℝ} (gl : ∀ n, ∀ p ∈ D0, Tendsto (fun J => Fh (GJ (ρ n) J) p) (𝓝[<] (Jc (ρ n))) (𝓝 (g n p)))
    (hg : ∀ n, ∀ x : Z4, ∫ p, g n p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ (ρ n) (Jc (ρ n)) x) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (S : ℕ → Z4 → ℝ) (K : (Fin 4 → ℝ) → ℝ), LimK S (fun n => a (φ n)) K ∧
      ∀ p, p ≠ 0 → Tendsto (fun n => g (φ n) (fun l => a (φ n) * p l) / g (φ n) (ax1 (a (φ n)))) atTop (𝓝 (K p)) := by
  classical
  have := fun n => nb (hρ n) (hL n) (fin n) (bd n) (gl n)
  have ev := fun n => ev_fld (hρ n) (hL n) (fin n) (bd n) (gl n)
  set Kc : ℕ → (Fin 4 → ℝ) → ℝ := fun n p => g n (fun l => a n * p l) / g n (ax1 (a n)) with hKc
  set c : (Fin 4 → ℚ) → Fin 4 → ℝ := fun q j => q j with hc
  have c0 : ∀ {q}, q ≠ 0 → c q ≠ 0 := fun {q} q0 h => q0 (funext fun i => by simpa [hc] using congrFun h i)
  have conv : ∀ n, a n ≤ 1 → ∀ p, p ≠ 0 → (∀ l, a n * |p l| ≤ 1) → Tendsto (fun J => Kn (GJ (ρ n) J) (a n) p) (𝓝[<] (Jc (ρ n))) (𝓝 (Kc n p)) := fun n h1 p p0 hp =>
    (gl n _ (D0_sm (ap n) p0 hp)).div (gl n _ (D0_ax (ap n) (by linarith [Real.pi_gt_three]))) (g_pos (hρ n) (hL n) (fin n) (bd n) (gl n) (hg n) (ap n) (by linarith [Real.pi_gt_three])).ne'
  -- couplings that are close enough to the critical one
  have ex : ∀ n, ∃ J : ℝ≥0, Fld (GJ (ρ n) J) ∧ 0 < GJ (ρ n) J 0 ∧ ∀ i ≤ n, ∀ q ∈ (Encodable.decode i : Option (Fin 4 → ℚ)), a n ≤ 1 → q ≠ 0 → (∀ l, a n * |c q l| ≤ 1) → |Kn (GJ (ρ n) J) (a n) (c q) - Kc n (c q)| < 1 / (n + 1) := fun n => by
    have e2 : ∀ᶠ J in 𝓝[<] (Jc (ρ n)), ∀ i ∈ Finset.range (n + 1), ∀ q ∈ (Encodable.decode i : Option (Fin 4 → ℚ)), a n ≤ 1 → q ≠ 0 → (∀ l, a n * |c q l| ≤ 1) → |Kn (GJ (ρ n) J) (a n) (c q) - Kc n (c q)| < 1 / (n + 1) := by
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
    obtain ⟨J, h1, h2⟩ := ((ev n).and e2).exists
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
    le_of_tendsto ((conv _ h1 p p0 h2).sub (conv _ h1 _ (c0 q0) h3)).abs ((ev (φ n)).mono fun J hJ => Kn_mod hJ.1 hJ.2 (ap _) d0 d1 h1 (ed.trans d1) j (by linarith) pq h2 h3)
  have a1 := abs_le.1 m
  have a2 := abs_lt.1 (hN1 n ((le_max_left _ _).trans hn.le))
  have a3 := abs_lt.1 kq
  change |Kc (φ n) p - K p| < ε
  rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

section crit
variable {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (hL : ∀ n, LiebLaw (ρ n)) (fin : ∀ n J x, SS (ρ n) J x ≠ ∞) (bd : ∀ n, BddAbove (Sub (ρ n)))
  {g : ℕ → (Fin 4 → ℝ) → ℝ} (gl : ∀ n, ∀ p ∈ D0, Tendsto (fun J => Fh (GJ (ρ n) J) p) (𝓝[<] (Jc (ρ n))) (𝓝 (g n p)))
  (hg : ∀ n, ∀ x : Z4, ∫ p, g n p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ (ρ n) (Jc (ρ n)) x)
  {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
include hρ hL fin bd gl hg ap a0

omit hρ hL fin bd gl hg in
/-- From `g(a p)/g(a, 0, 0, 0)` to the normalisation with `ζ`. -/
lemma mom_norm_seq {φ : ℕ → ℕ} (mono : Tendsto φ atTop atTop) {p : Fin 4 → ℝ} {c : ℝ} (h : Tendsto (fun n => g (φ n) (fun l => a (φ n) * p l) / g (φ n) (ax1 (a (φ n)))) atTop (𝓝 c)) :
    Tendsto (fun n => a (φ n) ^ 2 * g (φ n) (fun l => a (φ n) * p l) / zc (g (φ n)) (a (φ n))) atTop (𝓝 c) := by
  have t : Tendsto (fun n => a (φ n)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨a0.comp mono, Eventually.of_forall fun n => (ap _).ne'⟩
  have := (cos_norm.comp t).mul h
  rw [one_mul] at this
  refine this.congr fun n => ?_
  unfold zc
  simp only [Function.comp]
  rw [div_mul_div_comm]

/-- **Every sequence of scales**, for models that change with the scale. -/
theorem mom_all_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Set.Ioi 0) ∧ κ 1 = 1 ∧ (∃ ν : Measure X01, IsFiniteMeasure ν ∧ ∀ r : ℝ, 0 < r → κ r = ∫ v, 1 / (1 - (v : ℝ) + v * r ^ 2) ∂ν) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a (φ n) ^ 2 * g (φ n) (fun l => a (φ n) * p l) / zc (g (φ n)) (a (φ n))) atTop (𝓝 (κ √(∑ i, p i ^ 2))) := by
  obtain ⟨φ, mono, S, K, H, lim⟩ := crit_rot_seq hρ hL fin bd gl hg ap a0
  refine ⟨φ, mono, fun r => K (ax1 r), fun r hr => ?_, H.one, ?_, fun p p0 => ?_⟩
  · have r0 : (0 : ℝ) < r := hr
    have c := H.cont.continuousAt (isOpen_compl_singleton.mem_nhds (ax1_ne r0.ne'))
    have e : Continuous ax1 := continuous_pi fun l => by fin_cases l <;> first | exact continuous_id | exact continuous_const
    exact (ContinuousAt.comp (f := ax1) (x := r) c e.continuousAt).continuousWithinAt
  · obtain ⟨ν, f, h⟩ := sti_rep (H.ax_sti 0 0 0)
    refine ⟨ν, f, fun r r0 => ?_⟩
    have := h (r ^ 2) (by positivity)
    rw [Real.sqrt_sq r0.le] at this
    exact this
  · change Tendsto _ _ (𝓝 (K (ax1 _)))
    rw [← H.radial p0]
    exact mom_norm_seq ap a0 mono.tendsto_atTop (lim p p0)

/-- **The criterion**, for models that change with the scale. -/
theorem mom_cr_seq (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc (g n) (a n * k) / zc (g n) (a n)) atTop (𝓝 1)) {p : Fin 4 → ℝ} (p0 : p ≠ 0) :
    Tendsto (fun n => a n ^ 2 * g n (fun l => a n * p l) / zc (g n) (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, mono, S, K, H, lim⟩ := crit_rot_seq (fun n => hρ (ns n)) (fun n => hL (ns n)) (fun n => fin (ns n)) (fun n => bd (ns n)) (fun n => gl (ns n)) (fun n => hg (ns n)) (fun n => ap (ns n)) (a0.comp hns)
  refine ⟨φ, ?_⟩
  have nt : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp mono.tendsto_atTop
  have pos : 0 < ∑ i, p i ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 p0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by have : p j ≠ 0 := hj; positivity⟩
  set r := √(∑ i, p i ^ 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 pos
  have e : K p = 1 / ∑ i, p i ^ 2 := by
    rw [H.radial p0, ← hr]
    have c := (cr r r0).comp nt
    have l := lim (ax1 r) (ax1_ne r0.ne')
    have ax : ∀ n, (fun l => a (ns (φ n)) * ax1 r l) = ax1 (a (ns (φ n)) * r) := fun n => by ext l; fin_cases l <;> simp [ax1]
    simp only [ax] at l
    -- ratio of the cosines
    have t1 : Tendsto (fun n => a (ns (φ n))) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨a0.comp nt, Eventually.of_forall fun n => (ap _).ne'⟩
    have t2 : Tendsto (fun n => a (ns (φ n)) * r) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using (a0.comp nt).mul_const r, Eventually.of_forall fun n => (mul_pos (ap _) r0).ne'⟩
    have q := ((cos_norm.comp t1).div (cos_norm.comp t2) one_ne_zero).mul_const (r ^ 2)
    rw [div_one, one_mul] at q
    have m := q.mul l
    have lim2 : Tendsto (fun n => zc (g (ns (φ n))) (a (ns (φ n)) * r) / zc (g (ns (φ n))) (a (ns (φ n)))) atTop (𝓝 (r ^ 2 * K (ax1 r))) := by
      refine m.congr' ?_
      filter_upwards [(H.ev 1 1 one_pos), H.ev r 1 one_pos] with n h1 h2
      have a1 := ap (ns (φ n))
      have pi3 := Real.pi_gt_three
      have c1 := cos_lt_one a1 (by change a (ns (φ n)) * 1 ≤ 1 at h1; linarith)
      have c2 := cos_lt_one (mul_pos a1 r0) (by change a (ns (φ n)) * r ≤ 1 at h2; linarith)
      have g1 := (g_pos (hρ (ns (φ n))) (hL (ns (φ n))) (fin (ns (φ n))) (bd (ns (φ n))) (gl (ns (φ n))) (hg (ns (φ n))) a1 (by change a (ns (φ n)) * 1 ≤ 1 at h1; linarith)).ne'
      unfold zc
      simp only [Pi.div_apply, Function.comp]
      field_simp
    have := tendsto_nhds_unique lim2 c
    rw [hr, Real.sq_sqrt pos.le] at this
    rw [hr]
    field_simp; linarith
  rw [← e]
  exact mom_norm_seq (g := g) ap a0 nt (lim p p0)

end crit
end RealTime.Gap
