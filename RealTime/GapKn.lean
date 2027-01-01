import RealTime.GapMod
import RealTime.GapFour

/-!
# The rescaled Fourier transforms have convergent subsequences

`Kn S a p = Fh S (a p) / Fh S (a, 0, 0, 0)`.  For every sequence of two-point functions `S_n` and every `a_n → 0` there is a subsequence along which `Kn` converges at every
`p ≠ 0` (`Kn_sub`); the convergence is locally uniform (`LimK.joint`) and the limit is continuous away from zero.
-/

open Finset Filter Topology

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel

/-- The Fourier transform at momenta of size `a`, normalised at `(a, 0, 0, 0)`. -/
noncomputable def Kn (S : Z4 → ℝ) (a : ℝ) (p : Fin 4 → ℝ) : ℝ := Fh S (fun l => a * p l) / Fh S (ax1 a)

/-- The modulus of continuity of `Kn`. -/
noncomputable def Wm (d e : ℝ) : ℝ := 4 * (((1 + e / d) ^ 2 - 1) * (1 / d) ^ 2 + ((1 + e) ^ 2 - 1))

lemma Wm_lim (d : ℝ) : Tendsto (Wm d) (𝓝 0) (𝓝 0) := by
  have : Continuous (Wm d) := by unfold Wm; fun_prop
  have := this.tendsto 0
  simpa [Wm] using this

section one
variable {S : Z4 → ℝ} (h : Fld S) (s0 : 0 < S 0) {a : ℝ} (a0 : 0 < a)
include h s0 a0

lemma Fax_pos (a1 : a ≤ Real.pi) : 0 < Fh S (ax1 a) := by
  have := Th_pos h s0 a0 a1
  unfold Th at this
  exact pos_of_mul_pos_right this (by linarith [Real.cos_le_one a])

omit s0 in
lemma Fax_d {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (a1 : a ≤ Real.pi) : Fh S (ax1 (a * d)) ≤ (1 / d) ^ 2 * Fh S (ax1 a) := by
  have := Fh_ratio h (p := ax1 (a * d)) (q := ax1 a) 0 (by change 0 < a * d; positivity) (by change a * d ≤ a; nlinarith) a1 fun l hl => by fin_cases l; exacts [absurd rfl hl, rfl, rfl, rfl]
  change _ ≤ (a / (a * d)) ^ 2 * _ at this
  rwa [show a / (a * d) = 1 / d by field_simp] at this

lemma Kn_nonneg (a1 : a ≤ Real.pi) (p : Fin 4 → ℝ) : 0 ≤ Kn S a p := div_nonneg (Fh_nonneg h _) (Fax_pos h s0 a0 a1).le

lemma Kn_bd {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (a1 : a ≤ Real.pi) {p : Fin 4 → ℝ} (j : Fin 4) (dj : d ≤ |p j|) (hp : a * |p j| ≤ Real.pi) : Kn S a p ≤ (1 / d) ^ 2 := by
  unfold Kn
  rw [div_le_iff₀ (Fax_pos h s0 a0 a1)]
  have e : |a * p j| = a * |p j| := by rw [abs_mul, abs_of_pos a0]
  exact (Fh_ax h (p := fun l => a * p l) (d := a * d) j (by positivity) (by rw [e]; exact mul_le_mul_of_nonneg_left dj a0.le) (by rw [e]; exact hp)).trans (Fax_d h a0 d0 d1 a1)

lemma Kn_mod {d e : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (a1 : a ≤ 1) (e1 : e ≤ 1) {p q : Fin 4 → ℝ} (j : Fin 4) (dj : d + e ≤ |p j|) (pq : ∀ l, |p l - q l| ≤ e) (hp : ∀ l, a * |p l| ≤ 1) (hq : ∀ l, a * |q l| ≤ 1) :
    |Kn S a p - Kn S a q| ≤ Wm d e := by
  have pi3 := Real.pi_gt_three
  have e0 : 0 ≤ e := (abs_nonneg _).trans (pq 0)
  have F0 := Fax_pos h s0 a0 (by linarith)
  have am : ∀ x, |a * x| = a * |x| := fun x => by rw [abs_mul, abs_of_pos a0]
  have k := Fh_mod h (p := fun l => a * p l) (q := fun l => a * q l) (d := a * d) (η := 1) (e := a * e) j (by positivity) (by rw [am, ← mul_add]; exact mul_le_mul_of_nonneg_left dj a0.le)
    (fun l => by rw [← mul_sub, am]; exact mul_le_mul_of_nonneg_left (pq l) a0.le) one_pos (by nlinarith) (fun l => by rw [am]; linarith [hp l]) fun l => by rw [am]; linarith [hq l]
  unfold Kn
  rw [← sub_div, abs_div, abs_of_pos F0, div_le_iff₀ F0]
  refine k.trans ?_
  unfold md Wm
  rw [show a * e / (a * d) = e / d by field_simp, div_one, mul_assoc 4, add_mul]
  have b1 := mul_le_mul_of_nonneg_left (Fax_d h a0 d0 d1 (by linarith)) (sq1_nonneg d0 e0)
  have b2 : Fh S (ax1 1) ≤ Fh S (ax1 a) := Fh_ax h (p := ax1 1) 0 a0.le (by change a ≤ |1|; rw [abs_one]; exact a1) (by change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith)
  have b3 : (1 + a * e) ^ 2 - 1 ≤ (1 + e) ^ 2 - 1 := by
    have : a * e ≤ e := mul_le_of_le_one_left e0 a1
    have : 0 ≤ a * e := by positivity
    nlinarith
  have b4 : 0 ≤ (1 + e) ^ 2 - 1 := by nlinarith
  have b5 := mul_le_mul b3 b2 (Fh_nonneg h _) b4
  rw [mul_assoc]
  linarith

end one

lemma ne_coord {p : Fin 4 → ℝ} (p0 : p ≠ 0) : ∃ j, 0 < |p j| := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 p0
  exact ⟨j, abs_pos.2 hj⟩

/-- The data of a limit of the rescaled Fourier transforms. -/
structure LimK (S : ℕ → Z4 → ℝ) (a : ℕ → ℝ) (K : (Fin 4 → ℝ) → ℝ) : Prop where
  fld : ∀ n, Fld (S n)
  pos : ∀ n, 0 < S n 0
  apos : ∀ n, 0 < a n
  lim0 : Tendsto a atTop (𝓝 0)
  lim : ∀ p, p ≠ 0 → Tendsto (fun n => Kn (S n) (a n) p) atTop (𝓝 (K p))

section seq
variable {S : ℕ → Z4 → ℝ} {a : ℕ → ℝ} (FS : ∀ n, Fld (S n)) (s0 : ∀ n, 0 < S n 0) (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))

include a0 in
lemma ev_small (B c : ℝ) (c0 : 0 < c) : ∀ᶠ n in atTop, a n * B ≤ c := by
  have := a0.mul_const B
  rw [zero_mul] at this
  exact (this.eventually_lt_const c0).mono fun _ h => h.le

include FS s0 ap a0 in
/-- **Compactness.** -/
theorem Kn_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ K, LimK (fun n => S (φ n)) (fun n => a (φ n)) K := by
  have pi3 := Real.pi_gt_three
  set B : (Fin 4 → ℚ) → ℝ := fun q => ∑ j, (1 / min |(q j : ℝ)| 1) ^ 2 with hB
  have B0 : ∀ q, 0 ≤ B q := fun q => sum_nonneg fun _ _ => sq_nonneg _
  set G : ℕ → (Fin 4 → ℚ) → ℝ := fun n q => max 0 (min (Kn (S n) (a n) fun j => q j) (B q)) with hG
  have comp : IsCompact (Set.pi Set.univ fun q : Fin 4 → ℚ => Set.Icc 0 (B q)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, -, φ, mono, hφ⟩ := comp.tendsto_subseq (x := G) fun n q _ => ⟨le_max_left _ _, max_le (B0 q) (min_le_right _ _)⟩
  have ev1 : ∀ᶠ n in atTop, a n ≤ 1 := (ev_small a0 1 1 one_pos).mono fun n h => by linarith
  have rat : ∀ q : Fin 4 → ℚ, q ≠ 0 → Tendsto (fun n => Kn (S (φ n)) (a (φ n)) fun j => q j) atTop (𝓝 (g q)) := fun q q0 => by
    refine ((tendsto_pi_nhds.1 hφ) q).congr' ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.1 q0
    have hj : 0 < |(q j : ℝ)| := abs_pos.2 (by exact_mod_cast hj)
    filter_upwards [mono.tendsto_atTop.eventually ev1, mono.tendsto_atTop.eventually (ev_small a0 |(q j : ℝ)| 1 one_pos)] with n h1 h2
    have d := Kn_bd (FS (φ n)) (s0 _) (ap _) (d := min |(q j : ℝ)| 1) (lt_min hj one_pos) (min_le_right _ _) (by linarith) (p := fun j => q j) j (min_le_left _ _) (by linarith)
    have d2 : (1 / min |(q j : ℝ)| 1) ^ 2 ≤ B q := single_le_sum (f := fun j => (1 / min |(q j : ℝ)| 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    change max 0 (min _ _) = _
    rw [min_eq_left (d.trans d2), max_eq_right (Kn_nonneg (FS _) (s0 _) (ap _) (by linarith) _)]
  have cau : ∀ p : Fin 4 → ℝ, p ≠ 0 → ∃ y, Tendsto (fun n => Kn (S (φ n)) (a (φ n)) p) atTop (𝓝 y) := fun p p0 => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε ε0 => ?_)
    obtain ⟨j, hj⟩ := ne_coord p0
    set d := min (|p j| / 2) 1 with hd
    have d0 : 0 < d := lt_min (by positivity) one_pos
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((Wm_lim d).eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity))
    set e := min (r / 2) d with he
    have e0 : 0 < e := lt_min (by positivity) d0
    have We : Wm d e < ε / 4 := hr (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos e0]; linarith [min_le_left (r / 2) d])
    choose q hq using fun l => exists_rat_btwn (show p l - e < p l by linarith)
    have pq : ∀ l, |p l - q l| ≤ e := fun l => abs_le.2 ⟨by linarith [(hq l).2], by linarith [(hq l).1]⟩
    have e2 : d + e ≤ |p j| := by linarith [min_le_right (r / 2) d, min_le_left (|p j| / 2) 1]
    have q0 : q ≠ 0 := fun h => by
      have := pq j
      rw [h] at this; simp only [Pi.zero_apply, Rat.cast_zero, sub_zero] at this; linarith
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff'.1 (rat q q0).cauchySeq (ε / 4) (by positivity)
    have ev : ∀ᶠ n in atTop, a (φ n) ≤ 1 ∧ (∀ l, a (φ n) * |p l| ≤ 1) ∧ ∀ l, a (φ n) * |(q l : ℝ)| ≤ 1 :=
      (mono.tendsto_atTop.eventually ev1).and ((eventually_all.2 fun l => mono.tendsto_atTop.eventually (ev_small a0 |p l| 1 one_pos)).and
        (eventually_all.2 fun l => mono.tendsto_atTop.eventually (ev_small a0 |(q l : ℝ)| 1 one_pos)))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 ev
    have key : ∀ n ≥ N2, |Kn (S (φ n)) (a (φ n)) p - Kn (S (φ n)) (a (φ n)) fun j => q j| < ε / 4 := fun n hn =>
      (Kn_mod (FS _) (s0 _) (ap _) d0 (min_le_right _ _) (hN2 n hn).1 ((min_le_right _ _).trans (min_le_right _ _)) j e2 pq (hN2 n hn).2.1 (hN2 n hn).2.2).trans_lt We
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a1 := abs_lt.1 (key n ((le_max_right _ _).trans hn))
    have a2 := abs_lt.1 (key _ (le_max_right N1 N2))
    have b1 := abs_lt.1 (hN1 n ((le_max_left _ _).trans hn))
    have b2 := abs_lt.1 (hN1 _ (le_max_left N1 N2))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  choose K hK using cau
  exact ⟨φ, mono, fun p => if h : p = 0 then 0 else K p h, fun n => FS _, fun n => s0 _, fun n => ap _, a0.comp mono.tendsto_atTop, fun p p0 => by simpa only [p0, dite_false] using hK p p0⟩

end seq

section lim
variable {S : ℕ → Z4 → ℝ} {a : ℕ → ℝ} {K : (Fin 4 → ℝ) → ℝ} (L : LimK S a K)
include L

lemma LimK.ev (B c : ℝ) (c0 : 0 < c) : ∀ᶠ n in atTop, a n * B ≤ c := ev_small L.lim0 B c c0

lemma LimK.ev1 : ∀ᶠ n in atTop, a n ≤ 1 := (L.ev 1 1 one_pos).mono fun n h => by linarith

/-- The convergence is locally uniform. -/
theorem LimK.joint {p : Fin 4 → ℝ} (p0 : p ≠ 0) {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) {q : ι → Fin 4 → ℝ} (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => Kn (S (n i)) (a (n i)) (q i)) l (𝓝 (K p)) := by
  obtain ⟨j, hj⟩ := ne_coord p0
  set d := min (|p j| / 2) 1 with hd
  have d0 : 0 < d := lt_min (by positivity) one_pos
  have hd2 : d ≤ |p j| / 2 := min_le_left _ _
  have z : Tendsto (fun i => ‖p - q i‖) l (𝓝 0) := by
    have := (hq.const_sub p).norm
    rwa [sub_self, norm_zero] at this
  have w := (Wm_lim d).comp z
  refine ((L.lim p p0).comp hn).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ w)
  have big : ∀ᶠ i in l, ∀ k, a (n i) * (|p k| + 1) ≤ 1 := eventually_all.2 fun k => hn.eventually (L.ev _ 1 one_pos)
  filter_upwards [hn.eventually L.ev1, big, z.eventually_lt_const d0] with i h1 h2 h3
  have c : ∀ k, |p k - q i k| ≤ ‖p - q i‖ := fun k => norm_le_pi_norm (p - q i) k
  have d1 : d ≤ 1 := min_le_right _ _
  refine Kn_mod (L.fld _) (L.pos _) (L.apos _) d0 d1 h1 (by linarith) j (by linarith) c (fun k => ?_) fun k => ?_
  · have := L.apos (n i); nlinarith [h2 k]
  · have u := L.apos (n i)
    have v := abs_sub_abs_le_abs_sub (q i k) (p k)
    rw [abs_sub_comm] at v
    nlinarith [h2 k, c k]

lemma LimK.nonneg {p : Fin 4 → ℝ} (p0 : p ≠ 0) : 0 ≤ K p :=
  ge_of_tendsto (L.lim p p0) (L.ev1.mono fun n h => Kn_nonneg (L.fld n) (L.pos n) (L.apos n) (by linarith [Real.pi_gt_three]) p)

lemma LimK.bd {p : Fin 4 → ℝ} {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (j : Fin 4) (dj : d ≤ |p j|) : K p ≤ (1 / d) ^ 2 := by
  have p0 : p ≠ 0 := fun h => by rw [h] at dj; simp at dj; linarith
  refine le_of_tendsto (L.lim p p0) ?_
  filter_upwards [L.ev1, L.ev |p j| 1 one_pos] with n h1 h2
  have := Real.pi_gt_three
  exact Kn_bd (L.fld n) (L.pos n) (L.apos n) d0 d1 (by linarith) j dj (by linarith)

/-- **The limit is continuous away from zero.** -/
theorem LimK.cont : ContinuousOn K {p | p ≠ 0} := fun p p0 => by
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨j, hj⟩ := ne_coord p0
  set d := min (|p j| / 2) 1 with hd
  have d0 : 0 < d := lt_min (by positivity) one_pos
  have hd2 : d ≤ |p j| / 2 := min_le_left _ _
  have d1 : d ≤ 1 := min_le_right _ _
  have z : Tendsto (fun q => ‖p - q‖) (𝓝 p) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝 p)).const_sub p).norm
    simpa using this
  have w := (Wm_lim d).comp z
  refine tendsto_const_nhds.congr_dist (f₁ := fun _ => K p) (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ w)
  filter_upwards [z.eventually_lt_const d0] with q h3
  have c : ∀ k, |p k - q k| ≤ ‖p - q‖ := fun k => norm_le_pi_norm (p - q) k
  have q0 : q ≠ 0 := fun h => by have := c j; rw [h] at this h3; simp only [Pi.zero_apply, sub_zero] at this h3; linarith
  refine le_of_tendsto ((L.lim p p0).sub (L.lim q q0)).abs ?_
  have big : ∀ᶠ n in atTop, ∀ k, a n * |p k| ≤ 1 := eventually_all.2 fun k => L.ev _ 1 one_pos
  have big2 : ∀ᶠ n in atTop, ∀ k, a n * |q k| ≤ 1 := eventually_all.2 fun k => L.ev _ 1 one_pos
  filter_upwards [L.ev1, big, big2] with n h1 h2 h4
  exact Kn_mod (L.fld _) (L.pos _) (L.apos _) d0 d1 h1 (by linarith) j (by linarith) c h2 h4

omit L in
lemma Kn_one {S : Z4 → ℝ} (h : Fld S) (s0 : 0 < S 0) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ Real.pi) : Kn S a (ax1 1) = 1 := by
  have e : (fun l => a * ax1 1 l) = ax1 a := by ext l; fin_cases l <;> simp
  unfold Kn
  rw [e]; exact div_self (Fax_pos h s0 a0 a1).ne'

omit L in
lemma Kn_even {S : Z4 → ℝ} (h : Fld S) (a : ℝ) {p q : Fin 4 → ℝ} (hc : ∀ i, |p i| = |q i|) : Kn S a p = Kn S a q := by
  have : Fh S (fun l => a * p l) = Fh S (fun l => a * q l) := Fh_cos h _ _ fun i => by
    rw [← Real.cos_abs (a * q i), ← Real.cos_abs (a * p i), abs_mul, abs_mul, hc]
  unfold Kn; rw [this]

omit L in
lemma Kn_perm {S : Z4 → ℝ} (h : Fld S) (a : ℝ) (p : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : Kn S a (fun i => p (σ i)) = Kn S a p := by
  have := Fh_perm h σ fun i => a * p i
  unfold Kn; rw [this]

omit L in
lemma ax1_ne {r : ℝ} (r0 : r ≠ 0) : ax1 r ≠ 0 := fun h => r0 (by simpa using congrFun h 0)

lemma LimK.one : K (ax1 1) = 1 := by
  have e : ∀ᶠ n in atTop, Kn (S n) (a n) (ax1 1) = 1 := L.ev1.mono fun n h1 => Kn_one (L.fld n) (L.pos n) (L.apos n) (by linarith [Real.pi_gt_three])
  exact tendsto_nhds_unique (L.lim (ax1 1) (ax1_ne one_ne_zero)) (tendsto_const_nhds.congr' (e.mono fun n h => h.symm))

/-- Symmetries of the limit. -/
lemma LimK.even {p q : Fin 4 → ℝ} (p0 : p ≠ 0) (hc : ∀ i, |p i| = |q i|) : K p = K q := by
  have q0 : q ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := ne_coord p0
    rw [hc j, h] at hj; simp at hj
  exact tendsto_nhds_unique (L.lim p p0) ((L.lim q q0).congr fun n => (Kn_even (L.fld n) (a n) hc).symm)

lemma LimK.perm {p : Fin 4 → ℝ} (p0 : p ≠ 0) (σ : Equiv.Perm (Fin 4)) : K (fun i => p (σ i)) = K p := by
  have q0 : (fun i => p (σ i)) ≠ 0 := fun h => p0 (funext fun i => by simpa using congrFun h (σ.symm i))
  exact tendsto_nhds_unique (L.lim _ q0) ((L.lim p p0).congr fun n => (Kn_perm (L.fld n) (a n) p σ).symm)

end lim
end RealTime.Gap
