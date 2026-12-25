module

public import DSTriviality.RegionMass
public import DSTriviality.BridgeInfFinal
public import DSTriviality.StatementSphereExact

/-!
# The mass with the exact second moment on the infinite lattice

`law_near`: the law of the average does not change if the mass is moved by `o(√λ)`; the proof is monotonicity in the mass.
`light_exact`: for large `n` there is, near `M²_n`, a mass for which the second moment of the infinite lattice has the given value.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.QuarticLaw
open DSTriviality.Current (Z4 zb mem_zb nrm le_nrm)
open GS (nphi)

set_option maxHeartbeats 2000000

namespace FlatTriviality

/-- The expectation in the quartic law is continuous in the parameter. -/
lemma meanL_cont {f : ℝ → ℝ} (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) : Continuous fun κ => meanL κ f := by
  have I0 := I4_pos
  obtain ⟨C, c, hf⟩ := hf
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hf 0); simpa using this
  have gr : ∀ g : ℝ → ℝ, Continuous g → (∀ y, |g y| ≤ max C 1 * Real.exp (|c| * |y|)) → Continuous fun κ => ∫ y, g y * quartL κ y := fun g cg hg => by
    refine continuous_iff_continuousAt.2 fun κ => ?_
    have int : Integrable fun y => g y * quartL (κ - 1) y := by
      rw [quartL_q]
      refine q_int I0 _ cg (C := max C 1) (g := |c|) ⟨le_trans zero_le_one (le_max_right _ _), abs_nonneg _, fun y => (hg y).trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_right _ _)))⟩
      rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    refine continuousAt_of_dominated (bound := fun y => ‖g y * quartL (κ - 1) y‖) (.of_forall fun κ => by unfold quartL; fun_prop) ?_ int.norm (ae_of_all _ fun y => by unfold quartL; fun_prop)
    filter_upwards [lt_mem_nhds (by linarith : κ - 1 < κ)] with κ' h
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold quartL
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have := mul_le_mul_of_nonneg_right h.le (sq_nonneg y)
    linarith
  have k1 := gr f cf fun y => (hf y).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg y))) (Real.exp_pos _).le (le_trans zero_le_one (le_max_right _ _)))
  have k2 := gr (fun _ => 1) continuous_const fun y => by
    rw [abs_one]; exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by positivity))
  simp only [one_mul] at k2
  exact k1.div k2 fun κ => by rw [quartL_q]; exact (q_tot I0 _).ne'

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a)
include hl J0 a0

/-- The change of `cos` with the mass. -/
lemma site_mass_cos (V : Finset Z4) {A A' : ℝ} (A0 : 0 ≤ A) (hA : A ≤ A') {ρ σ : Site → ℝ} (h0 : ∀ x, |σ x| ≤ ρ x) :
    |gibbsK (phiSpin l b) (siteK J a (2 - A')) V (fun φ => Real.cos (Lf J a V σ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Real.cos (Lf J a V σ φ)| ≤
      gibbsK (phiSpin l b) (siteK J a (2 - A')) V (fun φ => Real.exp (Lf J a V ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Real.exp (Lf J a V ρ φ) := by
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0]
  have le : ∀ x y : V, (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) x y ≤ (JS J.toNNReal a V + Matrix.diagonal fun x : V => A' * ms a x.1) x y := fun x y => by
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    refine add_le_add le_rfl ?_
    split_ifs; exacts [mul_le_mul_of_nonneg_right hA (ms_pos a0 x.1).le, le_rfl]
  exact (trig_mono (b := bS (2 * b) J.toNNReal a V) (lin_sm hl J0 a0 V) (all_nn hl J0 a0 V A0) le (h := fun x : V => ms a x.1 * ρ x.1) (k := fun x : V => ms a x.1 * σ x.1) fun x => by
    rw [abs_mul, abs_of_pos (ms_pos a0 _)]; exact mul_le_mul_of_nonneg_left (h0 _) (ms_pos a0 _).le).1

end one

lemma exp_growth (r : ℝ) : ∃ C c : ℝ, ∀ y : ℝ, |Real.exp (r * y)| ≤ C * Real.exp (c * |y|) := ⟨1, |r|, fun y => by
  rw [abs_of_pos (Real.exp_pos _), one_mul, ← abs_mul]; exact Real.exp_le_exp.2 (le_abs_self _)⟩

/-- **The law of the average for masses at a distance `o(√λ)`.** -/
theorem law_near {l b J a : ℕ → ℝ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) {Λ : ℕ → Finset Site} (hv : ∀ᶠ n in atTop, 0 < volL (a n) (Λ n)) {M m : ℕ → ℝ} (le2 : ∀ θ : ℝ, ∀ᶠ n in atTop, M n + θ * √(lamL (l n) (J n)) ≤ 2) {κ : ℝ}
    (law : ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f)))
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - M n| ≤ ε * √(lamL (l n) (J n))) {f : ℝ → ℝ} (cf : Continuous f) (hf : ∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) :
    Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL κ f)) := by
  refine law_of_cos hl J0 a0 ?_ ⟨meanL (κ + -1) (fun y => y ^ 2) + 1, ?_⟩ (fun r => ?_) cf hf
  · filter_upwards [near 1 one_pos, le2 1, hv] with n h1 h2 h3
    exact ⟨by linarith [(abs_le.1 h1).2], h3⟩
  · filter_upwards [near 1 one_pos, le2 1, hv, (law (-1) (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)] with n h1 h2 h3 h4
    have k := (site_mass (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A := 2 - m n) (A' := 2 - (M n + -1 * √(lamL (l n) (J n)))) (by linarith [(abs_le.1 h1).2]) (by linarith [(abs_le.1 h1).1]) (ρ := fun _ => √√(lamL (l n) (J n)) / volL (a n) (Λ n)) fun _ => by positivity).1
    simp only [avgL_1, sub_sub_cancel] at k
    exact k.trans h4
  · refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    -- two masses on both sides
    have c1 := (meanL_cont (f := fun y => Real.exp (|r| * y)) (by fun_prop) (exp_growth _)).tendsto κ
    have c2 := (meanL_cont (f := fun y => Real.cos (r * y)) (by fun_prop) ⟨1, 0, fun y => by simpa using Real.abs_cos_le_one _⟩).tendsto κ
    obtain ⟨d1, d10, D1⟩ := Metric.tendsto_nhds_nhds.1 c1 (ε / 8) (by positivity)
    obtain ⟨d2, d20, D2⟩ := Metric.tendsto_nhds_nhds.1 c2 (ε / 8) (by positivity)
    set δ := min d1 d2 / 2 with hδ
    have δ0 : 0 < δ := by positivity
    have δ1 : δ < d1 := lt_of_lt_of_le (half_lt_self (lt_min d10 d20)) (min_le_left _ _)
    have δ2 : δ < d2 := lt_of_lt_of_le (half_lt_self (lt_min d10 d20)) (min_le_right _ _)
    have p1 := D1 (x := κ + δ) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos δ0]; exact δ1)
    have p2 := D1 (x := κ + -δ) (by rw [Real.dist_eq, add_sub_cancel_left, abs_neg, abs_of_pos δ0]; exact δ1)
    have p3 := D2 (x := κ + δ) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos δ0]; exact δ2)
    have e8 : 0 < ε / 8 := by positivity
    filter_upwards [near δ δ0, le2 δ, hv, Metric.tendsto_nhds.1 (law δ (fun y => Real.exp (|r| * y)) (by fun_prop) (exp_growth _)) _ e8,
      Metric.tendsto_nhds.1 (law (-δ) (fun y => Real.exp (|r| * y)) (by fun_prop) (exp_growth _)) _ e8, Metric.tendsto_nhds.1 (law δ (fun y => Real.cos (r * y)) (by fun_prop) ⟨1, 0, fun y => by simpa using Real.abs_cos_le_one _⟩) _ e8] with n h1 h2 h3 h4 h5 h6
    have hr : ∀ x : Site, |(fun _ : Site => r * (√√(lamL (l n) (J n)) / volL (a n) (Λ n))) x| ≤ (fun _ : Site => |r| * (√√(lamL (l n) (J n)) / volL (a n) (Λ n))) x := fun x => by
      dsimp only; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √√(lamL (l n) (J n)) / volL (a n) (Λ n))]
    have k1 := site_mass_cos (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A := 2 - (M n + δ * √(lamL (l n) (J n)))) (A' := 2 - m n) (by linarith) (by linarith [(abs_le.1 h1).2]) hr
    have k2 := (site_mass (b := b n) (hl n) (J0 n) (a0 n) (Λ n) (A := 2 - m n) (A' := 2 - (M n + -δ * √(lamL (l n) (J n)))) (by linarith [(abs_le.1 h1).2]) (by linarith [(abs_le.1 h1).1]) (ρ := fun _ => |r| * (√√(lamL (l n) (J n)) / volL (a n) (Λ n))) fun _ => by positivity).2
    simp only [avgL_c, sub_sub_cancel] at k1 k2
    rw [Real.dist_eq, abs_lt] at h4 h5 h6 p1 p2 p3
    have k3 := abs_le.1 k1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, k3.1, k3.2]

/-- The volumes converge to a positive number. -/
lemma vol_lim {a : ℝ} (a0 : 0 < a) (bd : ∃ C, ∀ V : Finset Site, volL a V ≤ C) : ∃ v : ℝ, 0 < v ∧ Tendsto (volL a) atTop (𝓝 v) ∧ ∀ V, volL a V ≤ v := by
  obtain ⟨C, hC⟩ := bd
  have ve : ∀ V, volL a V = ∑ x ∈ V, ms a x := fun V => by unfold volL; simp only [ms_cf]
  have mono : Monotone (volL a) := fun U V h => by
    rw [ve, ve]; exact Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => (ms_pos a0 x).le
  have bdd : BddAbove (Set.range (volL a)) := ⟨C, by rintro _ ⟨V, rfl⟩; exact hC V⟩
  have up := fun V => le_ciSup bdd V
  refine ⟨_, lt_of_lt_of_le ?_ (up {0}), tendsto_atTop_ciSup mono bdd, up⟩
  rw [ve, Finset.sum_singleton]; exact ms_pos a0 0

lemma sqL_SV (l b J a A : ℝ) (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (V : Finset Site) : sqL l b J a (2 - A) V = √(lamL l J) / volL a V ^ 2 * SV l b J a A V := by
  unfold sqL SV
  have e : ∀ φ, avgL l J a V φ ^ 2 = √(lamL l J) / volL a V ^ 2 * Lf J a V (fun _ => 1) φ ^ 2 := fun φ => by
    rw [avgL_Lf, mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  simp only [e]
  rw [to_all hl J0 a0, to_all hl J0 a0, avg_smul']

/-- **The masses with the exact second moment on the infinite lattice**, near given masses `M`, for which the second moments are known in all large regions. -/
theorem exact_core {l b J a M : ℕ → ℝ} {N : ℕ → ℕ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (le2 : ∀ θ : ℝ, ∀ᶠ n in atTop, M n + θ * √(lamL (l n) (J n)) ≤ 2)
    (lip : ∀ᶠ n in atTop, ∃ R A₂ : ℝ, 0 ≤ R ∧ 2 - (M n + -1 * √(lamL (l n) (J n))) ≤ A₂ ∧ ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ →
      1 / (1 + SV (l n) (b n) (J n) (a n) A V) - R * (A' - A) ≤ 1 / (1 + SV (l n) (b n) (J n) (a n) A' V)) {κ : ℝ}
    (sm : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) Λ (fun φ => avgL (l n) (J n) (a n) Λ φ ^ 2) - meanL (κ + θ) fun y => y ^ 2| < ε) :
    ∃ m : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (sqL (l n) (b n) (J n) (a n) (m n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - M n| ≤ ε * √(lamL (l n) (J n)) := by
  have I0 := I4_pos
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (lam_pos (hl n) (J0 n))
  obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
  set ς := meanL κ fun y => y ^ 2 with hς
  have ς0 : 0 < ς := by rw [hς, meanL_eq]; exact qav_pos I0 _
  have anti : ∀ {x y : ℝ}, x < y → meanL y (fun y => y ^ 2) < meanL x fun y => y ^ 2 := fun {x y} h => by
    rw [meanL_eq, meanL_eq]; exact qav_anti I0 (mul_lt_mul_of_pos_right h I0)
  have side : ∀ ε : ℝ, 0 < ε → ∃ z w : ℝ, z < ς ∧ ς < w ∧ ∀ᶠ n in atTop, ∀ V : Finset Site, cube (N n) ⊆ V → sqL (l n) (b n) (J n) (a n) (M n + ε * √(lamL (l n) (J n))) V ≤ z ∧ w ≤ sqL (l n) (b n) (J n) (a n) (M n + -ε * √(lamL (l n) (J n))) V := fun ε ε0 => by
    obtain ⟨z, z1, z2⟩ := exists_between (anti (by linarith : κ < κ + ε))
    obtain ⟨w, w1, w2⟩ := exists_between (anti (by linarith : κ + -ε < κ))
    refine ⟨z, w, z2, w1, ?_⟩
    filter_upwards [sm ε (z - meanL (κ + ε) fun y => y ^ 2) (by linarith), sm (-ε) ((meanL (κ + -ε) fun y => y ^ 2) - w) (by linarith)] with n h1 h2 V hV
    have k1 := (abs_lt.1 (h1 V hV)).2; have k2 := (abs_lt.1 (h2 V hV)).1
    unfold sqL
    exact ⟨by linarith, by linarith⟩
  -- the exact masses
  have ex : ∀ᶠ n in atTop, ∃ m : ℝ, |m - M n| ≤ 1 * √(lamL (l n) (J n)) ∧ Tendsto (sqL (l n) (b n) (J n) (a n) m) atTop (𝓝 ς) := by
    obtain ⟨z, w, z1, w1, ev⟩ := side 1 one_pos
    filter_upwards [ev, lip, lim.eventually_le_const a20, le2 1] with n h1 ⟨R, A₂, R0, h5, lip⟩ h3 h4
    have hn := hl n; have Jn := J0 n; have an := a0 n; have rn := r0 n
    obtain ⟨v, v0, vt, vle⟩ := vol_lim an ⟨I4 + 1, fun V => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact (hv (a n) an h3 V).1⟩
    have vp : ∀ V : Finset Site, V.Nonempty → 0 < volL (a n) V := fun V hV => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact Finset.sum_pos (fun x _ => ms_pos an x) hV
    have cn : (cube (N n)).Nonempty := ⟨0, by unfold cube; rw [Fintype.mem_piFinset]; intro i; simp⟩
    set X := ς * v ^ 2 / √(lamL (l n) (J n)) with hX
    have SVe : ∀ A V, V.Nonempty → SV (l n) (b n) (J n) (a n) A V = sqL (l n) (b n) (J n) (a n) (2 - A) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := fun A V hV => by
      have := vp V hV
      rw [sqL_SV _ _ _ _ _ hn Jn an]; field_simp
    have b1 : ∀ V, SV (l n) (b n) (J n) (a n) (2 - (M n + 1 * √(lamL (l n) (J n)))) V ≤ X := fun V => by
      refine (SV_sub hn Jn an (by linarith) (Finset.subset_union_left : V ⊆ V ∪ cube (N n))).trans ?_
      have ne : (V ∪ cube (N n)).Nonempty := cn.mono Finset.subset_union_right
      rw [SVe _ _ ne, sub_sub_cancel, hX]
      refine div_le_div_of_nonneg_right (mul_le_mul ((h1 _ Finset.subset_union_right).1.trans z1.le) (pow_le_pow_left₀ (vp _ ne).le (vle _) 2) (sq_nonneg _) ς0.le) rn.le
    have b2 : ∃ V, X ≤ SV (l n) (b n) (J n) (a n) (2 - (M n + -1 * √(lamL (l n) (J n)))) V := by
      have t := (vt.pow 2).const_mul w
      obtain ⟨V, k1, k2⟩ := ((t.eventually_const_le (mul_lt_mul_of_pos_right w1 (pow_pos v0 2))).and (eventually_ge_atTop (cube (N n)))).exists
      refine ⟨V, ?_⟩
      rw [SVe _ _ (cn.mono k2), sub_sub_cancel, hX]
      exact div_le_div_of_nonneg_right (k1.trans (mul_le_mul_of_nonneg_right (h1 V k2).2 (sq_nonneg _))) rn.le
    obtain ⟨A, A1, A2, lim⟩ := exact_mass hn Jn an R0 lip (by linarith) (by linarith) (by linarith) (by positivity) b1 b2
    refine ⟨2 - A, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    have t := ((tendsto_const_nhds (x := √(lamL (l n) (J n)))).div (vt.pow 2) (pow_pos v0 2).ne').mul lim
    have e : √(lamL (l n) (J n)) / v ^ 2 * X = ς := by rw [hX]; field_simp
    rw [e] at t
    exact t.congr fun V => (sqL_SV _ _ _ _ _ hn Jn an V).symm
  obtain ⟨m, hm⟩ := ex.choice
  -- they are close to the ones for the cubes
  have near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - M n| ≤ ε * √(lamL (l n) (J n)) := fun ε ε0 => by
    obtain ⟨z, w, z1, w1, ev⟩ := side ε ε0
    filter_upwards [ev, hm, le2 ε, le2 1] with n h1 ⟨h2, h3⟩ h4 h5
    have hn := hl n; have Jn := J0 n; have an := a0 n
    have mono : ∀ {x y : ℝ} (V : Finset Site), x ≤ y → y ≤ 2 → sqL (l n) (b n) (J n) (a n) y V ≤ sqL (l n) (b n) (J n) (a n) x V := fun {x y} V h h' => by
      have k := SV_mass (b := b n) hn Jn an (A := 2 - y) (A' := 2 - x) (by linarith) (by linarith) V
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - y) hn Jn an V
      have k2 := sqL_SV (l n) (b n) (J n) (a n) (2 - x) hn Jn an V
      rw [sub_sub_cancel] at k1 k2
      rw [k1, k2]; exact mul_le_mul_of_nonneg_left k (by positivity)
    rw [abs_le]
    constructor
    · by_contra hc
      refine absurd w1 (not_lt.2 (ge_of_tendsto h3 ?_))
      filter_upwards [eventually_ge_atTop (cube (N n))] with V hV
      exact (h1 V hV).2.trans (mono V (by linarith [not_le.1 hc]) (by have := r0 n; have := mul_pos ε0 this; linarith))
    · by_contra hc
      refine absurd z1 (not_lt.2 (le_of_tendsto h3 ?_))
      filter_upwards [eventually_ge_atTop (cube (N n))] with V hV
      exact (mono V (by linarith [not_le.1 hc]) (by linarith [(abs_le.1 h2).2])).trans (h1 V hV).1
  exact ⟨m, hm.mono fun n h => h.2, near⟩

/-- Masses that differ by `o(√λ)` from `M`: they tend to zero too, and give the same laws in the cubes. -/
theorem near_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s1 : SeqLight l b J a N fun n => cube (N n)) (rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0)) {M m : ℕ → ℝ} (Mt : Tendsto M atTop (𝓝 0)) {κ : ℝ}
    (law : ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M n + θ * √(lamL (l n) (J n)))) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL (κ + θ) f)))
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - M n| ≤ ε * √(lamL (l n) (J n))) :
    Tendsto m atTop (𝓝 0) ∧ ∀ θ : ℝ, Tendsto (fun n => m n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL (κ + θ) f)) := by
  have I0 := I4_pos
  have hl := s1.quartic
  have a0 := s1.pos
  have J0 : ∀ n, 0 < J n := fun n => (s1.crit n).1.1
  have mt : ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using Mt.add (rt.const_mul θ)
  have m0 : Tendsto m atTop (𝓝 0) := by
    have h : Tendsto (fun n => m n - M n) atTop (𝓝 0) := squeeze_zero_norm' (a := fun n => 1 * √(lamL (l n) (J n))) ((near 1 one_pos).mono fun n h => by rw [Real.norm_eq_abs]; exact h) (by simpa using rt)
    simpa using h.add Mt
  refine ⟨m0, fun θ => ?_⟩
  exact ⟨by simpa using m0.add (rt.const_mul θ), fun f cf hf =>
    law_near hl J0 a0 ((vol_ok s1).mono fun n h => by linarith [(h _ (Finset.Subset.refl _)).1]) (fun θ' => by have := (mt θ).add (rt.const_mul θ'); rw [mul_zero, add_zero] at this; exact this.eventually_le_const two_pos) (fun θ' f cf hf => by
      have := law (θ + θ') f cf hf
      rw [← add_assoc] at this
      refine this.congr fun n => ?_
      rw [add_mul, ← add_assoc]) (fun ε ε0 => (near ε ε0).mono fun n h => by rwa [add_sub_add_right_eq_sub]) cf hf⟩

/-- **The masses with the exact second moment on the infinite lattice** for `λ log^{3/2} → 0`, and the law of the average in the cubes. -/
theorem exact_seq {l b J a : ℕ → ℝ} (s : SeqInf l b J a) {N : ℕ → ℕ} {u : ℕ → Site → ℝ} (s1 : SeqLight l b J a N fun n => cube (N n))
    (core : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → InfLaw l b J a N u m κ) (κ : ℝ) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 0) ∧ (∀ᶠ n in atTop, Tendsto (sqL (l n) (b n) (J n) (a n) (m n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧
      ∀ θ : ℝ, Tendsto (fun n => m n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n + θ * √(lamL (l n) (J n)))) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL (κ + θ) f)) := by
  have I0 := I4_pos
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (L0 n)
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp (inf_lam s).1; rw [Real.sqrt_zero] at h; exact h
  obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 κ
  have mt : ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using Mt.add (rt.const_mul θ)
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨R, a₁, R0, a10, lip⟩ := mass_lip I
  -- second moments for masses on both sides
  have sm := fun θ : ℝ => (core (κ + θ) _ (mt θ) (law θ)).avg (fun y => y ^ 2) (by fun_prop) sq_growth
  obtain ⟨m, ex, near⟩ := exact_core (b := b) (N := N) hl J0 a0 s.lim (fun θ => (mt θ).eventually_le_const two_pos) (by
    filter_upwards [s.lim.eventually_le_const a10, (mt (-1)).eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n h1 h2
    exact ⟨R, 3, R0, by linarith, fun V A0 h h3 => lip V (hl n) (s.crit n) (a0 n) h1 A0 h h3⟩) sm
  obtain ⟨m0, h⟩ := near_seq s1 rt Mt law near
  exact ⟨m, m0, ex, h⟩

/-- **Light fields in the infinite lattice, with the exact second moment.** -/
theorem light_exact : LightExact := by
  intro l b J a s
  obtain ⟨N, u, τ, low, s1, -, core⟩ := inf_core s
  refine ⟨N, u, τ, low, fun κ => ?_⟩
  obtain ⟨m, m0, ex, h⟩ := exact_seq s s1 core κ
  refine ⟨m, m0, ex, fun θ => ?_⟩
  have H := core (κ + θ) _ (h θ).1 (h θ).2
  exact ⟨H.avg, H.modes⟩

end FlatTriviality
