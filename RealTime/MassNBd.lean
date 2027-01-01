import RealTime.MassNTwo
import RealTime.MassFlat
/-!
# Masses above the conformal one, part T4: the response, and all limits for bounded `t` of either sign

`two_pt`: bounds of the two-point function for `|t| ≤ T₀`.  `bma`: the statement `BoundedMassAt` from four limits (`AtInputs`).
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

section
variable {l b a t : ℝ} {σ μ : ProbabilityMeasure (Site → ℝ)}

lemma w_Om (a : ℝ) (x : Z4) : bxS_w a x = a ^ 3 * Spin.Om a x ^ 3 := by unfold bxS_w; rw [cf_Om]

lemma c2_zero (hl : 0 < l) (hμ : bx_IsSt l b a 0 μ) (x y : Z4) : Small.c2 μ x y = GJ (GS.nphi (l / 4) (2 * b)) 1 (x - y) := by
  rw [c2_phG hl le_rfl hμ, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, Phi4.phG_zero, Flat.phG_toReal (by positivity)]

lemma gV_le_c2 (hl : 0 < l) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (V : Finset Z4) (x y : Z4) : Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) V x y ≤ Small.c2 σ x y := by
  rw [c2_phG hl t0 hσ]
  have d0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have hl4 : 0 < l / 4 := by positivity
  refine (ENNReal.ofReal_le_iff_le_toReal (Phi4.phG_top (l := l / 4) (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl4 d0 x y)).1 ?_
  exact le_iSup (fun V => ENNReal.ofReal (Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) V x y)) V

lemma c2_nn (hl : 0 < l) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (x y : Z4) : 0 ≤ Small.c2 σ x y := by rw [c2_phG hl t0 hσ]; exact ENNReal.toReal_nonneg

/-- **The response for `t ≥ 0`.** -/
theorem row_pos : ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ ∀ (l b a t : ℝ) (σ : ProbabilityMeasure (Site → ℝ)), 0 < l → Critical (phiSpin (l / 4) b) 1 → 0 < a → a ≤ a₀ → a ≤ 1 → 0 ≤ t → bx_IsSt l b a t σ →
    ∀ x (s : Finset Z4), a ^ 2 * ∑ y ∈ s, Small.c2 σ x y * Spin.Om a y ^ 3 ≤ C * max 1 t ^ 3 * (1 + (bx_latSys a σ).S) * Spin.Om a x := by
  obtain ⟨C, a₀, C0, a00, dec⟩ := bxS_dec
  refine ⟨C, a₀, C0, a00, fun l b a t σ hl hb a0 ha a1 t0 hσ x s => ?_⟩
  have hl4 : 0 < l / 4 := by positivity
  have w0 := fun y => bxS_w_nn a0 y
  have L := fun y => (Small.c2_pos hl4 t0 hσ x y).2
  refine le_of_tendsto ((tendsto_finsetSum s fun y _ => (L y).mul_const (Spin.Om a y ^ 3)).const_mul (a ^ 2)) ?_
  have top : Tendsto zb atTop atTop := tendsto_atTop_finset_of_monotone (fun m n h x hx => mem_zb.2 ((mem_zb.1 hx).trans h)) fun x => ⟨nrm x, mem_zb.2 le_rfl⟩
  filter_upwards [top.eventually (eventually_ge_atTop s), eventually_ge_atTop (nrm x)] with k sk xk
  have g0 : ∀ x y, 0 ≤ Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y := fun x y =>
    Spin.gV_nonneg (GS.nphi_law hl4) (GS.cp_nonneg (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩)) _ _ _
  have d := dec l b a t (zb k) (fun _ => 0) hl hb a0 ha t0 (fun _ => le_rfl) ⟨x, mem_zb.2 xk⟩
  simp only [add_zero] at d
  have m : ∀ x : zb k, mf (fun _ => l) (fun _ : zb k => 2 * b) (bx_KL a t (zb k)) (fun x : zb k => bxS_w a x) x = ∑ y ∈ zb k, Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * bxS_w a y := fun x => by
    rw [← Finset.sum_coe_sort (zb k) fun y : Z4 => Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * bxS_w a y]
    unfold mf
    exact Finset.sum_congr rfl fun y _ => by rw [bxS_gV hl]
  have SV : avg (fun _ => l) (fun _ : zb k => 2 * b) (bx_KL a t (zb k)) (fun φ => lin (fun x : zb k => bxS_w a x) φ ^ 2) ≤ (bx_latSys a σ).S := by
    refine le_trans ?_ (c2s_le hl a0 a1 t0 hσ k)
    rw [bxS_sq fun _ => hl]
    simp only [m]
    rw [Finset.sum_coe_sort (zb k) fun x : Z4 => bxS_w a x * ∑ y ∈ zb k, Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * bxS_w a y]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (gV_le_c2 hl t0 hσ (zb k) x y) (mul_nonneg (w0 x) (w0 y))
    linarith
  rw [m] at d
  have d2 : ∑ y ∈ s, Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * bxS_w a y ≤ a * (C * max 1 t ^ 3 * (1 + (bx_latSys a σ).S) * cf a x) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sk fun y _ _ => mul_nonneg (g0 _ _) (w0 y)).trans (d.trans ?_)
    have := bx_cf_pos a x
    have : 0 ≤ C * max 1 t ^ 3 := by have := le_max_left 1 t; positivity
    gcongr
  have e : ∑ y ∈ s, Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * bxS_w a y = a * (a ^ 2 * ∑ y ∈ s, Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb k) x y * Spin.Om a y ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [w_Om]; ring
  rw [e, cf_Om] at d2
  exact le_of_mul_le_mul_left d2 a0

/-- **Bounds of the two-point function for bounded `t` of either sign.** -/
theorem two_pt : ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ ∀ (l b a t T₀ Λ : ℝ) (σ μ : ProbabilityMeasure (Site → ℝ)), 0 < l → Critical (phiSpin (l / 4) b) 1 → 0 < a → a ≤ a₀ → a ≤ 1 → t ≤ T₀ → bx_IsSt l b a t σ →
    bx_IsSt l b a 0 μ → (0 ≤ t → (bx_latSys a σ).S ≤ Λ) → (bx_latSys a μ).S ≤ Λ → Small.TwoPt (l / 4) (2 * b) (C * max 1 T₀ ^ 3 * (1 + Λ)) Λ a σ := by
  obtain ⟨C, a₀, C0, a00, row⟩ := row_pos
  refine ⟨C, a₀, C0, a00, fun l b a t T₀ Λ σ μ hl hb a0 ha a1 tT hσ hμ hS hSμ => ?_⟩
  have hl4 : 0 < l / 4 := by positivity
  have o3 : ∀ x : Z4, 0 ≤ Spin.Om a x ^ 3 := fun x => pow_nonneg (Spin.Om_pos a x).le 3
  have M1 := le_max_left 1 T₀
  have pull : ∀ (D : Z4 → Z4 → ℝ) N, a ^ 6 * ∑ x ∈ zb N, ∑ y ∈ zb N, Spin.Om a x ^ 3 * Spin.Om a y ^ 3 * D x y = ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_w a x * bxS_w a y * D x y := fun D N => by
    simp only [Finset.mul_sum, w_Om]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have bdμ : ∀ x y, Small.c2 μ x y ≤ (GS.MB (l / 4) (2 * b) 1 (0, (0 : ℝ)) a) := fun x y => by
    rw [c2_phG hl le_rfl hμ]
    have d0 : (0 : ℝ × ℝ) ≤ (0, (0 : ℝ)) := ⟨le_rfl, le_rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans (GS.MB_pos hl4 d0)) (Phi4.phG_le hl4 d0 x y)
  rcases le_total 0 t with t0 | t0
  · have d0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
    have S0 := hS t0
    refine ⟨fun x y => (Small.c2_pos hl4 t0 hσ x y).1, c2_nn hl t0 hσ, ⟨GS.MB (l / 4) (2 * b) 1 (0, t) a, fun x y => ?_⟩, fun x s => ?_, fun N => ?_⟩
    · rw [c2_phG hl t0 hσ]
      exact ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans (GS.MB_pos hl4 d0)) (Phi4.phG_le hl4 d0 x y)
    · refine (row l b a t σ hl hb a0 ha a1 t0 hσ x s).trans (mul_le_mul_of_nonneg_right ?_ (Spin.Om_pos a x).le)
      have : 0 ≤ (bx_latSys a σ).S := integral_nonneg fun _ => sq_nonneg _
      have : max 1 t ≤ max 1 T₀ := max_le_max le_rfl tT
      have := le_max_left 1 t
      gcongr
    · rw [pull]
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_).trans ((c2s_le hl a0 a1 t0 hσ N).trans S0)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y))
      rw [← c2_zero hl hμ]
      have h1 : Small.c2 μ x y ≤ Small.c2 σ x y := by rw [c2_phG hl le_rfl hμ, c2_phG hl t0 hσ]; exact bxS_phG_mono hl le_rfl t0 x y
      rw [abs_of_nonneg (by linarith)]; linarith [c2_nn hl le_rfl hμ x y]
  · have up := c2_up hl t0 hσ hμ
    obtain ⟨_, _, L⟩ := Small.c2_neg hl4 t0 hσ
    refine ⟨fun x y => (L x y).1, fun x y => (up x y).1, ⟨_, fun x y => (up x y).2.trans (bdμ x y)⟩, fun x s => ?_, fun N => ?_⟩
    · refine le_trans ?_ ((row l b a 0 μ hl hb a0 ha a1 le_rfl hμ x s).trans (mul_le_mul_of_nonneg_right ?_ (Spin.Om_pos a x).le))
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (up x y).2 (o3 y)) (sq_nonneg a)
      · have : 0 ≤ (bx_latSys a μ).S := integral_nonneg fun _ => sq_nonneg _
        have : max (1 : ℝ) 0 ≤ max 1 T₀ := max_le M1 (zero_le_one.trans M1)
        gcongr
    · rw [pull]
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_).trans ((c2s_le hl a0 a1 le_rfl hμ N).trans hSμ)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y))
      rw [← c2_zero hl hμ, abs_sub_comm, abs_of_nonneg (by linarith [(up x y).2])]; linarith [(up x y).1]
end

/-- The limits that come from the flow. -/
structure AtInputs (l b r : ℝ) (T : bx_Fam) : Prop where
  neg : TorNeg T l b (r * bx_vv / 2)
  zero : LatZero l b (r * bx_vv / 2)
  pos : ∀ T₀ : ℝ, ∃ Λ : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t σ, 0 ≤ t → t ≤ T₀ → bx_IsSt l b a t σ → (bx_latSys a σ).S ≤ Λ
  chf : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∃ T₀, ∀ n, t n ≤ T₀) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → ∀ h : C(S4, ℝ),
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * greenCov h h) / 2) : ℂ))

section
variable {l b r : ℝ} {T : bx_Fam} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (I : AtInputs l b r T)
include hl hb r0 I

omit hb r0 in
/-- The unit: the second moment of the critical state. -/
lemma unit0 {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin (l / 4) b) 1 μ) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (bx_latSys (a n) μ).S) atTop (𝓝 (r * bx_vv / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε e0
  filter_upwards [(ev_of a0 ha).eventually (I.zero (ε / 2) (by positivity))] with n h
  rw [Real.dist_eq]
  exact (h μ (state0 hl hμ _)).trans_lt (by linarith)

/-- **The variances at `t = 0`.** -/
theorem var_zero {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin (l / 4) b) 1 μ) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, (bx_latSys (a n) μ).fld h φ ^ 2 ∂(μ : Measure (Site → ℝ))) atTop (𝓝 (r * greenCov h h)) := by
  have v := bx_vv_pos
  have U := unit0 hl I hμ a0 ha
  refine tendsto_of_subseq_tendsto fun ns hn => ?_
  have hn' := ha.comp hn
  set X := fun k => ∫ φ, (bx_latSys (a (ns k)) μ).fld h φ ^ 2 ∂(μ : Measure (Site → ℝ)) with hX
  have bd : ∃ᶠ k in atTop, X k ∈ Set.Icc 0 (‖h‖ ^ 2 * (r * bx_vv / 2 + 1)) := by
    refine Eventually.frequently ?_
    filter_upwards [hn'.eventually (ge_mem_nhds one_pos), (U.comp hn).eventually (gt_mem_nhds (lt_add_one _))] with k h1 h2
    exact ⟨integral_nonneg fun _ => sq_nonneg _, (l2_le hl (a0 _) h1 le_rfl (state0 hl hμ _) h).trans (mul_le_mul_of_nonneg_left (le_of_lt h2) (sq_nonneg _))⟩
  obtain ⟨w, -, ms, hm, lw⟩ := isCompact_Icc.tendsto_subseq' bd
  refine ⟨ms, ?_⟩
  have hnm := hn.comp hm.tendsto_atTop
  have g1 := gaussN hl hb (σ := fun _ => μ) (fun n => a0 (ns (ms n))) (ha.comp hnm) (t := fun _ => 0) (fun _ => le_rfl) (fun n => state0 hl hμ _) hμ (by positivity) (U.comp hnm) h lw
  have g2 := I.chf (fun n => a (ns (ms n))) (fun _ => 0) (fun _ => μ) (fun n => a0 _) (ha.comp hnm) (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩ (fun n => state0 hl hμ _) h
  have e := tendsto_nhds_unique g1 g2
  have e' : Real.exp (-w / 2) = Real.exp (-(r * greenCov h h) / 2) := by exact_mod_cast e
  have : w = r * greenCov h h := by linarith [Real.exp_injective e']
  rw [← this]; exact lw

include hl4 in
/-- **The limits for `t ≤ 0`.** -/
theorem chf_neg {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) {T₀ : ℝ} (tT : ∀ n, -T₀ ≤ t n)
    (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * greenCov h h) / 2) : ℂ)) := by
  have v := bx_vv_pos
  have hl4' : 0 < l / 4 := by positivity
  obtain ⟨⟨μ, hμ⟩, -⟩ := (heavy_phi_site hl4' b).1.2.2.1 1 1 2 hb le_rfl
  have U := unit0 hl I hμ a0 ha
  refine gaussN hl hb a0 ha t0 hσ hμ (by positivity) U h ?_
  refine Small.lim_of_near (M := ‖h‖) (var_zero hl hb r0 I hμ a0 ha h) fun ε e0 => ?_
  filter_upwards [(ev_of a0 ha).eventually (near_neg hl hl4 hb G hu hq (by positivity) I.neg I.zero T₀ e0), ha.eventually (ge_mem_nhds one_pos)] with n h1 a1
  exact var_near hl (a0 n) a1 (t0 n) (hσ n) (state0 hl hμ _) (h1 _ _ _ (tT n) (t0 n) (hσ n) (state0 hl hμ _)) h

include hl4 in
/-- **All limits for bounded bare masses of either sign, at the critical site mass.** -/
theorem bma {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) : BoundedMassAt l b r where
  Z_pos := r0
  exist := by
    have hl4' : 0 < l / 4 := by positivity
    have E := (heavy_phi_site hl4' b).1.2.2.1
    refine ⟨(E 1 1 2 hb le_rfl).1, fun a t => ?_⟩
    rcases le_total 0 t with t0 | t0
    · obtain ⟨σ, hσ⟩ := Phi4.exists_state (l := l / 4) (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl4' ⟨le_rfl, t0⟩
      exact ⟨σ, (phi_stateK hl4' fun x y => by simpa using siteK_cp 1 t a x y).2 hσ⟩
    · exact (E 1 a (2 - t) hb (by linarith)).2
  flat a a0 ha μ hμ f := by
    obtain ⟨h, H⟩ := lift_test f
    have := I.chf a (fun _ => 0) μ a0 ha (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩ (fun n => state0 hl (hμ n) _) h
    rw [lift_cov H] at this
    simp only [lift_field H] at this
    exact this
  resp T₀ := by
    have hl4' : 0 < l / 4 := by positivity
    obtain ⟨⟨μ, hμ⟩, -⟩ := (heavy_phi_site hl4' b).1.2.2.1 1 1 2 hb le_rfl
    obtain ⟨C, a₀, C0, a00, H⟩ := two_pt
    obtain ⟨Λ, hΛ⟩ := I.pos (max T₀ 0)
    obtain ⟨c, c0, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hΛ : ∃ u ∈ Set.Ioi (0 : ℝ), Set.Ioo 0 u ⊆ _)
    have c0 : 0 < c := c0
    refine ⟨C * max 1 (max T₀ 0) ^ 3 * (1 + Λ), min (min a₀ 1) (c / 2), by positivity, fun a t a0 ha ht σ hσ x => ?_⟩
    have h1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
    have a1 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hS := hc ⟨a0, by linarith [ha.trans (min_le_right _ _)]⟩
    have Sμ := hS 0 μ le_rfl (le_max_right _ _) (state0 hl hμ a)
    have tT : t ≤ max T₀ 0 := (le_abs_self t).trans (ht.trans (le_max_left _ _))
    have Λ0 : 0 ≤ Λ := (show 0 ≤ (bx_latSys a μ).S from integral_nonneg fun _ => sq_nonneg _).trans Sμ
    have : 0 ≤ C * max 1 (max T₀ 0) ^ 3 * (1 + Λ) := by have := le_max_left 1 (max T₀ 0); positivity
    exact Small.resp_le this a0 a1 (H l b a t (max T₀ 0) Λ σ μ hl hb a0 h1 a1 tT hσ (state0 hl hμ a) (fun t0 => hS t σ t0 tT hσ) Sμ) x
  sphere a t a0 ha := fun ⟨T₀, hT⟩ σ hσ h => by
    refine tendsto_of_subseq_tendsto fun ns hn => ?_
    by_cases c : ∃ᶠ k in atTop, 0 ≤ t (ns k)
    · obtain ⟨ms, m1, m2⟩ := extraction_of_frequently_atTop c
      have hm := hn.comp m1.tendsto_atTop
      exact ⟨ms, I.chf _ (fun n => t (ns (ms n))) _ (fun n => a0 _) (ha.comp hm) m2 ⟨T₀, fun n => (le_abs_self _).trans (hT _)⟩ (fun n => hσ _) h⟩
    · rw [not_frequently] at c
      obtain ⟨ms, m1, m2⟩ := extraction_of_eventually_atTop c
      have hm := hn.comp m1.tendsto_atTop
      exact ⟨ms, chf_neg hl hl4 hb r0 I G hu hq (T₀ := T₀) (fun n => a0 _) (ha.comp hm) (t := fun n => t (ns (ms n))) (fun n => (not_le.1 (m2 n)).le) (fun n => by have := neg_abs_le (t (ns (ms n))); linarith [hT (ns (ms n))]) (fun n => hσ _) h⟩
end
end RealTime.Mass
