import RealTime.MassNErr
import RealTime.MassLat
import DSTriviality.SmallLim
/-!
# Masses above the conformal one, part T3: bounded `t ≤ 0` on the lattice

`near_neg`: the two-point functions for `-T₀ ≤ t ≤ 0` are close to those at `t = 0`, if this holds for the second moments on the tori.  `gaussN`: Gaussian limits for `t ≤ 0`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

section
variable {l b a t : ℝ} {σ μ : ProbabilityMeasure (Site → ℝ)}

lemma c2_up (hl : 0 < l) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) (hμ : bx_IsSt l b a 0 μ) (x y : Z4) : 0 ≤ Small.c2 σ x y ∧ Small.c2 σ x y ≤ Small.c2 μ x y := by
  have hl4 : 0 < l / 4 := by positivity
  obtain ⟨m, hm, L⟩ := Small.c2_neg hl4 t0 hσ
  have L0 := (Small.c2_pos hl4 le_rfl hμ x y).2
  refine ⟨ge_of_tendsto' (L x y).2 fun k => ?_, le_of_tendsto_of_tendsto' (L x y).2 (L0.comp hm) fun k => (Small.gV_t1 hl4 _ a t0 _ x y).trans (Small.gV_t0 hl4 _ a le_rfl _ x y)⟩
  exact (Spin.gV_nonneg (GS.nphi_law hl4) (fl_nonneg (J := 1)) _ _ _).trans (Small.gV_t2 hl4 (2 * b) a (K := -t) (by linarith) (by linarith) _ x y)

/-- The two-point function of a state, `t ≥ 0`. -/
lemma c2_phG (hl : 0 < l) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (x y : Z4) : Small.c2 σ x y = (Phi4.phG (l / 4) (2 * b) 1 (0, t) a x y).toReal :=
  Phi4.state_two (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl hσ) x y

lemma c2s_le (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (M : ℕ) : c2s a σ M ≤ (bx_latSys a σ).S := by
  have L := sec_lim hl a0 a1 t0 hσ 1 fun p => by simp
  simp only [one_apply, mul_one, ← c2_phG hl t0 hσ] at L
  have p : ∀ x y, 0 ≤ bxS_w a x * bxS_w a y * Small.c2 σ x y := fun x y => by
    rw [c2_phG hl t0 hσ]; exact mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) ENNReal.toReal_nonneg
  refine Monotone.ge_of_tendsto (fun M N h => ?_) L M
  have s : zb M ⊆ zb N := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans h)
  exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg s fun y _ _ => p x y).trans (Finset.sum_le_sum_of_subset_of_nonneg s fun x _ _ => Finset.sum_nonneg fun y _ => p x y)
end

/-- The second moments on the tori for bounded `t ≤ 0` converge, uniformly. -/
def TorNeg (T : bx_Fam) (l b s : ℝ) : Prop := ∀ T₀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] 0, ∀ t, -T₀ ≤ t → t ≤ 0 → |(T.sys l (2 * b - 8) a t).S - s| ≤ ε
/-- The second moment at the conformal point converges. -/
def LatZero (l b s : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] 0, ∀ μ, bx_IsSt l b a 0 μ → |(bx_latSys a μ).S - s| ≤ ε

/-- **The two-point functions for bounded `t ≤ 0` are close to those at `t = 0`.** -/
theorem near_neg {l b s : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (hq : 12 ≤ q) (s0 : 0 ≤ s)
    (hT : TorNeg T l b s) (hL : LatZero l b s) (T₀ : ℝ) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t σ μ, -T₀ ≤ t → t ≤ 0 → bx_IsSt l b a t σ → bx_IsSt l b a 0 μ → ∀ N, ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_w a x * bxS_w a y * |Small.c2 σ x y - Small.c2 μ x y| ≤ ε := by
  set C := (s + 1) + 2 * (s + 2) ^ 2 + 2 with hC
  have C0 : 0 < C := by positivity
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, 3 * C / ε + 1 ≤ bx_LL a := bxS_LL.eventually_ge_atTop _
  have a1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 := by filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a h using h.2
  filter_upwards [lat_low hl hl4 hb G hu 1 hq, hT T₀ (min (ε / 3) 1) (by positivity), hL (min (ε / 3) 1) (by positivity), big, a1, self_mem_nhdsWithin] with a ⟨x0, h1⟩ h2 h3 h4 a1 a0 t σ μ tT t0 hσ hμ N
  have a0 : 0 < a := a0
  have h1 := h1 t σ t0 hσ
  have h2 := h2 t tT t0
  have h3 := h3 μ hμ
  dsimp only at h1
  set S := (T.sys l (2 * b - 8) a t).S with hS
  have S0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  rw [pow_one] at h1
  set η := (bx_LL a)⁻¹ with hη
  have η0 : 0 < η := by positivity
  have cε : 0 ≤ 3 * C / ε := by positivity
  have η1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ηC : η * C ≤ ε / 3 := by
    rw [hη, inv_mul_le_iff₀ x0]
    have : 3 * C / ε ≤ bx_LL a := by linarith
    rw [div_le_iff₀ e0] at this; linarith
  have h2a := abs_le.1 (h2.trans (min_le_left _ _)); have h2b := abs_le.1 (h2.trans (min_le_right _ _))
  have h3a := abs_le.1 (h3.trans (min_le_left _ _)); have h3b := abs_le.1 (h3.trans (min_le_right _ _))
  set R := T.n a / 8 with hR
  have up := c2_up hl t0 hσ hμ
  have w0 := fun x => bxS_w_nn a0 x
  have mono : ∀ M, c2s a σ M ≤ c2s a μ M := fun M => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (up x y).2 (mul_nonneg (w0 x) (w0 y))
  have cμ := fun M => c2s_le hl a0 a1 le_rfl hμ M
  have c1 : c2s a σ R ≤ s + 1 := (mono R).trans ((cμ R).trans (by linarith))
  have low : S - ε / 3 ≤ c2s a σ R := by
    have k1 : η ^ 2 * (1 + S) ^ 2 ≤ η * (s + 2) ^ 2 := by
      have : η ^ 2 ≤ η := by nlinarith
      have : (1 + S) ^ 2 ≤ (s + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      gcongr
    have k2 : (1 + η) * (η ^ 2 * (1 + S) ^ 2) ≤ 2 * (η * (s + 2) ^ 2) := mul_le_mul (by linarith) k1 (by positivity) (by norm_num)
    have k3 : η * c2s a σ R ≤ η * (s + 1) := mul_le_mul_of_nonneg_left c1 η0.le
    have k4 : (1 + η) * η ≤ 2 * η := mul_le_mul_of_nonneg_right (by linarith) η0.le
    have k5 : η * C = η * (s + 1) + 2 * (η * (s + 2) ^ 2) + 2 * η := by rw [hC]; ring
    nlinarith
  set M := max N R with hM
  have d0 : ∀ x y, 0 ≤ bxS_w a x * bxS_w a y * (Small.c2 μ x y - Small.c2 σ x y) := fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (by linarith [(up x y).2])
  have sN : zb N ⊆ zb M := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans (le_max_left _ _))
  have sR : zb R ⊆ zb M := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans (le_max_right _ _))
  have e : ∀ x y, bxS_w a x * bxS_w a y * |Small.c2 σ x y - Small.c2 μ x y| = bxS_w a x * bxS_w a y * (Small.c2 μ x y - Small.c2 σ x y) := fun x y => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(up x y).2])]
  simp only [e]
  calc _ ≤ ∑ x ∈ zb M, ∑ y ∈ zb M, bxS_w a x * bxS_w a y * (Small.c2 μ x y - Small.c2 σ x y) :=
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg sN fun y _ _ => d0 x y).trans (Finset.sum_le_sum_of_subset_of_nonneg sN fun x _ _ => Finset.sum_nonneg fun y _ => d0 x y)
    _ = c2s a μ M - c2s a σ M := by unfold c2s; simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ c2s a μ M - c2s a σ R := by
        refine sub_le_sub_left ?_ _
        have p : ∀ x y, 0 ≤ bxS_w a x * bxS_w a y * Small.c2 σ x y := fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (up x y).1
        exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg sR fun y _ _ => p x y).trans (Finset.sum_le_sum_of_subset_of_nonneg sR fun x _ _ => Finset.sum_nonneg fun y _ => p x y)
    _ ≤ ε := by linarith [cμ M]

section
variable {l b a t : ℝ} {σ μ : ProbabilityMeasure (Site → ℝ)}
/-- The second moment of an average as a limit over cubes, `t ≤ 0`. -/
lemma sec_neg (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) (h : C(S4, ℝ)) :
    Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, (bxS_w a x * h (stereo fun i => a * x i)) * (bxS_w a y * h (stereo fun i => a * y i)) * Small.c2 σ x y) atTop
      (𝓝 (∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)))) := by
  have hl4 : 0 < l / 4 := by positivity
  obtain ⟨_, _, L⟩ := Small.c2_neg hl4 t0 hσ
  have B := (heavy_l2 (good_phi hl4 b) le_site zero_le_one a0 a1 (by linarith : 2 ≤ 2 - t) hσ 1 h).2.sq.const_mul (a ^ 6)
  have e : ∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)) = a ^ 6 * ∫ φ, sphField a h φ ^ 2 ∂(σ : Measure (Site → ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    change (a ^ 3 * sphField a h φ) ^ 2 = a ^ 6 * sphField a h φ ^ 2
    ring
  rw [e]
  refine B.congr fun N => ?_
  have q : ∀ φ : Site → ℝ, Dom.lin (zb N) (fun x => cf a x ^ 3 * h (stereo fun i => a * x i)) φ ^ 2
      = ∑ x ∈ zb N, ∑ y ∈ zb N, (cf a x ^ 3 * h (stereo fun i => a * x i)) * (cf a y ^ 3 * h (stereo fun i => a * y i)) * (φ x * φ y) := fun φ => by
    unfold Dom.lin
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [q]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (L x y).1.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (L x y).1.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  unfold Small.c2 bxS_w
  ring

/-- **The variances are close.** -/
lemma var_near (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) (hμ : bx_IsSt l b a 0 μ) {ε : ℝ}
    (H : ∀ N, ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_w a x * bxS_w a y * |Small.c2 σ x y - Small.c2 μ x y| ≤ ε) (h : C(S4, ℝ)) :
    |∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)) - ∫ φ, (bx_latSys a μ).fld h φ ^ 2 ∂(μ : Measure (Site → ℝ))| ≤ ‖h‖ ^ 2 * ε := by
  refine le_of_tendsto' (((sec_neg hl a0 a1 t0 hσ h).sub (sec_neg hl a0 a1 le_rfl hμ h)).abs) fun N => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H N) (sq_nonneg ‖h‖))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have k : ∀ x : Z4, |bxS_w a x * h (stereo fun i => a * x i)| ≤ ‖h‖ * bxS_w a x := fun x => by
    rw [abs_mul, abs_of_nonneg (bxS_w_nn a0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (bxS_w_nn a0 x)
  rw [← mul_sub, abs_mul, abs_mul]
  have p := mul_le_mul (k x) (k y) (abs_nonneg _) ((abs_nonneg _).trans (k x))
  exact (mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans (le_of_eq (by ring))

/-- The critical state is a state for `t = 0`, for every spacing. -/
lemma state0 (hl : 0 < l) (hμ : State (phiSpin (l / 4) b) 1 μ) (a : ℝ) : bx_IsSt l b a 0 μ := by
  have hl4 : 0 < l / 4 := by positivity
  have st : Phi4.IsState (l / 4) (2 * b) 1 (0, (0 : ℝ)) a μ := Flat.ph_state a (by simpa using state_phi hl4 b one_pos hμ)
  exact (phi_stateK hl4 fun x y => by simpa using siteK_cp 1 0 a x y).2 st
end

/-- **Gaussian limits for `t ≤ 0`**, if the variances converge. -/
theorem gaussN {l b : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0)
    (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin (l / 4) b) 1 μ) {A v : ℝ} (A0 : 0 < A)
    (U : Tendsto (fun n => (bx_latSys (a n) μ).S) atTop (𝓝 A)) (h : C(S4, ℝ)) (V : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have hl4 : 0 < l / 4 := by positivity
  have g := good_phi hl4 b
  have sq : SeqS (phiSpin (l / 4) b) siteK 1 a (fun n => 2 - t n) (fun _ => μ) σ := ⟨hb, a0, ha, fun n => by linarith [t0 n], fun _ => hμ, hσ⟩
  obtain ⟨L, -, G⟩ := near_s le_site (seq_fix g (goodS_phi hl4 b) sq) h
  have ue : ∀ n, (a n ^ 3 * √(FlatTriviality.NS μ (a n))) ^ 2 = (bx_latSys (a n) μ).S := fun n => by
    unfold FlatTriviality.NS
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    change (a n ^ 3) ^ 2 * sphField (a n) 1 φ ^ 2 = (a n ^ 3 * sphField (a n) 1 φ) ^ 2
    ring
  have Np : ∀ᶠ n in atTop, 0 < FlatTriviality.NS μ (a n) := (U.eventually_const_lt A0).mono fun n h => by
    by_contra k
    have z : √(FlatTriviality.NS μ (a n)) = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 k)
    rw [← ue, z] at h; simp at h
  have s1 : Tendsto (fun n => a n ^ 3 * √(FlatTriviality.NS μ (a n))) atTop (𝓝 √A) := by
    refine ((Real.continuous_sqrt.tendsto _).comp U).congr fun n => ?_
    simp only [Function.comp, ← ue]
    exact Real.sqrt_sq (by have := a0 n; positivity)
  have e : ∀ᶠ n in atTop, ∀ φ, a n ^ 3 * √(FlatTriviality.NS μ (a n)) * FlatTriviality.sphT μ (a n) h φ = a n ^ 3 * sphField (a n) h φ := Np.mono fun n p φ => by
    unfold FlatTriviality.sphT
    have := (Real.sqrt_pos.2 p).ne'
    unfold FlatTriviality.NS at this ⊢
    field_simp
  have C := Small.chf_lim (ν := σ) (X := fun n => FlatTriviality.sphT μ (a n) h) (s := fun n => a n ^ 3 * √(FlatTriviality.NS μ (a n))) (r := √A) (v := v)
    (L.mono fun n k => by rw [FlatTriviality.sphT_ser]; exact k.meas) (L.mono fun n k => by simp only [FlatTriviality.sphT_ser]; exact k.int) s1 (Real.sqrt_pos.2 A0)
    (by
      refine V.congr' (e.mono fun n k => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      change (a n ^ 3 * sphField (a n) h φ) ^ 2 = _
      rw [← k]; ring)
    (G √A)
  refine C.congr' (e.mono fun n k => ?_)
  simp only [k]
end RealTime.Mass
