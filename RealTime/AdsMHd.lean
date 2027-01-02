import RealTime.AdsMHc
/-!
# The potential `uG α f`: smoothness, decay, and the equation

For `f` smooth with compact support in the half-space and `α ≥ 1`: `uG α f` is smooth in `{y₃ > 0}`, `(-Δ + α(α-1)/y₃²) uG = f`, and `|uG| ≤ C y₃/(1+|y|²)²`.
-/
open Filter Topology MeasureTheory FlatTriviality
namespace RealTime.AdsM
open RealTime.Soft

/-- The unit vector in direction `3`. -/
def e3 : E4 := Pi.single 3 1
lemma e33 : e3 3 = 1 := by unfold e3; simp
lemma e3i {i : Fin 4} (h : i ≠ 3) : e3 i = 0 := by unfold e3; simp [h]

/-- The point with the coordinate `3` set to zero. -/
def bas (y : E4) : E4 := Function.update y 3 0
lemma bas_cd : ContDiff ℝ (⊤ : ℕ∞) bas := by
  unfold bas; rw [contDiff_pi]; intro i
  by_cases h : i = 3
  · subst h; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne h]; fun_prop
lemma pt_3 (y v : E4) : (bas y + y 3 • v) 3 = y 3 * v 3 := by unfold bas; simp
lemma pt_i (y v : E4) {i : Fin 4} (h : i ≠ 3) : (bas y + y 3 • v) i = y i + y 3 * v i := by unfold bas; simp [h]

lemma KH_scale (α : ℝ) {y : E4} (y0 : 0 < y 3) (v : E4) : KH α (y, bas y + y 3 • v) = KH α (e3, v) / y 3 ^ 2 := by
  have c : (0 < y 3 ∧ 0 < (bas y + y 3 • v) 3 ∧ y ≠ bas y + y 3 • v) ↔ (0 < e3 3 ∧ 0 < v 3 ∧ e3 ≠ v) := by
    rw [pt_3, e33]
    refine and_congr ⟨fun _ => one_pos, fun _ => y0⟩ (and_congr (mul_pos_iff_of_pos_left y0) (not_congr ⟨fun h => ?_, fun h => ?_⟩))
    · ext i
      have := congrFun h i
      by_cases k : i = 3
      · subst k; rw [pt_3] at this; rw [e33]; field_simp at this; linarith
      · rw [pt_i y v k] at this; rw [e3i k]
        have : y 3 * v i = 0 := by linarith
        exact ((mul_eq_zero.1 this).resolve_left y0.ne').symm
    · subst h; ext i
      by_cases k : i = 3
      · subst k; rw [pt_3, e33, mul_one]
      · rw [pt_i _ _ k, e3i k, mul_zero, add_zero]
  by_cases k : 0 < e3 3 ∧ 0 < v 3 ∧ e3 ≠ v
  · have k' := c.2 k
    rw [show KH α (e3, v) = KA α e3 v from Set.indicator_of_mem (by exact k) _, show KH α (y, bas y + y 3 • v) = KA α y (bas y + y 3 • v) from Set.indicator_of_mem (by exact k') _]
    have v0 := k.2.1
    have ec : coshD y (bas y + y 3 • v) = coshD e3 v := by
      unfold coshD
      rw [pt_3, e33]
      have : ∑ i, (y i - (bas y + y 3 • v) i) ^ 2 = y 3 ^ 2 * ∑ i, (e3 i - v i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases k : i = 3
        · subst k; rw [pt_3, e33]; ring
        · rw [pt_i _ _ k, e3i k]; ring
      rw [this]; field_simp
    unfold KA
    rw [ec, pt_3, e33]; field_simp
  · rw [show KH α (e3, v) = 0 from Set.indicator_of_notMem (by exact k) _, show KH α (y, bas y + y 3 • v) = 0 from Set.indicator_of_notMem (by exact fun q => k (c.1 q)) _, zero_div]

/-- The potential after the change of variables `w = (y₀, y₁, y₂, 0) + y₃ v`. -/
lemma uG_scale (α : ℝ) (f : E4 → ℝ) {y : E4} (y0 : 0 < y 3) : uG α f y = y 3 ^ 2 * ∫ v, KH α (e3, v) * f (bas y + y 3 • v) := by
  unfold uG
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure E4) (fun v => KH α (y, bas y + v) * f (bas y + v)) (y 3) (hR := y0.le)
  rw [integral_add_left_eq_self (fun v => KH α (y, v) * f v) (bas y)] at h1
  simp only [KH_scale α y0] at h1
  rw [show Module.finrank ℝ E4 = 4 by simp, smul_eq_mul] at h1
  have h2 : ∫ v, KH α (e3, v) / y 3 ^ 2 * f (bas y + y 3 • v) = (y 3 ^ 2)⁻¹ * ∫ v, KH α (e3, v) * f (bas y + y 3 • v) := by
    rw [← integral_const_mul]; congr 1; ext v; ring
  rw [h2] at h1
  field_simp at h1
  linarith

/-- **Smoothness.** -/
theorem uG_smooth {α : ℝ} (α1 : 1 ≤ α) {f : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (kf : HasCompactSupport f) {y : E4} (y0 : 0 < y 3) : ContDiffAt ℝ (⊤ : ℕ∞) (uG α f) y := by
  obtain ⟨ρ, hρ⟩ := kf.isCompact.isBounded.exists_norm_le
  set s : Set E4 := {p | y 3 / 2 < p 3} ∩ Metric.ball 0 (‖y‖ + 1) with hs
  have so : IsOpen s := (isOpen_lt continuous_const (continuous_apply 3)).inter Metric.isOpen_ball
  have ys : y ∈ s := ⟨by show y 3 / 2 < y 3; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  set g : E4 → E4 → ℝ := fun p x => f (bas p - p 3 • x) with hg
  have bn : ∀ p, ‖bas p‖ ≤ ‖p‖ := fun p => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    unfold bas; by_cases h : i = 3
    · subst h; simp
    · rw [Function.update_of_ne h]; exact norm_le_pi_norm p i
  have C := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure E4)) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ) (s := s) (v := fun _ => (0 : E4)) contDiffOn_const (f := fun v => KH α (e3, v)) (g := g)
    (k := Metric.closedBall 0 ((ρ + ‖y‖ + 1) / (y 3 / 2))) so (isCompact_closedBall _ _) (fun p x hp hx => by
      by_contra k
      refine hx ?_
      have h1 : ‖bas p - p 3 • x‖ ≤ ρ := hρ _ (subset_tsupport _ k)
      have p3 : y 3 / 2 < p 3 := hp.1
      have pn : ‖p‖ < ‖y‖ + 1 := by simpa using hp.2
      have p0 : 0 < p 3 := by linarith
      have h2 : p 3 * ‖x‖ ≤ ρ + ‖y‖ + 1 := by
        calc p 3 * ‖x‖ = ‖p 3 • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos p0]
          _ = ‖bas p - (bas p - p 3 • x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖bas p‖ + ‖bas p - p 3 • x‖ := norm_sub_le _ _
          _ ≤ _ := by linarith [bn p]
      rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg x]) (KH_loc α1 e3) (by
      refine ContDiff.contDiffOn ?_
      show ContDiff ℝ (⊤ : ℕ∞) fun q : E4 × E4 => f (bas q.1 - q.1 3 • q.2)
      have h1 : ContDiff ℝ (⊤ : ℕ∞) fun q : E4 × E4 => bas q.1 := bas_cd.comp contDiff_fst
      have h2 : ContDiff ℝ (⊤ : ℕ∞) fun q : E4 × E4 => q.1 3 := by fun_prop
      exact sf.comp (h1.sub (h2.smul contDiff_snd)))
  have C := C.contDiffAt (so.mem_nhds ys)
  have D : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E4 => p 3 ^ 2 * convolution (fun v => KH α (e3, v)) (g p) (ContinuousLinearMap.mul ℝ ℝ) volume 0) y := ContDiffAt.mul (by fun_prop) C
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [so.mem_nhds ys] with p hp
  have p0 : 0 < p 3 := by have : y 3 / 2 < p 3 := hp.1; linarith
  rw [uG_scale α f p0]
  unfold convolution
  simp [hg]

/-- The function `y₃/(1 + |y|²)²`, up to a factor. -/
noncomputable def wb (y : E4) : ℝ := y 3 * ((1 + ∑ i, y i ^ 2) ^ 2)⁻¹

lemma wb_pos {y : E4} (y0 : 0 < y 3) : 0 < wb y := by unfold wb; have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity

/-- **Decay at the boundary and at infinity.** -/
theorem uG_le {α : ℝ} (α1 : 1 ≤ α) {f : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E4, 0 < y 3 → |uG α f y| ≤ C * wb y := by
  obtain ⟨ρ, δ, M, T⟩ := tst_in hf
  have ρ0 := T.ρ0
  have δ0 := T.δ0
  obtain ⟨C0, C0p, H⟩ := KA_le α1
  have pi0 := Real.pi_pos
  -- the compact part
  set Q : Set E4 := Metric.closedBall 0 (2 * ρ + 1) ∩ {y | δ / 2 ≤ y 3} with hQ
  have cQ : IsCompact Q := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_apply 3))
  obtain ⟨B, hB⟩ := cQ.exists_bound_of_continuousOn (f := uG α f) fun y hy => (uG_smooth α1 sf hf.2.1 (lt_of_lt_of_le (by positivity) hy.2)).continuousAt.continuousWithinAt
  set N : E4 → ℝ := fun y => ∑ i, y i ^ 2 with hN
  have N0 : ∀ y, 0 ≤ N y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Nn : ∀ y : E4, ∀ r, ‖y‖ ≤ r → N y ≤ 4 * r ^ 2 := fun y r h => by
    calc _ ≤ ∑ _i : Fin 4, r ^ 2 := Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans h) 2
      _ = _ := by simp
  set c1 := min (δ ^ 2 / 4) 1 with hc1
  have c10 : 0 < c1 := by positivity
  set K := 2 + (8 * ρ ^ 2 + 1) / c1 with hK
  have K0 : 0 < K := by positivity
  set C2 := C0 * (ρ / Real.pi ^ 2) * K ^ 2 * ∫ w, |f w| with hC2
  have If : 0 ≤ ∫ w, |f w| := integral_nonneg fun _ => abs_nonneg _
  set C1 := |B| * ((1 + 4 * (2 * ρ + 1) ^ 2) ^ 2 * (2 / δ)) with hC1
  refine ⟨C1 + C2, by positivity, fun y y0 => ?_⟩
  have wp := wb_pos y0
  by_cases k : y ∈ Q
  · have b := hB y k
    rw [Real.norm_eq_abs] at b
    have n := Nn y _ (mem_closedBall_zero_iff.1 k.1)
    have k2 : δ / 2 ≤ y 3 := k.2
    have l : 1 ≤ (1 + 4 * (2 * ρ + 1) ^ 2) ^ 2 * (2 / δ) * wb y := by
      unfold wb
      have a1 : ((1 + 4 * (2 * ρ + 1) ^ 2) ^ 2)⁻¹ ≤ ((1 + ∑ i, y i ^ 2) ^ 2)⁻¹ := by
        have := N0 y
        exact inv_anti₀ (by simp only [hN] at this; positivity) (by gcongr)
      calc (1 : ℝ) = (1 + 4 * (2 * ρ + 1) ^ 2) ^ 2 * (2 / δ) * (δ / 2 * ((1 + 4 * (2 * ρ + 1) ^ 2) ^ 2)⁻¹) := by field_simp
        _ ≤ _ := by gcongr
    calc |uG α f y| ≤ |B| * 1 := by rw [mul_one]; exact b.trans (le_abs_self B)
      _ ≤ |B| * ((1 + 4 * (2 * ρ + 1) ^ 2) ^ 2 * (2 / δ) * wb y) := by gcongr
      _ = C1 * wb y := by rw [hC1]; ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ C2 by positivity]
  · have pw : ∀ w, |KH α (y, w) * f w| ≤ C0 * (ρ / Real.pi ^ 2) * K ^ 2 * wb y * |f w| := fun w => by
      by_cases z : f w = 0
      · rw [z]; simp
      have w3 := T.low _ z
      have wn := T.far _ z
      have w0 : 0 < w 3 := δ0.trans_le w3
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      set S := ∑ i, (y i - w i) ^ 2 with hS
      have s1 : ‖y - w‖ ^ 2 ≤ S := by
        obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(y - w) i‖
        have : ‖y - w‖ ≤ ‖(y - w) i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
        calc ‖y - w‖ ^ 2 ≤ ‖(y - w) i‖ ^ 2 := by gcongr
          _ = (y i - w i) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
          _ ≤ _ := Finset.single_le_sum (f := fun i => (y i - w i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have sc : c1 ≤ S := by
        by_cases q : ‖y‖ ≤ 2 * ρ + 1
        · have q2 : y 3 < δ / 2 := by by_contra r; exact k ⟨mem_closedBall_zero_iff.2 q, not_lt.1 r⟩
          refine (min_le_left _ _).trans ?_
          calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
            _ ≤ (w 3 - y 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            _ = (y 3 - w 3) ^ 2 := by ring
            _ ≤ _ := Finset.single_le_sum (f := fun i => (y i - w i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
        · refine (min_le_right _ _).trans ?_
          have : 1 ≤ ‖y - w‖ := by have := norm_sub_norm_le y w; linarith
          nlinarith
      have S0 : 0 < S := c10.trans_le sc
      have nS : 1 + N y ≤ S * K := by
        have a : N y ≤ 2 * S + 2 * N w := by
          simp only [hN, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (y i - 2 * w i)]
        have b := Nn w ρ wn
        have : (8 * ρ ^ 2 + 1) ≤ S * ((8 * ρ ^ 2 + 1) / c1) := by
          rw [← mul_div_assoc, le_div_iff₀ c10, mul_comm]; gcongr
        rw [hK]; nlinarith
      have ne : y ≠ w := fun h => by rw [hS, h] at S0; simp at S0
      rw [KH_eq (z := (y, w)) y0 w0 ne]
      obtain ⟨h1, h2⟩ := H y w y0 w0 ne
      rw [abs_of_pos h1]
      refine h2.trans ?_
      rw [(dir_eq y0 w0 ne).1, ← hS, show C0 * (ρ / Real.pi ^ 2) * K ^ 2 * wb y = C0 * (ρ / Real.pi ^ 2 * K ^ 2 * wb y) by ring]
      refine mul_le_mul_of_nonneg_left ?_ C0p.le
      have wr : w 3 ≤ ρ := ((le_abs_self _).trans (norm_le_pi_norm w 3)).trans wn
      have n0 := N0 y
      have e1 : (S * S)⁻¹ ≤ K ^ 2 * ((1 + N y) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        calc _ ≤ (S * K) ^ 2 := pow_le_pow_left₀ (by positivity) nS 2
          _ = _ := by ring
      calc y 3 * w 3 / (Real.pi ^ 2 * (S * (S + 4 * y 3 * w 3))) ≤ y 3 * ρ / (Real.pi ^ 2 * (S * S)) := by gcongr; nlinarith
        _ = ρ / Real.pi ^ 2 * y 3 * (S * S)⁻¹ := by field_simp
        _ ≤ ρ / Real.pi ^ 2 * y 3 * (K ^ 2 * ((1 + N y) ^ 2)⁻¹) := by gcongr
        _ = _ := by unfold wb; ring
    have I2 : Integrable fun w => |f w| := hf.1.abs.integrable_of_hasCompactSupport hf.2.1.abs
    calc |uG α f y| ≤ ∫ w, |KH α (y, w) * f w| := abs_integral_le_integral_abs
      _ ≤ ∫ w, C0 * (ρ / Real.pi ^ 2) * K ^ 2 * wb y * |f w| := integral_mono (uG_int α1 hf.1 hf.2.1 y).abs (I2.const_mul _) pw
      _ = C2 * wb y := by rw [integral_const_mul, hC2]; ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ C1 by positivity]

end RealTime.AdsM
