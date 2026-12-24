module

public import Mathlib

/-!
# The magnetization at the critical point: the real analysis

`M s h` stands for the magnetization on a torus in the field `h`, at distance `s ≥ 0` from the critical point on the side of high temperature; `χ = ∂_h M`,
`χ' = ∂_h χ`, `D = -∂_s M`.  The hypotheses `Mag` are the inequalities of Griffiths and of Griffiths, Hurst and Sherman.
`core`: suppose in addition that `δ (c χ² D - C δ β X² M²/h) ≤ -χ'`, and that the magnetization in the fields `κ s₀` and `κ s₁` is at least `2m`.  Then the integral of
`(m - M)₊²` over the field gives an inequality between `χ(s₀, 0)` and `X ≥ χ(s₁, 0)`.  `crit_zero`: if `χ(s, 0)` is not much larger than `1/s`, this is false for small `s₀`.
So the magnetization at the critical point cannot stay away from zero.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace DSTriviality.MagCore

/-- The general properties of the magnetization. -/
structure Mag (S C0 : ℝ) (M χ χ' D : ℝ → ℝ → ℝ) : Prop where
  C0n : 0 ≤ C0
  dh : ∀ s ∈ Icc 0 S, ∀ h, HasDerivAt (M s) (χ s h) h
  dh2 : ∀ s ∈ Icc 0 S, ∀ h, HasDerivAt (χ s) (χ' s h) h
  ds : ∀ s ∈ Icc 0 S, ∀ h, 0 ≤ h → HasDerivAt (fun s => M s h) (-D s h) s
  cD : ∀ s ∈ Icc 0 S, Continuous (D s)
  M0 : ∀ s ∈ Icc 0 S, M s 0 = 0
  chi0 : ∀ s ∈ Icc 0 S, ∀ h, 0 ≤ h → 0 ≤ χ s h
  chi1 : ∀ s ∈ Icc 0 S, ∀ h, 0 ≤ h → χ' s h ≤ 0
  D0 : ∀ s ∈ Icc 0 S, ∀ h, 0 ≤ h → 0 ≤ D s h
  Dle : ∀ s ∈ Icc 0 S, ∀ h, 0 ≤ h → D s h ≤ C0 * (M s h * χ s h)
  anti : ∀ s ∈ Icc 0 S, ∀ s' ∈ Icc 0 S, s ≤ s' → χ s' 0 ≤ χ s 0

variable {S C0 : ℝ} {M χ χ' D : ℝ → ℝ → ℝ}

section mag
variable (A : Mag S C0 M χ χ' D) {s : ℝ} (hs : s ∈ Icc 0 S)
include A hs

lemma chi_anti : AntitoneOn (χ s) (Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun h _ => (A.dh2 s hs h).continuousAt.continuousWithinAt) (fun h _ => (A.dh2 s hs h).differentiableAt.differentiableWithinAt)
    fun h hh => by rw [(A.dh2 s hs h).deriv]; exact A.chi1 s hs h (interior_subset hh)

/-- The mean value inequality, from above and below. -/
lemma mv {h k : ℝ} (h0 : 0 ≤ h) (hk : h ≤ k) : χ s k * (k - h) ≤ M s k - M s h ∧ M s k - M s h ≤ χ s h * (k - h) := by
  have an := chi_anti A hs
  have sub : ∀ x ∈ Icc h k, x ∈ Ici (0:ℝ) := fun x hx => h0.trans hx.1
  have cc : ContinuousOn (M s) (Icc h k) := fun x _ => (A.dh s hs x).continuousAt.continuousWithinAt
  have dd : DifferentiableOn ℝ (M s) (interior (Icc h k)) := fun x _ => (A.dh s hs x).differentiableAt.differentiableWithinAt
  constructor
  · refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc h k) cc dd (fun x hx => ?_) h (left_mem_Icc.2 hk) k (right_mem_Icc.2 hk) hk
    have hx := interior_subset hx
    rw [(A.dh s hs x).deriv]; exact an (sub x hx) (h0.trans hk) hx.2
  · refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc h k) cc dd (fun x hx => ?_) h (left_mem_Icc.2 hk) k (right_mem_Icc.2 hk) hk
    have hx := interior_subset hx
    rw [(A.dh s hs x).deriv]; exact an h0 (sub x hx) hx.1

lemma M_nn {h : ℝ} (h0 : 0 ≤ h) : 0 ≤ M s h := by
  have := (mv A hs le_rfl h0).1
  rw [A.M0 s hs] at this
  have k := mul_nonneg (A.chi0 s hs h h0) (sub_nonneg.2 h0)
  linarith

lemma M_le {h : ℝ} (h0 : 0 ≤ h) : M s h ≤ χ s 0 * h := by
  have := (mv A hs le_rfl h0).2
  rw [A.M0 s hs] at this; linarith

lemma chi_le {h : ℝ} (h0 : 0 ≤ h) : χ s h * h ≤ M s h := by
  have := (mv A hs le_rfl h0).1
  rw [A.M0 s hs] at this; linarith

end mag

/-- `1/M` grows at most linearly in `s`. -/
lemma keep (A : Mag S C0 M χ χ' D) {s h m : ℝ} (hs : s ∈ Icc 0 S) (h0 : 0 < h) (m0 : 0 < m) (h1 : 4 * m ≤ M 0 h) (hh : 4 * m * C0 * s ≤ h) : 2 * m ≤ M s h := by
  -- `M` is positive because it solves a linear differential inequality
  set k := C0 * χ 0 0 with hk
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have sub : ∀ x ∈ Icc 0 s, x ∈ Icc 0 S := fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
  have pos : ∀ x ∈ Icc 0 s, 0 < M x h := by
    have mo : MonotoneOn (fun x => M x h * Real.exp (k * x)) (Icc 0 s) := by
      have d : ∀ x ∈ Icc 0 s, HasDerivAt (fun x => M x h * Real.exp (k * x)) (-D x h * Real.exp (k * x) + M x h * (Real.exp (k * x) * k)) x := fun x hx => by
        have e := ((hasDerivAt_id x).const_mul k).exp
        simp only [id, mul_one] at e
        exact (A.ds x (sub x hx) h h0.le).mul e
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (fun x hx => (d x hx).continuousAt.continuousWithinAt) (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      rw [(d x hx).deriv]
      have b1 := A.Dle x (sub x hx) h h0.le
      have b2 : χ x h ≤ χ 0 0 := (chi_anti A (sub x hx) (mem_Ici.2 le_rfl) h0.le h0.le).trans (A.anti 0 z x (sub x hx) hx.1)
      have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (M_nn A (sub x hx) h0.le)) A.C0n
      have b4 : D x h ≤ k * M x h := by rw [hk]; linarith
      have := mul_nonneg (sub_nonneg.2 b4) (Real.exp_pos (k * x)).le
      linarith
    intro x hx
    have := mo (left_mem_Icc.2 hs.1) hx hx.1
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) this) (Real.exp_pos _).le
  have up : 1 / M s h ≤ 1 / M 0 h + C0 / h * s := by
    have d : ∀ x ∈ Icc 0 s, HasDerivAt (fun x => 1 / M x h) (D x h / M x h ^ 2) x := fun x hx => by
      have := (A.ds x (sub x hx) h h0.le).inv (pos x hx).ne'
      simp only [one_div]
      refine this.congr_deriv (by rw [neg_neg])
    have := Convex.image_sub_le_mul_sub_of_deriv_le (C := C0 / h) (convex_Icc 0 s) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => by
        have hx := interior_subset hx
        rw [(d x hx).deriv]
        have p := pos x hx
        rw [div_le_div_iff₀ (by positivity) h0]
        have b1 := mul_le_mul_of_nonneg_right (A.Dle x (sub x hx) h h0.le) h0.le
        have b2 := mul_le_mul_of_nonneg_left (chi_le A (sub x hx) h0.le) (mul_nonneg A.C0n p.le)
        calc _ ≤ _ := b1
          _ = C0 * M x h * (χ x h * h) := by ring
          _ ≤ _ := b2
          _ = _ := by ring) 0 (left_mem_Icc.2 hs.1) s (right_mem_Icc.2 hs.1) hs.1
    rw [sub_zero] at this; linarith
  have a1 : 1 / M 0 h ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) h1
  have a2 : C0 / h * s ≤ 1 / (4 * m) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h0 (by positivity)]; linarith
  have a3 : 1 / M s h ≤ 1 / (2 * m) := by
    have : 1 / (2 * m) = 1 / (4 * m) + 1 / (4 * m) := by field_simp; norm_num
    linarith
  exact (one_div_le_one_div (pos s (right_mem_Icc.2 hs.1)) (by positivity)).1 a3

/-- The square of the positive part. -/
lemma pp_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right hy.le]; simp
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_eq_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)) ?_
    · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      rcases le_total y 0 with k | k
      · rw [max_eq_right k]; simp; positivity
      · rw [max_eq_left k]
    · simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left hy.le]

/-- **The main estimate.** -/
theorem core (A : Mag S C0 M χ χ' D) {s1 s0 κ m X X0 c C δ β : ℝ} (s10 : 0 < s1) (s01 : s1 ≤ s0) (s0S : s0 < S) (κ0 : 0 < κ) (m0 : 0 < m) (c0 : 0 < c) (C1 : 0 ≤ C) (δ0 : 0 < δ) (β0 : 0 ≤ β)
    (hX : χ s1 0 ≤ X) (hX0 : χ s0 0 ≤ X0) (X00 : 0 < X0)
    (big : ∀ s ∈ Icc s1 s0, 2 * m ≤ M s (κ * s0)) (big1 : 2 * m ≤ M s1 (κ * s1))
    (ineq : ∀ s ∈ Icc s1 s0, ∀ h, 0 < h → δ * (c * (χ s h ^ 2 * D s h) - C * δ * β * X ^ 2 * M s h ^ 2 / h) ≤ -χ' s h) :
    m ^ 3 / (8 * X0) ≤ m ^ 2 * (κ * s1) + 2 * (κ * s0) ^ 2 / (m * c) * (X / δ + C * δ * β * m * X ^ 3 * (κ * s0)) * s0 := by
  set H := κ * s0 with hH
  have s00 : 0 < s0 := s10.trans_le s01
  have H0 : 0 < H := by positivity
  have hr : ∀ s ∈ Icc s1 s0, s ∈ Icc 0 S := fun s hs => ⟨s10.le.trans hs.1, hs.2.trans s0S.le⟩
  have zS : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, (s00.trans s0S).le⟩
  have X1 : 0 ≤ X := (A.chi0 s1 (hr s1 (left_mem_Icc.2 s01)) 0 le_rfl).trans hX
  set Φ : ℝ → ℝ := fun s => ∫ h in (0:ℝ)..H, max (m - M s h) 0 ^ 2 with hΦ
  have cM : ∀ s ∈ Icc 0 S, Continuous (M s) := fun s hs => continuous_iff_continuousAt.2 fun h => (A.dh s hs h).continuousAt
  have cP : ∀ s ∈ Icc 0 S, Continuous fun h => max (m - M s h) 0 := fun s hs => (continuous_const.sub (cM s hs)).max continuous_const
  -- the derivative
  have dΦ : ∀ s ∈ Icc s1 s0, HasDerivAt Φ (∫ h in (0:ℝ)..H, 2 * max (m - M s h) 0 * D s h) s := fun s hs => by
    have hs' : s ∈ Ioo 0 S := ⟨s10.trans_le hs.1, hs.2.trans_lt s0S⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s h => max (m - M s h) 0 ^ 2) (F' := fun s h => 2 * max (m - M s h) 0 * D s h)
      (bound := fun _ => 2 * m * (C0 * (χ 0 0 * H * χ 0 0))) (s := Ioo 0 S) (Ioo_mem_nhds hs'.1 hs'.2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
      exact ((cP t (Ioo_subset_Icc_self ht)).pow 2).aestronglyMeasurable
    · exact ((cP s (hr s hs)).pow 2).intervalIntegrable _ _
    · exact ((continuous_const.mul (cP s (hr s hs))).mul (A.cD s (hr s hs))).aestronglyMeasurable
    · refine ae_of_all _ fun h hh t ht => ?_
      rw [uIoc_of_le H0.le] at hh
      have ht := Ioo_subset_Icc_self ht
      have x0 : χ t 0 ≤ χ 0 0 := A.anti 0 zS t ht ht.1
      have x00 := A.chi0 0 zS 0 le_rfl
      have d0 := A.D0 t ht h hh.1.le
      have M1 := M_nn A ht hh.1.le
      have b1 : max (m - M t h) 0 ≤ m := max_le (by linarith) m0.le
      have b2 : M t h ≤ χ 0 0 * H := (M_le A ht hh.1.le).trans (mul_le_mul x0 hh.2 hh.1.le x00)
      have b3 : χ t h ≤ χ 0 0 := (chi_anti A ht (mem_Ici.2 le_rfl) hh.1.le hh.1.le).trans x0
      have b4 : D t h ≤ C0 * (χ 0 0 * H * χ 0 0) := (A.Dle t ht h hh.1.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul b2 b3 (A.chi0 t ht h hh.1.le) (by positivity)) A.C0n)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) b4 d0 (by positivity)
    · refine ae_of_all _ fun h hh t ht => ?_
      rw [uIoc_of_le H0.le] at hh
      have a := (pp_deriv (m - M t h)).comp t ((A.ds t (Ioo_subset_Icc_self ht) h hh.1.le).const_sub m)
      refine a.congr_deriv (by rw [neg_neg])
  -- the bound for the derivative
  set Q := 2 * H ^ 2 / (m * c) * (X / δ + C * δ * β * m * X ^ 3 * H) with hQ
  have bd : ∀ s ∈ Icc s1 s0, ∫ h in (0:ℝ)..H, 2 * max (m - M s h) 0 * D s h ≤ Q := fun s hs => by
    have hsS := hr s hs
    have xs : χ s 0 ≤ X := (A.anti s1 (hr s1 (left_mem_Icc.2 s01)) s hsS hs.1).trans hX
    set K := 2 * H ^ 2 / (m * c) with hK
    have K0 : 0 < K := by positivity
    have i1 : IntervalIntegrable (χ' s) volume 0 H := by
      have : IntegrableOn (fun h => -χ' s h) (Ioc 0 H) := intervalIntegral.integrableOn_deriv_of_nonneg (g := fun h => -χ s h)
        (fun h _ => (A.dh2 s hsS h).continuousAt.neg.continuousWithinAt) (fun h _ => (A.dh2 s hsS h).neg) fun h hh => neg_nonneg.2 (A.chi1 s hsS h hh.1.le)
      have := this.neg
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H0.le]
      exact this.congr (ae_of_all _ fun h => neg_neg _)
    have i2 : ∫ h in (0:ℝ)..H, χ' s h = χ s H - χ s 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ => A.dh2 s hsS h) i1
    calc _ ≤ ∫ h in (0:ℝ)..H, (K / δ * (-χ' s h) + K * (C * δ * β * m * X ^ 3)) := by
          refine intervalIntegral.integral_mono_on H0.le (((continuous_const.mul (cP s hsS)).mul (A.cD s hsS)).intervalIntegrable _ _) ((i1.neg.const_mul _).add intervalIntegrable_const) fun h hh => ?_
          have r1 := A.chi1 s hsS h hh.1
          have r0 : 0 ≤ K / δ * (-χ' s h) + K * (C * δ * β * m * X ^ 3) := add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
          have M1 := M_nn A hsS hh.1
          have d0 := A.D0 s hsS h hh.1
          rcases le_or_gt m (M s h) with k | k
          · rw [max_eq_right (by linarith)]; simpa using r0
          rcases hh.1.eq_or_lt with z | hp
          · have : D s h ≤ 0 := by
              have := A.Dle s hsS h hh.1
              rw [← z, A.M0 s hsS, zero_mul, mul_zero] at this
              rw [← z]; exact this
            rw [le_antisymm this d0, mul_zero]; exact r0
          -- the slope
          have sl : m / H ≤ χ s h := by
            have e1 := (mv A hsS hh.1 hh.2).2
            have e2 := big s hs
            have e3 := mul_le_mul_of_nonneg_left (sub_le_self H hh.1) (A.chi0 s hsS h hh.1)
            rw [div_le_iff₀ H0]; linarith
          have x2 : (m / H) ^ 2 * D s h ≤ χ s h ^ 2 * D s h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sl 2) d0
          have x3 : M s h ^ 2 / h ≤ X * m := by
            rw [div_le_iff₀ hp]
            have e := (M_le A hsS hh.1).trans (mul_le_mul_of_nonneg_right xs hh.1)
            calc _ = M s h * M s h := sq _
              _ ≤ X * h * m := mul_le_mul e k.le M1 (by positivity)
              _ = _ := by ring
          have x4 := ineq s hs h hp
          have x5 : c * (χ s h ^ 2 * D s h) ≤ -χ' s h / δ + C * δ * β * m * X ^ 3 := by
            have e1 : c * (χ s h ^ 2 * D s h) - C * δ * β * X ^ 2 * M s h ^ 2 / h ≤ -χ' s h / δ := by rw [le_div_iff₀ δ0]; linarith
            have e2 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ C * δ * β * X ^ 2)
            have e3 : C * δ * β * X ^ 2 * M s h ^ 2 / h = C * δ * β * X ^ 2 * (M s h ^ 2 / h) := by ring
            rw [e3] at e1; nlinarith
          have b1 : max (m - M s h) 0 ≤ m := max_le (by linarith) m0.le
          calc 2 * max (m - M s h) 0 * D s h ≤ 2 * m * D s h := by gcongr
            _ = K * (c * ((m / H) ^ 2 * D s h)) := by rw [hK]; field_simp
            _ ≤ K * (-χ' s h / δ + C * δ * β * m * X ^ 3) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left x2 c0.le).trans x5) K0.le
            _ = _ := by ring
      _ = K / δ * (χ s 0 - χ s H) + K * (C * δ * β * m * X ^ 3) * H := by
          have i3 : IntervalIntegrable (fun h => K / δ * (-χ' s h)) volume 0 H := i1.neg.const_mul _
          rw [intervalIntegral.integral_add i3 intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, i2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
      _ ≤ K / δ * X + K * (C * δ * β * m * X ^ 3) * H := by
          have := A.chi0 s hsS H H0.le
          gcongr; linarith
      _ = _ := by rw [hQ]; ring
  have Q0 : 0 ≤ Q := by positivity
  have step : Φ s0 - Φ s1 ≤ Q * s0 := by
    have := Convex.image_sub_le_mul_sub_of_deriv_le (C := Q) (convex_Icc s1 s0) (fun s hs => (dΦ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dΦ s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by rw [(dΦ s (interior_subset hs)).deriv]; exact bd s (interior_subset hs))
      s1 (left_mem_Icc.2 s01) s0 (right_mem_Icc.2 s01) s01
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) Q0)
  -- the two ends
  have up : Φ s1 ≤ m ^ 2 * (κ * s1) := by
    have h1 := hr s1 (left_mem_Icc.2 s01)
    have k0 : 0 < κ * s1 := by positivity
    have kH : κ * s1 ≤ H := mul_le_mul_of_nonneg_left s01 κ0.le
    have ii : ∀ a b, IntervalIntegrable (fun h => max (m - M s1 h) 0 ^ 2) volume a b := fun a b => ((cP s1 h1).pow 2).intervalIntegrable a b
    simp only [hΦ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (κ * s1)) (ii (κ * s1) H)]
    have z : ∫ h in (κ * s1)..H, max (m - M s1 h) 0 ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun h hh => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le kH] at hh
      have e1 := (mv A h1 k0.le hh.1).1
      have e2 := mul_nonneg (A.chi0 s1 h1 h (k0.le.trans hh.1)) (sub_nonneg.2 hh.1)
      dsimp only
      rw [max_eq_right (by linarith)]; simp
    rw [z, add_zero]
    calc _ ≤ ∫ _ in (0:ℝ)..(κ * s1), m ^ 2 := by
          refine intervalIntegral.integral_mono_on k0.le (ii _ _) intervalIntegrable_const fun h hh => ?_
          have := M_nn A h1 hh.1
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) m0.le) 2
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have lo : m ^ 3 / (8 * X0) ≤ Φ s0 := by
    have h1 := hr s0 (right_mem_Icc.2 s01)
    set r := m / (2 * X0) with hr'
    have r0 : 0 < r := by positivity
    have rH : r ≤ H := by
      have e1 := big s0 (right_mem_Icc.2 s01)
      have e2 := (M_le A h1 H0.le).trans (mul_le_mul_of_nonneg_right hX0 H0.le)
      rw [hr', div_le_iff₀ (by positivity)]; linarith
    calc _ = ∫ _ in (0:ℝ)..r, (m / 2) ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hr']; field_simp; norm_num
      _ ≤ ∫ h in (0:ℝ)..r, max (m - M s0 h) 0 ^ 2 := by
          refine intervalIntegral.integral_mono_on r0.le intervalIntegrable_const (((cP s0 h1).pow 2).intervalIntegrable _ _) fun h hh => ?_
          have e2 := (M_le A h1 hh.1).trans (mul_le_mul hX0 hh.2 hh.1 X00.le)
          have e3 : X0 * r = m / 2 := by rw [hr']; field_simp
          exact pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by linarith)) 2
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl r0.le rH (ae_of_all _ fun h => sq_nonneg _) (((cP s0 h1).pow 2).intervalIntegrable _ _)
  linarith

set_option maxRecDepth 8000 in
/-- The estimate of `core` is false for `s₀ = q^100`, `s₁ = q^110`, `δ = q^72` and small `q`, if the susceptibilities are nearly of the order `1/s`. -/
theorem asy {κ m c C a : ℝ} (m0 : 0 < m) (c0 : 0 < c) (a0 : 0 < a) : ∀ᶠ q : ℝ in 𝓝[>] 0,
    ¬ m ^ 3 / (8 * (a / q ^ 105)) ≤ m ^ 2 * (κ * q ^ 110) + 2 * (κ * q ^ 100) ^ 2 / (m * c) * (a / q ^ 120 / q ^ 72 + C * q ^ 72 * (a / q ^ 5) * m * (a / q ^ 120) ^ 3 * (κ * q ^ 100)) * q ^ 100 := by
  have t : Tendsto (fun q : ℝ => m ^ 2 * κ * q ^ 5 + 2 * κ ^ 2 / (m * c) * (a * q ^ 3 + C * a * m * a ^ 3 * κ * q ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun q : ℝ => m ^ 2 * κ * q ^ 5 + 2 * κ ^ 2 / (m * c) * (a * q ^ 3 + C * a * m * a ^ 3 * κ * q ^ 2) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  filter_upwards [t.eventually (gt_mem_nhds (by positivity : 0 < m ^ 3 / (8 * a))), self_mem_nhdsWithin] with q hq q0 h
  have q0 : 0 < q := q0
  have e1 : m ^ 3 / (8 * (a / q ^ 105)) = q ^ 105 * (m ^ 3 / (8 * a)) := by field_simp
  have e2 : m ^ 2 * (κ * q ^ 110) + 2 * (κ * q ^ 100) ^ 2 / (m * c) * (a / q ^ 120 / q ^ 72 + C * q ^ 72 * (a / q ^ 5) * m * (a / q ^ 120) ^ 3 * (κ * q ^ 100)) * q ^ 100
      = q ^ 105 * (m ^ 2 * κ * q ^ 5 + 2 * κ ^ 2 / (m * c) * (a * q ^ 3 + C * a * m * a ^ 3 * κ * q ^ 2)) := by field_simp
  rw [e1, e2] at h
  have p := pow_pos q0 105
  generalize q ^ 105 = P at h p
  exact absurd (le_of_mul_le_mul_left h p) (not_le.2 hq)

lemma small_pow {N : ℕ} (hN : N ≠ 0) : Tendsto (fun q : ℝ => q ^ N) (𝓝[>] 0) (𝓝 0) := by
  have := ((continuous_pow (M := ℝ) N).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [zero_pow hN] at this

lemma small_ev (N : ℕ) (hN : N ≠ 0) {S : ℝ} (S0 : 0 < S) : ∀ᶠ q : ℝ in 𝓝[>] 0, q ^ N < S := (small_pow hN).eventually (gt_mem_nhds S0)

set_option maxRecDepth 8000 in
/-- **The magnetization at the critical point is not bounded away from zero.**  There is a sequence of tori, `n → ∞`, with constants that do not depend on `n`.  `χ_n(s, 0)` is at most
`a s^(-21/20)` for large `n`, and the bubbles `B n s` at most `a s^(-1/22)`; here this is needed only for `s = q^100` and `s = q^110`. -/
theorem crit_zero {S C0 c C a : ℝ} (S0 : 0 < S) (C00 : 0 < C0) (c0 : 0 < c) (C1 : 0 ≤ C) (a0 : 0 < a) {M χ χ' D : ℕ → ℝ → ℝ → ℝ} {B : ℕ → ℝ → ℝ} (A : ∀ᶠ n in atTop, Mag S C0 (M n) (χ n) (χ' n) (D n))
    (ineq : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 S, ∀ h, 0 < h → ∀ δ, 0 < δ → δ ≤ 1 → δ * (c * (χ n s h ^ 2 * D n s h) - C * δ * B n s * χ n s 0 ^ 2 * M n s h ^ 2 / h) ≤ -χ' n s h)
    (B0 : ∀ n s, 0 ≤ B n s) (Ba : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 S, ∀ s' ∈ Icc 0 S, s ≤ s' → B n s' ≤ B n s)
    (hX0 : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, χ n (q ^ 100) 0 ≤ a / q ^ 105) (hX : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, χ n (q ^ 110) 0 ≤ a / q ^ 120)
    (hB : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, B n (q ^ 110) ≤ a / q ^ 5) {m : ℝ} (m0 : 0 < m) : ∃ h, 0 < h ∧ ∃ᶠ n in atTop, M n 0 h < m := by
  by_contra H
  push Not at H
  set μ := m / 4 with hμ
  have μ0 : 0 < μ := by positivity
  set κ := 4 * μ * C0 with hκ
  have κ0 : 0 < κ := by positivity
  have small : ∀ᶠ q : ℝ in 𝓝[>] 0, q ^ 100 < S := small_ev 100 (by norm_num) S0
  have one : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := (((asy (κ := κ) (m := μ) (c := c) (C := C) μ0 c0 a0).and (small.and (one.and (hX0.and (hX.and (hB.and self_mem_nhdsWithin))))))).exists
  have q7 : 0 < q := q7
  have s00 : 0 < q ^ 100 := pow_pos q7 _
  have s10 : 0 < q ^ 110 := pow_pos q7 _
  have s01 : q ^ 110 ≤ q ^ 100 := pow_le_pow_of_le_one q7.le q3.le (by norm_num)
  have p1 : 0 < q ^ 72 := pow_pos q7 _
  have p2 : 0 < q ^ 5 := pow_pos q7 _
  have p3 : 0 < q ^ 120 := pow_pos q7 _
  have p4 : 0 < q ^ 105 := pow_pos q7 _
  have p5 : q ^ 72 ≤ 1 := pow_le_one₀ q7.le q3.le
  generalize q ^ 100 = s0 at *
  generalize q ^ 110 = s1 at *
  generalize q ^ 72 = δ at *
  generalize q ^ 5 = β at *
  generalize q ^ 120 = y at *
  generalize q ^ 105 = z at *
  obtain ⟨n, A, i, Ba, x0, x, b, M1, M0⟩ := (A.and (ineq.and (Ba.and (q4.and (q5.and (q6.and ((H (κ * s1) (by positivity)).and (H (κ * s0) (by positivity))))))))).exists
  have r : ∀ s ∈ Icc s1 s0, s ∈ Icc 0 S := fun s hs => ⟨s10.le.trans hs.1, hs.2.trans q2.le⟩
  have r1 := r _ (left_mem_Icc.2 s01)
  have e4 : 4 * μ = m := by rw [hμ]; ring
  refine q1 (core A s10 s01 q2 κ0 μ0 c0 C1 p1 (by positivity : 0 ≤ a / β) x x0 (by positivity) (fun s hs => ?_) ?_ fun s hs h h0 => ?_)
  · exact keep A (r s hs) (by positivity) μ0 (by rw [e4]; exact M0) (by rw [← hκ]; exact mul_le_mul_of_nonneg_left hs.2 κ0.le)
  · exact keep A r1 (by positivity) μ0 (by rw [e4]; exact M1) (by rw [← hκ])
  · have rs := r s hs
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) p1.le) (i s rs h h0 δ p1 p5)
    have x1 : χ n s 0 ≤ a / y := (A.anti _ r1 s rs hs.1).trans x
    have b1 : B n s ≤ a / β := (Ba _ r1 s rs hs.1).trans b
    have x2 := A.chi0 s rs 0 le_rfl
    have b2 := B0 n s
    gcongr

end DSTriviality.MagCore
