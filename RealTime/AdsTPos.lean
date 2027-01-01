import RealTime.AdsTHalf

/-!
# Strict positivity

`covD_pos`: if `g > 0` is continuous on `(1, ∞)` and `covD g` satisfies `HalfCov`, then `covD g (θ f) f > 0` for every test function `f ≥ 0`, `f ≠ 0`, at positive times.
`self_pos`: for such a covariance also `C f f > 0` for every `f ≥ 0`, `f ≠ 0`.
-/

open Filter Topology MeasureTheory
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-- Cutting off a test function near time zero. -/
lemma exists_late {f : HTest} (h0 : ∀ y, 0 ≤ f.1 y) (hp : PosT f) (ne : ∃ y, f.1 y ≠ 0) :
    ∃ (k : HTest) (δ : ℝ), 0 < δ ∧ (∀ y, 0 ≤ k.1 y) ∧ (∀ y, k.1 y ≤ f.1 y) ∧ (∃ y, k.1 y ≠ 0) ∧ ∀ y ∈ tsupport k.1, δ ≤ y 0 := by
  obtain ⟨p, hp0⟩ := ne
  set δ := p 0 / 2
  have d0 : 0 < δ := half_pos (hp p hp0)
  set q : (Fin 4 → ℝ) → ℝ := fun y => max 0 (min 1 (y 0 / δ - 1)) with hq
  have qc : Continuous q := by fun_prop
  have q1 : ∀ y, 0 ≤ q y ∧ q y ≤ 1 := fun y => ⟨le_max_left (0 : ℝ) _, max_le (zero_le_one' ℝ) (min_le_left (1 : ℝ) _)⟩
  have qp : q p = 1 := by
    have : p 0 / δ - 1 = 1 := by
      have : p 0 = 2 * δ := by simp only [δ]; ring
      rw [this]; field_simp; norm_num
    simp only [hq, this]; simp
  let k : HTest := ⟨⟨⟨fun y => q y * f.1 y, qc.mul f.1.continuous⟩, f.1.hasCompactSupport.mul_left⟩, by
    change tsupport (fun y => q y * f.1 y) ⊆ _
    exact (tsupport_mul_subset_right (f := q) (g := f.1)).trans f.2⟩
  have kv : ∀ y, k.1 y = q y * f.1 y := fun _ => rfl
  refine ⟨k, δ, d0, fun y => mul_nonneg (q1 y).1 (h0 y), fun y => mul_le_of_le_one_left (h0 y) (q1 y).2, ⟨p, by rw [kv, qp, one_mul]; exact hp0⟩, ?_⟩
  have c : IsClosed {y : Fin 4 → ℝ | δ ≤ y 0} := isClosed_le continuous_const (continuous_apply _)
  refine fun y hy => closure_minimal (fun y hy => ?_) c hy
  have : q y ≠ 0 := left_ne_zero_of_mul (show q y * f.1 y ≠ 0 from hy)
  by_contra k
  refine this (max_eq_left ((min_le_right _ _).trans ?_))
  have : y 0 / δ < 1 := (div_lt_one d0).2 (not_le.1 k)
  linarith

lemma coshD_gt {x y : Fin 4 → ℝ} (hx : 0 < x 3) (hy : 0 < y 3) (h : x ≠ y) : 1 < coshD x y := by
  have : 0 < ∑ i, (x i - y i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos_of_ne (sub_ne_zero.2 hi)⟩
  unfold coshD
  have : 0 < (∑ i, (x i - y i) ^ 2) / (2 * x 3 * y 3) := by positivity
  linarith
where
  pow_pos_of_ne {a : ℝ} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- Monotonicity. -/
lemma HalfCov.mono {C : HTest → HTest → ℝ} (h : HalfCov C) {f g k : HTest} (g0 : ∀ y, 0 ≤ g.1 y) (le : ∀ y, k.1 y ≤ f.1 y) : C k g ≤ C f g := by
  have := h.pos (f - k) g (fun y => by rw [sub_val]; linarith [le y]) g0
  rw [sub_l h] at this; linarith

theorem covD_pos {g : ℝ → ℝ} (gc : ∀ c, 1 < c → ContinuousAt g c) (gp : ∀ c, 1 < c → 0 < g c) (hC : HalfCov (covD g)) {f : HTest} (h0 : ∀ y, 0 ≤ f.1 y) (hp : PosT f) (ne : ∃ y, f.1 y ≠ 0) :
    0 < covD g (trefl f) f := by
  obtain ⟨k, δ, d0, k0, kf, ⟨p, hp0⟩, ks⟩ := exists_late h0 hp ne
  have r0 : ∀ y, 0 ≤ (trefl k).1 y := fun y => by rw [trefl_val]; exact k0 _
  have le1 := hC.mono (f := trefl f) (g := f) (k := trefl k) h0 fun y => by rw [trefl_val, trefl_val]; exact kf _
  have le2 := hC.mono (f := f) (g := trefl k) (k := k) r0 kf
  rw [hC.symm, hC.symm f] at le2
  refine lt_of_lt_of_le ?_ (le2.trans le1)
  have hk : ∀ y ∈ tsupport (trefl k).1, y 0 ≤ -δ := fun y hy => by
    have c : IsClosed {y : Fin 4 → ℝ | y 0 ≤ -δ} := isClosed_le (continuous_apply _) continuous_const
    refine closure_minimal (fun y hy => ?_) c hy
    have hy : (trefl k).1 y ≠ 0 := hy
    rw [trefl_val] at hy
    have := ks _ (subset_tsupport _ hy)
    rw [Function.update_self] at this
    change y 0 ≤ -δ; linarith
  set D := dens g (trefl k).1 k.1 with hD
  have sD : Function.support D ⊆ tsupport (trefl k).1 ×ˢ tsupport k.1 := fun z hz => by
    have h1 : (trefl k).1 z.1 * k.1 z.2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h1), subset_tsupport _ (right_ne_zero_of_mul h1)⟩
  have tD : tsupport D ⊆ tsupport (trefl k).1 ×ˢ tsupport k.1 := closure_minimal sD ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have cs : HasCompactSupport D := HasCompactSupport.of_support_subset_isCompact ((trefl k).1.hasCompactSupport.isCompact.prod k.1.hasCompactSupport.isCompact) sD
  have gt : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), z ∈ tsupport (trefl k).1 ×ˢ tsupport k.1 → 0 < z.1 3 ∧ 0 < z.2 3 ∧ 1 < coshD z.1 z.2 := fun z hz => by
    have a : 0 < z.1 3 := (trefl k).2 hz.1
    have b : 0 < z.2 3 := k.2 hz.2
    refine ⟨a, b, coshD_gt a b fun e => ?_⟩
    have h1 := hk _ hz.1
    have h2 := ks _ hz.2
    rw [e] at h1; linarith
  have Dc : Continuous D := continuous_of_tsupport fun z hz => by
    obtain ⟨a, b, c⟩ := gt z (tD hz)
    have c1 : ContinuousAt (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => coshD z.1 z.2) z := by
      have n1 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ∑ i, (z.1 i - z.2 i) ^ 2 := by fun_prop
      have n2 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => 2 * z.1 3 * z.2 3 := by fun_prop
      have n3 : 2 * z.1 3 * z.2 3 ≠ 0 := by positivity
      exact continuousAt_const.add (n1.continuousAt.div n2.continuousAt n3)
    have c2 : ContinuousAt (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => g (coshD z.1 z.2)) z := ContinuousAt.comp (f := fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => coshD z.1 z.2) (gc _ c) c1
    have c3 : ContinuousAt (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹) z := by
      have n1 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.1 3 ^ 4 := by fun_prop
      have n2 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.2 3 ^ 4 := by fun_prop
      exact (n1.continuousAt.inv₀ (pow_pos a 4).ne').mul (n2.continuousAt.inv₀ (pow_pos b 4).ne')
    have c4 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (trefl k).1 z.1 * k.1 z.2 := ((trefl k).1.continuous.comp continuous_fst).mul (k.1.continuous.comp continuous_snd)
    exact (c4.continuousAt.mul c2).mul c3
  have D0 : 0 ≤ D := fun z => by
    by_cases hz : z ∈ tsupport (trefl k).1 ×ˢ tsupport k.1
    · obtain ⟨a, b, c⟩ := gt z hz
      have := gp _ c
      have := r0 z.1
      have := k0 z.2
      change 0 ≤ (trefl k).1 z.1 * k.1 z.2 * g (coshD z.1 z.2) * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹)
      positivity
    · exact (Function.notMem_support.1 fun h => hz (sD h)).ge
  have q : (trefl k).1 (Function.update p 0 (-p 0)) = k.1 p := by rw [trefl_val]; simp
  refine Dc.integral_pos_of_hasCompactSupport_nonneg_ne_zero cs D0 (x := (Function.update p 0 (-p 0), p)) ?_
  have m : ((Function.update p 0 (-p 0), p) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈ tsupport (trefl k).1 ×ˢ tsupport k.1 := ⟨subset_tsupport _ (by rw [Function.mem_support, q]; exact hp0), subset_tsupport _ hp0⟩
  obtain ⟨a, b, c⟩ := gt _ m
  have := gp _ c
  have a : 0 < Function.update p 0 (-p 0) 3 := a
  have b : 0 < p 3 := b
  change (trefl k).1 _ * k.1 p * g _ * ((Function.update p 0 (-p 0) 3 ^ 4)⁻¹ * (p 3 ^ 4)⁻¹) ≠ 0
  rw [q]; positivity

/-- A translate at positive times. -/
lemma exists_pos_slide (f : HTest) : ∃ t : ℝ, PosT (slide (tvec t) f) := by
  obtain ⟨r, r0, h⟩ := exists_sup f
  refine ⟨r + 1, fun y hy => ?_⟩
  have := (h _ hy).1
  have a := (norm_le_pi_norm (y - hvec (tvec (r + 1))) 0).trans this
  rw [Pi.sub_apply, hvec_time, tvec_self, Real.norm_eq_abs] at a
  linarith [(abs_le.1 a).1]

theorem self_pos {C : HTest → HTest → ℝ} (h : HalfCov C) (pp : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → (∃ y, f.1 y ≠ 0) → 0 < C (trefl f) f) {f : HTest} (h0 : ∀ y, 0 ≤ f.1 y) (ne : ∃ y, f.1 y ≠ 0) :
    0 < C f f := by
  obtain ⟨t, ht⟩ := exists_pos_slide f
  obtain ⟨y, hy⟩ := ne
  have a := pp _ (fun y => by rw [slide_val]; exact h0 _) ht ⟨y + hvec (tvec t), by rw [slide_val, add_sub_cancel_right]; exact hy⟩
  have b := cov_le h (trefl (slide (tvec t) f)) (slide (tvec t) f)
  rw [refl_inv h, h.transl] at b
  linarith

end RealTime.AdsT
