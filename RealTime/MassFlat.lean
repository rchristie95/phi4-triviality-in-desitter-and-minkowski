import DSTriviality.SphRot
import DSTriviality.BridgeCrit
import DSTriviality.StatementSmallCoupling
/-!
# A test function of `ℝ⁴` as a function on the sphere

`lift_test`: for `f` continuous with compact support there is a continuous `h` on the sphere with `Ω(y)³ h(stereo y) = f y`.  Its covariance is the one of the massless field on `ℝ⁴`.
-/
open MeasureTheory Filter Topology
namespace RealTime.Mass
open FlatTriviality DSTriviality DSTriviality.S4

/-- The coordinates of a point of the sphere. -/
noncomputable def co (p : FlatTriviality.S4) : Fin 4 → ℝ := fun i => (p : FlatTriviality.R5) i.succ / (1 + (p : FlatTriviality.R5) 0)

lemma sp_zero (y : Fin 4 → ℝ) : (sp y : FlatTriviality.R5) 0 = W y - 1 := rfl

lemma co_sp (y : Fin 4 → ℝ) : co (sp y) = y := by
  have h := W_pos y
  ext i
  unfold co
  rw [sp_zero, add_sub_cancel]
  have e : (sp y : FlatTriviality.R5) i.succ = W y * y i := by fin_cases i <;> rfl
  rw [e]
  field_simp

lemma sph_sum (p : FlatTriviality.S4) : (p : FlatTriviality.R5) 0 ^ 2 + ∑ i : Fin 4, (p : FlatTriviality.R5) i.succ ^ 2 = 1 := by
  have h : ‖(p : FlatTriviality.R5)‖ = 1 := by simp
  have h2 := EuclideanSpace.norm_sq_eq (p : FlatTriviality.R5)
  rw [h, Fin.sum_univ_succ] at h2
  simpa using h2.symm

/-- **The lift.** -/
theorem lift_test (f : Test) : ∃ h : C(FlatTriviality.S4, ℝ), ∀ y, W y ^ 3 * h (sp y) = f y := by
  obtain ⟨B, hB⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have out : ∀ y : Fin 4 → ℝ, 4 * B ^ 2 < ∑ i, y i ^ 2 → f y = 0 := fun y hy => by
    by_contra k
    have m : y ∈ tsupport f := subset_tsupport f k
    have := hB m
    rw [mem_closedBall_zero_iff] at this
    have h1 : ∀ i, y i ^ 2 ≤ B ^ 2 := fun i => by
      have := (norm_le_pi_norm y i).trans this
      rw [Real.norm_eq_abs] at this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [Fin.sum_univ_four] at hy
    linarith [h1 0, h1 1, h1 2, h1 3]
  refine ⟨⟨fun p => f (co p) / (1 + (p : FlatTriviality.R5) 0) ^ 3, ?_⟩, fun y => ?_⟩
  swap
  · have h := W_pos y
    rw [ContinuousMap.coe_mk, co_sp, sp_zero, add_sub_cancel]
    field_simp
  have c0 : ∀ i : Fin 5, Continuous fun p : FlatTriviality.S4 => (p : FlatTriviality.R5) i := fun i => by fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h0 : 1 + (p : FlatTriviality.R5) 0 = 0
  · have ev : ∀ᶠ q : FlatTriviality.S4 in 𝓝 p, (1 + (q : FlatTriviality.R5) 0) * (4 * B ^ 2 + 1) < 2 := by
      have c : ContinuousAt (fun q : FlatTriviality.S4 => (1 + (q : FlatTriviality.R5) 0) * (4 * B ^ 2 + 1)) p := ((continuous_const.add (c0 0)).mul continuous_const).continuousAt
      exact c.eventually_lt_const (by dsimp only; rw [h0, zero_mul]; norm_num)
    have z : ∀ᶠ q : FlatTriviality.S4 in 𝓝 p, (0 : ℝ) = f (co q) / (1 + (q : FlatTriviality.R5) 0) ^ 3 := by
      filter_upwards [ev] with q hq
      have s := sph_sum q
      set u := (q : FlatTriviality.R5) 0 with hu
      have n0 : 0 ≤ ∑ i : Fin 4, (q : FlatTriviality.R5) i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have u0 : 0 ≤ 1 + u := by nlinarith
      rcases u0.eq_or_lt with u1 | u1
      · rw [← u1]; simp
      · rw [out, zero_div]
        have e : ∑ i, co q i ^ 2 = (∑ i : Fin 4, (q : FlatTriviality.R5) i.succ ^ 2) / (1 + u) ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by unfold co; rw [div_pow]
        have e2 : ∑ i : Fin 4, (q : FlatTriviality.R5) i.succ ^ 2 = (1 - u) * (1 + u) := by linarith
        rw [e, e2, lt_div_iff₀ (by positivity)]
        nlinarith
    exact (tendsto_const_nhds.congr' z).trans (by dsimp only; rw [h0]; simp)
  · refine ContinuousAt.div ?_ ((continuous_const.add (c0 0)).pow 3).continuousAt (pow_ne_zero 3 h0)
    refine f.continuous.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    exact (c0 _).continuousAt.div (continuous_const.add (c0 0)).continuousAt h0

/-- The covariance of the lift. -/
theorem lift_cov {f : Test} {h : C(FlatTriviality.S4, ℝ)} (H : ∀ y, W y ^ 3 * h (sp y) = f y) : greenCov h h = masslessCov f f := by
  unfold greenCov masslessCov
  rw [chart_cov]
  simp only [H]
  rw [Flat.kmu_int, ← integral_const_mul]
  congr 1
  ext z; ring

/-- The average over the sphere of the lift. -/
theorem lift_field {f : Test} {h : C(FlatTriviality.S4, ℝ)} (H : ∀ y, W y ^ 3 * h (sp y) = f y) (a : ℝ) (φ : Site → ℝ) : sphField a h φ = ∑' x : Site, f (fun i => a * x i) * φ x := by
  unfold sphField
  exact tsum_congr fun x => by rw [← H]; rfl
end RealTime.Mass
