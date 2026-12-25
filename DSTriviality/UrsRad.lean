module

public import DSTriviality.UrsMono
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# When the inverse of a power series converges at one

`inv_sum`: let `c` be entire, real and at least `m > 0` on `[0, 1]`, and let the power series of `1/c` at zero have coefficients `≥ 0`.  Then the sum of these coefficients is finite.
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexOrder

namespace DSTriviality.Urs

/-- The Taylor series at zero. -/
noncomputable def tay (c : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv n c 0 / (n.factorial : ℂ)

lemma tay_mul {c d : ℂ → ℂ} (hc : ContDiffAt ℂ ⊤ c 0) (hd : ContDiffAt ℂ ⊤ d 0) : tay (fun z => c z * d z) = tay c * tay d := by
  ext n
  unfold tay
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  have := iteratedDeriv_fun_mul (n := n) (x := (0 : ℂ)) (hc.of_le le_top) (hd.of_le le_top)
  rw [this, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  have a : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have b : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have e : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  field_simp

lemma tay_one : tay (fun _ => 1) = 1 := by
  ext n; unfold tay
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, iteratedDeriv_const]
  split_ifs with h
  · subst h; simp
  · simp

lemma tay_congr {c d : ℂ → ℂ} (h : c =ᶠ[𝓝 0] d) : tay c = tay d := by
  ext n; unfold tay; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, h.iteratedDeriv_eq]

variable {c : ℂ → ℂ} {q : PowerSeries ℂ}

/-- The power series of `1/c` in a ball without zeros. -/
lemma inv_has (dc : Differentiable ℂ c) (hq : tay c * q = 1) {r : ℝ} (r0 : 0 < r) (nz : ∀ z ∈ Metric.ball (0 : ℂ) r, c z ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n => PowerSeries.coeff n q * z ^ n) (c z)⁻¹ := by
  have di : DifferentiableOn ℂ (fun z => (c z)⁻¹) (Metric.ball 0 r) := dc.differentiableOn.inv nz
  have mem : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 r0
  have e : tay (fun z => (c z)⁻¹) = q := by
    have h1 : tay c * tay (fun z => (c z)⁻¹) = 1 := by
      rw [← tay_mul dc.contDiff.contDiffAt ((di.contDiffOn Metric.isOpen_ball).contDiffAt mem), ← tay_one]
      refine tay_congr ?_
      filter_upwards [mem] with w hw
      exact mul_inv_cancel₀ (nz w hw)
    calc _ = tay c * q * tay (fun z => (c z)⁻¹) := by rw [hq, one_mul]
      _ = tay c * tay (fun z => (c z)⁻¹) * q := by ring
      _ = q := by rw [h1, one_mul]
  have h := Complex.hasSum_taylorSeries_on_ball di hz
  refine (Eq.to_iff (congrArg (HasSum · _) (funext fun n => ?_))).1 h
  rw [← e]; unfold tay
  rw [PowerSeries.coeff_mk, sub_zero, smul_eq_mul, smul_eq_mul]; ring

theorem inv_sum (dc : Differentiable ℂ c) (hq : tay c * q = 1) (q0 : ∀ n, 0 ≤ PowerSeries.coeff n q) {m : ℝ} (m0 : 0 < m) (hm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ r : ℝ, m ≤ r ∧ c s = r) :
    Summable fun n => ‖PowerSeries.coeff n q‖ := by
  have re : ∀ n, PowerSeries.coeff n q = ((‖PowerSeries.coeff n q‖ : ℝ) : ℂ) := fun n => (Complex.norm_of_nonneg' (q0 n)).symm
  -- a lower bound in a ball without zeros
  have low : ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ z ∈ Metric.ball (0 : ℂ) r, c z ≠ 0) → ∀ s : ℝ, 0 ≤ s → s < r → HasSum (fun n => ‖PowerSeries.coeff n q‖ * s ^ n) (‖c s‖⁻¹) ∧ ‖c s‖⁻¹ ≤ m⁻¹ := fun r r0 r1 nz s s0 hs => by
    obtain ⟨a, a1, a2⟩ := hm s s0 (hs.le.trans r1)
    have h := inv_has dc hq r0 nz (z := (s : ℂ)) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg s0]; exact hs)
    have ap : 0 < a := m0.trans_le a1
    rw [a2, Complex.norm_real, Real.norm_of_nonneg ap.le]
    refine ⟨?_, inv_anti₀ m0 a1⟩
    rw [a2, ← Complex.ofReal_inv] at h
    refine Complex.hasSum_ofReal.1 ((Eq.to_iff (congrArg (HasSum · _) (funext fun n => ?_))).1 h)
    rw [Complex.ofReal_mul, ← re, Complex.ofReal_pow]
  have bd : ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ z ∈ Metric.ball (0 : ℂ) r, c z ≠ 0) → ∀ z ∈ Metric.ball (0 : ℂ) r, m ≤ ‖c z‖ := fun r r0 r1 nz z hz => by
    have zr : ‖z‖ < r := mem_ball_zero_iff.1 hz
    obtain ⟨h1, h2⟩ := low r r0 r1 nz ‖z‖ (norm_nonneg _) zr
    have h := inv_has dc hq r0 nz hz
    have k : ‖(c z)⁻¹‖ ≤ ‖c (‖z‖ : ℝ)‖⁻¹ := by
      rw [← h.tsum_eq, ← h1.tsum_eq]
      have e : ∀ n, ‖PowerSeries.coeff n q * z ^ n‖ = ‖PowerSeries.coeff n q‖ * ‖z‖ ^ n := fun n => by rw [norm_mul, norm_pow]
      have s : Summable fun n => ‖PowerSeries.coeff n q * z ^ n‖ := by simp only [e]; exact h1.summable
      exact (norm_tsum_le_tsum_norm s).trans (le_of_eq (tsum_congr e))
    rw [norm_inv] at k
    exact (inv_le_inv₀ (norm_pos_iff.2 (nz z hz)) m0).1 (k.trans h2)
  have c00 : c 0 ≠ 0 := by
    obtain ⟨a, a1, a2⟩ := hm 0 le_rfl zero_le_one
    rw [Complex.ofReal_zero] at a2
    rw [a2]; exact Complex.ofReal_ne_zero.2 (m0.trans_le a1).ne'
  -- no zeros in the closed unit ball
  have nz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, c z ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw, hw0⟩ := hc
    have K : IsCompact (Metric.closedBall (0 : ℂ) 1 ∩ c ⁻¹' {0}) := (isCompact_closedBall 0 1).inter_right (isClosed_singleton.preimage dc.continuous)
    obtain ⟨z0, ⟨h1, h2⟩, h3⟩ := K.exists_isMinOn ⟨w, hw, hw0⟩ continuous_norm.continuousOn
    have h2 : c z0 = 0 := h2
    have r0 : 0 < ‖z0‖ := norm_pos_iff.2 fun e => c00 (e ▸ h2)
    have r1 : ‖z0‖ ≤ 1 := mem_closedBall_zero_iff.1 h1
    have B := bd ‖z0‖ r0 r1 fun z hz hz0 => by
      have a := mem_ball_zero_iff.1 hz
      exact absurd (h3 ⟨mem_closedBall_zero_iff.2 (a.le.trans r1), hz0⟩) (not_le.2 a)
    have t : Tendsto (fun t : ℝ => ‖c ((t : ℂ) * z0)‖) (𝓝[<] 1) (𝓝 ‖c z0‖) := by
      have : Continuous fun t : ℝ => ‖c ((t : ℂ) * z0)‖ := (dc.continuous.comp (by fun_prop)).norm
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    have : m ≤ ‖c z0‖ := by
      refine ge_of_tendsto t ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      refine B _ (mem_ball_zero_iff.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_lt_of_lt_one_left r0 ht.2
    rw [h2, norm_zero] at this
    linarith
  refine summable_of_sum_range_le (c := m⁻¹) (fun n => norm_nonneg _) fun N => ?_
  have t : Tendsto (fun s : ℝ => ∑ n ∈ range N, ‖PowerSeries.coeff n q‖ * s ^ n) (𝓝[<] 1) (𝓝 (∑ n ∈ range N, ‖PowerSeries.coeff n q‖)) := by
    have : Continuous fun s : ℝ => ∑ n ∈ range N, ‖PowerSeries.coeff n q‖ * s ^ n := by fun_prop
    have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using this
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
  obtain ⟨h1, h2⟩ := low 1 one_pos le_rfl (fun z hz => nz z (Metric.ball_subset_closedBall hz)) s hs.1.le hs.2
  exact (sum_le_hasSum _ (fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.1.le _)) h1).trans h2

end DSTriviality.Urs
