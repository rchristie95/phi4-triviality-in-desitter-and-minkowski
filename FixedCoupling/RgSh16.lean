import FixedCoupling.RgSh13
import FixedCoupling.RgSh14
import FixedCoupling.RgSh15

/-!
# Package S1, part 6: the three cases on the torus, for sequences where the regime is known

`sh1_case1` : `τ → τ' < 1` gives Case 1 with `M² = 2(1-τ')`.
`sh1_light` : if `S → ∞` and the moments of `d_n X` converge to those of `π`, then `bx_JLim` with `π`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

section
variable {T : bx_Fam} {g νc r cg K : ℝ} (hg : 0 < g) (R : sh_SDFacts T g νc r cg K) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
include hg R a0 ha

/-- `S → r 𝗏 / (2(1-τ))`. -/
theorem sh1_S_lim (t0 : ∀ n, 0 ≤ t n) {τ : ℝ} (h1 : τ < 1) (ht : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) :
    Tendsto (fun n => (T.sys g νc (a n) (t n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := by
  have Ps := fun n => sh1_prob T hg νc (a n) (t n)
  have h := (R.modesM τ h1 1 sh1_smooth_one 1 (fun _ => 1) (fun _ => sh1_smooth_one) a t a0 ha t0 ht).add_const (r * sh_soboB (2 * (1 - τ)) 1 1)
  simp only [Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_add_cancel, zero_add] at h
  have e : bx_sobo (2 * (1 - τ)) (fun p : S4 => (1 : C(S4, ℝ)) p) = bx_vv / (2 * (1 - τ)) := bx_sobo_one (by linarith)
  rw [sh1_soboB_self, e, ← mul_div_assoc] at h
  refine h.congr fun n => ?_
  unfold bx_Sys.S
  exact integral_congr_ae (ae_of_all _ fun o => (sq _).symm)

/-- **Case 1.** -/
theorem sh1_case1 (t0 : ∀ n, 0 ≤ t n) {τ : ℝ} (h1 : τ < 1) (ht : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) :
    bx_Case1 r (2 * (1 - τ)) fun n => T.sys g νc (a n) (t n) := by
  have Ps := fun n => sh1_prob T hg νc (a n) (t n)
  refine ⟨sh1_S_lim hg R a0 ha t0 h1 ht, fun k h hh => ?_⟩
  refine sh1_jlim inferInstance bx_exp_dirac Ps (fun n => sh1_meas T _ _ _) (fun n => sh1_am T hg _ _ _) (fun n v => sh1_fld_sum T _ _ _ v h) (Matrix.of fun i j => r * sh_soboB (2 * (1 - τ)) (h i) (h j)) (fun e => ?_) (fun v => ?_) fun e m i p => ?_
  · simp only [Pi.zero_apply, zero_mul, integral_const, probReal_univ, one_smul, integral_dirac]; exact tendsto_const_nhds
  · have sm := sh1_smooth_sum v hh
    have l := (R.modesM τ h1 _ sm 1 (fun _ => ∑ i, v i • h i) (fun _ => sm) a t a0 ha t0 ht).add_const (r * sh_soboB (2 * (1 - τ)) (∑ i, v i • h i) (∑ i, v i • h i))
    simp only [Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_add_cancel, zero_add] at l
    rw [sh1_soboB_self] at l
    exact l.congr fun n => integral_congr_ae (ae_of_all _ fun o => (sq _).symm)
  · rcases Nat.eq_zero_or_pos e with rfl | e0
    · have l := R.modesM τ h1 (h i) (hh i) m (fun j => h (p j)) (fun j => hh _) a t a0 ha t0 ht
      simp only [pow_zero, one_mul, Matrix.of_apply]
      refine l.congr fun n => ?_
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    · simp only [Pi.zero_apply, zero_mul, zero_pow e0.ne', integral_zero, mul_zero, Finset.sum_const_zero, sub_zero]
      exact tendsto_const_nhds

/-- **Cases 2 and 3, joint laws.** -/
theorem sh1_light (ht : ∀ n, t n ∈ Set.Icc 0 (T.t1 (a n))) (hS : Tendsto (fun n => (T.sys g νc (a n) (t n)).S) atTop atTop) {d : ℕ → ℝ} {θ : ℝ}
    (hd : Tendsto (fun n => d n * √(T.sys g νc (a n) (t n)).S) atTop (𝓝 θ)) {π : Measure ℝ} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (C0 : ∀ e : ℕ, Tendsto (fun n => ∫ o, (d n * (T.sys g νc (a n) (t n)).fld 1 o) ^ e ∂(T.sys g νc (a n) (t n)).P) atTop (𝓝 (∫ y, y ^ e ∂π)))
    {k : ℕ} {h : Fin k → C(S4, ℝ)} (hh : ∀ i, bx_Smooth (h i) ∧ ∫ p, h i p ∂area = 0) : bx_JLim (fun n => T.sys g νc (a n) (t n)) d π r 0 h := by
  have Ps := fun n => sh1_prob T hg νc (a n) (t n)
  refine sh1_jlim hπ eπ Ps (fun n => sh1_meas T _ _ _) (fun n => sh1_am T hg _ _ _) (fun n v => sh1_fld_sum T _ _ _ v h) (Matrix.of fun i j => r * sh_soboB 0 (h i) (h j)) C0 (fun v => ?_) fun e m i p => ?_
  · have sm := sh1_smooth_sum v fun i => (hh i).1
    have z : ∫ p, (∑ i, v i • h i : C(S4, ℝ)) p ∂area = 0 := by
      simp only [sum_apply, smul_apply, smul_eq_mul]
      rw [integral_finsetSum _ fun i _ => (c_intg (h i).continuous).const_mul (v i)]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hh i).2, mul_zero]
    have l := (R.modes0 _ sm z 0 1 (fun _ => ∑ i, v i • h i) (fun _ => ⟨sm, z⟩) a t a0 ha ht hS).add_const (r * sh_soboB 0 (∑ i, v i • h i) (∑ i, v i • h i))
    simp only [Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_add_cancel, zero_add, pow_zero] at l
    rw [sh1_soboB_self] at l
    exact l.congr fun n => integral_congr_ae (ae_of_all _ fun o => (sq _).symm)
  · have l := (hd.pow e).mul (R.modes0 (h i) (hh i).1 (hh i).2 e m (fun j => h (p j)) (fun j => hh _) a t a0 ha ht hS)
    rw [mul_zero] at l
    refine l.congr' ?_
    filter_upwards [hS.eventually_gt_atTop 0] with n hn
    have q0 : √(T.sys g νc (a n) (t n)).S ≠ 0 := (Real.sqrt_pos.2 hn).ne'
    have key : ∀ F : (T.sys g νc (a n) (t n)).Ω → ℝ, (d n * √(T.sys g νc (a n) (t n)).S) ^ e * ∫ o, ((T.sys g νc (a n) (t n)).fld 1 o / √(T.sys g νc (a n) (t n)).S) ^ e * F o ∂(T.sys g νc (a n) (t n)).P
        = ∫ o, (d n * (T.sys g νc (a n) (t n)).fld 1 o) ^ e * F o ∂(T.sys g νc (a n) (t n)).P := fun F => by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun o => ?_)
      dsimp only
      rw [← mul_assoc, ← mul_pow]; congr 2; field_simp
    have e1 : ∀ o, (T.sys g νc (a n) (t n)).fld (h i) o * ((T.sys g νc (a n) (t n)).fld 1 o / √(T.sys g νc (a n) (t n)).S) ^ e * ∏ j, (T.sys g νc (a n) (t n)).fld (h (p j)) o
        = ((T.sys g νc (a n) (t n)).fld 1 o / √(T.sys g νc (a n) (t n)).S) ^ e * ((T.sys g νc (a n) (t n)).fld (h i) o * ∏ j, (T.sys g νc (a n) (t n)).fld (h (p j)) o) := fun o => by ring
    simp only [e1]
    rw [mul_sub, key, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, ← key]; ring
end
end Rg
