import FixedCoupling.RgSmcC8
import FixedCoupling.RgSmbA19
/-!
# Prop. A, part C32: moments of linear forms of the pair (spins, noise)
-/
open MeasureTheory Filter Topology Finset FlatTriviality ProbabilityTheory
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- A linear form of the spins and the noise. -/
noncomputable def smc_jl (F : sm_Fam) (a : ℝ) (c h : F.Site a → ℝ) (o : F.Fld a × EuclideanSpace ℝ (F.Site a)) : ℝ := ∑ u, (√(F.ra a))⁻¹ * c u * o.1 u + ∑ x, h x * o.2 x
/-- Its variance bound. -/
noncomputable def smc_JV (F : sm_Fam) (a t : ℝ) (c h : F.Site a → ℝ) : ℝ := a ^ 2 * (∑ u, ∑ v, |c u| * F.G2 a t u v * |c v|) + |∑ x, ∑ y, h x * F.DD a x y * h y|
/-- The joint law. -/
noncomputable def smc_jP (F : sm_Fam) (a t : ℝ) : Measure (F.Fld a × EuclideanSpace ℝ (F.Site a)) := (F.mu a t).prod (st_P (F.DD a))

lemma smc_jP_prob (B : sm_Base F) : IsProbabilityMeasure (smc_jP F a t) := by
  have := (sm_mu_new B a t).prob
  have := (nw_wick_gauss (F.DD a)).prob
  unfold smc_jP
  change IsProbabilityMeasure ((F.mu a t).prod (multivariateGaussian 0 (F.DD a)))
  infer_instance

lemma smc_jm (B : sm_Base F) (r0 : 0 < F.ra a) (a0 : 0 < a) (hD : (F.DD a).PosSemidef) (c h : F.Site a → ℝ) (p : ℕ) : ∫ o, smc_jl F a c h o ^ (2 * p) ∂smc_jP F a t ≤ ((2 * p - 1)‼ : ℝ) * smc_JV F a t c h ^ p := by
  have hW := (nw_wick_gauss (F.DD a)).lin (s := fun _ : ℕ => univ) (w := fun _ => h)
  have key := nw_local_mom (sm_mu_new B a t) hW univ (fun u => (√(F.ra a))⁻¹ * c u) (M := smc_JV F a t c h) ?_ (2 * p)
  · rw [ite_eq_left (even_two_mul p), Nat.mul_div_cancel_left p two_pos] at key
    exact (le_abs_self _).trans key
  · refine le_of_eq ?_
    change _ + |∫ ω, nw_Y (fun (v : F.Site a) (x : EuclideanSpace ℝ (F.Site a)) => x v) (fun _ : ℕ => univ) (fun _ => h) 0 ω * nw_Y (fun (v : F.Site a) (x : EuclideanSpace ℝ (F.Site a)) => x v) (fun _ : ℕ => univ) (fun _ => h) 0 ω ∂multivariateGaussian 0 (F.DD a)| = _
    rw [nw_two_lin (nw_wick_gauss (F.DD a)).int]
    simp only [nw_cov_gauss hD]
    unfold smc_JV sm_Fam.G2
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 r0))]
      have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
      calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (|c u| * |c v| * ∫ ω, ω u * ω v ∂F.mu a t) := by ring
        _ = _ := by rw [this]; field_simp
    · congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma smc_ji {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [SFinite P] [SFinite Q] {f : Ω → ℝ} {g : Ω' → ℝ} (hf : ∀ n : ℕ, Integrable (fun x => f x ^ n) P) (hg : ∀ n : ℕ, Integrable (fun x => g x ^ n) Q) (n : ℕ) :
    Integrable (fun o : Ω × Ω' => (f o.1 + g o.2) ^ n) (P.prod Q) := by
  simp only [add_pow]
  exact integrable_finsetSum _ fun i _ => ((hf i).mul_prod (hg (n - i))).mul_const _

lemma smc_jint (B : sm_Base F) (c h : F.Site a → ℝ) (n : ℕ) : Integrable (fun o => smc_jl F a c h o ^ n) (smc_jP F a t) := by
  have := (sm_mu_new B a t).prob
  have := (nw_wick_gauss (F.DD a)).prob
  have h1 := (sm_mu_new B a t).int.lin (s := fun _ : Unit => univ) (w := fun _ u => (√(F.ra a))⁻¹ * c u)
  have h2 := (nw_wick_gauss (F.DD a)).int.lin (s := fun _ : Unit => univ) (w := fun _ => h)
  exact smc_ji (f := fun f : F.Fld a => ∑ u, (√(F.ra a))⁻¹ * c u * f u) (g := fun ξ : EuclideanSpace ℝ (F.Site a) => ∑ x, h x * ξ x) (fun n => by simpa [nw_Y] using h1 n fun _ => ()) (fun n => by simpa [nw_Y] using h2 n fun _ => ()) n

lemma smc_jc (c h : F.Site a → ℝ) : Measurable (smc_jl F a c h) := by unfold smc_jl; fun_prop

/-- Comparison of moments. -/
lemma smc_pcmp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y) (iX : ∀ n : ℕ, Integrable (fun o => X o ^ n) μ) (iY : ∀ n : ℕ, Integrable (fun o => Y o ^ n) μ)
    (iZ : Integrable (fun o => (X o - Y o) ^ 2) μ) {ε T : ℝ} (ε0 : 0 ≤ ε) (T0 : 0 ≤ T) {n : ℕ} (h : ∫ o, (X o - Y o) ^ 2 ∂μ ≤ ε ^ 2) (h1 : ∫ o, X o ^ (2 * n) ∂μ ≤ T ^ 2) (h2 : ∫ o, Y o ^ (2 * n) ∂μ ≤ T ^ 2) :
    |∫ o, X o ^ (n + 1) ∂μ - ∫ o, Y o ^ (n + 1) ∂μ| ≤ (n + 1) * (ε * (2 * T)) := by
  set g : Ω → ℝ := fun o => |X o| ^ n + |Y o| ^ n with hg
  have mg : Measurable g := by rw [hg]; fun_prop
  have gb : ∀ o, g o ^ 2 ≤ 2 * X o ^ (2 * n) + 2 * Y o ^ (2 * n) := fun o => by
    have e1 : X o ^ (2 * n) = (|X o| ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul, pow_mul, sq_abs]
    have e2 : Y o ^ (2 * n) = (|Y o| ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul, pow_mul, sq_abs]
    rw [e1, e2, hg]; dsimp only; nlinarith [sq_nonneg (|X o| ^ n - |Y o| ^ n)]
  have ib : Integrable (fun o => 2 * X o ^ (2 * n) + 2 * Y o ^ (2 * n)) μ := ((iX _).const_mul 2).add ((iY _).const_mul 2)
  have ig : Integrable (fun o => g o ^ 2) μ := ib.mono' (mg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun o => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact gb o)
  have Eg : ∫ o, g o ^ 2 ∂μ ≤ (2 * T) ^ 2 := by
    refine (integral_mono ig ib gb).trans ?_
    rw [integral_add ((iX _).const_mul 2) ((iY _).const_mul 2), integral_const_mul, integral_const_mul]; nlinarith
  have cs := smb_cs (μ := μ) (mX.sub mY).aestronglyMeasurable mg.aestronglyMeasurable iZ ig
  have cs' : ∫ o, |(X o - Y o) * g o| ∂μ ≤ ε * (2 * T) := cs.trans (mul_le_mul (Real.sqrt_le_iff.2 ⟨ε0, h⟩) (Real.sqrt_le_iff.2 ⟨by positivity, Eg⟩) (Real.sqrt_nonneg _) ε0)
  have iZg : Integrable (fun o => |(X o - Y o) * g o|) μ := by
    refine (iZ.add ig).mono' ((mX.sub mY).mul mg).abs.aestronglyMeasurable (ae_of_all _ fun o => ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X o - Y o| - |g o|), sq_abs (X o - Y o), sq_abs (g o), sq_nonneg (|X o - Y o|), sq_nonneg (|g o|)]
  rw [← integral_sub (iX _) (iY _)]
  refine (smb_absint (iZg.const_mul (n + 1 : ℝ)) fun o => ?_).trans ?_
  · have h := abs_pow_sub_pow_le (X o) (Y o) (n + 1)
    refine h.trans ?_
    have g0 : 0 ≤ g o := by rw [hg]; positivity
    have m : max |X o| |Y o| ^ (n + 1 - 1) ≤ g o := by
      rw [Nat.add_sub_cancel, hg]; dsimp only
      rcases max_choice |X o| |Y o| with e | e <;> rw [e]
      · have : 0 ≤ |Y o| ^ n := by positivity
        linarith
      · have : 0 ≤ |X o| ^ n := by positivity
        linarith
    rw [abs_mul, abs_of_nonneg g0]; push_cast
    calc _ ≤ |X o - Y o| * (n + 1) * g o := mul_le_mul_of_nonneg_left m (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]; gcongr
end Rg
