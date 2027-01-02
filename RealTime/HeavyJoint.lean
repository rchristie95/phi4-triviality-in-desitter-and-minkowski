import RealTime.HeavyMom
import RealTime.HeavyLim
import RealTime.DsMMain
import RealTime.Together
/-!
# Joint laws and moments for all masses

`to_sphere`: for `t_n ≤ 0` a limit in law (`Mass.FreeLimit`) and a bound of the second moment give `DsM.ToSphere`: joint laws and all moments of finitely many averages.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Heavy
open Rg RealTime.Mass
open DSTriviality DSTriviality.Dom

/-- The covariance of the free field is not negative, for every mass. -/
lemma cov_nonneg {M2 r : ℝ} (h0 : 0 < M2) (r0 : 0 < r) {h : C(S4, ℝ)} (hh : bx_Smooth h) : 0 ≤ (DsM.sphereM M2 r).cov h h := by
  obtain ⟨H, hH, e⟩ := hh
  obtain ⟨G, hG, e'⟩ := solvable M2 h0 H hH
  have G2 : ContDiff ℝ 2 G := contDiff_infty.1 hG 2
  rw [DsM.cov_eq, DsM.cvM_solve (DsM.kap_lt h0) G2 fun p => (e p).trans (e' p)]
  refine mul_nonneg r0.le ?_
  have cG : Continuous fun p : S4 => G p := G2.continuous.comp continuous_subtypeVal
  have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont G2
  have s : ∀ p : S4, G p * (-sphLap G p + M2 * G p) = G p * -sphLap G p + M2 * G p ^ 2 := fun p => by ring
  simp only [s]
  rw [int_ad (g := fun p : S4 => G p * -sphLap G p) (by fun_prop) (by fun_prop)]
  exact add_nonneg (lap_pos G2) (integral_nonneg fun p => mul_nonneg h0.le (sq_nonneg _))

/-- The covariance of a sum. -/
lemma cov_sum {M2 : ℝ} (r : ℝ) (h0 : 0 < M2) {k : ℕ} (h : Fin k → C(S4, ℝ)) (e : Fin k → ℝ) :
    (DsM.sphereM M2 r).cov (∑ i, e i • h i : C(S4, ℝ)) (∑ i, e i • h i : C(S4, ℝ)) = ∑ i, ∑ j, e i * (e j * (DsM.sphereM M2 r).cov (h i) (h j)) := by
  have km := DsM.kap_lt h0
  rw [DsM.cov_eq]
  unfold DsM.cvM
  have i := fun f g => DsM.cvM_int km f g
  have p : ∀ z : S4 × S4, (∑ i, e i • h i : C(S4, ℝ)) z.1 * (∑ i, e i • h i : C(S4, ℝ)) z.2 * DsM.gM M2 z.1 z.2 = ∑ i, ∑ j, e i * e j * (h i z.1 * h j z.2 * DsM.gM M2 z.1 z.2) := fun z => by
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [p]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => (i _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun c _ => (i _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, DsM.cov_eq]
  unfold DsM.cvM; ring

section
variable {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

/-- The averages are additive, almost everywhere. -/
lemma fld_sum (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) {k : ℕ} (h : Fin k → C(S4, ℝ)) (e : Fin k → ℝ) :
    ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), a ^ 3 * sphField a (∑ i, e i • h i) φ = ∑ i, e i * (a ^ 3 * sphField a (h i) φ) := by
  have hl4 : 0 < l / 4 := by positivity
  have B : ∀ i, ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Site => conf (fun i => a * x i) ^ 3 * h i (stereo fun i => a * x i) * φ x := fun i => (heavy_l2 (good_phi hl4 b) le_site zero_le_one a0 a1 (by linarith : 2 ≤ 2 - t) hσ 1 (h i)).2.sum
  filter_upwards [ae_all_iff.2 B] with φ s
  have q : sphField a (∑ i, e i • h i) φ = ∑ i, e i * sphField a (h i) φ := by
    unfold sphField
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := fun i (x : Site) => e i * (conf (fun i => a * x i) ^ 3 * h i (stereo fun i => a * x i) * φ x)) fun i _ => (s i).mul_left (e i)]
    refine tsum_congr fun x => ?_
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end

/-- Polynomials against exponentials. -/
lemma poly_exp {k : ℕ} (m : ℕ) (x : Fin k → ℝ) : (1 + ‖x‖) ^ m ≤ m.factorial * Real.exp 1 * (1 + ∑ i, (Real.exp (x i) + Real.exp (-x i))) := by
  have n0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp ‖x‖ ≤ 1 + ∑ i, (Real.exp (x i) + Real.exp (-x i)) := by
    have s0 : 0 ≤ ∑ i, (Real.exp (x i) + Real.exp (-x i)) := Finset.sum_nonneg fun i _ => by positivity
    rw [← Real.le_log_iff_exp_le (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (Real.log_nonneg (by linarith))).2 fun i => ?_
    rw [Real.norm_eq_abs, Real.le_log_iff_exp_le (by positivity)]
    have h3 : Real.exp |x i| ≤ Real.exp (x i) + Real.exp (-x i) := by
      rcases abs_choice (x i) with h | h <;> rw [h] <;> linarith [Real.exp_pos (x i), Real.exp_pos (-x i)]
    have h4 := Finset.single_le_sum (f := fun i => Real.exp (x i) + Real.exp (-x i)) (fun i _ => by positivity) (Finset.mem_univ i)
    linarith
  calc _ ≤ Real.exp (1 + ‖x‖) * m.factorial := h1
    _ = m.factorial * Real.exp 1 * Real.exp ‖x‖ := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Joint laws and all moments**, for `t_n ≤ 0`. -/
theorem to_sphere {l b r M2 : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (h0 : 0 < M2) (r0 : 0 < r) {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (L : FreeLimit r M2 a σ) {S : ℝ} (hS : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 S)) : DsM.ToSphere M2 r a σ := by
  intro k h hh
  have a1 : ∀ᶠ n in atTop, a n ≤ 1 := ha.eventually (ge_mem_nhds one_pos)
  -- the Gaussian measure
  set Q : Matrix (Fin k) (Fin k) ℝ := fun i j => (DsM.sphereM M2 r).cov (h i) (h j) with hQ
  have qf : ∀ e : Fin k → ℝ, dotProduct e (Q.mulVec e) = (DsM.sphereM M2 r).cov (∑ i, e i • h i : C(S4, ℝ)) (∑ i, e i • h i : C(S4, ℝ)) := fun e => by
    rw [cov_sum r h0 h e]
    unfold dotProduct Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hQ]; ring
  have PS : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun e => ?_
    · ext i j
      change star ((DsM.sphereM M2 r).cov (h j) (h i)) = (DsM.sphereM M2 r).cov (h i) (h j)
      rw [star_trivial, DsM.cov_eq, DsM.cov_eq, DsM.cvM_symm]
    · rw [star_trivial, qf]
      exact cov_nonneg h0 r0 (DsM.smooth_sum hh e)
  let E := EuclideanSpace ℝ (Fin k)
  let γ : ProbabilityMeasure E := ⟨multivariateGaussian 0 Q, inferInstance⟩
  have cO : Continuous fun x : E => (WithLp.ofLp x : Fin k → ℝ) := PiLp.continuous_ofLp 2 _
  let ν : ProbabilityMeasure (Fin k → ℝ) := ⟨(multivariateGaussian 0 Q).map fun x : E => (WithLp.ofLp x : Fin k → ℝ), (Measure.isProbabilityMeasure_map_iff cO.measurable.aemeasurable).2 inferInstance⟩
  -- the lattice fields
  have mf : ∀ n i, Measurable fun φ : Site → ℝ => a n ^ 3 * sphField (a n) (h i) φ := fun n i => bxS_lat_meas (a n) (σ n) (h i)
  let X : ℕ → (Site → ℝ) → E := fun n φ => WithLp.toLp 2 fun i => a n ^ 3 * sphField (a n) (h i) φ
  have mX : ∀ n, Measurable (X n) := fun n => (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => mf n i)
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨(σ n : Measure (Site → ℝ)).map (X n), (Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).2 inferInstance⟩
  have W : Tendsto μ atTop (𝓝 γ) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun e => ?_
    have c : charFun (γ : Measure E) e = ((Real.exp (-((DsM.sphereM M2 r).cov (∑ i, e i • h i : C(S4, ℝ)) (∑ i, e i • h i : C(S4, ℝ))) / 2) : ℝ) : ℂ) := by
      refine (charFun_multivariateGaussian PS e).trans ?_
      rw [qf e]; simp [neg_div]
    rw [c]
    obtain ⟨H, hH, v⟩ := DsM.smooth_sum hh e
    refine (free_cov h0 L hH v).congr' ?_
    filter_upwards [a1] with n a1
    change _ = charFun ((σ n : Measure (Site → ℝ)).map (X n)) e
    rw [charFun_apply, integral_map (mX n).aemeasurable (by fun_prop)]
    refine integral_congr_ae ((fld_sum hl (a0 n) a1 (t0 n) (hσ n) h e).mono fun φ q => ?_)
    dsimp only
    rw [q, mul_comm Complex.I]
    congr 3
  refine ⟨ν, fun e => ?_, fun F cF ⟨A, m, hA⟩ => ?_⟩
  · change ((multivariateGaussian 0 Q).map fun x : E => (WithLp.ofLp x : Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = _
    rw [Measure.map_map (by fun_prop) cO.measurable, ← qf e]
    have k := (measurePreserving_inner_multivariateGaussian (μ := 0) PS (WithLp.toLp 2 e : E)).map_eq
    rw [inner_zero_right] at k
    refine Eq.trans ?_ k
    congr 1
    ext x
    simp only [Function.comp, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  -- the bound of `F²`
  set Cm : ℝ := A ^ 2 * ((2 * m).factorial * Real.exp 1) with hCm
  have Cm0 : 0 ≤ Cm := by positivity
  have F2 : ∀ x, F x ^ 2 ≤ Cm * (1 + ∑ i, (Real.exp (x i) + Real.exp (-x i))) := fun x => by
    have h1 : F x ^ 2 ≤ (A * (1 + ‖x‖) ^ m) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
    refine h1.trans ?_
    rw [mul_pow, ← pow_mul, mul_comm m 2, hCm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (poly_exp _ x) (sq_nonneg _)
  set D : ℝ := Cm * (1 + ∑ i, 2 * Real.exp (2 * ‖h i‖ ^ 2 * (S + 1))) with hD
  have B : ∀ᶠ n in atTop, Integrable (fun φ => F (fun i => a n ^ 3 * sphField (a n) (h i) φ) ^ 2) (σ n : Measure (Site → ℝ)) ∧ ∫ φ, F (fun i => a n ^ 3 * sphField (a n) (h i) φ) ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ D := by
    filter_upwards [a1, hS.eventually (gt_mem_nhds (lt_add_one S))] with n a1 s1
    have p := fun i => exp_mom hl hb (a0 n) a1 (t0 n) (hσ n) (h i)
    have q := fun i => exp_mom hl hb (a0 n) a1 (t0 n) (hσ n) ((-1 : ℝ) • h i)
    have f : ∀ i φ, a n ^ 3 * sphField (a n) ((-1 : ℝ) • h i) φ = -(a n ^ 3 * sphField (a n) (h i) φ) := fun i φ => (bxS_lin_lat (a n) (σ n) (-1) (h i) φ).trans (neg_one_mul _)
    simp only [f, norm_smul, norm_neg, norm_one, one_mul] at q
    have le : ∀ i, Real.exp (2 * ‖h i‖ ^ 2 * (bx_latSys (a n) (σ n)).S) ≤ Real.exp (2 * ‖h i‖ ^ 2 * (S + 1)) := fun i => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left s1.le (by positivity))
    have is : Integrable (fun φ : Site → ℝ => ∑ i, (Real.exp (a n ^ 3 * sphField (a n) (h i) φ) + Real.exp (-(a n ^ 3 * sphField (a n) (h i) φ)))) (σ n : Measure (Site → ℝ)) :=
      integrable_finsetSum _ fun i _ => (p i).1.add (q i).1
    have ig : Integrable (fun φ : Site → ℝ => Cm * (1 + ∑ i, (Real.exp (a n ^ 3 * sphField (a n) (h i) φ) + Real.exp (-(a n ^ 3 * sphField (a n) (h i) φ))))) (σ n : Measure (Site → ℝ)) := ((integrable_const 1).add is).const_mul Cm
    have iF : Integrable (fun φ => F (fun i => a n ^ 3 * sphField (a n) (h i) φ) ^ 2) (σ n : Measure (Site → ℝ)) :=
      ig.mono' ((cF.measurable.comp (Measurable.of_eval fun i => mf n i)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact F2 _)
    refine ⟨iF, (integral_mono iF ig fun φ => F2 _).trans ?_⟩
    rw [integral_const_mul, hD]
    refine mul_le_mul_of_nonneg_left ?_ Cm0
    rw [integral_add (integrable_const 1) is, integral_const, probReal_univ, one_smul, integral_finsetSum (f := fun i (φ : Site → ℝ) => Real.exp (a n ^ 3 * sphField (a n) (h i) φ) + Real.exp (-(a n ^ 3 * sphField (a n) (h i) φ))) _ fun i _ => (p i).1.add (q i).1]
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [integral_add (p i).1 (q i).1]
    linarith [(p i).2, (q i).2, le i]
  have mF : ∀ n, AEStronglyMeasurable (fun φ => F (fun i => a n ^ 3 * sphField (a n) (h i) φ)) (σ n : Measure (Site → ℝ)) := fun n => (cF.measurable.comp (Measurable.of_eval fun i => mf n i)).aestronglyMeasurable
  refine ⟨B.mono fun n hn => ((memLp_two_iff_integrable_sq (mF n)).2 hn.1).integrable (by norm_num), ?_⟩
  have c1 : Continuous fun x : E => F (WithLp.ofLp x) := cF.comp cO
  have R := mom_conv W c1 (C := D) (B.mono fun n hn => by
    change Integrable (fun x : E => F (WithLp.ofLp x) ^ 2) ((σ n : Measure (Site → ℝ)).map (X n)) ∧ ∫ x : E, F (WithLp.ofLp x) ^ 2 ∂((σ n : Measure (Site → ℝ)).map (X n)) ≤ D
    have c2 : Continuous fun x : E => F (WithLp.ofLp x) ^ 2 := c1.pow 2
    rw [integral_map (mX n).aemeasurable c2.aestronglyMeasurable, integrable_map_measure c2.aestronglyMeasurable (mX n).aemeasurable]
    exact hn)
  have e1 : ∫ x, F x ∂(ν : Measure (Fin k → ℝ)) = ∫ x : E, F (WithLp.ofLp x) ∂(γ : Measure E) := integral_map cO.measurable.aemeasurable cF.aestronglyMeasurable
  rw [e1]
  refine R.congr fun n => ?_
  exact integral_map (mX n).aemeasurable c1.aestronglyMeasurable
end RealTime.Heavy
