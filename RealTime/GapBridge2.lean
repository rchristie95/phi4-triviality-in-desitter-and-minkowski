import RealTime.GapStatement
import RealTime.GapModel
import RealTime.GapCovRot

/-!
# From the proofs to the statements: rotations in position space
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

lemma T_lin (μ : ProbabilityMeasure (Site → ℝ)) {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (c : Fin k → ℝ) (f : Fin k → Test) (φ : Site → ℝ) :
    T μ L (∑ i, c i • f i : Test) φ = ∑ i, c i * T μ L (f i) φ := by
  classical
  unfold T
  choose V hV using fun i => supp hL (f i)
  have z : ∀ i, ∀ x ∉ univ.biUnion V, f i (fun j => x j / L) = 0 := fun i x hx => hV i x fun h => hx (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
  have e : ∀ y, (∑ i, c i • f i : Test) y = ∑ i, c i * f i y := fun y => by
    have : ∀ s : Finset (Fin k), (∑ i ∈ s, c i • f i : Test) y = ∑ i ∈ s, c i * f i y := fun s => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl
    exact this univ
  rw [tsum_eq_sum (s := univ.biUnion V) fun x hx => by rw [e, sum_eq_zero fun i _ => by rw [z i x hx, mul_zero], zero_mul]]
  have : ∀ i, ∑' x : Site, f i (fun j => x j / L) * φ x = ∑ x ∈ univ.biUnion V, f i (fun j => x j / L) * φ x := fun i => tsum_eq_sum fun x hx => by rw [z i x hx, zero_mul]
  simp only [this, e, ← mul_div_assoc, mul_sum, sum_mul]
  rw [← sum_div, sum_comm]
  simp only [mul_assoc]

lemma comp_lin {k : ℕ} (c : Fin k → ℝ) (f : Fin k → Test) (e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)) : (∑ i, c i • f i : Test).comp e = ∑ i, c i • (f i).comp e := by
  have : ∀ s : Finset (Fin k), (∑ i ∈ s, c i • f i : Test).comp e = ∑ i ∈ s, c i • (f i).comp e := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl
  exact this univ

lemma exp_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x / 2) - Real.exp (-y / 2)| ≤ |x - y| := by
  have : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |Real.exp (-x / 2) - Real.exp (-y / 2)| ≤ |x - y| := fun {x y} hx h => by
    have e : Real.exp (-y / 2) = Real.exp (-x / 2) * Real.exp (-(y - x) / 2) := by rw [← Real.exp_add]; congr 1; ring
    have a := Real.add_one_le_exp (-(y - x) / 2)
    have b : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have b0 := Real.exp_pos (-x / 2)
    have d : Real.exp (-(y - x) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x), e, abs_of_nonneg (by nlinarith)]
    nlinarith
  rcases le_total x y with h | h
  · exact this hx h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy h

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') {J : ℕ → ℝ} (hJ : ∀ n, AtMostCritical ρ (J n)) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
  {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ (J n) (μ n))
include M hJ hL

lemma cov_asym (f g : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) :
    Tendsto (fun n => Flat.cov (GJ ρ' (J n).toNNReal) (L n) (f.comp (rot O h)) (g.comp (rot O h)) - Flat.cov (GJ ρ' (J n).toNNReal) (L n) f g) atTop (𝓝 0) :=
  crit_cov_rot M.law M.lieb M.fin M.bdd M.pos (J := fun n => (J n).toNNReal) (fun n => Real.toNNReal_pos.2 (hJ n).1) (fun n => M.le _ (hJ n)) hL f g O h

include hμ

/-- **Asymptotic rotation invariance.** -/
theorem rot_char (f : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) (f.comp (rot O h)) φ) ∂(μ n : Measure (Site → ℝ)) -
      ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 0) := by
  have a := M.char J L μ hJ hL hμ (f.comp (rot O h))
  have b := M.char J L μ hJ hL hμ f
  have c : Tendsto (fun n => Real.exp (-(Flat.cov (GJ ρ' (J n).toNNReal) (L n) (f.comp (rot O h)) (f.comp (rot O h))) / 2) - Real.exp (-(Flat.cov (GJ ρ' (J n).toNNReal) (L n) f f) / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp (cov_asym M hJ hL f f O h))
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have T := M.pd _ (Real.toNNReal_pos.2 (hJ n).1) (M.le _ (hJ n))
    exact exp_lip (cov_nonneg T _ hn) (cov_nonneg T _ hn)
  have c' := (Complex.continuous_ofReal.tendsto 0).comp c
  rw [Complex.ofReal_zero] at c'
  have d := (a.sub b).add c'
  rw [sub_zero, add_zero] at d
  refine d.congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_sub]
  ring

/-- **Limits in law are invariant.** -/
theorem rot_laws {k : ℕ} (f : Fin k → Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) (ν ν' : ProbabilityMeasure (Fin k → ℝ))
    (l1 : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))))
    (l2 : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) ((f i).comp (rot O h)) φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν' : Measure (Fin k → ℝ))))) :
    ν = ν' := by
  have key : ∀ c : Fin k → ℝ, ∫ x, Complex.exp (Complex.I * (∑ i, c i * x i : ℝ)) ∂(ν : Measure (Fin k → ℝ)) = ∫ x, Complex.exp (Complex.I * (∑ i, c i * x i : ℝ)) ∂(ν' : Measure (Fin k → ℝ)) := fun c => by
    let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => Complex.exp (Complex.I * (∑ i, c i * x i : ℝ))) (by fun_prop) 1 fun x => by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
    have a := l1 E
    have b := l2 E
    have d := rot_char M hJ hL hμ (∑ i, c i • f i) O h
    have e := (b.sub a).congr' (f₂ := fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) ((∑ i, c i • f i : Test).comp (rot O h)) φ) ∂(μ n : Measure (Site → ℝ)) -
      ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) (∑ i, c i • f i : Test) φ) ∂(μ n : Measure (Site → ℝ))) (by
      filter_upwards [hL.eventually_ge_atTop 1] with n hn
      simp only [comp_lin, T_lin _ hn]; rfl)
    have := tendsto_nhds_unique e d
    exact (sub_eq_zero.1 this).symm
  refine Subtype.ext ?_
  -- characteristic functions on the Euclidean space
  have mp : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := WithLp.measurable_toLp 2 _
  have inj : (ν : Measure (Fin k → ℝ)).map (WithLp.toLp 2) = (ν' : Measure (Fin k → ℝ)).map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := by
    have i1 : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
    have i2 : IsProbabilityMeasure ((ν' : Measure (Fin k → ℝ)).map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun ?_
    ext c
    rw [charFun_apply, charFun_apply, integral_map mp.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), integral_map mp.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have e : ∀ x : Fin k → ℝ, Complex.exp ((⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k)), c⟫ : ℝ) * Complex.I) = Complex.exp (Complex.I * (∑ i, c i * x i : ℝ)) := fun x => by
      rw [mul_comm]; congr 3
    simp only [e]
    exact key c
  have := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ))) inj
  rw [Measure.map_map (WithLp.measurable_ofLp 2 _) mp, Measure.map_map (WithLp.measurable_ofLp 2 _) mp] at this
  simpa [Function.comp_def] using this

/-- **Rotation-invariant limits in real time.** -/
theorem rot_real : ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧
    (∀ O h f g, C (f.comp (rot O h)) (g.comp (rot O h)) = C f g) ∧
    (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
    (∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f) ∧ RealTime C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 2)
  obtain ⟨ns, C, mono, eu, lim, low⟩ := cov_lim (S := fun n => GJ ρ' (J (n + N)).toNNReal) (fun n => M.pd _ (Real.toNNReal_pos.2 (hJ _).1) (M.le _ (hJ _))) (L := fun n => L (n + N))
    (fun n => hN _ (Nat.le_add_left _ _)) (hL.comp (tendsto_add_atTop_nat N))
  have m : StrictMono fun n => ns n + N := fun a b h => Nat.add_lt_add_right (mono h) N
  refine ⟨fun n => ns n + N, C, m, eu, fun O h f g => ?_, fun f => ?_, low, OS.real_time eu⟩
  · have a := (cov_asym M hJ hL f g O h).comp m.tendsto_atTop
    exact sub_eq_zero.1 (tendsto_nhds_unique ((lim _ _).sub (lim f g)) a)
  · have a := (M.char J L μ hJ hL hμ f).comp m.tendsto_atTop
    have b : Tendsto (fun n => (Real.exp (-(Flat.cov (GJ ρ' (J (ns n + N)).toNNReal) (L (ns n + N)) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(C f f) / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((lim f f).neg.div_const 2))
    have c := a.add b
    rw [zero_add] at c
    exact c.congr fun n => by simp only [Function.comp]; ring

end RealTime.Gap
