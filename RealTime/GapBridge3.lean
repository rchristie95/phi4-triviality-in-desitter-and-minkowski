import RealTime.GapBridge1

/-!
# From the proofs to the statements: laws, the sphere, comparability, and most scales
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)
open DSTriviality.S4 (qa ph)

lemma prod_char (κ : ProbabilityMeasure ℝ) (c : ℝ) : ∫ z : ℝ × ℝ, Complex.exp ((z.2 * z.1 : ℝ) * Complex.I) ∂((κ.prod (diracProba c) : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) = charFun (κ : Measure ℝ) c := by
  have e : ((κ.prod (diracProba c) : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) = (κ : Measure ℝ).prod (Measure.dirac c) := rfl
  rw [e, integral_prod _ ((integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)), charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp

/-- A factor that converges does not change the limit in law. -/
lemma char_scale {μ : ℕ → ProbabilityMeasure (Site → ℝ)} {X : ℕ → (Site → ℝ) → ℝ} (hX : ∀ n, Measurable (X n)) {v : ℝ} (v0 : 0 ≤ v)
    (h : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * X n φ : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(u ^ 2 * v) / 2)))) {d : ℕ → ℝ} {e : ℝ} (hd : Tendsto d atTop (𝓝 e)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (d n * X n φ : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(e ^ 2 * v) / 2))) := by
  set ν : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(μ n : Measure (Site → ℝ)).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).2 inferInstance⟩ with hν
  set g : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v.toNNReal, inferInstance⟩ with hg
  have cg : ∀ u : ℝ, charFun (g : Measure ℝ) u = (Real.exp (-(u ^ 2 * v) / 2) : ℂ) := fun u => by
    change charFun (gaussianReal 0 v.toNNReal) u = _
    rw [charFun_gaussianReal, Real.coe_toNNReal v v0]; push_cast; congr 1; ring
  have cn : ∀ n (u : ℝ), charFun (ν n : Measure ℝ) u = ∫ φ, Complex.exp (Complex.I * (u * X n φ : ℝ)) ∂(μ n : Measure (Site → ℝ)) := fun n u => by
    change charFun ((μ n : Measure (Site → ℝ)).map (X n)) u = _
    rw [charFun_apply_real, integral_map (hX n).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [mul_comm Complex.I]; push_cast; rfl
  have l : Tendsto ν atTop (𝓝 g) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun u => by
    simp only [cn, cg]; exact h u
  have l2 : Tendsto (fun n => (ν n).prod (diracProba (d n))) atTop (𝓝 (g.prod (diracProba e))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (g, diracProba e)).comp (l.prodMk_nhds ((continuous_diracProba.tendsto e).comp hd))
  have l3 := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.1 l2 (BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ℝ × ℝ => Complex.exp ((z.2 * z.1 : ℝ) * Complex.I)) (by fun_prop) 1 fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have l4 := l3.congr fun n => prod_char (ν n) (d n)
  have l5 := (prod_char g e).symm
  rw [cg] at l5
  rw [l5]
  exact l4.congr fun n => cn n (d n)

lemma sph_meas (a : ℝ) (h : C(S4, ℝ)) : Measurable (sphField a h) := by
  unfold sphField
  exact Measurable.tsum fun x => by fun_prop

lemma sph_smul (a u : ℝ) (h : C(S4, ℝ)) (φ : Site → ℝ) : sphField a (u • h) φ = u * sphField a h φ := by
  unfold sphField
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [_root_.smul_apply, smul_eq_mul]; ring

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

lemma Mod.state : ∃ μ, State ρ (Jc ρ') μ := M.ex2

end RealTime.Gap
