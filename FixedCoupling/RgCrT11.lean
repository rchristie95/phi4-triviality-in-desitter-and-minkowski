import FixedCoupling.RgCrT10
/-!
# Continuity of one step, part 2: algebra of the convergence for complex functions
-/
open Finset Filter
open scoped ContDiff Topology
namespace Rg
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {F G : ℕ → E → ℂ} {F₀ G₀ : E → ℂ}
theorem crT_L.mul (h : crT_L m F F₀) (h' : crT_L m G G₀) : crT_L m (fun n => F n * G n) (F₀ * G₀) := h.bil (ContinuousLinearMap.mul ℝ ℂ) h'
theorem crT_L.cst {c : ℕ → ℂ} {c₀ : ℂ} (h : Tendsto c atTop (𝓝 c₀)) : crT_L m (fun n (_ : E) => c n) fun _ => c₀ :=
  ⟨fun _ => contDiff_const, contDiff_const, fun k _ x => by
    rcases k with _ | k
    · simp only [norm_iteratedFDeriv_zero]
      have : Tendsto (fun p : ℕ × E => c p.1 - c₀) (atTop ×ˢ 𝓝 x) (𝓝 (c₀ - c₀)) := (h.sub_const c₀).comp tendsto_fst
      simpa using tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using this)
    · have : (fun p : ℕ × E => ‖iteratedFDeriv ℝ (k + 1) (fun _ : E => c p.1 - c₀) p.2‖) = fun _ => 0 := by
        funext p; rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
      rw [this]; exact tendsto_const_nhds⟩
theorem crT_L.smul {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀)) (h : crT_L m F F₀) : crT_L m (fun n => c n • F n) (c₀ • F₀) :=
  ((crT_L.cst hc).mul h).congr (fun _ => rfl) rfl
theorem crT_L.neg (h : crT_L m F F₀) : crT_L m (fun n => -F n) (-F₀) :=
  (h.smul (tendsto_const_nhds (x := (-1 : ℂ)))).congr (fun n => by simp) (by simp)
theorem crT_L.sub (h : crT_L m F F₀) (h' : crT_L m G G₀) : crT_L m (fun n => F n - G n) (F₀ - G₀) :=
  (h.add h'.neg).congr (fun _ => sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
theorem crT_L.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → E → ℂ} {F₀ : ι → E → ℂ} (h : ∀ i ∈ s, crT_L m (F i) (F₀ i)) :
    crT_L m (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, F₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact crT_L.const contDiff_const
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem crT_L.prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → E → ℂ} {F₀ : ι → E → ℂ} (h : ∀ i ∈ s, crT_L m (F i) (F₀ i)) :
    crT_L m (fun n => ∏ i ∈ s, F i n) (∏ i ∈ s, F₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact crT_L.const contDiff_const
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
theorem crT_L.cexp (h : crT_L m F F₀) : crT_L m (fun n x => Complex.exp (F n x)) fun x => Complex.exp (F₀ x) :=
  h.comp m (g := Complex.exp) Complex.contDiff_exp
/-- A derivative in a fixed direction. -/
theorem crT_L.dir (h : crT_L (m + 1) F F₀) (v : E) : crT_L m (fun n x => fderiv ℝ (F n) x v) fun x => fderiv ℝ F₀ x v :=
  h.fd.comp m (g := fun T : E →L[ℝ] ℂ => T v) (ContinuousLinearMap.apply ℝ ℂ v).contDiff
/-- The values of the derivatives. -/
theorem crT_L.der (h : crT_L m F F₀) {k : ℕ} (hk : k ≤ m) (x : E) (v : Fin k → E) :
    Tendsto (fun n => iteratedFDeriv ℝ k (F n) x v) atTop (𝓝 (iteratedFDeriv ℝ k F₀ x v)) := by
  have h1 : Tendsto (fun n : ℕ => (n, x)) atTop (atTop ×ˢ 𝓝 x) := tendsto_id.prodMk tendsto_const_nhds
  have h2 := (h.nul k hk x).comp h1
  have h3 : Tendsto (fun n => iteratedFDeriv ℝ k (F n) x) atTop (𝓝 (iteratedFDeriv ℝ k F₀ x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (h2.congr fun n => ?_)
    have : iteratedFDeriv ℝ k (fun x => F n x - F₀ x) x = iteratedFDeriv ℝ k (F n) x - iteratedFDeriv ℝ k F₀ x :=
      iteratedFDeriv_sub_apply (crT_ca (h.s n) _ _) (crT_ca h.s0 _ _)
    simp only [Function.comp, this]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℂ v).continuous.tendsto _).comp h3
/-- From pointwise convergence and bounds of the derivatives on balls. -/
theorem crT_L_of_bd [FiniteDimensional ℝ E] (s : ∀ n, ContDiff ℝ ∞ (F n)) (s0 : ContDiff ℝ ∞ F₀)
    (hb : ∀ (k : ℕ) (ρ : ℝ), ∃ C, ∀ n, ∀ z ∈ Metric.closedBall (0 : E) ρ, ‖iteratedFDeriv ℝ k (F n) z‖ ≤ C)
    (h : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (F₀ z))) (m : ℕ) : crT_L m F F₀ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine ⟨s, s0, fun k _ x => ?_⟩
  have h1 := norm_unif_deriv (l := atTop) (g := fun n x => F n x - F₀ x) (fun n => (s n).sub s0) (fun k ρ => ?_)
    (fun z => by simpa using (h z).sub_const (F₀ z)) k (‖x‖ + 1)
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall (0 : E) (‖x‖ + 1) :=
      (continuous_norm.tendsto x).eventually (ge_mem_nhds (lt_add_one _)) |>.mono fun y hy => by simpa using hy
    filter_upwards [(h1 (ε / 2) (by linarith)).prod_mk h2] with p hp
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact (hp.1 _ hp.2).trans_lt (by linarith)
  · obtain ⟨C, hC⟩ := hb k ρ
    obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
      ((contDiff_infty.1 s0 k).continuous_iteratedFDeriv le_rfl).continuousOn
    refine ⟨C + C', fun n z hz => ?_⟩
    have : iteratedFDeriv ℝ k (fun x => F n x - F₀ x) z = iteratedFDeriv ℝ k (F n) z - iteratedFDeriv ℝ k F₀ z :=
      iteratedFDeriv_sub_apply (crT_ca (s n) _ _) (crT_ca s0 _ _)
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add (hC n z hz) (hC' z hz))
end
end Rg
