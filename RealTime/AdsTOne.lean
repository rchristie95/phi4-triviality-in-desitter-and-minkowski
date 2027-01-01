import RealTime.AdsTStatement
import RealTime.AdsTTest

/-!
# The theory in real time is determined by the covariance

`one_theory`: two theories with the same covariance are unitarily equivalent, with the same time evolution and the same translations.
-/

open MeasureTheory Filter Topology
open FlatTriviality

namespace RealTime.AdsT

section two
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {v : HTest → H} {E : ℂ → H →L[ℂ] H} {W : (Fin 3 → ℝ) → H →L[ℂ] H} {v' : HTest → H'} {E' : ℂ → H' →L[ℂ] H'} {W' : (Fin 3 → ℝ) → H' →L[ℂ] H'}

/-- Combinations of the vectors `v f`. -/
noncomputable def comb (v : HTest → H) : ({f : HTest // PosT f} →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ fun f => v f.1

omit [CompleteSpace H] in
lemma comb_dense (D : Dynamics v E W) : DenseRange (comb v) := by
  have : Set.range (comb v) = (Submodule.span ℂ (v '' {f | PosT f}) : Set H) := by
    have a : (LinearMap.range (comb v) : Submodule ℂ H) = Submodule.span ℂ (v '' {f | PosT f}) := by
      unfold comb
      rw [Finsupp.range_linearCombination]; congr 1
      ext x; constructor
      · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
    rw [← a]; rfl
  unfold DenseRange
  rw [this]; exact D.dense

omit [CompleteSpace H] [CompleteSpace H'] in
lemma comb_norm (gr : ∀ f g, PosT f → PosT g → inner ℂ (v f) (v g) = inner ℂ (v' f) (v' g)) (l : {f : HTest // PosT f} →₀ ℂ) : ‖comb v' l‖ = ‖comb v l‖ := by
  have : (inner ℂ (comb v' l) (comb v' l) : ℂ) = inner ℂ (comb v l) (comb v l) := by
    unfold comb
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    exact Finset.sum_congr rfl fun f _ => congrArg _ (Finset.sum_congr rfl fun g _ => by rw [gr _ _ g.2 f.2])
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have : ‖comb v' l‖ ^ 2 = ‖comb v l‖ ^ 2 := by exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem dyn_unique (D : Dynamics v E W) (D' : Dynamics v' E' W') (gr : ∀ f g, PosT f → PosT g → inner ℂ (v f) (v g) = inner ℂ (v' f) (v' g)) : ∃ U : H ≃ₗᵢ[ℂ] H', Intertwines U v E W v' E' W' := by
  have n1 : ∀ l, ‖comb v' l‖ ≤ 1 * ‖comb v l‖ := fun l => by rw [one_mul, comb_norm gr]
  have n2 : ∀ l, ‖comb v l‖ ≤ 1 * ‖comb v' l‖ := fun l => by rw [one_mul, comb_norm gr]
  set A : H →L[ℂ] H' := (comb v').extendOfNorm (comb v) with hA
  set B : H' →L[ℂ] H := (comb v).extendOfNorm (comb v') with hB
  have a1 : ∀ l, A (comb v l) = comb v' l := fun l => LinearMap.extendOfNorm_eq (comb_dense D) ⟨1, n1⟩ l
  have b1 : ∀ l, B (comb v' l) = comb v l := fun l => LinearMap.extendOfNorm_eq (comb_dense D') ⟨1, n2⟩ l
  have ab : ∀ x, B (A x) = x := fun x => congrFun ((comb_dense D).equalizer (B.continuous.comp A.continuous) continuous_id (funext fun l => by simp only [Function.comp_apply, a1, b1, id])) x
  have ba : ∀ x, A (B x) = x := fun x => congrFun ((comb_dense D').equalizer (A.continuous.comp B.continuous) continuous_id (funext fun l => by simp only [Function.comp_apply, a1, b1, id])) x
  have nA : ∀ x, ‖A x‖ = ‖x‖ := fun x => congrFun ((comb_dense D).equalizer (A.continuous.norm) continuous_norm (funext fun l => by simp only [Function.comp_apply, a1, comb_norm gr])) x
  let U : H ≃ₗᵢ[ℂ] H' := { toLinearEquiv := LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap (LinearMap.ext ba) (LinearMap.ext ab), norm_map' := nA }
  have Uv : ∀ f, PosT f → A (v f) = v' f := fun f hf => by
    have := a1 (Finsupp.single ⟨f, hf⟩ 1)
    simpa [comb] using this
  -- two continuous operators that agree on the vectors `v f`
  have ext : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (P Q : H →L[ℂ] X), (∀ f, PosT f → P (v f) = Q (v f)) → ∀ x, P x = Q x := fun P Q h x => by
    refine congrFun ((comb_dense D).equalizer P.continuous Q.continuous (funext fun l => ?_)) x
    simp only [Function.comp_apply, comb, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun f _ => by rw [h _ f.2]
  have time : ∀ t : ℝ, 0 ≤ t → ∀ x, A (E t x) = E' t (A x) := fun t ht => ext (A ∘L E t) (E' t ∘L A) fun f hf => by
    change A (E t (v f)) = E' t (A (v f))
    rw [D.euclid t ht f hf, Uv f hf, D'.euclid t ht f hf, Uv _ (pos_slide (by simpa using ht) hf)]
  refine ⟨U, Uv, ?_, fun a ha => ext (A ∘L W a) (W' a ∘L A) fun f hf => by
    change A (W a (v f)) = W' a (A (v f))
    rw [D.space a ha f hf, Uv f hf, D'.space a ha f hf, Uv _ (pos_slide ha.ge hf)]⟩
  -- analytic continuation in the time
  have hol : ∀ z : ℂ, 0 < z.re → ∀ x, A (E z x) = E' z (A x) := fun z hz x => by
    have O : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have d1 : DifferentiableOn ℂ (fun z => A (E z x)) {z | 0 < z.re} := A.differentiable.comp_differentiableOn (D.holo.clm_apply (differentiableOn_const x))
    have d2 : DifferentiableOn ℂ (fun z => E' z (A x)) {z | 0 < z.re} := D'.holo.clm_apply (differentiableOn_const (A x))
    refine (d1.analyticOnNhd O).eqOn_of_preconnected_of_frequently_eq (d2.analyticOnNhd O) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
    have l : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (1 + 0)).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add 1)
        rw [add_zero, Complex.ofReal_one] at this; exact this
      · intro e
        have e : ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 := e
        have e : 1 + 1 / ((n : ℝ) + 1) = 1 := by exact_mod_cast e
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact l.frequently (Frequently.of_forall fun n => time _ (by positivity) x)
  intro z hz x
  have cl : closure {z : ℂ | 0 < z.re} = {z | 0 ≤ z.re} := Complex.closure_setOfPred_lt_re 0
  have c1 : ContinuousOn (fun z => A (E z x)) (closure {z : ℂ | 0 < z.re}) := by rw [cl]; exact A.continuous.comp_continuousOn (D.cont x)
  have c2 : ContinuousOn (fun z => E' z (A x)) (closure {z : ℂ | 0 < z.re}) := by rw [cl]; exact D'.cont (A x)
  exact Set.EqOn.of_subset_closure (s := {z : ℂ | 0 < z.re}) (fun z hz => hol z hz x) c1 c2 subset_closure subset_rfl (by rw [cl]; exact hz)

end two

/-- **The covariance determines the theory in real time.** -/
theorem one_theory (C : HTest → HTest → ℝ) : OneTheory C := by
  intro H K _ _ _ _ _ _ v E W k E₁ W₁ T H' K' _ _ _ _ _ _ v' E' W' k' E₁' W₁' T'
  exact ⟨dyn_unique T.dyn T'.dyn fun f g hf hg => by rw [T.inner_field f g hf hg, T'.inner_field f g hf hg],
    dyn_unique T.dyn_one T'.dyn_one fun f g hf hg => by rw [T.inner_one f g hf hg, T'.inner_one f g hf hg]⟩

end RealTime.AdsT
