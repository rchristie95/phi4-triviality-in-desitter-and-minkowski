import DSTriviality.BrascampLieb

/-!
# The law of the average field in Theorem 4, for the harmonics on the sphere

`Harmonics` collects the standard facts about the real orthonormal harmonics `e i` of degree `1, …, L` on the four-sphere.
Given these for every `L`, the Brascamp--Lieb inequality and the coupling window, the law of the average field converges to
the quartic law.
-/

open MeasureTheory Filter Topology Real ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- Eigenvalue of `-∇²` in degree `n`. -/
noncomputable def eig (n : ℕ) : ℝ := (n : ℝ) * (n + 3)

/-- The modes of the free field: `e i / √(n (n+3))`. -/
noncomputable def freeMode (deg : J → ℕ) (e : J → X → ℝ) (i : J) (x : X) : ℝ := (√(eig (deg i)))⁻¹ * e i x

/-- What is used of the harmonics of degree `1, …, L` on the four-sphere. -/
structure Harmonics (μ : Measure X) (L : ℕ) (deg : J → ℕ) (e : J → X → ℝ) : Prop where
  meas : ∀ i, Measurable (e i)
  /-- orthogonal to the constants -/
  mean : ∀ i, ∫ x, e i x ∂μ = 0
  ortho : ∀ i j, ∫ x, e i x * e j x ∂μ = if i = j then 1 else 0
  range : ∀ i, deg i ∈ Finset.Icc 1 L
  /-- multiplicities -/
  count : ∀ n ∈ Finset.Icc 1 L, ((Finset.univ.filter fun i => deg i = n).card : ℝ) = mult n
  /-- rotations act by orthogonal transformations -/
  rot : Homog μ (freeMode deg e)

namespace Harmonics

variable {μ : Measure X} [IsFiniteMeasure μ] {L : ℕ} {deg : J → ℕ} {e : J → X → ℝ}

lemma eig_ge (h : Harmonics μ L deg e) (i : J) : 4 ≤ eig (deg i) := by
  have : (1:ℝ) ≤ deg i := by exact_mod_cast (Finset.mem_Icc.1 (h.range i)).1
  unfold eig; nlinarith

/-- `∑ g i x ^ 2` does not depend on the point. -/
lemma diag_const {g : J → X → ℝ} (hom : Homog μ g) (x y : X) : ∑ i, g i x ^ 2 = ∑ i, g i y ^ 2 := by
  have le : ∀ x y, ∑ i, g i y ^ 2 ≤ ∑ i, g i x ^ 2 := fun x y => by
    obtain ⟨T, O, _, rfl, hO⟩ := hom x y
    set u : Coef J := WithLp.toLp 2 (fun i => g i (T x)) with hu
    have nu : ‖u‖ ^ 2 = ∑ i, g i (T x) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have a : field g u (T x) = ∑ i, g i (T x) ^ 2 := by
      simp only [field, hu, sq]
    have cs : field g (O u) x ^ 2 ≤ ‖O u‖ ^ 2 * ∑ i, g i x ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hO, a, O.norm_map, nu] at cs
    have p : 0 ≤ ∑ i, g i (T x) ^ 2 := by positivity
    have p' : 0 ≤ ∑ i, g i x ^ 2 := by positivity
    rcases p.eq_or_lt with z | z
    · rw [← z]; exact p'
    · rw [sq] at cs; exact le_of_mul_le_mul_left cs z
  exact le_antisymm (le y x) (le x y)

lemma sum_deg (h : Harmonics μ L deg e) (f : ℕ → ℝ) : ∑ i, f (deg i) = ∑ n ∈ Finset.Icc 1 L, mult n * f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 L) (g := deg) fun i _ => h.range i]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul, h.count n hn]

lemma mode_ortho (h : Harmonics μ L deg e) (i j : J) :
    ∫ x, freeMode deg e i x * freeMode deg e j x ∂μ = if i = j then (eig (deg i))⁻¹ else 0 := by
  have : ∀ x, freeMode deg e i x * freeMode deg e j x
      = ((√(eig (deg i)))⁻¹ * (√(eig (deg j)))⁻¹) * (e i x * e j x) := fun x => by unfold freeMode; ring
  simp only [this, integral_const_mul, h.ortho]
  split_ifs with c
  · subst c
    rw [mul_one, ← mul_inv, Real.mul_self_sqrt (by linarith [h.eig_ge i])]
  · simp

lemma mode_sq_int (h : Harmonics μ L deg e) (i : J) : Integrable (fun x => freeMode deg e i x ^ 2) μ := by
  refine Integrable.of_integral_ne_zero ?_
  have := h.mode_ortho i i
  simp only [← sq, ite_true] at this
  rw [this]
  exact inv_ne_zero (by linarith [h.eig_ge i])

/-- The variance of the field is `V⁻¹ ∑ d_n / (n(n+3))`, as in the note. -/
theorem modes [Nonempty X] (hV : 0 < vol μ) (h : Harmonics μ L deg e) : Modes μ (freeMode deg e) (sumG L / vol μ) where
  meas i := (h.meas i).const_mul _
  mean i := by unfold freeMode; rw [integral_const_mul, h.mean, mul_zero]
  diag x := by
    have c : ∀ y, ∑ i, freeMode deg e i y ^ 2 = ∑ i, freeMode deg e i x ^ 2 := fun y => diag_const h.rot y x
    have a : ∫ y, ∑ i, freeMode deg e i y ^ 2 ∂μ = sumG L := by
      rw [integral_finsetSum _ fun i _ => h.mode_sq_int i]
      have : ∀ i, ∫ y, freeMode deg e i y ^ 2 ∂μ = (eig (deg i))⁻¹ := fun i => by
        have := h.mode_ortho i i
        simpa only [← sq, ite_true] using this
      simp only [this]
      rw [h.sum_deg fun n => (eig n)⁻¹]
      rfl
    simp only [c, integral_const, smul_eq_mul] at a
    rw [eq_div_iff hV.ne', mul_comm]
    exact a

/-- `∬ G² = ∑ d_n / (n(n+3))²`. -/
theorem Q2_eq (h : Harmonics μ L deg e) : Modes.Q2 μ (freeMode deg e) = sumI L := by
  unfold Modes.Q2
  simp only [h.mode_ortho]
  have : ∀ i, ∑ j, (if i = j then (eig (deg i))⁻¹ else 0) ^ 2 = ((eig (deg i))⁻¹) ^ 2 := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  simp only [this]
  rw [h.sum_deg fun n => ((eig n)⁻¹) ^ 2]
  exact Finset.sum_congr rfl fun n _ => by rw [inv_pow, div_eq_mul_inv]; rfl

theorem gap [Nonempty X] (hV : 0 < vol μ) (h : Harmonics μ L deg e) : Modes.Gap μ (freeMode deg e) := by
  intro ω
  have m := h.modes hV
  have b := m.bdd_mode
  have ii : ∀ i j, Integrable (fun x => ω i * freeMode deg e i x * (ω j * freeMode deg e j x)) μ := fun i j => by
    have := ((b i).mul (b j)).int (μ := μ) |>.const_mul (ω i * ω j)
    refine this.congr (ae_of_all _ fun x => by ring)
  have e1 : ∀ x, field (freeMode deg e) ω x ^ 2
      = ∑ i, ∑ j, ω i * freeMode deg e i x * (ω j * freeMode deg e j x) := fun x => by
    unfold field; rw [sq, Finset.sum_mul_sum]
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
  simp_rw [integral_finsetSum _ fun j _ => ii _ j]
  have e2 : ∀ i j, ∫ x, ω i * freeMode deg e i x * (ω j * freeMode deg e j x) ∂μ
      = if i = j then ω i ^ 2 * (eig (deg i))⁻¹ else 0 := fun i j => by
    have : ∀ x, ω i * freeMode deg e i x * (ω j * freeMode deg e j x)
        = (ω i * ω j) * (freeMode deg e i x * freeMode deg e j x) := fun x => by ring
    simp only [this, integral_const_mul, h.mode_ortho]
    split_ifs with c
    · subst c; ring
    · simp
  simp only [e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (h.eig_ge i)) (sq_nonneg _)

end Harmonics

/-- **Theorem 4, law of the average field.**  For the field built from the harmonics of degree `1, …, L`, with the one-loop
counterterm, in the window `3 λ G_L + κ₋ √λ ≤ 4 (1-η)`, and with `λ = ℓ⁴`: the law of `y = λ^{1/4} φ̄` converges to
`exp(-V (y⁴/4 + κ y²/2))`.  The hypotheses are the Brascamp--Lieb inequality and the facts in `Harmonics`. -/
theorem sphere_law {μ : Measure X} [IsFiniteMeasure μ] (hV : 0 < vol μ) (κ η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1)
    {J : ℕ → Type*} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] (BL : ∀ L, BrascampLieb (J L))
    (deg : ∀ L, J L → ℕ) (e : ∀ L, J L → X → ℝ) (h : ∀ L, Harmonics μ L (deg L) (e L))
    (ℓ : ℕ → ℝ) (hℓ : ∀ L, 0 < ℓ L)
    (window : ∀ L, 3 * ℓ L ^ 4 * (sumG L / vol μ) + max (-κ) 0 * ℓ L ^ 2 ≤ 4 * (1 - η))
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) :
    Tendsto (fun L => ctExpect μ (stdGaussian (Coef (J L))) (field (freeMode (deg L) (e L))) (sumG L / vol μ) (ℓ L) κ F) atTop
      (𝓝 ((∫ s, F s * exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))
        / ∫ s, exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))) := by
  have : Nonempty X := by
    by_contra c
    rw [not_nonempty_iff] at c
    have : vol μ = 0 := by unfold vol; rw [Set.univ_eq_empty_iff.2 c]; simp
    exact hV.ne' this
  refine oneloop_law_window hV κ η⁻¹ (inv_pos.2 hη0).le _ _ ℓ (fun L => ((h L).modes hV).wickField) (fun L => ?_) hℓ
    (fun L => (window L).trans (by linarith)) F hF hF1
  have := ((h L).modes hV).variance_bounds hV (h L).rot ((h L).gap hV) (BL L) hη0 hη (window L)
  rwa [(h L).Q2_eq] at this

end DSTriviality
