import DSTriviality.WalkTree

/-!
# The first-order tree bound in the normalisation of `sphere_paper.tex`

Weight `exp(½ ∑ J_xy φ_x φ_y - ∑ (λ₀ φ_x⁴ + ½ μ_x φ_x²))` on a finite set, `λ₀ > 0`, `J ≥ 0` symmetric, and any real `μ_x`.
Then `0 ≤ -U₄(x,y,z,z') ≤ 24 λ₀ ∑_u G(x,u) G(y,u) G(z,u) G(z',u)`.
-/

open MeasureTheory Real

namespace DSTriviality.Sphere

open PhiFour

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Expectation with the weight of the paper. -/
noncomputable def ex (l : ℝ) (mu : ι → ℝ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  (∫ φ : ι → ℝ, f φ * exp (1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y - ∑ x, (l * φ x ^ 4 + 1 / 2 * mu x * φ x ^ 2)))
    / ∫ φ : ι → ℝ, exp (1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y - ∑ x, (l * φ x ^ 4 + 1 / 2 * mu x * φ x ^ 2))

/-- The two-point function. -/
noncomputable def G2 (l : ℝ) (mu : ι → ℝ) (J : Matrix ι ι ℝ) (x y : ι) : ℝ := ex l mu J fun φ => φ x * φ y

/-- The fourth cumulant. -/
noncomputable def C4 (l : ℝ) (mu : ι → ℝ) (J : Matrix ι ι ℝ) (x y z w : ι) : ℝ :=
  ex l mu J (fun φ => φ x * φ y * φ z * φ w) - G2 l mu J x y * G2 l mu J z w - G2 l mu J x z * G2 l mu J y w
    - G2 l mu J x w * G2 l mu J y z

omit [DecidableEq ι] in
lemma ex_eq (l : ℝ) (mu : ι → ℝ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ex l mu J f = avg (fun _ => 4 * l) mu J f := by
  have h : ∀ φ : ι → ℝ, exp (1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y - ∑ x, (l * φ x ^ 4 + 1 / 2 * mu x * φ x ^ 2))
      = weight (fun _ => 4 * l) mu J φ := fun φ => by
    unfold weight site pair
    congr 1
    rw [sub_eq_add_neg, add_comm]
    refine congrArg (fun t => -t + _) (Finset.sum_congr rfl fun x _ => by ring)
  simp only [ex, avg, h]

omit [DecidableEq ι] in
lemma C4_eq (l : ℝ) (mu : ι → ℝ) (J : Matrix ι ι ℝ) (x y z w : ι) :
    C4 l mu J x y z w = U4 (fun _ => 4 * l) mu J x y z w := by
  simp only [C4, U4, G2, S2, S4, ex_eq]

variable {l : ℝ} (hl : 0 < l) {J : Matrix ι ι ℝ} (hJ : ∀ x y, 0 ≤ J x y) (hs : J.IsSymm)
include hl hJ hs

/-- **The tree bound with a coupling constant.** -/
theorem tree24 (mu : ι → ℝ) (x y z w : ι) :
    0 ≤ -C4 l mu J x y z w ∧
    -C4 l mu J x y z w ≤ 24 * l * ∑ u, G2 l mu J x u * G2 l mu J y u * G2 l mu J z u * G2 l mu J w u := by
  have h4 : ∀ _ : ι, (0:ℝ) < 4 * l := fun _ => by positivity
  rw [C4_eq]
  refine ⟨neg_nonneg.2 (lebowitz h4 hJ x y z w), (walk_tree h4 hJ hs mu x y z w).trans_eq ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [G2, S2, ex_eq]
  ring

/-- The bound for `W = 3⟨X²⟩² - ⟨X⁴⟩ = -∑ c c c c U₄`, `X = ∑ c_x φ_x`, `c ≥ 0`: at most `24 λ₀ ∑_u R(u)⁴`,
`R(u) = ∑_x c_x G(x,u)`. -/
theorem tree24_sum (mu : ι → ℝ) {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) :
    ∑ x, ∑ y, ∑ z, ∑ w, c x * c y * c z * c w * -C4 l mu J x y z w ≤ 24 * l * ∑ u, (∑ x, c x * G2 l mu J x u) ^ 4 := by
  calc _ ≤ ∑ x, ∑ y, ∑ z, ∑ w, c x * c y * c z * c w
        * (24 * l * ∑ u, G2 l mu J x u * G2 l mu J y u * G2 l mu J z u * G2 l mu J w u) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (tree24 hl hJ hs mu x y z w).2 ?_
        have := hc x; have := hc y; have := hc z; have := hc w
        positivity
    _ = ∑ x, ∑ y, ∑ z, ∑ w, ∑ u, 24 * l * ((c x * G2 l mu J x u) * (c y * G2 l mu J y u) * (c z * G2 l mu J z u)
        * (c w * G2 l mu J w u)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u, 24 * l * (∑ x, c x * G2 l mu J x u) ^ 4 := by
        have e : ∀ x y z, (∑ w, ∑ u, 24 * l * ((c x * G2 l mu J x u) * (c y * G2 l mu J y u) * (c z * G2 l mu J z u)
            * (c w * G2 l mu J w u))) = ∑ u, 24 * l * ((c x * G2 l mu J x u) * (c y * G2 l mu J y u)
            * (c z * G2 l mu J z u) * ∑ w, c w * G2 l mu J w u) := fun x y z => by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        simp only [e]
        have e2 : ∀ x y, (∑ z, ∑ u, 24 * l * ((c x * G2 l mu J x u) * (c y * G2 l mu J y u)
            * (c z * G2 l mu J z u) * ∑ w, c w * G2 l mu J w u)) = ∑ u, 24 * l * ((c x * G2 l mu J x u)
            * (c y * G2 l mu J y u) * (∑ z, c z * G2 l mu J z u) * ∑ w, c w * G2 l mu J w u) := fun x y => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        simp only [e2]
        have e3 : ∀ x, (∑ y, ∑ u, 24 * l * ((c x * G2 l mu J x u) * (c y * G2 l mu J y u)
            * (∑ z, c z * G2 l mu J z u) * ∑ w, c w * G2 l mu J w u)) = ∑ u, 24 * l * ((c x * G2 l mu J x u)
            * (∑ y, c y * G2 l mu J y u) * (∑ z, c z * G2 l mu J z u) * ∑ w, c w * G2 l mu J w u) := fun x => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        simp only [e3]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ = _ := by rw [Finset.mul_sum]

end DSTriviality.Sphere
