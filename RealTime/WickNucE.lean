import RealTime.WickNucD

/-!
# Wave packets in several variables are products

The wave packets and the coefficients of `WickNucD.lean` for functions of `n` variables in `ℝ^ι`: a wave packet is the product of wave packets in one variable (`aa_prod`), and the coefficients of a product of functions are
the products of the coefficients (`cc_prod`).
-/

open Filter Topology MeasureTheory FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace ContDiff

namespace RealTime.Wick

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The `i`-th variable. -/
noncomputable def row (i : κ) (y : EuclideanSpace ℝ (κ × ι)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => y (i, j)

/-- The index of the `i`-th factor. -/
def spl (a : (κ × ι → ℤ) × (κ × ι → ℤ)) (i : κ) : (ι → ℤ) × (ι → ℤ) := (fun j => a.1 (i, j), fun j => a.2 (i, j))

/-- Indices are families of indices. -/
def sple : (κ → (ι → ℤ) × (ι → ℤ)) ≃ (κ × ι → ℤ) × (κ × ι → ℤ) where
  toFun b := (fun p => (b p.1).1 p.2, fun p => (b p.1).2 p.2)
  invFun := spl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype κ] [Fintype ι] in
lemma spl_sple (b : κ → (ι → ℤ) × (ι → ℤ)) : spl (sple b) = b := rfl

lemma row_norm (i : κ) (y : EuclideanSpace ℝ (κ × ι)) : ‖row i y‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖y (i, j)‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)

lemma pwv_prod (k : κ × ι → ℤ) (y : κ × ι → ℝ) : pwv k y = ∏ i, pwv (fun j => k (i, j)) fun j => y (i, j) := by
  simp only [pwv]
  rw [← Complex.exp_sum, Fintype.sum_prod_type, Finset.mul_sum]

lemma win_prod (y : EuclideanSpace ℝ (κ × ι)) : win (κ × ι) y = ∏ i, win ι (row i y) := by
  simp only [win_app]
  rw [Fintype.prod_prod_type]; push_cast; rfl

lemma wou_prod (y : EuclideanSpace ℝ (κ × ι)) : wou (κ × ι) y = ∏ i, wou ι (row i y) := by
  simp only [wou_app]
  rw [Fintype.prod_prod_type]; push_cast; rfl

/-- **Wave packets are products.** -/
lemma aa_prod (a : (κ × ι → ℤ) × (κ × ι → ℤ)) (y : EuclideanSpace ℝ (κ × ι)) : aa a y = ∏ i, aa (spl a i) (row i y) := by
  simp only [aa, atm_app, pwv_eq]
  rw [pwv_prod, wou_prod, ← Finset.prod_mul_distrib]; rfl

lemma uncurry_mp : MeasurePreserving (fun (z : κ → ι → ℝ) (p : κ × ι) => z p.1 p.2) volume volume := by
  have m : Measurable (fun (z : κ → ι → ℝ) (p : κ × ι) => z p.1 p.2) := by fun_prop
  refine ⟨m, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have : (fun (z : κ → ι → ℝ) (p : κ × ι) => z p.1 p.2) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext z; simp [Set.mem_pi]
  rw [this, volume_pi_pi, Fintype.prod_prod_type]
  simp only [volume_pi_pi]

/-- **The coefficients of a product are products.** -/
lemma cc_prod (a : (κ × ι → ℤ) × (κ × ι → ℤ)) {F : 𝓢(EuclideanSpace ℝ (κ × ι), ℂ)} {h : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)} (e : ∀ y, F y = ∏ i, h i (row i y)) :
    cc a F = ∏ i, cc (spl a i) (h i) := by
  have me : MeasurableEmbedding (fun (z : κ → ι → ℝ) (p : κ × ι) => z p.1 p.2) :=
    (MeasurableEquiv.curry κ ι ℝ).symm.measurableEmbedding
  simp only [cc_eq]
  rw [← uncurry_mp.integral_comp me, ← integral_fintype_prod_volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [pwv_prod, win_prod, e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; rfl

end RealTime.Wick
