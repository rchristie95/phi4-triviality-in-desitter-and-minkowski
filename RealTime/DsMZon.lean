import DSTriviality.SphRot

/-!
# The Laplace operator of the sphere on zonal functions

`zonal`: if `F(p) = h(p·q)` on the sphere then `ΔF(p) = (1 - c²) h''(c) - 4c h'(c)` with `c = p·q`.
-/

open MeasureTheory Filter Topology FlatTriviality

namespace RealTime.DsM

/-- The second derivative along a line. -/
lemma line2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x e : E} {φ : ℝ → ℝ} {v : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • e)) (φ s) s) (h2 : HasDerivAt φ v 0) : iteratedFDeriv ℝ 2 f x ![e, e] = v := by
  have l : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e s := fun s => by simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have c0 : Tendsto (fun s : ℝ => x + s • e) (𝓝 0) (𝓝 x) := by simpa using (l 0).continuousAt.tendsto
  have d1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e1 : (fun s : ℝ => fderiv ℝ f (x + s • e) e) =ᶠ[𝓝 0] φ := by
    filter_upwards [h1, c0.eventually d1] with s hs hd using ((hd.hasFDerivAt.comp_hasDerivAt s (l s)).unique hs)
  have d2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • e) := by simpa using d2.hasFDerivAt
  have e2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • e) e) (fderiv ℝ (fderiv ℝ f) x e e) 0 := by
    have := (d2'.comp_hasDerivAt (0 : ℝ) (l 0))
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) this)
  rw [iteratedFDeriv_two_apply]
  exact (e2.congr_of_eventuallyEq e1.symm).unique h2

/-- `p·q` after moving `p` along a line and back to the sphere. -/
lemma bl_der (c a b : ℝ) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + 2 * s * a + s ^ 2 ∧
    HasDerivAt (fun s : ℝ => (√(1 + 2 * s * a + s ^ 2))⁻¹ * (c + s * b)) ((√(1 + 2 * s * a + s ^ 2))⁻¹ * b - (c + s * b) * (a + s) * (√(1 + 2 * s * a + s ^ 2))⁻¹ ^ 3) s := by
  have o : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + 2 * s * a + s ^ 2 := (by fun_prop : Continuous fun s : ℝ => 1 + 2 * s * a + s ^ 2).continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [o] with s hs
  refine ⟨hs, ?_⟩
  have r := Real.sqrt_pos.2 hs
  have d0 : HasDerivAt (fun s : ℝ => 1 + 2 * s * a + s ^ 2) (2 * (a + s)) s := by
    have := ((((hasDerivAt_id s).const_mul 2).mul_const a).const_add 1).add (hasDerivAt_pow 2 s)
    exact this.congr_deriv (by push_cast; ring)
  have d1 := (d0.sqrt hs.ne').inv r.ne'
  have d2 : HasDerivAt (fun s : ℝ => c + s * b) b s := by simpa using ((hasDerivAt_id s).mul_const b).const_add c
  refine (d1.mul d2).congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp; ring

lemma bl_der2 (c a b : ℝ) : HasDerivAt (fun s : ℝ => (√(1 + 2 * s * a + s ^ 2))⁻¹ * b - (c + s * b) * (a + s) * (√(1 + 2 * s * a + s ^ 2))⁻¹ ^ 3) (-2 * (a * b) - c + 3 * c * a ^ 2) 0 := by
  have d0 : HasDerivAt (fun s : ℝ => 1 + 2 * s * a + s ^ 2) (2 * a) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a).const_add 1).add (hasDerivAt_pow 2 (0 : ℝ))
    exact this.congr_deriv (by push_cast; ring)
  have v : 1 + 2 * (0 : ℝ) * a + 0 ^ 2 = 1 := by ring
  have d1 : HasDerivAt (fun s : ℝ => (√(1 + 2 * s * a + s ^ 2))⁻¹) (-a) 0 := by
    refine ((d0.sqrt (by rw [v]; norm_num)).inv (by rw [v]; norm_num)).congr_deriv ?_
    rw [v]; simp
  have d2 : HasDerivAt (fun s : ℝ => c + s * b) b 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add c
  have d3 : HasDerivAt (fun s : ℝ => a + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  refine ((d1.mul_const b).sub ((d2.mul d3).mul (d1.pow 3))).congr_deriv ?_
  simp; ring

/-- **Zonal functions.** -/
theorem zonal {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) (q : S4) {h h' h'' : ℝ → ℝ} (e : ∀ p : S4, F p = h (inner ℝ (p : R5) (q : R5)))
    (d : ∀ c ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' c) c ∧ HasDerivAt h' (h'' c) c) (p : S4) :
    sphLap F p = (1 - inner ℝ (p : R5) (q : R5) ^ 2) * h'' (inner ℝ (p : R5) (q : R5)) - 4 * inner ℝ (p : R5) (q : R5) * h' (inner ℝ (p : R5) (q : R5)) := by
  have np : ‖(p : R5)‖ = 1 := by simp
  have nq : ‖(q : R5)‖ = 1 := by simp
  have p0 : (p : R5) ≠ 0 := fun k => by rw [k] at np; simp at np
  set c := inner ℝ (p : R5) (q : R5) with hc
  have cs := DSTriviality.S4.ext_smooth hF p0
  have ic : c ∈ Set.Icc (-1 : ℝ) 1 := by
    have := abs_real_inner_le_norm (p : R5) (q : R5); rw [np, nq, mul_one, abs_le] at this; exact this
  set B := EuclideanSpace.basisFun (Fin 5) ℝ with hB
  have ba : ∀ i (x : R5), inner ℝ x (B i) = x i := fun i x => by rw [hB, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
  have ba' : ∀ i (x : R5), inner ℝ (B i) x = x i := fun i x => by rw [real_inner_comm, ba]
  have key : ∀ i, iteratedFDeriv ℝ 2 (fun x : R5 => F (‖x‖⁻¹ • x)) (p : R5) ![B i, B i]
      = h'' c * ((q : R5) i - c * (p : R5) i) ^ 2 + h' c * (-2 * ((p : R5) i * (q : R5) i) - c + 3 * c * (p : R5) i ^ 2) := fun i => by
    set a := (p : R5) i with ha
    set b := (q : R5) i with hb
    set β : ℝ → ℝ := fun s => (√(1 + 2 * s * a + s ^ 2))⁻¹ * (c + s * b) with hβ
    set β' : ℝ → ℝ := fun s => (√(1 + 2 * s * a + s ^ 2))⁻¹ * b - (c + s * b) * (a + s) * (√(1 + 2 * s * a + s ^ 2))⁻¹ ^ 3 with hβ'
    have nr : ∀ s : ℝ, ‖(p : R5) + s • B i‖ = √(1 + 2 * s * a + s ^ 2) := fun s => by
      have : ‖(p : R5) + s • B i‖ ^ 2 = 1 + 2 * s * a + s ^ 2 := by
        rw [norm_add_sq_real, np, inner_smul_right, ba, norm_smul, B.norm_eq_one i, Real.norm_eq_abs, mul_one, sq_abs]; ring
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    have ps := bl_der c a b
    have val : ∀ s, 0 < 1 + 2 * s * a + s ^ 2 → F (‖(p : R5) + s • B i‖⁻¹ • ((p : R5) + s • B i)) = h (β s) ∧ β s ∈ Set.Icc (-1 : ℝ) 1 := fun s hs => by
      have n0 : ‖(p : R5) + s • B i‖ ≠ 0 := by rw [nr]; exact (Real.sqrt_pos.2 hs).ne'
      have n1 : ‖‖(p : R5) + s • B i‖⁻¹ • ((p : R5) + s • B i)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
      have k := e ⟨_, mem_sphere_zero_iff_norm.2 n1⟩
      have v : inner ℝ (‖(p : R5) + s • B i‖⁻¹ • ((p : R5) + s • B i)) (q : R5) = β s := by
        rw [inner_smul_left, inner_add_left, inner_smul_left, ba', nr]; simp [hβ, hc, hb]
      have w := abs_real_inner_le_norm (‖(p : R5) + s • B i‖⁻¹ • ((p : R5) + s • B i)) (q : R5)
      rw [n1, nq, mul_one, v, abs_le] at w
      simp only at k
      rw [v] at k
      exact ⟨k, w⟩
    have β0 : β 0 = c := by simp [hβ]
    have β0' : β' 0 = b - c * a := by simp [hβ']
    refine line2 (φ := fun s => h' (β s) * β' s) cs ?_ ?_
    · filter_upwards [ps, ps.eventually_nhds] with s hs hn
      refine (HasDerivAt.comp s (d _ (val s hs.1).2).1 hs.2).congr_of_eventuallyEq ?_
      filter_upwards [hn] with t ht using (val t ht.1).1
    · have d0 : HasDerivAt β (β' 0) 0 := ps.self_of_nhds.2
      have k : HasDerivAt h' (h'' c) (β 0) := by rw [β0]; exact (d c ic).2
      refine ((k.comp 0 d0).mul (bl_der2 c a b)).congr_deriv ?_
      have : (√(1 + 2 * (0 : ℝ) * a + 0 ^ 2))⁻¹ * b - (c + 0 * b) * (a + 0) * (√(1 + 2 * (0 : ℝ) * a + 0 ^ 2))⁻¹ ^ 3 = b - c * a := β0'
      simp only [Function.comp, β0, β0', this]; ring
  have s1 : ∑ i, (p : R5) i ^ 2 = 1 := by have := EuclideanSpace.norm_sq_eq (p : R5); rw [np] at this; simpa using this.symm
  have s2 : ∑ i, (q : R5) i ^ 2 = 1 := by have := EuclideanSpace.norm_sq_eq (q : R5); rw [nq] at this; simpa using this.symm
  have s3 : ∑ i, (p : R5) i * (q : R5) i = c := by rw [hc, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  unfold sphLap
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  simp only [key]
  rw [Fin.sum_univ_five] at s1 s2 s3 ⊢
  linear_combination (h'' c * c ^ 2 + 3 * c * h' c) * s1 + h'' c * s2 + (-2 * c * h'' c - 2 * h' c) * s3

end RealTime.DsM
