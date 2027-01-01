import RealTime.DsMThBasic

/-!
# KMS from analytic continuation of vectors

`V s` is a one-parameter group of unitary operators on a Hilbert space and `ψ`, `φ` are continuous vector-valued functions on the strip `0 ≤ Im z ≤ a`, holomorphic inside, with
`ψ (z + t) = V t (ψ z)`.  Then `s ↦ ⟨ψ 0, V s φ 0⟩` continues to the strip of width `2a`, with upper boundary value `⟨ψ (ia), V s φ (ia)⟩` (`isKMS_of_vectors`).
In the applications `ψ 0 = w f` is the vector of a test function in a wedge and `ψ (iπ)` is the vector of the reflected function: this is `w f ∈ dom Δ^{1/2}`.

This general file has the same content as `RealTime/KmsVec.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A one-parameter group of operators that preserve the inner product. -/
structure UGroup (V : ℝ → K →L[ℂ] K) : Prop where
  iso : ∀ s x y, inner ℂ (V s x) (V s y) = inner ℂ x y
  zero : V 0 = 1
  add : ∀ s t, V (s + t) = V s * V t

lemma UGroup.cancel {V : ℝ → K →L[ℂ] K} (hV : UGroup V) (t : ℝ) (x : K) : V t (V (-t) x) = x := by
  have := congrArg (fun A : K →L[ℂ] K => A x) (hV.add t (-t))
  rw [add_neg_cancel, hV.zero] at this
  exact this.symm

lemma UGroup.adj {V : ℝ → K →L[ℂ] K} (hV : UGroup V) (t : ℝ) (x y : K) : inner ℂ (V (-t) x) y = inner ℂ x (V t y) := by
  rw [← hV.iso t, hV.cancel]

lemma UGroup.norm {V : ℝ → K →L[ℂ] K} (hV : UGroup V) (t : ℝ) (x : K) : ‖V t x‖ = ‖x‖ := by
  have := hV.iso t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)

/-- A continuous orbit in the strip `0 ≤ Im z ≤ a`, holomorphic inside. -/
structure Orbit (V : ℝ → K →L[ℂ] K) (a : ℝ) (ψ : ℂ → K) : Prop where
  cont : ContinuousOn ψ (strip a)
  holo : ∀ χ, DifferentiableOn ℂ (fun z => inner ℂ χ (ψ z)) (strip' a)
  shift : ∀ z ∈ strip a, ∀ t : ℝ, ψ (z + t) = V t (ψ z)

lemma Orbit.bdd {V : ℝ → K →L[ℂ] K} (hV : UGroup V) {a : ℝ} {ψ : ℂ → K} (h : Orbit V a ψ) : ∃ C : ℝ, ∀ z ∈ strip a, ‖ψ z‖ ≤ C := by
  have c : ContinuousOn (fun y : ℝ => ψ (I * y)) (Icc 0 a) := h.cont.comp (by fun_prop) fun y hy => ⟨by simpa using hy.1, by simpa using hy.2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨C, fun z hz => ?_⟩
  have e : z = I * z.im + (z.re : ℂ) := by apply Complex.ext <;> simp
  rw [e, h.shift _ ⟨by simpa using hz.1, by simpa using hz.2⟩, hV.norm]
  exact hC _ hz

section
variable {V : ℝ → K →L[ℂ] K} (hV : UGroup V) {a : ℝ} {ψ φ : ℂ → K} (hψ : Orbit V a ψ) (hφ : Orbit V a φ)
include hV hψ hφ

/-- The inner product depends only on the sum of the arguments. -/
lemma orbit_split {α τ : ℝ} {b : ℂ} (h1 : 0 < α ∧ α < a) (h2 : 0 < α + τ ∧ α + τ < a) (h3 : b ∈ strip' a) (h4 : b + I * τ ∈ strip' a) :
    inner ℂ (ψ (I * (α + τ : ℝ))) (φ b) = inner ℂ (ψ (I * α)) (φ (b + I * τ)) := by
  set T : Set ℂ := {t | I * α + t ∈ strip' a ∧ b + t ∈ strip' a} with hT
  have To : IsOpen T := ((strip'_open a).preimage (by fun_prop : Continuous fun t : ℂ => I * α + t)).inter ((strip'_open a).preimage (by fun_prop : Continuous fun t : ℂ => b + t))
  have Tc : Convex ℝ T := ((strip'_conv a).translate_preimage_right (I * α)).inter ((strip'_conv a).translate_preimage_right b)
  have sm : ∀ t, I * (α : ℂ) + t ∈ strip' a → I * (α : ℂ) - conj t ∈ strip' a := fun t ht => by simpa [strip'] using ht
  let g : ℂ → ℂ := fun t => inner ℂ (ψ (I * α - conj t)) (φ b) - inner ℂ (ψ (I * α)) (φ (b + t))
  have gd : DifferentiableOn ℂ g T := by
    intro t ht
    refine (DifferentiableAt.sub ?_ ?_).differentiableWithinAt
    · have d := (hψ.holo (φ b)).differentiableAt ((strip'_open a).mem_nhds (sm t ht.1))
      have d2 : DifferentiableAt ℂ (fun s : ℂ => inner ℂ (φ b) (ψ (I * α - s))) (conj t) :=
        d.comp (conj t) ((differentiableAt_const _).sub differentiableAt_id)
      have d3 := d2.conj_conj
      rw [Complex.conj_conj] at d3
      refine d3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [Function.comp, inner_conj_symm]
    · exact ((hφ.holo (ψ (I * α))).differentiableAt ((strip'_open a).mem_nhds ht.2)).comp t ((differentiableAt_const _).add differentiableAt_id)
  have z0 : (0 : ℂ) ∈ T := ⟨by simpa [strip'] using h1, by simpa using h3⟩
  have real : ∀ s : ℝ, g s = 0 := fun s => by
    have e1 : I * (α : ℂ) - conj (s : ℂ) = I * α + ((-s : ℝ) : ℂ) := by rw [conj_ofReal]; push_cast; ring
    simp only [g]
    rw [e1, hψ.shift _ (strip'_sub a (by simpa [strip'] using h1)), hφ.shift _ (strip'_sub a h3), hV.adj, sub_self]
  have an : AnalyticOnNhd ℂ g T := gd.analyticOnNhd To
  have fr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
    exact t.frequently (Eventually.frequently (Eventually.of_forall real))
  have zT : I * (τ : ℂ) ∈ T := ⟨by rw [← mul_add]; simpa [strip'] using h2, h4⟩
  have := an.eqOn_zero_of_preconnected_of_frequently_eq_zero Tc.isPreconnected z0 fr zT
  have k := sub_eq_zero.1 this
  rw [← k]
  congr 2
  simp only [map_mul, conj_I, conj_ofReal]; push_cast; ring

/-- **KMS from vectors.** -/
theorem isKMS_of_vectors (ha : 0 < a) : IsKMS (2 * a) (fun s => inner ℂ (ψ 0) (V s (φ 0))) (fun s => inner ℂ (ψ (I * a)) (V s (φ (I * a)))) := by
  obtain ⟨C, hC⟩ := hψ.bdd hV
  obtain ⟨C', hC'⟩ := hφ.bdd hV
  have m1 : ∀ z ∈ strip (2 * a), I * ((z.im / 2 : ℝ) : ℂ) ∈ strip a := fun z hz => ⟨by have := hz.1; simp; linarith, by have := hz.2; simp; linarith⟩
  have m2 : ∀ z ∈ strip (2 * a), (z.re : ℂ) + I * ((z.im / 2 : ℝ) : ℂ) ∈ strip a := fun z hz => ⟨by have := hz.1; simp; linarith, by have := hz.2; simp; linarith⟩
  refine ⟨fun z => inner ℂ (ψ (I * ((z.im / 2 : ℝ) : ℂ))) (φ ((z.re : ℂ) + I * ((z.im / 2 : ℝ) : ℂ))), ?_, ?_, ⟨C * C', fun z hz => ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · exact (hψ.cont.comp (by fun_prop) m1).inner (hφ.cont.comp (by fun_prop) m2)
  · intro z0 hz0
    set θ := z0.im / 2 with hθ
    have t0 : 0 < θ := half_pos hz0.1
    have t1 : θ < a := by have := hz0.2; rw [hθ]; linarith
    have o : IsOpen {z : ℂ | θ < z.im ∧ z.im < θ + a} := (isOpen_Ioo (a := θ) (b := θ + a)).preimage continuous_im
    have mz : z0 ∈ {z : ℂ | θ < z.im ∧ z.im < θ + a} := ⟨by rw [hθ]; linarith [hz0.1], by rw [hθ]; linarith [hz0.2]⟩
    have d : DifferentiableAt ℂ (fun z => inner ℂ (ψ (I * θ)) (φ (z - I * θ))) z0 := by
      refine ((hφ.holo (ψ (I * θ))).differentiableAt ((strip'_open a).mem_nhds ?_)).comp z0 (differentiableAt_id.sub (differentiableAt_const _))
      exact ⟨by simpa using mz.1, by have := mz.2; simp; linarith⟩
    refine (d.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(o.inter (strip'_open (2 * a))).mem_nhds ⟨mz, hz0⟩] with z hz
    have h := orbit_split hV hψ hφ (α := θ) (τ := z.im / 2 - θ) (b := (z.re : ℂ) + I * ((z.im / 2 : ℝ) : ℂ)) ⟨t0, t1⟩
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ ⟨by simpa using hz.2.1, by have := hz.2.2; simp; linarith⟩ ⟨by have := hz.1.1; simp; linarith, by have := hz.1.2; simp; linarith⟩
    rw [add_sub_cancel] at h
    rw [h]; congr 2
    conv_rhs => rw [← re_add_im z]
    push_cast; ring
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC _ (m1 z hz)) (hC' _ (m2 z hz)) (norm_nonneg _) ((norm_nonneg _).trans (hC _ (m1 z hz))))
  · have e : (s : ℂ) = 0 + (s : ℂ) := (zero_add _).symm
    simp only [ofReal_im, zero_div, ofReal_zero, mul_zero, add_zero, ofReal_re]
    rw [e, hφ.shift 0 ⟨le_rfl, ha.le⟩]
  · have i1 : ((s : ℂ) + I * ((2 * a : ℝ) : ℂ)).im = 2 * a := by simp
    have i2 : ((s : ℂ) + I * ((2 * a : ℝ) : ℂ)).re = s := by simp
    simp only [i1, i2]
    rw [mul_div_cancel_left₀ _ two_ne_zero, add_comm (s : ℂ), hφ.shift _ ⟨by simpa using ha.le, by simp⟩]

end

end RealTime.DsM.Th
