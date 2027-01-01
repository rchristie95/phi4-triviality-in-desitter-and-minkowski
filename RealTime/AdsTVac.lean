import RealTime.AdsTReal
import RealTime.AdsTPos

/-!
# The vacuum is the only state of energy zero

`Cluster C`: the covariance goes to zero for large separation in time.  `vac_one`, `vac_fock`: then `exp(-tH) → 0` strongly on the one-particle space, and `exp(-tH)` converges strongly to the projection onto the vacuum
on the Fock space.  `cluster_le`: it is enough to compare `C` with a covariance that has this property.
-/

open MeasureTheory Filter Topology
open FlatTriviality

namespace RealTime.AdsT

/-- The correlations go to zero for large separation in time. -/
def Cluster (C : HTest → HTest → ℝ) : Prop := ∀ f g : HTest, Tendsto (fun t : ℝ => C f (slide (tvec t) g)) atTop (𝓝 0)

section theory
variable {C : HTest → HTest → ℝ} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {v : HTest → H} {E : ℂ → H →L[ℂ] H} {W : (Fin 3 → ℝ) → H →L[ℂ] H} {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {W₁ : (Fin 3 → ℝ) → K →L[ℂ] K}

/-- `‖exp(-tH) x‖² = ⟨x, exp(-2tH) x⟩`. -/
lemma dyn_sq (D : Dynamics k E₁ W₁) {t : ℝ} (ht : 0 ≤ t) (x : K) : ((‖E₁ t x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x (E₁ ((2 * t : ℝ) : ℂ) x) := by
  have t0 : 0 ≤ (t : ℂ).re := ht
  have := D.adj t t0 x (E₁ t x)
  have s : star (t : ℂ) = t := Complex.conj_ofReal t
  rw [s, inner_self_eq_norm_sq_to_K] at this
  rw [show ((2 * t : ℝ) : ℂ) = (t : ℂ) + t by push_cast; ring, D.add _ _ t0 t0]
  refine Eq.trans ?_ this
  push_cast; rfl

/-- Strong convergence on a dense set of vectors is enough. -/
lemma dyn_lim (D : Dynamics k E₁ W₁) {P : K →L[ℂ] K} (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (h : ∀ f, PosT f → Tendsto (fun t : ℝ => E₁ t (k f)) atTop (𝓝 (P (k f)))) (x : K) : Tendsto (fun t : ℝ => E₁ t x) atTop (𝓝 (P x)) := by
  have sp : ∀ y ∈ Submodule.span ℂ (k '' {f | PosT f}), Tendsto (fun t : ℝ => E₁ t y) atTop (𝓝 (P y)) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨f, hf, rfl⟩ := hy; exact h f hf
    | zero => simp
    | add y z _ _ a b => simpa only [map_add] using a.add b
    | smul c y _ a => simpa only [map_smul] using a.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 (D.dense x) (ε / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (sp y hy)) (ε / 3) (by positivity), eventually_ge_atTop 0] with t ht t0
  rw [dist_eq_norm] at d ht ⊢
  have a := (D.contr t (show 0 ≤ (t : ℂ).re from t0) (x - y))
  have b := hP (y - x)
  rw [norm_sub_rev y x] at b
  rw [map_sub] at a b
  have e : E₁ t x - P x = (E₁ t x - E₁ t y) + (E₁ t y - P y) + (P y - P x) := by abel
  rw [e]
  have := norm_add₃_le (a := E₁ t x - E₁ t y) (b := E₁ t y - P y) (c := P y - P x)
  linarith

/-- A vector that does not move in real time has energy zero. -/
lemma dyn_fix (D : Dynamics k E₁ W₁) {x : K} (hx : ∀ t : ℝ, E₁ (Complex.I * t) x = x) {z : ℂ} (hz : 0 ≤ z.re) : E₁ z x = x := by
  have cl : closure {z : ℂ | 0 < z.re} = {z | 0 ≤ z.re} := Complex.closure_setOfPred_lt_re 0
  have d : DiffContOnCl ℂ (fun z => E₁ z x - x) {z | 0 < z.re} := by
    refine ⟨fun z hz => ?_, ?_⟩
    · exact ((D.holo z hz).clm_apply (differentiableWithinAt_const x)).sub_const x
    · rw [cl]; exact (D.cont x).sub continuousOn_const
  have b : ∀ z : ℂ, 0 ≤ z.re → ‖E₁ z x - x‖ ≤ 2 * ‖x‖ := fun z hz => (norm_sub_le _ _).trans (by linarith [D.contr z hz x])
  have := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 0) d ⟨0, two_pos, 0, ?_⟩ ?_ (fun t => ?_) hz
  · exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · refine Asymptotics.IsBigO.of_bound (2 * ‖x‖) ?_
    refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    simpa using b z (le_of_lt hz)
  · exact Filter.isBoundedUnder_of_eventually_le (a := 2 * ‖x‖) ((eventually_ge_atTop 0).mono fun t ht => b t ht)
  · rw [mul_comm, hx t, sub_self, norm_zero]

variable (T : Theory C v E W k E₁ W₁)
include T

lemma one_val {f g : HTest} (hf : PosT f) (hg : PosT g) {t : ℝ} (ht : 0 ≤ t) : inner ℂ (k f) (E₁ t (k g)) = (C (trefl f) (slide (tvec t) g) : ℂ) := by
  rw [T.dyn_one.euclid t ht g hg, T.inner_one f _ hf (pos_slide ht hg)]

/-- The correlation at equal test functions decreases in time. -/
lemma cov_anti {a : HTest} (ha : PosT a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : C (trefl a) (slide (tvec t) a) ≤ C (trefl a) (slide (tvec s) a) := by
  have D := T.dyn_one
  have val : ∀ {t : ℝ}, 0 ≤ t → C (trefl a) (slide (tvec t) a) = ‖E₁ ((t / 2 : ℝ) : ℂ) (k a)‖ ^ 2 := fun {t} ht => by
    have := dyn_sq D (half_pos' ht) (k a)
    rw [mul_div_cancel₀ t two_ne_zero, one_val T ha ha ht] at this
    exact_mod_cast this.symm
  have ht := hs.trans hst
  rw [val hs, val ht]
  have e : (((t / 2 : ℝ)) : ℂ) = (((t - s) / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) := by push_cast; ring
  have d0 : 0 ≤ (((t - s) / 2 : ℝ) : ℂ).re := half_pos' (sub_nonneg.2 hst)
  rw [e, D.add _ _ d0 (show 0 ≤ ((s / 2 : ℝ) : ℂ).re from half_pos' hs)]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.contr _ d0 _) 2
where
  half_pos' {x : ℝ} (h : 0 ≤ x) : 0 ≤ x / 2 := by linarith

/-- **No one-particle state of energy zero.** -/
theorem vac_one (cl : Cluster C) (x : K) : Tendsto (fun t : ℝ => E₁ t x) atTop (𝓝 0) := by
  have := dyn_lim T.dyn_one (P := 0) (fun x => by simp) (fun f hf => ?_) x
  · simpa using this
  change Tendsto (fun t : ℝ => E₁ t (k f)) atTop (𝓝 (0 : K))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have a : Tendsto (fun t : ℝ => ‖E₁ t (k f)‖ ^ 2) atTop (𝓝 0) := by
    refine ((cl (trefl f) f).comp (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := dyn_sq T.dyn_one ht (k f)
    rw [one_val T hf hf (by positivity)] at this
    exact_mod_cast this.symm
  simpa [Real.sqrt_sq] using a.sqrt

/-- **The vacuum is the only state of energy zero**: `exp(-tH)` converges strongly to the projection onto the vacuum. -/
theorem vac_fock (cl : Cluster C) (x : H) : Tendsto (fun t : ℝ => E t x) atTop (𝓝 (inner ℂ (v 0) x • v 0)) := by
  have z0 : PosT 0 := posT_zero
  let P : H →L[ℂ] H := (innerSL ℂ (v 0)).smulRight (v 0)
  have Pv : ∀ x, P x = inner ℂ (v 0) x • v 0 := fun _ => rfl
  have hP : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x => by
    rw [Pv, norm_smul, T.vac_norm, mul_one]
    exact (norm_inner_le_norm _ _).trans (by rw [T.vac_norm, one_mul])
  refine dyn_lim T.dyn hP (fun f hf => ?_) x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℂ := inner ℂ (v 0) (v f) with hc
  have cv : c = ((Real.exp (-(C f f) / 2) : ℝ) : ℂ) := by
    rw [hc, T.inner_field 0 f z0 hf]
    have : f - trefl 0 = f := ext_val fun y => by rw [sub_val, trefl_val, zero_val, sub_zero]
    rw [this]
  have sq' : ∀ t : ℝ, 0 ≤ t → ‖E t (v f) - P (v f)‖ ^ 2 = Real.exp (-C f f) * Real.exp (C (trefl f) (slide (tvec (2 * t)) f)) - Real.exp (-C f f) := fun t ht => by
    have t0 : 0 ≤ (t : ℂ).re := ht
    have e1 : inner ℂ (v 0) (E t (v f)) = c := by
      have := T.dyn.adj t t0 (v 0) (v f)
      rwa [T.vac_time t t0, Complex.star_def, Complex.conj_ofReal, eq_comm] at this
    have e2 := dyn_sq T.dyn ht (v f)
    have e3 := T.free ((2 * t : ℝ) : ℂ) (show 0 ≤ ((2 * t : ℝ) : ℂ).re by simpa using ht) f f hf hf
    rw [one_val T hf hf (by positivity), ← e2, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at e3
    have e3 := Complex.ofReal_injective e3
    have cr : inner ℂ (v 0) (v 0) = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; simp
    have e4 : ((‖E t (v f) - P (v f)‖ ^ 2 : ℝ) : ℂ) = ((‖E t (v f)‖ ^ 2 - Real.exp (-C f f) : ℝ) : ℂ) := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E t (v f) - P (v f))
      have e5 : inner ℂ (E t (v f)) (v 0) = star c := by rw [← e1, Complex.star_def, inner_conj_symm]
      have e6 : star c * c = ((Real.exp (-C f f) : ℝ) : ℂ) := by
        rw [cv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [inner_sub_left, inner_sub_right, inner_sub_right, Pv, ← hc, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, e1, e5, cr, inner_self_eq_norm_sq_to_K] at this
      rw [Complex.ofReal_sub, ← e6, Complex.ofReal_pow, Complex.ofReal_pow]
      refine this.symm.trans ?_
      rw [Complex.star_def]
      have q : (RCLike.ofReal ‖E t (v f)‖ : ℂ) = (‖E t (v f)‖ : ℂ) := rfl
      rw [q]; ring
    have e4 := Complex.ofReal_injective e4
    rw [e4, e3, show -(C f f + C f f) / 2 = -C f f by ring]
  have a : Tendsto (fun t : ℝ => ‖E t (v f) - P (v f)‖ ^ 2) atTop (𝓝 0) := by
    have l := (cl (trefl f) f).comp (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))
    have l := (((Real.continuous_exp.tendsto _).comp l).const_mul (Real.exp (-C f f))).sub_const (Real.exp (-C f f))
    rw [Real.exp_zero, mul_one, sub_self] at l
    refine l.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (sq' t ht).symm
  simpa [Real.sqrt_sq] using a.sqrt

/-- No one-particle vector is at rest in real time. -/
theorem vac_one_fix (cl : Cluster C) {x : K} (hx : ∀ t : ℝ, E₁ (Complex.I * t) x = x) : x = 0 := by
  have := vac_one T cl x
  refine tendsto_nhds_unique (f := fun _ : ℝ => x) (l := atTop) tendsto_const_nhds (this.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht using dyn_fix T.dyn_one hx (show 0 ≤ (t : ℂ).re from ht)

/-- Only the vacuum is invariant in real time. -/
theorem vac_fock_fix (cl : Cluster C) {x : H} (hx : ∀ t : ℝ, E (Complex.I * t) x = x) : x = inner ℂ (v 0) x • v 0 := by
  have := vac_fock T cl x
  refine tendsto_nhds_unique (f := fun _ : ℝ => x) (l := atTop) tendsto_const_nhds (this.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht using dyn_fix T.dyn hx (show 0 ≤ (t : ℂ).re from ht)

end theory

end RealTime.AdsT
