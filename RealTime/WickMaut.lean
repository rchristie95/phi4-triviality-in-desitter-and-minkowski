import Mathlib

/-!
# The Mautner phenomenon

`mautner`: let `V i` be isometries of a Hilbert space and `A' i a` unitary operators such that `(V i)⁻¹ (A' i a) (V i)` tends strongly to one and `A' i a` tends strongly to `A a`, along an ultrafilter.  If the
matrix elements of `A a` tend to zero for `a → ∞`, then the matrix elements of `V i` tend to zero.  This is the main step of the theorem of Howe and Moore.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace RealTime.Wick

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem mautner [CompleteSpace K] {ι : Type*} (l : Ultrafilter ι) {V : ι → K →L[ℂ] K} (hV : ∀ i x, ‖V i x‖ = ‖x‖) {A : ℝ → K →L[ℂ] K} {A' B : ι → ℝ → K →L[ℂ] K}
    (iA : ∀ i a x y, inner ℂ (A' i a x) (A' i a y) = inner ℂ x y) (c : ∀ i a y, A' i a (V i y) = V i (B i a y)) (lA : ∀ a x, Tendsto (fun i => A' i a x) l (𝓝 (A a x)))
    (lB : ∀ a y, Tendsto (fun i => B i a y) l (𝓝 y)) (d : ∀ x y, Tendsto (fun a => inner ℂ x (A a y)) atTop (𝓝 0)) (x y : K) : Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0) := by
  have bd : ∀ i x, ‖inner ℂ (V i y) x‖ ≤ ‖y‖ * ‖x‖ := fun i x => (norm_inner_le_norm _ _).trans_eq (by rw [hV])
  have ex : ∀ x, ∃ b : ℂ, Tendsto (fun i => inner ℂ (V i y) x) l (𝓝 b) := fun x => by
    obtain ⟨b, -, hb⟩ := (isCompact_closedBall (0 : ℂ) (‖y‖ * ‖x‖)).ultrafilter_le_nhds (l.map fun i => inner ℂ (V i y) x) (by
      refine le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ?_))
      simpa using bd i x)
    exact ⟨b, hb⟩
  choose β hβ using ex
  let L : K →ₗ[ℂ] ℂ :=
    { toFun := β
      map_add' := fun x z => tendsto_nhds_unique (hβ (x + z)) (((hβ x).add (hβ z)).congr fun i => (inner_add_right _ _ _).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hβ (c • x)) (((hβ x).const_mul c).congr fun i => (inner_smul_right _ _ _).symm) }
  have le : ∀ x, ‖L x‖ ≤ ‖y‖ * ‖x‖ := fun x => le_of_tendsto (hβ x).norm (Eventually.of_forall fun i => bd i x)
  set v := (InnerProductSpace.toDual ℂ K).symm (L.mkContinuous _ le) with hv
  have rep : ∀ x, β x = inner ℂ v x := fun x => by rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
  have inv : ∀ a x, β (A a x) = β x := fun a x => by
    refine tendsto_nhds_unique (hβ (A a x)) ?_
    have t1 : Tendsto (fun i => inner ℂ (V i y) (A a x - A' i a x)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => bd i _) ?_
      have := ((tendsto_const_nhds (x := A a x)).sub (lA a x)).norm.const_mul ‖y‖
      simpa using this
    have t2 : Tendsto (fun i => inner ℂ (V i (y - B i a y)) (A' i a x)) l (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => ‖y - B i a y‖ * ‖x‖) (fun i => (norm_inner_le_norm _ _).trans_eq ?_) ?_
      · rw [hV]; congr 1
        rw [@norm_eq_sqrt_re_inner ℂ, iA, ← @norm_eq_sqrt_re_inner ℂ]
      · have := (((tendsto_const_nhds (x := y)).sub (lB a y)).norm).mul_const ‖x‖
        simpa using this
    have := (t1.add t2).add (hβ x)
    rw [zero_add, zero_add] at this
    refine this.congr fun i => ?_
    rw [map_sub, inner_sub_left, ← c, iA, inner_sub_right]; ring
  have z : ∀ x, β x = 0 := fun x => tendsto_nhds_unique (tendsto_const_nhds (x := β x)) ((d v x).congr fun a => by rw [← rep, inv])
  have := (Complex.continuous_conj.tendsto _).comp (hβ x)
  rw [z, map_zero] at this
  refine this.congr fun i => ?_
  simp [inner_conj_symm]

end RealTime.Wick
