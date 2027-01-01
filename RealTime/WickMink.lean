import RealTime.WickFlat
import RealTime.WickModels
import RealTime.WickTemp
import DSTriviality.BridgeLorentz

/-!
# The field operators on Minkowski space

`mink_field`: the field on the Fock space over `L²(d³p/2|p|)` has all the properties in `MinkowskiField`.
-/

open Filter Topology MeasureTheory FlatTriviality
open scoped ComplexConjugate InnerProductSpace Matrix

namespace RealTime.Wick

open DSTriviality.Mink

/-- Two fields. -/
lemma pairSum_two (c : Fin 2 → Fin 2 → ℂ) : pairSum c Finset.univ = c 0 1 := by
  rw [pairSum_rec (m := 0) (Finset.mem_univ _) fun j _ => Fin.zero_le j, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton, Finset.erase_singleton, pairSum_empty, mul_one]

/-! ### The theorem -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : OneP → H}

/-- **The field operators on Minkowski space.** -/
theorem mink_field (F : Fock e) : MinkowskiField wv (fun a Λ => Gam e (U a Λ)) (fun h => Wey e (Complex.I • wv h)) (e 0) (dom F wv) (fld F wv) (vcD F wv) := by
  have O := free_field F
  have wa : ∀ h g, wv (h + g) = wv h + wv g := fun h g => wL.map_add h g
  have ws : ∀ (t : ℝ) h, wv (t • h) = (t : ℂ) • wv h := fun t h => (wL.map_smul t h).trans (Complex.coe_smul t _).symm
  have ops := field_ops F wv wa ws (Φ := fun h => Wey e (Complex.I • wv h)) (fun _ => rfl) O.Φ_cyclic
  refine ⟨ops, fun h g => ?_, fun a Λ l x hx => ?_, fun a Λ h h' l m x y hxy => ?_, fun a Λ l l' k h => ?_, fun h g s => ?_, fun h => fld_zero F (wv_box h), fun x => fld_cont F wv_cont x,
    tempered_of ops LinearMap.id ((wv_cont.comp continuous_fst).inner (wv_cont.comp continuous_snd)), fun Λ l x y => ?_, fun l m m' hm => ?_⟩
  · have t := one_particle.two_point h g
    have e2 : wightman (fld F wv) (vcD F wv) [h, g] = inner ℂ (wv h) (wv g) := by
      have := ops.wick 2 ![h, g]
      rw [show List.ofFn ![h, g] = [h, g] by simp [List.ofFn_succ]] at this
      rw [this, pairSum_two]; rfl
    rw [e2]; exact t
  · exact Gam_dom F (U_iso l a) (fun f => (exists_moved l a f).imp fun f' c => wv_cov l a c) hx
  · exact Gam_fld F (U_iso l a) (wv_cov l a m) hxy
  · exact wm_inv F (U_iso k a) (h.imp fun f f' c => wv_cov k a c)
  · refine fld_comm F ?_
    rw [spacelike s.1 s.2.1 s.2.2, Complex.ofReal_im]
  · have E := O.rec_evol
    have li := Lor.inv l
    have u : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Lor.det l)
    have sp : ∀ t : ℝ, Gam e (U (Λ *ᵥ timeVec t) 1) = Gam e (U 0 Λ) * (DSTriviality.Mink.Ev fun ψ => e (Complex.I • ψ)) (Complex.I * ((-t : ℝ) : ℂ)) * Gam e (U 0 Λ⁻¹) := fun t => by
      rw [← O.Γ_time (-t), neg_neg, O.Γ_mul _ _ _ _ l lor_one, O.Γ_mul _ _ _ _ (Lor.mul l lor_one) li, mul_one, zero_add, Matrix.mulVec_zero, add_zero, u]
    set V := DSTriviality.Mink.Ev fun ψ => e (Complex.I • ψ) with hV
    have iso : ∀ x, ‖Gam e (U 0 Λ) x‖ = ‖x‖ := fun x => by rw [@norm_eq_sqrt_re_inner ℂ, Gam_iso F (U_iso l 0), ← @norm_eq_sqrt_re_inner ℂ]
    have iso' : ∀ x, ‖Gam e (U 0 Λ⁻¹) x‖ = ‖x‖ := fun x => by rw [@norm_eq_sqrt_re_inner ℂ, Gam_iso F (U_iso li 0), ← @norm_eq_sqrt_re_inner ℂ]
    have re : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
    refine ⟨fun z => inner ℂ x (Gam e (U 0 Λ) (V (-Complex.I * z) (Gam e (U 0 Λ⁻¹) y))), ?_, ?_, fun z hz => ?_, fun t => ?_⟩
    · have c := (E.cont (Gam e (U 0 Λ⁻¹) y)).comp (f := fun z : ℂ => -Complex.I * z) (s := {z | 0 ≤ z.im}) (Continuous.continuousOn (by fun_prop)) fun z hz => by
        rw [Set.mem_ofPred_eq, re]; exact hz
      exact ((innerSL ℂ x).continuous.comp (Gam e (U 0 Λ)).continuous).comp_continuousOn c
    · have d : DifferentiableOn ℂ (fun z : ℂ => V (-Complex.I * z)) {z | 0 < z.im} := E.holo.comp (by fun_prop) fun z hz => by
        rw [Set.mem_ofPred_eq, re]; exact hz
      have d2 : DifferentiableOn ℂ (fun z : ℂ => V (-Complex.I * z) (Gam e (U 0 Λ⁻¹) y)) {z | 0 < z.im} := d.clm_apply (differentiableOn_const _)
      exact ((innerSL ℂ x).comp (Gam e (U 0 Λ))).differentiable.comp_differentiableOn d2
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [iso]
      refine (E.contr _ (by rw [re]; exact hz) _).trans_eq (iso' y)
    · change inner ℂ x (Gam e (U 0 Λ) (V (-Complex.I * t) (Gam e (U 0 Λ⁻¹) y))) = inner ℂ x (Gam e (U (Λ *ᵥ timeVec t) 1) y)
      rw [sp t, show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]; rfl
  · exact wm_cluster F (V := fun v : P => U (emb v) 1) (fun v => U_iso lor_one _) (fun χ φ => decay χ φ) l m fun v => (hm v).imp fun f f' c => wv_cov lor_one _ c

/-- **From the lattice to the field operators.** -/
theorem crit_minkowski {ρ : Measure ℝ} (ok : LatOK ρ) (C : CritFree ρ) : CritMinkowski ρ := by
  obtain ⟨ex, E, d, h⟩ := C
  obtain ⟨H, i1, i2, i3, e, F⟩ := exists_fock OneP
  refine ⟨ex, E, d, fun J hJ L hL hE μ hμ => flat_moments ok hJ hL hμ (h J hJ L hL hE μ hμ), nk, wv, U, mE, one_particle, H, i1, i2, i3, e, _, _, _, free_field F, ⟨_, _, _, mink_field F⟩, fun J hJ L hL hE μ hμ f g hf hg => ?_⟩
  unfold eucVec
  rw [(free_field F).rec_inner f g hf hg]
  exact h J hJ L hL hE μ hμ (g - timeRefl f)

end RealTime.Wick
