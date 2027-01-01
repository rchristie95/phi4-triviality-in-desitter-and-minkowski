import RealTime.SpecMink3

/-! # The joint spectrum of energy and momentum on Minkowski space: proof of `MinkowskiSpectrum` -/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : H →ₗᵢ[ℂ] Lp ℂ 2 ν} {p : Ω → Fin 4 → ℝ} {P : Set (Fin 4 → ℝ) → H →L[ℂ] H}

lemma pvm_one (E : ∀ B, MeasurableSet B → ∀ x, J (P B x) =ᵐ[ν] (p ⁻¹' B).indicator (J x)) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) (h : ∀ ω, p ω ∈ B) : P B = 1 := by
  ext x
  refine J.injective (Lp.ext ?_)
  filter_upwards [E B hB x] with ω h1
  rw [h1, Set.indicator_of_mem (show ω ∈ p ⁻¹' B from h ω)]; rfl

lemma pvm_fix (E : ∀ B, MeasurableSet B → ∀ x, J (P B x) =ᵐ[ν] (p ⁻¹' B).indicator (J x)) {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) (x : H) : P B x = x ↔ ∀ᵐ ω ∂ν, p ω ∉ B → J x ω = 0 := by
  constructor
  · intro h
    have := E B hB x; rw [h] at this
    filter_upwards [this] with ω h1 h2
    rw [h1]; exact Set.indicator_of_notMem (show ω ∉ p ⁻¹' B from h2) _
  · intro h
    refine J.injective (Lp.ext ?_)
    filter_upwards [E B hB x, h] with ω h1 h2
    rw [h1]
    by_cases hω : ω ∈ p ⁻¹' B
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, h2 hω]

/-- The spectrum, if `H` contains a vector without zeros. -/
lemma pvm_spec (E : ∀ B, MeasurableSet B → ∀ x, J (P B x) =ᵐ[ν] (p ⁻¹' B).indicator (J x)) {V : Set (Fin 4 → ℝ)} (cl : IsClosed V) (hV : ∀ ω, p ω ∈ V)
    (hit : ∀ O, IsOpen O → ∀ q ∈ O, q ∈ V → ¬ ∀ᵐ ω ∂ν, p ω ∉ O) {x : H} (hx : ∀ᵐ ω ∂ν, J x ω ≠ 0) : spec P = V := by
  ext q
  constructor
  · intro h
    by_contra hq
    refine h Vᶜ cl.isOpen_compl hq ?_
    ext y
    refine J.injective (Lp.ext ?_)
    have z : J ((0 : H →L[ℂ] H) y) = 0 := by rw [zero_apply, map_zero]
    rw [z]
    filter_upwards [E Vᶜ cl.measurableSet.compl y, Lp.coeFn_zero ℂ 2 ν] with ω h1 h2
    rw [h1, h2, Set.indicator_of_notMem (show ω ∉ p ⁻¹' Vᶜ from fun h => h (hV ω))]; rfl
  · intro hq O o hO h0
    refine hit O o q hO hq ?_
    have e := E O o.measurableSet x
    have z : J (P O x) = 0 := by rw [h0, zero_apply, map_zero]
    rw [z] at e
    filter_upwards [e, Lp.coeFn_zero ℂ 2 ν, hx] with ω h1 h2 h3 h4
    rw [h2, Set.indicator_of_mem (show ω ∈ p ⁻¹' O from h4)] at h1
    exact h3 h1.symm
end

/-- **The joint spectrum of energy and momentum.** -/
theorem minkowski_spectrum : MinkowskiSpectrum := by
  intro k w U E₁ O
  refine ⟨?_, ?_⟩
  · obtain ⟨P, j, E⟩ := pvm (J := LinearIsometry.id) four_cont.measurable fun a x => one_wave O a x
    have hl : ∀ p, fourMom p ∈ Light := four_light
    obtain ⟨φ, hφ⟩ := pos_vec FlatTriviality.cone
    refine ⟨P, j, pvm_one E light_closed.measurableSet hl, ?_, pvm_spec E light_closed hl (fun O o q hO hq => one_hit o hO hq) (x := φ) hφ⟩
    ext1 x
    refine Lp.ext ?_
    filter_upwards [E {0} (measurableSet_singleton _) x, cone_zero, Lp.coeFn_zero ℂ 2 FlatTriviality.cone] with p h1 h2 h3
    have h1' : P {0} x p = _ := h1
    rw [h1', zero_apply, h3, Set.indicator_of_notMem (show p ∉ fourMom ⁻¹' {0} from fun h => h2 (four_zero h))]; rfl
  · intro H _ _ _ e E Γ Φ Q
    have F : Fock e := ⟨Q.e_inner, Q.e_dense⟩
    obtain ⟨J, hJ⟩ := fock_model FlatTriviality.cone F
    have l : Lorentz 1 := ⟨by simp, by simp⟩
    obtain ⟨P, j, E⟩ := pvm (J := J) (T := fun a => Γ a 1) tot_meas fun a x => gam_wave F hJ (fun φ => Q.Γ_e a 1 l φ) (fun ψ => one_wave O a ψ) x
    obtain ⟨φ, hφ⟩ := pos_vec FlatTriviality.cone
    have hx : ∀ᵐ y ∂cm FlatTriviality.cone, J (e φ) y ≠ 0 := by
      have g : ∀ᵐ p ∂FlatTriviality.cone, (if φ p = 0 then (1 : ℂ) else φ p) = φ p := hφ.mono fun p h => ite_eq_right h
      rw [hJ]
      filter_upwards [jv_ae FlatTriviality.cone φ, pr_ae g] with y h1 h2
      rw [h1, ← h2]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      change (if φ (y.2 i) = 0 then (1 : ℂ) else φ (y.2 i)) ≠ 0
      split_ifs with h
      · exact one_ne_zero
      · exact h
    refine ⟨P, j, fun P' j' B hB => j.uniq j' hB, pvm_one E fwd_closed.measurableSet tot_fwd, pvm_spec E fwd_closed tot_fwd (fun O o q hO hq => tot_hit o hO hq) hx, fun x => ?_, fun x => ?_⟩
    · have n : inner ℂ (e 0) (e 0) = (1 : ℂ) := by rw [Q.e_inner, inner_zero_left, Complex.exp_zero]
      have j0 : ∀ᵐ y ∂cm FlatTriviality.cone, J (e 0) y = if y.1 = 0 then 1 else 0 := by
        have z : ((0 : OnePart) : Mom → ℂ) =ᵐ[FlatTriviality.cone] fun _ => 0 := Lp.coeFn_zero _ _ _
        rw [hJ]
        filter_upwards [jv_ae FlatTriviality.cone 0, pr_ae z] with y h1 h2
        rw [h1, h2]; obtain ⟨n, p⟩ := y
        rcases n with _ | n <;> simp [pr]
      have c : ∀ x, P {0} x = (J x ⟨0, Fin.elim0⟩ : ℂ) • e 0 := fun x => by
        refine J.injective (Lp.ext ?_)
        rw [map_smul]
        have c0 : ∀ y : Conf Mom, y.1 = 0 → J x y = J x ⟨0, Fin.elim0⟩ := fun ⟨n, p⟩ hn => by
          have hn' : n = 0 := hn
          subst hn'; congr 2; exact Subsingleton.elim _ _
        filter_upwards [E {0} (measurableSet_singleton _) x, tot_zero, j0, Lp.coeFn_smul (J x ⟨0, Fin.elim0⟩) (J (e 0))] with y h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h3]
        by_cases hy : y.1 = 0
        · rw [Set.indicator_of_mem (show y ∈ tot ⁻¹' {0} from h2.2 hy), ite_eq_left hy, smul_eq_mul, mul_one, c0 y hy]
        · rw [Set.indicator_of_notMem (show y ∉ tot ⁻¹' {0} from fun h => hy (h2.1 h)), ite_eq_right hy, smul_zero]
      have v : P {0} (e 0) = e 0 := (pvm_fix E (measurableSet_singleton _) _).2 (by
        filter_upwards [tot_zero, j0] with y h1 h2 h3
        rw [h2, ite_eq_right fun h => h3 (h1.2 h)])
      have : inner ℂ (e 0) x = J x ⟨0, Fin.elim0⟩ := by
        have := j.symm {0} (measurableSet_singleton _) (e 0) x
        rw [v, c x, inner_smul_right, n, mul_one] at this; exact this
      rw [this]; exact c x
    · rw [pvm_fix E light_closed.measurableSet, ← one_iff F hJ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · filter_upwards [h, tot_light] with y h1 h2 h3
        exact h1 fun h => h3 (h2.1 h)
      · filter_upwards [h, tot_light] with y h1 h2 h3
        exact h1 fun h => h3 (h2.2 h)

end RealTime.Spec
