module

public import DSTriviality.StatementLorentz
public import DSTriviality.FockRec

/-!
# The massless free field on Minkowski space

`minkowski_free`: the statement `MinkowskiFree` of `StatementLorentz.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix SchwartzMap ComplexConjugate

namespace DSTriviality.Mink

open Flat OS FlatTriviality

lemma c0_eq : c0 = (√(2 * Real.pi * cubeInt))⁻¹ := rfl

/-- Poincaré transformations of Schwartz functions. -/
lemma exists_moved {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (a : Fin 4 → ℝ) (h : 𝓢(R4, ℝ)) : ∃ h', Moved a Λ h h' := by
  let w := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  let L : R4 ≃ₗ[ℝ] R4 := (w.trans (Matrix.toLin'OfInv (Matrix.mul_nonsing_inv _ l.det) (Matrix.nonsing_inv_mul _ l.det))).trans w.symm
  refine ⟨SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 a) (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.toContinuousLinearEquiv h), fun x => ?_⟩
  unfold at'
  rw [SchwartzMap.compSubConstCLM_apply, WithLp.toLp_add, add_sub_cancel_right]
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change h (WithLp.toLp 2 (Λ⁻¹ *ᵥ (Λ *ᵥ x))) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ l.det, Matrix.one_mulVec]

/-- The one-particle space. -/
theorem one_particle : OneParticle nk wv U mE where
  k_eq _ hf := nk_ae hf
  k_inner _ _ hf hg := nk_inner hf hg
  evol := one_evolution
  w_eq h := wv_ae h
  w_dense := wv_dense
  U_eq a _ h ψ := U_ae h a ψ
  U_unitary a _ h := U_iso h a
  U_one := U_one
  U_mul a b _ _ h k := U_mul h k a b
  U_cont ψ := U_cont ψ
  U_time := U_time
  U_space _ ha _ hf := U_space ha hf
  moved a _ h l := exists_moved l a h
  cov a _ _ _ l m := wv_cov l a m
  two_point h g := two_point h g

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : OneP → H}

/-- Multiplication by `i` gives another set of exponential vectors. -/
lemma fockI (F : Fock e) : Fock (fun ψ => e (Complex.I • ψ)) := by
  refine ⟨fun φ ψ => ?_, ?_⟩
  · rw [F.ip, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · have : Set.range (fun ψ => e (Complex.I • ψ)) = Set.range e := by
      ext x; constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨(Complex.I)⁻¹ • a, by simp [smul_smul]⟩
    rw [this]; exact F.dense

/-- The evolution for the vectors `e(i k f)` of `exp(i φ(f))`. -/
theorem evolI (F : Fock e) : Evolution (fun f => (Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • nk f)) (Ev fun ψ => e (Complex.I • ψ)) := fock_evolution (fockI F)

/-- It is the translation in time. -/
theorem timeI (F : Fock e) (t : ℝ) : Gam e (U (timeVec (-t)) 1) = Ev (fun ψ => e (Complex.I • ψ)) (Complex.I * t) := by
  rw [← gam_time (fockI F)]
  have hU := U_iso lor_one (timeVec (-t))
  have h : ∀ ψ, Gam e (U (timeVec (-t)) 1) (e ψ) = Gam (fun ψ => e (Complex.I • ψ)) (U (timeVec (-t)) 1) (e ψ) := fun ψ => by
    have a := Gam_e (fockI F) hU ((Complex.I)⁻¹ • ψ)
    simp only [map_smul, smul_smul, mul_inv_cancel₀ Complex.I_ne_zero, one_smul] at a
    rw [Gam_e F hU, a]
  refine ContinuousLinearMap.ext_on F.dense ?_
  rintro _ ⟨ψ, rfl⟩; exact h ψ

/-- The field on the Fock space. -/
theorem free_field (F : Fock e) : FreeField nk wv U e (Ev fun ψ => e (Complex.I • ψ)) (fun a Λ => Gam e (U a Λ)) (fun h => Wey e (Complex.I • wv h)) := by
  have im : ∀ φ ψ : OneP, inner ℂ (Complex.I • φ) (Complex.I • ψ) = inner ℂ φ ψ := fun φ ψ => by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have nI : ∀ φ : OneP, ‖Complex.I • φ‖ = ‖φ‖ := fun φ => by rw [norm_smul, Complex.norm_I, one_mul]
  have wa : ∀ h g, wv (h + g) = wv h + wv g := fun h g => wL.map_add h g
  have ws : ∀ (t : ℝ) h, wv (t • h) = t • wv h := fun t h => wL.map_smul t h
  have vi : ∀ a Λ, Lor Λ → Gam e (U a Λ) (e 0) = e 0 := fun a Λ l => by rw [Gam_e F (U_iso l a), map_zero]
  have pm : ∀ h g, Wey e (Complex.I • wv h) * Wey e (Complex.I • wv g) = Complex.exp (-Complex.I * ((inner ℂ (wv h) (wv g)).im : ℂ)) • Wey e (Complex.I • wv (h + g)) := fun h g => by
    rw [Wey_mul F, im, wa, smul_add]
  have pe : ∀ h (ψ : OneP), Wey e (Complex.I • wv h) (e ψ) = Complex.exp (-(‖wv h‖ : ℂ) ^ 2 / 2 - inner ℂ (Complex.I • wv h) ψ) • e (ψ + Complex.I • wv h) := fun h ψ => by
    rw [Wey_e F, nI]
  have pv : ∀ h, inner ℂ (e 0) (Wey e (Complex.I • wv h) (e 0)) = Complex.exp (-(‖wv h‖ : ℂ) ^ 2 / 2) := fun h => by rw [Wey_vac F, nI]
  exact {
    e_inner := F.ip
    e_dense := F.dense
    rec_inner := fun f g hf hg => by
      refine (vf_ip (fockI F) hf hg).trans ?_
      have h := free_euclid
      rw [KF_eq]
      congr 2
      simp only [sub_l h, sub_r h, refl_inv h, h.symm g (timeRefl f)]; ring
    rec_evol := evolI F
    Γ_e := fun a Λ l ψ => Gam_e F (U_iso l a) ψ
    Γ_unitary := fun a Λ l => Gam_iso F (U_iso l a)
    Γ_one := by rw [U_one]; exact Gam_one F
    Γ_mul := fun a b Λ M l m => by rw [Gam_mul F (U_iso l a) (U_iso m b), U_mul l m]
    Γ_cont := fun x => Gam_cont F (V := fun y : (Fin 4 → ℝ) × {Λ // Lor Λ} => U y.1 y.2.1) (fun y => U_iso y.2.2 y.1) U_cont x
    Γ_time := timeI F
    vac_norm := by
      have n := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e 0)
      rw [F.ip, inner_zero_left, Complex.exp_zero] at n
      have n : (1 : ℝ) = ‖e 0‖ ^ 2 := by
        apply Complex.ofReal_injective; rw [Complex.ofReal_one, Complex.ofReal_pow]; exact n
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n.symm
    vac_inv := vi
    vac_unique := fun x hx => ⟨_, vac_unique F (l := cocompact P) (V := fun w : P => U (emb w) 1) (fun w => U_iso lor_one _) (fun χ φ => decay χ φ) fun w => hx (emb w) rfl⟩
    Φ_unitary := fun h => Wey_iso F _
    Φ_zero := by
      have : wv 0 = 0 := wL.map_zero
      rw [this, smul_zero]; exact Wey_zero F
    Φ_mul := pm
    Φ_cont := fun h x => by
      simp only [ws]
      exact (Wey_cont F x).comp (by fun_prop : Continuous fun t : ℝ => Complex.I • t • wv h)
    Φ_e := pe
    Φ_vac := pv
    Φ_cov := fun a Λ h h' l m => by rw [Gam_Wey F (U_iso l a), map_smul, wv_cov l a m]
    Φ_local := fun h g s => by
      refine Wey_comm F ?_
      rw [im, spacelike s.1 s.2.1 s.2.2, Complex.ofReal_im]
    Φ_cyclic := by
      have d : Dense (Set.range fun h => Complex.I • wv h) := by
        have := (Homeomorph.smulOfNeZero (α := OneP) Complex.I Complex.I_ne_zero).surjective.denseRange.dense_image (Homeomorph.smulOfNeZero (α := OneP) Complex.I Complex.I_ne_zero).continuous wv_dense
        rwa [← Set.range_comp] at this
      have := Wey_cyclic F d
      rwa [← Set.range_comp] at this }

end DSTriviality.Mink

namespace FlatTriviality

open DSTriviality.Mink

/-- **The theory in real time of the limit at the critical coupling is the free massless field on Minkowski space.** -/
theorem minkowski_free : MinkowskiFree := by
  obtain ⟨H, i1, i2, i3, e, F⟩ := exists_fock OneP
  exact ⟨nk, wv, U, mE, one_particle, H, i1, i2, i3, e, _, _, _, free_field F⟩

end FlatTriviality
