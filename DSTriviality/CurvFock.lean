module

public import DSTriviality.CurvLocal
public import DSTriviality.FockRec

/-!
# From one particle to the free field

`free_theory`: the Fock space over a one-particle space in the sense of `FlatTriviality.Particle` has all the properties in `FlatTriviality.FreeTheory`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

variable {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H}

omit [CompleteSpace H] in
/-- Multiplication by `i` gives another set of exponential vectors. -/
lemma fockJ (F : Fock e) : Fock (fun ψ => e (Complex.I • ψ)) := by
  refine ⟨fun φ ψ => ?_, ?_⟩
  · rw [F.ip, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · have : Set.range (fun ψ => e (Complex.I • ψ)) = Set.range e := by
      ext x; constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨(Complex.I)⁻¹ • a, by simp [smul_smul]⟩
    rw [this]; exact F.dense

omit [CompleteSpace H] in
/-- Nonzero factors do not change the span. -/
lemma span_scale {ι : Type*} {A : Set ι} {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {v : ι → H} (d : Dense (Submodule.span ℂ (v '' A) : Set H)) : Dense (Submodule.span ℂ ((fun i => c i • v i) '' A) : Set H) := by
  refine d.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  have := Submodule.smul_mem _ (c i)⁻¹ (Submodule.subset_span (R := ℂ) (Set.mem_image_of_mem (fun i => c i • v i) hi))
  rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul] at this; exact this

theorem free_theory (P : Particle S W Δ E k w U q) (dc : ∀ χ φ, Tendsto (fun a : ℝ => inner ℂ χ (U (Tr S a) φ)) atTop (𝓝 0)) (re : ∀ f g, Apart S f g → (inner ℂ (w f) (w g)).im = 0)
    (R : Submodule ℝ K) (hR : (R : Set K) = q '' {f | E.pos f})
    (C : ∀ f g, E.pos f → E.pos g → E.cov (g - E.refl f) (g - E.refl f) = E.cov g g + E.cov f f - 2 * E.cov (E.refl f) g) (F : Fock e) :
    FreeTheory S E w U q e (fun Λ => Gam e (U Λ)) (fun f => Wey e (Complex.I • w f)) := by
  have im : ∀ φ ψ : K, inner ℂ (Complex.I • φ) (Complex.I • ψ) = inner ℂ φ ψ := fun φ ψ => by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have nI : ∀ φ : K, ‖Complex.I • φ‖ = ‖φ‖ := fun φ => by rw [norm_smul, Complex.norm_I, one_mul]
  have w0 : w 0 = 0 := by have := P.w_smul 0 0; simpa using this
  have FJ := fockJ F
  have pv : ∀ h, Wey e (Complex.I • w h) (e 0) = Complex.exp (-(‖w h‖ : ℂ) ^ 2 / 2) • e (Complex.I • w h) := fun h => by
    rw [Wey_e F, nI, inner_zero_right, sub_zero, zero_add]
  let Rw : Submodule ℝ K :=
    { carrier := Set.range w
      add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, P.w_add f g⟩
      zero_mem' := ⟨0, w0⟩
      smul_mem' := by rintro c _ ⟨f, rfl⟩; exact ⟨c • f, by rw [P.w_smul]; exact Complex.coe_smul c (w f)⟩ }
  exact {
    e_inner := F.ip
    e_dense := F.dense
    rec_inner := fun f g hf hg => by
      rw [inner_smul_left, inner_smul_right, F.ip, im, P.q_cov f g hf hg, Complex.conj_ofReal, ← Complex.ofReal_exp, C f g hf hg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rec_dense := by
      have := FJ.total R (by rw [hR]; exact P.q_dense)
      rw [hR, Set.image_image] at this
      exact span_scale (c := fun f => (Real.exp (-(E.cov f f) / 2) : ℂ)) (fun f => by exact_mod_cast (Real.exp_pos _).ne') this
    Γ_e := fun Λ l ψ => Gam_e F (P.U_unitary Λ l) ψ
    Γ_unitary := fun Λ l => Gam_iso F (P.U_unitary Λ l)
    Γ_one := by rw [P.U_one]; exact Gam_one F
    Γ_mul := fun Λ M l m => by rw [Gam_mul F (P.U_unitary Λ l) (P.U_unitary M m), (P.U_mul Λ M l m).2]
    Γ_cont := fun x => Gam_cont F (V := fun Λ : {Λ // Isom S Λ} => U Λ.1) (fun y => P.U_unitary y.1 y.2) P.U_cont x
    vac_norm := by
      have n := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e 0)
      rw [F.ip, inner_zero_left, Complex.exp_zero] at n
      have n : (1 : ℝ) = ‖e 0‖ ^ 2 := by
        apply Complex.ofReal_injective; rw [Complex.ofReal_one, Complex.ofReal_pow]; exact n
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n.symm
    vac_inv := fun Λ l => by rw [Gam_e F (P.U_unitary Λ l), map_zero]
    vac_unique := fun x hx => ⟨_, vac_unique F (l := atTop) (V := fun a : ℝ => U (Tr S a)) (fun a => P.U_unitary _ (Tr_isom S a)) dc fun a => hx _ (Tr_isom S a)⟩
    Φ_unitary := fun h => Wey_iso F _
    Φ_zero := by rw [w0, smul_zero]; exact Wey_zero F
    Φ_mul := fun h g => by rw [Wey_mul F, im, P.w_add, smul_add]
    Φ_cont := fun h x => by
      simp only [P.w_smul]
      exact (Wey_cont F x).comp (by fun_prop : Continuous fun t : ℝ => Complex.I • (t : ℂ) • w h)
    Φ_e := fun h ψ => by rw [Wey_e F, nI]
    Φ_vac := fun h => by rw [Wey_vac F, nI]
    Φ_cov := fun Λ h h' l m => by rw [Gam_Wey F (P.U_unitary Λ l), map_smul, P.cov Λ h h' l m]
    Φ_local := fun h g s => Wey_comm F (by rw [im]; exact re h g s)
    Φ_cyclic := by
      have := FJ.total Rw P.w_dense
      rw [show (Rw : Set K) = w '' Set.univ from Set.image_univ.symm, Set.image_image] at this
      have := span_scale (c := fun f => Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2)) (fun f => Complex.exp_ne_zero _) this
      rw [Set.image_univ] at this
      simpa only [pv] using this }

end DSTriviality.Mink
