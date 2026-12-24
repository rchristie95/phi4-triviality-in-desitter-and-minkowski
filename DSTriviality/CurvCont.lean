module

public import DSTriviality.CurvPart

/-!
# From the one-particle space to the statement

`continues`: the last steps that are the same for all fields.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

variable {N σ : ℝ} {S : Space}

/-- The Klein–Gordon equation. -/
lemma ws_wave : KleinGordon S (ws N σ S) := by
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  refine ⟨fun b => (1 / (S.sgn - b) ^ 2 - σ / (S.sgn + b) ^ 2) / (8 * Real.pi ^ 2) / N, fun b => (2 / (S.sgn - b) ^ 3 + 2 * σ / (S.sgn + b) ^ 3) / (8 * Real.pi ^ 2) / N, fun b hb => ?_⟩
  have s2 : (S.sgn : ℂ) ^ 2 = 1 := by cases S <;> simp [Space.sgn]
  have n1 : (S.sgn : ℂ) - b ≠ 0 := fun h => hb (by rw [← s2, sub_eq_zero.1 h])
  have n2 : (S.sgn : ℂ) + b ≠ 0 := fun h => hb (by rw [← s2]; linear_combination (b - S.sgn) * h)
  have d1 : HasDerivAt (fun b : ℂ => (S.sgn : ℂ) - b) (-1) b := (hasDerivAt_id b).const_sub _
  have d2 : HasDerivAt (fun b : ℂ => (S.sgn : ℂ) + b) 1 b := (hasDerivAt_id b).const_add _
  have e : ws N σ S = fun b : ℂ => ((S.sgn - b)⁻¹ + σ * (S.sgn + b)⁻¹) / (8 * Real.pi ^ 2) / N := by
    funext b; simp only [ws, wight, sub_neg_eq_add, one_div, mul_inv, div_eq_mul_inv]; ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · refine ((((d1.inv n1).add ((d2.inv n2).const_mul (σ : ℂ))).div_const _).div_const _).congr_deriv ?_
    ring
  · have a := ((d1.pow 2).inv (pow_ne_zero 2 n1)).sub (((d2.pow 2).inv (pow_ne_zero 2 n2)).const_mul (σ : ℂ))
    have f : (fun b : ℂ => (1 / (S.sgn - b) ^ 2 - σ / (S.sgn + b) ^ 2) / (8 * Real.pi ^ 2) / N) = fun b : ℂ => (((S.sgn - b) ^ 2)⁻¹ - σ * ((S.sgn + b) ^ 2)⁻¹) / (8 * Real.pi ^ 2) / N := by funext b; ring
    rw [f]
    refine ((a.div_const _).div_const _).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    congr 2
    field_simp
    ring
  · by_cases N0 : N = 0
    · simp [N0]
    have N0' : (N : ℂ) ≠ 0 := by exact_mod_cast N0
    cases S <;> simp only [Space.sgn, Complex.ofReal_one, Complex.ofReal_neg] at n1 n2 ⊢ <;> field_simp <;> ring

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {J : OneP →L[ℂ] K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K}

theorem continues (hN : 0 < N) (hσ : σ = 0 ∨ S = .adS) (Q : Quot N σ S J U) {Δ : ℤ} (E : Euclid) [TopologicalSpace E.Y] [BorelSpace E.Y] [SecondCountableTopology E.Y] [LocallyCompactSpace E.Y] [T2Space E.Y] [SFinite E.ν]
    (en : S = .adS → ∀ V Z, Tube S V → Tube S Z → ∀ n : ℤ, n < Δ → ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * ws N σ S (formC S (mv (clock t) Z) (bar V)) = 0)
    {O : Set E.Y} (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → E.ν C < ⊤) (ps : ∀ V, IsOpen V → V ⊆ O → V.Nonempty → E.ν V ≠ 0)
    (hT : ∀ f, E.pos f ↔ Tst O (E.val f)) (vs : ∀ f, Tst O f → ∃ f', E.val f' = f) (pc : ContinuousOn E.pt O) (tb : ∀ y ∈ O, Tube S (E.pt y))
    (orth : ∀ ψ : OneP, (∀ y ∈ O, inner ℂ ψ (kc N S (E.pt y)) = 0) → ψ = 0)
    (cv : ∀ f g, E.pos f → E.pos g → ∫ z : E.Y × E.Y, ((E.val f z.1 * E.val g z.2 : ℝ) : ℂ) * ws N σ S (formC S (E.pt z.2) (bar (E.pt z.1))) ∂E.ν.prod E.ν = (E.cov (E.refl f) g : ℂ))
    (C : ∀ f g, E.pos f → E.pos g → E.cov (g - E.refl f) (g - E.refl f) = E.cov g g + E.cov f f - 2 * E.cov (E.refl f) g) :
    Continues S (ws N σ S) Δ E := by
  have P := particle hN hσ Q E en o fin ps hT vs pc tb orth cv
  obtain ⟨H, i1, i2, i3, e, F⟩ := exists_fock K
  have kc' : ContinuousOn (fun y => J (kc N S (E.pt y))) O := by
    have a : ContinuousOn (kc N S) {Z | Tube S Z} := continuousOn_iff_continuous_domRestrict.2 (kc_cont hN)
    exact J.continuous.comp_continuousOn (a.comp pc tb)
  let R : Submodule ℝ K :=
    { carrier := Qv E.ν (fun y => J (kc N S (E.pt y))) '' {f | Tst O f}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩, Qv_add o fin kc' hf hg⟩
      zero_mem' := ⟨0, ⟨continuous_const, HasCompactSupport.zero, by simp⟩, by simp [Qv]⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, rfl⟩
        exact ⟨c • f, ⟨continuous_const.smul hf.1, hf.2.1.smul_left, (closure_mono (Function.support_const_smul_subset c f)).trans hf.2.2⟩, (Qv_smul c f).trans (Complex.coe_smul c _)⟩ }
  have hR : (R : Set K) = (fun f => Qv E.ν (fun y => J (kc N S (E.pt y))) (E.val f)) '' {f | E.pos f} := by
    ext x; constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨f', rfl⟩ := vs f hf
      exact ⟨f', (hT f').2 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, (hT f).1 hf, rfl⟩
  have dc : ∀ χ φ, Tendsto (fun a : ℝ => inner ℂ χ (U (Tr S a) φ)) atTop (𝓝 0) := fun χ φ => by
    obtain ⟨χ, rfl⟩ := Q.surj χ
    obtain ⟨φ, rfl⟩ := Q.surj φ
    have d1 := US_decay (S := S) hN χ φ
    rcases hσ with rfl | rfl
    · refine d1.congr fun a => ?_
      rw [Q.act _ (Tr_isom S a), Q.ip]; simp
    · have d2 := (US_decay (S := .adS) hN (US N .adS (-1) χ) φ).const_mul (σ : ℂ)
      have := d1.add d2
      rw [mul_zero, add_zero] at this
      refine this.congr fun a => ?_
      rw [Q.act _ (Tr_isom .adS a), Q.ip, neg_symm hN]
  have re : ∀ f g, Apart S f g → (inner ℂ (J (wS N S f)) (J (wS N S g))).im = 0 := fun f g s => by
    rw [Q.ip, pair_ww hN hσ s, Complex.ofReal_im]
  exact ⟨ws_wave, K, inferInstance, inferInstance, inferInstance, _, _, _, _, P, H, i1, i2, i3, e, _, _, free_theory P dc re R hR C F⟩

end DSTriviality.Mink
