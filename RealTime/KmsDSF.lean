import RealTime.KmsDSK
import RealTime.KmsFock

/-!
# The observer in de Sitter space, and the KMS condition for the field
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}

/-- The time translations of an observer on the Fock space. -/
lemma field_grp (F : FreeTheory .dS sphereE w U q e Γ Φ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : UGroup fun s => Γ (time Λ s) where
  iso s := F.Γ_unitary _ (time_isom l s)
  zero := by rw [time_zero l, F.Γ_one]
  add s t := by rw [F.Γ_mul _ _ (time_isom l s) (time_isom l t), time_add l]

lemma field_weyl (P : Particle .dS wDS 0 sphereE k w U q) (F : FreeTheory .dS sphereE w U q e Γ Φ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) :
    Weyl w (fun s => U (time Λ s)) e (fun s => Γ (time Λ s)) Φ where
  w_add := P.w_add
  V_grp := particle_grp P l
  e_inner := F.e_inner
  Γ_grp := field_grp F l
  Γ_e s := F.Γ_e _ (time_isom l s)
  Φ_unitary := F.Φ_unitary
  Φ_zero := F.Φ_zero
  Φ_mul := F.Φ_mul
  Φ_e := F.Φ_e

/-! ### The observer -/

lemma path_shift {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) (z : ℂ) : mv (time Λ s) (path Λ z) = path Λ (z + s) := by
  unfold path
  rw [← mv_mul, show time Λ s * Λ = Λ * boost s by unfold time; rw [Matrix.mul_assoc, (inv_isom l).2.2, Matrix.mul_one], mv_mul]
  congr 1
  funext i
  fin_cases i <;> simp [mv, boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Complex.sinh_add, Complex.cosh_add] <;> ring

lemma path_form {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (z z' : ℂ) : formC .dS (path Λ z) (path Λ z') = Complex.cosh (z - z') := by
  unfold path
  rw [iso_formC l, Complex.cosh_sub]
  simp [formC, Space.sgn]; ring

lemma time_mul {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) : time Λ s * Λ = Λ * boost s := by
  unfold time; rw [Matrix.mul_assoc, (inv_isom l).2.2, Matrix.mul_one]

lemma iso_inj {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {Y Y' : Fin 5 → ℝ} (h : Λ *ᵥ Y = Λ *ᵥ Y') : Y = Y' := by
  obtain ⟨M, -, -, b⟩ := isom_inv l
  have := congrArg (fun v => M *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, b, Matrix.one_mulVec] using this

lemma inPatch_iff {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {X Y : Fin 5 → ℝ} (XY : X = Λ *ᵥ Y) : InPatch Λ X ↔ |Y 0| < Y 4 := by
  constructor
  · rintro ⟨Y', e, h⟩
    rw [iso_inj l (XY.symm.trans e)]; exact h
  · exact fun h => ⟨Y, XY, h⟩

lemma inPatch_time {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (X : Fin 5 → ℝ) (s : ℝ) (h : InPatch Λ X) : InPatch Λ (time Λ s *ᵥ X) := by
  obtain ⟨Y, rfl, hY⟩ := h
  refine ⟨boost s *ᵥ Y, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, time_mul l]
  · have a := abs_lt.1 hY
    have b0 : (boost s *ᵥ Y) 0 = Real.cosh s * Y 0 + Real.sinh s * Y 4 := by simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have b4 : (boost s *ᵥ Y) 4 = Real.sinh s * Y 0 + Real.cosh s * Y 4 := by simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have e1 : 0 < (Real.cosh s + Real.sinh s) * (Y 4 + Y 0) := by rw [Real.cosh_add_sinh]; exact mul_pos (Real.exp_pos _) (by linarith)
    have e2 : 0 < (Real.cosh s - Real.sinh s) * (Y 4 - Y 0) := by rw [Real.cosh_sub_sinh]; exact mul_pos (Real.exp_pos _) (by linarith)
    have go : |Real.cosh s * Y 0 + Real.sinh s * Y 4| < Real.sinh s * Y 0 + Real.cosh s * Y 4 := by
      clear b0 b4
      generalize Y 0 = y at *
      generalize Y 4 = y' at *
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [b0, b4]; exact go

/-- `a e^t + b e^{-t}` is large at late times if and only if `a > 0`. -/
lemma late (a b : ℝ) : (∃ S : ℝ, ∀ t : ℝ, S ≤ t → 1 < (a * Real.exp t + b * Real.exp (-t)) / 2) ↔ 0 < a := by
  constructor
  · rintro ⟨S, h⟩
    by_contra k
    have k := not_lt.1 k
    set t := max (max S 0) b with ht
    have t1 : S ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have t2 : 0 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have t3 : b ≤ t := le_max_right _ _
    have h1 := h t t1
    have h2 : a * Real.exp t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k (Real.exp_pos _).le
    have h3 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h4 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h5 : b * Real.exp (-t) ≤ 1 := by rw [← h4]; exact mul_le_mul_of_nonneg_right (t3.trans h3) (Real.exp_pos _).le
    linarith
  · intro ha
    refine ⟨max 0 ((2 + |b|) / a), fun t ht => ?_⟩
    have t0 : 0 ≤ t := (le_max_left _ _).trans ht
    have t1 : 2 + |b| ≤ t * a := (div_le_iff₀ ha).1 ((le_max_right _ _).trans ht)
    have h3 := Real.add_one_le_exp t
    have h4 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 : -|b| ≤ b * Real.exp (-t) := by
      have := neg_abs_le (b * Real.exp (-t))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at this
      nlinarith [abs_nonneg b]
    nlinarith

theorem observer : Observer := by
  intro Λ l
  refine ⟨⟨time_isom l, time_zero l, time_add l⟩, path_shift l, path_form l, fun X s => inPatch_time l X s, fun s => ?_⟩
  have pe : ∀ t : ℝ, path Λ t = real (Λ *ᵥ ![Real.sinh t, 0, 0, 0, Real.cosh t]) := fun t => by
    unfold path
    have : (![Complex.sinh t, 0, 0, 0, Complex.cosh t] : Fin 5 → ℂ) = cx ![Real.sinh t, 0, 0, 0, Real.cosh t] := by funext i; fin_cases i <;> simp [cx]
    rw [this, mv_cx]; rfl
  have hc := Real.cosh_sq s
  refine ⟨_, pe s, isom_pt l ?_, ⟨_, rfl, ?_⟩, fun X hX => ?_⟩
  · simp [Pt, form, Space.sgn]; linarith
  · simp only [Matrix.cons_val]
    rw [abs_lt]
    exact ⟨by have := Real.exp_pos s; rw [← Real.cosh_add_sinh] at this; linarith, by have := Real.exp_pos (-s); rw [← Real.cosh_sub_sinh] at this; linarith⟩
  · obtain ⟨m, a, b⟩ := inv_isom l
    obtain ⟨Y, XY⟩ : ∃ Y, X = Λ *ᵥ Y := ⟨Λ⁻¹ *ᵥ X, by rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]⟩
    have iff := inPatch_iff l XY
    have val : ∀ t : ℝ, (formC .dS (real X) (path Λ t)).re = ((Y 4 - Y 0) * Real.exp t + (Y 4 + Y 0) * Real.exp (-t)) / 2 := fun t => by
      have : real X = mv Λ (cx Y) := by rw [mv_cx, ← XY]; rfl
      rw [this]
      unfold path
      rw [iso_formC l]
      have e1 : (![Complex.sinh t, 0, 0, 0, Complex.cosh t] : Fin 5 → ℂ) = cx ![Real.sinh t, 0, 0, 0, Real.cosh t] := by funext i; fin_cases i <;> simp [cx]
      have k1 := Real.cosh_add_sinh t
      have k2 := Real.cosh_sub_sinh t
      rw [e1]
      have sr : (Complex.sinh (t : ℂ)).re = Real.sinh t := by rw [← ofReal_sinh, ofReal_re]
      simp [formC, cx, Space.sgn, sr]; linear_combination (Y 4 - Y 0) / 2 * k1 + (Y 4 + Y 0) / 2 * k2
    simp only [val]
    rw [iff, abs_lt, late]
    have early : (∃ S : ℝ, ∀ t : ℝ, t ≤ S → 1 < ((Y 4 - Y 0) * Real.exp t + (Y 4 + Y 0) * Real.exp (-t)) / 2) ↔ 0 < Y 4 + Y 0 := by
      rw [← late (Y 4 + Y 0) (Y 4 - Y 0)]
      constructor
      · rintro ⟨S, h⟩
        refine ⟨-S, fun t ht => ?_⟩
        have := h (-t) (by linarith)
        rw [neg_neg] at this; linarith
      · rintro ⟨S, h⟩
        refine ⟨-S, fun t ht => ?_⟩
        have := h (-t) (by linarith)
        rw [neg_neg] at this; linarith
    rw [early]
    clear iff val early XY
    generalize Y 0 = y at *
    generalize Y 4 = y' at *
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

end RealTime.Kms
