import RealTime.KmsMink
import RealTime.KmsFock

/-!
# The wedges of Minkowski space: every realisation, every wedge, and the field
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix

namespace RealTime.Kms

open DSTriviality.Mink

variable {k : FlatTriviality.Test → FlatTriviality.OnePart} {w : FlatTriviality.Schw → FlatTriviality.OnePart}
  {V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart} {E₁ : ℂ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart}

/-- The vectors of test functions are the same in every realisation. -/
lemma one_w (P : FlatTriviality.OneParticle k w V E₁) (h : FlatTriviality.Schw) : w h = wv h := Lp.ext ((P.w_eq h).trans (one_particle.w_eq h).symm)

/-- The Poincaré group acts in the same way in every realisation. -/
lemma one_U (P : FlatTriviality.OneParticle k w V E₁) (a : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : V a Λ = U a Λ :=
  ContinuousLinearMap.ext fun ψ => Lp.ext ((P.U_eq a Λ l ψ).trans (one_particle.U_eq a Λ l ψ).symm)

lemma linv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : Λ * Λ⁻¹ = 1 ∧ Λ⁻¹ * Λ = 1 := ⟨Matrix.mul_nonsing_inv _ l.det, Matrix.nonsing_inv_mul _ l.det⟩

lemma timeM_lor {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (s : ℝ) : Lor (timeM Λ s) := (l.mul (boostM_lor s)).mul l.inv

lemma timeM_add {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (s t : ℝ) : timeM Λ (s + t) = timeM Λ s * timeM Λ t := by
  have h := (linv l).2
  unfold timeM
  rw [boostM_add]
  calc Λ * (boostM s * boostM t) * Λ⁻¹ = Λ * boostM s * 1 * boostM t * Λ⁻¹ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]

lemma timeM_zero {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : timeM Λ 0 = 1 := by unfold timeM; rw [boostM_zero, Matrix.mul_one, (linv l).1]

lemma timeM_mul {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (s : ℝ) : timeM Λ s * Λ = Λ * boostM s := by unfold timeM; rw [Matrix.mul_assoc, (linv l).2, Matrix.mul_one]

lemma timeM_tr {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (b : Fin 4 → ℝ) (s t : ℝ) :
    (b - timeM Λ s *ᵥ b) + timeM Λ s *ᵥ (b - timeM Λ t *ᵥ b) = b - timeM Λ (s + t) *ᵥ b := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← timeM_add l]; abel

/-- The boosts of a wedge on the one-particle space. -/
lemma wedge_grp (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : UGroup fun s => V (b - timeM Λ s *ᵥ b) (timeM Λ s) where
  iso s := P.U_unitary _ _ (timeM_lor l s)
  zero := by rw [timeM_zero l, Matrix.one_mulVec, sub_self, P.U_one]
  add s t := by rw [P.U_mul _ _ _ _ (timeM_lor l s) (timeM_lor l t), timeM_tr l, timeM_add l]

/-- A function in a wedge is moved to the standard wedge. -/
lemma wedge_pull (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) {h : FlatTriviality.Schw} (hh : h ∈ wedge b Λ) : ∃ h', InW h' ∧ FlatTriviality.Moved b Λ h' h := by
  obtain ⟨a1, a2⟩ := linv l
  obtain ⟨h', m⟩ := exists_moved l.inv (-(Λ⁻¹ *ᵥ b)) h
  have e : FlatTriviality.Moved b Λ h' h := fun y => by
    have := m (Λ *ᵥ y + b)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, a2, Matrix.one_mulVec, add_neg_cancel_right] at this
    exact this.symm
  refine ⟨h', fun y hy => ?_, e⟩
  obtain ⟨y', e', hy'⟩ := hh (Λ *ᵥ y + b) (by rw [e y]; exact hy)
  have : y = y' := by
    have := congrArg (fun v => Λ⁻¹ *ᵥ (v - b)) e'
    simpa [Matrix.mulVec_mulVec, a2] using this
  rw [this]; exact hy'

/-- **The KMS condition for one particle**, for every realisation and every wedge. -/
theorem wedge_kms (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) {h g : FlatTriviality.Schw} (hh : h ∈ wedge b Λ) (hg : g ∈ wedge b Λ) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (w h) (V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g))) (fun s => inner ℂ (V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g)) (w h)) := by
  obtain ⟨h', h1, mh⟩ := wedge_pull b l hh
  obtain ⟨g', g1, mg⟩ := wedge_pull b l hg
  have ug : ∀ s, V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g) = V b Λ (V 0 (boostM s) (w g')) := fun s => by
    rw [← P.cov b Λ g' g l mg]
    have a := P.U_mul (b - timeM Λ s *ᵥ b) b _ _ (timeM_lor l s) l
    have a' := P.U_mul b 0 _ _ l (boostM_lor s)
    rw [timeM_mul l, sub_add_cancel] at a
    rw [Matrix.mulVec_zero, add_zero] at a'
    exact congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A (w g')) (a.trans a'.symm)
  have e1 : ∀ s, inner ℂ (w h) (V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g)) = inner ℂ (wv h') (U 0 (boostM s) (wv g')) := fun s => by
    rw [ug, ← P.cov b Λ h' h l mh, P.U_unitary b Λ l, one_w P, one_w P, one_U P 0 (boostM_lor s)]; rfl
  refine (mink_kms h1 g1).congr (fun s => (e1 s).symm) fun s => ?_
  rw [← inner_conj_symm, ← e1, inner_conj_symm]

/-- The field and the boosts of a wedge. -/
lemma wedge_weyl (P : FlatTriviality.OneParticle k w V E₁) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : FlatTriviality.OnePart → H} {E : ℂ → H →L[ℂ] H}
    {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H} {Φ : FlatTriviality.Schw → H →L[ℂ] H} (F : FlatTriviality.FreeField k w V e E Γ Φ) (b : Fin 4 → ℝ)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : Weyl w (fun s => V (b - timeM Λ s *ᵥ b) (timeM Λ s)) e (fun s => Γ (b - timeM Λ s *ᵥ b) (timeM Λ s)) Φ where
  w_add f g := by rw [one_w P, one_w P, one_w P, show wv (f + g) = wv f + wv g from wL.map_add f g]; rfl
  V_grp := wedge_grp P b l
  e_inner := F.e_inner
  Γ_grp :=
    { iso := fun s => F.Γ_unitary _ _ (timeM_lor l s)
      zero := by rw [timeM_zero l, Matrix.one_mulVec, sub_self, F.Γ_one]
      add := fun s t => by rw [F.Γ_mul _ _ _ _ (timeM_lor l s) (timeM_lor l t), timeM_tr l, timeM_add l] }
  Γ_e s := F.Γ_e _ _ (timeM_lor l s)
  Φ_unitary := F.Φ_unitary
  Φ_zero := F.Φ_zero
  Φ_mul := F.Φ_mul
  Φ_e := F.Φ_e

end RealTime.Kms
