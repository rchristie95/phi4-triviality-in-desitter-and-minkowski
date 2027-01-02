import RealTime.LatHil

/-!
# The lattice theory: vacuum, Euclidean words, translations of space

`theory_props`: the second half of `LatticeTheory`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.OS

section one
variable {μ : ProbabilityMeasure (Site → ℝ)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}
  (Q : Theory μ v T W E)
include Q

lemma Theory.vac : ‖v nul‖ = 1 := by
  have h := Q.ip nul nul
  have e : nul.1 - mv th nul.1 = 0 := by
    change (0 : Site →₀ ℝ) - mv th 0 = 0
    ext x; simp
  rw [e, chr_zero, inner_self_eq_norm_sq_to_K] at h
  have : ‖v nul‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact h)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma Theory.T_vac : T (v nul) = v nul := Q.T_v nul nul (by
  change (0 : Site →₀ ℝ) = mv (tr e0) 0
  ext x; simp)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] Q in
lemma euclid_fut (l : List (ℕ × ((Fin 3 → ℤ) →₀ ℝ))) : ∀ x, euclid l x ≠ 0 → 0 ≤ x 0 := by
  induction l with
  | nil => exact fun x h => (h rfl).elim
  | cons p l ih =>
    intro x h
    unfold euclid at h
    rw [FunLike.coe_add, Pi.add_apply] at h
    by_cases k : atZero p.2 x = 0
    · rw [k, zero_add, mv_apply, tr_symm] at h
      have := ih _ h
      simp only [Pi.sub_apply, Pi.single_eq_same] at this
      omega
    · exact (atZero_out _ k).ge

lemma Theory.pow_v (n : ℕ) : ∀ f g : Fut, g.1 = mv (tr (Pi.single 0 (n : ℤ))) f.1 → (T ^ n) (v f) = v g := by
  induction n with
  | zero =>
    intro f g h
    have : g = f := Subtype.ext (by rw [h]; ext x; simp [tr_symm])
    rw [this]; simp
  | succ n ih =>
    intro f g h
    have h1 := ih (tau f) g (by
      rw [h]; change _ = mv _ (mv (tr e0) f.1)
      ext x; simp only [mv_apply, tr_symm]
      congr 1
      ext i; by_cases hi : i = 0
      · subst hi; simp [e0]; ring
      · simp [e0, hi])
    rw [pow_succ]
    change (T ^ n) (T (v f)) = _
    rw [Q.T_v f (tau f) rfl, h1]

/-- **The evolution at integer times gives the Euclidean fields.** -/
theorem Theory.euclid_word (l : List (ℕ × ((Fin 3 → ℤ) →₀ ℝ))) : word W E (l.map fun p => ((p.1 : ℂ), p.2)) (v nul) = v ⟨euclid l, euclid_fut l⟩ := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : word W E ((p :: l).map fun p => ((p.1 : ℂ), p.2)) (v nul) = W p.2 (E (p.1 : ℂ) (word W E (l.map fun p => ((p.1 : ℂ), p.2)) (v nul))) := rfl
    have q : ∀ x, (mv (tr (Pi.single 0 (p.1 : ℤ))) (euclid l)) x ≠ 0 → 0 ≤ x 0 := fun x h => by
      rw [mv_apply, tr_symm] at h
      have := euclid_fut l _ h
      simp only [Pi.sub_apply, Pi.single_eq_same] at this
      omega
    rw [e, ih, Q.evo.pow, Q.pow_v p.1 _ ⟨_, q⟩ rfl, Q.W_v p.2 _ ⟨euclid (p :: l), euclid_fut _⟩ rfl]

theorem Theory.word_vac (l : List (ℕ × ((Fin 3 → ℤ) →₀ ℝ))) : inner ℂ (v nul) (word W E (l.map fun p => ((p.1 : ℂ), p.2)) (v nul)) = chr μ (euclid l) := by
  rw [Q.euclid_word, Q.ip]
  congr 1
  change euclid l - mv th 0 = _
  ext x; simp

lemma Theory.W_norm [CompleteSpace H] (h : (Fin 3 → ℤ) →₀ ℝ) (x : H) : ‖W h x‖ = ‖x‖ := by
  have R : Rep (KL μ) H v := ⟨Q.ip, Q.dense⟩
  have e : W h = op v (plus h) := R.ext fun f => by rw [R.op_v (R.contr_sym (KL_plus h)), Q.W_v h f (plus h f) rfl]
  have := R.op_inner (KL_plus h) x x
  rw [← e, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have : ‖W h x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- A function moved in space. -/
noncomputable def mvS (b : Fin 3 → ℤ) (f : Fut) : Fut := ⟨mv (tr (spc b)) f.1, fun x hx => by
  rw [mv_apply, tr_symm] at hx
  have := f.2 _ hx
  simpa [spc] using this⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] Q in
lemma th_spc (b : Fin 3 → ℤ) (f : Site →₀ ℝ) : mv th (mv (tr (spc b)) f) = mv (tr (spc b)) (mv th f) := by
  ext x; simp only [mv_apply, th_symm, tr_symm]
  congr 1
  ext i; by_cases hi : i = 0
  · subst hi; simp [th_apply, spc]
  · simp [th_apply, hi]

/-- **Translations of space.** -/
theorem Theory.space [CompleteSpace H] (inv : ∀ b f, chr μ (mv (tr b) f) = chr μ f) : ∃ P : (Fin 3 → ℤ) → H →L[ℂ] H, (∀ b (f g : Fut), g.1 = mv (tr (spc b)) f.1 → P b (v f) = v g) ∧
    (∀ b (x y : H), inner ℂ (P b x) (P b y) = inner ℂ x y) ∧ P 0 = 1 ∧ (∀ b c, P (b + c) = P b * P c) ∧ ∀ b, P b * T = T * P b := by
  have R : Rep (KL μ) H v := ⟨Q.ip, Q.dense⟩
  have K : ∀ b (f g : Fut), KL μ (mvS b f) (mvS b g) = KL μ f g := fun b f g => by
    change chr μ (mv (tr (spc b)) g.1 - mv th (mv (tr (spc b)) f.1)) = chr μ (g.1 - mv th f.1)
    rw [th_spc, ← mv_sub, inv]
  have V : ∀ b f, op v (mvS b) (v f) = v (mvS b f) := fun b f => R.op_v (R.contr_sym (K b)) f
  refine ⟨fun b => op v (mvS b), fun b f g h => ?_, fun b x y => R.op_inner (K b) x y, R.ext fun f => ?_, fun b c => R.ext fun f => ?_, fun b => R.ext fun f => ?_⟩
  · rw [V]; congr 1; exact Subtype.ext h.symm
  · rw [V]; change v _ = v f
    congr 1; refine Subtype.ext (Finsupp.ext fun x => ?_)
    change f.1 ((tr (spc 0)).symm x) = f.1 x
    rw [tr_symm]; congr 1; ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [spc]
  · change _ = op v (mvS b) (op v (mvS c) (v f))
    rw [V, V, V]
    congr 1; refine Subtype.ext (Finsupp.ext fun x => ?_)
    change f.1 ((tr (spc (b + c))).symm x) = f.1 ((tr (spc c)).symm ((tr (spc b)).symm x))
    simp only [tr_symm]; congr 1; ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [spc]; ring
  · change op v (mvS b) (T (v f)) = T (op v (mvS b) (v f))
    rw [Q.T_v f (tau f) rfl, V, V, Q.T_v _ (tau (mvS b f)) rfl]
    congr 1; refine Subtype.ext (Finsupp.ext fun x => ?_)
    change f.1 ((tr e0).symm ((tr (spc b)).symm x)) = f.1 ((tr (spc b)).symm ((tr e0).symm x))
    simp only [tr_symm]; congr 1; exact sub_right_comm _ _ _

end one

/-- **`LatticeTheory`**. -/
theorem lattice_theory {ρ ρ' : Measure ℝ} (G : Good ρ ρ') : LatticeTheory ρ := fun J J0 μ hμ => by
  have S := sym_state G J0 hμ
  refine ⟨exists_theory S, ?_⟩
  intro H _ _ _ v T W E Q
  exact ⟨⟨Q.evo.pos, Q.evo.nrm, Q.vac, Q.T_vac, fun z hz => Q.evo.fix Q.T_vac hz⟩, Q.evo.isom, Q.W_norm, fun E' h z hz => h.unique Q.evo hz, Q.word_vac, Q.space (state_tr G J0 hμ)⟩

end RealTime.Lat
