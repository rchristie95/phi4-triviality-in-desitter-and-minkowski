import FixedCoupling.RgCrI1
/-!
# Gaussian domination, one reflection of a finite graph

`crI_refl`: `2 Z(h) ≤ Z(h¹) + Z(h²)`, where `h¹`, `h²` are the sources folded from the two sides; `crI_num`: the folded sources vanish on more bonds.
Sites may be fixed by the reflection; this is what happens on a torus of odd side.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg
set_option linter.unusedSectionVars false

section
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] {s t : B → V}

/-- A reflection `θ` of a graph with bonds `b : s b → t b`; `P` is one side, `τ` the reflection of the bonds, `σ` the change of orientation,
`l` the share of a bond that belongs to the side `P`, `C` the bonds across. -/
structure crI_Refl (s t : B → V) (θ : V → V) (P : V → Prop) (τ : B → B) (σ l : B → ℝ) (C : B → Prop) : Prop where
  inv : ∀ x, θ (θ x) = x
  dis : ∀ x, P x → ¬ P (θ x)
  fix : ∀ x, ¬ P x → ¬ P (θ x) → θ x = x
  tinv : ∀ b, τ (τ b) = b
  sq : ∀ b, σ b * σ b = 1
  sτ : ∀ b, σ (τ b) = σ b
  grad : ∀ (b : B) (φ : V → ℝ), σ b * (φ (t (τ b)) - φ (s (τ b))) = φ (θ (t b)) - φ (θ (s b))
  l0 : ∀ b, 0 ≤ l b
  part : ∀ b, (C b ∧ l b = 0 ∧ l (τ b) = 0) ∨ (¬ C b ∧ l b + l (τ b) = 1)
  sl : ∀ b, l b ≠ 0 → (P (s b) ∨ θ (s b) = s b) ∧ (P (t b) ∨ θ (t b) = t b)
  both : ∀ b, l b ≠ 0 → l (τ b) ≠ 0 → τ b = b ∧ σ b = 1
  cr : ∀ b, C b → θ (s b) = t b ∧ (P (s b) ∨ P (t b))

/-- The partition function with source `h`. -/
noncomputable def crI_Z (ρ : Measure ℝ) (s t : B → V) (h : B → ℝ) : ℝ :=
  ∫ φ, Real.exp (-(1 / 2 * ∑ b, (φ (t b) - φ (s b) - h b) ^ 2)) ∂free V ρ
/-- The energy of one side. -/
noncomputable def crI_L (s t : B → V) (l h : B → ℝ) (φ : V → ℝ) : ℝ := 1 / 2 * ∑ b, l b * (φ (t b) - φ (s b) - h b) ^ 2
/-- The reflected source. -/
def crI_T (τ : B → B) (σ h : B → ℝ) : B → ℝ := fun b => σ b * h (τ b)
open Classical in
/-- The source folded from the side `P`. -/
noncomputable def crI_fold (τ : B → B) (σ l h : B → ℝ) : B → ℝ := fun b => if l b ≠ 0 then h b else if l (τ b) ≠ 0 then σ b * h (τ b) else 0
/-- The number of bonds with a source. -/
noncomputable def crI_N (h : B → ℝ) : ℝ := ∑ b, if h b = 0 then 0 else 1

variable {θ : V → V} {P : V → Prop} {τ : B → B} {σ l : B → ℝ} {C : B → Prop}

open Classical in
lemma crI_part (R : crI_Refl s t θ P τ σ l C) (x : B → ℝ) : ∑ b, x b = ∑ b, l b * x b + ∑ b, l b * x (τ b) + ∑ b, if C b then x b else 0 := by
  have e : ∑ b, l b * x (τ b) = ∑ b, l (τ b) * x b := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm τ R.tinv) fun b => l (τ b) * x b]
    refine sum_congr rfl fun b _ => ?_
    change _ = l (τ (τ b)) * x (τ b)
    rw [R.tinv]
  rw [e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases R.part b with ⟨c, h1, h2⟩ | ⟨c, h⟩
  · rw [h1, h2, ite_eq_left c]; ring
  · rw [ite_eq_right c]; linear_combination (-x b) * h

lemma crI_fold_l (h : B → ℝ) {b : B} (hb : l b ≠ 0) : crI_fold τ σ l h b = h b := by unfold crI_fold; rw [ite_eq_left hb]

lemma crI_fold_t (R : crI_Refl s t θ P τ σ l C) (h : B → ℝ) {b : B} (hb : l b ≠ 0) : crI_T τ σ (crI_fold τ σ l h) b = h b := by
  unfold crI_T
  by_cases k : l (τ b) = 0
  · unfold crI_fold
    rw [ite_eq_right (not_not.2 k), R.tinv, ite_eq_left hb, R.sτ, ← mul_assoc, R.sq, one_mul]
  · rw [crI_fold_l h k, (R.both b hb k).1, (R.both b hb k).2, one_mul]

lemma crI_fold_c (R : crI_Refl s t θ P τ σ l C) (h : B → ℝ) {b : B} (hb : C b) : crI_fold τ σ l h b = 0 := by
  rcases R.part b with ⟨_, h1, h2⟩ | ⟨c, _⟩
  · unfold crI_fold; rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h2)]
  · exact absurd hb c

lemma crI_fold_tn (R : crI_Refl s t θ P τ σ l C) (h : B → ℝ) {b : B} (hb : l b ≠ 0) : crI_fold τ σ l h (τ b) = 0 ↔ h b = 0 := by
  rw [← crI_fold_t R h hb]
  unfold crI_T
  have : σ b ≠ 0 := fun k => by have := R.sq b; rw [k] at this; norm_num at this
  simp [this]

open Classical in
/-- **The folded sources vanish on more bonds.** -/
lemma crI_num (R : crI_Refl s t θ P τ σ l C) (h : B → ℝ) :
    crI_N (crI_fold τ σ l h) + crI_N (crI_fold τ σ l (crI_T τ σ h)) + 2 * ∑ b, (if C b then (if h b = 0 then 0 else 1 : ℝ) else 0) = 2 * crI_N h := by
  have f : ∀ h : B → ℝ, crI_N (crI_fold τ σ l h) = 2 * ∑ b, l b * (if h b = 0 then 0 else 1 : ℝ) := fun h => by
    unfold crI_N
    rw [crI_part R]
    have a1 : ∑ b, l b * (if crI_fold τ σ l h b = 0 then 0 else 1 : ℝ) = ∑ b, l b * (if h b = 0 then 0 else 1 : ℝ) := sum_congr rfl fun b _ => by
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · rw [crI_fold_l h k]
    have a2 : ∑ b, l b * (if crI_fold τ σ l h (τ b) = 0 then 0 else 1 : ℝ) = ∑ b, l b * (if h b = 0 then 0 else 1 : ℝ) := sum_congr rfl fun b _ => by
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · simp only [crI_fold_tn R h k]
    have a3 : ∑ b, (if C b then (if crI_fold τ σ l h b = 0 then 0 else 1 : ℝ) else 0) = 0 := sum_eq_zero fun b _ => by
      by_cases k : C b
      · rw [ite_eq_left k, ite_eq_left (crI_fold_c R h k)]
      · rw [ite_eq_right k]
    rw [a1, a2, a3]; ring
  have g : ∑ b, l b * (if crI_T τ σ h b = 0 then 0 else 1 : ℝ) = ∑ b, l b * (if h (τ b) = 0 then 0 else 1 : ℝ) := sum_congr rfl fun b _ => by
    have : σ b ≠ 0 := fun k => by have := R.sq b; rw [k] at this; norm_num at this
    have e : crI_T τ σ h b = 0 ↔ h (τ b) = 0 := by unfold crI_T; simp [this]
    simp only [e]
  rw [f, f, g]
  unfold crI_N
  rw [crI_part R fun b => if h b = 0 then 0 else 1]
  ring

/-- Renaming the sites. -/
lemma crI_eqv {ι κ : Type*} [Fintype ι] [Fintype κ] {ρ : Measure ℝ} [IsFiniteMeasure ρ] (e : ι ≃ κ) (G : (κ → ℝ) → ℝ) :
    ∫ φ, G φ ∂free κ ρ = ∫ ψ, G (fun x => ψ (e.symm x)) ∂free ι ρ := by
  have h := (measurePreserving_piCongrLeft (fun _ : κ => ρ) e).integral_comp' (g := G)
  unfold free
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
  dsimp only
  congr 1
  funext x
  obtain ⟨i, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

open Classical in
/-- **One reflection.** -/
theorem crI_refl {ρ : Measure ℝ} [IsFiniteMeasure ρ] (R : crI_Refl s t θ P τ σ l C) (h : B → ℝ) :
    2 * crI_Z ρ s t h ≤ crI_Z ρ s t (crI_fold τ σ l h) + crI_Z ρ s t (crI_fold τ σ l (crI_T τ σ h)) := by
  let A := {v : V // P v}
  let F := {v : V // ¬ P v ∧ θ v = v}
  let f : (A ⊕ A) ⊕ F → V := Sum.elim (Sum.elim (fun a => a.1) fun a => θ a.1) fun a => a.1
  have inj : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rw [Subtype.ext h]
    · exact absurd a.2 (h ▸ R.dis _ b.2)
    · exact absurd a.2 (h ▸ b.2.1)
    · exact absurd b.2 (h ▸ R.dis _ a.2)
    · have : a.1 = b.1 := by rw [← R.inv a.1, h, R.inv]
      rw [Subtype.ext this]
    · have : a.1 = b.1 := by rw [← R.inv a.1, h, b.2.2]
      exact absurd a.2 (this ▸ b.2.1)
    · exact absurd b.2 (h ▸ a.2.1)
    · have : b.1 = a.1 := by rw [← R.inv b.1, ← h, a.2.2]
      exact absurd b.2 (this ▸ a.2.1)
    · rw [Subtype.ext h]
  have sur : Function.Surjective f := fun v => by
    by_cases h : P v
    · exact ⟨.inl (.inl ⟨v, h⟩), rfl⟩
    · by_cases k : P (θ v)
      · exact ⟨.inl (.inr ⟨θ v, k⟩), R.inv v⟩
      · exact ⟨.inr ⟨v, h, R.fix _ h k⟩, rfl⟩
  let e : (A ⊕ A) ⊕ F ≃ V := Equiv.ofBijective f ⟨inj, sur⟩
  let x : (A → ℝ) → (F → ℝ) → V → ℝ := fun a b v => if h : P v then a ⟨v, h⟩ else if k : ¬ P v ∧ θ v = v then b ⟨v, k⟩ else 0
  have mx : ∀ v, Measurable fun q : (A → ℝ) × (F → ℝ) => x q.1 q.2 v := fun v => by
    by_cases h : P v
    · simp only [x, dite_eq_left h]; fun_prop
    · by_cases k : ¬ P v ∧ θ v = v
      · simp only [x, dite_eq_right h, dite_eq_left k]; fun_prop
      · simp only [x, dite_eq_right h, dite_eq_right k]; fun_prop
  have es : ∀ (ψ : (A ⊕ A) ⊕ F → ℝ) i, ψ (e.symm (f i)) = ψ i := fun ψ i => congrArg ψ (e.symm_apply_apply i)
  have x1 : ∀ (ψ : (A ⊕ A) ⊕ F → ℝ) v, (P v ∨ θ v = v) → x (lf ψ) (md ψ) v = ψ (e.symm v) := fun ψ v hv => by
    by_cases h : P v
    · simp only [x, dite_eq_left h]; exact (es ψ (.inl (.inl ⟨v, h⟩))).symm
    · have k : ¬ P v ∧ θ v = v := ⟨h, hv.resolve_left h⟩
      simp only [x, dite_eq_right h, dite_eq_left k]; exact (es ψ (.inr ⟨v, k⟩)).symm
  have x2 : ∀ (ψ : (A ⊕ A) ⊕ F → ℝ) v, (P v ∨ θ v = v) → x (rt ψ) (md ψ) v = ψ (e.symm (θ v)) := fun ψ v hv => by
    by_cases h : P v
    · simp only [x, dite_eq_left h]; exact (es ψ (.inl (.inr ⟨v, h⟩))).symm
    · have k : ¬ P v ∧ θ v = v := ⟨h, hv.resolve_left h⟩
      rw [show ψ (e.symm (θ v)) = ψ (e.symm v) by rw [k.2]]
      simp only [x, dite_eq_right h, dite_eq_left k]; exact (es ψ (.inr ⟨v, k⟩)).symm
  let u : (B → ℝ) → (A → ℝ) → (F → ℝ) → ℝ := fun h a b => Real.exp (-crI_L s t l h (x a b))
  have mu : ∀ h, Measurable fun q : (A → ℝ) × (F → ℝ) => u h q.1 q.2 := fun h => by
    simp only [u, crI_L]
    exact Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ => ((((mx (t b)).sub (mx (s b))).sub_const (h b)).pow_const 2).const_mul (l b)).const_mul _).neg
  have bu : ∀ h a b, |u h a b| ≤ 1 := fun h a b => by
    simp only [u]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => mul_nonneg (R.l0 b) (sq_nonneg _))
  let p : {b // C b} → A := fun b => if k : P (s b) then ⟨s b, k⟩ else ⟨t b, (R.cr b b.2).2.resolve_left k⟩
  let g : (B → ℝ) → {b // C b} → ℝ := fun h b => if P (s b) then -h b else h b
  -- the partition function in the new coordinates
  have Z : ∀ h, crI_Z ρ s t h = ∫ ψ, u h (lf ψ) (md ψ) * u (crI_T τ σ h) (rt ψ) (md ψ) * crI_K (fun b => lf ψ (p b) - rt ψ (p b) - g h b) ∂free ((A ⊕ A) ⊕ F) ρ := fun h => by
    unfold crI_Z
    rw [crI_eqv e]
    refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
    simp only [u, crI_K]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [crI_part R]
    have a1 : ∑ b, l b * (ψ (e.symm (t b)) - ψ (e.symm (s b)) - h b) ^ 2 = ∑ b, l b * (x (lf ψ) (md ψ) (t b) - x (lf ψ) (md ψ) (s b) - h b) ^ 2 := sum_congr rfl fun b _ => by
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · rw [x1 ψ _ (R.sl b k).1, x1 ψ _ (R.sl b k).2]
    have a2 : ∑ b, l b * (ψ (e.symm (t (τ b))) - ψ (e.symm (s (τ b))) - h (τ b)) ^ 2 =
        ∑ b, l b * (x (rt ψ) (md ψ) (t b) - x (rt ψ) (md ψ) (s b) - crI_T τ σ h b) ^ 2 := sum_congr rfl fun b _ => by
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · rw [x2 ψ _ (R.sl b k).1, x2 ψ _ (R.sl b k).2]
        have g := R.grad b fun v => ψ (e.symm v)
        rw [← g]; unfold crI_T
        linear_combination (-l b * (ψ (e.symm (t (τ b))) - ψ (e.symm (s (τ b))) - h (τ b)) ^ 2) * R.sq b
    have a3 : (∑ b, if C b then (ψ (e.symm (t b)) - ψ (e.symm (s b)) - h b) ^ 2 else 0) = ∑ b : {b // C b}, (lf ψ (p b) - rt ψ (p b) - g h b) ^ 2 := by
      rw [← sum_filter, sum_subtype (p := C) _ (by simp)]
      refine sum_congr rfl fun b _ => ?_
      have c := R.cr b b.2
      by_cases k : P (s b)
      · have i1 : ψ (e.symm (s b)) = lf ψ (p b) := by simp only [p, dite_eq_left k]; exact es ψ (.inl (.inl ⟨s b, k⟩))
        have i2 : ψ (e.symm (t b)) = rt ψ (p b) := by simp only [p, dite_eq_left k]; rw [← c.1]; exact es ψ (.inl (.inr ⟨s b, k⟩))
        rw [i1, i2]; simp only [g, ite_eq_left k]; ring
      · have k' := c.2.resolve_left k
        have i1 : ψ (e.symm (t b)) = lf ψ (p b) := by simp only [p, dite_eq_right k]; exact es ψ (.inl (.inl ⟨t b, k'⟩))
        have c' : s b = θ (t b) := by rw [← c.1, R.inv]
        have i2 : ψ (e.symm (s b)) = rt ψ (p b) := (congrArg (fun y => ψ (e.symm y)) c').trans (by simp only [p, dite_eq_right k]; exact es ψ (.inl (.inr ⟨t b, k'⟩)))
        rw [i1, i2]; simp only [g, ite_eq_right k]
    rw [a1, a2, a3]; unfold crI_L; ring
  have Zf : ∀ h, crI_Z ρ s t (crI_fold τ σ l h) = ∫ ψ, u h (lf ψ) (md ψ) * u h (rt ψ) (md ψ) * crI_K (fun b => lf ψ (p b) - rt ψ (p b)) ∂free ((A ⊕ A) ⊕ F) ρ := fun h => by
    rw [Z]
    have l1 : ∀ φ, crI_L s t l (crI_fold τ σ l h) φ = crI_L s t l h φ := fun φ => by
      unfold crI_L; congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · rw [crI_fold_l h k]
    have l2 : ∀ φ, crI_L s t l (crI_T τ σ (crI_fold τ σ l h)) φ = crI_L s t l h φ := fun φ => by
      unfold crI_L; congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases k : l b = 0
      · rw [k, zero_mul, zero_mul]
      · rw [crI_fold_t R h k]
    have g0 : ∀ b, g (crI_fold τ σ l h) b = 0 := fun b => by simp only [g, crI_fold_c R h b.2, neg_zero, ite_self]
    simp only [u, l1, l2, g0, sub_zero]
  rw [Zf, Zf, Z]
  exact crI_rp (mu h) (mu _) (bu h) (bu _) p (g h)
end
end Rg
