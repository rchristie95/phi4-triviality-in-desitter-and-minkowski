import FixedCoupling.RgCrI2
/-!
# Gaussian domination on a graph with enough reflections

`crI_dom`: if every bond is crossed by a reflection, then `Z(h) ≤ Z(0)` for all sources. Among the finitely many sources with values `0, ±h_b` one takes a
maximiser of `Z` with as few nonzero bonds as possible.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg
set_option linter.unusedSectionVars false

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] {s t : B → V}

/-- The sources whose values are `0` or `±` a value of `h₀`. -/
def crI_S (h₀ : B → ℝ) : Set (B → ℝ) := {h | ∀ b, h b = 0 ∨ ∃ b', |h b| = |h₀ b'|}

lemma crI_S_fin (h₀ : B → ℝ) : (crI_S h₀).Finite := by
  classical
  let D : Set ℝ := {0} ∪ (Set.range h₀ ∪ Set.range fun b => -h₀ b)
  have f : D.Finite := (Set.finite_singleton 0).union ((Set.finite_range _).union (Set.finite_range _))
  refine (Set.Finite.pi' fun _ : B => f).subset fun h hh b => ?_
  rcases hh b with k | ⟨b', k⟩
  · exact Or.inl k
  · rcases abs_eq_abs.1 k with k | k
    · exact Or.inr (Or.inl ⟨b', k.symm⟩)
    · exact Or.inr (Or.inr ⟨b', k.symm⟩)

lemma crI_S_T {h₀ h : B → ℝ} {τ : B → B} {σ : B → ℝ} (hσ : ∀ b, σ b * σ b = 1) (hh : h ∈ crI_S h₀) : crI_T τ σ h ∈ crI_S h₀ := fun b => by
  have a : |σ b| = 1 := by have := abs_mul_abs_self (σ b); rw [hσ] at this; nlinarith [abs_nonneg (σ b)]
  unfold crI_T
  rcases hh (τ b) with k | ⟨b', k⟩
  · left; rw [k, mul_zero]
  · right; exact ⟨b', by rw [abs_mul, a, one_mul, k]⟩

lemma crI_S_fold {h₀ h : B → ℝ} {τ : B → B} {σ l : B → ℝ} (hσ : ∀ b, σ b * σ b = 1) (hh : h ∈ crI_S h₀) : crI_fold τ σ l h ∈ crI_S h₀ := fun b => by
  have T := crI_S_T (τ := τ) hσ hh b
  unfold crI_T at T
  unfold crI_fold
  split_ifs
  · exact hh b
  · exact T
  · exact Or.inl rfl

/-- **Gaussian domination.** -/
theorem crI_dom {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (R : ∀ b : B, ∃ (θ : V → V) (P : V → Prop) (τ : B → B) (σ l : B → ℝ) (C : B → Prop), crI_Refl s t θ P τ σ l C ∧ C b) (h₀ : B → ℝ) :
    crI_Z ρ s t h₀ ≤ crI_Z ρ s t 0 := by
  classical
  set S := (crI_S_fin h₀).toFinset with hS
  have mS : ∀ h, h ∈ S ↔ h ∈ crI_S h₀ := fun h => Set.Finite.mem_toFinset _
  have h0 : h₀ ∈ S := (mS _).2 fun b => Or.inr ⟨b, rfl⟩
  obtain ⟨h1, h1S, max⟩ := S.exists_max_image (crI_Z ρ s t) ⟨h₀, h0⟩
  obtain ⟨h, hh, min⟩ := (S.filter fun h => crI_Z ρ s t h = crI_Z ρ s t h1).exists_min_image crI_N ⟨h1, mem_filter.2 ⟨h1S, rfl⟩⟩
  obtain ⟨hS', hZ⟩ := mem_filter.1 hh
  have z : h = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    obtain ⟨θ, P, τ, σ, l, C, r, cb⟩ := R b
    have i := crI_refl (ρ := ρ) r h
    have n := crI_num r h
    have s1 : crI_fold τ σ l h ∈ S := (mS _).2 (crI_S_fold r.sq ((mS _).1 hS'))
    have s2 : crI_fold τ σ l (crI_T τ σ h) ∈ S := (mS _).2 (crI_S_fold r.sq (crI_S_T r.sq ((mS _).1 hS')))
    have m1 := max _ s1
    have m2 := max _ s2
    have n1 := min _ (mem_filter.2 ⟨s1, by linarith⟩)
    have n2 := min _ (mem_filter.2 ⟨s2, by linarith⟩)
    have c : (1 : ℝ) ≤ ∑ b, (if C b then (if h b = 0 then 0 else 1 : ℝ) else 0) := by
      refine le_of_eq_of_le ?_ (single_le_sum (f := fun b => (if C b then (if h b = 0 then 0 else 1 : ℝ) else 0)) (fun b _ => by split_ifs <;> norm_num) (mem_univ b))
      have hb' : h b ≠ 0 := hb
      rw [ite_eq_left cb, ite_eq_right hb']
    linarith
  rw [← z, hZ]
  exact max _ h0
end Rg
