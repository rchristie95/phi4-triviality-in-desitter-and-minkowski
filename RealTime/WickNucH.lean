import RealTime.WickNucG

/-!
# The nuclear theorem for test functions with compact support

`nuclear_comp`: a function `w` of `n` test functions, which is continuous and multilinear on the test functions with support in any fixed compact set, is given on test functions with support in a compact set `B` by
a tempered distribution in all variables.
-/

open Filter Topology TopologicalSpace
open scoped SchwartzMap ContDiff Distributions

namespace RealTime.Wick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication of Schwartz functions with a cutoff. -/
lemma cut_exists {B : Compacts E} {χ : E → ℝ} (c : ContDiff ℝ ∞ χ) (s : Function.support χ ⊆ B) : ∃ A : 𝓢(E, ℝ) →L[ℝ] 𝓓_{B}(E, ℝ), ∀ h x, A h x = χ x * h x := by
  have cs : HasCompactSupport χ := HasCompactSupport.intro B.isCompact fun x hx => by
    by_contra k; exact hx (s k)
  have tg : χ.HasTemperateGrowth := cs.hasTemperateGrowth c
  let L : 𝓢(E, ℝ) →ₗ[ℝ] 𝓓_{B}(E, ℝ) :=
    { toFun := fun h => ContDiffMapSupportedIn.of_support_subset (c.mul (h.smooth ⊤)) fun x hx => s (left_ne_zero_of_mul hx)
      map_add' := fun h g => by ext x; change χ x * (h x + g x) = χ x * h x + χ x * g x; ring
      map_smul' := fun a h => by ext x; change χ x * (a * h x) = a * (χ x * h x); ring }
  have e : ∀ h, (L h : E → ℝ) = SchwartzMap.smulLeftCLM ℝ χ h := fun h => by
    ext x; rw [SchwartzMap.smulLeftCLM_apply_apply tg]; rfl
  refine ⟨⟨L, ?_⟩, fun h x => rfl⟩
  refine (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ B).continuous_of_continuous_comp L fun i => ?_
  have q : Continuous ((SchwartzMap.seminorm ℝ 0 i).comp (SchwartzMap.smulLeftCLM ℝ χ : 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ))) :=
    Continuous.comp (g := SchwartzMap.seminorm ℝ 0 i) ((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm (0, i)) (SchwartzMap.smulLeftCLM ℝ χ).continuous
  refine Seminorm.continuous_of_le q fun h => ?_
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg _ _) i (L h)).2 fun x _ => ?_
  rw [e]
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ i x

/-- **The nuclear theorem for test functions with compact support.** -/
theorem nuclear_comp [FiniteDimensional ℝ E] {n : ℕ} {w : ∀ B : Compacts E, (Fin n → 𝓓_{B}(E, ℝ)) → ℂ} (ind : ∀ B B' f f', (∀ i x, f i x = f' i x) → w B f = w B' f')
    (hw : ∀ B : Compacts E, ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin n => 𝓓_{B}(E, ℝ)) ℂ, ∀ f, M f = w B f)
    (B : Compacts E) : ∃ W : 𝓢(Fin n → E, ℂ) →L[ℂ] ℂ, ∀ (f : Fin n → 𝓓_{B}(E, ℝ)) (F : 𝓢(Fin n → E, ℂ)), (∀ x, F x = ∏ i, (f i (x i) : ℂ)) → W F = w B f := by
  obtain ⟨K, hK, hB, -⟩ := exists_compact_between B.isCompact isOpen_univ (Set.subset_univ _)
  let B' : Compacts E := ⟨K, hK⟩
  obtain ⟨χ, c, -, s, o⟩ := exists_contDiff_support_eq_eq_one_iff (isOpen_interior (s := K)) B.isCompact.isClosed hB
  obtain ⟨A, hA⟩ := cut_exists (B := B') c (by rw [s]; exact interior_subset)
  obtain ⟨M, hM⟩ := hw B'
  obtain ⟨W, hW, -⟩ := nuclear_real (M.compContinuousLinearMap fun _ => A)
  refine ⟨W, fun f F hF => ?_⟩
  let h : Fin n → 𝓢(E, ℝ) := fun i => (f i).hasCompactSupport.toSchwartzMap (f i).contDiff
  have e : F = ten fun i => cpx (h i) := by ext x; rw [hF, ten_app]; rfl
  rw [e, hW]
  change M (fun i => A (h i)) = _
  rw [hM]
  refine ind _ _ _ _ fun i x => ?_
  rw [hA]
  change χ x * f i x = f i x
  by_cases k : x ∈ (B : Set E)
  · rw [(o x).1 k, one_mul]
  · rw [(f i).zero_on_compl k]; simp

end RealTime.Wick
