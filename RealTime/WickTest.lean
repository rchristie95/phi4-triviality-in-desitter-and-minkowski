import Mathlib

/-!
# Test functions with support in a compact set

The space `𝓓_K` of smooth functions with support in the compact set `K` is complete (`test_complete`), and so it is a Baire space.  A linear map into a Hilbert space is continuous if it is weakly
continuous on a total set (`weak_cont`), by the theorem of Banach and Steinhaus.
-/

open Filter Topology TopologicalSpace
open scoped Distributions BoundedContinuousFunction ContDiff InnerProductSpace

namespace RealTime.Wick

section complete
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Compacts E}

/-- All derivatives of a test function. -/
noncomputable def jet : 𝓓_{K}(E, F) →L[ℝ] (Π i : ℕ, E →ᵇ (E [×i]→L[ℝ] F)) := ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤)

lemma jet_app (f : 𝓓_{K}(E, F)) (i : ℕ) (x : E) : jet f i x = iteratedFDeriv ℝ i f x := by
  have := ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (i := i) f
  exact congrFun this x

/-- The limits of the derivatives are the derivatives of a test function. -/
lemma jet_closed : IsClosed (Set.range (jet : 𝓓_{K}(E, F) → _)) := by
  refine isClosed_of_closure_subset fun G hG => ?_
  have nb : (comap (jet : 𝓓_{K}(E, F) → _) (𝓝 G)).NeBot := comap_neBot fun t ht => by
    obtain ⟨_, h, f, rfl⟩ := mem_closure_iff_nhds.1 hG t ht
    exact ⟨f, h⟩
  set l := comap (jet : 𝓓_{K}(E, F) → _) (𝓝 G) with hl
  have t : ∀ i, TendstoUniformly (fun (f : 𝓓_{K}(E, F)) x => iteratedFDeriv ℝ i f x) (G i) l := fun i => by
    have a : Tendsto (fun f : 𝓓_{K}(E, F) => jet f i) l (𝓝 (G i)) := ((continuous_apply i).tendsto G).comp tendsto_comap
    have := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 a
    exact fun u hu => (this u hu).mono fun f h x => by
      have k : (G i x, jet f i x) ∈ u := h x
      rw [jet_app] at k; exact k
  have d : ∀ i x, HasFDerivAt (fun x => G i x) ((G (i + 1) x).curryLeft) x := fun i x => by
    have u : TendstoUniformly (fun (f : 𝓓_{K}(E, F)) x => (iteratedFDeriv ℝ (i + 1) f x).curryLeft) (fun x => (G (i + 1) x).curryLeft) l :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).isometry.uniformContinuous.comp_tendstoUniformly (t (i + 1))
    refine hasFDerivAt_of_tendstoUniformly u (fun f x => ?_) (fun x => (t i).tendsto_at x) x
    have c : ContDiff ℝ ∞ f := f.contDiff
    have h := ((c.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast WithTop.coe_lt_top i)) x).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at h
  have z : ∀ i, ∀ x ∉ (K : Set E), G i x = 0 := fun i x hx => by
    refine tendsto_nhds_unique ((t i).tendsto_at x) ((tendsto_const_nhds).congr fun f => ?_)
    exact (f.iteratedFDeriv_zero_on_compl hx).symm
  have T : HasFTaylorSeriesUpTo ∞ (fun x => (G 0 x).curry0) (fun x i => G i x) := (hasFTaylorSeriesUpTo_top_iff' le_rfl).2 ⟨fun x => rfl, fun m x => d m x⟩
  have cd : ContDiff ℝ ∞ (fun x => (G 0 x).curry0) := contDiff_infty.2 fun n => (T.of_le (by exact_mod_cast le_top)).contDiff
  refine ⟨⟨fun x => (G 0 x).curry0, cd, fun x hx => by simp only [z 0 x hx]; rfl⟩, ?_⟩
  funext i; ext1 x
  rw [jet_app]
  exact (T.eq_iteratedFDeriv (m := i) (by exact_mod_cast le_top) x).symm

instance test_complete [CompleteSpace F] : CompleteSpace 𝓓_{K}(E, F) := by
  have e := ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM (𝕜 := ℝ) (E := E) (F := F) (n := ⊤) (K := K)
  exact (completeSpace_iff_isComplete_range e.isUniformInducing).2 jet_closed.isComplete

instance test_countable : (uniformity 𝓓_{K}(E, F)).IsCountablyGenerated := by
  have e := ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM (𝕜 := ℝ) (E := E) (F := F) (n := ⊤) (K := K)
  rw [← e.isUniformInducing.comap_uniformity]
  infer_instance

instance test_baire [CompleteSpace F] : BaireSpace 𝓓_{K}(E, F) := by
  have : IsCompletelyMetrizableSpace 𝓓_{K}(E, F) := inferInstance
  infer_instance

end complete

/-- **Weak continuity on a total set implies continuity**, for linear maps of a Baire space into a Hilbert space. -/
theorem weak_cont {V H : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [BaireSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : V → H) (ad : ∀ f g, T (f + g) = T f + T g) (sm : ∀ (c : ℝ) f, T (c • f) = (c : ℂ) • T f) {A : Set H} (hA : Dense (Submodule.span ℂ A : Set H)) (w : ∀ a ∈ A, Continuous fun f => inner ℂ a (T f)) :
    Continuous T := by
  have w' : ∀ a ∈ Submodule.span ℂ A, Continuous fun f => inner ℂ a (T f) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact w a ha
    | zero => simpa using continuous_const
    | add a b _ _ ha hb => simp only [inner_add_left]; exact ha.add hb
    | smul c a _ ha => simpa only [inner_smul_left] using ha.const_mul _
  let p : Seminorm ℝ V := Seminorm.of (fun f => ‖T f‖) (fun f g => by rw [ad]; exact norm_add_le _ _) fun c f => by rw [sm, norm_smul, Complex.norm_real]
  have lsc : LowerSemicontinuous p := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r => ?_
    have e : p ⁻¹' Set.Iic r = if 0 ≤ r then ⋂ a ∈ Submodule.span ℂ A, {f | ‖inner ℂ a (T f)‖ ≤ r * ‖a‖} else ∅ := by
      split_ifs with r0
      · ext f
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
        change ‖T f‖ ≤ r ↔ _
        refine ⟨fun h a _ => (norm_inner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h => ?_⟩
        have all : ∀ a : H, ‖inner ℂ a (T f)‖ ≤ r * ‖a‖ := fun a =>
          closure_minimal (t := {a : H | ‖inner ℂ a (T f)‖ ≤ r * ‖a‖}) (fun a ha => h a ha) (isClosed_le (by fun_prop) (by fun_prop)) (hA a)
        have := all (T f)
        rw [inner_self_eq_norm_sq_to_K, norm_pow] at this
        simp only [RCLike.norm_ofReal, abs_norm] at this
        by_cases k : ‖T f‖ = 0
        · rw [k]; exact r0
        · have k' : 0 < ‖T f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm k)
          rw [pow_two] at this
          exact le_of_mul_le_mul_right this k'
      · refine Set.eq_empty_of_forall_notMem fun f hf => r0 ((norm_nonneg (T f)).trans hf)
    rw [e]
    split_ifs
    · exact isClosed_biInter fun a ha => isClosed_le (w' a ha).norm continuous_const
    · exact isClosed_empty
  have pc := Seminorm.continuous_of_lowerSemicontinuous p lsc
  let L : V →+ H := AddMonoidHom.mk' T ad
  refine continuous_of_continuousAt_zero L ?_
  change Tendsto T (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have := pc.tendsto 0
  rwa [map_zero] at this

end RealTime.Wick
