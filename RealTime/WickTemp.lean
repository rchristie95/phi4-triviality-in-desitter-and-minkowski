import RealTime.WickFields

/-!
# The Wightman functions as continuous multilinear functions of the test functions
-/

open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Wick

/-! ### Temperedness -/

section temp
variable {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [TopologicalSpace T] in
/-- The Wightman functions of a field that is real linear in the test function are multilinear. -/
lemma wm_multi {D : Submodule ℂ H} {φ : T → D →ₗ[ℂ] D} (Ω : D) (ad : ∀ h g, φ (h + g) = φ h + φ g) (sm : ∀ (c : ℝ) h, φ (c • h) = (c : ℂ) • φ h) (n : ℕ) :
    ∃ M : (Fin n → T) →ₘₗ[ℝ] ℂ, ∀ h, M h = wightman φ Ω (List.ofFn h) := by
  let L : T →ₗ[ℝ] Module.End ℂ D := { toFun := φ, map_add' := ad, map_smul' := fun c h => by rw [sm]; exact Complex.coe_smul c (φ h) }
  let V : Module.End ℂ D →ₗ[ℝ] ℂ :=
    { toFun := fun A => inner ℂ (Ω : H) (A Ω : H)
      map_add' := fun A B => by rw [LinearMap.add_apply, Submodule.coe_add, inner_add_right]
      map_smul' := fun c A => by
        rw [← Complex.coe_smul c A, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, RingHom.id_apply, Complex.real_smul] }
  refine ⟨V.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℝ n (Module.End ℂ D)).compLinearMap fun _ => L), fun h => ?_⟩
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  change inner ℂ (Ω : H) ((List.ofFn fun i => φ (h i)).prod Ω : H) = inner ℂ (Ω : H) (((List.ofFn h).map φ).prod Ω : H)
  rw [List.map_ofFn]; rfl

omit [AddCommGroup T] [Module ℝ T] in
/-- The sum over pairings is continuous. -/
lemma pair_cont {n : ℕ} {S : T → T → ℂ} (c : Continuous fun z : T × T => S z.1 z.2) : Continuous fun h : Fin n → T => pairSum (fun i j => S (h i) (h j)) Finset.univ := by
  unfold pairSum pairVal
  refine continuous_finsetSum _ fun π _ => continuous_finsetProd _ fun b _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases k : i < j
  · simp only [k, ite_true]
    have p : Continuous fun h : Fin n → T => (h i, h j) := (continuous_apply i).prodMk (continuous_apply j)
    exact c.comp p
  · simp only [k, ite_false]; exact continuous_const

/-- **Continuity of the Wightman functions**, from the continuity of the two-point function and Wick's theorem.  `τ` takes the test functions in `T` to those of the field. -/
theorem tempered_of {T' : Type*} [AddCommGroup T'] [Module ℝ T'] [CompleteSpace H] {Φ : T' → H →L[ℂ] H} {S : T' → T' → ℂ} {Ω : H} {D : Submodule ℂ H} {φ : T' → D →ₗ[ℂ] D} {Ω₀ : D} (O : FieldOps Φ S Ω D φ Ω₀)
    (τ : T →ₗ[ℝ] T') (c : Continuous fun z : T × T => S (τ z.1) (τ z.2)) (n : ℕ) :
    ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin n => T) ℂ, ∀ h, M h = wightman φ Ω₀ (List.ofFn fun i => τ (h i)) := by
  obtain ⟨M, hM⟩ := wm_multi (φ := fun h => φ (τ h)) Ω₀ (fun h g => by rw [map_add, O.add]) (fun a h => by rw [map_smul, O.smul]) n
  have hM' : ∀ h, M h = wightman φ Ω₀ (List.ofFn fun i => τ (h i)) := fun h => by rw [hM]; simp only [wightman, List.map_ofFn, Function.comp_def]
  refine ⟨⟨M, ?_⟩, hM'⟩
  have e : (fun h : Fin n → T => M h) = fun h => pairSum (fun i j => S (τ (h i)) (τ (h j))) Finset.univ := funext fun h => by rw [hM', O.wick]
  change Continuous fun h : Fin n → T => M h
  rw [e]; exact pair_cont (S := fun h g => S (τ h) (τ g)) c

end temp

end RealTime.Wick
