import RealTime.WickNucF

/-!
# The nuclear theorem for real test functions

`nuclear_real`: the nuclear theorem for multilinear functions of real Schwartz functions on a finite-dimensional space `E`, with values in `ℂ`.  The distribution acts on complex Schwartz functions of `n` variables in `E`.
-/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace RealTime.Wick

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real Schwartz function as a complex Schwartz function. -/
noncomputable def cpx : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM

lemma cpx_app (h : 𝓢(E, ℝ)) (x : E) : cpx h x = (h x : ℂ) := rfl

/-- The real part (`false`) and the imaginary part (`true`). -/
noncomputable def pt (b : Bool) : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℝ) := SchwartzMap.postcompCLM (if b then Complex.imCLM else Complex.reCLM)

/-- The coefficients of the real and the imaginary part. -/
noncomputable def cf (b : Bool) : ℂ := if b then Complex.I else 1

lemma pt_sum (h : 𝓢(E, ℂ)) (x : E) : h x = ∑ b, cf b * (pt b h x : ℂ) := by
  change h x = ∑ b, cf b * (((if b then Complex.imCLM else Complex.reCLM) (h x) : ℝ) : ℂ)
  simp [cf, add_comm, mul_comm Complex.I]

lemma pt_I (b : Bool) (h : 𝓢(E, ℂ)) : pt b (Complex.I • h) = (if b then (1 : ℝ) else -1) • pt (!b) h := by
  ext x
  change (if b then Complex.imCLM else Complex.reCLM) (Complex.I * h x) = (if b then (1 : ℝ) else -1) * (if !b then Complex.imCLM else Complex.reCLM) (h x)
  cases b <;> simp

lemma pt_cpx (b : Bool) (h : 𝓢(E, ℝ)) : pt b (cpx h) = if b then 0 else h := by
  ext x
  change (if b then Complex.imCLM else Complex.reCLM) (h x : ℂ) = _
  cases b <;> simp

variable {n : ℕ}

/-- The complex multilinear extension of a real multilinear function. -/
noncomputable def cplM (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => 𝓢(E, ℝ)) ℂ) (h : Fin n → 𝓢(E, ℂ)) : ℂ := ∑ r : Fin n → Bool, (∏ i, cf (r i)) * M fun i => pt (r i) (h i)

lemma pt_update (r : Fin n → Bool) (h : Fin n → 𝓢(E, ℂ)) (i : Fin n) (z : 𝓢(E, ℂ)) :
    (fun j => pt (r j) (Function.update h i z j)) = Function.update (fun j => pt (r j) (h j)) i (pt (r i) z) := by
  funext j
  by_cases k : j = i
  · subst k; simp
  · simp [k]

variable (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => 𝓢(E, ℝ)) ℂ)

lemma cplM_add (h : Fin n → 𝓢(E, ℂ)) (i : Fin n) (x y : 𝓢(E, ℂ)) :
    cplM M (Function.update h i (x + y)) = cplM M (Function.update h i x) + cplM M (Function.update h i y) := by
  simp only [cplM]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pt_update, pt_update, pt_update, map_add, M.map_update_add, mul_add]

lemma cplM_real (h : Fin n → 𝓢(E, ℂ)) (i : Fin n) (c : ℝ) (x : 𝓢(E, ℂ)) :
    cplM M (Function.update h i (c • x)) = c * cplM M (Function.update h i x) := by
  simp only [cplM]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pt_update, pt_update, map_smul, M.map_update_smul, Complex.real_smul]; ring

lemma cplM_I (h : Fin n → 𝓢(E, ℂ)) (i : Fin n) (x : 𝓢(E, ℂ)) : cplM M (Function.update h i (Complex.I • x)) = Complex.I * cplM M (Function.update h i x) := by
  simp only [cplM]
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun r _ => Function.update r i (!r i)) (fun r _ => Function.update r i (!r i)) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun r _ => by simp) (fun r _ => by simp) fun r _ => ?_
  have e : (fun j => pt (Function.update r i (!r i) j) (Function.update h i x j)) = Function.update (fun j => pt (r j) (h j)) i (pt (!r i) x) := by
    funext j
    by_cases k : j = i
    · subst k; simp
    · simp [k]
  have p : ∀ r : Fin n → Bool, ∏ j, cf (r j) = cf (r i) * ∏ j ∈ Finset.univ.erase i, cf (r j) := fun r => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have q : ∏ j ∈ Finset.univ.erase i, cf (Function.update r i (!r i) j) = ∏ j ∈ Finset.univ.erase i, cf (r j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e, pt_update, pt_I, M.map_update_smul, p r, p (Function.update r i (!r i)), q, Function.update_self, Complex.real_smul]
  generalize ∏ j ∈ Finset.univ.erase i, cf (r j) = P
  cases r i
  · simp only [cf, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]; push_cast
    linear_combination (-P * M (Function.update (fun j => pt (r j) (h j)) i (pt true x))) * Complex.I_mul_I
  · simp only [cf, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring

/-- The extension as a continuous multilinear function. -/
noncomputable def cplC : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ where
  toFun := cplM M
  map_update_add' := @fun inst h i x y => by rw [Subsingleton.elim inst (instDecidableEqFin n)]; exact cplM_add M h i x y
  map_update_smul' := @fun inst h i c x => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    change cplM M (Function.update h i (c • x)) = c * cplM M (Function.update h i x)
    have e : c • x = c.re • x + c.im • (Complex.I • x) := by
      ext y; change c * x y = c.re • x y + c.im • (Complex.I * x y)
      rw [Complex.real_smul, Complex.real_smul]; nth_rw 1 [← Complex.re_add_im c]; ring
    rw [e, cplM_add, cplM_real, cplM_real, cplM_I]
    linear_combination cplM M (Function.update h i x) * Complex.re_add_im c
  cont := by
    change Continuous (cplM M)
    unfold cplM
    exact continuous_finsetSum _ fun r _ => continuous_const.mul (M.cont.comp (continuous_pi fun i => (pt (r i)).continuous.comp (continuous_apply i)))

lemma cplC_cpx (h : Fin n → 𝓢(E, ℝ)) : cplC M (fun i => cpx (h i)) = M h := by
  change ∑ r : Fin n → Bool, (∏ i, cf (r i)) * M (fun i => pt (r i) (cpx (h i))) = M h
  rw [Finset.sum_eq_single fun _ => false]
  · simp [cf, pt_cpx]
  · intro r _ hr
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    rw [M.map_coord_zero i (by rw [pt_cpx, ite_eq_left (by simpa using hi)]), mul_zero]
  · simp

lemma ten_sum (h : Fin n → 𝓢(E, ℂ)) : ten h = ∑ r : Fin n → Bool, (∏ i, cf (r i)) • ten fun i => cpx (pt (r i) (h i)) := by
  ext x
  rw [sum_app, ten_app]
  simp only [fun i => pt_sum (h i) (x i)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]; rfl

/-- A functional is determined by its values on products of real functions. -/
lemma real_ten {W : 𝓢(Fin n → E, ℂ) →L[ℂ] ℂ} (hW : ∀ h : Fin n → 𝓢(E, ℝ), W (ten fun i => cpx (h i)) = M h) (h : Fin n → 𝓢(E, ℂ)) : W (ten h) = cplC M h := by
  rw [ten_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, hW, smul_eq_mul]

end

/-- **The nuclear theorem for any finite-dimensional space.** -/
theorem nuclear_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) :
    ∃! W : 𝓢(Fin n → E, ℂ) →L[ℂ] ℂ, ∀ h, W (ten h) = M h := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let A : 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) →L[ℂ] 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let A' : 𝓢(E, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  let eN : (Fin n → E) ≃L[ℝ] (Fin n → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ContinuousLinearEquiv.piCongrRight fun _ => e
  let B : 𝓢(Fin n → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) →L[ℂ] 𝓢(Fin n → E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eN
  let B' : 𝓢(Fin n → E, ℂ) →L[ℂ] 𝓢(Fin n → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eN.symm
  have AA : ∀ h, A (A' h) = h := fun h => by ext x; change h (e.symm (e x)) = h x; rw [e.symm_apply_apply]
  have BB : ∀ h, B (B' h) = h := fun h => by ext x; change h (eN.symm (eN x)) = h x; rw [eN.symm_apply_apply]
  have tB' : ∀ h : Fin n → 𝓢(E, ℂ), B' (ten h) = ten fun i => A' (h i) := fun h => rfl
  have tB : ∀ h, B (ten h) = ten fun i => A (h i) := fun h => rfl
  obtain ⟨W, hW, un⟩ := nuclear (M.compContinuousLinearMap fun _ => A)
  refine ⟨W.comp B', fun h => ?_, fun W' h' => ?_⟩
  · change W (B' (ten h)) = M h
    rw [tB', hW]
    change M (fun i => A (A' (h i))) = M h
    simp only [AA]
  · have := un (W'.comp B) fun h => by
      change W' (B (ten h)) = M (fun i => A (h i))
      rw [tB, h']
    ext F
    rw [← this]
    change W' F = W' (B (B' F))
    rw [BB]

/-- **The nuclear theorem for real test functions.** -/
theorem nuclear_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => 𝓢(E, ℝ)) ℂ) :
    ∃! W : 𝓢(Fin n → E, ℂ) →L[ℂ] ℂ, ∀ h : Fin n → 𝓢(E, ℝ), W (ten fun i => cpx (h i)) = M h := by
  obtain ⟨W, hW, un⟩ := nuclear_fin (cplC M)
  exact ⟨W, fun h => by rw [hW, cplC_cpx], fun W' h' => un W' (real_ten M h')⟩

end RealTime.Wick
