import FixedCoupling.RgStFinal
/-!
# Transport between two tori, part 1: functions of the field in a window

`D` is a finite set of sites of `ℤ⁴`. `crT_R D F F'`: the functions `F`, `F'` of the fields on two tori have equal values at fields that agree on the
images of `D`. If `D` is embedded in both tori, `F` and `F'` are one function of the restricted field (`crT_fac`), so their derivatives agree
(`crT_der`), and so do the pairings `st_pr`, the heat operator and the Gaussian integrals.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The projection to a torus. -/
def crT_p (M : ℕ) (x : Fin 4 → ℤ) : norm_Site 4 M := fun μ => (x μ : ZMod M)
theorem crT_p_add (M : ℕ) (x y : Fin 4 → ℤ) : crT_p M (x + y) = crT_p M x + crT_p M y := by funext i; simp [crT_p]
theorem crT_p_sub (M : ℕ) (x y : Fin 4 → ℤ) : crT_p M (x - y) = crT_p M x - crT_p M y := by funext i; simp [crT_p]

section
variable {M M' : ℕ}
/-- The fields agree on `D`. -/
def crT_Ag (D : Finset (Fin 4 → ℤ)) (φ : norm_Site 4 M → ℝ) (φ' : norm_Site 4 M' → ℝ) : Prop := ∀ x ∈ D, φ (crT_p M x) = φ' (crT_p M' x)
def crT_R (D : Finset (Fin 4 → ℤ)) (F : (norm_Site 4 M → ℝ) → ℂ) (F' : (norm_Site 4 M' → ℝ) → ℂ) : Prop :=
  ∀ φ φ', crT_Ag D φ φ' → F φ = F' φ'
/-- `D` is embedded in the torus. -/
abbrev crT_J (M : ℕ) (D : Finset (Fin 4 → ℤ)) : Prop := Set.InjOn (crT_p M) (D : Set (Fin 4 → ℤ))

theorem crT_R.mono {D D' : Finset (Fin 4 → ℤ)} {F : (norm_Site 4 M → ℝ) → ℂ} {F' : (norm_Site 4 M' → ℝ) → ℂ} (h : crT_R D F F') (hD : D ⊆ D') :
    crT_R D' F F' := fun φ φ' e => h φ φ' fun x hx => e x (hD hx)

/-- The extension by zero of a function on `D`. -/
noncomputable def crT_e (M : ℕ) (D : Finset (Fin 4 → ℤ)) (u : D → ℝ) : norm_Site 4 M → ℝ := fun y => ∑ x : D, if crT_p M x = y then u x else 0
theorem crT_e_p {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) (u : D → ℝ) (x : D) : crT_e M D u (crT_p M x) = u x := by
  unfold crT_e
  rw [sum_eq_single x (fun y _ h => ite_eq_right fun e => h (Subtype.ext (i y.2 x.2 e))) (by simp), ite_eq_left rfl]
theorem crT_e_smooth {n : WithTop ℕ∞} (D : Finset (Fin 4 → ℤ)) [NeZero M] : ContDiff ℝ n (crT_e M D) := by
  refine contDiff_pi.2 fun y => ContDiff.sum fun x _ => ?_
  split_ifs
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) x).contDiff
  · exact contDiff_const
/-- The restriction. -/
noncomputable def crT_r (M : ℕ) (D : Finset (Fin 4 → ℤ)) : (norm_Site 4 M → ℝ) →L[ℝ] (D → ℝ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (crT_p M x)
theorem crT_r_apply (D : Finset (Fin 4 → ℤ)) (φ : norm_Site 4 M → ℝ) (x : D) : crT_r M D φ x = φ (crT_p M x) := rfl
theorem crT_r_e {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) (u : D → ℝ) : crT_r M D (crT_e M D u) = u := funext fun x => crT_e_p i u x
theorem crT_Ag_iff {D : Finset (Fin 4 → ℤ)} {φ : norm_Site 4 M → ℝ} {φ' : norm_Site 4 M' → ℝ} : crT_Ag D φ φ' ↔ crT_r M D φ = crT_r M' D φ' :=
  ⟨fun h => funext fun x => h x x.2, fun h x hx => congrFun h ⟨x, hx⟩⟩

theorem crT_fac {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) (i' : crT_J M' D) {F : (norm_Site 4 M → ℝ) → ℂ} {F' : (norm_Site 4 M' → ℝ) → ℂ}
    (h : crT_R D F F') : (∀ φ, F φ = F (crT_e M D (crT_r M D φ))) ∧ ∀ φ', F' φ' = F (crT_e M D (crT_r M' D φ')) := by
  have h2 : ∀ φ', F' φ' = F (crT_e M D (crT_r M' D φ')) := fun φ' => (h _ _ (crT_Ag_iff.2 (crT_r_e i _))).symm
  refine ⟨fun φ => ?_, h2⟩
  rw [h φ (crT_e M' D (crT_r M D φ)) (crT_Ag_iff.2 (crT_r_e i' _).symm), h2, crT_r_e i']

/-- The chain rule at one point. -/
theorem crT_chain [NeZero M] {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) {F : (norm_Site 4 M → ℝ) → ℂ} {f : (D → ℝ) → ℂ} (h : ∀ φ, F φ = f (crT_r M D φ))
    (n : ℕ) {φ : norm_Site 4 M → ℝ} (hF : ContDiffAt ℝ n F φ) (v : Fin n → norm_Site 4 M → ℝ) :
    iteratedFDeriv ℝ n F φ v = iteratedFDeriv ℝ n f (crT_r M D φ) fun k => crT_r M D (v k) := by
  have hf : ContDiffAt ℝ n f (crT_r M D φ) := by
    let a : (D → ℝ) → norm_Site 4 M → ℝ := fun u => crT_e M D u + (φ - crT_e M D (crT_r M D φ))
    have ha : a (crT_r M D φ) = φ := by simp [a]
    have e : f = F ∘ a := by
      funext u
      simp only [Function.comp, a, h, map_add, map_sub, crT_r_e i, sub_self, add_zero]
    rw [e]
    refine ContDiffAt.comp _ (by rw [ha]; exact hF) ?_
    exact ((crT_e_smooth D).add contDiff_const).contDiffAt
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨t, hts, ht, hx⟩ := mem_nhds_iff.1 (by simpa using hs)
  have ht' : IsOpen (crT_r M D ⁻¹' t) := ht.preimage (crT_r M D).continuous
  have := (crT_r M D).iteratedFDerivWithin_comp_right (hfs.mono hts) ht.uniqueDiffOn ht'.uniqueDiffOn (x := φ) hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n ht' hx, iteratedFDerivWithin_of_isOpen n ht hx] at this
  have e : F = f ∘ crT_r M D := funext h
  rw [e, this]; rfl
/-- **Derivatives agree.** -/
theorem crT_der [NeZero M] [NeZero M'] {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) (i' : crT_J M' D) {F : (norm_Site 4 M → ℝ) → ℂ}
    {F' : (norm_Site 4 M' → ℝ) → ℂ} (h : crT_R D F F') (n : ℕ) {φ : norm_Site 4 M → ℝ} {φ' : norm_Site 4 M' → ℝ} (hφ : crT_Ag D φ φ')
    (hF : ContDiffAt ℝ n F φ) (hF' : ContDiffAt ℝ n F' φ') {v : Fin n → norm_Site 4 M → ℝ} {v' : Fin n → norm_Site 4 M' → ℝ}
    (hv : ∀ k, crT_Ag D (v k) (v' k)) : iteratedFDeriv ℝ n F φ v = iteratedFDeriv ℝ n F' φ' v' := by
  obtain ⟨h1, h2⟩ := crT_fac i i' h
  rw [crT_chain i (f := fun u => F (crT_e M D u)) h1 n hF, crT_chain i' (f := fun u => F (crT_e M D u)) h2 n hF', crT_Ag_iff.1 hφ]
  congr 1; funext k; exact crT_Ag_iff.1 (hv k)
/-- A derivative in a direction outside the window is zero. -/
theorem crT_der_zero [NeZero M] {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) {F : (norm_Site 4 M → ℝ) → ℂ}
    (h : ∀ φ, F φ = F (crT_e M D (crT_r M D φ))) (n : ℕ) {φ : norm_Site 4 M → ℝ} (hF : ContDiffAt ℝ n F φ) {v : Fin n → norm_Site 4 M → ℝ} (k : Fin n)
    (hv : ∀ x ∈ D, v k (crT_p M x) = 0) : iteratedFDeriv ℝ n F φ v = 0 := by
  rw [crT_chain i (f := fun u => F (crT_e M D u)) h n hF]
  exact ContinuousMultilinearMap.map_coord_zero _ k (funext fun x => hv x x.2)
theorem crT_single {D : Finset (Fin 4 → ℤ)} (i : crT_J M D) (i' : crT_J M' D) {x : Fin 4 → ℤ} (hx : x ∈ D) :
    crT_Ag D (Pi.single (crT_p M x) 1 : norm_Site 4 M → ℝ) (Pi.single (crT_p M' x) 1) := fun y hy => by
  by_cases h : y = x
  · subst h; simp
  · rw [Pi.single_eq_of_ne fun e => h (i hy hx e), Pi.single_eq_of_ne fun e => h (i' hy hx e)]
end

section st
variable {L N N' : ℕ} [NeZero L] {D : Finset (Fin 4 → ℤ)}
/-- A sum over tuples of sites of terms that vanish off the window. -/
theorem crT_sum_tuple {M : ℕ} [NeZero M] (i : crT_J M D) (n : ℕ) (f : (Fin n → norm_Site 4 M) → ℂ)
    (h : ∀ y k, (∀ x ∈ D, crT_p M x ≠ y k) → f y = 0) : ∑ y, f y = ∑ y : Fin n → D, f fun k => crT_p M (y k) := by
  symm
  refine Fintype.sum_of_injective (fun (y : Fin n → D) k => crT_p M (y k)) (fun y y' e => funext fun k => Subtype.ext (i (y k).2 (y' k).2 (congrFun e k)))
    _ _ (fun y hy => ?_) fun _ => rfl
  by_contra hc
  refine hy ?_
  have : ∀ k, ∃ x ∈ D, crT_p M x = y k := fun k => by
    by_contra hn; push Not at hn; exact hc (h y k hn)
  choose g hg hg' using this
  exact ⟨fun k => ⟨g k, hg k⟩, funext hg'⟩
theorem crT_pr (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R D F F') (n : ℕ)
    (hF : ContDiffAt ℝ n F 0) (hF' : ContDiffAt ℝ n F' 0) {f : (Fin n → norm_Site 4 (L ^ N)) → ℝ} {f' : (Fin n → norm_Site 4 (L ^ N')) → ℝ}
    (hf : ∀ y : Fin n → Fin 4 → ℤ, (∀ k, y k ∈ D) → f (fun k => crT_p _ (y k)) = f' fun k => crT_p _ (y k)) : st_pr n F f = st_pr n F' f' := by
  obtain ⟨h1, h2⟩ := crT_fac i i' h
  have h2' := (crT_fac i' i (F := F') (F' := F) fun φ φ' e => (h φ' φ fun x hx => (e x hx).symm).symm).1
  unfold st_pr
  congr 1
  rw [crT_sum_tuple i n _ fun y k hy => ?_, crT_sum_tuple i' n _ fun y k hy => ?_]
  · refine sum_congr rfl fun y _ => ?_
    rw [hf (fun k => y k) fun k => (y k).2, crT_der i i' h n (fun _ _ => rfl) hF hF' fun k => crT_single i i' (y k).2]
  · rw [crT_der_zero i' h2' n hF' k fun x hx => Pi.single_eq_of_ne (hy x hx) _, mul_zero]
  · rw [crT_der_zero i h1 n hF k fun x hx => Pi.single_eq_of_ne (hy x hx) _, mul_zero]

/-- The covariances agree on `D × D`. -/
def crT_Cg (D : Finset (Fin 4 → ℤ)) (C : st_Cov L N) (C' : st_Cov L N') : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, C (crT_p _ x) (crT_p _ y) = C' (crT_p _ x) (crT_p _ y)

theorem crT_Dl (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') {F : st_Fn L N} {F' : st_Fn L N'}
    (h : crT_R D F F') (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') : crT_R D (mom_Dl C F) (mom_Dl C' F') := by
  intro φ φ' e
  obtain ⟨h1, h2⟩ := crT_fac i i' h
  have h2' := (crT_fac i' i (F := F') (F' := F) fun φ φ' e => (h φ' φ fun x hx => (e x hx).symm).symm).1
  have q : ∀ {N : ℕ} {G : st_Fn L N}, ContDiff ℝ ∞ G → ∀ ψ, ContDiffAt ℝ (2 : ℕ) G ψ := fun hG ψ => (contDiff_infty.1 hG 2).contDiffAt
  have key : ∀ {N : ℕ} (C : st_Cov L N) (G : st_Fn L N) ψ, mom_Dl C G ψ = ∑ y : Fin 2 → norm_Site 4 (L ^ N),
      C (y 0) (y 1) • iteratedFDeriv ℝ 2 G ψ fun k => Pi.single (y k) 1 := fun {N} C G ψ => by
    rw [← (finTwoArrowEquiv (norm_Site 4 (L ^ N))).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have : (![Pi.single x 1, Pi.single y 1] : Fin 2 → st_Fld L N) = fun k => Pi.single ((finTwoArrowEquiv (norm_Site 4 (L ^ N))).symm (x, y) k) 1 := by
      funext k; fin_cases k <;> rfl
    rw [this]; rfl
  rw [key, key, crT_sum_tuple i 2 _ fun y k hy => ?_, crT_sum_tuple i' 2 _ fun y k hy => ?_]
  · refine sum_congr rfl fun y _ => ?_
    rw [hC _ (y 0).2 _ (y 1).2, crT_der i i' h 2 e (q hF _) (q hF' _) fun k => crT_single i i' (y k).2]
  · rw [crT_der_zero i' h2' 2 (q hF' _) k fun x hx => Pi.single_eq_of_ne (hy x hx) _, smul_zero]
  · rw [crT_der_zero i h1 2 (q hF _) k fun x hx => Pi.single_eq_of_ne (hy x hx) _, smul_zero]
theorem crT_heat (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') (pC : C.PosSemidef)
    (pC' : C'.PosSemidef) (c : ℝ) {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R D F F') (hF : mom_pol 20 F) (hF' : mom_pol 20 F') :
    crT_R D (st_heat c C F) (st_heat c C' F') := by
  have k : ∀ m, crT_R D ((mom_Dl C)^[m] F) ((mom_Dl C')^[m] F') := fun m => by
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact crT_Dl i i' hC ih (mom_Dl_iter_pol pC hF m).1 (mom_Dl_iter_pol pC' hF' m).1
  intro φ φ' e
  unfold st_heat mom_eDl
  exact sum_congr rfl fun m _ => by rw [k m φ φ' e]

/-- **The Gaussian integral of a function in the window.** -/
theorem crT_int (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') (pC : C.PosSemidef)
    (pC' : C'.PosSemidef) {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R D F F') (hF : Continuous F) :
    ∫ ζ, F (WithLp.ofLp ζ) ∂(st_P C) = ∫ ζ, F' (WithLp.ofLp ζ) ∂(st_P C') := by
  obtain ⟨h1, h2⟩ := crT_fac i i' h
  let A : ∀ N, Matrix D (norm_Site 4 (L ^ N)) ℝ := fun N => Matrix.of fun x y => if crT_p (L ^ N) x = y then 1 else 0
  have eA : ∀ N (ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ N))), WithLp.ofLp (mom_L (A N) ζ) = crT_r (L ^ N) D (WithLp.ofLp ζ) := fun N ζ => by
    funext x; rw [mom_L_apply]; simp [A, crT_r_apply]
  have eS : A N * C * (A N).transpose = A N' * C' * (A N').transpose := by
    have : ∀ N (C : st_Cov L N) x y, (A N * C * (A N).transpose) x y = C (crT_p _ x) (crT_p _ y) := fun N C x y => by
      simp [Matrix.mul_apply, A]
    ext x y; rw [this, this, hC x x.2 y y.2]
  have hf : Continuous fun u : EuclideanSpace ℝ D => F (crT_e _ D (WithLp.ofLp u)) :=
    hF.comp ((crT_e_smooth (n := 0) D).continuous.comp (PiLp.continuous_ofLp 2 _))
  have e1 : ∫ ζ, F (WithLp.ofLp ζ) ∂(st_P C) = ∫ u, F (crT_e _ D (WithLp.ofLp u)) ∂((st_P C).map (mom_L (A N))) := by
    rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => by dsimp only; rw [eA, ← h1])
  have e2 : ∫ ζ, F' (WithLp.ofLp ζ) ∂(st_P C') = ∫ u, F (crT_e _ D (WithLp.ofLp u)) ∂((st_P C').map (mom_L (A N'))) := by
    rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => by dsimp only; rw [eA, ← h2])
  rw [e1, e2, mom_gauss_map pC, mom_gauss_map pC', eS]
theorem crT_E (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') (pC : C.PosSemidef)
    (pC' : C'.PosSemidef) {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R D F F') (hF : Continuous F) : crT_R D (st_E C F) (st_E C' F') := fun φ φ' e =>
  crT_int i i' hC pC pC' (F := fun ζ => F (φ + ζ)) (F' := fun ζ => F' (φ' + ζ))
    (fun ζ ζ' e' => h _ _ fun x hx => by simp [e x hx, e' x hx]) (hF.comp (continuous_const.add continuous_id))

/-! ### Algebra of the relation -/
section alg
variable {M M' : ℕ} {F G : (norm_Site 4 M → ℝ) → ℂ} {F' G' : (norm_Site 4 M' → ℝ) → ℂ}
theorem crT_R.add (h : crT_R D F F') (h' : crT_R D G G') : crT_R D (F + G) (F' + G') := fun φ φ' e => by simp [h φ φ' e, h' φ φ' e]
theorem crT_R.sub (h : crT_R D F F') (h' : crT_R D G G') : crT_R D (F - G) (F' - G') := fun φ φ' e => by simp [h φ φ' e, h' φ φ' e]
theorem crT_R.mul (h : crT_R D F F') (h' : crT_R D G G') : crT_R D (F * G) (F' * G') := fun φ φ' e => by simp [h φ φ' e, h' φ φ' e]
theorem crT_R.smul (a : ℂ) (h : crT_R D F F') : crT_R D (a • F) (a • F') := fun φ φ' e => by simp [h φ φ' e]
theorem crT_R.neg (h : crT_R D F F') : crT_R D (-F) (-F') := fun φ φ' e => by simp [h φ φ' e]
theorem crT_R.sum {ι : Type*} (s : Finset ι) {F : ι → (norm_Site 4 M → ℝ) → ℂ} {F' : ι → (norm_Site 4 M' → ℝ) → ℂ} (h : ∀ i ∈ s, crT_R D (F i) (F' i)) :
    crT_R D (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := fun φ φ' e => by
  rw [Finset.sum_apply, Finset.sum_apply]; exact sum_congr rfl fun i hi => h i hi φ φ' e
theorem crT_R.prod {ι : Type*} (s : Finset ι) {F : ι → (norm_Site 4 M → ℝ) → ℂ} {F' : ι → (norm_Site 4 M' → ℝ) → ℂ} (h : ∀ i ∈ s, crT_R D (F i) (F' i)) :
    crT_R D (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := fun φ φ' e => by
  rw [Finset.prod_apply, Finset.prod_apply]; exact prod_congr rfl fun i hi => h i hi φ φ' e
theorem crT_R.zero : crT_R D (0 : (norm_Site 4 M → ℝ) → ℂ) (0 : (norm_Site 4 M' → ℝ) → ℂ) := fun _ _ _ => rfl
theorem crT_R.cexp (h : crT_R D F F') : crT_R D (fun φ => Complex.exp (F φ)) (fun φ => Complex.exp (F' φ)) := fun φ φ' e => by simp [h φ φ' e]
end alg
theorem crT_Cv (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') (pC : C.PosSemidef)
    (pC' : C'.PosSemidef) {F G : st_Fn L N} {F' G' : st_Fn L N'} (h : crT_R D F F') (h' : crT_R D G G') (hF : Continuous F) (hG : Continuous G) :
    crT_R D (st_Cv C F G) (st_Cv C' F' G') :=
  (crT_E i i' hC pC pC' (h.mul h') (hF.mul hG)).sub ((crT_E i i' hC pC pC' h hF).mul (crT_E i i' hC pC pC' h' hG))
theorem crT_FC (i : crT_J (L ^ N) D) (i' : crT_J (L ^ N') D) {C : st_Cov L N} {C' : st_Cov L N'} (hC : crT_Cg D C C') (pC : C.PosSemidef)
    (pC' : C'.PosSemidef) {F G : st_Fn L N} {F' G' : st_Fn L N'} (h : crT_R D F F') (h' : crT_R D G G') (hF : mom_pol 5 F) (hG : mom_pol 5 G)
    (hF' : mom_pol 5 F') (hG' : mom_pol 5 G') : crT_R D (st_FC C F G) (st_FC C' F' G') := by
  have p20 : ∀ {N : ℕ} {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by norm_num) h
  have q : ∀ {N : ℕ} {C : st_Cov L N} {F G : st_Fn L N}, mom_pol 5 F → mom_pol 5 G → mom_pol 20 (st_heat (-(1 / 2)) C F * st_heat (-(1 / 2)) C G) :=
    fun hF hG => stA_mul (a := 4) (b := 4) (by norm_num) (stA_heat_deg _ _ (by norm_num) hF) (stA_heat_deg _ _ (by norm_num) hG)
  exact (crT_heat i i' hC pC pC' _ ((crT_heat i i' hC pC pC' _ h (p20 hF) (p20 hF')).mul (crT_heat i i' hC pC pC' _ h' (p20 hG) (p20 hG')))
    (q hF hG) (q hF' hG')).sub (h.mul h')
end st
end Rg
