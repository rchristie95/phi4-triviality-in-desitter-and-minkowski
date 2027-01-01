import RealTime.KmsDS
import DSTriviality.CurvSphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular

/-!
# KMS for one particle in the static patch, in every realisation

`ds_kms`: the KMS condition for the concrete vectors `wS`.  `Lift` is the isometry from an arbitrary one-particle space onto `L²(d³p/2|p|)`, and `particle_kms` is the KMS condition in every
realisation of `Particle` and for every observer.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix ContDiff Manifold

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

/-- A test function that is supported in the patch on de Sitter space agrees there with one that is supported in the patch everywhere. -/
lemma cut {f : TestFn} (hf : f ∈ patch 1) : ∃ f' : TestFn, (∀ X, Pt .dS X → f.1 X = f'.1 X) ∧ ∀ X ∈ tsupport f'.1, |X 0| < X 4 := by
  have cs : IsClosed (tsupport f.1 ∩ {X | Pt .dS X}) := (isClosed_tsupport f.1).inter (isClosed_eq (form_cont .dS) continuous_const)
  have o : IsOpen {X : Fin 5 → ℝ | |X 0| < X 4} := isOpen_lt (by fun_prop) (by fun_prop)
  have sub : tsupport f.1 ∩ {X | Pt .dS X} ⊆ {X : Fin 5 → ℝ | |X 0| < X 4} := fun X hX => by
    obtain ⟨Y, e, h⟩ := hf X hX.1 hX.2
    rw [Matrix.one_mulVec] at e
    rw [e]; exact h
  obtain ⟨V, oV, AV, VW⟩ := normal_exists_closure_subset cs o sub
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, Fin 5 → ℝ) cs (t := closure V) (AV.trans (interior_maximal subset_closure oV))
  have cχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨⟨fun X => f.1 X * χ X, f.2.1.mul cχ, f.2.2.mul_right⟩, fun X hX => ?_, fun X hX => ?_⟩
  · by_cases k : X ∈ tsupport f.1
    · have : χ X = 1 := (h1.self_of_nhdsSet) X ⟨k, hX⟩
      change _ = f.1 X * χ X
      rw [this, mul_one]
    · change _ = f.1 X * χ X
      rw [image_eq_zero_of_notMem_tsupport k, zero_mul]
  · refine VW (closure_minimal (fun Y hY => ?_) isClosed_closure hX)
    by_contra k
    exact hY (by simp [h0 Y k])

/-- **The KMS condition for the concrete vectors.** -/
theorem ds_kms {N : ℝ} (hN : 0 < N) {f g : TestFn} (hf : f ∈ patch 1) (hg : g ∈ patch 1) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (wS N .dS f) (US N .dS (boost s) (wS N .dS g))) (fun s => inner ℂ (US N .dS (boost s) (wS N .dS g)) (wS N .dS f)) := by
  have key : ∀ f : TestFn, f ∈ patch 1 → ∃ h : 𝓢(R4, ℝ), InC h ∧ wd N h 0 = wS N .dS f := fun f hf => by
    obtain ⟨f', e, s⟩ := cut hf
    have c : InCh .dS f'.1 := ⟨f'.2, fun X hX => by
      have := (abs_lt.1 (s X hX)).1
      change X 0 + X 4 ≠ 0
      linarith⟩
    obtain ⟨h, -, hh⟩ := hch_schwartz c
    have w := patch_chart s hh
    refine ⟨h, w, (wd_zero hN c hh w).trans ?_⟩
    exact wS_eq hN (isV_congr (wS_ip hN f) e) |>.symm ▸ rfl
  obtain ⟨h, w, e⟩ := key f hf
  obtain ⟨k, v, e'⟩ := key g hg
  refine (isKMS_of_vectors (boost_grp hN) (wd_orbit hN w) (wd_orbit hN v) Real.pi_pos).congr (fun s => ?_) fun s => ?_
  · rw [e, e']
  · rw [wd_top hN w v s, e, e']

/-! ### Every realisation -/

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}

/-- An isometry that takes one realisation to the concrete one. -/
structure Lift (J : K →L[ℂ] OneP) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) : Prop where
  iso : ∀ x y, inner ℂ (J x) (J y) = inner ℂ x y
  point : ∀ Z, Tube .dS Z → J (k Z) = kc NS .dS Z
  test : ∀ f, J (w f) = wS NS .dS f
  act : ∀ Λ, Isom .dS Λ → ∀ x, J (U Λ x) = US NS .dS Λ (J x)
  surj : Function.Surjective J

theorem exists_lift (P : Particle .dS wDS 0 sphereE k w U q) : ∃ J, Lift J k w U := by
  set e : (Tp .dS →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ fun Z : Tp .dS => k Z.1 with he
  set f : (Tp .dS →₀ ℂ) →ₗ[ℂ] OneP := Finsupp.linearCombination ℂ fun Z : Tp .dS => kc NS .dS Z.1 with hf
  have hN := NS_pos
  have ker : ∀ V Z : Tp .dS, inner ℂ (kc NS .dS V.1) (kc NS .dS Z.1) = inner ℂ (k V.1) (k Z.1) := fun V Z => by
    have a := pair_ker (σ := 0) hN (Or.inl rfl) V.2 Z.2
    rw [P.k_inner _ _ V.2 Z.2, wDS_eq, ← a]; simp
  have ef : ∀ c d, inner ℂ (f c) (f d) = inner ℂ (e c) (e d) := fun c d => by
    simp only [he, hf, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ker]
  have de : DenseRange e := by
    have := P.k_dense
    have r : (Set.range e) = (Submodule.span ℂ (k '' {Z | Tube .dS Z}) : Set K) := by
      rw [he, ← LinearMap.coe_range, Finsupp.range_linearCombination]
      congr 2
      ext x; simp
    rw [DenseRange, r]; exact this
  have nm : ∀ c, ‖f c‖ = ‖e c‖ := fun c => by
    have := ef c c
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
  set J := f.extendOfNorm e with hJ
  have Je : ∀ c, J (e c) = f c := fun c => LinearMap.extendOfNorm_eq de ⟨1, fun x => by rw [one_mul, nm]⟩ c
  have iso : ∀ x y, inner ℂ (J x) (J y) = inner ℂ x y := fun x y => by
    refine de.induction_on₂ (p := fun x y => inner ℂ (J x) (J y) = inner ℂ x y) ?_ (fun a b => ?_) x y
    · exact isClosed_eq ((J.continuous.comp continuous_fst).inner (J.continuous.comp continuous_snd)) (continuous_fst.inner continuous_snd)
    · rw [Je, Je, ef]
  have pt : ∀ Z, Tube .dS Z → J (k Z) = kc NS .dS Z := fun Z hZ => by
    have := Je (Finsupp.single ⟨Z, hZ⟩ 1)
    simpa [he, hf] using this
  have nJ : ∀ x, ‖J x‖ = ‖x‖ := fun x => by
    have := iso x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
  refine ⟨J, iso, pt, fun f => ?_, fun Λ l x => ?_, ?_⟩
  · symm
    refine wS_eq hN fun Z hZ => ?_
    rw [← pt Z hZ, iso, (P.w_inner f Z hZ).2]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [wrr, wDS_eq, ws, ofReal_zero, zero_mul, add_zero]; rfl
  · refine de.induction_on (p := fun x => J (U Λ x) = US NS .dS Λ (J x)) x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
    simp only [he, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [(P.U_k Λ Z.1 l Z.2).2, pt _ Z.2, pt _ (P.U_k Λ Z.1 l Z.2).1, US_kc hN l Z.2]
  · have c : IsClosed (Set.range J) := (AddMonoidHomClass.isometry_of_norm J nJ).isClosedEmbedding.isClosed_range
    have d : Dense (Set.range J) := (kc_rep (S := .dS) hN).dense.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, Je x⟩)
    exact Set.range_eq_univ.1 (by rw [← c.closure_eq, d.closure_eq])

lemma inv_isom {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : Isom .dS Λ⁻¹ ∧ Λ * Λ⁻¹ = 1 ∧ Λ⁻¹ * Λ = 1 := by
  obtain ⟨M, m, a, b⟩ := isom_inv l
  have : Λ⁻¹ = M := Matrix.inv_eq_left_inv b
  rw [this]; exact ⟨m, a, b⟩

lemma time_isom {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) : Isom .dS (time Λ s) := isom_mul (isom_mul l (boost_isom s)) (inv_isom l).1

lemma time_add {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s t : ℝ) : time Λ (s + t) = time Λ s * time Λ t := by
  have h := (inv_isom l).2.2
  unfold time
  rw [boost_add]
  calc Λ * (boost s * boost t) * Λ⁻¹ = Λ * boost s * 1 * boost t * Λ⁻¹ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]

lemma time_zero {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : time Λ 0 = 1 := by unfold time; rw [boost_zero, Matrix.mul_one, (inv_isom l).2.1]

omit [CompleteSpace K] in
/-- The time translations of an observer on the one-particle space. -/
lemma particle_grp (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : UGroup fun s => U (time Λ s) where
  iso s := P.U_unitary _ (time_isom l s)
  zero := by rw [time_zero l, P.U_one]
  add s t := by rw [(P.U_mul _ _ (time_isom l s) (time_isom l t)).2, time_add l]

/-- A test function in the patch of an observer is moved to the patch of the standard one. -/
lemma patch_pull {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f : TestFn} (hf : f ∈ patch Λ) : ∃ f' ∈ patch 1, Carried .dS Λ f' f := by
  obtain ⟨m, a, b⟩ := inv_isom l
  obtain ⟨t1, t2⟩ := test_comp Λ a b f.2
  refine ⟨⟨_, t1⟩, fun X hX hp => ?_, fun X _ => rfl⟩
  obtain ⟨Y, e, h⟩ := hf _ (t2 X hX) (isom_pt l hp)
  refine ⟨Y, ?_, h⟩
  have := congrArg (fun v => Λ⁻¹ *ᵥ v) e
  simpa [Matrix.mulVec_mulVec, b] using this

/-- **The KMS condition for one particle**, for every realisation and every observer. -/
theorem particle_kms (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (w f) (U (time Λ s) (w g))) (fun s => inner ℂ (U (time Λ s) (w g)) (w f)) := by
  obtain ⟨J, L⟩ := exists_lift P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  have m := (inv_isom l).1
  have ug : ∀ s, U (time Λ s) (w g) = U Λ (U (boost s) (w g')) := fun s => by
    rw [← P.cov Λ g' g l cg]
    have h := (P.U_mul _ _ (time_isom l s) l).2
    have h' := (P.U_mul _ _ l (boost_isom s)).2
    have e : time Λ s * Λ = Λ * boost s := by unfold time; rw [Matrix.mul_assoc, (inv_isom l).2.2, Matrix.mul_one]
    rw [e, ← h'] at h
    exact congrArg (fun A : K →L[ℂ] K => A (w g')) h
  have e1 : ∀ s, inner ℂ (w f) (U (time Λ s) (w g)) = inner ℂ (wS NS .dS f') (US NS .dS (boost s) (wS NS .dS g')) := fun s => by
    rw [ug, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test]
  refine (ds_kms NS_pos f1 g1).congr (fun s => (e1 s).symm) fun s => ?_
  rw [← inner_conj_symm, ← e1, inner_conj_symm]

end RealTime.Kms
