module

public import DSTriviality.CurvWave

/-!
# The vectors of all test functions

Existence (`exists_isV`), linearity, and covariance under the isometries (`wS_cov`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix ContDiff SchwartzMap Manifold

namespace DSTriviality.Mink

open FlatTriviality

variable {N : ℝ} {S : Space}

lemma isV_congr {f f' : (Fin 5 → ℝ) → ℝ} {v : OneP} (h : IsV N S f v) (e : ∀ X, Pt S X → f X = f' X) : IsV N S f' v := fun Z hZ => by
  rw [h Z hZ]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt S] with X hX
  rw [e X hX]

lemma isV_add {f f' : (Fin 5 → ℝ) → ℝ} (hf : f ∈ TestFn) (hf' : f' ∈ TestFn) {v v' : OneP} (h : IsV N S f v) (h' : IsV N S f' v') : IsV N S (f + f') (v + v') := fun Z hZ => by
  rw [inner_add_right, h Z hZ, h' Z hZ, ← integral_add (wrr_int hf hZ) (wrr_int hf' hZ)]
  exact integral_congr_ae (ae_of_all _ fun X => by simp only [Pi.add_apply]; push_cast; ring)

lemma isV_smul {f : (Fin 5 → ℝ) → ℝ} {v : OneP} (c : ℝ) (h : IsV N S f v) : IsV N S (c • f) (c • v) := fun Z hZ => by
  have e : c • v = (c : ℂ) • v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul c v, Lp.coeFn_smul (c : ℂ) v] with p a b
    rw [a, b, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [e, inner_smul_right, h Z hZ, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun X => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring)

lemma isV_zero : IsV N S 0 0 := fun Z hZ => by simp

lemma isV_sum {ι : Type*} (F : Finset ι) {f : ι → (Fin 5 → ℝ) → ℝ} {v : ι → OneP} (t : ∀ i ∈ F, f i ∈ TestFn) (h : ∀ i ∈ F, IsV N S (f i) (v i)) : IsV N S (∑ i ∈ F, f i) (∑ i ∈ F, v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isV_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isV_add (t a (mem_insert_self _ _)) (Submodule.sum_mem _ fun i hi => t i (mem_insert_of_mem hi)) (h a (mem_insert_self _ _)) (ih (fun i hi => t i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi))

/-- The kernel is invariant. -/
lemma wrr_inv {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom S Λ) (Z X) : wrr N S (mv Λ Z) (Λ *ᵥ X) = wrr N S Z X := by
  unfold wrr; rw [← mv_cx, mv_cj, iso_formC l]

lemma mulVec_emb {Λ M : Matrix (Fin 5) (Fin 5) ℝ} (h : M * Λ = 1) : MeasurableEmbedding fun X : Fin 5 → ℝ => Λ *ᵥ X := by
  refine Continuous.measurableEmbedding (by fun_prop) fun X Y e => ?_
  have := congrArg (fun V => M *ᵥ V) e
  simpa [Matrix.mulVec_mulVec, h] using this

/-- Isometries act on the vectors. -/
lemma isV_move (hN : 0 < N) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom S Λ) {f : (Fin 5 → ℝ) → ℝ} {v : OneP} (h : IsV N S (fun X => f (Λ *ᵥ X)) v) : IsV N S f (US N S Λ v) := fun Z hZ => by
  obtain ⟨M, m, a, b⟩ := isom_inv l
  have e : Z = mv Λ (mv M Z) := by rw [← mv_mul, a, mv_one]
  rw [← (vol_inv l).integral_comp (mulVec_emb b)]
  conv_lhs => rw [e]
  rw [← US_kc hN l (iso_tube m hZ), US_iso hN l, h _ (iso_tube m hZ)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  conv_rhs => rw [e, wrr_inv l]

lemma test_comp (Λ : Matrix (Fin 5) (Fin 5) ℝ) {M : Matrix (Fin 5) (Fin 5) ℝ} (a : Λ * M = 1) (b : M * Λ = 1) {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) :
    (fun X => f (Λ *ᵥ X)) ∈ TestFn ∧ ∀ X, X ∈ tsupport (fun X => f (Λ *ᵥ X)) → Λ *ᵥ X ∈ tsupport f := by
  have c : Continuous fun X : Fin 5 → ℝ => Λ *ᵥ X := by fun_prop
  have c' : Continuous fun X : Fin 5 → ℝ => M *ᵥ X := by fun_prop
  let e : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ) := ⟨⟨fun X => Λ *ᵥ X, fun X => M *ᵥ X, fun X => by simp [Matrix.mulVec_mulVec, b], fun X => by simp [Matrix.mulVec_mulVec, a]⟩, c, c'⟩
  refine ⟨⟨h.1.comp ((Matrix.toLin' Λ).toContinuousLinearMap.contDiff), h.2.comp_homeomorph e⟩, fun X hX => ?_⟩
  exact closure_minimal (t := (fun X => Λ *ᵥ X) ⁻¹' tsupport f) (fun Y hY => subset_tsupport f hY) ((isClosed_tsupport f).preimage c) hX

/-- **Decomposition** into finitely many test functions that isometries move into the chart. -/
theorem split {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : ∃ (F : Finset {Λ // Isom S Λ}) (g : {Λ // Isom S Λ} → (Fin 5 → ℝ) → ℝ),
    (∀ i, g i ∈ TestFn ∧ tsupport (g i) ⊆ tsupport f ∧ InCh S fun X => g i (i.1 *ᵥ X)) ∧ ∀ X, Pt S X → f X = (∑ i ∈ F, g i) X := by
  choose M m a b using fun Λ : {Λ // Isom S Λ} => isom_inv Λ.2
  have cs : IsClosed (tsupport f ∩ {X | Pt S X}) := (isClosed_tsupport f).inter (isClosed_eq (form_cont S) continuous_const)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin 5 → ℝ) cs (fun Λ : {Λ // Isom S Λ} => {X | rlc S (M Λ *ᵥ X) ≠ 0})
    (fun Λ => isOpen_ne_fun ((rlc_cont S).comp (by fun_prop)) continuous_const) fun X hX => by
      obtain ⟨Λ, l, hu⟩ := exists_chart hX.2
      obtain ⟨Λ', l', a', b'⟩ := isom_inv l
      refine Set.mem_iUnion.2 ⟨⟨Λ', l'⟩, ?_⟩
      have : M ⟨Λ', l'⟩ = Λ := by
        calc M ⟨Λ', l'⟩ = (Λ * Λ') * M ⟨Λ', l'⟩ := by rw [a', Matrix.one_mul]
          _ = Λ := by rw [Matrix.mul_assoc, a ⟨Λ', l'⟩, Matrix.mul_one]
      change rlc S (M ⟨Λ', l'⟩ *ᵥ X) ≠ 0
      rw [this]; exact hu
  have fin := ρ.locallyFinite.finite_nonempty_inter_compact h.2.isCompact
  have tg : ∀ i, (fun X => f X * ρ i X) ∈ TestFn := fun i => ⟨h.1.mul (ρ i).contMDiff.contDiff, h.2.mul_right⟩
  refine ⟨fin.toFinset, fun i X => f X * ρ i X, fun i => ⟨tg i, tsupport_mul_subset_left, ?_⟩, fun X hX => ?_⟩
  · obtain ⟨t1, t2⟩ := test_comp i.1 (a i) (b i) (tg i)
    refine ⟨t1, fun X hX => ?_⟩
    have := hρ i (tsupport_mul_subset_right (t2 X hX))
    change rlc S (M i *ᵥ (i.1 *ᵥ X)) ≠ 0 at this
    rwa [Matrix.mulVec_mulVec, b, Matrix.one_mulVec] at this
  · rw [Finset.sum_apply]
    by_cases k : X ∈ tsupport f
    · have one := ρ.sum_eq_one (x := X) ⟨k, hX⟩
      rw [finsum_eq_sum_of_support_subset (s := fin.toFinset) _ (fun i hi => ?_)] at one
      · rw [← Finset.mul_sum, one, mul_one]
      · exact fin.mem_toFinset.2 ⟨X, hi, k⟩
    · have : f X = 0 := by by_contra q; exact k (subset_tsupport _ q)
      simp [this]

theorem exists_isV (hN : 0 < N) {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : ∃ v, IsV N S f v := by
  obtain ⟨F, g, hg, e⟩ := split (S := S) h
  have k : ∀ i : {Λ // Isom S Λ}, ∃ v, IsV N S (g i) v := fun i => by
    obtain ⟨s, -, hs⟩ := hch_schwartz (hg i).2.2
    exact ⟨_, isV_move hN i.2 fun Z hZ => wS_chart hN (hg i).2.2 hs hZ⟩
  choose v hv using k
  exact ⟨_, isV_congr (isV_sum F (fun i _ => (hg i).1) fun i _ => hv i) fun X hX => (e X hX).symm⟩

/-- **The vector of a test function**, `φ(f)Ω`. -/
noncomputable def wS (N : ℝ) (S : Space) (f : TestFn) : OneP := open Classical in if h : 0 < N then Classical.choose (exists_isV (S := S) h f.2) else 0

theorem wS_ip (hN : 0 < N) (f : TestFn) : IsV N S f.1 (wS N S f) := by
  unfold wS; rw [dite_eq_left hN]; exact Classical.choose_spec (exists_isV (S := S) hN f.2)

lemma wS_eq (hN : 0 < N) {f : TestFn} {v : OneP} (h : IsV N S f.1 v) : wS N S f = v := isV_unique hN (wS_ip hN f) h

lemma wS_add (hN : 0 < N) (f g : TestFn) : wS N S (f + g) = wS N S f + wS N S g := wS_eq hN (isV_add f.2 g.2 (wS_ip hN f) (wS_ip hN g))

lemma wS_smul (hN : 0 < N) (c : ℝ) (f : TestFn) : wS N S (c • f) = c • wS N S f := wS_eq hN (isV_smul c (wS_ip hN f))

lemma wS_zero (hN : 0 < N) : wS N S 0 = 0 := wS_eq hN isV_zero

/-- **Covariance.** -/
theorem wS_cov (hN : 0 < N) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom S Λ) {f f' : TestFn} (h : ∀ X, Pt S X → f'.1 (Λ *ᵥ X) = f.1 X) : US N S Λ (wS N S f) = wS N S f' :=
  (wS_eq hN (isV_move hN l (isV_congr (wS_ip hN f) fun X hX => (h X hX).symm))).symm

/-- Every test function can be moved. -/
lemma exists_move {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom S Λ) (f : TestFn) : ∃ f' : TestFn, ∀ X, f'.1 (Λ *ᵥ X) = f.1 X := by
  obtain ⟨M, m, a, b⟩ := isom_inv l
  exact ⟨⟨_, (test_comp M b a f.2).1⟩, fun X => by simp [Matrix.mulVec_mulVec, b]⟩

end DSTriviality.Mink
