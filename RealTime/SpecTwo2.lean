import RealTime.SpecTwo

/-!
# The free field of `greenHalf` over the orthogonal sum

`Sum`: the data of an isometry `J` of the orthogonal sum onto a given one-particle space of `greenHalf` that maps `(k₁ Z, k₂ Z)/√2` to `k' Z`.  It maps all other vectors and operators
correspondingly (`J_w`, `J_q`, `J_U`), so the structures `Particle` and `FreeTheory` can be moved to the orthogonal sum (`part_sum`, `free_sum`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality

section
variable {K₁ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] {K₂ : Type} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  {k₁ : (Fin 5 → ℂ) → K₁} {v₁ : TestFn → K₁} {U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁} {q₁ : (halfE green1).T → K₁}
  {k₂ : (Fin 5 → ℂ) → K₂} {v₂ : TestFn → K₂} {U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂} {q₂ : (halfE green2).T → K₂}
  {k' : (Fin 5 → ℂ) → K'} {v' : TestFn → K'} {U' : Matrix (Fin 5) (Fin 5) ℝ → K' →L[ℂ] K'} {q' : (halfE greenHalf).T → K'}
  (P₁ : Particle .adS w1 1 (halfE green1) k₁ v₁ U₁ q₁) (P₂ : Particle .adS w2 2 (halfE green2) k₂ v₂ U₂ q₂) (P' : Particle .adS wHalf 1 (halfE greenHalf) k' v' U' q')
include P₁ P₂ P'

/-- **The orthogonal sum is isometric to every one-particle space of `greenHalf`.** -/
theorem pair_iso [CompleteSpace K₁] [CompleteSpace K₂] [CompleteSpace K'] : ∃ J : WithLp 2 (K₁ × K₂) ≃ₗᵢ[ℂ] K', ∀ Z, Tube .adS Z → J (s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)) = k' Z := by
  obtain ⟨J, hJ⟩ := exists_iso (a := fun Z : {Z // Tube .adS Z} => s2 • WithLp.toLp 2 (k₁ Z.1, k₂ Z.1)) (b := fun Z : {Z // Tube .adS Z} => k' Z.1) (pair_dense P₁ P₂)
    fun V Z => by rw [P'.k_inner _ _ V.2 Z.2, pair_k P₁ P₂ V.2 Z.2]
  have cl : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  have su : Function.Surjective J := fun x => by
    have : (Submodule.span ℂ (k' '' {Z | Tube .adS Z}) : Set K') ⊆ Set.range J := by
      have : Submodule.span ℂ (k' '' {Z | Tube .adS Z}) ≤ LinearMap.range J.toLinearMap := Submodule.span_le.2 (by
        rintro _ ⟨Z, hZ, rfl⟩; exact ⟨_, hJ ⟨Z, hZ⟩⟩)
      exact this
    exact cl.closure_subset_iff.2 this (P'.k_dense x)
  exact ⟨LinearIsometryEquiv.ofSurjective J su, fun Z hZ => hJ ⟨Z, hZ⟩⟩

variable {J : WithLp 2 (K₁ × K₂) ≃ₗᵢ[ℂ] K'} (hJ : ∀ Z, Tube .adS Z → J (s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)) = k' Z)
include hJ

lemma J_w (f : TestFn) : J (s2 • WithLp.toLp 2 (v₁ f, v₂ f)) = v' f := vec_ext P'.k_dense (by
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨i1, e1⟩ := P₁.w_inner f Z hZ
  obtain ⟨i2, e2⟩ := P₂.w_inner f Z hZ
  rw [(P'.w_inner f Z hZ).2, ← hJ Z hZ, J.inner_map_map, inner_smul_left, inner_smul_right, s2_conj, ← mul_assoc, s2_sq, pair_ip, e1, e2, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [wHalf]; ring)

lemma J_q {f : (Fin 4 → ℝ) → ℝ} (hf : (halfE greenHalf).pos f) : J (s2 • WithLp.toLp 2 (q₁ f, q₂ f)) = q' f := by
  have s : ∀ (x : WithLp 2 (K₁ × K₂)) (y : Fin 4 → ℝ), (f y : ℂ) * inner ℂ (J x) (k' ((halfE greenHalf).pt y)) = (f y : ℂ) * inner ℂ x (s2 • WithLp.toLp 2 (k₁ ((halfE greenHalf).pt y), k₂ ((halfE greenHalf).pt y))) := fun x y => by
    by_cases h : f y = 0
    · rw [h]; simp
    · rw [← hJ _ ((P'.q_inner f hf).1 y h), J.inner_map_map]
  have a : ∀ x, inner ℂ (J x) (J (s2 • WithLp.toLp 2 (q₁ f, q₂ f))) = inner ℂ (J x) (q' f) := fun x => by
    have x1 : inner ℂ (J (WithLp.toLp 2 (x.fst, 0))) (J (s2 • WithLp.toLp 2 (q₁ f, q₂ f))) = inner ℂ (J (WithLp.toLp 2 (x.fst, 0))) (q' f) := by
      rw [J.inner_map_map, inner_smul_right, pair_ip, inner_zero_left, add_zero, (P'.q_inner f hf).2, (P₁.q_inner f hf).2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      refine Eq.trans ?_ (s _ y).symm
      rw [inner_smul_right, pair_ip, inner_zero_left, add_zero]
      change s2 * ((f y : ℂ) * _) = (f y : ℂ) * (s2 * _); ring_nf; rfl
    have x2 : inner ℂ (J (WithLp.toLp 2 (0, x.snd))) (J (s2 • WithLp.toLp 2 (q₁ f, q₂ f))) = inner ℂ (J (WithLp.toLp 2 (0, x.snd))) (q' f) := by
      rw [J.inner_map_map, inner_smul_right, pair_ip, inner_zero_left, zero_add, (P'.q_inner f hf).2, (P₂.q_inner f hf).2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      refine Eq.trans ?_ (s _ y).symm
      rw [inner_smul_right, pair_ip, inner_zero_left, zero_add]
      change s2 * ((f y : ℂ) * _) = (f y : ℂ) * (s2 * _); ring_nf; rfl
    have e : x = WithLp.toLp 2 (x.fst, 0) + WithLp.toLp 2 (0, x.snd) := by rw [pair_add, add_zero, zero_add]; rfl
    rw [e, map_add, inner_add_left, inner_add_left, x1, x2]
  refine ext_inner_left ℂ fun y => ?_
  have := a (J.symm y)
  rwa [J.apply_symm_apply] at this

lemma J_U {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .adS Λ) (x : WithLp 2 (K₁ × K₂)) : J (dsum (U₁ Λ) (U₂ Λ) x) = U' Λ (J x) := by
  have : J.toContinuousLinearEquiv.toContinuousLinearMap.comp (dsum (U₁ Λ) (U₂ Λ)) = (U' Λ).comp J.toContinuousLinearEquiv.toContinuousLinearMap := op_ext (pair_dense P₁ P₂) (by
    rintro _ ⟨⟨Z, hZ⟩, rfl⟩
    change J (dsum (U₁ Λ) (U₂ Λ) (s2 • WithLp.toLp 2 (k₁ Z, k₂ Z))) = U' Λ (J (s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)))
    obtain ⟨T, u1⟩ := P₁.U_k Λ Z l hZ
    rw [map_smul, dsum_ap, u1, (P₂.U_k Λ Z l hZ).2, hJ _ T, hJ _ hZ, (P'.U_k Λ Z l hZ).2])
  exact congrArg (fun A => A x) this

/-- **The one-particle space.** -/
theorem part_sum : ∃ q : (halfE greenHalf).T → WithLp 2 (K₁ × K₂), (∀ f, (halfE greenHalf).pos f → q f = s2 • WithLp.toLp 2 (q₁ f, q₂ f)) ∧ (∀ f, J (q f) = q' f) ∧
    Particle .adS wHalf 1 (halfE greenHalf) (fun Z => s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)) (fun f => s2 • WithLp.toLp 2 (v₁ f, v₂ f)) (fun Λ => dsum (U₁ Λ) (U₂ Λ)) q := by
  have jw := J_w P₁ P₂ P' hJ
  have ju := fun {Λ} (l : Isom .adS Λ) x => J_U P₁ P₂ P' hJ l x
  have jq : ∀ f, J (J.symm (q' f)) = q' f := fun f => J.apply_symm_apply _
  have dn : ∀ {s : Set (WithLp 2 (K₁ × K₂))} {t : Set K'}, t ⊆ J '' s → Dense (Submodule.span ℂ t : Set K') → Dense (Submodule.span ℂ s : Set (WithLp 2 (K₁ × K₂))) := fun {s t} st d => by
    have : (Submodule.span ℂ t : Set K') ⊆ J '' (Submodule.span ℂ s : Set (WithLp 2 (K₁ × K₂))) := by
      have : Submodule.span ℂ t ≤ (Submodule.span ℂ s).map J.toLinearEquiv.toLinearMap := Submodule.span_le.2 fun x hx => by
        obtain ⟨y, hy, rfl⟩ := st hx; exact ⟨y, Submodule.subset_span hy, rfl⟩
      exact this
    have d' := (d.mono this).preimage J.toHomeomorph.isOpenMap
    rwa [show (J.toHomeomorph : WithLp 2 (K₁ × K₂) → K') ⁻¹' (J '' (Submodule.span ℂ s : Set (WithLp 2 (K₁ × K₂)))) = Submodule.span ℂ s from Set.preimage_image_eq _ J.injective] at d'
  refine ⟨fun f => J.symm (q' f), fun f hf => J.injective ((jq f).trans (J_q P₁ P₂ P' hJ hf).symm), jq,
  { k_inner := fun V Z hV hZ => pair_k P₁ P₂ hV hZ
    k_dense := ?_
    w_inner := fun f Z hZ => ⟨(P'.w_inner f Z hZ).1, by rw [← (P'.w_inner f Z hZ).2, ← J.inner_map_map, jw, hJ Z hZ]⟩
    w_add := fun f g => J.injective (by rw [map_add, jw, jw, jw, P'.w_add])
    w_smul := fun c f => by rw [P₁.w_smul, P₂.w_smul, ← pair_smul, smul_comm]
    w_dense := dn (by rintro _ ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, jw f⟩) P'.w_dense
    w_apart := fun f g h => by rw [← P'.w_apart f g h, ← J.inner_map_map, jw, jw]
    U_unitary := fun Λ l φ ψ => by rw [← J.inner_map_map, ju l, ju l, P'.U_unitary _ l, J.inner_map_map]
    U_one := by ext1 x; rw [P₁.U_one, P₂.U_one]; rfl
    U_mul := fun Λ M l m => ⟨(P₁.U_mul Λ M l m).1, by ext1 x; rw [← (P₁.U_mul Λ M l m).2, ← (P₂.U_mul Λ M l m).2]; rfl⟩
    U_cont := fun ψ => by
      have := J.symm.continuous.comp (P'.U_cont (J ψ))
      refine this.congr fun Λ => ?_
      change J.symm (U' Λ.1 (J ψ)) = _
      rw [← ju Λ.2, J.symm_apply_apply]
    U_k := fun Λ Z l hZ => ⟨(P'.U_k Λ Z l hZ).1, by rw [map_smul, dsum_ap, (P₁.U_k Λ Z l hZ).2, (P₂.U_k Λ Z l hZ).2]⟩
    carried := P'.carried
    cov := fun Λ f f' l c => by rw [map_smul, dsum_ap, P₁.cov Λ f f' l c, P₂.cov Λ f f' l c]
    energy := fun _ => ⟨(P'.energy rfl).1, fun φ ψ n hn => by
      rw [← (P'.energy rfl).2 (J φ) (J ψ) n hn]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← ju ((P'.energy rfl).1 t), J.inner_map_map]⟩
    q_inner := fun f hf => ⟨(P'.q_inner f hf).1, fun x => by
      rw [← J.inner_map_map, jq, (P'.q_inner f hf).2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      by_cases h : (halfE greenHalf).val f y = 0
      · rw [h]; simp
      · rw [← hJ _ ((P'.q_inner f hf).1 y h), J.inner_map_map]⟩
    q_cov := fun f g hf hg => by rw [← J.inner_map_map, jq, jq, P'.q_cov f g hf hg]
    q_dense := dn (by rintro _ ⟨f, hf, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, jq f⟩) P'.q_dense }⟩
  have := pair_dense P₁ P₂
  rwa [show (Set.range fun Z : {Z // Tube .adS Z} => s2 • WithLp.toLp 2 (k₁ Z.1, k₂ Z.1)) = (fun Z => s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)) '' {Z | Tube .adS Z} by
    ext x; constructor
    · rintro ⟨Z, rfl⟩; exact ⟨Z.1, Z.2, rfl⟩
    · rintro ⟨Z, hZ, rfl⟩; exact ⟨⟨Z, hZ⟩, rfl⟩] at this

/-- **The free field over the orthogonal sum.** -/
theorem free_sum {q : (halfE greenHalf).T → WithLp 2 (K₁ × K₂)} (jq : ∀ f, J (q f) = q' f) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e' : K' → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H}
    {Φ : TestFn → H →L[ℂ] H} (T : FreeTheory .adS (halfE greenHalf) v' U' q' e' Γ Φ) :
    FreeTheory .adS (halfE greenHalf) (fun f => s2 • WithLp.toLp 2 (v₁ f, v₂ f)) (fun Λ => dsum (U₁ Λ) (U₂ Λ)) q (fun x => e' (J x)) Γ Φ := by
  have jw := J_w P₁ P₂ P' hJ
  have n : ∀ f, ‖s2 • WithLp.toLp 2 (v₁ f, v₂ f)‖ = ‖v' f‖ := fun f => by rw [← jw f, J.norm_map]
  have r : Set.range (fun x => e' (J x)) = Set.range e' := J.surjective.range_comp e'
  exact {
    e_inner := fun φ ψ => by rw [T.e_inner, J.inner_map_map]
    e_dense := by rw [r]; exact T.e_dense
    rec_inner := fun f g hf hg => by simp only [map_smul, jq]; exact T.rec_inner f g hf hg
    rec_dense := by simp only [map_smul, jq]; exact T.rec_dense
    Γ_e := fun Λ l ψ => by rw [J_U P₁ P₂ P' hJ l, T.Γ_e Λ l]
    Γ_unitary := T.Γ_unitary
    Γ_one := T.Γ_one
    Γ_mul := T.Γ_mul
    Γ_cont := T.Γ_cont
    vac_norm := by rw [map_zero]; exact T.vac_norm
    vac_inv := by rw [map_zero]; exact T.vac_inv
    vac_unique := by rw [map_zero]; exact T.vac_unique
    Φ_unitary := T.Φ_unitary
    Φ_zero := T.Φ_zero
    Φ_mul := fun f g => by rw [T.Φ_mul, ← jw f, ← jw g, J.inner_map_map]
    Φ_cont := T.Φ_cont
    Φ_e := fun f ψ => by
      have jiw : J (Complex.I • s2 • WithLp.toLp 2 (v₁ f, v₂ f)) = Complex.I • v' f := by rw [map_smul, jw]
      rw [T.Φ_e, n, map_add, jiw, ← J.inner_map_map (Complex.I • s2 • _) ψ, jiw]
    Φ_vac := fun f => by rw [map_zero, T.Φ_vac, n]
    Φ_cov := T.Φ_cov
    Φ_local := T.Φ_local
    Φ_cyclic := by rw [map_zero]; exact T.Φ_cyclic }
end

end RealTime.Spec
