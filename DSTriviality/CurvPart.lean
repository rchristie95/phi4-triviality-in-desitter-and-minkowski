module

public import DSTriviality.CurvEuclid

/-!
# The one-particle spaces

`particle`: a surjection `J` of `L²(d³p/2|p|)` onto a Hilbert space `K` with `⟨Jφ, Jψ⟩ = ⟨φ, ψ⟩ + σ ⟨φ, U(-1)ψ⟩` gives the one-particle space of `FlatTriviality.Particle` with the two-point function
`(wight b + σ wight (-b))/N`.  Here `σ = 0` for the conformal field, and in anti-de Sitter space `σ = 1` and `σ = -1` for its parts with `Δ = 2` and `Δ = 1`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

/-- The two-point function. -/
noncomputable def ws (N σ : ℝ) (S : Space) (b : ℂ) : ℂ := (wight S b + σ * wight S (-b)) / N

lemma neg_isom : Isom .adS (-1) := isom_of (by simp) fun Z h => by
  have e : mv (-1) Z = fun i => -Z i := by funext i; fin_cases i <;> simp [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · have := h.1; simpa [formC] using this
  · have := h.2.1; simpa [form] using this
  · have := h.2.2; simpa using this

lemma mv_neg (Z : Fin 5 → ℂ) : mv (-1) Z = fun i => -Z i := by funext i; fin_cases i <;> simp [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply]

lemma neg_vec (X : Fin 5 → ℝ) : (-1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ X = -X := by rw [Matrix.neg_mulVec, Matrix.one_mulVec]

variable {N : ℝ}

/-- `U(-1)` is an involution. -/
lemma neg_sq (hN : 0 < N) (φ : OneP) : US N .adS (-1) (US N .adS (-1) φ) = φ := by
  have := congrArg (fun A : OneP →L[ℂ] OneP => A φ) (US_mul hN neg_isom neg_isom)
  simp only [neg_mul_neg, mul_one, US_one hN] at this
  exact this

lemma neg_symm (hN : 0 < N) (φ ψ : OneP) : inner ℂ (US N .adS (-1) φ) ψ = inner ℂ φ (US N .adS (-1) ψ) := by
  rw [← US_iso hN neg_isom φ, neg_sq hN]

lemma neg_comm' (hN : 0 < N) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .adS Λ) (φ : OneP) : US N .adS (-1) (US N .adS Λ φ) = US N .adS Λ (US N .adS (-1) φ) := by
  have := congrArg (fun A : OneP →L[ℂ] OneP => A φ) ((US_mul hN neg_isom l).trans (((by rw [neg_one_mul, mul_neg_one]) : US N .adS (-1 * Λ) = US N .adS (Λ * -1)).trans (US_mul hN l neg_isom).symm))
  exact this

lemma apart_iff {S : Space} {X Y : Fin 5 → ℝ} (hX : Pt S X) (hY : Pt S Y) : 0 < form S (X - Y) (X - Y) ↔ form S X Y < S.sgn := by
  have : form S (X - Y) (X - Y) = 2 * (S.sgn - form S X Y) := by
    unfold Pt at hX hY; simp only [form, Pi.sub_apply] at *; linear_combination hX + hY
  rw [this]; constructor <;> intro h <;> linarith

lemma form_neg_right (S : Space) (X Y : Fin 5 → ℝ) : form S X (-Y) = -form S X Y := by simp only [form, Pi.neg_apply]; ring

variable {S : Space} {σ : ℝ}

/-- The inner products of the transparent field and of its image under `-1`. -/
lemma pair_ker (hN : 0 < N) (hσ : σ = 0 ∨ S = .adS) {V Z : Fin 5 → ℂ} (hV : Tube S V) (hZ : Tube S Z) :
    inner ℂ (kc N S V) (kc N S Z) + σ * inner ℂ (kc N S V) (US N S (-1) (kc N S Z)) = ws N σ S (formC S Z (bar V)) := by
  rw [kc_ip hN hV hZ, ws]
  change wight S (formC S Z (bar V)) / N + _ = _
  rcases hσ with rfl | rfl
  · simp
  · rw [US_kc hN neg_isom hZ, kc_ip hN hV (iso_tube neg_isom hZ)]
    have : formC .adS (mv (-1) Z) (cj V) = -formC .adS Z (bar V) := by rw [mv_neg]; simp only [formC, cj, bar]; ring
    rw [this]; ring

lemma pair_w (hN : 0 < N) (hσ : σ = 0 ∨ S = .adS) (f : TestFn) {Z : Fin 5 → ℂ} (hZ : Tube S Z) :
    Integrable (fun X => (f.1 X : ℂ) * ws N σ S (formC S (real X) (bar Z))) (vol S) ∧
    inner ℂ (kc N S Z) (wS N S f) + σ * inner ℂ (kc N S Z) (US N S (-1) (wS N S f)) = ∫ X, (f.1 X : ℂ) * ws N σ S (formC S (real X) (bar Z)) ∂vol S := by
  have I := wrr_int (N := N) f.2 hZ
  rcases hσ with rfl | rfl
  · have e : ∀ X, (f.1 X : ℂ) * ws N 0 S (formC S (real X) (bar Z)) = (f.1 X : ℂ) * wrr N S Z X := fun X => by
      rw [ws, wrr, Complex.ofReal_zero, zero_mul, add_zero]; rfl
    simp only [e, Complex.ofReal_zero, zero_mul, add_zero]
    exact ⟨I, wS_ip hN f Z hZ⟩
  · have hZ' := iso_tube neg_isom hZ
    have I' := (wrr_int (N := N) f.2 hZ').const_mul (σ : ℂ)
    have e : ∀ X, (f.1 X : ℂ) * ws N σ .adS (formC .adS (real X) (bar Z)) = (f.1 X : ℂ) * wrr N .adS Z X + σ * ((f.1 X : ℂ) * wrr N .adS (mv (-1) Z) X) := fun X => by
      have : formC .adS (cx X) (cj (mv (-1) Z)) = -formC .adS (real X) (bar Z) := by rw [mv_neg]; simp only [formC, cj, bar, cx, real, map_neg]; ring
      rw [ws, wrr, wrr, this]
      change _ = _ * (wight .adS (formC .adS (real X) (bar Z)) / N) + _
      ring
    simp only [e]
    refine ⟨I.add I', ?_⟩
    rw [integral_add I I', integral_const_mul, ← wS_ip hN f Z hZ, ← wS_ip hN f _ hZ', ← US_kc hN neg_isom hZ, neg_symm hN]

lemma pair_ww (hN : 0 < N) (hσ : σ = 0 ∨ S = .adS) {f g : TestFn} (s : Apart S f g) :
    inner ℂ (wS N S f) (wS N S g) + σ * inner ℂ (wS N S f) (US N S (-1) (wS N S g)) = ((∫ z, (f.1 z.1 * g.1 z.2 * (wrel N S z.1 z.2 + σ * wrel N S z.1 (-z.2))) ∂(vol S).prod (vol S) : ℝ) : ℂ) := by
  have s1 : Sep S f.1 g.1 := fun X hX Y hY pX pY => ((apart_iff pX pY).1 (s X hX Y hY pX pY)).ne
  have I := wrel_int (N := N) f.2 g.2 s1
  rcases hσ with rfl | rfl
  · simp only [Complex.ofReal_zero, zero_mul, add_zero]; exact local_ip hN s1
  · have nn : (-1 : Matrix (Fin 5) (Fin 5) ℝ) * -1 = 1 := by simp
    have tc := test_comp (-1) nn nn g.2
    set g' : TestFn := ⟨fun X => g.1 ((-1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ X), tc.1⟩ with hg'
    have cv : US N .adS (-1) (wS N .adS g) = wS N .adS g' := wS_cov hN neg_isom fun X _ => by
      simp only [hg', Matrix.mulVec_mulVec, nn, Matrix.one_mulVec]
    have s2 : Sep .adS f.1 g'.1 := fun X hX Y hY pX pY k => by
      have h := (apart_iff pX (isom_pt neg_isom pY)).1 (s X hX _ (tc.2 Y hY) pX (isom_pt neg_isom pY))
      rw [neg_vec, form_neg_right, k] at h
      simp only [Space.sgn] at h; norm_num at h
    have I2 := wrel_int (N := N) f.2 g'.2 s2
    have mp := (MeasurePreserving.id (vol .adS)).prod (vol_inv neg_isom)
    have em : MeasurableEmbedding (Prod.map (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (fun X => (-1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ X)) := MeasurableEmbedding.id.prodMap (mulVec_emb nn)
    have e : (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => f.1 z.1 * g'.1 z.2 * wrel N .adS z.1 z.2) = (fun z => f.1 z.1 * g.1 z.2 * wrel N .adS z.1 (-z.2)) ∘ Prod.map id (fun X => (-1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ X) := by
      funext z; simp only [Function.comp, Prod.map, id, hg', neg_vec, neg_neg]
    have I3 : Integrable (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => f.1 z.1 * g.1 z.2 * wrel N .adS z.1 (-z.2)) ((vol .adS).prod (vol .adS)) := by
      rw [e] at I2; exact (mp.integrable_comp_emb em).1 I2
    have i3 : ∫ z, f.1 z.1 * g'.1 z.2 * wrel N .adS z.1 z.2 ∂(vol .adS).prod (vol .adS) = ∫ z, f.1 z.1 * g.1 z.2 * wrel N .adS z.1 (-z.2) ∂(vol .adS).prod (vol .adS) := by
      rw [e]; exact mp.integral_comp em fun z => f.1 z.1 * g.1 z.2 * wrel N .adS z.1 (-z.2)
    rw [cv, local_ip hN s1, local_ip hN s2, i3, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← integral_const_mul, ← integral_add I (I3.const_mul σ)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

/-- The two-point function at real points. -/
lemma ws_real (X Y : Fin 5 → ℝ) : ((wrel N S X Y + σ * wrel N S X (-Y) : ℝ) : ℂ) = ws N σ S (form S X Y) := by
  simp only [wrel, ws, wight, form_neg_right]; push_cast; ring

/-- `J` takes the space of the transparent field onto `K`. -/
structure Quot (N σ : ℝ) (S : Space) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (J : OneP →L[ℂ] K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) : Prop where
  surj : Function.Surjective J
  ip : ∀ φ ψ, inner ℂ (J φ) (J ψ) = inner ℂ φ ψ + σ * inner ℂ φ (US N S (-1) ψ)
  act : ∀ Λ, Isom S Λ → ∀ φ, U Λ (J φ) = J (US N S Λ φ)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {J : OneP →L[ℂ] K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K}

omit [CompleteSpace K] in
/-- The image of a total set is total. -/
lemma Quot.dense (Q : Quot N σ S J U) {A : Set OneP} (h : Dense (Submodule.span ℂ A : Set OneP)) : Dense (Submodule.span ℂ (J '' A) : Set K) := by
  have := Q.surj.denseRange.dense_image J.continuous h
  have e : (J '' (Submodule.span ℂ A : Set OneP)) = (Submodule.span ℂ (J '' A) : Set K) := by
    have := Submodule.map_span (J : OneP →ₗ[ℂ] K) A
    exact congrArg (fun s : Submodule ℂ K => (s : Set K)) this
  rwa [e] at this

lemma clock_isom (t : ℝ) : Isom .adS (clock t) := by
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [clock, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> linarith
  · change 0 < clock t 0 0 * clock t 4 4 - clock t 0 4 * clock t 4 0
    simp [clock]; nlinarith

lemma clock_cont : Continuous fun t : ℝ => (⟨clock t, clock_isom t⟩ : {Λ // Isom .adS Λ}) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [clock] <;> fun_prop

/-- Vanishing Fourier coefficients at the points give vanishing Fourier coefficients everywhere. -/
lemma energy_ext {V : ℝ → K →L[ℂ] K} (le : ∀ t x, ‖V t x‖ ≤ ‖x‖) (c : ∀ x, Continuous fun t => V t x) {A : Set K} (d : Dense (Submodule.span ℂ A : Set K)) {n : ℤ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ a (V t b) = 0) (φ ψ : K) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ φ (V t ψ) = 0 := by
  have pi0 := Real.pi_pos
  have ec : Continuous fun t : ℝ => Complex.exp (-(Complex.I * n * t)) := by fun_prop
  have en : ∀ t : ℝ, ‖Complex.exp (-(Complex.I * n * t))‖ = 1 := fun t => by
    rw [show -(Complex.I * n * t) = ((-(n * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have ii : ∀ x, IntervalIntegrable (fun t : ℝ => Complex.exp (-(Complex.I * n * t)) • V t x) volume 0 (2 * Real.pi) := fun x => (ec.smul (c x)).intervalIntegrable _ _
  set T : K → K := fun x => ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) • V t x with hT
  have ipT : ∀ y x, inner ℂ y (T x) = ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ y (V t x) := fun y x => by
    have := (innerSL ℂ y).intervalIntegral_comp_comm (ii x)
    simp only [innerSL_apply_apply, inner_smul_right] at this
    exact this.symm
  have add : ∀ x y, T (x + y) = T x + T y := fun x y => by
    simp only [hT, map_add, smul_add]; exact intervalIntegral.integral_add (ii x) (ii y)
  have sm : ∀ (r : ℂ) x, T (r • x) = r • T x := fun r x => by
    simp only [hT, map_smul]; rw [← intervalIntegral.integral_smul]; simp only [smul_comm r]
  let L : K →ₗ[ℂ] K := { toFun := T, map_add' := add, map_smul' := sm }
  have bd : ∀ x, ‖L x‖ ≤ (2 * Real.pi) * ‖x‖ := fun x => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (f := fun t : ℝ => Complex.exp (-(Complex.I * n * t)) • V t x) (C := ‖x‖) fun t _ => by
      rw [norm_smul, en, one_mul]; exact le t x
    rw [sub_zero, abs_of_pos (by positivity)] at this
    rw [mul_comm]; exact this
  set M : K →L[ℂ] K := L.mkContinuous _ bd with hM
  have z : M = 0 := by
    refine ContinuousLinearMap.ext_on d fun b hb => ?_
    have o : ∀ y, inner ℂ y (T b) = 0 := by
      have : (innerSLFlip ℂ (T b) : K →L⋆[ℂ] ℂ) = 0 := ContinuousLinearMap.ext_on d fun a ha => by
        change inner ℂ a (T b) = 0; rw [ipT]; exact h a ha b hb
      exact fun y => by have := congrArg (fun f : K →L⋆[ℂ] ℂ => f y) this; simpa using this
    exact inner_self_eq_zero.1 (o (T b))
  rw [← ipT]
  have : T ψ = 0 := congrArg (fun f : K →L[ℂ] K => f ψ) z
  rw [this, inner_zero_right]

/-- **The one-particle space.** -/
theorem particle (hN : 0 < N) (hσ : σ = 0 ∨ S = .adS) (Q : Quot N σ S J U) {Δ : ℤ} (E : Euclid) [TopologicalSpace E.Y] [BorelSpace E.Y] [SecondCountableTopology E.Y] [LocallyCompactSpace E.Y] [T2Space E.Y] [SFinite E.ν]
    (en : S = .adS → ∀ V Z, Tube S V → Tube S Z → ∀ n : ℤ, n < Δ → ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * ws N σ S (formC S (mv (clock t) Z) (bar V)) = 0)
    {O : Set E.Y} (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → E.ν C < ⊤) (ps : ∀ V, IsOpen V → V ⊆ O → V.Nonempty → E.ν V ≠ 0)
    (hT : ∀ f, E.pos f ↔ Tst O (E.val f)) (vs : ∀ f, Tst O f → ∃ f', E.val f' = f) (pc : ContinuousOn E.pt O) (tb : ∀ y ∈ O, Tube S (E.pt y))
    (orth : ∀ ψ : OneP, (∀ y ∈ O, inner ℂ ψ (kc N S (E.pt y)) = 0) → ψ = 0)
    (cv : ∀ f g, E.pos f → E.pos g → ∫ z : E.Y × E.Y, ((E.val f z.1 * E.val g z.2 : ℝ) : ℂ) * ws N σ S (formC S (E.pt z.2) (bar (E.pt z.1))) ∂E.ν.prod E.ν = (E.cov (E.refl f) g : ℂ)) :
    Particle S (ws N σ S) Δ E (fun Z => J (kc N S Z)) (fun f => J (wS N S f)) U (fun f => Qv E.ν (fun y => J (kc N S (E.pt y))) (E.val f)) := by
  have uni : ∀ Λ, Isom S Λ → ∀ φ ψ, inner ℂ (U Λ φ) (U Λ ψ) = inner ℂ φ ψ := fun Λ l φ ψ => by
    obtain ⟨φ, rfl⟩ := Q.surj φ
    obtain ⟨ψ, rfl⟩ := Q.surj ψ
    rw [Q.act Λ l, Q.act Λ l, Q.ip, Q.ip, US_iso hN l]
    rcases hσ with rfl | rfl
    · simp
    · rw [neg_comm' hN l, US_iso hN l]
  have cont : ∀ ψ, Continuous fun Λ : {Λ // Isom S Λ} => U Λ.1 ψ := fun ψ => by
    obtain ⟨ψ, rfl⟩ := Q.surj ψ
    exact (J.continuous.comp (US_cont hN ψ)).congr fun Λ => (Q.act Λ.1 Λ.2 ψ).symm
  have kd : Dense (Submodule.span ℂ ((fun Z => J (kc N S Z)) '' {Z | Tube S Z}) : Set K) := by
    have := Q.dense (kc_total (S := S) hN); rwa [Set.image_image] at this
  have ki : ∀ V Z, Tube S V → Tube S Z → inner ℂ (J (kc N S V)) (J (kc N S Z)) = ws N σ S (formC S Z (bar V)) := fun V Z hV hZ => by rw [Q.ip]; exact pair_ker hN hσ hV hZ
  have kc' : ContinuousOn (fun y => J (kc N S (E.pt y))) O := by
    have a : ContinuousOn (kc N S) {Z | Tube S Z} := continuousOn_iff_continuous_domRestrict.2 (kc_cont hN)
    exact J.continuous.comp_continuousOn (a.comp pc tb)
  exact {
    k_inner := ki
    k_dense := kd
    w_inner := fun f Z hZ => by rw [Q.ip]; exact pair_w hN hσ f hZ
    w_add := fun f g => by rw [wS_add hN, map_add]
    w_smul := fun c f => by
      rw [wS_smul hN, ← map_smul]; congr 1
    w_dense := by
      have := Q.dense (wS_total (S := S) hN); rwa [← Set.range_comp] at this
    w_apart := fun f g s => by
      rw [Q.ip, pair_ww hN hσ s, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [← ws_real]; push_cast; ring
    U_unitary := uni
    U_one := by
      ext ψ; obtain ⟨ψ, rfl⟩ := Q.surj ψ
      rw [Q.act 1 isom_one, US_one hN]; rfl
    U_mul := fun Λ M l m => ⟨isom_mul l m, by
      ext ψ; obtain ⟨ψ, rfl⟩ := Q.surj ψ
      change U Λ (U M _) = _
      rw [Q.act M m, Q.act Λ l, Q.act _ (isom_mul l m), ← US_mul hN l m]; rfl⟩
    U_cont := cont
    U_k := fun Λ Z l hZ => ⟨iso_tube l hZ, by rw [Q.act Λ l, US_kc hN l hZ]⟩
    carried := fun Λ f l => by obtain ⟨f', h⟩ := exists_move l f; exact ⟨f', fun X _ => h X⟩
    cov := fun Λ f f' l h => by rw [Q.act Λ l, wS_cov hN l h]
    energy := by
      rintro rfl
      refine ⟨clock_isom, fun φ ψ n hn => ?_⟩
      refine energy_ext (V := fun t => U (clock t)) (fun t x => ?_) (fun x => (cont x).comp clock_cont) kd ?_ φ ψ
      · have := uni _ (clock_isom t) x x
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
        have : ‖U (clock t) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
        exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).le
      · rintro _ ⟨V, hV, rfl⟩ _ ⟨Z, hZ, rfl⟩
        rw [← en rfl V Z hV hZ n hn]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only
        rw [Q.act _ (clock_isom t), US_kc hN (clock_isom t) hZ, ki _ _ hV (iso_tube (clock_isom t) hZ)]
    q_inner := fun f hf => ⟨fun y hy => tb y (((hT f).1 hf).2.2 (subset_tsupport _ hy)), fun x => Qv_ip o fin kc' ((hT f).1 hf) x⟩
    q_cov := fun f g hf hg => by
      rw [Qv_ip2 o fin kc' ((hT f).1 hf) ((hT g).1 hg), ← cv f g hf hg]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      by_cases h1 : E.val f z.1 = 0
      · simp [h1]
      by_cases h2 : E.val g z.2 = 0
      · simp [h2]
      rw [ki _ _ (tb _ (((hT f).1 hf).2.2 (subset_tsupport _ h1))) (tb _ (((hT g).1 hg).2.2 (subset_tsupport _ h2)))]
    q_dense := dense_of_orth fun ψ h => by
      have a : ∀ y ∈ O, inner ℂ ψ (J (kc N S (E.pt y))) = 0 := fun y hy => Qv_orth o fin ps kc' (fun f hf => by
        obtain ⟨f', rfl⟩ := vs f hf
        rw [← inner_conj_symm, h _ ⟨f', (hT f').2 hf, rfl⟩, map_zero]) hy
      have b := orth (ContinuousLinearMap.adjoint J ψ) fun y hy => by rw [ContinuousLinearMap.adjoint_inner_left]; exact a y hy
      obtain ⟨φ, rfl⟩ := Q.surj ψ
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left, b, inner_zero_left] }

end DSTriviality.Mink
