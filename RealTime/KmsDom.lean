import RealTime.KmsGen
import RealTime.KmsPass

/-!
# The mean energy of the vectors `exp(iφ(f))Ω`

`ds_gen`, `mink_gen`: `s ↦ U(s) φ(f)Ω` is differentiable at `0`.  `Weyl.energy`: so the mean energy of `exp(iφ(f))Ω` exists.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix

namespace RealTime.Kms

open DSTriviality.Mink

/-- A Schwartz function in coordinates as one on the Euclidean space. -/
noncomputable def un (v : 𝓢(Fin 4 → ℝ, ℝ)) : 𝓢(R4, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ) v

lemma co_un (v : 𝓢(Fin 4 → ℝ, ℝ)) : co (un v) = v := by ext x; rfl

lemma ibp2 {u : 𝓢(Fin 4 → ℝ, ℝ)} {q : Fin 4 → ℂ} (h : Good u q) (i j : Fin 4) : I * q i * lap (mx j u) q = -lap (dd i (mx j u)) q := by
  rw [mul_assoc, lap_ibp u h i (mx_supp j u), ← mul_assoc, I_mul_I, neg_one_mul]

lemma dm_supp (u : 𝓢(Fin 4 → ℝ, ℝ)) (i j : Fin 4) : tsupport (dd i (mx j u)) ⊆ tsupport u := (dd_supp i _).trans (mx_supp j u)

lemma add_supp {u v v' : 𝓢(Fin 4 → ℝ, ℝ)} (h : tsupport v ⊆ tsupport u) (h' : tsupport v' ⊆ tsupport u) : tsupport (v + v' : 𝓢(Fin 4 → ℝ, ℝ)) ⊆ tsupport u :=
  (tsupport_add _ _).trans (union_subset h h')

lemma neg_supp {u v : 𝓢(Fin 4 → ℝ, ℝ)} (h : tsupport v ⊆ tsupport u) : tsupport (-v : 𝓢(Fin 4 → ℝ, ℝ)) ⊆ tsupport u := by
  have s : Function.support (-v : 𝓢(Fin 4 → ℝ, ℝ)) ⊆ Function.support v := fun x hx k => hx (by rw [neg_apply, k, neg_zero])
  exact (closure_mono s).trans h

/-! ### The boosts in Minkowski space -/

/-- The test function of the derivative: `-(∂₁(x₀ u) + ∂₀(x₁ u))`. -/
noncomputable def lm (u : 𝓢(Fin 4 → ℝ, ℝ)) : 𝓢(Fin 4 → ℝ, ℝ) := -dd 1 (mx 0 u) + -dd 0 (mx 1 u)

lemma lm_supp (u : 𝓢(Fin 4 → ℝ, ℝ)) : tsupport (lm u) ⊆ tsupport u := add_supp (neg_supp (dm_supp u 1 0)) (neg_supp (dm_supp u 0 1))

lemma lm_inW {h : 𝓢(R4, ℝ)} (w : InW h) : InW (un (lm (co h))) := fun x hx => inW_supp w (lm_supp _ (subset_tsupport _ (show lm (co h) x ≠ 0 from hx)))

lemma real_strip {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (s : ℂ) ∈ strip a := ⟨by simp, by simpa using ha⟩

lemma wm_deriv {h : 𝓢(R4, ℝ)} (w : InW h) (p : P) (s : ℝ) :
    HasDerivAt (fun s : ℝ => lam h (fun _ => (c0 : ℂ)) qm s p) (lam (un (lm (co h))) (fun _ => (c0 : ℂ)) qm s p) s := by
  have g : ∀ s : ℝ, Good (co h) (qm s p) := fun s => qm_good w (real_strip Real.pi_pos.le s) p
  have dc : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.cosh s) (Complex.sinh s) s := fun s => (Complex.hasDerivAt_cosh _).comp_ofReal
  have ds : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.sinh s) (Complex.cosh s) s := fun s => (Complex.hasDerivAt_sinh _).comp_ofReal
  have cc : Continuous fun s : ℝ => Complex.cosh s := Complex.continuous_cosh.comp continuous_ofReal
  have cs : Continuous fun s : ℝ => Complex.sinh s := Complex.continuous_sinh.comp continuous_ofReal
  have k := (lap_deriv (co h) (q := fun s => qm s p) (q' := fun s => ![qm s p 1, qm s p 0, 0, 0]) (fun s i => by
    fin_cases i
    · exact ((dc s).mul_const _).sub ((ds s).mul_const _)
    · exact ((ds s).mul_const _).sub ((dc s).mul_const _)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _) (fun i => by
    fin_cases i
    · exact (cs.mul continuous_const).sub (cc.mul continuous_const)
    · exact (cc.mul continuous_const).sub (cs.mul continuous_const)
    · exact continuous_const
    · exact continuous_const) g s).const_mul (c0 : ℂ)
  refine k.congr_deriv ?_
  unfold lam
  rw [co_un, lm, lap_add (co h) (g s) (neg_supp (dm_supp _ 1 0)) (neg_supp (dm_supp _ 0 1)), lap_neg, lap_neg, ← ibp2 (g s), ← ibp2 (g s), Fin.sum_univ_four]
  simp only [Matrix.cons_val]; ring

theorem mink_gen0 {h : 𝓢(R4, ℝ)} (w : InW h) : ∃ y, HasDerivAt (fun s : ℝ => U 0 (boostM s) (wv h)) y 0 := by
  have w' := lm_inW w
  have sh : ∀ {h : 𝓢(R4, ℝ)}, InW h → ∀ s : ℝ, U 0 (boostM s) (wm h 0) = wm h s := fun w s => by
    have := (wm_orbit w).shift 0 ⟨le_rfl, Real.pi_pos.le⟩ s
    rw [zero_add] at this; exact this.symm
  refine ⟨wm (un (lm (co h))) 0, strong_deriv boostM_grp ?_ (A := univ) (by simp) fun χ _ s => ?_⟩
  · simp only [sh w']
    exact continuousOn_univ.1 ((wm_fam w').cont_vec.comp continuous_ofReal.continuousOn fun s _ => real_strip Real.pi_pos.le s)
  · simp only [← wm_zero w, sh w, sh w']
    exact fam_deriv Real.pi_pos.le (wm_fam w) (wm_fam w') (wm_deriv w) χ s

/-- Every wedge and every realisation. -/
theorem mink_gen {k : FlatTriviality.Test → FlatTriviality.OnePart} {w : FlatTriviality.Schw → FlatTriviality.OnePart} {V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart}
    {E₁ : ℂ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart} (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) {h : FlatTriviality.Schw}
    (hh : h ∈ wedge b Λ) : ∃ y, HasDerivAt (fun s : ℝ => V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w h)) y 0 := by
  obtain ⟨h', h1, mh⟩ := wedge_pull b l hh
  obtain ⟨y, hy⟩ := mink_gen0 h1
  have e : ∀ s, V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w h) = V b Λ (U 0 (boostM s) (wv h')) := fun s => by
    rw [← P.cov b Λ h' h l mh, one_w P h', ← one_U P 0 (boostM_lor s)]
    have a := P.U_mul (b - timeM Λ s *ᵥ b) b _ _ (timeM_lor l s) l
    have a' := P.U_mul b 0 _ _ l (boostM_lor s)
    rw [timeM_mul l, sub_add_cancel] at a
    rw [Matrix.mulVec_zero, add_zero] at a'
    exact congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A (wv h')) (a.trans a'.symm)
  simp only [e]
  exact ⟨V b Λ y, ((V b Λ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy⟩

/-! ### The observer in de Sitter space -/

section
open FlatTriviality hiding cone

/-- The test function of the derivative: `∑ᵢ ∂ᵢ(xᵢ u) - u`. -/
noncomputable def ld (u : 𝓢(Fin 4 → ℝ, ℝ)) : 𝓢(Fin 4 → ℝ, ℝ) := -u + (dd 0 (mx 0 u) + (dd 1 (mx 1 u) + (dd 2 (mx 2 u) + dd 3 (mx 3 u))))

lemma ld_supp (u : 𝓢(Fin 4 → ℝ, ℝ)) : tsupport (ld u) ⊆ tsupport u :=
  add_supp (neg_supp subset_rfl) (add_supp (dm_supp u 0 0) (add_supp (dm_supp u 1 1) (add_supp (dm_supp u 2 2) (dm_supp u 3 3))))

lemma ld_inC {h : 𝓢(R4, ℝ)} (w : InC h) : InC (un (ld (co h))) := fun x hx => by
  have c : IsClosed {x : Fin 4 → ℝ | ‖sp x‖ ≤ -x 0} := isClosed_le (by have := sp_cont; fun_prop) (by fun_prop)
  exact closure_minimal (fun y hy => w y hy) c (ld_supp _ (subset_tsupport _ (show ld (co h) x ≠ 0 from hx)))

variable {N : ℝ}

lemma wd_deriv {h : 𝓢(R4, ℝ)} (w : InC h) (p : P) (s : ℝ) :
    HasDerivAt (fun s : ℝ => lam h (fun z => cn N * cexp (-z)) qd s p) (lam (un (ld (co h))) (fun z => cn N * cexp (-z)) qd s p) s := by
  have g : ∀ s : ℝ, Good (co h) (qd s p) := fun s => qd_good w (real_strip Real.pi_pos.le s) p
  have de : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (-(s : ℂ))) (-cexp (-(s : ℂ))) s := fun s => by
    have := ((hasDerivAt_id (s : ℂ)).neg.cexp).comp_ofReal
    simpa using this
  have ce : Continuous fun s : ℝ => cexp (-(s : ℂ)) := by fun_prop
  have k := ((de s).const_mul (cn N : ℂ)).mul (lap_deriv (co h) (q := fun s => qd s p) (q' := fun s i => -qd s p i) (fun s i => by
    have := (de s).mul_const (q0 p i)
    rw [neg_mul] at this; exact this) (fun i => (ce.mul continuous_const).neg) g s)
  refine k.congr_deriv ?_
  have s1 := dm_supp (co h)
  unfold lam
  rw [co_un, ld, lap_add (co h) (g s) (neg_supp subset_rfl) (add_supp (s1 0 0) (add_supp (s1 1 1) (add_supp (s1 2 2) (s1 3 3)))), lap_add (co h) (g s) (s1 0 0) (add_supp (s1 1 1) (add_supp (s1 2 2) (s1 3 3))),
    lap_add (co h) (g s) (s1 1 1) (add_supp (s1 2 2) (s1 3 3)), lap_add (co h) (g s) (s1 2 2) (s1 3 3), lap_neg, Fin.sum_univ_four]
  have e := fun i => ibp2 (g s) i i
  linear_combination -(cn N * cexp (-(s : ℂ))) * (e 0 + e 1 + e 2 + e 3)

theorem ds_gen0 (hN : 0 < N) {f : TestFn} (hf : f ∈ patch 1) : ∃ y, HasDerivAt (fun s : ℝ => US N .dS (boost s) (wS N .dS f)) y 0 := by
  obtain ⟨f', e, s⟩ := cut hf
  have c : InCh .dS f'.1 := ⟨f'.2, fun X hX => by
    have := (abs_lt.1 (s X hX)).1
    change X 0 + X 4 ≠ 0
    linarith⟩
  obtain ⟨h, -, hh⟩ := hch_schwartz c
  have w := patch_chart s hh
  have w' := ld_inC w
  have e0 : wd N h 0 = wS N .dS f := (wd_zero hN c hh w).trans ((wS_eq hN (isV_congr (wS_ip hN f) e)).symm ▸ rfl)
  have sh : ∀ {h : 𝓢(R4, ℝ)}, InC h → ∀ s : ℝ, US N .dS (boost s) (wd N h 0) = wd N h s := fun w s => by
    have := (wd_orbit hN w).shift 0 ⟨le_rfl, Real.pi_pos.le⟩ s
    rw [zero_add] at this; exact this.symm
  refine ⟨wd N (un (ld (co h))) 0, strong_deriv (boost_grp hN) ?_ (A := univ) (by simp) fun χ _ s => ?_⟩
  · simp only [sh w']
    exact continuousOn_univ.1 ((wd_fam w').cont_vec.comp continuous_ofReal.continuousOn fun s _ => real_strip Real.pi_pos.le s)
  · simp only [← e0, sh w, sh w']
    exact fam_deriv Real.pi_pos.le (wd_fam w) (wd_fam w') (wd_deriv w) χ s

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}

/-- Every observer and every realisation. -/
theorem ds_gen (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f : TestFn} (hf : f ∈ patch Λ) :
    ∃ y, HasDerivAt (fun s : ℝ => U (time Λ s) (w f)) y 0 := by
  obtain ⟨J, L⟩ := exists_lift P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨y, hy⟩ := ds_gen0 NS_pos f1
  let I₀ : K ≃ₗᵢ[ℂ] OneP := LinearIsometryEquiv.ofSurjective ((J : K →ₗ[ℂ] OneP).isometryOfInner L.iso) L.surj
  have IJ : ∀ x, I₀.symm (J x) = x := fun x => I₀.symm_apply_apply x
  have e : ∀ s, U (time Λ s) (w f) = U Λ (I₀.symm (US NS .dS (boost s) (wS NS .dS f'))) := fun s => by
    rw [← L.test, ← L.act _ (boost_isom s), IJ, ← P.cov Λ f' f l cf]
    have h := (P.U_mul _ _ (time_isom l s) l).2
    have h' := (P.U_mul _ _ l (boost_isom s)).2
    rw [time_mul l, ← h'] at h
    exact congrArg (fun A : K →L[ℂ] K => A (w f')) h
  simp only [e]
  exact ⟨U Λ (I₀.symm y), (((U Λ).comp (I₀.symm : OneP →L[ℂ] K)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy⟩

end

/-! ### The energy -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
  {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

lemma Weyl.unitary (f : T) : Φ f ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, F.adjoint]
  refine ⟨ContinuousLinearMap.ext (F.inv f), ContinuousLinearMap.ext fun x => ?_⟩
  have := F.inv (-f) x
  rwa [neg_neg] at this

lemma Weyl.star_range (P : AddSubgroup T) : ∀ a ∈ Φ '' P, star a ∈ Φ '' P := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨-f, P.neg_mem hf, by rw [ContinuousLinearMap.star_eq_adjoint, F.adjoint]⟩

omit [CompleteSpace H] in
/-- **The mean energy of `exp(iφ(f))Ω`.** -/
theorem Weyl.energy {f : T} {y : K} (h : HasDerivAt (fun s => V s (w f)) y 0) : ∃ E : ℝ, HasDerivAt (fun s : ℝ => inner ℂ (Φ f (e 0)) (Γ s (Φ f (e 0)))) (I * E) 0 := by
  set G : ℝ → ℂ := fun s => inner ℂ (w f) (V s (w f)) with hG
  have dG : HasDerivAt G (inner ℂ (w f) y) 0 := ((innerSL ℂ (w f)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have sG : ∀ s, G (-s) = conj (G s) := fun s => by
    rw [hG]; simp only
    rw [inner_conj_symm, ← F.V_grp.adj (-s), neg_neg]
  have re0 : (inner ℂ (w f) y : ℂ).re = 0 := by
    have a : HasDerivAt (fun s => G (-s)) (-inner ℂ (w f) y) 0 := by
      have := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => -s) (g₁ := G) (by simpa using dG) (hasDerivAt_neg (0 : ℝ))
      have t : HasDerivAt (G ∘ fun s => -s) (-inner ℂ (w f) y) 0 := by simpa using this
      exact t
    have b : HasDerivAt (fun s => conj (G s)) (conj (inner ℂ (w f) y)) 0 := dG.star
    have := congrArg Complex.re ((a.congr_of_eventuallyEq (Eventually.of_forall fun s => (sG s).symm)).unique b)
    simp only [neg_re, conj_re] at this; linarith
  have e1 : inner ℂ (w f) y = I * (inner ℂ (w f) y : ℂ).im := by
    apply Complex.ext <;> simp [re0]
  have cc : conj (Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2)) = Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2) := by rw [← Complex.exp_conj, map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
  have ex : ∀ s, inner ℂ (Φ f (e 0)) (Γ s (Φ f (e 0))) = cexp (-(‖w f‖ : ℂ) ^ 2 + G s) := fun s => by
    rw [F.vac, map_smul, F.Γ_e, inner_smul_left, inner_smul_right, F.e_inner, cc, map_smul, inner_smul_left, inner_smul_right, conj_I, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]; ring
  refine ⟨(inner ℂ (w f) y : ℂ).im, ?_⟩
  simp only [ex]
  refine ((dG.const_add (-(‖w f‖ : ℂ) ^ 2)).cexp).congr_deriv ?_
  have g0 : G 0 = (‖w f‖ : ℂ) ^ 2 := by
    rw [hG]; simp only; rw [F.V_grp.zero]; exact inner_self_eq_norm_sq_to_K _
  rw [g0, neg_add_cancel, Complex.exp_zero, one_mul, ← e1]

end

end RealTime.Kms
