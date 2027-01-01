import RealTime.DsMThGen2
import RealTime.DsMThObs
import RealTime.DsMThMix

/-!
# The speed of the decay and the mean energy, for test functions

* `particle_rate`: for test functions `f`, `g` in the static patch `⟨φ(f) φ(g moved by the time s)⟩ = O(e^{-(3/2-k)|s|})`, for every `k` with `√(9/4 - M²) ≤ k`, `0 < k < 3/2`.
* `particle_gen`: `s ↦ U(s) φ(f)Ω` is differentiable, so that the mean energy of `exp(iφ(f))Ω` exists (`Weyl.energy`).
* `Weyl.rate`: the rate for the expectations of the `exp(iφ(g))` in the field theory.

`strong_deriv`, `Weyl.unitary`, `Weyl.star_range`, `Weyl.energy`, `Weyl.rate` have the same content as the lemmas in `KmsGen.lean`, `KmsDom.lean`, `KmsRateM.lean`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Weak differentiability gives strong differentiability. -/
theorem strong_deriv {V : ℝ → K →L[ℂ] K} (hV : UGroup V) {x y : K} (c : Continuous fun s => V s y) {A : Set K} (d : Dense (Submodule.span ℂ A : Set K))
    (h : ∀ a ∈ A, ∀ s, HasDerivAt (fun s => inner ℂ a (V s x)) (inner ℂ a (V s y)) s) : HasDerivAt (fun s => V s x) y 0 := by
  have e : ∀ s, V s x = x + ∫ r in (0 : ℝ)..s, V r y := fun s => by
    rw [← sub_eq_iff_eq_add']
    refine d.eq_of_inner_right ℂ fun a ha => ?_
    have k : ∀ a ∈ A, inner ℂ a (V s x - x) = inner ℂ a (∫ r in (0 : ℝ)..s, V r y) := fun a ha => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun r _ => h a ha r) ((continuous_const.inner c).intervalIntegrable _ _)
      have h2 := (innerSL ℂ a).intervalIntegral_comp_comm (c.intervalIntegrable (μ := volume) 0 s)
      simp only [innerSL_apply_apply] at h2
      rw [inner_sub_right, ← h2, h1, hV.zero]; rfl
    have ha' : a ∈ Submodule.span ℂ A := ha
    induction ha' using Submodule.span_induction with
    | mem x hx => exact k x hx
    | zero => simp
    | add x y hx' hy' hx hy => rw [inner_add_left, inner_add_left, hx hx', hy hy']
    | smul c x hx' hx => rw [inner_smul_left, inner_smul_left, hx hx']
  have i := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ := volume) 0 0) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have z : V 0 y = y := by rw [hV.zero]; rfl
  rw [z] at i
  exact (i.const_add x).congr_of_eventuallyEq (Eventually.of_forall e)

end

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

omit [CompleteSpace H] in
/-- **The rate for the field.** -/
theorem Weyl.rate {δ : ℝ} (d0 : 0 ≤ δ) {f g h : T} (r1 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (V s (w g)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|))) (r2 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w h) (V s (w g)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|))) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|)) := by
  obtain ⟨C₁, h1⟩ := r1
  obtain ⟨C₂, h2⟩ := r2
  have C1 : 0 ≤ C₁ := by have := (norm_nonneg _).trans (h1 0); simpa using this
  have C2 : 0 ≤ C₂ := by have := (norm_nonneg _).trans (h2 0); simpa using this
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun s => inner ℂ (w f) (V s (w g)) - conj (inner ℂ (w h) (V s (w g))) := ⟨_, rfl⟩
  have key : ∀ s, inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) = M * cexp (z s) := fun s => by
    have b := F.V_grp.adj (-s) (w g) (w h)
    rw [neg_neg] at b
    rw [hM, hz, F.vac, F.vac, F.vac, map_smul, map_smul, map_smul, F.Γ_e, F.Φ_e, map_smul, F.Γ_e]
    simp only [inner_smul_left, inner_smul_right, F.e_inner, inner_zero_left, map_add, map_smul, F.V_grp.cancel, inner_add_right, conj_I, inner_conj_symm, b]
    obtain ⟨X, hX⟩ : ∃ X : ℂ, X = inner ℂ (w g) (V (-s) (w h)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = inner ℂ (w f) (V s (w g)) := ⟨_, rfl⟩
    rw [← hX, ← hY]
    rw [show cexp (-(‖w g‖ : ℂ) ^ 2 / 2 - I * (-I * X)) = cexp (-(‖w g‖ : ℂ) ^ 2 / 2) * cexp (-X) by rw [← Complex.exp_add]; congr 1; linear_combination X * I_sq,
      show cexp (I * (-I * inner ℂ (w f) (w h)) + I * (-I * Y)) = cexp (I * (-I * inner ℂ (w f) (w h))) * cexp Y by rw [← Complex.exp_add]; congr 1; linear_combination -Y * I_sq,
      show cexp (Y - X) = cexp Y * cexp (-X) by rw [← Complex.exp_add, sub_eq_add_neg], mul_zero, Complex.exp_zero]
    ring
  refine ⟨‖M‖ * ((C₁ + C₂) * Real.exp (C₁ + C₂)), fun s => ?_⟩
  have x1 : Real.exp (-(δ * |s|)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg d0 (abs_nonneg s)))
  have x0 := Real.exp_pos (-(δ * |s|))
  have zs : ‖z s‖ ≤ (C₁ + C₂) * Real.exp (-(δ * |s|)) := by
    rw [hz, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h1 s) (by rw [RCLike.norm_conj]; exact h2 s))
  have zs' : ‖z s‖ ≤ C₁ + C₂ := zs.trans (mul_le_of_le_one_right (by positivity) x1)
  have ex := Complex.norm_exp_sub_sum_le_norm_mul_exp (z s) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at ex
  rw [← hM, key, show M * cexp (z s) - M = M * (cexp (z s) - 1) by ring, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (ex.trans ?_) (norm_nonneg M)
  calc ‖z s‖ * Real.exp ‖z s‖ ≤ (C₁ + C₂) * Real.exp (-(δ * |s|)) * Real.exp (C₁ + C₂) := mul_le_mul zs (Real.exp_le_exp.2 zs') (Real.exp_pos _).le (by positivity)
    _ = _ := by ring


end

/-! ### One particle -/

/-- From one direction of time to both. -/
lemma both {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : ℝ → E →L[ℂ] E} (hV : UGroup V) {x y : E} {δ C C' : ℝ} (h : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ x (V s y) : ℂ)‖ ≤ C * Real.exp (-(δ * s)))
    (h' : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ y (V s x) : ℂ)‖ ≤ C' * Real.exp (-(δ * s))) (s : ℝ) : ‖(inner ℂ x (V s y) : ℂ)‖ ≤ max C C' * Real.exp (-(δ * |s|)) := by
  rcases le_total 0 s with k | k
  · rw [abs_of_nonneg k]
    exact (h s k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos k, ← hV.adj, ← norm_inner_symm]
    exact (h' (-s) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

lemma vec_ip3 {P : Type*} [MeasurableSpace P] {μ : Measure P} {f g : ℂ → P → ℂ} {z w : ℂ} (h : MemLp (f z) 2 μ) (k : MemLp (g w) 2 μ) : inner ℂ (vec μ f z) (vec μ g w) = ∫ p, g w p * conj (f z p) ∂μ := by
  rw [vec_ip _ k]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae h] with p hp
  rw [hp]

/-- Decay of the continued vectors against the vector of a test function, uniformly in the strip. -/
lemma Wz_late (km : kap m < 3 / 2) {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (h : Tf g) (c : InC g) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip Real.pi, ‖inner ℂ (Wz m f 0) (Wz m g z)‖ ≤ C * Real.exp (-((3 / 2 - k) * z.re)) := by
  obtain ⟨C, C0, hC⟩ := pair_late hf cf h c hk k0 k1
  have i0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  refine ⟨C, C0, fun z hz => ?_⟩
  rw [Submodule.coe_inner, Wz_val km hf cf i0, Wz_val km h c hz, vec_ip3 ((fam_sc km hf cf).mem i0) ((fam_sc km h c).mem hz)]
  exact hC 0 i0 Complex.zero_re z hz

lemma Wz_orb (km : kap m < 3 / 2) {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (c : InC g) (s : ℝ) : Wz m g s = UM m (boost s) (Wz m g 0) := by
  have := (orbit_sc km h c).shift 0 ⟨le_rfl, Real.pi_pos.le⟩ s
  rwa [zero_add] at this

lemma wd_rate (km : kap m < 3 / 2) {f g : TestFn} (hf : f ∈ patch 1) (hg : g ∈ patch 1) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (wd m f) (UM m (boost s) (wd m g)) : ℂ)‖ ≤ C * Real.exp (-((3 / 2 - k) * |s|)) := by
  obtain ⟨f', tf, cf, ef⟩ := exists_orbit km hf
  obtain ⟨g', tg, cg, eg⟩ := exists_orbit km hg
  obtain ⟨C, -, hC⟩ := Wz_late km tf cf tg cg hk k0 k1
  obtain ⟨C', -, hC'⟩ := Wz_late km tg cg tf cf hk k0 k1
  have st : ∀ s : ℝ, (s : ℂ) ∈ strip Real.pi := fun s => ⟨by simp, by simpa using Real.pi_pos.le⟩
  rw [← ef, ← eg]
  refine ⟨_, both (boost_grp km) (C := C) (C' := C') (fun s _ => ?_) fun s _ => ?_⟩
  · rw [← Wz_orb km tg cg]; simpa using hC s (st s)
  · rw [← Wz_orb km tf cf]; simpa using hC' s (st s)

lemma wd_gen (km : kap m < 3 / 2) {f : TestFn} (hf : f ∈ patch 1) : ∃ y, HasDerivAt (fun s : ℝ => UM m (boost s) (wd m f)) y 0 := by
  obtain ⟨g, tg, cg, eg⟩ := exists_orbit km hf
  have B := boost_grp km
  rw [← eg]
  refine ⟨Wz m (gL g) 0, strong_deriv B ?_ (A := univ) (by simp) fun χ _ s => ?_⟩
  · simp only [← Wz_orb km (gL_tf tg) (gL_inC cg)]
    exact (Wz_cont km (gL_tf tg) (gL_inC cg)).comp_continuous continuous_ofReal fun s => ⟨by simp, by simpa using Real.pi_pos.le⟩
  · have d := Wz_rder km tg cg (UM m (boost (-s)) χ)
    have t : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
    have d' := HasDerivAt.scomp s (h := fun u : ℝ => u - s) (g₁ := fun u : ℝ => inner ℂ (UM m (boost (-s)) χ) (Wz m g u)) (by rw [sub_self]; exact d) t
    rw [one_smul, B.adj] at d'
    refine d'.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change inner ℂ χ (UM m (boost u) (Wz m g 0)) = inner ℂ (UM m (boost (-s)) χ) (Wz m g ((u - s : ℝ) : ℂ))
    rw [Wz_orb km tg cg, B.adj]
    have := congrArg (fun A : Ks m →L[ℂ] Ks m => A (Wz m g 0)) (B.add s (u - s))
    simp only [add_sub_cancel] at this
    exact congrArg _ this

/-- Differentiability is reflected by isometries. -/
lemma iso_deriv {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (J : K →L[ℂ] K') (iso : ∀ x y, inner ℂ (J x) (J y) = (inner ℂ x y : ℂ))
    {f : ℝ → K} {z : K'} (h : HasDerivAt (fun s => J (f s)) z 0) : ∃ y, HasDerivAt f y 0 := by
  have I' : Isometry J := ((J : K →ₗ[ℂ] K').isometryOfInner iso).isometry
  have t := hasDerivAt_iff_tendsto_slope.1 h
  have e : slope (fun s => J (f s)) 0 = fun s => J (slope f 0 s) := by
    funext s
    simp only [slope, vsub_eq_sub, sub_zero]
    rw [← map_sub]
    exact (((J.restrictScalars ℝ).map_smul s⁻¹ (f s - f 0))).symm
  rw [e] at t
  have cl : IsClosed (range J) := I'.isClosedEmbedding.isClosed_range
  obtain ⟨y, rfl⟩ := cl.mem_of_tendsto t (Eventually.of_forall fun s => mem_range_self _)
  exact ⟨y, hasDerivAt_iff_tendsto_slope.2 (I'.isEmbedding.tendsto_nhds_iff.2 t)⟩

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K}

omit [CompleteSpace K] in
lemma time_back {W : ℂ → ℂ} {E : Euclid} {q : E.T → K} (P : Particle .dS W 0 E k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {g' g : TestFn} (cg : Carried .dS Λ g' g) (s : ℝ) :
    U (time Λ s) (w g) = U Λ (U (boost s) (w g')) := by
  rw [← P.cov Λ g' g l cg]
  have h := (P.U_mul _ _ (time_isom l s) l).2
  have h' := (P.U_mul _ _ l (boost_isom s)).2
  rw [time_mul l, ← h'] at h
  exact congrArg (fun A : K →L[ℂ] K => A (w g')) h

omit [CompleteSpace K] in
/-- **The rate**, for every realisation and every observer. -/
theorem particle_rate (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ)
    {κ : ℝ} (hk : kap m ≤ κ) (k0 : 0 < κ) (k1 : κ < 3 / 2) : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-((3 / 2 - κ) * |s|)) := by
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨C, hC⟩ := wd_rate km f1 g1 hk k0 k1
  refine ⟨r * C, fun s => ?_⟩
  rw [time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0, norm_mul, norm_real, Real.norm_of_nonneg r0.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s) r0.le

/-- **The orbits of the test functions are differentiable.** -/
theorem particle_gen (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f : TestFn} (hf : f ∈ patch Λ) :
    ∃ y, HasDerivAt (fun s : ℝ => U (time Λ s) (w f)) y 0 := by
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨y, hy⟩ := wd_gen km f1
  have a : HasDerivAt (fun s : ℝ => J (U (boost s) (w f'))) (sq r • y) 0 := by
    have e : (fun s : ℝ => J (U (boost s) (w f'))) = fun s => sq r • UM m (boost s) (wd m f') := funext fun s => by rw [L.act _ (boost_isom s), L.test, map_smul]
    rw [e]; exact hy.const_smul (sq r)
  obtain ⟨z, hz⟩ := iso_deriv J L.iso a
  refine ⟨U Λ z, ?_⟩
  simp only [time_back P l cf]
  exact ((U Λ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hz
end

end RealTime.DsM.Th
