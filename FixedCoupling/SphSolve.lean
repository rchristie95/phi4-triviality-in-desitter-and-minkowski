import DSTriviality.SphRot

/-!
# Every smooth function on the sphere is of the form `-Δ F + c`

`lap_onto`: for `f` of class `C^n` on `ℝ⁵`, `2 ≤ n ≤ ∞`, there are `F` of class `C^n` on `ℝ⁵` and a number `c` with `f = -Δ F + c` on `S⁴`.

The proof uses no spectral theory.  Let `K` be the integral operator with kernel `green`, so `K (-Δ + 2) G = G` (`green_all`) and `K 1 = 1/2`.  Let `m = 1/(8π²)`, which is at most `2 green`.  The operator
`S g = 2 K g - m ∫ g` on `C(S⁴)` has a non-negative kernel of total mass `1 - m V < 1`, so `1 - S` is invertible.  Put `h = (1 - S)⁻¹ K f`.  Then `h = K (f + 2h - 2m∫h)`.

*Smoothness.*  `Λ = (1 - S)⁻¹ K` commutes with orthogonal maps.  Near a point `q` let `R_x` be the reflection that takes `-q` to `x/|x|`.  Then `h(x/|x|) = (Λ (f ∘ R_x))(-q)`, and `x ↦ f ∘ R_x` is a
`C^n` map into the Banach space `C(S⁴)` (`slice_smooth`).

*The equation.*  Since `h` is smooth, `h = K (-Δ h + 2h)`, and `K` is injective (`gr_inj`), so `-Δ h = f - 2m∫h`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace DSTriviality.S4

open FlatTriviality

/-! ### Smooth families of functions as smooth maps into `C(K)` -/

section slice

variable {V E K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K] [CompactSpace K]

/-- `x ↦ Φ(x, ·)`, as a map into `C(K)`. -/
def slice (j : C(K, E)) (Φ : V × E → ℝ) (h : Continuous Φ) (x : V) : C(K, ℝ) := ⟨fun p => Φ (x, j p), by fun_prop⟩

variable [FiniteDimensional ℝ V]

/-- The derivative of `slice`. -/
noncomputable def sliceD (j : C(K, E)) {Φ : V × E → ℝ} (h : ContDiff ℝ 1 Φ) (x : V) : V →L[ℝ] C(K, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨fun p => fderiv ℝ Φ (x, j p) (y, 0), by
        have := h.continuous_fderiv one_ne_zero
        fun_prop⟩
      map_add' := fun y z => by
        ext p
        change fderiv ℝ Φ (x, j p) (y + z, 0) = fderiv ℝ Φ (x, j p) (y, 0) + fderiv ℝ Φ (x, j p) (z, 0)
        rw [← map_add]; simp
      map_smul' := fun r y => by
        ext p
        change fderiv ℝ Φ (x, j p) (r • y, 0) = r • fderiv ℝ Φ (x, j p) (y, 0)
        rw [← map_smul]; simp }

lemma slice_deriv (j : C(K, E)) {Φ : V × E → ℝ} (h : ContDiff ℝ 1 Φ) (x : V) : HasFDerivAt (slice j Φ h.continuous) (sliceD j h x) x := by
  have c1 := h.continuous_fderiv one_ne_zero
  let Q : C(V, C(K, V × E →L[ℝ] ℝ)) := ContinuousMap.curry ⟨fun z : V × K => fderiv ℝ Φ (z.1, j z.2), by fun_prop⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have ev : ∀ᶠ z in 𝓝 x, ∀ p, ‖fderiv ℝ Φ (z, j p) - fderiv ℝ Φ (x, j p)‖ < c := by
    have := Metric.tendstoUniformly_iff.1 (ContinuousMap.tendsto_iff_tendstoUniformly.1 (Q.continuous.tendsto x)) c hc
    refine this.mono fun z hz p => ?_
    rw [← dist_eq_norm, dist_comm]; exact hz p
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 ev
  filter_upwards [Metric.ball_mem_nhds x r0] with y hy
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
  have d : ∀ z, HasFDerivAt (fun z : V => Φ (z, j p)) ((fderiv ℝ Φ (z, j p)).comp (ContinuousLinearMap.inl ℝ V E)) z := fun z =>
    ((h.differentiable one_ne_zero (z, j p)).hasFDerivAt).comp z (hasFDerivAt_prodMk_left z (j p))
  have b : ∀ z ∈ Metric.ball x r, ‖(fderiv ℝ Φ (z, j p)).comp (ContinuousLinearMap.inl ℝ V E) - (fderiv ℝ Φ (x, j p)).comp (ContinuousLinearMap.inl ℝ V E)‖ ≤ c := fun z hz => by
    rw [← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖fderiv ℝ Φ (z, j p) - fderiv ℝ Φ (x, j p)‖ * ‖ContinuousLinearMap.inl ℝ V E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (z, j p) - fderiv ℝ Φ (x, j p)‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ V E) (norm_nonneg _)
      _ ≤ c := by rw [mul_one]; exact (hr z hz p).le
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun z _ => (d z).hasFDerivWithinAt) b (Metric.mem_ball_self r0) hy

lemma slice_smooth (j : C(K, E)) (n : ℕ) : ∀ (Φ : V × E → ℝ) (h : ContDiff ℝ n Φ), ContDiff ℝ n (slice j Φ h.continuous) := by
  induction n with
  | zero =>
    intro Φ h
    have : Continuous (slice j Φ h.continuous) := (ContinuousMap.curry ⟨fun z : V × K => Φ (z.1, j z.2), by have := h.continuous; fun_prop⟩).continuous
    exact contDiff_zero.2 this
  | succ n ih =>
    intro Φ h
    have h' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) Φ := by exact_mod_cast h
    have h1 : ContDiff ℝ 1 Φ := h'.of_le (by simp)
    have g : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (slice j Φ h.continuous) := by
      refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (slice_deriv j h1 x).differentiableAt, fun e => absurd e (by simp), fun y => ?_⟩
      have s : ContDiff ℝ n fun z : V × E => fderiv ℝ Φ z (y, 0) := (h'.fderiv_right le_rfl).clm_apply contDiff_const
      have e : (fun x => fderiv ℝ (slice j Φ h.continuous) x y) = slice j (fun z : V × E => fderiv ℝ Φ z (y, 0)) s.continuous := by
        funext x
        rw [(slice_deriv j h1 x).fderiv]; rfl
      rw [e]
      exact ih _ s
    exact_mod_cast g

end slice

/-! ### Reflections that move a given point -/

/-- The reflection that takes `b` to `x`, if both have the same length. -/
noncomputable def rho (b x : E5) : E5 ≃ₗᵢ[ℝ] E5 := (ℝ ∙ (b - x))ᗮ.reflection

lemma rho_to {b x : E5} (h : ‖b‖ = ‖x‖) : rho b x b = x := Submodule.reflection_sub h

/-- `rho` as a linear map with an explicit formula. -/
noncomputable def rhoL (b x : E5) : E5 →L[ℝ] E5 := ContinuousLinearMap.id ℝ E5 - (2 / ‖b - x‖ ^ 2) • (innerSL ℝ (b - x)).smulRight (b - x)

lemma rho_eq (b x p : E5) : rho b x p = rhoL b x p := by
  unfold rho rhoL
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  change _ = p - (2 / ‖b - x‖ ^ 2) • (inner ℝ (b - x) p • (b - x))
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [neg_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 2
  push_cast; ring

lemma rhoL_smooth {n : WithTop ℕ∞} (b : E5) {x : E5} (h : b ≠ x) : ContDiffAt ℝ n (rhoL b) x := by
  have s : ContDiffAt ℝ n (fun x : E5 => b - x) x := contDiffAt_const.sub contDiffAt_id
  have q : ContDiffAt ℝ n (fun x : E5 => 2 / ‖b - x‖ ^ 2) x := contDiffAt_const.div (s.norm_sq ℝ) (by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity)
  have l : ContDiffAt ℝ n (fun x : E5 => innerSL ℝ (b - x)) x := (innerSL ℝ (E := E5)).contDiff.contDiffAt.comp x s
  exact contDiffAt_const.sub (q.smul (l.smulRight s))

/-! ### The operator with kernel `green` -/

/-- `∫ green(p, q) g(p) dp`. -/
noncomputable def gr (g : C(S4, ℝ)) (q : S4) : ℝ := ∫ p, green p q * g p ∂area

lemma sph_norm (p : S4) : ‖(p : E5)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2

lemma c_int (g : C(S4, ℝ)) : Integrable (fun p => g p) area := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma gr_int (g : C(S4, ℝ)) (q : S4) : Integrable (fun p => green p q * g p) area :=
  (green_one q).1.mul_bdd (c := ‖g‖) g.continuous.aestronglyMeasurable (ae_of_all _ fun p => g.norm_coe_le_norm p)

lemma green_turn (R : E5 ≃ₗᵢ[ℝ] E5) (p q : S4) : green (tm R p) (tm R q) = green p q := by
  unfold green
  change 1 / (4 * Real.pi ^ 2 * ‖R p - R q‖ ^ 2) = _
  rw [← map_sub, R.norm_map]

lemma gr_turn (R : E5 ≃ₗᵢ[ℝ] E5) (g : C(S4, ℝ)) (q : S4) : gr (turn R g) q = gr g (tm R q) := by
  unfold gr
  rw [← area_int R fun p => green p (tm R q) * g p]
  simp only [green_turn]; rfl

/-- The antipode. -/
noncomputable def anti (q : S4) : S4 := ⟨-(q : E5), by simp⟩

lemma anti_ne (q : S4) : (anti q : E5) ≠ q := fun h => by
  have h : -(q : E5) = q := h
  have a : (2 : ℝ) • (q : E5) = 0 := by rw [two_smul]; nth_rw 1 [← h]; simp
  have := sph_norm q
  rw [(smul_eq_zero.1 a).resolve_left two_ne_zero] at this; simp at this

lemma tm_rho (b q : S4) : tm (rho b q) b = q := Subtype.ext (rho_to (by rw [sph_norm, sph_norm]))

lemma gr_cont (g : C(S4, ℝ)) : Continuous (gr g) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have e : gr g = fun x : S4 => ∫ p, green p (anti q) * g (tm (rho (anti q) x) p) ∂area := by
    funext x
    have := gr_turn (rho (anti q) x) g (anti q)
    rw [tm_rho] at this
    exact this.symm
  rw [e]
  refine continuousAt_of_dominated (bound := fun p => green p (anti q) * ‖g‖) (Eventually.of_forall fun x => (gr_int (turn (rho (anti q) x) g) (anti q)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun p => ?_) ((green_one _).1.mul_const _) (ae_of_all _ fun p => ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (green_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (green_nonneg _ _)
  · refine continuousAt_const.mul (g.continuous.continuousAt.comp ?_)
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have c : ContinuousAt (fun x : S4 => rhoL (anti q) x (p : E5)) q :=
      ((rhoL_smooth (n := 0) (anti q : E5) (anti_ne q)).continuousAt.comp (f := fun x : S4 => (x : E5)) continuous_subtypeVal.continuousAt).clm_apply continuousAt_const
    exact c.congr (Eventually.of_forall fun x => (rho_eq _ _ _).symm)

lemma gr_const (c : ℝ) (q : S4) : ∫ p, green p q * c ∂area = c / 2 := by rw [integral_mul_const, (green_one q).2]; ring

/-- The operator `K`. -/
noncomputable def grC : C(S4, ℝ) →L[ℝ] C(S4, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨gr g, gr_cont g⟩
      map_add' := fun f g => by
        ext q
        change gr (f + g) q = gr f q + gr g q
        unfold gr
        rw [← integral_add (gr_int f q) (gr_int g q)]
        exact integral_congr_ae (ae_of_all _ fun p => mul_add _ _ _)
      map_smul' := fun r g => by
        ext q
        change gr (r • g) q = r * gr g q
        unfold gr
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p => mul_left_comm _ _ _) }
    (1 / 2) fun g => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
      change ‖gr g q‖ ≤ _
      refine (norm_integral_le_of_norm_le ((green_one q).1.mul_const ‖g‖) (ae_of_all _ fun p => ?_)).trans (by rw [integral_mul_const, (green_one q).2])
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (green_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (green_nonneg _ _)

/-- The integral, as an operator into the constants. -/
noncomputable def inC : C(S4, ℝ) →L[ℝ] C(S4, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ContinuousMap.const _ (∫ p, g p ∂area)
      map_add' := fun f g => by ext q; exact integral_add (c_int f) (c_int g)
      map_smul' := fun r g => by ext q; exact integral_const_mul r _ }
    (area.real Set.univ) fun g => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
      change ‖∫ p, g p ∂area‖ ≤ _
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun p => g.norm_coe_le_norm p)

/-- The lower bound of `2 green`. -/
noncomputable def mm : ℝ := 1 / (8 * Real.pi ^ 2)

lemma mm_pos : 0 < mm := by unfold mm; have := Real.pi_pos; positivity

lemma green_ne {p q : S4} (h : p ≠ q) : mm ≤ 2 * green p q := by
  have := Real.pi_pos
  have a : 0 < ‖(p : E5) - q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => h (Subtype.ext e))
  have b : ‖(p : E5) - q‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [sph_norm, sph_norm]; norm_num)
  unfold mm green
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖(p : E5) - q‖ ^ 2 ≤ 4 := by nlinarith
  nlinarith [pow_pos Real.pi_pos 2]

lemma area_pos : 0 < area.real Set.univ := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  exact Measure.toSphere_ne_zero (volume : Measure E5) (Measure.measure_univ_eq_zero.1 h)

/-- `S g = 2 K g - m ∫ g`. -/
noncomputable def sC : C(S4, ℝ) →L[ℝ] C(S4, ℝ) := (2 : ℝ) • grC - mm • inC

lemma sC_apply (g : C(S4, ℝ)) (q : S4) : sC g q = 2 * gr g q - mm * ∫ p, g p ∂area := rfl

open scoped Pointwise in
lemma pt_null (q : S4) : area {q} = 0 := by
  unfold area
  rw [Measure.toSphere_apply' _ (measurableSet_singleton q)]
  have s : (Set.Ioo (0 : ℝ) 1 • ((↑) '' ({q} : Set S4) : Set E5)) ⊆ ((ℝ ∙ (q : E5) : Submodule ℝ E5) : Set E5) := by
    rintro _ ⟨r, _, _, ⟨p, hp, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 hp]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  have t : (ℝ ∙ (q : E5) : Submodule ℝ E5) ≠ ⊤ := fun h => by
    have a := finrank_span_singleton (K := ℝ) (v := (q : E5)) fun h => by have := sph_norm q; rw [h] at this; simp at this
    rw [h, finrank_top] at a
    simp at a
  rw [measure_mono_null s (Measure.addHaar_submodule _ _ t), mul_zero]

lemma green_ge (q : S4) : ∀ᵐ p ∂area, mm ≤ 2 * green p q := by
  have : ∀ᵐ p ∂area, p ≠ q := by rw [ae_iff]; simpa using pt_null q
  exact this.mono fun p hp => green_ne hp

lemma sC_norm : ‖sC‖ < 1 := by
  have k : ∀ q : S4, Integrable (fun p => 2 * green p q - mm) area := fun q => ((green_one q).1.const_mul 2).sub (integrable_const _)
  have v : ∀ q : S4, ∫ p, (2 * green p q - mm) ∂area = 1 - area.real Set.univ * mm := fun q => by
    rw [integral_sub ((green_one q).1.const_mul 2) (integrable_const _), integral_const_mul, (green_one q).2, integral_const, smul_eq_mul]; norm_num
  have v0 : 0 ≤ 1 - area.real Set.univ * mm := by
    rw [← v po]; exact integral_nonneg_of_ae ((green_ge po).mono fun p hp => sub_nonneg.2 hp)
  refine (ContinuousLinearMap.opNorm_le_bound _ v0 fun g => ?_).trans_lt (by have := mul_pos area_pos mm_pos; linarith)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
  have e : sC g q = ∫ p, (2 * green p q - mm) * g p ∂area := by
    rw [sC_apply]; unfold gr
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((gr_int g q).const_mul 2) ((c_int g).const_mul mm)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [e, ← v q, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((k q).mul_const _) ((green_ge q).mono fun p hp => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hp)]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (sub_nonneg.2 hp)

/-! ### The solution operator -/

/-- `Λ = (1 - S)⁻¹ K`. -/
noncomputable def solC : C(S4, ℝ) →L[ℝ] C(S4, ℝ) := (↑(Units.oneSub sC sC_norm)⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * grC

lemma solC_eq (f : C(S4, ℝ)) : solC f - sC (solC f) = grC f := by
  have : (1 - sC) * solC = grC := (Units.oneSub sC sC_norm).mul_inv_cancel_left grC
  exact congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T f) this

lemma one_sub_inj {f g : C(S4, ℝ)} (h : f - sC f = g - sC g) : f = g := by
  have i : (↑(Units.oneSub sC sC_norm)⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * (1 - sC) = 1 := (Units.oneSub sC sC_norm).inv_mul
  have a := fun f => congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T f) i
  have b := congrArg (↑(Units.oneSub sC sC_norm)⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) h
  exact (a f).symm.trans (b.trans (a g))

lemma sC_turn (R : E5 ≃ₗᵢ[ℝ] E5) (g : C(S4, ℝ)) : sC (turn R g) = turn R (sC g) := by
  ext q
  change 2 * gr (turn R g) q - mm * ∫ p, g (tm R p) ∂area = 2 * gr g (tm R q) - mm * ∫ p, g p ∂area
  rw [gr_turn, area_int R fun p => g p]

/-- `Λ` commutes with orthogonal maps. -/
lemma solC_turn (R : E5 ≃ₗᵢ[ℝ] E5) (g : C(S4, ℝ)) : solC (turn R g) = turn R (solC g) := by
  apply one_sub_inj
  rw [solC_eq, sC_turn]
  have : turn R (solC g) - turn R (sC (solC g)) = turn R (solC g - sC (solC g)) := rfl
  rw [this, solC_eq]
  ext q
  exact gr_turn R g q

/-! ### Smoothness -/

/-- The inclusion of the sphere. -/
def inc : C(S4, E5) := ⟨fun p => p, continuous_subtypeVal⟩

/-- The restriction to the sphere. -/
def res (f : E5 → ℝ) (h : Continuous f) : C(S4, ℝ) := ⟨fun p => f p, h.comp continuous_subtypeVal⟩

/-- The point `x/|x|`. -/
noncomputable def nr (x : E5) (h : x ≠ 0) : S4 := ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

open Classical in
/-- The extension of a function on the sphere to `ℝ⁵`, of degree zero. -/
noncomputable def hx (g : C(S4, ℝ)) (x : E5) : ℝ := if h : x ≠ 0 then g (nr x h) else 0

lemma eval_smooth (b : S4) {n : ℕ} {Φ : (E5 →L[ℝ] E5) × E5 → ℝ} (h : ContDiff ℝ n Φ) : ContDiff ℝ n fun A : E5 →L[ℝ] E5 => solC (slice inc Φ h.continuous A) b := by
  have s : ContDiff ℝ n (slice inc Φ h.continuous) := slice_smooth inc n Φ h
  have t : ContDiff ℝ n fun g : C(S4, ℝ) => solC g b := ((ContinuousMap.evalCLM ℝ b).comp solC).contDiff
  exact t.comp s

lemma nr_smooth {n : ℕ} {x : E5} (h : x ≠ 0) : ContDiffAt ℝ n (fun y : E5 => ‖y‖⁻¹ • y) x := by
  have i : ContDiffAt ℝ n (fun y : E5 => ‖y‖⁻¹) x := (contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)
  exact i.smul contDiffAt_id

lemma rho_nr {n : ℕ} (b : E5) {x : E5} (h : x ≠ 0) (hb : b ≠ ‖x‖⁻¹ • x) : ContDiffAt ℝ n (fun y : E5 => rhoL b (‖y‖⁻¹ • y)) x := by
  have r : ContDiffAt ℝ n (rhoL b) (‖x‖⁻¹ • x) := rhoL_smooth b hb
  exact ContDiffAt.comp (f := fun y : E5 => ‖y‖⁻¹ • y) x r (nr_smooth h)

lemma hx_smooth {n : ℕ} {f : E5 → ℝ} (hf : ContDiff ℝ n f) {x : E5} (h : x ≠ 0) : ContDiffAt ℝ n (hx (solC (res f hf.continuous))) x := by
  obtain ⟨b, hb⟩ : ∃ b : S4, (b : E5) ≠ ‖x‖⁻¹ • x := ⟨anti (nr x h), anti_ne (nr x h)⟩
  have pf : ContDiff ℝ n fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2) := hf.comp (contDiff_fst.clm_apply contDiff_snd)
  set G : E5 → ℝ := fun y => solC (slice inc (fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2)) pf.continuous (rhoL b (‖y‖⁻¹ • y))) b
  have g : ContDiffAt ℝ n G x := by
    have r : ContDiffAt ℝ n (fun y : E5 => rhoL b (‖y‖⁻¹ • y)) x := rho_nr b h hb
    exact (eval_smooth b pf).contDiffAt.comp x r
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with y hy
  have hy : y ≠ 0 := hy
  have e : slice inc (fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2)) pf.continuous (rhoL b (‖y‖⁻¹ • y)) = turn (rho b (nr y hy)) (res f hf.continuous) := by
    ext p
    exact congrArg f (rho_eq _ _ _).symm
  change hx _ y = solC _ b
  rw [e, solC_turn, hx, dite_eq_left hy]
  change _ = solC (res f hf.continuous) (tm (rho b (nr y hy)) b)
  rw [tm_rho]

/-- The extension, cut off near the origin. -/
noncomputable def hc (g : C(S4, ℝ)) (x : E5) : ℝ := Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) * hx g x

lemma hc_sph (g : C(S4, ℝ)) (p : S4) : hc g p = g p := by
  have h : (p : E5) ≠ 0 := fun h => by have := sph_norm p; rw [h] at this; simp at this
  have e : nr p h = p := Subtype.ext (by change ‖(p : E5)‖⁻¹ • (p : E5) = p; rw [sph_norm, inv_one, one_smul])
  unfold hc hx
  rw [dite_eq_left h, e, sph_norm, Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

lemma hc_smooth {n : ℕ} {f : E5 → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (hc (solC (res f hf.continuous))) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases h : x = 0
  · subst h
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E5) (ε := 1 / 2) (by norm_num)] with y hy
    have : ‖y‖ < 1 / 2 := by simpa using hy
    unfold hc
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_mul]
  · refine ContDiffAt.mul ?_ (hx_smooth hf h)
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt

/-! ### `K` is injective -/

lemma gr_inj (g : C(S4, ℝ)) (h : ∀ q, gr g q = 0) (q : S4) : g q = 0 := by
  by_contra n
  -- a smooth bump near `q`, where `g` has the sign of `g q`
  have o : IsOpen {p : S4 | 0 < g q * g p} := isOpen_lt continuous_const (continuous_const.mul g.continuous)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 o q (by simpa using mul_self_pos.2 n)
  let β : ContDiffBump (q : E5) := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
  have βs : ContDiff ℝ 2 (β : E5 → ℝ) := β.contDiff
  let w : C(S4, ℝ) := ⟨fun p => -sphLap β p + 2 * β p, (lap_cont βs).neg.add (continuous_const.mul (βs.continuous.comp continuous_subtypeVal))⟩
  have pos : 0 < ∫ p : S4, g q * g p * β p ∂area := by
    have c : Continuous fun p : S4 => g q * g p * β p := (continuous_const.mul g.continuous).mul (βs.continuous.comp continuous_subtypeVal)
    have : area.IsOpenPosMeasure := by unfold area; infer_instance
    refine c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _) (fun p => ?_) (x := q) ?_
    · by_cases hp : p ∈ Metric.ball q r
      · exact mul_nonneg (le_of_lt (hr hp)) β.nonneg
      · have : β (p : E5) = 0 := β.zero_of_le_dist (not_lt.1 hp)
        change 0 ≤ g q * g p * β p
        rw [this, mul_zero]
    · have : β (q : E5) = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos r0).le)
      rw [this, mul_one]; exact mul_self_ne_zero.2 n
  -- but `∫ g β = ∫ (K g) (-Δβ + 2β) = 0`
  have I : Integrable (fun z : S4 × S4 => green z.1 z.2 * (g z.1 * w z.2)) (area.prod area) := by
    refine green_int.mul_bdd (c := ‖g‖ * ‖w‖) (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (w.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have z : ∫ y : S4, g y * β y ∂area = 0 := by
    have a : ∀ y : S4, g y * β y = ∫ p, green y p * (g y * w p) ∂area := fun y => by
      rw [← (green_all βs y).2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change g y * (green p y * w p) = green y p * (g y * w p)
      rw [green_symm]; ring
    simp only [a]
    rw [integral_integral_swap I]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    have : ∀ y, green y p * (g y * w p) = green y p * g y * w p := fun y => by ring
    simp only [this]
    rw [integral_mul_const]
    change gr g p * w p = 0
    rw [h, zero_mul]
  simp only [mul_assoc] at pos
  rw [integral_const_mul, z, mul_zero] at pos
  exact lt_irrefl _ pos

/-! ### The theorem -/

/-- **Every smooth function on the sphere is of the form `-Δ F + c`.** -/
theorem lap_onto {n : ℕ∞} (n2 : 2 ≤ n) {f : E5 → ℝ} (hf : ContDiff ℝ n f) : ∃ F : E5 → ℝ, ContDiff ℝ n F ∧ ∃ c : ℝ, ∀ p : S4, f p = -sphLap F p + c := by
  set f0 := res f hf.continuous with hf0
  set h := solC f0 with hh
  have s : ContDiff ℝ n (hc h) := contDiff_iff_forall_nat_le.2 fun m hm => hc_smooth (hf.of_le (by exact_mod_cast hm))
  have s2 : ContDiff ℝ 2 (hc h) := s.of_le (WithTop.coe_le_coe.2 n2)
  set c := 2 * (mm * ∫ p, h p ∂area) with hc'
  refine ⟨hc h, s, c, fun p => ?_⟩
  -- `d = (-Δ h + 2h) - (f + 2h - c)` is in the kernel of `K`
  let w : C(S4, ℝ) := ⟨fun p => -sphLap (hc h) p + 2 * hc h p, (lap_cont s2).neg.add (continuous_const.mul (s2.continuous.comp continuous_subtypeVal))⟩
  let d : C(S4, ℝ) := w - (f0 + (2 : ℝ) • h - ContinuousMap.const _ c)
  have k : ∀ q, gr d q = 0 := fun q => by
    have a : gr w q = h q := (green_all s2 q).2.trans (hc_sph h q)
    have b : h q - (2 * gr h q - mm * ∫ p, h p ∂area) = gr f0 q := congrArg (fun g : C(S4, ℝ) => g q) (solC_eq f0)
    have e : grC d q = grC w q - (grC f0 q + 2 * grC h q - grC (ContinuousMap.const _ c) q) := by
      simp only [d, map_sub, map_add, map_smul]; rfl
    have cc : grC (ContinuousMap.const _ c) q = c / 2 := gr_const c q
    change grC d q = 0
    rw [e, cc]
    change gr w q - (gr f0 q + 2 * gr h q - c / 2) = 0
    rw [a, ← b, hc']; ring
  have := gr_inj d k p
  change (-sphLap (hc h) p + 2 * hc h p) - (f p + 2 * h p - c) = 0 at this
  rw [hc_sph] at this
  linarith

end DSTriviality.S4
