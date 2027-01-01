import RealTime.WickCov
import RealTime.WickWave
import RealTime.WickTemp
import RealTime.WickTest

/-!
# The field operators on de Sitter and anti-de Sitter space

`curved_field`: for every theory as in `Particle` and `FreeTheory` with a two-point function that solves the Klein–Gordon equation there are field operators as in `CurvedField`.  Nothing else is used of the theory.
-/

open Filter Topology FlatTriviality MeasureTheory
open scoped Matrix ComplexConjugate Distributions BoundedContinuousFunction

namespace RealTime.Wick

open DSTriviality.Mink

variable {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}

lemma form_sub (S : Space) (X Y : Fin 5 → ℝ) : form S (X - Y) (X - Y) = form S (Y - X) (Y - X) := by simp only [form, Pi.sub_apply]; ring

/-- Two vectors `w f`, `w g` are equal if their inner products with the vectors of the complex points are. -/
lemma w_ext (P : Particle S W Δ E k w U q) {x y : K} (h : ∀ Z, Tube S Z → inner ℂ (k Z) x = inner ℂ (k Z) y) : x = y := by
  refine P.k_dense.eq_of_inner_right (𝕜 := ℂ) fun v hv => ?_
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨Z, hZ, rfl⟩ := hv; exact h Z hZ
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c a _ ha => rw [inner_smul_left, inner_smul_left, ha]

/-- Only the values on the hyperboloid matter. -/
lemma w_surface (P : Particle S W Δ E k w U q) {f g : TestFn} (h : ∀ X, Pt S X → f.1 X = g.1 X) : w f = w g := w_ext P fun Z hZ => by
  rw [(P.w_inner f Z hZ).2, (P.w_inner g Z hZ).2]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt S] with X hX
  rw [h X hX]

/-- The Klein–Gordon equation for the one-particle vectors. -/
lemma w_kg (kg : KleinGordon S W) (P : Particle S W Δ E k w U q) (f : TestFn) : w (dAl S f - (2 * S.sgn) • f) = 0 := by
  have a : w (dAl S f) = ((2 * S.sgn : ℝ) : ℂ) • w f := w_ext P fun Z hZ => by
    rw [inner_smul_right, (P.w_inner _ Z hZ).2, (P.w_inner f Z hZ).2, wave_int kg hZ f]
  have b : w (dAl S f) = w (dAl S f - (2 * S.sgn) • f) + w ((2 * S.sgn) • f) := by rw [← P.w_add, sub_add_cancel]
  rw [P.w_smul, a] at b
  exact (add_eq_right.1 b.symm)

/-- At spacelike separation the two-point function is real. -/
lemma w_real (P : Particle S W Δ E k w U q) {f g : TestFn} (h : Apart S f g) : (inner ℂ (w f) (w g)).im = 0 := by
  have h' : Apart S g f := fun X hX Y hY pX pY => by rw [form_sub]; exact h Y hY X hX pY pX
  have e : inner ℂ (w f) (w g) = inner ℂ (w g) (w f) := by
    have : SFinite (vol S) := by unfold vol; infer_instance
    rw [P.w_apart f g h, P.w_apart g f h', ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show form S z.2 z.1 = form S z.1 z.2 by unfold form; ring, mul_comm (f.1 z.2)]
  rw [← inner_conj_symm] at e
  have := congrArg Complex.im e
  rw [Complex.conj_im] at this
  rw [← inner_conj_symm, Complex.conj_im]
  linarith

/-! ### Continuity in the test function -/

/-- `toTest` as a linear map. -/
noncomputable def toTestL (B : TopologicalSpace.Compacts (Fin 5 → ℝ)) : 𝓓_{B}(Fin 5 → ℝ, ℝ) →ₗ[ℝ] TestFn where
  toFun := toTest
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The vectors `w f` depend continuously on the test function**, for supports in a fixed compact set. -/
theorem w_cont (kg : KleinGordon S W) (P : Particle S W Δ E k w U q) (B : TopologicalSpace.Compacts (Fin 5 → ℝ)) : Continuous fun f : 𝓓_{B}(Fin 5 → ℝ, ℝ) => w (toTest f) := by
  refine weak_cont (fun f : 𝓓_{B}(Fin 5 → ℝ, ℝ) => w (toTest f)) (fun f g => P.w_add (toTest f) (toTest g)) (fun c f => P.w_smul c (toTest f)) P.k_dense ?_
  rintro _ ⟨Z, hZ, rfl⟩
  set u : (Fin 5 → ℝ) → ℂ := fun X => W (formC S (real X) (bar Z)) with hu
  have uc : ContinuousOn u (hyp S) := W_cont kg hZ
  obtain ⟨C, hC⟩ := (B.isCompact.inter_right (hyp_closed S)).exists_bound_of_continuousOn (uc.mono Set.inter_subset_right)
  have i : IntegrableOn (fun X => ‖u X‖) B (vol S) := by
    have m : Integrable ((B : Set (Fin 5 → ℝ)).indicator fun _ => |C|) (vol S) := (integrable_indicator_iff B.isCompact.measurableSet).2 (integrableOn_const (vol_fin S B.isCompact).ne)
    have m' : IntegrableOn (fun _ => |C|) (B : Set (Fin 5 → ℝ)) (vol S) := (integrable_indicator_iff B.isCompact.measurableSet).1 m
    refine Integrable.mono' m' (meas_on uc).restrict.norm ?_
    filter_upwards [ae_restrict_mem B.isCompact.measurableSet, ae_restrict_of_ae (vol_pt S)] with X hX pX
    rw [norm_norm]; exact (hC X ⟨hX, pX⟩).trans (le_abs_self C)
  set I := ∫ X in (B : Set (Fin 5 → ℝ)), ‖u X‖ ∂vol S with hI
  have bd : ∀ f g : 𝓓_{B}(Fin 5 → ℝ, ℝ), ‖inner ℂ (k Z) (w (toTest f)) - inner ℂ (k Z) (w (toTest g))‖ ≤ ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (f - g)‖ * I := fun f g => by
    have e : inner ℂ (k Z) (w (toTest f)) - inner ℂ (k Z) (w (toTest g)) = ∫ X in (B : Set (Fin 5 → ℝ)), ((f - g) X : ℂ) * u X ∂vol S := by
      rw [(P.w_inner _ Z hZ).2, (P.w_inner _ Z hZ).2, ← integral_sub (P.w_inner _ Z hZ).1 (P.w_inner _ Z hZ).1, setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => by
        rw [(f - g).zero_on_compl hX]; simp]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      change (f X : ℂ) * u X - (g X : ℂ) * u X = ((f X - g X : ℝ) : ℂ) * u X
      push_cast; ring
    rw [e, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i.const_mul _) (ae_of_all _ fun X => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (f - g)).norm_coe_le_norm X) (norm_nonneg _)
  refine continuous_iff_continuousAt.2 fun g => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => bd f g) ?_
  have c : Continuous fun f : 𝓓_{B}(Fin 5 → ℝ, ℝ) => ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (f - g)‖ * I :=
    (((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).continuous.comp (continuous_id.sub continuous_const)).norm).mul continuous_const
  have z : ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (g - g)‖ * I = 0 := by rw [sub_self, map_zero, norm_zero, zero_mul]
  have := c.tendsto g
  rw [z] at this
  exact this

/-! ### Decay -/

lemma trans_isom (S : Space) (a : ℝ) : Isom S (trans S a) := by
  cases S
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [trans, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> ring
    · change 0 < trans .dS a 0 0; simp [trans]; positivity
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [trans, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> ring
    · change 0 < trans .adS a 0 0 * trans .adS a 4 4 - trans .adS a 0 4 * trans .adS a 4 0; simp [trans]; positivity

/-- A quadratic polynomial tends to infinity. -/
lemma quad_inf {c₀ c₁ c₂ : ℂ} (h : c₂ ≠ 0) : Tendsto (fun a : ℝ => c₀ + a * c₁ + (a : ℂ) ^ 2 * c₂) atTop (Bornology.cobounded ℂ) := by
  have i : Tendsto (fun a : ℝ => ((a : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have l : Tendsto (fun a : ℝ => c₀ * ((a : ℂ)⁻¹) ^ 2 + c₁ * (a : ℂ)⁻¹ + c₂) atTop (𝓝 c₂) := by
    have := (((i.pow 2).const_mul c₀).add (i.const_mul c₁)).add_const c₂
    simpa using this
  have s : Tendsto (fun a : ℝ => a ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  refine tendsto_norm_atTop_iff_cobounded.1 ?_
  refine (s.atTop_mul_pos (norm_pos_iff.2 h) l.norm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have n : (a ^ 2 : ℝ) = ‖(a : ℂ) ^ 2‖ := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [n, ← norm_mul]
  congr 1
  field_simp

lemma trans_form (S : Space) (Z V : Fin 5 → ℂ) : ∃ c₀ c₁ : ℂ, ∀ a : ℝ, formC S (mv (trans S a) Z) (bar V) = c₀ + a * c₁ + (a : ℂ) ^ 2 * (-(lc S Z * conj (lc S V)) / 2) := by
  cases S
  · refine ⟨formC .dS Z (bar V), (Z 0 + Z 4) * conj (V 1) - Z 1 * (conj (V 0) + conj (V 4)), fun a => ?_⟩
    simp [formC, mv, trans, bar, lc, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Space.sgn]; ring
  · refine ⟨formC .adS Z (bar V), (Z 3 + Z 4) * conj (V 1) - Z 1 * (conj (V 3) + conj (V 4)), fun a => ?_⟩
    simp [formC, mv, trans, bar, lc, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Space.sgn]; ring

/-- **Decay of the matrix elements** of the translations in the one-particle space. -/
theorem w_decay (hW : Tendsto W (Bornology.cobounded ℂ) (𝓝 0)) (P : Particle S W Δ E k w U q) (χ φ : K) : Tendsto (fun a : ℝ => inner ℂ χ (U (trans S a) φ)) atTop (𝓝 0) := by
  have un : ∀ a x, ‖U (trans S a) x‖ = ‖x‖ := fun a x => by
    rw [@norm_eq_sqrt_re_inner ℂ, P.U_unitary _ (trans_isom S a), ← @norm_eq_sqrt_re_inner ℂ]
  have kk : ∀ V Z, Tube S V → Tube S Z → Tendsto (fun a : ℝ => inner ℂ (k V) (U (trans S a) (k Z))) atTop (𝓝 0) := fun V Z hV hZ => by
    obtain ⟨c₀, c₁, h⟩ := trans_form S Z V
    refine (hW.comp (quad_inf (c₀ := c₀) (c₁ := c₁) (c₂ := -(lc S Z * conj (lc S V)) / 2) ?_)).congr fun a => ?_
    · exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (lc_ne hZ) ((map_ne_zero _).2 (lc_ne hV)))) two_ne_zero
    · have u := P.U_k _ Z (trans_isom S a) hZ
      rw [u.2, P.k_inner V _ hV u.1, h a]; rfl
  have s1 : ∀ V, Tube S V → ∀ φ, Tendsto (fun a : ℝ => inner ℂ (k V) (U (trans S a) φ)) atTop (𝓝 0) := fun V hV φ => by
    have c : IsClosed {φ | Tendsto (fun a : ℝ => inner ℂ (k V) (U (trans S a) φ)) atTop (𝓝 0)} := closed_lim (C := ‖k V‖) fun a x x' => by
      rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [un])
    refine closure_minimal (fun x hx => ?_) c (P.k_dense φ)
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨Z, hZ, rfl⟩ := hx; exact kk V Z hV hZ
    | zero => simp
    | add x y _ _ hx hy => simpa only [Set.mem_ofPred_eq, map_add, inner_add_right, add_zero] using Tendsto.add hx hy
    | smul c x _ hx => simpa only [Set.mem_ofPred_eq, map_smul, inner_smul_right, mul_zero] using Tendsto.const_mul c hx
  have c : IsClosed {χ | Tendsto (fun a : ℝ => inner ℂ χ (U (trans S a) φ)) atTop (𝓝 0)} := closed_lim (C := ‖φ‖) fun a x x' => by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [un, mul_comm])
  refine closure_minimal (fun x hx => ?_) c (P.k_dense χ)
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨V, hV, rfl⟩ := hx; exact s1 V hV φ
  | zero => simp
  | add x y _ _ hx hy => simpa only [Set.mem_ofPred_eq, inner_add_left, add_zero] using Tendsto.add hx hy
  | smul c x _ hx => simpa only [Set.mem_ofPred_eq, inner_smul_left, mul_zero] using Tendsto.const_mul (conj c) hx

/-! ### The field -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}

/-- **The field operators on the curved spaces.** -/
theorem curved_field (kg : KleinGordon S W) (hW : Tendsto W (Bornology.cobounded ℂ) (𝓝 0)) (P : Particle S W Δ E k w U q) (T : FreeTheory S E w U q e Γ Φ) :
    ∃ (D : Submodule ℂ H) (φ : TestFn → D →ₗ[ℂ] D) (Ω₀ : D), CurvedField S w Γ Φ (e 0) D φ Ω₀ := by
  have F : Fock e := ⟨T.e_inner, T.e_dense⟩
  have hΦ : ∀ f, Φ f = Wey e (Complex.I • w f) := fun f => F.ext fun ψ => by
    rw [T.Φ_e, Wey_e F, norm_smul, Complex.norm_I, one_mul]
  have hΓ : ∀ Λ, Isom S Λ → Γ Λ = Gam e (U Λ) := fun Λ h => F.ext fun ψ => by rw [T.Γ_e Λ h, Gam_e F (P.U_unitary Λ h)]
  have ops := field_ops F w P.w_add P.w_smul hΦ T.Φ_cyclic
  refine ⟨dom F w, fld F w, vcD F w, ops, fun f g h => ?_, fun Λ hΛ x hx => ?_, fun Λ f f' hΛ c x y hxy => ?_, fun Λ l l' hΛ h => ?_, fun f g h => fld_comm F (w_real P h),
    fun f => fld_zero F (w_kg kg P f), fun B x => (ph_cont F x).comp (w_cont kg P B),
    fun B => tempered_of ops (toTestL B) (((w_cont kg P B).comp continuous_fst).inner ((w_cont kg P B).comp continuous_snd)), trans_isom S, fun l m m' hm => ?_⟩
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have a : inc F w (fld F w f x) = inc F w (fld F w g x) := by rw [inc_fld, inc_fld, w_surface P h]
    exact congrArg (fun z : fin e => (z : H)) a
  · rw [hΓ Λ hΛ]
    exact Gam_dom F (P.U_unitary Λ hΛ) (fun f => (P.carried Λ f hΛ).imp fun f' c => P.cov Λ f f' hΛ c) hx
  · rw [hΓ Λ hΛ] at hxy ⊢
    exact Gam_fld F (P.U_unitary Λ hΛ) (P.cov Λ f f' hΛ c) hxy
  · exact wm_inv F (P.U_unitary Λ hΛ) (h.imp fun f f' c => P.cov Λ f f' hΛ c)
  · exact wm_cluster F (fun a => P.U_unitary _ (trans_isom S a)) (w_decay hW P) l m fun a => (hm a).imp fun f f' c => P.cov _ f f' (trans_isom S a) c

/-- `Continues` with the field operators added. -/
theorem continues_field {Z : Set (ℕ → E.T → ℂ)} (h : Continues S W Δ E) (hW : Tendsto W (Bornology.cobounded ℂ) (𝓝 0))
    (hZ : ∀ z ∈ Z, ∀ f g, E.pos f → E.pos g → Tendsto (fun n => z n (g - E.refl f)) atTop (𝓝 (Real.exp (-(E.cov (g - E.refl f) (g - E.refl f)) / 2)))) : ContinuesField S W Δ E Z := by
  obtain ⟨kg, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, T⟩ := h
  exact ⟨kg, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, T, curved_field kg hW P T, fun z hz f g hf hg => by rw [T.rec_inner f g hf hg]; exact hZ z hz f g hf hg⟩

end RealTime.Wick
