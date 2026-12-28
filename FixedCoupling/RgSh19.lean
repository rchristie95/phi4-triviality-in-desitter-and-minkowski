import FixedCoupling.RgSh18
import FixedCoupling.RgShDef3

/-!
# Package S2', part 2: the score identity with a smooth cut-off

`sh1_score_cut` : the identity for `GΘ`, `G` any `C¹` function (no bound of its growth), `Θ` a cut-off; `sh1_lemma2` : Lemma 2 of `annulus.md`, for `K u = δ_x - J`.
`sh1_score_log` : only the values of `log Z` on an open set that contains the closed support of `Θ` enter.
`sh1_Typ_cut` : the cut-off for the typical fields: `1` on `sh_Typ E m M g`, support in `sh_Typ E m (4M) g` (the size `u` is doubled).
`sh1_score_last` : all of this for the coarse field after the last step: `D log Z₁ = -DV₁ + DQ + DE` under the integral.
-/
open MeasureTheory Filter Topology
open scoped ContDiff Matrix NNReal
namespace Rg

section
variable {V : Type} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} {Z G Θ : (V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- Continuous functions with compact support are integrable for `sh_coarse`. -/
lemma sh1_coarse_int (Z1 : Continuous Z) {F : (V → ℝ) → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) : Integrable F (sh_coarse K Z) := by
  unfold sh_coarse
  have c : Continuous fun χ : V → ℝ => Real.exp (-(χ ⬝ᵥ K.mulVec χ) / 2) * Z χ / ∫ ψ, Real.exp (-(ψ ⬝ᵥ K.mulVec ψ) / 2) * Z ψ := by
    have : Continuous fun χ : V → ℝ => χ ⬝ᵥ K.mulVec χ := by simp only [dotProduct, Matrix.mulVec]; fun_prop
    fun_prop
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := (volume : Measure (V → ℝ))) c
  exact hF.integrable_of_hasCompactSupport hc

variable (hK : K.IsSymm) (Z0 : ∀ χ, 0 < Z χ) (Z1 : ContDiff ℝ 1 Z) (hΘ : ContDiff ℝ 1 Θ) (cΘ : HasCompactSupport Θ) (hG : ContDiff ℝ 1 G)
include hK Z0 Z1 hΘ cΘ hG

/-- **Score identity with a cut-off.** -/
theorem sh1_score_cut (u : V → ℝ) : ∫ χ, (χ ⬝ᵥ K.mulVec u) * (G χ * Θ χ) ∂sh_coarse K Z =
    ∫ χ, fderiv ℝ G χ u * Θ χ ∂sh_coarse K Z + ∫ χ, G χ * fderiv ℝ Θ χ u ∂sh_coarse K Z + ∫ χ, G χ * Θ χ * (fderiv ℝ Z χ u / Z χ) ∂sh_coarse K Z := by
  rw [sh_score V K hK Z Z0 Z1 u (fun χ => G χ * Θ χ) (hG.mul hΘ) cΘ.mul_left]
  congr 1
  have d : ∀ χ, fderiv ℝ (fun χ => G χ * Θ χ) χ u = fderiv ℝ G χ u * Θ χ + G χ * fderiv ℝ Θ χ u := fun χ => by
    have h : HasFDerivAt (fun χ => G χ * Θ χ) (G χ • fderiv ℝ Θ χ + Θ χ • fderiv ℝ G χ) χ := (hG.differentiable one_ne_zero χ).hasFDerivAt.mul (hΘ.differentiable one_ne_zero χ).hasFDerivAt
    rw [h.fderiv]
    change G χ * fderiv ℝ Θ χ u + Θ χ * fderiv ℝ G χ u = _
    ring
  simp only [d]
  have g' : Continuous fun χ => fderiv ℝ G χ u := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have t' : Continuous fun χ => fderiv ℝ Θ χ u := (hΘ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_add (sh1_coarse_int Z1.continuous (g'.mul hΘ.continuous) cΘ.mul_left) (sh1_coarse_int Z1.continuous (hG.continuous.mul t') (cΘ.fderiv_apply (𝕜 := ℝ) u).mul_left)

/-- **Lemma 2 of `annulus.md`**: `K u = δ_x - J` gives `⟨χ(x) GΘ⟩ = ⟨χ(J) GΘ⟩ + ⟨∂_u(GΘ)⟩ + ⟨GΘ ∂_u log Z⟩`. -/
theorem sh1_lemma2 {u J : V → ℝ} {x : V} (hu : ∀ y, K.mulVec u y = (if y = x then 1 else 0) - J y) : ∫ χ, χ x * (G χ * Θ χ) ∂sh_coarse K Z =
    ∫ χ, (∑ y, J y * χ y) * (G χ * Θ χ) ∂sh_coarse K Z + ∫ χ, fderiv ℝ G χ u * Θ χ ∂sh_coarse K Z + ∫ χ, G χ * fderiv ℝ Θ χ u ∂sh_coarse K Z
      + ∫ χ, G χ * Θ χ * (fderiv ℝ Z χ u / Z χ) ∂sh_coarse K Z := by
  have s := sh1_score_cut hK Z0 Z1 hΘ cΘ hG u
  have e : ∀ χ : V → ℝ, (χ ⬝ᵥ K.mulVec u) * (G χ * Θ χ) = χ x * (G χ * Θ χ) - (∑ y, J y * χ y) * (G χ * Θ χ) := fun χ => by
    have : χ ⬝ᵥ K.mulVec u = χ x - ∑ y, J y * χ y := by
      simp only [dotProduct, hu, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [this]; ring
  have c := hG.continuous.mul hΘ.continuous
  have i1 : Integrable (fun χ : V → ℝ => χ x * (G χ * Θ χ)) (sh_coarse K Z) := sh1_coarse_int Z1.continuous ((continuous_apply x).mul c) (cΘ.mul_left (f := G)).mul_left
  have i2 : Integrable (fun χ : V → ℝ => (∑ y, J y * χ y) * (G χ * Θ χ)) (sh_coarse K Z) :=
    sh1_coarse_int Z1.continuous ((by fun_prop : Continuous fun χ : V → ℝ => ∑ y, J y * χ y).mul c) (cΘ.mul_left (f := G)).mul_left
  simp only [e] at s
  rw [integral_sub i1 i2] at s
  linarith

omit [DecidableEq V] hK Z1 hΘ cΘ hG in
/-- Only `log Z` near the support of `Θ` enters. -/
theorem sh1_score_log {μ : Measure (V → ℝ)} (Z2 : Differentiable ℝ Z) {U : Set (V → ℝ)} (hU : IsOpen U) (sU : tsupport Θ ⊆ U) {L : (V → ℝ) → ℝ} (hL : ∀ χ ∈ U, Real.log (Z χ) = L χ) (u : V → ℝ) :
    ∫ χ, G χ * Θ χ * (fderiv ℝ Z χ u / Z χ) ∂μ = ∫ χ, G χ * Θ χ * fderiv ℝ L χ u ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun χ => ?_)
  dsimp only
  by_cases h : χ ∈ tsupport Θ
  · have e : (fun χ => Real.log (Z χ)) =ᶠ[𝓝 χ] L := by filter_upwards [hU.mem_nhds (sU h)] with y hy using hL y hy
    have d : HasFDerivAt (fun χ => Real.log (Z χ)) ((Z χ)⁻¹ • fderiv ℝ Z χ) χ := (Z2 χ).hasFDerivAt.log (Z0 χ).ne'
    rw [← e.fderiv_eq, d.fderiv]
    change _ = G χ * Θ χ * ((Z χ)⁻¹ * fderiv ℝ Z χ u)
    rw [div_eq_inv_mul]
  · rw [image_eq_zero_of_notMem_tsupport h]; ring
end

/-! ### The typical fields -/

lemma sh1_u_four (M g : ℝ) : sh_u (4 * M) g = 2 * sh_u M g := by
  unfold sh_u
  rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The cut-off for the typical fields.** The constant does not depend on the system, `m`, `M`, `g`. -/
theorem sh1_Typ_cut : ∃ C : ℝ, 0 < C ∧ ∀ (E : fl_Par) (m : ℕ) (M g : ℝ), 0 < M → 0 < g → g < 1 → ∃ Θ : E.Fld → ℝ,
    sh1_Cut (sh_Ph E m (sh_u M g / sh_S E m)) C Θ ∧ (∀ χ ∈ sh_Typ E m M g, Θ χ = 1) ∧ tsupport Θ ⊆ sh_Typ E m (4 * M) g := by
  obtain ⟨C, C0, H⟩ := sh1_cut
  refine ⟨C, C0, fun E m M g M0 g0 g1 => ?_⟩
  have u0 : 0 < sh_u M g := Real.sqrt_pos.2 (mul_pos M0 (Real.log_pos ((one_lt_inv₀ g0).2 g1)))
  have S0 : 0 < sh_S E m := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne E.L))) _
  have h0 : 0 < sh_u M g / sh_S E m := div_pos u0 S0
  have hh : (sh_u M g / sh_S E m).toNNReal ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  obtain ⟨Θ, hΘ⟩ := H E.Site (sh_Ph E m (sh_u M g / sh_S E m)) ((sh_u M g / sh_S E m).toNNReal : ℝ) fun χ x => norm_abs_le_Phi hh _ χ x
  refine ⟨Θ, hΘ, fun χ h => hΘ.one χ (le_of_lt h), fun χ h => ?_⟩
  have h2 := hΘ.supp χ h
  have e : sh_u (4 * M) g / sh_S E m = 2 * (sh_u M g / sh_S E m) := by rw [sh1_u_four]; ring
  change sh_Ph E m (sh_u (4 * M) g / sh_S E m) χ < 1
  rw [e]
  have hh2 : (2 * (sh_u M g / sh_S E m)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have k := norm_Phi_le (d := 4) (M := E.L ^ E.N) hh2 hh (le_refl ((E.L ^ (E.J + m) : ℕ) : ℝ≥0)) E.q.P χ
  rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at k
  have q : (((sh_u M g / sh_S E m).toNNReal / (2 * (sh_u M g / sh_S E m)).toNNReal : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, Real.coe_toNNReal _ (by positivity)]; field_simp
  rw [q] at k
  exact lt_of_le_of_lt k (by change 1 / 2 * sh_Ph E m (sh_u M g / sh_S E m) χ < 1; linarith)

/-- **The score identity for the coarse field after the last step**, on typical fields. The last step is used with `4M` in place of `M`. -/
theorem sh1_score_last {E : fl_Par} {m : ℕ} {C C₀ M g : ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ} (H : sh_LastStep' E m C (4 * M) g V₀ V K QW Q3 EY)
    {Θ : E.Fld → ℝ} (hΘ : sh1_Cut (sh_Ph E m (sh_u M g / sh_S E m)) C₀ Θ) (sΘ : tsupport Θ ⊆ sh_Typ E m (4 * M) g) {k : Matrix E.Site E.Site ℝ} (hk : k.IsSymm) {G : E.Fld → ℝ} (hG : ContDiff ℝ 1 G)
    {u J : E.Site → ℝ} {x : E.Site} (hu : ∀ y, k.mulVec u y = (if y = x then 1 else 0) - J y) :
    let μ := sh_coarse k (sh_Z1 E m V K)
    ∫ χ, χ x * (G χ * Θ χ) ∂μ = ∫ χ, (∑ y, J y * χ y) * (G χ * Θ χ) ∂μ + ∫ χ, fderiv ℝ G χ u * Θ χ ∂μ + ∫ χ, G χ * fderiv ℝ Θ χ u ∂μ
      + ∫ χ, G χ * Θ χ * fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ u ∂μ := by
  intro μ
  have Z1 : ContDiff ℝ 1 (sh_Z1 E m V K) := H.smooth.of_le (by norm_cast)
  obtain ⟨c, hc⟩ := H.log_eq
  rw [sh1_lemma2 hk H.pos Z1 (hΘ.smooth.of_le (by norm_cast)) hΘ.comp hG hu,
    sh1_score_log H.pos (Z1.differentiable one_ne_zero) (sh_Typ_ok E m (4 * M) g).1 sΘ (L := fun χ => c + (-sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ)) (fun χ h => by
      rw [hc χ h]; unfold sh_Q sh_EE; ring) u]
  simp only [fderiv_const_add]
  rfl
end Rg
