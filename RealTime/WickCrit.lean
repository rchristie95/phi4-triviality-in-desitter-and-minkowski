import RealTime.WickCurvField
import RealTime.WickModels
import DSTriviality.BridgeCurved

/-!
# From the lattice to the field operators on de Sitter and anti-de Sitter space
-/

open Filter Topology MeasureTheory FlatTriviality
open scoped ComplexConjugate

namespace RealTime.Wick

open DSTriviality.Mink

variable {ρ : Measure ℝ}

/-! ### The two-point functions vanish at infinity -/

lemma inv_inf (c : ℂ) : Tendsto (fun b : ℂ => (b - c)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  have t : Tendsto (fun b : ℂ => b - c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun b => ?_) (tendsto_atTop_add_const_right _ (-‖c‖) tendsto_norm_cobounded_atTop))
    have := norm_sub_norm_le b c
    linarith
  exact tendsto_inv₀_cobounded.comp t

lemma wDS_inf : Tendsto wDS (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := (inv_inf 1).const_mul (-(1 / (8 * Real.pi ^ 2)) / ((∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ) : ℂ))
  rw [mul_zero] at h
  refine h.congr fun b => ?_
  unfold wDS
  rw [show (b - 1)⁻¹ = -(1 - b)⁻¹ by rw [← inv_neg, neg_sub]]
  generalize 1 - b = u
  ring

lemma ne_inf (c : ℂ) : ∀ᶠ b in Bornology.cobounded ℂ, b - c ≠ 0 := by
  filter_upwards [Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := c))] with b hb
  exact sub_ne_zero.2 fun h => hb h

lemma w1_inf : Tendsto w1 (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := ((inv_inf 1).add (inv_inf (-1))).const_mul (-(1 / (8 * Real.pi ^ 2)) / ((unit : ℝ) : ℂ))
  rw [add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [ne_inf 1, ne_inf (-1)] with b n1 n2
  have n3 : b ^ 2 - 1 ≠ 0 := by rw [show b ^ 2 - 1 = (b - 1) * (b - -1) by ring]; exact mul_ne_zero n1 n2
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold w1
  rw [div_eq_mul_inv _ ((unit : ℝ) : ℂ), div_eq_mul_inv _ ((unit : ℝ) : ℂ)]
  rw [show (b - 1)⁻¹ + (b - -1)⁻¹ = 2 * b / (b ^ 2 - 1) by field_simp; ring]
  field_simp; ring

lemma w2_inf : Tendsto w2 (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := ((inv_inf 1).sub (inv_inf (-1))).const_mul (1 / (8 * Real.pi ^ 2) / ((unit : ℝ) : ℂ))
  rw [sub_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [ne_inf 1, ne_inf (-1)] with b n1 n2
  have n3 : b ^ 2 - 1 ≠ 0 := by rw [show b ^ 2 - 1 = (b - 1) * (b - -1) by ring]; exact mul_ne_zero n1 n2
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold w2
  rw [div_eq_mul_inv _ ((unit : ℝ) : ℂ), div_eq_mul_inv _ ((unit : ℝ) : ℂ)]
  rw [show (b - 1)⁻¹ - (b - -1)⁻¹ = 2 / (b ^ 2 - 1) by field_simp; ring]
  field_simp; ring

lemma wHalf_inf : Tendsto wHalf (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := (w1_inf.add w2_inf).div_const 2
  rw [add_zero, zero_div] at h
  exact h

/-! ### The theorems -/

/-- **From the lattice to the field operators on de Sitter space.** -/
theorem crit_de_sitter (ok : LatOK ρ) (C : SphereFree ρ) : CritDeSitter ρ := by
  obtain ⟨ex, E, d, h⟩ := C
  refine ⟨ex, E, d, fun J hJ a a0 ha hE μ hμ => sphere_moments ok hJ a0 ha hμ (h J hJ a a0 ha hE μ hμ), continues_field de_sitter_free wDS_inf ?_⟩
  rintro z ⟨J, hJ, a, a0, ha, hE, μ, hμ, rfl⟩ f g _ _
  exact h J hJ a a0 ha hE μ hμ _

/-- **From the lattice to the field operators on anti-de Sitter space.** -/
theorem crit_anti_de_sitter {K : ℝ → ℝ → Site → Site → ℝ} (ok : LatOK ρ) (C : AdsConf ρ K) : CritAntiDeSitter ρ := by
  obtain ⟨ex, E, d, h⟩ := C
  obtain ⟨A0, A1, A2⟩ := anti_de_sitter_free
  have ins : ∀ {f g : (Fin 4 → ℝ) → ℝ}, Inside f → Inside g → Inside (g - fun x => f (Function.update x 0 (-x 0))) := fun hf hg => inside_sub hg (inside_tr hf)
  have i0 : Inside (0 : (Fin 4 → ℝ) → ℝ) := ⟨continuous_const, HasCompactSupport.zero, by simp⟩
  have T0 : ∀ S L φ, TA S L 0 φ = 0 := fun S L φ => by simp [TA]
  have c0 : ∀ g, covH g 0 0 = 0 := fun g => by simp [covH, dens]
  refine ⟨ex, E, d, fun J hJ L hL hE μ hμ => ⟨half_moments ok hJ hL hμ (h J hJ L hL hE μ hμ).1, parts_moments ok hJ hL hμ (h J hJ L hL hE μ hμ).2.1⟩, continues_field A0 wHalf_inf ?_, continues_field A1 w1_inf ?_, continues_field A2 w2_inf ?_⟩
  · rintro z ⟨J, hJ, L, hL, hE, μ, hμ, rfl⟩ f g hf hg
    exact (h J hJ L hL hE μ hμ).1 _ (ins hf.1 hg.1)
  · rintro z ⟨J, hJ, L, hL, hE, μ, hμ, rfl⟩ f g hf hg
    have := (h J hJ L hL hE μ hμ).2.1 _ 0 (ins hf.1 hg.1) i0
    rw [c0] at this
    simp only [T0, add_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one] at this
    exact this
  · rintro z ⟨J, hJ, L, hL, hE, μ, hμ, rfl⟩ f g hf hg
    have := (h J hJ L hL hE μ hμ).2.1 0 _ i0 (ins hf.1 hg.1)
    rw [c0] at this
    simp only [T0, zero_add, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul] at this
    exact this

end RealTime.Wick
