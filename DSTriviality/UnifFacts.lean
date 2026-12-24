module

public import DSTriviality.InfraBound
public import DSTriviality.CritFin

/-!
# (C1) to (C6) with constants common to all laws

`facts_unif`: the facts (C1) to (C6) at the critical coupling hold with the same constants for every even single-site law with the inequality of Lieb, a finite
critical coupling, and finite moments in infinite volume.  `facts_phi_unif`: for all critical `φ⁴` models at once.  The only constant that could depend on the law is the
bound on `J_c ⟨φ_0²⟩`, and `J_S0` bounds it.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gInf gV)
open GS (LiebLaw nphi nphi_law lieb_phi)

/-- **The infrared bound at the origin, at the critical coupling.** -/
theorem Jc_S0 {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) : Jc ρ * (SS ρ (Jc ρ) 0).toReal ≤ cIR := by
  have J0 := Jc_pos hρ hL fin bd
  have Jr : (0 : ℝ) < Jc ρ := by exact_mod_cast J0
  have low : ∀ {J : ℝ≥0}, J ≤ Jc ρ → (SS ρ J 0).toReal ≤ (SS ρ (Jc ρ) 0).toReal := fun h => ENNReal.toReal_mono (fin _ _) (SS_le hρ h 0)
  have : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, J0⟩
  have c0 : 0 ≤ cIR := by
    unfold cIR
    have := integral_nonneg (μ := volume) (f := pb) fun q => pb_nonneg q
    positivity
  have fv : ∀ V : Finset Z4, Jc ρ * gV ρ (fl (Jc ρ)) V 0 0 ≤ cIR := fun V => by
    have c : Continuous fun J : ℝ≥0 => (J : ℝ) * gV ρ (fl J) V 0 0 := NNReal.continuous_coe.mul (gV_cont hρ V 0 0)
    refine le_of_tendsto (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (Jc ρ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with J hJ
    have a : gV ρ (fl J) V 0 0 ≤ (SS ρ J 0).toReal := (ENNReal.ofReal_le_iff_le_toReal (fin _ _)).1 (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V 0 0)) V)
    refine (mul_le_mul_of_nonneg_left a J.2).trans ?_
    rcases (ENNReal.toReal_nonneg (a := SS ρ J 0)).eq_or_lt with z | z
    · rw [← z, mul_zero]; exact c0
    · exact J_S0 hρ (lt_Jc hρ hL fin bd hJ) z
  rw [← le_div_iff₀' Jr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  unfold SS gInf
  exact iSup_le fun V => ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀' Jr]; exact fv V)

/-- **(C1) to (C6) with constants common to all laws.** -/
theorem facts_unif : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) →
      Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc ρ) fun x => (SS ρ (Jc ρ) x).toReal := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_K (K := max cIR 1) (by positivity)
  exact ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, fun hρ hL fin bd => F hρ hL fin bd ((Jc_S0 hρ hL fin bd).trans (le_max_left _ _))⟩

/-- **(C1) to (C6) for all critical `φ⁴` models on `ℤ⁴`, with common constants.** -/
theorem facts_phi_unif : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    ∀ {l : ℝ}, 0 < l → ∀ mu : ℝ, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu))) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_unif
  refine ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, fun {l} hl mu => ?_⟩
  have h := F (nphi_law (mu := mu) hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e : Phi4.phG0 l mu (Jc (nphi l mu)) = fun x => (SS (nphi l mu) (Jc (nphi l mu)) x).toReal := by ext x; unfold Phi4.phG0; rw [phG_SS]
  rwa [e]

end DSTriviality.Flat
