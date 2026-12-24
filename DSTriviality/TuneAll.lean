module

public import DSTriviality.StatementTuneAll
public import DSTriviality.UnifFacts
public import DSTriviality.Tune

/-!
# The choice of the mass for a prescribed response, with one constant for all `φ⁴` models

`tune_all_site`, `tune_all_bond`: the statement of `StatementTuneAll.lean`, from `tune_phi_from` and `facts_phi_unif`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Tune

lemma tune_all (b : Bool) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr b t) a x y) : TunableAll K := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  exact ⟨cR c₄ + 1, by positivity, fun l m hl => tune_phi_from hl m b hK h1 h2 h4 (F hl (2 * m))⟩

/-- **One constant for all `φ⁴` models with the mass in a site term.** -/
theorem tune_all_site : TunableAll siteK := tune_all false fun J t a x y _ => siteK_cp J t a x y

/-- **One constant for all `φ⁴` models with the mass in the bonds.** -/
theorem tune_all_bond : TunableAll bondK := tune_all true fun J _ a x y ht => bondK_cp J ht a x y

end FlatTriviality
