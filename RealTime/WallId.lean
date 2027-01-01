import RealTime.WallLow
import RealTime.AdsTConf

/-!
# The criterion: an upper bound on exhausting test functions identifies the limit
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality RealTime.AdsT DSTriviality DSTriviality.Flat
open DSTriviality.Phi4 (Cfg)

namespace RealTime.Wall

lemma half_two : HalfCov two := field_two.h

/-- A covariance that is at least `two`, with equality on exhausting test functions, is `two`. -/
lemma eq_two {C : HTest → HTest → ℝ} (hC : HalfCov C) (le : ∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → two f h ≤ C f h)
    (up : ∀ r : ℝ, 0 < r → ∃ f : HTest, (∀ y, 0 ≤ f.1 y) ∧ (∀ y, ‖y‖ ≤ r → 1 / r ≤ y 3 → 1 ≤ f.1 y) ∧ C f f ≤ two f f) : C = two := by
  have h2 := half_two
  -- nonnegative functions
  have nn : ∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → C f h = two f h := fun f h f0 h0 => by
    refine le_antisymm ?_ (le f h f0 h0)
    obtain ⟨r1, p1, s1⟩ := exists_sup f
    obtain ⟨r2, p2, s2⟩ := exists_sup h
    obtain ⟨χ, χ0, χ1, e⟩ := up (max r1 r2) (p1.trans_le (le_max_left _ _))
    obtain ⟨M, hM⟩ := f.1.hasCompactSupport.exists_bound_of_continuous f.1.continuous
    obtain ⟨N, hN⟩ := h.1.hasCompactSupport.exists_bound_of_continuous h.1.continuous
    set A := max (max M N) 0
    have A0 : 0 ≤ A := le_max_right _ _
    have dom : ∀ {g : HTest} {B : ℝ}, Sup (max r1 r2) g → (∀ y, ‖g.1 y‖ ≤ B) → B ≤ A → ∀ y, 0 ≤ (A • χ - g).1 y := fun {g B} sg hB BA y => by
      rw [sub_val, smul_val]
      by_cases k : g.1 y = 0
      · rw [k, sub_zero]; exact mul_nonneg A0 (χ0 y)
      · obtain ⟨a, b⟩ := sg y k
        have h1 := χ1 y a b
        have h2 := (le_abs_self _).trans ((hB y).trans BA)
        nlinarith
    have df := dom (s1.mono p1 (le_max_left _ _)) hM ((le_max_left _ _).trans (le_max_left _ _))
    have dh := dom (s2.mono p2 (le_max_right _ _)) hN ((le_max_right _ _).trans (le_max_left _ _))
    have F0 : ∀ y, 0 ≤ (A • χ).1 y := fun y => by rw [smul_val]; exact mul_nonneg A0 (χ0 y)
    have a1 := le f (A • χ - h) f0 dh
    have a2 := le (A • χ - f) (A • χ) df F0
    rw [sub_r hC, sub_r h2] at a1
    rw [sub_l hC, sub_l h2] at a2
    have a3 : C (A • χ) (A • χ) ≤ two (A • χ) (A • χ) := by
      rw [hC.smul, smul_r hC, h2.smul, smul_r h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e A0) A0
    linarith
  funext f h
  have dec : ∀ f : HTest, ∃ p q : HTest, (∀ y, 0 ≤ p.1 y) ∧ (∀ y, 0 ≤ q.1 y) ∧ f = p - q := fun f =>
    ⟨absH f, absH f - f, fun y => by rw [absH_val]; exact abs_nonneg _, fun y => by rw [sub_val, absH_val]; exact sub_nonneg.2 (le_abs_self _), by abel⟩
  obtain ⟨p, q, p0, q0, rfl⟩ := dec f
  obtain ⟨p', q', p0', q0', rfl⟩ := dec h
  rw [sub_l hC, sub_r hC, sub_r hC, sub_l h2, sub_r h2, sub_r h2, nn _ _ p0 p0', nn _ _ p0 q0', nn _ _ q0 p0', nn _ _ q0 q0']

/-- The lower bound along a sequence, as in `AdsConf` (c). -/
def Lower (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
  covH green2 f h - ε ≤ ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ))

lemma lower_lim {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (low : Lower L μ σ) {ns : ℕ → ℕ} (h : Tendsto ns atTop atTop) {C : HTest → HTest → ℝ} (hC : FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C)
    (f g : HTest) (f0 : ∀ y, 0 ≤ f.1 y) (g0 : ∀ y, 0 ≤ g.1 y) : two f g ≤ C f g := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have := ge_of_tendsto (hC.two f g) (h.eventually (low f.1 g.1 (inside f) (inside g) f0 g0 ε ε0))
  unfold two; linarith

theorem below_of {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (low : Lower L μ σ) : Below L μ σ := fun C hC => by
  have := lower_of (lower_lim low (ns := id) tendsto_id hC)
  exact ⟨this, gapless_of this⟩

section main
variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (hM : MassLe K) {ρ ρ' : Measure ℝ} (p : Pk ρ ρ')
include hK hM p

/-- **The identification of the limit along one sequence.** -/
theorem ident {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq ρ K J M2 L μ σ) (low : Lower L μ σ) (up : Upper L μ σ) : FieldLim L μ σ two := by
  have tw : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (two f g)) := fun f g => by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have s' : Seq ρ K (J ∘ ns) (M2 ∘ ns) (L ∘ ns) (μ ∘ ns) (σ ∘ ns) := ⟨fun n => s.crit _, fun n => s.mass _, s.scale.comp hns, fun n => s.flat _, fun n => s.ads _⟩
    obtain ⟨⟨ms, C, mono, hC⟩, all⟩ := ads_time hK p.g p.g2 hM _ _ _ _ _ s'
    have hh := ((all ms C mono hC).1).1
    have t := hns.comp mono.tendsto_atTop
    have e : C = two := eq_two hh (lower_lim low t hC) fun r r0 => by
      obtain ⟨f, f0, f1, h⟩ := up r r0
      refine ⟨f, f0, f1, le_of_forall_pos_le_add fun ε ε0 => le_of_tendsto (hC.two f f) ((t.eventually (h ε ε0)).mono fun n hn => ?_)⟩
      simp only [sq] at hn
      exact hn
    subst e
    exact ⟨ms, hC.two f g⟩
  obtain ⟨c, C₀, mk⟩ := fl_one p.g p.g2
  exact ⟨tw, fun k f => law_limit hK (mk s).s half_two (fun f => by simpa only [sq] using tw f f) f⟩

omit hK hM p in
/-- The upper bound is necessary. -/
lemma upper_of {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (h : FieldLim L μ σ two) : Upper L μ σ := fun r r0 => by
  obtain ⟨χ, c0, c1⟩ := exists_chi r0
  refine ⟨χ, fun y => (c0 y).1, fun y a b => (c1 y a b).ge, fun ε ε0 => ?_⟩
  filter_upwards [(h.two χ χ).eventually_lt_const (show two χ χ < two χ χ + ε by linarith)] with n hn
  simpa only [sq] using hn.le

theorem wall_criterion (H : AdsConf ρ K) : WallCriterion ρ K := by
  obtain ⟨ex, E, d, H⟩ := H
  refine ⟨ex, E, d, fun J hJ L μ σ s hE => ⟨upper_of, fun up => ident hK hM p s (fun f h hf hh f0 h0 ε ε0 => ?_) up⟩⟩
  exact ((H J hJ L s.scale hE μ s.flat).2.2 σ s.ads f h hf hh f0 h0 ε ε0).mono fun n hn => hn.1

end main

theorem wall_below {ρ : Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} (H : AdsConf ρ K) : WallBelow ρ K := by
  obtain ⟨ex, E, d, H⟩ := H
  refine ⟨ex, E, d, fun J hJ L μ σ s hE => below_of fun f h hf hh f0 h0 ε ε0 => ?_⟩
  exact ((H J hJ L s.scale hE μ s.flat).2.2 σ s.ads f h hf hh f0 h0 ε ε0).mono fun n hn => hn.1

end RealTime.Wall
