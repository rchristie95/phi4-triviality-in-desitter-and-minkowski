import RealTime.AdsTDecay
import RealTime.AdsTScale

/-!
# Real time for all couplings up to the critical one: the proofs
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality DSTriviality DSTriviality.Dom

namespace RealTime.AdsT

variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K)
include hK

/-- From lower bounds for the variances to `TimeLim`. -/
lemma time_lim {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
    (lo : ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → (∃ y, f.1 y ≠ 0) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ ^ 2 ∂(σ n : Measure (Site → ℝ))) : TimeLim M2 L μ σ := by
  have s := F.s
  refine ⟨?_, fun ns C mono hC => ?_⟩
  · obtain ⟨ns, C, mono, h, lim⟩ := ads_limit hK s
    exact ⟨ns, C, mono, lim, fun k f => law_limit hK (seq_sub s mono.tendsto_atTop) h (fun f => by simpa only [sq, Function.comp_apply] using lim f f) f⟩
  · obtain ⟨ms, C', mono', h, lim⟩ := ads_limit hK (seq_sub s mono.tendsto_atTop)
    have e : C' = C := funext fun f => funext fun g => tendsto_nhds_unique (lim f g) ((hC.two f g).comp mono'.tendsto_atTop)
    subst e
    have d := (F.sub mono.tendsto_atTop).decay hK.le hC.two h
    refine ⟨⟨h, real_time_half h, one_vacuum (decay_cluster d), d⟩, fun B hB f f0 fn => ?_⟩
    obtain ⟨c, c0, hc⟩ := lo B hB f f0 fn
    refine c0.trans_le (ge_of_tendsto (hC.two f f) ((mono.tendsto_atTop.eventually hc).mono fun n hn => ?_))
    simpa only [sq, Function.comp_apply] using hn

/-- One law. -/
theorem ads_time {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') (hM : MassLe K) : AdsTime ρ K := fun _ _ _ _ _ s => by
  obtain ⟨c, C₀, mk⟩ := fl_one g g2
  refine time_lim hK (mk s) fun B hB f f0 fn => ?_
  have hf : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
  simp only [TA_TT hf]
  exact low_seq g g2 hK.le hM s hB hf f0 fn

/-- Laws that change with the scale. -/
theorem ads_time_seq (hM : MassLe K) : AdsTimeSeq K := fun l b J M2 L μ σ s => by
  obtain ⟨c, C₀, mk⟩ := fl_seq
  refine time_lim hK (mk s) fun B hB f f0 fn => ?_
  have hf : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
  obtain ⟨c, c0, L₀, h⟩ := low_phi_allH hK.le hM B f.1 hf f0 fn
  exact ⟨c, c0, (s.scale.eventually_ge_atTop L₀).mono fun n hn => h _ _ _ _ _ _ _ (s.quartic n) (s.crit n) (s.mass n) (hB n) hn (s.flat n) (s.ads n)⟩

end RealTime.AdsT
