import RealTime.AdsTRun
import RealTime.AdsTUp
import RealTime.AdsTScale

/-!
# The critical coupling: particles, and the comparison with free fields
-/

open MeasureTheory ProbabilityTheory Filter Topology
open FlatTriviality DSTriviality DSTriviality.Flat

namespace RealTime.AdsT

theorem ads_conf_time {ρ : Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} (T : AdsTime ρ K) (H : AdsConf ρ K) : AdsConfTime ρ K := by
  obtain ⟨ex, E, d, H⟩ := H
  refine ⟨ex, E, d, fun J hJ L μ σ s hE C hC => ?_⟩
  have b : ∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → covH green2 f.1 h.1 ≤ C f h ∧ C f h ≤ covH greenHalf f.1 h.1 := fun f h f0 h0 => by
    have k := (H J hJ L s.scale hE μ s.flat).2.2 σ s.ads f.1 h.1 (inside f) (inside h) f0 h0
    constructor
    · refine le_of_forall_pos_le_add fun ε ε0 => ?_
      have := ge_of_tendsto (hC.two f h) ((k ε ε0).mono fun n hn => hn.1)
      linarith
    · exact le_of_forall_pos_le_add fun ε ε0 => le_of_tendsto (hC.two f h) ((k ε ε0).mono fun n hn => hn.2)
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  have h := (T _ _ _ _ _ s).2 id C strictMono_id hC'
  exact ⟨one_vacuum (cluster_le h.1 field_half.h field_half.cl one_pos.le fun f f0 => by rw [one_mul]; exact (b f f f0 f0).2), b, fun f f0 hp ne => (field_two.pp f f0 hp ne).trans_le (b _ _ (fun y => by rw [trefl_val]; exact f0 _) f0).1⟩

/-- **The one-particle space is not zero** at the critical coupling for bounded bare masses, and the vacuum is the only state of energy zero. -/
theorem ads_particle {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (hM : MassLe K) (ex : ∃ J, Critical ρ J) (D : CovLim ρ ρ') : AdsParticle ρ K := by
  obtain ⟨E, d, H⟩ := D
  refine ⟨ex, E, d, fun J hJ M2 L μ σ s hE B hB C hC => ?_⟩
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  obtain ⟨h, -, lo⟩ := (ads_time hK g g2 hM _ _ _ _ _ s).2 id C strictMono_id hC'
  have bp := box_int_pos
  have up : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → C f f ≤ freeCov (WW (inside f)) (WW (inside f)) := fun f f0 =>
    up_lim g g2 hK.le hJ.1 s.mass s.scale s.flat s.ads f0 (by simpa only [sq] using hC.two f f) (H J hJ L s.scale hE _ _)
  refine ⟨one_vacuum (cluster_le h field_half.h field_half.cl one_pos.le fun f f0 => ?_), particle h (lo B hB) invSq_int (c := 1 / ∫ z in boxes 1, invSq z) (by positivity) fun f f0 => ?_⟩
  · rw [one_mul, ← (fc_image (inside f) (inside f)).2.1]; exact up f f0
  · refine (up f f0).trans_eq ?_
    unfold freeCov
    rw [div_eq_mul_inv, one_div, mul_comm]; rfl

end RealTime.AdsT
