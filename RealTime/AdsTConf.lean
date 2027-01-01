import RealTime.AdsTRg
import RealTime.AdsTWhite
import RealTime.AdsTNoise3
import DSTriviality.BridgeRight

/-!
# The proofs of the statements that involve the critical coupling
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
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
  exact ⟨one_vacuum (cluster_le h.1.1 field_half.h field_half.cl one_pos.le fun f f0 => by rw [one_mul]; exact (b f f f0 f0).2), b, fun f f0 hp ne => (field_two.pp f f0 hp ne).trans_le (b _ _ (fun y => by rw [trefl_val]; exact f0 _) f0).1⟩

/-- What is used about a single-spin law `ρ`; `ρ'` is a multiple of `ρ` for which the library has the estimates.  Proved for both laws in `pk_phi` and `pk_ising`. -/
structure Pk (ρ ρ' : Measure ℝ) : Prop where
  g : Good ρ ρ'
  g2 : Good2 ρ ρ'
  lieb : GS.LiebLaw ρ'
  bd : BddAbove (Sub ρ')
  sq : 0 < ∫ x, x ^ 2 ∂ρ'
  crit : ∀ J, Critical ρ J → J = Jc ρ'
  ex : ∃ J, Critical ρ J
  lim : CovLim ρ ρ'

lemma pk_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : Pk (phiSpin l b) (GS.nphi l (2 * b)) :=
  ⟨good_phi hl b, good2_phi hl b, GS.lieb_phi hl _, bdd_phi hl _, sq_phi hl _, fun J h => (crit_phi_eq hl b J).1 h, (conf_phi hl b).1, cov_phi hl b⟩

lemma pk_ising : Pk isingSpin (Spin.ising 1) :=
  ⟨good_ising, good2_ising, GS.lieb_ising, bdd_ising, sq_ising, fun J h => (crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising J).1 h, conf_ising.1, cov_ising⟩

section main
variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (hM : MassLe K)

section one
variable {ρ ρ' : Measure ℝ} (p : Pk ρ ρ')
include p hK hM

/-- **Below the critical coupling.** -/
theorem ads_below : AdsBelow ρ K := fun J₀ h₀ J' hJ' J M2 L μ σ s le C hC => by
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  have h := (((ads_time hK p.g p.g2 hM _ _ _ _ _ s).2 id C strictMono_id hC').1).1
  have J'0 : 0 < J' := (s.crit 0).1.trans_le (le 0)
  have sub : J'.toNNReal ∈ Sub ρ' := lt_Jc p.g.nice.law p.lieb p.g2.fin p.bd ((Real.toNNReal_lt_iff_lt_coe J'0.le).2 (by rw [← p.crit J₀ h₀]; exact hJ'))
  have w := white_lim p.g p.g2 hK.le p.sq sub s (fun n => Real.toNNReal_le_toNNReal (le n)) h hC.two
  exact ⟨w, no_dynamics w⟩

/-- **The exact limit below the critical coupling.** -/
theorem ads_noise : AdsNoise ρ K := fun J₀ h₀ J' hJ' J M2 L μ σ s le B hB => by
  have J'0 : 0 < J' := (s.crit 0).1.trans_le (le 0)
  have sub : J'.toNNReal ∈ Sub ρ' := lt_Jc p.g.nice.law p.lieb p.g2.fin p.bd ((Real.toNNReal_lt_iff_lt_coe J'0.le).2 (by rw [← p.crit J₀ h₀]; exact hJ'))
  exact noise_lim hK hM p.g p.g2 p.sq sub s le hB

/-- **Particles under the condition `Spread`.** -/
theorem ads_spread : AdsSpread ρ K := fun J M2 L μ σ s sp B hB C hC => by
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  obtain ⟨⟨h, -, o, -⟩, lo⟩ := (ads_time hK p.g p.g2 hM _ _ _ _ _ s).2 id C strictMono_id hC'
  obtain ⟨c, C₀, mk⟩ := fl_one p.g p.g2
  exact ⟨o, fun f f0 fp ne => particle_all h (lo B hB) (thin_of (mk s) hK.le hC.two sp) f0 fp ne⟩

theorem ads_particle : AdsParticle ρ K := by
  obtain ⟨E, d, H⟩ := spread_crit p.g p.g2 p.lieb p.bd p.lim fun J h => by rw [p.crit J h, Real.toNNReal_coe]
  refine ⟨p.ex, E, d, fun J₀ h₀ => ?_⟩
  obtain ⟨ε, ε0, k⟩ := H J₀ h₀
  exact ⟨ε, ε0, fun J M2 L μ σ s hE near B hB C hC => ads_spread hK hM p J M2 L μ σ s (k s hE near) B hB C hC⟩

/-- **The renormalisation group.** -/
theorem ads_rg : AdsRg ρ K := by
  obtain ⟨c, C₀, mk⟩ := fl_one p.g p.g2
  have T := ads_time hK p.g p.g2 hM
  by_cases c1 : 1 ≤ c
  · exact ⟨1 / (2916 * c), by positivity, fun J M2 L μ σ s => rg_step (mk s) (T _ _ _ _ _ s) fun m m0 => T _ _ _ _ _ { s with scale := scale_mul s.scale m0 }⟩
  · exact ⟨1, one_pos, fun J M2 L μ σ s => absurd (mk s).c1 c1⟩

/-- **No anomalous dimension at the critical coupling.** -/
theorem ads_rg_crit : AdsRgCrit ρ K := by
  obtain ⟨E, d, H⟩ := p.lim
  refine ⟨p.ex, E, d, fun J hJ M2 L μ σ s hE m m0 hE' C hC => ?_⟩
  obtain ⟨c, C₀, mk⟩ := fl_one p.g p.g2
  have T := ads_time hK p.g p.g2 hM
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  have h := (((T _ _ _ _ _ s).2 id C strictMono_id hC').1).1
  have s' : FlatTriviality.Seq ρ K (fun _ => J) M2 (fun n => m * L n) μ σ := { s with scale := scale_mul s.scale m0 }
  have F := mk s
  have e : J.toNNReal = Jc ρ' := by rw [p.crit J hJ, Real.toNNReal_coe]
  have pos : ∀ k, 0 < sg (GJ ρ' J.toNNReal) k := fun k => by rw [e]; exact (window p.g p.g2 p.lieb p.bd e hJ.1.1 k).1
  have r : Tendsto (fun n => (m : ℝ) ^ 6 * (Sig (μ n) (L n) / Sig (μ n) (m * L n))) atTop (𝓝 1) := by
    simp only [fun n k => F.size n k]
    exact ratio_one m0 pos (H J hJ L s.scale hE) (H J hJ _ s'.scale hE')
  have two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (m * L n)) (m * L n) f.1 φ * TA (Sig (μ n) (m * L n)) (m * L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (rgC 1 m C f g)) := fun f g => F.ratio_lim m0 hC.two tendsto_id r f g
  obtain ⟨ns, C'', mono, h''⟩ := (T _ _ _ _ _ s').1
  have eq : C'' = rgC 1 m C := funext fun f => funext fun g => tendsto_nhds_unique (h''.two f g) ((two f g).comp mono.tendsto_atTop)
  have hh := (((T _ _ _ _ _ s').2 ns C'' mono h'').1).1
  rw [eq] at hh
  exact ⟨⟨two, fun k f => law_limit hK (mk s').s hh (fun f => by simpa only [_root_.sq] using two f f) f⟩, rg_theory h one_pos (by exact_mod_cast m0)⟩

end one

include hK hM

theorem ads_spread_seq : AdsSpreadSeq K := fun l b J M2 L μ σ s sp B hB C hC => by
  have hC' : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  obtain ⟨⟨h, -, o, -⟩, lo⟩ := (ads_time_seq hK hM _ _ _ _ _ _ _ s).2 id C strictMono_id hC'
  obtain ⟨c, C₀, mk⟩ := fl_seq
  exact ⟨o, fun f f0 fp ne => particle_all h (lo B hB) (thin_of (mk s) hK.le hC.two sp) f0 fp ne⟩

theorem ads_rg_seq : AdsRgSeq K := by
  obtain ⟨c, C₀, mk⟩ := fl_seq
  have T := ads_time_seq hK hM
  by_cases c1 : 1 ≤ c
  · exact ⟨1 / (2916 * c), by positivity, fun l b J M2 L μ σ s => rg_step (mk s) (T _ _ _ _ _ _ _ s) fun m m0 => T _ _ _ _ _ _ _ { s with scale := scale_mul s.scale m0 }⟩
  · exact ⟨1, one_pos, fun l b J M2 L μ σ s => absurd (mk s).c1 c1⟩

end main

end RealTime.AdsT
