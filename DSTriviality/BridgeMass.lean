module

public import DSTriviality.StatementMass
public import DSTriviality.MassCont

/-!
# The critical mass of `φ⁴`: proofs of the statements in `StatementMass.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Flat

/-- The susceptibility is finite exactly below the critical coupling. -/
lemma subcrit_phi {l : ℝ} (hl : 0 < l) (b : ℝ) {J : ℝ} (hJ : 0 ≤ J) : Subcrit (phiSpin l b) J ↔ J < Jc (GS.nphi l (2 * b)) := by
  have L := GS.nphi_law (mu := 2 * b) hl
  have g : Subcrit (phiSpin l b) J ↔ Subcrit (GS.nphi l (2 * b)) J := by unfold Subcrit; simp only [gibbs_phi hl b]
  rw [g]
  lift J to ℝ≥0 using hJ
  rw [NNReal.coe_lt_coe]
  refine ⟨fun h => ?_, fun h => sub_to L J (lt_Jc L (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _) h)⟩
  by_contra k
  exact sub_down L (not_lt.1 k) (sub_of L J h) (Jc_inf L (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _))

/-- **Lemma `lem:same` of the paper.** -/
theorem crit_mass {l J : ℝ} (hl : 0 < l) (hJ : 0 < J) : CritMass l J := by
  obtain ⟨m, hm, un⟩ := mass_ex hl hJ
  have e : 2 * (m / 2) = m := by ring
  refine ⟨m / 2, (crit_phi_eq hl _ _).2 (by rw [e]; exact hm.symm), fun b' h => ?_, fun b' => ?_⟩
  · have := un (2 * b') ((crit_phi_eq hl _ _).1 h).symm
    linarith
  · rw [subcrit_phi hl b' hJ.le, ← hm, NNReal.coe_lt_coe, (Jc_strict hl).lt_iff_lt]
    constructor <;> intro h <;> linarith

lemma lim_gen {F : ℝ → ℝ → ℝ} (h : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | 0 < p.1}) {l m : ℕ → ℝ} {l₀ m₀ : ℝ} (hl₀ : 0 < l₀) (tl : Tendsto l atTop (𝓝 l₀))
    (tm : Tendsto m atTop (𝓝 m₀)) : Tendsto (fun n => F (l n) (m n)) atTop (𝓝 (F l₀ m₀)) := by
  have o : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (l₀, m₀) := (isOpen_lt continuous_const continuous_fst).mem_nhds hl₀
  have c := (h.continuousAt o).tendsto
  exact c.comp (tl.prodMk_nhds tm)

lemma jc_lim {l b : ℕ → ℝ} {l₀ b₀ : ℝ} (hl₀ : 0 < l₀) (tl : Tendsto l atTop (𝓝 l₀)) (tb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => (Jc (GS.nphi (l n) (2 * b n)) : ℝ)) atTop (𝓝 (Jc (GS.nphi l₀ (2 * b₀)))) :=
  lim_gen (F := fun x y => (Jc (GS.nphi x y) : ℝ)) Jc_cont hl₀ tl (tb.const_mul 2)

/-- **Lemma `lem:cont`, first part.** -/
theorem coupling_cont : CouplingCont := fun l b J l₀ b₀ J₀ hl hl₀ tl tb h h₀ => by
  rw [(crit_phi_eq hl₀ _ _).1 h₀]
  exact (jc_lim hl₀ tl tb).congr fun n => ((crit_phi_eq (hl n) _ _).1 (h n)).symm

/-- **Lemma `lem:cont`, second part.** -/
theorem mass_lim : MassLim := fun l b J l₀ b₀ J₀ hl hl₀ tl tJ h h₀ => by
  have c : ∀ b', Tendsto (fun n => (Jc (GS.nphi (l n) (2 * b')) : ℝ)) atTop (𝓝 (Jc (GS.nphi l₀ (2 * b')))) := fun b' => jc_lim hl₀ tl tendsto_const_nhds
  have e := (crit_phi_eq hl₀ _ _).1 h₀
  refine tendsto_order.2 ⟨fun b' hb => ?_, fun b' hb => ?_⟩
  · have lt : (Jc (GS.nphi l₀ (2 * b')) : ℝ) < J₀ := by rw [e]; exact_mod_cast Jc_strict hl₀ (show 2 * b' < 2 * b₀ by linarith)
    filter_upwards [(c b').eventually_lt tJ lt] with n hn
    rw [(crit_phi_eq (hl n) _ _).1 (h n), NNReal.coe_lt_coe, (Jc_strict (hl n)).lt_iff_lt] at hn
    linarith
  · have lt : J₀ < (Jc (GS.nphi l₀ (2 * b')) : ℝ) := by rw [e]; exact_mod_cast Jc_strict hl₀ (show 2 * b₀ < 2 * b' by linarith)
    filter_upwards [tJ.eventually_lt (c b') lt] with n hn
    rw [(crit_phi_eq (hl n) _ _).1 (h n), NNReal.coe_lt_coe, (Jc_strict (hl n)).lt_iff_lt] at hn
    linarith

end FlatTriviality
