import RealTime.AdsTLaw
import RealTime.AdsTPart
import DSTriviality.BridgeAdS3

/-!
# The upper bound by the massless free field on `ℤ⁴`

`var_le`: the variance of the field on the half-space is at most that of the field on `ℤ⁴` with the weight `z⁻³ f`.  `up_lim`: at the critical coupling, along scales outside a set of density zero, every limit
covariance `C` on the half-space satisfies `C f f ≤ freeCov (z⁻³ f) (z⁻³ f)` for `f ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Dom DSTriviality.Flat DSTriviality.GS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb)
open DSTriviality.Phi4 (Cfg loc_lin)

namespace RealTime.AdsT

variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K)
include g g2 hK

lemma var_le {J M2 : ℝ} (hJ : AtMostCritical ρ J) (hM2 : -2 ≤ M2) {μ σ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (hσ : AdsState ρ (K J M2) σ) {L : ℕ} (hL : 0 < L)
    {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) :
    ∫ φ, TA (Sig μ L) L f φ ^ 2 ∂(σ : Measure (Site → ℝ)) ≤ cov (GJ ρ' J.toNNReal) L (WW hf) (WW hf) := by
  classical
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  set S := GJ ρ' J.toNNReal with hS
  have lμ : IsLim N.law (fl J.toNNReal) (fun _ => True) μ := by
    obtain ⟨m, hm, st⟩ := hμ
    refine ⟨_, exh_cube hm, (lim_iff N g.same).2 fun F => ?_⟩
    simpa only [flat_K ρ hJ.1.le] using st F
  have lσ : IsLim N.law (K J M2) HS σ := by
    obtain ⟨m, hm, st⟩ := hσ
    exact ⟨_, exh_half hm, (lim_iff N g.same).2 st⟩
  have nm : Sig μ L = sg S L := by
    have := flat_two2 N (g2.fin _) hM lμ (zb L) (fun _ => 1) fun _ => 1
    simp only [one_mul] at this
    rw [sg, hS, ← this]
    unfold Sig lin
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [one_mul, sq]; rfl
  have Sn : 0 ≤ Sig μ L := integral_nonneg fun _ => sq_nonneg _
  have w0 : ∀ y, 0 ≤ ww f y := fun y => by
    by_cases k : f y = 0
    · simp [ww, k]
    · have : 0 < y 3 := hf.2.2 (subset_tsupport f k)
      unfold ww; have := f0 y; positivity
  obtain ⟨R, hR⟩ := supp_cube (ww_supp hf)
  have o := pt_out (F := WW hf) hR hL
  set V := zb (R * L) with hV
  set s : Finset Z4 := {x ∈ V | HS x} with hs
  set w : Z4 → ℝ := fun x => 1 / √(Sig μ L) * ww f fun i => x i / L with hw
  have l1 : TT (Sig μ L) L (ww f) = lin s w := TT_lin hR hL (ww_dom hf hL) (Sig μ L)
  have key := (cmp N (hK J M2 hJ.1.le hM2) hM lσ lμ (s := s) (fun x hx => (Finset.mem_filter.1 hx).2) (w := w) fun x => mul_nonneg (by positivity) (w0 _)).1
  simp only [TA_TT hf, l1]
  refine key.trans (le_of_eq ?_)
  have e : ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg) = ∑ x ∈ s, ∑ y ∈ s, w x * w y * S (x - y) := by
    rw [← flat_two2 N (g2.fin _) hM lμ s w w]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [sq]; rfl
  have sq' : ∀ a b : ℝ, 1 / √(Sig μ L) * a * (1 / √(Sig μ L) * b) = a * b / sg S L := fun a b => by
    rw [← nm]
    have : 1 / √(Sig μ L) * a * (1 / √(Sig μ L) * b) = a * b / (√(Sig μ L) * √(Sig μ L)) := by ring
    rw [this, Real.mul_self_sqrt Sn]
  rw [e, cov_sum o o, Finset.sum_div, hs, Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hw]; dsimp only
      rw [sq', div_mul_eq_mul_div]; rfl
    · intro y _ hy
      exact ww_dom hf hL y (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
  · intro x _ hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ww_dom hf hL x (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))

/-- **The upper bound for the limits.** -/
theorem up_lim {J : ℝ} (hJ : AtMostCritical ρ J) {M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hM2 : ∀ n, -2 ≤ M2 n) (hL : Tendsto L atTop atTop) (hμ : ∀ n, State ρ J (μ n))
    (hσ : ∀ n, AdsState ρ (K J (M2 n)) (σ n)) {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) {c : ℝ} (lim : Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 c))
    (flat : Tendsto (fun n => cov (GJ ρ' J.toNNReal) (L n) (WW (inside f)) (WW (inside f))) atTop (𝓝 (freeCov (WW (inside f)) (WW (inside f))))) :
    c ≤ freeCov (WW (inside f)) (WW (inside f)) := by
  refine le_of_tendsto_of_tendsto lim flat ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  exact var_le g g2 hK hJ (hM2 n) (hμ n) (hσ n) hn (inside f) f0

end RealTime.AdsT
