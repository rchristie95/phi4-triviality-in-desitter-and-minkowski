import RealTime.AdsTLaw
import RealTime.AdsTHalf
import RealTime.AdsTStatement
import DSTriviality.BridgeAdS3
import DSTriviality.LawSeq

/-!
# The two-point function on the half-space is at most that of `ℤ⁴`

`cmp_two`: Griffiths' inequality for two smeared fields.  `cov_up`: for `f, g ≥ 0` the covariance of the normalised fields on the half-space is at most the covariance `cov` of the normalised field on `ℤ⁴` with the
weights `z⁻³ f`, `z⁻³ g`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Dom DSTriviality.Flat DSTriviality.GS DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb)
open DSTriviality.Phi4 (Cfg loc_lin)

namespace RealTime.AdsT

section two
variable {ρ : Measure ℝ} (N : Nice ρ) (A : Nadd ρ) {J : ℝ≥0} (fin : ∀ x, SS ρ J x ≠ ∞) {M : ℝ} (hM : Bdd ρ J M) {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} (H : Below J k D)
include A H

/-- Griffiths' inequality in the coupling, also with masses. -/
lemma gV_below {V : Finset Z4} (hV : ∀ x ∈ V, D x) {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) : Spin.gV ρ k V x y ≤ Spin.gV ρ (fl J) V x y := by
  rw [gV_in hx hy, gV_in hx hy]
  exact (two_fin' A (A := res k V) (B := res (fl J) V) (fun a b h => H.off _ _ (hV a a.2) (hV b b.2) fun e => h (Subtype.ext e)) (fun a b => H.le _ _ (hV a a.2) (hV b b.2))
    (fun a b => H.symm _ _ (hV a a.2) (hV b b.2)) (fun a b => fl_symm _ _) _ _).2.1

include fin hM

/-- **Comparison of two smeared fields.** -/
lemma cmp_two {ν : ProbabilityMeasure Cfg} (h : IsLim N.law k D ν) {s : Finset Z4} (hs : ∀ x ∈ s, D x) {w v : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (v0 : ∀ x, 0 ≤ v x) :
    ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) ≤ ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) := by
  obtain ⟨V, hV, l⟩ := h
  have t := (lim_loc N H hM hV l ((lin_loc s w).mul (lin_loc s v))).2
  refine le_of_tendsto t ?_
  filter_upwards [hV.sub hs] with i h1
  rw [law_two2 N.law _ _ h1]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  exact mul_le_mul_of_nonneg_left ((gV_below A H (hV.1 i) (h1 hx) (h1 hy)).trans (gV_le_lim N.law fin _ x y)) (mul_nonneg (w0 x) (v0 y))

end two

/-- The covariance on `ℤ⁴` as a sum over a box in the half-space. -/
lemma sum_cov {S : Z4 → ℝ} {L : ℕ} (hL : 0 < L) (Sn : 0 ≤ sg S L) {f h : HTest} {R : ℕ} (r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R) (r2 : ∀ y, ww h.1 y ≠ 0 → ∀ i, |y i| ≤ R) [DecidablePred HS] :
    ∑ x ∈ zb (R * L) with HS x, ∑ y ∈ zb (R * L) with HS y, (1 / √(sg S L) * ww f.1 fun i => x i / L) * (1 / √(sg S L) * ww h.1 fun i => y i / L) * S (x - y) = cov S L (WW (inside f)) (WW (inside h)) := by
  have o1 := pt_out (F := WW (inside f)) r1 hL
  have o2 := pt_out (F := WW (inside h)) r2 hL
  have sq' : ∀ a b : ℝ, 1 / √(sg S L) * a * (1 / √(sg S L) * b) = a * b / sg S L := fun a b => by
    have : 1 / √(sg S L) * a * (1 / √(sg S L) * b) = a * b / (√(sg S L) * √(sg S L)) := by ring
    rw [this, Real.mul_self_sqrt Sn]
  rw [cov_sum o1 o2, Finset.sum_div, Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [sq', div_mul_eq_mul_div]; rfl
    · intro y _ hy
      exact ww_dom (inside h) hL y (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
  · intro x _ hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ww_dom (inside f) hL x (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K)
include g g2

/-- The size of the field. -/
lemma sig_sg {J : ℝ} (hJ : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (L : ℕ) : Sig μ L = sg (GJ ρ' J.toNNReal) L := by
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  have lμ : IsLim N.law (fl J.toNNReal) (fun _ => True) μ := by
    obtain ⟨m, hm, st⟩ := hμ
    refine ⟨_, exh_cube hm, (lim_iff N g.same).2 fun F => ?_⟩
    simpa only [flat_K ρ hJ] using st F
  have := flat_two2 N (g2.fin _) hM lμ (zb L) (fun _ => 1) fun _ => 1
  simp only [one_mul] at this
  rw [sg, ← this]
  unfold Sig lin
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [one_mul, sq]; rfl

include hK in
/-- **The covariance on the half-space is at most that on `ℤ⁴`**, for nonnegative test functions. -/
theorem cov_up {J M2 : ℝ} (hJ : 0 ≤ J) (hM2 : -2 ≤ M2) {μ σ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (hσ : AdsState ρ (K J M2) σ) {L : ℕ} (hL : 0 < L)
    {f h : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (h0 : ∀ y, 0 ≤ h.1 y) :
    ∫ φ, TA (Sig μ L) L f.1 φ * TA (Sig μ L) L h.1 φ ∂(σ : Measure (Site → ℝ)) ≤ cov (GJ ρ' J.toNNReal) L (WW (inside f)) (WW (inside h)) := by
  classical
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  set S := GJ ρ' J.toNNReal with hS
  have lσ : IsLim N.law (K J M2) HS σ := by
    obtain ⟨m, hm, st⟩ := hσ
    exact ⟨_, exh_half hm, (lim_iff N g.same).2 st⟩
  have nm := sig_sg g g2 hJ hμ L
  rw [← hS] at nm
  have Sn : 0 ≤ Sig μ L := integral_nonneg fun _ => sq_nonneg _
  have w0 : ∀ {f : HTest}, (∀ y, 0 ≤ f.1 y) → ∀ y, 0 ≤ ww f.1 y := fun {f} f0 y => by
    by_cases k : f.1 y = 0
    · simp [ww, k]
    · have : 0 < y 3 := f.2 (subset_tsupport _ k)
      unfold ww; have := f0 y; positivity
  obtain ⟨R₁, hR₁⟩ := supp_cube (ww_supp (inside f))
  obtain ⟨R₂, hR₂⟩ := supp_cube (ww_supp (inside h))
  set R := max R₁ R₂
  have r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast le_max_left _ _)
  have r2 : ∀ y, ww h.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₂ y hy i).trans (by exact_mod_cast le_max_right _ _)
  set V := zb (R * L) with hV
  set s : Finset Z4 := {x ∈ V | HS x} with hs
  set w : HTest → Z4 → ℝ := fun f x => 1 / √(Sig μ L) * ww f.1 fun i => x i / L with hw
  have l1 : TT (Sig μ L) L (ww f.1) = lin s (w f) := TT_lin r1 hL (ww_dom (inside f) hL) (Sig μ L)
  have l2 : TT (Sig μ L) L (ww h.1) = lin s (w h) := TT_lin r2 hL (ww_dom (inside h) hL) (Sig μ L)
  have key := cmp_two N g2.add (g2.fin _) hM (hK J M2 hJ hM2) lσ (s := s) (fun x hx => (Finset.mem_filter.1 hx).2) (w := w f) (v := w h) (fun x => mul_nonneg (by positivity) (w0 f0 _))
    fun x => mul_nonneg (by positivity) (w0 h0 _)
  simp only [TA_TT (inside f), TA_TT (inside h), l1, l2]
  refine key.trans (le_of_eq ?_)
  have := sum_cov hL (by rw [← nm]; exact Sn) r1 r2
  rw [← nm] at this; exact this

end main

end RealTime.AdsT
