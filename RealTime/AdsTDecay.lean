import RealTime.AdsTThin

/-!
# Decay in time for every limit

`Fl.decay`: for all couplings up to the critical ones and all masses at least conformal every limit covariance satisfies `|C(f, g shifted by t)| ≤ B / t²` for `t ≥ 1`.  The reason is the sliding-scale infrared bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS

namespace RealTime.AdsT

/-- The positive part. -/
def posH (f : HTest) : HTest := ⟨⟨⟨fun y => max (f.1 y) 0, f.1.continuous.max continuous_const⟩, f.1.hasCompactSupport.mono pos_sup⟩, (closure_mono pos_sup).trans f.2⟩
where
  pos_sup {f : Test} : Function.support (fun y => max (f y) 0) ⊆ Function.support f := fun y hy h => hy (by
    have h : f y = 0 := h
    change max (f y) 0 = 0; rw [h, max_self])

lemma posH_val (f : HTest) (y) : (posH f).1 y = max (f.1 y) 0 := rfl
lemma posH_nn (f : HTest) (y) : 0 ≤ (posH f).1 y := le_max_right _ _
lemma posH_sub (f : HTest) : f = posH f - posH ((-1 : ℝ) • f) := ext_val fun y => by
  rw [sub_val, posH_val, posH_val, smul_val]
  rcases le_total (f.1 y) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma slide_sub (b) (f g : HTest) : slide b (f - g) = slide b f - slide b g := rfl

lemma decay_cluster {C : HTest → HTest → ℝ} (h : Decay C) : Cluster C := fun f g => by
  obtain ⟨B, hB⟩ := h f g
  have l : Tendsto (fun t : ℝ => B / t ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine squeeze_zero_norm' ?_ l
  filter_upwards [eventually_ge_atTop 1] with t ht using hB t ht

/-- It is enough to have the bound from above for nonnegative functions. -/
lemma decay_of {C : HTest → HTest → ℝ} (h : HalfCov C) (d : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → C f (slide (tvec t) g) ≤ B / t ^ 2) : Decay C := fun f g => by
  obtain ⟨B1, h1⟩ := d _ _ (posH_nn f) (posH_nn g)
  obtain ⟨B2, h2⟩ := d _ _ (posH_nn f) (posH_nn ((-1 : ℝ) • g))
  obtain ⟨B3, h3⟩ := d _ _ (posH_nn ((-1 : ℝ) • f)) (posH_nn g)
  obtain ⟨B4, h4⟩ := d _ _ (posH_nn ((-1 : ℝ) • f)) (posH_nn ((-1 : ℝ) • g))
  refine ⟨B1 + B2 + B3 + B4, fun t ht => ?_⟩
  have p : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → 0 ≤ C f (slide (tvec t) g) := fun f g hf hg => h.pos _ _ hf fun y => by rw [slide_val]; exact hg _
  have e : C f (slide (tvec t) g) = C (posH f) (slide (tvec t) (posH g)) - C (posH f) (slide (tvec t) (posH ((-1 : ℝ) • g)))
      - (C (posH ((-1 : ℝ) • f)) (slide (tvec t) (posH g)) - C (posH ((-1 : ℝ) • f)) (slide (tvec t) (posH ((-1 : ℝ) • g)))) := by
    conv_lhs => rw [posH_sub f, posH_sub g, slide_sub, sub_l h, sub_r h, sub_r h]
  have a1 := h1 t ht
  have a2 := h2 t ht
  have a3 := h3 t ht
  have a4 := h4 t ht
  have b1 := p _ _ (posH_nn f) (posH_nn g)
  have b2 := p _ _ (posH_nn f) (posH_nn ((-1 : ℝ) • g))
  have b3 := p _ _ (posH_nn ((-1 : ℝ) • f)) (posH_nn g)
  have b4 := p _ _ (posH_nn ((-1 : ℝ) • f)) (posH_nn ((-1 : ℝ) • g))
  rw [e, add_div, add_div, add_div, abs_le]
  constructor <;> linarith

lemma ww_nn {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (y) : 0 ≤ ww f.1 y := by
  by_cases k : f.1 y = 0
  · simp [ww, k]
  · have : 0 < y 3 := f.2 (subset_tsupport _ k)
    unfold ww; have := f0 y; positivity

lemma WW_val (f : HTest) (y) : WW (inside f) y = ww f.1 y := rfl

lemma ww_slide (b) (f : HTest) (y) : ww (slide b f).1 y = ww f.1 (y - hvec b) := by
  unfold ww
  rw [slide_val, Pi.sub_apply, hvec_three, sub_zero]

section fl
variable {ρ ρ' : ℕ → Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
  (hK : Le K) {C : HTest → HTest → ℝ} (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g)))
include F hK two

/-- **Decay in time, for all couplings up to the critical one.** -/
theorem Fl.decay (h : HalfCov C) : Decay C := decay_of h fun f g f0 g0 => by
  obtain ⟨R₁, hR₁⟩ := Dom.supp_cube (ww_supp (inside f))
  obtain ⟨R₂, hR₂⟩ := Dom.supp_cube (ww_supp (inside g))
  set R := max (max R₁ R₂) 1
  have R1 : 1 ≤ R := le_max_right _ _
  have r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
  have r2 : ∀ y, ww g.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₂ y hy i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M, M0, hM⟩ := bdd_abs (WW (inside f))
  obtain ⟨N, N0, hN⟩ := bdd_abs (WW (inside g))
  have c0 : 0 ≤ c := zero_le_one.trans F.c1
  set B := 944784 * R ^ 8 * c * M * N with hB
  have B0 : 0 ≤ B := by positivity
  set A := (C f f + C g g) / 2 with hA
  have A0 : 0 ≤ A := by have := h.nonneg f; have := h.nonneg g; positivity
  refine ⟨B + 16 * R ^ 2 * A, fun t ht => ?_⟩
  have t0 : 0 < t := by linarith
  rcases le_total (4 * (R : ℝ)) t with k | k
  · have q : B ≤ B + 16 * R ^ 2 * A := le_add_of_nonneg_right (by positivity)
    refine (F.lim_le hK two (B := B / t ^ 2) f0 (fun y => by rw [slide_val]; exact g0 _) ?_).trans (div_le_div_of_nonneg_right q (by positivity))
    filter_upwards [F.s.scale.eventually_ge_atTop 8] with n hn
    have s0 : 0 < sg (GJ (ρ' n) (J n).toNNReal) (L n) := by rw [← F.size]; exact F.pos n hn
    exact cov_far (F.low n) c0 (by omega) s0 R1 k (b := hvec (tvec t)) (by rw [hvec_time, tvec_self]) (ww_nn f0) (ww_nn fun y => by rw [slide_val]; exact g0 _) (fun y => (le_abs_self _).trans (hM y))
      (fun y => by rw [WW_val, ww_slide]; exact (le_abs_self _).trans (hN _)) r1 fun y hy i => by
        rw [WW_val, ww_slide] at hy; exact r2 _ hy i
  · have a := cov_le h f (slide (tvec t) g)
    rw [h.transl] at a
    refine a.trans ?_
    rw [← hA, le_div_iff₀ (by positivity)]
    have : t ^ 2 ≤ 16 * (R : ℝ) ^ 2 := by nlinarith
    nlinarith

end fl

end RealTime.AdsT
