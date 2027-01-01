import RealTime.GapStatement
import RealTime.GapRefl
import DSTriviality.Bridge
import Mathlib.Probability.Independence.Integration

/-!
# The reflection inequality with single-spin measures that depend on the site

`φ⁴` spins with parameters `l x`, `b x` are multiples `c x = (l x)^(-1/4)` of spins with parameters `1, B` and an additional diagonal coupling (`av_scale`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality FlatTriviality

section pi
variable {V : Type} [Fintype V]

/-- The product of measures with densities. -/
lemma pi_dens (μ : V → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] {g : V → ℝ → ℝ≥0∞} (hg : ∀ x, Measurable (g x)) [∀ x, SigmaFinite ((μ x).withDensity (g x))] :
    Measure.pi (fun x => (μ x).withDensity (g x)) = (Measure.pi μ).withDensity fun φ => ∏ x, g x (φ x) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (Set.univ.pi s).indicator (fun φ : V → ℝ => ∏ x, g x (φ x)) = fun φ => ∏ x, (s x).indicator (g x) (φ x) := by
    ext φ
    classical
    by_cases h : φ ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun x _ => (Set.indicator_of_mem (h x trivial) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨x, hx⟩ := h
      exact (Finset.prod_eq_zero (mem_univ x) (Set.indicator_of_notMem hx _)).symm
  have hi := fun x => (hg x).indicator (hs x)
  have I : ProbabilityTheory.iIndepFun (fun x (φ : V → ℝ) => (s x).indicator (g x) (φ x)) (Measure.pi μ) := ProbabilityTheory.iIndepFun_pi fun x => (hi x).aemeasurable
  rw [e, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun univ _ I fun x => (hi x).comp (measurable_pi_apply x)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [(measurePreserving_eval μ x).lintegral_comp (hi x), lintegral_indicator (hs x), withDensity_apply _ (hs x)]

/-- `φ⁴` spins with parameters `l`, `b` are multiples of spins with parameters `1`, `B`. -/
lemma site_scale {l b B c : ℝ} (c0 : 0 < c) (hc : l * c ^ 4 = 1) : ∃ A : ℝ, 0 < A ∧
    phiSpin l b = ((GS.nphi 1 (2 * B)).withDensity fun t => ENNReal.ofReal (A * Real.exp ((B - b * c ^ 2) * t ^ 2))).map (c * ·) := by
  have z0 := GS.nrmz_pos (mu := 2 * B) (l := 1) one_pos
  refine ⟨c * GS.nrmz 1 (2 * B), mul_pos c0 z0, ?_⟩
  have d0 : Measurable fun t => ENNReal.ofReal (GS.dens 1 (2 * B) t / GS.nrmz 1 (2 * B)) := by unfold GS.dens; fun_prop
  have d1 : Measurable fun t : ℝ => ENNReal.ofReal (c * GS.nrmz 1 (2 * B) * Real.exp ((B - b * c ^ 2) * t ^ 2)) := by fun_prop
  have mE : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2)) := by fun_prop
  have mc : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  unfold GS.nphi phiSpin
  rw [← withDensity_mul _ d0 d1]
  have e : ((fun t => ENNReal.ofReal (GS.dens 1 (2 * B) t / GS.nrmz 1 (2 * B))) * fun t : ℝ => ENNReal.ofReal (c * GS.nrmz 1 (2 * B) * Real.exp ((B - b * c ^ 2) * t ^ 2)))
      = fun t => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(l * (c * t) ^ 4) - b * (c * t) ^ 2)) := by
    ext t
    have d : GS.dens 1 (2 * B) t = Real.exp (-t ^ 4 - B * t ^ 2) := by unfold GS.dens; congr 1; ring
    rw [Pi.mul_apply, d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul c0.le]
    congr 1
    have : -(l * (c * t) ^ 4) - b * (c * t) ^ 2 = (-t ^ 4 - B * t ^ 2) + (B - b * c ^ 2) * t ^ 2 := by linear_combination (-t ^ 4) * hc
    rw [this, Real.exp_add, div_mul_eq_mul_div, div_eq_iff z0.ne']
    ring
  rw [e]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply mc hs, withDensity_apply _ (mc hs), withDensity_apply _ hs, lintegral_const_mul _ (by fun_prop), ← lintegral_indicator hs, ← lintegral_indicator (mc hs)]
  have v := Real.map_volume_mul_left c0.ne'
  have w : ∫⁻ t, s.indicator (fun s : ℝ => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2))) (c * t) = ENNReal.ofReal |c⁻¹| * ∫⁻ t, s.indicator (fun s : ℝ => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2))) t := by
    rw [← lintegral_map (mE.indicator hs) mc, v, lintegral_smul_measure, smul_eq_mul]
  have i : (fun t => ((c * ·) ⁻¹' s).indicator (fun t : ℝ => ENNReal.ofReal (Real.exp (-(l * (c * t) ^ 4) - b * (c * t) ^ 2))) t) = fun t => s.indicator (fun s : ℝ => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2))) (c * t) := rfl
  rw [i, w, ← mul_assoc, ← ENNReal.ofReal_mul c0.le, abs_of_pos (inv_pos.2 c0), mul_inv_cancel₀ c0.ne', ENNReal.ofReal_one, one_mul]

/-- The couplings of the scaled spins. -/
def kS (K : V → V → ℝ) [DecidableEq V] (b c : V → ℝ) (B : ℝ) (x y : V) : ℝ := c x * c y * K x y + if x = y then 2 * (B - b x * c x ^ 2) else 0

/-- **Scaling**: averages with site-dependent laws, as averages with one law. -/
theorem av_scale [DecidableEq V] {l b c : V → ℝ} (B : ℝ) (c0 : ∀ x, 0 < c x) (hc : ∀ x, l x * c x ^ 4 = 1) (K : V → V → ℝ) {F : (V → ℝ) → ℝ} (mF : Measurable F) :
    finAv (fun x => phiSpin (l x) (b x)) K F = Spin.ev (GS.nphi 1 (2 * B)) (kS K b c B) fun φ => F fun x => c x * φ x := by
  choose A A0 hA using fun x => site_scale (l := l x) (b := b x) (B := B) (c0 x) (hc x)
  have pr := GS.nphi_prob (l := 1) (mu := 2 * B) one_pos
  have sf : ∀ x, SigmaFinite ((GS.nphi 1 (2 * B)).withDensity fun t => ENNReal.ofReal (A x * Real.exp ((B - b x * c x ^ 2) * t ^ 2))) := fun x => inferInstance
  have sg : ∀ x, SigmaFinite (((GS.nphi 1 (2 * B)).withDensity fun t => ENNReal.ofReal (A x * Real.exp ((B - b x * c x ^ 2) * t ^ 2))).map (c x * ·)) := fun x => by rw [← hA x]; infer_instance
  have e1 : Measure.pi (fun x => phiSpin (l x) (b x)) = ((Measure.pi fun _ : V => GS.nphi 1 (2 * B)).withDensity fun φ => ∏ x, ENNReal.ofReal (A x * Real.exp ((B - b x * c x ^ 2) * φ x ^ 2))).map fun φ x => c x * φ x := by
    rw [show (fun x => phiSpin (l x) (b x)) = fun x => _ from funext hA,
      ← pi_dens (fun _ : V => GS.nphi 1 (2 * B)) (g := fun x t => ENNReal.ofReal (A x * Real.exp ((B - b x * c x ^ 2) * t ^ 2))) fun x => by fun_prop, ← Measure.pi_map_pi fun x => (measurable_const_mul (c x)).aemeasurable]
  have mm : Measurable fun (φ : V → ℝ) x => c x * φ x := by fun_prop
  have key : ∀ {H : (V → ℝ) → ℝ}, Measurable H → ∫ φ, H φ ∂Measure.pi (fun x => phiSpin (l x) (b x)) = (∏ x, A x) * ∫ φ, H (fun x => c x * φ x) * Real.exp (∑ x, (B - b x * c x ^ 2) * φ x ^ 2) ∂Measure.pi fun _ : V => GS.nphi 1 (2 * B) := fun {H} mH => by
    rw [e1, integral_map mm.aemeasurable mH.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun φ => ENNReal.prod_lt_top fun x _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [ENNReal.toReal_prod, Finset.prod_congr rfl fun x _ => ENNReal.toReal_ofReal (mul_pos (A0 x) (Real.exp_pos _)).le, Finset.prod_mul_distrib, ← Real.exp_sum, smul_eq_mul]
    ring
  have px : ∀ φ : V → ℝ, Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * (c x * φ x) * (c y * φ y)) * Real.exp (∑ x, (B - b x * c x ^ 2) * φ x ^ 2) = Real.exp (PhiFour.pair (kS K b c B) φ) := fun φ => by
    rw [← Real.exp_add]
    congr 1
    unfold PhiFour.pair kS
    have : ∀ x, ∑ y, (c x * c y * K x y + if x = y then 2 * (B - b x * c x ^ 2) else 0) * φ x * φ y = ∑ y, K x y * (c x * φ x) * (c y * φ y) + 2 * (B - b x * c x ^ 2) * φ x * φ x := fun x => by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, mul_add, Finset.mul_sum (s := univ) (f := fun x => 2 * (B - b x * c x ^ 2) * φ x * φ x)]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  unfold finAv Spin.ev
  rw [key (by fun_prop), key (by fun_prop), mul_div_mul_left _ _ (Finset.prod_pos fun x _ => A0 x).ne']
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [mul_assoc, px]
  · refine integral_congr_ae (ae_of_all _ fun φ => px φ)

end pi

section main
variable {V : Type} [Fintype V] [DecidableEq V] {θ : V → V} {U P : Finset V} {K : V → V → ℝ}

theorem refl_phi_all : ReflPhi := fun V _ _ θ U P K M l b l0 lθ bθ x y => by
  set c : V → ℝ := fun x => √√(1 / l x) with hc
  have c0 : ∀ x, 0 < c x := fun x => Real.sqrt_pos.2 (Real.sqrt_pos.2 (one_div_pos.2 (l0 x)))
  have c4 : ∀ x, l x * c x ^ 4 = 1 := fun x => by
    have h : c x ^ 4 = 1 / l x := by
      rw [show c x ^ 4 = (c x ^ 2) ^ 2 by ring, hc]
      dsimp only
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (one_div_pos.2 (l0 x)).le]
    rw [h, mul_one_div_cancel (l0 x).ne']
  have cθ : ∀ x, c (θ x) = c x := fun x => by rw [hc]; dsimp only; rw [lθ]
  -- a large mass term
  set B : ℝ := ∑ x, |b x * c x ^ 2 - c x ^ 2 * K x x / 2| with hB
  have Bx : ∀ x, 0 ≤ kS K b c B x x := fun x => by
    have a := Finset.single_le_sum (f := fun x => |b x * c x ^ 2 - c x ^ 2 * K x x / 2|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have a := (le_abs_self _).trans a
    unfold kS; rw [ite_eq_left rfl]
    change _ ≤ B at a
    nlinarith
  have J0 : ∀ x y, 0 ≤ kS K b c B x y := fun x y => by
    by_cases h : x = y
    · subst h; exact Bx x
    · unfold kS; rw [ite_eq_right h, add_zero]; exact mul_nonneg (mul_pos (c0 x) (c0 y)).le (M.ferro x y h)
  let J : V → V → ℝ≥0 := fun x y => ⟨kS K b c B x y, J0 x y⟩
  have iθ : ∀ x y, θ x = θ y ↔ x = y := fun x y => ⟨fun h => by have := congrArg θ h; rwa [M.inv, M.inv] at this, fun h => by rw [h]⟩
  have m : Mi θ U P J := by
    refine ⟨M.inv, M.fix, M.cover, fun x h => (M.disj x h).1, fun x h => (M.disj x h).2, fun x y => NNReal.eq ?_, fun x y => NNReal.eq ?_, fun x hx y hy => NNReal.eq ?_⟩
    · change kS K b c B x y = kS K b c B y x
      unfold kS
      by_cases h : x = y
      · rw [h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), M.symm x y]; ring
    · change kS K b c B (θ x) (θ y) = kS K b c B x y
      unfold kS
      simp only [iθ, cθ, M.refl, bθ]
    · change kS K b c B x y = 0
      have h := M.noBond x hx _ hy
      rw [M.inv] at h
      have n : x ≠ y := fun e => (M.disj x hx).1 (e ▸ hy)
      unfold kS
      rw [h, ite_eq_right n]; ring
  have key := refG_phi one_pos (2 * B) V θ U P J m x y
  have mF : ∀ {W : Type} [Fintype W] (x y : W), Measurable fun φ : W → ℝ => φ x * φ y := fun x y => by fun_prop
  have sV : ∀ x y : V, finAv (fun x => phiSpin (l x) (b x)) K (fun φ => φ x * φ y) = c x * c y * Spin.G (GS.nphi 1 (2 * B)) (fun a b : V => (J a b : ℝ)) x y := fun x y => by
    rw [av_scale B c0 c4 K (mF x y)]
    exact (congrArg (Spin.ev (GS.nphi 1 (2 * B)) (kS K b c B)) (funext fun φ => by ring : _ = fun φ : V → ℝ => c x * c y * (φ x * φ y))).trans (Spin.ev_mul _ _ _)
  have sU : finAv (fun u : U => phiSpin (l u) (b u)) (fun u v : U => K u v) (fun φ => φ x * φ y) = c x * c y * Spin.G (GS.nphi 1 (2 * B)) (fun a b : U => (J a b : ℝ)) x y := by
    rw [av_scale (l := fun u : U => l u) (b := fun u : U => b u) (c := fun u : U => c u) B (fun u => c0 u) (fun u => c4 u) (fun u v : U => K u v) (mF x y)]
    have e : kS (fun u v : U => K u v) (fun u => b u) (fun u => c u) B = fun a b : U => (J a b : ℝ) := by
      ext u v
      change _ = kS K b c B u v
      unfold kS
      simp only [Subtype.ext_iff]
    rw [e]
    exact (congrArg (Spin.ev (GS.nphi 1 (2 * B)) fun a b : U => (J a b : ℝ)) (funext fun φ => by ring : _ = fun φ : U → ℝ => c x * c y * (φ x * φ y))).trans (Spin.ev_mul _ _ _)
  rw [sV, sU, sV, cθ, ← mul_add]
  exact mul_le_mul_of_nonneg_left key (mul_pos (c0 x) (c0 y)).le

/-- For Ising spins the diagonal of the couplings does not matter. -/
lemma ising_diag {W : Type} [Fintype W] [DecidableEq W] (K : W → W → ℝ) (F : (W → ℝ) → ℝ) : finAv (fun _ => isingSpin) K F = Spin.ev (Spin.ising 1) (fun x y : W => if x = y then 0 else K x y) F := by
  have fin : IsFiniteMeasure isingSpin := (Spin.ising_law 1).fin
  have one : ∀ᵐ s ∂isingSpin, s ^ 2 = 1 := by
    unfold isingSpin
    rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
    simp
  have all : ∀ᵐ φ : W → ℝ ∂Measure.pi fun _ : W => isingSpin, ∀ x, φ x ^ 2 = 1 := ae_all_iff.2 fun x =>
    (Measure.quasiMeasurePreserving_eval (fun _ : W => isingSpin) x).ae one
  have e : ∀ᵐ φ : W → ℝ ∂Measure.pi fun _ : W => isingSpin, Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) = Real.exp (1 / 2 * ∑ x, K x x) * Real.exp (PhiFour.pair (fun x y : W => if x = y then 0 else K x y) φ) := all.mono fun φ h => by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    change _ = 1 / 2 * ∑ x, K x x + 1 / 2 * ∑ x, ∑ y, (if x = y then 0 else K x y) * φ x * φ y
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (1 / 2 * ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ y, K x y * φ x * φ y = (if x = y then K x y else 0) + (if x = y then 0 else K x y) * φ x * φ y := fun y => by
      by_cases q : x = y
      · subst q; simp only [ite_true]; have := h x; linear_combination K x x * this
      · simp [q]
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  unfold finAv Spin.ev
  have a1 : ∫ φ : W → ℝ, F φ * Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) ∂Measure.pi (fun _ : W => isingSpin)
      = Real.exp (1 / 2 * ∑ x, K x x) * ∫ φ : W → ℝ, F φ * Real.exp (PhiFour.pair (fun x y : W => if x = y then 0 else K x y) φ) ∂Measure.pi (fun _ : W => isingSpin) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (e.mono fun φ h => by dsimp only; rw [h]; ring)
  have a2 : ∫ φ : W → ℝ, Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) ∂Measure.pi (fun _ : W => isingSpin)
      = Real.exp (1 / 2 * ∑ x, K x x) * ∫ φ : W → ℝ, Real.exp (PhiFour.pair (fun x y : W => if x = y then 0 else K x y) φ) ∂Measure.pi (fun _ : W => isingSpin) := by
    rw [← integral_const_mul]
    exact integral_congr_ae e
  rw [a1, a2, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem refl_ising_all : ReflIsing := fun V _ _ θ U P K M x y => by
  have J0 : ∀ x y : V, 0 ≤ if x = y then 0 else K x y := fun x y => by split_ifs with h; exacts [le_rfl, M.ferro x y h]
  let J : V → V → ℝ≥0 := fun x y => ⟨if x = y then 0 else K x y, J0 x y⟩
  have iθ : ∀ x y, θ x = θ y ↔ x = y := fun x y => ⟨fun h => by have := congrArg θ h; rwa [M.inv, M.inv] at this, fun h => by rw [h]⟩
  have m : Mi θ U P J := by
    refine ⟨M.inv, M.fix, M.cover, fun x h => (M.disj x h).1, fun x h => (M.disj x h).2, fun x y => NNReal.eq ?_, fun x y => NNReal.eq ?_, fun x hx y hy => NNReal.eq ?_⟩
    · change (if x = y then 0 else K x y) = if y = x then 0 else K y x
      simp only [eq_comm (a := x), M.symm x y]
    · change (if θ x = θ y then 0 else K (θ x) (θ y)) = if x = y then 0 else K x y
      simp only [iθ, M.refl]
    · change (if x = y then 0 else K x y) = 0
      have h := M.noBond x hx _ hy
      rw [M.inv] at h
      rw [h, ite_self]
  have key := refG_ising m (fun x => NNReal.eq (ite_eq_left rfl)) x y
  have e : (fun u v : U => if u = v then 0 else K u v) = fun a b : U => (J a b : ℝ) := by
    ext u v
    change _ = if (u : V) = v then 0 else K u v
    simp only [Subtype.ext_iff]
  rw [ising_diag, ising_diag, ising_diag, e]
  exact key

end main
end RealTime.Gap
