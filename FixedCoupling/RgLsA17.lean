import FixedCoupling.RgStE4
import FixedCoupling.RgStG2
import FixedCoupling.RgLsA12
/-!
Package S4b (first half), part 17: tame random functions: smooth in the field, Taylor norm `≤ B(χ) W(ζ)` with all moments of `W`. They form an algebra, and the
expectation of a tame function is smooth with `‖E F‖ ≤ E ‖F‖`.
-/
open Finset MeasureTheory
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Seminorm ℝ E}

omit [IsProbabilityMeasure μ] in
theorem lsA_T_aem {F : E → Ω → ℂ} (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hF : ∀ o, ContDiff ℝ ∞ fun x => F x o) (χ : E) : AEMeasurable (fun o => norm_T p (fun x => F x o) χ) μ := by
  unfold norm_T
  refine AEMeasurable.tsum fun n => ?_
  unfold norm_A
  refine AEMeasurable.const_mul ?_ _
  have h : LowerSemicontinuous fun D : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ => ⨆ (f : Fin n → E) (_ : ∀ i, p (f i) ≤ 1), ‖D f‖ₑ :=
    lowerSemicontinuous_iSup fun f => lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ f).continuous.enorm)
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ)
  exact h.measurable.comp_aemeasurable (norm_aesm_iter hm hF n χ).aemeasurable

/-- All powers are integrable. -/
structure lsA_AM (μ : Measure Ω) (W : Ω → ℝ) : Prop where
  nn : ∀ o, 0 ≤ W o
  int : ∀ q : ℕ, Integrable (fun o => W o ^ q) μ
lemma lsA_AM.int1 {W : Ω → ℝ} (h : lsA_AM μ W) : Integrable W μ := by simpa using h.int 1
lemma lsA_AM.const {c : ℝ} (hc : 0 ≤ c) : lsA_AM μ (fun _ => c) := ⟨fun _ => hc, fun _ => integrable_const _⟩
lemma lsA_AM.mul {W W' : Ω → ℝ} (h : lsA_AM μ W) (h' : lsA_AM μ W') : lsA_AM μ fun o => W o * W' o := by
  refine ⟨fun o => mul_nonneg (h.nn o) (h'.nn o), fun q => ?_⟩
  refine ((h.int (q * 2)).add (h'.int (q * 2))).mono' ((h.int1.1.mul h'.int1.1).pow q) (ae_of_all _ fun o => ?_)
  have a := pow_nonneg (h.nn o) q
  have b := pow_nonneg (h'.nn o) q
  change ‖(W o * W' o) ^ q‖ ≤ W o ^ (q * 2) + W' o ^ (q * 2)
  rw [mul_pow, Real.norm_of_nonneg (mul_nonneg a b), pow_mul, pow_mul]
  nlinarith [sq_nonneg (W o ^ q - W' o ^ q)]
lemma lsA_AM.mono {W W' : Ω → ℝ} (h : lsA_AM μ W) (hm : AEStronglyMeasurable W' μ) (h0 : ∀ o, 0 ≤ W' o) (hl : ∀ o, W' o ≤ W o) : lsA_AM μ W' :=
  ⟨h0, fun q => (h.int q).mono' (hm.pow q) (ae_of_all _ fun o => by rw [Real.norm_of_nonneg (pow_nonneg (h0 o) q)]; exact pow_le_pow_left₀ (h0 o) (hl o) q)⟩

/-- Tame functions. -/
structure lsA_Tame (p : Seminorm ℝ E) (μ : Measure Ω) (F : E → Ω → ℂ) : Prop where
  meas : ∀ x, AEStronglyMeasurable (F x) μ
  sm : ∀ o, ContDiff ℝ ∞ fun x => F x o
  bd : ∃ (B : E → ℝ) (W : Ω → ℝ), Continuous B ∧ (∀ x, 0 ≤ B x) ∧ lsA_AM μ W ∧ ∀ o x, norm_T p (fun y => F y o) x ≤ ENNReal.ofReal (B x * W o)

lemma lsA_Tame.det {F : E → ℂ} (hF : ContDiff ℝ ∞ F) {B : E → ℝ} (hB : Continuous B) (h0 : ∀ x, 0 ≤ B x) (h : ∀ x, norm_T p F x ≤ ENNReal.ofReal (B x)) :
    lsA_Tame p μ fun x _ => F x :=
  ⟨fun _ => aestronglyMeasurable_const, fun _ => hF, B, fun _ => 1, hB, h0, lsA_AM.const zero_le_one, fun _ x => by simpa using h x⟩
lemma lsA_Tame.const (c : ℂ) : lsA_Tame p μ fun (_ : E) (_ : Ω) => c :=
  lsA_Tame.det contDiff_const (B := fun _ => ‖c‖) continuous_const (fun _ => norm_nonneg _) fun x => by rw [norm_T_const, ofReal_norm]

variable {F F' : E → Ω → ℂ}
lemma lsA_Tame.mul (h : lsA_Tame p μ F) (h' : lsA_Tame p μ F') : lsA_Tame p μ fun x o => F x o * F' x o := by
  obtain ⟨B, W, hB, B0, hW, b⟩ := h.bd
  obtain ⟨B', W', hB', B0', hW', b'⟩ := h'.bd
  refine ⟨fun x => (h.meas x).mul (h'.meas x), fun o => (h.sm o).mul (h'.sm o), fun x => B x * B' x, fun o => W o * W' o, hB.mul hB', fun x => mul_nonneg (B0 x) (B0' x), hW.mul hW', fun o x => ?_⟩
  refine (norm_T_mul_le p (h.sm o) (h'.sm o) x).trans ((mul_le_mul' (b o x) (b' o x)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (mul_nonneg (B0 x) (hW.nn o))]; congr 1; ring
lemma lsA_Tame.add (h : lsA_Tame p μ F) (h' : lsA_Tame p μ F') : lsA_Tame p μ fun x o => F x o + F' x o := by
  obtain ⟨B, W, hB, B0, hW, b⟩ := h.bd
  obtain ⟨B', W', hB', B0', hW', b'⟩ := h'.bd
  have w1 : lsA_AM μ fun o => 1 + W o := ⟨fun o => by have := hW.nn o; positivity, fun q => by
    simp only [add_pow, one_pow, one_mul]
    exact integrable_finsetSum _ fun i _ => (hW.int _).mul_const _⟩
  have w2 : lsA_AM μ fun o => 1 + W' o := ⟨fun o => by have := hW'.nn o; positivity, fun q => by
    simp only [add_pow, one_pow, one_mul]
    exact integrable_finsetSum _ fun i _ => (hW'.int _).mul_const _⟩
  refine ⟨fun x => (h.meas x).add (h'.meas x), fun o => (h.sm o).add (h'.sm o), fun x => B x + B' x, fun o => (1 + W o) * (1 + W' o), hB.add hB', fun x => add_nonneg (B0 x) (B0' x), w1.mul w2, fun o x => ?_⟩
  refine (norm_T_add_le p (h.sm o) (h'.sm o) x).trans ((add_le_add (b o x) (b' o x)).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (B0 x) (hW.nn o)) (mul_nonneg (B0' x) (hW'.nn o))]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 := B0 x; have a2 := B0' x; have a3 := hW.nn o; have a4 := hW'.nn o
  nlinarith [mul_nonneg a1 a4, mul_nonneg a2 a3, mul_nonneg (mul_nonneg a1 a3) a4, mul_nonneg (mul_nonneg a2 a3) a4]
lemma lsA_Tame.sum {ι : Type*} (s : Finset ι) {F : ι → E → Ω → ℂ} (h : ∀ i ∈ s, lsA_Tame p μ (F i)) : lsA_Tame p μ fun x o => ∑ i ∈ s, F i x o := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsA_Tame.const (p := p) (μ := μ) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma lsA_Tame.prod {ι : Type*} (s : Finset ι) {F : ι → E → Ω → ℂ} (h : ∀ i ∈ s, lsA_Tame p μ (F i)) : lsA_Tame p μ fun x o => ∏ i ∈ s, F i x o := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsA_Tame.const (p := p) (μ := μ) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma lsA_Tame.pow (h : lsA_Tame p μ F) (n : ℕ) : lsA_Tame p μ fun x o => F x o ^ n := by
  simpa using lsA_Tame.prod (range n) (F := fun _ => F) fun _ _ => h
lemma lsA_Tame.cmul (h : lsA_Tame p μ F) (c : ℂ) : lsA_Tame p μ fun x o => c * F x o := (lsA_Tame.const c).mul h
lemma lsA_Tame.mon {A v : E → Ω → ℂ} (hA : lsA_Tame p μ A) (hv : lsA_Tame p μ v) (κ : ℕ × ℕ) : lsA_Tame p μ fun x o => lsA_mon κ (A x o) (v x o) := by
  simp only [lsA_mon, div_eq_mul_inv]
  exact ((hA.pow _).mul (hv.pow _)).mul (lsA_Tame.const _)

theorem lsA_Tame.ex (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) (h : lsA_Tame p μ F) :
    (∀ x, Integrable (F x) μ) ∧ ContDiff ℝ ∞ (fun x => ∫ o, F x o ∂μ) ∧ ∀ χ, norm_T p (fun x => ∫ o, F x o ∂μ) χ ≤ ∫⁻ o, norm_T p (fun x => F x o) χ ∂μ := by
  obtain ⟨B, W, hB, B0, hW, b⟩ := h.bd
  obtain ⟨h1, h2, h3⟩ := stE_smooth p hp h.meas h.sm hW.int1 hW.nn hB b
  exact ⟨h1, h2, h3 p hp hC fun _ _ => le_rfl⟩

/-- Polynomials of `χ + ζ`. -/
lemma lsA_Tame.shift [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν] (hp : Continuous p) (hν : ∀ q : ℕ, Integrable (fun ζ => p ζ ^ q) ν)
    {K : ℕ} {F : E → ℂ} (hF : mom_pol (K + 1) F) (h0 : norm_T p F 0 ≠ ⊤) : lsA_Tame p ν fun x ζ => F (x + ζ) := by
  have hT : ∀ x, norm_T p F x ≤ ENNReal.ofReal ((norm_T p F 0).toReal * (1 + p x) ^ K) := fun x => by
    have := norm_T_poly p (hF.1.of_le (by exact_mod_cast le_top)) hF.2 x
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h0, ENNReal.ofReal_pow (by have := apply_nonneg p x; positivity), ENNReal.ofReal_add zero_le_one (apply_nonneg p x), ENNReal.ofReal_one]
  have w1 : lsA_AM ν fun ζ => (1 + p ζ) := ⟨fun o => by have := apply_nonneg p o; positivity, fun q => by
    simp only [add_pow, one_pow, one_mul]
    exact integrable_finsetSum _ fun i _ => (hν _).mul_const _⟩
  have w2 : lsA_AM ν fun ζ => (1 + p ζ) ^ K := ⟨fun o => pow_nonneg (w1.nn o) K, fun q => by simpa only [← pow_mul] using w1.int (K * q)⟩
  refine ⟨fun x => (hF.1.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable, fun o => hF.1.comp (contDiff_id.add contDiff_const),
    fun x => (norm_T p F 0).toReal * (1 + p x) ^ K, fun ζ => (1 + p ζ) ^ K, by fun_prop, fun x => by have := apply_nonneg p x; positivity, w2, fun ζ x => ?_⟩
  rw [stG_T_shift]
  refine (hT _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← mul_pow]
  have a1 := apply_nonneg p x; have a2 := apply_nonneg p ζ; have a3 := apply_nonneg p (x + ζ)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ENNReal.toReal_nonneg
  nlinarith [map_add_le_add p x ζ, mul_nonneg a1 a2]
end Rg
