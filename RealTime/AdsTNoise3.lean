import RealTime.AdsTNoise2
import RealTime.AdsTWhite
import RealTime.AdsTRg

/-!
# The white noise below the critical coupling, exactly
-/

open MeasureTheory ProbabilityTheory Filter Topology
open FlatTriviality DSTriviality DSTriviality.Flat

namespace RealTime.AdsT

lemma noise_ww (f h : HTest) : noiseC f h = 1 / 16 * ∫ y, WW (inside f) y * WW (inside h) y := by
  unfold noiseC
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [WW_val, ww]
  rw [show y 3 ^ 6 = y 3 ^ 3 * y 3 ^ 3 by ring, div_eq_mul_inv, mul_inv]; ring

lemma noise_int (f h : HTest) : Integrable fun y => WW (inside f) y * WW (inside h) y :=
  ((WW (inside f)).1.continuous.mul (WW (inside h)).1.continuous).integrable_of_hasCompactSupport (WW (inside f)).hasCompactSupport.mul_right

lemma noise_symm (f h : HTest) : noiseC f h = noiseC h f := by unfold noiseC; simp only [mul_comm]

lemma noise_sub (f g h : HTest) : noiseC (f - g) h = noiseC f h - noiseC g h := by
  rw [noise_ww, noise_ww, noise_ww, ← mul_sub, ← integral_sub (noise_int f h) (noise_int g h)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [WW_val, ww, sub_val]; ring

theorem noise_fixed : NoiseFixed := fun m m0 => funext fun f => funext fun h => by
  unfold rgC noiseC
  have e : ∀ y : Fin 4 → ℝ, (dil 0 (Real.log m) f).1 y * (dil 0 (Real.log m) h).1 y / y 3 ^ 6 = m⁻¹ ^ 6 * (fun u : Fin 4 → ℝ => f.1 u * h.1 u / u 3 ^ 6) (m⁻¹ • y) := fun y => by
    rw [dil_val, dil_val]
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, Real.exp_neg, Real.exp_log m0, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  have c := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) (fun u : Fin 4 → ℝ => f.1 u * h.1 u / u 3 ^ 6) m⁻¹ (hR := by positivity)
  simp only [Module.finrank_fin_fun, smul_eq_mul] at c
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  dsimp only
  rw [c]
  field_simp

section main
variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (hM : MassLe K) {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ')
include hK hM g g2

/-- Every limit is the white noise. -/
lemma noise_eq (sq : 0 < ∫ x, x ^ 2 ∂ρ') {J' : ℝ} (hs : J'.toNNReal ∈ Sub ρ') {J M2 L μ σ} (s : Seq ρ K J M2 L μ σ) (hJ : ∀ n, J n ≤ J') {B : ℝ} (hB : ∀ n, M2 n ≤ B) {C : HTest → HTest → ℝ} (h : HalfCov C)
    (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g))) : C = noiseC := by
  have p : ∀ f k : HTest, C (posH f) (posH k) = noiseC (posH f) (posH k) := fun f k => by
    rw [noise_ww]; exact white_exact g g2 hK.le hM sq hs s hJ hB two (posH_nn f) (posH_nn k)
  have r : ∀ f g k : HTest, noiseC k (f - g) = noiseC k f - noiseC k g := fun f g k => by rw [noise_symm, noise_sub, noise_symm f, noise_symm g]
  refine funext fun f => funext fun k => ?_
  rw [posH_sub f, posH_sub k, sub_l h, sub_r h, sub_r h, noise_sub, r, r, p, p, p, p]

/-- **The whole sequence converges.** -/
theorem noise_lim (sq : 0 < ∫ x, x ^ 2 ∂ρ') {J' : ℝ} (hs : J'.toNNReal ∈ Sub ρ') {J M2 L μ σ} (s : Seq ρ K J M2 L μ σ) (hJ : ∀ n, J n ≤ J') {B : ℝ} (hB : ∀ n, M2 n ≤ B) : FieldLim L μ σ noiseC := by
  obtain ⟨c, C₀, mk⟩ := fl_one g g2
  have sub : ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → Seq ρ K (J ∘ ns) (M2 ∘ ns) (L ∘ ns) (μ ∘ ns) (σ ∘ ns) := fun h =>
    ⟨fun n => s.crit _, fun n => s.mass _, s.scale.comp h, fun n => s.flat _, fun n => s.ads _⟩
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ, HalfCov noiseC ∧
      ∀ f g : HTest, Tendsto (fun i => ∫ φ, TA (Sig (μ (ns (ms i))) (L (ns (ms i)))) (L (ns (ms i))) f.1 φ * TA (Sig (μ (ns (ms i))) (L (ns (ms i)))) (L (ns (ms i))) g.1 φ ∂(σ (ns (ms i)) : Measure (Site → ℝ))) atTop (𝓝 (noiseC f g)) := fun ns h => by
    obtain ⟨ms, C, mono, hC, lim⟩ := ads_limit hK (mk (sub h)).s
    have e := noise_eq hK hM g g2 sq hs (sub (h.comp mono.tendsto_atTop)) (fun n => hJ _) (fun n => hB _) hC lim
    rw [e] at hC lim
    exact ⟨ms, hC, lim⟩
  obtain ⟨-, h, -⟩ := key id tendsto_id
  have two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (noiseC f g)) := fun f g =>
    tendsto_of_subseq_tendsto fun ns hn => by
      obtain ⟨ms, -, lim⟩ := key ns hn
      exact ⟨ms, lim f g⟩
  exact ⟨two, fun k f => law_limit hK (mk s).s h (fun f => by simpa only [_root_.sq] using two f f) f⟩

end main

end RealTime.AdsT
