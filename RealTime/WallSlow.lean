import RealTime.WallStatement
import RealTime.GapConf2

/-!
# The criterion for real spacings, in units of `ζ(a)`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.Dom RealTime.Gap
open DSTriviality.Phi4 (Cfg)

namespace RealTime.Wall

/-- The covariance for `Δ = 2` on test functions of `ℝ⁴`. -/
noncomputable def mir (F G : Test) : ℝ := massless F G - massless F (G.comp thR)

lemma covA_mir {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : covA green2 f h = mir (WW hf) (WW hh) := covA_two hf hh

lemma mir_bil (r : ℝ) : Bil fun F G => r * mir F G :=
  ⟨fun f g k => by unfold mir; rw [massless_bil.left, massless_bil.left]; ring, fun f g k => by
    have := massless_bil.refl.right f g k
    unfold mir; rw [massless_bil.right, this]; ring⟩

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (kl : Le K) (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

/-- A bound below for the scaled two-point functions. -/
def LowT (J : ℝ) (a s : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (r : ℝ) : Prop := ∀ F G : Test, PosIn F → PosIn G → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
  r * mir F G - ε ≤ (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) G φ ∂(σ n : Measure (Site → ℝ))

include g kl in
/-- The two-point functions, for test functions of any sign. -/
theorem mom_all {J : ℝ} (hJ : 0 ≤ J) {a s : ℕ → ℝ} (ap : ∀ n, 0 < a n) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n)) {r : ℝ} (low : LowT J a s σ r) (up : UpperLim J a s σ r)
    {F G : Test} (hF : In F) (hG : In G) : Tendsto (fun n => (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) G φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * mir F G)) := by
  have upT : ∀ F G : Test, PosIn F → PosIn G → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) G φ ∂(σ n : Measure (Site → ℝ)) ≤ r * mir F G + ε := fun F G pF pG ε ε0 => by
    filter_upwards [up (up3 F) (up3 G) (up3_in pF.2) (up3_in pG.2) (up3_nn pF) (up3_nn pG) ε ε0] with n hn
    simpa only [chiH_eq (up3_in pF.2) (ap n), chiH_eq (up3_in pG.2) (ap n), covA_mir (up3_in pF.2) (up3_in pG.2), WW_up3 pF.2, WW_up3 pG.2] using hn
  have z : Bil fun _ _ => (0 : ℝ) := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  have P := posT_in hF
  have P' := posT_in (neg_in hF)
  have Q := posT_in hG
  have Q' := posT_in (neg_in hG)
  rw [Metric.tendsto_atTop']
  intro ε ε0
  have e0 : 0 < ε / 24 := by linarith
  have pair : ∀ F G : Test, PosIn F → PosIn G → ∀ᶠ n in atTop, r * mir F G - 0 - ε / 24 ≤ (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) G φ ∂(σ n : Measure (Site → ℝ)) ∧
      (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) G φ ∂(σ n : Measure (Site → ℝ)) ≤ r * mir F G + ε / 24 := fun F G pF pG => by
    simpa only [sub_zero] using (low F G pF pG _ e0).and (upT F G pF pG _ e0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((pair _ _ P Q).and ((pair _ _ P Q').and ((pair _ _ P' Q).and (pair _ _ P' Q'))))
  refine ⟨N, fun n hn => ?_⟩
  have := sign_bound ((chi_bil g kl hJ (ap n) (hσ n)).smul (s n)⁻¹) (mir_bil r) z e0.le F G (hN n hn.le)
  rw [Real.dist_eq]; linarith

include M g g2 kl hK in
/-- **Two-point functions and laws**: if the bounds from above and below agree, the fields converge to the free field. -/
theorem two_lim {J : ℝ} (hJ : Critical ρ J) {a s : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ J a) {z : ℝ} (z0 : 0 < z) (sp : ∀ᶠ n in atTop, 0 < s n)
    (hs : Tendsto (fun n => s n / zeta ρ J (a n)) atTop (𝓝 z)) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n)) {r : ℝ} (low : LowT J a s σ r) (up : UpperLim J a s σ r) : TwoLim J a s σ r := by
  have J0 : 0 < J := hJ.1.1
  refine ⟨fun f h hf hh => ?_, fun k f hf c => ?_⟩
  · simpa only [chiH_eq hf (ap _), chiH_eq hh (ap _), covA_mir hf hh] using mom_all g kl J0.le ap hσ low up (WW_in hf) (WW_in hh)
  · set F : Test := ∑ i, c i • WW (hf i) with hF
    have iF : In F := comb_in (fun i => WW_in (hf i)) c
    have zp : ∀ᶠ n in atTop, 0 < zeta ρ J (a n) := by
      have T := (transform_of M).2 J hJ
      filter_upwards [a0.eventually_lt_const Real.pi_pos] with n hn using T.2.2.2.2.2.2.1 _ (ap n) hn
    have L2 := fun n (F : Test) => (chi_L2 g kl J0.le (ap n) (hσ n) F 1).2
    have cm : ∀ n φ, chi J (a n) F φ = ∑ i, c i * chi J (a n) (WW (hf i)) φ := fun n φ => chi_comb (ap n) _ c φ
    -- the variance
    have V : Tendsto (fun n => (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) F φ ∂(σ n : Measure Cfg)) atTop (𝓝 (r * ∑ i, ∑ j, c i * c j * covA green2 (f i) (f j))) := by
      have e : ∀ n, (s n)⁻¹ * ∫ φ, chi J (a n) F φ * chi J (a n) F φ ∂(σ n : Measure Cfg)
          = ∑ i, ∑ j, c i * c j * ((s n)⁻¹ * ∫ φ, chi J (a n) (WW (hf i)) φ * chi J (a n) (WW (hf j)) φ ∂(σ n : Measure Cfg)) := fun n => by
        have I : ∀ i j, Integrable (fun φ => chi J (a n) (WW (hf i)) φ * chi J (a n) (WW (hf j)) φ) (σ n : Measure Cfg) := fun i j => by
          have a1 := L2 n (WW (hf i)); have a2 := L2 n (WW (hf j))
          simp only [div_one] at a1 a2
          exact a1.integrable_mul a2
        have e1 : ∀ φ, chi J (a n) F φ * chi J (a n) F φ = ∑ i, ∑ j, c i * c j * (chi J (a n) (WW (hf i)) φ * chi J (a n) (WW (hf j)) φ) := fun φ => by
          rw [cm, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp only [e1]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (I i j).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (I i j).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; ring
      simp only [e, Finset.mul_sum]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have := (mom_all g kl J0.le ap hσ low up (WW_in (hf i)) (WW_in (hf j))).const_mul (c i * c j)
      rw [← covA_mir (hf i) (hf j)] at this
      refine this.trans (le_of_eq ?_)
      congr 1; ring
    set Vv := r * ∑ i, ∑ j, c i * c j * covA green2 (f i) (f j)
    obtain ⟨-, ch⟩ := chi_near M g g2 kl hK hJ ap a0 cr hσ iF
    -- the variance in units of `ζ`
    have W : Tendsto (fun n => ∫ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 (z * Vv)) := by
      refine (hs.mul V).congr' ?_
      filter_upwards [zp, sp] with n h1 h2
      have : ∀ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 = (zeta ρ J (a n))⁻¹ * (chi J (a n) F φ * chi J (a n) F φ) := fun φ => by rw [div_pow, Real.sq_sqrt h1.le]; ring
      simp only [this]
      rw [integral_const_mul]; field_simp
    have q : Tendsto (fun n => √(zeta ρ J (a n)) / √(s n)) atTop (𝓝 (√z)⁻¹) := by
      have := (Real.continuous_sqrt.tendsto z).comp hs
      refine (this.inv₀ (Real.sqrt_pos.2 z0).ne').congr' ?_
      filter_upwards [zp, sp] with n h1 h2
      rw [Function.comp_apply, Real.sqrt_div h2.le, inv_div]
    -- characteristic functions at a moving argument
    have B : ∀ u : ℕ → ℝ, ∀ u0 : ℝ, Tendsto u atTop (𝓝 u0) → Tendsto (fun n => ∫ φ, Complex.exp ((u n * (chi J (a n) F φ / √(zeta ρ J (a n))) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)) atTop
        (𝓝 (Real.exp (-(z * Vv) * u0 ^ 2 / 2) : ℂ)) := fun u u0 hu => by
      have l3 : Tendsto (fun n => (Real.exp (-(∫ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 ∂(σ n : Measure Cfg)) * u0 ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-(z * Vv) * u0 ^ 2 / 2) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((W.neg.mul_const _).div_const 2))
      have l4 := (ch u0).add l3
      rw [zero_add] at l4
      have l5 : Tendsto (fun n => ∫ φ, Complex.exp ((u0 * (chi J (a n) F φ / √(zeta ρ J (a n))) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)) atTop (𝓝 (Real.exp (-(z * Vv) * u0 ^ 2 / 2) : ℂ)) := l4.congr fun n => by ring
      -- the difference
      have d : Tendsto (fun n => ∫ φ, Complex.exp ((u n * (chi J (a n) F φ / √(zeta ρ J (a n))) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
          - ∫ φ, Complex.exp ((u0 * (chi J (a n) F φ / √(zeta ρ J (a n))) : ℝ) * Complex.I) ∂(σ n : Measure Cfg)) atTop (𝓝 0) := by
        have b : Tendsto (fun n => |u n - u0| * √(∫ φ, (chi J (a n) F φ / √(zeta ρ J (a n))) ^ 2 ∂(σ n : Measure Cfg))) atTop (𝓝 0) := by
          have h1 := (hu.sub_const u0).abs
          rw [sub_self, abs_zero] at h1
          simpa using h1.mul ((Real.continuous_sqrt.tendsto _).comp W)
        refine squeeze_zero_norm (fun n => ?_) b
        obtain ⟨m, l⟩ := chi_L2 g kl J0.le (ap n) (hσ n) F √(zeta ρ J (a n))
        set X : Cfg → ℝ := fun φ => chi J (a n) F φ / √(zeta ρ J (a n))
        have im : ∀ v : ℝ, Integrable (fun φ => Complex.exp ((v * X φ : ℝ) * Complex.I)) (σ n : Measure Cfg) := fun v =>
          Integrable.of_bound (by have : Measurable X := m; fun_prop) 1 (ae_of_all _ fun φ => (Complex.norm_exp_ofReal_mul_I _).le)
        rw [← integral_sub (im _) (im _)]
        have iX : Integrable X (σ n : Measure Cfg) := l.integrable one_le_two
        have pt : ∀ φ, ‖Complex.exp ((u n * X φ : ℝ) * Complex.I) - Complex.exp ((u0 * X φ : ℝ) * Complex.I)‖ ≤ |u n - u0| * |X φ| := fun φ => by
          have e : Complex.exp ((u n * X φ : ℝ) * Complex.I) - Complex.exp ((u0 * X φ : ℝ) * Complex.I) = Complex.exp ((u0 * X φ : ℝ) * Complex.I) * (Complex.exp (Complex.I * (((u n - u0) * X φ : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
        have key : (∫ φ, |X φ| ∂(σ n : Measure Cfg)) ≤ √(∫ φ, X φ ^ 2 ∂(σ n : Measure Cfg)) := by
          refine Real.le_sqrt_of_sq_le ?_
          have i2 : Integrable (fun φ => |X φ| ^ 2) (σ n : Measure Cfg) := by simpa only [sq_abs] using l.integrable_sq
          have := variance_nonneg (fun φ => |X φ|) (σ n : Measure Cfg)
          rw [variance_eq_sub (by simpa using l.norm)] at this
          simp only [Pi.pow_apply, sq_abs] at this
          linarith
        calc ‖∫ φ, (Complex.exp ((u n * X φ : ℝ) * Complex.I) - Complex.exp ((u0 * X φ : ℝ) * Complex.I)) ∂(σ n : Measure Cfg)‖ ≤ ∫ φ, |u n - u0| * |X φ| ∂(σ n : Measure Cfg) :=
              norm_integral_le_of_norm_le (iX.abs.const_mul _) (ae_of_all _ pt)
          _ = |u n - u0| * ∫ φ, |X φ| ∂(σ n : Measure Cfg) := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left key (abs_nonneg _)
      have := d.add l5
      rw [zero_add] at this
      exact this.congr fun n => by ring
    refine ((B _ _ q).congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [zp, sp] with n h1 h2
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      have h1 := (Real.sqrt_pos.2 h1).ne'
      have : √(zeta ρ J (a n)) / √(s n) * (chi J (a n) F φ / √(zeta ρ J (a n))) = ∑ i, c i * (chiH J (a n) (f i) φ / √(s n)) := by
        simp only [fun i => chiH_eq (hf i) (ap n) J φ]
        rw [show √(zeta ρ J (a n)) / √(s n) * (chi J (a n) F φ / √(zeta ρ J (a n))) = chi J (a n) F φ / √(s n) by field_simp, cm, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      dsimp only
      rw [this]
    · congr 2
      rw [inv_pow, Real.sq_sqrt z0.le]
      congr 1
      field_simp

include M g g2 kl hK in
/-- **The criterion for real spacings.** -/
theorem wall_slow : WallSlow ρ K := fun J hJ a ap a0 cr σ hσ => by
  have zp : ∀ᶠ n in atTop, 0 < zeta ρ J (a n) := by
    have T := (transform_of M).2 J hJ
    filter_upwards [a0.eventually_lt_const Real.pi_pos] with n hn using T.2.2.2.2.2.2.1 _ (ap n) hn
  refine ⟨fun h f h' hf hh _ _ ε ε0 => ((h.1 f h' hf hh).eventually_lt_const (by linarith)).mono fun n hn => hn.le, fun up => ?_⟩
  refine two_lim M g g2 kl hK hJ ap a0 cr one_pos zp (tendsto_const_nhds.congr' (zp.mono fun n hn => (div_self hn.ne').symm)) hσ (fun F G pF pG ε ε0 => ?_) up
  filter_upwards [refl_crit_pos M g g2 hK hJ ap a0 cr hσ pF pG ε0] with n hn
  rw [one_mul]; exact hn.1

end main

end RealTime.Wall
