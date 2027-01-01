import RealTime.WallId
import RealTime.WallSlow
import RealTime.ScaleMain
import RealTime.GapMain
import RealTime.SpecAdsE

/-!
# Small fixed `φ⁴` coupling: all scales
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality RealTime.AdsT DSTriviality DSTriviality.Flat RealTime.Gap
open DSTriviality.Phi4 (Cfg)

namespace RealTime.Wall

lemma transf_axis (g : Site → ℝ) (k : ℝ) : transf g ![k, 0, 0, 0] = ∑' x : Site, g x * Real.cos (k * x 0) := by
  unfold transf
  refine tsum_congr fun x => ?_
  have e : ∑ i, (![k, 0, 0, 0] : Fin 4 → ℝ) i * (x i : ℝ) = k * x 0 := by rw [Fin.sum_univ_four]; simp
  rw [e]

/-- The two functions `ζ` of the library agree in the limit. -/
theorem zeta_tend {ρ : Measure ℝ} (T : Transform ρ) (c1 : Critical ρ 1) {r : ℝ} (Z : Scale.ZetaLimit ρ r) : Tendsto (Gap.zeta ρ 1) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨tp, -, lim, -⟩ := T.2 1 c1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε ε0
  obtain ⟨k₀, k0, H⟩ := Z (ε / 2) (half_pos ε0)
  refine ⟨min k₀ 1, lt_min k0 one_pos, fun {k} hk hd => ?_⟩
  have kp : 0 < k := hk
  rw [Real.dist_eq, sub_zero, abs_of_pos kp] at hd
  obtain ⟨δ, d0, d1, h⟩ := H k kp (hd.le.trans (min_le_left _ _))
  have p0 : (![k, 0, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun e => kp.ne' (by simpa using congrFun e 0)
  have pk : ∀ i, |(![k, 0, 0, 0] : Fin 4 → ℝ) i| < Real.pi := fun i => by
    have := Real.pi_gt_three
    have h1 := hd.trans_le (min_le_right _ _)
    fin_cases i <;> simp <;> [(rw [abs_of_pos kp]; linarith); linarith; linarith; linarith]
  have l := lim _ p0 pk
  have cs : 4 * Real.sin (k / 2) ^ 2 = 2 * (1 - Real.cos k) := by
    have c := Real.cos_sq (k / 2)
    have d := Real.sin_sq_add_cos_sq (k / 2)
    rw [show 2 * (k / 2) = k by ring] at c
    linarith
  have l2 : Tendsto (fun J' : ℝ => J' * (2 * (1 - Real.cos k)) * transf (twoPt ρ J') ![k, 0, 0, 0]) (𝓝[<] 1) (𝓝 (Gap.zeta ρ 1 k)) := by
    have a : Tendsto (fun J' : ℝ => J' * (2 * (1 - Real.cos k))) (𝓝[<] 1) (𝓝 (1 * (2 * (1 - Real.cos k)))) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    refine (a.mul l).trans (le_of_eq ?_)
    unfold Gap.zeta; rw [cs]; congr 1; ring
  have b : ∀ᶠ J' in 𝓝[<] (1 : ℝ), |J' * (2 * (1 - Real.cos k)) * transf (twoPt ρ J') ![k, 0, 0, 0] - r| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with J' hJ
    obtain ⟨g, hg, -, hz⟩ := h J' hJ.1 hJ.2
    have e : g = twoPt ρ J' := funext fun x => tendsto_nhds_unique (hg x) (tp J' (by linarith [hJ.1]) x)
    rw [e] at hz
    rw [transf_axis]
    exact hz
  have := le_of_tendsto (l2.sub_const r).abs b
  rw [Real.dist_eq]; linarith

/-- The fields of the two conventions. -/
lemma TA_chiH {L : ℕ} (hL : 0 < L) (S : ℝ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : TA S L f φ = (L : ℝ) ^ 3 / √S * chiH 1 (1 / L) f φ := by
  have l : (L : ℝ) ≠ 0 := by positivity
  unfold TA chiH
  rw [div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [Real.sqrt_one, one_mul]
  have e : (fun i => (x i : ℝ) / L) = fun i => 1 / (L : ℝ) * x i := funext fun i => by ring
  have e3 : (x 3 : ℝ) / L = 1 / (L : ℝ) * x 3 := by ring
  rw [e, e3]
  generalize f (fun i => 1 / (L : ℝ) * x i) = u
  generalize ((1 / (L : ℝ) * x 3) ^ 4)⁻¹ = w
  field_simp

section phi
variable {l b : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) {r : ℝ} (A : Scale.AllScales (phiSpin l b) r)
include hl c1 A

omit hl A in
lemma low_phi {K : ℝ → ℝ → Site → Site → ℝ} (H : Scale.AdsAll (phiSpin l b) K) {M2 : ℕ → ℝ} (e : M2 = fun _ => -2) {L μ σ} (s : Seq (phiSpin l b) K (fun _ => 1) M2 L μ σ) : Lower L μ σ := fun f h hf hh f0 h0 ε ε0 => by
  subst e
  exact ((H 1 c1 L s.scale μ s.flat).2.2 σ s.ads f h hf hh f0 h0 ε ε0).mono fun n hn => hn.1

/-- **Real spacings**, from the upper bound. -/
theorem two_small (r0 : 0 < r) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n))
    (up : UpperLim 1 a (fun _ => 1) σ r) : TwoLim 1 a (fun _ => 1) σ r := by
  have z := zeta_tend (phi_transform hl b) c1 A.zeta
  have cr := (phi_critScales hl b 1 c1).2 r r0 z a ap a0
  have zl : Tendsto (fun n => Gap.zeta (phiSpin l b) 1 (a n)) atTop (𝓝 r) := z.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  have M := mod_phi hl b
  refine two_lim M (good_phi hl b) (good2_phi hl b) le_phi flat_phiK c1 ap a0 cr (inv_pos.2 r0) (Eventually.of_forall fun _ => one_pos) (by simpa only [one_div] using zl.inv₀ r0.ne') hσ (fun F G pF pG ε ε0 => ?_) up
  have q : Tendsto (fun n => Gap.zeta (phiSpin l b) 1 (a n) * (mir F G - ε / (4 * r))) atTop (𝓝 (r * (mir F G - ε / (4 * r)))) := zl.mul_const _
  have e : r * (mir F G - ε / (4 * r)) = r * mir F G - ε / 4 := by field_simp
  rw [e] at q
  filter_upwards [refl_crit_pos M (good_phi hl b) (good2_phi hl b) flat_phiK c1 ap a0 cr hσ pF pG (show 0 < ε / (4 * r) by positivity), zl.eventually_const_lt r0, q.eventually_const_lt (show r * mir F G - ε < r * mir F G - ε / 4 by linarith)] with n h1 h2 h3
  refine h3.le.trans ?_
  have := mul_le_mul_of_nonneg_left h1.1 h2.le
  rw [mul_inv_cancel_left₀ h2.ne'] at this
  rw [inv_one, one_mul]; exact this

/-- **The scales `L_n`**, from the real spacings. -/
theorem two_scales (r0 : 0 < r) (H : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) → TwoLim 1 a (fun _ => 1) σ r)
    {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq (phiSpin l b) phiK (fun _ => 1) (fun _ => -2) L μ σ) : FieldLim L μ σ two := by
  set a : ℕ → ℝ := fun n => 1 / (max (L n) 1 : ℕ) with ha
  have ap : ∀ n, 0 < a n := fun n => by have : 0 < max (L n) 1 := by omega
                                        simp only [a]; positivity
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp (tendsto_atTop_mono (fun n => le_max_left (L n) 1) s.scale)
  have T := (H a ap a0 σ s.ads).1
  have U : Tendsto (fun n => Sig (μ n) (L n) / (L n : ℝ) ^ 6) atTop (𝓝 (r * unit)) := by
    obtain ⟨μ0, h0⟩ := (mod_phi hl b).ex2
    have j1 : ((Jc (GS.nphi l (2 * b)) : ℝ≥0) : ℝ) = 1 := ((mod_phi hl b).crit 1).1 c1 |>.symm
    rw [j1] at h0
    have := (A.unit (fun _ => μ0) fun _ => h0).comp s.scale
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [sig_sg (good_phi hl b) (good2_phi hl b) zero_le_one h0, sig_sg (good_phi hl b) (good2_phi hl b) zero_le_one (s.flat n)]
  have up : Upper L μ σ := fun R R0 => by
    obtain ⟨χ, c0, c1⟩ := exists_chi R0
    refine ⟨χ, fun y => (c0 y).1, fun y a b => (c1 y a b).ge, fun ε ε0 => ?_⟩
    have V := (T χ.1 χ.1 (inside χ) (inside χ)).div U (mul_pos r0 unit_pos).ne'
    have e : r * covA green2 χ.1 χ.1 / (r * unit) = two χ χ := by
      unfold two; rw [covA_eq, mul_div_mul_left _ _ r0.ne', mul_div_cancel_left₀ _ unit_pos.ne']
    rw [e] at V
    filter_upwards [V.eventually_lt_const (show two χ χ < two χ χ + ε by linarith), s.scale.eventually_gt_atTop 0, U.eventually_const_lt (mul_pos r0 unit_pos)] with n h1 h2 h3
    refine le_trans (le_of_eq ?_) h1.le
    have an : a n = 1 / (L n : ℝ) := by simp only [a]; rw [max_eq_left (by omega)]
    have lp : (0 : ℝ) < L n := by exact_mod_cast h2
    have Sp : 0 < Sig (μ n) (L n) := by
      by_contra k
      exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 k) (by positivity)))
    have e2 : ∀ φ, TA (Sig (μ n) (L n)) (L n) χ.1 φ ^ 2 = (L n : ℝ) ^ 6 / Sig (μ n) (L n) * (chiH 1 (a n) χ.1 φ * chiH 1 (a n) χ.1 φ) := fun φ => by
      rw [TA_chiH h2, an, mul_pow, div_pow, Real.sq_sqrt Sp.le]; ring
    simp only [e2, Pi.div_apply]
    rw [integral_const_mul, inv_one, one_mul, div_div_eq_mul_div]; ring
  exact ident goodK_phi mass_phi (pk_phi hl b) s (low_phi c1 A.ads.1 rfl s) up

end phi

theorem below_small {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ {l b r : ℝ}, Scale.AllScales (phiSpin l b) r → Scale.AdsAll (phiSpin l b) K) : WallBelowSmall K := by
  obtain ⟨l₀, l0, C, H⟩ := Scale.no_exceptional_scales
  refine ⟨l₀, l0, fun l hl le => ⟨(H l hl le).1, fun b c1 L μ σ s => ?_⟩⟩
  obtain ⟨r, r0, -, -, A⟩ := (H l hl le).2 b c1
  exact below_of (low_phi c1 (hK A) rfl s)

theorem criterion_small {K : ℝ → ℝ → Site → Site → ℝ} (gK : GoodK K) (mK : MassLe K) (hK : ∀ {l b r : ℝ}, Scale.AllScales (phiSpin l b) r → Scale.AdsAll (phiSpin l b) K) : WallCriterionSmall K := by
  obtain ⟨l₀, l0, C, H⟩ := Scale.no_exceptional_scales
  refine ⟨l₀, l0, fun l hl le => ⟨(H l hl le).1, fun b c1 L μ σ s => ⟨upper_of, fun up => ?_⟩⟩⟩
  obtain ⟨r, r0, -, -, A⟩ := (H l hl le).2 b c1
  exact ident gK mK (pk_phi hl b) s (low_phi c1 (hK A) rfl s) up

theorem two_theory : TwoTheory := ⟨greens.2.1, field_two.field, anti_de_sitter_free.2.2, Spec.ads_energy.2.2⟩

/-- **The conditional theorem**: the upper bound at the wall identifies the half-space model. -/
theorem wall_free_of_upper (U : UpperSmall) : WallFree := by
  obtain ⟨l₁, l1, U⟩ := U
  obtain ⟨l₀, l0, C, H⟩ := Scale.no_exceptional_scales
  refine ⟨two_theory, min l₀ l₁, C, lt_min l0 l1, fun l hl le => ⟨(H l hl (le.trans (min_le_left _ _))).1, fun b c1 => ?_⟩⟩
  obtain ⟨r, r0, r1, r2, A⟩ := (H l hl (le.trans (min_le_left _ _))).2 b c1
  have z := zeta_tend (phi_transform hl b) c1 A.zeta
  have T := fun a ap a0 σ hσ => two_small hl c1 A r0 ap a0 hσ (U l hl (le.trans (min_le_right _ _)) b c1 r z a ap a0 σ hσ)
  exact ⟨((ads_exist (good_phi hl b) le_phi).1 1 (-2) c1.1 le_rfl).2, ⟨r, r0, r1, r2, z, T⟩, fun L μ σ s => two_scales hl c1 A r0 T s⟩

end RealTime.Wall
