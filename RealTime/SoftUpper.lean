import RealTime.SoftBd
import RealTime.SoftVi
import RealTime.WallSoft
import RealTime.MassMain
/-!
# The upper bound for the half-space: the proof

`strength_eq`: the field strength of the torus family is the one of the critical lattice model.  `half_upper : HalfUpper`, the statement of `RealTime/SoftStatement.lean`.  `wall_free : Wall.WallFree`.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Soft
open Rg RealTime.Mass

/-- **One field strength.** -/
theorem strength_eq {F : sm_Fam} {Pv : V.Prof} (B : sm_Base F) (BN : V.BaseV F Pv) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) {r : ℝ} (H : Scale.SphereNearAll (phiSpin (F.l / 4) b) r siteK) : F.r = r := by
  have hl := B.l0
  have hl4' : 0 < F.l / 4 := by positivity
  have hl4 : F.l ≤ 4 := by linarith [B.l1]
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ap : ∀ n, 0 < a n := fun n => by simp only [a]; positivity
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha' := ev_of ap a0
  obtain ⟨⟨μ, hμ⟩, -⟩ := (heavy_phi_site hl4' b).1.2.2.1 1 1 2 hb le_rfl
  have hσ : ∀ n, bx_IsSt F.l b (a n) 0 μ := fun n => state0 hl hμ (a n)
  have L1 := (H a ap a0 (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds (fun _ => μ) hσ).1
  have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F.zs a / F.ra a := by
    filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
    have : 0 < F.ra a := by linarith
    positivity
  have G := (sm_geo B z (tendsto_const_nhds.congr' (by
    filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
    have : 0 < F.ra a := by linarith
    unfold sm_Fam.tau; field_simp))).tobx_Geo
  set T := F.T fun a => 2 * F.zs a / F.ra a with hT
  have sT : ∀ a, (T.sys F.l (2 * b - 8) a 0).S = F.S a 0 := fun a => by rw [← eν]; rfl
  obtain ⟨K', hS⟩ := smb_S0 B
  have near : Tendsto (fun n => (bx_latSys (a n) μ).S - F.S (a n) 0) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε e0 => ?_
    filter_upwards [ha'.eventually (lat_near hl hl4 hb G (fun _ _ => rfl) hq (Λ := K') (hS.mono fun a h => by rw [sT]; exact h) (half_pos e0))] with n hn
    have := hn 0 μ le_rfl (hσ n)
    rw [sT] at this
    rw [Real.dist_eq, sub_zero]; linarith
  have L2 := V.tor_bil B BN (G := fun _ => 1 / 2) (H := fun _ => 1) (h := fun _ => 1) contDiff_const contDiff_const contDiff_const (τ := 0) (fun p => by
    have : sphLap (fun _ => (1 / 2 : ℝ)) p = 0 := by unfold sphLap; rw [InnerProductSpace.laplacian_const]; rfl
    rw [this]; ring) (t := fun _ => 0) ap a0 le_rfl (by linarith [Pv.Λ1]) (Eventually.of_forall fun n => by unfold sm_Fam.tau; simp)
  have e : ∀ n, ∫ ω, F.lin (a n) (smc_w3 F (fun _ => 1) (a n)) ω * F.lin (a n) (smc_w3 F (fun _ => 1) (a n)) ω ∂V.muV F Pv (a n) 0 = F.S (a n) 0 := fun n => by
    have m : V.muV F Pv (a n) 0 = F.mu (a n) 0 := by
      have : V.massV F Pv (a n) 0 = (F.T 0).mass F.νc (a n) 0 := by
        ext x; show F.νc - 0 * a n ^ 2 * V.Wq F Pv (a n) x + a n ^ 2 * F.w (a n) x = F.νc - 0 * a n ^ 2 * F.Om (a n) x ^ 2 * 1 + a n ^ 2 * F.w (a n) x; ring
      unfold V.muV; rw [this]; rfl
    rw [m]
    exact smc_int (F := F) _ _ fun ω => by
      rw [smc_fld F (a n) 0 1 (H := fun _ => 1) (fun _ => rfl) ω, sq]
  have L3 := near.add (L2.congr e)
  have e2 : ∀ n, (bx_latSys (a n) μ).S = a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ)) := fun n => by
    change ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(μ : Measure (Site → ℝ)) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; ring)
  have k := tendsto_nhds_unique (L3.congr fun n => by rw [sub_add_cancel, e2]) L1
  have v : greenCov 1 1 = ∫ p : S4, (1 : ℝ) * (1 / 2) ∂area := by rw [Scale.green_area, integral_const, smul_eq_mul]; ring
  rw [zero_add, ← v, Scale.green_area] at k
  have := DSTriviality.S4.area_pos
  exact mul_right_cancel₀ (by positivity) k

open RealTime.AdsT DSTriviality DSTriviality.Flat DSTriviality.Dom in
/-- **The full model**: `FlatLimit` with the limit of `ζ`. -/
theorem flat_limit {l b r : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) (r0 : 0 < r) (z : Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r)) : FlatLimit (4 * l) b r := by
  intro a μ ap a0 hμ f h cf hf ch hh
  have M := Gap.mod_phi hl b
  rw [show 4 * l / 4 = l by ring] at hμ
  have zl : Tendsto (fun n => Gap.zeta (phiSpin l b) 1 (a n)) atTop (𝓝 r) := z.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  have cr := (Gap.phi_critScales hl b 1 c1).2 r r0 z a ap a0
  have t2 := zl.mul ((Gap.critA_of M 1 c1 a ap a0 cr).2.2.1 ⟨⟨f, cf⟩, hf⟩ ⟨⟨h, ch⟩, hh⟩)
  refine t2.congr' ?_
  filter_upwards [zl.eventually_const_lt r0] with n hn
  have := Wall.flat_mom M (good_phi hl b) (good2_phi hl b) one_pos (hμ n) (ap n) ⟨⟨f, cf⟩, hf⟩ ⟨⟨h, ch⟩, hh⟩
  rw [mul_inv_cancel_left₀ hn.ne', ← this]
  simp only [← Wall.aver_chi]; rfl

/-- **The upper bound for the half-space**, unconditionally. -/
theorem half_upper : HalfUpper := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, ls, p1, H⟩ := V.familyV crE_crit_a crF_c crF_lim crG_asy
  obtain ⟨l₀, l0, C', S⟩ := Scale.no_exceptional_scales
  refine ⟨min ls l₀, |C'|, lt_min p1 l0, fun g g0 hg b hb => ?_⟩
  have h1 := hg.le.trans (min_le_left _ _)
  have h2 := hg.le.trans (min_le_right _ _)
  have g4 : 0 < g / 4 := by positivity
  obtain ⟨r, r0, r1, r2, A⟩ := (S (g / 4) g4 (by linarith)).2 b hb
  have z := Wall.zeta_tend (Gap.phi_transform g4 b) hb A.zeta
  have FL := flat_limit g4 hb r0 z
  rw [show 4 * (g / 4) = g by ring] at FL
  refine ⟨r, r0, ?_, FL, ?_⟩
  · rw [abs_le]
    have := le_abs_self C'
    have a0 := abs_nonneg C'
    constructor <;> nlinarith
  intro a σ ap a0 hσ f h hf hh f0 h0 ε ε0
  obtain ⟨r', -, -, H⟩ := H g g0 h1 (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  obtain ⟨F, -, -, -, -, -, -, -, el, eν, er, ep, HF⟩ := H 12 (by norm_num)
  obtain ⟨Pv, τ, G, G', U, U', E, wall, sG, sG', sA, sA', sE, e, e', τ0, τ1, A0, A0', E0, fA, hA, fin⟩ := wall_data hf hh f0 h0 (ε := ε / 2 / r) (by positivity)
  obtain ⟨C₁, B, BN⟩ := HF Pv
  subst el
  have hb' : Critical (phiSpin ((({ F with Ct := C₁ } : sm_Fam)).l / 4) b) 1 := hb
  have er' : ({ F with Ct := C₁ } : sm_Fam).r = r := strength_eq B BN hb' eν ep.ge A.near.1
  filter_upwards [V.half_le B BN hb' eν ep.ge wall sG sG' sA sA' sE e e' τ0 τ1 A0 A0' E0 hf hh f0 h0 fA hA ap a0 hσ (half_pos ε0)] with n hn
  refine hn.trans ?_
  rw [er']
  have := mul_le_mul_of_nonneg_left fin r0.le
  have e : r * (form greenDir f h + ε / 2 / r) = r * form greenDir f h + ε / 2 := by field_simp
  linarith

/-- **The half-space with zero field at the boundary is the free field with `Δ = 2` in anti-de Sitter space**, unconditionally: the theorem of `RealTime/WallSoft.lean` with its hypothesis discharged. -/
theorem wall_free : Wall.WallFree := Wall.wall_free_of_soft half_upper

end RealTime.Soft
