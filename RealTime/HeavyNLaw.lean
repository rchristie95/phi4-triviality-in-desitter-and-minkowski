import RealTime.MassNLaw
import RealTime.HeavyNLump
/-!
# Negative `t`: the law of the coarse field

`sm_lawN`: the coarse field is `𝔨 φ' + ξ` also for `t ≤ 0`; `sm_newk`: Newman's inequality. Copies of `RgSmaB1`, `RgSmNew`.
-/
set_option linter.unusedVariables false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg

section
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ContDiff
variable {F : sm_Fam}
/-- What the measures need of one spacing. -/
structure sma_Ok2 (F : sm_Fam) (a : ℝ) : Prop extends sma_Ok F a where
  ra : 0 < F.ra a
  g : (F.V a 0).1 = F.l * (1 + (F.V a 0).2.1) ^ 2
  last : ∀ t, RngH F a t → ∃ B : ℝ, Measurable (F.Z1 a t) ∧ (∀ χ, 0 < F.Z1 a t χ) ∧ (∀ χ, F.Z1 a t χ ≤ B) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ χ : F.Fld a, ∫ ζ, Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) (χ + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) = c * F.Z1 a t χ

lemma sma_ok2 (B : sm_Base F) (BN : sm_BaseH F) : ∀ᶠ a in 𝓝[>] 0, sma_Ok2 F a := by
  obtain ⟨C', c', -, hl⟩ := BN.last sh_k 1 sma_k.1 sma_k.2 le_rfl
  have r : ∀ᶠ a in 𝓝[>] 0, 0 < F.ra a := B.ra.eventually (lt_mem_nhds (by linarith [B.r0.1]))
  filter_upwards [sma_ok B, hl, B.good, r] with a h hl hG hr
  refine ⟨h, hr, hG.start.2, fun t ht => ?_⟩
  obtain ⟨⟨QW, Q3, EY, LS, -⟩, -⟩ := hl t ht
  have g0 : 0 < (F.V a 0).1 := by
    rw [hG.start.2]; have := B.l0; have : 0 < 1 + (F.V a 0).2.1 := hr; positivity
  obtain ⟨B1, hB⟩ := sma_U_low g0 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t)
  obtain ⟨c, hc⟩ := LS.exact
  have ex : ∀ χ : F.Fld a, ∫ ζ, Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) (χ + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) = Real.exp c * F.Z1 a t χ := fun χ => by
    have h1 := hc χ
    have h2 : ∀ φ : (F.par a).Fld, Complex.exp (-st_VX (fl_V0 (F.Vb a 0) (F.tl a t)) univ φ) = ((Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) φ) : ℝ) : ℂ) := fun φ => by
      have := sma_U_VX (E := F.par a) (F.V a 0) (F.tl a t) φ
      rw [show F.Vb a 0 = (crit_V (F.V a 0) : (F.par a).Pot) from rfl, this]; push_cast; rfl
    unfold st_E at h1
    simp only [h2] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  refine ⟨B1 / Real.exp c, LS.smooth.continuous.measurable, LS.pos, fun χ => ?_, Real.exp c, Real.exp_pos _, ex⟩
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm, ← ex χ]
  have mU := sma_U_meas (M := F.L ^ F.N a) (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t)
  have i : Integrable (fun ζ : EuclideanSpace ℝ (F.Site a) => Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) (χ + WithLp.ofLp ζ))) (multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) := by
    refine Integrable.of_bound (C := B1) ?_ (ae_of_all _ fun ζ => ?_)
    · exact (Real.measurable_exp.comp (mU.comp ((WithLp.measurable_ofLp 2 _).const_add χ)).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hB _
  refine (integral_mono i (integrable_const B1) fun ζ => hB _).trans (by simp)

/-- The law of the coarse field at one spacing. -/
theorem sma_lawF (B : sm_Base F) {a : ℝ} (h : sma_Ok2 F a) {t : ℝ} (ht : RngH F a t) :
    F.law a t = ((F.mu a t).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by
  obtain ⟨B', mZ, Z0, hB', c, c0, hZ⟩ := h.last t ht
  have hr : 0 < 1 + (F.V a 0).2.1 := h.ra
  have g0 : 0 < (F.V a 0).1 := by rw [h.g]; have := B.l0; positivity
  obtain ⟨B1, hB⟩ := sma_U_low g0 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t)
  have mU := sma_U_meas (M := F.L ^ F.N a) (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t)
  have p := sma_pd B h.tosma_Ok
  have pr : IsProbabilityMeasure (F.mu a t) := bx_torP_prob (n := F.L ^ F.N a) B.l0 _
  have hW : ((F.par a).w (F.J a + F.m a)).PosSemidef := by
    rw [sma_wW B h.tosma_Ok]; exact sma_W_psd (sma_Nc B) (sma_m0 B a) (sma_m1 B a)
  have hν : ∀ x : F.Site a, (1 + (F.V a 0).2.1) * (F.T 0).mass F.νc a t x = F.m2 a + (F.V a 0).2.2 + F.tl a t x := fun x => by
    unfold sm_Fam.tl crit_nu sm_Fam.ra; field_simp; ring
  refine sma_law (C := F.C0 a) (C1 := F.C1 a) (W := (F.par a).w (F.J a + F.m a)) (F := fun φ => Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) φ)) (Z := F.Z1 a t)
    (sma_C (sma_m0 B a)).1 p.1 hW (sub_add_cancel _ _).symm p.2 (Real.measurable_exp.comp mU.neg) mZ (fun _ => Real.exp_pos _) hB Z0 hB' c0 hZ (μ := F.mu a t) (s := (√(F.ra a))⁻¹) fun f => ?_
  have e : F.C0 a = (cov_lam (cov_unit (F.L ^ F.N a)) 1 (F.m2 a))⁻¹ := by
    unfold sm_Fam.C0; rw [cov_C, cov_lam, one_smul, add_zero, one_smul]
  rw [e]
  exact sma_spin (M := F.L ^ F.N a) B.l0 (sma_m0 B a) hr h.g hν f

/-- **The law of the coarse field, `t ≤ 0`.** -/
theorem sm_lawN (B : sm_Base F) (BN : sm_BaseH F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngH F a t → IsProbabilityMeasure (F.law a t) ∧
    F.law a t = ((F.mu a t).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 :=
  (sma_ok2 B BN).mono fun a h t ht => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact ⟨sma_co_prob (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB', sma_lawF B h ht⟩

theorem sm_momN (B : sm_Base F) (BN : sm_BaseH F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngH F a t → ∀ n : ℕ, Integrable (fun χ => ‖χ‖ ^ n) (F.law a t) :=
  (sma_ok2 B BN).mono fun a h t ht n => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact sma_co_mom (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB' n
end

section
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped Matrix
open DSTriviality DSTriviality.PhiFour
variable {F : sm_Fam}
/-- **(N) for arbitrary linear forms of the coarse field.** -/
theorem sm_newk (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseH F) : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngH F a t → ∀ (n : ℕ) (h : Fin n → F.Site a → ℝ),
    |∫ χ, ∏ i, ∑ x, h i x * χ x ∂F.law a t| ≤ sm_W fun i j => F.GGk a t (h i) (h j) := by
  filter_upwards [sm_ev B, D.pd, sm_lawN B BN] with a ⟨a0, _, r1, _, _, _⟩ ⟨_, hD⟩ hlaw t ht n h
  have r0 : 0 < F.ra a := by linarith
  rw [(hlaw t ht).2, integral_map (by unfold Matrix.mulVec dotProduct; fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  have hW := (nw_wick_gauss (F.DD a)).lin (s := fun _ : Fin n => univ) (w := h)
  have key := nw_local (sm_mu_new B a t) hW (fun _ => univ) (fun i u => (√(F.ra a))⁻¹ * F.kf a (h i) u)
    (G := Sym2.lift ⟨fun i j => max (F.GGk a t (h i) (h j)) (F.GGk a t (h j) (h i)), fun i j => max_comm _ _⟩) (fun i j => ?_) univ
  · refine le_of_eq_of_le ?_ key
    congr 2; ext o
    refine prod_congr rfl fun i _ => ?_
    unfold nw_Y sm_Fam.kf
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
  · have K : F.GGk a t (h i) (h j) ≤ Sym2.lift ⟨fun i j => max (F.GGk a t (h i) (h j)) (F.GGk a t (h j) (h i)), fun i j => max_comm _ _⟩ s(i, j) := le_max_left _ _
    refine le_trans (le_of_eq ?_) K
    rw [nw_two_lin (nw_wick_gauss (F.DD a)).int]
    simp only [nw_cov_gauss hD]
    unfold sm_Fam.GGk sm_Fam.G2
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 r0))]
      have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
      calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (|F.kf a (h i) u| * |F.kf a (h j) v| * ∫ ω, ω u * ω v ∂F.mu a t) := by ring
        _ = _ := by rw [this]; field_simp
    · congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
end
end RealTime.Heavy.N
