import FixedCoupling.RgSmDef3
import FixedCoupling.RgSmaA8

/-!
# Package P1, final file: `sma_P1 : sm_P1`
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ContDiff
namespace Rg
variable {F : sm_Fam}

/-- What the measures need of one spacing. -/
structure sma_Ok2 (F : sm_Fam) (a : ℝ) : Prop extends sma_Ok F a where
  ra : 0 < F.ra a
  g : (F.V a 0).1 = F.l * (1 + (F.V a 0).2.1) ^ 2
  last : ∀ t, F.Rng a t → ∃ B : ℝ, Measurable (F.Z1 a t) ∧ (∀ χ, 0 < F.Z1 a t χ) ∧ (∀ χ, F.Z1 a t χ ≤ B) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ χ : F.Fld a, ∫ ζ, Real.exp (-sma_U (F.V a 0).1 (F.V a 0).2.1 (F.V a 0).2.2 (F.tl a t) (χ + WithLp.ofLp ζ)) ∂(multivariateGaussian 0 ((F.par a).w (F.J a + F.m a))) = c * F.Z1 a t χ

lemma sma_ok2 (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, sma_Ok2 F a := by
  obtain ⟨C', c', -, hl⟩ := B.last sh_k 1 sma_k.1 sma_k.2 le_rfl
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
theorem sma_lawF (B : sm_Base F) {a : ℝ} (h : sma_Ok2 F a) {t : ℝ} (ht : F.Rng a t) :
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

/-- **The dictionary holds for every family with `sm_Base`**, for every bare coupling `l ≤ 1`. -/
theorem sma_dict (B : sm_Base F) : sm_Dict F where
  pd := (sma_ok B).mono fun a h => sma_pd B h
  kb := (sma_ker B).2
  kd := (sma_ker B).1
  c1 := sma_c1 B
  int := (sma_ok2 B).mono fun a h t ht => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    have p := (sma_pd B h.tosma_Ok).1.inv
    exact ⟨sma_int p mZ Z0 hB', sma_ipos p mZ Z0 hB'⟩
  law := (sma_ok2 B).mono fun a h t ht => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact ⟨sma_co_prob (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB', sma_lawF B h ht⟩
  mom := (sma_ok2 B).mono fun a h t ht n => by
    obtain ⟨B', mZ, Z0, hB', -⟩ := h.last t ht
    exact sma_co_mom (sma_pd B h.tosma_Ok).1.inv mZ Z0 hB' n

/-- **Package P1.** -/
theorem sma_P1 : sm_P1 := fun _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ B => sma_dict B⟩
end Rg
