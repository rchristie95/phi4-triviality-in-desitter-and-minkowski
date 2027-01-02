import FixedCoupling.RgCrT19
import RealTime.SoftPc
/-!
# Pointwise continuity of a perturbed step

The proof of `crT_Pt` for a pair `(V, K)` in the domain `𝒟_B` that is not the background, with the counterterm of the background.
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

/-- One admissible point: the background `(v, Kb)` and the pair `(V, K)`. -/
structure Pnt (Nc L N j : ℕ) [NeZero L] (q : st_Prm) (Cp CR gs B : ℝ) (σ m2 T g : ℝ) (v : ℝ × ℝ × ℝ) (Kb : st_Act L N j) (V : st_Pot L N) (K : st_Act L N j) : Prop where
  sc : mom_Scale q.P L N j j σ 0 m2 T 1
  g0 : 0 < g
  g1 : g ≤ gs
  bg : crit_Ad q g Cp (8 * CR) (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) v Kb
  dom : st_DB j g B Cp V
  adm : st_Adm K
  nK : st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)

/-- **Pointwise continuity of one perturbed step.** -/
def StepC (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR gs B : ℝ) : Prop := ∀ N j : ℕ,
  ∀ (σ m2 T g : ℕ → ℝ) (v : ℕ → ℝ × ℝ × ℝ) (Kb : ℕ → st_Act L N j) (V : ℕ → st_Pot L N) (K : ℕ → st_Act L N j)
    (σ₀ m₀ T₀ g₀ : ℝ) (v₀ : ℝ × ℝ × ℝ) (Kb₀ : st_Act L N j) (V₀ : st_Pot L N) (K₀ : st_Act L N j),
    (∀ n, Pnt Nc L N j q Cp CR gs B (σ n) (m2 n) (T n) (g n) (v n) (Kb n) (V n) (K n)) → Pnt Nc L N j q Cp CR gs B σ₀ m₀ T₀ g₀ v₀ Kb₀ V₀ K₀ →
    Tendsto σ atTop (𝓝 σ₀) → Tendsto m2 atTop (𝓝 m₀) → Tendsto T atTop (𝓝 T₀) → Tendsto v atTop (𝓝 v₀) →
    (∀ X, Conn (st_G L N j) X → ∀ φ, Tendsto (fun n => Kb n X φ) atTop (𝓝 (Kb₀ X φ))) → crT_PC V V₀ →
    (∀ X, Conn (st_G L N j) X → ∀ φ, Tendsto (fun n => K n X φ) atTop (𝓝 (K₀ X φ))) →
  let γ := fun n => crit_gam (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (Kb n)
  let γ₀ := crit_gam (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) Kb₀
  crT_PC (fun n => st_oV (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (γ n) (V n) (K n))
    (st_oV (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) γ₀ V₀ K₀) ∧
  ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ,
    Tendsto (fun n => st_oK (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (γ n) (V n) (K n) X φ) atTop
      (𝓝 (st_oK (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) γ₀ V₀ K₀ X φ))

theorem step_cont : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ B : ℝ, 1 ≤ B → ∃ gs : ℝ, 0 < gs ∧ gs ≤ 1 ∧ StepC Nc L q Cp CR gs B := by
  obtain ⟨a, h7⟩ := crT_7s_all
  obtain ⟨h4a, h4b, h7a, -⟩ := st_comp_specs
  have A := st_lvl13_use (Ψ := fun E C _ _ A k => E.gp = E.g → ∀ (Y W : Finset E.Bk), W ⊆ Y → ∀ φ : E.Fld,
    ∫⁻ ζ, ‖(∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P E.Γ) ≤
      ENNReal.ofReal (crT_Mb E.q E.L E.N E.j a C E.B Y W φ)) h4a h4b h7a h7
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, a1, A⟩ := A P Nc k₀
  refine ⟨κs, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, A⟩ := A κ hκ'
  refine ⟨Ls, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρs, a2, A⟩ := A L hL l₀ Cp 1
  refine ⟨min ρs (1 / 2), lt_min a2 (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨es, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  refine ⟨1, one_pos, fun CL CR Cc _ hR _ Mc _ => ?_⟩
  intro B hB
  have hR0 : 0 < CR := by linarith
  obtain ⟨C, hC, gs, a4, A⟩ := A (min es 1) (min_le_left _ _) CR B
  refine ⟨min gs 1, lt_min a4 one_pos, min_le_right _ _, fun N j => ?_⟩
  intro σ m2 T g v Kb V K σ₀ m₀ T₀ g₀ v₀ Kb₀ V₀ K₀ hok hok0 hσ hm hT hv hKb hV hK γ γ₀
  have hNc2 : 2 ≤ Nc := by omega
  let q : st_Prm := ⟨P, l₀, k₀, κ, ρ⟩
  have B3 : 8 ≤ (1 + B) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ 1 + B) 3]
  -- one admissible point
  have one : ∀ (σ m2 T g : ℝ) (v : ℝ × ℝ × ℝ) (Kb : st_Act L N j) (V : st_Pot L N) (K : st_Act L N j), Pnt Nc L N j q Cp CR (min gs 1) B σ m2 T g v Kb V K →
      (∀ X, Conn (st_G L N j) X → Continuous (st_K2 (crit_w Nc L N j σ m2) V (st_K0 K) X)) ∧
      ∀ Y W, W ⊆ Y → ∀ φ, ∫⁻ ζ, ‖crT_tm (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) V (st_K0 K) Y W φ (WithLp.ofLp ζ)‖ₑ ^ 2
        ∂(st_P (st_Gam Nc L N j σ 0 m2 T)) ≤ ENNReal.ofReal (crT_Mb q L N j a C B Y W φ) := by
    rintro σ m2 T g v Kb V K ⟨hsc, hg, hgs, ⟨hbg, -⟩, hdom, hadm, hn⟩
    let E : st_Env := ⟨Nc, L, N, j, inferInstance, q, Cp, 1, min es 1, CR, B, g, g, σ, 0, m2, T⟩
    have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num),
      lt_min a3 one_pos, min_le_right _ _, hR0, hB, hg, hgs.trans (min_le_right _ _), by change g / 2 ≤ g; linarith, by change g ≤ 2 * g; linarith⟩
    have hD : E.Dat (crit_gam (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) (crit_V v) Kb) (crit_V v) Kb V K := ⟨hbg, hdom, hadm, hn⟩
    obtain ⟨C₁, R, F⟩ := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans (min_le_left _ _)⟩ _ _ _ _ _ hD
    exact ⟨fun X hX => (R.k2.adm.smooth X hX).continuous, fun Y W hW φ => F rfl Y W hW φ⟩
  have psd : ∀ {σ m2 T : ℝ}, mom_Scale P L N j j σ 0 m2 T 1 → (st_Gam Nc L N j σ 0 m2 T).PosSemidef := fun h => h.psd (cov_cut_f0 hNc2) hNc2 (cov_f0_zero _)
  have SS : ∀ (V : ℕ → st_Pot L N) (K : ℕ → st_Act L N j) (V₀ : st_Pot L N) (K₀ : st_Act L N j),
      (∀ n, Pnt Nc L N j q Cp CR (min gs 1) B (σ n) (m2 n) (T n) (g n) (v n) (Kb n) (V n) (K n)) → Pnt Nc L N j q Cp CR (min gs 1) B σ₀ m₀ T₀ g₀ v₀ Kb₀ V₀ K₀ →
      crT_PC V V₀ → (∀ X, Conn (st_G L N j) X → ∀ φ, Tendsto (fun n => K n X φ) atTop (𝓝 (K₀ X φ))) →
      crT_Sr (fun n => crit_w Nc L N j (σ n) (m2 n)) (fun n => st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) V V₀
        (fun n => st_K0 (K n)) (st_K0 K₀) := fun V K V₀ K₀ hok hok0 hV hK => by
    have H : crT_Sq (fun n => crit_w Nc L N j (σ n) (m2 n)) (crit_w Nc L N j σ₀ m₀) V V₀ (fun n => st_K0 (K n)) (st_K0 K₀) := by
      refine ⟨crT_w_lim hNc2 (fun n => (hok n).sc.σ0.le) hok0.sc.σ0.le hσ hm, hV, fun X hX => ?_⟩
      unfold st_K0
      split_ifs
      · exact fun m => crT_L.const contDiff_const
      · refine crT_K_LI (q := q) (a := 1) (R := CR * (1 + B) ^ 3) (g := g) hρ (fun n => ?_) hX (fun n => (hok n).adm.smooth X hX) (hok0.adm.smooth X hX) (hK X hX)
        refine (hok n).nK.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : g n ^ 3 ≤ 1 := pow_le_one₀ (hok n).g0.le ((hok n).g1.trans (min_le_right _ _))
        exact mul_le_of_le_one_right (by positivity) h1
    exact crT_Sr_of H (crT_Gam_lim hNc2 (fun n => (hok n).sc.σ0.le) hok0.sc.σ0.le hσ hm hT) (fun n => psd (hok n).sc) (psd hok0.sc)
      (fun n => (one _ _ _ _ _ _ _ _ (hok n)).1) (one _ _ _ _ _ _ _ _ hok0).1 (crT_Mb q L N j a C B) (fun n => (one _ _ _ _ _ _ _ _ (hok n)).2) (one _ _ _ _ _ _ _ _ hok0).2
  have back : ∀ {σ m2 T g v Kb V K}, Pnt Nc L N j q Cp CR (min gs 1) B σ m2 T g v Kb V K → Pnt Nc L N j q Cp CR (min gs 1) B σ m2 T g v Kb (crit_V v) Kb := fun {σ m2 T g v Kb V K} h => by
    have g0 := h.g0
    have d := h.bg.1.dom
    refine ⟨h.sc, h.g0, h.g1, h.bg, { d with ν := fun x => (d.ν x).trans ?_ }, h.bg.1.adm, h.bg.1.small.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · have : 0 ≤ Cp := by linarith
      gcongr
    · have : 0 ≤ CR * g ^ 3 := by positivity
      nlinarith
  have S0 := SS _ _ _ _ (fun n => back (hok n)) (back hok0) (crT_V_lim hv) hKb
  have hγ : Tendsto γ atTop (𝓝 γ₀) := S0.H.U S0.hΓ S0.p S0.p0 0 (gg ⟨(0, 0), le_rfl⟩)
  have S := SS V K V₀ K₀ hok hok0 hV hK
  exact ⟨S.Vp hγ, fun X _ φ => S.Kp hγ X φ⟩
end RealTime.Soft.P
