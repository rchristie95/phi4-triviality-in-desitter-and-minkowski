import FixedCoupling.RgCrT14
import FixedCoupling.RgCrT16
import FixedCoupling.RgCrT18
/-!
# Continuity of one step, part 10: **`ct_Pt`**
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
theorem crT_7s_all : ∃ a, crT_7s a := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have h2i : Spec2i := st_2i st_1a st_1b st_1e st_1j st_3j
  have h2c : Spec2c := st_2c st_1a st_1b st_1d st_1j
  have h2d : Spec2d := st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h h2c h2i st_3f st_3j
  have h2f : Spec2f := st_2f st_1a st_1c st_1e h2d h2e
  have h2g : Spec2g := st_2g st_1a st_1b st_1c st_1d st_1e st_1f st_1j h2c h2d h2e h2i st_3j
  exact crT_7s_ex (st_7p st_1j st_2b h2e h2f st_4c st_4d (st_4e h2e h2f) (st_4g st_1f st_2a st_2b h2g) st_5h (st_6f st_1a st_2a h2e st_5d)) st_5a
/-- **Pointwise continuity of one step.** -/
theorem crT_Pt : ct_Pt := by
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
  have hR0 : 0 < CR := by linarith
  obtain ⟨C, hC, gs, a4, A⟩ := A (min es 1) (min_le_left _ _) CR 1
  refine ⟨min gs 1, lt_min a4 one_pos, fun N j => ?_⟩
  intro ok σ m2 T g v K σ₀ m₀ T₀ g₀ v₀ K₀ hok hok0 hσ hm hT hv hK
  have hNc2 : 2 ≤ Nc := by omega
  let q : st_Prm := ⟨P, l₀, k₀, κ, ρ⟩
  -- one admissible point
  have one : ∀ (σ m2 T g : ℝ) (v : ℝ × ℝ × ℝ) (K : st_Act L N j), ok σ m2 T g v K →
      (∀ X, Conn (st_G L N j) X → Continuous (st_K2 (crit_w Nc L N j σ m2) (crit_V v) (st_K0 K) X)) ∧
      ∀ Y W, W ⊆ Y → ∀ φ, ∫⁻ ζ, ‖crT_tm (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) (crit_V v) (st_K0 K) Y W φ (WithLp.ofLp ζ)‖ₑ ^ 2
        ∂(st_P (st_Gam Nc L N j σ 0 m2 T)) ≤ ENNReal.ofReal (crT_Mb q L N j a C 1 Y W φ) := by
    rintro σ m2 T g v K ⟨hsc, hg, hgs, hbg, -⟩
    let E : st_Env := ⟨Nc, L, N, j, inferInstance, q, Cp, 1, min es 1, CR, 1, g, g, σ, 0, m2, T⟩
    have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num),
      lt_min a3 one_pos, min_le_right _ _, hR0, le_rfl, hg, hgs.trans (min_le_right _ _), by change g / 2 ≤ g; linarith, by change g ≤ 2 * g; linarith⟩
    have hD : E.Dat (crit_gam (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) (crit_V v) K) (crit_V v) K (crit_V v) K :=
      ⟨hbg, hbg.dom, hbg.adm, hbg.small.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by
        change 8 * CR * g ^ 3 = CR * (1 + 1) ^ 3 * g ^ 3; ring)))⟩
    obtain ⟨C₁, R, F⟩ := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans (min_le_left _ _)⟩ _ _ _ _ _ hD
    exact ⟨fun X hX => (R.k2.adm.smooth X hX).continuous, fun Y W hW φ => F rfl Y W hW φ⟩
  have H : crT_Sq (fun n => crit_w Nc L N j (σ n) (m2 n)) (crit_w Nc L N j σ₀ m₀) (fun n => crit_V (v n)) (crit_V v₀) (fun n => st_K0 (K n)) (st_K0 K₀) := by
    refine ⟨crT_w_lim hNc2 (fun n => (hok n).1.σ0.le) hok0.1.σ0.le hσ hm, crT_V_lim hv, fun X hX => ?_⟩
    unfold st_K0
    split_ifs
    · exact fun m => crT_L.const contDiff_const
    · refine crT_K_LI (q := q) (a := 1) (R := 8 * CR) (g := g) hρ (fun n => ?_) hX (fun n => (hok n).2.2.2.1.adm.smooth X hX) (hok0.2.2.2.1.adm.smooth X hX) (hK X hX)
      refine (hok n).2.2.2.1.small.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : g n ^ 3 ≤ 1 := pow_le_one₀ (hok n).2.1.le ((hok n).2.2.1.trans (min_le_right _ _))
      nlinarith
  have psd : ∀ {σ m2 T : ℝ}, mom_Scale P L N j j σ 0 m2 T 1 → (st_Gam Nc L N j σ 0 m2 T).PosSemidef := fun h => h.psd (cov_cut_f0 hNc2) hNc2 (cov_f0_zero _)
  have S := crT_Sr_of H (crT_Gam_lim hNc2 (fun n => (hok n).1.σ0.le) hok0.1.σ0.le hσ hm hT) (fun n => psd (hok n).1) (psd hok0.1)
    (fun n => (one _ _ _ _ _ _ (hok n)).1) (one _ _ _ _ _ _ hok0).1 (crT_Mb q L N j a C 1) (fun n => (one _ _ _ _ _ _ (hok n)).2) (one _ _ _ _ _ _ hok0).2
  have hγ := S.H.U S.hΓ S.p S.p0 0 (gg ⟨(0, 0), le_rfl⟩)
  refine ⟨?_, fun X _ φ => S.Kp hγ X φ⟩
  have hV := S.Vp hγ
  have re : ∀ (c : ℂ) S, Tendsto (fun n => (c * st_Vp (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n))
      (st_U (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (st_K0 (K n)) 0 (gg ⟨(0, 0), le_rfl⟩)) (crit_V (v n)) (st_K0 (K n)) 0 S).re) atTop
      (𝓝 (c * st_Vp (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀)
        (st_U (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) (st_K0 K₀) 0 (gg ⟨(0, 0), le_rfl⟩)) (crit_V v₀) (st_K0 K₀) 0 S).re) := fun c S =>
    (Complex.continuous_re.tendsto _).comp ((hV 0 S).const_mul c)
  exact (re 4 four).prodMk_nhds ((re (-2) (dd ⟨(0, 0), le_rfl⟩)).prodMk_nhds (re 2 two))
end Rg
