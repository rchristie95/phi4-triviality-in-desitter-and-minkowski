import FixedCoupling.RgFlP5
import FixedCoupling.RgFlP6
import FixedCoupling.RgFlB9
/-! # Package PROD, part 11: what is used of one step, in the frame `fl_Pre2` -/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- One step along the background `(V,K)`. -/
structure flP_Pk {L N j : ℕ} [NeZero L] (q : st_Prm) (g gp C : ℝ) (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : Prop where
  nV : st_nV j (mom_l q.l₀ L j) V ≤ C * g
  PP : ∀ A A' : st_Pot L N, st_nV j (mom_l q.l₀ L j) (st_PPb w Γ A A') ≤ C * st_nV j (mom_l q.l₀ L j) A * st_nV j (mom_l q.l₀ L j) A'
  oV : st_nV j (mom_l q.l₀ L j) (st_drop fun x S => st_oV w Γ γ V K x S + st_gN γ x S - st_EV Γ V x S + st_PPb w Γ V V x S) ≤ C * g ^ 3
  DV : ∀ (v : st_Pot L N) (k : st_Act L N j) (n : ℝ), st_Adm k → 0 ≤ n → st_nK q 1 g k ≤ ENNReal.ofReal n →
    st_nV j (mom_l q.l₀ L j) (st_drop fun x S => flB_dV w Γ γ V K v k x S - st_EV Γ v x S +
      (st_PPb w Γ V v x S + st_PPb w Γ v V x S)) ≤ C * (g ^ 2 * st_nV j (mom_l q.l₀ L j) v + n)
  b1 : ∀ (c : ℂ) (A B D : st_Pot L N), st_PPb w Γ (c • A + B) D = c • st_PPb w Γ A D + st_PPb w Γ B D
  b2 : ∀ (c : ℂ) (A B D : st_Pot L N), st_PPb w Γ D (c • A + B) = c • st_PPb w Γ D A + st_PPb w Γ D B
  DK : ∀ (v : st_Pot L N) (k : st_Act L N j), flB_P q g k → flB_P q gp (flB_dK w Γ γ V K v k) ∧
    st_nK q 1 gp (flB_dK w Γ γ V K v k) ≤ ENNReal.ofReal (1 / 32) * st_nK q 1 g k + ENNReal.ofReal (C * g ^ 2 * st_nV j (mom_l q.l₀ L j) v)
  cst : ∀ (v : st_Pot L N) (k : st_Act L N j), (∀ x, v x = v 0) → flB_P q g k → flP_SK k →
    (∀ x, flB_dV w Γ γ V K v k x = flB_dV w Γ γ V K v k 0) ∧ flP_SK (flB_dK w Γ γ V K v k)

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
theorem flP_pack : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => (5 ≤ Nc ∧ 1 ≤ (q.l₀ : ℝ)) ∧ ∃ gs C : ℝ, 0 < gs ∧ 1 ≤ C ∧
    ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
    ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
    st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
    flP_Pk q g gp C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have h2f : Spec2f := st_2f st_1a st_1c st_1e (st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h (st_2c st_1a st_1b st_1d st_1j)
    (st_2i st_1a st_1b st_1e st_1j st_3j) st_3f st_3j) h2e
  have h2g : Spec2g := st_2g st_1a st_1b st_1c st_1d st_1e st_1f st_1j (st_2c st_1a st_1b st_1d st_1j) (st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h
    (st_2c st_1a st_1b st_1d st_1j) (st_2i st_1a st_1b st_1e st_1j st_3j) st_3f st_3j) h2e (st_2i st_1a st_1b st_1e st_1j st_3j) st_3j
  have h3g : Spec3g := st_3g st_1a st_1g st_1j st_2a h2e h2f (st_3d st_1j) (st_4f st_1j h2e h2f) st_4m
  have A := flP_specA st_1f st_1g st_2a st_2b h2e h2g h3g
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A⟩ := A P Nc k₀
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A⟩ := A κ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρa, a2, A⟩ := A L hL l₀ Cp 1
  refine ⟨min ρa (1 / 2), lt_min a2 (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨ea, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  have e0 : 0 < min ea 1 := lt_min a3 one_pos
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  refine ⟨1, one_pos, fun CL CR Cc _ hCR _ Mc hS => ⟨⟨by omega, (one_le_pow₀ hL1).trans hl₀⟩, ?_⟩⟩
  obtain ⟨CD, hCD, ga, a4, A⟩ := A (min ea 1) (min_le_left _ _) CR 1
  obtain ⟨gb, CB, b4, hCB, hS⟩ := hS 1 le_rfl
  have m0 := abs_nonneg (Mc 1 0)
  refine ⟨min (min ga gb) 1, CD + 8 * |Mc 1 0|, lt_min (lt_min a4 b4) one_pos, by linarith, ?_⟩
  intro N j σ aD a T hsc g gp hg hgs hgp hgp' Vb Kb γ hbg
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, min ea 1, CR, 1, g, gp, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num), e0,
    min_le_right _ _, by show 0 < CR; linarith, le_rfl, hg, hgs.trans (min_le_right _ _), hgp, hgp'⟩
  have cr : 0 < CR := by linarith
  have A := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ γ Vb Kb hbg.dom hbg.adm
    (hbg.small.trans (ENNReal.ofReal_le_ofReal (by
      show 8 * CR * g ^ 3 ≤ 8 * CR * (1 + 1) ^ 3 * g ^ 3
      have : 0 ≤ CR * g ^ 3 := by positivity
      linarith)))
  have con := (hS N j σ aD a T hsc g gp hg (hgs.trans ((min_le_left _ _).trans (min_le_right _ _))) hgp hgp' Vb Kb γ hbg Vb Kb hbg.dom hbg.adm
    (hbg.small.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ CR * g ^ 3 := by positivity
      linarith)))).1
  have le : CD ≤ CD + 8 * |Mc 1 0| := by linarith
  have nn : ∀ v : st_Pot L N, 0 ≤ st_nV j (mom_l l₀ L j) v := fun v => stD_nV_nonneg _ _ _
  have hV0 : ∀ x, Vb x = Vb 0 := fun x => hbg.const x 0
  have hSK : flP_SK Kb := fun t ht => hbg.symK _ ht
  let b := flA_b (E := E) st_1g st_2a hOk
  refine ⟨A.nV.trans (mul_le_mul_of_nonneg_right le hg.le), fun A₁ A₂ => (A.PP A₁ A₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (nn _)) (nn _)),
    A.oV.trans (mul_le_mul_of_nonneg_right le (by positivity)), fun v k n h1 h2 h3 => (A.DV v k n h1 h2 h3).trans (mul_le_mul_of_nonneg_right le (add_nonneg (mul_nonneg (by positivity) (nn _)) h2)),
    fun c A₁ B₁ D => ?_, fun c A₁ B₁ D => ?_, fun v k hk => ?_, fun v k hv hk hsk => ⟨fun x => funext fun S => ?_, ?_⟩⟩
  · have : b (c • A₁ + B₁) D = c • b A₁ D + b B₁ D := by rw [map_add, map_smul]; rfl
    exact this
  · have : b D (c • A₁ + B₁) = c • b D A₁ + b D B₁ := by rw [map_add, map_smul]
    exact this
  · obtain ⟨h1, h2⟩ := flB_DK hρ con v hk
    refine ⟨⟨h1, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2, ENNReal.ofReal_ne_top⟩) h2⟩, h2.trans ?_⟩
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (ENNReal.ofReal_le_ofReal ?_)
    · have : (L : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      linarith
    · have h3 : Mc 1 0 * (1 + 1) ^ 3 ≤ CD + 8 * |Mc 1 0| := by linarith [le_abs_self (Mc 1 0)]
      calc _ = Mc 1 0 * (1 + 1) ^ 3 * (g ^ 2 * st_nV j (mom_l l₀ L j) v) := by ring
        _ ≤ (CD + 8 * |Mc 1 0|) * (g ^ 2 * st_nV j (mom_l l₀ L j) v) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (by positivity) (nn _))
        _ = _ := by ring
  · exact flP_dV_const hOk γ hV0 hv hbg.adm hk.1 hSK hsk x S
  · exact flP_dK_sym hOk hV0 hv hbg.adm hk hSK hsk con
end Rg
