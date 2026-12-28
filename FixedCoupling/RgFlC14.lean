import FixedCoupling.RgFlC13
/-!
# Packages F3, F4, part 14: the step as a whole, the first scale, and the induction over the scales
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem flC_Ctx.next {E : fl_Par} {j : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CL CR CB CB1 : ℝ} {Mc : ℕ → ℕ → ℝ} {B C g gp p : ℝ} {γ : ℂ} {Vb : E.Pot}
    {Kb : E.Act j} {v : E.Pot} {k : E.Act j} {V : E.Pot} {K : E.Act j} (T : flC_Ctx E j c s t ω CL CR CB CB1 Mc B C g gp p γ Vb Kb v k V K)
    (hγ : γ.im = 0) (hB : B = 1 + 4 * c.B') (hgg : gp ≤ g) (sG : c.Mr * c.B' * g ≤ 1 / 4) {p' : ℝ} (hp' : p / 2 ≤ p') (S' : flC_S E (j + 1))
    {r : ℝ} {w Γ : st_Cov E.L E.N} {γ' : ℂ} (hb : st_Bg E.q gp E.Cp r w Γ (E.oV j γ Vb Kb) (E.oK j γ Vb Kb) γ')
    (h4 : |(4 * E.oV j γ Vb Kb 0 four).re - gp| ≤ gp / 2) (hz : ‖E.oV j γ Vb Kb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * gp)
    (Lv' : flC_L E (j + 1) (3 * C * c.lam) (2 * C * c.lam) gp p' (E.dstep j γ Vb Kb v k).1 (E.dstep j γ Vb Kb v k).2)
    (XB' : ∀ x, p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x ≤ c.B' * gp) :
    flC_X E (j + 1) c s t ω CR B gp p' (E.oV j γ Vb Kb) (E.oK j γ Vb Kb) (E.dstep j γ Vb Kb v k).1 (E.dstep j γ Vb Kb v k).2 (E.oV j γ V K) (E.oK j γ V K) := by
  have hc := T.Cc
  have gp0 := T.H.gp0; have hg := T.H.g0
  have mq := hc.mq1; have l1 := hc.l1; have b1 := hc.b1; have w1 := hc.w1; have cB := hc.cB; have c1 := hc.c1
  have mr0 : 0 < c.Mr := lt_of_lt_of_le (by positivity) hc.cmr
  have R := st_real (w := E.w j) (Γ := E.Γ j) hγ T.X.dom.real T.X.rK
  have cc := (T.HB.step V K T.X.dom T.X.aK T.X.nK).1
  have P1 : ∀ x, flC_P E (j + 1) (E.oV j γ V K - E.oV j γ Vb Kb) x (4 * c.lam * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) := fun x =>
    flC_P1 Lv' (by
      rw [← T.lam]
      have h1 := hc.sF
      have h2 : 3 * C * c.lam * gp ≤ 3 * C * c.lam * g := by gcongr
      have h3 : 0 ≤ C * c.lam * g := by positivity
      linarith) T.lam l1 T.Lu T.ε1 x (by
      have h1 := mul_le_mul_of_nonneg_left (XB' x) (by linarith : 0 ≤ c.Mq)
      have h2 : c.Mq * (c.B' * gp) ≤ c.Mq * c.B' * g := by rw [← mul_assoc]; gcongr
      linarith [hc.sA]) (T.mR' hp' x)
  refine ⟨?_, cc.adm, cc.bdK, R.2.2, T.mR' hp', T.mr' hp', T.K1' hp', T.K2' hp'⟩
  refine flC_dom S' gp0 hb h4 hz R.1 (fun x => flC_oV_one V K x) T.lam XB' P1 mr0.le ?_ (by linarith) (T.mr' hp') hB
  have : c.Mr * c.B' * gp ≤ c.Mr * c.B' * g := by gcongr
  linarith

/-- The first scale. -/
theorem flC_zero {E : fl_Par} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CR B g : ℝ} {Cω : ℝ} (S : flC_S E 0) (hg : 0 < g) (hCR : 0 < CR) (hB1 : 1 ≤ B)
    {r : ℝ} {w Γ : st_Cov E.L E.N} {γ : ℂ} {Vb : E.Pot} (hb : st_Bg E.q g E.Cp r w Γ Vb (0 : E.Act 0) γ) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2)
    (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) (hL : fl_Lump E s Cω t ω) (hlam : c.lam = (E.q.l₀ : ℝ) ^ 2) (hB : B = 1 + 4 * c.B')
    (hB' : 0 ≤ c.B') (hMr : 0 ≤ c.Mr) (hMq : 0 ≤ c.Mq) (hMk : 0 ≤ c.Mk) (hMl : 0 ≤ c.Ml) (sG : c.Mr * c.B' * g ≤ 1 / 4) (XB : ∀ x, ω x ≤ c.B' * g) :
    flC_X E 0 c s t ω CR B g 1 Vb 0 E.v0 0 (fl_V0 Vb t) 0 := by
  have s0 := hL.s0
  have hV : ∀ x S, (fl_V0 Vb t - Vb) x S = if S = two then (t x / 2 : ℂ) else 0 := fun x S => by simp [fl_V0]
  have l1 : 1 ≤ c.lam := by rw [hlam]; exact one_le_pow₀ S.l1
  have m : ∀ x S, S ≠ one → S ≠ two → st_w E.L 0 (E.ℓ 0) S * ‖(fl_V0 Vb t - Vb) x S‖ ≤ c.Mr * g * (1 * (E.L : ℝ) ^ (2 * 0) * ω x) := fun x S _ s2 => by
    have := hL.ω0 x
    rw [hV, ite_eq_right s2, norm_zero, mul_zero]; positivity
  refine ⟨?_, stH_adm_zero, by rw [stH_nK_zero]; exact bot_le, fun _ _ => rfl, fun x S _ => ?_, m, fun x U m hm _ => ?_, fun x U m hm _ => ?_⟩
  · refine flC_dom (p := 1) S hg hb h4 hz (fun x S => ?_) (fun x => by simp [fl_V0, hb.dom.u]) hlam (fun x => by simpa using XB x) (fun x S s1 => ?_) hMr sG hB' m hB
    · simp only [fl_V0, Complex.add_im, hb.dom.real]
      split_ifs <;> simp
    · have wx := hL.ω0 x
      by_cases h2 : S = two
      · subst h2
        have h5 := hL.le x
        rw [hV, flC_w2, ← hlam, ite_eq_left rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
        simp only [mul_zero, pow_zero, mul_one, one_mul]
        nlinarith
      · rw [hV, ite_eq_right h2, norm_zero, mul_zero]; positivity
  · have wx := hL.ω0 x
    have e : (fl_V0 Vb t - Vb - (t x : ℂ) • E.v0) x S = 0 := by
      rw [Pi.sub_apply, Pi.sub_apply, hV]; simp only [fl_Par.v0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [e, norm_zero, mul_zero]; positivity
  · have : flC_tK U ((0 : E.Act 0) - 0) = 0 := by funext X; simp [flC_tK]
    rw [this, stH_nK_zero]; exact bot_le
  · have : flC_tK U ((0 : E.Act 0) - 0 - (t x : ℂ) • (0 : E.Act 0)) = 0 := by funext X; simp [flC_tK]
    rw [this, stH_nK_zero]; exact bot_le

/-- The first scale of the linear flow. -/
theorem flC_zeroL {E : fl_Par} {M₁ M₂ g : ℝ} (h1 : 0 ≤ M₁) (hg : 0 < g) : flC_L E 0 M₁ M₂ g 1 E.v0 0 := by
  refine ⟨fun _ _ => rfl, fun x S => ?_, fun x => by simp [fl_Par.v0], stH_adm_zero, fun _ _ => rfl, fun _ _ _ _ _ => rfl, one_pos, by simp [fl_Par.v0], fun x S _ s2 => ?_,
    by rw [stH_nK_zero]; exact bot_le⟩
  · simp only [fl_Par.v0]; split_ifs <;> simp
  · simp only [fl_Par.v0, ite_eq_right s2, norm_zero, mul_zero]; positivity
end Rg
