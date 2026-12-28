import FixedCoupling.RgFlC17
import FixedCoupling.RgFlD1
import FixedCoupling.RgFlD2
/-! # Packages F5b, F6, part 3: **`sh_OutThm`**, the output of the stopped flow

From prop:flow (`flC_FlowThm`), exactness (`flB_F5a`), the bounds of one system (`flB_F5c`, `flD_WS`) and the counterterm (`flD_ctr`). -/
open Finset MeasureTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The background up to an earlier scale. -/
theorem flD_Bgd {Nc L N J M : ℕ} [NeZero L] {q : st_Prm} {Cp σ aD a CR Cb : ℝ} (h : J ≤ M) {g : ℕ → ℝ} {Vb : ℕ → st_Pot L N} {Kb : ∀ j, st_Act L N j} {γ : ℕ → ℂ}
    (H : fl_Bgd ⟨Nc, L, N, M, inferInstance, q, Cp, σ, aD, a⟩ CR Cb g Vb Kb γ) : fl_Bgd ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩ CR Cb g Vb Kb γ where
  K0 := H.K0
  Vs j hj := H.Vs j (lt_of_lt_of_le hj h)
  Ks j hj := H.Ks j (lt_of_lt_of_le hj h)
  g0 j hj := H.g0 j (le_trans hj h)
  gr j hj := H.gr j (lt_of_lt_of_le hj h)
  gl i j hij hj := H.gl i j hij (le_trans hj h)
  bg j hj := H.bg j (le_trans hj h)
  gV j hj := H.gV j (le_trans hj h)
  zV j hj := H.zV j (le_trans hj h)
  νV j hj := H.νV j (le_trans hj h)
  bdK j hj := H.bdK j (le_trans hj h)
  real j hj := H.real j (le_trans hj h)

/-- The background is a flow. -/
theorem flD_flow {E : fl_Par} {CR Cb : ℝ} {g : ℕ → ℝ} {Vb : ℕ → E.Pot} {Kb : ∀ j, E.Act j} {γ : ℕ → ℂ} (H : fl_Bgd E CR Cb g Vb Kb γ) :
    ∀ j ≤ E.J, E.flow γ (Vb 0) j = (Vb j, Kb j) := fun j => by
  induction j with
  | zero => intro _; rw [H.K0]; rfl
  | succ j ih => intro h; rw [H.Vs j (by omega), H.Ks j (by omega), fl_Par.flow, ih (by omega)]

set_option maxHeartbeats 2000000 in
/-- **Packages F5b, F6: the output of the flow.** -/
theorem flD_OutThm : sh_OutThm := by
  unfold sh_OutThm sh_OutFrame
  refine fl_mono (fl_and flC_FlowThm (fl_and flB_F5c (fl_and flD_WS flP_pack))) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp - hCR - hS ⟨hF, hT, ⟨⟨k0, κ0, l1, ρ0⟩, CW, gW, hCW, hgW, hW⟩, ⟨hNc, l1'⟩, gP, CP, hgP, hCP, hP⟩
  have dk : 0 < q.κ / (6 * q.k₀ ^ 2) := by positivity
  refine ⟨min 1 (q.κ / (6 * q.k₀ ^ 2)), lt_min one_pos dk, fun δ hδ hδ' Cb Cω B' hCb hCω hB' => ?_⟩
  by_cases hL : 81 ≤ L
  swap
  · exact ⟨1, 1, 1, 1, le_rfl, one_pos, one_pos, one_pos, fun N J σ aD a hJN Ok => absurd (Ok.sc 0 (Nat.zero_le _)).hL hL⟩
  have hδ1 : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have hκδ : 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hδ'.trans (min_le_right _ _))
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    calc _ ≤ 6 * δ * q.k₀ ^ 2 := by gcongr
      _ = δ * (6 * q.k₀ ^ 2) := by ring
      _ ≤ _ := h1
  obtain ⟨BF, CF, gF, hBF, hCF, hgF, hF⟩ := hF Cb Cω B' hCb hCω hB'
  set B := BF + CF / CR with hBd
  have hBB : BF ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 1 ≤ B := hBF.trans hBB
  have hB3 : 1 ≤ (1 + B) ^ 2 := one_le_pow₀ (by linarith)
  have hCFB : CF ≤ CR * (1 + B) ^ 3 := by
    have h1 : CF / CR ≤ B := by linarith
    rw [div_le_iff₀ hCR] at h1
    calc CF ≤ CR * (1 + B) * 1 := by linarith
      _ ≤ CR * (1 + B) * (1 + B) ^ 2 := by gcongr
      _ = _ := by ring
  have hCbB : 8 * CR ≤ CR * (1 + B) ^ 3 := by
    have : (2:ℝ) ^ 3 ≤ (1 + B) ^ 3 := by gcongr; linarith
    nlinarith
  obtain ⟨gA, hgA, hA⟩ := flB_F5a (by omega : 2 ≤ Nc) hS hB
  have lr : (0:ℝ) < q.l₀ := by linarith
  have hBCp : 0 ≤ B * Cp * (q.l₀ : ℝ) ^ 2 := by positivity
  have hCFB' : CF ≤ CF * B' := le_mul_of_one_le_right hCF.le hB'
  set C₀ := CF * B' + Cb + CF with hC₀
  have c00 : 0 < C₀ := by positivity
  set C₁ := C₀ + B * Cp * (q.l₀ : ℝ) ^ 2 with hC₁d
  have c01 : C₀ ≤ C₁ := le_add_of_nonneg_right hBCp
  have hC₁ : 1 ≤ C₁ := by linarith
  obtain ⟨gT, C₂, hgT, hC₂, hT⟩ := hT C₁ hC₁
  obtain ⟨A, hA1, hup⟩ := flP_up hNc hL
  obtain ⟨A1, hA10, htail⟩ := flD_tail hNc hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  set C₃ := 2 * (2 * (CP + CP ^ 3) + 3 * Cb * A) + Cb * (L : ℝ) ^ 4 + 12 * A1 * (1 + Cb) with hC₃
  have c3 : 0 ≤ C₃ := by positivity
  set C₄ := CW * (C₁ + 5 * (q.l₀ : ℝ) ^ 4) ^ 2 with hC₄
  have c4 : 0 ≤ C₄ := by positivity
  set gs := min (min (min gF gA) (min gT gW)) (min gP (min (1 / C₁) (1 / (2 * (L : ℝ) ^ 4)))) with hgs
  have gs0 : 0 < gs := by positivity
  have sF : gs ≤ gF := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have sA : gs ≤ gA := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have sT : gs ≤ gT := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have sW : gs ≤ gW := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have sP : gs ≤ gP := (min_le_right _ _).trans (min_le_left _ _)
  have s1 : C₁ * gs ≤ 1 := by
    have := (min_le_right _ _ : gs ≤ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]; exact (le_div_iff₀ (by linarith)).1 this
  have s2 : gs * (L:ℝ) ^ 4 < 1 := by
    have := (min_le_right _ _ : gs ≤ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have s3 : gs ≤ 1 := by nlinarith
  refine ⟨B, C₀ + C₁ + C₂ + C₃ + C₄, 1, gs, hB, by positivity, one_pos, gs0, ?_⟩
  set C := C₀ + C₁ + C₂ + C₃ + C₄ with hCd
  intro N J σ aD a hJN E E' Ok' hab hab' g Vb Kb γ hg0 hb' hJ s t ω hLu hsz
  have hJ' : J ≤ N - 2 := by omega
  have Ok : E.Ok := ⟨fun j hj => Ok'.sc j (le_trans hj hJ')⟩
  have hb : fl_Bgd E CR Cb g Vb Kb γ := flD_Bgd hJ' hb'
  obtain ⟨-, hp, hAt⟩ := hF N J σ aD a Ok g Vb Kb γ (hg0.trans sF) hb
  have hAt := hAt s t ω hLu hsz
  have p0 := hp J le_rfl
  have gJ0 : 0 < g J := hb.g0 J le_rfl
  have ga : ∀ j ≤ J, g j ≤ g 0 := fun j => by
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro h; exact ((hb.gr j h).2).trans (ih (by omega))
  have gJs : g J ≤ gs := (ga J le_rfl).trans hg0
  have gC1 : C₁ * g J ≤ 1 := (mul_le_mul_of_nonneg_left gJs (by linarith)).trans s1
  have scJ := Ok.sc J le_rfl
  have bgJ := hb.bg J le_rfl
  have at' := hAt J le_rfl
  set G : ℝ := (4 * Vb J 0 four).re with hG
  have hG4 : ∀ x, 4 * Vb J x four = (G : ℂ) := fun x => by
    rw [bgJ.const x 0, hG]
    refine Complex.ext (by simp) ?_
    have := bgJ.dom.real 0 four
    simp [this]
  have G1 : g J / 4 ≤ G := bgJ.dom.g_lo 0
  have G2 : G ≤ 4 * g J := bgJ.dom.g_hi 0
  have eflow := flD_flow hb
  have eω : ∀ x, 0 ≤ E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x := fun x => by have := hLu.ω0 x; positivity
  have Cp0 : 0 ≤ Cp := by linarith
  have domb : ∀ j ≤ J, st_DB j (g j) B Cp (Vb j) := fun j hj => stD_DB_mono hB (hb.g0 j hj).le Cp0 (hb.bg j hj).dom
  have doms : ∀ j ≤ J, st_DB j (g j) B Cp (E.flow γ (fl_V0 (Vb 0) t) j).1 := fun j hj => stD_DB_mono hBB (hb.g0 j hj).le Cp0 (hAt j hj).dom
  have γr : ∀ j < J, (γ j).im = 0 := fun j hj => by
    rw [(hb.bg j hj.le).gam]; exact st_real_gam (hb.bg j hj.le).dom.real (hb.real j hj.le) _ _
  have Vr : ∀ x S, ((fl_V0 (Vb 0) t : E.Pot) x S).im = 0 := fun x S => by
    have := (hb.bg 0 (Nat.zero_le _)).dom.real x S
    unfold fl_V0
    rw [Complex.add_im, this]; split_ifs <;> simp
  -- the two exact identities
  have ib := hA N J σ aD a Ok Cb g Vb Kb γ (hg0.trans sA) hb (Vb 0) (fun j hj => by
    have e := eflow j hj
    have p := hb.g0 j hj
    have k : st_nK q 1 (g j) (Kb j) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g j ^ 3) :=
      (hb.bg j hj).small.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbB (by positivity)))
    exact ⟨by rw [e]; exact domb j hj, by rw [e]; exact (hb.bg j hj).adm, by rw [e]; exact k⟩) J le_rfl
  have is := hA N J σ aD a Ok Cb g Vb Kb γ (hg0.trans sA) hb (fl_V0 (Vb 0) t) (fun j hj =>
    ⟨doms j hj, (hAt j hj).adm, (hAt j hj).bdK.trans (ENNReal.ofReal_le_ofReal (by have := hb.g0 j hj; gcongr))⟩) J le_rfl
  -- the coefficients
  have vb : flB_VB q J (g J) G C₁ (Vb J) := flB_VB_of gJ0 hB hCp l1 (domb J le_rfl) c00.le fun x => by
    rw [hG4 x, sub_self, norm_zero]; positivity
  have vs : flB_VB q J (g J) G C₁ (E.flow γ (fl_V0 (Vb 0) t) J).1 := flB_VB_of gJ0 hB hCp l1 (doms J le_rfl) c00.le fun x => by
    have r := at'.rest x four (by simp) (by simp)
    have w4 : 4 ≤ st_w L J (mom_l q.l₀ L J) four := by
      rw [flP_w4]; have : 1 ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ l1'
      linarith
    rw [← hG4 x, ← mul_sub, norm_mul, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_right w4 (norm_nonneg _)).trans (r.trans ?_)
    calc _ ≤ CF * g J * (B' * g J) := mul_le_mul_of_nonneg_left (hsz x) (by positivity)
      _ = CF * B' * g J ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have up : ∀ {x : ℝ}, x ≤ C₁ → ENNReal.ofReal (x * g J ^ 3) ≤ ENNReal.ofReal (C₁ * g J ^ 3) := fun h => ENNReal.ofReal_le_ofReal (by gcongr)
  have one : ∀ {CK : ℝ} (V₀ V : E.Pot) (K : E.Act J), V = (E.flow γ V₀ J).1 → K = (E.flow γ V₀ J).2 → CK ≤ C₀ →
      ((∀ φ : E.Fld, Integrable (fun ζ => Complex.exp (-st_VX V₀ univ (φ + WithLp.ofLp ζ))) (st_P (E.w J))) ∧
      (flB_u E γ V₀ J).im = 0 ∧ ∀ φ, st_E (E.w J) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ =
        Complex.exp (-flB_u E γ V₀ J) * st_Z (E.w J) (E.flow γ V₀ J).1 (E.flow γ V₀ J).2 φ) →
      st_DB J (g J) B Cp V → st_Adm K → (∀ X φ, (K X φ).im = 0) → st_nK q 1 (g J) K ≤ ENNReal.ofReal (CK * g J ^ 3) → flB_VB q J (g J) G C₁ V →
      sh_One E C B δ (g J) G (E.w E.J) V₀ V K := fun {CK} V₀ V K e1 e2 hCK hi d1 d2 d3 d4 d5 =>
    flD_one E ρ0 e1 e2 gJ0 hC₁ gC1 (by linarith) G2 hCW hC₂ (hCK.trans (by linarith)) (show C₄ ≤ C by linarith) (by linarith) hi d1 d2 d3 d4 d5
      (hW N J σ aD a _ scJ (g J) gJ0 (gJs.trans sW) V)
      fun h1 => hT N J σ aD a _ scJ h1 (g J) G δ gJ0 (gJs.trans sT) G1 G2 hδ hδ1 hκδ V K d5 d2 (d4.trans (up (hCK.trans c01)))
  refine ⟨gJ0, p0, (hb.bg 0 (Nat.zero_le _)).dom.real, hG4, ?_, hsz, ?_, ?_, bgJ.const, fun x S h4 h2 hdd => ?_, bgJ.symV, bgJ.symK, ?_, fun x S h1 h2 h4 => ?_,
    fun x => ?_, fun x S h1 h2 => ?_⟩
  · refine (hb.gV J le_rfl).trans ?_
    have : 0 ≤ |Real.log (g J)| := abs_nonneg _
    gcongr; linarith
  · exact one (CK := Cb) (Vb 0) (Vb J) (Kb J) (by rw [eflow J le_rfl]) (by rw [eflow J le_rfl]) (by linarith) ib (domb J le_rfl) bgJ.adm (hb.real J le_rfl)
      (hb.bdK J le_rfl) vb
  · exact one (CK := CF) (fl_V0 (Vb 0) t) _ _ rfl rfl (by linarith) is (doms J le_rfl) at'.adm (flB_real E Vr γr).2.1 at'.bdK vs
  · obtain ⟨b, hV⟩ := flP_bgV (show J ≤ N by omega) bgJ
    rw [hV]
    cases S with
    | one => rfl
    | two => exact absurd rfl h2
    | four => exact absurd rfl h4
    | d1 μ => rfl
    | gg p => rfl
    | dd p => exact ite_eq_right fun h => hdd p h rfl
  · refine (flD_ctr hNc l1' hCP hA1 hA10 hCb (fun P N j σ aD a i h => (hup P N j σ aD a i h).2.1) htail
      (fun N j σ aD a T h g gp h1 h2 => hP N j σ aD a T h g gp h1 (h2.trans sP)) s3 s2 hJN Ok' hab hg0 hb' hJ).trans ?_
    show C₃ * g J ^ 2 / (L:ℝ) ^ (2 * J) ≤ C * g J ^ 2 / (L:ℝ) ^ (2 * J)
    gcongr; linarith
  · refine (vb.rest x S h4).trans ?_
    gcongr; linarith
  · refine (at'.mass x).trans ?_
    have w0 := hLu.ω0 x
    have sL : 0 ≤ s * (L:ℝ) ^ J := by have := hLu.s0; positivity
    have h1 : CF * (s * (L:ℝ) ^ J + E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x) ≤ C * (s * (L:ℝ) ^ J + g J) := by
      have hc : CF * B' ≤ C := by linarith
      calc _ ≤ CF * (s * (L:ℝ) ^ J + B' * g J) := mul_le_mul_of_nonneg_left (add_le_add_right (hsz x) _) hCF.le
        _ = CF * (s * (L:ℝ) ^ J) + CF * B' * g J := by ring
        _ ≤ C * (s * (L:ℝ) ^ J) + C * g J := by gcongr; linarith
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine (at'.rest x S h1 h2).trans ?_
    have := eω x
    show CF * g J * (E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x) ≤ C * g J * (E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x)
    gcongr; linarith
end Rg
