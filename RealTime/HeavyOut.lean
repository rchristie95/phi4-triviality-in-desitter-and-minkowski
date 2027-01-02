import RealTime.HeavyFl2
import FixedCoupling.RgFlD3
import FixedCoupling.RgSmDef1
import FixedCoupling.RgFlP14
import FixedCoupling.RgAuC3
/-!
# The flow with a large lump, part 3: the output of the flow

`HOut`: as `Rg.sh_OutThm`, but the bound `gs` of the first coupling (hence of the bare coupling) is chosen BEFORE the size `B'` of the lump; only the last coupling has to be small depending on `B'`.  The proof is the one of
`Rg.flD_OutThm` with `hflow` in place of `Rg.flC_FlowThm`.
-/
open Finset MeasureTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Heavy
open Rg Rg.sY_Idx

lemma cub {BF CF CR : ℝ} (hCR : 0 < CR) (hBF : 1 ≤ BF) (hCF : 0 < CF) : CF ≤ CR * (1 + (BF + CF / CR)) ^ 3 := by
  have h0 : 0 < CF / CR := by positivity
  have h1 : CF / CR ≤ BF + CF / CR := by linarith
  have hB3 : 1 ≤ (1 + (BF + CF / CR)) ^ 2 := one_le_pow₀ (by linarith)
  have e : CF = CR * (CF / CR) := by field_simp
  calc CF = CR * (CF / CR) := e
    _ ≤ CR * (1 + (BF + CF / CR)) * 1 := by rw [mul_one]; gcongr; linarith
    _ ≤ CR * (1 + (BF + CF / CR)) * (1 + (BF + CF / CR)) ^ 2 := by gcongr
    _ = _ := by ring

/-- Exactness (`Rg.flB_F5a`) with two sets of constants: at each scale the larger one, if the coupling is small for it, or the smaller one. -/
theorem F5a2 {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc : ℝ} {Mc : ℕ → ℕ → ℝ} (hN : 2 ≤ Nc)
    (hS : fl_StepOK Nc L q Cp CL CR Cc Mc) {B₁ : ℝ} (hB₁ : 1 ≤ B₁) : ∃ gs : ℝ, 0 < gs ∧ ∀ B : ℝ, 1 ≤ B → ∃ gs' : ℝ, 0 < gs' ∧ ∀ (N J : ℕ) (σ aD a : ℝ),
    let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
    E.Ok → ∀ (Cb : ℝ) (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E CR Cb g Vb Kb γ → ∀ V₀ : E.Pot,
      (∀ j ≤ J, (g j ≤ gs' ∧ st_DB j (g j) B Cp (E.flow γ V₀ j).1 ∧ st_Adm (E.flow γ V₀ j).2 ∧
        st_nK q 1 (g j) (E.flow γ V₀ j).2 ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g j ^ 3)) ∨ (st_DB j (g j) B₁ Cp (E.flow γ V₀ j).1 ∧ st_Adm (E.flow γ V₀ j).2 ∧
        st_nK q 1 (g j) (E.flow γ V₀ j).2 ≤ ENNReal.ofReal (CR * (1 + B₁) ^ 3 * g j ^ 3))) → ∀ m ≤ J,
      (∀ φ : E.Fld, Integrable (fun ζ => Complex.exp (-st_VX V₀ univ (φ + WithLp.ofLp ζ))) (st_P (E.w m))) ∧
      (flB_u E γ V₀ m).im = 0 ∧ ∀ φ, st_E (E.w m) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ =
        Complex.exp (-flB_u E γ V₀ m) * st_Z (E.w m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2 φ := by
  obtain ⟨gs, CB, h1, h2, H⟩ := hS B₁ hB₁
  refine ⟨gs, h1, fun B hB => ?_⟩
  obtain ⟨gs', CB', h1', h2', H'⟩ := hS B hB
  refine ⟨gs', h1', fun N J σ aD a => ?_⟩
  intro E hE Cb g Vb Kb γ hg0 hb V₀ hf m hm
  have hg : ∀ j ≤ J, g j ≤ gs := fun j => by
    induction j with
    | zero => exact fun _ => hg0
    | succ j ih => exact fun hj => (hb.gr j hj).2.trans (ih (by omega))
  have d0 : ∃ B₂, st_DB 0 (g 0) B₂ Cp (E.flow γ V₀ 0).1 := by rcases hf 0 (Nat.zero_le _) with h | h; exacts [⟨_, h.2.1⟩, ⟨_, h.1⟩]
  obtain ⟨B₂, d0⟩ := d0
  obtain ⟨⟨C, hC⟩, hmeas⟩ := flB_exp_bd (L := L) (N := N) (hb.g0 0 (Nat.zero_le _)) d0
  refine ⟨fun φ => ?_, ?_, ?_⟩
  · exact Integrable.of_bound (hmeas.comp (measurable_const.add (WithLp.measurable_ofLp 2 _))).aestronglyMeasurable C (.of_forall fun _ => hC _)
  · refine (flB_real E d0.real fun j hj => ?_).2.2
    have hj' : j ≤ E.J := hj.le.trans hm
    rw [(hb.bg j hj').gam]; exact st_real_gam (hb.bg j hj').dom.real (hb.real j hj') _ _
  · refine flB_chain E hN hE hC hmeas (by show m ≤ J + 1; omega) fun j hj h0 => ?_
    have hj' : j ≤ J := by omega
    have hr := hb.gr j (by show j < J; omega)
    have p0 := hb.g0 j hj'
    rcases hf j hj' with ⟨d0, d1, d2, d3⟩ | ⟨d1, d2, d3⟩
    · exact (H' N j σ aD a _ (hE.sc j hj') (g j) (g (j + 1)) p0 d0 hr.1 (hr.2.trans (by linarith)) (Vb j) (Kb j) (γ j) (hb.bg j hj')
        _ _ d1 d2 d3).1.exact h0
    · exact (H N j σ aD a _ (hE.sc j hj') (g j) (g (j + 1)) p0 (hg j hj') hr.1 (hr.2.trans (by linarith)) (Vb j) (Kb j) (γ j) (hb.bg j hj')
        _ _ d1 d2 d3).1.exact h0

/-- **The output of the flow** for a lump of any size `B'` at the last scale; `gs` does not depend on `B'`. -/
def HOut : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc =>
  ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs →
  ∀ Cb Cω : ℝ, 1 ≤ Cb → 1 ≤ Cω → ∃ gs : ℝ, 0 < gs ∧ ∀ B' : ℝ, 1 ≤ B' → ∃ B C g₁ : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < g₁ ∧ ∀ (N J : ℕ) (σ aD a : ℝ), J + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → g J ≤ g₁ → fl_Bgd E' CR Cb g Vb Kb γ →
    (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N) →
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) →
    sh_Out E s C B B' δ (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (Vb 0) (Vb J) (E.flow γ (fl_V0 (Vb 0) t) J).1 (Kb J)
      (E.flow γ (fl_V0 (Vb 0) t) J).2

set_option maxHeartbeats 2000000 in
theorem hout : HOut := by
  unfold HOut
  refine fl_mono (fl_and hflow (fl_and flB_F5c (fl_and flD_WS flP_pack))) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp - hCR - hS ⟨hF, hT, ⟨⟨k0, κ0, l1, ρ0⟩, CW, gW, hCW, hgW, hW⟩, ⟨hNc, l1'⟩, gP, CP, hgP, hCP, hP⟩
  have dk : 0 < q.κ / (6 * q.k₀ ^ 2) := by positivity
  refine ⟨min 1 (q.κ / (6 * q.k₀ ^ 2)), lt_min one_pos dk, fun δ hδ hδ' Cb Cω hCb hCω => ?_⟩
  by_cases hL : 81 ≤ L
  swap
  · exact ⟨1, one_pos, fun B' _ => ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun N J σ aD a hJN Ok => absurd (Ok.sc 0 (Nat.zero_le _)).hL hL⟩⟩
  have hδ1 : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have hκδ : 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hδ'.trans (min_le_right _ _))
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    calc _ ≤ 6 * δ * q.k₀ ^ 2 := by gcongr
      _ = δ * (6 * q.k₀ ^ 2) := by ring
      _ ≤ _ := h1
  obtain ⟨BF₁, CF₁, gF, hBF₁, hCF₁, hgF, hF⟩ := hF Cb Cω hCb hCω
  set B₁ := BF₁ + CF₁ / CR with hB₁d
  have hBB₁ : BF₁ ≤ B₁ := le_add_of_nonneg_right (by positivity)
  have hB₁ : 1 ≤ B₁ := hBF₁.trans hBB₁
  have hCFB₁ : CF₁ ≤ CR * (1 + B₁) ^ 3 := cub hCR hBF₁ hCF₁
  have hCbB : 8 * CR ≤ CR * (1 + B₁) ^ 3 := by
    have : (2:ℝ) ^ 3 ≤ (1 + B₁) ^ 3 := by gcongr; linarith
    nlinarith
  obtain ⟨gA, hgA, hA⟩ := F5a2 (by omega : 2 ≤ Nc) hS hB₁
  obtain ⟨A, hA1, hup⟩ := flP_up hNc hL
  obtain ⟨A1, hA10, htail⟩ := flD_tail hNc hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  set gs := min (min gF gA) (min gP (min 1 (1 / (2 * (L : ℝ) ^ 4)))) with hgs
  have gs0 : 0 < gs := by positivity
  have sF : gs ≤ gF := (min_le_left _ _).trans (min_le_left _ _)
  have sA : gs ≤ gA := (min_le_left _ _).trans (min_le_right _ _)
  have sP : gs ≤ gP := (min_le_right _ _).trans (min_le_left _ _)
  have s3 : gs ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s2 : gs * (L:ℝ) ^ 4 < 1 := by
    have := (min_le_right _ _ : gs ≤ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨gs, gs0, fun B' hB' => ?_⟩
  obtain ⟨BF, CF, hBF', hCF', hF⟩ := hF B' hB'
  have hBF : 1 ≤ BF := hBF₁.trans hBF'
  have hCF : 0 < CF := hCF₁.trans_le hCF'
  set B := BF + CF / CR with hBd
  have hBB : BF ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 1 ≤ B := hBF.trans hBB
  have hBm : B₁ ≤ B := by rw [hB₁d, hBd]; gcongr
  have hCFB : CF ≤ CR * (1 + B) ^ 3 := cub hCR hBF hCF
  obtain ⟨gA', hgA', hA⟩ := hA B hB
  have lr : (0:ℝ) < q.l₀ := by linarith
  have hBCp : 0 ≤ B * Cp * (q.l₀ : ℝ) ^ 2 := by positivity
  have hCFB' : CF ≤ CF * B' := le_mul_of_one_le_right hCF.le hB'
  set C₀ := CF * B' + Cb + CF with hC₀
  have c00 : 0 < C₀ := by positivity
  set C₁ := C₀ + B * Cp * (q.l₀ : ℝ) ^ 2 with hC₁d
  have c01 : C₀ ≤ C₁ := le_add_of_nonneg_right hBCp
  have hC₁ : 1 ≤ C₁ := by linarith
  obtain ⟨gT, C₂, hgT, hC₂, hT⟩ := hT C₁ hC₁
  set C₃ := 2 * (2 * (CP + CP ^ 3) + 3 * Cb * A) + Cb * (L : ℝ) ^ 4 + 12 * A1 * (1 + Cb) with hC₃
  have c3 : 0 ≤ C₃ := by positivity
  set C₄ := CW * (C₁ + 5 * (q.l₀ : ℝ) ^ 4) ^ 2 with hC₄
  have c4 : 0 ≤ C₄ := by positivity
  obtain ⟨g1, hg1, hF⟩ := hF gA' hgA'
  set gt := min g1 (min gT (min gW (1 / C₁))) with hgt
  have gt0 : 0 < gt := by positivity
  refine ⟨B, C₀ + C₁ + C₂ + C₃ + C₄, gt, hB, by positivity, gt0, ?_⟩
  set C := C₀ + C₁ + C₂ + C₃ + C₄ with hCd
  intro N J σ aD a hJN E E' Ok' hab hab' g Vb Kb γ hg0 hgJ hb' hJ s t ω hLu hsz
  have hJ' : J ≤ N - 2 := by omega
  have Ok : E.Ok := ⟨fun j hj => Ok'.sc j (le_trans hj hJ')⟩
  have hb : fl_Bgd E CR Cb g Vb Kb γ := flD_Bgd hJ' hb'
  have sT : g J ≤ gT := hgJ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have sW : g J ≤ gW := hgJ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s1 : g J ≤ 1 / C₁ := hgJ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hp, hAt2⟩ := hF N J σ aD a Ok g Vb Kb γ (hg0.trans sF) (hgJ.trans (min_le_left _ _)) hb
  have hAt2 := hAt2 s t ω hLu hsz
  have hAt := fun i hi => (hAt2 i hi).1
  have p0 := hp J le_rfl
  have gJ0 : 0 < g J := hb.g0 J le_rfl
  have ga : ∀ j ≤ J, g j ≤ g 0 := fun j => by
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro h; exact ((hb.gr j h).2).trans (ih (by omega))
  have gJs : g J ≤ gs := (ga J le_rfl).trans hg0
  have gC1 : C₁ * g J ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by linarith)).1 s1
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
    have k : st_nK q 1 (g j) (Kb j) ≤ ENNReal.ofReal (CR * (1 + B₁) ^ 3 * g j ^ 3) :=
      (hb.bg j hj).small.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbB (by positivity)))
    exact Or.inr ⟨by rw [e]; exact stD_DB_mono hB₁ (hb.g0 j hj).le Cp0 (hb.bg j hj).dom, by rw [e]; exact (hb.bg j hj).adm, by rw [e]; exact k⟩) J le_rfl
  have is := hA N J σ aD a Ok Cb g Vb Kb γ (hg0.trans sA) hb (fl_V0 (Vb 0) t) (fun j hj => by
    have gj := hb.g0 j hj
    rcases (hAt2 j hj).2 with h | h
    · exact Or.inl ⟨h, doms j hj, (hAt j hj).adm, (hAt j hj).bdK.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
    · exact Or.inr ⟨stD_DB_mono hBB₁ gj.le Cp0 h.dom, h.adm, h.bdK.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩) J le_rfl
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
      (hW N J σ aD a _ scJ (g J) gJ0 sW V)
      fun h1 => hT N J σ aD a _ scJ h1 (g J) G δ gJ0 sT G1 G2 hδ hδ1 hκδ V K d5 d2 (d4.trans (up (hCK.trans c01)))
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

/-- **The flow and the last step together**, with the size `B'` of the lump and `k`, `M` chosen after the bound `gs` of `g₀`. -/
def HFlowLast : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δ : ℝ, 0 < δ ∧ ∀ Cb Cω : ℝ, 1 ≤ Cb → 1 ≤ Cω →
  ∃ Cz gs : ℝ, 0 < Cz ∧ 0 < gs ∧ ∀ B' : ℝ, 1 ≤ B' → ∃ B C : ℝ, 1 ≤ B ∧ 0 < C ∧ ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ (C' g1 : ℝ) (c' : ℕ), 0 < C' ∧ 0 < g1 ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → g J ≤ g1 → fl_Bgd E' CR Cb g Vb Kb γ →
    (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N) →
    (Cz⁻¹ * (g J / g 0) ^ (1 / 3 : ℝ) ≤ E.p γ Vb Kb J ∧ E.p γ Vb Kb J ≤ Cz * (g J / g 0) ^ (1 / 3 : ℝ)) ∧
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g J ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g J ^ (-k) →
    let F := E.flow γ (fl_V0 (Vb 0) t) J
    sh_Out E s C B B' δ (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (Vb 0) (Vb J) F.1 (Kb J) F.2 ∧
    sh_LastOut E m s C' c' M (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (fl_V0 (Vb 0) t) F.1 F.2

theorem hflowlast : HFlowLast := by
  have h1 := hout
  have h3 := flP_prod
  have h2 := lsA_LastThm
  unfold HOut at h1; unfold sh_LastThm at h2; unfold sh_ProdThm at h3; unfold HFlowLast
  refine fl_mono (fl_and (fl_and h1 h3) h2) ?_
  intro Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H hP
  obtain ⟨⟨⟨δ1, d1, H1⟩, H3⟩, H2⟩ := H
  obtain ⟨δ2, d2, H2⟩ := H2 hP
  refine ⟨min δ1 δ2, lt_min d1 d2, fun Cb Cω b1 b2 => ?_⟩
  obtain ⟨g1, p1, H1⟩ := H1 _ (lt_min d1 d2) (min_le_left _ _) Cb Cω b1 b2
  obtain ⟨Cz, g3, z0, p3, H3⟩ := H3 Cb b1
  refine ⟨Cz, min g1 g3, z0, lt_min p1 p3, fun B' b3 => ?_⟩
  obtain ⟨B, C, g4, B1, C0, p4, H1⟩ := H1 B' b3
  refine ⟨B, C, B1, C0, fun k M k0 k1 M1 => ?_⟩
  obtain ⟨C', g2, c', C0', p2, H2⟩ := H2 _ (lt_min d1 d2) (min_le_right _ _) Cb Cω B' B C k M b1 b2 b3 B1 C0 k0 k1 M1
  refine ⟨C', min g2 g4, c', C0', lt_min p2 p4, ?_⟩
  intro N J m σ aD a hJ1 hN E E' ok a1 a2 g Vb Kb γ hg hgJ bg hJ
  have Q := H3 N σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans (min_le_right _ _)) bg J (by omega)
  have e : fl_Par.p ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ γ Vb Kb J = E.p γ Vb Kb J := by
    unfold fl_Par.p; exact congrArg (fun v : st_Pot L N × st_Act L N J => (2 * v.1 0 two).re) (sh_lin_J γ Vb Kb J)
  rw [e] at Q
  refine ⟨Q, fun s t ω lu sz sS q1 q2 => ?_⟩
  have O := H1 N J σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans (min_le_left _ _)) (hgJ.trans (min_le_right _ _)) bg hJ s t ω lu sz
  exact ⟨O, H2 N J m σ aD a hJ1 hN ok a1 a2 s (g J) _ _ t ω (Vb 0) (Vb J) _ (Kb J) _ (hgJ.trans (min_le_left _ _)) lu sS q1 q2 O⟩
end RealTime.Heavy
