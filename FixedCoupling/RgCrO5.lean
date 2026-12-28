import FixedCoupling.RgCrO2
import FixedCoupling.RgCrO3
import FixedCoupling.RgCrO4
/-!
# Package OWN, part 5: the map with its own `γ`, for one environment

`crO_step`: for two pairs that are backgrounds with their own `γ`, `γ'`:
`‖K₊ - K₊'‖ ≤ (1/16) ‖ΔK‖ + C g² ‖ΔV‖`, `‖(V₊ - V₊(·,0)) - (V₊' - V₊'(·,0))‖ ≤ C (‖ΔK‖ + g² ‖ΔV‖)`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx
variable {E : st_Env}

/-- A background is an input for itself, and for every other background. -/
theorem crO_Dat (hE : E.Ok) {γ γ' : ℂ} {V V' : E.Pot} {K K' : E.Act} (h : st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V K γ)
    (h' : st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V' K' γ') : E.Dat γ' V' K' V K := by
  have hB := hE.B1; have hg := hE.g0; have hr := hE.r0
  refine ⟨h', stD_DB_mono hB hg.le (by linarith [hE.Cp1]) h.dom, h.adm, h.small.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have : (2:ℝ) ^ 3 ≤ (1 + E.B) ^ 3 := by gcongr; linarith
  have h0 : 0 ≤ E.r * E.g ^ 3 := by positivity
  nlinarith
theorem crO_inp (hE : E.Ok) {γ : ℂ} {V : E.Pot} {K : E.Act} (h : st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V K γ) : crO_In E V K :=
  let H := crO_Dat hE h h
  ⟨H.V, H.adm, H.bd⟩

theorem crO_step (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h2g : Spec2g) (h3g : Spec3g) (h4a : Spec4a) (h4b : Spec4b) (h6g : Spec6g)
    (h7a : Spec7a) (h7b : Spec7b) (h7i : Spec7i) (h8b : Spec8b) (h8l : Spec8l) (hD : SpecT_bdD) (hc : SpecT_contr) : st_lvl3 fun E C =>
    ∀ (γ γ' : ℂ) (V V' : E.Pot) (K K' : E.Act), st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V K γ → st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V' K' γ' →
      st_nK E.q 1 E.gp (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ' V' K') ≤ ENNReal.ofReal (1 / 16) * st_nK E.q 1 E.g (K - K') +
        ENNReal.ofReal (C * E.g ^ 2 * E.nv false (V - V')) ∧
      E.nv false ((crO_W (crO_U E V K) - crO_W (crO_U E V 0)) - (crO_W (crO_U E V' K') - crO_W (crO_U E V' 0))) ≤
        C * ((st_nK E.q 1 E.g (K - K')).toReal + E.g ^ 2 * E.nv false (V - V')) := by
  have h4a' : st_lvl1 fun E C => ∀ (γ : ℂ) (Vb : E.Pot) (Kb : E.Act), st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ Vb Kb γ → ‖γ‖ ≤ C / 2 * E.g ^ 2 :=
    st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => 2 * C) (fun _ _ _ _ _ _ _ _ C h => by linarith)
      (fun E hE C hC h γ Vb Kb H => (h γ Vb Kb H).trans (le_of_eq (by ring))) h4a
  refine st_lvl3_mono (fun _ _ _ _ _ _ _ C => C + C ^ 2 + 3 * C) (fun _ _ _ _ _ _ _ C hC => by nlinarith) ?_
    (st_lvl3_g (fun C _ _ _ _ _ _ _ => 1 / (32 * (C ^ 2 + 1))) (fun C _ _ _ _ _ _ _ => by positivity)
      (st_lvl3_and (st_lvl3_and (crO_dfK hD hc) (crO_U_lvl h1f h1g h2a h2g h3g))
        (stH_lvl13_chain (st_lvl1_and h4a' st_small) (crO_gam_lvl h1g h2a h2e h3g h4b h6g h7a h7b h7i h8b h8l))))
  rintro E hE C hC ⟨⟨⟨A, a1, a2, ⟨A₁, a3, a4, F1⟩, A₂, a5, a6, F2⟩, D, d1, d2, C₁, C₂, c1, c2, c3, c4, ⟨⟨D₁, e1, e2, F3⟩, _, -, -, F4⟩, F5⟩, hgs⟩ γ γ' V V' K K' b b'
  have hg := hE.g0
  have hg1 := hE.g1
  have hC0 : 0 ≤ C := by linarith
  have nn := fun A : E.Pot => stD_nV_nonneg E.j (E.H false) A
  have I := crO_inp hE b
  have I' := crO_inp hE b'
  have hfin := I.fin I'
  obtain ⟨u1, u2⟩ := F2 V K V' K' I I'
  have f1 := F1 γ' V' K' V K (crO_Dat hE b b')
  set d := E.nv false (V - V') with hd
  have d0 : 0 ≤ d := nn _
  set n := (st_nK E.q 1 E.g (K - K')).toReal with hn
  have n0 : 0 ≤ n := ENNReal.toReal_nonneg
  have en : st_nK E.q 1 E.g (K - K') = ENNReal.ofReal n := (ENNReal.ofReal_toReal hfin).symm
  -- the difference of the two `γ`
  obtain ⟨p1, p2, p3, -⟩ := h2a E hE
  obtain ⟨l1, l2, l3, -⟩ := stD_l0 hE
  have hγ : ‖γ - γ'‖ ≤ C * (n + E.g * d) := by
    have h0 : st_EV E.Γ (V - V') 0 (gg ⟨(0, 0), le_rfl⟩) = 0 := by
      rw [(h1f E hE E.Γ p1 p3 (V - V') 0).2.2.1 _ (by simp) (by simp), Pi.sub_apply, Pi.sub_apply, b.no_gv, b'.no_gv, sub_zero]
    have h1 := stD_coef_gg l1 l3 l2 (crO_U E V K - crO_U E V' K' - st_EV E.Γ (V - V')) 0 ⟨(0, 0), le_rfl⟩
    have k1 : crO_U E V K 0 (gg ⟨(0, 0), le_rfl⟩) = γ := b.gam.symm
    have k2 : crO_U E V' K' 0 (gg ⟨(0, 0), le_rfl⟩) = γ' := b'.gam.symm
    rw [Pi.sub_apply, Pi.sub_apply, h0, sub_zero, Pi.sub_apply, Pi.sub_apply, k1, k2] at h1
    refine (h1.trans u1).trans ?_
    have : A₂ ≤ C := a6.trans a2
    gcongr
  -- the dependence on `γ`
  have hs : ∀ {γ : ℂ} {V : E.Pot} {K : E.Act}, st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V K γ → ‖γ‖ ≤ C₁ / 2 * E.g ^ 2 := fun b =>
    (F3 _ _ _ b).trans (by gcongr)
  have In : ∀ {γ : ℂ} {V : E.Pot} {K : E.Act}, st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ V K γ →
      ({ E with c := C₁ } : st_Env).In (E.r * (1 + E.B) ^ 3 * E.g ^ 3) V (st_K0 K) := fun b => (st_In_c C₁).2 (st_Dat_In hE F4 (crO_Dat hE b b))
  have g1 := F5 _ V (st_K0 K) (In b) le_rfl γ γ' (hs b) (hs b')
  have g2 := (F5 _ V (st_K0 K) (In b) le_rfl γ' γ' (hs b') (hs b')).1
  have g3 := (F5 _ V' (st_K0 K') (In b') le_rfl γ' γ' (hs b') (hs b')).1
  have m1 : st_nK E.q 1 E.gp (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ' V K) ≤ ENNReal.ofReal (C₂ * E.g * ‖γ - γ'‖) := g1.2
  constructor
  · have e : st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ' V' K' = (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ' V K) + (st_oK E.w E.Γ γ' V K - st_oK E.w E.Γ γ' V' K') := by
      abel
    rw [e]
    refine (stH_nK_add hE.ρ0 (stH_adm_sub g1.1 g2) (stH_adm_sub g2 g3)).trans ((add_le_add m1 f1).trans ?_)
    rw [en, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have x1 : 0 ≤ A₁ * E.g ^ 2 * E.nv false (V - V') := by have := nn (V - V'); positivity
    have x2 : 0 ≤ (C + C ^ 2 + 3 * C) * E.g ^ 2 * d := by positivity
    rw [← ENNReal.ofReal_add (by positivity) x1, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) x2]
    refine ENNReal.ofReal_le_ofReal ?_
    have x3 : A₁ * E.g ^ 2 * E.nv false (V - V') ≤ C * E.g ^ 2 * d := by have : A₁ ≤ C := a4.trans a2; gcongr
    have x4 : C₂ * E.g * ‖γ - γ'‖ ≤ C * E.g * (C * (n + E.g * d)) := by have : C₂ ≤ C := c4.trans d2; gcongr
    have x5 : C ^ 2 * E.g ≤ 1 / 32 := by
      have := (le_div_iff₀ (by positivity)).1 hgs
      nlinarith
    have x6 : C ^ 2 * E.g * n ≤ 1 / 32 * n := by gcongr
    have x7 : 0 ≤ C * E.g ^ 2 * d := by positivity
    nlinarith
  · rw [← crO_W_sub, ← crO_W_sub, ← crO_W_sub]
    refine (crO_nV_W l2.le _).trans ?_
    have x1 : A₂ * (n + E.g ^ 2 * d) ≤ C * (n + E.g ^ 2 * d) := by have : A₂ ≤ C := a6.trans a2; gcongr
    have x2 : 0 ≤ (C + C ^ 2) * (n + E.g ^ 2 * d) := by positivity
    linarith
end Rg
