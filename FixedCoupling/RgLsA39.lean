import FixedCoupling.RgLsA38
/-!
Package S4b (first half), part 39: **Lemma 7**: the activities against the polynomial activities (`h3` of the gas theorem).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a₀ s δ g G lam A₁ τ₀ : ℝ}
theorem lsA_h3 (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) (hl : E.q.l₀ ≠ 0) {p : Seminorm ℝ E.Fld} (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x) {χ : E.Fld} {D₀ : ℝ} (T : lsA_At E m V p χ D₀)
    {g' : ℝ} (g0 : 0 < g')
    (hK : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, E.ξ b' φ ≤ E.ξ b φ) ∧
        E.T E.J (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ)) ≤
        ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g' (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2)))
    (hτ : 16 * 8000 ≤ τ₀) {M : ℝ} (hM : 1 ≤ M)
    (hξ : ∀ b : E.Blk E.J, ∫⁻ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 72) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal M) (A0 : 0 ≤ A₁)
    (ha : (1 + Real.exp 9 + A₁) * a₀ * (E.L : ℝ) ^ (4 * m) ≤ 1) (hθ : 2 * Real.exp 1 * D₀ / lam ≤ lsA_x0 / 2)
    {e w κ η : ℝ} (e0 : 0 ≤ e) (w0 : 0 ≤ w) (κ0 : 0 ≤ κ) (eη : e ≤ η) (wη : w ≤ η) (η1 : η ≤ 1)
    (hA : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TA E m V p χ a) ≤ ENNReal.ofReal e) (hv : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TW E m V p χ a) ≤ ENNReal.ofReal w)
    (n1 : 144 * η + (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (D₀ * Real.exp 1) + 144 * 3 ^ 9) ≤ lsA_x0 / 2)
    (n2 : (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (D₀ * Real.exp 1) + 144 * 3 ^ 9) ≤ κ * (lsA_x0 / 2))
    (n3 : g' ^ 3 * M * A₁ * (E.L : ℝ) ^ (4 * m) ≤ κ) (Y : Finset (E.Blk (E.J + m))) :
    norm_T p (fun χ => lsA_af E m V K Y χ - ∫ o, ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ o) (lsA_vf E m V b χ o) ∂(mom_ga (sh_Γ E m))) χ ≤ ENNReal.ofReal (2 * κ * lsA_x0 ^ Y.card) := by
  have hτ' : 16 ≤ τ₀ := by linarith
  have d0 := T.D0
  have x00 : 0 < lsA_x0 := by unfold lsA_x0; positivity
  have η0 : 0 ≤ η := e0.trans eη
  set Dc := 15 + 2 * (D₀ * Real.exp 1) + 144 * 3 ^ 9 with hDc
  have Dc0 : 0 ≤ Dc := by positivity
  set R := (e ^ 12 + w * e ^ 11 + w ^ 2) * Dc with hR
  have R0 : 0 ≤ R := by positivity
  -- the polynomial part as a function with a majorant
  have tA := fun a => lsA_A_tame H.pr lsA_pJ_cont (lsA_pJ_C hl) a
  have tv := fun a => lsA_v_tame H.pr lsA_pJ_cont (lsA_pJ_C hl) a
  have tP : lsA_T1 (lsA_pJ E) (mom_ga (sh_Γ E m)) fun χ ζ => ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ ζ) (lsA_vf E m V b χ ζ) :=
    (lsA_Tame.prod Y fun b _ => by simpa only [one_mul] using lsA_P_tame tA tv 1 1 b).t1
  have tm := lsA_mT1 H hl hτ' Y
  have t := (tm.sub tP).ex lsA_pJ_cont
  have im := (tm.ex lsA_pJ_cont).1
  have iP := (tP.ex lsA_pJ_cont).1
  have e1 : (fun χ => lsA_af E m V K Y χ - ∫ o, ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ o) (lsA_vf E m V b χ o) ∂(mom_ga (sh_Γ E m))) =
      fun χ => ∫ ζ, (lsA_mf E m V K Y χ ζ - ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ ζ) (lsA_vf E m V b χ ζ)) ∂(mom_ga (sh_Γ E m)) := by
    funext χ; rw [integral_sub (im χ) (iP χ)]; rfl
  rw [e1]
  refine (t.2.2 p hp hC (fun G x => T.hp2 G x) χ).trans ?_
  -- pointwise
  have jP1 : ∀ a, ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_P (lsA_Af E m V a z.1 z.2) (lsA_vf E m V a z.1 z.2) := fun a => lsA_P_smooth (lsA_jA H.pr a) (lsA_jv H.pr a)
  have jδ : ∀ a, ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_xf E m V a z.1 z.2 - lsA_P (lsA_Af E m V a z.1 z.2) (lsA_vf E m V a z.1 z.2) := fun a => (lsA_jx H.pr a).sub (jP1 a)
  set P' : E.Blk (E.J + m) → E.Fld → ℝ≥0∞ := fun a ζ => norm_T p (fun χ => lsA_P (lsA_Af E m V a χ ζ) (lsA_vf E m V a χ ζ)) χ with hP'
  set δ' : E.Blk (E.J + m) → E.Fld → ℝ≥0∞ := fun a ζ => norm_T p (fun χ => lsA_xf E m V a χ ζ - lsA_P (lsA_Af E m V a χ ζ) (lsA_vf E m V a χ ζ)) χ with hδ'
  have mP : ∀ a, Measurable (P' a) := fun a => lsA_T_meas p (jP1 a) χ
  have mδ : ∀ a, Measurable (δ' a) := fun a => lsA_T_meas p (jδ a) χ
  have dP : ∀ a, norm_Dep (P' a) (lsA_Yf E m a) := fun a ζ ζ' h => by
    simp only [hP']
    simp only [fun χ => lsA_A_dep H.pr (V := V) a (χ := χ) (χ' := χ) (fun _ _ => rfl) h, fun χ => lsA_v_dep H.pr (V := V) a (χ := χ) (χ' := χ) (fun _ _ => rfl) h]
  have dδ : ∀ a, norm_Dep (δ' a) (lsA_Yf E m a) := fun a ζ ζ' h => by
    simp only [hδ']
    simp only [fun χ => lsA_A_dep H.pr (V := V) a (χ := χ) (χ' := χ) (fun _ _ => rfl) h, fun χ => lsA_v_dep H.pr (V := V) a (χ := χ) (χ' := χ) (fun _ _ => rfl) h,
      fun χ => lsA_x_dep H.pr (V := V) a (χ := χ) (χ' := χ) (fun _ _ => rfl) h]
  have sh : ∀ (F : st_Fn E.L E.N) (ζ : E.Fld), norm_T p (fun χ => F (χ + ζ)) χ ≤ E.T E.J F (χ + ζ) := fun F ζ => (stG_T_shift p F ζ χ).le.trans (T.hp2 _ _)
  have hpt : ∀ ζ, norm_T p (fun χ => lsA_mf E m V K Y χ ζ - ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ ζ) (lsA_vf E m V b χ ζ)) χ ≤
      ∑ U ∈ Y.powerset.erase ∅, (∏ a ∈ Y \ U, (P' a ζ + δ' a ζ)) * (∏ a ∈ U, δ' a ζ + lsA_k E m C a₀ s δ g G lam D₀ g' χ U ζ) := fun ζ => by
    refine lsA_T_poly p (P := fun a χ => lsA_P (lsA_Af E m V a χ ζ) (lsA_vf E m V a χ ζ)) (fun a => (lsA_slice (lsA_jx H.pr a)).1 ζ) (fun a => (lsA_slice (jP1 a)).1 ζ) (fun a => lsA_d_sm H a)
      (fun b => (lsA_I_sm H.pr b).comp (contDiff_id.add contDiff_const)) (fun X hX => (H.pr.Kad.smooth X hX).comp (contDiff_id.add contDiff_const)) χ (lam := ENNReal.ofReal lam) ?_ ENNReal.ofReal_ne_top
      T.hd (fun b => (sh _ ζ).trans (H.TI b _)) (fun X hX => (sh _ ζ).trans (H.bK X hX _)) (fun X hX => (sh _ ζ).trans (lsA_K1_bd H g0 hK X hX _)) Y
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal H.lam1
  refine (lintegral_mono hpt).trans ?_
  -- moments
  have hS := lsA_S_mom H T hτ ha
  have bδ : ∀ (q : ℝ), 1 ≤ q → q ≤ 162 → ∀ a, lsA_N (mom_ga (sh_Γ E m)) q (δ' a) ≤ ENNReal.ofReal R := fun q q1 q2 a => by
    refine (lsA_N_mono (by linarith) fun ζ => lsA_δ_bd H T hp hC a ζ).trans ?_
    refine (lsA_Nδ q1 q2 (lsA_TA_m H.pr a) (lsA_TW_m H.pr a) (lsA_S_m D₀ χ a) ?_ ?_ (hA a) (hv a) (hS a)).trans (le_of_eq ?_)
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (eη.trans η1)
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (wη.trans η1)
    · rw [hR, hDc]; conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul w0, ENNReal.ofReal_pow e0, ENNReal.ofReal_pow e0, ENNReal.ofReal_pow w0,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 144), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
  have bP : ∀ a, lsA_N (mom_ga (sh_Γ E m)) 162 (P' a) ≤ ENNReal.ofReal (144 * η) := fun a => by
    have h1 : ∀ ζ, P' a ζ ≤ ∑ κ ∈ lsA_J, (1:ℝ≥0∞) ^ κ.1 * 1 ^ κ.2 * (lsA_TA E m V p χ a ζ ^ κ.1 * lsA_Tv E m V p χ a ζ ^ κ.2) := fun ζ => by
      refine (lsA_P_T p ((lsA_slice (lsA_jA H.pr a)).1 ζ) ((lsA_slice (lsA_jv H.pr a)).1 ζ) χ).trans (le_of_eq (sum_congr rfl fun κ _ => ?_))
      rw [one_pow, one_pow, one_mul, one_mul]; rfl
    refine (lsA_N_mono (by norm_num) h1).trans ?_
    refine (lsA_NJ (η := ENNReal.ofReal η) (by norm_num) le_rfl (lsA_TA_m H.pr a) (lsA_Tv_m H.pr a) ENNReal.one_ne_top ENNReal.one_ne_top ?_ ?_ ?_).trans (le_of_eq ?_)
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal η1
    · rw [one_mul]; exact (hA a).trans (ENNReal.ofReal_le_ofReal eη)
    · rw [one_mul]; exact ((lsA_N_mono (by norm_num) fun ζ => lsA_Tv_le H.pr a ζ).trans (hv a)).trans (ENNReal.ofReal_le_ofReal wη)
    · rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hη : 0 ≤ 144 * η := by positivity
  have hfin := lsA_poly (S := sh_Γ E m) H.pr.psd (st_G E.L E.N (E.J + m)) (fun a => (ln_deg80 _ a).choose) lsA_nbG lsA_nbG_c (lsA_Yf E m) (fun a b hab hn => lsA_Y_far H.pr hab hn) Y
    (X := fun a ζ => P' a ζ + δ' a ζ) (δ := δ') (k := fun U ζ => lsA_k E m C a₀ s δ g G lam D₀ g' χ U ζ) (fun a => (mP a).add (mδ a)) mδ (fun U => lsA_k_m D₀ g' χ U)
    (fun a ζ ζ' h => by simp only [dP a ζ ζ' h, dδ a ζ ζ' h]) dδ (κ := ENNReal.ofReal κ) (θ := ENNReal.ofReal (lsA_x0 / 2))
    (fun a _ => (lsA_N_add (by norm_num) (mP a) (mδ a)).trans ((add_le_add (bP a) (bδ 162 (by norm_num) le_rfl a)).trans (by rw [← ENNReal.ofReal_add hη R0]; exact ENNReal.ofReal_le_ofReal n1)))
    (fun a _ => (bδ 81 (by norm_num) (by norm_num) a).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun a _ => (bδ 81 (by norm_num) (by norm_num) a).trans (by rw [← ENNReal.ofReal_mul κ0]; exact ENNReal.ofReal_le_ofReal n2))
    (fun U _ _ => (lsA_k_mom H T.hD g0 (by linarith) hM hξ A0 ha T.D0 hθ U).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal n3) _))
  refine hfin.trans (le_of_eq ?_)
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring
end Rg
