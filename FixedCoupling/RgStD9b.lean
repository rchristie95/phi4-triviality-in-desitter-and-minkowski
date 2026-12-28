import FixedCoupling.RgStD9
/-!
# Package 4, part 10: `SpecT_bdV`, `SpecT_dfV`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {L N j : ℕ} [NeZero L]
theorem stD_Adm_comb {K K' : st_Act L N j} (a : ℂ) (h : st_Adm K) (h' : st_Adm K') : st_Adm (a • K + K') :=
  ⟨fun X hX => by show ContDiff ℝ ∞ (fun φ => a * K X φ + K' X φ); exact (contDiff_const.mul (h.smooth X hX)).add (h'.smooth X hX),
    fun X hX φ => by show a * K X (-φ) + K' X (-φ) = a * K X φ + K' X φ; rw [h.even X hX, h'.even X hX],
    fun X hX φ ψ hh => by
      show a * K X φ + K' X φ = a * K X ψ + K' X ψ
      rw [h.dep X hX φ ψ hh, h'.dep X hX φ ψ hh]⟩
private theorem stD_iSup_sub {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') (p : Seminorm ℝ (st_Fld L N)) (r : Finset (st_Blk L N j) → st_Fld L N → ℝ≥0∞) :
    (⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T p ((K - K') X) φ / r X φ) ≤
      (⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T p (K X) φ / r X φ) + ⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T p (K' X) φ / r X φ := by
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun φ => ?_
  have e : norm_T p ((K - K') X) φ ≤ norm_T p (K X) φ + norm_T p (K' X) φ := by
    have h1 := norm_T_add_le p (h.smooth X hX) (h'.smooth X hX).neg φ
    have h2 : norm_T p (-K' X) φ = norm_T p (K' X) φ := norm_T_neg p _ φ
    rw [← h2]
    exact h1
  refine (ENNReal.div_le_div_right e _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add (le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le φ le_rfl))) (le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le φ le_rfl)))
theorem stD_nK_sub {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') (q : st_Prm) (a g : ℝ) :
    st_nK q a g (K - K') ≤ st_nK q a g K + st_nK q a g K' := by
  have h1 := stD_iSup_sub h h' (st_Ph q N j (mom_l q.l₀ L j)) (fun X φ => ENNReal.ofReal (st_A q a X * st_RG q X φ))
  have h2 := stD_iSup_sub h h' (st_Ph q N j (st_h q.k₀ L j g)) (fun X φ => ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ))
  unfold st_nK st_nl st_nh
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans (le_of_eq ?_)
  rw [mul_add]; abel
theorem stD_K0_sub (K K' : st_Act L N j) : st_K0 K - st_K0 K' = st_K0 (K - K') := by unfold st_K0; split_ifs <;> simp
end

section
variable {E : st_Env}
theorem stD_nV_DB (hE : E.Ok) {V : E.Pot} (H : st_DB E.j E.g E.B E.Cp V) : E.nv false V ≤ stD_a1 E.q.l₀ E.Cp * ((1 + E.B) * E.g) := by
  have hg := hE.g0
  have h1 := (stD_good_ball hE (V := V) (V₀ := V) H (r := E.g / 100) le_rfl
    (by rw [sub_self]; exact (stD_nV_le (stD_l0 hE).2.1.le le_rfl (fun x S => by simp)).trans (by positivity))).2.2.2
  refine h1.trans (le_of_eq ?_)
  rw [stD_a1, abs_of_nonneg (by linarith [hE.Cp1])]
/-- `‖V - Q‖`. -/
theorem stD_nV_Vh (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (H : stD_H E C) (hK : 8 * C * E.r * (1 + E.B) ^ 3 * E.g ^ (1 / 100 : ℝ) ≤ 1)
    {V : E.Pot} (hV : st_DB E.j E.g E.B E.Cp V) {K : E.Act} (hKa : st_Adm K) (hKn : st_nK E.q 1 E.g K ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3)) :
    E.nv false (st_Vh E.w V K) ≤ (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B) * E.g ∧ C * (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) ≤ E.g := by
  have hg := hE.g0
  have hg1 := hE.g1
  have hr := hE.r0
  have hB := hE.B1
  have s := (H.Q V (stD_DBc_self hE hV) K hKa _ (by positivity) hKn).1
  have e := stD_gpow (a := 8 * C * E.r * (1 + E.B) ^ 3) (x := 1) (y := 0) hg hg1 hK le_rfl (by norm_num)
  rw [Real.rpow_one, Real.rpow_zero] at e
  have e2 : C * (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) ≤ E.g := by
    calc _ = 8 * C * E.r * (1 + E.B) ^ 3 * E.g * E.g ^ 2 := by ring
      _ ≤ 1 * E.g ^ 2 := by gcongr
      _ ≤ E.g := by nlinarith
  refine ⟨?_, e2⟩
  have h1 := stD_nV_sub E.j (E.H false) V (st_Q E.w V K)
  have h2 := stD_nV_DB hE hV
  have h3 : E.g ≤ (1 + E.B) * E.g := by nlinarith
  unfold st_Vh; nlinarith

theorem st_T_bdV (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) (h3g : Spec3g) : SpecT_bdV := by
  refine st_lvl12 (st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => 1 + (1 + max C 1) * max C 1 + max C 1 * (stD_a1 l₀ Cp + 1) ^ 2 + l₀ ^ 2 * max C 1)
    (fun P Nc k₀ κ L l₀ Cp c C hC => ?_) ?_
    (stD_lvl11 (fun C q L Cp c _ r B => 8 * C * r * (1 + B) ^ 3) (st_lvl1_and (stD_H_lvl h1f h2a h2b h2g h3g) (st_4a h1f h2a h2b h2g h3g))))
  · have : 0 ≤ (1 + max C 1) * max C 1 + max C 1 * (stD_a1 l₀ Cp + 1) ^ 2 + (l₀:ℝ) ^ 2 * max C 1 := by positivity
    linarith
  · rintro E hE C hC ⟨⟨⟨C₁, c1, c1', H⟩, C₂, c2, c2', G⟩, hK⟩ γ Vb Kb V K D
    rw [max_eq_left hC]
    have hg := hE.g0
    have hg1 := hE.g1
    have hr := hE.r0
    have hB := hE.B1
    obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
    have ha1 := stD_a1_one E.q.l₀ E.Cp
    have hKfin : st_nK E.q 1 E.g K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.bd
    set M := (st_nK E.q 1 E.g K).toReal with hM
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hKM : st_nK E.q 1 E.g (st_K0 K) ≤ ENNReal.ofReal M := (st_nK_K0 _ _ _ _).trans (ENNReal.ofReal_toReal hKfin).ge
    have hKa := st_K0_adm D.adm
    have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
    have hK' : 8 * C₁ * E.r * (1 + E.B) ^ 3 * E.g ^ (1 / 100 : ℝ) ≤ 1 := le_trans (by gcongr) hK
    obtain ⟨hVh, -⟩ := stD_nV_Vh hE c1 H hK' D.V hKa (((st_nK_K0 _ _ _ _).trans D.bd).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ E.r * (1 + E.B) ^ 3 * E.g ^ 3 := by positivity
      linarith)))
    set a1 := stD_a1 E.q.l₀ E.Cp
    have hQ := (H.Q V (stD_DBc_self hE D.V) _ hKa M hM0 hKM).1
    obtain ⟨p1, p2, -⟩ := h2a E hE
    have lin : st_EV E.Γ (st_Vh E.w V (st_K0 K)) = st_EV E.Γ V - st_EV E.Γ (st_Q E.w V (st_K0 K)) := by
      have := (h1g E hE E.w E.Γ p2 p1 (-1) (st_Q E.w V (st_K0 K)) V 0).2.2.2.2
      have e : st_Vh E.w V (st_K0 K) = (-1 : ℂ) • st_Q E.w V (st_K0 K) + V := by unfold st_Vh; module
      rw [e, this]; module
    have e : st_drop (st_oV E.w E.Γ γ V K - st_EV E.Γ V) =
        st_drop (-(st_EV E.Γ (st_Q E.w V (st_K0 K)) + st_PP E.w E.Γ (st_Vh E.w V (st_K0 K)) + st_gN γ)) := by
      funext x S
      simp only [st_drop]; split_ifs with hS
      · rfl
      · simp only [st_oV, st_Vp, st_U, lin, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, st_cst, hS, ite_false]; ring
    rw [e]
    refine (stD_nV_drop l2.le _).trans ?_
    rw [stD_nV_neg]
    refine (stD_nV_add _ _ _ _).trans ((add_le_add (stD_nV_add _ _ _ _) (stD_nV_gN l2.le γ)).trans ?_)
    rw [l3]
    have b1 : E.nv false (st_EV E.Γ (st_Q E.w V (st_K0 K))) ≤ (1 + C) * C * M := by
      refine (H.EV _).trans ?_
      calc _ ≤ (1 + C) * (C₁ * M) := mul_le_mul (by linarith) hQ (stD_nV_nonneg _ _ _) (by positivity)
        _ ≤ (1 + C) * (C * M) := by gcongr
        _ = _ := by ring
    have n0 : 0 ≤ E.nv false (st_Vh E.w V (st_K0 K)) := stD_nV_nonneg _ _ _
    have b2 : E.nv false (st_PP E.w E.Γ (st_Vh E.w V (st_K0 K))) ≤ C * (a1 + 1) ^ 2 * ((1 + E.B) ^ 2 * E.g ^ 2) := by
      refine (H.PP _ _).trans ?_
      calc _ ≤ C * ((a1 + 1) * (1 + E.B) * E.g) * ((a1 + 1) * (1 + E.B) * E.g) := by gcongr
        _ = _ := by ring
    have b3 : (E.q.l₀:ℝ) ^ 2 * ‖γ‖ ≤ E.q.l₀ ^ 2 * C * ((1 + E.B) ^ 2 * E.g ^ 2) := by
      have h1 : ‖γ‖ ≤ C * E.g ^ 2 := (G γ Vb Kb D.bg).trans (by gcongr)
      have h2 : E.g ^ 2 ≤ (1 + E.B) ^ 2 * E.g ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
      calc _ ≤ (E.q.l₀:ℝ) ^ 2 * (C * E.g ^ 2) := by gcongr
        _ ≤ (E.q.l₀:ℝ) ^ 2 * (C * ((1 + E.B) ^ 2 * E.g ^ 2)) := by gcongr
        _ = _ := by ring
    set Y := (1 + E.B) ^ 2 * E.g ^ 2 with hY
    have hY0 : 0 ≤ Y := by positivity
    have x1 : 0 ≤ (1 + C) * C * Y := by positivity
    have x2 : 0 ≤ C * (a1 + 1) ^ 2 * M := by positivity
    have x3 : 0 ≤ (E.q.l₀:ℝ) ^ 2 * C * M := by positivity
    calc _ ≤ (1 + C) * C * M + C * (a1 + 1) ^ 2 * Y + E.q.l₀ ^ 2 * C * Y := add_le_add (add_le_add b1 b2) b3
      _ ≤ _ := by nlinarith

theorem st_T_dfV (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) (h3g : Spec3g) : SpecT_dfV := by
  refine st_lvl3_mono (fun q L Cp c e r B C => 1 + (1 + max C 1) + 4 * max C 1 * (stD_a1 q.l₀ Cp + 1) * |1 + B| + (1 + max C 1) * max C 1 + 2 * max C 1 ^ 2)
    (fun q L Cp c e r B C hC => ?_) ?_
    (st_lvl23 (st_lvl12 (stD_lvl11 (fun C q L Cp c _ r B => 8 * |C| * |r| * |1 + B| ^ 3 + (stD_a1 q.l₀ Cp + 1) * |1 + B|) (stD_H_lvl h1f h2a h2b h2g h3g))))
  · have := stD_a1_one q.l₀ Cp
    have : 0 ≤ (1 + max C 1) + 4 * max C 1 * (stD_a1 q.l₀ Cp + 1) * |1 + B| + (1 + max C 1) * max C 1 + 2 * max C 1 ^ 2 := by positivity
    linarith
  · rintro E hE C hC ⟨H, hK⟩ γ Vb Kb V K D
    rw [max_eq_left hC]
    have hg := hE.g0
    have hg1 := hE.g1
    have hr := hE.r0
    have hB := hE.B1
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + E.B)] at hK ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ C), abs_of_nonneg hr.le] at hK
    obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
    have ha1 := stD_a1_one E.q.l₀ E.Cp
    have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
    have hK' : 8 * C * E.r * (1 + E.B) ^ 3 * E.g ^ (1 / 100 : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by
      have : 0 ≤ (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B) := by positivity
      linarith) g0) hK
    set a1 := stD_a1 E.q.l₀ E.Cp
    have hV := D.V
    have hVb := stD_DB_mono hB hg.le (by linarith [hE.Cp1] : 0 ≤ E.Cp) D.bg.dom
    have ka := st_K0_adm D.adm
    have kba := st_K0_adm D.bg.adm
    have hB3 : 1 ≤ (1 + E.B) ^ 3 := one_le_pow₀ (by linarith)
    have kn : st_nK E.q 1 E.g (st_K0 K) ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) :=
      ((st_nK_K0 _ _ _ _).trans D.bd).trans (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ E.r * (1 + E.B) ^ 3 * E.g ^ 3 := by positivity
        linarith))
    have kbn : st_nK E.q 1 E.g (st_K0 Kb) ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) :=
      ((st_nK_K0 _ _ _ _).trans D.bg.small).trans (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ 8 * E.r * E.g ^ 3 := by positivity
        nlinarith))
    obtain ⟨n1, hCM⟩ := stD_nV_Vh hE hC H hK' hV ka kn
    obtain ⟨n2, -⟩ := stD_nV_Vh hE hC H hK' hVb kba kbn
    have hfin : st_nK E.q 1 E.g (K - Kb) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.bd,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.bg.small⟩) (stD_nK_sub D.adm D.bg.adm _ _ _)
    set n := (st_nK E.q 1 E.g (K - Kb)).toReal with hn
    have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
    have hd0 : 0 ≤ E.nv false (V - Vb) := stD_nV_nonneg _ _ _
    set d := E.nv false (V - Vb) with hd
    -- `Q`
    set Q := st_Q E.w V (st_K0 K) with hQ
    set Qb := st_Q E.w Vb (st_K0 Kb) with hQb
    have q1 := (H.Q V (stD_DBc_self hE hV) _ ka _ (by positivity) kn).2.1 Vb (stD_DBc_self hE hVb)
    have aK : (-1 : ℂ) • st_K0 Kb + st_K0 K = st_K0 (K - Kb) := by rw [← stD_K0_sub]; module
    have q2 := (H.Q Vb (stD_DBc_self hE hVb) (st_K0 (K - Kb)) (aK ▸ stD_Adm_comb (-1) kba ka) n hn0
      ((st_nK_K0 _ _ _ _).trans (ENNReal.ofReal_toReal hfin).ge)).1
    have q3 := (H.Q Vb (stD_DBc_self hE hVb) _ kba _ (by positivity) kbn).2.2 (-1) _ ka
    rw [aK] at q3
    have hQd : E.nv false (Q - Qb) ≤ E.g * d + C * n := by
      have e : Q - Qb = (Q - st_Q E.w Vb (st_K0 K)) + st_Q E.w Vb (st_K0 (K - Kb)) := by rw [q3]; module
      rw [e]
      refine (stD_nV_add _ _ _ _).trans (add_le_add (q1.trans ?_) q2)
      exact mul_le_mul_of_nonneg_right hCM hd0
    -- linearity
    obtain ⟨p1, p2, -⟩ := h2a E hE
    set A := st_Vh E.w V (st_K0 K) with hA
    set Ab := st_Vh E.w Vb (st_K0 Kb) with hAb
    have hDd : E.nv false (A - Ab) ≤ 2 * d + C * n := by
      have e : A - Ab = (V - Vb) - (Q - Qb) := by simp only [hA, hAb, st_Vh]; abel
      rw [e]
      have := stD_nV_sub E.j (E.H false) (V - Vb) (Q - Qb)
      nlinarith
    have lin : st_EV E.Γ A - st_EV E.Γ Ab - st_EV E.Γ (V - Vb) = -st_EV E.Γ (Q - Qb) := by
      have L := fun (a : ℂ) (A B : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B 0).2.2.2.2
      have e1 := L (-1) Ab A
      have e2 := L (-1) (Q - Qb) (V - Vb)
      have e3 : (-1 : ℂ) • Ab + A = (-1 : ℂ) • (Q - Qb) + (V - Vb) := by simp only [hA, hAb, st_Vh]; module
      rw [e3, e2] at e1
      rw [neg_one_smul, neg_one_smul] at e1
      rw [← sub_eq_zero] at e1 ⊢
      rw [← neg_eq_zero, ← e1]; abel
    have linP : st_PP E.w E.Γ A - st_PP E.w E.Γ Ab = st_PPb E.w E.Γ (A - Ab) A + st_PPb E.w E.Γ Ab (A - Ab) := by
      have L1 := fun (a : ℂ) (A B C : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B C).2.2.1
      have L2 := fun (a : ℂ) (A B C : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B C).2.2.2.1
      have e1 := L1 (-1) Ab A A
      have e2 := L2 (-1) Ab A Ab
      rw [show (-1 : ℂ) • Ab + A = A - Ab by module] at e1 e2
      rw [e1, e2]; unfold st_PP; module
    have e : st_drop (st_oV E.w E.Γ γ V K - st_oV E.w E.Γ γ Vb Kb - st_EV E.Γ (V - Vb)) =
        st_drop (-(st_EV E.Γ (Q - Qb) + (st_PPb E.w E.Γ (A - Ab) A + st_PPb E.w E.Γ Ab (A - Ab)))) := by
      funext x S
      simp only [st_drop]; split_ifs with hS
      · rfl
      · have e1 := congrFun (congrFun lin x) S
        have e2 := congrFun (congrFun linP x) S
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at e1 e2
        simp only [st_oV, st_Vp, st_U, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, st_cst, hS, ite_false, ← hA, ← hAb]
        linear_combination e1 - e2
    rw [e]
    refine (stD_nV_drop l2.le _).trans ?_
    rw [stD_nV_neg]
    refine (stD_nV_add _ _ _ _).trans ((add_le_add (H.EV _) ((stD_nV_add _ _ _ _).trans (add_le_add (H.PP _ _) (H.PP _ _)))).trans ?_)
    set b := (a1 + 1) * (1 + E.B) with hb
    have hb0 : 0 ≤ b := by positivity
    have bg : b * E.g ≤ 1 := by
      have := stD_gpow (a := b) (x := 1) (y := 0) hg hg1 hK (by
        have : 0 ≤ 8 * C * E.r * (1 + E.B) ^ 3 := by positivity
        linarith) (by norm_num)
      rwa [Real.rpow_one, Real.rpow_zero] at this
    have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
    have := nn A
    have := nn Ab
    have := nn (A - Ab)
    calc _ ≤ (1 + C) * (E.g * d + C * n) + (C * (2 * d + C * n) * (b * E.g) + C * (b * E.g) * (2 * d + C * n)) := by gcongr
      _ = (1 + C) * (E.g * d) + 4 * C * b * (E.g * d) + (1 + C) * C * n + 2 * C ^ 2 * n * (b * E.g) := by ring
      _ ≤ (1 + C) * (E.g * d) + 4 * C * b * (E.g * d) + (1 + C) * C * n + 2 * C ^ 2 * n * 1 := by gcongr
      _ ≤ (1 + (1 + C) + 4 * C * b + (1 + C) * C + 2 * C ^ 2) * (E.g * d + n) := by
        have hgd : 0 ≤ E.g * d := by positivity
        have y1 : 0 ≤ 4 * C * b * n := by positivity
        have y2 : 0 ≤ ((1 + C) * C + 2 * C ^ 2) * (E.g * d) := by positivity
        have y3 : 0 ≤ (1 + (1 + C)) * n := by positivity
        nlinarith
      _ ≤ (1 + (1 + C) + 4 * C * b + (1 + C) * C + 2 * C ^ 2) * (E.g * d + d ^ 2 + n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg d]
      _ = _ := by rw [hb]; ring
end
end Rg
