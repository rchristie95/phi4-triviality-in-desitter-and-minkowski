import FixedCoupling.RgStD3
/-!
# Package 4, part 9: 4b, 4a
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {L N : ℕ} [NeZero L]
theorem stD_nV_gN {i : ℕ} {h : ℝ} (hh : 0 ≤ h) (γ : ℂ) : st_nV i h (st_gN γ : st_Pot L N) ≤ (h * (L:ℝ) ^ i) ^ 2 * ‖γ‖ := by
  have hL : (0:ℝ) < (L:ℝ) ^ i := by have : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
                                    positivity
  have e4 : (L:ℝ) ^ (4 * i) = ((L:ℝ) ^ i) ^ 4 := by rw [← pow_mul]; ring_nf
  refine stD_nV_le hh (by positivity) fun x S => ?_
  cases S with
  | dd p => simp only [st_gN]; split_ifs
            · refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
              simp only [st_w, st_fac, sY_deg, sY_dif, e4]; field_simp
            · simp; positivity
  | gg p => simp only [st_gN]; split_ifs
            · refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
              simp only [st_w, st_fac, sY_deg, sY_dif, e4]; field_simp
            · simp; positivity
  | one => simp [st_gN]; positivity
  | two => simp [st_gN]; positivity
  | four => simp [st_gN]; positivity
  | d1 μ => simp [st_gN]; positivity
theorem stD_nV_cst {i : ℕ} {h : ℝ} (hh : 0 ≤ h) (V : st_Pot L N) : st_nV i h (st_cst V) ≤ st_nV i h V := by
  refine stD_nV_le hh (stD_nV_nonneg _ _ _) fun x S => ?_
  simp only [st_cst]; split_ifs with hS
  · rw [hS]; exact stD_coef i hh V x one
  · simp; exact stD_nV_nonneg _ _ _
theorem stD_nV_drop {i : ℕ} {h : ℝ} (hh : 0 ≤ h) (V : st_Pot L N) : st_nV i h (st_drop V) ≤ st_nV i h V := by
  refine stD_nV_le hh (stD_nV_nonneg _ _ _) fun x S => ?_
  simp only [st_drop]; split_ifs with hS
  · simp; exact stD_nV_nonneg _ _ _
  · exact stD_coef i hh V x S
/-- The coefficients of two first derivatives. -/
theorem stD_coef_gg {i : ℕ} {l l₀ : ℝ} (h1 : 1 ≤ l₀) (hl : l * (L : ℝ) ^ i = l₀) (hl0 : 0 < l) (V : st_Pot L N) (x p) :
    ‖V x (gg p)‖ ≤ st_nV i l V := by
  have h := stD_coef i hl0.le V x (gg p)
  have hL : (0:ℝ) < (L:ℝ) ^ i := by have : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
                                    positivity
  have e4 : (L:ℝ) ^ (4 * i) = ((L:ℝ) ^ i) ^ 4 := by rw [← pow_mul]; ring_nf
  have e : st_w L i l (gg p) = l₀ ^ 2 := by simp only [st_w, st_fac, sY_deg, sY_dif, e4]; rw [← hl]; field_simp
  rw [e] at h
  have : 1 ≤ l₀ ^ 2 := one_le_pow₀ h1
  have := norm_nonneg (V x (gg p))
  nlinarith
end

section
variable {E : st_Env}
theorem stD_ra_false (hE : E.Ok) : E.ra false = 1 := by
  unfold st_Env.ra; rw [div_self (stD_l0 hE).2.1.ne', one_pow]
/-- Good at both scales, from the quartic coefficient and the norm. -/
theorem stD_good4 (hE : E.Ok) {V₀ W : E.Pot} (h0 : st_DB E.j E.g E.B E.Cp V₀) (d : ∀ x, ‖4 * W x four - 4 * V₀ x four‖ ≤ E.g / 100) :
    (∀ x, E.g / 8 ≤ (4 * W x four).re) ∧ (∀ x, ‖4 * W x four‖ ≤ 6 / 5 * (4 * W x four).re) ∧ (∀ x, ‖4 * W x four‖ ≤ 5 * E.g) := by
  have hg := hE.g0
  have hre : ∀ x, ((4 * V₀ x four).re : ℂ) = 4 * V₀ x four := fun x => by
    apply Complex.ext <;> simp [h0.real x four]
  have a1 : ∀ x, |(4 * W x four).re - (4 * V₀ x four).re| ≤ E.g / 100 := fun x => by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (d x)
  have a2 : ∀ x, ‖4 * W x four‖ ≤ (4 * V₀ x four).re + E.g / 100 := fun x => by
    have h1 := norm_add_le (4 * W x four - 4 * V₀ x four) (4 * V₀ x four)
    rw [sub_add_cancel] at h1
    have h2 : ‖4 * V₀ x four‖ = (4 * V₀ x four).re := by
      rw [← hre x, Complex.norm_real, Real.norm_of_nonneg (by linarith [h0.g_lo x])]; simp
    linarith [d x]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := abs_le.1 (a1 x); linarith [h0.g_lo x, this.1]
  · have := abs_le.1 (a1 x); linarith [h0.g_lo x, this.1, a2 x]
  · linarith [h0.g_hi x, a2 x]

/-- The four statements from other packages, with one constant. -/
structure stD_H (E : st_Env) (C : ℝ) : Prop where
  nvp : ∀ V : E.Pot, E.nvp false V ≤ C * E.nv false V
  PP : ∀ A A' : E.Pot, E.nv false (st_PPb E.w E.Γ A A') ≤ C * E.nv false A * E.nv false A'
  EV : ∀ A : E.Pot, E.nv false (st_EV E.Γ A) ≤ (1 + C) * E.nv false A
  ev4 : ∀ (V : E.Pot) x S, S ≠ one → S ≠ two → st_EV E.Γ V x S = V x S
  Q : ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ K : E.Act, st_Adm K →
    ∀ M : ℝ, 0 ≤ M → st_nK E.q 1 E.g K ≤ ENNReal.ofReal M → E.nv false (st_Q E.w V K) ≤ C * M ∧
    (∀ V' : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V' →
      E.nv false (st_Q E.w V K - st_Q E.w V' K) ≤ C * M * E.nv false (V - V')) ∧
    ∀ (a : ℂ) (K' : E.Act), st_Adm K' → st_Q E.w V (a • K + K') = a • st_Q E.w V K + st_Q E.w V K'
  e : E.e ≤ 1 / 400
theorem stD_H_lvl (h1f : Spec1f) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) (h3g : Spec3g) : st_lvl1 stD_H := by
  have h : st_lvl1 fun E _ => E.e ≤ 1 / 400 := fun _ _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ => ⟨1, le_rfl, 1, one_pos, fun _ _ =>
    ⟨1 / 400, by norm_num, fun _ he _ _ => ⟨1, one_pos, fun E hE => by obtain ⟨-, -, -, -, -, -, a7, -⟩ := hE; rw [a7]; exact he⟩⟩⟩⟩⟩
  refine st_lvl1_imp ?_ (st_lvl1_and h2b (st_lvl1_and h2g (st_lvl1_and h3g h)))
  rintro E hE C hC ⟨⟨C₁, a1, a1', b⟩, _, _, m1, ⟨C₂, a2, a2', g⟩, _, _, m2, ⟨C₃, a3, a3', q⟩, _, _, _, he⟩
  obtain ⟨p1, p2, p3, -⟩ := h2a E hE
  have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
  have k2 : C₂ ≤ C := a2'.trans m1
  have k3 : C₃ ≤ C := a3'.trans (m2.trans m1)
  refine ⟨fun V => ((b false V).1).trans (mul_le_mul_of_nonneg_right a1' (nn V)), fun A A' => (g.1 A A').trans ?_, fun A => ?_,
    fun V x S h1 h2 => (h1f E hE E.Γ p1 p3 V x).2.2.1 S h1 h2, fun V hV K hK M hM hKM => ?_, he⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (nn A)) (nn A')
  · have h1 := g.2 false A
    rw [stD_ra_false hE, mul_one] at h1
    have h2 := stD_nV_add E.j (E.H false) (st_EV E.Γ A - A) A
    rw [sub_add_cancel] at h2
    have := mul_le_mul_of_nonneg_right k2 (nn A)
    have h3 : (1 + C) * E.nv false A = E.nv false A + C * E.nv false A := by ring
    rw [h3]; linarith
  · obtain ⟨u, v, w⟩ := q V hV K hK M hM hKM
    exact ⟨u.trans (mul_le_mul_of_nonneg_right k3 hM), fun V' hV' => (v V' hV').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k3 hM) (nn _)), w⟩

/-- The constants of 4b. -/
noncomputable def stD_a1 (l₀ : ℝ≥0) (Cp : ℝ) : ℝ := 4 * l₀ ^ 4 * |Cp| + 1
theorem stD_a1_one (l₀ : ℝ≥0) (Cp : ℝ) : 1 ≤ stD_a1 l₀ Cp := by
  unfold stD_a1; have : 0 ≤ 4 * (l₀:ℝ) ^ 4 * |Cp| := by positivity
  linarith
noncomputable def stD_a2 (l₀ : ℝ≥0) (Cp C : ℝ) : ℝ := (1 + C) * stD_a1 l₀ Cp + 1
noncomputable def stD_a3 (l₀ : ℝ≥0) (Cp c C : ℝ) : ℝ := stD_a1 l₀ Cp + stD_a2 l₀ Cp C + 4 * C * stD_a2 l₀ Cp C + 2 * l₀ ^ 2 * |c| + |c|

theorem stD_Vok (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (H : stD_H E C) (hK : 400 * C * (stD_a1 E.q.l₀ E.Cp * (1 + E.B)) ^ 2 * E.g ^ (1 / 100 : ℝ) ≤ 1)
    {V₀ A : E.Pot} (h0 : st_DB E.j E.g E.B E.Cp V₀) (hA : E.nv false (A - V₀) ≤ E.g / 200) {γ : ℂ} (hγ : ‖γ‖ ≤ E.c * E.g ^ 2) :
    E.Vok (stD_a3 E.q.l₀ E.Cp E.c C) γ A := by
  have hg := hE.g0
  have hg1 := hE.g1
  have hB := hE.B1
  have hc := hE.c1
  have hgp := stD_gp hE
  obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
  have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
  obtain ⟨x1, x2, x3, x4⟩ := stD_good_ball hE h0 (by linarith) hA
  rw [show 4 * (E.q.l₀:ℝ) ^ 4 * E.Cp + 1 = stD_a1 E.q.l₀ E.Cp by rw [stD_a1, abs_of_nonneg (by linarith [hE.Cp1])]] at x4
  have ha1 := stD_a1_one E.q.l₀ E.Cp
  set a1 := stD_a1 E.q.l₀ E.Cp with ha1'
  have ha2 : stD_a2 E.q.l₀ E.Cp C = (1 + C) * a1 + 1 := rfl
  set a2 := stD_a2 E.q.l₀ E.Cp C with ha2'
  have ha2p : 1 ≤ a2 := by rw [ha2]; nlinarith
  have ha3 : stD_a3 E.q.l₀ E.Cp E.c C = a1 + a2 + 4 * C * a2 + 2 * E.q.l₀ ^ 2 * E.c + E.c := by
    unfold stD_a3; rw [abs_of_nonneg (by linarith : 0 ≤ E.c)]
  set a3 := stD_a3 E.q.l₀ E.Cp E.c C with ha3'
  have z1 : 0 ≤ 4 * C * a2 := by positivity
  have z2 : 0 ≤ 2 * (E.q.l₀:ℝ) ^ 2 * E.c := by positivity
  have hBg : E.g ≤ (1 + E.B) * E.g := by nlinarith
  have hBg0 : 0 ≤ (1 + E.B) * E.g := by positivity
  have hBgp0 : 0 ≤ (1 + E.B) * E.gp := by positivity
  -- `P_A`
  have hPP : E.nv false (st_PP E.w E.Γ A) ≤ E.g / 400 := by
    refine (H.PP A A).trans ?_
    have e := stD_gpow (a := 400 * C * (a1 * (1 + E.B)) ^ 2) (x := 1) (y := 0) hg hg1 hK le_rfl (by norm_num)
    rw [Real.rpow_one, Real.rpow_zero] at e
    have := nn A
    calc _ ≤ C * (a1 * ((1 + E.B) * E.g)) * (a1 * ((1 + E.B) * E.g)) := by gcongr
      _ = 400 * C * (a1 * (1 + E.B)) ^ 2 * E.g * (E.g / 400) := by ring
      _ ≤ 1 * (E.g / 400) := by gcongr
      _ = _ := one_mul _
  have hU : E.nv false (E.fU A) ≤ a2 * ((1 + E.B) * E.g) := by
    refine (stD_nV_sub _ _ _ _).trans ((add_le_add (H.EV A) hPP).trans ?_)
    have : (1 + C) * E.nv false A ≤ (1 + C) * (a1 * ((1 + E.B) * E.g)) := by gcongr
    rw [ha2]; nlinarith
  have hUp : E.nvp false (E.fU A) ≤ 2 * C * a2 * ((1 + E.B) * E.gp) := by
    refine (H.nvp _).trans ?_
    calc C * E.nv false (E.fU A) ≤ C * (a2 * ((1 + E.B) * E.g)) := by gcongr
      _ ≤ C * (a2 * ((1 + E.B) * (2 * E.gp))) := by gcongr; linarith [hE.gp0]
      _ = _ := by ring
  have U4 : ∀ x, ‖4 * E.fU A x four - 4 * V₀ x four‖ ≤ E.g / 100 := fun x => by
    have e1 : 4 * E.fU A x four - 4 * V₀ x four = 4 * (A - V₀) x four - 4 * st_PP E.w E.Γ A x four := by
      simp only [st_Env.fU, Pi.sub_apply]; rw [H.ev4 A x four (by simp) (by simp)]; ring
    rw [e1]
    have b1 := stD_coef_l l1 l3 l2 (A - V₀) x
    have b2 := stD_coef_l l1 l3 l2 (st_PP E.w E.Γ A) x
    refine (norm_sub_le _ _).trans ?_
    linarith
  obtain ⟨u1, u2, u3⟩ := stD_good4 hE h0 U4
  have V4 : ∀ x, E.fV γ A x four = E.fU A x four := fun x => by simp [st_Env.fV, st_cst, st_gN]
  have hVp : E.nvp false (E.fV γ A) ≤ a3 * ((1 + E.B) * E.gp) := by
    have g2 : E.g ^ 2 ≤ 2 * ((1 + E.B) * E.gp) := by nlinarith [hE.gp0]
    have n1 : E.nvp false (st_gN γ) ≤ E.q.l₀ ^ 2 * (E.c * E.g ^ 2) := by
      refine (stD_nV_gN l4.le γ).trans ?_
      rw [l5]; gcongr
    have n2 := stD_nV_sub (E.j + 1) (E.Hp false) (E.fU A - st_cst (E.fU A)) (st_gN γ)
    have n3 := stD_nV_sub (E.j + 1) (E.Hp false) (E.fU A) (st_cst (E.fU A))
    have n4 := stD_nV_cst (i := E.j + 1) l4.le (E.fU A)
    have n5 : (E.q.l₀:ℝ) ^ 2 * (E.c * E.g ^ 2) ≤ E.q.l₀ ^ 2 * (E.c * (2 * ((1 + E.B) * E.gp))) := by gcongr
    have : E.nvp false (E.fV γ A) ≤ 2 * (2 * C * a2 * ((1 + E.B) * E.gp)) + E.q.l₀ ^ 2 * (E.c * (2 * ((1 + E.B) * E.gp))) := by
      refine n2.trans ?_
      linarith
    refine this.trans ?_
    rw [ha3]
    nlinarith
  have m1 : a1 ≤ a3 := by rw [ha3]; linarith
  have m2 : a2 ≤ a3 := by rw [ha3]; linarith
  have m3 : 2 * C * a2 ≤ a3 := by rw [ha3]; nlinarith
  refine ⟨⟨fun x => by linarith [x1 x], x2, fun x => by linarith [x3 x], x4.trans (by gcongr)⟩,
    ⟨fun x => by linarith [u1 x], u2, fun x => by linarith [u3 x], hU.trans (by gcongr)⟩,
    ⟨fun x => by linarith [u1 x, hE.gp1], u2, fun x => by linarith [u3 x, hE.gp0], hUp.trans (by gcongr)⟩,
    ⟨fun x => by rw [V4]; linarith [u1 x, hE.gp1], fun x => by rw [V4]; exact u2 x, fun x => by rw [V4]; linarith [u3 x, hE.gp0], hVp⟩, ?_⟩
  refine hγ.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [ha3]; linarith

theorem st_4b (h1f : Spec1f) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) (h3g : Spec3g) : Spec4b := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => stD_a3 l₀ Cp c (max C 1)) (fun P Nc k₀ κ L l₀ Cp c C hC => ?_) ?_
    (stD_lvl11 (fun C q L Cp c _ _ B => 400 * C * (stD_a1 q.l₀ Cp * (1 + B)) ^ 2 + 400 * C) (stD_H_lvl h1f h2a h2b h2g h3g))
  · have h1 := stD_a1_one l₀ Cp
    have h2 : (1:ℝ) ≤ max C 1 := le_max_right _ _
    unfold stD_a3 stD_a2
    have : 0 ≤ (1 + max C 1) * stD_a1 l₀ Cp := by positivity
    have : 0 ≤ 4 * max C 1 * ((1 + max C 1) * stD_a1 l₀ Cp + 1) := by positivity
    have : 0 ≤ 2 * (l₀:ℝ) ^ 2 * |c| + |c| := by positivity
    linarith
  · rintro E hE C hC ⟨H, hK⟩ l V K hIn γ hγ
    rw [max_eq_left hC]
    have hg := hE.g0
    have hg1 := hE.g1
    obtain ⟨V₀, h0, h1⟩ := hIn.V
    have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
    have s1 : 0 ≤ 400 * C * (stD_a1 E.q.l₀ E.Cp * (1 + E.B)) ^ 2 := by positivity
    have hK' : 400 * C * (stD_a1 E.q.l₀ E.Cp * (1 + E.B)) ^ 2 * E.g ^ (1 / 100 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) g0).trans hK
    have h2 : E.nv false (V - V₀) ≤ E.g / 400 := h1.trans (by nlinarith [H.e])
    refine ⟨?_, stD_Vok hE hC H hK' h0 (h2.trans (by linarith)) hγ⟩
    refine stD_Vok hE hC H hK' h0 ?_ hγ
    have hQ := (H.Q V hIn.V K hIn.adm l hIn.l0 hIn.bd).1
    have hl : C * l ≤ E.g / 400 := by
      have h3 := stD_gpow (a := 400 * C) (x := 9 / 4) (y := 1) hg hg1 hK (by linarith) (by norm_num)
      rw [Real.rpow_one] at h3
      have h4 := hIn.l1
      have h5 : E.e * E.g ^ (9 / 4 : ℝ) ≤ 1 * E.g ^ (9 / 4 : ℝ) := by gcongr; exact hE.e1
      have : C * l ≤ C * E.g ^ (9 / 4 : ℝ) := by gcongr; linarith
      linarith
    have e : st_Vh E.w V K - V₀ = (V - V₀) - st_Q E.w V K := by unfold st_Vh; abel
    rw [e]
    refine (stD_nV_sub _ _ _ _).trans ?_
    linarith
theorem stD_DB_mono {j : ℕ} {g B B' Cp : ℝ} {L N : ℕ} [NeZero L] {V : st_Pot L N} (h : B ≤ B') (hg : 0 ≤ g) (hC : 0 ≤ Cp) (H : st_DB j g B Cp V) : st_DB j g B' Cp V := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H
  exact ⟨a1, a2, a3, a4, fun x => (a5 x).trans (by gcongr), a6⟩
theorem stD_DBc_self {E : st_Env} (hE : E.Ok) {V : E.Pot} (H : st_DB E.j E.g E.B E.Cp V) : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V :=
  ⟨V, H, by have := hE.e0; have := hE.g0; rw [sub_self]; exact (stD_nV_le (stD_l0 hE).2.1.le le_rfl (fun x S => by simp)).trans (by positivity)⟩
/-- `‖V‖` for `V ∈ 𝒟_1`. -/
theorem stD_nV_bg (hE : E.Ok) {V : E.Pot} (H : st_DB E.j E.g 1 E.Cp V) : E.nv false V ≤ 2 * stD_a1 E.q.l₀ E.Cp * E.g := by
  have hE' : ({ E with B := 1 } : st_Env).Ok := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ := hE
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, le_rfl, b16, b17, b18, b19⟩
  have hg := hE.g0
  have h1 := (stD_good_ball (E := { E with B := 1 }) hE' (V := V) (V₀ := V) H (r := E.g / 100) le_rfl
    (by rw [sub_self]; exact (stD_nV_le (stD_l0 hE).2.1.le le_rfl (fun x S => by simp)).trans (by positivity))).2.2.2
  refine h1.trans (le_of_eq ?_)
  show (4 * (E.q.l₀:ℝ) ^ 4 * E.Cp + 1) * ((1 + 1) * E.g) = _
  rw [stD_a1, abs_of_nonneg (by linarith [hE.Cp1])]; ring

theorem st_4a (h1f : Spec1f) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) (h3g : Spec3g) : Spec4a := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => 1 + max C 1 * (2 * stD_a1 l₀ Cp + 1) ^ 2) (fun P Nc k₀ κ L l₀ Cp c C hC => ?_) ?_
    (stD_lvl11 (fun C q L Cp c _ r B => 8 * C * r) (stD_H_lvl h1f h2a h2b h2g h3g))
  · have : 0 ≤ max C 1 * (2 * stD_a1 l₀ Cp + 1) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  · rintro E hE C hC ⟨H, hK⟩ γ Vb Kb bg
    rw [max_eq_left hC]
    have hg := hE.g0
    have hg1 := hE.g1
    have hr := hE.r0
    obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
    have ha1 := stD_a1_one E.q.l₀ E.Cp
    set a1 := stD_a1 E.q.l₀ E.Cp
    have hV := stD_DBc_self hE (stD_DB_mono hE.B1 hg.le (by linarith [hE.Cp1]) bg.dom)
    have hQ := (H.Q Vb hV _ (st_K0_adm bg.adm) (8 * E.r * E.g ^ 3) (by positivity) ((st_nK_K0 _ _ _ _).trans bg.small)).1
    have hQ' : E.nv false (st_Q E.w Vb (st_K0 Kb)) ≤ E.g ^ 2 := by
      have e := stD_gpow (a := 8 * C * E.r) (x := 1) (y := 0) hg hg1 hK le_rfl (by norm_num)
      rw [Real.rpow_one, Real.rpow_zero] at e
      calc _ ≤ C * (8 * E.r * E.g ^ 3) := hQ
        _ = 8 * C * E.r * E.g * E.g ^ 2 := by ring
        _ ≤ 1 * E.g ^ 2 := by gcongr
        _ = _ := one_mul _
    have hA : E.nv false (st_Vh E.w Vb (st_K0 Kb)) ≤ (2 * a1 + 1) * E.g := by
      have := stD_nV_sub E.j (E.H false) Vb (st_Q E.w Vb (st_K0 Kb))
      have h2 := stD_nV_bg hE bg.dom
      unfold st_Vh; nlinarith
    have hA0 : 0 ≤ E.nv false (st_Vh E.w Vb (st_K0 Kb)) := stD_nV_nonneg _ _ _
    have hP : E.nv false (st_PP E.w E.Γ (st_Vh E.w Vb (st_K0 Kb))) ≤ C * (2 * a1 + 1) ^ 2 * E.g ^ 2 := by
      refine (H.PP _ _).trans ?_
      calc _ ≤ C * ((2 * a1 + 1) * E.g) * ((2 * a1 + 1) * E.g) := by gcongr
        _ = _ := by ring
    have e : γ = -(st_Q E.w Vb (st_K0 Kb) 0 (gg ⟨(0, 0), le_rfl⟩)) - st_PP E.w E.Γ (st_Vh E.w Vb (st_K0 Kb)) 0 (gg ⟨(0, 0), le_rfl⟩) := by
      rw [bg.gam]; simp only [st_U, Pi.sub_apply]
      rw [H.ev4 _ _ _ (by simp) (by simp)]; simp only [st_Vh, Pi.sub_apply, bg.no_gv]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have b1 := stD_coef_gg l1 l3 l2 (st_Q E.w Vb (st_K0 Kb)) 0 ⟨(0, 0), le_rfl⟩
    have b2 := stD_coef_gg l1 l3 l2 (st_PP E.w E.Γ (st_Vh E.w Vb (st_K0 Kb))) 0 ⟨(0, 0), le_rfl⟩
    calc _ ≤ E.g ^ 2 + C * (2 * a1 + 1) ^ 2 * E.g ^ 2 := add_le_add (b1.trans hQ') (b2.trans hP)
      _ = _ := by ring
end
end Rg
