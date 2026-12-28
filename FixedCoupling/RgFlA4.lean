import FixedCoupling.RgFlA3
/-!
# Package STEPOK, part 4: `fl_QuadV` for all data of a step (level 3)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx

/-- The clause `fl_QuadV` as a specification. -/
def flA_SpecQuadV : Prop := st_lvl3 (st_all fun E C γ Vb Kb V K => fl_QuadV E.q E.g C E.w E.Γ γ Vb Kb V K)

/-- The constant: `C` from the packages 2 and 3, `d = C + 96 C r (1+B)³ / e²`. -/
noncomputable def flA_c (e r B C : ℝ) : ℝ := (1 + 3 * C) * (C + 96 * C * r * (1 + B) ^ 3 / e ^ 2) + 8 * C + 2 * C ^ 3

set_option maxHeartbeats 1000000 in
theorem flA_quadV (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2g : Spec2g) (h3g : Spec3g) : flA_SpecQuadV := by
  refine st_lvl3_mono (fun q L Cp c e r B C => 1 + |flA_c e r B C|) (fun q L Cp c e r B C hC => by have := abs_nonneg (flA_c e r B C); linarith) ?_
    (st_lvl23 (st_lvl12 (stD_lvl11 (fun C q L Cp c _ r B => 8 * |C| * |r| * |1 + B| ^ 3 + (stD_a1 q.l₀ Cp + 1) * |1 + B|) (stD_H_lvl h1f h2a h2b h2g h3g))))
  rintro E hE C hC ⟨H, hK⟩ γ Vb Kb V K D
  have hg := hE.g0
  have hg1 := hE.g1
  have hr := hE.r0
  have hB := hE.B1
  have he := hE.e0
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + E.B), abs_of_nonneg (by linarith : 0 ≤ C), abs_of_nonneg hr.le] at hK
  obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
  have ha1 := stD_a1_one E.q.l₀ E.Cp
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  have hK' : 8 * C * E.r * (1 + E.B) ^ 3 * E.g ^ (1 / 100 : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by
    have : 0 ≤ (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B) := by positivity
    linarith) g0) hK
  have hV := D.V
  have hVb := stD_DB_mono hB hg.le (by linarith [hE.Cp1] : 0 ≤ E.Cp) D.bg.dom
  have kba := st_K0_adm D.bg.adm
  have hB3 : 1 ≤ (1 + E.B) ^ 3 := one_le_pow₀ (by linarith)
  have kbn : st_nK E.q 1 E.g (st_K0 Kb) ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) :=
    ((st_nK_K0 _ _ _ _).trans D.bg.small).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ 8 * E.r * E.g ^ 3 := by positivity
      nlinarith))
  obtain ⟨n2, hCM⟩ := stD_nV_Vh hE hC H hK' hVb kba kbn
  have hfin : st_nK E.q 1 E.g (K - Kb) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.bd,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top D.bg.small⟩) (stD_nK_sub D.adm D.bg.adm _ _ _)
  have ak : st_Adm (st_K0 (K - Kb)) := by
    have := stD_Adm_comb (-1) D.bg.adm D.adm
    rw [show (-1 : ℂ) • Kb + K = K - Kb by module] at this
    exact st_K0_adm this
  have eK : st_K0 K = (1 : ℂ) • st_K0 (K - Kb) + st_K0 Kb := by rw [← stD_K0_sub]; module
  show E.nv false _ ≤ (1 + |flA_c E.e E.r E.B C|) * (E.nv false (V - Vb) ^ 2 + E.nv false (V - Vb) * (st_nK E.q 1 E.g (K - Kb)).toReal +
    (st_nK E.q 1 E.g (K - Kb)).toReal ^ 2)
  set n := (st_nK E.q 1 E.g (K - Kb)).toReal with hn
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hkn : st_nK E.q 1 E.g (st_K0 (K - Kb)) ≤ ENNReal.ofReal n := (st_nK_K0 _ _ _ _).trans (ENNReal.ofReal_toReal hfin).ge
  obtain ⟨q1, q1', qlin⟩ := H.Q Vb (stD_DBc_self hE hVb) _ ak n hn0 hkn
  obtain ⟨-, r1', rlin⟩ := H.Q V (stD_DBc_self hE hV) _ ak n hn0 hkn
  have q2 := r1' Vb (stD_DBc_self hE hVb)
  have q3 := flA_Qquad h1g h2a h2e hE hC H hV hVb kba (by positivity) kbn
  have q4 := (H.Q V (stD_DBc_self hE hV) _ kba _ (by positivity) kbn).2.1 Vb (stD_DBc_self hE hVb)
  have hd0 : 0 ≤ E.nv false (V - Vb) := stD_nV_nonneg _ _ _
  have hid := flA_id h1g h2a h2e hE (V₀ := Vb) (v := V - Vb) (K₀ := Kb) (k := K - Kb) D.bg.adm γ (fun t => qlin t _ kba) (st_Vh E.w V (st_K0 K))
  simp only at hid
  set d := E.nv false (V - Vb) with hd
  set A := st_Vh E.w V (st_K0 K) with hA
  set Ab := st_Vh E.w Vb (st_K0 Kb) with hAb
  set R := A - Ab - ((V - Vb - flA_dQ E Vb (V - Vb) (st_K0 Kb)) + -st_Q E.w Vb (st_K0 (K - Kb))) with hR
  -- the function in the clause
  have e : st_drop (fun x S => st_oV E.w E.Γ γ V K x S - st_oV E.w E.Γ γ Vb Kb x S -
      (st_der (m := 1) (n := 0) (fun V K => st_oV E.w E.Γ γ V K x S) Vb Kb (fun _ => V - Vb) (fun _ => 0) +
        st_der (m := 0) (n := 1) (fun V K => st_oV E.w E.Γ γ V K x S) Vb Kb (fun _ => 0) (fun _ => K - Kb))) =
      st_drop (st_EV E.Γ R - (st_PPb E.w E.Γ R Ab + st_PPb E.w E.Γ Ab R + st_PPb E.w E.Γ (A - Ab) (A - Ab))) := by
    funext x S
    simp only [st_drop]; split_ifs with hS
    · rfl
    · rw [flA_oV _ _ _ _ _ x hS]; exact hid x hS
  rw [e]
  -- the size of `R` and of `A - Ab`
  have eR : R = -((st_Q E.w V (st_K0 (K - Kb)) - st_Q E.w Vb (st_K0 (K - Kb))) +
      (st_Q E.w V (st_K0 Kb) - st_Q E.w Vb (st_K0 Kb) - flA_dQ E Vb (V - Vb) (st_K0 Kb))) := by
    have := rlin 1 _ kba
    rw [← eK] at this
    simp only [hR, hA, hAb, st_Vh, this]; module
  set κ := 96 * C * E.r * (1 + E.B) ^ 3 / E.e ^ 2 with hκ
  have κ0 : 0 ≤ κ := by positivity
  have hRn : E.nv false R ≤ (C + κ) * (d ^ 2 + d * n) := by
    rw [eR]
    refine (stD_nV_neg _ _ _).le.trans ((stD_nV_add _ _ _ _).trans ((add_le_add q2 q3).trans ?_))
    have : 12 * C * (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) / (E.e * E.g) ^ 2 * d ^ 2 = κ * E.g * d ^ 2 := by rw [hκ]; field_simp; ring
    rw [this]
    have h1 : κ * E.g * d ^ 2 ≤ κ * 1 * d ^ 2 := by gcongr
    have h2 : 0 ≤ C * d ^ 2 := by positivity
    have h3 : 0 ≤ κ * (d * n) := by positivity
    nlinarith
  have hDd : E.nv false (A - Ab) ≤ 2 * d + C * n := by
    have := rlin 1 _ kba
    rw [← eK] at this
    have e : A - Ab = (V - Vb) - ((st_Q E.w V (st_K0 Kb) - st_Q E.w Vb (st_K0 Kb)) + st_Q E.w V (st_K0 (K - Kb))) := by
      simp only [hA, hAb, st_Vh, this]; module
    rw [e]
    have h1 := (H.Q V (stD_DBc_self hE hV) _ ak n hn0 hkn).1
    have h2 : C * (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) * d ≤ 1 * d := mul_le_mul_of_nonneg_right (hCM.trans hg1) hd0
    refine (stD_nV_sub _ _ _ _).trans ?_
    have h3 := stD_nV_add E.j (E.H false) (st_Q E.w V (st_K0 Kb) - st_Q E.w Vb (st_K0 Kb)) (st_Q E.w V (st_K0 (K - Kb)))
    linarith
  have hAb1 : E.nv false Ab ≤ 1 := by
    refine n2.trans ?_
    have := stD_gpow (a := (stD_a1 E.q.l₀ E.Cp + 1) * (1 + E.B)) (x := 1) (y := 0) hg hg1 hK (by
      have : 0 ≤ 8 * C * E.r * (1 + E.B) ^ 3 := by positivity
      linarith) (by norm_num)
    rwa [Real.rpow_one, Real.rpow_zero] at this
  have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
  have z1 := nn R
  have z2 := nn Ab
  have z3 := nn (A - Ab)
  have C0 : 0 ≤ C := by linarith
  refine (stD_nV_drop l2.le _).trans ((stD_nV_sub _ _ _ _).trans ((add_le_add (H.EV R) ((stD_nV_add _ _ _ _).trans
    (add_le_add ((stD_nV_add _ _ _ _).trans (add_le_add (H.PP R Ab) (H.PP Ab R))) (H.PP _ _)))).trans ?_))
  calc _ ≤ (1 + C) * E.nv false R + (C * E.nv false R * 1 + C * 1 * E.nv false R + C * (2 * d + C * n) * (2 * d + C * n)) := by gcongr
    _ = (1 + 3 * C) * E.nv false R + C * (2 * d + C * n) ^ 2 := by ring
    _ ≤ (1 + 3 * C) * ((C + κ) * (d ^ 2 + d * n)) + C * (2 * (2 * d) ^ 2 + 2 * (C * n) ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (2 * d - C * n)]
    _ = (1 + 3 * C) * (C + κ) * (d ^ 2 + d * n) + 8 * C * d ^ 2 + 2 * C ^ 3 * n ^ 2 := by ring
    _ ≤ (1 + 3 * C) * (C + κ) * (d ^ 2 + d * n + n ^ 2) + 8 * C * (d ^ 2 + d * n + n ^ 2) + 2 * C ^ 3 * (d ^ 2 + d * n + n ^ 2) := by
        have s1 : d ^ 2 + d * n ≤ d ^ 2 + d * n + n ^ 2 := by linarith [sq_nonneg n]
        have s2 : d ^ 2 ≤ d ^ 2 + d * n + n ^ 2 := by linarith [sq_nonneg n, mul_nonneg hd0 hn0]
        have s3 : n ^ 2 ≤ d ^ 2 + d * n + n ^ 2 := by linarith [sq_nonneg d, mul_nonneg hd0 hn0]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 (by positivity)) (mul_le_mul_of_nonneg_left s2 (by positivity)))
          (mul_le_mul_of_nonneg_left s3 (by positivity))
    _ = flA_c E.e E.r E.B C * (d ^ 2 + d * n + n ^ 2) := by rw [flA_c, hκ]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by have := mul_nonneg hd0 hn0; positivity)
        exact (le_abs_self _).trans (by linarith)
end Rg
