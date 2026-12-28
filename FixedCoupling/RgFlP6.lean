import FixedCoupling.RgFlB6
/-! # Package PROD, part 6: the step and its derivative up to third order (level 3) -/
open Finset MeasureTheory Metric
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

noncomputable def flP_c (l₀ : ℝ≥0) (Cp e r B C : ℝ) : ℝ :=
  (1 + C + 2 * C * (stD_a1 l₀ Cp * (1 + B)) + 2 * C * (8 * C * r * (1 + B) ^ 3)) * (16 * C * r * (1 + B) ^ 3 / e + C) +
    2 * C * (8 * C * r * (1 + B) ^ 3) + (1 + C + 2 * C * (stD_a1 l₀ Cp * (1 + B)) + C * (8 * C * r * (1 + B) ^ 3)) * (8 * C * r * (1 + B) ^ 3) +
    stD_a1 l₀ Cp * (1 + B) + C

/-- The bounds of the package at one scale. -/
structure flP_Loc3 (E : st_Env) (C : ℝ) (γ : ℂ) (V : E.Pot) (K : E.Act) : Prop where
  nV : E.nv false V ≤ C * E.g
  PP : ∀ A A' : E.Pot, E.nv false (st_PPb E.w E.Γ A A') ≤ C * E.nv false A * E.nv false A'
  oV : E.nv false (st_drop fun x S => st_oV E.w E.Γ γ V K x S + st_gN γ x S - st_EV E.Γ V x S + st_PPb E.w E.Γ V V x S) ≤ C * E.g ^ 3
  DV : ∀ (v : E.Pot) (k : E.Act) (n : ℝ), st_Adm k → 0 ≤ n → st_nK E.q 1 E.g k ≤ ENNReal.ofReal n →
    E.nv false (st_drop fun x S => flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k - st_EV E.Γ v x S +
      (st_PPb E.w E.Γ V v x S + st_PPb E.w E.Γ v V x S)) ≤ C * (E.g ^ 2 * E.nv false v + n)

def flP_SpecA : Prop := st_lvl3 fun E C => ∀ (γ : ℂ) (V : E.Pot) (K : E.Act), st_DB E.j E.g E.B E.Cp V → st_Adm K →
    st_nK E.q 1 E.g K ≤ ENNReal.ofReal (8 * E.r * (1 + E.B) ^ 3 * E.g ^ 3) → flP_Loc3 E C γ V K

set_option maxHeartbeats 1000000 in
theorem flP_specA (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2g : Spec2g) (h3g : Spec3g) : flP_SpecA := by
  refine st_lvl3_mono (fun q L Cp c e r B C => 1 + |flP_c q.l₀ Cp e r B C|) (fun q L Cp c e r B C hC => by have := abs_nonneg (flP_c q.l₀ Cp e r B C); linarith) ?_
    (st_lvl23 (st_lvl12 (stD_lvl11 (fun C q L Cp c _ r B => 8 * |C| * |r| * |1 + B| ^ 3 + (stD_a1 q.l₀ Cp + 1) * |1 + B|) (stD_H_lvl h1f h2a h2b h2g h3g))))
  rintro E hE C hC ⟨H, -⟩ γ V K hV ha kn
  have hg := hE.g0
  have hg1 := hE.g1
  have hr := hE.r0
  have hB := hE.B1
  have he := hE.e0
  obtain ⟨l1, l2, l3, l4, l5⟩ := stD_l0 hE
  have ha1 := stD_a1_one E.q.l₀ E.Cp
  have kba := st_K0_adm ha
  have kbn := (st_nK_K0 _ _ _ _).trans kn
  have hself := stD_DBc_self hE hV
  have q0 := (H.Q V hself _ kba _ (by positivity) kbn).1
  have C0 : 0 ≤ C := by linarith
  have nn : ∀ A : E.Pot, 0 ≤ E.nv false A := fun A => stD_nV_nonneg _ _ _
  have nV := stD_nV_DB hE hV
  set a := stD_a1 E.q.l₀ E.Cp * (1 + E.B) with haa
  set c1 := 8 * C * E.r * (1 + E.B) ^ 3 with hc1
  set κ := 16 * C * E.r * (1 + E.B) ^ 3 / E.e with hκ
  have a0 : 0 ≤ a := by positivity
  have c0 : 0 ≤ c1 := by positivity
  have κ0 : 0 ≤ κ := by positivity
  set Q := st_Q E.w V (st_K0 K) with hQ
  set A := st_Vh E.w V (st_K0 K) with hA
  have eA : A = V - Q := rfl
  replace nV : E.nv false V ≤ a * E.g := nV.trans (le_of_eq (by rw [haa]; ring))
  replace q0 : E.nv false Q ≤ c1 * E.g ^ 3 := q0.trans (le_of_eq (by rw [hc1]; ring))
  let l := flA_l h1g h2a hE
  let b := flA_b h1g h2a hE
  have cc : flP_c E.q.l₀ E.Cp E.e E.r E.B C = (1 + C + 2 * C * a + 2 * C * c1) * (κ + C) + 2 * C * c1 + (1 + C + 2 * C * a + C * c1) * c1 + a + C := rfl
  have hle : flP_c E.q.l₀ E.Cp E.e E.r E.B C ≤ 1 + |flP_c E.q.l₀ E.Cp E.e E.r E.B C| := (le_abs_self _).trans (by linarith)
  have t1 : 0 ≤ (1 + C + 2 * C * a + 2 * C * c1) * (κ + C) := by positivity
  have t2 : 0 ≤ 2 * C * c1 := by positivity
  have t3 : 0 ≤ (1 + C + 2 * C * a + C * c1) * c1 := by positivity
  have nA : E.nv false A ≤ a * E.g + c1 * E.g ^ 3 := by rw [eA]; exact (stD_nV_sub _ _ _ _).trans (add_le_add nV q0)
  have g3 : E.g ^ 3 ≤ 1 := pow_le_one₀ hg.le hg1
  have g2 : E.g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have g30 : 0 < E.g ^ 3 := by positivity
  have g20 : 0 < E.g ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nV.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hle) hg.le); rw [cc]; linarith
  · intro A₁ A₂
    refine (H.PP A₁ A₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (nn _)) (nn _)); rw [cc]; linarith
  · have e : (st_drop fun x S => st_oV E.w E.Γ γ V K x S + st_gN γ x S - st_EV E.Γ V x S + st_PPb E.w E.Γ V V x S) =
        st_drop (-(st_EV E.Γ Q) + (st_PPb E.w E.Γ V Q + st_PPb E.w E.Γ Q A)) := by
      have f1 : st_EV E.Γ A = st_EV E.Γ V - st_EV E.Γ Q := map_sub l V Q
      have f2 : st_PPb E.w E.Γ A A = st_PPb E.w E.Γ V A - st_PPb E.w E.Γ Q A := by
        have : b (V - Q) A = b V A - b Q A := LinearMap.map_sub₂ b V Q A
        exact this
      have f3 : st_PPb E.w E.Γ V A = st_PPb E.w E.Γ V V - st_PPb E.w E.Γ V Q := map_sub (b V) V Q
      funext x S
      simp only [st_drop]; split_ifs with hS
      · rfl
      · rw [flA_oV _ _ _ _ _ x hS, ← hA, f1, f2, f3]; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
    rw [e]
    refine (stD_nV_drop l2.le _).trans ((stD_nV_add _ _ _ _).trans ((add_le_add ((stD_nV_neg _ _ _).le.trans (H.EV Q)) ((stD_nV_add _ _ _ _).trans
      (add_le_add (H.PP V Q) (H.PP Q A)))).trans ?_))
    have z1 := nn Q
    have z2 := nn A
    calc _ ≤ (1 + C) * (c1 * E.g ^ 3) + (C * (a * E.g) * (c1 * E.g ^ 3) + C * (c1 * E.g ^ 3) * (a * E.g + c1 * E.g ^ 3)) := by gcongr
      _ ≤ (1 + C) * (c1 * E.g ^ 3) + (C * (a * 1) * (c1 * E.g ^ 3) + C * (c1 * E.g ^ 3) * (a * 1 + c1 * 1)) := by gcongr
      _ = (1 + C + 2 * C * a + C * c1) * c1 * E.g ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (by rw [cc]; linarith) hle) g30.le
  · intro v k n hk hn0 hkn
    have ak := st_K0_adm hk
    have q1 := H.Q V hself _ ak n hn0 ((st_nK_K0 _ _ _ _).trans hkn)
    have q3 := flB_dQ h1g h2a h2e hE hC H v hV kba (by positivity) kbn
    set d := E.nv false v with hd
    have hd0 : 0 ≤ d := nn v
    have hid := fun x S hS => flB_DV_eq h1g h2a h2e hE (V₀ := V) (v := v) (K₀ := K) (k := k) ha γ (fun t => q1.2.2 t _ kba) x (S := S) hS
    simp only at hid
    rw [← hA] at hid
    set P := flA_dQ E V v (st_K0 K) + st_Q E.w V (st_K0 k) with hP
    have hdP : v - flA_dQ E V v (st_K0 K) - st_Q E.w V (st_K0 k) = v - P := by rw [hP]; abel
    rw [hdP] at hid
    have hPn : E.nv false P ≤ κ * (E.g ^ 2 * d) + C * n := by
      refine (stD_nV_add _ _ _ _).trans (add_le_add (q3.trans (le_of_eq ?_)) q1.1)
      rw [hκ]; field_simp; ring
    have e : st_drop (fun x S => flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k - st_EV E.Γ v x S +
        (st_PPb E.w E.Γ V v x S + st_PPb E.w E.Γ v V x S)) =
        st_drop (-(st_EV E.Γ P) + ((st_PPb E.w E.Γ V P + st_PPb E.w E.Γ Q (v - P)) + (st_PPb E.w E.Γ P V + st_PPb E.w E.Γ (v - P) Q))) := by
      have f1 : st_EV E.Γ (v - P) = st_EV E.Γ v - st_EV E.Γ P := map_sub l v P
      have f2 : st_PPb E.w E.Γ A (v - P) = st_PPb E.w E.Γ V (v - P) - st_PPb E.w E.Γ Q (v - P) := by
        have : b (V - Q) (v - P) = b V (v - P) - b Q (v - P) := LinearMap.map_sub₂ b V Q (v - P)
        exact this
      have f3 : st_PPb E.w E.Γ V (v - P) = st_PPb E.w E.Γ V v - st_PPb E.w E.Γ V P := map_sub (b V) v P
      have f4 : st_PPb E.w E.Γ (v - P) A = st_PPb E.w E.Γ (v - P) V - st_PPb E.w E.Γ (v - P) Q := map_sub (b (v - P)) V Q
      have f5 : st_PPb E.w E.Γ (v - P) V = st_PPb E.w E.Γ v V - st_PPb E.w E.Γ P V := by
        have : b (v - P) V = b v V - b P V := LinearMap.map_sub₂ b v P V
        exact this
      funext x S
      simp only [st_drop]; split_ifs with hS
      · rfl
      · rw [hid x S hS, f1, f2, f3, f4, f5]; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
    rw [e]
    set p := κ * (E.g ^ 2 * d) + C * n with hp
    have p0 : 0 ≤ p := by positivity
    have hdd : E.nv false (v - P) ≤ d + p := (stD_nV_sub _ _ _ _).trans (add_le_add le_rfl hPn)
    refine (stD_nV_drop l2.le _).trans ((stD_nV_add _ _ _ _).trans ((add_le_add ((stD_nV_neg _ _ _).le.trans (H.EV P)) ((stD_nV_add _ _ _ _).trans
      (add_le_add ((stD_nV_add _ _ _ _).trans (add_le_add (H.PP V P) (H.PP Q (v - P)))) ((stD_nV_add _ _ _ _).trans (add_le_add (H.PP P V) (H.PP (v - P) Q)))))).trans ?_))
    have z1 := nn P
    have z2 := nn (v - P)
    have z3 := nn Q
    have z4 := nn V
    have w1 : 0 ≤ E.g ^ 2 * d := by positivity
    have g32 : E.g ^ 3 ≤ E.g ^ 2 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    calc _ = (1 + C) * E.nv false P + 2 * C * (E.nv false V * E.nv false P) + 2 * C * (E.nv false Q * E.nv false (v - P)) := by ring
      _ ≤ (1 + C) * p + 2 * C * (a * E.g * p) + 2 * C * (c1 * E.g ^ 3 * (d + p)) := by gcongr
      _ = (1 + C) * p + 2 * C * (a * E.g * p) + 2 * C * (c1 * (E.g ^ 3 * d) + c1 * E.g ^ 3 * p) := by ring
      _ ≤ (1 + C) * p + 2 * C * (a * 1 * p) + 2 * C * (c1 * (E.g ^ 2 * d) + c1 * 1 * p) := by gcongr
      _ = ((1 + C + 2 * C * a + 2 * C * c1) * κ + 2 * C * c1) * (E.g ^ 2 * d) + (1 + C + 2 * C * a + 2 * C * c1) * C * n := by rw [hp]; ring
      _ ≤ flP_c E.q.l₀ E.Cp E.e E.r E.B C * (E.g ^ 2 * d) + flP_c E.q.l₀ E.Cp E.e E.r E.B C * n := by
          rw [cc]
          have s1 : 0 ≤ (1 + C + 2 * C * a + 2 * C * c1) * κ := by positivity
          have s3 : 0 ≤ (1 + C + 2 * C * a + 2 * C * c1) * C := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) w1) (mul_le_mul_of_nonneg_right (by nlinarith) hn0)
      _ = flP_c E.q.l₀ E.Cp E.e E.r E.B C * (E.g ^ 2 * d + n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)
end Rg
