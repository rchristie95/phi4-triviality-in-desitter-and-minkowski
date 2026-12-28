import FixedCoupling.RgStG9b
/-!
# Package 7: 7i (Map 6 and the gluing)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_div_le {x : ℝ≥0∞} {M y : ℝ} (hM : 0 ≤ M) (h : x ≤ ENNReal.ofReal (M * y)) : x / ENNReal.ofReal y ≤ ENNReal.ofReal M := by
  refine ENNReal.div_le_of_le_mul ?_
  rwa [← ENNReal.ofReal_mul hM]

/-- The norm of an activity of the next scale from its two bounds. -/
theorem stG_nK_le {E : st_Env} (hE : E.Ok) {a M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') {K : E.Actp}
    (h : ∀ X, Conn E.Gp X → E.Bap false (M * st_A E.q a X) 1 X (K X)) (h' : ∀ X, Conn E.Gp X → E.Bap true (M' * st_A E.q a X) 1 X (K X)) :
    st_nK E.q a E.gp K ≤ ENNReal.ofReal (M + E.gp ^ (9 / 4 : ℝ) * M') := by
  have g0 : 0 ≤ E.gp := by linarith [hE.g0, hE.gp0]
  rw [ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine add_le_add ?_ (mul_le_mul_right ?_ _)
  · refine iSup_le fun X => iSup_le fun hX => iSup_le fun φ => stG_div_le hM ?_
    have := h X hX φ
    rw [mul_assoc] at this
    simp only [Rp, Bool.false_eq_true, ite_false, Real.rpow_one] at this
    exact this
  · refine iSup_le fun X => iSup_le fun hX => iSup_le fun φ => stG_div_le hM' ?_
    have := h' X hX φ
    rw [mul_assoc] at this
    simp only [Rp, ite_true] at this
    exact this

/-- **7i.** -/
theorem st_7i (h4k : Spec4k) (h4l : Spec4l) (h5g : Spec5g) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7h : Spec7h) : Spec7i := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and (st_lvl3_free h7b) (st_lvl0_and h4l h5g))) h4k
  have a1 := stG_rho (fun _ _ => 2) (c := 3 / 50000) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (17 : ℝ) / (2 ^ 17 * C)) (fun C ρ _ h h' => by positivity) (st_lvlR_and (st_lvl1R a1) h7h)
  refine st_lvlR_mono (fun _ _ _ _ C => 7 * 2 ^ 32 * C ^ 2) (fun _ L _ _ C h => by nlinarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨⟨C₀, c0, c0', ⟨_, _, _, f7b⟩, C₁, c1, c1', ⟨_, _, _, f4l⟩, C₂, c2, c2', f5g⟩, C₃, c3, c3', f4k⟩, hρ⟩, C₅, c5, c5', f7h⟩, hs⟩
    l γ A k hA hk
  clear a0 a1 a2
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hC0 : 0 < C := by linarith
  have h0 := hE.g0
  have g1 := hE.g1
  have hB := hE.B1
  have hl := hk.l0
  have hI := f7b l γ A k hA hk
  have sm := h6g E hE γ A k hk.adm fun X Y W _ hY hW => hI X Y W hY hW
  have hC3 : C₃ ≤ C := c3'.trans d'
  have gg : ∀ x y : ℝ, E.g ^ x * E.g ^ y = E.g ^ (x + y) := fun x y => (Real.rpow_add h0 _ _).symm
  have key : ∀ (s : Bool) (X : Finset E.Bp), Conn E.Gp X →
      E.Bdp s (2 ^ 32 * C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 10000) X) 1 X (E.fp γ A k X) := by
    intro s X hX
    have ep0 := (stG_ep_pos hE s).le
    have lm0 := stG_lam_nonneg hE s hk.l0
    have h1 := (hs s).1
    have h2 := (hs s).2 l hk.l0 hk.l1
    set θ := E.q.ρ ^ (17 : ℝ) / (2 ^ 17 * C) with hθ
    have r1 : E.q.ρ ^ (17 : ℝ) ≤ 1 := Real.rpow_le_one ρ0.le ρ1.le (by positivity)
    have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
    have θ2 : 2 ^ 17 * C * θ = E.q.ρ ^ (17 : ℝ) := by rw [hθ]; field_simp
    have ep1 : E.ep s ≤ 1 := h1.trans θ1
    have ep3 : E.ep s ^ 3 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
    have hD : (if s then E.g ^ (3 / 2 : ℝ) else (1 + E.B) * E.g ^ 3) ≤ E.ep s ^ 3 := by
      unfold ep; split_ifs
      · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        calc E.g ^ (3 / 2 : ℝ) ≤ E.g ^ (1 / 4 * ((3 : ℕ) : ℝ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      · rw [mul_pow]; gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
    have := stG_circ_step hE (s := s) (dI := E.fD γ A) (K := E.fKt γ A k) (a := 1 + 1 / 6250) (a' := 1 + 1 / 10000)
      (q := 1) (α := 2 ^ 16 * C * (E.ep s ^ 3 + E.lam s l)) (by norm_num) (stG_rho_le hE hρ (by norm_num)) (by positivity) ?_
      (fun B => (h6f E hE γ A B).2.2.2.1.smooth) (fun B => stG_Bdp_q hE (by positivity) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (stG_Bdp_mono ?_ (f4k γ A hA B s)))
      sm.2.2.2.1.smooth (fun W hW => ?_) hX
    · refine stG_Bdp_mono (le_of_eq ?_) this; ring
    · calc 2 ^ 16 * C * (E.ep s ^ 3 + E.lam s l) ≤ 2 ^ 16 * C * (θ + θ) := by gcongr; exact ep3.trans h1
        _ = 2 ^ 17 * C * θ := by ring
        _ = _ := θ2
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
    · calc _ ≤ C * E.ep s ^ 3 := by
            refine mul_le_mul hC3 hD ?_ hC0.le
            split_ifs <;> positivity
        _ ≤ C * (E.ep s ^ 3 + E.lam s l) := by gcongr; linarith
        _ ≤ 2 ^ 16 * C * (E.ep s ^ 3 + E.lam s l) := by nlinarith [mul_nonneg hC0.le (add_nonneg (pow_nonneg ep0 3) lm0)]
    · have wA := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 3125) W).le
      refine stG_Bdp_mono ?_ (f4l γ A hA W (E.f5 A k W) (sm.2.2.1.smooth W hW) s _ (by positivity) (f7h l γ A k hA hk W hW s)).1
      have ab := bnd_lemma6_absorb (H := E.Gp) (E := 2) (b := 1 + 1 / 3125) (c := 1 / 6250) ρ0 (by norm_num) (stG_rho_le hE hρ (by norm_num)) hW
      rw [show (1 + 1 / 3125 - 1 / 6250 : ℝ) = 1 + 1 / 6250 by norm_num] at ab
      change (2 : ℝ) ^ W.card * st_A E.q (1 + 1 / 3125) W ≤ 2 ^ 16 * st_A E.q (1 + 1 / 6250) W at ab
      have w2 := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 6250) W).le
      calc _ = C₅ * (E.ep s ^ 3 + E.lam s l) * (2 ^ W.card * st_A E.q (1 + 1 / 3125) W) := by ring
        _ ≤ C * (E.ep s ^ 3 + E.lam s l) * (2 ^ 16 * st_A E.q (1 + 1 / 6250) W) := by gcongr
        _ = _ := by ring
  -- the gluing
  set T := (1 + E.B) ^ 3 * E.g ^ 3 + l with hT
  have T0 : 0 ≤ T := by positivity
  have eF : E.ep false ^ 3 + E.lam false l = T := by simp only [ep, lam, Bool.false_eq_true, ite_false, mul_pow, hT]
  have pB : 1 + E.B * E.g ^ (1 / 2 : ℝ) ≤ 1 + E.B := by
    have : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le g1 (by norm_num)
    nlinarith
  have e3 : E.g ^ (3 : ℕ) = E.g ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have e4 : (E.g ^ (1 / 4 : ℝ)) ^ 3 = E.g ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have eT : ∀ x : ℝ, 9 / 4 ≤ x → E.g ^ x * (E.ep true ^ 3 + E.lam true l) ≤ T := fun x hx => by
    simp only [ep, lam, ite_true, hT, e3]
    rw [mul_pow, e4, mul_add, ← mul_assoc, ← mul_assoc, gg, gg]
    refine add_le_add ?_ (mul_le_of_le_one_left hl (Real.rpow_le_one h0.le g1 (by linarith)))
    exact (mul_comm _ _).trans_le (mul_le_mul (by gcongr) (Real.rpow_le_rpow_of_exponent_ge h0 g1 (by linarith)) (by positivity) (by positivity))
  have lt0 := stG_lam_nonneg hE true hk.l0
  have et0 := (stG_ep_pos hE true).le
  have ef0 := (stG_ep_pos hE false).le
  have lf0 := stG_lam_nonneg hE false hk.l0
  set N := 2 ^ 32 * C with hN
  have hN0 : 0 ≤ N := by positivity
  have ktrue : ∀ X, Conn E.Gp X → E.Bap true (N * (E.ep true ^ 3 + E.lam true l) * st_A E.q (1 + 1 / 10000) X) 1 X (E.fp γ A k X) := fun X hX => by
    have := key true X hX
    simp only [Bdp, ite_true] at this; exact this
  refine (stG_nK_le hE (M := C * (N * T + N * T)) (M' := N * (E.ep true ^ 3 + E.lam true l)) (by positivity) (by positivity) (fun X hX => ?_) ktrue).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have wA := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 10000) X).le
    have k0 := key false X hX
    simp only [Bdp, Bool.false_eq_true, ite_false] at k0
    have := f5g X (E.fp γ A k X) (sm.2.2.2.2.smooth X hX) (sm.2.2.2.2.dep X hX) _ _ 1 (by positivity) (by positivity) (by norm_num) (by norm_num) k0 (ktrue X hX)
    intro φ
    refine (this φ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (stG_Rp_pos _ _ _ _ _).le))
    rw [eF]
    have u := eT (19 / 8) (by norm_num)
    have hC2 : C₂ ≤ C := c2'.trans (c1'.trans (c0'.trans d'))
    calc C₂ * (N * T * st_A E.q (1 + 1 / 10000) X + E.g ^ (19 / 8 : ℝ) * (N * (E.ep true ^ 3 + E.lam true l) * st_A E.q (1 + 1 / 10000) X))
        = C₂ * (N * T + N * (E.g ^ (19 / 8 : ℝ) * (E.ep true ^ 3 + E.lam true l))) * st_A E.q (1 + 1 / 10000) X := by ring
      _ ≤ _ := by gcongr
  · have gp0 : 0 ≤ E.gp := by linarith [hE.gp0]
    have u : E.gp ^ (9 / 4 : ℝ) ≤ 5 * E.g ^ (9 / 4 : ℝ) := by
      calc E.gp ^ (9 / 4 : ℝ) ≤ (2 * E.g) ^ (9 / 4 : ℝ) := Real.rpow_le_rpow gp0 hE.gp1 (by norm_num)
        _ = 2 ^ (9 / 4 : ℝ) * E.g ^ (9 / 4 : ℝ) := Real.mul_rpow (by norm_num) h0.le
        _ ≤ _ := by
          have : (2 : ℝ) ^ (9 / 4 : ℝ) ≤ 5 := by
            have h : ((2 : ℝ) ^ (9 / 4 : ℝ)) ^ 4 ≤ 5 ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
          gcongr
    have v := eT (9 / 4) le_rfl
    calc C * (N * T + N * T) + E.gp ^ (9 / 4 : ℝ) * (N * (E.ep true ^ 3 + E.lam true l))
        ≤ C * (N * T + N * T) + 5 * E.g ^ (9 / 4 : ℝ) * (N * (E.ep true ^ 3 + E.lam true l)) := by gcongr
      _ = C * (N * T + N * T) + 5 * N * (E.g ^ (9 / 4 : ℝ) * (E.ep true ^ 3 + E.lam true l)) := by ring
      _ ≤ C * (N * T + N * T) + 5 * N * T := by gcongr
      _ ≤ C * (N * T + N * T) + C * (5 * N * T) := add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hC)
      _ = _ := by rw [hN]; ring
end Rg
