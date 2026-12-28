import FixedCoupling.RgStG9
/-!
# Package 7: 7g (Map 4), 7h (Map 5)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- One application of Lemma 4 of T6 in the form `Bdp`. -/
theorem stG_circ_step {E : st_Env} (hE : E.Ok) {s : Bool} {dI : E.Bp → E.Fn} {K : E.Actp} {a a' q α : ℝ} (ha : 0 < a)
    (h2 : 2 ≤ E.q.ρ ^ (-(a - a'))) (h0 : 0 ≤ α) (hα : α ≤ E.q.ρ ^ (16 * a)) (sI : ∀ B, ContDiff ℝ ∞ (dI B)) (hI : ∀ B, E.Bdp s α q {B} (dI B))
    (sK : ∀ W, Conn E.Gp W → ContDiff ℝ ∞ (K W)) (hK : ∀ W, Conn E.Gp W → E.Bdp s (α * st_A E.q a W) q W (K W))
    {X : Finset E.Bp} (hX : Conn E.Gp X) : E.Bdp s (2 ^ 16 * α * st_A E.q a' X) q X (circ E.Gp dI K X) := by
  rw [stG_Bdp]
  intro φ hφ
  have e : a * (1 - (a - a') / a) = a' := by field_simp; ring
  have e' : a * ((a - a') / a) = a - a' := by field_simp
  have key := (st_T_circ (p := st_Ph E.q E.N (E.j + 1) (E.Hp s)) (φ := φ) (dI := dI) (K := K) (g := fun B => stG_wR E s q {B} φ)
    (fun B => (stG_wR_pos _ _ _ _ _).le) (ρ := E.q.ρ) (a := a) (δ := (a - a') / a) (A := α) hE.ρ0 hE.ρ1 ha (by rw [e']; exact h2) h0 hα sI
    (fun B => stG_Bdp.1 (hI B) φ hφ) sK (fun W hW => by rw [stG_wR_prod]; exact stG_Bdp.1 (hK W hW) φ hφ) hX).1
  rw [e, stG_wR_prod] at key
  exact key

/-- `2 ≤ ϱ^{-c}` from `K ≤ ϱ^{-c'}`. -/
theorem stG_rho_le {E : st_Env} (hE : E.Ok) {c c' K : ℝ} (h : K ≤ E.q.ρ ^ (-c')) (hc : c' ≤ c) : K ≤ E.q.ρ ^ (-c) :=
  h.trans (Real.rpow_le_rpow_of_exponent_ge hE.ρ0 hE.ρ1.le (by linarith))

theorem stG_ofReal_mul_ne {a b : ℝ≥0∞} {r : ℝ} (hb : b ≤ ENNReal.ofReal r) (ha : a ≤ b) : a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ha.trans hb)

theorem stG_Cv_vpi {E : st_Env} {s : Bool} {A : E.Pot} {B : E.Bp} {φ : E.Fld} {m : ℝ}
    (h : ∀ T : Finset E.Site, ContDiff ℝ ∞ (st_Cv E.Γ (st_Vb A B) (st_VX A T)) ∧ E.Tp s (st_Cv E.Γ (st_Vb A B) (st_VX A T)) φ ≤ ENNReal.ofReal m)
    (X : Finset E.Bp) : E.Tp s (st_vpi E.Γ A B X) φ ≤ ENNReal.ofReal m := by
  have key : ∀ T, E.Tp s ((1 / 2 : ℂ) • st_Cv E.Γ (st_Vb A B) (st_VX A T)) φ ≤ ENNReal.ofReal m := fun T => by
    refine (sd_T_csmul _ (h T).1 (1 / 2 : ℂ) φ).trans_le ?_
    refine le_trans ?_ (h T).2
    calc _ ≤ 1 * norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp s)) (st_Cv E.Γ (st_Vb A B) (st_VX A T)) φ := by
          gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one]; norm_num
      _ = _ := one_mul _
  unfold st_vpi
  split_ifs
  · exact (norm_T_neg _ _ φ).trans_le (key _)
  · exact key _
  · exact ((norm_T_const _ (0 : ℂ) φ).trans (by simp)).trans_le (zero_le (a := ENNReal.ofReal _))

theorem stG_fJ_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (X : Finset E.Bp) : ContDiff ℝ ∞ (E.fJ A X) := by
  unfold fJ alg_J; split_ifs
  · exact stG_sum_smooth _ fun B _ => ContDiff.mul (stG_prod_smooth _ fun B' _ => (h6f E hE 0 A B').2.1.smooth) ((h6f E hE 0 A B).2.2.2.2.1 X).smooth
  · exact contDiff_const
theorem stG_fJ_bd (h6f : Spec6f) {E : st_Env} (hE : E.Ok) {A : E.Pot} {s : Bool} {m q : ℝ} (hm : 0 ≤ m) {X : Finset E.Bp}
    (h : Small E.Gp X → ∀ B ∈ X, E.Bdp s m q X ((∏ B' ∈ X, E.fItB A B') * st_vpi E.Γ A B X)) : E.Bdp s (X.card * m) q X (E.fJ A X) := by
  unfold fJ alg_J; split_ifs with hX
  · have := stG_Bdp_sum (E := E) (s := s) (q := q) (X := X) X (f := fun B => (∏ B' ∈ X, E.fItB A B') * st_vpi E.Γ A B X) (m := fun _ => m)
      (fun B _ => ContDiff.mul (stG_prod_smooth _ fun B' _ => (h6f E hE 0 A B').2.1.smooth) ((h6f E hE 0 A B).2.2.2.2.1 X).smooth) (fun _ _ => hm) (h hX)
    rwa [sum_const, nsmul_eq_mul] at this
  · exact stG_Bdp_zero (by positivity)

/-- **7g.** -/
theorem st_7g (h2h : Spec2h) (h4j : Spec4j) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7e : Spec7e) (h7f : Spec7f) : Spec7g := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl3_free h7b)) (st_lvl1_and h2h (st_lvl1_and (st_lvl01 h4j.1) h7e))
  have a1 := stG_rho (fun C L => 4 * C) (c := 1 / 3750) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (5 * (31 ^ 4 : ℝ)) / (2 * C)) (fun C ρ _ h h' => by positivity) (st_lvlR_and (st_lvl1R a1) h7f)
  refine st_lvlR_mono (fun _ _ _ _ C => (4 * C) ^ 16 * (2 * C ^ 2)) (fun _ L _ _ C h => ?_) ?_ a2
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by nlinarith)
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨⟨_, _, _, f7b⟩, C₀, c0, c0', ⟨C₁, c1, c1', f2h⟩, C₂, c2, c2', ⟨C₃, c3, c3', f4j⟩, C₄, c4, c4', f7e⟩, hρ⟩, C₅, c5, c5', f7f⟩, hs⟩
    l γ A k hA hk X hX s
  clear a0 a1 a2
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hC0 : 0 < C := by linarith
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have h1 := (hs s).1
  have h2 := (hs s).2 l hk.l0 hk.l1
  set θ := E.q.ρ ^ (5 * (31 ^ 4 : ℝ)) / (2 * C) with hθ
  have r1 : E.q.ρ ^ (5 * (31 ^ 4 : ℝ)) ≤ 1 := Real.rpow_le_one ρ0.le ρ1.le (by positivity)
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have θ2 : 2 * C * θ = E.q.ρ ^ (5 * (31 ^ 4 : ℝ)) := by rw [hθ]; field_simp
  have ep1 : E.ep s ≤ 1 := h1.trans θ1
  have ep3 : E.ep s ^ 3 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
  have hC4 : C₄ ≤ C := c4'.trans (c2'.trans (c0'.trans d'))
  have hD3 : C₃ ≤ D := c3'.trans (c2'.trans c0')
  have hI := f7b l γ A k hA hk
  have sm := h6g E hE γ A k hk.adm fun X Y W _ hY hW => hI X Y W hY hW
  have wA := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 1875) X).le
  rw [stG_Bdp]
  intro φ hφ
  have key := (st_T_Rp (p := st_Ph E.q E.N (E.j + 1) (E.Hp s)) (φ := φ) (I := E.fItB A) (K := E.f3 A k) (J := st_vpi E.Γ A)
    (g := fun B => stG_wR E s (1 / 2) {B} φ) (fun B => (stG_wR_pos _ _ _ _ _).le) (ρ := E.q.ρ) (a := 1 + 1 / 1250) (δ := 1 / 3753) (C := D)
    (α₁ := C * E.ep s ^ 2) (α₂ := C * (E.ep s ^ 3 + E.lam s l)) ρ0 ρ1 (by norm_num) d ?_ (by positivity) ?_ (by positivity) ?_
    (fun B => (h6f E hE γ A B).2.1.smooth) (fun B => stG_Bdp.1 (stG_Bdp_mono hD3 (f4j γ A hA B s).1) φ hφ) ?_ ?_ ?_ ?_ hX).1
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [stG_wR_prod, show (1 + 1 / 1250 : ℝ) * (1 - 1 / 3753) = 1 + 1 / 1875 by norm_num]
    change _ * st_A E.q (1 + 1 / 1875) X * _ ≤ _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ wA) (stG_wR_pos _ _ _ _ _).le
    rw [mul_assoc]
    refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
    have e1 : (C * E.ep s ^ 2) ^ (3 / 2 : ℝ) = C ^ (3 / 2 : ℝ) * E.ep s ^ 3 := by
      rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ep0, ← Real.rpow_natCast]; norm_num
    have e2 : C ^ (3 / 2 : ℝ) ≤ C ^ 2 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
    have e3 : C ≤ C ^ 2 := by nlinarith
    rw [e1]
    have : 0 ≤ E.ep s ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 this, mul_le_mul_of_nonneg_right e3 (add_nonneg this lm0), mul_nonneg (sq_nonneg C) lm0]
  · exact stG_rho_le hE hρ (by norm_num)

  · calc C * E.ep s ^ 2 ≤ C * (E.ep s * 1) := by rw [sq]; gcongr
      _ ≤ 2 * C * θ := by nlinarith
      _ = _ := θ2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  · calc C * (E.ep s ^ 3 + E.lam s l) ≤ C * (θ + θ) := by gcongr; exact ep3.trans h1
      _ = 2 * C * θ := by ring
      _ = _ := θ2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  · intro W _ B _
    refine ⟨((h6f E hE γ A B).2.2.2.2.1 W).smooth, ?_⟩
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (stG_Cv_vpi (E := E) (s := s) (A := A) (B := B) (φ := φ) (fun T => ⟨(f2h s A B T φ).1.smooth, (f2h s A B T φ).2⟩) W)

  · intro W hW B hB
    rw [stG_wR_prod]
    refine stG_Bdp.1 (stG_Bdp_mono ?_ (f7e γ A hA W hW B hB s)) φ hφ
    gcongr
  · intro W hW
    refine ⟨sm.1.smooth W hW, ?_⟩
    have b1 := stG_Bdp.1 (f7f l γ A k hA hk W hW s) φ hφ
    have b2 := stG_Bdp.1 (stG_fJ_bd h6f hE (A := A) (s := s) (q := 1 / 2) (m := C₄ * E.ep s ^ 2) (by positivity) (X := W) fun hW B hB => f7e γ A hA W hW B hB s) φ hφ
    have e : E.f3 A k W = (E.f3 A k W - E.fJ A W) + E.fJ A W := by ring
    rw [e]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top b1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top b2⟩)
      (norm_T_add_le _ ((sm.1.smooth W hW).sub (stG_fJ_smooth h6f hE A W)) (stG_fJ_smooth h6f hE A W) φ)
  · intro W hW
    rw [stG_wR_prod]
    refine stG_Bdp.1 (stG_Bdp_mono ?_ (f7f l γ A k hA hk W hW s)) φ hφ
    have := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 1250) W).le
    change C₅ * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1250) W ≤ C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1250) W
    gcongr

/-- **7h.** -/
theorem st_7h (h4j : Spec4j) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7g : Spec7g) : Spec7h := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl3_free h7b)) h4j.2
  have a1 := stG_rho (fun _ _ => 2) (c := 2 / 9375) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (17 : ℝ) / (2 * C)) (fun C ρ _ h h' => by positivity) (st_lvlR_and (st_lvl1R a1) h7g)
  refine st_lvlR_mono (fun _ _ _ _ C => 2 ^ 16 * C) (fun _ L _ _ C h => by linarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨⟨_, _, _, f7b⟩, C₀, c0, c0', f4j⟩, hρ⟩, C₅, c5, c5', f7g⟩, hs⟩ l γ A k hA hk X hX s
  clear a0 a1 a2
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hC0 : 0 < C := by linarith
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have h1 := (hs s).1
  have h2 := (hs s).2 l hk.l0 hk.l1
  set θ := E.q.ρ ^ (17 : ℝ) / (2 * C) with hθ
  have r1 : E.q.ρ ^ (17 : ℝ) ≤ 1 := Real.rpow_le_one ρ0.le ρ1.le (by positivity)
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have θ2 : 2 * C * θ = E.q.ρ ^ (17 : ℝ) := by rw [hθ]; field_simp
  have ep1 : E.ep s ≤ 1 := h1.trans θ1
  have ep3 : E.ep s ^ 3 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
  have ep4 : E.ep s ^ 4 ≤ E.ep s ^ 3 := pow_le_pow_of_le_one ep0 ep1 (by norm_num)
  have hI := f7b l γ A k hA hk
  have sm := h6g E hE γ A k hk.adm fun X Y W _ hY hW => hI X Y W hY hW
  have := stG_circ_step hE (s := s) (dI := fun B => E.fItB A B - st_I (E.w + E.Γ) (E.fU A) B) (K := E.f4 A k) (a := 1 + 1 / 1875) (a' := 1 + 1 / 3125)
    (q := 1 / 2) (α := C * (E.ep s ^ 3 + E.lam s l)) (by norm_num) (stG_rho_le hE hρ (by norm_num)) (by positivity) ?_
    (fun B => (h6f E hE γ A B).2.1.smooth.sub (h6f E hE γ A B).2.2.1.smooth) (fun B => stG_Bdp_mono ?_ (f4j γ A hA B s)) sm.2.1.smooth
    (fun W hW => stG_Bdp_mono ?_ (f7g l γ A k hA hk W hW s)) hX
  · rw [← mul_assoc] at this; exact this
  · calc C * (E.ep s ^ 3 + E.lam s l) ≤ C * (θ + θ) := by gcongr; exact ep3.trans h1
      _ = 2 * C * θ := by ring
      _ = _ := θ2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  · have : E.ep s ^ 4 ≤ E.ep s ^ 3 + E.lam s l := by linarith
    have := c0'.trans d'
    gcongr
  · have := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 1875) W).le
    gcongr
end Rg
