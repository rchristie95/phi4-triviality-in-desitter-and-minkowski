import FixedCoupling.RgStG9c
/-!
# Package 8, file 8d: Maps 4, 5, 6 up to terms of higher order (the second parts of Lemmas 4 and 5 of T6)
* `stH_7g'`: `f4 - (f3 - fJ)`; `stH_7h'`: `f5 - f4`; `stH_7i'`: `fp - fKt`, up to terms that do not depend on `k`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- One application of Lemma 4 of T6, second part, in the form `Bdp`. -/
theorem stH_circ_step2 {E : st_Env} (hE : E.Ok) {s : Bool} {dI : E.Bp → E.Fn} {K : E.Actp} {a a' q α : ℝ} (ha : 0 < a)
    (h2 : 2 ≤ E.q.ρ ^ (-(a - a'))) (h0 : 0 ≤ α) (hα : α ≤ E.q.ρ ^ (32 * a)) (sI : ∀ B, ContDiff ℝ ∞ (dI B)) (hI : ∀ B, E.Bdp s α q {B} (dI B))
    (sK : ∀ W, Conn E.Gp W → ContDiff ℝ ∞ (K W)) (hK : ∀ W, Conn E.Gp W → E.Bdp s (α * st_A E.q a W) q W (K W))
    {X : Finset E.Bp} (hX : Conn E.Gp X) : E.Bdp s (2 ^ 16 * α ^ (3 / 2 : ℝ) * st_A E.q a' X) q X (circ E.Gp dI K X - K X - if X.card = 1 then ∏ B ∈ X, dI B else 0) := by
  rw [stG_Bdp]
  intro φ hφ
  have e : a * (1 - (a - a') / a) = a' := by field_simp; ring
  have e' : a * ((a - a') / a) = a - a' := by field_simp
  have key := (st_T_circ (p := st_Ph E.q E.N (E.j + 1) (E.Hp s)) (φ := φ) (dI := dI) (K := K) (g := fun B => stG_wR E s q {B} φ)
    (fun B => (stG_wR_pos _ _ _ _ _).le) (ρ := E.q.ρ) (a := a) (δ := (a - a') / a) (A := α) hE.ρ0 hE.ρ1 ha (by rw [e']; exact h2) h0
    (hα.trans (Real.rpow_le_rpow_of_exponent_ge hE.ρ0 hE.ρ1.le (by linarith))) sI
    (fun B => stG_Bdp.1 (hI B) φ hφ) sK (fun W hW => by rw [stG_wR_prod]; exact stG_Bdp.1 (hK W hW) φ hφ) hX).2 hα
  rw [e, stG_wR_prod] at key
  exact key
theorem stH_rp32 {C y : ℝ} (hC : 1 ≤ C) (hy : 0 ≤ y) : (C * y) ^ (3 / 2 : ℝ) ≤ C ^ 2 * y ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (by linarith) hy]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
/-- **7g.** -/
theorem stH_7g' (h2h : Spec2h) (h4j : Spec4j) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7e : Spec7e) (h7f : Spec7f) :
    st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.ep s * E.lam s l) * st_A E.q (1 + 1 / 1875) X) (1 / 2) X (E.f4 A k X - (E.f3 A k X - E.fJ A X)) := by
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
    (fun B => (h6f E hE γ A B).2.1.smooth) (fun B => stG_Bdp.1 (stG_Bdp_mono hD3 (f4j γ A hA B s).1) φ hφ) ?_ ?_ ?_ ?_ hX).2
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
    have e4 : (C * E.ep s ^ 2) ^ (1 / 2 : ℝ) = C ^ (1 / 2 : ℝ) * E.ep s := by
      rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ep0]; norm_num
    have e5 : C ^ (1 / 2 : ℝ) ≤ C := by
      calc C ^ (1 / 2 : ℝ) ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
        _ = C := Real.rpow_one C
    rw [e4]
    have h6 : E.ep s * E.ep s ^ 3 ≤ E.ep s ^ 3 := mul_le_of_le_one_left this ep1
    calc _ ≤ C ^ 2 * E.ep s ^ 3 + C * E.ep s * (C * (E.ep s ^ 3 + E.lam s l)) := by gcongr
      _ = C ^ 2 * E.ep s ^ 3 + C ^ 2 * (E.ep s * E.ep s ^ 3) + C ^ 2 * (E.ep s * E.lam s l) := by ring
      _ ≤ C ^ 2 * E.ep s ^ 3 + C ^ 2 * E.ep s ^ 3 + 2 * C ^ 2 * (E.ep s * E.lam s l) := by gcongr; linarith
      _ = _ := by ring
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
theorem stH_7h' (h4j : Spec4j) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7g : Spec7g) :
    st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) ^ (3 / 2 : ℝ) * st_A E.q (1 + 1 / 3125) X) (1 / 2) X
      (E.f5 A k X - E.f4 A k X - if X.card = 1 then ∏ B ∈ X, (E.fItB A B - st_I (E.w + E.Γ) (E.fU A) B) else 0) := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl3_free h7b)) h4j.2
  have a1 := stG_rho (fun _ _ => 2) (c := 2 / 9375) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (34 : ℝ) / (2 * C)) (fun C ρ _ h h' => by positivity) (st_lvlR_and (st_lvl1R a1) h7g)
  refine st_lvlR_mono (fun _ _ _ _ C => 2 ^ 16 * C ^ 2) (fun _ L _ _ C h => by nlinarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨⟨_, _, _, f7b⟩, C₀, c0, c0', f4j⟩, hρ⟩, C₅, c5, c5', f7g⟩, hs⟩ l γ A k hA hk X hX s
  clear a0 a1 a2
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hC0 : 0 < C := by linarith
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have h1 := (hs s).1
  have h2 := (hs s).2 l hk.l0 hk.l1
  set θ := E.q.ρ ^ (34 : ℝ) / (2 * C) with hθ
  have r1 : E.q.ρ ^ (34 : ℝ) ≤ 1 := Real.rpow_le_one ρ0.le ρ1.le (by positivity)
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have θ2 : 2 * C * θ = E.q.ρ ^ (34 : ℝ) := by rw [hθ]; field_simp
  have ep1 : E.ep s ≤ 1 := h1.trans θ1
  have ep3 : E.ep s ^ 3 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
  have ep4 : E.ep s ^ 4 ≤ E.ep s ^ 3 := pow_le_pow_of_le_one ep0 ep1 (by norm_num)
  have hI := f7b l γ A k hA hk
  have sm := h6g E hE γ A k hk.adm fun X Y W _ hY hW => hI X Y W hY hW
  have := stH_circ_step2 hE (s := s) (dI := fun B => E.fItB A B - st_I (E.w + E.Γ) (E.fU A) B) (K := E.f4 A k) (a := 1 + 1 / 1875) (a' := 1 + 1 / 3125)
    (q := 1 / 2) (α := C * (E.ep s ^ 3 + E.lam s l)) (by norm_num) (stG_rho_le hE hρ (by norm_num)) (by positivity) ?_
    (fun B => (h6f E hE γ A B).2.1.smooth.sub (h6f E hE γ A B).2.2.1.smooth) (fun B => stG_Bdp_mono ?_ (f4j γ A hA B s)) sm.2.1.smooth
    (fun W hW => stG_Bdp_mono ?_ (f7g l γ A k hA hk W hW s)) hX
  · refine stG_Bdp_mono (mul_le_mul_of_nonneg_right ?_ (stG_A_pos (q := E.q) ρ0 _ X).le) this
    rw [mul_assoc (2 ^ 16 : ℝ) (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (stH_rp32 hC (by positivity)) (by norm_num)
  · calc C * (E.ep s ^ 3 + E.lam s l) ≤ C * (θ + θ) := by gcongr; exact ep3.trans h1
      _ = 2 * C * θ := by ring
      _ = _ := θ2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  · have : E.ep s ^ 4 ≤ E.ep s ^ 3 + E.lam s l := by linarith
    have := c0'.trans d'
    gcongr
  · have := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 1875) W).le
    gcongr
/-- **7i.** -/
theorem stH_7i' (h4k : Spec4k) (h4l : Spec4l) (h5g : Spec5g) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7h : Spec7h) :
    st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) ^ (3 / 2 : ℝ) * st_A E.q (1 + 1 / 10000) X) 1 X
      (E.fp γ A k X - E.fKt γ A k X - if X.card = 1 then ∏ B ∈ X, E.fD γ A B else 0) := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and (st_lvl3_free h7b) (st_lvl0_and h4l h5g))) h4k
  have a1 := stG_rho (fun _ _ => 2) (c := 3 / 50000) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (34 : ℝ) / (2 ^ 17 * C)) (fun C ρ _ h h' => by positivity) (st_lvlR_and (st_lvl1R a1) h7h)
  refine st_lvlR_mono (fun _ _ _ _ C => 2 ^ 16 * (2 ^ 16 * C) ^ 2) (fun _ L _ _ C h => by nlinarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨⟨C₀, c0, c0', ⟨_, _, _, f7b⟩, C₁, c1, c1', ⟨_, _, _, f4l⟩, C₂, c2, c2', f5g⟩, C₃, c3, c3', f4k⟩, hρ⟩, C₅, c5, c5', f7h⟩, hs⟩
    l γ A k hA hk X hX s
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
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have h1 := (hs s).1
  have h2 := (hs s).2 l hk.l0 hk.l1
  set θ := E.q.ρ ^ (34 : ℝ) / (2 ^ 17 * C) with hθ
  have r1 : E.q.ρ ^ (34 : ℝ) ≤ 1 := Real.rpow_le_one ρ0.le ρ1.le (by positivity)
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have θ2 : 2 ^ 17 * C * θ = E.q.ρ ^ (34 : ℝ) := by rw [hθ]; field_simp
  have ep1 : E.ep s ≤ 1 := h1.trans θ1
  have ep3 : E.ep s ^ 3 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
  have hD : (if s then E.g ^ (3 / 2 : ℝ) else (1 + E.B) * E.g ^ 3) ≤ E.ep s ^ 3 := by
    unfold ep; split_ifs
    · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      calc E.g ^ (3 / 2 : ℝ) ≤ E.g ^ (1 / 4 * ((3 : ℕ) : ℝ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    · rw [mul_pow]; gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
  have := stH_circ_step2 hE (s := s) (dI := E.fD γ A) (K := E.fKt γ A k) (a := 1 + 1 / 6250) (a' := 1 + 1 / 10000)
    (q := 1) (α := 2 ^ 16 * C * (E.ep s ^ 3 + E.lam s l)) (by norm_num) (stG_rho_le hE hρ (by norm_num)) (by positivity) ?_
    (fun B => (h6f E hE γ A B).2.2.2.1.smooth) (fun B => stG_Bdp_q hE (by positivity) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (stG_Bdp_mono ?_ (f4k γ A hA B s)))
    sm.2.2.2.1.smooth (fun W hW => ?_) hX
  · refine stG_Bdp_mono (mul_le_mul_of_nonneg_right ?_ (stG_A_pos (q := E.q) ρ0 _ X).le) this
    rw [mul_assoc (2 ^ 16 : ℝ) ((2 ^ 16 * C) ^ 2)]
    exact mul_le_mul_of_nonneg_left (stH_rp32 (by linarith) (by positivity)) (by norm_num)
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
end Rg
