import FixedCoupling.RgStH8g
/-!
# Package 8, file 8h: 8h from 8g
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_Ok_c (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) : ({ E with c := C } : st_Env).Ok := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ := hE
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, hC, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩
/-- `c ≤ C` and the bounds of `Lin V k` with `C`. -/
def stH_PL (E : st_Env) (C : ℝ) : Prop := E.c ≤ C ∧ (1 ≤ E.j → ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → E.Gd E.c V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → st_Adm (E.Lin V k) ∧
    ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (E.Lin V k X))
theorem stH_PL_lvl (h8l : Spec8l) : st_lvl1 stH_PL := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ c C => max c C) (fun _ _ _ _ _ _ _ c C h => h.trans (le_max_right _ _)) ?_ h8l
  intro E hE C hC F
  refine ⟨le_max_left _ _, fun hj V hV hG k hk hn => ?_⟩
  obtain ⟨a, b⟩ := F hj V hV hG k hk hn
  refine ⟨a, fun X hX s φ => (b X hX s φ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have u := stH_lam_nn hE s zero_le_one
  have v : 0 ≤ st_A E.q (1 - 1 / 2500) X := (stH_A_pos hE.ρ0 _ _).le
  have w : 0 ≤ E.R s 1 X φ := (stH_R_pos s 1 X φ).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) u) v) w
theorem stH_Bdp_C (hE : E.Ok) {s : Bool} {C C' y a q : ℝ} (h : C ≤ C') (hy : 0 ≤ y) {X : Finset E.Bp} {F : E.Fn} (H : E.Bdp s (C * y * st_A E.q a X) q X F) :
    E.Bdp s (C' * y * st_A E.q a X) q X F :=
  stG_Bdp_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hy) (stG_A_pos hE.ρ0 a X).le) H
theorem stH_Dt_lvl (h2h : Spec2h) (h4j : Spec4j) (h4k : Spec4k) (h4l : Spec4l) (h5g : Spec5g) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b) (h7e : Spec7e) (h7f : Spec7f)
    (h7g : Spec7g) (h7h : Spec7h) (h8b : Spec8b) : st_lvl3 fun E C => ∀ γ, stH_Dt E C γ := by
  have a := st_lvl23 (st_lvlR2 (st_lvlR_and (stH_7g' h2h h4j h6f h6g h7b h7e h7f) (st_lvlR_and (stH_7h' h4j h6f h6g h7b h7g) (stH_7i' h4k h4l h5g h6f h6g h7b h7h))))
  refine st_lvl3_imp ?_ (st_lvl3_and stH_hl_lvl (st_lvl3_and h7b (st_lvl3_and h8b a)))
  rintro E hE C hC ⟨⟨_, _, _, F1⟩, _, _, m0, ⟨_, _, _, F2⟩, _, _, m1, ⟨_, _, _, F3⟩, D, d1, d2, ⟨C₁, c1, c1', F4⟩, C₂, c2, c2', ⟨C₃, c3, c3', F5⟩, C₄, c4, c4', F6⟩ γ
  have k1 : C₁ ≤ C := c1'.trans (d2.trans (m1.trans m0))
  have k3 : C₃ ≤ C := c3'.trans (c2'.trans (d2.trans (m1.trans m0)))
  have k4 : C₄ ≤ C := c4'.trans (c2'.trans (d2.trans (m1.trans m0)))
  have x0 : ∀ s (l : ℝ), 0 ≤ l → 0 ≤ (E.ep s ^ 3 + E.lam s l) ^ (3 / 2 : ℝ) := fun s l hl => by
    have := (stG_ep_pos hE s).le; have := stG_lam_nonneg hE s hl; positivity
  refine ⟨F1, fun V k l r hV hk ha X hX φ => ?_, fun l A k hA hk => ?_, fun l A k hA hk X hX s => ?_, fun l A k hA hk X hX s => ?_, fun l A k hA hk X hX s => ?_⟩
  · exact (F3 1 {z | ∀ i, ‖z i‖ < r} l γ (fun _ => V) (fun z => k (z 0)) (stH_poly_open _) (fun z hz => ⟨hV, hk _ (hz 0)⟩) (fun x S => analyticOnNhd_const) ha X hX φ).1
  · exact h6g E hE γ A k hk.adm fun X Y W _ hY hW => F2 l γ A k hA hk X Y W hY hW
  · refine stH_Bdp_C hE k1 ?_ (F4 l γ A k hA hk X hX s)
    have := (stG_ep_pos hE s).le; have := stG_lam_nonneg hE s hk.l0; positivity
  · exact stH_Bdp_C hE k3 (x0 s l hk.l0) (F5 l γ A k hA hk X hX s)
  · exact stH_Bdp_C hE k4 (x0 s l hk.l0) (F6 l γ A k hA hk X hX s)
/-- Maps 4 to 6 do not change the linear part, up to `λ_h/L`. -/
theorem stH_err (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h6f : Spec6f) (h8l : Spec8l) (hD : st_lvl3 fun E C => ∀ γ, stH_Dt E C γ) :
    st_lvl3 fun E _ => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), E.Vok E.c γ V → st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V →
      ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → stH_Er E γ V (E.Lin V k) := by
  refine st_lvl3_imp ?_ (st_lvl13_chain (stH_PL_lvl h8l) (st_lvl3_g stH_dh stH_dh_pos hD))
  rintro E hE C hC ⟨C₁, c1, ⟨F0, F1⟩, F2, hg⟩ hj γ V hV hD k hk hn
  obtain ⟨a, b⟩ := F1 hj V hD hV.a k hk hn
  have := (F2 γ).er h1a h1g h2a h2e h6f (stH_Ok_c hE c1) hj hC hg (V := V) ((st_Vok_c (E := E) C₁).2 (st_Vok_mono hE F0 hV)) (F := E.Lin V k) a b
  exact ⟨this.adm, this.s4, this.s5, this.sK, this.s6⟩
/-- The bound of the derivative of `K₊` from that of `K⁽³⁾`, before the gluing. -/
theorem stH_Er.bd (hE : E.Ok) {γ : ℂ} {V : E.Pot} (hV : E.Vok E.c γ V) {F : E.Act} (H : stH_Er E γ V F) {C : ℝ} (hC : 1 ≤ C)
    (h3 : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.f3 V) F X) ∧ ∀ s, E.Bdp s (C * (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (stH_d (E.f3 V) F X))
    (h4l : ∀ (X : Finset E.Bp) (F : E.Fn), ContDiff ℝ ∞ F → ∀ (s : Bool) (M : ℝ), 0 ≤ M → E.Bdp s M (1 / 2) X F →
      E.Bdp s (M * 2 ^ X.card) 1 X (fun φ => Complex.exp (st_VX (st_cst (E.fU V) + st_gN γ) (st_sites X) φ) * F φ))
    (hρ : 2 ≤ E.q.ρ ^ (-(1 / 6250) : ℝ)) : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.fp γ V) F X) ∧
      ∀ s, E.Bdp s (2 ^ 16 * (C + 3) * ((E.L : ℝ)⁻¹ * E.lam s 1) * st_A E.q (1 + 1 / 10000) X) 1 X (stH_d (E.fp γ V) F X) := by
  intro X hX
  have ρ0 := hE.ρ0
  have wA := fun a => (stG_A_pos (q := E.q) ρ0 a X).le
  have y0 : ∀ s, 0 ≤ (E.L : ℝ)⁻¹ * E.lam s 1 := fun s => mul_nonneg (by positivity) (stH_lam_nn hE s zero_le_one)
  obtain ⟨a3, b3⟩ := h3 X hX
  obtain ⟨a4, b4⟩ := H.s4 X hX
  obtain ⟨a5, b5⟩ := H.s5 X hX
  obtain ⟨a6, b6⟩ := H.s6 X hX
  have e5 : stH_d (E.f5 V) F X = stH_d (E.f3 V) F X + (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X) + (stH_d (E.f5 V) F X - stH_d (E.f4 V) F X) := by ring
  have a34 : ContDiff ℝ ∞ (stH_d (E.f3 V) F X + (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X)) := a3.add a4
  have s5 : ContDiff ℝ ∞ (stH_d (E.f5 V) F X) := by rw [e5]; exact (a3.add a4).add a5
  have B5 : ∀ s, E.Bdp s ((C + 2) * ((E.L : ℝ)⁻¹ * E.lam s 1) * st_A E.q (1 + 1 / 3125) X) (1 / 2) X (stH_d (E.f5 V) F X) := fun s => by
    have w1 := wA (1 + 1 / 1250); have w2 := wA (1 + 1 / 1875); have w3 := wA (1 + 1 / 3125); have y := y0 s
    have u1 := stG_A_anti hE (show (1 + 1 / 3125 : ℝ) ≤ 1 + 1 / 1250 by norm_num) X
    have u2 := stG_A_anti hE (show (1 + 1 / 3125 : ℝ) ≤ 1 + 1 / 1875 by norm_num) X
    have z1 : 0 ≤ C * (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1250) X := by
      rw [mul_assoc C]; positivity
    have := stG_Bdp_add a34 a5 (add_nonneg z1 (mul_nonneg y w2)) (mul_nonneg y w3) (stG_Bdp_add a3 a4 z1 (mul_nonneg y w2) (b3 s) (b4 s)) (b5 s)
    rw [← e5] at this
    refine stG_Bdp_mono ?_ this
    rw [mul_assoc C]
    calc _ ≤ C * ((E.L : ℝ)⁻¹ * E.lam s 1) * st_A E.q (1 + 1 / 3125) X + (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 3125) X + (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 3125) X := by gcongr
      _ = _ := by ring
  have eK : stH_d (E.fKt γ V) F X = fun φ => Complex.exp (st_VX (st_cst (E.fU V) + st_gN γ) (st_sites X) φ) * stH_d (E.f5 V) F X φ := funext (H.sK X)
  have sK : ContDiff ℝ ∞ (stH_d (E.fKt γ V) F X) := by rw [eK]; exact ((stC_VX_contDiff _ _).cexp).mul s5
  have BK : ∀ s, E.Bdp s ((C + 2) * ((E.L : ℝ)⁻¹ * E.lam s 1) * (2 ^ 16 * st_A E.q (1 + 1 / 10000) X)) 1 X (stH_d (E.fKt γ V) F X) := fun s => by
    have y := y0 s; have w3 := wA (1 + 1 / 3125)
    rw [eK]
    refine stG_Bdp_mono ?_ (h4l X _ s5 s _ (by positivity) (B5 s))
    have ab := bnd_lemma6_absorb (H := E.Gp) (E := 2) (b := 1 + 1 / 3125) (c := 1 / 6250) ρ0 (by norm_num) hρ hX
    rw [show (1 + 1 / 3125 - 1 / 6250 : ℝ) = 1 + 1 / 6250 by norm_num] at ab
    change (2 : ℝ) ^ X.card * st_A E.q (1 + 1 / 3125) X ≤ 2 ^ 16 * st_A E.q (1 + 1 / 6250) X at ab
    have u := stG_A_anti hE (show (1 + 1 / 10000 : ℝ) ≤ 1 + 1 / 6250 by norm_num) X
    calc _ = (C + 2) * ((E.L : ℝ)⁻¹ * E.lam s 1) * (2 ^ X.card * st_A E.q (1 + 1 / 3125) X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ab.trans (by gcongr)) (by positivity)
  have e6 : stH_d (E.fp γ V) F X = stH_d (E.fKt γ V) F X + (stH_d (E.fp γ V) F X - stH_d (E.fKt γ V) F X) := by ring
  refine ⟨by rw [e6]; exact sK.add a6, fun s => ?_⟩
  have y := y0 s; have w := wA (1 + 1 / 10000)
  have := stG_Bdp_add sK a6 (by positivity) (mul_nonneg y w) (BK s) (b6 s)
  rw [← e6] at this
  refine stG_Bdp_mono ?_ this
  have z : 0 ≤ (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 10000) X := mul_nonneg y w
  nlinarith
/-- The gluing of a bound of size `N λ_h`. -/
theorem stH_glue (hE : E.Ok) {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) {K : E.Actp} (hK : st_Adm K)
    (h5 : ∀ (X : Finset E.Bp) (F : E.Fn), ContDiff ℝ ∞ F → norm_Dep F (st_sq X) → ∀ M M' γ : ℝ, 0 ≤ M → 0 ≤ M' → 1 / 2 ≤ γ → γ ≤ 4 → E.Tp false F 0 ≤ ENNReal.ofReal M → E.Bap true M' γ X F →
      E.Bap false (C * (M + E.g ^ (19 / 8 : ℝ) * M')) γ X F)
    (h : ∀ X, Conn E.Gp X → ∀ s, E.Bdp s (N * E.lam s 1 * st_A E.q (1 + 1 / 10000) X) 1 X (K X)) : st_nK E.q 1 E.gp K ≤ ENNReal.ofReal (7 * C * N) := by
  have h0 := hE.g0; have g1 := hE.g1
  have gp0 : 0 ≤ E.gp := by linarith [hE.gp0]
  have eT : ∀ x : ℝ, 9 / 4 ≤ x → E.g ^ x * E.lam true 1 ≤ 1 := fun x hx => by
    simp only [st_Env.lam, ite_true, mul_one]
    rw [← Real.rpow_add h0]; exact Real.rpow_le_one h0.le g1 (by linarith)
  have lt0 := stH_lam_nn hE true zero_le_one
  have ktrue : ∀ X, Conn E.Gp X → E.Bap true (N * E.lam true 1 * st_A E.q (1 + 1 / 10000) X) 1 X (K X) := fun X hX => by
    have := h X hX true
    simp only [st_Env.Bdp, ite_true] at this; exact this
  refine stH_nK_a hE ((stG_nK_le hE (M := C * (N + N)) (M' := N * E.lam true 1) (by positivity) (by positivity) (fun X hX => ?_) ktrue).trans (ENNReal.ofReal_le_ofReal ?_))
  · have wA := (stG_A_pos (q := E.q) hE.ρ0 (1 + 1 / 10000) X).le
    have k0 := h X hX false
    simp only [st_Env.Bdp, Bool.false_eq_true, ite_false] at k0
    have := h5 X (K X) (hK.smooth X hX) (hK.dep X hX) _ _ 1 (by simp only [st_Env.lam]; positivity) (by positivity) (by norm_num) (by norm_num) k0 (ktrue X hX)
    intro φ
    refine (this φ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (stG_Rp_pos _ _ _ _ _).le))
    have u := eT (19 / 8) (by norm_num)
    have e : E.lam false 1 = 1 := rfl
    rw [e]
    calc C * (N * 1 * st_A E.q (1 + 1 / 10000) X + E.g ^ (19 / 8 : ℝ) * (N * E.lam true 1 * st_A E.q (1 + 1 / 10000) X))
        = C * (N + N * (E.g ^ (19 / 8 : ℝ) * E.lam true 1)) * st_A E.q (1 + 1 / 10000) X := by ring
      _ ≤ C * (N + N * 1) * st_A E.q (1 + 1 / 10000) X := by gcongr
      _ = _ := by ring
  · have u : E.gp ^ (9 / 4 : ℝ) ≤ 5 * E.g ^ (9 / 4 : ℝ) := by
      calc E.gp ^ (9 / 4 : ℝ) ≤ (2 * E.g) ^ (9 / 4 : ℝ) := Real.rpow_le_rpow gp0 hE.gp1 (by norm_num)
        _ = 2 ^ (9 / 4 : ℝ) * E.g ^ (9 / 4 : ℝ) := Real.mul_rpow (by norm_num) h0.le
        _ ≤ _ := by
          have : (2 : ℝ) ^ (9 / 4 : ℝ) ≤ 5 := by
            have h : ((2 : ℝ) ^ (9 / 4 : ℝ)) ^ 4 ≤ 5 ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
          gcongr
    have v := eT (9 / 4) le_rfl
    calc C * (N + N) + E.gp ^ (9 / 4 : ℝ) * (N * E.lam true 1) ≤ C * (N + N) + 5 * E.g ^ (9 / 4 : ℝ) * (N * E.lam true 1) := by gcongr
      _ = C * (N + N) + 5 * N * (E.g ^ (9 / 4 : ℝ) * E.lam true 1) := by ring
      _ ≤ C * (N + N) + 5 * N * 1 := by gcongr
      _ ≤ C * (N + N) + C * (5 * N * 1) := add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hC)
      _ = _ := by ring
/-- **8h.** -/
theorem st_8h (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h2h : Spec2h) (h4j : Spec4j) (h4k : Spec4k) (h4l : Spec4l) (h5g : Spec5g) (h6f : Spec6f) (h6g : Spec6g) (h7b : Spec7b)
    (h7e : Spec7e) (h7f : Spec7f) (h7g : Spec7g) (h7h : Spec7h) (h8b : Spec8b) (h8g : Spec8g) (h8l : Spec8l) : Spec8h := by
  have a := stH_err h1a h1g h2a h2e h6f h8l (stH_Dt_lvl h2h h4j h4k h4l h5g h6f h6g h7b h7e h7f h7g h7h h8b)
  have b : st_lvl3 fun E _ => 2 ≤ E.q.ρ ^ (-(1 / 6250) : ℝ) :=
    st_lvl3_imp (fun E _ C _ h => h.2) (st_lvl23 (st_lvl12 (stG_rho (fun _ _ => 2) (c := 1 / 6250) (by norm_num) st_lvl1_ok)))
  refine st_lvl0_mono (fun C => 7 * C * (2 ^ 16 * (C + 3))) (fun C h => ?_) ?_
    (st_lvl0_and (st_lvl0_and (st_lvl3_free a) (st_lvl3_free b)) (st_lvl0_and h8g (st_lvl0_and h4l h5g)))
  · nlinarith
  rintro E hE C hC ⟨⟨_, _, _, ⟨_, _, _, F1⟩, _, _, _, hρ⟩, C₀, c0, c0', ⟨C₁, c1, c1', F3⟩, C₂, c2, c2', ⟨_, _, _, F4⟩, C₃, c3, c3', F5⟩ hj γ V hV hD k hk hn
  have H := F1 hj γ V hV hD k hk hn
  have B := H.bd hE hV c1 (F3 hj γ V hV hD k hk hn) (fun X F hF s M hM h => (F4 γ V hV X F hF s M hM h).1) hρ
  have hA := H.adm fun X hX => (B X hX).1
  have hL : 0 ≤ (E.L : ℝ)⁻¹ := by positivity
  refine ⟨hA, (stH_glue hE c3 (N := 2 ^ 16 * (C₁ + 3) * (E.L : ℝ)⁻¹) (by positivity) hA F5 fun X hX s => stG_Bdp_mono (le_of_eq (by ring)) ((B X hX).2 s)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have k1 := c1'.trans c0'
  have k3 := c3'.trans (c2'.trans c0')
  calc 7 * C₃ * (2 ^ 16 * (C₁ + 3) * (E.L : ℝ)⁻¹) ≤ 7 * C * (2 ^ 16 * (C + 3) * (E.L : ℝ)⁻¹) := by gcongr
    _ = _ := by ring
end Rg
