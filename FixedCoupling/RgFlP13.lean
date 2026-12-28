import FixedCoupling.RgFlP11
import FixedCoupling.RgFlP12
/-! # Package PROD, part 13: one step for the numbers -/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]

/-- The conclusions for the linear flow at one scale. -/
structure flP_Lin (C0 g L Λ a4 a2 S S' τ κ R n R' n' : ℝ) (d e d' e' : ℂ) : Prop where
  lR : R' ≤ L * R + C0 * (g * (Λ * ‖d‖ + R) + n)
  ln : n' ≤ 1 / 32 * n + C0 * g ^ 2 * (Λ * ‖d‖ + R)
  l2 : ‖d' - d‖ * Λ ≤ C0 * (g * (Λ * ‖d‖ + R) + n + R)
  m4 : ‖e' - (e - 8 * a4 * (S' - S) * d)‖ ≤ C0 * (g * R + g ^ 2 * (Λ * ‖d‖ + R) + n)
  m2 : ‖d' - (d + 6 * τ * e + (-12 * a4 * κ - 4 * (a2 + 6 * τ * a4) * S' + 4 * a2 * S + 48 * τ * a4 * S) * d)‖ * Λ ≤
    C0 * (g * R + g ^ 2 * (Λ * ‖d‖ + R) + n)

variable {q : st_Prm} {g gp C τ : ℝ} {w Γ : st_Cov L N} {γ : ℂ} {V : st_Pot L N} {K : st_Act L N j} {f f' : norm_Site 4 (L ^ N) → ℝ}
theorem flP_EV (h : flP_Cv w Γ f f' τ) (v : st_Pot L N) (x) :
    (∀ S, S ≠ one → S ≠ two → st_EV Γ v x S = v x S) ∧ st_EV Γ v x two = v x two + 6 * τ * v x four := by
  have hM : 3 ≤ L ^ N := by have := h.M; omega
  rw [stA_EV_eq x hM h.psd]
  refine ⟨fun S h1 h2 => stA_hV_other _ _ _ _ _ h1 h2, ?_⟩
  rw [stA_hV_two, h.τ]; push_cast; ring

theorem flP_sc1 {w C g c X n NV Nv : ℝ} {z p1 p2 : ℂ} (w0 : 0 ≤ w) (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) (hX : 0 ≤ X) (hn : 0 ≤ n) (c1 : 1 ≤ c) (hNv : 0 ≤ Nv)
    (hNV : 0 ≤ NV)
    (s : w * ‖z + (p1 + p2)‖ ≤ C * (g ^ 2 * Nv + n)) (t1 : w * ‖p1‖ ≤ C * NV * Nv) (t2 : w * ‖p2‖ ≤ C * Nv * NV) (hV : NV ≤ C * g) (hv : Nv ≤ c * X) :
    w * ‖z‖ ≤ c * (C + 2 * C ^ 2) * (g * X + n) := by
  have C0 : 0 < C := by linarith
  have z1 : C * NV * Nv ≤ C * (C * g) * (c * X) := by gcongr
  have z3 : g ^ 2 * Nv ≤ g * (c * X) := by
    have : g ^ 2 ≤ g := by nlinarith
    gcongr
  have z4 : ‖z‖ ≤ ‖z + (p1 + p2)‖ + (‖p1‖ + ‖p2‖) := by
    have a := norm_sub_le (z + (p1 + p2)) (p1 + p2)
    rw [add_sub_cancel_right] at a
    exact a.trans (add_le_add le_rfl (norm_add_le _ _))
  have z5 := mul_le_mul_of_nonneg_left z4 w0
  have z6 := mul_le_mul_of_nonneg_left z3 C0.le
  have z7 : 0 ≤ (C + 2 * C ^ 2) * n := by positivity
  have z8 : (C + 2 * C ^ 2) * n ≤ c * ((C + 2 * C ^ 2) * n) := le_mul_of_one_le_left z7 c1
  have z9 : 0 ≤ C ^ 2 * n := by positivity
  linarith

theorem flP_sc2 {w C g c X n R NV Nv C0 : ℝ} {z d p1 p2 q1 q2 t1 t2 : ℂ} (w0 : 0 ≤ w) (hC : 1 ≤ C) (hg : 0 < g) (hX : 0 ≤ X) (hn : 0 ≤ n) (hR : 0 ≤ R)
    (g1 : C + 2 * C ^ 2 ≤ C0) (g5 : C * c ≤ C0)
    (s : w * ‖z + (p1 + p2)‖ ≤ C * (g ^ 2 * Nv + n)) (e1 : p1 = d * t1 + q1) (e2 : p2 = d * t2 + q2) (h1 : w * ‖q1‖ ≤ C * NV * R) (h2 : w * ‖q2‖ ≤ C * R * NV)
    (hV : NV ≤ C * g) (hv : Nv ≤ c * X) : w * ‖z + d * (t1 + t2)‖ ≤ C0 * (g * R + g ^ 2 * X + n) := by
  have c0 : 0 < C := by linarith
  have z1 : C * NV * R ≤ C * (C * g) * R := by gcongr
  have z3 : C * (g ^ 2 * Nv + n) ≤ C * (g ^ 2 * (c * X) + n) := by gcongr
  have z4 : ‖z + d * (t1 + t2)‖ ≤ ‖z + (p1 + p2)‖ + (‖q1‖ + ‖q2‖) := by
    have a := norm_sub_le (z + (p1 + p2)) (q1 + q2)
    refine (le_of_eq ?_).trans (a.trans (add_le_add le_rfl (norm_add_le _ _)))
    congr 1; rw [e1, e2]; ring
  have z5 := mul_le_mul_of_nonneg_left z4 w0
  have cc : 0 ≤ C ^ 2 := by positivity
  have y1 : 0 ≤ g * R := by positivity
  have y2 : 0 ≤ g ^ 2 * X := by positivity
  have y3 : 2 * C ^ 2 * (g * R) ≤ C0 * (g * R) := mul_le_mul_of_nonneg_right (by linarith) y1
  have y4 : C * c * (g ^ 2 * X) ≤ C0 * (g ^ 2 * X) := mul_le_mul_of_nonneg_right g5 y2
  have y5 : C * n ≤ C0 * n := mul_le_mul_of_nonneg_right (by linarith) hn
  linarith

/-- The two bounds of the derivative. -/
structure flP_Two (L C0 A g : ℝ) (l : ℝ≥0) (Λ : ℝ) (j : ℕ) (Ln : ℕ) (R n c C : ℝ) (v' Ev PT : sY_Idx 4 → ℂ) (d e : ℂ) : Prop where
  R0 : 0 ≤ R
  c1 : 1 ≤ c
  A0 : 0 ≤ A
  g2 : c * (C + 2 * C ^ 2) ≤ C0
  g3 : L * (c * (C + 2 * C ^ 2)) ≤ C0
  g4 : c * (C + 2 * C ^ 2) + 6 * A ≤ C0
  g5 : C * c ≤ C0
  w4 : 1 ≤ st_w Ln j l four
  w2 : Λ ≤ st_w Ln j l two
  hee : ‖e‖ ≤ R
  b1 : ∀ S, S ≠ one → st_w Ln j l S * ‖v' S - Ev S‖ ≤ c * (C + 2 * C ^ 2) * (g * (Λ * ‖d‖ + R) + n)
  b2 : ∀ S, S ≠ one → st_w Ln j l S * ‖v' S - Ev S + d * PT S‖ ≤ C0 * (g * R + g ^ 2 * (Λ * ‖d‖ + R) + n)

set_option maxHeartbeats 1600000 in
theorem flP_two (hl : 1 ≤ (q.l₀ : ℝ)) (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) (H : flP_Pk q g gp C w Γ γ V K) {A : ℝ}
    (hτ : |τ| * ((L : ℝ) ^ 2) ^ j ≤ A) {v : st_Pot L N} {k : st_Act L N j} (hv : ∀ x, v x = v 0) (hk : flB_P q g k)
    {C0 : ℝ} (hC0 : L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) + 6 * A ≤ C0) :
    flP_Two L C0 A g (mom_l q.l₀ L j) (((L : ℝ) ^ 2) ^ j) j L (st_nV j (mom_l q.l₀ L j) (flP_rest v)) (st_nK q 1 g k).toReal (2 * (q.l₀ : ℝ) ^ 2) C
      (flB_dV w Γ γ V K v k 0) (st_EV Γ v 0) ((st_PPb w Γ V (crS_V 0 1 0 0) + st_PPb w Γ (crS_V 0 1 0 0) V) 0) (v 0 two) (v 0 four) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  set l := mom_l q.l₀ L j with hl'
  have hl0 : (0:ℝ) ≤ (l : ℝ) := NNReal.coe_nonneg _
  set n := (st_nK q 1 g k).toReal with hn
  have n0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hkn : st_nK q 1 g k ≤ ENNReal.ofReal n := (ENNReal.ofReal_toReal hk.2).ge
  set R := st_nV j l (flP_rest v) with hR
  have R0 : 0 ≤ R := stD_nV_nonneg _ _ _
  set Λ := ((L : ℝ) ^ 2) ^ j with hΛd
  have hΛ : 0 < Λ := by positivity
  set d := v 0 two with hd
  set e := v 0 four with he
  set v' := flB_dV w Γ γ V K v k with hv'
  set c := 2 * (q.l₀ : ℝ) ^ 2 with hc
  have l2 : 1 ≤ (q.l₀ : ℝ) ^ 2 := one_le_pow₀ hl
  have c1 : 1 ≤ c := by linarith
  set X := Λ * ‖d‖ + R with hX
  have X0 : 0 ≤ X := by positivity
  have nv : st_nV j l v ≤ c * X := flP_nv hv hl
  have nn := fun A : st_Pot L N => stD_nV_nonneg j l A
  have DV := H.DV v k n hk.1 n0 hkn
  have co : ∀ (A : st_Pot L N) S, st_w L j l S * ‖A 0 S‖ ≤ st_nV j l A := fun A S => stD_coef j hl0 A 0 S
  have w4 : 1 ≤ st_w L j l four := by
    rw [flP_w4]; have : 1 ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl
    linarith
  have w2 : Λ ≤ st_w L j l two := by rw [flP_w2]; exact le_mul_of_one_le_left hΛ.le (by linarith)
  have w4' : ∀ z : ℂ, ‖z‖ ≤ st_w L j l four * ‖z‖ := fun z => le_mul_of_one_le_left (norm_nonneg z) w4
  have w2' : ∀ z : ℂ, ‖z‖ * Λ ≤ st_w L j l two * ‖z‖ := fun z => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right w2 (norm_nonneg z)
  have A0 : 0 ≤ A := le_trans (by positivity) hτ
  have cc : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have big : C + 2 * C ^ 2 ≤ C0 ∧ c * (C + 2 * C ^ 2) ≤ C0 ∧ L * (c * (C + 2 * C ^ 2)) ≤ C0 ∧ c * (C + 2 * C ^ 2) + 6 * A ≤ C0 := by
    have p : 0 ≤ C + 2 * C ^ 2 := by positivity
    have p1 : C + 2 * C ^ 2 ≤ c * (C + 2 * C ^ 2) := le_mul_of_one_le_left p c1
    have p2 : c * (C + 2 * C ^ 2) ≤ L * (c * (C + 2 * C ^ 2)) := le_mul_of_one_le_left (by positivity) hL
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨g1, g2, g3, g4⟩ := big
  have g5 : C * c ≤ C0 := by have : 0 ≤ c * (2 * C ^ 2) := by positivity
                             linarith
  have g6 : C ≤ C0 := by linarith
  have hee : ‖e‖ ≤ R := (w4' e).trans (by have := co (flP_rest v) four; simpa [flP_rest] using this)
  have w0 := fun S => stD_w_nonneg L j hl0 S
  refine ⟨R0, c1, A0, g2, g3, g4, g5, w4, w2, hee, fun S hS => ?_, fun S hS => ?_⟩
  · have s := (co _ S).trans DV
    simp only [st_drop, hS, ite_false] at s
    exact flP_sc1 (w0 S) hC hg hg1 X0 n0 c1 (nn _) (nn _) s ((co _ S).trans (H.PP V v)) ((co _ S).trans (H.PP v V)) H.nV nv
  · have s := (co _ S).trans DV
    simp only [st_drop, hS, ite_false] at s
    have sp : v = d • (crS_V 0 1 0 0 : st_Pot L N) + flP_rest v := flP_split hv
    have e1 : st_PPb w Γ V v 0 S = d * st_PPb w Γ V (crS_V 0 1 0 0) 0 S + st_PPb w Γ V (flP_rest v) 0 S := by
      have := congrFun (congrFun (H.b2 d (crS_V 0 1 0 0) (flP_rest v) V) 0) S
      rw [← sp] at this; exact this
    have e2 : st_PPb w Γ v V 0 S = d * st_PPb w Γ (crS_V 0 1 0 0) V 0 S + st_PPb w Γ (flP_rest v) V 0 S := by
      have := congrFun (congrFun (H.b1 d (crS_V 0 1 0 0) (flP_rest v) V) 0) S
      rw [← sp] at this; exact this
    exact flP_sc2 (w0 S) hC hg X0 n0 R0 g1 g5 s e1 e2 ((co _ S).trans (H.PP V (flP_rest v))) ((co _ S).trans (H.PP (flP_rest v) V)) H.nV nv

set_option maxHeartbeats 1000000 in
theorem flP_lin (hl : 1 ≤ (q.l₀ : ℝ)) (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) (H : flP_Pk q g gp C w Γ γ V K) (h : flP_Cv w Γ f f' τ) {a4 a2 b A : ℝ}
    (hV : V = crS_V a4 a2 b 0) (hτ : |τ| * ((L : ℝ) ^ 2) ^ j ≤ A) {v : st_Pot L N} {k : st_Act L N j} (hv : ∀ x, v x = v 0) (hk : flB_P q g k) (hs : flP_SK k)
    {C0 : ℝ} (hC0 : L * (2 * (q.l₀ : ℝ) ^ 2 * (C + 2 * C ^ 2)) + 6 * A ≤ C0) :
    flP_Lin C0 g L (((L : ℝ) ^ 2) ^ j) a4 a2 (∑ z, f z) (∑ z, f' z) τ (∑ z, f' z ^ 2 - ∑ z, f z ^ 2)
      (st_nV j (mom_l q.l₀ L j) (flP_rest v)) (st_nK q 1 g k).toReal (st_nV (j + 1) (mom_l q.l₀ L (j + 1)) (flP_rest (flB_dV w Γ γ V K v k)))
      (st_nK q 1 gp (flB_dK w Γ γ V K v k)).toReal (v 0 two) (v 0 four) (flB_dV w Γ γ V K v k 0 two) (flB_dV w Γ γ V K v k 0 four) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  obtain ⟨R0, c1, A0, g2, g3, g4, g5, w4, w2, hee, b1, b2⟩ := flP_two (γ := γ) (K := K) (C := C) hl hC hg hg1 H hτ hv hk hC0
  have hE := flP_EV h v 0
  have vc := (H.cst v k hv hk hs).1
  have hT := flP_PL h (fun A B D => by simpa using H.b1 1 A B D) (fun A B D => by simpa using H.b2 1 B D A) a4 a2 b 0
  rw [← hV] at hT
  have nv : st_nV j (mom_l q.l₀ L j) v ≤ _ := flP_nv hv hl
  set l := mom_l q.l₀ L j with hl'
  have hl0 : (0:ℝ) ≤ (l : ℝ) := NNReal.coe_nonneg _
  set n := (st_nK q 1 g k).toReal with hn
  have n0 : 0 ≤ n := ENNReal.toReal_nonneg
  set R := st_nV j l (flP_rest v) with hR
  set Λ := ((L : ℝ) ^ 2) ^ j with hΛd
  have hΛ : 0 < Λ := by positivity
  set d := v 0 two with hd
  set e := v 0 four with he
  set v' := flB_dV w Γ γ V K v k with hv'
  set c := 2 * (q.l₀ : ℝ) ^ 2 with hc
  set X := Λ * ‖d‖ + R with hX
  have X0 : 0 ≤ X := by positivity
  have nn := fun A : st_Pot L N => stD_nV_nonneg j l A
  have co : ∀ (A : st_Pot L N) S, st_w L j l S * ‖A 0 S‖ ≤ st_nV j l A := fun A S => stD_coef j hl0 A 0 S
  have w0 := fun S => stD_w_nonneg L j hl0 S
  have w4' : ∀ z : ℂ, ‖z‖ ≤ st_w L j l four * ‖z‖ := fun z => le_mul_of_one_le_left (norm_nonneg z) w4
  have w2' : ∀ z : ℂ, ‖z‖ * Λ ≤ st_w L j l two * ‖z‖ := fun z => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right w2 (norm_nonneg z)
  have p0 : 0 ≤ c * (C + 2 * C ^ 2) := by positivity
  have C00 : 0 ≤ C0 := p0.trans g2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have p : 0 ≤ C0 * (g * X + n) := mul_nonneg C00 (by positivity)
    refine stD_nV_le (NNReal.coe_nonneg _) (by positivity) fun x S => ?_
    by_cases h2 : S = two
    · simp only [flP_rest, h2, ite_true, norm_zero, mul_zero]; positivity
    by_cases h1 : S = one
    · subst h1
      have : v' x one = 0 := by
        have hz : (fun (V : st_Pot L N) (K : st_Act L N j) => st_oV w Γ γ V K x one) = fun _ _ => 0 := by funext V K; exact flB_oV_one _ _ _ _ _ _
        show flB_D (fun V K => st_oV w Γ γ V K x one) V K v k = 0
        rw [hz]
        have := (flB_dir (P := fun _ => True) (F := fun (_ : st_Pot L N) (_ : st_Act L N j) => (0:ℂ)) (V := V) (K := K) (fun _ _ _ _ _ => analyticAt_const) (v := v) (k := k) trivial)
        exact this.unique (hasDerivAt_const _ _)
      simp only [flP_rest, this, reduceCtorEq, ite_false, norm_zero, mul_zero]; positivity
    simp only [flP_rest, h2, ite_false]
    rw [vc x]
    have t : ‖v' 0 S‖ ≤ ‖v 0 S‖ + ‖v' 0 S - st_EV Γ v 0 S‖ := by
      rw [← hE.1 S h1 h2]; exact norm_le_norm_add_norm_sub' _ _
    have r1 : st_w L j l S * ‖v 0 S‖ ≤ R := by have := co (flP_rest v) S; simpa [flP_rest, h2] using this
    calc _ ≤ L * st_w L j l S * (‖v 0 S‖ + ‖v' 0 S - st_EV Γ v 0 S‖) := mul_le_mul (flP_w_up h1 h2) t (norm_nonneg _) (mul_nonneg (by linarith) (w0 S))
      _ = L * (st_w L j l S * ‖v 0 S‖ + st_w L j l S * ‖v' 0 S - st_EV Γ v 0 S‖) := by ring
      _ ≤ L * (R + c * (C + 2 * C ^ 2) * (g * X + n)) := mul_le_mul_of_nonneg_left (add_le_add r1 (b1 S h1)) (by linarith)
      _ = L * R + L * (c * (C + 2 * C ^ 2)) * (g * X + n) := by ring
      _ ≤ _ := by gcongr
  · have := (H.DK v k hk).2
    have hn' : (st_nK q 1 gp (flB_dK w Γ γ V K v k)).toReal ≤ 1 / 32 * n + C * g ^ 2 * st_nV j l v := by
      refine ENNReal.toReal_le_of_le_ofReal (by have := nn v; positivity) (this.trans (le_of_eq ?_))
      rw [ENNReal.ofReal_add (by positivity) (by have := nn v; positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 32), hn, ENNReal.ofReal_toReal hk.2]
    refine hn'.trans ?_
    have y2 : 0 ≤ g ^ 2 * X := by positivity
    have y4 : C * c * (g ^ 2 * X) ≤ C0 * (g ^ 2 * X) := mul_le_mul_of_nonneg_right g5 y2
    have y5 : C * g ^ 2 * st_nV j l v ≤ C * g ^ 2 * (c * X) := by gcongr
    linarith
  · have s := (w2' _).trans (b1 two (by simp))
    have t : ‖v' 0 two - d‖ ≤ ‖v' 0 two - st_EV Γ v 0 two‖ + 6 * |τ| * ‖e‖ := by
      have : v' 0 two - d = (v' 0 two - st_EV Γ v 0 two) + 6 * τ * e := by rw [hE.2]; ring
      rw [this]; refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(6:ℂ)‖ = 6 by norm_num]
    have t2 : 6 * |τ| * ‖e‖ * Λ ≤ 6 * A * R := by
      calc _ = 6 * (|τ| * Λ) * ‖e‖ := by ring
        _ ≤ _ := by gcongr
    have t3 := mul_le_mul_of_nonneg_right t hΛ.le
    have t4 : c * (C + 2 * C ^ 2) * (g * X + n) ≤ C0 * (g * X + n) := by gcongr
    have t5 : 6 * A * R ≤ C0 * R := by gcongr; linarith
    linarith
  · have s := (w4' _).trans (b2 four (by simp))
    refine (le_of_eq ?_).trans s
    congr 1; rw [hE.1 four (by simp) (by simp), hT.1]; push_cast; ring
  · have s := (w2' _).trans (b2 two (by simp))
    refine (le_of_eq ?_).trans s
    congr 2; rw [hE.2, hT.2]; push_cast; ring

/-- The background. -/
theorem flP_bgst (hl : 1 ≤ (q.l₀ : ℝ)) (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) (H : flP_Pk q g gp C w Γ γ V K) (h : flP_Cv w Γ f f' τ) {a4 a2 b : ℝ}
    (hV : V = crS_V a4 a2 b 0) {a4' a2' : ℝ} (h4 : st_oV w Γ γ V K 0 four = a4') (h2 : st_oV w Γ γ V K 0 two = a2') :
    |a4' - (a4 - 36 * a4 ^ 2 * (∑ z, f' z ^ 2 - ∑ z, f z ^ 2) - 8 * a4 * (a2 + 6 * τ * a4) * ∑ z, f' z + 8 * a4 * a2 * ∑ z, f z)| ≤ C * g ^ 3 ∧
    |a2' - (a2 + 6 * τ * a4)| * ((L : ℝ) ^ 2) ^ j ≤ (C + C ^ 3) * g ^ 2 := by
  set l := mom_l q.l₀ L j with hl'
  have hl0 : (0:ℝ) ≤ (l : ℝ) := NNReal.coe_nonneg _
  have l2 : 1 ≤ (q.l₀ : ℝ) ^ 2 := one_le_pow₀ hl
  set Λ := ((L : ℝ) ^ 2) ^ j with hΛd
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hΛ : 0 < Λ := by positivity
  have nr : ∀ x : ℝ, |x| = ‖(x : ℂ)‖ := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
  have co : ∀ (A : st_Pot L N) S, st_w L j l S * ‖A 0 S‖ ≤ st_nV j l A := fun A S => stD_coef j hl0 A 0 S
  have w4 : 1 ≤ st_w L j l four := by
    rw [flP_w4]; have : 1 ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl
    linarith
  have w2 : Λ ≤ st_w L j l two := by rw [flP_w2]; exact le_mul_of_one_le_left hΛ.le (by linarith)
  obtain ⟨Rr, -, P⟩ := flP_PP h a4 a2 b
  rw [← hV] at P
  have hE := flP_EV h V 0
  have v4 : V 0 four = a4 := by rw [hV]; rfl
  have v2 : V 0 two = a2 := by rw [hV]; rfl
  constructor
  · have s := (co _ four).trans H.oV
    simp only [st_drop, reduceCtorEq, ite_false, st_gN, add_zero] at s
    rw [hE.1 four (by simp) (by simp), (P 0).1, h4, v4] at s
    refine le_trans ?_ ((le_mul_of_one_le_left (norm_nonneg _) w4).trans s)
    rw [nr]; refine le_of_eq (congrArg _ ?_); push_cast; ring
  · have s := (co _ two).trans H.oV
    simp only [st_drop, reduceCtorEq, ite_false, st_gN, add_zero] at s
    rw [hE.2, h2, v4, v2] at s
    have t := (co _ two).trans (H.PP V V)
    have nV := H.nV
    have n0 := stD_nV_nonneg j l V
    have t' : C * st_nV j l V * st_nV j l V ≤ C * (C * g) * (C * g) := by gcongr
    have u : |a2' - (a2 + 6 * τ * a4)| ≤ ‖(a2' : ℂ) - (a2 + 6 * τ * a4) + st_PPb w Γ V V 0 two‖ + ‖st_PPb w Γ V V 0 two‖ := by
      have := norm_sub_le ((a2' : ℂ) - (a2 + 6 * τ * a4) + st_PPb w Γ V V 0 two) (st_PPb w Γ V V 0 two)
      rw [add_sub_cancel_right] at this
      rw [nr]; push_cast; exact this
    have u1 := mul_le_mul_of_nonneg_left u (hΛ.le.trans w2)
    have u2 := mul_le_mul_of_nonneg_right w2 (abs_nonneg (a2' - (a2 + 6 * τ * a4)))
    have g3 : C * g ^ 3 ≤ C * g ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hg1 (by norm_num)) (by linarith)
    linarith
end Rg
