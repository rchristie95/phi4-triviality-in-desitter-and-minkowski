import FixedCoupling.RgSmcC20
/-!
# Prop. A, part C21: the linear row: `lc = 2(1-τ) a³Ω³ + ϖ₂ U +` small
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- The part of `ϖ` that moves the number `𝖼`: clipped to `C a² Ω²/y^100`, and only for `|x| ≤ A`. -/
noncomputable def smc_ϖ2 (F : sm_Fam) (a c : ℝ) (ϖ : F.Site a → ℝ) (x : F.Site a) : ℝ := if F.nr a x ≤ sm_A a then max (-(c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100))) (min (c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100)) (ϖ x)) else 0
lemma smc_ϖ2_b {c : ℝ} (c0 : 0 ≤ c) (y0 : 0 < smb_y a) (ϖ : F.Site a → ℝ) (x : F.Site a) : |smc_ϖ2 F a c ϖ x| ≤ c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100) := by
  have : 0 ≤ c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100) := by positivity
  unfold smc_ϖ2
  split_ifs
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [abs_zero]; exact this
lemma smc_ϖ2_d {c : ℝ} (c0 : 0 ≤ c) (y0 : 0 < smb_y a) {ϖ : F.Site a → ℝ} {x : F.Site a} (h : |ϖ x| ≤ c * a ^ 2 * (1 / smb_y a ^ 200 + F.Om a x ^ 2 / smb_y a ^ 100)) :
    |ϖ x - smc_ϖ2 F a c ϖ x| ≤ c * a ^ 2 * (1 / smb_y a ^ 200 + (if sm_A a < F.nr a x then F.Om a x ^ 2 else 0) / smb_y a ^ 100) := by
  have b0 : 0 ≤ c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100) := by positivity
  have w0 : 0 ≤ c * a ^ 2 * (1 / smb_y a ^ 200) := by positivity
  rw [mul_add] at h
  rw [abs_le] at h
  unfold smc_ϖ2
  by_cases hx : F.nr a x ≤ sm_A a
  · rw [ite_eq_left hx, ite_eq_right (not_lt.2 hx), zero_div, add_zero, abs_le]
    set b := c * a ^ 2 * (F.Om a x ^ 2 / smb_y a ^ 100)
    rcases le_total b (ϖ x) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]; constructor <;> linarith
    · rw [min_eq_right h1]
      rcases le_total (-b) (ϖ x) with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith
  · rw [ite_eq_right hx, ite_eq_left (not_le.1 hx), sub_zero, abs_le, mul_add]; constructor <;> linarith

lemma smc_Yy.aL (Y : smc_Yy F K0 k Pl a t) : a ^ 2 ≤ 1 / bx_LL a ∧ bx_LL a ^ 3 / F.side a ^ 2 ≤ 1 / bx_LL a := by
  have l1 := Y.Z.l1; have a0 := Y.a0; have a1 := Y.Z.a1
  have l0 : 0 < bx_LL a := by linarith
  constructor
  · rw [le_div_iff₀ l0]
    have h : bx_LL a ≤ a⁻¹ := by
      have := Real.log_le_sub_one_of_pos (show 0 < a⁻¹ by positivity)
      have e : bx_LL a = Real.log a⁻¹ := by unfold bx_LL; simp
      linarith
    calc a ^ 2 * bx_LL a ≤ a ^ 2 * a⁻¹ := by gcongr
      _ = a := by field_simp
      _ ≤ 1 := a1
  · have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
    calc _ ≤ bx_LL a ^ 3 / (bx_LL a ^ 2) ^ 2 := by gcongr
      _ = _ := by field_simp

variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The coefficients of the linear row. -/
lemma smc_er (F : sm_Fam) (K0 M C Cd : ℝ) (k c' : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) → ∀ x,
      |smc_lc F a t ϖ zb g x - 2 * (1 - F.tau a t) * smb_hX F a x - smc_ϖ2 F a (C * (18 * F.L ^ 2 + 24 * F.Ct)) ϖ x * smc_U F a g x| ≤
        Cr * (a ^ 3 * (F.Om a x * smc_ζz F a x)) / smb_y a ^ 200 + Cr * (a ^ 3 * F.O3 a x) / smb_y a ^ 102 + Cr * (a ^ 3 * if 2 * √(bx_LL a) < F.nr a x then F.O3 a x else 0) + Cr * (a ^ 3 * if sm_A a < F.nr a x then F.O3 a x else 0) / smb_y a ^ 100 := by
  set cw := |C| * (18 * F.L ^ 2 + 24 * |F.Ct|) with hcw
  have cw0 : 0 ≤ cw := by positivity
  refine ⟨26 ^ 4 * |Cd| * (2 + |K0| + cw + 9 * |C|) + 3 * |Cd| * |K0| ^ 2 + 2 + cw * |Cd|, by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3 x
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0; have Ct0 := Y.B.Ct.le; have g0 := Y.Z.g0
  have ecw : C * (18 * F.L ^ 2 + 24 * F.Ct) = cw := by rw [hcw, abs_of_nonneg C0, abs_of_nonneg Ct0]
  have hϖ := X.ϖs x
  rw [ecw] at hϖ ⊢
  have Cd1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg C0, abs_of_nonneg (by linarith : 0 ≤ K0)]
  have w1 := Y.w1 X.y4
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  obtain ⟨τ0, τ1⟩ := Y.tau
  obtain ⟨aL, sL⟩ := Y.aL
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have eL := smb_y200 l1
  set Yy := smb_y a ^ 200 with hYy
  have Yy0 : 0 < Yy := by positivity
  set w := F.Om a x * smc_ζz F a x with hw
  have zz := smc_ζz0 (F := F) l0 x
  have w0 : 0 ≤ w := mul_nonneg o.le zz.1.le
  have K00 : 0 ≤ K0 := by linarith
  -- near the support
  have nw : F.nr a x ≤ 4 * √(bx_LL a) + 1 → F.Om a x ≤ 26 ^ 4 * w := fun h => by
    have h5 : 1 + F.nr a x ^ 2 / bx_LL a ≤ 26 := by
      have : F.nr a x ^ 2 / bx_LL a ≤ 25 := by
        rw [div_le_iff₀ l0, ← q2]
        have := pow_le_pow_left₀ (smb_nr0 x) (h.trans (show _ ≤ 5 * √(bx_LL a) by linarith)) 2
        linarith
      linarith
    have p : 0 < 1 + F.nr a x ^ 2 / bx_LL a := by have := smb_nr0 x; positivity
    have : 1 ≤ 26 ^ 4 * smc_ζz F a x := by
      unfold smc_ζz
      rw [← mul_pow]; refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, le_div_iff₀ p]; linarith
    calc _ = F.Om a x * 1 := (mul_one _).symm
      _ ≤ F.Om a x * (26 ^ 4 * smc_ζz F a x) := by gcongr
      _ = _ := by rw [hw]; ring
  set T1 := if 2 * √(bx_LL a) < F.nr a x then F.O3 a x else 0 with hT1
  set T2 := if sm_A a < F.nr a x then F.O3 a x else 0 with hT2
  have O30 := (smb_O3_pos x).le
  have T10 : 0 ≤ T1 := by rw [hT1]; split_ifs; exacts [O30, le_rfl]
  have T20 : 0 ≤ T2 := by rw [hT2]; split_ifs; exacts [O30, le_rfl]
  set U := smc_U F a g x with hU
  have bU := R.Ub x
  -- the five pieces
  have b1 : |a * smc_H g x - 2 * a ^ 3 * (g x * F.Om a x ^ 2)| ≤ a ^ 3 * (26 ^ 4 * w) * (Cd * 2 / Yy) := by
    by_cases h : F.nr a x ≤ 4 * √(bx_LL a)
    · have h1 := R.Hm x h
      rw [q2] at h1
      have e : a * smc_H g x - 2 * a ^ 3 * (g x * F.Om a x ^ 2) = a * (smc_H g x - 2 * a ^ 2 * (g x * F.Om a x ^ 2)) := by ring
      rw [e, abs_mul, abs_of_pos a0, eL]
      calc _ ≤ a * (Cd * (a ^ 2 * (1 / bx_LL a + (bx_LL a)⁻¹)) * F.Om a x) := mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) a0.le
        _ = a ^ 3 * F.Om a x * (Cd * 2 / bx_LL a) := by field_simp; ring
        _ ≤ _ := by gcongr; exact nw (by linarith)
    · push Not at h
      have : g x = 0 := by by_contra h0; have := g3 x h0; linarith
      rw [R.Hs x h, this]; simp; positivity
  have b2 : |(F.p a * F.tl a t x + a ^ 2 * (2 * F.tau a t * F.Om a x ^ 2)) * U| ≤ a ^ 3 * (26 ^ 4 * w) * (Cd * K0 / Yy) := by
    by_cases h : U = 0
    · rw [h, mul_zero, abs_zero]; positivity
    have hx := R.Us x h
    rw [abs_mul, eL]
    calc _ ≤ (a ^ 2 * (K0 * (1 / bx_LL a))) * (a * (Cd * F.Om a x)) := mul_le_mul ((Y.tl x (by linarith)).trans (by gcongr)) bU (abs_nonneg _) (by positivity)
      _ = a ^ 3 * F.Om a x * (Cd * K0 / bx_LL a) := by ring
      _ ≤ _ := by gcongr; exact nw (by linarith)
  have b3 : |2 * F.tau a t * a ^ 2 * F.Om a x ^ 2 * (U - a * g x)| ≤ a ^ 3 * F.O3 a x * (3 * Cd * K0 ^ 2 / smb_y a ^ 102) := by
    have h5 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
      refine (pow_le_pow_left₀ (by positivity) Y.ls 2).trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 3 * a ^ 2 * F.Om a x ^ 2 * (a * (Cd * (K0 ^ 2 / smb_y a ^ 102) * F.Om a x)) := by
          refine mul_le_mul (by gcongr) ((R.Ug x).trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = _ := by unfold sm_Fam.O3; ring
  have b4 : |2 * (1 - F.tau a t) * a ^ 3 * F.Om a x ^ 2 * (g x - F.Om a x)| ≤ 2 * (a ^ 3 * T1) := by
    by_cases h : 2 * √(bx_LL a) < F.nr a x
    · rw [hT1, ite_eq_left h]
      have h1 : |2 * (1 - F.tau a t)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |g x - F.Om a x| ≤ F.Om a x := abs_le.2 ⟨by linarith [(R.g0 x).1], by linarith [(R.g0 x).2]⟩
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3), abs_of_nonneg (by positivity : 0 ≤ F.Om a x ^ 2)]
      calc _ ≤ 2 * a ^ 3 * F.Om a x ^ 2 * F.Om a x := by gcongr
        _ = _ := by unfold sm_Fam.O3; ring
    · rw [R.g1 x (not_lt.1 h), sub_self, mul_zero, abs_zero]; positivity
  have b5 : |(ϖ x - smc_ϖ2 F a cw ϖ x) * U| ≤ a ^ 3 * (26 ^ 4 * w) * (Cd * cw / Yy) + a ^ 3 * T2 * (cw * Cd / smb_y a ^ 100) := by
    by_cases h : U = 0
    · rw [h, mul_zero, abs_zero]; positivity
    have hx := R.Us x h
    have h1 := smc_ϖ2_d cw0 y0 hϖ
    have e : F.Om a x * (if sm_A a < F.nr a x then F.Om a x ^ 2 else 0) = T2 := by rw [hT2, mul_ite, mul_zero]; unfold sm_Fam.O3; congr 1; ring
    rw [abs_mul]
    calc _ ≤ (cw * a ^ 2 * (1 / Yy + (if sm_A a < F.nr a x then F.Om a x ^ 2 else 0) / smb_y a ^ 100)) * (a * (Cd * F.Om a x)) :=
          mul_le_mul h1 bU (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = a ^ 3 * F.Om a x * (Cd * cw / Yy) + a ^ 3 * (F.Om a x * (if sm_A a < F.nr a x then F.Om a x ^ 2 else 0)) * (cw * Cd / smb_y a ^ 100) := by ring
      _ ≤ _ := by rw [e]; gcongr; exact nw (by linarith)
  have b6 : |zb * ∑ μ, st_L μ (smc_U F a g) x| ≤ a ^ 3 * (26 ^ 4 * w) * (Cd * (9 * C) / Yy) := by
    by_cases h : ∑ μ, st_L μ (smc_U F a g) x = 0
    · rw [h, mul_zero, abs_zero]; positivity
    have hx := R.Ls x h
    have h1 : |zb| ≤ C * (9 / Yy) := X.Co.zbb.trans (mul_le_mul_of_nonneg_left i4 C0)
    rw [abs_mul]
    calc _ ≤ (C * (9 / Yy)) * (a ^ 3 * (Cd * F.Om a x)) := mul_le_mul h1 (R.Lb x) (abs_nonneg _) (by positivity)
      _ = a ^ 3 * F.Om a x * (Cd * (9 * C) / Yy) := by ring
      _ ≤ _ := by gcongr; exact nw hx
  have id : smc_lc F a t ϖ zb g x - 2 * (1 - F.tau a t) * smb_hX F a x - smc_ϖ2 F a cw ϖ x * U = (a * smc_H g x - 2 * a ^ 3 * (g x * F.Om a x ^ 2)) + (F.p a * F.tl a t x + a ^ 2 * (2 * F.tau a t * F.Om a x ^ 2)) * U
      - 2 * F.tau a t * a ^ 2 * F.Om a x ^ 2 * (U - a * g x) + 2 * (1 - F.tau a t) * a ^ 3 * F.Om a x ^ 2 * (g x - F.Om a x) + (ϖ x - smc_ϖ2 F a cw ϖ x) * U - zb * ∑ μ, st_L μ (smc_U F a g) x := by
    unfold smc_lc smb_hX sm_Fam.O3; rw [← hU]; ring
  rw [id]
  have tri : ∀ p1 p2 p3 p4 p5 p6 : ℝ, |p1 + p2 - p3 + p4 + p5 - p6| ≤ |p1| + |p2| + |p3| + |p4| + |p5| + |p6| := fun p1 p2 p3 p4 p5 p6 => by
    rw [abs_le]; constructor <;> linarith [neg_abs_le p1, neg_abs_le p2, neg_abs_le p3, neg_abs_le p4, neg_abs_le p5, neg_abs_le p6, le_abs_self p1, le_abs_self p2, le_abs_self p3, le_abs_self p4, le_abs_self p5, le_abs_self p6]
  refine (tri _ _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6).trans ?_)
  set z1 := a ^ 3 * w / Yy with hz1
  set z2 := a ^ 3 * F.O3 a x / smb_y a ^ 102 with hz2
  set z3 := a ^ 3 * T1 with hz3
  set z4 := a ^ 3 * T2 / smb_y a ^ 100 with hz4
  have z10 : 0 ≤ z1 := by positivity
  have z20 : 0 ≤ z2 := by positivity
  have z30 : 0 ≤ z3 := by positivity
  have z40 : 0 ≤ z4 := by positivity
  set c1 := 26 ^ 4 * Cd * (2 + K0 + cw + 9 * C) with hc1
  set c2 := 3 * Cd * K0 ^ 2 with hc2
  set c4 := cw * Cd with hc4
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have c40 : 0 ≤ c4 := by positivity
  calc _ = c1 * z1 + c2 * z2 + 2 * z3 + c4 * z4 := by rw [hc1, hc2, hc4, hz1, hz2, hz4]; ring
    _ ≤ (c1 + c2 + 2 + c4) * z1 + (c1 + c2 + 2 + c4) * z2 + (c1 + c2 + 2 + c4) * z3 + (c1 + c2 + 2 + c4) * z4 := by gcongr <;> linarith
    _ = _ := by rw [hz1, hz2, hz4]; ring
end Rg
