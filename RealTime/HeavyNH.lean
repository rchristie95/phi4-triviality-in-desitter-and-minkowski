import RealTime.MassNH
import RealTime.HeavyNG
/-!
# Negative `t` (added bare mass): the linear row

Copies of the statements of `FixedCoupling/RgSmcC21, RgSmcC22, RgSmcC23` for `-C_t/4 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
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
  refine ⟨26 ^ 4 * |Cd| * (2 + |K0| + cw + 9 * |C|) + |F.Ct| * |Cd| * |K0| ^ 2 + (2 + |F.Ct|) + cw * |Cd|, by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3 x
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0; have Ct0 := Y.B.Ct.le; have g0 := Y.Z.g0
  have ecw : C * (18 * F.L ^ 2 + 24 * F.Ct) = cw := by rw [hcw, abs_of_nonneg C0, abs_of_nonneg Ct0]
  have hϖ := X.ϖs x
  rw [ecw] at hϖ ⊢
  have Cd1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg C0, abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg Ct0]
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
  have b3 : |2 * F.tau a t * a ^ 2 * F.Om a x ^ 2 * (U - a * g x)| ≤ a ^ 3 * F.O3 a x * (F.Ct * Cd * K0 ^ 2 / smb_y a ^ 102) := by
    have h5 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
      refine (pow_le_pow_left₀ (by positivity) Y.ls 2).trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul]
    have h6 : |2 * F.tau a t * a ^ 2 * F.Om a x ^ 2| = -(2 * F.tau a t) * a ^ 2 * F.Om a x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonpos τ1, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg (F.Om a x))]
    have h7 : -(2 * F.tau a t) ≤ F.Ct := by linarith
    rw [abs_mul, h6]
    calc _ ≤ F.Ct * a ^ 2 * F.Om a x ^ 2 * (a * (Cd * (K0 ^ 2 / smb_y a ^ 102) * F.Om a x)) := by
          refine mul_le_mul (by gcongr) ((R.Ug x).trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = _ := by unfold sm_Fam.O3; ring
  have b4 : |2 * (1 - F.tau a t) * a ^ 3 * F.Om a x ^ 2 * (g x - F.Om a x)| ≤ (2 + F.Ct) * (a ^ 3 * T1) := by
    by_cases h : 2 * √(bx_LL a) < F.nr a x
    · rw [hT1, ite_eq_left h]
      have h1 : |2 * (1 - F.tau a t)| ≤ 2 + F.Ct := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |g x - F.Om a x| ≤ F.Om a x := abs_le.2 ⟨by linarith [(R.g0 x).1], by linarith [(R.g0 x).2]⟩
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3), abs_of_nonneg (by positivity : 0 ≤ F.Om a x ^ 2)]
      calc _ ≤ (2 + F.Ct) * a ^ 3 * F.Om a x ^ 2 * F.Om a x := by gcongr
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
  set c2 := F.Ct * Cd * K0 ^ 2 with hc2
  set c4 := cw * Cd with hc4
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have c40 : 0 ≤ c4 := by positivity
  have c50 : 0 ≤ 2 + F.Ct := by linarith
  generalize 2 + F.Ct = c5 at c50 ⊢
  calc _ = c1 * z1 + c2 * z2 + c5 * z3 + c4 * z4 := by rw [hc1, hc2, hc4, hz1, hz2, hz4]; ring
    _ ≤ (c1 + c2 + c5 + c4) * z1 + (c1 + c2 + c5 + c4) * z2 + (c1 + c2 + c5 + c4) * z3 + (c1 + c2 + c5 + c4) * z4 := by gcongr <;> linarith
    _ = _ := by rw [hz1, hz2, hz4]; ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_lin (F : sm_Fam) (K0 M C Cd : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
      |∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - 2 * (1 - F.tau a t) * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t
        - ∫ χ, (∑ x, smc_ϖ2 F a (C * (18 * F.L ^ 2 + 24 * F.Ct)) ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a 0) ^ m := by
  obtain ⟨Ce, Ce0, he⟩ := smc_er F K0 M C Cd k c'
  set cl := smc_cL k k K0 k with hcl
  refine ⟨smc_c9 (2 * m + 1) * |K0| ^ m * (Ce * |cl| * (3 + |K0|)), by have := smc_c9_1 (2 * m + 1); positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R g3
  have Y := X.Y
  have he := he X R g3
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have cl0 : 0 ≤ cl := by
    rw [hcl]; unfold smc_cL
    have := smb_c10_1 Y.A.K.k1
    have : 0 ≤ K0 := by linarith
    positivity
  rw [abs_of_nonneg (by linarith : 0 ≤ K0), abs_of_nonneg cl0]
  have A := Y.A
  have pX := (smc_X_Po (F := F) (a := a)).pow (2 * m + 1)
  set v2 : F.Site a → ℝ := fun x => smc_ϖ2 F a (C * (18 * F.L ^ 2 + 24 * F.Ct)) ϖ x * smc_U F a g x with hv2
  set e : F.Site a → ℝ := fun x => smc_lc F a t ϖ zb g x - 2 * (1 - F.tau a t) * smb_hX F a x - v2 x with he'
  have i1 := ((smc_Po.lin (smc_lc F a t ϖ zb g)).mul pX).intN A
  have i2 := (((smc_X_Po (F := F) (a := a)).pow (2 * m + 2)).intN A).const_mul (2 * (1 - F.tau a t))
  have i3 := ((smc_Po.lin v2).mul pX).intN A
  have eq : ∫ χ, (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - 2 * (1 - F.tau a t) * ∫ χ, smc_X F a χ ^ (2 * m + 2) ∂F.law a t - ∫ χ, (∑ x, v2 x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t =
      ∫ χ, (∑ x, e x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t := by
    have i12 : Integrable (fun χ => (∑ x, smc_lc F a t ϖ zb g x * χ x) * smc_X F a χ ^ (2 * m + 1) - 2 * (1 - F.tau a t) * smc_X F a χ ^ (2 * m + 2)) (F.law a t) := i1.sub i2
    rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    have h : ∑ x, e x * χ x = ∑ x, smc_lc F a t ϖ zb g x * χ x - 2 * (1 - F.tau a t) * smc_X F a χ - ∑ x, v2 x * χ x := by
      simp only [he', smc_X, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    dsimp only
    rw [h]; ring
  rw [eq]
  refine (Mass.N.smc_lin1 Y.mm e m).trans ?_
  have κ0 : ∀ y, 0 ≤ smb_κ F a t y := fun y => smb_GGk_nn Y.B Y.mm.r0 _ _
  obtain ⟨s1, s2, s3⟩ := smc_sums Y (Nat.cast_nonneg k) (by omega) (smc_Le_dl Y.A.K Y.hD)
  have s3a := s3 (2 * √(bx_LL a)) (by linarith)
  obtain ⟨eA, A0, -⟩ := smc_A2 (a := a) l1
  have s3b := s3 (sm_A a) A0
  rw [← hcl] at s1 s2 s3a s3b
  rw [eA] at s3b
  rw [show (2 * √(bx_LL a)) ^ 2 = 2 ^ 2 * smb_y a ^ 200 by rw [mul_pow, q2, smb_y200 l1]] at s3a
  have K00 : 0 ≤ K0 := by linarith
  have S1 := Y.S1
  have key : ∑ y, |e y| * smb_κ F a t y ≤ Ce * cl * (3 + K0) * (smb_y a)⁻¹ := by
    have pn : ∀ n : ℕ, 1 ≤ n → 1 / smb_y a ^ n ≤ (smb_y a)⁻¹ := fun n hn => by rw [one_div]; exact inv_anti₀ y0 (le_self_pow₀ y1 (by omega))
    calc _ ≤ ∑ y, (Ce / smb_y a ^ 200 * (a ^ 3 * (F.Om a y * smc_ζz F a y * smb_κ F a t y)) + Ce / smb_y a ^ 102 * (a ^ 3 * (F.O3 a y * smb_κ F a t y)) + Ce * (a ^ 3 * ((if 2 * √(bx_LL a) < F.nr a y then F.O3 a y else 0) * smb_κ F a t y)) + Ce / smb_y a ^ 100 * (a ^ 3 * ((if sm_A a < F.nr a y then F.O3 a y else 0) * smb_κ F a t y))) :=
          sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (he y) (κ0 y)).trans (le_of_eq (by ring))
      _ = Ce / smb_y a ^ 200 * (a ^ 3 * ∑ y, F.Om a y * smc_ζz F a y * smb_κ F a t y) + Ce / smb_y a ^ 102 * (a ^ 3 * ∑ y, F.O3 a y * smb_κ F a t y) + Ce * (a ^ 3 * ∑ y, (if 2 * √(bx_LL a) < F.nr a y then F.O3 a y else 0) * smb_κ F a t y) + Ce / smb_y a ^ 100 * (a ^ 3 * ∑ y, (if sm_A a < F.nr a y then F.O3 a y else 0) * smb_κ F a t y) := by
          simp only [sum_add_distrib, ← mul_sum]
      _ ≤ Ce / smb_y a ^ 200 * (cl * smb_y a ^ 168) + Ce / smb_y a ^ 102 * (cl * (K0 * smb_y a ^ 100)) + Ce * (cl * (smb_y a ^ 102 / (2 ^ 2 * smb_y a ^ 200))) + Ce / smb_y a ^ 100 * (cl * (smb_y a ^ 102 / smb_y a ^ 125)) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left s2 (by positivity)
          · exact mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left S1 cl0)) (by positivity)
          · exact mul_le_mul_of_nonneg_left s3a Ce0
          · exact mul_le_mul_of_nonneg_left s3b (by positivity)
      _ = Ce * cl * (1 / smb_y a ^ 32 + K0 * (1 / smb_y a ^ 2) + 1 / 4 * (1 / smb_y a ^ 98) + 1 / smb_y a ^ 123) := by
          rw [show 200 = 168 + 32 by norm_num, show 102 = 100 + 2 by norm_num, pow_add _ 168, pow_add _ 100 2]
          have e1 : smb_y a ^ 168 * smb_y a ^ 32 = smb_y a ^ 100 * smb_y a ^ 2 * smb_y a ^ 98 := by rw [← pow_add, ← pow_add, ← pow_add]
          have e2 : smb_y a ^ 125 = smb_y a ^ 2 * smb_y a ^ 123 := by rw [← pow_add]
          have t1 : Ce / (smb_y a ^ 168 * smb_y a ^ 32) * (cl * smb_y a ^ 168) = Ce * cl * (1 / smb_y a ^ 32) := by field_simp
          have t3 : Ce * (cl * (smb_y a ^ 100 * smb_y a ^ 2 / (2 ^ 2 * (smb_y a ^ 168 * smb_y a ^ 32)))) = Ce * cl * (1 / 4 * (1 / smb_y a ^ 98)) := by rw [e1]; field_simp; norm_num
          have t2 : Ce / (smb_y a ^ 100 * smb_y a ^ 2) * (cl * (K0 * smb_y a ^ 100)) = Ce * cl * (K0 * (1 / smb_y a ^ 2)) := by field_simp
          have t4 : Ce / smb_y a ^ 100 * (cl * (smb_y a ^ 100 * smb_y a ^ 2 / smb_y a ^ 125)) = Ce * cl * (1 / smb_y a ^ 123) := by rw [e2]; field_simp
          rw [t1, t2, t3, t4]; ring
      _ ≤ Ce * cl * ((smb_y a)⁻¹ + K0 * (smb_y a)⁻¹ + 1 / 4 * (smb_y a)⁻¹ + (smb_y a)⁻¹) := by
          gcongr Ce * cl * (?_ + K0 * ?_ + 1 / 4 * ?_ + ?_)
          · exact pn 32 (by norm_num)
          · exact pn 2 (by norm_num)
          · exact pn 98 (by norm_num)
          · exact pn 123 (by norm_num)
      _ ≤ _ := by
          have : 0 ≤ Ce * cl * (smb_y a)⁻¹ := by positivity
          nlinarith
  have c90 : 0 ≤ smc_c9 (2 * m + 1) := by linarith [smc_c9_1 (2 * m + 1)]
  have b0 : 0 ≤ smc_β F K0 a 0 ^ (2 * m) := by have := Y.β1; positivity
  refine (mul_le_mul_of_nonneg_left key (mul_nonneg c90 b0)).trans (le_of_eq ?_)
  rw [Y.βp m]; ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
lemma smc_Yy.O34 (Y : smc_Yy F K0 k Pl a t) : a ^ 4 * ∑ x : F.Site a, F.O3 a x ≤ 40000 := by
  have a0 := Y.a0
  have h2 := smb_O3_sum (F := F) a0 (by linarith [Y.a4])
  rw [le_div_iff₀ (by positivity)] at h2; linarith

lemma smc_Yy.a200 (Y : smc_Yy F K0 k Pl a t) : a ≤ 1 / smb_y a ^ 200 := by
  have l1 := Y.Z.l1; have a0 := Y.a0
  have l0 : 0 < bx_LL a := by linarith
  rw [smb_y200 l1, le_div_iff₀ l0]
  have := Real.log_le_sub_one_of_pos (show 0 < a⁻¹ by positivity)
  have e : bx_LL a = Real.log a⁻¹ := by unfold bx_LL; simp
  calc a * bx_LL a ≤ a * a⁻¹ := by gcongr; linarith
    _ = 1 := mul_inv_cancel₀ a0.ne'

lemma smc_Yy.sd8 (Y : smc_Yy F K0 k Pl a t) {R : ℝ} (h : R ≤ 4 * √(bx_LL a)) : 8 * R ≤ F.side a := by
  have l1 := Y.Z.l1
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
  nlinarith

set_option maxRecDepth 20000 in
/-- `U/a = Ω (1 + O((aS)²))` where the cut-off is `1`. -/
lemma smc_Yy.Ua (Y : smc_Yy F K0 k Pl a t) {Cd : ℝ} {g : F.Site a → ℝ} (R : smc_Dir F a √(bx_LL a) Cd g) {x : F.Site a} (hx : F.nr a x ≤ 2 * √(bx_LL a)) : |smc_U F a g x / a - F.Om a x| ≤ Cd * K0 ^ 2 / smb_y a ^ 102 * F.Om a x := by
  have a0 := Y.a0; have y1 := Y.y1; have Cd1 := R.C1; have s1 := Y.s1
  have h5 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
    refine (pow_le_pow_left₀ (by positivity) Y.ls 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul]
  have h := R.Ug x
  rw [R.g1 x hx] at h
  have e : smc_U F a g x / a - F.Om a x = (smc_U F a g x - a * F.Om a x) / a := by field_simp
  have o := smb_Om_pos x
  rw [e, abs_div, abs_of_pos a0, div_le_iff₀ a0]
  calc _ ≤ a * (Cd * (K0 ^ 2 / smb_y a ^ 102) * F.Om a x) := h.trans (by gcongr)
    _ = _ := by ring

set_option maxRecDepth 20000 in
theorem smc_hU (F : sm_Fam) (K0 Cd : ℝ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → |∑ x, smb_hX F a x * smc_U F a g x - bx_vv| ≤ Cr * (smb_y a)⁻¹ := by
  obtain ⟨C, C0, hv⟩ := smc_vvA
  refine ⟨40000 * (|Cd| + 2 * |Cd| * K0 ^ 2) + 2 * C, by positivity, fun {a t k Pl} Y {g} R => ?_⟩
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have Cd1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd)]
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have h := hv F a (2 * √(bx_LL a)) a0 Y.Z.a1 (by linarith) (Y.sd8 (by linarith))
  have pn : ∀ n : ℕ, 1 ≤ n → 1 / smb_y a ^ n ≤ (smb_y a)⁻¹ := fun n hn => by rw [one_div]; exact inv_anti₀ y0 (le_self_pow₀ y1 (by omega))
  have loc : ∀ x : F.Site a, |smb_hX F a x * smc_U F a g x - a ^ 4 * (if F.nr a x ≤ 2 * √(bx_LL a) then F.Om a x ^ 4 else 0)| ≤ a ^ 4 * F.O3 a x * ((Cd + 2 * Cd * K0 ^ 2) * (smb_y a)⁻¹) := fun x => by
    have o := smb_Om_pos x; have o2 := smb_Om2 x
    have O30 := (smb_O3_pos x).le
    by_cases hx : F.nr a x ≤ 2 * √(bx_LL a)
    · rw [ite_eq_left hx]
      have e : smb_hX F a x * smc_U F a g x - a ^ 4 * F.Om a x ^ 4 = a ^ 4 * F.O3 a x * (smc_U F a g x / a - F.Om a x) := by unfold smb_hX sm_Fam.O3; field_simp
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Y.Ua R hx).trans ?_) (by positivity)
      calc _ = Cd * K0 ^ 2 * F.Om a x * (1 / smb_y a ^ 102) := by ring
        _ ≤ Cd * K0 ^ 2 * 2 * (smb_y a)⁻¹ := by gcongr; exact pn 102 (by norm_num)
        _ ≤ _ := by
            have : 0 ≤ Cd * (smb_y a)⁻¹ := by positivity
            linarith
    · rw [ite_eq_right hx, mul_zero, sub_zero]
      push Not at hx
      have ox : F.Om a x ≤ (smb_y a)⁻¹ := by
        rw [smb_Om_eq]
        calc _ ≤ 2 / (bx_LL a * 4) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              nlinarith
          _ ≤ 1 / bx_LL a := by rw [div_le_div_iff₀ (by positivity) l0]; linarith
          _ = 1 / smb_y a ^ 200 := by rw [smb_y200 l1]
          _ ≤ _ := pn 200 (by norm_num)
      unfold smb_hX
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ a ^ 3 * F.O3 a x * (a * (Cd * (smb_y a)⁻¹)) := by gcongr; exact (R.Ub x).trans (by gcongr)
        _ = a ^ 4 * F.O3 a x * (Cd * (smb_y a)⁻¹) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ 2 * Cd * K0 ^ 2 * (smb_y a)⁻¹ := by positivity
            linarith
  have h2 : |∑ x, smb_hX F a x * smc_U F a g x - a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ 2 * √(bx_LL a) then F.Om a x ^ 4 else 0)| ≤ 40000 * ((Cd + 2 * Cd * K0 ^ 2) * (smb_y a)⁻¹) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => loc x).trans ?_)
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right Y.O34 (by positivity)
  have h3 : a + ((2 * √(bx_LL a)) ^ 2)⁻¹ ≤ 2 * (smb_y a)⁻¹ := by
    have := Y.a200.trans (pn 200 (by norm_num))
    have e : ((2 * √(bx_LL a)) ^ 2)⁻¹ ≤ (smb_y a)⁻¹ := by
      rw [mul_pow, q2, ← smb_y200 l1]
      refine inv_anti₀ y0 ?_
      have := le_self_pow₀ y1 (show 200 ≠ 0 by norm_num)
      linarith
    linarith
  have h4 := h.trans (mul_le_mul_of_nonneg_left h3 C0)
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

end
end RealTime.Heavy.N
