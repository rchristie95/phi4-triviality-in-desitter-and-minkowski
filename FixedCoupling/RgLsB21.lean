import FixedCoupling.RgLsB20
/-!
Package S4b (second half), part 21: Lemma 14. `lsB_cf`: the coefficients of `V₁` are bounded by the numbers `β_n` of part 18; `lsB_Q2`: `Q2` satisfies `lsB_Rp`
with the density `u⁶ (g²/r² + g pω + S² (pω)²)`.
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg
open sY_Idx
variable {E : fl_Par} {m : ℕ}

lemma lsB_real (hM : 3 ≤ E.L ^ E.N) (hΓ : (sh_Γ E m).PosSemidef) (V : E.Pot) (h : ∀ x S, (V x S).im = 0) (x S) : (sh_U E m V x S).im = 0 := by
  by_cases h1 : S = one
  · subst h1; simp [sh_U, st_drop]
  by_cases h2 : S = two
  · subst h2; rw [lsB_U_two hM hΓ]; simp [h]
  · rw [lsB_U_other hM hΓ V x S h1 h2, h]

lemma lsB_be_mono {g S r w c w' : ℝ} (g0 : 0 < g) (r0 : 0 < r) (S0 : 0 < S) (hc : 1 ≤ c) (h : w ≤ c * w') (n : ℕ) : lsB_be g S r n w ≤ c * lsB_be g S r n w' := by
  unfold lsB_be
  have a1 : 0 ≤ g / S ^ 2 := by positivity
  have a2 : 0 ≤ g ^ 2 / r ^ 2 := by positivity
  split_ifs
  · nlinarith
  · calc g * r * w ≤ g * r * (c * w') := by gcongr
      _ = _ := by ring
  · nlinarith

theorem lsB_cf {s C' g G p KG B' : ℝ} {t ω : E.Site → ℝ} {V : E.Pot} {ϖ : E.Site → ℝ} {zb : ℝ} (H : sh_Coef E m s C' g G p t ω V ϖ zb) (C0 : 0 ≤ C')
    (g0 : 0 < g) (g1 : g ≤ 1) (hG : |G| ≤ KG * g) (B0 : 0 ≤ B') (p0 : 0 < p) (ω0 : ∀ x, 0 ≤ ω x) (ht : ∀ x, |t x| ≤ ω x)
    (hsz : ∀ x, p * (E.L : ℝ) ^ (2 * E.J) * ω x ≤ B' * g) (hs : s * (E.L : ℝ) ^ E.J ≤ 1) (r1 : 1 ≤ (E.L : ℝ) ^ E.J) (x) :
    |(sh_U E m V x four).re| ≤ (1 + 2 * C' + 3 * KG * C' + KG + C' * B') * g ∧
    ∀ τ : sY_Idx 4 × Fin 4, |lsB_q (sh_U E m V) τ x| ≤ (1 + 2 * C' + 3 * KG * C' + KG + C' * B') *
      lsB_be g (sh_S E m) ((E.L : ℝ) ^ E.J) ((lsB_md τ.1 τ.2).2.1.length + (lsB_md τ.1 τ.2).2.2.length) (p * ω x) := by
  set r := (E.L : ℝ) ^ E.J with hr
  have r0 : 0 < r := by linarith
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have S0 : 0 < sh_S E m := by unfold sh_S; positivity
  have KG0 : 0 ≤ KG := by have := (abs_nonneg G).trans hG; exact nonneg_of_mul_nonneg_left this g0
  have er : (E.L : ℝ) ^ (2 * E.J) = r ^ 2 := by rw [hr, ← pow_mul, mul_comm]
  have w0 : 0 ≤ p * ω x := mul_nonneg p0.le (ω0 x)
  set w := p * ω x with hw
  set Kc := 1 + 2 * C' + 3 * KG * C' + KG + C' * B' with hK
  have k1 : 0 ≤ KG * C' := by positivity
  have k2 : 0 ≤ C' * B' := by positivity
  have Kc0 : 0 ≤ Kc := by positivity
  have hsz' : p * (E.L : ℝ) ^ (2 * E.J) * ω x ≤ B' * g := hsz x
  have hX : C' * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) ≤ C' * B' * g := by
    calc _ ≤ C' * 1 * (B' * g) := by gcongr; have := ω0 x; positivity
      _ = _ := by ring
  have hbe : ∀ n, 0 ≤ lsB_be g (sh_S E m) r n w := fun n => by unfold lsB_be; split_ifs <;> positivity
  have hre : ∀ S, |(sh_U E m V x S).re| ≤ ‖sh_U E m V x S‖ := fun S => Complex.abs_re_le_norm _
  constructor
  · have h := (Complex.abs_re_le_norm _).trans (H.quart x)
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re] at h
    have h2 := abs_le.1 (h.trans hX)
    have h3 := abs_le.1 hG
    have : KG * g + C' * B' * g ≤ Kc * g := by rw [← add_mul]; gcongr; rw [hK]; linarith
    have h4 : 0 ≤ Kc * g := by positivity
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  rintro ⟨S, i⟩
  obtain ⟨b1, -, -, -, b5⟩ := lsB_md_bd S i
  simp only [lsB_q]
  rcases b5 with h0 | ⟨n1, n4, hn⟩
  · rw [h0, mul_zero, abs_zero]; exact mul_nonneg Kc0 (hbe _)
  rw [hn, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) b1).trans ?_
  have hdd : ∀ X : ℝ, X ≤ C' * g + C' * B' * g → X ≤ Kc * g := fun X h => h.trans (by rw [← add_mul]; gcongr; rw [hK]; linarith)
  rcases S with _ | _ | _ | μ | q | q
  · exact absurd rfl n1
  · have h := congrArg Complex.re (H.mass x)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re] at h
    have h1 := H.ϖb x
    have h2 := H.c1
    rw [er] at h1
    have h3 : |p * t x| ≤ w := by rw [abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_left (ht x) p0.le
    have h4 : |3 * G * sh_c1 E m| ≤ 3 * KG * C' * (g / sh_S E m ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      calc _ ≤ 3 * (KG * g) * (C' / sh_S E m ^ 2) := by gcongr
        _ = _ := by ring
    have h5 : C' * (s * r + g) * w ≤ 2 * C' * w := by
      have : C' * (s * r + g) ≤ C' * 2 := by gcongr; linarith
      nlinarith
    have h6 : |2 * (sh_U E m V x two).re| ≤ Kc * (g / sh_S E m ^ 2 + g ^ 2 / r ^ 2 + w) := by
      rw [h]
      have q1 : 0 ≤ g / sh_S E m ^ 2 := by positivity
      have q2 : 0 ≤ g ^ 2 / r ^ 2 := by positivity
      have t1 : 3 * KG * C' * (g / sh_S E m ^ 2) ≤ Kc * (g / sh_S E m ^ 2) := by gcongr; rw [hK]; linarith
      have t2 : C' * g ^ 2 / r ^ 2 ≤ Kc * (g ^ 2 / r ^ 2) := by rw [mul_div_assoc]; gcongr; rw [hK]; linarith
      have t3 : w + 2 * C' * w ≤ Kc * w := by rw [show w + 2 * C' * w = (1 + 2 * C') * w by ring]; gcongr; rw [hK]; linarith
      have := abs_add_le (p * t x - 3 * G * sh_c1 E m) (ϖ x)
      have := abs_sub (p * t x) (3 * G * sh_c1 E m)
      rw [mul_add, mul_add]; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h6
    have := abs_nonneg (sh_U E m V x two).re
    simp only [sY_dif, lsB_be, ite_true]
    linarith
  · exact absurd rfl n4
  · refine ((hre _).trans (H.done x μ)).trans ?_
    simp only [sY_dif, lsB_be, one_ne_zero, ite_false, ite_true]
    rw [er]
    calc C' * g * (p * r ^ 2 * ω x) / r = C' * (g * r * w) := by rw [hw]; field_simp
      _ ≤ Kc * (g * r * w) := by gcongr; rw [hK]; linarith
  · simp only [sY_dif, lsB_be, show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num, ite_false]
    refine (hre _).trans (hdd _ ?_)
    by_cases hq : q.1.1 = q.1.2
    · have h1 := (H.ddiag x q hq).trans hX
      have h2 := H.zbb
      have h3 : ‖((-zb / 2 : ℝ) : ℂ)‖ ≤ C' * g := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have := abs_nonneg zb; linarith
      have h4 := norm_add_le (sh_U E m V x (dd q) - ((-zb / 2 : ℝ) : ℂ)) ((-zb / 2 : ℝ) : ℂ)
      rw [sub_add_cancel] at h4; linarith
    · have := (H.doff x q hq).trans hX
      have : 0 ≤ C' * g := by positivity
      linarith
  · simp only [sY_dif, lsB_be, show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num, ite_false]
    refine (hre _).trans (hdd _ ?_)
    have := (H.dgg x q).trans hX
    have : 0 ≤ C' * g := by positivity
    linarith

lemma lsB_TypB {M g : ℝ} (hu : 0 < sh_u M g) (χ) (hχ : χ ∈ sh_Typ E m M g) (n) (hn : n ≤ E.q.P) (w : Fin n → Fin 4 × Bool) (x) :
    sh_S E m ^ n * |norm_diffs w χ x| ≤ sh_u M g / sh_S E m := by
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have S0 : 0 < sh_S E m := by unfold sh_S; positivity
  have h0 : 0 < sh_u M g / sh_S E m := by positivity
  have h1 : sh_Ph E m (sh_u M g / sh_S E m) χ ≤ 1 := le_of_lt hχ
  have := (norm_Phi_le_iff (by simpa using h0) χ zero_le_one).1 h1 n hn w x
  rw [Real.coe_toNNReal _ h0.le, one_mul, NNReal.coe_natCast, Nat.cast_pow] at this
  exact this

/-- **Lemma 14.** -/
theorem lsB_Q2 {M g Q Cg Kc Cs p : ℝ} {ω : E.Site → ℝ} {V : E.Pot} (hM : 3 ≤ E.L ^ E.N) (hP : 2 ≤ E.q.P) (hΓ : (sh_Γ E m).PosSemidef)
    (hsy : ∀ x y, sh_Γ E m y x = sh_Γ E m x y) (hVr : ∀ x S, (V x S).im = 0) (hu : 1 ≤ sh_u M g) (Cg1 : 1 ≤ Cg)
    (Gd : lsB_Gd (sh_Γ E m) (sh_S E m) Cg 5 (lsB_lam (sh_u M g) (sh_S E m) ((E.L : ℝ) ^ E.J)))
    (g0 : 0 < g) (g1 : g ≤ 1) (Q1 : 1 ≤ Q) (hQ : g ^ 2 * sh_S E m ^ 2 ≤ Q * ((E.L : ℝ) ^ E.J) ^ 2) (Kc0 : 0 ≤ Kc) (Cs1 : 1 ≤ Cs) (p0 : 0 < p) (ω0 : ∀ x, 0 ≤ ω x)
    (hsl : ∀ x y, (cov_len (y - x) : ℝ) ≤ 5 * sh_S E m → ω x ≤ Cs * ω y ∧ ω y ≤ Cs * ω x)
    (hcf : ∀ x, |(sh_U E m V x four).re| ≤ Kc * g ∧ ∀ τ : sY_Idx 4 × Fin 4, |lsB_q (sh_U E m V) τ x| ≤ Kc *
      lsB_be g (sh_S E m) ((E.L : ℝ) ^ E.J) ((lsB_md τ.1 τ.2).2.1.length + (lsB_md τ.1 τ.2).2.2.length) (p * ω x)) :
    ∃ k, lsB_Rp E.q.P (sh_S E m) (fun x => sh_u M g ^ 6 * lsB_DD g (sh_S E m) ((E.L : ℝ) ^ E.J) (p * ω x))
      ((4 + 6 * Fintype.card (sY_Idx 4 × Fin 4) + 4 * Fintype.card (sY_Idx 4 × Fin 4) ^ 2) * (5000 * Real.exp (|(5:ℝ)| / 100) * (96 * (9 * Q * (Kc * Cs) ^ 2) * Cg ^ 3)))
      (sh_Typ E m M g) (sh_Q2 E m V) k := by
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  set r := (E.L : ℝ) ^ E.J with hr
  have r1 : 1 ≤ r := one_le_pow₀ L1
  have hrS : r ≤ sh_S E m := pow_le_pow_right₀ L1 (Nat.le_add_right _ _)
  have w0 : ∀ x, 0 ≤ p * ω x := fun x => mul_nonneg p0.le (ω0 x)
  have S0 : 0 < sh_S E m := by linarith
  have r0 : 0 < r := by linarith
  have ha := fun τ : sY_Idx 4 × Fin 4 => lsB_md_bd τ.1 τ.2
  have hKK : Kc ≤ Kc * Cs := le_mul_of_one_le_right Kc0 Cs1
  have Sc := lsB_ScOK (S := sh_S E m) (r := r) (u := sh_u M g) (R := 5) (Kc := Kc * Cs) g0 g1 r1 hrS Q1 hQ hu (by positivity) (wt := fun x => p * ω x) w0
    (U4 := fun x => (sh_U E m V x four).re) (q := fun τ x => lsB_q (sh_U E m V) τ x) (a := fun τ => (lsB_md τ.1 τ.2).2.1) (b := fun τ => (lsB_md τ.1 τ.2).2.2)
    (fun τ => (ha τ).2.2.2.1) (fun x => (hcf x).1.trans (by gcongr)) (fun τ x y hxy z hz => by
      have hb : ∀ v, p * ω v ≤ Cs * (p * ω z) → |lsB_q (sh_U E m V) τ v| ≤ Kc * Cs * lsB_be g (sh_S E m) r ((lsB_md τ.1 τ.2).2.1.length + (lsB_md τ.1 τ.2).2.2.length) (p * ω z) :=
        fun v hv => ((hcf v).2 τ).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lsB_be_mono g0 r0 S0 Cs1 hv _) Kc0)
      have hself : ∀ v, p * ω v ≤ Cs * (p * ω v) := fun v => le_mul_of_one_le_left (w0 v) Cs1
      have hc := hsl x y hxy
      have c1 : p * ω x ≤ Cs * (p * ω y) := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc.1 p0.le
      have c2 : p * ω y ≤ Cs * (p * ω x) := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc.2 p0.le
      rcases hz with rfl | rfl
      · exact ⟨hb _ (hself _), hb _ c2⟩
      · exact ⟨hb _ c1, hb _ (hself _)⟩)
  have ω00 : ∀ x, 0 ≤ sh_u M g ^ 6 * lsB_DD g (sh_S E m) r (p * ω x) := fun x => mul_nonneg (by positivity) (lsB_DD_nn g0 r1 hrS (w0 x))
  obtain ⟨k, hk⟩ := lsB_FCRp Gd ω00 S0 hu Cg1 hP (lsB_TypB (by linarith)) (by positivity) (fun τ => (ha τ).2.1) (fun τ => (ha τ).2.2.1) hsy Sc
  refine lsB_ex (hk.smul ω00 (c := 1/2) (by norm_num)) rfl fun φ => ?_
  exact lsB_Q2_eq hM hΓ V (lsB_real hM hΓ V hVr) φ
end Rg
