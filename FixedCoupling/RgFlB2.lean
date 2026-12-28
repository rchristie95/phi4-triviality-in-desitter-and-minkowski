import FixedCoupling.RgFlDef
/-!
# Package F8: the lump satisfies `fl_Lump`

`r(x) = |s x|` is the Euclidean distance to the origin on the torus of side `P = s L^N`, in macroscopic units. The lump in lattice units is
`t(x) = s² z (- τ q Ω² U + m + d)`, `Ω² = 4/(1+r²)²`, with the cut `U` near the faces, the added mass `m` (zero for `r < ρ`), and a constant `d = O(P⁻²)`
(the difference of the critical masses). The majorant is `ω = K s² z (τ Ω² + ρ⁻² min(1, r/ρ)⁴ + P⁻²)`.
* `flB_lump`: `fl_Lump` for the last pair, with `C_ω` that depends only on the constants of the data and on `P ≤ C_P ρ³`;
* `flB_om_le`: the size of `ω`, for `flB_size`;
* `flB_side`: `P ≤ C ℓ^(q+3)`, `ρ = ℓ^q` with `q ≥ 2` gives `P ≤ C ρ³` (`ℓ = log(1/a)`, so `P ~ ρ ℓ³` is allowed);
* `flB_radial`: functions `F(r)` with Lipschitz `F` satisfy the hypotheses on `U`, `m`; `flB_ex`: such data exist.
-/
open Finset
set_option linter.unusedVariables false
namespace Rg

/-- `|s x|`: the distance to the origin on the torus of side `s n`. -/
noncomputable def flB_r {n : ℕ} (s : ℝ) (x : Fin 4 → ZMod n) : ℝ := √(∑ i, (s * ((x i).valMinAbs : ℝ)) ^ 2)
/-- `Ω²` as a function of `r`. -/
noncomputable def flB_Om (r : ℝ) : ℝ := 4 / (1 + r ^ 2) ^ 2
/-- The majorant of the lump, in macroscopic units. -/
noncomputable def flB_om (τ ρ P r : ℝ) : ℝ := τ * flB_Om r + (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹

theorem flB_r_nonneg {n : ℕ} (s : ℝ) (x : Fin 4 → ZMod n) : 0 ≤ flB_r s x := Real.sqrt_nonneg _

/-- `r(x+z) ≤ r(x) + s |z|`. -/
theorem flB_r_add {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (x z : Fin 4 → ZMod n) : flB_r s (x + z) ≤ flB_r s x + s * cov_len z := by
  let a : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => s * |((x i).valMinAbs : ℝ)|
  let b : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => s * |((z i).valMinAbs : ℝ)|
  have h1 : flB_r s x = ‖a‖ := by
    rw [flB_r, EuclideanSpace.norm_eq]; congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [a, Real.norm_eq_abs, sq_abs]; rw [mul_pow, mul_pow, sq_abs]
  have h2 : flB_r s (x + z) ≤ ‖a + b‖ := by
    rw [flB_r, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
    simp only [a, b, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    rw [← mul_add, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left (sq_le_sq' ?_ ?_) (sq_nonneg _)
    all_goals
      have h : |(((x + z) i).valMinAbs : ℝ)| ≤ |((x i).valMinAbs : ℝ)| + |((z i).valMinAbs : ℝ)| := by
        have := (ZMod.natAbs_valMinAbs_add_le (x i) (z i)).trans (Int.natAbs_add_le _ _)
        have h' : ((((x i + z i).valMinAbs).natAbs : ℕ) : ℝ) ≤ (((x i).valMinAbs.natAbs + (z i).valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast this
        push_cast [Nat.cast_natAbs] at h'
        simpa using h'
    · linarith [neg_abs_le (((x + z) i).valMinAbs : ℝ)]
    · exact (le_abs_self _).trans h
  have h3 : ‖b‖ ≤ s * cov_len z := by
    rw [EuclideanSpace.norm_eq]
    have e : (cov_len z : ℝ) = ∑ i, |((z i).valMinAbs : ℝ)| := by
      rw [cov_len]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, mul_sum]
    refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ => by positivity, ?_⟩
    calc ∑ i, ‖b i‖ ^ 2 = ∑ i, (s * |((z i).valMinAbs : ℝ)|) ^ 2 := by simp [b, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
  rw [h1]
  exact h2.trans ((norm_add_le _ _).trans (by gcongr))

/-- `r` is Lipschitz with constant 1. -/
theorem flB_r_lip {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 ≤ s) (x y : Fin 4 → ZMod n) : |flB_r s y - flB_r s x| ≤ s * cov_len (y - x) := by
  have h1 := flB_r_add hs x (y - x)
  have h2 := flB_r_add hs y (-(y - x))
  rw [cov_len_ok.neg, neg_sub, add_sub_cancel] at h2
  rw [add_sub_cancel] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem flB_Om_pos (r : ℝ) : 0 < flB_Om r := by unfold flB_Om; positivity
theorem flB_Om_le (r : ℝ) : flB_Om r ≤ 4 := by
  unfold flB_Om; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]

/-- `Ω²` varies slowly. -/
theorem flB_Om_slow {r r' d : ℝ} (hd : |r' - r| ≤ d) : flB_Om r' ≤ 4 * (1 + d) ^ 4 * flB_Om r := by
  have d0 := (abs_nonneg _).trans hd
  have h : 1 + r ^ 2 ≤ 2 * (1 + d) ^ 2 * (1 + r' ^ 2) := by
    have h1 : (r' - r) ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
    nlinarith [sq_nonneg (r' + (r' - r)), sq_nonneg r', mul_nonneg d0 (sq_nonneg r'), mul_nonneg (sq_nonneg d) (sq_nonneg r')]
  unfold flB_Om
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (1 + r ^ 2) ^ 2 ≤ (2 * (1 + d) ^ 2 * (1 + r' ^ 2)) ^ 2 := by gcongr
  nlinarith

/-- `|∇Ω²| ≤ C Ω²`, for finite differences. -/
theorem flB_Om_lip {r r' d : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hd : |r' - r| ≤ d) :
    |flB_Om r' - flB_Om r| ≤ 5 * d * (1 + d) ^ 4 * flB_Om r := by
  have d0 := (abs_nonneg _).trans hd
  have hs := flB_Om_slow hd
  have p := flB_Om_pos r
  have p' := flB_Om_pos r'
  have key : |flB_Om r' - flB_Om r| ≤ d * (flB_Om r + flB_Om r') := by
    set A := 1 + r ^ 2 with hA
    set A' := 1 + r' ^ 2 with hA'
    have a0 : 0 < A := by positivity
    have a0' : 0 < A' := by positivity
    have e : flB_Om r' - flB_Om r = 4 * ((r - r') * (r + r') * (A + A')) / (A ^ 2 * A' ^ 2) := by
      have : (r - r') * (r + r') = A - A' := by rw [hA, hA']; ring
      rw [this, flB_Om, flB_Om, ← hA, ← hA']; field_simp; ring
    have e2 : d * (flB_Om r + flB_Om r') = d * (4 * (A ^ 2 + A' ^ 2)) / (A ^ 2 * A' ^ 2) := by
      rw [flB_Om, flB_Om, ← hA, ← hA']; field_simp; ring
    rw [e, e2, abs_div, abs_of_pos (by positivity : 0 < A ^ 2 * A' ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (add_nonneg hr hr'), abs_of_pos (add_pos a0 a0'), abs_sub_comm]
    have h1 : 2 * (r + r') ≤ A + A' := by nlinarith [sq_nonneg (r - 1), sq_nonneg (r' - 1)]
    have h2 : (r + r') * (A + A') ≤ A ^ 2 + A' ^ 2 := by nlinarith [sq_nonneg (A - A')]
    calc 4 * (|r' - r| * (r + r') * (A + A')) = 4 * (|r' - r| * ((r + r') * (A + A'))) := by ring
      _ ≤ 4 * (d * (A ^ 2 + A' ^ 2)) := by gcongr
      _ = _ := by ring
  refine key.trans ?_
  have h1 : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have : flB_Om r + flB_Om r' ≤ 5 * (1 + d) ^ 4 * flB_Om r := by nlinarith
  calc _ ≤ d * (5 * (1 + d) ^ 4 * flB_Om r) := by gcongr
    _ = _ := by ring

section prof
variable {τ ρ P CP : ℝ}
theorem flB_om_pos (hτ : 0 ≤ τ) (hP : 0 < P) (r : ℝ) : 0 < flB_om τ ρ P r := by
  have := flB_Om_pos r
  have h : 0 ≤ (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 := mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _)
  unfold flB_om; positivity

/-- The size of the profile. -/
theorem flB_om_le (hτ : 0 ≤ τ) (hρ : 1 ≤ ρ) (hP : 1 ≤ P) {r : ℝ} (hr : 0 ≤ r) : flB_om τ ρ P r ≤ 4 * τ + 2 := by
  have h1 : min 1 (r / ρ) ^ 4 ≤ 1 := pow_le_one₀ (le_min zero_le_one (by positivity)) (min_le_left _ _)
  have h2 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
  have h3 : (P ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP)
  have h4 := flB_Om_le r
  have h5 : (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 ≤ 1 * 1 := by gcongr
  unfold flB_om; nlinarith

/-- `ρ⁻⁶ ≤ C_P² P⁻²`. -/
theorem flB_rho6 (hρ : 1 ≤ ρ) (hP : 1 ≤ P) (h : P ≤ CP * ρ ^ 3) : (ρ ^ 6)⁻¹ ≤ CP ^ 2 * (P ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc P ^ 2 ≤ (CP * ρ ^ 3) ^ 2 := by gcongr
    _ = _ := by ring

/-- The profile varies slowly. -/
theorem flB_om_slow (hτ : 0 ≤ τ) (hρ : 1 ≤ ρ) (hP : 1 ≤ P) (h : P ≤ CP * ρ ^ 3) {r r' d : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hd : |r' - r| ≤ d) :
    flB_om τ ρ P r' ≤ (8 + 8 * CP ^ 2) * (1 + d) ^ 4 * flB_om τ ρ P r := by
  have d0 := (abs_nonneg _).trans hd
  have ρ0 : 0 < ρ := by linarith
  have h1 : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have h1' : d ^ 4 ≤ (1 + d) ^ 4 := by gcongr; linarith
  set u := min 1 (r / ρ)
  have u0 : 0 ≤ u := le_min zero_le_one (by positivity)
  have v0 : 0 ≤ min 1 (r' / ρ) := le_min zero_le_one (by positivity)
  have hu : min 1 (r' / ρ) ≤ u + d / ρ := by
    have a : r' / ρ ≤ r / ρ + d / ρ := by rw [← add_div]; gcongr; linarith [(abs_le.1 hd).2]
    have b : 0 ≤ d / ρ := by positivity
    rcases le_total 1 (r / ρ) with q | q
    · simp only [u, min_eq_left q]; exact (min_le_left _ _).trans (by linarith)
    · simp only [u, min_eq_right q]; exact (min_le_right _ _).trans a
  have h2 : min 1 (r' / ρ) ^ 4 ≤ 8 * u ^ 4 + 8 * (d / ρ) ^ 4 := by
    refine (pow_le_pow_left₀ v0 hu 4).trans ?_
    have b : 0 ≤ d / ρ := by positivity
    have := sq_nonneg (u ^ 2 - (d / ρ) ^ 2)
    nlinarith [mul_nonneg (sq_nonneg (u - d / ρ)) (add_nonneg (sq_nonneg u) (sq_nonneg (d / ρ))), mul_nonneg u0 b, sq_nonneg (u - d / ρ),
      mul_nonneg (mul_nonneg u0 b) (sq_nonneg (u - d / ρ))]
  have h3 : (ρ ^ 2)⁻¹ * min 1 (r' / ρ) ^ 4 ≤ 8 * ((ρ ^ 2)⁻¹ * u ^ 4) + 8 * d ^ 4 * (CP ^ 2 * (P ^ 2)⁻¹) := by
    calc _ ≤ (ρ ^ 2)⁻¹ * (8 * u ^ 4 + 8 * (d / ρ) ^ 4) := by gcongr
      _ = 8 * ((ρ ^ 2)⁻¹ * u ^ 4) + 8 * d ^ 4 * (ρ ^ 6)⁻¹ := by field_simp
      _ ≤ _ := by gcongr; exact flB_rho6 hρ hP h
  have h4 := mul_le_mul_of_nonneg_left (flB_Om_slow hd) hτ
  have p1 : 0 ≤ (ρ ^ 2)⁻¹ * u ^ 4 := by positivity
  have p2 : 0 ≤ (P ^ 2)⁻¹ := by positivity
  have p3 : 0 ≤ τ * flB_Om r := mul_nonneg hτ (flB_Om_pos r).le
  have c0 : 0 ≤ CP ^ 2 := sq_nonneg _
  set D := (1 + d) ^ 4
  have f1 : τ * (4 * D * flB_Om r) ≤ (8 + 8 * CP ^ 2) * D * (τ * flB_Om r) := by nlinarith [mul_nonneg c0 (mul_nonneg (by linarith : 0 ≤ D) p3), mul_nonneg (by linarith : 0 ≤ D) p3]
  have f2 : 8 * ((ρ ^ 2)⁻¹ * u ^ 4) ≤ (8 + 8 * CP ^ 2) * D * ((ρ ^ 2)⁻¹ * u ^ 4) := by
    have : 8 ≤ (8 + 8 * CP ^ 2) * D := by nlinarith [mul_nonneg c0 (by linarith : 0 ≤ D)]
    gcongr
  have f3 : 8 * d ^ 4 * (CP ^ 2 * (P ^ 2)⁻¹) + (P ^ 2)⁻¹ ≤ (8 + 8 * CP ^ 2) * D * (P ^ 2)⁻¹ := by
    have : 8 * d ^ 4 * CP ^ 2 + 1 ≤ (8 + 8 * CP ^ 2) * D := by nlinarith [mul_le_mul_of_nonneg_left h1' c0]
    nlinarith [mul_le_mul_of_nonneg_right this p2]
  unfold flB_om
  calc _ ≤ τ * (4 * D * flB_Om r) + (8 * ((ρ ^ 2)⁻¹ * u ^ 4) + 8 * d ^ 4 * (CP ^ 2 * (P ^ 2)⁻¹)) + (P ^ 2)⁻¹ := by gcongr
    _ ≤ (8 + 8 * CP ^ 2) * D * (τ * flB_Om r) + (8 + 8 * CP ^ 2) * D * ((ρ ^ 2)⁻¹ * u ^ 4) + (8 + 8 * CP ^ 2) * D * (P ^ 2)⁻¹ := by linarith
    _ = _ := by ring

/-- The added mass: zero inside `ρ`, slope `ρ⁻³`. -/
theorem flB_m_lip (hρ : 1 ≤ ρ) (hP : 1 ≤ P) (h : P ≤ CP * ρ ^ 3) {r r' d m m' C : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hd : |r' - r| ≤ d)
    (h0 : r < ρ → m = 0) (h0' : r' < ρ → m' = 0) (hl : |m' - m| ≤ C * (ρ ^ 3)⁻¹ * d) :
    |m' - m| ≤ C * (16 + 16 * CP ^ 2) * d * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹) := by
  have d0 := (abs_nonneg _).trans hd
  have ρ0 : 0 < ρ := by linarith
  have h1 : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have p2 : 0 ≤ (P ^ 2)⁻¹ := by positivity
  have p1 : 0 ≤ (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 := mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _)
  have c0 : 0 ≤ CP ^ 2 := sq_nonneg _
  have e3 : (ρ ^ 3)⁻¹ ≤ (ρ ^ 2)⁻¹ := by gcongr; norm_num
  suffices H : m' - m = 0 ∨ (ρ ^ 3)⁻¹ ≤ (16 + 16 * CP ^ 2) * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹) by
    rcases H with H | H
    · rw [H, abs_zero]; positivity
    · calc _ ≤ C * (ρ ^ 3)⁻¹ * d := hl
        _ ≤ C * ((16 + 16 * CP ^ 2) * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹)) * d := by gcongr
        _ = _ := by ring
  rcases le_or_gt (ρ / 2) r with q | q
  · right
    have h2 : 1 / 2 ≤ min 1 (r / ρ) := le_min (by norm_num) (by rw [le_div_iff₀ ρ0]; linarith)
    have h3 : (1 / 2 : ℝ) ^ 4 ≤ min 1 (r / ρ) ^ 4 := by gcongr
    have h4 : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
    have h5 : (ρ ^ 2)⁻¹ ≤ 16 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4) := by nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have h6 : 16 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹) ≤ (16 + 16 * CP ^ 2) * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹) := by
      have : 16 ≤ (16 + 16 * CP ^ 2) * (1 + d) ^ 4 := by nlinarith [mul_nonneg c0 (by linarith : 0 ≤ (1 + d) ^ 4)]
      gcongr
    linarith
  · rcases lt_or_ge r' ρ with q' | q'
    · left; rw [h0 (by linarith), h0' q', sub_zero]
    · right
      have h2 : ρ / 2 ≤ d := by linarith [(abs_le.1 hd).2]
      have h3 : ρ ^ 4 / 16 ≤ (1 + d) ^ 4 := by
        calc ρ ^ 4 / 16 = (ρ / 2) ^ 4 := by ring
          _ ≤ _ := by gcongr; linarith
      have h4 := flB_rho6 hρ hP h
      calc (ρ ^ 3)⁻¹ ≤ (ρ ^ 2)⁻¹ := e3
        _ = 16 * (ρ ^ 4 / 16) * (ρ ^ 6)⁻¹ := by field_simp
        _ ≤ 16 * (1 + d) ^ 4 * (CP ^ 2 * (P ^ 2)⁻¹) := by gcongr
        _ = 16 * CP ^ 2 * (1 + d) ^ 4 * (P ^ 2)⁻¹ := by ring
        _ ≤ (16 + 16 * CP ^ 2) * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 + (P ^ 2)⁻¹) := by gcongr <;> linarith
end prof

/-- `P ~ ρ ℓ³`, `ρ = ℓ^q`, `q ≥ 2`. -/
theorem flB_side {ell C P : ℝ} {q : ℕ} (hq : 2 ≤ q) (hl : 1 ≤ ell) (hC : 0 ≤ C) (hP : P ≤ C * ell ^ (q + 3)) : P ≤ C * (ell ^ q) ^ 3 := by
  refine hP.trans ?_
  rw [← pow_mul]
  gcongr
  omega
end Rg
