import FixedCoupling.RgSmDef1

/-!
# Glue, part 4: the lump satisfies `fl_Lump`, with constants that do not depend on the bare coupling
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
set_option linter.unusedVariables false
namespace Rg

/-- `|y| ≤ |x| + |y - x|` on the torus. -/
lemma sm_nr_tri {n : ℕ} [NeZero n] {a : ℝ} (a0 : 0 < a) (x y : norm_Site 4 n) : bx_nr (bx_torY a y) ≤ bx_nr (bx_torY a x) + a * cov_len (y - x) := by
  have h : ∀ i, |(((y i).valMinAbs : ℤ) : ℝ)| ≤ |(((x i).valMinAbs : ℤ) : ℝ)| + (((y - x) i).valMinAbs.natAbs : ℝ) := fun i => by
    have := ZMod.natAbs_valMinAbs_add_le (x i) (y i - x i)
    rw [add_sub_cancel] at this
    have h2 : ((y i).valMinAbs.natAbs : ℝ) ≤ (x i).valMinAbs.natAbs + (y i - x i).valMinAbs.natAbs := by exact_mod_cast this.trans (Int.natAbs_add_le _ _)
    simpa only [Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs] using h2
  unfold bx_nr bx_torY cov_len
  have r0 := Real.sqrt_nonneg (∑ i, (a * (((x i).valMinAbs : ℤ) : ℝ)) ^ 2)
  set r := √(∑ i, (a * (((x i).valMinAbs : ℤ) : ℝ)) ^ 2) with hr
  have r2 : r ^ 2 = ∑ i, (a * (((x i).valMinAbs : ℤ) : ℝ)) ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hx : ∀ i, a * |(((x i).valMinAbs : ℤ) : ℝ)| ≤ r := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    have := single_le_sum (f := fun i => (a * (((x i).valMinAbs : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    refine le_trans (le_of_eq ?_) this
    simp only [mul_pow, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  push_cast [Nat.cast_natAbs, Int.cast_abs] at h ⊢
  have sq : ∀ i, (a * (((y i).valMinAbs : ℤ) : ℝ)) ^ 2 ≤ (a * (((x i).valMinAbs : ℤ) : ℝ)) ^ 2 + 2 * r * (a * |((((y - x) i).valMinAbs : ℤ) : ℝ)|) + (a * |((((y - x) i).valMinAbs : ℤ) : ℝ)|) ^ 2 := fun i => by
    have h1 : a * |(((y i).valMinAbs : ℤ) : ℝ)| ≤ a * |(((x i).valMinAbs : ℤ) : ℝ)| + a * |((((y - x) i).valMinAbs : ℤ) : ℝ)| := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h i) a0.le
    have e : ∀ z : ℝ, (a * z) ^ 2 = (a * |z|) ^ 2 := fun z => by rw [mul_pow, mul_pow, sq_abs]
    rw [e, e (((x i).valMinAbs : ℤ) : ℝ)]
    have p1 : 0 ≤ a * |((((y - x) i).valMinAbs : ℤ) : ℝ)| := by positivity
    have p2 : 0 ≤ a * |(((y i).valMinAbs : ℤ) : ℝ)| := by positivity
    have := pow_le_pow_left₀ p2 h1 2
    have := mul_le_mul_of_nonneg_right (hx i) p1
    nlinarith
  have s := sum_le_sum fun i (_ : i ∈ univ) => sq i
  rw [sum_add_distrib, sum_add_distrib, ← r2, ← mul_sum, ← mul_sum] at s
  have t : ∑ i, (a * |((((y - x) i).valMinAbs : ℤ) : ℝ)|) ^ 2 ≤ (∑ i, a * |((((y - x) i).valMinAbs : ℤ) : ℝ)|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
  rw [← mul_sum] at t
  refine (s.trans (add_le_add_right t _)).trans (le_of_eq ?_)
  ring

/-- `Ω` slowly varying. -/
lemma sm_om_slow {r s d : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (d0 : 0 ≤ d) (h : r ≤ s + d) : (2 / (1 + s ^ 2)) ^ 2 ≤ 4 * (1 + d) ^ 4 * (2 / (1 + r ^ 2)) ^ 2 := by
  have k : 1 + r ^ 2 ≤ 2 * (1 + d) ^ 2 * (1 + s ^ 2) := by
    have := pow_le_pow_left₀ r0 h 2
    have := sq_nonneg (s - d); have := mul_nonneg d0 (sq_nonneg s); have := mul_nonneg (sq_nonneg d) (sq_nonneg s)
    nlinarith
  have : 2 / (1 + s ^ 2) ≤ 2 * (1 + d) ^ 2 * (2 / (1 + r ^ 2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc _ ≤ (2 * (1 + d) ^ 2 * (2 / (1 + r ^ 2))) ^ 2 := by gcongr
    _ = _ := by ring
lemma sm_om_lip {r s d : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (d0 : 0 ≤ d) (h : r ≤ s + d) (h' : s ≤ r + d) :
    |(2 / (1 + s ^ 2)) ^ 2 - (2 / (1 + r ^ 2)) ^ 2| ≤ d * ((2 / (1 + r ^ 2)) ^ 2 + (2 / (1 + s ^ 2)) ^ 2) := by
  set A := 2 / (1 + r ^ 2) with hA
  set S := 2 / (1 + s ^ 2) with hS
  have A0 : 0 < A := by positivity
  have S0 : 0 < S := by positivity
  have a1 : A * r ≤ 1 := by rw [hA, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith [sq_nonneg (r - 1)]
  have s1 : S * s ≤ 1 := by rw [hS, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith [sq_nonneg (s - 1)]
  have e : S - A = A * S * (r - s) * (r + s) / 2 := by rw [hA, hS]; field_simp; ring
  have k : |S - A| ≤ d * (A + S) / 2 := by
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A * S), abs_of_nonneg (by positivity : 0 ≤ r + s), abs_two]
    have : |r - s| ≤ d := abs_le.2 ⟨by linarith, by linarith⟩
    have q : A * S * |r - s| * (r + s) = |r - s| * ((A * r) * S + A * (S * s)) := by ring
    rw [q]
    have : (A * r) * S + A * (S * s) ≤ A + S := by nlinarith
    gcongr
  have e2 : S ^ 2 - A ^ 2 = (S - A) * (S + A) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < S + A)]
  calc _ ≤ d * (A + S) / 2 * (S + A) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg d0 (sq_nonneg (A - S))]

section
variable {ρ r s d : ℝ} (ρ1 : 1 ≤ ρ) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (d0 : 0 ≤ d) (h' : s ≤ r + d) (h : r ≤ s + d)
include ρ1 r0
lemma sm_om_low (hr : r ≤ ρ) : 1 / ρ ^ 4 ≤ (2 / (1 + r ^ 2)) ^ 2 := by
  have : 1 / ρ ^ 2 ≤ 2 / (1 + r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ r0 hr 2
    nlinarith
  calc 1 / ρ ^ 4 = (1 / ρ ^ 2) ^ 2 := by rw [div_pow, ← pow_mul, one_pow]
    _ ≤ _ := by gcongr
include d0 h' s0
lemma sm_p4_slow : (ρ ^ 2)⁻¹ * min 1 (s / ρ) ^ 4 ≤ 8 * (1 + d) ^ 4 * ((2 / (1 + r ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4) := by
  have p : 0 < ρ := by linarith
  have m0 : 0 ≤ min 1 (s / ρ) := le_min zero_le_one (by positivity)
  have D : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have O : 0 < (2 / (1 + r ^ 2)) ^ 2 := by positivity
  have q : 0 < (ρ ^ 2)⁻¹ := by positivity
  rcases le_total ρ r with c | c
  · rw [min_eq_left (show 1 ≤ r / ρ by rwa [le_div_iff₀ p, one_mul])]
    have : min 1 (s / ρ) ^ 4 ≤ 1 := pow_le_one₀ m0 (min_le_left _ _)
    have : (ρ ^ 2)⁻¹ * min 1 (s / ρ) ^ 4 ≤ (ρ ^ 2)⁻¹ := mul_le_of_le_one_right q.le this
    rw [one_pow, mul_one]; nlinarith
  · rw [min_eq_right (show r / ρ ≤ 1 by rwa [div_le_one p])]
    have k1 : min 1 (s / ρ) ≤ r / ρ + d / ρ := (min_le_right _ _).trans (by rw [← add_div]; gcongr)
    have k2 : min 1 (s / ρ) ^ 4 ≤ 8 * ((r / ρ) ^ 4 + (d / ρ) ^ 4) := (pow_le_pow_left₀ m0 k1 4).trans (by
      nlinarith [sq_nonneg (r / ρ - d / ρ), sq_nonneg ((r / ρ) ^ 2 - (d / ρ) ^ 2), sq_nonneg ((r / ρ) ^ 2 + (d / ρ) ^ 2 - 2 * (r / ρ) * (d / ρ)), sq_nonneg ((r / ρ) ^ 2 - (r / ρ) * (d / ρ)), sq_nonneg ((d / ρ) ^ 2 - (r / ρ) * (d / ρ))])
    have k3 := sm_om_low ρ1 r0 c
    have k4 : (ρ ^ 2)⁻¹ * (d / ρ) ^ 4 ≤ (1 + d) ^ 4 * (2 / (1 + r ^ 2)) ^ 2 := by
      have : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
      calc (ρ ^ 2)⁻¹ * (d / ρ) ^ 4 ≤ 1 * (d / ρ) ^ 4 := by gcongr
        _ = d ^ 4 * (1 / ρ ^ 4) := by rw [div_pow]; ring
        _ ≤ _ := by gcongr; linarith
    have k5 : 0 ≤ (ρ ^ 2)⁻¹ * (r / ρ) ^ 4 := by positivity
    calc _ ≤ (ρ ^ 2)⁻¹ * (8 * ((r / ρ) ^ 4 + (d / ρ) ^ 4)) := by gcongr
      _ ≤ _ := by nlinarith

include h
omit s0 in
lemma sm_ψ_lip : (ρ ^ 2)⁻¹ * |min 1 (max 0 (2 * s / ρ - 2)) - min 1 (max 0 (2 * r / ρ - 2))| ≤ 32 * d * (1 + d) ^ 4 * ((2 / (1 + r ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4) := by
  have p : 0 < ρ := by linarith
  have q : 0 < (ρ ^ 2)⁻¹ := by positivity
  have q1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
  have D : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have O : 0 < (2 / (1 + r ^ 2)) ^ 2 := by positivity
  have m0 : 0 ≤ min 1 (r / ρ) := le_min zero_le_one (by positivity)
  have R : |min 1 (max 0 (2 * s / ρ - 2)) - min 1 (max 0 (2 * r / ρ - 2))| ≤ 2 * d := by
    have k : ∀ u v e : ℝ, u ≤ v + e → v ≤ u + e → 0 ≤ e → |min 1 (max 0 u) - min 1 (max 0 v)| ≤ e := fun u v e h1 h2 h3 => by
      rw [abs_le]; simp only [min_def, max_def]; constructor <;> split_ifs <;> linarith
    have hd : 2 * d / ρ ≤ 2 * d := div_le_self (by positivity) ρ1
    refine (k _ _ (2 * d / ρ) ?_ ?_ (by positivity)).trans hd
    · have : 2 * s / ρ ≤ (2 * r + 2 * d) / ρ := by gcongr; linarith
      rw [add_div] at this; linarith
    · have : 2 * r / ρ ≤ (2 * s + 2 * d) / ρ := by gcongr; linarith
      rw [add_div] at this; linarith
  rcases le_total (ρ / 2) r with c | c
  · have : 1 / 2 ≤ min 1 (r / ρ) := le_min (by norm_num) (by rw [le_div_iff₀ p]; linarith)
    have : (1 / 2 : ℝ) ^ 4 ≤ min 1 (r / ρ) ^ 4 := by gcongr
    calc _ ≤ (ρ ^ 2)⁻¹ * (2 * d) := by gcongr
      _ = 32 * d * 1 * ((ρ ^ 2)⁻¹ * (1 / 2) ^ 4) := by ring
      _ ≤ 32 * d * (1 + d) ^ 4 * ((ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · rcases le_total s ρ with c' | c'
    · have z : ∀ u, u ≤ ρ → min 1 (max 0 (2 * u / ρ - 2)) = 0 := fun u hu => by
        have : 2 * u / ρ - 2 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ p]; linarith
        rw [max_eq_left this, min_eq_right zero_le_one]
      rw [z s c', z r (by linarith), sub_zero, abs_zero, mul_zero]; positivity
    · have dl : ρ / 2 ≤ 1 + d := by linarith
      have k := sm_om_low ρ1 r0 (show r ≤ ρ by linarith)
      have e : 1 ≤ 16 * (1 + d) ^ 4 * (2 / (1 + r ^ 2)) ^ 2 := by
        calc (1 : ℝ) = 16 * (ρ / 2) ^ 4 * (1 / ρ ^ 4) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      calc _ ≤ 1 * (2 * d) := by gcongr
        _ ≤ 2 * d * (16 * (1 + d) ^ 4 * (2 / (1 + r ^ 2)) ^ 2) := by nlinarith
        _ = 32 * d * (1 + d) ^ 4 * (2 / (1 + r ^ 2)) ^ 2 := by ring
        _ ≤ _ := by gcongr; have : 0 ≤ (ρ ^ 2)⁻¹ * min 1 (r / ρ) ^ 4 := by positivity
                    linarith
end

lemma sm_ψ_le {ρ r : ℝ} (ρ1 : 1 ≤ ρ) (r0 : 0 ≤ r) : min 1 (max 0 (2 * r / ρ - 2)) ≤ min 1 (r / ρ) ^ 4 := by
  have p : 0 < ρ := by linarith
  rcases le_total ρ r with c | c
  · rw [min_eq_left (show 1 ≤ r / ρ by rwa [le_div_iff₀ p, one_mul]), one_pow]; exact min_le_left _ _
  · have : 2 * r / ρ - 2 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ p]; linarith
    rw [max_eq_left this, min_eq_right zero_le_one]
    have : 0 ≤ min 1 (r / ρ) := le_min zero_le_one (by positivity)
    positivity

/-- **The lump.** -/
theorem sm_lump (F : sm_Fam) {a t D : ℝ} (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (r0 : 0 < F.ra a) (r4 : F.ra a ≤ 4) (z0 : 0 < F.zs a) (sP : 0 < F.side a) (D0 : 0 ≤ D) (hC : 4 + D ≤ F.Ct)
    (hc : F.ra a * |crit_nu (F.m2 a) (F.V a 0) - F.νc| ≤ D * F.zs a * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2)) (hs : a * (F.L : ℝ) ^ F.J a ≤ 1) (ht : F.Rng a t) :
    fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) := by
  set ρ := bx_LL a ^ F.pw with hρ
  have ρ1 : 1 ≤ ρ := one_le_pow₀ l1
  have eρ : bx_LL a ^ (2 * F.pw) = ρ ^ 2 := by rw [hρ, ← pow_mul, mul_comm]
  set κ := bx_LL a ^ 3 / F.side a ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have L0 : 0 < bx_LL a := by linarith
  have nr0 : ∀ x, 0 ≤ F.nr a x := fun x => Real.sqrt_nonneg _
  have eO : ∀ x, F.Om a x = 2 / (1 + F.nr a x ^ 2) := fun x => by
    unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have eth : ∀ x, F.th a x = (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 + κ := fun x => by unfold sm_Fam.th; rw [eO, eρ]
  have ew : ∀ x, F.w a x = F.zs a * ((ρ ^ 2)⁻¹ * min 1 (max 0 (2 * F.nr a x / ρ - 2))) := fun x => by unfold sm_Fam.w; rw [eρ]; ring
  have p4 : ∀ x, 0 ≤ (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 := fun x => by
    have : 0 ≤ min 1 (F.nr a x / ρ) := le_min zero_le_one (div_nonneg (nr0 x) (by linarith))
    positivity
  have th0 : ∀ x, 0 < F.th a x := fun x => by rw [eth]; have := p4 x; positivity
  have C0 : 0 < F.Ct := by linarith
  have et : ∀ x, F.tl a t x = a ^ 2 * (-(F.ra a * t) * (2 / (1 + F.nr a x ^ 2)) ^ 2 + F.ra a * F.w a x) + F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) := fun x => by
    have : (F.T 0).mass F.νc a t x = F.νc - t * a ^ 2 * F.Om a x ^ 2 * 1 + a ^ 2 * F.w a x := rfl
    unfold sm_Fam.tl; rw [this, eO]; ring
  have rt : 0 ≤ F.ra a * t := mul_nonneg r0.le ht.1
  have q : 0 < (ρ ^ 2)⁻¹ := by positivity
  have tri := fun x y : F.Site a => sm_nr_tri a0 x y
  refine ⟨a0, hs, fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold sm_Fam.om; have := th0 x; positivity
  · rw [et]
    have w1 : 0 ≤ min 1 (max 0 (2 * F.nr a x / ρ - 2)) := le_min zero_le_one (le_max_left _ _)
    have w2 := mul_le_mul_of_nonneg_left (sm_ψ_le ρ1 (nr0 x)) q.le
    have w3 : F.ra a * F.w a x ≤ 4 * F.zs a * ((ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4) := by
      rw [ew]
      calc _ ≤ 4 * (F.zs a * ((ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4)) := by gcongr
        _ = _ := by ring
    have w4 : 0 ≤ F.ra a * F.w a x := by rw [ew]; positivity
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have o1 := mul_le_mul_of_nonneg_right ht.2 O
    have o2 := mul_nonneg rt O
    have b1 : |F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0))| ≤ D * F.zs a * a ^ 2 * κ := by rw [abs_mul, abs_of_pos r0, abs_sub_comm]; exact hc
    have b2 : |-(F.ra a * t) * (2 / (1 + F.nr a x ^ 2)) ^ 2 + F.ra a * F.w a x| ≤ 4 * F.zs a * ((2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4) := by
      have := mul_nonneg z0.le O; have := mul_nonneg z0.le (p4 x)
      rw [abs_le]; constructor <;> nlinarith
    unfold sm_Fam.om
    rw [eth]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    set θ := (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 with hθ
    have θ0 : 0 ≤ θ := add_nonneg O (p4 x)
    calc _ ≤ a ^ 2 * (4 * F.zs a * θ) + D * F.zs a * a ^ 2 * κ := by gcongr
      _ ≤ a ^ 2 * (F.Ct * F.zs a * θ) + F.Ct * F.zs a * a ^ 2 * κ := by gcongr <;> linarith
      _ = _ := by ring
  · set d := a * (cov_len (y - x) : ℝ) with hd
    have d0 : 0 ≤ d := by positivity
    have h1 : F.nr a y ≤ F.nr a x + d := tri x y
    have h2 : F.nr a x ≤ F.nr a y + d := by have := tri y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
    have a1 := sm_om_lip (nr0 x) (nr0 y) d0 h2 h1
    have a2 := sm_om_slow (nr0 x) (nr0 y) d0 h2
    have a3 := sm_ψ_lip ρ1 (nr0 x) d0 h1 h2
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
    set θ := (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 with hθ
    have θ1 : (2 / (1 + F.nr a x ^ 2)) ^ 2 ≤ θ := le_add_of_nonneg_right (p4 x)
    have θ0 : 0 ≤ θ := O.trans θ1
    have b1 : |(2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2| ≤ 5 * d * (1 + d) ^ 4 * θ := by
      refine a1.trans ?_
      calc _ ≤ d * (1 * (2 / (1 + F.nr a x ^ 2)) ^ 2 + 4 * (1 + d) ^ 4 * (2 / (1 + F.nr a x ^ 2)) ^ 2) := by gcongr; linarith
        _ ≤ d * ((1 + d) ^ 4 * θ + 4 * (1 + d) ^ 4 * θ) := by gcongr
        _ = _ := by ring
    have b2 : |F.w a y - F.w a x| ≤ F.zs a * (32 * d * (1 + d) ^ 4 * θ) := by
      rw [ew, ew, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos z0, abs_of_pos q]
      gcongr
    have e : F.tl a t y - F.tl a t x = a ^ 2 * (-(F.ra a * t) * ((2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2) + F.ra a * (F.w a y - F.w a x)) := by
      rw [et, et]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    unfold sm_Fam.om
    rw [eth]
    calc _ ≤ a ^ 2 * (F.ra a * t * |(2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2| + F.ra a * |F.w a y - F.w a x|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg rt, abs_of_pos r0]
      _ ≤ a ^ 2 * (3 * F.zs a * (5 * d * (1 + d) ^ 4 * θ) + 4 * (F.zs a * (32 * d * (1 + d) ^ 4 * θ))) := by
          have h2 := ht.2
          generalize F.ra a * t = q1 at h2 rt ⊢
          gcongr
      _ = 143 / 4 * d * (1 + d) ^ 4 * (4 * F.zs a * a ^ 2 * θ) := by ring
      _ ≤ 200 * d * (1 + d) ^ 4 * (F.Ct * F.zs a * a ^ 2 * (θ + κ)) := by gcongr <;> linarith
  · set d := a * (cov_len (y - x) : ℝ) with hd
    have d0 : 0 ≤ d := by positivity
    have h1 : F.nr a y ≤ F.nr a x + d := tri x y
    have h2 : F.nr a x ≤ F.nr a y + d := by have := tri y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
    have a2 := sm_om_slow (nr0 x) (nr0 y) d0 h2
    have a3 := sm_p4_slow ρ1 (nr0 x) (nr0 y) d0 h1
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
    have k : F.th a y ≤ 200 * (1 + d) ^ 4 * F.th a x := by
      rw [eth, eth]
      have p := p4 x
      have m1 := mul_nonneg (zero_le_one.trans Dd) O
      have m2 := mul_nonneg (zero_le_one.trans Dd) p
      have m3 := mul_le_mul_of_nonneg_right Dd κ0.le
      nlinarith
    unfold sm_Fam.om
    calc _ ≤ F.Ct * F.zs a * a ^ 2 * (200 * (1 + d) ^ 4 * F.th a x) := by gcongr
      _ = _ := by ring

/-- The size of the majorant. -/
lemma sm_th_le (F : sm_Fam) {a : ℝ} (l1 : 1 ≤ bx_LL a) (h : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1) (x : F.Site a) : F.th a x ≤ 6 := by
  unfold sm_Fam.th
  have e : F.Om a x = 2 / (1 + F.nr a x ^ 2) := by unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  have o : F.Om a x ≤ 2 := by rw [e, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (F.nr a x)]
  have o0 : 0 ≤ F.Om a x := by rw [e]; positivity
  have m0 : 0 ≤ min 1 (F.nr a x / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
  have m1 : min 1 (F.nr a x / bx_LL a ^ F.pw) ^ 4 ≤ 1 := pow_le_one₀ m0 (min_le_left _ _)
  have q : (bx_LL a ^ (2 * F.pw))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ l1)
  have q0 : 0 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := by positivity
  have := mul_le_mul q m1 (by positivity) zero_le_one
  nlinarith
end Rg
