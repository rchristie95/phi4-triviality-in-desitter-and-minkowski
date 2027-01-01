import RealTime.GapCritA

/-!
# The critical two-point function under the criterion

`crit_pt`, `crit_dist`: for a sequence `a_n → 0` of real spacings with `ζ(k a_n)/ζ(a_n) → 1` for all `k > 0` the function `a_n⁻² G(x) / ζ(a_n)` tends to `1/(4π²|u|²)` if
`a_n x → u ≠ 0`, and the smeared covariances converge.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

/-- The point `a x`. -/
def ptr (a : ℝ) (x : Z4) : Fin 4 → ℝ := fun i => a * x i

/-- The unnormalised covariance with a real spacing. -/
noncomputable def nur (S : Z4 → ℝ) (a : ℝ) (f g : Test) : ℝ := ∑' x : Z4, ∑' y : Z4, f (ptr a x) * g (ptr a y) * S (x - y)

/-- A test function that is one on a cube. -/
noncomputable def cub (R : ℝ) : Test :=
  ⟨⟨fun y => max 0 (min 1 (R + 1 - ‖y‖)), by fun_prop⟩, HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))⟩

lemma cub_eq (R : ℝ) (y : Fin 4 → ℝ) : cub R y = max 0 (min 1 (R + 1 - ‖y‖)) := rfl
lemma cub_nonneg (R : ℝ) (y : Fin 4 → ℝ) : 0 ≤ cub R y := le_max_left _ _
lemma cub_one {R : ℝ} {y : Fin 4 → ℝ} (h : ‖y‖ ≤ R) : cub R y = 1 := by rw [cub_eq, min_eq_left (by linarith)]; exact max_eq_right zero_le_one

/-- Test functions are bounded and vanish outside a cube. -/
lemma test_sup (f : Test) : ∃ R : ℝ, 0 < R ∧ (∀ y, R ≤ ‖y‖ → f y = 0) ∧ ∀ y, |f y| ≤ R := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  refine ⟨max (max R C) 0 + 1, by positivity, fun y hy => ?_, fun y => (hC y).trans (by linarith [(le_max_right R C).trans (le_max_left (max R C) 0)])⟩
  by_contra h
  linarith [hR y (subset_tsupport _ h), (le_max_left R C).trans (le_max_left (max R C) 0)]

/-- Finite sums. -/
lemma nur_sum {S : Z4 → ℝ} {a : ℝ} {V : Finset Z4} {f g : Test} (hf : ∀ x ∉ V, f (ptr a x) = 0) (hg : ∀ x ∉ V, g (ptr a x) = 0) :
    nur S a f g = ∑ x ∈ V, ∑ y ∈ V, f (ptr a x) * g (ptr a y) * S (x - y) := by
  unfold nur
  rw [tsum_eq_sum (s := V) fun x hx => by simp [hf x hx]]
  exact sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by rw [hg y hy, mul_zero, zero_mul]

lemma ptr_fin {a : ℝ} (a0 : 0 < a) (R : ℝ) : ∃ V : Finset Z4, ∀ x ∉ V, R ≤ ‖ptr a x‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (R / a)
  refine ⟨zb n, fun x hx => ?_⟩
  by_contra h
  push Not at h
  refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
  have := (norm_le_pi_norm (ptr a x) i).trans_lt h
  rw [Real.norm_eq_abs, ptr, abs_mul, abs_of_pos a0] at this
  have h2 : |(x i : ℝ)| < n := lt_of_lt_of_le ((lt_div_iff₀' a0).2 this) hn
  have h3 : |x i| < n := by exact_mod_cast h2
  rw [Int.abs_eq_natAbs] at h3; omega

/-- Two lattice spacings that are close. -/
lemma nur_close (f g : Test) : ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Z4 → ℝ), (∀ x, 0 ≤ S x) → ∀ a b : ℝ, 0 < a → 0 < b → |a / b - 1| < δ →
    |nur S a f g - nur S b f g| ≤ ε * nur S b (cub R) (cub R) := by
  classical
  obtain ⟨R1, R10, f0, -⟩ := test_sup f
  obtain ⟨R2, R20, g0, -⟩ := test_sup g
  set R := 2 * (R1 + R2) with hR
  refine ⟨R, by positivity, fun ε ε0 => ?_⟩
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.1 (tens_uc f g) ε ε0
  refine ⟨min (1 / 2) (d / (R + 1)), lt_min (by norm_num) (by positivity), fun S S0 a b a0 b0 hab => ?_⟩
  have h1 : |a / b - 1| < 1 / 2 := hab.trans_le (min_le_left _ _)
  have h2 : |a / b - 1| < d / (R + 1) := hab.trans_le (min_le_right _ _)
  have sc : ∀ x, ptr a x = (a / b) • ptr b x := fun x => by ext i; simp only [ptr, Pi.smul_apply, smul_eq_mul]; field_simp
  have n1 : ∀ x, ‖ptr a x‖ = a / b * ‖ptr b x‖ := fun x => by rw [sc, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos a0 b0)]
  have r1 : 1 / 2 < a / b := by linarith [(abs_lt.1 h1).1]
  have zero : ∀ x, R < ‖ptr b x‖ → f (ptr a x) = 0 ∧ g (ptr a x) = 0 ∧ f (ptr b x) = 0 ∧ g (ptr b x) = 0 := fun x hx => by
    have : R1 + R2 < ‖ptr a x‖ := by rw [n1]; nlinarith
    exact ⟨f0 _ (by linarith), g0 _ (by linarith), f0 _ (by linarith), g0 _ (by linarith)⟩
  have near : ∀ x, ‖ptr b x‖ ≤ R → dist (ptr a x) (ptr b x) < d := fun x hx => by
    have : ptr a x - ptr b x = (a / b - 1) • ptr b x := by rw [sc, sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
    calc |a / b - 1| * ‖ptr b x‖ ≤ |a / b - 1| * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < d := by rwa [lt_div_iff₀ (by positivity)] at h2
  obtain ⟨V, hV⟩ := ptr_fin b0 (R + 2)
  have out : ∀ x ∉ V, R < ‖ptr b x‖ := fun x hx => by linarith [hV x hx]
  have cz : ∀ x ∉ V, cub R (ptr b x) = 0 := fun x hx => by rw [cub_eq]; exact max_eq_left ((min_le_right _ _).trans (by linarith [hV x hx]))
  rw [nur_sum (fun x hx => (zero x (out x hx)).1) fun x hx => (zero x (out x hx)).2.1, nur_sum (fun x hx => (zero x (out x hx)).2.2.1) fun x hx => (zero x (out x hx)).2.2.2, nur_sum cz cz,
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (S0 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (S0 _)
  by_cases hx : ‖ptr b x‖ ≤ R
  · by_cases hy : ‖ptr b y‖ ≤ R
    · rw [cub_one hx, cub_one hy, mul_one, mul_one]
      have := hd (a := (ptr a x, ptr a y)) (b := (ptr b x, ptr b y)) (max_lt (near x hx) (near y hy))
      exact this.le
    · obtain ⟨-, h1, -, h2⟩ := zero y (not_le.1 hy)
      rw [h1, h2]; simp only [mul_zero, sub_self, abs_zero]
      exact mul_nonneg ε0.le (mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _))
  · obtain ⟨h1, -, h2, -⟩ := zero x (not_le.1 hx)
    rw [h1, h2]; simp only [zero_mul, sub_self, abs_zero]
    exact mul_nonneg ε0.le (mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _))

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
  {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p)))
  (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x)
  {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc g (a n * k) / zc g (a n)) atTop (𝓝 1))
include hρ hL fin bd gl hg ap a0 cr

/-- From real spacings to inverse integers. -/
lemma to_int : ∃ L : ℕ → ℕ, (∀ n, 1 ≤ L n) ∧ Tendsto L atTop atTop ∧ Tendsto (fun n => a n * L n) atTop (𝓝 1) ∧ Tendsto (fun n => zc g (L n : ℝ)⁻¹ / zc g (a n)) atTop (𝓝 1) ∧
    (∀ k : ℝ, 0 < k → Tendsto (fun n => zc g ((L n : ℝ)⁻¹ * k) / zc g (L n : ℝ)⁻¹) atTop (𝓝 1)) ∧ ∀ᶠ n in atTop, L n = ⌊1 / a n⌋₊ := by
  have pi3 := Real.pi_gt_three
  have ia : Tendsto (fun n => (a n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  set L : ℕ → ℕ := fun n => max 1 ⌊(a n)⁻¹⌋₊ with hLd
  have L1 : ∀ n, 1 ≤ L n := fun n => le_max_left _ _
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have ev : ∀ᶠ n in atTop, (L n : ℝ) ≤ (a n)⁻¹ ∧ (a n)⁻¹ < L n + 1 := by
    filter_upwards [ia.eventually_ge_atTop 1] with n hn
    have : 1 ≤ ⌊(a n)⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    simp only [hLd, max_eq_right this]
    exact ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have hLt : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) (tendsto_nat_floor_atTop.comp ia)
  have rat : ∀ᶠ n in atTop, a n ≤ (L n : ℝ)⁻¹ ∧ (L n : ℝ)⁻¹ ≤ a n * 2 := by
    filter_upwards [ev] with n hn
    have l1 : (1 : ℝ) ≤ L n := by exact_mod_cast L1 n
    have an := ap n
    refine ⟨(le_inv_comm₀ an (L0 n)).2 hn.1, ?_⟩
    rw [inv_le_comm₀ (L0 n) (by positivity), mul_inv]
    linarith [hn.2]
  have sm : ∀ k : ℝ, ∀ᶠ n in atTop, a n * k < Real.pi := fun k => (ev_small a0 k 1 one_pos).mono fun n h => by linarith
  have zp : ∀ᶠ n in atTop, 0 < zc g (a n) := (sm 1).mono fun n h => zc_pos hρ hL fin bd gl hg (ap n) (by linarith)
  have R : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc g ((L n : ℝ)⁻¹ * k) / zc g (a n)) atTop (𝓝 1) := fun k k0 => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (cr k k0) (cr (2 * k) (by positivity)) ?_ ?_
    · filter_upwards [rat, sm (2 * k), zp] with n h1 h2 h3
      have an := ap n
      exact div_le_div_of_nonneg_right (zc_mono hρ hL fin bd gl (by positivity) (mul_le_mul_of_nonneg_right h1.1 k0.le) ((mul_le_mul_of_nonneg_right h1.2 k0.le).trans_lt (by linarith))) h3.le
    · filter_upwards [rat, sm (2 * k), zp] with n h1 h2 h3
      have an := ap n
      have l0 := inv_pos.2 (L0 n)
      exact div_le_div_of_nonneg_right (zc_mono hρ hL fin bd gl (by positivity) (by have := mul_le_mul_of_nonneg_right h1.2 k0.le; linarith) h2) h3.le
  have R1 := R 1 one_pos
  simp only [mul_one] at R1
  refine ⟨L, L1, hLt, ?_, R1, fun k k0 => ?_, ?_⟩
  · have low : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by simpa using a0.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;> filter_upwards [ev] with n hn
    · have := mul_lt_mul_of_pos_left hn.2 (ap n)
      rw [mul_inv_cancel₀ (ap n).ne'] at this; linarith
    · have := mul_le_mul_of_nonneg_left hn.1 (ap n).le
      rwa [mul_inv_cancel₀ (ap n).ne'] at this
  · have := (R k k0).div R1 one_ne_zero
    rw [div_one] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn.ne']
  · filter_upwards [ia.eventually_ge_atTop 1] with n hn
    have : 1 ≤ ⌊(a n)⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hn)
    rw [one_div]; exact max_eq_right this

/-- **Theorem crit (a), at points.** -/
theorem crit_pt {x : ℕ → Z4} {u : Fin 4 → ℝ} (u0 : u ≠ 0) (hx : ∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) :
    Tendsto (fun n => GJ ρ (Jc ρ) (x n) / (a n ^ 2 * zc g (a n))) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) := by
  obtain ⟨L, L1, hLt, aL, R1, cr', -⟩ := to_int hρ hL fin bd gl hg ap a0 cr
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have il : ∀ n, (L n : ℝ)⁻¹ < Real.pi := fun n => (inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three])
  have zp : ∀ n, 0 < zc g (L n : ℝ)⁻¹ := fun n => zc_pos hρ hL fin bd gl hg (inv_pos.2 (L0 n)) (il n)
  have P := point_lim (mon_of hρ (fin _)) hLt (N := fun n => zc g (L n : ℝ)⁻¹ * L n ^ 6) (fun n => mul_pos (zp n) (by have := L0 n; positivity)) (fun m hm k => blocks_a hρ hL fin bd gl hg L1 hLt cr' hm k) u0 (x := x) fun j => by
    have := (hx j).div aL one_ne_zero
    rw [div_one] at this
    refine this.congr fun n => ?_
    have := (ap n).ne'
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ this]
  have Q := (P.mul R1).div (aL.pow 2) (by simp)
  rw [one_pow, mul_one, div_one] at Q
  have gen : ∀ A z l y a : ℝ, z ≠ 0 → l ≠ 0 → a ≠ 0 → (A * l ^ 8 / (z * l ^ 6)) * (z / y) / (a * l) ^ 2 = A / (a ^ 2 * y) := fun A z l y a h1 h2 h3 => by field_simp
  exact Q.congr fun n => gen _ _ _ _ _ (zp n).ne' (L0 n).ne' (ap n).ne'

/-- **Theorem crit (a), as a distribution.** -/
theorem crit_dist (f f' : Test) : Tendsto (fun n => a n ^ 6 * nur (GJ ρ (Jc ρ)) (a n) f f' / zc g (a n)) atTop (𝓝 (∫ z, f z.1 * f' z.2 ∂kmu)) := by
  obtain ⟨L, L1, hLt, aL, R1, cr', -⟩ := to_int hρ hL fin bd gl hg ap a0 cr
  have S0 : ∀ x, 0 ≤ GJ ρ (Jc ρ) x := fun _ => ENNReal.toReal_nonneg
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have il : ∀ n, (L n : ℝ)⁻¹ < Real.pi := fun n => (inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three])
  have zp : ∀ n, 0 < zc g (L n : ℝ)⁻¹ := fun n => zc_pos hρ hL fin bd gl hg (inv_pos.2 (L0 n)) (il n)
  have Np : ∀ n, 0 < zc g (L n : ℝ)⁻¹ * L n ^ 6 := fun n => mul_pos (zp n) (by have := L0 n; positivity)
  have nn : ∀ n f f', nur (GJ ρ (Jc ρ)) (L n : ℝ)⁻¹ f f' = nu (GJ ρ (Jc ρ)) (L n) f f' := fun n f f' => by
    have : ∀ x, ptr (L n : ℝ)⁻¹ x = Flat.pt (L n) x := fun x => by ext i; simp only [ptr, Flat.pt]; rw [inv_mul_eq_div]
    unfold nur nu; simp only [this]
  have P := fun f f' => pos_lim (S := fun _ => GJ ρ (Jc ρ)) (fun _ => S0) hLt Np (fun m hm k => blocks_a hρ hL fin bd gl hg L1 hLt cr' hm k) f f'
  -- the two spacings are close
  have D : Tendsto (fun n => (nur (GJ ρ (Jc ρ)) (a n) f f' - nu (GJ ρ (Jc ρ)) (L n) f f') / (zc g (L n : ℝ)⁻¹ * L n ^ 6)) atTop (𝓝 0) := by
    obtain ⟨R, R0, close⟩ := nur_close f f'
    set I := ∫ z, cub R z.1 * cub R z.2 ∂kmu with hI
    have I0 : 0 ≤ I := integral_nonneg fun z => mul_nonneg (cub_nonneg _ _) (cub_nonneg _ _)
    refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
    obtain ⟨δ, δ0, H⟩ := close (ε / (I + 1)) (by positivity)
    have e1 : ∀ᶠ n in atTop, |a n * L n - 1| < δ := by
      have := (aL.sub_const 1).abs
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const δ0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and ((P (cub R) (cub R)).eventually_lt_const (lt_add_one I)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn.le
    have k := H (GJ ρ (Jc ρ)) S0 (a n) (L n : ℝ)⁻¹ (ap n) (inv_pos.2 (L0 n)) (by rwa [div_inv_eq_mul])
    rw [nn, nn] at k
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (Np n), div_lt_iff₀ (Np n)]
    rw [div_lt_iff₀ (Np n)] at h2
    refine k.trans_lt ?_
    calc _ < ε / (I + 1) * ((I + 1) * (zc g (L n : ℝ)⁻¹ * L n ^ 6)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by field_simp
  have Q := (((D.add (P f f')).mul R1).mul (aL.pow 6))
  rw [zero_add, one_pow, mul_one, mul_one] at Q
  refine Q.congr fun n => ?_
  have h2 := (L0 n).ne'
  have h3 := (zp n).ne'
  have gen : ∀ A B z l y a : ℝ, z ≠ 0 → l ≠ 0 → ((A - B) / (z * l ^ 6) + B / (z * l ^ 6)) * (z / y) * (a * l) ^ 6 = a ^ 6 * A / y := fun A B z l y a h1 h2 => by field_simp; ring
  exact gen _ _ _ _ _ _ h3 h2

end crit
end RealTime.Gap
