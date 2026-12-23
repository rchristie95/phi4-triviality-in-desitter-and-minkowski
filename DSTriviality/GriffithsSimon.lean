import DSTriviality.IsingNewman
import DSTriviality.GaussLimit

/-!
# The Griffiths–Simon approximation for one site

`b = β⁴` spins `±1` with sum `S` and weight `exp(θ S²/2)`, `1/θ = β⁴ + ν β²`.  The law of `X = S/β³` converges to the law with density
`exp(-y⁴/12 - ν y²/2)`: the exponential moments converge (`mgf_lim`), and `E exp(c X²)` is bounded for every `c` (`sq_bound`).
Both follow from the identity `∑_σ exp(θ S²/2 + h S) = (2πθ)^(-1/2) ∫ exp(-(z-h)²/(2θ)) (2 cosh z)^b dz` (`hs`).
-/

open MeasureTheory Filter Topology Finset

namespace DSTriviality.GS

open Current (sg)

/-! ### Bounds for `log cosh` -/

lemma cosh_le (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) - u ^ 4 / 12 := by
  have h1 := Real.hasSum_cosh u
  have h2 : HasSum (fun n : ℕ => (u ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Real.exp (u ^ 2 / 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 2)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h := h2.sub h1
  have t0 : ∀ n : ℕ, 0 ≤ (u ^ 2 / 2) ^ n / (n.factorial : ℝ) - u ^ (2 * n) / ((2 * n).factorial : ℝ) := fun n => by
    rw [sub_nonneg, div_pow, ← pow_mul, div_div]
    refine div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) ?_
    exact_mod_cast Nat.two_pow_mul_factorial_le_factorial_two_mul n
  have := h.summable.sum_le_tsum {2} fun n _ => t0 n
  rw [h.tsum_eq, sum_singleton] at this
  norm_num [Nat.factorial] at this
  nlinarith

/-- The constant in the bound for `log cosh`. -/
noncomputable def cc : ℝ := Real.exp (-(9 / 2)) / 12

lemma cc_pos : 0 < cc := by unfold cc; positivity

lemma cc_le : cc ≤ 1 / 12 := by
  unfold cc
  have : Real.exp (-(9 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

lemma lc_le (u : ℝ) : Real.log (Real.cosh u) ≤ u ^ 2 / 2 - cc * min (u ^ 4) (u ^ 2) := by
  have cp := Real.cosh_pos u
  have c0 := cc_pos
  rcases le_total |u| 3 with h | h
  · have u2 : u ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have e1 : Real.cosh u ≤ Real.exp (u ^ 2 / 2) * (1 - cc * u ^ 4) := by
      have k : Real.exp (u ^ 2 / 2) * cc ≤ 1 / 12 := by
        unfold cc
        rw [← mul_div_assoc, ← Real.exp_add]
        have : Real.exp (u ^ 2 / 2 + -(9 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ u ^ 4)
      linarith [cosh_le u]
    have p : 0 < 1 - cc * u ^ 4 := pos_of_mul_pos_right (cp.trans_le e1) (Real.exp_pos _).le
    have := Real.log_le_log cp e1
    rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at this
    have l := Real.log_le_sub_one_of_pos p
    have m := mul_le_mul_of_nonneg_left (min_le_left (u ^ 4) (u ^ 2)) c0.le
    linarith
  · have e : Real.cosh u ≤ Real.exp |u| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have : Real.exp (-|u|) ≤ Real.exp |u| := Real.exp_le_exp.2 (by linarith [abs_nonneg u])
      linarith
    have := Real.log_le_log cp e
    rw [Real.log_exp] at this
    have m := mul_le_mul_of_nonneg_left (min_le_right (u ^ 4) (u ^ 2)) c0.le
    have := mul_le_mul_of_nonneg_right cc_le (sq_nonneg u)
    have : |u| ≤ u ^ 2 / 3 := by rw [← sq_abs u]; nlinarith
    nlinarith [sq_nonneg u]

/-- `log cosh u = u²/2 - u⁴/12 + O(u⁶)`. -/
lemma lc_near {u : ℝ} (hu : |u| ≤ 1) : |Real.log (Real.cosh u) - (u ^ 2 / 2 - u ^ 4 / 12)| ≤ 100 * u ^ 6 := by
  have b := LeeYang.cosh_bound u
  have c2 : Real.cosh u ≤ 2 := by
    have : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := Real.cosh_le_exp_half_sq u
    have u2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
    have : Real.exp (u ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have e : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_three]
    have := (pow_le_pow_iff_left₀ (Real.exp_pos (1 / 2)).le (by norm_num : (0:ℝ) ≤ 2) two_ne_zero).1 e
    linarith
  set v := u ^ 2 with hv
  have v0 : 0 ≤ v := sq_nonneg u
  have v1 : v ≤ 1 := by rw [hv, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have e4 : u ^ 4 = v ^ 2 := by rw [hv]; ring
  have e6 : u ^ 6 = v ^ 3 := by rw [hv]; ring
  have e8 : u ^ 8 = v ^ 4 := by rw [hv]; ring
  rw [e4, e6, e8] at b
  rw [e4, e6]
  set r := Real.cosh u - (1 + v / 2 + v ^ 2 / 24) with hr
  have v3 : 0 ≤ v ^ 3 := by positivity
  have v43 : v ^ 4 ≤ v ^ 3 := by nlinarith
  have r1 : |r| ≤ 3 * v ^ 3 := by
    have : v ^ 4 * Real.cosh u ≤ v ^ 3 * 2 := mul_le_mul v43 c2 (Real.cosh_pos u).le v3
    have h := abs_le.1 b
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  set y := v / 2 + v ^ 2 / 24 + r with hy
  have ey : Real.cosh u = 1 + y := by rw [hy, hr]; ring
  have y0 : 0 ≤ y := by linarith [Real.one_le_cosh u]
  have v32 : v ^ 3 ≤ v := by nlinarith [mul_nonneg v0 (mul_nonneg v0 (sub_nonneg.2 v1)), mul_nonneg v0 (sub_nonneg.2 v1)]
  have v2' : v ^ 2 ≤ v := by nlinarith
  have y4 : y ≤ 4 * v := by linarith
  have up := LeeYang.log_up y0
  have lo := LeeYang.log_lo4 y0
  have y3 : y ^ 3 ≤ 64 * v ^ 3 := (pow_le_pow_left₀ y0 y4 3).trans_eq (by ring)
  have y44 : y ^ 4 ≤ 256 * v ^ 3 := by
    have := (pow_le_pow_left₀ y0 y4 4).trans_eq (by ring : (4 * v) ^ 4 = 256 * v ^ 4)
    linarith
  -- the square
  have sqd : |y ^ 2 / 2 - v ^ 2 / 8| ≤ 9 * v ^ 3 := by
    have e : y ^ 2 / 2 - v ^ 2 / 8 = (v ^ 2 / 24 + r) * (y + v / 2) / 2 := by rw [hy]; ring
    have h1 : |v ^ 2 / 24 + r| ≤ 4 * v ^ 2 := by
      have : v ^ 3 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg v]
    have h2 : |y + v / 2| ≤ 9 / 2 * v := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    nlinarith
  obtain ⟨s1, s2⟩ := abs_le.1 sqd
  have y30 : 0 ≤ y ^ 3 := by positivity
  rw [ey, abs_le]
  constructor <;> linarith

/-! ### The exponent -/

/-- The exponent after the change of variables. -/
noncomputable def Ex (ν η β y : ℝ) : ℝ := -((y - η / β ^ 2) ^ 2 * (β ^ 2 + ν) / 2) + β ^ 4 * Real.log (Real.cosh (y / β))

noncomputable def II (ν η β : ℝ) : ℝ := ∫ y, Real.exp (Ex ν η β y)

noncomputable def I0 (ν η : ℝ) : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 4 / 12) - ν * y ^ 2 / 2 + η * y)

lemma Ex_meas (ν η β : ℝ) : Measurable (Ex ν η β) := by unfold Ex; fun_prop

lemma Ex_le {ν η β : ℝ} (hβ : 1 ≤ β) (h : |ν| + 2 ≤ cc * β ^ 2) (y : ℝ) :
    Ex ν η β y ≤ (|ν| + 1) * η ^ 2 + (|ν| + 2) ^ 2 / (4 * cc) + -1 * y ^ 2 := by
  have b0 : 0 < β := by linarith
  have c0 := cc_pos
  have L := mul_le_mul_of_nonneg_left (lc_le (y / β)) (by positivity : 0 ≤ β ^ 4)
  have e : β ^ 4 * ((y / β) ^ 2 / 2 - cc * min ((y / β) ^ 4) ((y / β) ^ 2)) = β ^ 2 * y ^ 2 / 2 - cc * min (y ^ 4) (β ^ 2 * y ^ 2) := by
    have m : β ^ 4 * min ((y / β) ^ 4) ((y / β) ^ 2) = min (y ^ 4) (β ^ 2 * y ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]; congr 1 <;> field_simp
    rw [← m]; field_simp
  rw [e] at L
  set w := η / β ^ 2 with hw
  have w1 : β ^ 2 * w = η := by rw [hw]; field_simp
  have w2 : w ^ 2 ≤ η ^ 2 := by
    rw [← w1, mul_pow]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    have : 1 ≤ β ^ 2 := one_le_pow₀ hβ
    exact one_le_pow₀ this
  have q : -((y - w) ^ 2 * (β ^ 2 + ν) / 2) = -(β ^ 2 * y ^ 2 / 2) + y * η - β ^ 2 * w ^ 2 / 2 - ν * (y - w) ^ 2 / 2 := by rw [← w1]; ring
  have n1 : -(ν * (y - w) ^ 2 / 2) ≤ |ν| * (y ^ 2 + η ^ 2) := by
    have h1 : -ν * (y - w) ^ 2 ≤ |ν| * (y - w) ^ 2 := mul_le_mul_of_nonneg_right (neg_le_abs ν) (sq_nonneg _)
    have h2 : |ν| * (y - w) ^ 2 ≤ |ν| * (2 * (y ^ 2 + η ^ 2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y + w)]) (abs_nonneg _)
    linarith
  have n2 : y * η ≤ y ^ 2 + η ^ 2 := by nlinarith [sq_nonneg (y - η)]
  have n3 : 0 ≤ β ^ 2 * w ^ 2 / 2 := by positivity
  have mn : (|ν| + 2) * y ^ 2 - (|ν| + 2) ^ 2 / (4 * cc) ≤ cc * min (y ^ 4) (β ^ 2 * y ^ 2) := by
    have k0 : 0 ≤ (|ν| + 2) ^ 2 / (4 * cc) := by positivity
    rcases min_choice (y ^ 4) (β ^ 2 * y ^ 2) with m | m <;> rw [m]
    · have : 0 ≤ (2 * cc * y ^ 2 - (|ν| + 2)) ^ 2 / (4 * cc) := by positivity
      have e : (2 * cc * y ^ 2 - (|ν| + 2)) ^ 2 / (4 * cc) = cc * y ^ 4 - (|ν| + 2) * y ^ 2 + (|ν| + 2) ^ 2 / (4 * cc) := by field_simp; ring
      linarith
    · have := mul_le_mul_of_nonneg_right h (sq_nonneg y)
      linarith
  unfold Ex
  rw [← hw, q]
  linarith

lemma Ex_lim (ν η y : ℝ) : Tendsto (fun β => Ex ν η β y) atTop (𝓝 (-(y ^ 4 / 12) - ν * y ^ 2 / 2 + η * y)) := by
  have i2 : Tendsto (fun β : ℝ => 1 / β ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  -- the main part
  have m : Tendsto (fun β : ℝ => -(y ^ 4 / 12) + y * η - η ^ 2 * (1 / β ^ 2) / 2 - ν * (y - η * (1 / β ^ 2)) ^ 2 / 2) atTop
      (𝓝 (-(y ^ 4 / 12) + y * η - η ^ 2 * 0 / 2 - ν * (y - η * 0) ^ 2 / 2)) :=
    ((tendsto_const_nhds.sub ((i2.const_mul _).div_const _)).sub ((((tendsto_const_nhds.sub (i2.const_mul _)).pow 2).const_mul _).div_const _))
  have d : Tendsto (fun β => Ex ν η β y - (-(y ^ 4 / 12) + y * η - η ^ 2 * (1 / β ^ 2) / 2 - ν * (y - η * (1 / β ^ 2)) ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun β => 100 * y ^ 6 * (1 / β ^ 2)) ?_ (by simpa using i2.const_mul (100 * y ^ 6))
    filter_upwards [eventually_ge_atTop (max 1 |y|)] with β hβ
    have b1 : 1 ≤ β := (le_max_left _ _).trans hβ
    have b0 : 0 < β := by linarith
    have hu : |y / β| ≤ 1 := by rw [abs_div, abs_of_pos b0, div_le_one b0]; exact (le_max_right _ _).trans hβ
    have n := mul_le_mul_of_nonneg_left (lc_near hu) (by positivity : 0 ≤ β ^ 4)
    have e : Ex ν η β y - (-(y ^ 4 / 12) + y * η - η ^ 2 * (1 / β ^ 2) / 2 - ν * (y - η * (1 / β ^ 2)) ^ 2 / 2)
        = β ^ 4 * (Real.log (Real.cosh (y / β)) - ((y / β) ^ 2 / 2 - (y / β) ^ 4 / 12)) := by unfold Ex; field_simp; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity : 0 < β ^ 4)]
    refine n.trans_eq ?_
    field_simp
  have := d.add m
  simp only [sub_add_cancel] at this
  convert this using 2
  ring

lemma Ex_int {ν η β : ℝ} (hβ : 1 ≤ β) (h : |ν| + 2 ≤ cc * β ^ 2) : Integrable fun y => Real.exp (Ex ν η β y) :=
  ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp ((|ν| + 1) * η ^ 2 + (|ν| + 2) ^ 2 / (4 * cc)))).mono' (Ex_meas ν η β).exp.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]; exact Real.exp_le_exp.2 (Ex_le hβ h y))

lemma big_beta (ν : ℝ) : ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ |ν| + 2 ≤ cc * β ^ 2 :=
  (eventually_ge_atTop 1).and (((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop cc_pos).eventually_ge_atTop _)

theorem II_lim (ν η : ℝ) : Tendsto (II ν η) atTop (𝓝 (I0 ν η)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => Real.exp ((|ν| + 1) * η ^ 2 + (|ν| + 2) ^ 2 / (4 * cc)) * Real.exp (-1 * y ^ 2))
    (Eventually.of_forall fun β => (Ex_meas ν η β).exp.aestronglyMeasurable) ?_ ((integrable_exp_neg_mul_sq one_pos).const_mul _)
    (ae_of_all _ fun y => (Real.continuous_exp.tendsto _).comp (Ex_lim ν η y))
  filter_upwards [big_beta ν] with β hβ
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]; exact Real.exp_le_exp.2 (Ex_le hβ.1 hβ.2 y)

lemma I0_int (ν η : ℝ) : Integrable fun y : ℝ => Real.exp (-(y ^ 4 / 12) - ν * y ^ 2 / 2 + η * y) := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (3 * (|ν| / 2 + 2) ^ 2 + η ^ 2))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : -ν * y ^ 2 ≤ |ν| * y ^ 2 := mul_le_mul_of_nonneg_right (neg_le_abs ν) (sq_nonneg _)
  nlinarith [sq_nonneg (y ^ 2 / 6 - (|ν| / 2 + 2)), sq_nonneg (y - η)]

lemma I0_pos (ν η : ℝ) : 0 < I0 ν η := integral_exp_pos (I0_int ν η)

/-! ### Sums over spins -/

/-- The sum of the spins. -/
def Su {b : ℕ} (s : Fin b → ZMod 2) : ℝ := ∑ i, sg (s i)

lemma sum_spin (b : ℕ) (u : ℝ) : ∑ s : Fin b → ZMod 2, Real.exp (u * Su s) = (2 * Real.cosh u) ^ b := by
  have e : ∀ s : Fin b → ZMod 2, Real.exp (u * Su s) = ∏ i, Real.exp (u * sg (s i)) := fun s => by rw [Su, mul_sum, Real.exp_sum]
  have two : ∑ a : ZMod 2, Real.exp (u * sg a) = 2 * Real.cosh u := by
    have : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, sum_pair (by decide), Real.cosh_eq]
    simp [sg]; ring
  simp only [e]
  have := (Finset.prod_univ_sum (fun _ : Fin b => (univ : Finset (ZMod 2))) fun _ a => Real.exp (u * sg a)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this, two, prod_const, card_univ, Fintype.card_fin]

/-- `∑_σ exp(θ S²/2 + h S)`. -/
noncomputable def ZZ (b : ℕ) (th h : ℝ) : ℝ := ∑ s : Fin b → ZMod 2, Real.exp (th * Su s ^ 2 / 2 + h * Su s)

lemma ZZ_pos (b : ℕ) (th h : ℝ) : 0 < ZZ b th h := sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_univ _⟩

/-- **The Gaussian identity**, with `κ = 1/θ`. -/
lemma hs {b : ℕ} {k : ℝ} (hk : 0 < k) (h : ℝ) : √(2 * Real.pi / k) * ZZ b (1 / k) h = ∫ z : ℝ, Real.exp (-(k / 2) * (z - h) ^ 2) * (2 * Real.cosh z) ^ b := by
  have g : ∀ S : ℝ, Integrable (fun z : ℝ => Real.exp (-(k / 2) * (z - h) ^ 2) * Real.exp (z * S)) ∧
      ∫ z : ℝ, Real.exp (-(k / 2) * (z - h) ^ 2) * Real.exp (z * S) = √(2 * Real.pi / k) * Real.exp (1 / k * S ^ 2 / 2 + h * S) := fun S => by
    have e : ∀ z : ℝ, Real.exp (-(k / 2) * (z - h) ^ 2) * Real.exp (z * S) = Real.exp (1 / k * S ^ 2 / 2 + h * S) * Real.exp (-(k / 2) * (z - (h + S / k)) ^ 2) := fun z => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    have i := (integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).comp_sub_right (h + S / k)
    simp only [e]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(k / 2) * z ^ 2)) (h + S / k), integral_gaussian, mul_comm]
    congr 2; field_simp
  simp only [← sum_spin, mul_sum]
  rw [integral_finsetSum _ fun s _ => (g (Su s)).1, ZZ, mul_sum]
  exact sum_congr rfl fun s _ => (g (Su s)).2.symm

/-- The same after `z = y/β`, for `b = β⁴`, `k = β⁴ + ν β²`, `h = η/β³`. -/
lemma hs2 {b : ℕ} {β ν : ℝ} (hβ : 0 < β) (hb : (b : ℝ) = β ^ 4) (hk : 0 < β ^ 4 + ν * β ^ 2) (η : ℝ) :
    √(2 * Real.pi / (β ^ 4 + ν * β ^ 2)) * ZZ b (1 / (β ^ 4 + ν * β ^ 2)) (η / β ^ 3) = 2 ^ b * (1 / β * II ν η β) := by
  rw [hs hk]
  have c := Measure.integral_comp_div (fun z : ℝ => Real.exp (-((β ^ 4 + ν * β ^ 2) / 2) * (z - η / β ^ 3) ^ 2) * (2 * Real.cosh z) ^ b) β
  rw [abs_of_pos hβ, smul_eq_mul] at c
  have e : ∀ y : ℝ, Real.exp (-((β ^ 4 + ν * β ^ 2) / 2) * (y / β - η / β ^ 3) ^ 2) * (2 * Real.cosh (y / β)) ^ b = 2 ^ b * Real.exp (Ex ν η β y) := fun y => by
    have h1 : Real.cosh (y / β) ^ b = Real.exp (β ^ 4 * Real.log (Real.cosh (y / β))) := by
      rw [← hb, ← Real.log_pow, Real.exp_log (pow_pos (Real.cosh_pos _) _)]
    rw [mul_pow, h1, mul_left_comm, ← Real.exp_add]
    congr 2
    unfold Ex
    field_simp
  simp only [e] at c
  rw [integral_const_mul] at c
  change 2 ^ b * II ν η β = _ at c
  rw [show 2 ^ b * (1 / β * II ν η β) = 1 / β * (2 ^ b * II ν η β) by ring, c, ← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]

/-- The scale: `β = b^(1/4)`. -/
noncomputable def be (b : ℕ) : ℝ := √√b

lemma be_four (b : ℕ) : be b ^ 4 = b := by
  unfold be
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

lemma be_top : Tendsto be atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- `θ_b`. -/
noncomputable def th (ν : ℝ) (b : ℕ) : ℝ := 1 / (be b ^ 4 + ν * be b ^ 2)

lemma den_pos (ν : ℝ) : ∀ᶠ b : ℕ in atTop, 0 < be b ∧ 0 < be b ^ 4 + ν * be b ^ 2 := by
  filter_upwards [be_top.eventually (big_beta ν)] with b hb
  have h0 : 0 < be b := by linarith [hb.1]
  refine ⟨h0, ?_⟩
  have : cc * be b ^ 2 ≤ 1 / 12 * be b ^ 2 := mul_le_mul_of_nonneg_right cc_le (sq_nonneg _)
  have h1 : 0 < be b ^ 2 + ν := by nlinarith [neg_abs_le ν, hb.2, sq_nonneg (be b)]
  have := mul_pos (pow_pos h0 2) h1
  nlinarith

/-- **Exponential moments** of `X = S/β³`. -/
theorem mgf_lim (ν η : ℝ) : Tendsto (fun b : ℕ => ZZ b (th ν b) (η / be b ^ 3) / ZZ b (th ν b) 0) atTop (𝓝 (I0 ν η / I0 ν 0)) := by
  refine (((II_lim ν η).comp be_top).div ((II_lim ν 0).comp be_top) (I0_pos ν 0).ne').congr' ?_
  filter_upwards [den_pos ν] with b hb
  have a1 := hs2 hb.1 (be_four b).symm hb.2 η
  have a2 := hs2 hb.1 (be_four b).symm hb.2 0
  rw [zero_div] at a2
  have s0 : 0 < √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2)) := Real.sqrt_pos.2 (div_pos (by positivity) hb.2)
  have b0 := hb.1
  change II ν η (be b) / II ν 0 (be b) = _
  symm
  unfold th
  rw [← mul_div_mul_left _ _ s0.ne', a1, a2, mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]

/-- **Gaussian moments** of `X = S/β³` are bounded: `E exp(c X²) ≤ A` for large `b`. -/
theorem sq_bound (ν : ℝ) {c : ℝ} (hc : 0 ≤ c) : ∃ A : ℝ, ∀ᶠ b : ℕ in atTop,
    (∑ s : Fin b → ZMod 2, Real.exp (c * (Su s / be b ^ 3) ^ 2) * Real.exp (th ν b * Su s ^ 2 / 2)) / ZZ b (th ν b) 0 ≤ A := by
  set ν' := ν - (2 * c + 1) with hν'
  have L := ((II_lim ν' 0).comp be_top).div ((II_lim ν 0).comp be_top) (I0_pos ν 0).ne'
  refine ⟨I0 ν' 0 / I0 ν 0 + 1, ?_⟩
  have r1 : Tendsto (fun b : ℕ => (2 * c + 1) * (1 / ((1 + ν * (1 / be b ^ 2)) * (1 + ν' * (1 / be b ^ 2))))) atTop (𝓝 ((2 * c + 1) * (1 / ((1 + ν * 0) * (1 + ν' * 0))))) := by
    have i2 : Tendsto (fun b : ℕ => 1 / be b ^ 2) atTop (𝓝 0) := by
      have : Tendsto (fun β : ℝ => 1 / β ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      exact this.comp be_top
    exact (tendsto_const_nhds.div (((i2.const_mul ν).const_add 1).mul ((i2.const_mul ν').const_add 1)) (by simp)).const_mul _
  filter_upwards [den_pos ν, den_pos ν', L.eventually (ge_mem_nhds (lt_add_one _)), r1.eventually (lt_mem_nhds (by simp : 2 * c < (2 * c + 1) * (1 / ((1 + ν * 0) * (1 + ν' * 0)))))]
    with b hb hb' hL hr
  have b0 := hb.1
  have hle : th ν b + 2 * c / be b ^ 6 ≤ th ν' b := by
    have e : th ν' b - th ν b = (2 * c + 1) * (1 / ((1 + ν * (1 / be b ^ 2)) * (1 + ν' * (1 / be b ^ 2)))) / be b ^ 6 := by
      have d1 := hb.2.ne'
      have d2 := hb'.2.ne'
      have f1 : 1 + ν * (1 / be b ^ 2) = (be b ^ 4 + ν * be b ^ 2) / be b ^ 4 := by field_simp
      have f2 : 1 + ν' * (1 / be b ^ 2) = (be b ^ 4 + ν' * be b ^ 2) / be b ^ 4 := by field_simp
      rw [f1, f2]
      unfold th
      rw [div_sub_div _ _ d2 d1]
      field_simp
      rw [hν']; ring
    have := div_le_div_of_nonneg_right hr.le (by positivity : 0 ≤ be b ^ 6)
    linarith
  have num : ∑ s : Fin b → ZMod 2, Real.exp (c * (Su s / be b ^ 3) ^ 2) * Real.exp (th ν b * Su s ^ 2 / 2) ≤ ZZ b (th ν' b) 0 := by
    refine sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg (Su s))
    have e : c * (Su s / be b ^ 3) ^ 2 = 2 * c / be b ^ 6 * Su s ^ 2 / 2 := by field_simp
    rw [e]; linarith
  have a1 := hs2 hb'.1 (be_four b).symm hb'.2 0
  have a2 := hs2 hb.1 (be_four b).symm hb.2 0
  rw [zero_div] at a1 a2
  have z1 := ZZ_pos b (th ν' b) 0
  have z2 := ZZ_pos b (th ν b) 0
  refine le_trans (div_le_div_of_nonneg_right num z2.le) (le_trans ?_ hL)
  simp only [Pi.div_apply, Function.comp_apply]
  -- the prefactors
  have t1 : th ν b ≤ th ν' b := le_trans (le_add_of_nonneg_right (by positivity)) hle
  have s1 : √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2)) ≤ √(2 * Real.pi / (be b ^ 4 + ν' * be b ^ 2)) := by
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 2 * Real.pi)
    unfold th at this
    rwa [mul_one_div, mul_one_div] at this
  have s0 : 0 < √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2)) := Real.sqrt_pos.2 (div_pos (by positivity) hb.2)
  have i0 : 0 < II ν 0 (be b) := by
    have : 0 < 2 ^ b * (1 / be b * II ν 0 (be b)) := by rw [← a2]; exact mul_pos s0 z2
    exact pos_of_mul_pos_right (pos_of_mul_pos_right this (by positivity)) (by positivity)
  rw [div_le_div_iff₀ z2 i0]
  have k1 : √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2)) * ZZ b (th ν' b) 0 ≤ 2 ^ b * (1 / be b * II ν' 0 (be b)) := by
    rw [← a1]; exact mul_le_mul_of_nonneg_right s1 z1.le
  have k2 : √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2)) * ZZ b (th ν b) 0 = 2 ^ b * (1 / be b * II ν 0 (be b)) := a2
  set D : ℝ := 2 ^ b * (1 / be b)
  have D0 : 0 < D := by positivity
  set s := √(2 * Real.pi / (be b ^ 4 + ν * be b ^ 2))
  refine le_of_mul_le_mul_left ?_ (mul_pos s0 D0)
  calc s * D * (ZZ b (th ν' b) 0 * II ν 0 (be b)) = s * ZZ b (th ν' b) 0 * (D * II ν 0 (be b)) := by ring
    _ ≤ 2 ^ b * (1 / be b * II ν' 0 (be b)) * (D * II ν 0 (be b)) := mul_le_mul_of_nonneg_right k1 (by positivity)
    _ = D * II ν' 0 (be b) * (2 ^ b * (1 / be b * II ν 0 (be b))) := by ring
    _ = D * II ν' 0 (be b) * (s * ZZ b (th ν b) 0) := by rw [k2]
    _ = _ := by ring

end DSTriviality.GS
