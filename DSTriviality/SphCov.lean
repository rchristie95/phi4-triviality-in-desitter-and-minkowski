module

public import DSTriviality.SphRot
public import DSTriviality.BridgeCrit
public import DSTriviality.SmallShift

/-!
# The covariance of the averages on the sphere

`sph_lim`: if the covariances of the smeared fields of the flat model converge to those of the massless free field along the scales `⌊1/a_n⌋`, then the
covariances of the averages over the sphere, divided by the variance of the total average, converge to `sphCov`.  The part of the lattice with `|a x| > R` is
uniformly small by the condition (R) for the flat model (`resp_flat`).
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.S4

open FlatTriviality Flat Current
open Spin (Om Om_pos)

/-- The lattice point `a x`. -/
def pa (a : ℝ) (x : Z4) : Fin 4 → ℝ := fun i => a * x i

lemma Om_W (a : ℝ) (x : Z4) : Om a x = W (pa a x) := by
  unfold Om W pa
  simp only [mul_pow, ← mul_sum]

/-! ### Cutoffs -/

/-- One for `|y| ≤ R` and zero for `|y| ≥ R + 1`. -/
noncomputable def cut (R : ℕ) (y : Fin 4 → ℝ) : ℝ := max 0 (min 1 (R + 1 - ‖y‖))

lemma cut_cont (R : ℕ) : Continuous (cut R) := by unfold cut; fun_prop

lemma cut_nonneg (R : ℕ) (y : Fin 4 → ℝ) : 0 ≤ cut R y := le_max_left _ _

lemma cut_le (R : ℕ) (y : Fin 4 → ℝ) : cut R y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_one {R : ℕ} {y : Fin 4 → ℝ} (h : ‖y‖ ≤ R) : cut R y = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cut_zero {R : ℕ} {y : Fin 4 → ℝ} (h : R + 1 < ‖y‖) : cut R y = 0 := by
  unfold cut; exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma cut_far (R : ℕ) (y : Fin 4 → ℝ) : (1 - cut R y) * W y ≤ 2 / (1 + (R : ℝ) ^ 2) := by
  by_cases h : ‖y‖ ≤ R
  · rw [cut_one h, sub_self, zero_mul]; positivity
  · have h := (not_le.1 h).le
    refine (mul_le_of_le_one_left (W_pos y).le (by linarith [cut_nonneg R y])).trans ?_
    unfold W
    have : (R : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith [sq_sum_ge y])

/-- `W³ h` with a cutoff, as a test function. -/
noncomputable def tst (R : ℕ) {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) : Test :=
  ⟨⟨fun y => cut R y * (W y ^ 3 * h y), (cut_cont R).mul ((W_cont.pow 3).mul hc)⟩, HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    change cut R y * _ = 0
    rw [cut_zero hy, zero_mul]⟩

lemma tst_ap (R : ℕ) {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) (y : Fin 4 → ℝ) : tst R hc y = cut R y * (W y ^ 3 * h y) := rfl

/-! ### Sums over pairs of lattice points -/

section sums
variable {G : Z4 → ℝ} {a : ℝ}

/-- `Ω³ Ω³ G`. -/
noncomputable def ph (G : Z4 → ℝ) (a : ℝ) (q : Z4 × Z4) : ℝ := Om a q.1 ^ 3 * Om a q.2 ^ 3 * G (q.1 - q.2)

lemma ph_nonneg (G0 : ∀ v, 0 ≤ G v) (q : Z4 × Z4) : 0 ≤ ph G a q := by
  have := Om_pos a q.1; have := Om_pos a q.2; have := G0 (q.1 - q.2)
  unfold ph; positivity

lemma ph_enn (_G0 : ∀ v, 0 ≤ G v) (q : Z4 × Z4) : (omw a q.1 : ℝ≥0∞) * omw a q.2 * flat G q.1 q.2 = ENNReal.ofReal (ph G a q) := by
  have := Om_pos a q.1; have := Om_pos a q.2
  unfold ph flat
  rw [omw_enn, omw_enn, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

lemma SI_ph (G0 : ∀ v, 0 ≤ G v) : SI (flat G) a = ∑' q, ENNReal.ofReal (ph G a q) := tsum_congr fun q => ph_enn G0 q

lemma ph_top {B : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (GB : ∀ v, G v ≤ B) : SI (flat G) a ≠ ∞ := by
  have o := om_top ha h1
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top o o) (ENNReal.ofReal_ne_top (r := B))) ?_
  unfold SI
  calc _ ≤ ∑' q : Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2 * ENNReal.ofReal B := _root_.tsum_le_tsum fun q => mul_le_mul_right (ENNReal.ofReal_le_ofReal (GB _)) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, _root_.tsum_prod (f := fun x y : Z4 => (omw a x : ℝ≥0∞) * omw a y)]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

lemma ph_sum {B : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 ≤ G v) (GB : ∀ v, G v ≤ B) : Summable (ph G a) := by
  have := ENNReal.summable_toReal (by rw [← SI_ph G0]; exact ph_top ha h1 GB)
  exact this.congr fun q => ENNReal.toReal_ofReal (ph_nonneg G0 q)

/-- **The part near infinity.** -/
lemma tail_le {B c₄ : ℝ} {J : ℝ≥0} (hJ : 0 < J) (ha : 0 < a) (h1 : a ≤ 1) (Gp : ∀ v, 0 < G v) (GB : ∀ v, G v ≤ B) (h4 : 0 ≤ c₄) (C3 : Mono4 G) (C4 : Slide G c₄) (R : ℕ) :
    ∑' q : Z4 × Z4, (1 - cut R (pa a q.1)) * ph G a q ≤ 40000 * (500000000000000 * c₄) * (2 / (1 + (R : ℝ) ^ 2)) * ∑' q, ph G a q := by
  have G0 := fun v => (Gp v).le
  have J0 : (0 : ℝ) < J := hJ
  set C := 500000000000000 * c₄ with hC
  have C0 : 0 ≤ C := by positivity
  have S := ph_top ha h1 GB
  have hi : ∀ x, HI (flat G) a x ≤ ENNReal.ofReal (C * a ^ 4) * SI (flat G) a * ENNReal.ofReal (Om a x) := fun x => by
    have r := resp_flat (J := J) ha h1 Gp h4 C3 C4 x
    unfold SP at r
    rw [show a ^ 6 * (J : ℝ) = a ^ 2 * J * a ^ 4 by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 2 * (J : ℝ))] at r
    have p : ENNReal.ofReal (a ^ 2 * J) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have e : ((C.toNNReal : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (a ^ 2 * J) * ENNReal.ofReal (a ^ 4) * SI (flat G) a) * ENNReal.ofReal (Om a x)
        = ENNReal.ofReal (a ^ 2 * J) * (ENNReal.ofReal (C * a ^ 4) * SI (flat G) a * ENNReal.ofReal (Om a x)) := by
      rw [ENNReal.ofReal_mul C0]
      change ENNReal.ofReal C * _ * _ = _
      ring
    rw [e] at r
    exact (ENNReal.mul_le_mul_iff_right p ENNReal.ofReal_ne_top).1 r
  clear_value C
  have u0 : ∀ y, 0 ≤ 1 - cut R y := fun y => by linarith [cut_le R y]
  have k : ∑' q : Z4 × Z4, ENNReal.ofReal ((1 - cut R (pa a q.1)) * ph G a q) ≤ ENNReal.ofReal (40000 * C * (2 / (1 + (R : ℝ) ^ 2))) * SI (flat G) a := by
    have e : ∀ q : Z4 × Z4, ENNReal.ofReal ((1 - cut R (pa a q.1)) * ph G a q) = ENNReal.ofReal (1 - cut R (pa a q.1)) * omw a q.1 * (flat G q.1 q.2 * omw a q.2) := fun q => by
      rw [ENNReal.ofReal_mul (u0 _), ← ph_enn G0]; ring
    simp only [e]
    rw [_root_.tsum_prod (f := fun x y : Z4 => ENNReal.ofReal (1 - cut R (pa a x)) * omw a x * (flat G x y * omw a y))]
    simp only [ENNReal.tsum_mul_left]
    have s : ENNReal.ofReal (a ^ 4) * ∑' x : Z4, (omw a x : ℝ≥0∞) ≤ ENNReal.ofReal 40000 := by
      simp only [omw_enn]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by have := Om_pos a x; positivity) (Om_summable ha h1), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      refine (Om_summable ha h1).tsum_le_of_sum_le fun s => ?_
      rw [le_div_iff₀ (by positivity), mul_comm]; exact sum_Om ha h1 s
    calc _ ≤ ∑' x, (omw a x : ℝ≥0∞) * (ENNReal.ofReal (C * a ^ 4) * SI (flat G) a * ENNReal.ofReal (2 / (1 + (R : ℝ) ^ 2))) := by
          refine _root_.tsum_le_tsum fun x => ?_
          refine (mul_le_mul_right (hi x) _).trans (le_of_eq_of_le ?_ (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (cut_far R (pa a x))) (ENNReal.ofReal (C * a ^ 4) * SI (flat G) a)) (omw a x : ℝ≥0∞)))
          rw [ENNReal.ofReal_mul (u0 _), Om_W]; ring
      _ = ENNReal.ofReal C * ENNReal.ofReal (2 / (1 + (R : ℝ) ^ 2)) * SI (flat G) a * (ENNReal.ofReal (a ^ 4) * ∑' x : Z4, (omw a x : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul C0]; ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 / (1 + (R : ℝ) ^ 2)) * SI (flat G) a * ENNReal.ofReal 40000 := mul_le_mul_right s _
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]; ring
  have k2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top S) k
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), SI_ph G0, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at k2
  simpa only [ENNReal.toReal_ofReal (ph_nonneg G0 _), ENNReal.toReal_ofReal (mul_nonneg (u0 _) (ph_nonneg G0 _))] using k2

/-- `∑∑ Ω³ Ω³ h h G`. -/
noncomputable def qa (G : Z4 → ℝ) (a : ℝ) (h : Z4 → ℝ) : ℝ := ∑' q : Z4 × Z4, h q.1 * h q.2 * ph G a q

lemma qa_sum {B H : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 ≤ G v) (GB : ∀ v, G v ≤ B) {h : Z4 → ℝ} (hh : ∀ x, |h x| ≤ H) : Summable fun q : Z4 × Z4 => h q.1 * h q.2 * ph G a q := by
  refine Summable.of_norm_bounded ((ph_sum ha h1 G0 GB).mul_left (H * H)) fun q => ?_
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ph_nonneg G0 q)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hh _) (hh _) (abs_nonneg _) H0) (ph_nonneg G0 q)

/-- `∑∑ f(ax) f(ay) G(x - y)`. -/
noncomputable def na (G : Z4 → ℝ) (a : ℝ) (f : Test) : ℝ := ∑' q : Z4 × Z4, f (pa a q.1) * f (pa a q.2) * G (q.1 - q.2)

/-- The cutoff changes little. -/
lemma cut_diff {B c₄ H : ℝ} {J : ℝ≥0} (hJ : 0 < J) (ha : 0 < a) (h1 : a ≤ 1) (Gp : ∀ v, 0 < G v) (GB : ∀ v, G v ≤ B) (Ge : ∀ v, G (-v) = G v) (h4 : 0 ≤ c₄) (C3 : Mono4 G) (C4 : Slide G c₄)
    {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) (hh : ∀ y, |h y| ≤ H) (R : ℕ) :
    |qa G a (fun x => h (pa a x)) - na G a (tst R hc)| ≤ 2 * H ^ 2 * (40000 * (500000000000000 * c₄) * (2 / (1 + (R : ℝ) ^ 2))) * qa G a 1 := by
  have G0 := fun v => (Gp v).le
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  have P := ph_sum ha h1 G0 GB
  have u0 : ∀ y, 0 ≤ 1 - cut R y := fun y => by linarith [cut_le R y]
  have u1 : ∀ y, 1 - cut R y ≤ 1 := fun y => by linarith [cut_nonneg R y]
  have e : ∀ q : Z4 × Z4, tst R hc (pa a q.1) * tst R hc (pa a q.2) * G (q.1 - q.2) = cut R (pa a q.1) * h (pa a q.1) * (cut R (pa a q.2) * h (pa a q.2)) * ph G a q := fun q => by
    rw [tst_ap, tst_ap, ← Om_W, ← Om_W]; unfold ph; ring
  have s1 := qa_sum ha h1 G0 GB fun x => hh (pa a x)
  have s2 : Summable fun q : Z4 × Z4 => cut R (pa a q.1) * h (pa a q.1) * (cut R (pa a q.2) * h (pa a q.2)) * ph G a q :=
    qa_sum (h := fun x => cut R (pa a x) * h (pa a x)) (H := H) ha h1 G0 GB fun x => by
      rw [abs_mul, abs_of_nonneg (cut_nonneg _ _)]; exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans (hh _)
  have t1 : Summable fun q : Z4 × Z4 => (1 - cut R (pa a q.1)) * ph G a q := P.of_nonneg_of_le (fun q => mul_nonneg (u0 _) (ph_nonneg G0 q)) fun q => mul_le_of_le_one_left (ph_nonneg G0 q) (u1 _)
  have t2 : Summable fun q : Z4 × Z4 => (1 - cut R (pa a q.2)) * ph G a q := P.of_nonneg_of_le (fun q => mul_nonneg (u0 _) (ph_nonneg G0 q)) fun q => mul_le_of_le_one_left (ph_nonneg G0 q) (u1 _)
  have sw : ∑' q : Z4 × Z4, (1 - cut R (pa a q.2)) * ph G a q = ∑' q : Z4 × Z4, (1 - cut R (pa a q.1)) * ph G a q := by
    rw [← (Equiv.prodComm Z4 Z4).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    unfold ph
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← Ge (q.2 - q.1), neg_sub]; ring
  have one : qa G a 1 = ∑' q, ph G a q := tsum_congr fun q => by simp
  have T := tail_le hJ ha h1 Gp GB h4 C3 C4 R
  rw [one]
  unfold qa na
  rw [tsum_congr e, ← s1.tsum_sub s2]
  have b : ∀ q : Z4 × Z4, ‖h (pa a q.1) * h (pa a q.2) * ph G a q - cut R (pa a q.1) * h (pa a q.1) * (cut R (pa a q.2) * h (pa a q.2)) * ph G a q‖ ≤
      H ^ 2 * ((1 - cut R (pa a q.1)) * ph G a q + (1 - cut R (pa a q.2)) * ph G a q) := fun q => by
    have p := ph_nonneg (a := a) G0 q
    have c1 := cut_nonneg R (pa a q.1)
    have c2 := cut_le R (pa a q.1)
    have c3 := cut_nonneg R (pa a q.2)
    have c4 := cut_le R (pa a q.2)
    have r : h (pa a q.1) * h (pa a q.2) * ph G a q - cut R (pa a q.1) * h (pa a q.1) * (cut R (pa a q.2) * h (pa a q.2)) * ph G a q
        = (h (pa a q.1) * h (pa a q.2)) * ((1 - cut R (pa a q.1) * cut R (pa a q.2)) * ph G a q) := by ring
    have c5 : cut R (pa a q.1) * cut R (pa a q.2) ≤ 1 := (mul_le_of_le_one_right c1 c4).trans c2
    rw [r, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - cut R (pa a q.1) * cut R (pa a q.2)) p)]
    refine mul_le_mul (by rw [sq]; exact mul_le_mul (hh _) (hh _) (abs_nonneg _) H0) ?_ (mul_nonneg (by linarith) p) (by positivity)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) p
  have M := tsum_of_norm_bounded ((t1.add t2).mul_left (H ^ 2)).hasSum b
  rw [Real.norm_eq_abs] at M
  refine M.trans ?_
  rw [tsum_mul_left, t1.tsum_add t2, sw, ← two_mul]
  calc _ = 2 * H ^ 2 * ∑' q : Z4 × Z4, (1 - cut R (pa a q.1)) * ph G a q := by ring
    _ ≤ 2 * H ^ 2 * _ := mul_le_mul_of_nonneg_left T (by positivity)
    _ = _ := by ring

end sums

/-! ### Real spacings -/

/-- The cutoff as a test function. -/
noncomputable def ct (R : ℕ) : Test := ⟨⟨cut R, cut_cont R⟩, HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => by
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact cut_zero hy⟩

lemma ct_ap (R : ℕ) (y : Fin 4 → ℝ) : ct R y = cut R y := rfl

lemma fl_ev {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) : ∀ᶠ n in atTop, 1 ≤ ⌊1 / a n⌋₊ := by
  filter_upwards [ha.eventually_le_const one_pos] with n h1
  exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (a0 n)]; linarith)

section seq
variable {G : Z4 → ℝ} (T : Two G) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
  (H : ∀ f g : Test, Tendsto (fun n => cov G ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g)))
include T ha a0 H

/-- The spacing `a` in place of `1/⌊1/a⌋`. -/
lemma na_lim (f : Test) : Tendsto (fun n => na G (a n) f / sg G ⌊1 / a n⌋₊) atTop (𝓝 (free f f)) := by
  obtain ⟨R, hR⟩ := test_box f
  have s0 : ∀ L, 0 < sg G L := fun L => sg_pos T
  suffices D : Tendsto (fun n => na G (a n) f / sg G ⌊1 / a n⌋₊ - cov G ⌊1 / a n⌋₊ f f) atTop (𝓝 0) by
    have := D.add (H f f)
    rw [zero_add] at this
    exact this.congr fun n => by ring
  set M := free (ct (2 * R)) (ct (2 * R)) + 1 with hM
  have B := (H (ct (2 * R)) (ct (2 * R))).eventually_lt_const (show free (ct (2 * R)) (ct (2 * R)) < M by linarith)
  have M0 : 0 < M := by
    have : 0 ≤ free (ct (2 * R)) (ct (2 * R)) := ge_of_tendsto (H _ _) ((fl_ev ha a0).mono fun n h => cov_nonneg T _ h)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨δ, d0, hδ⟩ := Metric.uniformContinuous_iff.1 (tens_uc f f) (ε / (2 * M)) (by positivity)
  have sm : ∀ᶠ n in atTop, 2 * R * a n < δ := by
    have := ha.const_mul (2 * (R : ℝ))
    rw [mul_zero] at this
    exact this.eventually_lt_const d0
  filter_upwards [B, sm, ha.eventually_le_const one_pos] with n hB hs h1
  have a0 := a0 n
  set b := a n
  set L := ⌊1 / b⌋₊ with hL
  have L1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ a0]; linarith)
  have Lp : (0 : ℝ) < L := by exact_mod_cast L1
  have l1 : b * L ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / b by positivity)
    rw [← hL, le_div_iff₀ a0] at this; linarith
  have l2 : 1 < b * L + b := by
    have := Nat.lt_floor_add_one (1 / b)
    rw [← hL, div_lt_iff₀ a0] at this; linarith
  have l3 : 1 ≤ 2 * (b * L) := by
    have : b * 1 ≤ b * L := mul_le_mul_of_nonneg_left (by exact_mod_cast L1) a0.le
    linarith
  set V := zb (2 * R * L) with hV
  have mV : ∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ 2 * R * L) → x ∈ V := fun x h => mem_zb.2 (nrm_le.2 fun i => by
    have := h i
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this)
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have v1 : ∀ x ∉ V, f (pa b x) = 0 := fun x hx => by
    by_contra h
    refine hx (mV x fun i => ?_)
    have := hR _ h i
    unfold pa at this
    rw [abs_mul, abs_of_pos a0] at this
    have p := abs_nonneg (x i : ℝ)
    nlinarith
  have v2 : ∀ x ∉ V, f (Flat.pt L x) = 0 := fun x hx => by
    by_contra h
    refine hx (mV x fun i => ?_)
    have := hR _ h i
    unfold Flat.pt at this
    rw [abs_div, abs_of_pos Lp, div_le_iff₀ Lp] at this
    nlinarith
  have near : ∀ x ∈ V, dist (pa b x) (Flat.pt L x) < δ := fun x hx => by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) hs
    have p := nrm_le.1 (mem_zb.1 hx) i
    have p : |(x i : ℝ)| ≤ 2 * R * L := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast p
    unfold pa Flat.pt
    rw [Real.dist_eq, show b * (x i : ℝ) - x i / L = -(x i * ((1 - b * L) / L)) by field_simp; ring, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith) Lp.le : 0 ≤ (1 - b * L) / L)]
    calc _ ≤ 2 * R * L * ((1 - b * L) / L) := mul_le_mul_of_nonneg_right p (div_nonneg (by linarith) Lp.le)
      _ = 2 * R * (1 - b * L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : na G b f = ∑ x ∈ V, ∑ y ∈ V, f (pa b x) * f (pa b y) * G (x - y) := by
    unfold na
    rw [tsum_eq_sum (s := V ×ˢ V) fun q hq => ?_, sum_product]
    rw [mem_product, not_and_or] at hq
    rcases hq with h | h
    · rw [v1 _ h]; ring
    · rw [v1 _ h]; ring
  have e2 : ∑ x ∈ V, ∑ y ∈ V, G (x - y) ≤ nu G L (ct (2 * R)) (ct (2 * R)) := by
    classical
    obtain ⟨U, hU⟩ := supp L1 (ct (2 * R))
    have v : ∀ x ∉ U ∪ V, ct (2 * R) (Flat.pt L x) = 0 := fun x hx => hU x fun k => hx (mem_union_left _ k)
    have o : ∀ x ∈ V, ct (2 * R) (Flat.pt L x) = 1 := fun x hx => by
      refine cut_one ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      have p := nrm_le.1 (mem_zb.1 hx) i
      have p : |(x i : ℝ)| ≤ 2 * R * L := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast p
      unfold Flat.pt
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Lp, div_le_iff₀ Lp]; push_cast; exact p
    have nn : ∀ x y, 0 ≤ ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := fun x y => mul_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)) (T.pos _).le
    rw [nu_sum v v]
    calc _ = ∑ x ∈ V, ∑ y ∈ V, ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [o x hx, o y hy, one_mul, one_mul]
      _ ≤ ∑ x ∈ V, ∑ y ∈ U ∪ V, ct (2 * R) (Flat.pt L x) * ct (2 * R) (Flat.pt L y) * G (x - y) := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => nn x y
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => sum_nonneg fun y _ => nn x y
  have e3 : |na G b f - nu G L f f| ≤ ε / (2 * M) * ∑ x ∈ V, ∑ y ∈ V, G (x - y) := by
    rw [e1, nu_sum v2 v2, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sub_mul, abs_mul, abs_of_pos (T.pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (T.pos _).le
    have := hδ (a := (pa b x, pa b y)) (b := (Flat.pt L x, Flat.pt L y)) (max_lt (near x hx) (near y hy))
    rw [Real.dist_eq] at this
    exact this.le
  have s := s0 L
  have c : cov G L f f = nu G L f f / sg G L := rfl
  have hB : nu G L (ct (2 * R)) (ct (2 * R)) / sg G L < M := hB
  rw [Real.dist_eq, sub_zero, c, ← sub_div, abs_div, abs_of_pos s]
  calc _ ≤ ε / (2 * M) * nu G L (ct (2 * R)) (ct (2 * R)) / sg G L := div_le_div_of_nonneg_right (e3.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) s.le
    _ = ε / (2 * M) * (nu G L (ct (2 * R)) (ct (2 * R)) / sg G L) := by ring
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hB.le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end seq

/-! ### The limit of the cutoffs -/

lemma W33_int : Integrable (fun z : PP => W z.1 ^ 3 * W z.2 ^ 3) kmu := by
  have h := green_pos
  have e := chart_cov 1 1
  simp only [_root_.one_apply, one_mul, mul_one] at e
  rw [e] at h
  by_contra k
  rw [integral_undef k] at h
  exact lt_irrefl _ h

/-- `∬ W³ h W³ h/(4π²|x - y|²)`. -/
noncomputable def KK (h : (Fin 4 → ℝ) → ℝ) : ℝ := (∫ z : PP, (W z.1 ^ 3 * h z.1) * (W z.2 ^ 3 * h z.2) ∂kmu) / (kmu (Flat.bx 1)).toReal

lemma free_cut {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) {H : ℝ} (hh : ∀ y, |h y| ≤ H) : Tendsto (fun R => free (tst R hc) (tst R hc)) atTop (𝓝 (KK h)) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine Tendsto.div_const ?_ _
  refine tendsto_integral_of_dominated_convergence (fun z => H * H * (W z.1 ^ 3 * W z.2 ^ 3)) (fun R => ?_) (W33_int.const_mul _) (fun R => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · exact (((tst R hc).continuous.comp continuous_fst).mul ((tst R hc).continuous.comp continuous_snd)).aestronglyMeasurable
  · have b : ∀ y, |tst R hc y| ≤ H * W y ^ 3 := fun y => by
      have := W_pos y
      rw [tst_ap, abs_mul, abs_of_nonneg (cut_nonneg _ _), abs_mul, abs_of_pos (pow_pos this 3)]
      refine (mul_le_of_le_one_left (by positivity) (cut_le _ _)).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hh y) (by positivity)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul (b _) (b _) (abs_nonneg _) (by have := W_pos z.1; positivity)).trans (le_of_eq (by ring))
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
    filter_upwards [eventually_ge_atTop N] with R hR
    have : (N : ℝ) ≤ R := by exact_mod_cast hR
    rw [tst_ap, tst_ap, cut_one ((le_max_left _ _).trans (hN.trans this)), cut_one ((le_max_right _ _).trans (hN.trans this)), one_mul, one_mul]

/-- Limits with a uniformly small error. -/
lemma tri {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {z d : ℕ → ℝ} {Z : ℝ} (h1 : ∀ R, ∀ᶠ n in atTop, |x n - y R n| ≤ d R) (h2 : ∀ R, Tendsto (y R) atTop (𝓝 (z R))) (h3 : Tendsto z atTop (𝓝 Z))
    (h4 : Tendsto d atTop (𝓝 0)) : Tendsto x atTop (𝓝 Z) := by
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨R, a, b⟩ := ((Metric.tendsto_nhds.1 h3 (ε / 3) (by positivity)).and (h4.eventually_lt_const (by positivity : 0 < ε / 3))).exists
  filter_upwards [h1 R, Metric.tendsto_nhds.1 (h2 R) (ε / 3) (by positivity)] with n c e
  rw [Real.dist_eq] at a e ⊢
  calc |x n - Z| = |(x n - y R n) + (y R n - z R) + (z R - Z)| := by congr 1; ring
    _ ≤ |x n - y R n| + |y R n - z R| + |z R - Z| := abs_add_three _ _ _
    _ < ε := by linarith

section final
variable {G : Z4 → ℝ} (T : Two G) (C3 : Mono4 G) {B : ℝ} (GB : ∀ v, G v ≤ B) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n)
  (H : ∀ f g : Test, Tendsto (fun n => cov G ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g)))
include T C3 GB ha a0 H

lemma qa_lim {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (hh : ∀ y, |h y| ≤ M) :
    Tendsto (fun n => qa G (a n) (fun x => h (pa (a n) x)) / sg G ⌊1 / a n⌋₊) atTop (𝓝 (KK h)) := by
  have s0 : ∀ L, 0 < sg G L := fun L => sg_pos T
  have G0 := fun v => (T.pos v).le
  have cp := cSl_pos
  have e1 : ∀ᶠ n in atTop, a n ≤ 1 := ha.eventually_le_const one_pos
  set d : ℕ → ℝ := fun R => 40000 * (500000000000000 * cSl) * (2 / (1 + (R : ℝ) ^ 2)) with hd
  have dt : Tendsto d atTop (𝓝 0) := by
    have a1 : Tendsto (fun R : ℕ => 1 + (R : ℝ) ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have := (a1.const_div_atTop 2).const_mul (40000 * (500000000000000 * cSl))
    rwa [mul_zero] at this
  have dn : ∀ R, 0 ≤ d R := fun R => by positivity
  have D : ∀ {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (_ : ∀ y, |h y| ≤ M) (R n : ℕ), a n ≤ 1 →
      |qa G (a n) (fun x => h (pa (a n) x)) / sg G ⌊1 / a n⌋₊ - na G (a n) (tst R hc) / sg G ⌊1 / a n⌋₊| ≤ 2 * M ^ 2 * d R * (qa G (a n) 1 / sg G ⌊1 / a n⌋₊) := fun hc M hh R n h1 => by
    have := cut_diff (J := 1) one_pos (a0 n) h1 T.pos GB (S_neg T) cp.le C3 T.slide hc hh R
    rw [← sub_div, abs_div, abs_of_pos (s0 _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this (s0 _).le
  -- the total variance is bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ n in atTop, qa G (a n) 1 / sg G ⌊1 / a n⌋₊ ≤ K := by
    obtain ⟨R, hR⟩ := (dt.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).exists
    have c1 : Continuous fun _ : Fin 4 → ℝ => (1 : ℝ) := continuous_const
    refine ⟨2 * (free (tst R c1) (tst R c1) + 1), ?_⟩
    filter_upwards [e1, (na_lim T ha a0 H (tst R c1)).eventually_lt_const (lt_add_one _)] with n h1 h2
    have k := D c1 (M := 1) (fun y => by simp) R n h1
    have q0 : 0 ≤ qa G (a n) 1 / sg G ⌊1 / a n⌋₊ := div_nonneg (tsum_nonneg fun q => by simpa using ph_nonneg G0 q) (s0 _).le
    change |qa G (a n) 1 / sg G ⌊1 / a n⌋₊ - _| ≤ _ at k
    have k2 := (abs_le.1 k).2
    nlinarith
  refine tri (y := fun R n => na G (a n) (tst R hc) / sg G ⌊1 / a n⌋₊) (d := fun R => 2 * M ^ 2 * d R * K) (fun R => ?_) (fun R => na_lim T ha a0 H (tst R hc)) (free_cut hc hh) ?_
  · filter_upwards [e1, hK] with n h1 h2
    exact (D hc hh R n h1).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (dn R)))
  · have := (dt.const_mul (2 * M ^ 2)).mul_const K
    rwa [mul_zero, zero_mul] at this

omit T C3 GB ha a0 H in
lemma KK_sph (f : C(S4, ℝ)) : KK (fun y => f (sp y)) / KK 1 = sphCov f f := by
  have b := bx_pos
  unfold KK sphCov
  have e := chart_cov 1 1
  simp only [_root_.one_apply, one_mul] at e
  rw [div_div_div_cancel_right₀ b.ne', chart_cov, e]
  rfl

/-- **The covariance of the averages on the sphere.** -/
theorem sph_lim (f : C(S4, ℝ)) : Tendsto (fun n => qa G (a n) (fun x => f (sp (pa (a n) x))) / qa G (a n) 1) atTop (𝓝 (sphCov f f)) := by
  have s0 : ∀ L, 0 < sg G L := fun L => sg_pos T
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have A := qa_lim T C3 GB ha a0 H (h := fun y => f (sp y)) (f.continuous.comp sp_cont) (M := M) fun y => hM _ (Set.mem_univ _)
  have O := qa_lim T C3 GB ha a0 H (h := 1) continuous_const (M := 1) fun y => by simp
  have p : KK 1 ≠ 0 := by
    have b := bx_pos
    have g := green_pos
    have e := chart_cov 1 1
    simp only [_root_.one_apply, one_mul] at e
    rw [e] at g
    exact (div_pos g b).ne'
  rw [← KK_sph]
  refine (A.div O p).congr fun n => ?_
  rw [Pi.div_apply]
  exact div_div_div_cancel_right₀ (s0 _).ne' _ _

/-- The covariance is nonnegative. -/
lemma sph_nonneg (f : C(S4, ℝ)) : 0 ≤ sphCov f f := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have nn : ∀ {h : (Fin 4 → ℝ) → ℝ} (_ : Continuous h) {M : ℝ} (_ : ∀ y, |h y| ≤ M), 0 ≤ KK h := fun hc _ hh =>
    ge_of_tendsto' (free_cut hc hh) fun R => ge_of_tendsto (H _ _) ((fl_ev ha a0).mono fun n h => cov_nonneg T _ h)
  rw [← KK_sph]
  exact div_nonneg (nn (h := fun y => f (sp y)) (f.continuous.comp sp_cont) (M := M) fun y => hM _ (Set.mem_univ _)) (nn (h := 1) continuous_const (M := 1) fun y => by simp)

end final

end DSTriviality.S4
