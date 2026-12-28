import FixedCoupling.RgLsA17
import FixedCoupling.RgLsA15
/-!
Package S4b (first half), part 34: the moments of the bounds of one big block, from the moments of `‖A‖`, `‖v‖`, `S` (all in `L^Q`, `Q = 8000`).
-/
open Finset MeasureTheory
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g S : Ω → ℝ≥0∞}
lemma lsA_N_one {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞) : lsA_N μ p (fun _ => c) = c := by
  unfold lsA_N
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
lemma lsA_N_powQ {Q p : ℝ} (hp : 0 < p) (hf : Measurable f) (n : ℕ) (h : n * p ≤ Q) : lsA_N μ p (fun x => f x ^ n) ≤ lsA_N μ Q f ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lsA_N_one hp]
  · rw [lsA_N_pow hp n hn]
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact pow_le_pow_left₀ zero_le (lsA_N_pow_le (by positivity) h hf) n
lemma lsA_N_mulQ {p : ℝ} (hp : 0 < p) {a b : ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (h : lsA_N μ (2 * p) f ≤ a) (h' : lsA_N μ (2 * p) g ≤ b) : lsA_N μ p (fun x => f x * g x) ≤ a * b :=
  (lsA_N_mul hp hf hg).trans (mul_le_mul' h h')
lemma lsA_J_card : lsA_J.card ≤ 144 := by
  unfold lsA_J
  exact (card_filter_le _ _).trans (by simp)
/-- The sum over the monomials. -/
theorem lsA_NJ {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 162) (hf : Measurable f) (hg : Measurable g) {r s η : ℝ≥0∞} (hr : r ≠ ⊤) (hs : s ≠ ⊤) (h1 : η ≤ 1) (h : r * lsA_N μ 8000 f ≤ η) (h' : s * lsA_N μ 8000 g ≤ η) :
    lsA_N μ p (fun x => ∑ κ ∈ lsA_J, r ^ κ.1 * s ^ κ.2 * (f x ^ κ.1 * g x ^ κ.2)) ≤ 144 * η := by
  have p0 : 0 < p := by linarith
  refine (lsA_N_sum hp _ fun κ => ((hf.pow_const _).mul (hg.pow_const _)).const_mul _).trans ?_
  have key : ∀ κ ∈ lsA_J, lsA_N μ p (fun x => r ^ κ.1 * s ^ κ.2 * (f x ^ κ.1 * g x ^ κ.2)) ≤ η := fun κ hκ => by
    obtain ⟨k1, k2⟩ := lsA_mem_J.1 hκ
    have a1 : (κ.1 : ℝ) ≤ 11 := by exact_mod_cast (by omega : κ.1 ≤ 11)
    have a2 : (κ.2 : ℝ) ≤ 11 := by exact_mod_cast (by omega : κ.2 ≤ 11)
    rw [lsA_N_const_mul p0 (ENNReal.mul_ne_top (ENNReal.pow_ne_top hr) (ENNReal.pow_ne_top hs))]
    refine (mul_le_mul_right (lsA_N_mulQ p0 (hf.pow_const _) (hg.pow_const _) (lsA_N_powQ (Q := 8000) (by positivity) hf κ.1 (by nlinarith)) (lsA_N_powQ (Q := 8000) (by positivity) hg κ.2 (by nlinarith))) _).trans ?_
    calc _ = (r * lsA_N μ 8000 f) ^ κ.1 * (s * lsA_N μ 8000 g) ^ κ.2 := by rw [mul_pow, mul_pow]; ring
      _ ≤ η ^ κ.1 * η ^ κ.2 := mul_le_mul' (pow_le_pow_left₀ zero_le h _) (pow_le_pow_left₀ zero_le h' _)
      _ = η ^ (κ.1 + κ.2) := (pow_add _ _ _).symm
      _ ≤ η ^ 1 := pow_le_pow_of_le_one zero_le h1 k1
      _ = η := pow_one _
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast lsA_J_card

/-- The remainder of one block. -/
theorem lsA_Nδ {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 162) (hf : Measurable f) (hg : Measurable g) (hS : Measurable S) {e w S₀ : ℝ≥0∞} (e1 : e ≤ 1) (w1 : w ≤ 1)
    (h1 : lsA_N μ 8000 f ≤ e) (h2 : lsA_N μ 8000 g ≤ w) (h3 : lsA_N μ 8000 S ≤ S₀) :
    lsA_N μ p (fun x => f x ^ 12 * (15 + S x) + g x * (f x ^ 11 * (14 + S x)) + g x ^ 2 * S x + 144 * (g x ^ 2 * (1 + f x + g x) ^ 9)) ≤
      (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * S₀ + 144 * 3 ^ 9) := by
  have p0 : 0 < p := by linarith
  have hS15 : ∀ c : ℝ≥0∞, Measurable fun x => c + S x := fun c => measurable_const.add hS
  have mfg : Measurable fun x => 1 + f x + g x := (measurable_const.add hf).add hg
  have bS : ∀ (c : ℝ≥0∞) (p' : ℝ), 1 ≤ p' → p' ≤ 8000 → lsA_N μ p' (fun x => c + S x) ≤ c + S₀ := fun c p' hp1 hp2 => by
    refine (lsA_N_add hp1 measurable_const hS).trans (add_le_add (lsA_N_one (by linarith) c).le ((lsA_N_pow_le (by linarith) hp2 hS).trans h3))
  have pw : ∀ (n : ℕ) (p' : ℝ), 0 < p' → n * p' ≤ 8000 → lsA_N μ p' (fun x => f x ^ n) ≤ e ^ n := fun n p' h0 h => (lsA_N_powQ h0 hf n h).trans (pow_le_pow_left₀ zero_le h1 n)
  have gw : ∀ (n : ℕ) (p' : ℝ), 0 < p' → n * p' ≤ 8000 → lsA_N μ p' (fun x => g x ^ n) ≤ w ^ n := fun n p' h0 h => (lsA_N_powQ h0 hg n h).trans (pow_le_pow_left₀ zero_le h2 n)
  have t1 : lsA_N μ p (fun x => f x ^ 12 * (15 + S x)) ≤ e ^ 12 * (15 + S₀) :=
    lsA_N_mulQ p0 (hf.pow_const _) (hS15 _) (pw 12 _ (by positivity) (by norm_num; linarith)) (bS 15 _ (by linarith) (by linarith))
  have t2 : lsA_N μ p (fun x => g x * (f x ^ 11 * (14 + S x))) ≤ w * (e ^ 11 * (14 + S₀)) :=
    lsA_N_mulQ p0 hg ((hf.pow_const _).mul (hS15 _)) ((lsA_N_pow_le (by positivity) (by linarith) hg).trans h2)
      (lsA_N_mulQ (by positivity) (hf.pow_const _) (hS15 _) (pw 11 _ (by positivity) (by norm_num; linarith)) (bS 14 _ (by linarith) (by linarith)))
  have t3 : lsA_N μ p (fun x => g x ^ 2 * S x) ≤ w ^ 2 * S₀ :=
    lsA_N_mulQ p0 (hg.pow_const _) hS (gw 2 _ (by positivity) (by norm_num; linarith)) ((lsA_N_pow_le (by positivity) (by linarith) hS).trans h3)
  have t4 : lsA_N μ p (fun x => 144 * (g x ^ 2 * (1 + f x + g x) ^ 9)) ≤ 144 * (w ^ 2 * 3 ^ 9) := by
    rw [lsA_N_const_mul p0 (by norm_num)]
    refine mul_le_mul_right (lsA_N_mulQ p0 (hg.pow_const _) (mfg.pow_const _) (gw 2 _ (by positivity) (by norm_num; linarith)) ?_) _
    refine (lsA_N_powQ (Q := 8000) (by positivity) mfg 9 (by norm_num; linarith)).trans (pow_le_pow_left₀ zero_le ?_ _)
    refine (lsA_N_add (by norm_num) (measurable_const.add hf) hg).trans ?_
    refine (add_le_add_left (lsA_N_add (by norm_num) measurable_const hf) _).trans ?_
    calc _ ≤ (1:ℝ≥0∞) + 1 + 1 := add_le_add (add_le_add (lsA_N_one (by norm_num) 1).le (h1.trans e1)) (h2.trans w1)
      _ = 3 := by norm_num
  refine (lsA_N_add hp ((((hf.pow_const _).mul (hS15 _)).add (hg.mul ((hf.pow_const _).mul (hS15 _)))).add ((hg.pow_const _).mul hS)) (((hg.pow_const _).mul (mfg.pow_const _)).const_mul _)).trans ?_
  refine (add_le_add_left (lsA_N_add hp (((hf.pow_const _).mul (hS15 _)).add (hg.mul ((hf.pow_const _).mul (hS15 _)))) ((hg.pow_const _).mul hS)) _).trans ?_
  refine (add_le_add_left (add_le_add_left (lsA_N_add hp ((hf.pow_const _).mul (hS15 _)) (hg.mul ((hf.pow_const _).mul (hS15 _)))) _) _).trans ?_
  refine (add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans ?_
  have b1 : e ^ 12 * (15 + S₀) ≤ e ^ 12 * (15 + 2 * S₀ + 144 * 3 ^ 9) := mul_le_mul_right ((add_le_add_right (by rw [two_mul]; exact le_self_add) _).trans le_self_add) _
  have b2 : w * (e ^ 11 * (14 + S₀)) ≤ w * e ^ 11 * (15 + 2 * S₀ + 144 * 3 ^ 9) := by
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right ((add_le_add (by norm_num) (by rw [two_mul]; exact le_self_add)).trans le_self_add) _) _
  have b3 : w ^ 2 * S₀ + 144 * (w ^ 2 * 3 ^ 9) ≤ w ^ 2 * (15 + 2 * S₀ + 144 * 3 ^ 9) := by
    have : w ^ 2 * S₀ + 144 * (w ^ 2 * 3 ^ 9) = w ^ 2 * (S₀ + 144 * 3 ^ 9) := by ring
    rw [this]
    refine mul_le_mul_right (add_le_add_left ?_ _) _
    rw [two_mul]; exact le_add_left le_self_add
  calc _ = e ^ 12 * (15 + S₀) + w * (e ^ 11 * (14 + S₀)) + (w ^ 2 * S₀ + 144 * (w ^ 2 * 3 ^ 9)) := by ring
    _ ≤ _ := add_le_add (add_le_add b1 b2) b3
    _ = _ := by ring
end Rg
