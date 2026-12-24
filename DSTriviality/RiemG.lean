module

public import DSTriviality.LightLim
public import DSTriviality.BridgeUnif

/-!
# Riemann sums of functions with a power decay

`riemG`: for a continuous `g` with `|g x| ≤ C (1 + ‖x‖)^(-r)`, `r > 4`, the sums `a⁴ ∑ g(a k)` converge to `∫ g` as `a → 0`.
`ball_riem`, `sum_up`: hence the sums over large finite sets are close to the integral, uniformly.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open DSTriviality DSTriviality.Current DSTriviality.Weak4

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

lemma pt_norm {a : ℝ} (a0 : 0 ≤ a) (k : Z4) : ‖pt a k‖ = a * nrm k := by
  rw [nrm_norm]
  have : pt a k = a • (fun i => (k i : ℝ)) := by ext i; simp [pt]
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
  refine congrArg (a * ·) ?_
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · have := norm_le_pi_norm k i; rwa [Int.norm_eq_abs, ← Real.norm_eq_abs] at this
  · have := norm_le_pi_norm (fun i => (k i : ℝ)) i; rwa [Int.norm_eq_abs, ← Real.norm_eq_abs]

section
variable {g : E4 → ℝ} (gc : Continuous g) {C r : ℝ} (hr : 4 < r) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (-r))
include gc hr hg

lemma riem_dom {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x : E4) : |g (pt a (fl a x))| ≤ C * 2 ^ r * (1 + ‖x‖) ^ (-r) := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hg 0); simpa using this
  have nr := fl_near a0 x
  set y := pt a (fl a x)
  have h1 : (1 + ‖x‖) / 2 ≤ 1 + ‖y‖ := by
    have := norm_sub_norm_le x y
    rw [norm_sub_rev] at nr
    linarith [norm_nonneg y]
  refine (hg y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have p : 0 < 1 + ‖x‖ := by positivity
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow p.le two_pos.le, Real.rpow_neg two_pos.le r, div_inv_eq_mul]; ring

lemma riem_D : Integrable fun x : E4 => C * 2 ^ r * (1 + ‖x‖) ^ (-r) := (integrable_one_add_norm (E := E4) (μ := volume) (r := r) (by simpa using hr)).const_mul _

lemma g_int : Integrable g := ((integrable_one_add_norm (E := E4) (μ := volume) (r := r) (by simpa using hr)).const_mul C).mono' gc.aestronglyMeasurable (ae_of_all _ hg)

lemma riem_sum {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : Summable fun k : Z4 => g (pt a k) := by
  have h : Integrable fun x : E4 => |g (pt a (fl a x))| := by
    have ms : Measurable fun x : E4 => |g (pt a (fl a x))| := (measurable_of_countable fun k : Z4 => |g (pt a k)|).comp (fl_meas a)
    refine (riem_D gc hr hg).mono' ms.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact riem_dom gc hr hg a0 a1 x
  refine Summable.of_norm ?_
  simp only [Real.norm_eq_abs]
  refine summable_of_sum_le (c := (a ^ 4)⁻¹ * ∫ x, |g (pt a (fl a x))|) (fun _ => abs_nonneg _) fun s => ?_
  classical
  have i2 : Integrable fun x : E4 => (fun k : Z4 => if k ∈ s then |g (pt a k)| else 0) (fl a x) := by
    refine h.mono' ((measurable_of_countable fun k : Z4 => if k ∈ s then |g (pt a k)| else 0).comp (fl_meas a)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only
    split_ifs
    · rw [Real.norm_eq_abs, abs_abs]
    · simp
  have e := int_fib (F := fun k : Z4 => if k ∈ s then |g (pt a k)| else 0) (fl_meas a) (pow_pos a0 4).le (fl_vol a0) i2
  rw [tsum_eq_sum (s := s) fun k hk => by rw [ite_eq_right hk], Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]] at e
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos a0 4), mul_comm, ← e]
  refine integral_mono i2 h fun x => ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- **Riemann sums.** -/
theorem riemG : Tendsto (fun a : ℝ => a ^ 4 * ∑' k : Z4, g (pt a k)) (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨u1, u2⟩ := tendsto_nhdsWithin_iff.1 hu
  set v : ℕ → ℝ := fun n => if 0 < u n then u n else 1 / (n + 1) with hv
  have v0 : ∀ n, 0 < v n := fun n => by simp only [hv]; split_ifs with h; exacts [h, by positivity]
  have ev : v =ᶠ[atTop] u := u2.mono fun n hn => ite_eq_left hn
  have vl : Tendsto v atTop (𝓝 0) := u1.congr' ev.symm
  have R := riem1 v0 (F := fun n k => g (pt (v n) k)) (g := g) (riem_D gc hr hg)
    ((vl.eventually_le_const one_pos).mono fun n hn x => riem_dom gc hr hg (v0 n) hn x) (ae_of_all _ fun x => (gc.tendsto x).comp (fl_lim v0 vl x))
  exact R.congr' (ev.mono fun n hn => by simp only [hn, Function.comp_apply])

end

/-- The sums over finite sets are bounded by the integral. -/
lemma sum_up {g : E4 → ℝ} (gc : Continuous g) {C r : ℝ} (hr : 4 < r) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (-r)) (g0 : ∀ x, 0 ≤ g x) {η : ℝ} (η0 : 0 < η) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, a ^ 4 * ∑ k ∈ s, g (pt a k) ≤ (∫ x, g x) + η := by
  have h := (riemG gc hr hg).eventually_lt_const (lt_add_of_pos_right _ η0)
  obtain ⟨u, u0, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have u0 : 0 < u := u0
  refine ⟨min u 1, lt_min u0 one_pos, min_le_right _ _, fun a a0 a1 s => ?_⟩
  refine le_trans ?_ (hu ⟨a0, a1.trans (min_le_left _ _)⟩ : a ^ 4 * ∑' k : Z4, g (pt a k) < _).le
  exact mul_le_mul_of_nonneg_left ((riem_sum gc hr hg a0 (a1.trans (min_le_right _ _))).sum_le_tsum _ fun _ _ => g0 _) (by positivity)

/-- The sums over sets that contain a large ball are almost the integral. -/
lemma ball_riem {g : E4 → ℝ} (gc : Continuous g) {C r : ℝ} (hr : 4 < r) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (-r)) (g0 : ∀ x, 0 ≤ g x) {η : ℝ} (η0 : 0 < η) :
    ∃ a₀ K : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < K ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, (∀ k : Z4, a * nrm k ≤ K → k ∈ s) → (∫ x, g x) - η ≤ a ^ 4 * ∑ k ∈ s, g (pt a k) := by
  classical
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hg 0); simpa using this
  set r' := (4 + r) / 2 with hr'
  set d := r - r' with hd
  have d0 : 0 < d := by rw [hd, hr']; linarith
  set k0 : E4 → ℝ := fun x => (1 + ‖x‖) ^ (-r') with hk0
  have kc : Continuous k0 := (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (show (0:ℝ) < 1 + ‖x‖ by positivity).ne'
  have kb : ∀ x, |k0 x| ≤ 1 * (1 + ‖x‖) ^ (-r') := fun x => by rw [one_mul, abs_of_nonneg (by simp only [hk0]; positivity)]
  obtain ⟨a1, a10, a11, h1⟩ := sum_up kc (by rw [hr']; linarith : 4 < r') kb (fun x => by simp only [hk0]; positivity) one_pos
  set I := (∫ x, k0 x) + 1 with hI
  have I0 : 0 < I := add_pos_of_nonneg_of_pos (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _) one_pos
  obtain ⟨K, K0, hK⟩ : ∃ K : ℝ, 0 < K ∧ C * (1 + K) ^ (-d) * I ≤ η / 2 := by
    have t : Tendsto (fun K : ℝ => C * (1 + K) ^ (-d) * I) atTop (𝓝 (C * 0 * I)) :=
      (((tendsto_rpow_neg_atTop d0).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul C).mul_const I
    rw [mul_zero, zero_mul] at t
    obtain ⟨K, h1, h2⟩ := ((t.eventually_le_const (half_pos η0)).and (eventually_gt_atTop 0)).exists
    exact ⟨K, h2, h1⟩
  have h := (riemG gc hr hg).eventually_const_lt (sub_lt_self _ (half_pos η0))
  obtain ⟨u, u0, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have u0 : 0 < u := u0
  refine ⟨min u a1, K, lt_min u0 a10, (min_le_right _ _).trans a11, K0, fun a a0 ha s hs => ?_⟩
  have S := riem_sum gc hr hg a0 ((ha.trans (min_le_right _ _)).trans a11)
  have m : (∫ x, g x) - η / 2 < a ^ 4 * ∑' k : Z4, g (pt a k) := hu ⟨a0, ha.trans (min_le_left _ _)⟩
  have tail : ∀ t : Finset Z4, a ^ 4 * ∑ k ∈ t, g (pt a k) ≤ a ^ 4 * ∑ k ∈ s, g (pt a k) + η / 2 := fun t => by
    have e : ∑ k ∈ t, g (pt a k) ≤ ∑ k ∈ s, g (pt a k) + ∑ k ∈ t \ s, g (pt a k) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by simp [hk]) fun _ _ _ => g0 _
    have f : ∑ k ∈ t \ s, g (pt a k) ≤ C * (1 + K) ^ (-d) * ∑ k ∈ t \ s, k0 (pt a k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have kK : K < ‖pt a k‖ := by
        rw [pt_norm a0.le]; by_contra n
        exact (Finset.mem_sdiff.1 hk).2 (hs k (not_lt.1 n))
      refine ((le_abs_self _).trans (hg _)).trans ?_
      have p : 0 < 1 + ‖pt a k‖ := by positivity
      rw [show -r = -d + -r' by rw [hd]; ring, Real.rpow_add p, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) C0) (Real.rpow_nonneg p.le _)
    have q := h1 a a0 (ha.trans (min_le_right _ _)) (t \ s)
    have c0 : 0 ≤ C * (1 + K) ^ (-d) := by positivity
    calc _ ≤ a ^ 4 * (∑ k ∈ s, g (pt a k) + C * (1 + K) ^ (-d) * ∑ k ∈ t \ s, k0 (pt a k)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = a ^ 4 * ∑ k ∈ s, g (pt a k) + C * (1 + K) ^ (-d) * (a ^ 4 * ∑ k ∈ t \ s, k0 (pt a k)) := by ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left q c0; linarith
  have := le_of_tendsto (S.hasSum.mul_left (a ^ 4)) (Eventually.of_forall fun t => by rw [← Finset.mul_sum]; exact tail t)
  linarith

open DSTriviality.S4 in
/-- The decay of the powers of the conformal factor. -/
lemma W_dec' (n : ℕ) (x : E4) : |W x ^ n| ≤ 4 ^ n * (1 + ‖x‖) ^ (-((2 * n : ℕ) : ℝ)) := by
  rw [abs_of_pos (pow_pos (W_pos x) n)]
  refine (pow_le_pow_left₀ (W_pos x).le (W_dec x) n).trans (le_of_eq ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, ← pow_mul]; rfl

end FlatTriviality
