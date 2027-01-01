import RealTime.AdsTWhite
import DSTriviality.RiemG

/-!
# The normalised field on `ℤ⁴` below the critical coupling

`cov_noise`: if the two-point functions are bounded by one summable function, the covariance of the normalised field converges to `(1/16) ∫ F G`: white noise, where `16` is the volume of the cube `|y_i| ≤ 1`.
-/

open MeasureTheory Filter Topology Finset
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

/-- Riemann sums. -/
lemma riem_cube {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) {R : ℕ} (hR : ∀ y, h y ≠ 0 → ∀ i, |y i| ≤ R) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (∑ x ∈ zb (R * L n), h (Flat.pt (L n) x)) / (L n : ℝ) ^ 4) atTop (𝓝 (∫ y, h y)) := by
  have c : ∃ C, ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
    have gc : Continuous fun x => |h x| * (1 + ‖x‖) ^ (5 : ℝ) := hc.abs.mul ((continuous_const.add continuous_norm).rpow_const fun x => Or.inr (by norm_num))
    have gs : HasCompactSupport fun x => |h x| * (1 + ‖x‖) ^ (5 : ℝ) := hs.abs.mul_right
    obtain ⟨C, hC⟩ := gs.exists_bound_of_continuous gc
    refine ⟨C, fun x => ?_⟩
    have p : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg p.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos p _)]
    exact (le_abs_self _).trans (hC x)
  obtain ⟨C, hC⟩ := c
  have r := riemG hc (by norm_num) hC
  have l : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)), ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have l0 : (0 : ℝ) < L n := by exact_mod_cast hn
    exact one_div_pos.2 l0
  refine (r.comp l).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have l0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have e : ∀ k : Z4, FlatTriviality.pt (1 / (L n : ℝ)) k = Flat.pt (L n) k := fun k => by
    ext i; unfold FlatTriviality.pt Flat.pt; rw [one_div_mul_eq_div]
  simp only [Function.comp_apply, e]
  rw [tsum_eq_sum (s := zb (R * L n)) fun x hx => ?_, one_div, inv_pow, inv_mul_eq_div]
  by_contra k
  refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
  have := hR _ k i
  unfold Flat.pt at this
  rw [abs_div, Nat.abs_cast, div_le_iff₀ l0] at this
  have b : ((x i).natAbs : ℝ) ≤ R * L n := by rw [Nat.cast_natAbs, Int.cast_abs]; exact this
  exact_mod_cast b

section gen
variable {S S' : Z4 → ℝ} (S0 : ∀ v, 0 ≤ S v) (le : ∀ v, S v ≤ S' v) (sm : Summable S')
include S0 le sm

/-- The sum of `G(y/L) S(x - y)` is close to `G(x/L) ∑ S`. -/
lemma row_near {L R : ℕ} (hL : 0 < L) {G : Test} {N ε δ : ℝ} (hN : ∀ y, |G y| ≤ N) (hG : ∀ y, G y ≠ 0 → ∀ i, |y i| ≤ R) (near : ∀ y y', (∀ i, |y i - y' i| ≤ δ) → |G y' - G y| ≤ ε) (ε0 : 0 ≤ ε)
    {T : ℝ} (hT : ∀ s : Finset Z4, (∀ v ∈ s, δ * L < nrm v) → ∑ v ∈ s, S' v ≤ T) (x : Z4) :
    |∑ y ∈ zb (R * L), G (Flat.pt L y) * S (x - y) - G (Flat.pt L x) * ∑' v, S v| ≤ ε * (∑' v, S' v) + 2 * N * T := by
  classical
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  have S'0 : ∀ v, 0 ≤ S' v := fun v => (S0 v).trans (le v)
  have sS : Summable S := Summable.of_nonneg_of_le S0 le sm
  have e1 : ∑ y ∈ zb (R * L), G (Flat.pt L y) * S (x - y) = ∑' v, G (Flat.pt L (x - v)) * S v := by
    rw [← (Equiv.subLeft x).tsum_eq, tsum_eq_sum (s := zb (R * L)) fun y hy => ?_]
    · exact sum_congr rfl fun y _ => by simp
    · simp [pt_out (F := G) hG hL y hy]
  have bd : ∀ v, |G (Flat.pt L (x - v)) * S v - G (Flat.pt L x) * S v| ≤ ε * S' v + 2 * N * ({v | δ * L < nrm v}.indicator S' v) := fun v => by
    rw [← sub_mul, abs_mul, abs_of_nonneg (S0 v)]
    by_cases k : δ * L < nrm v
    · rw [Set.indicator_of_mem (show v ∈ {v | δ * L < nrm v} from k)]
      have a : |G (Flat.pt L (x - v)) - G (Flat.pt L x)| ≤ 2 * N := (abs_sub _ _).trans (by linarith [hN (Flat.pt L (x - v)), hN (Flat.pt L x)])
      have := mul_le_mul a (le v) (S0 v) (by positivity)
      have := mul_nonneg ε0 (S'0 v)
      linarith
    · rw [Set.indicator_of_notMem (show v ∉ {v | δ * L < nrm v} from k), mul_zero, add_zero]
      refine mul_le_mul (near _ _ fun i => ?_) (le v) (S0 v) ε0
      unfold Flat.pt
      rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ l0]
      refine le_trans ?_ (not_lt.1 k)
      have b : ((v i).natAbs : ℝ) ≤ nrm v := by exact_mod_cast le_nrm v i
      rw [Nat.cast_natAbs, Int.cast_abs] at b
      rw [Pi.sub_apply]; push_cast; rwa [sub_sub_cancel]
  have bd' : ∀ v, ‖G (Flat.pt L (x - v)) * S v - G (Flat.pt L x) * S v‖ ≤ ε * S' v + 2 * N * ({v | δ * L < nrm v}.indicator S' v) := fun v => by rw [Real.norm_eq_abs]; exact bd v
  have sI : Summable ({v | δ * L < nrm v}.indicator S') := sm.indicator _
  have sB : Summable fun v => ε * S' v + 2 * N * ({v | δ * L < nrm v}.indicator S' v) := (sm.mul_left _).add (sI.mul_left _)
  have s1 : Summable fun v => G (Flat.pt L (x - v)) * S v := Summable.of_norm_bounded (sS.mul_left N) fun v => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (S0 v)]; exact mul_le_mul_of_nonneg_right (hN _) (S0 v)
  rw [e1, ← tsum_mul_left, ← s1.tsum_sub (sS.mul_left _)]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd' sB)).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd' sB).tsum_le_tsum bd' sB).trans ?_
  rw [(sm.mul_left ε).tsum_add (sI.mul_left _), tsum_mul_left, tsum_mul_left]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sI.tsum_le_of_sum_le fun s => ?_
  rw [← sum_filter_add_sum_filter_not s fun v => δ * L < nrm v, sum_eq_zero (s := s.filter fun v => ¬ δ * L < nrm v) fun v hv => Set.indicator_of_notMem (show v ∉ {v | δ * L < nrm v} from (mem_filter.1 hv).2) _, add_zero]
  refine (sum_le_sum fun v hv => ?_).trans (hT _ fun v hv => (mem_filter.1 hv).2)
  rw [Set.indicator_of_mem (show v ∈ {v | δ * L < nrm v} from (mem_filter.1 hv).2)]

omit S0 le in
/-- The sums over far points are small. -/
lemma tail_small {η : ℝ} (η0 : 0 < η) : ∃ r : ℕ, ∀ s : Finset Z4, (∀ v ∈ s, r < nrm v) → ∑ v ∈ s, S' v ≤ η := by
  obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.1 sm η η0
  refine ⟨t.sup nrm, fun s hs => (le_abs_self _).trans (ht s (Finset.disjoint_left.2 fun v hv hv' => ?_)).le⟩
  exact absurd (Finset.le_sup (f := nrm) hv') (not_le.2 (hs v hv))

/-- The size of the block spin is close to the volume times the susceptibility. -/
lemma sg_near {η : ℝ} {r L : ℕ} (hr : ∀ s : Finset Z4, (∀ v ∈ s, r < nrm v) → ∑ v ∈ s, S' v ≤ η) (hL : r ≤ L) :
    (2 * (L - r : ℝ) + 1) ^ 4 * ((∑' v, S v) - η) ≤ sg S L ∧ sg S L ≤ (2 * (L : ℝ) + 1) ^ 4 * ∑' v, S v := by
  have sS : Summable S := Summable.of_nonneg_of_le S0 le sm
  constructor
  · have χ : (∑' v, S v) - η ≤ chiB S r := by
      rw [sub_le_iff_le_add]
      refine sS.tsum_le_of_sum_le fun s => ?_
      rw [← sum_filter_add_sum_filter_not s fun v => nrm v ≤ r]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 (mem_filter.1 hv).2) fun _ _ _ => S0 _) ?_
      exact (sum_le_sum fun v _ => le v).trans (hr _ fun v hv => not_le.1 (mem_filter.1 hv).2)
    have one : ∀ x ∈ zb (L - r), chiB S r ≤ ∑ y ∈ zb L, S (x - y) := fun x hx => by
      have e : chiB S r = ∑ y ∈ (zb r).image fun v => x - v, S (x - y) := by
        rw [sum_image fun u _ v _ k => sub_right_injective k]
        exact sum_congr rfl fun v _ => by rw [sub_sub_cancel]
      rw [e]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => mem_zb.2 ?_) fun _ _ _ => S0 _
      have a := mem_zb.1 hx
      have b := mem_zb.1 hv
      have := nrm_sub_le x v
      omega
    have s := card_nsmul_le_sum _ _ _ one
    rw [zb_card, nsmul_eq_mul] at s
    push_cast [Nat.cast_sub hL] at s
    have lr : (r : ℝ) ≤ L := by exact_mod_cast hL
    refine (mul_le_mul_of_nonneg_left χ (by positivity)).trans (s.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (zb_sub (by omega)) fun _ _ _ => sum_nonneg fun _ _ => S0 _
  · have row : ∀ x ∈ zb L, ∑ y ∈ zb L, S (x - y) ≤ ∑' v, S v := fun x hx => by
      have := row_le S0 hx fun _ => True
      simp only [ite_true] at this
      exact this.trans (sS.sum_le_tsum _ fun v _ => S0 v)
    have s := sum_le_card_nsmul _ _ _ row
    rw [zb_card, nsmul_eq_mul] at s
    exact_mod_cast s

end gen

lemma tend_zero {u : ℕ → ℝ} {K : ℝ} (h : ∀ η, 0 < η → ∀ᶠ n in atTop, |u n| ≤ K * η) : Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  filter_upwards [h (ε / (|K| + 1)) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero]
  refine hn.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self K]

lemma vol_lim {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (r : ℝ) : Tendsto (fun n => (2 * (L n - r : ℝ) + 1) ^ 4 / (L n : ℝ) ^ 4) atTop (𝓝 16) := by
  have a : Tendsto (fun n => (1 - 2 * r) / (L n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have b := (a.const_add 2).pow 4
  rw [add_zero] at b
  norm_num at b
  refine b.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have l0 : (0 : ℝ) < L n := by exact_mod_cast hn
  rw [← div_pow]; congr 1; field_simp; ring

/-- **Below the critical coupling the normalised field on `ℤ⁴` converges to white noise.** -/
theorem cov_noise {S : ℕ → Z4 → ℝ} {S' : Z4 → ℝ} (S0 : ∀ n v, 0 ≤ S n v) (le : ∀ n v, S n v ≤ S' v) (sm : Summable S') {s₀ : ℝ} (s0 : 0 < s₀) (hs : ∀ n, s₀ ≤ S n 0) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (F G : Test) :
    Tendsto (fun n => cov (S n) (L n) F G) atTop (𝓝 (1 / 16 * ∫ y, F y * G y)) := by
  have S'0 : ∀ v, 0 ≤ S' v := fun v => (S0 0 v).trans (le 0 v)
  have sS : ∀ n, Summable (S n) := fun n => Summable.of_nonneg_of_le (S0 n) (le n) sm
  obtain ⟨R₁, hR₁⟩ := Dom.supp_cube F.hasCompactSupport
  obtain ⟨R₂, hR₂⟩ := Dom.supp_cube G.hasCompactSupport
  set R := max (max R₁ R₂) 1
  have R1 : 1 ≤ R := le_max_right _ _
  have r1 : ∀ y, F y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
  have r2 : ∀ y, G y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₂ y hy i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M, M0, hM⟩ := bdd_abs F
  obtain ⟨N, N0, hN⟩ := bdd_abs G
  set X : ℕ → ℝ := fun n => ∑' v, S n v with hX
  set X' := ∑' v, S' v with hX'
  have X0 : ∀ n, 0 ≤ X n := fun n => tsum_nonneg (S0 n)
  have XX : ∀ n, X n ≤ X' := fun n => (sS n).tsum_le_tsum (le n) sm
  have X'0 : 0 ≤ X' := (X0 0).trans (XX 0)
  set I := ∫ y, F y * G y with hI
  set Q : ℕ → ℝ := fun n => (∑ x ∈ zb (R * L n), F (Flat.pt (L n) x) * G (Flat.pt (L n) x)) / (L n : ℝ) ^ 4 with hQ
  have Qi : Tendsto Q atTop (𝓝 I) := riem_cube (h := fun y => F y * G y) (F.1.continuous.mul G.1.continuous) F.hasCompactSupport.mul_right (fun y hy => r1 y (left_ne_zero_of_mul hy)) hL
  set A : ℕ → ℝ := fun n => (∑ x ∈ zb (R * L n), ∑ y ∈ zb (R * L n), F (Flat.pt (L n) x) * G (Flat.pt (L n) y) * S n (x - y)) / (L n : ℝ) ^ 4 with hA
  set a : ℕ → ℝ := fun n => sg (S n) (L n) / (L n : ℝ) ^ 4 with ha
  -- the numerator
  have A1 : Tendsto (fun n => A n - X n * Q n) atTop (𝓝 0) := by
    refine tend_zero (K := (3 * R) ^ 4 * (M * (X' + 2 * N))) fun η η0 => ?_
    have uc := G.1.continuous.uniformContinuous_of_tendsto_cocompact (G.hasCompactSupport.is_zero_at_infty)
    obtain ⟨δ, d0, hδ⟩ := Metric.uniformContinuous_iff.1 uc η η0
    have near : ∀ y y', (∀ i, |y i - y' i| ≤ δ / 2) → |G y' - G y| ≤ η := fun y y' k => by
      have d : dist y' y < δ := by
        refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) (half_lt_self d0)
        rw [dist_comm, Real.dist_eq]; exact k i
      exact (hδ d).le
    obtain ⟨r, hr⟩ := tail_small sm η0
    have big : ∀ᶠ n in atTop, (r : ℝ) ≤ δ / 2 * L n := ((tendsto_natCast_atTop_atTop.comp hL).const_mul_atTop (half_pos d0)).eventually_ge_atTop _
    filter_upwards [big, hL.eventually_gt_atTop 0] with n hn l0
    have lp : (0 : ℝ) < L n := by exact_mod_cast l0
    have RL : (1 : ℝ) ≤ R * L n := by exact_mod_cast Nat.mul_pos R1 l0
    have row := fun x => row_near (S0 n) (le n) sm l0 hN r2 near η0.le (T := η) (fun s h => hr s fun v hv => by have := h v hv; exact_mod_cast hn.trans_lt this) x
    have e : A n - X n * Q n = (∑ x ∈ zb (R * L n), F (Flat.pt (L n) x) * (∑ y ∈ zb (R * L n), G (Flat.pt (L n) y) * S n (x - y) - G (Flat.pt (L n) x) * X n)) / (L n : ℝ) ^ 4 := by
      simp only [hA, hQ]
      rw [mul_div_assoc', ← sub_div, mul_sum, ← sum_sub_distrib]; congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sub, mul_sum]; congr 1
      · exact sum_congr rfl fun y _ => by ring
      · ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L n : ℝ) ^ 4), div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M * (η * X' + 2 * N * η)) fun x _ => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (hM _) (row x) (abs_nonneg _) M0
    · rw [zb_card, nsmul_eq_mul]
      have e4 : (((2 * (R * L n) + 1) ^ 4 : ℕ) : ℝ) ≤ (3 * R) ^ 4 * L n ^ 4 := by
        push_cast
        exact (pow_le_pow_left₀ (by positivity) (show (2 * (R * L n) + 1 : ℝ) ≤ 3 * (R * L n) by linarith) 4).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right e4 (by positivity)).trans_eq (by ring)
  -- the normalisation
  have A2 : Tendsto (fun n => a n - 16 * X n) atTop (𝓝 0) := by
    refine tend_zero (K := X' + 17) fun η η0 => ?_
    obtain ⟨r, hr⟩ := tail_small sm η0
    have v1 := vol_lim hL 0
    have v2 := vol_lim hL r
    filter_upwards [hL.eventually_ge_atTop (r + 1), v1.eventually_le_const (show (16 : ℝ) < 16 + η by linarith), v2.eventually_const_le (show 16 - η < (16 : ℝ) by linarith), v2.eventually_le_const (show (16 : ℝ) < 17 by norm_num)] with n hn k1 k2 k3
    have lp : (0 : ℝ) < L n := by exact_mod_cast (by omega : 0 < L n)
    obtain ⟨b1, b2⟩ := sg_near (S0 n) (le n) sm hr (by omega : r ≤ L n)
    rw [sub_zero] at k1
    have l4 : (0 : ℝ) < (L n : ℝ) ^ 4 := by positivity
    have c1 : (2 * (L n - r : ℝ) + 1) ^ 4 / (L n : ℝ) ^ 4 * (X n - η) ≤ a n := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right b1 l4.le
    have c2 : a n ≤ (2 * (L n : ℝ) + 1) ^ 4 / (L n : ℝ) ^ 4 * X n := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right b2 l4.le
    have x0 := X0 n
    have x1 := XX n
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right k2 x0, mul_le_mul_of_nonneg_right k3 η0.le, mul_le_mul_of_nonneg_left x1 η0.le]
    · nlinarith [mul_le_mul_of_nonneg_right k1 x0, mul_le_mul_of_nonneg_left x1 η0.le]
  have A3 : Tendsto (fun n => X n * (Q n - I)) atTop (𝓝 0) := by
    have l : Tendsto (fun n => X' * |Q n - I|) atTop (𝓝 0) := by simpa using ((Qi.sub_const I).abs).const_mul X'
    refine squeeze_zero_norm (fun n => ?_) l
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (X0 n)]
    exact mul_le_mul_of_nonneg_right (XX n) (abs_nonneg _)
  have sum := ((A1.add A3).sub (A2.mul_const (I / 16))).abs.div_const s₀
  simp only [add_zero, zero_mul, sub_zero, abs_zero, zero_div] at sum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ sum
  filter_upwards [hL.eventually_gt_atTop 0] with n l0
  have lp : (0 : ℝ) < L n := by exact_mod_cast l0
  have an : s₀ ≤ a n := by
    rw [ha]; dsimp only
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left ((hs n).trans (single_le_sum (f := S n) (fun v _ => S0 n v) (mem_zb.2 (by rw [nrm_zero]; omega)))) (by positivity)).trans (sg_low (S0 n) (L n))
  have ap : 0 < a n := s0.trans_le an
  have e : cov (S n) (L n) F G = A n / a n := by
    rw [cov_sum (pt_out (F := F) r1 l0) (pt_out (F := G) r2 l0)]
    simp only [hA, ha]
    rw [div_div_div_cancel_right₀ (by positivity)]
  have e2 : cov (S n) (L n) F G - 1 / 16 * I = (A n - X n * Q n + X n * (Q n - I) - (a n - 16 * X n) * (I / 16)) / a n := by rw [e]; field_simp; ring
  rw [Real.norm_eq_abs, e2, abs_div, abs_of_pos ap]
  exact div_le_div_of_nonneg_left (abs_nonneg _) s0 an

end RealTime.AdsT
