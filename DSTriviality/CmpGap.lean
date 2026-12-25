module

public import DSTriviality.CmpZ
public import DSTriviality.FlatGen
public import DSTriviality.MomFlat

/-!
# The comparison with a solution of the Poisson equation for `(l/J_c²) log^{3/2}(1/a) → 0`

`flat_cmp3`, `flat_gen3`: the statements of `flat_cmp` and `flat_gen` with `(l/J_c²)² log³` in place of `(l/J_c²) log²`.

* `row_cmp`: by `flat_pt3` the two-point functions of two models of this kind have nearly the same sums against sources below `2a²W(a·)³`.
* `flat_full`: so the sum in infinite volume follows from the one for a model with a much smaller coupling, for which `flat_gen` applies.
* `cmpZ` gives the sums in finite regions up to one constant `ζ`, and `flat_full` shows that `ζ` is close to one.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The sum over `F` in infinite volume is bounded by any bound for all large cubes. -/
lemma full_le {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l) {s : Z4 → ℝ} (s0 : ∀ v, 0 ≤ s v) (x : Z4) {B : ℝ} (h : ∀ᶠ M in atTop, Ug l mu J (zb M) s x ≤ B) (F : Finset Z4) :
    ∑ v ∈ F, g0 l mu J (x - v) * s v ≤ B := by
  refine le_of_tendsto (tendsto_finsetSum F fun v _ => (gg_lim (mu := mu) (J := J) hl x v).mul_const (s v)) ?_
  filter_upwards [h, eventually_ge_atTop (F.sup nrm)] with M h1 h2
  refine le_trans ?_ h1
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((Finset.le_sup (f := nrm) hv).trans h2)) fun v _ _ => mul_nonneg (gg_nn hl _ _ _) (s0 v)

/-- The sum in a finite region is at most the one in infinite volume. -/
lemma Ug_full {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l) {s : Z4 → ℝ} (s0 : ∀ v, 0 ≤ s v) (x : Z4) (V : Finset Z4) : Ug l mu J V s x ≤ ∑ v ∈ V, g0 l mu J (x - v) * s v :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (gg_le hl V x v) (s0 v)

/-- The sum over the sites close to `x`. -/
lemma near_sum {l mu C : ℝ} {J : ℝ≥0} (hl : 0 < l) (I : IR l mu J C) {m : ℕ} (m1 : 1 ≤ m) (x : Z4) (F : Finset Z4) : ∑ v ∈ F, (if nrm (x - v) ≤ m then g0 l mu J (x - v) else 0) ≤ C * (m : ℝ) ^ 2 := by
  classical
  refine le_trans ?_ (I.sum m m1)
  rw [← Finset.sum_filter, ← Finset.sum_image (f := g0 l mu J) (g := fun v => x - v) fun a _ b _ h => sub_right_injective h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => g0_nn hl _
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact mem_zb.2 (Finset.mem_filter.1 hv).2

/-- The logarithm at a multiple of the distance. -/
lemma log_mul_le {T a : ℝ} (T0 : 0 ≤ T) (a0 : 0 < a) : 1 + Real.log (1 + T / a) ≤ (1 + Real.log (1 + T)) * (1 + Real.log (1 + 1 / a)) := by
  have h1 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h3 : Real.log (1 + T / a) ≤ Real.log ((1 + T) * (1 + 1 / a)) := Real.log_le_log (by positivity) (by
    have : (1 + T) * (1 + 1 / a) = 1 + T / a + (T + 1 / a) := by ring
    rw [this]; have : 0 ≤ T + 1 / a := by positivity
    linarith)
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  nlinarith [mul_nonneg h1 h2]

/-- **Two models with small couplings have nearly the same rows.** -/
theorem row_cmp {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {η : ℝ} (η0 : 0 < η) : ∃ κ0 a₀ : ℝ, 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu l' mu' a : ℝ}, 0 < l → 0 < l' → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ0 → (l' / (Jc (nphi l' mu') : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ0 →
      ∀ {s : Z4 → ℝ}, (∀ v, 0 ≤ s v) → (∀ v, s v ≤ hW a v) → ∀ (F : Finset Z4) (x : Z4),
        |∑ v ∈ F, g0 l mu (Jc (nphi l mu)) (x - v) * s v - ∑ v ∈ F, g0 l' mu' (Jc (nphi l' mu')) (x - v) * s v| ≤ η := by
  have C1 := (I one_pos 0).one
  obtain ⟨A, a1, A1, a10, a11, hA⟩ := Ug_hW I
  obtain ⟨a2, a20, a21, hP⟩ := hW_sum one_pos
  set P := 8 * Real.pi ^ 2 + 1 with hPd
  have P0 : 0 < P := by positivity
  set e := min (1 / 2) (η / (12 * A)) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 / 2 := min_le_left _ _
  have e2 : 4 * e * A ≤ η / 3 := by
    have : e ≤ η / (12 * A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨r₀, κ1, r00, κ10, hpt⟩ := Mom.flat_pt3 I e0
  set m := ⌈r₀⌉₊ with hm
  have m1 : 1 ≤ m := Nat.one_le_ceil_iff.2 r00
  have ml : r₀ ≤ m := Nat.le_ceil _
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  set T := 1 + 6 * C * P / η with hT
  have T1 : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have eT : 2 * C * P / T ^ 2 ≤ η / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h : 6 * C * P / η ≤ T := by rw [hT]; linarith
    rw [div_le_iff₀ η0] at h
    nlinarith [mul_nonneg η0.le (by linarith : 0 ≤ T - 1)]
  have LT : 1 ≤ 1 + Real.log (1 + T) := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  refine ⟨κ1 / (1 + Real.log (1 + T)) ^ 3, min (min a1 a2) (η / (96 * C * (m : ℝ) ^ 2)), by positivity, by positivity, ((min_le_left _ _).trans (min_le_left _ _)).trans a11, ?_⟩
  intro l mu l' mu' a hl hl' a0 ha hκ hκ' s s0 sW F x
  have ha1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha3 := ha.trans (min_le_right _ _)
  have a1' : a ≤ 1 := ha1.trans a11
  have up : ∀ {q : ℝ}, 0 ≤ q → q ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ1 / (1 + Real.log (1 + T)) ^ 3 → q ^ 2 * (1 + Real.log (1 + T / a)) ^ 3 ≤ κ1 := fun {q} q0 h => by
    rw [le_div_iff₀ (by positivity)] at h
    refine le_trans ?_ h
    have l0 : 0 ≤ Real.log (1 + T / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    calc _ ≤ q ^ 2 * ((1 + Real.log (1 + T)) * (1 + Real.log (1 + 1 / a))) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (log_mul_le (by linarith) a0) 3) (sq_nonneg q)
      _ = _ := by ring
  have p1 := hpt hl (up (div_nonneg hl.le (sq_nonneg _)) hκ)
  have p2 := hpt hl' (up (div_nonneg hl'.le (sq_nonneg _)) hκ')
  set g := g0 l mu (Jc (nphi l mu)) with hg
  set g' := g0 l' mu' (Jc (nphi l' mu')) with hg'
  have gn : ∀ v, 0 ≤ g v := fun v => g0_nn hl v
  have gn' : ∀ v, 0 ≤ g' v := fun v => g0_nn hl' v
  have s16 : ∀ v, s v ≤ 16 * a ^ 2 := fun v => (sW v).trans (by
    unfold hW
    have := pow_le_pow_left₀ (W_pos (pt a v)).le (W_two (pt a v)) 3
    nlinarith [sq_nonneg a])
  -- the bound for each site
  have pw : ∀ v, |g (x - v) - g' (x - v)| * s v ≤ 16 * a ^ 2 * ((if nrm (x - v) ≤ m then g (x - v) else 0) + if nrm (x - v) ≤ m then g' (x - v) else 0) + 4 * e * (g' (x - v) * s v) + 2 * C * a ^ 2 / T ^ 2 * s v := fun v => by
    have t2 : 0 ≤ 4 * e * (g' (x - v) * s v) := mul_nonneg (by positivity) (mul_nonneg (gn' _) (s0 v))
    have t3 : 0 ≤ 2 * C * a ^ 2 / T ^ 2 * s v := mul_nonneg (by positivity) (s0 v)
    by_cases h : nrm (x - v) ≤ m
    · rw [ite_eq_left h, ite_eq_left h]
      have h1 : |g (x - v) - g' (x - v)| ≤ g (x - v) + g' (x - v) := by have := gn (x - v); have := gn' (x - v); rw [abs_le]; constructor <;> linarith
      have := mul_le_mul h1 (s16 v) (s0 v) (add_nonneg (gn _) (gn' _))
      linarith
    · rw [ite_eq_right h, ite_eq_right h]
      have n1 : m < nrm (x - v) := not_le.1 h
      have n1' : (m : ℝ) < nrm (x - v) := by exact_mod_cast n1
      have n0 : (0 : ℝ) < nrm (x - v) := by linarith
      by_cases f : (nrm (x - v) : ℝ) ≤ T / a
      · have q1 := p1 (x - v) (by linarith) f
        have q2 := p2 (x - v) (by linarith) f
        have S0 : 0 < sq2 (x - v) := by have := sq2_low (x - v); have : (0 : ℝ) < (nrm (x - v) : ℝ) ^ 2 := by positivity
                                        linarith
        have c0 : 0 < 4 * Real.pi ^ 2 * sq2 (x - v) := by positivity
        have b := abs_le.1 q1
        have b' := abs_le.1 q2
        have h1 : |g (x - v) - g' (x - v)| ≤ 4 * e * g' (x - v) := by
          refine le_of_mul_le_mul_right ?_ c0
          rw [← abs_of_pos c0, ← abs_mul, abs_of_pos c0, abs_le]
          have : 1 ≤ 2 * (g' (x - v) * (4 * Real.pi ^ 2 * sq2 (x - v))) := by linarith
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * e)
          constructor <;> linarith
        have := mul_le_mul_of_nonneg_right h1 (s0 v)
        linarith
      · have f' := not_le.1 f
        have T0 : 0 < T / a := by positivity
        have ne : x - v ≠ 0 := fun k => by rw [k, nrm_zero] at n0; simp at n0
        have k1 := (I hl mu).far _ ne
        have k2 := (I hl' mu').far _ ne
        have k3 : C / (nrm (x - v) : ℝ) ^ 2 ≤ C * a ^ 2 / T ^ 2 := by
          calc _ ≤ C / (T / a) ^ 2 := by gcongr
            _ = _ := by field_simp
        have h1 : |g (x - v) - g' (x - v)| ≤ 2 * C * a ^ 2 / T ^ 2 := by
          have := gn (x - v); have := gn' (x - v)
          have e : 2 * C * a ^ 2 / T ^ 2 = 2 * (C * a ^ 2 / T ^ 2) := by ring
          have : 0 ≤ C * a ^ 2 / T ^ 2 := by positivity
          rw [e, abs_le]; constructor <;> linarith
        have := mul_le_mul_of_nonneg_right h1 (s0 v)
        linarith
  have sS : ∑ v ∈ F, s v ≤ P / a ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => sW v) (sq_nonneg a)).trans (hP a a0 ha2 F)
  have gS : ∑ v ∈ F, g' (x - v) * s v ≤ A := by
    refine (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sW v) (gn' _)).trans ?_
    exact full_le hl' (hW_nn a) x (Eventually.of_forall fun M => (hA hl' a0 ha1 (zb M) x).1) F
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ v ∈ F, |g (x - v) - g' (x - v)| * s v := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by rw [← sub_mul, abs_mul, abs_of_nonneg (s0 v)])
    _ ≤ _ := Finset.sum_le_sum fun v _ => pw v
    _ = 16 * a ^ 2 * (∑ v ∈ F, (if nrm (x - v) ≤ m then g (x - v) else 0) + ∑ v ∈ F, if nrm (x - v) ≤ m then g' (x - v) else 0) + 4 * e * ∑ v ∈ F, g' (x - v) * s v + 2 * C * a ^ 2 / T ^ 2 * ∑ v ∈ F, s v := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 16 * a ^ 2 * (C * (m : ℝ) ^ 2 + C * (m : ℝ) ^ 2) + 4 * e * A + 2 * C * a ^ 2 / T ^ 2 * (P / a ^ 2) := by
        have := near_sum hl (I hl mu) m1 x F
        have := near_sum hl' (I hl' mu') m1 x F
        gcongr
    _ ≤ η / 3 + η / 3 + η / 3 := by
        refine add_le_add (add_le_add ?_ e2) (le_trans (le_of_eq ?_) eT)
        · rw [le_div_iff₀ (by positivity)] at ha3
          have : 16 * a ^ 2 * (C * (m : ℝ) ^ 2 + C * (m : ℝ) ^ 2) = a * (a * (96 * C * (m : ℝ) ^ 2)) / 3 := by ring
          rw [this]
          have := mul_le_mul a1' ha3 (by positivity) zero_le_one
          linarith
        · field_simp
    _ = η := by ring

/-- A critical model with a very small coupling. -/
lemma small_model {κ X : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1) (X1 : 1 ≤ X) : ∃ l mu : ℝ, 0 < l ∧ l / (Jc (nphi l mu) : ℝ) ^ 2 * X ^ 2 ≤ κ ∧ (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * X ^ 3 ≤ κ := by
  have X0 : 0 < X := by linarith
  have l0 : 0 < κ / X ^ 3 := by positivity
  obtain ⟨mu, hmu, -⟩ := mass_ex l0 one_pos
  refine ⟨κ / X ^ 3, mu, l0, ?_, ?_⟩
  all_goals
    rw [hmu, one_pow, div_one]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by norm_num)) κ0.le
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : κ ^ 2 ≤ κ := by nlinarith
    have h2 : X ^ 3 ≤ (X ^ 3) ^ 2 := by have : 1 ≤ X ^ 3 := one_le_pow₀ X1
                                        nlinarith
    exact mul_le_mul h1 h2 (by positivity) κ0.le

/-- **The rows in infinite volume.** -/
theorem flat_full {w k : E4 → ℝ} (wS : ContDiff ℝ 3 w) (kc : Continuous k) (pde : ∀ y, ∑ i, hess w y (Pi.single i 1) (Pi.single i 1) = -k y) (w0' : ∀ y, 0 ≤ w y) (w1' : ∀ y, w y ≤ W y)
    (k0' : ∀ y, 0 ≤ k y) (k1' : ∀ y, k y ≤ 2 * W y ^ 3) {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ K κ0 a₀ : ℝ, R ≤ K ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {F : Finset Z4}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ0 → (∀ x : Z4, a * nrm x ≤ K → x ∈ F) →
      ∀ x : Z4, a * nrm x ≤ R → |∑ v ∈ F, g0 l mu (Jc (nphi l mu)) (x - v) * (a ^ 2 * k (pt a v)) - w (pt a x)| ≤ η := by
  obtain ⟨K, κ1, a1, RK, κ10, a10, a11, hg⟩ := flat_gen wS kc pde w0' w1' k0' k1' I R0 (half_pos η0)
  obtain ⟨κ2, a2, κ20, a20, a21, hr⟩ := row_cmp I (half_pos η0)
  refine ⟨K, κ2, min a1 a2, RK, κ20, by positivity, (min_le_left _ _).trans a11, fun {l mu a F} hl a0 ha hκ reg x hx => ?_⟩
  have X1 : 1 ≤ 1 + Real.log (1 + 1 / a) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨l', mu', hl', s1, s2⟩ := small_model (κ := min 1 (min κ1 κ2)) (by positivity) (min_le_left _ _) X1
  have t1 := s1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t2 := s2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have k0 : ∀ v : Z4, 0 ≤ a ^ 2 * k (pt a v) := fun v => mul_nonneg (sq_nonneg a) (k0' _)
  have kW : ∀ v : Z4, a ^ 2 * k (pt a v) ≤ hW a v := fun v => by
    have := mul_le_mul_of_nonneg_left (k1' (pt a v)) (sq_nonneg a)
    unfold hW; linarith
  have h1 := fun (V : Finset Z4) (rV : ∀ x : Z4, a * nrm x ≤ K → x ∈ V) => hg (mu := mu') hl' a0 (ha.trans (min_le_left _ _)) t1 rV x hx
  have up := full_le (mu := mu') (J := Jc (nphi l' mu')) hl' k0 x (B := w (pt a x) + η / 2) (by
    filter_upwards [eventually_ge_atTop ⌊K / a⌋₊] with M hM
    have := (abs_le.1 (h1 (zb M) fun y hy => mem_zb.2 (le_trans (Nat.le_floor (by rw [le_div_iff₀ a0]; linarith)) hM))).2
    linarith) F
  have lo := Ug_full (mu := mu') (J := Jc (nphi l' mu')) hl' k0 x F
  have h2 := (abs_le.1 (h1 F reg)).1
  have h3 := abs_le.1 (hr hl hl' a0 (ha.trans (min_le_right _ _)) hκ t2 k0 kW F x)
  rw [abs_le]; constructor <;> linarith

/-- From three halves of a logarithm to one. -/
lemma one_log {q X κ : ℝ} (q0 : 0 ≤ q) (X1 : 1 ≤ X) (κ0 : 0 ≤ κ) (h : q ^ 2 * X ^ 3 ≤ κ ^ 2) : q * X ≤ κ := by
  refine (pow_le_pow_iff_left₀ (mul_nonneg q0 (by linarith)) κ0 two_ne_zero).1 (le_trans ?_ h)
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by norm_num)) (sq_nonneg q)

/-- **`flat_cmp` with `(l/J_c²)² log³`.** -/
theorem flat_cmp3 {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ K κ0 a₀ : ℝ, R ≤ K ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {V : Finset Z4}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ0 → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
      ∀ x : Z4, a * nrm x ≤ R → |Ug l mu (Jc (nphi l mu)) V (hW a) x - W (pt a x)| ≤ η := by
  have C1 := (I one_pos 0).one
  set e := min 1 (η / 7) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := min_le_left _ _
  have e7 : 7 * e ≤ η := by have : e ≤ η / 7 := min_le_right _ _
                            linarith
  obtain ⟨D, D1, hprof⟩ := prof one_pos I
  obtain ⟨K1, ρ1, RK1, ρ10, ρ11, hc⟩ := cmpZ D1 R0 e0
  obtain ⟨θ, b1, θ0, b10, b11, hc⟩ := hc ρ1 ρ10 le_rfl
  obtain ⟨κP, κP0, hP⟩ := hprof (2 / ρ1) (by rw [le_div_iff₀ ρ10]; linarith)
  obtain ⟨K2, κ2, a2, RK2, κ20, a20, a21, hf⟩ := flat_full (w := W) (k := fun y => 2 * W y ^ 3) W_smooth (continuous_const.mul (W_cont.pow 3)) W_pde (fun y => (W_pos y).le) (fun _ => le_rfl)
    (fun y => mul_nonneg zero_le_two (pow_pos (W_pos y) 3).le) (fun _ => le_rfl) I R0 e0
  set θ' := min 1 θ with hθ'
  have θ'0 : 0 < θ' := by positivity
  set κF := θ' / (2 ^ 49 * C ^ 4) with hκF
  have κF0 : 0 < κF := by positivity
  refine ⟨max K1 K2, min κ2 (min (κP ^ 2) (κF ^ 2)), min (min b1 a2) (ρ1 / 2), RK1.trans (le_max_left _ _), by positivity, by positivity, ((min_le_left _ _).trans (min_le_left _ _)).trans b11, ?_⟩
  intro l mu a V hl a0 ha hκ reg x hx
  have ha1 := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha2 := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha3 := ha.trans (min_le_right _ _)
  have a1' : a ≤ 1 := ha1.trans b11
  have hk2 := hκ.trans (min_le_left _ _)
  have hkP := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hkF := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have q0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have X1 : 1 ≤ 1 + Real.log (1 + 1 / a) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hkP := one_log q0 X1 κP0.le hkP
  have hkF := one_log q0 X1 κF0.le hkF
  -- the scales
  set j := ⌊1 / a⌋₊ with hj
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊ρ1 / a⌋₊ := ⟨_, rfl⟩
  have jl : (j : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have aj : a * j ≤ 1 := by rw [le_div_iff₀ a0] at jl; linarith
  have aρ : 2 ≤ ρ1 / a := by rw [le_div_iff₀ a0]; linarith
  have ru : ρ1 / a / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ1 / a); rw [← hr] at this; linarith
  have r0' : (0 : ℝ) < r := by linarith
  have r0 : 0 < r := by exact_mod_cast r0'
  have rj : r ≤ j := by rw [hr, hj]; exact Nat.floor_le_floor (by gcongr)
  have jQ : (j : ℝ) ≤ 2 / ρ1 * r := by
    calc _ ≤ 1 / a := jl
      _ = 2 / ρ1 * (ρ1 / a / 2) := by field_simp
      _ ≤ _ := by gcongr
  have lj : 1 + Real.log (1 + (j : ℝ)) ≤ 1 + Real.log (1 + 1 / a) := by
    have : Real.log (1 + (j : ℝ)) ≤ Real.log (1 + 1 / a) := Real.log_le_log (by positivity) (by linarith)
    linarith
  obtain ⟨ζ0, ζD, Pf⟩ := hP hl r0 rj jQ ((mul_le_mul_of_nonneg_left lj q0).trans hkP)
  have Fr : DSTriviality.Exit.Fc l mu J θ' r := fac1 hl (I hl mu) hJ (L := j) (by
    have := (mul_le_mul_of_nonneg_left lj q0).trans hkF
    rw [hκF, le_div_iff₀ (by positivity)] at this; linarith) (min_le_left _ _) r0 rj
  have tt : θ' ≤ θ := min_le_right _ _
  have Fr : DSTriviality.Exit.Fc l mu J θ r := ⟨Fr.one, Fr.up.trans (by linarith), Fr.up', Fr.m, Fr.d.trans tt⟩
  rw [← hJ] at ζ0 ζD Pf
  set ζ := zt l mu J r with hζ
  have cz := fun (V' : Finset Z4) (rV : ∀ x : Z4, a * nrm x ≤ K1 → x ∈ V') => hc hl J0 a0 ha1 hr aj Fr ζ0 Pf rV
  have ff := hf hl a0 ha2 hk2 (F := V) fun y hy => reg y (hy.trans (le_max_right _ _))
  have eW : ∀ v, a ^ 2 * (2 * W (pt a v) ^ 3) = hW a v := fun v => by unfold hW; ring
  simp only [eW] at ff
  -- the constant is close to one
  have x0 : a * nrm (0 : Z4) ≤ R := by rw [nrm_zero]; simpa using R0
  have W0 : W (pt a 0) = 2 := by
    rw [W_sq2]; simp [sq2]
  have c0 := abs_le.1 (cz V (fun y hy => reg y (hy.trans (le_max_left _ _))) 0 x0)
  have f0 := abs_le.1 (ff 0 x0)
  rw [W0] at c0 f0
  have g1 : (2 - e) * ζ ≤ 2 + e := by
    have h1 : 2 - e ≤ Ug l mu J V (hW a) 0 / ζ := by linarith [c0.1]
    rw [le_div_iff₀ ζ0] at h1
    have := Ug_full (mu := mu) (J := J) hl (hW_nn a) 0 V
    linarith [f0.2]
  have g2 : 2 - e ≤ (2 + e) * ζ := by
    have h1 := full_le (mu := mu) (J := J) hl (hW_nn a) 0 (B := (2 + e) * ζ) (by
      filter_upwards [eventually_ge_atTop ⌊K1 / a⌋₊] with M hM
      have := (abs_le.1 (cz (zb M) (fun y hy => mem_zb.2 (le_trans (Nat.le_floor (by rw [le_div_iff₀ a0]; linarith)) hM)) 0 x0)).2
      rw [W0] at this
      rw [← div_le_iff₀ ζ0]; linarith) V
    linarith [f0.1]
  have z1 : ζ ≤ 1 + 2 * e := by nlinarith
  have z2 : 1 - e ≤ ζ := by nlinarith
  have cx := cz V (fun y hy => reg y (hy.trans (le_max_left _ _))) x hx
  have Wx := W_pos (pt a x)
  have W2 := W_two (pt a x)
  have e3 : Ug l mu J V (hW a) x - W (pt a x) = (Ug l mu J V (hW a) x / ζ - W (pt a x)) * ζ + (ζ - 1) * W (pt a x) := by field_simp; ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ζ0, abs_of_pos Wx]
  have h1 : |ζ - 1| ≤ 2 * e := by rw [abs_le]; constructor <;> linarith
  have h2 := mul_le_mul cx (by linarith : ζ ≤ 3) ζ0.le e0.le
  have h3 := mul_le_mul h1 W2 Wx.le (by linarith)
  linarith

/-- **`flat_gen` with `(l/J_c²)² log³`.** -/
theorem flat_gen3 {w k : E4 → ℝ} (wS : ContDiff ℝ 3 w) (kc : Continuous k) (pde : ∀ y, ∑ i, hess w y (Pi.single i 1) (Pi.single i 1) = -k y) (w0' : ∀ y, 0 ≤ w y) (w1' : ∀ y, w y ≤ W y)
    (k0' : ∀ y, 0 ≤ k y) (k1' : ∀ y, k y ≤ 2 * W y ^ 3) {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ K κ0 a₀ : ℝ, R ≤ K ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {V : Finset Z4}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 3 ≤ κ0 → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
      ∀ x : Z4, a * nrm x ≤ R → |Ug l mu (Jc (nphi l mu)) V (fun v => a ^ 2 * k (pt a v)) x - w (pt a x)| ≤ η := by
  have e0 : 0 < η / 3 := by positivity
  obtain ⟨K1, κ1, a1, RK1, κ10, a10, a11, h1⟩ := flat_full wS kc pde w0' w1' k0' k1' I R0 e0
  obtain ⟨K2, κ2, a2, RK2, κ20, a20, a21, h2⟩ := flat_full (w := W) (k := fun y => 2 * W y ^ 3) W_smooth (continuous_const.mul (W_cont.pow 3)) W_pde (fun y => (W_pos y).le) (fun _ => le_rfl)
    (fun y => mul_nonneg zero_le_two (pow_pos (W_pos y) 3).le) (fun _ => le_rfl) I R0 e0
  obtain ⟨K3, κ3, a3, RK3, κ30, a30, a31, h3⟩ := flat_cmp3 I R0 e0
  refine ⟨max K1 (max K2 K3), min κ1 (min κ2 κ3), min a1 (min a2 a3), RK1.trans (le_max_left _ _), by positivity, by positivity, (min_le_left _ _).trans a11, ?_⟩
  intro l mu a V hl a0 ha hκ reg x hx
  have f1 := h1 (F := V) hl a0 (ha.trans (min_le_left _ _)) (hκ.trans (min_le_left _ _)) (fun y hy => reg y (hy.trans (le_max_left _ _))) x hx
  have f2 := h2 (F := V) hl a0 (ha.trans ((min_le_right _ _).trans (min_le_left _ _))) (hκ.trans ((min_le_right _ _).trans (min_le_left _ _))) (fun y hy => reg y (hy.trans ((le_max_left _ _).trans (le_max_right _ _)))) x hx
  have f3 := h3 hl a0 (ha.trans ((min_le_right _ _).trans (min_le_right _ _))) (hκ.trans ((min_le_right _ _).trans (min_le_right _ _))) (fun y hy => reg y (hy.trans ((le_max_right _ _).trans (le_max_right _ _)))) x hx
  set J := Jc (nphi l mu) with hJ
  have eW : ∀ v, a ^ 2 * (2 * W (pt a v) ^ 3) = hW a v := fun v => by unfold hW; ring
  simp only [eW] at f2
  have k0 : ∀ v : Z4, 0 ≤ a ^ 2 * k (pt a v) := fun v => mul_nonneg (sq_nonneg a) (k0' _)
  have kW : ∀ v : Z4, a ^ 2 * k (pt a v) ≤ hW a v := fun v => by
    have := mul_le_mul_of_nonneg_left (k1' (pt a v)) (sq_nonneg a)
    rw [← eW]; exact this
  have up := Ug_full (mu := mu) (J := J) hl k0 x V
  have lo : ∑ v ∈ V, g0 l mu J (x - v) * (a ^ 2 * k (pt a v)) - Ug l mu J V (fun v => a ^ 2 * k (pt a v)) x ≤ ∑ v ∈ V, g0 l mu J (x - v) * hW a v - Ug l mu J V (hW a) x := by
    unfold Ug
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← sub_mul, ← sub_mul]
    exact mul_le_mul_of_nonneg_left (kW v) (sub_nonneg.2 (gg_le hl V x v))
  have := abs_le.1 f1; have := abs_le.1 f2; have := abs_le.1 f3
  rw [abs_le]; constructor <;> linarith

end FlatTriviality
