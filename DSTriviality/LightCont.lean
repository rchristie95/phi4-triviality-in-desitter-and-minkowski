module

public import DSTriviality.LightAsy
public import DSTriviality.HalfLim

/-!
# The free field with `Δ = α + 1`, smeared over the scale `ε`

`Gc α ε` is the covariance on anti-de Sitter space, in the coordinates `(x', z)` and without the factor `4π² L1`, smeared over the scale `ε`; `Sc α ε` is its source.
`src0`: the source tends to `4π² L1` times the unit mass as `ε → 0`.  `expl0`: `Gc α ε` tends to `greenA α`.  `riemH`, `riemI`: lattice sums.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality DSTriviality.Weak4
open DSTriviality.Current (Z4)
open Light

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- `|X - Y|²`. -/
noncomputable def dq (X Y : E4) : ℝ := ∑ i, (X i - Y i) ^ 2

lemma dq_nn (X Y : E4) : 0 ≤ dq X Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dq_pos {X Y : E4} (h : X ≠ Y) : 0 < dq X Y := by
  refine (dq_nn X Y).lt_of_ne fun k => h ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (X i - Y i)).1 k.symm i (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The kernel with the power `p`. -/
noncomputable def Kc (α p ε : ℝ) (X Y : E4) : ℝ := (X 3 * Y 3) ^ α * FL α p (2 * (X 3 * Y 3) + (dq X Y + ε ^ 2)) (X 3 * Y 3)

/-- The smeared covariance. -/
noncomputable def Gc (α ε : ℝ) (X Y : E4) : ℝ := Kc α (1 + α) ε X Y

/-- Its source. -/
noncomputable def Sc (α ε : ℝ) (X Y : E4) : ℝ := 4 * ε ^ 2 * Kc α (3 + α) ε X Y

variable {α : ℝ}

/-- The kernel by the function of one variable. -/
lemma Kc_eq (α p : ℝ) {ε : ℝ} {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) (h : 0 < dq X Y + ε ^ 2) :
    Kc α p ε X Y = (X 3 * Y 3) ^ (α - p) * FL α p (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1 := by
  have w0 : 0 < X 3 * Y 3 := mul_pos hX hY
  have s := FL_scale α (p := p) w0 (Qs_pos (S := 2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) (by have : 0 < (dq X Y + ε ^ 2) / (X 3 * Y 3) := by positivity
                                                                                         linarith))
  unfold Kc
  rw [show 2 * (X 3 * Y 3) + (dq X Y + ε ^ 2) = X 3 * Y 3 * (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) by field_simp]
  nth_rw 4 [← mul_one (X 3 * Y 3)]
  rw [s, ← mul_assoc, ← Real.rpow_add w0, ← sub_eq_add_neg]

/-- The covariance: `φ(δ)/(|X-Y|² + ε²)` with `δ = (|X-Y|² + ε²)/(X₃Y₃)` and `φ(δ) = δ FL`. -/
lemma Gc_eq (α : ℝ) {ε : ℝ} {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) (h : 0 < dq X Y + ε ^ 2) :
    Gc α ε X Y = ((dq X Y + ε ^ 2) / (X 3 * Y 3) * FL α (1 + α) (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1) / (dq X Y + ε ^ 2) := by
  have w0 : 0 < X 3 * Y 3 := mul_pos hX hY
  unfold Gc
  rw [Kc_eq α _ hX hY h, show α - (1 + α) = -1 by ring, Real.rpow_neg_one]
  field_simp

lemma Sc_eq (α : ℝ) {ε : ℝ} {X Y : E4} (hX : 0 < X 3) (hY : 0 < Y 3) (h : 0 < dq X Y + ε ^ 2) :
    Sc α ε X Y = 4 * ε ^ 2 * (((dq X Y + ε ^ 2) / (X 3 * Y 3)) ^ 3 * FL α (3 + α) (2 + (dq X Y + ε ^ 2) / (X 3 * Y 3)) 1) / (dq X Y + ε ^ 2) ^ 3 := by
  have w0 : 0 < X 3 * Y 3 := mul_pos hX hY
  unfold Sc
  rw [Kc_eq α _ hX hY h, show α - (3 + α) = -((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg w0.le, Real.rpow_natCast]
  field_simp

/-- A bound near zero. -/
lemma phi_bd (hα : -(1 / 2) < α) {p : ℝ} (hp : 0 < p) {k : ℕ} {l : ℝ} (hl : Tendsto (fun δ => δ ^ k * FL α p (2 + δ) 1) (𝓝[>] 0) (𝓝 l)) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ D → |δ ^ k * FL α p (2 + δ) 1| ≤ C := by
  have α1 : -1 < α := by linarith
  have ev := (hl.abs).eventually_le_const (lt_add_one |l|)
  obtain ⟨η, η0, hη⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0:ℝ))).1 ev
  have η0 : 0 < η := η0
  have cf : ContinuousOn (fun δ => δ ^ k * FL α p (2 + δ) 1) (Set.Icc η D) := by
    refine (by fun_prop : ContinuousOn (fun δ : ℝ => δ ^ k) _).mul ?_
    refine (FL_cont1 α1 hp).comp (by fun_prop) fun δ hδ => ?_
    simp only [Set.mem_Ioi]; linarith [hδ.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  refine ⟨max (|l| + 1) C, le_max_of_le_left (by positivity), fun δ d0 dD => ?_⟩
  rcases le_total δ η with h | h
  · exact le_max_of_le_left (hη ⟨d0, h⟩)
  · exact le_max_of_le_right (hC δ ⟨h, dD⟩)

/-- The half-space, twice. -/
def HU : Set (E4 × E4) := {z | 0 < z.1 3 ∧ 0 < z.2 3}

lemma HU_open : IsOpen HU := by
  have c1 : Continuous fun z : E4 × E4 => z.1 3 := by fun_prop
  have c2 : Continuous fun z : E4 × E4 => z.2 3 := by fun_prop
  have h1 : IsOpen {z : E4 × E4 | 0 < z.1 3} := isOpen_lt continuous_const c1
  have h2 : IsOpen {z : E4 × E4 | 0 < z.2 3} := isOpen_lt continuous_const c2
  exact h1.inter h2

lemma Kc_cont (hα : -(1 / 2) < α) {p : ℝ} (hp : 0 < p) {ε : ℝ} (e0 : 0 < ε) : ContinuousOn (fun z : E4 × E4 => Kc α p ε z.1 z.2) HU := by
  have c1 : Continuous fun z : E4 × E4 => z.1 3 * z.2 3 := by fun_prop
  have c2 : Continuous fun z : E4 × E4 => (2 * (z.1 3 * z.2 3) + (dq z.1 z.2 + ε ^ 2), z.1 3 * z.2 3) := by unfold dq; fun_prop
  have a1 : ContinuousOn (fun z : E4 × E4 => (z.1 3 * z.2 3) ^ α) HU := c1.continuousOn.rpow_const fun z (hz : 0 < z.1 3 ∧ 0 < z.2 3) => Or.inl (mul_pos hz.1 hz.2).ne'
  have a2 := (FL_cont (α := α) (by linarith) hp).comp (c2.continuousOn (s := HU)) fun z (hz : 0 < z.1 3 ∧ 0 < z.2 3) => ⟨mul_pos hz.1 hz.2, by
    have := dq_nn z.1 z.2
    have : 0 < ε ^ 2 := by positivity
    dsimp only; linarith⟩
  exact a1.mul a2

lemma Gc_cont (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) : ContinuousOn (fun z : E4 × E4 => Gc α ε z.1 z.2) HU := Kc_cont hα (by linarith) e0
lemma Sc_cont (hα : -(1 / 2) < α) {ε : ℝ} (e0 : 0 < ε) : ContinuousOn (fun z : E4 × E4 => Sc α ε z.1 z.2) HU := continuousOn_const.mul (Kc_cont hα (by linarith) e0)

/-- A kernel is bounded on a compact part. -/
lemma ker_bd {G : E4 × E4 → ℝ} (hG : ContinuousOn G HU) (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : E4, ‖X‖ ≤ R → δ ≤ X 3 → ‖Y‖ ≤ R → δ ≤ Y 3 → |G (X, Y)| ≤ C := by
  set K : Set E4 := Metric.closedBall 0 R ∩ {X | δ ≤ X 3}
  have Kc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨C, hC⟩ := (Kc.prod Kc).exists_bound_of_continuousOn (hG.mono fun z hz => ⟨δ0.trans_le hz.1.2, δ0.trans_le hz.2.2⟩)
  exact ⟨|C|, abs_nonneg _, fun X Y h1 h2 h3 h4 => (hC (X, Y) ⟨⟨mem_closedBall_zero_iff.2 h1, h2⟩, ⟨mem_closedBall_zero_iff.2 h3, h4⟩⟩).trans (le_abs_self C)⟩

variable {f h : E4 → ℝ} {ρ δ M ρ' δ' M' : ℝ}

/-- Test functions times a kernel. -/
lemma prod_ok (T : Tst f ρ δ M) (T' : Tst h ρ' δ' M') {G : E4 × E4 → ℝ} (hG : ContinuousOn G HU) :
    Continuous (fun z : E4 × E4 => f z.1 * h z.2 * G z) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ z : E4 × E4, |f z.1 * h z.2 * G z| ≤ C) := by
  constructor
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases k : z ∈ HU
    · exact ((T.cont.comp continuous_fst).mul (T'.cont.comp continuous_snd)).continuousAt.mul (hG.continuousAt (HU_open.mem_nhds k))
    · have : ∀ᶠ y : E4 × E4 in 𝓝 z, f y.1 * h y.2 * G y = 0 := by
        have k : ¬ (0 < z.1 3) ∨ ¬ (0 < z.2 3) := not_and_or.1 k
        rcases k with k | k
        · have : ∀ᶠ y : E4 × E4 in 𝓝 z, y.1 3 < δ := (by fun_prop : Continuous fun y : E4 × E4 => y.1 3).continuousAt.eventually_lt continuousAt_const (by linarith [T.δ0])
          filter_upwards [this] with y hy
          have : f y.1 = 0 := by by_contra q; linarith [T.low _ q]
          rw [this, zero_mul, zero_mul]
        · have : ∀ᶠ y : E4 × E4 in 𝓝 z, y.2 3 < δ' := (by fun_prop : Continuous fun y : E4 × E4 => y.2 3).continuousAt.eventually_lt continuousAt_const (by linarith [T'.δ0])
          filter_upwards [this] with y hy
          have : h y.2 = 0 := by by_contra q; linarith [T'.low _ q]
          rw [this, mul_zero, zero_mul]
      exact (continuousAt_const (y := (0:ℝ))).congr (this.mono fun y hy => hy.symm)
  · obtain ⟨C, C0, hC⟩ := ker_bd hG (max ρ ρ') (lt_min T.δ0 T'.δ0)
    have m0 := T.M0
    have m0' := T'.M0
    refine ⟨M * M' * C, by positivity, fun z => ?_⟩
    by_cases q : f z.1 = 0 ∨ h z.2 = 0
    · have : f z.1 * h z.2 = 0 := mul_eq_zero.2 q
      rw [this, zero_mul, abs_zero]; positivity
    · push Not at q
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (T.bd _) (T'.bd _) (abs_nonneg _) m0) (hC z.1 z.2 ((T.far _ q.1).trans (le_max_left _ _)) ((min_le_left _ _).trans (T.low _ q.1)) ((T'.far _ q.2).trans (le_max_right _ _)) ((min_le_right _ _).trans (T'.low _ q.2))) (abs_nonneg _) (by positivity)

lemma fl_far {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) {R : ℝ} {x : E4} (hx : ‖pt a (fl a x)‖ ≤ R) : ‖x‖ ≤ R + 1 := by
  have h1 := fl_near a0 x
  have h2 := norm_sub_norm_le x (pt a (fl a x))
  rw [norm_sub_rev] at h1; linarith

/-- A double lattice sum. -/
lemma riemH {H : E4 × E4 → ℝ} (hc : Continuous H) {C R : ℝ} (C0 : 0 ≤ C) (hb : ∀ z, |H z| ≤ C) (hs : ∀ z, H z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n ^ 8 * ∑' q : Z4 × Z4, H (pt (a n) q.1, pt (a n) q.2)) atTop (𝓝 (∫ z, H z)) := by
  set K : Set (E4 × E4) := Metric.closedBall 0 (R + 1) ×ˢ Metric.closedBall 0 (R + 1)
  have Kc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine riem2 a0 (F := fun n q => H (pt (a n) q.1, pt (a n) q.2)) (D := K.indicator fun _ => C) ((integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const (hs := Kc.measure_lt_top.ne))) ?_ (ae_of_all _ fun z => ?_)
  · filter_upwards [ha.eventually_le_const one_pos] with n hn z
    by_cases q : H (pt (a n) (fl (a n) z.1), pt (a n) (fl (a n) z.2)) = 0
    · rw [q, abs_zero]; exact Set.indicator_nonneg (fun _ _ => C0) _
    · have s := hs _ q
      rw [Set.indicator_of_mem (show z ∈ K from ⟨mem_closedBall_zero_iff.2 (fl_far (a0 n) hn s.1), mem_closedBall_zero_iff.2 (fl_far (a0 n) hn s.2)⟩)]
      exact hb _
  · exact (hc.tendsto z).comp ((fl_lim a0 ha z.1).prodMk_nhds (fl_lim a0 ha z.2))

/-- A lattice sum with a moving parameter. -/
lemma riemI {H : E4 × E4 → ℝ} (hc : Continuous H) {C R : ℝ} (C0 : 0 ≤ C) (hb : ∀ z, |H z| ≤ C) (hs : ∀ z, H z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    {X : ℕ → E4} {X0 : E4} (hX : Tendsto X atTop (𝓝 X0)) : Tendsto (fun n => a n ^ 4 * ∑' q : Z4, H (X n, pt (a n) q)) atTop (𝓝 (∫ y, H (X0, y))) := by
  set K : Set E4 := Metric.closedBall 0 (R + 1)
  have Kc : IsCompact K := isCompact_closedBall _ _
  refine riem1 a0 (F := fun n q => H (X n, pt (a n) q)) (D := K.indicator fun _ => C) ((integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const (hs := Kc.measure_lt_top.ne))) ?_ (ae_of_all _ fun z => ?_)
  · filter_upwards [ha.eventually_le_const one_pos] with n hn z
    by_cases q : H (X n, pt (a n) (fl (a n) z)) = 0
    · rw [q, abs_zero]; exact Set.indicator_nonneg (fun _ _ => C0) _
    · have s := hs _ q
      rw [Set.indicator_of_mem (show z ∈ K from mem_closedBall_zero_iff.2 (fl_far (a0 n) hn s.2))]
      exact hb _
  · exact (hc.tendsto (X0, z)).comp (hX.prodMk_nhds (fl_lim a0 ha z))

/-- The sum over the first point of the difference between the lattice sum and a function. -/
lemma riemO {H : E4 × E4 → ℝ} (hc : Continuous H) {C R : ℝ} (C0 : 0 ≤ C) (R0 : 0 ≤ R) (hb : ∀ z, |H z| ≤ C) (hs : ∀ z, H z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) {u : E4 → ℝ} (uc : Continuous u) (ub : ∀ x, |u x| ≤ C)
    (us : ∀ x, u x ≠ 0 → ‖x‖ ≤ R) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n ^ 4 * ∑' v : Z4, |a n ^ 4 * ∑' q : Z4, H (pt (a n) v, pt (a n) q) - u (pt (a n) v)|) atTop (𝓝 (∫ x, |(∫ y, H (x, y)) - u x|)) := by
  classical
  set K : Set E4 := Metric.closedBall 0 (R + 1)
  have Kc : IsCompact K := isCompact_closedBall _ _
  set D := C * (2 * R + 3) ^ 4 + C with hD
  have D0 : 0 ≤ D := by positivity
  refine riem1 a0 (F := fun n v => |a n ^ 4 * ∑' q : Z4, H (pt (a n) v, pt (a n) q) - u (pt (a n) v)|) (D := K.indicator fun _ => D) ((integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const (hs := Kc.measure_lt_top.ne))) ?_ (ae_of_all _ fun z => ?_)
  · filter_upwards [ha.eventually_le_const one_pos] with n hn z
    have p := a0 n
    set X := pt (a n) (fl (a n) z)
    rw [abs_abs]
    by_cases k : ‖X‖ ≤ R
    · rw [Set.indicator_of_mem (show z ∈ K from mem_closedBall_zero_iff.2 (fl_far p hn k))]
      refine (abs_sub _ _).trans (add_le_add ?_ (ub _))
      have S : ∀ q : Z4, q ∉ cube ⌈R / a n⌉₊ → H (X, pt (a n) q) = 0 := fun q hq => by
        by_contra k'
        refine hq (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_))
        have := (norm_le_pi_norm (pt (a n) q) i).trans (hs _ k').2
        rw [Real.norm_eq_abs, pt, abs_mul, abs_of_pos p] at this
        have : |(q i : ℝ)| ≤ ⌈R / a n⌉₊ := ((le_div_iff₀' p).2 this).trans (Nat.le_ceil _)
        exact_mod_cast this
      rw [tsum_eq_sum S, abs_mul, abs_of_pos (pow_pos p 4)]
      calc _ ≤ a n ^ 4 * ∑ q ∈ cube ⌈R / a n⌉₊, |H (X, pt (a n) q)| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ a n ^ 4 * (C * ((2 * R + 3) / a n) ^ 4) := mul_le_mul_of_nonneg_left (cnt R0 p hn C0 (fun q _ hq => (hs _ (abs_ne_zero.1 hq)).2) fun q _ => hb _) (by positivity)
        _ = _ := by field_simp
    · have h1 : ∀ q : Z4, H (X, pt (a n) q) = 0 := fun q => by by_contra k'; exact k (hs _ k').1
      have h2 : u X = 0 := by by_contra k'; exact k (us _ k')
      simp only [h1, h2, tsum_zero, mul_zero, sub_zero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => D0) _
  · have l := fl_lim a0 ha z
    exact ((riemI hc C0 hb hs a0 ha l).sub ((uc.tendsto z).comp l)).abs

/-! ### `ε → 0` -/

/-- The bound `δ ≤ D` for points of compact parts. -/
lemma dl_bd {X Y : E4} {R δ₁ δ₂ ε : ℝ} (h1 : ‖X‖ ≤ R) (h2 : ‖Y‖ ≤ R) (d1 : 0 < δ₁) (d2 : 0 < δ₂) (h3 : δ₁ ≤ X 3) (h4 : δ₂ ≤ Y 3) (e0 : 0 < ε) (e1 : ε ≤ 1) :
    0 < (dq X Y + ε ^ 2) / (X 3 * Y 3) ∧ (dq X Y + ε ^ 2) / (X 3 * Y 3) ≤ (16 * R ^ 2 + 1) / (δ₁ * δ₂) := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans h1
  have q0 := dq_nn X Y
  have e2 : 0 < ε ^ 2 := by positivity
  have e3 : ε ^ 2 ≤ 1 := by nlinarith
  have w : δ₁ * δ₂ ≤ X 3 * Y 3 := mul_le_mul h3 h4 d2.le (d1.le.trans h3)
  have w0 : 0 < δ₁ * δ₂ := by positivity
  have q1 : dq X Y ≤ 16 * R ^ 2 := by
    have t : ∀ i, (X i - Y i) ^ 2 ≤ (2 * R) ^ 2 := fun i => by
      have a := (norm_le_pi_norm X i).trans h1
      have b := (norm_le_pi_norm Y i).trans h2
      rw [Real.norm_eq_abs] at a b
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    unfold dq
    refine (Finset.sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
    simp; ring
  exact ⟨div_pos (by linarith) (by linarith), div_le_div₀ (by positivity) (by linarith) w0 w⟩

/-- The change of variables `Y = X + ε V`. -/
lemma cov_eps (F : E4 → ℝ) (X : E4) {ε : ℝ} (e0 : 0 < ε) : ∫ Y, F Y = ∫ V : E4, ε ^ 4 * F (X + ε • V) := by
  have h1 := Measure.integral_comp_smul (volume : Measure E4) (fun V => F (X + V)) ε
  rw [integral_add_left_eq_self F X] at h1
  have fr : Module.finrank ℝ E4 = 4 := by simp
  rw [fr, abs_of_pos (by positivity), smul_eq_mul] at h1
  rw [integral_const_mul, h1]; field_simp

lemma dq_shift (X V : E4) (ε : ℝ) : dq X (X + ε • V) = ε ^ 2 * ∑ i, V i ^ 2 := by
  unfold dq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma W_eq (V : E4) : S4.W V = 2 / (1 + ∑ i, V i ^ 2) := rfl

/-- **The source tends to a point mass.** -/
lemma src0 (hα : -(1 / 2) < α) {u χ : E4 → ℝ} (T : Tst u ρ δ M) (T' : Tst χ ρ' δ' 1) :
    Tendsto (fun ε => ∫ X, |(∫ Y, χ X * u Y * Sc α ε X Y) - 4 * Real.pi ^ 2 * L1 α * (χ X * u X)|) (𝓝[>] 0) (𝓝 0) := by
  have α1 : -1 < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos α1
  have δ0 := T.δ0
  have δ0' := T'.δ0
  have M0 := T.M0
  set R := max ρ ρ' with hR
  have R0 : 0 ≤ R := T.ρ0.trans (le_max_left _ _)
  set φ : ℝ → ℝ := fun d => d ^ 3 * FL α (3 + α) (2 + d) 1 with hφ
  obtain ⟨C, C0, hC⟩ := phi_bd hα (by linarith : 0 < 3 + α) (short_three hα) ((16 * R ^ 2 + 1) / (δ' * δ))
  -- the integrand after the change of variables
  have form : ∀ ε, 0 < ε → ∀ X V : E4, 0 < X 3 → 0 < (X + ε • V) 3 → ε ^ 4 * Sc α ε X (X + ε • V) = S4.W V ^ 3 / 2 * φ ((dq X (X + ε • V) + ε ^ 2) / (X 3 * (X + ε • V) 3)) := fun ε e0 X V hX hY => by
    have n : 0 ≤ ∑ i, V i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have p : dq X (X + ε • V) + ε ^ 2 = ε ^ 2 * (1 + ∑ i, V i ^ 2) := by rw [dq_shift]; ring
    rw [Sc_eq α hX hY (by rw [p]; positivity), W_eq]
    change ε ^ 4 * (4 * ε ^ 2 * φ ((dq X (X + ε • V) + ε ^ 2) / (X 3 * (X + ε • V) 3)) / (dq X (X + ε • V) + ε ^ 2) ^ 3) = _
    generalize φ ((dq X (X + ε • V) + ε ^ 2) / (X 3 * (X + ε • V) 3)) = t
    rw [p]; field_simp; norm_num; ring
  have bdV : ∀ ε, 0 < ε → ε ≤ 1 → ∀ X V : E4, |ε ^ 4 * (χ X * u (X + ε • V) * Sc α ε X (X + ε • V))| ≤ M * C / 2 * S4.W V ^ 3 := fun ε e0 e1 X V => by
    have W0 := S4.W_pos V
    by_cases q : χ X = 0 ∨ u (X + ε • V) = 0
    · rw [mul_eq_zero.2 q, zero_mul, mul_zero, abs_zero]; positivity
    · push Not at q
      have x3 := T'.low _ q.1
      have y3 := T.low _ q.2
      have d := dl_bd ((T'.far _ q.1).trans (le_max_right ρ ρ')) ((T.far _ q.2).trans (le_max_left ρ ρ')) δ0' δ0 x3 y3 e0 e1
      have f := form ε e0 X V (by linarith) (by linarith)
      rw [show ε ^ 4 * (χ X * u (X + ε • V) * Sc α ε X (X + ε • V)) = χ X * u (X + ε • V) * (ε ^ 4 * Sc α ε X (X + ε • V)) by ring, f, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < S4.W V ^ 3 / 2)]
      calc _ ≤ 1 * M * (S4.W V ^ 3 / 2 * C) := by
            gcongr
            · exact T'.bd _
            · exact T.bd _
            · exact hC _ d.1 d.2
        _ = _ := by ring
  have Hc : ∀ ε, 0 < ε → Continuous fun z : E4 × E4 => χ z.1 * u z.2 * Sc α ε z.1 z.2 := fun ε e0 => (prod_ok T' T (Sc_cont hα e0)).1
  have IW := S4.W3_int.const_mul (M * C / 2)
  have inner : ∀ X : E4, Tendsto (fun ε => ∫ Y, χ X * u Y * Sc α ε X Y) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 * L1 α * (χ X * u X))) := fun X => by
    by_cases q : χ X = 0
    · simp [q]
    have x3 : 0 < X 3 := δ0'.trans_le (T'.low _ q)
    have v : ∫ V : E4, χ X * u X * (S4.W V ^ 3 / 2 * (2 * L1 α)) = 4 * Real.pi ^ 2 * L1 α * (χ X * u X) := by
      have : ∀ V : E4, χ X * u X * (S4.W V ^ 3 / 2 * (2 * L1 α)) = χ X * u X * L1 α * S4.W V ^ 3 := fun V => by ring
      simp only [this]
      rw [integral_const_mul, S4.W3_val]; ring
    rw [← v]
    have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
    have main : Tendsto (fun ε => ∫ V : E4, ε ^ 4 * (χ X * u (X + ε • V) * Sc α ε X (X + ε • V))) (𝓝[>] 0) (𝓝 (∫ V : E4, χ X * u X * (S4.W V ^ 3 / 2 * (2 * L1 α)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun V => M * C / 2 * S4.W V ^ 3) ?_ ?_ IW (ae_of_all _ fun V => ?_)
      · filter_upwards [e1] with ε hε
        have : Continuous fun V : E4 => (X, X + ε • V) := by fun_prop
        exact (continuous_const.mul ((Hc ε hε.1).comp this)).aestronglyMeasurable
      · filter_upwards [e1] with ε hε
        exact ae_of_all _ fun V => bdV ε hε.1 hε.2 X V
      · have t1 : Tendsto (fun ε : ℝ => X + ε • V) (𝓝[>] 0) (𝓝 X) := by
          have : Continuous fun ε : ℝ => X + ε • V := by fun_prop
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using this
        have t2 : Tendsto (fun ε : ℝ => (X + ε • V) 3) (𝓝[>] 0) (𝓝 (X 3)) := ((continuous_apply (3 : Fin 4)).tendsto X).comp t1
        have t3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (X + ε • V) 3 := t2.eventually_const_lt x3
        have t4 : Tendsto (fun ε : ℝ => (dq X (X + ε • V) + ε ^ 2) / (X 3 * (X + ε • V) 3)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have a : Tendsto (fun ε : ℝ => dq X (X + ε • V) + ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
              have : Continuous fun ε : ℝ => ε ^ 2 * ∑ i, V i ^ 2 + ε ^ 2 := by fun_prop
              have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
              simp only [dq_shift]; simpa using this
            have := a.div (t2.const_mul (X 3)) (mul_pos x3 x3).ne'
            rwa [zero_div] at this
          · filter_upwards [t3, e1] with ε h3 hε
            have := dq_nn X (X + ε • V)
            have := hε.1
            simp only [Set.mem_Ioi]; positivity
        have t5 := (short_three hα).comp t4
        have t6 := (T.cont.tendsto X).comp t1
        refine ((t6.const_mul (χ X)).mul (t5.const_mul (S4.W V ^ 3 / 2))).congr' ?_
        filter_upwards [t3, e1] with ε h3 hε
        have f := form ε hε.1 X V x3 h3
        simp only [Function.comp_def]
        change _ * (_ * φ _) = _
        rw [← f]; ring
    refine main.congr' ?_
    filter_upwards [e1] with ε hε
    exact (cov_eps (fun Y => χ X * u Y * Sc α ε X Y) X hε.1).symm
  -- the outer integral
  set D := M * C / 2 * (4 * Real.pi ^ 2) + 4 * Real.pi ^ 2 * L1 α * M with hD
  have D0 : 0 ≤ D := by positivity
  set K : Set E4 := Metric.closedBall 0 ρ'
  have Kc : IsCompact K := isCompact_closedBall _ _
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  suffices HH : Tendsto (fun ε => ∫ X, |(∫ Y, χ X * u Y * Sc α ε X Y) - 4 * Real.pi ^ 2 * L1 α * (χ X * u X)|) (𝓝[>] 0) (𝓝 (∫ _X : E4, (0:ℝ))) by simpa using HH
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => D) ?_ ?_ ((integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const (hs := Kc.measure_lt_top.ne))) (ae_of_all _ fun X => ?_)
  · filter_upwards [e1] with ε hε
    have m1 : StronglyMeasurable fun X : E4 => ∫ Y, χ X * u Y * Sc α ε X Y := (Hc ε hε.1).stronglyMeasurable.integral_prod_right
    have m2 : Continuous fun X : E4 => 4 * Real.pi ^ 2 * L1 α * (χ X * u X) := continuous_const.mul (T'.cont.mul T.cont)
    exact ((m1.sub m2.stronglyMeasurable).norm).aestronglyMeasurable
  · filter_upwards [e1] with ε hε
    refine ae_of_all _ fun X => ?_
    rw [Real.norm_eq_abs, abs_abs]
    by_cases q : χ X = 0
    · simp only [q, zero_mul, mul_zero, integral_zero, sub_zero, abs_zero]; exact Set.indicator_nonneg (fun _ _ => D0) _
    · rw [Set.indicator_of_mem (show X ∈ K from mem_closedBall_zero_iff.2 (T'.far _ q))]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [cov_eps _ X hε.1, ← S4.W3_val, ← integral_const_mul]
        exact norm_integral_le_of_norm_le (f := fun V : E4 => ε ^ 4 * (χ X * u (X + ε • V) * Sc α ε X (X + ε • V))) IW (ae_of_all _ fun V => bdV ε hε.1 hε.2 X V)
      · rw [abs_mul (4 * Real.pi ^ 2 * L1 α), abs_mul (χ X), abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * L1 α)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ 1 * M := mul_le_mul (T'.bd _) (T.bd _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
  · have := ((inner X).sub_const (4 * Real.pi ^ 2 * L1 α * (χ X * u X))).abs
    rwa [sub_self, abs_zero] at this

/-- **The smeared covariance tends to the covariance.** -/
lemma expl0 (hα : -(1 / 2) < α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun ε => ∫ z : E4 × E4, ww f z.1 * ww h z.2 * Gc α ε z.1 z.2) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 * L1 α * ∫ z, dens (greenA α) f h z)) := by
  have α1 : -1 < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos α1
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ2, δ2, M2, T2⟩ := tst_ww hh
  set R := max ρ1 ρ2
  have s1 := short_one hα
  have s1' : Tendsto (fun δ => δ ^ 1 * FL α (1 + α) (2 + δ) 1) (𝓝[>] 0) (𝓝 (L1 α)) := by simpa only [pow_one] using s1
  obtain ⟨C, C0, hC⟩ := phi_bd hα (by linarith : 0 < 1 + α) s1' ((16 * R ^ 2 + 1) / (δ1 * δ2))
  simp only [pow_one] at hC
  obtain ⟨d1, d2⟩ := (fc_image hf hh).1
  have IQ : Integrable fun z : E4 × E4 => C * |ww f z.1 * ww h z.2 * invSq z| := by
    refine Integrable.const_mul (Integrable.abs ?_) C
    refine ((d1.add d2).const_mul (2 * Real.pi ^ 2)).congr ?_
    filter_upwards [diag_null] with z hz
    exact (ker_eq hf hh z hz).1.symm
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => C * |ww f z.1 * ww h z.2 * invSq z|) ?_ ?_ IQ ?_
  · filter_upwards [e1] with ε hε
    exact (prod_ok T1 T2 (Gc_cont hα hε.1)).1.aestronglyMeasurable
  · filter_upwards [e1] with ε hε
    filter_upwards [diag_null] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul (ww f z.1 * ww h z.2)]
    by_cases q : ww f z.1 = 0 ∨ ww h z.2 = 0
    · rw [mul_eq_zero.2 q]; simp
    · push Not at q
      have x3 := T1.low _ q.1
      have y3 := T2.low _ q.2
      have d := dl_bd ((T1.far _ q.1).trans (le_max_left ρ1 ρ2)) ((T2.far _ q.2).trans (le_max_right ρ1 ρ2)) T1.δ0 T2.δ0 x3 y3 hε.1 hε.2
      have p := dq_pos hz
      have e2 : 0 < ε ^ 2 := pow_pos hε.1 2
      rw [Gc_eq α (T1.δ0.trans_le x3) (T2.δ0.trans_le y3) (by linarith), abs_div, abs_of_pos (by linarith : 0 < dq z.1 z.2 + ε ^ 2)]
      have : |invSq z| = 1 / dq z.1 z.2 := by unfold invSq dq at *; rw [abs_of_pos (by positivity)]
      rw [this]
      calc _ ≤ |ww f z.1 * ww h z.2| * (C / dq z.1 z.2) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ C0 (hC _ d.1 d.2) p (by linarith)) (abs_nonneg _)
        _ = _ := by ring
  · filter_upwards [diag_null] with z hz
    by_cases q : ww f z.1 = 0 ∨ ww h z.2 = 0
    · have a := mul_eq_zero.2 q
      have b : f z.1 * h z.2 * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹) = 0 := by
        have : f z.1 * h z.2 * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹) = ww f z.1 * ww h z.2 * ((z.1 3)⁻¹ * (z.2 3)⁻¹) := by
          unfold ww; simp only [← inv_pow]; ring
        rw [this, a, zero_mul]
      have c : dens (greenA α) f h z = 0 := by
        unfold dens
        rw [show f z.1 * h z.2 * greenA α (coshD z.1 z.2) * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹) = f z.1 * h z.2 * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹) * greenA α (coshD z.1 z.2) by ring, b, zero_mul]
      rw [c, mul_zero]; simp [a]
    · push Not at q
      have x3 := T1.δ0.trans_le (T1.low _ q.1)
      have y3 := T2.δ0.trans_le (T2.low _ q.2)
      have p := dq_pos hz
      have w0 : 0 < z.1 3 * z.2 3 := mul_pos x3 y3
      have l1 : Tendsto (fun ε : ℝ => 2 + (dq z.1 z.2 + ε ^ 2) / (z.1 3 * z.2 3)) (𝓝[>] 0) (𝓝 (2 + dq z.1 z.2 / (z.1 3 * z.2 3))) := by
        have : Continuous fun ε : ℝ => 2 + (dq z.1 z.2 + ε ^ 2) / (z.1 3 * z.2 3) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      have S2 : 2 < 2 + dq z.1 z.2 / (z.1 3 * z.2 3) := by
        have : 0 < dq z.1 z.2 / (z.1 3 * z.2 3) := by positivity
        linarith
      have l2 := (FL_der (α := α) α1 (by linarith : 0 < 1 + α) S2).continuousAt.tendsto.comp l1
      have v : 4 * Real.pi ^ 2 * L1 α * dens (greenA α) f h z = ww f z.1 * ww h z.2 * ((z.1 3 * z.2 3) ^ (α - (1 + α)) * FL α (1 + α) (2 + dq z.1 z.2 / (z.1 3 * z.2 3)) 1) := by
        have c : 2 * coshD z.1 z.2 = 2 + dq z.1 z.2 / (z.1 3 * z.2 3) := by unfold coshD dq; field_simp
        unfold dens greenA ww
        rw [c, show α - (1 + α) = -1 by ring, Real.rpow_neg_one]
        field_simp
      rw [v]
      refine Tendsto.const_mul _ (((l2.const_mul _)).congr' ?_)
      filter_upwards [e1] with ε hε
      have e2 : 0 < ε ^ 2 := pow_pos hε.1 2
      unfold Gc; rw [Kc_eq α _ x3 y3 (by linarith)]; rfl

end FlatTriviality
