import RealTime.AdsTDecay
import RealTime.AdsTPart

/-!
# One particle gives all particles

`kill`: if `C(θf, f) = 0` for a single `f ≥ 0` at positive times with `f(p) ≠ 0`, then `C(a, b) = 0` for all `a, b ≥ 0` separated in time and supported at heights close to `p₃`.  The reason is that `exp(-tH)` is injective and
that translations parallel to the boundary are unitary.

`particle_all`: if the sum of the variances of thin slices in time goes to zero (`Thin`), then `C(θf, f) > 0` for every `f ≥ 0`, `f ≠ 0` at positive times.
-/

open Filter Topology MeasureTheory
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-! ### Tents -/

/-- The product of the tents `(1 - |y_i - c_i| / w_i)₊`. -/
noncomputable def tent (c w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (h3 : w 3 < c 3) : HTest := ⟨⟨⟨fun y => ∏ i, max 0 (1 - |y i - c i| / w i), by fun_prop⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => isCompact_Icc (a := c i - w i) (b := c i + w i)) (sup_sub hw)⟩,
  (closure_minimal (sup_sub hw) (isClosed_set_pi fun i _ => isClosed_Icc)).trans fun y hy => by
    have := (hy 3 trivial).1
    change 0 < y 3; linarith⟩
where
  sup_sub {c w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) : Function.support (fun y : Fin 4 → ℝ => ∏ i, max 0 (1 - |y i - c i| / w i)) ⊆ Set.pi Set.univ fun i => Set.Icc (c i - w i) (c i + w i) := fun y hy i _ => by
    have k : max 0 (1 - |y i - c i| / w i) ≠ 0 := Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i)
    have : |y i - c i| < w i := by
      by_contra q
      refine k (max_eq_left ?_)
      have := (one_le_div (hw i)).2 (not_lt.1 q)
      linarith
    obtain ⟨a, b⟩ := abs_lt.1 this
    exact ⟨by linarith, by linarith⟩

section tent
variable {c w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (h3 : w 3 < c 3)

lemma tent_val (y) : (tent c w hw h3).1 y = ∏ i, max 0 (1 - |y i - c i| / w i) := rfl

lemma tent_nn (y) : 0 ≤ (tent c w hw h3).1 y := by rw [tent_val]; exact Finset.prod_nonneg fun _ _ => le_max_left _ _

lemma tent_le (y) : (tent c w hw h3).1 y ≤ 1 := by
  rw [tent_val]
  refine Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun i _ => max_le zero_le_one ?_
  have : 0 ≤ |y i - c i| / w i := div_nonneg (abs_nonneg _) (hw i).le
  linarith

lemma tent_ne (y) : (tent c w hw h3).1 y ≠ 0 ↔ ∀ i, |y i - c i| < w i := by
  rw [tent_val, Finset.prod_ne_zero_iff]
  refine forall_congr' fun i => ?_
  constructor
  · intro k
    by_contra q
    refine k (Finset.mem_univ i) (max_eq_left ?_)
    have := (one_le_div (hw i)).2 (not_lt.1 q)
    linarith
  · intro k _
    have := (div_lt_one (hw i)).2 k
    exact (lt_max_of_lt_right (by linarith)).ne'

lemma tent_slide (b : Fin 3 → ℝ) : slide b (tent c w hw h3) = tent (c + hvec b) w hw (by simpa using h3) := ext_val fun y => by
  rw [slide_val, tent_val, tent_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub_swap]

lemma tent_refl : trefl (tent c w hw h3) = tent (Function.update c 0 (-c 0)) w hw (by simpa using h3) := ext_val fun y => by
  rw [trefl_val, tent_val, tent_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases k : i = 0
  · subst k
    rw [Function.update_self, Function.update_self, show -y 0 - c 0 = -(y 0 - -c 0) by ring, abs_neg]
  · rw [Function.update_of_ne k, Function.update_of_ne k]

lemma tent_pos (h : w 0 ≤ c 0) : PosT (tent c w hw h3) := fun y hy => by
  have := (abs_lt.1 ((tent_ne hw h3 y).1 hy 0)).1
  linarith

end tent

/-- A nonnegative function is at most a multiple of a finite sum of functions that cover its support. -/
lemma dom_sum {ι : Type*} (T : ι → HTest) (T0 : ∀ q y, 0 ≤ (T q).1 y) (a : HTest) (h : ∀ y ∈ tsupport a.1, ∃ q, (T q).1 y ≠ 0) :
    ∃ (Q : Finset ι) (M : ℝ), 0 ≤ M ∧ ∀ y, a.1 y ≤ M * ∑ q ∈ Q, (T q).1 y := by
  have K := a.1.hasCompactSupport.isCompact
  obtain ⟨Q, hQ⟩ := K.elim_finite_subcover (fun q => {y | (T q).1 y ≠ 0}) (fun q => isOpen_ne_fun (T q).1.continuous continuous_const) fun y hy => Set.mem_iUnion.2 (h y hy)
  have s0 : ∀ y, 0 ≤ ∑ q ∈ Q, (T q).1 y := fun y => Finset.sum_nonneg fun q _ => T0 q y
  have sp : ∀ y ∈ tsupport a.1, 0 < ∑ q ∈ Q, (T q).1 y := fun y hy => by
    obtain ⟨q, hq, k⟩ := Set.mem_iUnion₂.1 (hQ hy)
    exact Finset.sum_pos' (fun q _ => T0 q y) ⟨q, hq, lt_of_le_of_ne (T0 q y) (Ne.symm k)⟩
  have sc : Continuous fun y => ∑ q ∈ Q, (T q).1 y := continuous_finsetSum _ fun q _ => (T q).1.continuous
  obtain ⟨A, A0, hA⟩ := bdd_abs a.1
  rcases (tsupport a.1).eq_empty_or_nonempty with e | ne
  · refine ⟨Q, 0, le_rfl, fun y => ?_⟩
    have : a.1 y = 0 := by_contra fun k => by
      have := subset_tsupport a.1 k
      rw [e] at this; exact this
    rw [this, zero_mul]
  · obtain ⟨z, hz, mz⟩ := K.exists_isMinOn ne sc.continuousOn
    have z0 := sp z hz
    refine ⟨Q, A / ∑ q ∈ Q, (T q).1 z, by positivity, fun y => ?_⟩
    by_cases k : a.1 y = 0
    · rw [k]; have := s0 y; positivity
    · have m := mz (subset_tsupport a.1 k)
      change ∑ q ∈ Q, (T q).1 z ≤ ∑ q ∈ Q, (T q).1 y at m
      rw [div_mul_eq_mul_div, le_div_iff₀ z0]
      exact mul_le_mul ((le_abs_self _).trans (hA y)) m z0.le A0

/-! ### Functions separated in time -/

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

/-- If one tent with center at height `p₃` has no particle, then tents with separated times are not correlated. -/
lemma tent_zero {p w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (h3 : w 3 < p 3) (h0 : w 0 ≤ p 0) (z : C (trefl (tent p w hw h3)) (tent p w hw h3) = 0) {c d : Fin 4 → ℝ} (hc : w 3 < c 3) (hd : w 3 < d 3) (c3 : c 3 = p 3)
    (sep : c 0 + 2 * w 0 ≤ d 0) : C (tent c w hw hc) (tent d w hw hd) = 0 := by
  obtain ⟨H, _, _, _, K, _, _, _, v, E, W, k, E₁, W₁, T⟩ := real_time_half h
  have D := T.dyn_one
  have kp : k (tent p w hw h3) = 0 := by
    have := T.inner_one _ _ (tent_pos hw h3 h0) (tent_pos hw h3 h0)
    rw [z, Complex.ofReal_zero] at this
    exact inner_self_eq_zero.1 this
  -- `exp(-tH)` is injective
  have inj : ∀ (x : K) (t : ℝ), 0 ≤ t → E₁ t x = 0 → x = 0 := fun x t ht hx => by
    have all : ∀ n : ℕ, E₁ ((t / 2 ^ n : ℝ) : ℂ) x = 0 := fun n => by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        have := dyn_sq D (t := t / 2 ^ (n + 1)) (by positivity) x
        rw [show 2 * (t / 2 ^ (n + 1)) = t / 2 ^ n by rw [pow_succ]; field_simp, ih, inner_zero_right] at this
        have : ‖E₁ ((t / 2 ^ (n + 1) : ℝ) : ℂ) x‖ ^ 2 = 0 := by exact_mod_cast this
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have l : Tendsto (fun n : ℕ => ((t / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[{z | 0 ≤ z.re}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => show 0 ≤ ((t / 2 ^ n : ℝ) : ℂ).re by rw [Complex.ofReal_re]; positivity⟩
      have : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      exact (Complex.continuous_ofReal.tendsto 0).comp this
    have c := (D.cont x 0 (show (0 : ℝ) ≤ (0 : ℂ).re from le_rfl)).tendsto.comp l
    have e : (fun n : ℕ => E₁ ((t / 2 ^ n : ℝ) : ℂ) x) = fun _ => 0 := funext all
    change Tendsto (fun n : ℕ => E₁ ((t / 2 ^ n : ℝ) : ℂ) x) atTop _ at c
    rw [e, D.zero] at c
    exact tendsto_nhds_unique c tendsto_const_nhds
  have all : ∀ (c : Fin 4 → ℝ) (hc : w 3 < c 3), c 3 = p 3 → w 0 ≤ c 0 → k (tent c w hw hc) = 0 := fun c hc c3 c0 => by
    -- the tent above `p` at the time `c₀`
    have up : ∀ (c d : Fin 4 → ℝ) (hc : w 3 < c 3) (hd : w 3 < d 3), (∀ i, i ≠ 0 → c i = d i) → c 0 ≤ d 0 → tent d w hw hd = slide (tvec (d 0 - c 0)) (tent c w hw hc) := fun c d hc hd e l => by
      have : d = c + hvec (tvec (d 0 - c 0)) := by
        ext i
        by_cases k : i = 0
        · subst k; simp
        · rw [Pi.add_apply, e i k]
          have : hvec (tvec (d 0 - c 0)) i = 0 := by fin_cases i <;> simp_all [hvec, tvec]
          rw [this, add_zero]
      rw [tent_slide]; congr 1
    set q := Function.update p 0 (c 0) with hq
    have q3 : w 3 < q 3 := by simpa [hq] using h3
    have q0 : q 0 = c 0 := Function.update_self _ _ _
    have kq : k (tent q w hw q3) = 0 := by
      rcases le_total (c 0) (p 0) with l | l
      · have e := up q p q3 h3 (fun i hi => Function.update_of_ne hi _ _) (by rw [q0]; exact l)
        refine inj _ (p 0 - q 0) (by rw [q0]; linarith) ?_
        rw [D.euclid _ (by rw [q0]; linarith) _ (tent_pos hw q3 (by rw [q0]; exact c0)), ← e, kp]
      · have e := up p q h3 q3 (fun i hi => (Function.update_of_ne hi _ _).symm) (by rw [q0]; exact l)
        rw [e, ← D.euclid _ (by rw [q0]; linarith) _ (tent_pos hw h3 h0), kp, map_zero]
    have e : tent c w hw hc = slide ![0, c 1 - p 1, c 2 - p 2] (tent q w hw q3) := by
      rw [tent_slide]; congr 1
      ext i; fin_cases i <;> simp [hvec, hq, c3]
    rw [e, ← D.space _ rfl _ (tent_pos hw q3 (by rw [q0]; exact c0)), kq, map_zero]
  set τ := c 0 + w 0 with hτ
  have e : C (tent c w hw hc) (tent d w hw hd) = C (trefl (trefl (slide (tvec (-τ)) (tent c w hw hc)))) (slide (tvec (-τ)) (tent d w hw hd)) := by rw [trefl_trefl, h.transl]
  rw [e, tent_slide, tent_slide, tent_refl]
  have P1 : w 0 ≤ Function.update (c + hvec (tvec (-τ))) 0 (-(c + hvec (tvec (-τ))) 0) 0 := by simp [hτ]
  have P2 : w 0 ≤ (d + hvec (tvec (-τ))) 0 := by simp [hτ]; linarith
  have := T.inner_one _ _ (tent_pos hw (by simpa using hc) P1) (tent_pos hw (by simpa using hd) P2)
  rw [all _ _ (by simpa using c3) P1, inner_zero_left] at this
  exact_mod_cast this.symm

/-- **No particle at one place: no correlations at this height between separated times.** -/
theorem kill {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (fp : PosT f) {p : Fin 4 → ℝ} (hp : f.1 p ≠ 0) (z : C (trefl f) f ≤ 0) : ∃ η : ℝ, 0 < η ∧ η < p 3 ∧ ∀ a b : HTest, (∀ y, 0 ≤ a.1 y) → (∀ y, 0 ≤ b.1 y) →
    (∀ y, a.1 y ≠ 0 → |y 3 - p 3| ≤ η) → (∀ y, b.1 y ≠ 0 → |y 3 - p 3| ≤ η) → ∀ s t : ℝ, s < t → (∀ y, a.1 y ≠ 0 → y 0 ≤ s) → (∀ y, b.1 y ≠ 0 → t ≤ y 0) → C a b = 0 := by
  have p3 : 0 < p 3 := f.2 (subset_tsupport _ hp)
  have p0 := fp p hp
  have fpp : 0 < f.1 p := lt_of_le_of_ne (f0 p) (Ne.symm hp)
  obtain ⟨δ, d0, hδ⟩ := Metric.continuousAt_iff.1 f.1.continuous.continuousAt (f.1 p / 2) (half_pos fpp)
  set η := min (δ / 2) (min (p 0) (p 3 / 2)) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ δ / 2 := min_le_left _ _
  have η2 : η ≤ p 0 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η < p 3 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  refine ⟨η / 2, by positivity, by linarith, fun a b a0 b0 ha hb s t st as bt => ?_⟩
  -- the width in time
  set τ := min η ((t - s) / 4) with hτ
  have τ0 : 0 < τ := lt_min η0 (by linarith)
  have τ1 : τ ≤ (t - s) / 4 := min_le_right _ _
  set w : Fin 4 → ℝ := ![τ, η, η, η] with hw
  have w0 : ∀ i, 0 < w i := fun i => by fin_cases i <;> simp [hw, τ0, η0]
  have w1 : ∀ i, w i ≤ η := fun i => by fin_cases i <;> simp [hw, hτ]
  have q3 : w 3 < p 3 := η3
  have zt : C (trefl (tent p w w0 q3)) (tent p w w0 q3) = 0 := by
    refine le_antisymm ?_ (h.refl_pos _ (tent_pos w0 q3 ((w1 0).trans η2)))
    have le : ∀ y, (tent p w w0 q3).1 y ≤ ((2 / f.1 p) • f).1 y := fun y => by
      rw [smul_val]
      by_cases k : (tent p w w0 q3).1 y = 0
      · rw [k]; have := f0 y; positivity
      · have k := (tent_ne w0 q3 y).1 k
        have d : dist y p < δ := lt_of_le_of_lt ((dist_pi_le_iff η0.le).2 fun i => by rw [Real.dist_eq]; exact (k i).le.trans (w1 i)) (by linarith)
        have := hδ d
        rw [Real.dist_eq, abs_lt] at this
        have this : -(f.1 p / 2) < f.1 y - f.1 p := this.1
        refine (tent_le w0 q3 y).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ fpp]; linarith
    have := cov_mono h (f := trefl (tent p w w0 q3)) (g := tent p w w0 q3) (f' := trefl ((2 / f.1 p) • f)) (g' := (2 / f.1 p) • f) (fun y => by rw [trefl_val]; exact tent_nn w0 q3 _) (tent_nn w0 q3) (fun y => by rw [trefl_val, trefl_val]; exact le _) le
    rw [trefl_smul, h.smul, smul_r h] at this
    refine this.trans ?_
    have c0 : 0 ≤ 2 / f.1 p := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos c0 (mul_nonpos_of_nonneg_of_nonpos c0 z)
  -- the cover
  let T : (Fin 4 → ℝ) → HTest := fun q => tent (Function.update q 3 (p 3)) w w0 (by rw [Function.update_self]; exact q3)
  have cov : ∀ a : HTest, (∀ y, a.1 y ≠ 0 → |y 3 - p 3| ≤ η / 2) → ∀ A : Set (Fin 4 → ℝ), IsClosed A → (∀ y, a.1 y ≠ 0 → y ∈ A) → ∃ (Q : Finset A) (M : ℝ), 0 ≤ M ∧ ∀ y, a.1 y ≤ M * ∑ q ∈ Q, (T q.1).1 y := fun a ha A cA hA => by
    refine dom_sum (fun q : A => T q.1) (fun q y => tent_nn _ _ _) a fun y hy => ?_
    have yA : y ∈ A := closure_minimal (fun y hy => hA y hy) cA hy
    have y3 : |y 3 - p 3| ≤ η / 2 := closure_minimal (s := Function.support a.1) (t := {y | |y 3 - p 3| ≤ η / 2}) (fun y hy => ha y hy) (isClosed_le (by fun_prop) continuous_const) hy
    refine ⟨⟨y, yA⟩, (tent_ne _ _ _).2 fun i => ?_⟩
    by_cases k : i = 3
    · subst k; rw [Function.update_self]; exact y3.trans_lt (by change η / 2 < η; linarith)
    · rw [Function.update_of_ne k, sub_self, abs_zero]; exact w0 i
  obtain ⟨Q, M, M0, hM⟩ := cov a ha {y | y 0 ≤ s} (isClosed_le (continuous_apply _) continuous_const) as
  obtain ⟨Q', M', M0', hM'⟩ := cov b hb {y | t ≤ y 0} (isClosed_le continuous_const (continuous_apply _)) bt
  have vs : ∀ {A : Set (Fin 4 → ℝ)} (Q : Finset A) y, (∑ q ∈ Q, T q.1).1 y = ∑ q ∈ Q, (T q.1).1 y := fun Q y => by
    classical
    induction Q using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_val, ih]
  refine le_antisymm ?_ (h.pos a b a0 b0)
  refine (cov_mono h (f' := M • ∑ q ∈ Q, T q.1) (g' := M' • ∑ q ∈ Q', T q.1) a0 b0 (fun y => by rw [smul_val, vs]; exact hM y) fun y => by rw [smul_val, vs]; exact hM' y).trans_eq ?_
  rw [h.smul, smul_r h, sum_l h, Finset.sum_eq_zero, mul_zero, mul_zero]
  intro q _
  rw [sum_r h]
  refine Finset.sum_eq_zero fun q' _ => tent_zero h w0 q3 ((w1 0).trans η2) zt _ _ (Function.update_self _ _ _) ?_
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have a := q.2
  have b := q'.2
  change q.1 0 ≤ s at a
  change t ≤ q'.1 0 at b
  have : w 0 = τ := rfl
  rw [this]; linarith

/-! ### Thin slices -/

/-- The slice of `f` where `y₀ N + n₀` is in `(i, i + 2)`. -/
noncomputable def pc (N : ℝ) (n₀ : ℕ) (f : HTest) (i : ℕ) : HTest := mulH (fun y => bmp i (y 0 * N + n₀)) ((bmp_cont i).comp (by fun_prop)) f

omit h in
lemma pc_val (N n₀ f i y) : (pc N n₀ f i).1 y = bmp i (y 0 * N + n₀) * f.1 y := rfl

/-- The sum of the variances of the slices of `f` goes to zero with their thickness. -/
def Thin (C : HTest → HTest → ℝ) : Prop := ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∀ m n₀ : ℕ, ∑ i ∈ Finset.range m, C (pc N n₀ f i) (pc N n₀ f i) ≤ ε

/-- **Every positive test function at positive times gives a particle.** -/
theorem particle_all (lo : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → (∃ y, f.1 y ≠ 0) → 0 < C f f) (th : Thin C) {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (fp : PosT f) (ne : ∃ y, f.1 y ≠ 0) : 0 < C (trefl f) f := by
  by_contra z
  obtain ⟨q, hq⟩ := ne
  obtain ⟨η, η0, η3, sep⟩ := kill h f0 fp hq (not_lt.1 z)
  set F := tent q (fun _ => η) (fun _ => η0) η3 with hF
  have F0 : ∀ y, 0 ≤ F.1 y := tent_nn _ _
  have Fq : F.1 q ≠ 0 := (tent_ne _ _ _).2 fun i => by rw [sub_self, abs_zero]; exact η0
  have Fs : ∀ y, F.1 y ≠ 0 → |y 3 - q 3| ≤ η := fun y hy => ((tent_ne _ _ _).1 hy 3).le
  have Fp : 0 < C F F := lo F F0 ⟨q, Fq⟩
  obtain ⟨N, N0, hN⟩ := th F F0 (C F F / 6) (by positivity)
  obtain ⟨r, r0, fr⟩ := exists_sup F
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (r * N + 1)
  set m := 2 * n₀ with hm
  have small := hN m n₀
  set p := pc N n₀ F with hp
  have pv : ∀ i y, (p i).1 y = bmp i (y 0 * N + n₀) * F.1 y := fun _ _ => rfl
  have p0 : ∀ i y, 0 ≤ (p i).1 y := fun i y => mul_nonneg (bmp_nn i _) (F0 y)
  have valsum : ∀ (s : Finset ℕ) y, (∑ i ∈ s, p i).1 y = ∑ i ∈ s, (p i).1 y := fun s y => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_val, ih]
  have part : F = ∑ i ∈ Finset.range m, p i := ext_val fun y => by
    rw [valsum]
    simp only [pv]
    rw [← Finset.sum_mul, bmp_sum]
    by_cases q : F.1 y = 0
    · rw [q, mul_zero]
    · have a := (norm_le_pi_norm y 0).trans (fr y q).1
      rw [Real.norm_eq_abs, abs_le] at a
      have b1 : -(r * N) ≤ y 0 * N := by nlinarith [a.1]
      have b2 : y 0 * N ≤ r * N := by nlinarith [a.2]
      rw [stp_one (by linarith), stp_zero (by simp only [hm]; push_cast; linarith), sub_zero, one_mul]
  have far : ∀ i j : ℕ, i + 3 ≤ j → C (p i) (p j) = 0 := fun i j hij => by
    have ij : (i : ℝ) + 3 ≤ j := by exact_mod_cast hij
    refine sep (p i) (p j) (p0 i) (p0 j) (fun y hy => Fs y (right_ne_zero_of_mul (show bmp i (y 0 * N + n₀) * F.1 y ≠ 0 from hy))) (fun y hy => Fs y (right_ne_zero_of_mul (show bmp j (y 0 * N + n₀) * F.1 y ≠ 0 from hy)))
      ((i + 2 - n₀) / N) ((j - n₀) / N) (div_lt_div_of_pos_right (by linarith) N0) (fun y hy => ?_) fun y hy => ?_
    · have := (bmp_supp (left_ne_zero_of_mul (show bmp i (y 0 * N + n₀) * F.1 y ≠ 0 from hy))).2
      rw [le_div_iff₀ N0]; linarith
    · have := (bmp_supp (left_ne_zero_of_mul (show bmp j (y 0 * N + n₀) * F.1 y ≠ 0 from hy))).1
      rw [div_le_iff₀ N0]; linarith
  have nn : ∀ i, 0 ≤ C (p i) (p i) / 2 := fun i => by have := h.nonneg (p i); linarith
  have five : C F F ≤ 5 * ∑ i ∈ Finset.range m, C (p i) (p i) := by
    have e : C F F = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, C (p i) (p j) := by
      conv_lhs => rw [part]
      rw [sum_l h]; exact Finset.sum_congr rfl fun i _ => sum_r h _ _ _
    have pr : ∀ i j : ℕ, C (p i) (p j) ≤ if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then (C (p i) (p i) + C (p j) (p j)) / 2 else 0 := fun i j => by
      split_ifs with q
      · exact cov_le h _ _
      · rw [Finset.mem_Icc] at q
        rcases le_total i j with ij | ij
        · exact (far i j (by omega)).le
        · rw [h.symm]; exact (far j i (by omega)).le
    have cnt : ∀ i : ℕ, ∑ j ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p i) (p i) / 2 else 0) ≤ 5 * (C (p i) (p i) / 2) := fun i => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (nn i)
      have : ((Finset.range m).filter fun j : ℕ => (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2).card ≤ (Finset.Icc (-2 : ℤ) 2).card :=
        Finset.card_le_card_of_injOn (fun j : ℕ => (i : ℤ) - j) (fun j hj => (Finset.mem_filter.1 hj).2) fun a _ b _ hab => by simpa using hab
      exact_mod_cast this
    have cnt' : ∀ j : ℕ, ∑ i ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p j) (p j) / 2 else 0) ≤ 5 * (C (p j) (p j) / 2) := fun j => by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (cnt j)
      congr 1
      simp only [Finset.mem_Icc, eq_iff_iff]; omega
    rw [e]
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ((if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p i) (p i) / 2 else 0) + if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p j) (p j) / 2 else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (pr i j).trans (by split_ifs <;> linarith)
      _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p i) (p i) / 2 else 0)
          + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-2 : ℤ) 2 then C (p j) (p j) / 2 else 0) := by
          simp only [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range m, 5 * (C (p i) (p i) / 2) + ∑ j ∈ Finset.range m, 5 * (C (p j) (p j) / 2) := add_le_add (Finset.sum_le_sum fun i _ => cnt i) (Finset.sum_le_sum fun j _ => cnt' j)
      _ = _ := by rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end cov

end RealTime.AdsT
