module

public import DSTriviality.UrsPhi
public import DSTriviality.SrcWalk

/-!
# The mean in a signed source is linear up to a cubic error

`mt` is the mean of `φ_x` in an imaginary source `y ≥ 0`, divided by `i`.  As long as `⟨cos(t(y,φ))⟩ > 0` for `0 ≤ t ≤ 1`:

* `mt_le`: `mt ≤ G (y + λ mt³)`,
* `mean_lin`: for a real source `h` of any sign with `|h| ≤ y`, the mean differs from `G h` by at most `G (λ mt³)`,

where `G` is the two-point function of the same model.  Both follow from the field equation and one comparison argument in the masses, `cmpr`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Src (lin)
open PhiFour

variable {V : Type} [Fintype V] [DecidableEq V] {lam b : V → ℝ} {K : Matrix V V ℝ}

/-! ### Comparison in the masses -/

lemma der_shift {F : (V → ℝ) → ℝ} {t e : V → ℝ} {s d : ℝ} (h : HasDerivAt (fun r : ℝ => F ((t + s • e) + r • e)) d 0) : HasDerivAt (fun r : ℝ => F (t + r • e)) d s := by
  have := HasDerivAt.comp_sub_const (f := fun r : ℝ => F ((t + s • e) + r • e)) s s (by simpa using h)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only; congr 1; rw [add_assoc, ← add_smul]; congr 2; ring

/-- A family with `∂_x E_x ≤ -∑ K E` that decays fast is nonnegative. -/
lemma maxp (hK : EntryNonneg K) {E : (V → ℝ) → V → ℝ} {c S : ℝ} (c0 : 0 < c) (hc : ∀ x, 2 * ∑ z, K x z ≤ c)
    (hE : ∀ t, 0 ≤ t → ∀ x, |E t x| ≤ S * Real.exp (-(c * ∑ i, t i)))
    (hd : ∀ t, 0 ≤ t → ∀ x, ∃ d, HasDerivAt (fun s : ℝ => E (t + s • Pi.single x 1) x) d 0 ∧ d ≤ -∑ z, K x z * E t z) (t : V → ℝ) (ht : 0 ≤ t) (x : V) : 0 ≤ E t x := by
  have S0 : 0 ≤ S := by
    have := (abs_nonneg _).trans (hE t ht x)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have key : ∀ n : ℕ, ∀ t, 0 ≤ t → ∀ x, -(S * (1 / 2) ^ n * Real.exp (-(c * ∑ i, t i))) ≤ E t x := by
    intro n
    induction n with
    | zero => intro t ht x; have := (abs_le.1 (hE t ht x)).1; simpa using this
    | succ n ih =>
      intro t ht x
      set q := S * (1 / 2) ^ n with hq
      have q0 : 0 ≤ q := by positivity
      set T := ∑ i, t i with hT
      have nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ t + s • (Pi.single x 1 : V → ℝ) := fun s hs => add_nonneg ht (smul_nonneg hs (Pi.single_nonneg.2 zero_le_one))
      have sT : ∀ s : ℝ, ∑ i, (t + s • (Pi.single x 1 : V → ℝ)) i = T + s := fun s => by simp [Finset.sum_add_distrib, Pi.single_apply, hT]
      choose! d h1 h2 using fun s (hs : 0 ≤ s) => hd _ (nn s hs) x
      have D : ∀ s, 0 ≤ s → HasDerivAt (fun s : ℝ => E (t + s • Pi.single x 1) x) (d s) s := fun s hs => der_shift (F := fun t => E t x) (h1 s hs)
      have B : ∀ s, 0 ≤ s → d s ≤ c / 2 * q * Real.exp (-(c * (T + s))) := fun s hs => by
        refine (h2 s hs).trans ?_
        rw [← sum_neg_distrib]
        have e0 := (Real.exp_pos (-(c * (T + s)))).le
        calc _ ≤ ∑ z, K x z * (q * Real.exp (-(c * (T + s)))) := sum_le_sum fun z _ => by
              have := ih _ (nn s hs) z; rw [sT] at this
              rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) (hK x z)
          _ = (∑ z, K x z) * (q * Real.exp (-(c * (T + s)))) := (sum_mul _ _ _).symm
          _ ≤ c / 2 * (q * Real.exp (-(c * (T + s)))) := mul_le_mul_of_nonneg_right (by have := hc x; linarith) (mul_nonneg q0 e0)
          _ = _ := by ring
      have De : ∀ s, HasDerivAt (fun s : ℝ => q / 2 * Real.exp (-(c * (T + s)))) (-(c / 2 * q * Real.exp (-(c * (T + s))))) s := fun s => by
        have : HasDerivAt (fun s : ℝ => -(c * (T + s))) (-c) s := (((hasDerivAt_id s).const_add T).const_mul c).neg.congr_deriv (by simp)
        exact (this.exp.const_mul (q / 2)).congr_deriv (by ring)
      have an : AntitoneOn (fun s : ℝ => E (t + s • Pi.single x 1) x + q / 2 * Real.exp (-(c * (T + s)))) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => ((D s hs).add (De s)).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_ <;> rw [interior_Ici] at hs <;> have hs := (Set.mem_Ioi.1 hs).le
        · exact ((D s hs).add (De s)).differentiableAt.differentiableWithinAt
        · have e := ((D s hs).add (De s)).deriv
          have := B s hs
          exact e.trans_le (by linarith)
      have ex : Tendsto (fun s : ℝ => Real.exp (-(c * (T + s)))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ T tendsto_id).const_mul_atTop c0)
      have li : Tendsto (fun s : ℝ => E (t + s • Pi.single x 1) x + q / 2 * Real.exp (-(c * (T + s)))) atTop (𝓝 0) := by
        have a : Tendsto (fun s : ℝ => E (t + s • Pi.single x 1) x) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using ex.const_mul S)
          filter_upwards [eventually_ge_atTop 0] with s hs
          have := hE _ (nn s hs) x; rwa [sT] at this
        simpa using a.add (ex.const_mul (q / 2))
      have f : 0 ≤ E t x + q / 2 * Real.exp (-(c * T)) := by
        refine le_of_tendsto li ?_
        filter_upwards [eventually_ge_atTop 0] with s hs
        simpa using an (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
      rw [pow_succ, ← mul_assoc, ← hq]
      linarith
  have li : Tendsto (fun n : ℕ => -(S * (1 / 2) ^ n * Real.exp (-(c * ∑ i, t i)))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul S).mul_const (Real.exp (-(c * ∑ i, t i)))
    simpa using this.neg
  exact le_of_tendsto li (Eventually.of_forall fun n => key n t ht x)

/-! ### Derivatives in the masses -/

section
variable (hl : ∀ i, 0 < lam i)
include hl

lemma wI_d (b : V → ℝ) (x : V) {p : (V → ℝ) → ℝ} (tp : Tame p) : HasDerivAt (fun s : ℝ => wI lam (shb lam b (s • Pi.single x 1)) K p) (-(lam x * wI lam b K fun φ => φ x ^ 2 * p φ)) 0 := by
  have e : ∀ s : ℝ, s • (Pi.single x 1 : V → ℝ) = Pi.single x s := fun s => by ext i; by_cases h : i = x <;> [(subst h; simp); simp [h]]
  have := integral_deriv (b := b) hl K (Matrix.diagonal (Pi.single x (-(2 * lam x)))) tp 0
  simp only [← weight_shift, pair_shift] at this
  simp only [e]
  refine this.congr_deriv ?_
  have z : shb lam b (Pi.single x 0) = b := by ext i; simp [shb]
  unfold wI
  rw [z, ← integral_const_mul, ← integral_neg]
  congr 1; ext φ; ring

/-- The field equation for quotients: the derivative of `⟨φ_x p⟩ / ⟨q⟩` in the mass at `x`, if `∂_x p = y_x q`. -/
lemma quo_d (sK : K.IsSymm) (b : V → ℝ) (x : V) {y : V → ℝ} {p q : (V → ℝ) → ℝ} (tp : Tame p) (tq : Tame q) (hp : ∀ φ, HasLineDerivAt ℝ p (y x * q φ) φ (Pi.single x 1)) (q0 : wI lam b K q ≠ 0) :
    HasDerivAt (fun s : ℝ => wI lam (shb lam b (s • Pi.single x 1)) K (fun φ => φ x * p φ) / wI lam (shb lam b (s • Pi.single x 1)) K q)
      ((b x + lam x * (wI lam b K (fun φ => φ x ^ 2 * q φ) / wI lam b K q)) * (wI lam b K (fun φ => φ x * p φ) / wI lam b K q) - y x - ∑ z, K x z * (wI lam b K (fun φ => φ z * p φ) / wI lam b K q)) 0 := by
  have z : shb lam b ((0 : ℝ) • Pi.single x 1) = b := by ext i; simp [shb]
  have sd := schwinger hl sK b x tp ((Tame.const (y x)).mul tq) hp
  have e : wI lam b K (fun φ => y x * q φ) = y x * wI lam b K q := by unfold wI; rw [← integral_const_mul]; congr 1; ext φ; ring
  rw [e] at sd
  refine ((wI_d (K := K) hl b x ((Tame.coord x).mul tp)).div (wI_d (K := K) hl b x tq) (by rwa [z])).congr_deriv ?_
  rw [z]
  have s : ∑ z, K x z * (wI lam b K (fun φ => φ z * p φ) / wI lam b K q) = (∑ z, K x z * wI lam b K (fun φ => φ z * p φ)) / wI lam b K q := by
    rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [s]
  have r : wI lam b K (fun φ => φ x ^ 2 * (φ x * p φ)) * lam x = y x * wI lam b K q + ∑ z, K x z * wI lam b K (fun φ => φ z * p φ) - b x * wI lam b K (fun φ => φ x * p φ) := by linarith
  set A := wI lam b K fun φ => φ x ^ 2 * (φ x * p φ)
  field_simp
  linear_combination (-(wI lam b K q)) * r

/-- **Comparison.** -/
theorem cmpr (hK : EntryNonneg K) (b : V → ℝ) {D : (V → ℝ) → V → ℝ} {C : ℝ} (hD : ∀ t, 0 ≤ t → ∀ x, |D t x| ≤ C)
    (hd : ∀ t, 0 ≤ t → ∀ x, ∃ d, HasDerivAt (fun s : ℝ => D (t + s • Pi.single x 1) x) d 0 ∧
      d ≤ (shb lam b t x + lam x * (wI lam (shb lam b t) K (fun φ => φ x ^ 2 * 1) / wI lam (shb lam b t) K fun _ => 1)) * D t x - ∑ z, K x z * D t z) (x : V) : 0 ≤ D 0 x := by
  have P := fun t => wI_one_pos hl (shb lam b t) K
  have S0 : 0 ≤ ∑ x, ∑ z, K x z := sum_nonneg fun x _ => sum_nonneg fun z _ => hK x z
  set c := 2 * (∑ x, ∑ z, K x z) + 1 with hc
  obtain ⟨L, L0, hL⟩ := loc_le hl b c
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hD 0 le_rfl x)
  have := maxp hK (E := fun t x => loc lam b t * wI lam (shb lam b t) K (fun _ => 1) * D t x) (c := c) (S := L * wI lam b K (fun _ => 1) * C) (by positivity)
    (fun x => by have := single_le_sum (f := fun x => ∑ z, K x z) (fun x _ => sum_nonneg fun z _ => hK x z) (mem_univ x); have this : ∑ z, K x z ≤ ∑ x, ∑ z, K x z := this; linarith)
    (fun t ht x => by
      have a := wI_abs_le (J := K) hl b ht (Tame.const 1)
      simp only [abs_one] at a
      rw [abs_mul, abs_mul, abs_of_pos (loc_pos _ _ _)]
      calc _ ≤ L * Real.exp (-(c * ∑ i, t i)) * wI lam b K (fun _ => 1) * C := by
            refine mul_le_mul (mul_le_mul (hL t) a (abs_nonneg _) (mul_nonneg L0 (Real.exp_pos _).le)) (hD t ht x) (abs_nonneg _) ?_
            exact mul_nonneg (mul_nonneg L0 (Real.exp_pos _).le) (wI_one_pos hl b K).le
        _ = _ := by ring)
    (fun t ht x => by
      obtain ⟨d, h1, h2⟩ := hd t ht x
      have z : shb lam (shb lam b t) ((0 : ℝ) • Pi.single x 1) = shb lam b t := by ext i; simp [shb]
      have z' : t + (0 : ℝ) • (Pi.single x 1 : V → ℝ) = t := by simp
      have dL : HasDerivAt (fun s : ℝ => loc lam b (t + s • Pi.single x 1)) (-(shb lam b t x) * loc lam b t) 0 := by
        have e : ∀ s : ℝ, loc lam b (t + s • Pi.single x 1) = loc lam b t * Real.exp (-(lam x * s ^ 2 + shb lam b t x * s)) := fun s => by
          rw [loc_add, show s • (Pi.single x 1 : V → ℝ) = Pi.single x s from by ext i; by_cases h : i = x <;> [(subst h; simp); simp [h]], loc_single]
        simp only [e]
        have : HasDerivAt (fun s : ℝ => -(lam x * s ^ 2 + shb lam b t x * s)) (-(shb lam b t x)) 0 :=
          (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (lam x)).add ((hasDerivAt_id (0 : ℝ)).const_mul (shb lam b t x))).neg.congr_deriv (by simp)
        exact (this.exp.const_mul (loc lam b t)).congr_deriv (by simp; ring)
      have dW : HasDerivAt (fun s : ℝ => wI lam (shb lam b (t + s • Pi.single x 1)) K fun _ => 1) (-(lam x * wI lam (shb lam b t) K fun φ => φ x ^ 2 * 1)) 0 := by
        simp only [shb_add]; exact wI_d hl _ x (Tame.const 1)
      refine ⟨_, (dL.mul dW).mul h1, ?_⟩
      simp only [z', Pi.mul_apply]
      have p := (P t).ne'
      have w : 0 < loc lam b t * wI lam (shb lam b t) K fun _ => 1 := mul_pos (loc_pos _ _ _) (P t)
      have := mul_le_mul_of_nonneg_left h2 w.le
      have e : -∑ z, K x z * (loc lam b t * wI lam (shb lam b t) K (fun _ => 1) * D t z) = -(loc lam b t * wI lam (shb lam b t) K (fun _ => 1) * ∑ z, K x z * D t z) := by
        rw [mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [e]
      have e2 : loc lam b t * wI lam (shb lam b t) K (fun _ => 1) * (lam x * (wI lam (shb lam b t) K (fun φ => φ x ^ 2 * 1) / wI lam (shb lam b t) K fun _ => 1)) = loc lam b t * (lam x * wI lam (shb lam b t) K (fun φ => φ x ^ 2 * 1)) := by
        field_simp
      nlinarith [this, e2, congrArg (· * D t x) e2]) 0 le_rfl x
  have z : shb lam b 0 = b := by ext i; simp [shb]
  refine nonneg_of_mul_nonneg_right this (mul_pos (loc_pos _ _ _) (P 0))
end

/-! ### The facts at one value of the masses -/

lemma nonneg_der {F : ℝ → ℝ} {d : ℝ} (h : HasDerivAt F d 0) (h0 : F 0 = 0) (hF : ∀ s, 0 ≤ s → 0 ≤ F s) : 0 ≤ d := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun s hs => ne_of_gt (Set.mem_Ioi.1 hs))
  refine ge_of_tendsto this ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  rw [slope_def_field, h0]
  exact div_nonneg (by have := hF s hs.le; linarith) (by linarith)

lemma tm_tame {f : (V → ℝ) → ℝ} (h : Spin.Tm nsq f) : Tame f := ⟨h.1, let ⟨C, c, C0, _, hC⟩ := h.2; ⟨C, c, C0, hC⟩⟩
lemma tame_cos (y : V → ℝ) : Tame fun φ => Real.cos (lin y φ) := tm_tame (gd_cos1 y).2
lemma tame_sin (y : V → ℝ) : Tame fun φ => Real.sin (lin y φ) := tm_tame (gd_sin y).2
lemma tame_ex (h : V → ℝ) : Tame fun φ => Real.exp (lin h φ) := tm_tame (gd_exp h).2

lemma lin_one (x : V) : lin (Pi.single x (1 : ℝ)) = fun φ => φ x := by ext φ; unfold Src.lin; simp [Pi.single_apply]
lemma lin_smul (s : ℝ) (y φ : V → ℝ) : lin (s • y) φ = s * lin y φ := by unfold Src.lin; rw [mul_sum]; exact sum_congr rfl fun _ _ => by simp [mul_assoc]

/-- The mean in the source `i y`, divided by `i`. -/
noncomputable def mt (lam b : V → ℝ) (K : Matrix V V ℝ) (y : V → ℝ) (x : V) : ℝ := wI lam b K (fun φ => φ x * Real.sin (lin y φ)) / wI lam b K fun φ => Real.cos (lin y φ)
/-- The mean in the source `h`. -/
noncomputable def Mh (lam b : V → ℝ) (K : Matrix V V ℝ) (h : V → ℝ) (x : V) : ℝ := wI lam b K (fun φ => φ x * Real.exp (lin h φ)) / wI lam b K fun φ => Real.exp (lin h φ)
/-- `⟨φ_x² q⟩ / ⟨q⟩`. -/
noncomputable def Tq (lam b : V → ℝ) (K : Matrix V V ℝ) (q : (V → ℝ) → ℝ) (x : V) : ℝ := wI lam b K (fun φ => φ x ^ 2 * q φ) / wI lam b K q

section
variable (hl : ∀ i, 0 < lam i) (hK : EntryNonneg K) (sK : K.IsSymm) {y h : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (hh : ∀ x, |h x| ≤ y x)
include hl

lemma rat (b : V → ℝ) (p q : (V → ℝ) → ℝ) : avg lam b K p / avg lam b K q = wI lam b K p / wI lam b K q := by
  rw [avg_eq, avg_eq, div_div_div_cancel_right₀ (wI_one_pos hl b K).ne']

lemma avg_d (b : V → ℝ) (x : V) {p : (V → ℝ) → ℝ} (tp : Tame p) : HasDerivAt (fun s : ℝ => avg lam (shb lam b (s • Pi.single x 1)) K p)
    (-(lam x * (avg lam b K (fun φ => φ x ^ 2 * p φ) - avg lam b K (fun φ => φ x ^ 2 * 1) * avg lam b K p))) 0 := by
  have z : shb lam b ((0 : ℝ) • Pi.single x 1) = b := by ext i; simp [shb]
  have p1 := (wI_one_pos hl b K).ne'
  simp only [avg_eq]
  refine ((wI_d (K := K) hl b x tp).div (wI_d (K := K) hl b x (Tame.const 1)) (by rwa [z])).congr_deriv ?_
  rw [z]; field_simp; ring

include hK sK y0

lemma cmp_t {t : V → ℝ} (ht : 0 ≤ t) (hh : ∀ x, |h x| ≤ y x) (P : Pos (avg lam b K) y) : Cmp (avg lam (shb lam b t) K) (avg lam b K) y h :=
  cmp_avg hl b hK sK (t := fun x => 2 * lam x * t x) (fun x => mul_nonneg (mul_nonneg two_pos.le (hl x).le) (ht x)) y0 hh P

lemma pos_shift {t : V → ℝ} (ht : 0 ≤ t) (P : Pos (avg lam b K) y) : Pos (avg lam (shb lam b t) K) y := fun s s0 s1 => by
  have := (cmp_t (h := 0) hl hK sK (y := s • y) (fun x => mul_nonneg s0 (y0 x)) ht (fun x => by simpa using mul_nonneg s0 (y0 x)) fun r r0 r1 => by
    simp only [lin_smul, ← mul_assoc]; exact P _ (mul_nonneg r0 s0) (mul_le_one₀ r1 s0 s1)).pos
  simpa only [lin_smul] using this

lemma cos_pos (P : Pos (avg lam b K) y) : 0 < wI lam b K fun φ => Real.cos (lin y φ) := by
  have := P 1 zero_le_one le_rfl
  simp only [one_mul, avg_eq] at this
  exact (div_pos_iff_of_pos_right (wI_one_pos hl b K)).1 this

omit hK sK y0 in
lemma exp_p (b h : V → ℝ) : 0 < wI lam b K fun φ => Real.exp (lin h φ) := by
  have := Zs_pos (b := b) (K := K) (h := h) hl 1
  simpa only [Zs, one_mul, wI] using this

lemma mt_mono {t : V → ℝ} (ht : 0 ≤ t) (P : Pos (avg lam b K) y) (x : V) : mt lam (shb lam b t) K y x ≤ mt lam b K y x := by
  have := (abs_nonneg _).trans ((cmp_t (h := 0) hl hK sK y0 ht (fun x => by simpa using y0 x) P).diff (Pi.single x 1) (fun z => by by_cases e : z = x <;> [(subst e; simp); simp [e]]))
  simp only [lin_one, rat hl] at this
  exact sub_nonneg.1 this

include hh in
lemma Mh_le (P : Pos (avg lam b K) y) (x : V) : |Mh lam b K h x| ≤ mt lam b K y x := by
  have := (cmp_t hl hK sK y0 (t := 0) le_rfl hh P).mean (Pi.single x 1) fun z => by by_cases e : z = x <;> [(subst e; simp); simp [e]]
  have p1 := wI_one_pos hl b K
  have c := cos_pos hl hK sK y0 P
  have e := exp_p (K := K) hl b h
  simp only [lin_one, avg_eq, abs_div, abs_of_pos p1] at this
  unfold Mh mt
  rw [abs_div, abs_of_pos e, div_le_div_iff₀ e c]
  have t2 := mul_le_mul_of_nonneg_right this (mul_pos p1 p1).le
  field_simp at t2
  linarith

lemma mt_nonneg (P : Pos (avg lam b K) y) (x : V) : 0 ≤ mt lam b K y x := (abs_nonneg _).trans (Mh_le hl hK sK y0 (h := y) (fun x => (abs_of_nonneg (y0 x)).le) P x)

lemma var_le (P : Pos (avg lam b K) y) (x : V) : Tq lam b K (fun _ => 1) x - Tq lam b K (fun φ => Real.cos (lin y φ)) x ≤ mt lam b K y x ^ 2 := by
  have nn : ∀ z, 0 ≤ (Pi.single x 1 : V → ℝ) z := fun z => by by_cases e : z = x <;> [(subst e; simp); simp [e]]
  have := (cmp_t (h := y) hl hK sK y0 (t := 0) le_rfl (fun x => (abs_of_nonneg (y0 x)).le) P).two (Pi.single x 1) (Pi.single x 1) nn nn
  simp only [lin_one, rat hl] at this
  rw [avg_eq] at this
  unfold mt Tq
  simp only [sq, mul_one]
  linarith

include hh in
lemma T_near (P : Pos (avg lam b K) y) (x : V) : |Tq lam b K (fun φ => Real.exp (lin h φ)) x - Tq lam b K (fun _ => 1) x| ≤ Tq lam b K (fun _ => 1) x - Tq lam b K (fun φ => Real.cos (lin y φ)) x := by
  have z : shb lam b ((0 : ℝ) • Pi.single x 1) = b := by ext i; simp [shb]
  have dc := avg_d (K := K) hl b x (tame_cos y)
  have de := avg_d (K := K) hl b x (tame_ex h)
  have nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ s • (Pi.single x 1 : V → ℝ) := fun s hs => smul_nonneg hs (Pi.single_nonneg.2 zero_le_one)
  have C := fun s (hs : (0 : ℝ) ≤ s) => cmp_t hl hK sK y0 (nn s hs) hh P
  have h1 := nonneg_der ((dc.mul_const (avg lam b K fun φ => Real.exp (lin h φ))).sub (de.mul_const (avg lam b K fun φ => Real.cos (lin y φ)))) (by simp only [Pi.sub_apply, z]; ring)
    fun s hs => sub_nonneg.2 (C s hs).r1
  have h2 := nonneg_der ((dc.mul de).sub_const ((avg lam b K fun φ => Real.exp (lin h φ)) * avg lam b K fun φ => Real.cos (lin y φ))) (by simp only [Pi.mul_apply, z]; ring)
    fun s hs => sub_nonneg.2 (C s hs).r2
  rw [z] at h2
  have p1 := wI_one_pos hl b K
  have c : 0 < avg lam b K fun φ => Real.cos (lin y φ) := by rw [avg_eq]; exact div_pos (cos_pos hl hK sK y0 P) p1
  have e : 0 < avg lam b K fun φ => Real.exp (lin h φ) := by rw [avg_eq]; exact div_pos (exp_p hl b h) p1
  have T : ∀ q, Tq lam b K q x = avg lam b K (fun φ => φ x ^ 2 * q φ) / avg lam b K q := fun q => (rat hl b _ _).symm
  rw [T, T, T, avg_one hl, div_one]
  set S := avg lam b K fun φ => φ x ^ 2 * 1
  set ac := avg lam b K fun φ => Real.cos (lin y φ)
  set ae := avg lam b K fun φ => Real.exp (lin h φ)
  set A := avg lam b K fun φ => φ x ^ 2 * Real.cos (lin y φ)
  set B := avg lam b K fun φ => φ x ^ 2 * Real.exp (lin h φ)
  have L := hl x
  have k1 : 0 ≤ B * ac - A * ae := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ lam x * (B * ac - A * ae)) L
  have k2 : 0 ≤ 2 * S * ac * ae - A * ae - B * ac := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ lam x * (2 * S * ac * ae - A * ae - B * ac)) L
  have e1 : B / ae - A / ac = (B * ac - A * ae) / (ae * ac) := by field_simp
  have e2 : 2 * S - A / ac - B / ae = (2 * S * ac * ae - A * ae - B * ac) / (ae * ac) := by field_simp
  have q1 := div_nonneg k1 (mul_pos e c).le
  have q2 := div_nonneg k2 (mul_pos e c).le
  rw [abs_le]; constructor <;> linarith

/-! ### The two bounds -/

omit hK sK y0 in
/-- `∑ G g` as a quotient. -/
lemma Gg (b g : V → ℝ) (x : V) : ∑ z, PhiFour.S2 lam b K x z * g z = wI lam b K (fun φ => φ x * lin g φ) / wI lam b K fun _ => 1 := by
  unfold PhiFour.S2
  simp only [avg_eq, div_mul_eq_mul_div]
  rw [← sum_div]; congr 1
  unfold wI Src.lin
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun z _ => (tame_int hl K ((Tame.coord x).mul (.coord z))).mul_const _]
  congr 1; ext φ; rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring

omit hl hK sK y0 in
lemma line_lin (g : V → ℝ) (x : V) (φ : V → ℝ) : HasLineDerivAt ℝ (lin g) (g x) φ (Pi.single x 1) := by
  unfold HasLineDerivAt
  have e : ∀ t : ℝ, lin g (φ + t • Pi.single x 1) = lin g φ + t * g x := fun t => by
    unfold Src.lin
    simp only [single_at, mul_add, sum_add_distrib]
    congr 1; simp; ring
  simp only [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add (lin g φ)

omit hK y0 in
lemma G_d (b g : V → ℝ) (x : V) : HasDerivAt (fun s : ℝ => ∑ z, PhiFour.S2 lam (shb lam b (s • Pi.single x 1)) K x z * g z)
    ((b x + lam x * Tq lam b K (fun _ => 1) x) * (∑ z, PhiFour.S2 lam b K x z * g z) - g x - ∑ w, K x w * ∑ z, PhiFour.S2 lam b K w z * g z) 0 := by
  simp only [Gg hl]
  exact quo_d hl sK b x (tame_ln g) (Tame.const 1) (fun φ => by simpa using line_lin g x φ) (wI_one_pos hl b K).ne'

lemma mt_d (P : Pos (avg lam b K) y) (x : V) : HasDerivAt (fun s : ℝ => mt lam (shb lam b (s • Pi.single x 1)) K y x)
    ((b x + lam x * Tq lam b K (fun φ => Real.cos (lin y φ)) x) * mt lam b K y x - y x - ∑ z, K x z * mt lam b K y z) 0 :=
  quo_d hl sK b x (tame_sin y) (tame_cos y) (fun φ => by
    have := (line_lin y x φ); unfold HasLineDerivAt at this ⊢
    exact this.sin.congr_deriv (by simp; ring)) (cos_pos hl hK sK y0 P).ne'

omit hK y0 in
lemma Mh_d (b h : V → ℝ) (x : V) : HasDerivAt (fun s : ℝ => Mh lam (shb lam b (s • Pi.single x 1)) K h x)
    ((b x + lam x * Tq lam b K (fun φ => Real.exp (lin h φ)) x) * Mh lam b K h x - h x - ∑ z, K x z * Mh lam b K h z) 0 :=
  quo_d hl sK b x (tame_ex h) (tame_ex h) (fun φ => by
    have := (line_lin h x φ); unfold HasLineDerivAt at this ⊢
    exact this.exp.congr_deriv (by simp; ring)) (exp_p hl b h).ne'

lemma G_bd {t : V → ℝ} (ht : 0 ≤ t) (g : V → ℝ) (x : V) : |∑ z, PhiFour.S2 lam (shb lam b t) K x z * g z| ≤ ∑ x, ∑ z, PhiFour.S2 lam b K x z * |g z| := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => ?_).trans (single_le_sum (f := fun x => ∑ z, PhiFour.S2 lam b K x z * |g z|) (fun x _ => sum_nonneg fun z _ => mul_nonneg (S2_nonneg hl hK x z) (abs_nonneg _)) (mem_univ x)))
  rw [abs_mul, abs_of_nonneg (S2_nonneg hl hK x z)]
  exact mul_le_mul_of_nonneg_right (S2_shb_le hl hK sK b ht x z) (abs_nonneg _)

/-- **The mean in an imaginary source.** -/
theorem mt_le (P : Pos (avg lam b K) y) (x : V) : mt lam b K y x ≤ ∑ z, PhiFour.S2 lam b K x z * (y z + lam z * mt lam b K y z ^ 3) := by
  set g := fun z => y z + lam z * mt lam b K y z ^ 3 with hg
  have z : shb lam b 0 = b := by ext i; simp [shb]
  have M0 := mt_nonneg hl hK sK y0 P
  have := cmpr (K := K) hl hK b (D := fun t x => ∑ z, PhiFour.S2 lam (shb lam b t) K x z * g z - mt lam (shb lam b t) K y x)
    (C := ∑ x, ∑ z, PhiFour.S2 lam b K x z * |g z| + ∑ x, mt lam b K y x) (fun t ht x => by
      refine (abs_sub _ _).trans (add_le_add (G_bd hl hK sK y0 ht g x) ?_)
      rw [abs_of_nonneg (mt_nonneg hl hK sK y0 (pos_shift hl hK sK y0 ht P) x)]
      exact (mt_mono hl hK sK y0 ht P x).trans (single_le_sum (fun x _ => M0 x) (mem_univ x))) (fun t ht x => by
      have P' := pos_shift hl hK sK y0 ht P
      have d := (G_d (K := K) hl sK (shb lam b t) g x).sub (mt_d hl hK sK y0 P' x)
      refine ⟨_, d.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [shb_add]; rfl), ?_⟩
      have v := var_le hl hK sK y0 P' x
      have m0 := mt_nonneg hl hK sK y0 P' x
      have m1 := mt_mono hl hK sK y0 ht P x
      change _ ≤ (shb lam b t x + lam x * Tq lam (shb lam b t) K (fun _ => 1) x) * _ - _
      simp only [mul_sub, sum_sub_distrib]
      have k : (Tq lam (shb lam b t) K (fun _ => 1) x - Tq lam (shb lam b t) K (fun φ => Real.cos (lin y φ)) x) * mt lam (shb lam b t) K y x ≤ mt lam b K y x ^ 3 :=
        (mul_le_mul_of_nonneg_right v m0).trans (by rw [← pow_succ]; exact pow_le_pow_left₀ m0 m1 3)
      have k' := mul_le_mul_of_nonneg_left k (hl x).le
      simp only [hg]
      linarith) x
  rw [z] at this
  linarith

include hh in
/-- **The mean in a signed source.** -/
theorem mean_lin (P : Pos (avg lam b K) y) (x : V) : |Mh lam b K h x - ∑ z, PhiFour.S2 lam b K x z * h z| ≤ ∑ z, PhiFour.S2 lam b K x z * (lam z * mt lam b K y z ^ 3) := by
  set g := fun z => lam z * mt lam b K y z ^ 3 with hg
  have z : shb lam b 0 = b := by ext i; simp [shb]
  have M0 := mt_nonneg hl hK sK y0 P
  have key : ∀ e : ℝ, |e| = 1 → 0 ≤ ∑ z, PhiFour.S2 lam b K x z * g z - e * (Mh lam b K h x - ∑ z, PhiFour.S2 lam b K x z * h z) := fun e he => by
    have := cmpr (K := K) hl hK b (D := fun t x => ∑ z, PhiFour.S2 lam (shb lam b t) K x z * g z - e * (Mh lam (shb lam b t) K h x - ∑ z, PhiFour.S2 lam (shb lam b t) K x z * h z))
      (C := ∑ x, ∑ z, PhiFour.S2 lam b K x z * |g z| + (∑ x, mt lam b K y x + ∑ x, ∑ z, PhiFour.S2 lam b K x z * |h z|)) (fun t ht x => by
        refine (abs_sub _ _).trans (add_le_add (G_bd hl hK sK y0 ht g x) ?_)
        rw [abs_mul, he, one_mul]
        refine (abs_sub _ _).trans (add_le_add ?_ (G_bd hl hK sK y0 ht h x))
        exact (Mh_le hl hK sK y0 hh (pos_shift hl hK sK y0 ht P) x).trans ((mt_mono hl hK sK y0 ht P x).trans (single_le_sum (fun x _ => M0 x) (mem_univ x)))) (fun t ht x => by
        have P' := pos_shift hl hK sK y0 ht P
        have d := (G_d (K := K) hl sK (shb lam b t) g x).sub (((Mh_d (K := K) hl sK (shb lam b t) h x).sub (G_d (K := K) hl sK (shb lam b t) h x)).const_mul e)
        refine ⟨_, d.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [shb_add]; rfl), ?_⟩
        have v := (T_near hl hK sK y0 hh P' x).trans (var_le hl hK sK y0 P' x)
        have m := Mh_le hl hK sK y0 hh P' x
        have m0 := mt_nonneg hl hK sK y0 P' x
        have m1 := mt_mono hl hK sK y0 ht P x
        change _ ≤ (shb lam b t x + lam x * Tq lam (shb lam b t) K (fun _ => 1) x) * _ - _
        have s : ∑ w, K x w * (∑ z, PhiFour.S2 lam (shb lam b t) K w z * g z - e * (Mh lam (shb lam b t) K h w - ∑ z, PhiFour.S2 lam (shb lam b t) K w z * h z))
            = ∑ w, K x w * ∑ z, PhiFour.S2 lam (shb lam b t) K w z * g z - e * (∑ w, K x w * Mh lam (shb lam b t) K h w - ∑ w, K x w * ∑ z, PhiFour.S2 lam (shb lam b t) K w z * h z) := by
          rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [s]
        have k : -(e * ((Tq lam (shb lam b t) K (fun φ => Real.exp (lin h φ)) x - Tq lam (shb lam b t) K (fun _ => 1) x) * Mh lam (shb lam b t) K h x)) ≤ mt lam b K y x ^ 3 := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, abs_mul, he, one_mul]
          refine (mul_le_mul v m (abs_nonneg _) (sq_nonneg _)).trans ?_
          rw [← pow_succ]; exact pow_le_pow_left₀ m0 m1 3
        have k' := mul_le_mul_of_nonneg_left k (hl x).le
        simp only [hg] at *
        linarith) x
    rwa [z] at this
  have a := key 1 (by simp)
  have b := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith

end

end DSTriviality.Urs
