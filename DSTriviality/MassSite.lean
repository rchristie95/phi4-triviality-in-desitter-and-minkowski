module

public import DSTriviality.PhiMoments
public import DSTriviality.WalkRep
public import DSTriviality.Griffiths4

/-!
# A moment inequality for the `φ⁴` single-site law

For two independent spins `s, t` with the law `nphi l m` let `u = s + t` and `v = s - t`.  With `F(s) = 4 l s⁴ + (m - σ) s²` all moments `E[(F(s) - F(t)) u^p v^q]` are non-negative
if `σ > 0` is small, uniformly for `|m| ≤ M`.  The proof uses two integrations by parts and the inequality of Cauchy and Schwarz.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace DSTriviality.GS

open PhiFour

section two
variable {l m : ℝ}

/-- Moments of the sum and the difference of two independent spins. -/
noncomputable def I2 (l m : ℝ) (p q : ℕ) : ℝ := wI (fun _ : Fin 2 => 4 * l) (fun _ => m) 0 fun φ => (φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ q

lemma tame_sub {ι : Type*} [Fintype ι] {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) : Tame fun φ => p φ - q φ := by
  classical
  have := Tame.add hp ((Tame.const (-1)).mul hq)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

lemma tame_pw {ι : Type*} [Fintype ι] {p : (ι → ℝ) → ℝ} (hp : Tame p) (n : ℕ) : Tame fun φ => p φ ^ n := by
  induction n with
  | zero => simpa using Tame.const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

lemma tame_uv (p q : ℕ) : Tame fun φ : Fin 2 → ℝ => (φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ q :=
  (tame_pw (Tame.add (.coord 0) (.coord 1)) p).mul (tame_pw (tame_sub (.coord 0) (.coord 1)) q)

lemma wI_add (hl : 0 < l) {p q : (Fin 2 → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) (a b : ℝ) :
    wI (fun _ : Fin 2 => 4 * l) (fun _ => m) 0 (fun φ => a * p φ + b * q φ) = a * wI (fun _ => 4 * l) (fun _ => m) 0 p + b * wI (fun _ => 4 * l) (fun _ => m) 0 q := by
  have h : ∀ _ : Fin 2, 0 < 4 * l := fun _ => by positivity
  unfold wI
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((tame_int h 0 hp).const_mul a) ((tame_int h 0 hq).const_mul b)]
  exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; ring)

/-- The two equations of integration by parts, for the sum and for the difference. -/
lemma ibp_uv (hl : 0 < l) (a b : ℕ) :
    l * I2 l m (a + 4) b + 3 * l * I2 l m (a + 2) (b + 2) + m * I2 l m (a + 2) b = 2 * (a + 1) * I2 l m a b ∧
    3 * l * I2 l m (a + 2) (b + 2) + l * I2 l m a (b + 4) + m * I2 l m a (b + 2) = 2 * (b + 1) * I2 l m a b := by
  have h : ∀ _ : Fin 2, 0 < 4 * l := fun _ => by positivity
  have S : ∀ (x : Fin 2) (p q : ℕ), _ := fun x p q => schwinger (lam := fun _ : Fin 2 => 4 * l) (J := 0) h (by simp [Matrix.IsSymm]) (fun _ => m) x (tame_uv p q)
    (p' := fun φ => p * ((φ 0 + φ 1) ^ (p - 1) * (φ 0 - φ 1) ^ q) + (if x = 0 then (1 : ℝ) else -1) * q * ((φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ (q - 1)))
    (Tame.add ((Tame.const _).mul (tame_uv _ _)) ((Tame.const _).mul (tame_uv _ _))) fun φ => by
      unfold HasLineDerivAt
      simp only [single_at]
      have c : ∀ i, HasDerivAt (fun t : ℝ => φ i + t * (if i = x then 1 else 0)) (if i = x then 1 else 0) 0 := fun i =>
        (((hasDerivAt_id (0:ℝ)).mul_const (if i = x then (1:ℝ) else 0)).const_add (φ i)).congr_deriv (by simp)
      refine ((((c 0).add (c 1)).pow p).mul (((c 0).sub (c 1)).pow q)).congr_deriv ?_
      fin_cases x <;> simp <;> ring
  simp only [Matrix.zero_apply, zero_mul, sum_const_zero, add_zero] at S
  have A := fun {p q : (Fin 2 → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) (a b : ℝ) => wI_add (m := m) hl hp hq a b
  have T := tame_uv
  have t1 : ∀ (x : Fin 2) (p q : ℕ), Tame fun φ : Fin 2 → ℝ => φ x * ((φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ q) := fun x p q => (Tame.coord x).mul (T p q)
  have t3 : ∀ (x : Fin 2) (p q : ℕ), Tame fun φ : Fin 2 → ℝ => φ x ^ 2 * (φ x * ((φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ q)) := fun x p q => (tame_pow x 2).mul (t1 x p q)
  have D : ∀ (x : Fin 2) (p q : ℕ), wI (fun _ : Fin 2 => 4 * l) (fun _ => m) 0 (fun φ => p * ((φ 0 + φ 1) ^ (p - 1) * (φ 0 - φ 1) ^ q) + (if x = 0 then (1 : ℝ) else -1) * q * ((φ 0 + φ 1) ^ p * (φ 0 - φ 1) ^ (q - 1)))
      = p * I2 l m (p - 1) q + (if x = 0 then (1 : ℝ) else -1) * q * I2 l m p (q - 1) := fun x p q => A (T _ _) (T _ _) _ _
  simp only [D] at S
  constructor
  · have s0 := S 0 (a + 1) b
    have s1 := S 1 (a + 1) b
    have e3 := (A (t3 0 (a + 1) b) (t3 1 (a + 1) b) 1 1).symm.trans ((congrArg (wI _ _ _) (funext fun φ => by ring)).trans (A (T (a + 4) b) (T (a + 2) (b + 2)) (1 / 4) (3 / 4)))
    have e1 := (A (t1 0 (a + 1) b) (t1 1 (a + 1) b) 1 1).symm.trans ((congrArg (wI _ _ _) (funext fun φ => by ring)).trans (A (T (a + 2) b) (T 0 0) 1 0))
    simp only [ite_true, one_ne_zero, ite_false, Nat.add_sub_cancel] at s0 s1
    change _ = 1 / 4 * I2 l m (a + 4) b + 3 / 4 * I2 l m (a + 2) (b + 2) at e3
    change _ = 1 * I2 l m (a + 2) b + 0 * I2 l m 0 0 at e1
    push_cast at s0 s1
    linear_combination s0 + s1 - 4 * l * e3 - m * e1
  · have s0 := S 0 a (b + 1)
    have s1 := S 1 a (b + 1)
    have e3 := (A (t3 0 a (b + 1)) (t3 1 a (b + 1)) 1 (-1)).symm.trans ((congrArg (wI _ _ _) (funext fun φ => by ring)).trans (A (T (a + 2) (b + 2)) (T a (b + 4)) (3 / 4) (1 / 4)))
    have e1 := (A (t1 0 a (b + 1)) (t1 1 a (b + 1)) 1 (-1)).symm.trans ((congrArg (wI _ _ _) (funext fun φ => by ring)).trans (A (T a (b + 2)) (T 0 0) 1 0))
    simp only [ite_true, one_ne_zero, ite_false, Nat.add_sub_cancel] at s0 s1
    change _ = 3 / 4 * I2 l m (a + 2) (b + 2) + 1 / 4 * I2 l m a (b + 4) at e3
    change _ = 1 * I2 l m a (b + 2) + 0 * I2 l m 0 0 at e1
    push_cast at s0 s1
    linear_combination s0 - s1 - 4 * l * e3 - m * e1

/-- Even moments are non-negative. -/
lemma I2_nonneg {a b : ℕ} (ha : Even a) (hb : Even b) : 0 ≤ I2 l m a b :=
  integral_nonneg fun φ => mul_nonneg (mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)) (exp_pos _).le

/-- The inequality of Cauchy and Schwarz. -/
lemma I2_cs (hl : 0 < l) {a b : ℕ} (ha : Even a) (hb : Even b) : I2 l m a (b + 2) ^ 2 ≤ I2 l m a b * I2 l m a (b + 4) := by
  have q : ∀ x : ℝ, 0 ≤ I2 l m a b * (x * x) + (-2 * I2 l m a (b + 2)) * x + I2 l m a (b + 4) := fun x => by
    have t := tame_uv
    have h1 := wI_add (m := m) hl (t a b) (t a (b + 2)) (x * x) (-2 * x)
    have h2 := wI_add (m := m) hl (Tame.add ((Tame.const (x * x)).mul (t a b)) ((Tame.const (-2 * x)).mul (t a (b + 2)))) (t a (b + 4)) 1 1
    have n : 0 ≤ wI (fun _ : Fin 2 => 4 * l) (fun _ => m) 0 fun φ => 1 * (x * x * ((φ 0 + φ 1) ^ a * (φ 0 - φ 1) ^ b) + -2 * x * ((φ 0 + φ 1) ^ a * (φ 0 - φ 1) ^ (b + 2)))
        + 1 * ((φ 0 + φ 1) ^ a * (φ 0 - φ 1) ^ (b + 4)) := integral_nonneg fun φ => by
      refine mul_nonneg ?_ (exp_pos _).le
      have : 0 ≤ (φ 0 + φ 1) ^ a * (φ 0 - φ 1) ^ b * ((φ 0 - φ 1) ^ 2 - x) ^ 2 := mul_nonneg (mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)) (sq_nonneg _)
      refine this.trans_eq ?_
      ring
    rw [h2, h1] at n
    unfold I2
    linarith
  have d := discrim_le_zero q
  unfold discrim at d
  linarith

/-- The inequality for even powers. -/
lemma I2_key (hl : 0 < l) {M σ : ℝ} (hm : |m| ≤ M) (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) {a b : ℕ} (ha : Even a) (hb : Even b) :
    σ * I2 l m (a + 2) (b + 2) ≤ 2 * l * (I2 l m (a + 4) (b + 2) + I2 l m (a + 2) (b + 4)) + m * I2 l m (a + 2) (b + 2) := by
  have e2 : Even 2 := even_two
  have e4 : Even 4 := ⟨2, rfl⟩
  have h1 := (ibp_uv (m := m) hl a (b + 2)).1
  have h2 := (ibp_uv (m := m) hl (a + 2) b).2
  simp only [add_assoc, Nat.reduceAdd] at h1 h2
  have c := I2_cs (m := m) hl (ha.add e2) hb
  have p1 := I2_nonneg (l := l) (m := m) ha (hb.add e2)
  have p2 := I2_nonneg (l := l) (m := m) (ha.add e2) hb
  have p3 := I2_nonneg (l := l) (m := m) (ha.add e4) (hb.add e2)
  have p4 := I2_nonneg (l := l) (m := m) (ha.add e2) (hb.add e4)
  have pX := I2_nonneg (l := l) (m := m) (ha.add e2) (hb.add e2)
  set X := I2 l m (a + 2) (b + 2)
  set Y := I2 l m (a + 2) (b + 4)
  set Y' := I2 l m (a + 4) (b + 2)
  set A := I2 l m (a + 2) b
  set S := 2 * l * (Y' + Y) + m * X with hS
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have AS : A ≤ S := by nlinarith [mul_nonneg a0 p1, mul_nonneg b0 p2]
  have YS : 2 * l * Y ≤ S + M * X := by nlinarith [neg_abs_le m, mul_nonneg hl.le p3]
  by_contra H
  have H := not_le.1 H
  have X0 : 0 < X := by
    rcases pX.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at H; linarith
  have M0 : 0 ≤ M := (abs_nonneg m).trans hm
  have : 2 * l * X ^ 2 ≤ S * (S + M * X) := by nlinarith [mul_le_mul AS YS (by positivity) (p2.trans AS)]
  have : S * (S + M * X) < σ * X * (σ * X + M * X) := by
    have S0 := p2.trans AS
    have := mul_nonneg M0 pX
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg X)]

end two

/-- The function `4 l s⁴ + (m - σ) s²`. -/
noncomputable def Fs (l m σ s : ℝ) : ℝ := 4 * l * s ^ 4 + (m - σ) * s ^ 2

/-- **All moments of `F(s) - F(t)` are non-negative.** -/
theorem site_mom {l m M σ : ℝ} (hl : 0 < l) (hm : |m| ≤ M) (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) (p q : ℕ) :
    0 ≤ ∫ e : ℝ × ℝ, (Fs l m σ e.1 - Fs l m σ e.2) * ((e.1 + e.2) ^ p * (e.1 - e.2) ^ q) ∂(nphi l m).prod (nphi l m) := by
  have L := nphi_law (mu := m) hl
  have := L.fin
  set f : ℝ × ℝ → ℝ := fun e => (Fs l m σ e.1 - Fs l m σ e.2) * ((e.1 + e.2) ^ p * (e.1 - e.2) ^ q) with hf
  have anti : ∀ T : ℝ × ℝ → ℝ × ℝ, MeasurePreserving T ((nphi l m).prod (nphi l m)) ((nphi l m).prod (nphi l m)) → MeasurableEmbedding T → (∀ e, f (T e) = -f e) → 0 ≤ ∫ e, f e ∂(nphi l m).prod (nphi l m) := fun T h1 h2 h => by
    have := h1.integral_comp h2 f
    simp only [h, integral_neg] at this
    linarith
  have sw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) ((nphi l m).prod (nphi l m)) ((nphi l m).prod (nphi l m)) := Measure.measurePreserving_swap
  have ng : MeasurePreserving (Prod.map (fun x : ℝ => -x) fun x : ℝ => -x) ((nphi l m).prod (nphi l m)) ((nphi l m).prod (nphi l m)) := L.even.prod L.even
  have swe : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) := MeasurableEquiv.prodComm.measurableEmbedding
  have nge : MeasurableEmbedding (Prod.map (fun x : ℝ => -x) fun x : ℝ => -x) := ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
  rcases Nat.even_or_odd q with hq | hq
  · refine anti _ sw swe fun e => ?_
    simp only [hf, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub e.1 e.2, hq.neg_pow]; ring
  rcases Nat.even_or_odd p with hp | hp
  · refine anti _ (ng.comp sw) (nge.comp swe) fun e => ?_
    simp only [hf, Function.comp_apply, Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, Fs]
    rw [show -e.2 + -e.1 = -(e.1 + e.2) by ring, hp.neg_pow, show -e.2 - -e.1 = e.1 - e.2 by ring]; ring
  -- both powers are odd
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have k := I2_key hl hm s0 hs (even_two_mul a) (even_two_mul b)
  have T := tame_uv
  have h1 := wI_add (m := m) hl (T (2 * a + 4) (2 * b + 2)) (T (2 * a + 2) (2 * b + 4)) (2 * l) (2 * l)
  have h2 := wI_add (m := m) hl (Tame.add ((Tame.const (2 * l)).mul (T (2 * a + 4) (2 * b + 2))) ((Tame.const (2 * l)).mul (T (2 * a + 2) (2 * b + 4)))) (T (2 * a + 2) (2 * b + 2)) 1 (m - σ)
  rw [h1] at h2
  have w : 0 ≤ wI (fun _ : Fin 2 => 4 * l) (fun _ => m) 0 fun φ => f (φ 0, φ 1) := by
    refine le_of_le_of_eq ?_ (h2.symm.trans (congrArg (wI _ _ _) (funext fun φ => ?_)))
    · unfold I2 at k; linarith
    · simp only [hf, Fs]; ring
  have ev := ev_avg (mu := m) hl (0 : Matrix (Fin 2) (Fin 2) ℝ) fun φ => f (φ 0, φ 1)
  have e0 : ∀ φ : Fin 2 → ℝ, pair 0 φ = 0 := fun φ => by simp [pair]
  have pr := nphi_prob (mu := m) hl
  have mp := measurePreserving_finTwoArrow (nphi l m)
  have e1 : ∫ e, f e ∂(nphi l m).prod (nphi l m) = Spin.ev (nphi l m) (0 : Matrix (Fin 2) (Fin 2) ℝ) fun φ => f (φ 0, φ 1) := by
    unfold Spin.ev
    simp only [e0, exp_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, div_one]
    exact (mp.integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding f).symm
  rw [e1, ev]
  exact div_nonneg w (integral_nonneg fun φ => (exp_pos _).le)

end DSTriviality.GS
