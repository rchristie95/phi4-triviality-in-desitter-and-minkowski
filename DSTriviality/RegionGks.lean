module

public import DSTriviality.SrcGhs
public import DSTriviality.QuarticSteps

/-!
# Griffiths' second inequality for all polynomials with non-negative coefficients

`gks_mono`: the expectation of a polynomial with non-negative coefficients does not decrease when a coupling grows.
`trig_mono`: if `|k| ≤ h`, the change of `⟨cos (k, φ)⟩` and of `⟨sin (k, φ)⟩` is at most the change of `⟨exp (h, φ)⟩`.
So an expectation with signs changes little when the region grows, if the one without signs does.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

/-- `q((x+y)/√2) ± q((x-y)/√2)` have non-negative coefficients. -/
lemma pos_rot (p : MvPolynomial ι NNReal) :
    Pos (fun t : Fin 2 × ι → ℝ => p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) + t (1, i))) + p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) - t (1, i)))) ∧
    Pos (fun t : Fin 2 × ι → ℝ => p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) + t (1, i))) - p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) - t (1, i)))) := by
  have c0 : (0:ℝ) ≤ (√2)⁻¹ := by positivity
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact ⟨.const (add_nonneg a.2 a.2), by simpa using (Pos.const le_rfl : Pos fun _ : Fin 2 × ι → ℝ => (0:ℝ))⟩
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨?_, ?_⟩
    · convert hp.1.add hq.1 using 2; ring
    · convert hp.2.add hq.2 using 2; ring
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    refine ⟨?_, ?_⟩
    · convert ((Pos.const c0).mul (hp.1.mul (.coord (0, i)))).add ((Pos.const c0).mul (hp.2.mul (.coord (1, i)))) using 2; ring
    · convert ((Pos.const c0).mul (hp.2.mul (.coord (0, i)))).add ((Pos.const c0).mul (hp.1.mul (.coord (1, i)))) using 2; ring

lemma weight_rotJ (lam b : ι → ℝ) (J J' : Matrix ι ι ℝ) (Φ : Fin 2 → ι → ℝ) :
    weight lam b J (rot2 Φ 0) * weight lam b J' (rot2 Φ 1)
      = exp (1 / 4 * ∑ i, ∑ j, ((J i j + J' i j) * (Φ 0 i * Φ 0 j + Φ 1 i * Φ 1 j) + (J i j - J' i j) * (Φ 0 i * Φ 1 j + Φ 1 i * Φ 0 j))) * exp (-even2 lam b Φ) := by
  have c := inv_sqrt_two_sq
  have c4 : (√2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by rw [show (√2)⁻¹ ^ 4 = ((√2)⁻¹ ^ 2) ^ 2 by ring, c]; norm_num
  have r0 := fun i => (rot2_apply Φ i).1
  have r1 := fun i => (rot2_apply Φ i).2
  simp only [weight]
  rw [← exp_add, ← exp_add]
  congr 1
  have hs : site lam b (rot2 Φ 0) + site lam b (rot2 Φ 1) = even2 lam b Φ := by
    simp only [site, even2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r0, r1]
    simp only [mul_pow, c, c4]; ring
  have hp : pair J (rot2 Φ 0) + pair J' (rot2 Φ 1) = 1 / 4 * ∑ i, ∑ j, ((J i j + J' i j) * (Φ 0 i * Φ 0 j + Φ 1 i * Φ 1 j) + (J i j - J' i j) * (Φ 0 i * Φ 1 j + Φ 1 i * Φ 0 j)) := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [r0, r1, r0, r1]
    linear_combination (1 / 2 * J i j * (Φ 0 i + Φ 1 i) * (Φ 0 j + Φ 1 j) + 1 / 2 * J' i j * (Φ 0 i - Φ 1 i) * (Φ 0 j - Φ 1 j)) * c
  linarith

/-- **Griffiths' second inequality**, for all polynomials with non-negative coefficients. -/
theorem gks_mono (hl : ∀ i, 0 < lam i) {J J' : Matrix ι ι ℝ} (h0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {q : (ι → ℝ) → ℝ} (hq : Pos q) (tq : Tame q) :
    avg lam b J' q ≤ avg lam b J q := by
  obtain ⟨p, hp⟩ := hq
  have Z := part_pos (b := b) hl J
  have Z' := part_pos (b := b) hl J'
  have T1 : Tame fun _ : ι → ℝ => (1:ℝ) := .const 1
  have two : ∀ {g h : (ι → ℝ) → ℝ}, Tame g → Tame h → Integrable (fun Φ : Fin 2 → ι → ℝ => g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J' (Φ 1))) ∧
      ∫ Φ : Fin 2 → ι → ℝ, g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J' (Φ 1)) = (∫ φ, g φ * weight lam b J φ) * ∫ φ, h φ * weight lam b J' φ := fun {g h} hg hh => by
    set f : Fin 2 → (ι → ℝ) → ℝ := ![fun φ => g φ * weight lam b J φ, fun φ => h φ * weight lam b J' φ] with hf
    have e : ∀ Φ : Fin 2 → ι → ℝ, g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J' (Φ 1)) = ∏ r, f r (Φ r) := fun Φ => by
      rw [Fin.prod_univ_two]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    simp only [e]
    refine ⟨Integrable.fintype_prod (μ := fun _ : Fin 2 => (volume : Measure (ι → ℝ))) (f := f) fun r => ?_, ?_⟩
    · fin_cases r
      · exact tame_int hl J hg
      · exact tame_int hl J' hh
    · rw [integral_fintype_prod_volume_eq_prod f, Fin.prod_univ_two]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  obtain ⟨i1, v1⟩ := two tq T1
  obtain ⟨i2, v2⟩ := two T1 tq
  set f : (Fin 2 → ι → ℝ) → ℝ := fun Φ => (q (Φ 0) - q (Φ 1)) * (weight lam b J (Φ 0) * weight lam b J' (Φ 1)) with hf
  have ef : ∀ Φ, f Φ = q (Φ 0) * 1 * (weight lam b J (Φ 0) * weight lam b J' (Φ 1)) - 1 * q (Φ 1) * (weight lam b J (Φ 0) * weight lam b J' (Φ 1)) := fun Φ => by
    simp only [hf]; ring
  have int_f : Integrable f := (i1.sub i2).congr (ae_of_all _ fun Φ => (ef Φ).symm)
  have val : ∫ Φ, f Φ = (∫ φ, q φ * weight lam b J φ) * (∫ φ, weight lam b J' φ) - (∫ φ, weight lam b J φ) * ∫ φ, q φ * weight lam b J' φ := by
    simp only [ef]
    rw [integral_sub i1 i2, v1, v2]
    simp only [one_mul]
  have g1 : ∀ Φ, f (rot2 Φ) = (p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (Φ 0 i + Φ 1 i)) - p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (Φ 0 i - Φ 1 i)))
      * exp (1 / 4 * ∑ i, ∑ j, ((J i j + J' i j) * (Φ 0 i * Φ 0 j + Φ 1 i * Φ 1 j) + (J i j - J' i j) * (Φ 0 i * Φ 1 j + Φ 1 i * Φ 0 j))) * exp (-even2 lam b Φ) := fun Φ => by
    have r0 : rot2 Φ 0 = fun i => (√2)⁻¹ * (Φ 0 i + Φ 1 i) := funext fun i => (rot2_apply Φ i).1
    have r1 : rot2 Φ 1 = fun i => (√2)⁻¹ * (Φ 0 i - Φ 1 i) := funext fun i => (rot2_apply Φ i).2
    simp only [hf]
    rw [weight_rotJ, hp, hp, r0, r1, mul_assoc]
  have i5 := integrable_involution volume rot2 rot2_rot2 int_f
  have nn : 0 ≤ ∫ Φ, f (rot2 Φ) := by
    simp only [g1] at i5 ⊢
    refine integral_nonneg_of_pos (E := Fin 2 → ι → ℝ) (κ := Fin 2 × ι) volume (fun k Φ => Φ k.1 k.2) signs2
      (fun ε Φ => ?_) (fun ε Φ k => rfl) (w := fun Φ => exp (-even2 lam b Φ)) (fun Φ => (exp_pos _).le)
      (fun ε Φ => ?_)
      (q := fun t => p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) + t (1, i))) - p.eval₂ NNReal.toRealHom (fun i => (√2)⁻¹ * (t (0, i) - t (1, i))))
      (p := fun t => 1 / 4 * ∑ i, ∑ j, ((J i j + J' i j) * (t (0, i) * t (0, j) + t (1, i) * t (1, j)) + (J i j - J' i j) * (t (0, i) * t (1, j) + t (1, i) * t (0, j)))) (pos_rot p).2 ?_ i5
    · ext r i
      change sgn (ε (r, i)) * (sgn (ε (r, i)) * Φ r i) = Φ r i
      rw [← mul_assoc, sgn_sq, one_mul]
    · have h : ∀ r i, (signs2 ε Φ r i) ^ 2 = Φ r i ^ 2 := fun r i => by
        change (sgn (ε (r, i)) * Φ r i) ^ 2 = _
        rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
      simp only [even2, h]
    · exact (Pos.const (by norm_num)).mul (.sum _ fun i => .sum _ fun j => .add
        ((Pos.const (add_nonneg ((h0 i j).trans (hJ i j)) (h0 i j))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _))))
        ((Pos.const (sub_nonneg.2 (hJ i j))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))
  rw [integral_involution volume rot2 rot2_rot2 f, val] at nn
  unfold avg
  rw [div_le_div_iff₀ Z' Z]
  linarith

/-! ### Power series -/

lemma pos_lin' {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) : Pos (lin h) := .sum _ fun i => (Pos.const (h0 i)).mul (.coord i)

/-- `(h, φ)ⁿ ± (k, φ)ⁿ` have non-negative coefficients if `|k| ≤ h`. -/
lemma pos_pm {h k : ι → ℝ} (hk : ∀ x, |k x| ≤ h x) (n : ℕ) : Pos (fun φ => lin h φ ^ n + lin k φ ^ n) ∧ Pos (fun φ => lin h φ ^ n - lin k φ ^ n) := by
  have a : Pos fun φ => lin h φ + lin k φ := by
    convert pos_lin' (h := h + k) fun x => by have := neg_abs_le (k x); have := hk x; simp only [Pi.add_apply]; linarith using 2
    unfold lin; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
  have s : Pos fun φ => lin h φ - lin k φ := by
    convert pos_lin' (h := h - k) fun x => by have := le_abs_self (k x); have := hk x; simp only [Pi.sub_apply]; linarith using 2
    unfold lin; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  induction n with
  | zero => simp only [pow_zero]; exact ⟨.const (by norm_num), .const (by norm_num)⟩
  | succ n ih =>
    have H : (0:ℝ) ≤ 1 / 2 := by norm_num
    constructor
    · convert (Pos.const H).mul ((ih.1.mul a).add (ih.2.mul s)) using 2; ring
    · convert (Pos.const H).mul ((ih.1.mul s).add (ih.2.mul a)) using 2; ring

lemma pos_coef {h k : ι → ℝ} (hk : ∀ x, |k x| ≤ h x) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) : Pos fun φ => lin h φ ^ n + c * lin k φ ^ n := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  convert ((Pos.const (by linarith : 0 ≤ (1 + c) / 2)).mul (pos_pm hk n).1).add ((Pos.const (by linarith : 0 ≤ (1 - c) / 2)).mul (pos_pm hk n).2) using 2; ring

/-- The change of a power series with coefficients at most those of the exponential function. -/
theorem series_mono (hl : ∀ i, 0 < lam i) {J J' : Matrix ι ι ℝ} (hJ0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {h k : ι → ℝ} (hk : ∀ x, |k x| ≤ h x)
    {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) {f : ℝ → ℝ} (hf : ∀ x, HasSum (fun n => c n * (x ^ n / (n.factorial : ℝ))) (f x)) (tf : Tame fun φ => f (lin k φ)) :
    avg lam b J' (fun φ => exp (lin h φ)) + avg lam b J' (fun φ => f (lin k φ)) ≤ avg lam b J (fun φ => exp (lin h φ)) + avg lam b J fun φ => f (lin k φ) := by
  have te : Tame fun φ => exp (lin h φ) := by simpa using tame_exps h 1
  rw [← avg_add' hl _ te tf, ← avg_add' hl _ te tf]
  have T : Tame fun φ => exp (1 * |lin h φ|) + exp (1 * |lin k φ|) := (tame_expl h 1).add (tame_expl k 1)
  have ex : ∀ y : ℝ, HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (exp y) := fun y => by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
    rwa [← Real.exp_eq_exp_ℝ] at this
  set P : ℕ → (ι → ℝ) → ℝ := fun N φ => ∑ n ∈ Finset.range N, 1 / (n.factorial : ℝ) * (lin h φ ^ n + c n * lin k φ ^ n) with hP
  have pP : ∀ N, Pos (P N) := fun N => .sum _ fun n => (Pos.const (by positivity)).mul (pos_coef hk n (hc n))
  have lP : ∀ φ, Tendsto (fun N => P N φ) atTop (𝓝 (exp (lin h φ) + f (lin k φ))) := fun φ => by
    have := ((ex (lin h φ)).add (hf (lin k φ))).tendsto_sum_nat
    refine this.congr fun N => Finset.sum_congr rfl fun n _ => by ring
  have bP : ∀ N φ, |P N φ| ≤ exp (1 * |lin h φ|) + exp (1 * |lin k φ|) := fun N φ => by
    have e := (ex |lin h φ|).add (ex |lin k φ|)
    rw [one_mul, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_le_hasSum (Finset.range N) (fun n _ => by positivity) e))
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (n.factorial : ℝ)), ← add_div, div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
    rw [abs_mul, abs_pow, abs_pow]
    have := mul_le_mul_of_nonneg_right (hc n) (by positivity : 0 ≤ |lin k φ| ^ n)
    linarith
  have mP : ∀ N, Measurable (P N) := fun N => by simp only [hP]; fun_prop
  have tP : ∀ N, Tame (P N) := fun N => by
    obtain ⟨-, C, c', C0, hC⟩ := T
    refine ⟨mP N, C, c', C0, fun φ => (bP N φ).trans ((le_abs_self _).trans (hC φ))⟩
  have L : ∀ K : Matrix ι ι ℝ, Tendsto (fun N => avg lam b K (P N)) atTop (𝓝 (avg lam b K fun φ => exp (lin h φ) + f (lin k φ))) := fun K => by
    unfold avg
    refine Tendsto.div_const ?_ _
    refine tendsto_integral_of_dominated_convergence (fun φ => (exp (1 * |lin h φ|) + exp (1 * |lin k φ|)) * weight lam b K φ)
      (fun N => (tame_int hl K (tP N)).aestronglyMeasurable) (tame_int hl K T) (fun N => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => (lP φ).mul_const _)
    have w0 : 0 < weight lam b K φ := exp_pos _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w0]
    exact mul_le_mul_of_nonneg_right (bP N φ) w0.le
  exact le_of_tendsto_of_tendsto' (L J') (L J) fun N => gks_mono hl hJ0 hJ (pP N) (tP N)

lemma tame_bd {p : (ι → ℝ) → ℝ} (m : Measurable p) (h : ∀ φ, |p φ| ≤ 1) : Tame p := ⟨m, 1, 0, zero_le_one, fun φ => by simpa using h φ⟩

/-- The coefficients of `cos` and `sin`, times `n!`. -/
def ccs (n : ℕ) : ℝ := if Even n then (-1) ^ (n / 2) else 0
def csn (n : ℕ) : ℝ := if Even n then 0 else (-1) ^ (n / 2)

lemma ccs_e (n : ℕ) : ccs (2 * n) = (-1) ^ n := by unfold ccs; rw [ite_eq_left (even_two_mul n), Nat.mul_div_cancel_left n two_pos]
lemma ccs_o (n : ℕ) : ccs (2 * n + 1) = 0 := by unfold ccs; exact ite_eq_right (by simp)
lemma csn_e (n : ℕ) : csn (2 * n) = 0 := by unfold csn; exact ite_eq_left (even_two_mul n)
lemma csn_o (n : ℕ) : csn (2 * n + 1) = (-1) ^ n := by unfold csn; rw [ite_eq_right (by simp), show (2 * n + 1) / 2 = n by omega]

lemma cs_sum (x : ℝ) : HasSum (fun n => ccs n * (x ^ n / (n.factorial : ℝ))) (cos x) := by
  have e : HasSum (fun n : ℕ => ccs (2 * n) * (x ^ (2 * n) / ((2 * n).factorial : ℝ))) (cos x) :=
    (Real.hasSum_cos x).congr_fun fun n => by rw [ccs_e, mul_div_assoc]
  have o : HasSum (fun n : ℕ => ccs (2 * n + 1) * (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) 0 := by
    simp only [ccs_o, zero_mul]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n => ccs n * (x ^ n / (n.factorial : ℝ))) e o
  rwa [add_zero] at this

lemma sn_sum (x : ℝ) : HasSum (fun n => csn n * (x ^ n / (n.factorial : ℝ))) (sin x) := by
  have o : HasSum (fun n : ℕ => csn (2 * n + 1) * (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) (sin x) :=
    (Real.hasSum_sin x).congr_fun fun n => by rw [csn_o, mul_div_assoc]
  have e : HasSum (fun n : ℕ => csn (2 * n) * (x ^ (2 * n) / ((2 * n).factorial : ℝ))) 0 := by
    simp only [csn_e, zero_mul]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n => csn n * (x ^ n / (n.factorial : ℝ))) e o
  rwa [zero_add] at this

/-- **The change of `⟨cos⟩` and `⟨sin⟩`** is at most that of `⟨exp⟩`. -/
theorem trig_mono (hl : ∀ i, 0 < lam i) {J J' : Matrix ι ι ℝ} (hJ0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {h k : ι → ℝ} (hk : ∀ x, |k x| ≤ h x) :
    |avg lam b J (fun φ => cos (lin k φ)) - avg lam b J' fun φ => cos (lin k φ)| ≤ avg lam b J (fun φ => exp (lin h φ)) - avg lam b J' (fun φ => exp (lin h φ)) ∧
    |avg lam b J (fun φ => sin (lin k φ)) - avg lam b J' fun φ => sin (lin k φ)| ≤ avg lam b J (fun φ => exp (lin h φ)) - avg lam b J' fun φ => exp (lin h φ) := by
  have key : ∀ (c : ℕ → ℝ) (f : ℝ → ℝ), (∀ n, |c n| ≤ 1) → (∀ x, HasSum (fun n => c n * (x ^ n / (n.factorial : ℝ))) (f x)) → Measurable f → (∀ x, |f x| ≤ 1) →
      |avg lam b J (fun φ => f (lin k φ)) - avg lam b J' fun φ => f (lin k φ)| ≤ avg lam b J (fun φ => exp (lin h φ)) - avg lam b J' fun φ => exp (lin h φ) := fun c f hc hf mf bf => by
    have a := series_mono (b := b) hl hJ0 hJ hk hc hf (tame_bd (by fun_prop) fun φ => bf _)
    have a' := series_mono (b := b) (f := fun x => -f x) hl hJ0 hJ hk (c := fun n => -c n) (fun n => by rw [abs_neg]; exact hc n) (fun x => by simpa only [neg_mul] using (hf x).neg)
      (tame_bd (by fun_prop) fun φ => by rw [abs_neg]; exact bf _)
    have n : ∀ K, avg lam b K (fun φ => -f (lin k φ)) = -avg lam b K fun φ => f (lin k φ) := fun K => by
      have := avg_smul' (lam := lam) (b := b) (K := K) (-1) fun φ => f (lin k φ)
      simpa only [neg_one_mul] using this
    rw [n, n] at a'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  constructor
  · exact key _ cos (fun n => by unfold ccs; split_ifs <;> simp) cs_sum measurable_cos abs_cos_le_one
  · exact key _ sin (fun n => by unfold csn; split_ifs <;> simp) sn_sum measurable_sin abs_sin_le_one

end DSTriviality.PhiFour
