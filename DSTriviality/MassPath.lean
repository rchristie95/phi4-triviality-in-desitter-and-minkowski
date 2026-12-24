module

public import DSTriviality.MassSite
public import DSTriviality.CritPhi

/-!
# Raising the mass and the coupling together

`path_le`: for `φ⁴` in finite volume the two-point function with mass `m` and couplings `K` is at most `e^{C s}` times the one with mass `m + s` and couplings `(1 + C s) K`,
with a constant `C` that is uniform for `|m| ≤ M`.  The derivative of the logarithm along this path is bounded below with the Schwinger--Dyson equation and the moment
inequality of `MassSite.lean`.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace DSTriviality.GS

open PhiFour Spin
open Src (Ks)

/-- `moments_exp_nonneg` with a weight. -/
theorem moments_w {E : Type*} [MeasurableSpace E] {N : E → ℝ} {m : Measure E} (hN : ∀ e, 0 ≤ N e) (hm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) m)
    {κ : Type*} [Fintype κ] {X : κ → E → ℝ} (hX : ∀ k, Tm N (X k)) {w : E → ℝ} (hw : Tm N w)
    (hmom : ∀ a : κ → ℕ, 0 ≤ ∫ e, w e * ∏ k, X k e ^ a k ∂m) {q p : (κ → ℝ) → ℝ} (hq : Pos q) (hp : Pos p)
    {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ e, |p fun k => X k e| ≤ c * N e) :
    0 ≤ ∫ e, (w e * q (fun k => X k e)) * exp (p fun k => X k e) ∂m := by
  have base : ∀ r : (κ → ℝ) → ℝ, Pos r → 0 ≤ ∫ e, w e * r (fun k => X k e) ∂m := by
    rintro r ⟨P, hP⟩
    simp only [hP, MvPolynomial.eval₂_eq', mul_sum]
    rw [integral_finsetSum _ fun a _ => Tm.int hm (hw.mul ((Tm.const _).mul (Tm.prod _ fun k => (hX k).pow _)))]
    refine Finset.sum_nonneg fun a _ => ?_
    simp only [mul_left_comm (w _)]
    rw [integral_const_mul]
    exact mul_nonneg (NNReal.coe_nonneg _) (hmom a)
  have tq := hw.mul (Tm.eval hN hX hq)
  have tp := Tm.eval hN hX hp
  set Q : E → ℝ := fun e => w e * q fun k => X k e
  set P : E → ℝ := fun e => p fun k => X k e
  have se : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := fun x => by
    have := NormedSpace.expSeries_div_hasSum_exp x
    rwa [← Real.exp_eq_exp_ℝ] at this
  have big : Integrable (fun e => |Q e| * exp |P e|) m := Tm.int hm (tq.abs.mul (Tm.exp tp.1.norm c0 hc))
  have H := hasSum_integral_of_dominated_convergence (μ := m)
    (F := fun (n : ℕ) e => Q e * (P e ^ n / (n.factorial : ℝ))) (f := fun e => Q e * exp (P e))
    (fun n e => |Q e| * (|P e| ^ n / (n.factorial : ℝ)))
    (fun n => (tq.1.mul ((tp.1.pow_const n).div_const _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun e => by
      rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast])
    (ae_of_all _ fun e => ((se |P e|).mul_left _).summable)
    (big.congr (ae_of_all _ fun e => (((se |P e|).mul_left |Q e|).tsum_eq).symm))
    (ae_of_all _ fun e => (se (P e)).mul_left _)
  refine H.nonneg fun n => ?_
  have := base (fun y => q y * (p y ^ n * (1 / (n.factorial : ℝ)))) (hq.mul ((hp.pow n).mul (.const (by positivity))))
  simpa only [mul_one_div, mul_assoc, Q, P] using this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {l m M σ : ℝ}

lemma tm_Fs (u : ι) : Tm (nsq (ι := ι)) fun φ => Fs l m σ (φ u) :=
  Tm.add nsq_nonneg ((Tm.const _).mul ((tm_coord u).pow 4)) ((Tm.const _).mul ((tm_coord u).pow 2))

/-- The covariance of `φ_x φ_y` and `F(φ_u)` is non-negative. -/
theorem cov_Fs (hl : 0 < l) (hm : |m| ≤ M) (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) {J : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J x y) (x y u : ι) :
    ev (nphi l m) J (fun φ => φ x * φ y) * ev (nphi l m) J (fun φ => Fs l m σ (φ u)) ≤ ev (nphi l m) J fun φ => φ x * φ y * Fs l m σ (φ u) := by
  have hρ := nphi_law (mu := m) hl
  set ρ := nphi l m
  have := hρ.fin
  set mm : Measure ((ι → ℝ) × (ι → ℝ)) := (free ι ρ).prod (free ι ρ)
  set N : (ι → ℝ) × (ι → ℝ) → ℝ := fun e => nsq e.1 + nsq e.2
  have hN : ∀ e, 0 ≤ N e := fun e => add_nonneg (nsq_nonneg _) (nsq_nonneg _)
  have hmm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) mm := fun c =>
    ((nsq_int hρ c).mul_prod (nsq_int hρ c)).congr (ae_of_all _ fun e => by simp only [N, mul_add, exp_add])
  have t1 : ∀ x, Tm N (fun e => e.1 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.1 x).trans (le_add_of_nonneg_right (nsq_nonneg _))
  have t2 : ∀ x, Tm N (fun e => e.2 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.2 x).trans (le_add_of_nonneg_left (nsq_nonneg _))
  have hX : ∀ k, Tm N (sd (ι := ι) k) := by
    rintro ⟨x, i⟩
    unfold sd
    split_ifs
    · exact Tm.add hN (t1 x) (t2 x)
    · simpa [sub_eq_add_neg] using Tm.add hN (t1 x) ((Tm.const (-1)).mul (t2 x))
  set w : (ι → ℝ) × (ι → ℝ) → ℝ := fun e => Fs l m σ (e.1 u) - Fs l m σ (e.2 u) with hw
  have tw : Tm N w := by
    have a := Tm.add hN ((Tm.const (4 * l)).mul ((t1 u).pow 4)) ((Tm.const (m - σ)).mul ((t1 u).pow 2))
    have b := Tm.add hN ((Tm.const (4 * l)).mul ((t2 u).pow 4)) ((Tm.const (m - σ)).mul ((t2 u).pow 2))
    have := Tm.add hN a ((Tm.const (-1)).mul b)
    refine cast (congrArg _ (funext fun e => ?_)) this
    simp only [hw, Fs]; ring
  -- moments
  have mom : ∀ a : ι × Fin 2 → ℕ, 0 ≤ ∫ e, w e * ∏ k, sd k e ^ a k ∂mm := fun a => by
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ρ) (fun _ => ρ)
    rw [← mp.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)]
    have e1 : ∀ g : ι → ℝ × ℝ, w (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) * ∏ k, sd k (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) ^ a k
        = ∏ i, ((if i = u then Fs l m σ (g i).1 - Fs l m σ (g i).2 else 1) * (((g i).1 + (g i).2) ^ a (i, 0) * ((g i).1 - (g i).2) ^ a (i, 1))) := fun g => by
      rw [Fintype.prod_prod_type, prod_mul_distrib, prod_ite_eq' univ u, ite_eq_left (mem_univ u)]
      refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
      rw [Fin.prod_univ_two]
      rfl
    simp only [e1]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (f := fun i (e : ℝ × ℝ) => (if i = u then Fs l m σ e.1 - Fs l m σ e.2 else 1) * ((e.1 + e.2) ^ a (i, 0) * (e.1 - e.2) ^ a (i, 1)))]
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact site_mom hl hm s0 hs _ _
    · simpa only [one_mul] using same_moments hρ _ _
  -- the exponent and the observable
  set p : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, ((J x y + J x y) * (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1))
      + (J x y - J x y) * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0)))
  have hp : Pos p := (Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y =>
    ((Pos.const (add_nonneg (h0 x y) (h0 x y))).mul
        (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (sub_nonneg.2 le_rfl)).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))
  have pe : ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = pair J e.1 + pair J e.2 := fun e => (pair_sd J J e).symm
  set A := ∑ i, ∑ j, |J i j|
  have A0 : 0 ≤ A := by positivity
  have key := moments_w hN hmm hX tw mom (q := fun X => 1 / 2 * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0)))
    ((Pos.const (by norm_num)).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))) hp A0 fun e => by
    rw [pe]
    refine (abs_add_le _ _).trans ((add_le_add (pair_bound J e.1) (pair_bound J e.2)).trans_eq ?_)
    simp only [N]; ring
  set f : (ι → ℝ) → ℝ := fun φ => φ x * φ y
  set F : (ι → ℝ) → ℝ := fun φ => Fs l m σ (φ u)
  have tf : Tm (nsq (ι := ι)) f := (tm_coord x).mul (tm_coord y)
  have tF : Tm (nsq (ι := ι)) F := tm_Fs u
  have i1 := ev_int hρ J tf
  have i2 := ev_int hρ J tF
  have i3 := ev_int hρ J (tf.mul tF)
  have z1 := Tm.int (nsq_int hρ) (tm_exp J)
  have s : ∀ e : (ι → ℝ) × (ι → ℝ), (w e * (1 / 2 * (sd (x, 0) e * sd (y, 1) e + sd (x, 1) e * sd (y, 0) e))) * exp (p fun k => sd k e)
      = ((f e.1 * F e.1 * exp (pair J e.1)) * exp (pair J e.2) + exp (pair J e.1) * (f e.2 * F e.2 * exp (pair J e.2)))
        - ((f e.1 * exp (pair J e.1)) * (F e.2 * exp (pair J e.2)) + (F e.1 * exp (pair J e.1)) * (f e.2 * exp (pair J e.2))) := fun e => by
    rw [pe, exp_add]
    simp only [sd, ite_true, one_ne_zero, ite_false, hw, f, F]; ring
  simp only [s] at key
  replace key := key.trans_eq ((integral_sub ((i3.mul_prod z1).add (z1.mul_prod i3)) ((i1.mul_prod i2).add (i2.mul_prod i1))).trans
    (congrArg₂ (· - ·) (integral_add (i3.mul_prod z1) (z1.mul_prod i3)) (integral_add (i1.mul_prod i2) (i2.mul_prod i1))))
  rw [
    integral_prod_mul (fun φ : ι → ℝ => f φ * F φ * exp (pair J φ)) (fun φ => exp (pair J φ)),
    integral_prod_mul (fun φ : ι → ℝ => exp (pair J φ)) (fun φ => f φ * F φ * exp (pair J φ)),
    integral_prod_mul (fun φ : ι → ℝ => f φ * exp (pair J φ)) (fun φ => F φ * exp (pair J φ)),
    integral_prod_mul (fun φ : ι → ℝ => F φ * exp (pair J φ)) (fun φ => f φ * exp (pair J φ))] at key
  have Z := Z_pos hρ J
  unfold ev
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos Z Z) Z]
  nlinarith

/-- The Schwinger--Dyson equation for the covariance with `φ_u²` and `φ_u⁴`. -/
theorem sd_cov (hl : 0 < l) {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (x y u : ι) :
    4 * l * (ev (nphi l m) J (fun φ => φ x * φ y * φ u ^ 4) - G (nphi l m) J x y * ev (nphi l m) J fun φ => φ u ^ 4) + m * c4 (nphi l m) J x y u u
      = ((if x = u then 1 else 0) + (if y = u then 1 else 0)) * G (nphi l m) J x y + ∑ z, J u z * c4 (nphi l m) J x y u z := by
  have h : ∀ _ : ι, 0 < 4 * l := fun _ => by positivity
  have Z := part_pos (b := fun _ : ι => m) h J
  have E : ∀ f : (ι → ℝ) → ℝ, wI (fun _ => 4 * l) (fun _ => m) J f = ev (nphi l m) J f * ∫ φ, weight (fun _ => 4 * l) (fun _ => m) J φ := fun f => by
    rw [ev_avg hl]; unfold avg wI; rw [div_mul_cancel₀ _ Z.ne']
  have c : ∀ (φ : ι → ℝ) (i : ι), HasDerivAt (fun t : ℝ => φ i + t * (if i = u then 1 else 0)) (if i = u then 1 else 0) 0 := fun φ i =>
    (((hasDerivAt_id (0:ℝ)).mul_const (if i = u then (1:ℝ) else 0)).const_add (φ i)).congr_deriv (by simp)
  have cu : ∀ φ : ι → ℝ, HasDerivAt (fun t : ℝ => φ u + t) 1 0 := fun φ => (hasDerivAt_id (0 : ℝ)).const_add (φ u)
  set d : ℝ := (if x = u then 1 else 0) + (if y = u then 1 else 0) with hd
  have s1 := schwinger h hJ (fun _ => m) u (p := fun φ => φ u) (p' := fun _ => 1) (.coord u) (.const _) fun φ => by
    unfold HasLineDerivAt; simp only [single_at, ite_true, mul_one]
    exact cu φ
  have s2 := schwinger h hJ (fun _ => m) u (p := fun φ => φ u * (φ x * φ y)) (p' := fun φ => (1 + d) * (φ x * φ y)) ((Tame.coord u).mul ((Tame.coord x).mul (.coord y)))
    ((Tame.const _).mul ((Tame.coord x).mul (.coord y))) fun φ => by
    unfold HasLineDerivAt; simp only [single_at, ite_true, mul_one]
    refine ((cu φ).mul ((c φ x).mul (c φ y))).congr_deriv ?_
    simp only [zero_mul, add_zero, ite_true, one_mul, hd]
    by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy] <;> ring
  simp only [E] at s1 s2
  have one : ev (nphi l m) J (fun _ => 1) = 1 := by
    unfold ev; simp only [one_mul]; exact div_self (Z_pos (nphi_law hl) J).ne'
  rw [one] at s1
  rw [Spin.ev_mul] at s2
  have r1 : 4 * l * ev (nphi l m) J (fun φ => φ u ^ 2 * (φ u * φ u)) + m * ev (nphi l m) J (fun φ => φ u * φ u) = 1 + ∑ z, J u z * ev (nphi l m) J fun φ => φ z * φ u := by
    refine mul_right_cancel₀ Z.ne' ?_
    rw [add_mul (1 : ℝ), sum_mul]; simp only [mul_assoc] at s1 ⊢; linarith
  have r2 : 4 * l * ev (nphi l m) J (fun φ => φ u ^ 2 * (φ u * (φ u * (φ x * φ y)))) + m * ev (nphi l m) J (fun φ => φ u * (φ u * (φ x * φ y)))
      = (1 + d) * ev (nphi l m) J (fun φ => φ x * φ y) + ∑ z, J u z * ev (nphi l m) J fun φ => φ z * (φ u * (φ x * φ y)) := by
    refine mul_right_cancel₀ Z.ne' ?_
    rw [add_mul ((1 + d) * _), sum_mul]; simp only [mul_assoc] at s2 ⊢; linarith
  have g1 : ∀ z, c4 (nphi l m) J x y u z = ev (nphi l m) J (fun φ => φ z * (φ u * (φ x * φ y))) - G (nphi l m) J x y * ev (nphi l m) J fun φ => φ z * φ u := fun z => by
    unfold c4 G4 G
    refine congrArg₂ (fun a b => a - _ * b) (congrArg _ (funext fun φ => by ring)) (congrArg _ (funext fun φ => by ring))
  have g2 : ev (nphi l m) J (fun φ => φ x * φ y * φ u ^ 4) = ev (nphi l m) J fun φ => φ u ^ 2 * (φ u * (φ u * (φ x * φ y))) := congrArg _ (funext fun φ => by ring)
  have g3 : ev (nphi l m) J (fun φ => φ u ^ 4) = ev (nphi l m) J fun φ => φ u ^ 2 * (φ u * φ u) := congrArg _ (funext fun φ => by ring)
  simp only [g1, mul_sub, sum_sub_distrib]
  have g4 : ∑ z, J u z * (G (nphi l m) J x y * ev (nphi l m) J fun φ => φ z * φ u) = G (nphi l m) J x y * ∑ z, J u z * ev (nphi l m) J fun φ => φ z * φ u := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [g4, g2, g3]
  change _ = d * G (nphi l m) J x y + _
  have g5 : G (nphi l m) J x y = ev (nphi l m) J fun φ => φ x * φ y := rfl
  rw [g5]
  linear_combination r2 - (ev (nphi l m) J fun φ => φ x * φ y) * r1

/-- Griffiths' second inequality. -/
lemma GG_le (hl : 0 < l) {J : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J x y) (x y u v : ι) :
    G (nphi l m) J x y * G (nphi l m) J u v ≤ G4 (nphi l m) J x y u v := by
  have h := griffiths_two (lam := fun _ : ι => 4 * l) (b := fun _ => m) (fun _ => by positivity) (J := J) h0 x y u v
  unfold G G4
  simp only [ev_avg hl]
  unfold S2 S4 at h
  simpa only [mul_assoc] using h

/-- The row sums of the truncated correlation bound the diagonal term. -/
theorem row_low (hl : 0 < l) (hm : |m| ≤ M) (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (h0 : ∀ x y, 0 ≤ J x y) (x y u : ι) :
    σ * c4 (nphi l m) J x y u u ≤ ((if x = u then 1 else 0) + (if y = u then 1 else 0)) * G (nphi l m) J x y + ∑ z, J u z * c4 (nphi l m) J x y u z := by
  rw [← sd_cov hl hJ]
  have k := cov_Fs hl hm s0 hs h0 x y u
  have L := nphi_law (mu := m) hl
  have t2 : Tm (nsq (ι := ι)) fun φ => φ u ^ 2 := (tm_coord u).pow 2
  have t4 : Tm (nsq (ι := ι)) fun φ => φ u ^ 4 := (tm_coord u).pow 4
  have tf : Tm (nsq (ι := ι)) fun φ => φ x * φ y := (tm_coord x).mul (tm_coord y)
  have add : ∀ {f g : (ι → ℝ) → ℝ}, Tm nsq f → Tm nsq g → ∀ a b : ℝ, ev (nphi l m) J (fun φ => a * f φ + b * g φ) = a * ev (nphi l m) J f + b * ev (nphi l m) J g := fun {f g} hf hg a b => by
    unfold ev
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← integral_const_mul, ← integral_const_mul, ← integral_add ((ev_int L J hf).const_mul a) ((ev_int L J hg).const_mul b)]
    exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun φ => by dsimp only; ring))
  have e1 : ev (nphi l m) J (fun φ => Fs l m σ (φ u)) = _ := add t4 t2 (4 * l) (m - σ)
  have e2 : ev (nphi l m) J (fun φ => φ x * φ y * Fs l m σ (φ u)) = _ := (congrArg _ (funext fun φ => by unfold Fs; ring)).trans (add (tf.mul t4) (tf.mul t2) (4 * l) (m - σ))
  rw [e1, e2] at k
  have g1 : c4 (nphi l m) J x y u u = ev (nphi l m) J (fun φ => φ x * φ y * φ u ^ 2) - G (nphi l m) J x y * ev (nphi l m) J fun φ => φ u ^ 2 := by
    unfold c4 G4 G; simp only [sq]
  rw [g1]
  have g5 : G (nphi l m) J x y = ev (nphi l m) J fun φ => φ x * φ y := rfl
  rw [g5]
  linarith

/-- **The mass and the couplings raised together.**  The constant `C = 2/σ` depends only on `l` and on the bound `M` for the masses. -/
theorem path_le (hl : 0 < l) (s0 : 0 < σ) (hs : σ * (σ + M) ≤ 2 * l) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h0 : ∀ x y, 0 ≤ A x y) {t : ℝ} (t0 : 0 ≤ t) (t1 : 2 / σ * t ≤ 1)
    (hm : |m| ≤ M) (hm' : |m + t| ≤ M) (x y : ι) :
    G (nphi l m) A x y ≤ exp (2 / σ * t) * G (nphi l (m + t)) ((1 + 2 / σ * t) • A) x y := by
  have hρ := nphi_law (mu := m) hl
  set C : ℝ := 2 / σ with hC
  have C0 : 0 < C := by positivity
  have Cσ : C * σ = 2 := by rw [hC]; field_simp
  set Q : Matrix ι ι ℝ := 1 - C • A with hQ
  have e : ∀ s, Ks A Q s = Ks ((1 + C * s) • A) 1 s := fun s => by
    ext a b; simp only [Ks, hQ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have ee : ∀ s f, ev (nphi l m) (Ks A Q s) f = ev (nphi l (m + s)) ((1 + C * s) • A) f := fun s f => by rw [e, ev_Ks hl]
  have D : ∀ s, HasDerivAt (fun s => exp (C * s) * G (nphi l m) (Ks A Q s) x y)
      (exp (C * s) * (C * G (nphi l m) (Ks A Q s) x y - 1 / 2 * ∑ u, ∑ v, Q u v * c4 (nphi l m) (Ks A Q s) x y u v)) s := fun s => by
    have h1 : HasDerivAt (fun s => exp (C * s)) (exp (C * s) * C) s := by simpa using ((hasDerivAt_id s).const_mul C).exp
    refine (h1.mul (G_ds hρ A Q x y s)).congr_deriv ?_
    ring
  have mo : MonotoneOn (fun s => exp (C * s) * G (nphi l m) (Ks A Q s) x y) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s _ => (D s).continuousAt.continuousWithinAt) (fun s _ => (D s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    rw [interior_Icc] at hs'
    rw [(D s).deriv]
    refine mul_nonneg (exp_pos _).le ?_
    have cs : C * s ≤ 1 := (mul_le_mul_of_nonneg_left hs'.2.le C0.le).trans t1
    have cs0 : 0 ≤ C * s := mul_nonneg C0.le hs'.1.le
    have ms : |m + s| ≤ M := abs_le.2 ⟨by linarith [(abs_le.1 hm).1, hs'.1], by linarith [(abs_le.1 hm').2, hs'.2]⟩
    set B : Matrix ι ι ℝ := (1 + C * s) • A with hB
    have B0 : ∀ a b, 0 ≤ B a b := fun a b => mul_nonneg (by linarith) (h0 a b)
    have gG : G (nphi l m) (Ks A Q s) x y = G (nphi l (m + s)) B x y := ee s _
    have gc : ∀ u v, c4 (nphi l m) (Ks A Q s) x y u v = c4 (nphi l (m + s)) B x y u v := fun u v => by unfold c4 G4 G; simp only [ee]; rfl
    simp only [gG, gc]
    have L' := nphi_law (mu := m + s) hl
    have G0 : 0 ≤ G (nphi l (m + s)) B x y := Spin.G_nonneg L' B0 x y
    have cn : ∀ u v, 0 ≤ c4 (nphi l (m + s)) B x y u v := fun u v => sub_nonneg.2 (GG_le hl B0 x y u v)
    have rl := sum_le_sum fun u (_ : u ∈ univ) => row_low hl ms s0 hs (hA.smul (1 + C * s)) B0 x y u
    rw [sum_add_distrib, ← sum_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), ← mul_sum] at rl
    have b1 : ∑ u, ∑ z, B u z * c4 (nphi l (m + s)) B x y u z = (1 + C * s) * ∑ u, ∑ z, A u z * c4 (nphi l (m + s)) B x y u z := by
      simp only [mul_sum]; exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by rw [hB, Matrix.smul_apply, smul_eq_mul]; ring
    have b2 : ∑ u, ∑ v, Q u v * c4 (nphi l (m + s)) B x y u v = ∑ u, c4 (nphi l (m + s)) B x y u u - C * ∑ u, ∑ z, A u z * c4 (nphi l (m + s)) B x y u z := by
      simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sum, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_assoc]
    rw [b2]
    change σ * _ ≤ _ + ∑ u, ∑ z, B u z * c4 (nphi l (m + s)) B x y u z at rl
    rw [b1] at rl
    have T0 : 0 ≤ ∑ u, ∑ z, A u z * c4 (nphi l (m + s)) B x y u z := sum_nonneg fun u _ => sum_nonneg fun z _ => mul_nonneg (h0 u z) (cn u z)
    set T := ∑ u, ∑ z, A u z * c4 (nphi l (m + s)) B x y u z
    set d := ∑ u, c4 (nphi l (m + s)) B x y u u
    set g := G (nphi l (m + s)) B x y
    have a1 : (1 + C * s) * T ≤ 2 * T := mul_le_mul_of_nonneg_right (by linarith) T0
    have a2 : C * (σ * d) ≤ C * ((1 + 1) * g + 2 * T) := mul_le_mul_of_nonneg_left (by linarith) C0.le
    rw [← mul_assoc, Cσ] at a2
    nlinarith
  have := mo (Set.left_mem_Icc.2 t0) (Set.right_mem_Icc.2 t0) t0
  simp only [mul_zero, exp_zero, one_mul] at this
  have h1 : G (nphi l m) (Ks A Q 0) x y = G (nphi l m) A x y := by simp [Ks]
  have h2 : G (nphi l m) (Ks A Q t) x y = G (nphi l (m + t)) ((1 + C * t) • A) x y := ee t _
  rwa [h1, h2] at this

end DSTriviality.GS
