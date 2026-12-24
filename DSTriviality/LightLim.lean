module

public import DSTriviality.LightLat
public import DSTriviality.LightCont

/-!
# The limit for every `α > -1/2`, and the theorem without hypotheses

`weak_free_all`: for every `α > -1/2` the scaling limit of the model of `StatementWeak.lean` is the free field on anti-de Sitter space with `Δ = α + 1`, that is `M² = Δ(Δ - 3)`.  Nothing is assumed about the free lattice model.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)
open Light

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

variable {α : ℝ}

/-- The point `y` with real coordinates. -/
def yr (y : Site) : E4 := fun i => (y i : ℝ)

/-- From the lattice to the continuum. -/
lemma lat_K (α p : ℝ) {a ε : ℝ} (a0 : 0 < a) (e0 : 0 < ε) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) :
    hgt α (x 3) * hgt α (y 3) * FL α p (Sz (rh (yr y) x) (x 3) (y 3) (bb a ε)) (x 3 * y 3) = (a ^ 2) ^ (p - α) * Kc α p ε (pt a x) (pt a y) := by
  have x1 : (1:ℝ) ≤ x 3 := by exact_mod_cast hx
  have y1 : (1:ℝ) ≤ y 3 := by exact_mod_cast hy
  have w0 : 0 < (x 3 : ℝ) * y 3 := by positivity
  have l0 : 0 < a ^ 2 := by positivity
  have b0 : 0 < bb a ε := by unfold bb; positivity
  have ρ0 := rh_nn (yr y) x
  have pos : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < Sz (rh (yr y) x) (x 3) (y 3) (bb a ε) - 2 * ((x 3 : ℝ) * y 3) * s := fun s hs => Sz_pos ρ0 b0 hs
  have s := FL_scale α (p := p) l0 pos
  have d : dq (pt a x) (pt a y) = a ^ 2 * (rh (yr y) x + ((x 3 : ℝ) - y 3) ^ 2) := by
    unfold dq rh pt yr
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · change (a * (x 3 : ℝ) - a * (y 3 : ℝ)) ^ 2 = _; ring
  have e1 : 2 * (pt a x 3 * pt a y 3) + (dq (pt a x) (pt a y) + ε ^ 2) = a ^ 2 * Sz (rh (yr y) x) (x 3) (y 3) (bb a ε) := by
    rw [d]; unfold pt Sz bb; field_simp; ring
  have e2 : pt a x 3 * pt a y 3 = a ^ 2 * ((x 3 : ℝ) * y 3) := by unfold pt; ring
  unfold Kc
  rw [e1, e2, s, Real.mul_rpow l0.le w0.le, Real.mul_rpow (by linarith) (by linarith)]
  have c : (a ^ 2) ^ (p - α) * ((a ^ 2) ^ α * (a ^ 2) ^ (-p)) = 1 := by rw [← Real.rpow_add l0, ← Real.rpow_add l0]; ring_nf; exact Real.rpow_zero _
  unfold hgt; rw [ite_eq_left hx, ite_eq_left hy]
  linear_combination (-((x 3 : ℝ) ^ α * (y 3 : ℝ) ^ α * FL α p (Sz (rh (yr y) x) (x 3) (y 3) (bb a ε)) ((x 3 : ℝ) * y 3))) * c

lemma lat_G (α : ℝ) {a ε : ℝ} (a0 : 0 < a) (e0 : 0 < ε) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) :
    hgt α (y 3) * lft α (yr y) (gF α (y 3) (bb a ε)) x = a ^ 2 * Gc α ε (pt a x) (pt a y) := by
  have := lat_K α (1 + α) a0 e0 hx hy
  rw [add_sub_cancel_right, Real.rpow_one] at this
  unfold Gc; rw [← this]; unfold lft gF; ring

lemma lat_S (α : ℝ) {a ε : ℝ} (a0 : 0 < a) (e0 : 0 < ε) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) :
    hgt α (y 3) * (hgt α (x 3) * (4 * bb a ε * FL α (3 + α) (Sv (yr y) (y 3) (bb a ε) x) (x 3 * y 3))) = a ^ 4 * Sc α ε (pt a x) (pt a y) := by
  have := lat_K α (3 + α) a0 e0 hx hy
  rw [add_sub_cancel_right, show (3:ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  push_cast at this
  unfold Sc Sv
  calc _ = 4 * bb a ε * (hgt α (x 3) * hgt α (y 3) * FL α (3 + α) (Sz (rh (yr y) x) (x 3) (y 3) (bb a ε)) (x 3 * y 3)) := by ring
    _ = _ := by rw [this]; unfold bb; field_simp

/-- The algebra. -/
lemma split_id {ι : Type*} [Fintype ι] (w u χ : ι → ℝ) (C D S E : ι → ι → ℝ) (c0 : ℝ) (hC : ∀ x y, 0 ≤ C x y) (hu : ∀ v, (1 - χ v) * u v = 0) :
    |∑ x, ∑ y, w x * u y * D x y - c0 * ∑ x, ∑ y, w x * u y * C x y| ≤ ∑ x, ∑ y, |w x| * |u y| * |D x y - (∑ v, C x v * S v y + E x y)| + ∑ x, ∑ y, |w x| * |u y| * |E x y|
      + ∑ v, (∑ x, |w x| * C x v) * |χ v * (∑ y, u y * S v y - c0 * u v)| + ∑ x, ∑ y, |w x| * |u y| * ∑ v, C x v * |(1 - χ v) * S v y| := by
  have id : ∑ x, ∑ y, w x * u y * D x y - c0 * ∑ x, ∑ y, w x * u y * C x y = ∑ x, ∑ y, w x * u y * (D x y - (∑ v, C x v * S v y + E x y)) + ∑ x, ∑ y, w x * u y * E x y
      + ∑ v, (∑ x, w x * C x v) * (χ v * (∑ y, u y * S v y - c0 * u v)) + ∑ x, ∑ y, w x * u y * ∑ v, C x v * ((1 - χ v) * S v y) := by
    have a1 : ∑ v, (∑ x, w x * C x v) * (χ v * (∑ y, u y * S v y - c0 * u v)) = ∑ x, ∑ y, w x * u y * ∑ v, C x v * (χ v * S v y) - c0 * ∑ x, ∑ y, w x * u y * C x y := by
      have t1 : ∀ v, (∑ x, w x * C x v) * (χ v * (∑ y, u y * S v y - c0 * u v)) = ∑ x, ∑ y, w x * u y * (C x v * (χ v * S v y)) - c0 * ∑ x, w x * u v * C x v := fun v => by
        have h : χ v * u v = u v := by linarith [hu v]
        rw [mul_sub, mul_sub, show χ v * (c0 * u v) = c0 * u v by linear_combination c0 * h, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      simp only [t1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
    rw [a1, ← Finset.sum_add_distrib, add_sub_assoc', ← Finset.sum_add_distrib, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ v, C x v * S v y = ∑ v, C x v * (χ v * S v y) + ∑ v, C x v * ((1 - χ v) * S v y) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [this]; ring
  have dbl : ∀ G : ι → ι → ℝ, |∑ x, ∑ y, w x * u y * G x y| ≤ ∑ x, ∑ y, |w x| * |u y| * |G x y| := fun G =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by rw [abs_mul, abs_mul]))
  rw [id]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (dbl _) (dbl _))) ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) (abs_nonneg _)
    exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hC x v)]
  · refine (dbl _).trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg (hC x v)]))

/-- The cutoff. -/
noncomputable def cut (ρ δ : ℝ) (X : E4) : ℝ := max 0 (min 1 (min (4 / δ * X 3 - 1) (ρ + 2 - ‖X‖)))

lemma cut_tst {ρ δ : ℝ} (ρ0 : 0 ≤ ρ) (δ0 : 0 < δ) : Tst (cut ρ δ) (ρ + 2) (δ / 4) 1 := by
  have pos : ∀ y, cut ρ δ y ≠ 0 → 0 < 4 / δ * y 3 - 1 ∧ 0 < ρ + 2 - ‖y‖ := fun y hy => by
    by_contra k
    refine hy (max_eq_left ((min_le_right _ _).trans ?_))
    rcases not_and_or.1 k with k | k
    · exact (min_le_left _ _).trans (not_lt.1 k)
    · exact (min_le_right _ _).trans (not_lt.1 k)
  refine ⟨by unfold cut; fun_prop, by linarith, by positivity, zero_le_one, fun y hy => by linarith [(pos y hy).2], fun y hy => ?_, fun y => ?_⟩
  · have := (pos y hy).1
    have : 1 < 4 / δ * y 3 := by linarith
    rw [div_mul_eq_mul_div, one_lt_div δ0] at this; linarith
  · unfold cut
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)

lemma cut_one {ρ δ : ℝ} (δ0 : 0 < δ) {X : E4} (h : cut ρ δ X ≠ 1) : X 3 < δ / 2 ∨ ρ + 1 < ‖X‖ := by
  by_contra k
  push Not at k
  have a : 1 ≤ 4 / δ * X 3 - 1 := by
    have : 2 ≤ 4 / δ * X 3 := by rw [div_mul_eq_mul_div, le_div_iff₀ δ0]; linarith
    linarith
  refine h ?_
  unfold cut
  rw [min_eq_left (le_min a (by linarith)), max_eq_right zero_le_one]

/-- A larger smearing at a distance. -/
lemma EL_cmp (hα : -(1 / 2) < α) {ρ z r b b' : ℝ} (ρ0 : 0 ≤ ρ) (hb : 2 ≤ b) (hb' : 2 ≤ b') (w0 : 0 ≤ z * r) (h : b' ≤ ρ + (z - r) ^ 2) :
    EL α (3 + α) (Sz ρ z r b) (z * r) ≤ 2 ^ (5 + α) * EL α (3 + α) (Sz ρ z r b') (z * r) := by
  have α1 : -1 < α := by linarith
  have c1 := EL_cont (z := z) (r := r) ρ0 hb (3 + α)
  have c2 := EL_cont (z := z) (r := r) ρ0 hb' (3 + α)
  unfold EL
  rw [← avs_mul]
  refine avs_mono α1 c1 (continuousOn_const.mul c2) fun s hs => ?_
  have p1 := pos_all (z := z) (r := r) ρ0 hb s hs
  have p2 := pos_all (z := z) (r := r) ρ0 hb' s hs
  have q : Sz ρ z r b' - 2 * (z * r) * s ≤ 2 * (Sz ρ z r b - 2 * (z * r) * s) := by
    have : 0 ≤ (z * r) * (1 - s) := mul_nonneg w0 (by linarith [hs.2])
    unfold Sz; nlinarith
  have e : ∀ q', 0 < q' → q' ≤ 5 + α → qp (Sz ρ z r b) (z * r) q' s ≤ 2 ^ (5 + α) * qp (Sz ρ z r b') (z * r) q' s := fun q' q0 q1 => by
    unfold qp
    have h1 : (Sz ρ z r b - 2 * (z * r) * s) ^ (-q') ≤ ((Sz ρ z r b' - 2 * (z * r) * s) / 2) ^ (-q') := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.div_rpow p2.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) q1) (Real.rpow_nonneg p2.le _)
  have a1 := e (3 + α) (by linarith) (by linarith)
  have a2 := e (3 + α + 2) (by linarith) (by linarith)
  have a3 := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg (z * r)) (one_sub_nn hs))
  linarith

/-- Double sums of the weights. -/
lemma dbl_bd {ι : Type*} [Fintype ι] {w u : ι → ℝ} {G : ι → ι → ℝ} {m A B : ℝ} (m0 : 0 ≤ m) (hG : ∀ x y, w x ≠ 0 → u y ≠ 0 → G x y ≤ m) (hA : ∑ x, |w x| ≤ A) (hB : ∑ y, |u y| ≤ B) :
    ∑ x, ∑ y, |w x| * |u y| * G x y ≤ A * B * m := by
  have A0 : 0 ≤ A := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hA
  have t : ∀ x y, |w x| * |u y| * G x y ≤ |w x| * |u y| * m := fun x y => by
    by_cases q : w x = 0
    · rw [q]; simp
    by_cases q' : u y = 0
    · rw [q']; simp
    exact mul_le_mul_of_nonneg_left (hG x y q q') (by positivity)
  calc _ ≤ ∑ x, ∑ y, |w x| * |u y| * m := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => t x y
    _ = (∑ x, |w x|) * (∑ y, |u y|) * m := by rw [Finset.sum_mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => abs_nonneg _) A0) m0

/-- **The covariance of the box against the smeared covariance.** -/
lemma cov_lt (hα : -(1 / 2) < α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) {η : ℝ} (η0 : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n in atTop,
    |∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * (a n ^ 2 * Gc α ε (pt (a n) x) (pt (a n) y)) - 4 * Real.pi ^ 2 * L1 α * ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y| ≤ η := by
  classical
  have α1 : -1 < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos α1
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  have Tχ := cut_tst T.ρ0 T.δ0
  set χ := cut ρ δ with hχ
  obtain ⟨k, k0, hk⟩ := resp_lt hα hf (by have := T.δ0; positivity : 0 < δ / 4) (ρ + 2)
  obtain ⟨τ, K, b0, τ0, K0, b2, hcore⟩ := core hα
  obtain ⟨CE, CE0, hedge⟩ := edge_lt hα
  set c0 := 4 * Real.pi ^ 2 * L1 α with hc0
  have c00 : 0 < c0 := by positivity
  set A1 := M1 * (2 * ρ1 + 3) ^ 4 with hA1
  set A2 := M * (2 * ρ + 3) ^ 4 with hA2
  have A10 : 0 ≤ A1 := by have := T1.M0; have := T1.ρ0; positivity
  have A20 : 0 ≤ A2 := by have := T.M0; have := T.ρ0; positivity
  set R := max ρ1 ρ
  set d := min δ1 δ
  have d0 : 0 < d := lt_min T1.δ0 T.δ0
  -- the scale of the points where the cutoff is not one
  set r := min (δ / 2) 1 with hr
  have r0 : 0 < r := lt_min (by have := T.δ0; positivity) one_pos
  obtain ⟨Mr, Mr0, hMr⟩ := ker_bd (Gc_cont hα r0) R d0
  set M3 := Ap α (3 + α) + Bp (3 + α)
  have M30 : 0 < M3 := add_pos (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  set Q := A1 * A2 * (4 * M3 * 2 ^ (5 + α) / r ^ 2 * K * Mr) + 1 with hQ
  have Q0 : 0 < Q := by have := Real.rpow_pos_of_pos two_pos (5 + α); positivity
  have J0 := (src0 hα T Tχ).eventually_le_const (by positivity : 0 < η / (8 * k))
  obtain ⟨ε1, e10, hε1⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0:ℝ))).1 J0
  have e10 : 0 < ε1 := e10
  refine ⟨min ε1 (√(η / (4 * Q))), lt_min e10 (by positivity), fun ε εp εe => ?_⟩
  have J1 := hε1 ⟨εp, εe.trans (min_le_left _ _)⟩
  have e2 : ε ^ 2 * Q ≤ η / 4 := by
    have := pow_le_pow_left₀ εp.le (εe.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at this
    calc _ ≤ η / (4 * Q) * Q := mul_le_mul_of_nonneg_right this Q0.le
      _ = _ := by field_simp
  obtain ⟨Mε, Mε0, hMε⟩ := ker_bd (Gc_cont hα εp) R d0
  have wc : ContinuousOn (fun z : E4 × E4 => (z.1 3 * z.2 3) ^ α) HU :=
    (by fun_prop : Continuous fun z : E4 × E4 => z.1 3 * z.2 3).continuousOn.rpow_const fun z (hz : 0 < z.1 3 ∧ 0 < z.2 3) => Or.inl (mul_pos hz.1 hz.2).ne'
  obtain ⟨Mw, Mw0, hMw⟩ := ker_bd wc R d0
  obtain ⟨a0, a1, a2⟩ := B
  -- the Riemann sum
  set H : E4 × E4 → ℝ := fun z => χ z.1 * ww h z.2 * Sc α ε z.1 z.2 with hH
  obtain ⟨Hc, CH, CH0, Hb⟩ := prod_ok Tχ T (Sc_cont hα εp)
  have RO := riemO (H := H) Hc (C := max CH (c0 * M)) (R := ρ + 2) (u := fun X => c0 * (χ X * ww h X)) (le_max_of_le_left CH0) (by have := T.ρ0; linarith) (fun z => (Hb z).trans (le_max_left _ _))
    (fun z hz => ⟨Tχ.far _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)), (T.far _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (by linarith)⟩)
    (continuous_const.mul (Tχ.cont.mul T.cont)) (fun X => le_max_of_le_right (by
      rw [abs_mul c0, abs_mul (χ X), abs_of_pos c00]
      refine mul_le_mul_of_nonneg_left ?_ c00.le
      calc _ ≤ 1 * M := mul_le_mul (Tχ.bd _) (T.bd _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _)) (fun X hX => Tχ.far _ (left_ne_zero_of_mul (right_ne_zero_of_mul hX))) a0 a1
  have J2 : ∀ᶠ n in atTop, a n ^ 4 * ∑' v : Z4, |a n ^ 4 * ∑' q : Z4, H (pt (a n) v, pt (a n) q) - c0 * (χ (pt (a n) v) * ww h (pt (a n) v))| ≤ η / (4 * k) := by
    refine RO.eventually_le_const (lt_of_le_of_lt J1 ?_)
    exact div_lt_div_of_pos_left η0 (by positivity) (by linarith)
  -- the parameters
  have bt : ∀ e : ℝ, 0 < e → Tendsto (fun n => bb (a n) e) atTop atTop := fun e e0 => by
    have : Tendsto (fun n => (a n / e) ^ 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (a1.div_const e).pow 2, Eventually.of_forall fun n => ?_⟩
      have := a0 n; simp only [Set.mem_Ioi]; positivity
    refine (tendsto_inv_nhdsGT_zero.comp this).congr fun n => ?_
    simp only [Function.comp_def, bb, one_div]
  have t1 : Tendsto (fun n => A1 * A2 * (K * Mε) * bb (a n) ε ^ (-τ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop τ0).comp (bt ε εp)).const_mul (A1 * A2 * (K * Mε))
    rw [mul_zero] at this; exact this
  have t3 : Tendsto (fun n => A1 * A2 * (Mw * CE) * ((a n * N n) ^ 2) ^ (-(1 + α))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + α)).comp ((tendsto_pow_atTop two_ne_zero).comp a2)).const_mul (A1 * A2 * (Mw * CE))
    rw [mul_zero] at this; exact this
  filter_upwards [J2, t1.eventually_le_const (by positivity : 0 < η / 4), t3.eventually_le_const (by positivity : 0 < η / 4), (bt ε εp).eventually_ge_atTop b0, (bt r r0).eventually_ge_atTop b0,
    a1.eventually_le_const one_pos, a2.eventually_ge_atTop (5 * ρ), a2.eventually_ge_atTop (ρ + 2), a2.eventually_gt_atTop 0] with n j2 j1 j3 j4 j5 j6 j7 j8 j9
  have p := a0 n
  set A := a n
  set b := bb A ε with hb
  set b' := bb A r with hb'
  have hN : 1 ≤ N n := by
    by_contra k'
    have : N n = 0 := by omega
    rw [this] at j9; simp at j9
  have N0 : (0:ℝ) < N n := by exact_mod_cast hN
  have ul : ∀ x : Site, ws A h x = la A (ww h) x := fun x => ws_la hh p x
  have wl : ∀ x : Site, ws A f x = la A (ww f) x := fun x => ws_la hf p x
  have un : ∀ x : Site, ws A h x ≠ 0 → ww h (pt A x) ≠ 0 := fun x hx q => hx (by rw [ul, la, q, mul_zero])
  have wn : ∀ x : Site, ws A f x ≠ 0 → ww f (pt A x) ≠ 0 := fun x hx q => hx (by rw [wl, la, q, mul_zero])
  have L1' : ∑ x : half (N n), |ws A f x| ≤ A1 / A := by
    simp only [wl]; rw [Finset.sum_coe_sort (half (N n)) fun x => |la A (ww f) x|]; exact l1_bd T1 p j6 _
  have L2' : ∑ x : half (N n), |ws A h x| ≤ A2 / A := by
    simp only [ul]; rw [Finset.sum_coe_sort (half (N n)) fun x => |la A (ww h) x|]; exact l1_bd T p j6 _
  have h3 : ∀ x : half (N n), 1 ≤ (x : Site) 3 := fun x => (mem_hf.1 x.2).2
  have h3' : ∀ x : half (N n), (0:ℝ) ≤ ((x : Site) 3 : ℝ) := fun x => by have : (1:ℝ) ≤ ((x : Site) 3 : ℝ) := by exact_mod_cast h3 x
                                                                         linarith
  have in1 : ∀ x : Site, ws A f x ≠ 0 → ‖pt A x‖ ≤ R ∧ d ≤ pt A x 3 := fun x hx => ⟨(T1.far _ (wn x hx)).trans (le_max_left _ _), (min_le_left _ _).trans (T1.low _ (wn x hx))⟩
  have in2 : ∀ x : Site, ws A h x ≠ 0 → ‖pt A x‖ ≤ R ∧ d ≤ pt A x 3 := fun x hx => ⟨(T.far _ (un x hx)).trans (le_max_right _ _), (min_le_right _ _).trans (T.low _ (un x hx))⟩
  set S : half (N n) → half (N n) → ℝ := fun v y => A ^ 4 * Sc α ε (pt A v) (pt A y) with hS
  set E : half (N n) → half (N n) → ℝ := fun x y => hgt α ((y : Site) 3) * ∑ v : half (N n), greenC α (N n) x v * exo (N n) (lft α (yr y) (gF α ((y : Site) 3) b)) v with hE
  have χ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1 := fun X => ⟨le_max_left _ _, (le_abs_self _).trans (Tχ.bd X)⟩
  have far1 : ∀ v : Site, (1 - χ (pt A v)) * ws A h v = 0 := fun v => by
    by_contra q
    have u0 := un v (right_ne_zero_of_mul q)
    have x1 : χ (pt A v) ≠ 1 := fun k' => (left_ne_zero_of_mul q) (by rw [k', sub_self])
    have := T.δ0
    rcases cut_one T.δ0 x1 with k' | k'
    · linarith [T.low _ u0]
    · linarith [T.far _ u0]
  have SP := split_id (fun x : half (N n) => ws A f x) (fun y : half (N n) => ws A h y) (fun v : half (N n) => χ (pt A v)) (fun x y => greenC α (N n) x y) (fun x y => A ^ 2 * Gc α ε (pt A x) (pt A y)) S E c0
    (fun x y => green_nn α x y) (fun v => far1 v)
  refine SP.trans ?_
  -- the first term
  have P1 : ∑ x : half (N n), ∑ y : half (N n), |ws A f x| * |ws A h y| * |A ^ 2 * Gc α ε (pt A x) (pt A y) - (∑ v, greenC α (N n) x v * S v y + E x y)| ≤ η / 4 := by
    have Bp0 : 0 ≤ b ^ (-τ) := Real.rpow_nonneg (by linarith) _
    refine (dbl_bd (m := K * b ^ (-τ) * (A ^ 2 * Mε)) (by positivity) (fun x y hx hy => ?_) L1' L2').trans (le_trans (le_of_eq ?_) j1)
    · have c := (hcore (yr y) ((y : Site) 3) b (h3' y) j4 (N n) x).1
      have g0 := hgt_nn α ((y : Site) 3)
      have G := lat_G α p εp (h3 x) (h3 y)
      rw [← hb] at G
      have e : A ^ 2 * Gc α ε (pt A x) (pt A y) - (∑ v : half (N n), greenC α (N n) x v * S v y + E x y) = hgt α ((y : Site) 3) * (lft α (yr y) (gF α ((y : Site) 3) b) x - (∑ v : half (N n), greenC α (N n) x v * (hgt α ((v : Site) 3) * (4 * b * FL α (3 + α) (Sv (yr y) ((y : Site) 3) b v) ((v : Site) 3 * (y : Site) 3))) + ∑ v : half (N n), greenC α (N n) x v * exo (N n) (lft α (yr y) (gF α ((y : Site) 3) b)) v)) := by
        rw [mul_sub, mul_add, G, hE, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hS]; dsimp only; rw [← lat_S α p εp (h3 v) (h3 y)]; ring
      rw [e, abs_mul, abs_of_nonneg g0]
      calc _ ≤ hgt α ((y : Site) 3) * (K * b ^ (-τ) * lft α (yr y) (gF α ((y : Site) 3) b) x) := mul_le_mul_of_nonneg_left c g0
        _ = K * b ^ (-τ) * (A ^ 2 * Gc α ε (pt A x) (pt A y)) := by rw [← G]; ring
        _ ≤ _ := by
            have i1 := in1 _ hx
            have i2 := in2 _ hy
            have := (le_abs_self _).trans (hMε _ _ i1.1 i1.2 i2.1 i2.2)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
    · field_simp
  -- the outer boundary
  have P2 : ∑ x : half (N n), ∑ y : half (N n), |ws A f x| * |ws A h y| * |E x y| ≤ η / 4 := by
    refine (dbl_bd (m := (A ^ 2) ^ (-α) * Mw * (CE * ((N n : ℝ) ^ 2) ^ (-(1 + α)))) (by positivity) (fun x y hx hy => ?_) L1' L2').trans (le_trans (le_of_eq ?_) j3)
    · have i1 := in1 _ hx
      have i2 := in2 _ hy
      have g0 := hgt_nn α ((y : Site) 3)
      have c := hedge (N n) hN b (b2.trans j4) y (fun i => by
        have := (norm_le_pi_norm (pt A y) i).trans (T.far _ (un _ hy))
        rw [Real.norm_eq_abs, pt, abs_mul, abs_of_pos p] at this
        refine le_of_mul_le_mul_left (a := A) ?_ p
        linarith) (h3 y) x
      have Ea : |E x y| = E x y := abs_of_nonneg (mul_nonneg g0 c.1)
      rw [Ea]
      refine (show E x y ≤ _ from mul_le_mul_of_nonneg_left c.2 g0).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have m := (le_abs_self _).trans (hMw _ _ i1.1 i1.2 i2.1 i2.2)
      dsimp only at m
      have x1 := h3' x
      have y1 := h3' y
      have e : hgt α ((y : Site) 3) * hgt α ((x : Site) 3) = (A ^ 2) ^ (-α) * (pt A x 3 * pt A y 3) ^ α := by
        have : pt A (x : Site) 3 * pt A (y : Site) 3 = A ^ 2 * (((x : Site) 3 : ℝ) * ((y : Site) 3 : ℝ)) := by unfold pt; ring
        rw [this, Real.mul_rpow (by positivity) (mul_nonneg x1 y1), ← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul, Real.mul_rpow x1 y1]
        unfold hgt; rw [ite_eq_left (h3 x), ite_eq_left (h3 y)]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left m (by positivity)
    · have e : ((A * N n) ^ 2) ^ (-(1 + α)) = (A ^ 2)⁻¹ * (A ^ 2) ^ (-α) * ((N n : ℝ) ^ 2) ^ (-(1 + α)) := by
        rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), show -(1 + α) = -1 + -α by ring, Real.rpow_add (by positivity : 0 < A ^ 2), Real.rpow_neg_one]
      rw [e]; field_simp
  -- the source near the support
  have P3 : ∑ v : half (N n), (∑ x : half (N n), |ws A f x| * greenC α (N n) x v) * |χ (pt A v) * (∑ y : half (N n), ws A h y * S v y - c0 * ws A h v)| ≤ η / 4 := by
    have s1 : ∀ v : half (N n), χ (pt A v) * (∑ y : half (N n), ws A h y * S v y - c0 * ws A h v) = A ^ 3 * (A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v))) := fun v => by
      rw [tsum_eq_sum (s := half (N n)) fun q hq => ?_]
      · rw [← Finset.sum_coe_sort (half (N n)), ul, la, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [ul, la, hS, hH]; ring
        · ring
      · by_contra k'
        exact hq (supp_half T p (by linarith) (right_ne_zero_of_mul (left_ne_zero_of_mul k')))
    have s2 : ∀ v : half (N n), (∑ x : half (N n), |ws A f x| * greenC α (N n) x v) * |χ (pt A v) * (∑ y : half (N n), ws A h y * S v y - c0 * ws A h v)| ≤ k * A * (A ^ 3 * |A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v))|) := fun v => by
      rw [s1, abs_mul, abs_of_pos (pow_pos p 3)]
      by_cases q : χ (pt A v) = 0
      · have : A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v)) = 0 := by simp only [hH, q]; simp
        rw [this]; simp
      · exact mul_le_mul_of_nonneg_right (hk A p j6 (N n) v (Tχ.low _ q) (Tχ.far _ q)) (by positivity)
    refine (Finset.sum_le_sum fun v _ => s2 v).trans ?_
    have s3 : ∑' v : Z4, |A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v))| = ∑ v : half (N n), |A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v))| := by
      rw [tsum_eq_sum (s := half (N n)) fun v hv => ?_, ← Finset.sum_coe_sort (half (N n))]
      have q : χ (pt A v) = 0 := by by_contra k'; exact hv (supp_half Tχ p j8 k')
      simp only [hH, q]; simp
    rw [s3] at j2
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc _ = k * (A ^ 4 * ∑ v : half (N n), |A ^ 4 * ∑' q : Z4, H (pt A v, pt A q) - c0 * (χ (pt A v) * ww h (pt A v))|) := by ring
      _ ≤ k * (η / (4 * k)) := mul_le_mul_of_nonneg_left j2 k0.le
      _ = _ := by field_simp
  -- the source far from the support
  have P4 : ∑ x : half (N n), ∑ y : half (N n), |ws A f x| * |ws A h y| * ∑ v : half (N n), greenC α (N n) x v * |(1 - χ (pt A v)) * S v y| ≤ η / 4 := by
    have q2 := Real.rpow_pos_of_pos two_pos (5 + α)
    set cc := 4 * M3 * 2 ^ (5 + α) * (ε ^ 2 / r ^ 2) with hcc
    have cc0 : 0 ≤ cc := by positivity
    refine (dbl_bd (m := cc * (K * (A ^ 2 * Mr))) (by positivity) (fun x y hx hy => ?_) L1' L2').trans (le_trans ?_ e2)
    · have i1 := in1 _ hx
      have i2 := in2 _ hy
      have g0 := hgt_nn α ((y : Site) 3)
      have u0 := un _ hy
      have c := (hcore (yr y) ((y : Site) 3) b' (h3' y) j5 (N n) x).2
      have G := lat_G α p r0 (h3 x) (h3 y)
      rw [← hb'] at G
      have t : ∀ v : half (N n), |(1 - χ (pt A v)) * S v y| ≤ cc * (hgt α ((y : Site) 3) * (hgt α ((v : Site) 3) * (b' * EL α (3 + α) (Sv (yr y) ((y : Site) 3) b' v) ((v : Site) 3 * (y : Site) 3)))) := fun v => by
        have gv := hgt_nn α ((v : Site) 3)
        have b'0 : 0 < b' := by linarith
        have ρ0 := rh_nn (yr y) v
        have E0 := EL_nn (z := ((v : Site) 3 : ℝ)) (r := ((y : Site) 3 : ℝ)) α1 ρ0 (b2.trans j5) (3 + α)
        by_cases q : χ (pt A v) = 1
        · rw [q, sub_self, zero_mul, abs_zero]; unfold Sv; positivity
        · have x01 := χ01 (pt A v)
          have dist : r ≤ ‖pt A v - pt A y‖ := by
            rcases cut_one T.δ0 q with k' | k'
            · refine (min_le_left _ _).trans ?_
              refine le_trans ?_ (norm_le_pi_norm _ 3)
              rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
              refine le_trans ?_ (le_abs_self _)
              linarith [T.low _ u0]
            · refine (min_le_right _ _).trans ?_
              have := norm_sub_norm_le (pt A v) (pt A y)
              linarith [T.far _ u0]
          have sep : b' ≤ rh (yr y) v + (((v : Site) 3 : ℝ) - ((y : Site) 3 : ℝ)) ^ 2 := by
            have h1 := (pow_le_pow_left₀ r0.le dist 2).trans (S4.sq_sum_ge _)
            have e : ∑ i, (pt A v - pt A y) i ^ 2 = A ^ 2 * (rh (yr y) v + (((v : Site) 3 : ℝ) - ((y : Site) 3 : ℝ)) ^ 2) := by
              unfold rh pt yr
              rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
              · change (A * ((v : Site) 3 : ℝ) - A * ((y : Site) 3 : ℝ)) ^ 2 = _; ring
            rw [e] at h1
            have : b' = r ^ 2 / A ^ 2 := by rw [hb']; unfold bb; field_simp
            rw [this, div_le_iff₀ (by positivity)]; linarith
          have cmp := EL_cmp hα ρ0 (b2.trans j4) (b2.trans j5) (mul_nonneg (h3' v) (h3' y)) sep
          have F3 := (FL_EL (z := ((v : Site) 3 : ℝ)) (r := ((y : Site) 3 : ℝ)) hα ρ0 (b2.trans j4) (by linarith : 0 < 3 + α))
          have E1 := EL_nn (z := ((v : Site) 3 : ℝ)) (r := ((y : Site) 3 : ℝ)) α1 ρ0 (b2.trans j4) (3 + α)
          have F0 : 0 ≤ FL α (3 + α) (Sz (rh (yr y) v) ((v : Site) 3) ((y : Site) 3) b) ((v : Site) 3 * (y : Site) 3) := le_trans (mul_nonneg (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le E1) F3.1
          have bb0 : 0 < b := by linarith
          have be : b = ε ^ 2 / r ^ 2 * b' := by rw [hb, hb']; unfold bb; field_simp
          have Se : S v y = hgt α ((y : Site) 3) * (hgt α ((v : Site) 3) * (4 * b * FL α (3 + α) (Sv (yr y) ((y : Site) 3) b v) ((v : Site) 3 * (y : Site) 3))) := by rw [hS]; exact (lat_S α p εp (h3 v) (h3 y)).symm
          have S0 : 0 ≤ S v y := by rw [Se]; unfold Sv; positivity
          rw [abs_mul, abs_of_nonneg S0, abs_of_nonneg (by linarith)]
          refine (mul_le_of_le_one_left S0 (by linarith)).trans ?_
          rw [Se]; unfold Sv
          have F4 := F3.2.trans (mul_le_mul_of_nonneg_left cmp M30.le)
          calc _ ≤ hgt α ((y : Site) 3) * (hgt α ((v : Site) 3) * (4 * b * (M3 * (2 ^ (5 + α) * EL α (3 + α) (Sz (rh (yr y) v) ((v : Site) 3) ((y : Site) 3) b') ((v : Site) 3 * (y : Site) 3))))) := by gcongr
            _ = _ := by rw [hcc]; nth_rw 1 [be]; ring
      calc _ ≤ ∑ v : half (N n), greenC α (N n) x v * (cc * (hgt α ((y : Site) 3) * (hgt α ((v : Site) 3) * (b' * EL α (3 + α) (Sv (yr y) ((y : Site) 3) b' v) ((v : Site) 3 * (y : Site) 3))))) := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (t v) (green_nn α x v)
        _ = cc * (hgt α ((y : Site) 3) * ∑ v : half (N n), greenC α (N n) x v * (hgt α ((v : Site) 3) * (b' * EL α (3 + α) (Sv (yr y) ((y : Site) 3) b' v) ((v : Site) 3 * (y : Site) 3)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ cc * (hgt α ((y : Site) 3) * (K * lft α (yr y) (gF α ((y : Site) 3) b') x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c g0) cc0
        _ = cc * (K * (A ^ 2 * Gc α r (pt A x) (pt A y))) := by rw [← G]; ring
        _ ≤ _ := by
            have := (le_abs_self _).trans (hMr _ _ i1.1 i1.2 i2.1 i2.2)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) K0.le) cc0
    · have e : A1 / A * (A2 / A) * (cc * (K * (A ^ 2 * Mr))) = ε ^ 2 * (A1 * A2 * (4 * M3 * 2 ^ (5 + α) / r ^ 2 * K * Mr)) := by rw [hcc]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by rw [hQ]; linarith) (by positivity)
  linarith

/-- `a → 0` at fixed `ε`. -/
lemma expl_lt (hα : -(1 / 2) < α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) {ε : ℝ} (e0 : 0 < ε) :
    Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * (a n ^ 2 * Gc α ε (pt (a n) x) (pt (a n) y))) atTop (𝓝 (∫ z : E4 × E4, ww f z.1 * ww h z.2 * Gc α ε z.1 z.2)) := by
  classical
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  obtain ⟨a0, a1, a2⟩ := B
  obtain ⟨Hc, C, C0, Hb⟩ := prod_ok T1 T (Gc_cont hα e0)
  have R := riemH Hc C0 (R := max ρ1 ρ) Hb (fun z hz => ⟨(T1.far _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (le_max_left _ _), (T.far _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (le_max_right _ _)⟩) a0 a1
  refine R.congr' ?_
  filter_upwards [a2.eventually_ge_atTop ρ1, a2.eventually_ge_atTop ρ] with n h1 h2
  have p := a0 n
  rw [tsum_eq_sum (s := half (N n) ×ˢ half (N n)) fun q hq => ?_, Finset.sum_product, Finset.mul_sum, ← Finset.sum_coe_sort (half (N n))]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (half (N n))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ws_la hf p, ws_la hh p]
    simp only [la]; ring
  · by_contra k
    exact hq (Finset.mem_product.2 ⟨supp_half T1 p h1 (left_ne_zero_of_mul (left_ne_zero_of_mul k)), supp_half T p h2 (right_ne_zero_of_mul (left_ne_zero_of_mul k))⟩)

/-- **Lemma 2 of the note, for every `α > -1/2`.** -/
theorem green_limit_all (hα : -(1 / 2) < α) : GreenLimit α (greenA α) := by
  refine ⟨is_greenA hα, fun a N B f h hf hh => ?_⟩
  change Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y) atTop _
  have pi0 := Real.pi_pos
  have l0 := L1_pos (by linarith : -1 < α)
  set c0 := 4 * Real.pi ^ 2 * L1 α with hc0
  have p0 : 0 < c0 := by positivity
  suffices H : Tendsto (fun n => c0 * ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y) atTop (𝓝 (c0 * ∫ z, dens (greenA α) f h z)) by
    have := H.const_mul c0⁻¹
    simpa only [inv_mul_cancel_left₀ p0.ne'] using this
  refine Metric.tendsto_atTop'.2 fun η η0 => ?_
  obtain ⟨ε0, e0, H⟩ := cov_lt hα hf hh B (by positivity : 0 < η / 4)
  have l0 := Metric.tendsto_nhds.1 (expl0 hα hf hh) (η / 4) (by positivity)
  have l00 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc 0 ε0 := Ioc_mem_nhdsGT e0
  obtain ⟨ε, h1, h2, h3⟩ := (l0.and l00).exists
  have l1 := Metric.tendsto_nhds.1 (expl_lt hα hf hh B h2) (η / 4) (by positivity)
  obtain ⟨n0, hn⟩ := eventually_atTop.1 ((H ε h2 h3).and l1)
  refine ⟨n0, fun n hn' => ?_⟩
  obtain ⟨k1, k2⟩ := hn n hn'.le
  rw [Real.dist_eq] at h1 k2 ⊢
  rw [abs_lt] at h1 k2 ⊢
  rw [abs_le] at k1
  constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, k2.1, k2.2]

/-- **Anti-de Sitter space with a rapidly vanishing coupling, for every `α > -1/2`**: the scaling limit is the free field with `Δ = α + 1`.  Nothing is assumed about the free lattice model. -/
theorem weak_free_all (hα : -(1 / 2) < α) : WeakFree α (greenA α) :=
  weak_free (by linarith) (green_bound_all hα) (green_limit_all hα)

end FlatTriviality
