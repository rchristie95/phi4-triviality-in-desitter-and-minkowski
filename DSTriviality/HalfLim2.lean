module

public import DSTriviality.HalfLim

/-!
# The limit for `α = 0` and `α = 1`, and the theorems without hypotheses

`weak_free0`, `weak_free1`: for `α = 0` and `α = 1` the scaling limit of the model of `StatementWeak.lean` is the free field with `M² = -2` and `Δ = 1`, or `Δ = 2`.  Nothing is assumed about the free lattice model.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)

set_option maxHeartbeats 1000000

namespace FlatTriviality

variable {α s : ℝ} {c : ℤ}

/-- The covariance applied to a source is of order `a`. -/
lemma resp_bd (I : Im α c s) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : ∃ k : ℝ, 0 < k ∧ ∀ a, 0 < a → a ≤ 1 → ∀ N, ∀ y : half N, ∑ x : half N, |ws a f x| * greenC α N x y ≤ k * a := by
  classical
  obtain ⟨k, k0, hk⟩ := green_le I
  obtain ⟨K, M, K1, M0, h⟩ := supp_bulk hf
  obtain ⟨d, d0, hd⟩ := src_sum (α := 0) K1
  refine ⟨M * (2 * k) * d + 1, by positivity, fun a a0 a1 N y => ?_⟩
  obtain ⟨L1, L2, -⟩ := sc_le a0 a1
  set L := sc a
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  set X := (half N).filter fun x => f (pt a x) ≠ 0
  have y3 := (mem_hf.1 y.2).2
  have B : Bulk X L K := ⟨fun x hx => (h _ a0 a1 x (Finset.mem_filter.1 hx).2).1, fun x hx => (h _ a0 a1 x (Finset.mem_filter.1 hx).2).2.1⟩
  have w1 : ∀ x : half N, |ws a f x| ≤ if (x : Site) ∈ X then M * ((L : ℝ) ^ 3)⁻¹ else 0 := fun x => by
    by_cases q : f (pt a x) = 0
    · have : ws a f x = 0 := by unfold ws; rw [q]; ring
      rw [this, abs_zero]; split_ifs <;> positivity
    · rw [ite_eq_left (Finset.mem_filter.2 ⟨x.2, q⟩)]; exact (h _ a0 a1 x q).2.2
  have g1 : ∀ x : half N, greenC α N x y ≤ 2 * k * Om 0 x y := fun x => by
    have x3 := (mem_hf.1 x.2).2
    have e : Om 0 (x : Site) y = (rs (x : Site) y ^ 2)⁻¹ := by unfold Om; rw [Real.rpow_zero, mul_one]
    have r : 0 < rs (x : Site) y ^ 2 := by have := rs_one (x : Site) y; positivity
    calc _ ≤ k * FF c s 64 y x := hk N x y
      _ ≤ k * (2 * ps 64 ((x : Site) - y)) := mul_le_mul_of_nonneg_left (FF_nn I (by norm_num) x3 y3).2 k0.le
      _ ≤ k * (2 * (rs (x : Site) y ^ 2)⁻¹) := by gcongr; exact inv_anti₀ r (rs_sq _ _)
      _ = _ := by rw [e]; ring
  have O0 : ∀ x ∈ half N, 0 ≤ Om 0 x y := fun x _ => by unfold Om; rw [Real.rpow_zero]; positivity
  have S := hd L L1 X (fun x hx => (mem_hf.1 (Finset.mem_filter.1 hx).1).2) B y y3
  have S' : ∑ x ∈ X, Om 0 x y ≤ d * (L : ℝ) ^ 2 := by
    refine S.trans (mul_le_mul_of_nonneg_left ?_ d0.le)
    have rL : (L : ℝ) ≤ rr L y := le_max_left _ _
    have r2 : rr L (y : Site) ^ (-2 - 2 * (0:ℝ)) = (rr L (y : Site) ^ 2)⁻¹ := by
      rw [show (-2 - 2 * (0:ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    rw [r2, Real.rpow_zero, mul_one, show (4 + (0:ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc _ ≤ (L : ℝ) ^ 4 * ((L : ℝ) ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  have Li : (L : ℝ)⁻¹ ≤ a := by rw [inv_le_comm₀ L0 a0, ← one_div]; exact L2
  calc _ ≤ ∑ x : half N, |ws a f x| * (2 * k * Om 0 x y) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (g1 x) (abs_nonneg _)
    _ ≤ M * ((L : ℝ) ^ 3)⁻¹ * ∑ x ∈ X, 2 * k * Om 0 x y := sup_sum (Finset.filter_subset _ _) w1 (g := fun x => 2 * k * Om 0 x y) fun x hx => mul_nonneg (by positivity) (O0 x hx)
    _ = M * ((L : ℝ) ^ 3)⁻¹ * (2 * k) * ∑ x ∈ X, Om 0 x y := by rw [← Finset.mul_sum]; ring
    _ ≤ M * ((L : ℝ) ^ 3)⁻¹ * (2 * k) * (d * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left S' (by positivity)
    _ = M * (2 * k) * d * (L : ℝ)⁻¹ := by field_simp
    _ ≤ M * (2 * k) * d * a := mul_le_mul_of_nonneg_left Li (by positivity)
    _ ≤ _ := by nlinarith

/-- What the outer boundary of the box contributes. -/
lemma edge_bd (I : Im α c s) {a b ρ : ℝ} (a0 : 0 < a) (hb : 0 < b) {N : ℕ} (hN : ρ < a * N) (x y : half N) (hy : ‖pt a y‖ ≤ ρ) :
    0 ≤ ∑ v, greenC α N x v * exo N (FF c s b y) v ∧ ∑ v, greenC α N x v * exo N (FF c s b y) v ≤ 2 * a ^ 2 / (a * N - ρ) ^ 2 := by
  have y3 := (mem_hf.1 y.2).2
  set m := 2 * a ^ 2 / (a * N - ρ) ^ 2 with hm
  have d0 : 0 < a * N - ρ := by linarith
  have m0 : 0 ≤ m := by positivity
  have out : ∀ w : Site, w ∉ half N → 1 ≤ w 3 → FF c s b y w ≤ m := fun w hw w3 => by
    refine (FF_nn I hb w3 y3).2.trans ?_
    obtain ⟨i, hi⟩ : ∃ i, (N : ℤ) < |w i| := by
      by_contra k; push Not at k; exact hw (mem_hf.2 ⟨k, w3⟩)
    have h1 : (N : ℝ) < |(w i : ℝ)| := by exact_mod_cast hi
    have h2 := (norm_le_pi_norm (pt a y) i).trans hy
    rw [Real.norm_eq_abs, pt, abs_mul, abs_of_pos a0] at h2
    have h3 : a * N - ρ ≤ a * |((w i : ℝ) - y.1 i)| := by
      have := abs_sub_abs_le_abs_sub (w i : ℝ) (y.1 i)
      nlinarith
    have h4 : ((w i : ℝ) - y.1 i) ^ 2 ≤ sqv (w - y) := by
      have := Finset.single_le_sum (f := fun i => (((w - y.1) i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      simpa [sqv] using this
    have h5 : (a * N - ρ) ^ 2 ≤ a ^ 2 * (sqv (w - y) + b) := by
      calc _ ≤ (a * |((w i : ℝ) - y.1 i)|) ^ 2 := pow_le_pow_left₀ d0.le h3 2
        _ = a ^ 2 * ((w i : ℝ) - y.1 i) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ _ := by gcongr; linarith
    unfold ps
    have q : 0 < sqv (w - y) + b := by linarith [sqv_nn (w - (y : Site))]
    rw [hm, ← div_eq_mul_inv, div_le_div_iff₀ q (by positivity)]
    linarith
  have e1 : ∀ v : half N, exo N (FF c s b y) v ≤ m * ∑ w : half N, formK α N v w := fun v => by
    refine (exo_mono (v := fun _ => m) (fun w hw w3 => out w hw w3) v).trans ?_
    have : exo N (fun _ => m) (v : Site) = m * exo N (fun _ => 1) (v : Site) := by
      unfold exo nbs; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_add, mul_ite, mul_ite, mul_one, mul_zero]
    rw [this]; exact mul_le_mul_of_nonneg_left (form_one I v) m0
  have e0 : ∀ v : half N, 0 ≤ exo N (FF c s b y) v := fun v => exo_nn (fun w hw => (FF_nn I hb hw y3).1) v
  refine ⟨Finset.sum_nonneg fun v _ => mul_nonneg (green_nn α x v) (e0 v), ?_⟩
  calc _ ≤ ∑ v, greenC α N x v * (m * ∑ w : half N, formK α N v w) := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (e1 v) (green_nn α x v)
    _ = m * ∑ v, greenC α N x v * ∑ w : half N, formK α N v w * (fun _ => (1:ℝ)) w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by simp only [mul_one]; ring
    _ = m := by rw [green_app α (fun _ => 1) x, mul_one]

/-- **The covariance of the box against the explicit function.** -/
lemma cov_close (I : Im α c s) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) {η : ℝ} (η0 : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n in atTop,
    |∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * FF c s (bb (a n) ε) y x - 4 * Real.pi ^ 2 * ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y| ≤ η := by
  classical
  obtain ⟨k, k0, hk⟩ := resp_bd I hf
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  obtain ⟨ε0, e0, H⟩ := src_close I T B (by positivity : 0 < η / (2 * k))
  refine ⟨ε0, e0, fun ε εp εe => ?_⟩
  obtain ⟨a0, a1, a2⟩ := B
  set C1 := M1 * (2 * ρ1 + 3) ^ 4 with hC1
  set C := M * (2 * ρ + 3) ^ 4 with hC
  have C10 : 0 ≤ C1 := by have := T1.M0; have := T1.ρ0; positivity
  have C0 : 0 ≤ C := by have := T.M0; have := T.ρ0; positivity
  have dl : Tendsto (fun n => C1 * C * 2 / (a n * N n - ρ) ^ 2) atTop (𝓝 0) :=
    Tendsto.const_div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-ρ) a2)) _
  filter_upwards [H ε εp εe, a1.eventually_le_const one_pos, a2.eventually_gt_atTop ρ, dl.eventually_le_const (by positivity : 0 < η / 2)] with n h1 h2 h3 h4
  have p := a0 n
  set A := a n
  set b := bb A ε
  have b0 : 0 < b := by simp only [b, bb]; positivity
  set w : half (N n) → ℝ := fun x => ws A f x
  set u : half (N n) → ℝ := fun x => ws A h x
  set R : half (N n) → ℝ := fun v => ∑ y : half (N n), u y * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y)) - 4 * Real.pi ^ 2 * u v with hR
  set E : half (N n) → half (N n) → ℝ := fun x y => ∑ v, greenC α (N n) x v * exo (N n) (FF c s b y) v with hE
  have g : ∀ x y : half (N n), FF c s b y x = ∑ v, greenC α (N n) x v * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y)) + E x y := fun x y => by
    have := green_app α (fun v : half (N n) => FF c s b y v) x
    simp only [form_FF I] at this
    rw [← this, hE, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have id : ∑ x, ∑ y, w x * u y * FF c s b y x - 4 * Real.pi ^ 2 * ∑ x, ∑ y, w x * u y * greenC α (N n) x y
      = ∑ v, (∑ x, w x * greenC α (N n) x v) * R v + ∑ x, ∑ y, w x * u y * E x y := by
    have e1 : ∑ x, ∑ y, w x * u y * FF c s b y x = ∑ x, ∑ y, w x * u y * ∑ v, greenC α (N n) x v * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y)) + ∑ x, ∑ y, w x * u y * E x y := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by rw [g]; ring
    have e2 : ∑ x, ∑ y, w x * u y * ∑ v, greenC α (N n) x v * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y))
        = ∑ v, (∑ x, w x * greenC α (N n) x v) * ∑ y, u y * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y)) := by
      calc _ = ∑ x, ∑ v, ∑ y, w x * greenC α (N n) x v * (u y * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    have e3 : 4 * Real.pi ^ 2 * ∑ x, ∑ y, w x * u y * greenC α (N n) x y = ∑ v, (∑ x, w x * greenC α (N n) x v) * (4 * Real.pi ^ 2 * u v) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, e3, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [hR]; ring
  rw [id]
  have wl : ∀ x : Site, ws A f x = la A (ww f) x := fun x => ws_la hf p x
  have ul : ∀ x : Site, ws A h x = la A (ww h) x := fun x => ws_la hh p x
  have R1 : ∑ v, |R v| ≤ η / (2 * k) / A := by
    rw [le_div_iff₀ p, mul_comm]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← Finset.sum_coe_sort (half (N n))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hR]; simp only [u, ul]
    rw [Finset.sum_coe_sort (half (N n)) fun y => la A (ww h) y * (Sb b ((v : Site) - y) + s * Sb b ((v : Site) - rf c y))]
  have P1 : |∑ v, (∑ x, w x * greenC α (N n) x v) * R v| ≤ η / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v, k * A * |R v| := Finset.sum_le_sum fun v _ => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hk A p h2 (N n) v))) (abs_nonneg _)
          exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (green_nn α x v)]
      _ = k * A * ∑ v, |R v| := by rw [Finset.mul_sum]
      _ ≤ k * A * (η / (2 * k) / A) := mul_le_mul_of_nonneg_left R1 (by positivity)
      _ = _ := by field_simp
  have d0 : 0 < A * N n - ρ := by linarith
  have P2 : |∑ x, ∑ y, w x * u y * E x y| ≤ η / 2 := by
    set m := 2 * A ^ 2 / (A * N n - ρ) ^ 2 with hm
    have m0 : 0 ≤ m := by positivity
    have t : ∀ x y, |w x * u y * E x y| ≤ |w x| * |u y| * m := fun x y => by
      rw [abs_mul, abs_mul]
      by_cases q : u y = 0
      · rw [q]; simp
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := edge_bd I p b0 h3 x y (T.far _ fun q' => q (by simp only [u, ul, la, q', mul_zero]))
      rw [abs_of_nonneg this.1]; exact this.2
    have l1 : ∑ x, |w x| ≤ C1 / A := by
      simp only [w, wl]; rw [Finset.sum_coe_sort (half (N n)) fun x => |la A (ww f) x|]; exact l1_bd T1 p h2 _
    have l2 : ∑ x, |u x| ≤ C / A := by
      simp only [u, ul]; rw [Finset.sum_coe_sort (half (N n)) fun x => |la A (ww h) x|]; exact l1_bd T p h2 _
    calc _ ≤ ∑ x, ∑ y, |w x| * |u y| * m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => t x y))
      _ = (∑ x, |w x|) * (∑ y, |u y|) * m := by rw [Finset.sum_mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ ≤ C1 / A * (C / A) * m := mul_le_mul_of_nonneg_right (mul_le_mul l1 l2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) m0
      _ = C1 * C * 2 / (A * N n - ρ) ^ 2 := by rw [hm]; field_simp
      _ ≤ _ := h4
  exact (abs_add_le _ _).trans (by linarith)

/-! ### The explicit function -/

/-- `1/(|x-y|² + ε²)`. -/
noncomputable def gk (ε : ℝ) (x y : Fin 4 → ℝ) : ℝ := (∑ i, (x i - y i) ^ 2 + ε ^ 2)⁻¹

lemma gk_cont {ε : ℝ} (e0 : 0 < ε) : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => gk ε z.1 z.2 := by
  have hc : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ∑ i, (z.1 i - z.2 i) ^ 2 + ε ^ 2 := by fun_prop
  refine hc.inv₀ fun z => ?_
  have h1 : 0 ≤ ∑ i, (z.1 i - z.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := pow_pos e0 2
  exact (by linarith : 0 < ∑ i, (z.1 i - z.2 i) ^ 2 + ε ^ 2).ne'

lemma gk_bd {ε : ℝ} (e0 : 0 < ε) (x y : Fin 4 → ℝ) : 0 ≤ gk ε x y ∧ gk ε x y ≤ (ε ^ 2)⁻¹ := by
  have : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold gk
  exact ⟨by positivity, inv_anti₀ (by positivity) (by linarith)⟩

lemma gk_ps {a ε : ℝ} (a0 : 0 < a) (e0 : 0 < ε) (x y : Site) : ps (bb a ε) (x - y) = a ^ 2 * gk ε (pt a x) (pt a y) := by
  unfold ps bb gk
  have e : ∑ i, (pt a x i - pt a y i) ^ 2 = a ^ 2 * sqv (x - y) := by
    unfold sqv pt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; push_cast; ring
  have := sqv_nn (x - y)
  rw [e]; field_simp

/-- The integrand with the image. -/
noncomputable def gI (s ε : ℝ) (f h : (Fin 4 → ℝ) → ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := ww f z.1 * ww h z.2 * (gk ε z.1 z.2 + s * gk ε z.1 (th z.2))

/-- `a → 0` at fixed `ε`. -/
lemma expl_lim (I : Im α c s) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) {ε : ℝ} (e0 : 0 < ε) :
    Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * FF c s (bb (a n) ε) y x) atTop (𝓝 (∫ z, gI s ε f h z)) := by
  classical
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  obtain ⟨a0, a1, a2⟩ := B
  set F : ℕ → Z4 × Z4 → ℝ := fun n q => ww f (pt (a n) q.1) * ww h (pt (a n) q.2) * (gk ε (pt (a n) q.1) (pt (a n) q.2) + s * gk ε (pt (a n) q.1) (pt (a n) (rf c q.2))) with hF
  set r := max ρ1 ρ + 1
  set K : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r with hK
  have Kc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have M10 := T1.M0
  have M0 := T.M0
  have R := riem2 a0 (F := F) (D := K.indicator fun _ => M1 * M * (2 * (ε ^ 2)⁻¹)) (g := gI s ε f h)
    ((integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const (hs := Kc.measure_lt_top.ne)))
    (by
      filter_upwards [a1.eventually_le_const one_pos] with n hn z
      by_cases q : F n (fl (a n) z.1, fl (a n) z.2) = 0
      · rw [q, abs_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · have q1 : ww f (pt (a n) (fl (a n) z.1)) ≠ 0 := fun k => q (by simp [hF, k])
        have q2 : ww h (pt (a n) (fl (a n) z.2)) ≠ 0 := fun k => q (by simp [hF, k])
        have nr : ∀ x : Fin 4 → ℝ, ∀ t, ‖pt (a n) (fl (a n) x)‖ ≤ t → ‖x‖ ≤ t + 1 := fun x t ht => by
          have h1 := fl_near (a0 n) x
          have h2 := norm_sub_norm_le x (pt (a n) (fl (a n) x))
          rw [norm_sub_rev] at h1; linarith
        have mem : z ∈ K := ⟨mem_closedBall_zero_iff.2 ((nr _ _ (T1.far _ q1)).trans (by simp only [r]; gcongr; exact le_max_left _ _)),
          mem_closedBall_zero_iff.2 ((nr _ _ (T.far _ q2)).trans (by simp only [r]; gcongr; exact le_max_right _ _))⟩
        rw [Set.indicator_of_mem mem]
        simp only [hF]
        rw [abs_mul, abs_mul]
        have g1 := gk_bd e0 (pt (a n) (fl (a n) z.1)) (pt (a n) (fl (a n) z.2))
        have g2 := gk_bd e0 (pt (a n) (fl (a n) z.1)) (pt (a n) (rf c (fl (a n) z.2)))
        refine mul_le_mul (mul_le_mul (T1.bd _) (T.bd _) (abs_nonneg _) M10) ?_ (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, I.s_abs, one_mul, abs_of_nonneg g1.1, abs_of_nonneg g2.1]; linarith [g1.2, g2.2])
    (ae_of_all _ fun z => by
      have l1 := fl_lim a0 a1 z.1
      have l2 := fl_lim a0 a1 z.2
      have l3 : Tendsto (fun n => pt (a n) (rf c (fl (a n) z.2))) atTop (𝓝 (th z.2)) := by
        rw [tendsto_pi_nhds] at l2 ⊢
        intro i
        rw [th_app]
        by_cases k : i = 3
        · subst k
          rw [ite_eq_left rfl]
          have := (a1.mul_const (c : ℝ)).sub (l2 3)
          rw [zero_mul, zero_sub] at this
          refine this.congr fun n => ?_
          simp only [pt, rf, Function.update_self]; push_cast; ring
        · rw [ite_eq_right k]
          refine (l2 i).congr fun n => ?_
          simp only [pt, rf, Function.update_of_ne k]
      have v1 := (T1.cont.tendsto _).comp l1
      have v2 := (T.cont.tendsto _).comp l2
      have g1 := ((gk_cont e0).tendsto (z.1, z.2)).comp (l1.prodMk_nhds l2)
      have g2 := ((gk_cont e0).tendsto (z.1, th z.2)).comp (l1.prodMk_nhds l3)
      exact (v1.mul v2).mul (g1.add (g2.const_mul s)))
  refine R.congr' ?_
  filter_upwards [a2.eventually_ge_atTop ρ1, a2.eventually_ge_atTop ρ] with n h1 h2
  have p := a0 n
  rw [tsum_eq_sum (s := half (N n) ×ˢ half (N n)) fun q hq => ?_, Finset.sum_product, Finset.mul_sum, ← Finset.sum_coe_sort (half (N n))]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (half (N n))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ws_la hf p, ws_la hh p]
    simp only [hF, la, FF]
    rw [gk_ps p e0, gk_ps p e0]; ring
  · by_contra k
    refine hq (Finset.mem_product.2 ⟨supp_half T1 p h1 fun q => k ?_, supp_half T p h2 fun q => k ?_⟩) <;> simp [hF, q]

lemma th_cont' : Continuous fun y : Fin 4 → ℝ => th y := by
  refine continuous_pi fun i => ?_
  simp only [th_app]
  split_ifs <;> fun_prop

lemma gen_cont {ε : ℝ} (e0 : 0 < ε) {u v : (Fin 4 → ℝ) → ℝ} {t : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) (s : ℝ) :
    AEStronglyMeasurable (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => u z.1 * v z.2 * (gk ε z.1 z.2 + s * gk ε z.1 (t z.2))) volume := by
  have g1 := gk_cont e0
  have g3 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (z.1, t z.2) := continuous_fst.prodMk (ht.comp continuous_snd)
  have g2 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => gk ε z.1 (t z.2) := by
    have := Continuous.comp g1 g3
    simp only [Function.comp_def] at this
    exact this
  have g4 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => u z.1 := hu.comp continuous_fst
  have g5 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => v z.2 := hv.comp continuous_snd
  exact ((g4.mul g5).mul (g1.add (continuous_const.mul g2))).aestronglyMeasurable

/-- `ε → 0`. -/
lemma expl_lim0 (I : Im α c s) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun ε => ∫ z, gI s ε f h z) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 * ∫ z, dens (if α = 0 then green1 else green2) f h z)) := by
  obtain ⟨d1, d2⟩ := (fc_image hf hh).1
  have T1 := ww_cont hf
  have T2 := ww_cont hh
  have ker : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), ww f z.1 * ww h z.2 * (invSq z + s * invSq (z.1, th z.2)) = 4 * Real.pi ^ 2 * dens (if α = 0 then green1 else green2) f h z := by
    filter_upwards [diag_null] with z hz
    obtain ⟨k1, k2⟩ := ker_eq hf hh z hz
    rw [mul_add, k1, show ww f z.1 * ww h z.2 * (s * invSq (z.1, th z.2)) = s * (ww f z.1 * ww h z.2 * invSq (z.1, th z.2)) by ring, k2]
    rcases I with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · rw [ite_eq_left rfl]; ring
    · rw [ite_eq_right one_ne_zero]; ring
  set Dm : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun z => |2 * Real.pi ^ 2 * (dens green1 f h z + dens green2 f h z)| + |2 * Real.pi ^ 2 * (dens green1 f h z - dens green2 f h z)| with hDm
  have D : Integrable Dm := ((d1.add d2).const_mul _).abs.add ((d1.sub d2).const_mul _).abs
  rw [← integral_const_mul]
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hM : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (gI s ε f h) volume := fun ε e0 => by
    exact gen_cont e0 T1 T2 th_cont' s
  have hB : ∀ ε : ℝ, 0 < ε → ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), ‖gI s ε f h z‖ ≤ Dm z := fun ε e0 => by
    filter_upwards [diag_null] with z hz
    obtain ⟨k1, k2⟩ := ker_eq hf hh z hz
    rw [hDm]; dsimp only
    rw [← k1, ← k2]
    have cmp : ∀ y : Fin 4 → ℝ, (∑ i, (z.1 i - y i) ^ 2 = 0 → ww f z.1 * ww h z.2 = 0) → |ww f z.1 * ww h z.2 * gk ε z.1 y| ≤ |ww f z.1 * ww h z.2 * invSq (z.1, y)| := fun y hy => by
      have q0 : 0 ≤ ∑ i, (z.1 i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases q0.eq_or_lt with q | q
      · rw [hy q.symm]; simp
      · rw [abs_mul, abs_mul (ww f z.1 * ww h z.2)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (gk_bd e0 _ _).1]
        unfold gk invSq
        rw [one_div, abs_of_pos (inv_pos.2 q)]
        exact inv_anti₀ q (by nlinarith [sq_nonneg ε])
    have zr : ∀ y : Fin 4 → ℝ, ∑ i, (z.1 i - y i) ^ 2 = 0 → z.1 = y := fun y h => by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (z.1 i - y i)).1 h i (Finset.mem_univ i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have c1 := cmp z.2 fun h => absurd (zr _ h) hz
    have c2 := cmp (th z.2) fun q => by
      by_contra k
      have p1 := ww_in hf (left_ne_zero_of_mul k)
      have p2 := ww_in hh (right_ne_zero_of_mul k)
      have := congrFun (zr _ q) 3
      rw [th_app, ite_eq_left rfl] at this; linarith
    have e : gI s ε f h z = ww f z.1 * ww h z.2 * gk ε z.1 z.2 + s * (ww f z.1 * ww h z.2 * gk ε z.1 (th z.2)) := by unfold gI; ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans (add_le_add c1 ?_)
    rw [abs_mul, I.s_abs, one_mul]; exact c2
  have hL : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), Tendsto (fun ε => gI s ε f h z) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 * dens (if α = 0 then green1 else green2) f h z)) := by
    filter_upwards [diag_null, ker] with z hz hk
    rw [← hk]
    have lm : ∀ y : Fin 4 → ℝ, (∑ i, (z.1 i - y i) ^ 2 = 0 → ww f z.1 * ww h z.2 = 0) → Tendsto (fun ε => ww f z.1 * ww h z.2 * gk ε z.1 y) (𝓝[>] 0) (𝓝 (ww f z.1 * ww h z.2 * invSq (z.1, y))) := fun y hy => by
      by_cases q : ∑ i, (z.1 i - y i) ^ 2 = 0
      · rw [hy q]; simp
      · refine Tendsto.const_mul _ ?_
        have : Tendsto (fun ε : ℝ => ∑ i, (z.1 i - y i) ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (∑ i, (z.1 i - y i) ^ 2 + 0 ^ 2)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        rw [zero_pow two_ne_zero, add_zero] at this
        unfold gk invSq
        rw [one_div]; exact this.inv₀ q
    have zr : ∀ y : Fin 4 → ℝ, ∑ i, (z.1 i - y i) ^ 2 = 0 → z.1 = y := fun y h => by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (z.1 i - y i)).1 h i (Finset.mem_univ i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have c1 := lm z.2 fun h => absurd (zr _ h) hz
    have c2 := lm (th z.2) fun q => by
      by_contra k
      have p1 := ww_in hf (left_ne_zero_of_mul k)
      have p2 := ww_in hh (right_ne_zero_of_mul k)
      have := congrFun (zr _ q) 3
      rw [th_app, ite_eq_left rfl] at this; linarith
    have := c1.add (c2.const_mul s)
    refine (this.congr fun ε => ?_).trans (le_of_eq ?_)
    · unfold gI; ring
    · congr 1; ring
  exact tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := fun ε z => gI s ε f h z) Dm (ev.mono hM) (ev.mono hB) D hL

/-- **Lemma 2 of the note for `α = 0` and `α = 1`.** -/
theorem green_limit (I : Im α c s) : GreenLimit α (if α = 0 then green1 else green2) := by
  refine ⟨?_, fun a N B f h hf hh => ?_⟩
  · rcases I with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · rw [ite_eq_left rfl, zero_add]; exact is_green1
    · rw [ite_eq_right one_ne_zero, one_add_one_eq_two]; exact is_green2
  change Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y) atTop _
  set J := ∫ z, dens (if α = 0 then green1 else green2) f h z with hJ
  have p0 : 0 < 4 * Real.pi ^ 2 := by positivity
  suffices H : Tendsto (fun n => 4 * Real.pi ^ 2 * ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) h y * greenC α (N n) x y) atTop (𝓝 (4 * Real.pi ^ 2 * J)) by
    have := H.const_mul (4 * Real.pi ^ 2)⁻¹
    simpa only [inv_mul_cancel_left₀ p0.ne'] using this
  refine Metric.tendsto_atTop'.2 fun η η0 => ?_
  obtain ⟨ε0, e0, H⟩ := cov_close I hf hh B (by positivity : 0 < η / 4)
  have l0 := Metric.tendsto_nhds.1 (expl_lim0 I hf hh) (η / 4) (by positivity)
  have l00 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc 0 ε0 := Ioc_mem_nhdsGT e0
  obtain ⟨ε, h1, h2, h3⟩ := (l0.and l00).exists
  have l1 := Metric.tendsto_nhds.1 (expl_lim I hf hh B h2) (η / 4) (by positivity)
  obtain ⟨n0, hn⟩ := eventually_atTop.1 ((H ε h2 h3).and l1)
  refine ⟨n0, fun n hn' => ?_⟩
  obtain ⟨k1, k2⟩ := hn n hn'.le
  rw [Real.dist_eq] at h1 k2 ⊢
  rw [abs_lt] at h1 k2 ⊢
  rw [abs_le] at k1
  constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, k2.1, k2.2]

/-- **`α = 0`: the free field with `M² = -2` and `Δ = 1`.** -/
theorem weak_free0 : WeakFree 0 green1 := by
  have I : Im 0 1 1 := Or.inl ⟨rfl, rfl, rfl⟩
  have := green_limit I
  rw [ite_eq_left rfl] at this
  exact weak_free (by norm_num) (green_bound I) this

/-- **`α = 1`: the free field with `M² = -2` and `Δ = 2`.** -/
theorem weak_free1 : WeakFree 1 green2 := by
  have I : Im 1 0 (-1) := Or.inr ⟨rfl, rfl, rfl⟩
  have := green_limit I
  rw [ite_eq_right one_ne_zero] at this
  exact weak_free (by norm_num) (green_bound I) this

end FlatTriviality
