module

public import DSTriviality.HalfGreen
public import DSTriviality.BridgeWeak
public import DSTriviality.AdSGreen

/-!
# The free lattice model for `α = 0` and `α = 1`: the limit

`green_limit0`, `green_limit1`: Lemma 2 of `ads_weak_window.md` for `α = 0` and `α = 1`.  The function `ps b` with `b = ε²/a²` is the covariance smeared over the scale `ε`; it is compared with the covariance
of the box, and then `a → 0` and `ε → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- A continuous function supported in a compact part of the half-space. -/
structure Tst (v : (Fin 4 → ℝ) → ℝ) (ρ δ M : ℝ) : Prop where
  cont : Continuous v
  ρ0 : 0 ≤ ρ
  δ0 : 0 < δ
  M0 : 0 ≤ M
  far : ∀ y, v y ≠ 0 → ‖y‖ ≤ ρ
  low : ∀ y, v y ≠ 0 → δ ≤ y 3
  bd : ∀ y, |v y| ≤ M

lemma tst_ww {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : ∃ ρ δ M, Tst (ww f) ρ δ M := by
  have fs := ww_supp hf
  have fc := ww_cont hf
  obtain ⟨M, hM⟩ := fs.exists_bound_of_continuous fc
  obtain ⟨R, hR⟩ := fs.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport (ww f), δ ≤ y 3 := by
    rcases (tsupport (ww f)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨y, hy, h⟩ := fs.isCompact.exists_isMinOn h (continuous_apply (3 : Fin 4)).continuousOn
      exact ⟨y 3, hf.2.2 (ww_ts f hy), fun z hz => h hz⟩
  exact ⟨|R|, δ, M, fc, abs_nonneg _, δ0, (norm_nonneg _).trans (hM 0), fun y hy => (hR y (subset_tsupport _ hy)).trans (le_abs_self _), fun y hy => hδ y (subset_tsupport _ hy), hM⟩

/-- The weight on the lattice. -/
noncomputable def la (a : ℝ) (v : (Fin 4 → ℝ) → ℝ) (x : Site) : ℝ := a ^ 3 * v (pt a x)

lemma ws_la {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {a : ℝ} (a0 : 0 < a) (x : Site) : ws a f x = la a (ww f) x := by
  unfold ws la ww
  by_cases h : pt a x 3 = 0
  · have : f (pt a x) = 0 := by
      by_contra k
      exact (show 0 < pt a x 3 from hf.2.2 (subset_tsupport f k)).ne' h
    rw [this]; ring
  · field_simp

/-- Counting points. -/
lemma cnt {ρ a A : ℝ} (ρ0 : 0 ≤ ρ) (a0 : 0 < a) (a1 : a ≤ 1) (A0 : 0 ≤ A) {S : Finset Site} {g : Site → ℝ} (h : ∀ x ∈ S, g x ≠ 0 → ‖pt a x‖ ≤ ρ) (hA : ∀ x ∈ S, g x ≤ A) :
    ∑ x ∈ S, g x ≤ A * ((2 * ρ + 3) / a) ^ 4 := by
  classical
  set m := ⌈ρ / a⌉₊ with hm
  have sub : ∀ x ∈ S, g x ≠ 0 → x ∈ cube m := fun x hx hg => by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have := (norm_le_pi_norm (pt a x) i).trans (h x hx hg)
    rw [Real.norm_eq_abs, pt, abs_mul, abs_of_pos a0] at this
    have : |(x i : ℝ)| ≤ m := ((le_div_iff₀' a0).2 this).trans (Nat.le_ceil _)
    exact_mod_cast this
  have card : ((cube m).card : ℝ) = (2 * m + 1) ^ 4 := by
    unfold cube
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  calc ∑ x ∈ S, g x = ∑ x ∈ S.filter (fun x => x ∈ cube m), g x := by
        refine (Finset.sum_filter_of_ne fun x hx hg => sub x hx hg).symm
    _ ≤ ∑ _x ∈ S.filter (fun x => x ∈ cube m), A := Finset.sum_le_sum fun x hx => hA x (Finset.mem_filter.1 hx).1
    _ = (S.filter (fun x => x ∈ cube m)).card * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cube m).card * A := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2) A0
    _ ≤ A * ((2 * ρ + 3) / a) ^ 4 := by
        rw [card, mul_comm]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) A0
        have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ / a)).le
        rw [← hm] at this
        have e : (2 * ρ + 3) / a = 2 * (ρ / a) + 3 * (1 / a) := by ring
        have : 1 ≤ 1 / a := (one_le_div a0).2 a1
        rw [e]; linarith

variable {v : (Fin 4 → ℝ) → ℝ} {ρ δ M : ℝ}

/-- The `ℓ¹` norm of the weight. -/
lemma l1_bd (T : Tst v ρ δ M) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (S : Finset Site) : ∑ x ∈ S, |la a v x| ≤ M * (2 * ρ + 3) ^ 4 / a := by
  refine (cnt T.ρ0 a0 a1 (A := a ^ 3 * M) (by have := T.M0; positivity) (fun x _ hx => T.far _ fun k => hx (by simp [la, k])) fun x _ => ?_).trans (le_of_eq (by field_simp))
  unfold la; rw [abs_mul, abs_of_pos (pow_pos a0 3)]
  exact mul_le_mul_of_nonneg_left (T.bd _) (by positivity)

lemma supp_half (T : Tst v ρ δ M) {a : ℝ} (a0 : 0 < a) {N : ℕ} (hN : ρ ≤ a * N) {x : Site} (hx : v (pt a x) ≠ 0) : x ∈ half N := by
  refine mem_hf.2 ⟨fun i => ?_, ?_⟩
  · have := ((norm_le_pi_norm (pt a x) i).trans (T.far _ hx)).trans hN
    rw [Real.norm_eq_abs, pt, abs_mul, abs_of_pos a0] at this
    exact_mod_cast le_of_mul_le_mul_left this a0
  · have : 0 < a * (x 3 : ℝ) := T.δ0.trans_le (T.low _ hx)
    have : (0:ℝ) < x 3 := (mul_pos_iff_of_pos_left a0).1 this
    exact_mod_cast this

/-- The parameter of `ps` at the scale `ε`. -/
noncomputable def bb (a ε : ℝ) : ℝ := 1 / (a / ε) ^ 2

/-- The part of the mass at distance `δ`. -/
lemma tail_bd {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {m : ℕ → ℕ} (hm : Tendsto (fun n => a n * m n) atTop atTop) {ε r : ℝ} (ε0 : 0 < ε) (r0 : 0 < r) :
    ∀ᶠ n in atTop, ∀ S ⊆ cube (m n), (∀ k ∈ S, r ≤ ‖pt (a n) k‖) → ∑ k ∈ S, Sb (bb (a n) ε) k ≤ 1200 * (ε / r) ^ 2 := by
  have Z := mass_lim (a := fun n => a n / r) (fun n => div_pos (a0 n) r0) (by simpa using ha.div_const r) (m := m) (by simpa only [div_mul_eq_mul_div] using hm.atTop_div_const r0)
  have p4 : 4 * Real.pi ^ 2 < 50 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  filter_upwards [Z.eventually_le_const p4, ha.eventually_le_const (by positivity : 0 < ε / 8), ha.eventually_le_const (by positivity : 0 < r / 8)] with n h1 h2 h3 S hS hr
  have p := a0 n
  have big : ∀ e : ℝ, 0 < e → a n ≤ e / 8 → 64 ≤ bb (a n) e := fun e e0 h => by
    unfold bb
    rw [le_div_iff₀ (by positivity), div_pow, mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  have b1 := big ε ε0 h2
  have b2 := big r r0 h3
  have t : ∀ k ∈ S, Sb (bb (a n) ε) k ≤ 24 * (ε / r) ^ 2 * Sb (bb (a n) r) k := fun k hk => by
    have s1 : bb (a n) r ≤ sqv k := by
      have h := pow_le_pow_left₀ r0.le (hr k hk) 2
      have h' := h.trans (S4.sq_sum_ge _)
      have e : ∑ i, pt (a n) k i ^ 2 = a n ^ 2 * sqv k := by unfold sqv pt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e] at h'
      have : bb (a n) r = r ^ 2 / a n ^ 2 := by unfold bb; field_simp
      rw [this, div_le_iff₀ (by positivity)]; linarith
    have s2 : ps (bb (a n) ε) k ≤ 2 * ps (bb (a n) r) k := by
      unfold ps
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have p1 := ps_pos (by linarith : 0 < bb (a n) ε) k
    have p2 := ps_pos (by linarith : 0 < bb (a n) r) k
    have r1 := (Sb_bd b1 k).2.1
    have r2 := (Sb_bd b2 k).1
    have q : bb (a n) ε = (ε / r) ^ 2 * bb (a n) r := by unfold bb; field_simp
    calc _ ≤ 12 * bb (a n) ε * (2 * ps (bb (a n) r) k) ^ 3 := r1.trans (by gcongr)
      _ = 24 * (ε / r) ^ 2 * (4 * bb (a n) r * ps (bb (a n) r) k ^ 3) := by rw [q]; ring
      _ ≤ _ := by gcongr
  have nn : ∀ k, 0 ≤ Sb (bb (a n) r) k := fun k => le_trans (by have := ps_pos (by linarith : 0 < bb (a n) r) k; positivity) (Sb_bd b2 k).1
  calc _ ≤ ∑ k ∈ S, 24 * (ε / r) ^ 2 * Sb (bb (a n) r) k := Finset.sum_le_sum t
    _ = 24 * (ε / r) ^ 2 * ∑ k ∈ S, Sb (bb (a n) r) k := by rw [Finset.mul_sum]
    _ ≤ 24 * (ε / r) ^ 2 * 50 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ => nn k).trans h1) (by positivity)
    _ = _ := by ring

variable {α s : ℝ} {c : ℤ}

lemma Im.s_abs (I : Im α c s) : |s| = 1 := by rcases I with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

lemma sub_cube {N : ℕ} {x y : Site} (hx : x ∈ half N) (hy : y ∈ half N) : x - y ∈ cube (2 * N) := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have a := abs_le.1 ((mem_hf.1 hx).1 i)
  have b := abs_le.1 ((mem_hf.1 hy).1 i)
  rw [Pi.sub_apply]; push_cast; constructor <;> omega

lemma sub_cube' (I : Im α c s) {N : ℕ} {x y : Site} (hx : x ∈ half N) (hy : y ∈ half N) : x - rf c y ∈ cube (2 * N) := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have a := abs_le.1 ((mem_hf.1 hx).1 i)
  have b := abs_le.1 ((mem_hf.1 hy).1 i)
  have a3 := (mem_hf.1 hx).2
  have b3 := (mem_hf.1 hy).2
  have c01 : 0 ≤ c ∧ c ≤ 1 := by rcases I with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  rw [Pi.sub_apply]; push_cast
  by_cases k : i = 3
  · subst k; simp only [rf, Function.update_self]; constructor <;> omega
  · simp only [rf, Function.update_of_ne k]; constructor <;> omega

/-- **The smeared source is close to the source, in `ℓ¹`.** -/
lemma src_close (I : Im α c s) (T : Tst v ρ δ M) {a : ℕ → ℝ} {N : ℕ → ℕ} (h : Boxes a N) {η : ℝ} (η0 : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n in atTop,
    a n * ∑ x ∈ half (N n), |∑ y ∈ half (N n), la (a n) v y * (Sb (bb (a n) ε) (x - y) + s * Sb (bb (a n) ε) (x - rf c y)) - 4 * Real.pi ^ 2 * la (a n) v x| ≤ η := by
  classical
  obtain ⟨a0, a1, a2⟩ := h
  set C := M * (2 * ρ + 3) ^ 4 with hC
  have ρ0 := T.ρ0
  have M0 := T.M0
  have δ0 := T.δ0
  have C0 : 0 ≤ C := by positivity
  set B : ℝ := (2 * (ρ + 1) + 3) ^ 4 with hB
  have B0 : 0 < B := by positivity
  -- uniform continuity
  have uc : UniformContinuous v := by
    refine HasCompactSupport.uniformContinuous_of_continuous (HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) ρ) fun y hy => ?_) T.cont
    by_contra k; exact hy (mem_closedBall_zero_iff.2 (T.far y k))
  set κ := η / (4 * 50 * B) with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨r', r0', hr'⟩ := Metric.uniformContinuous_iff.1 uc κ κ0
  set r := min (r' / 2) 1 with hr
  have r0 : 0 < r := lt_min (by positivity) one_pos
  have rr' : r < r' := (min_le_left _ _).trans_lt (by linarith)
  have r1 : r ≤ 1 := min_le_right _ _
  set A := 1200 * (2 * C + 1) * (1 / r ^ 2 + 1 / δ ^ 2) with hA
  have A0 : 0 < A := by positivity
  refine ⟨√(η / (4 * A)), by positivity, fun ε ε0 εe => ?_⟩
  have e2 : ε ^ 2 * A ≤ η / 4 := by
    have := pow_le_pow_left₀ ε0.le εe 2
    rw [Real.sq_sqrt (by positivity)] at this
    calc _ ≤ η / (4 * A) * A := mul_le_mul_of_nonneg_right this A0.le
      _ = _ := by field_simp
  have m2 : Tendsto (fun n => a n * ((2 * N n : ℕ) : ℝ)) atTop atTop := by
    refine (a2.const_mul_atTop two_pos).congr fun n => ?_; push_cast; ring
  have Z := mass_lim (a := fun n => a n / ε) (fun n => div_pos (a0 n) ε0) (by simpa using a1.div_const ε) (m := fun n => 2 * N n) (by simpa only [div_mul_eq_mul_div] using m2.atTop_div_const ε0)
  have p4 : 4 * Real.pi ^ 2 < 50 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have Z' : ∀ᶠ n in atTop, |∑ k ∈ cube (2 * N n), Sb (bb (a n) ε) k - 4 * Real.pi ^ 2| ≤ η / (4 * (C + 1)) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 Z).eventually_le_const (by positivity : 0 < η / (4 * (C + 1)))
    exact this
  filter_upwards [Z', Z.eventually_le_const p4, a1.eventually_le_const one_pos, a1.eventually_le_const (by positivity : 0 < ε / 8), a2.eventually_ge_atTop ρ,
    tail_bd a0 a1 m2 ε0 r0, tail_bd a0 a1 m2 ε0 δ0] with n h1 h2 h3 h4 h5 h6 h7
  have p := a0 n
  set A' := a n
  set b := bb A' ε with hb
  have b64 : 64 ≤ b := by
    rw [hb]; unfold bb
    rw [le_div_iff₀ (by positivity), div_pow, mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  have nn : ∀ k, 0 ≤ Sb b k := fun k => le_trans (by have := ps_pos (by linarith : 0 < b) k; positivity) (Sb_bd b64 k).1
  set H := half (N n)
  set u := la A' v with hu
  set Q := cube (2 * N n)
  set Z0 := ∑ k ∈ Q, Sb b k with hZ0
  have usup : ∀ x, u x ≠ 0 → x ∈ H := fun x hx => supp_half T p h5 fun k => hx (by simp [hu, la, k])
  have L1 : ∀ S : Finset Site, ∑ x ∈ S, |u x| ≤ C / A' := fun S => l1_bd T p h3 S
  -- the convolution
  have conv : ∀ x ∈ H, ∑ y ∈ H, u y * Sb b (x - y) = ∑ k ∈ Q, u (x - k) * Sb b k := fun x hx => by
    have : ∑ y ∈ H, u y * Sb b (x - y) = ∑ k ∈ H.image (fun y => x - y), u (x - k) * Sb b k := by
      rw [Finset.sum_image fun y _ z _ e => sub_right_injective e]
      exact Finset.sum_congr rfl fun y _ => by rw [sub_sub_cancel]
    rw [this]
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk; exact sub_cube hx hy
    · have : u (x - k) = 0 := by
        by_contra q; exact hk (Finset.mem_image.2 ⟨x - k, usup _ q, sub_sub_cancel _ _⟩)
      rw [this, zero_mul]
  have split : ∀ x ∈ H, |∑ y ∈ H, u y * (Sb b (x - y) + s * Sb b (x - rf c y)) - 4 * Real.pi ^ 2 * u x|
      ≤ ∑ k ∈ Q, |u (x - k) - u x| * Sb b k + |Z0 - 4 * Real.pi ^ 2| * |u x| + ∑ y ∈ H, |u y| * Sb b (x - rf c y) := fun x hx => by
    have e : ∑ y ∈ H, u y * (Sb b (x - y) + s * Sb b (x - rf c y)) - 4 * Real.pi ^ 2 * u x
        = ∑ k ∈ Q, (u (x - k) - u x) * Sb b k + (Z0 - 4 * Real.pi ^ 2) * u x + s * ∑ y ∈ H, u y * Sb b (x - rf c y) := by
      have t1 : ∑ k ∈ Q, u x * Sb b k = u x * Z0 := by rw [hZ0, Finset.mul_sum]
      have t2 : ∑ y ∈ H, u y * (s * Sb b (x - rf c y)) = s * ∑ y ∈ H, u y * Sb b (x - rf c y) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [conv x hx, t1, t2]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)) ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul, abs_of_nonneg (nn k)])
    · rw [abs_mul, I.s_abs, one_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul, abs_of_nonneg (nn _)])
  -- the shifts
  have big : ∀ k, ∑ x ∈ H, |u (x - k) - u x| ≤ 2 * C / A' := fun k => by
    calc _ ≤ ∑ x ∈ H, (|u (x - k)| + |u x|) := Finset.sum_le_sum fun x _ => abs_sub _ _
      _ = ∑ x ∈ H.image (fun x => x - k), |u x| + ∑ x ∈ H, |u x| := by
          rw [Finset.sum_add_distrib, Finset.sum_image fun y _ z _ e => sub_left_injective e]
      _ ≤ C / A' + C / A' := add_le_add (L1 _) (L1 _)
      _ = _ := by ring
  have small : ∀ k, ‖pt A' k‖ < r → ∑ x ∈ H, |u (x - k) - u x| ≤ κ * B / A' := fun k hk => by
    have ps : ∀ x, pt A' (x - k) = pt A' x - pt A' k := fun x => by ext i; simp [pt]; ring
    refine (cnt (ρ := ρ + 1) (by linarith) p h3 (A := A' ^ 3 * κ) (by positivity) (fun x _ hx => ?_) fun x _ => ?_).trans (le_of_eq (by rw [hB]; field_simp))
    · by_cases q : v (pt A' x) = 0
      · have q' : v (pt A' (x - k)) ≠ 0 := fun q' => hx (by simp [hu, la, q, q'])
        have := T.far _ q'
        rw [ps] at this
        have := norm_le_norm_add_norm_sub' (pt A' x) (pt A' k)
        have := norm_sub_norm_le (pt A' x) (pt A' k)
        linarith
      · linarith [T.far _ q]
    · have : |v (pt A' (x - k)) - v (pt A' x)| ≤ κ := by
        have := hr' (a := pt A' (x - k)) (b := pt A' x) (by rw [dist_eq_norm, ps, sub_sub_cancel_left, norm_neg]; exact hk.trans rr')
        rw [Real.dist_eq] at this; exact this.le
      rw [hu]; unfold la
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos p 3)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
  -- the three parts
  have P1 : ∑ x ∈ H, ∑ k ∈ Q, |u (x - k) - u x| * Sb b k ≤ (κ * B * 50 + 2 * C * (1200 * (ε / r) ^ 2)) / A' := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun k => ‖pt A' k‖ < r), add_div]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ k ∈ Q.filter (fun k => ‖pt A' k‖ < r), κ * B / A' * Sb b k := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (small k (Finset.mem_filter.1 hk).2) (nn k)
        _ = κ * B / A' * ∑ k ∈ Q.filter (fun k => ‖pt A' k‖ < r), Sb b k := by rw [Finset.mul_sum]
        _ ≤ κ * B / A' * 50 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => nn k).trans h2) (by positivity)
        _ = _ := by ring
    · calc _ ≤ ∑ k ∈ Q.filter (fun k => ¬ ‖pt A' k‖ < r), 2 * C / A' * Sb b k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (big k) (nn k)
        _ = 2 * C / A' * ∑ k ∈ Q.filter (fun k => ¬ ‖pt A' k‖ < r), Sb b k := by rw [Finset.mul_sum]
        _ ≤ 2 * C / A' * (1200 * (ε / r) ^ 2) := mul_le_mul_of_nonneg_left (h6 _ (Finset.filter_subset _ _) fun k hk => not_lt.1 (Finset.mem_filter.1 hk).2) (by positivity)
        _ = _ := by ring
  have P2 : ∑ x ∈ H, |Z0 - 4 * Real.pi ^ 2| * |u x| ≤ η / 4 / A' := by
    rw [← Finset.mul_sum]
    calc _ ≤ η / (4 * (C + 1)) * (C / A') := mul_le_mul h1 (L1 H) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = η / 4 / A' * (C / (C + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have P3 : ∑ x ∈ H, ∑ y ∈ H, |u y| * Sb b (x - rf c y) ≤ C * (1200 * (ε / δ) ^ 2) / A' := by
    rw [Finset.sum_comm]
    have t : ∀ y ∈ H, ∑ x ∈ H, |u y| * Sb b (x - rf c y) ≤ |u y| * (1200 * (ε / δ) ^ 2) := fun y hy => by
      rw [← Finset.mul_sum]
      by_cases q : u y = 0
      · rw [q, abs_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : ∑ x ∈ H, Sb b (x - rf c y) = ∑ k ∈ H.image (fun x => x - rf c y), Sb b k := (Finset.sum_image fun y _ z _ e => sub_left_injective e).symm
      rw [this]
      refine h7 _ (fun k hk => ?_) fun k hk => ?_
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk; exact sub_cube' I hx hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
        have lw := T.low (pt A' y) fun k => q (by simp [hu, la, k])
        have x3 := (mem_hf.1 hx).2
        have c1 : c ≤ 1 := by rcases I with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
        refine le_trans ?_ (norm_le_pi_norm _ 3)
        rw [Real.norm_eq_abs]
        refine lw.trans (le_trans ?_ (le_abs_self _))
        unfold pt
        refine mul_le_mul_of_nonneg_left ?_ p.le
        have : y 3 ≤ (x - rf c y) 3 := by simp only [rf, Pi.sub_apply, Function.update_self]; omega
        exact_mod_cast this
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (L1 H) (by positivity)).trans (le_of_eq (by ring))
  have tot := (Finset.sum_le_sum split).trans (le_of_eq (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]))
  calc _ ≤ A' * ((κ * B * 50 + 2 * C * (1200 * (ε / r) ^ 2)) / A' + η / 4 / A' + C * (1200 * (ε / δ) ^ 2) / A') := mul_le_mul_of_nonneg_left (tot.trans (add_le_add (add_le_add P1 P2) P3)) p.le
    _ = κ * B * 50 + η / 4 + (2 * C * (1200 * (ε / r) ^ 2) + C * (1200 * (ε / δ) ^ 2)) := by field_simp; ring
    _ ≤ η / 4 + η / 4 + ε ^ 2 * A := by
        refine add_le_add (add_le_add (le_of_eq (by rw [hκ]; field_simp)) le_rfl) ?_
        have x1 : 0 ≤ 1200 * ε ^ 2 / r ^ 2 := by positivity
        have x2 : 0 ≤ 1200 * ε ^ 2 / δ ^ 2 := by positivity
        have e1 : ε ^ 2 * A = (2 * C + 1) * (1200 * ε ^ 2 / r ^ 2) + (2 * C + 1) * (1200 * ε ^ 2 / δ ^ 2) := by rw [hA]; ring
        have e3 : 2 * C * (1200 * (ε / r) ^ 2) + C * (1200 * (ε / δ) ^ 2) = 2 * C * (1200 * ε ^ 2 / r ^ 2) + C * (1200 * ε ^ 2 / δ ^ 2) := by rw [div_pow, div_pow]; ring
        rw [e1, e3]
        nlinarith [mul_nonneg C0 x2]
    _ ≤ η := by linarith

end FlatTriviality
