module

public import DSTriviality.CmpSmall
public import DSTriviality.RiemG

/-!
# The flat two-point function at small coupling against the conformal factor

`W y = 2/(1 + |y|²)` solves `-ΔW = 2 W³`.  `flat_cmp`: at the critical coupling and small `(l/J²) log²(1/a)`, the two-point function in any set that contains a large ball, summed against `2a² W(a·)³`, is close to `W(a·)`
on compact sets.  The proof is the maximum principle for the exit walk of cubes of a fixed small radius.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos)
open DSTriviality.S4 (W W_pos W_two W_cont W_den W_line dW_line ln ln_zero shift_deriv)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The source of `W`. -/
noncomputable def hW (a : ℝ) (v : Z4) : ℝ := 2 * a ^ 2 * W (pt a v) ^ 3

lemma hW_nn (a : ℝ) (v : Z4) : 0 ≤ hW a v := mul_nonneg (by positivity) (pow_pos (W_pos _) 3).le

lemma W_smooth : ContDiff ℝ 3 W := by
  have : W = fun y : E4 => 2 / (1 + ∑ i, y i ^ 2) := rfl
  rw [this]
  exact contDiff_const.div (by fun_prop) fun y => (S4.den_pos y).ne'

lemma W_pde (y : E4) : ∑ i, hess W y (Pi.single i 1) (Pi.single i 1) = -(2 * W y ^ 3) := by
  have h : ∀ i, hess W y (Pi.single i 1) (Pi.single i 1) = 2 * W y ^ 3 * y i ^ 2 - W y ^ 2 := fun i =>
    hess_line isOpen_univ W_smooth.contDiffOn (mem_univ y) (g := fun s => -(W (ln y i s) ^ 2 * ln y i s i)) (Eventually.of_forall fun s => shift_deriv y i (f := W) (g := fun y => -(W y ^ 2 * y i)) (fun y => W_line y i) s) (dW_line y i)
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have := W_den y
  simp
  linear_combination 2 * W y ^ 2 * this

lemma W_far {a : ℝ} (a0 : 0 < a) {v : Z4} {t : ℝ} (t0 : 0 < t) (h : t ≤ a * nrm v) : W (pt a v) ≤ 4 / t ^ 2 := by
  refine (S4.W_dec _).trans ?_
  rw [pt_norm a0.le]
  gcongr; linarith

/-- The two-point function summed against a source, by the infrared bound: the near part and the far part. -/
lemma Ug_ir {l mu C : ℝ} {J : ℝ≥0} (hl : 0 < l) (I : IR l mu J C) (V : Finset Z4) {h : Z4 → ℝ} (h0 : ∀ v, 0 ≤ h v) (x : Z4) {m : ℕ} (m1 : 1 ≤ m) {s S : ℝ} (hs : ∀ v, nrm (x - v) ≤ m → h v ≤ s) (hS : ∑ v ∈ V, h v ≤ S) :
    Ug l mu J V h x ≤ s * (C * (m : ℝ) ^ 2) + C / (m : ℝ) ^ 2 * S := by
  classical
  have C1 := I.one
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have s0 : 0 ≤ s := (h0 x).trans (hs x (by rw [sub_self, nrm_zero]; omega))
  unfold Ug
  rw [← Finset.sum_filter_add_sum_filter_not V fun v => nrm (x - v) ≤ m]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ v ∈ V.filter fun v => nrm (x - v) ≤ m, s * g0 l mu J (x - v) := Finset.sum_le_sum fun v hv => by
          rw [mul_comm]
          exact mul_le_mul (hs v (Finset.mem_filter.1 hv).2) (gg_le hl V x v) (gg_nn hl _ _ _) s0
      _ = s * ∑ v ∈ V.filter fun v => nrm (x - v) ≤ m, g0 l mu J (x - v) := by rw [Finset.mul_sum]
      _ ≤ s * ∑ v ∈ zb m, g0 l mu J v := by
          refine mul_le_mul_of_nonneg_left ?_ s0
          rw [← Finset.sum_image (f := g0 l mu J) (g := fun v => x - v) fun a _ b _ h => sub_right_injective h]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => g0_nn hl _
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          exact mem_zb.2 (Finset.mem_filter.1 hv).2
      _ ≤ _ := mul_le_mul_of_nonneg_left (I.sum m m1) s0
  · calc _ ≤ ∑ v ∈ V.filter fun v => ¬nrm (x - v) ≤ m, C / (m : ℝ) ^ 2 * h v := Finset.sum_le_sum fun v hv => by
          have n := not_le.1 (Finset.mem_filter.1 hv).2
          refine mul_le_mul_of_nonneg_right ((gg_le hl V x v).trans ((I.far _ fun e => ?_).trans ?_)) (h0 v)
          · rw [e, nrm_zero] at n; omega
          · have : (m : ℝ) ≤ nrm (x - v) := by exact_mod_cast n.le
            gcongr
      _ ≤ C / (m : ℝ) ^ 2 * ∑ v ∈ V, h v := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h0 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- The total mass of the source. -/
lemma hW_sum {η : ℝ} (η0 : 0 < η) : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ s : Finset Z4, a ^ 2 * ∑ v ∈ s, hW a v ≤ 8 * Real.pi ^ 2 + η := by
  obtain ⟨a₀, h0, h1, h⟩ := sum_up (g := fun x => W x ^ 3) (W_cont.pow 3) (by norm_num) (W_dec' 3) (fun x => (pow_pos (W_pos x) 3).le) (half_pos η0)
  refine ⟨a₀, h0, h1, fun a a0 a1 s => ?_⟩
  have := h a a0 a1 s
  rw [S4.W3_val] at this
  have e : a ^ 2 * ∑ v ∈ s, hW a v = 2 * (a ^ 4 * ∑ k ∈ s, W (pt a k) ^ 3) := by
    unfold hW; rw [← Finset.mul_sum]; ring
  rw [e]; linarith

/-- The bounds on the sum from the infrared bound. -/
lemma Ug_hW {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ A a₀ : ℝ, 1 ≤ A ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ}, 0 < l → 0 < a → a ≤ a₀ → ∀ (V : Finset Z4) (x : Z4),
    Ug l mu (Jc (nphi l mu)) V (hW a) x ≤ A ∧ (1 ≤ a * nrm x → Ug l mu (Jc (nphi l mu)) V (hW a) x ≤ A / (a * nrm x) ^ 2) := by
  have C1 := (I one_pos 0).one
  obtain ⟨a₀, h0, h1, hs⟩ := hW_sum one_pos
  set P := 8 * Real.pi ^ 2 + 1 with hP
  have P0 : 0 < P := by positivity
  refine ⟨C * (64 + P) + C * (2 ^ 13 + 16 * P), min a₀ (1 / 4), ?_, lt_min h0 (by norm_num), (min_le_left _ _).trans h1, fun {l mu a} hl a0 ha V x => ?_⟩
  · nlinarith
  have a4 : a ≤ 1 / 4 := ha.trans (min_le_right _ _)
  have S : ∑ v ∈ V, hW a v ≤ P / a ^ 2 := by rw [le_div_iff₀ (by positivity), mul_comm]; exact hs a a0 (ha.trans (min_le_left _ _)) V
  constructor
  · set m := ⌈1 / a⌉₊ with hm
    have m1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (by positivity)
    have l1 : 1 / a ≤ m := Nat.le_ceil _
    have l2 : (m : ℝ) ≤ 2 / a := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / a)).le
      have : (1 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
      calc _ ≤ 1 / a + 1 := by assumption
        _ ≤ 1 / a + 1 / a := by linarith
        _ = _ := by ring
    have u := Ug_ir hl (I hl mu) V (hW_nn a) x m1 (s := 16 * a ^ 2) (fun v _ => by
      unfold hW
      have := pow_le_pow_left₀ (W_pos (pt a v)).le (W_two (pt a v)) 3
      nlinarith [sq_nonneg a]) S
    have e1 : 16 * a ^ 2 * (C * (m : ℝ) ^ 2) ≤ C * 64 := by
      calc _ ≤ 16 * a ^ 2 * (C * (2 / a) ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    have e2 : C / (m : ℝ) ^ 2 * (P / a ^ 2) ≤ C * P := by
      calc _ ≤ C / (1 / a) ^ 2 * (P / a ^ 2) := by gcongr
        _ = _ := by field_simp
    have : 0 ≤ C * (2 ^ 13 + 16 * P) := by positivity
    linarith
  · intro hx
    set n := nrm x with hn
    have n4 : (4 : ℝ) ≤ n := by
      by_contra k
      have : a * n < 1 / 4 * 4 := by nlinarith [not_le.1 k]
      linarith
    have n4' : 4 ≤ n := by exact_mod_cast n4
    set m := n / 2 with hm
    have m1 : 1 ≤ m := by omega
    have l1 : (n : ℝ) / 4 ≤ m := by
      have : n ≤ 4 * m := by omega
      have : (n : ℝ) ≤ 4 * m := by exact_mod_cast this
      linarith
    have l2 : (m : ℝ) ≤ n / 2 := by
      have : 2 * m ≤ n := by omega
      have : 2 * (m : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have n0 : (0 : ℝ) < n := by linarith
    set t := a * n with ht
    have t0 : 0 < t := by positivity
    have u := Ug_ir hl (I hl mu) V (hW_nn a) x m1 (s := 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3) (fun v hv => by
      unfold hW
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le (W_far a0 (half_pos t0) ?_) 3) (by positivity)
      have : n ≤ nrm (x - v) + nrm v := le_nrm_sub x v
      have : n ≤ 2 * nrm v := by omega
      have : (n : ℝ) ≤ 2 * nrm v := by exact_mod_cast this
      rw [ht]; nlinarith) S
    have e1 : 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3 * (C * (m : ℝ) ^ 2) ≤ C * 2 ^ 13 / t ^ 2 := by
      calc _ ≤ 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3 * (C * (n / 2) ^ 2) := by gcongr
        _ = C * 2 ^ 11 / t ^ 2 * (1 / t ^ 2) := by
            have : (n : ℝ) = t / a := by rw [ht]; field_simp
            rw [this]; field_simp; ring
        _ ≤ C * 2 ^ 11 / t ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]; nlinarith
        _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e2 : C / (m : ℝ) ^ 2 * (P / a ^ 2) ≤ C * (16 * P) / t ^ 2 := by
      calc _ ≤ C / (n / 4) ^ 2 * (P / a ^ 2) := by gcongr
        _ = _ := by rw [ht]; field_simp; norm_num
    have e3 : (C * (64 + P) + C * (2 ^ 13 + 16 * P)) / t ^ 2 = C * (64 + P) / t ^ 2 + C * 2 ^ 13 / t ^ 2 + C * (16 * P) / t ^ 2 := by ring
    have : 0 ≤ C * (64 + P) / t ^ 2 := by positivity
    rw [e3]; linarith

set_option maxHeartbeats 8000000 in
/-- **The comparison with `W`.** -/
theorem flat_cmp {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ K κ0 a₀ : ℝ, R ≤ K ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {V : Finset Z4}, 0 < l → 0 < a → a ≤ a₀ →
      l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 2 ≤ κ0 → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
      ∀ x : Z4, a * nrm x ≤ R → |Ug l mu (Jc (nphi l mu)) V (hW a) x - W (pt a x)| ≤ η := by
  have C1 := (I one_pos 0).one
  obtain ⟨A, a1, A1, a10, a11, hA⟩ := Ug_hW I
  -- the ball
  set K := R + 1 + (4 * (A + 4) / η + 1) with hK
  have q0 : 0 ≤ 4 * (A + 4) / η := by positivity
  have K1 : 1 ≤ K := by rw [hK]; linarith
  have Kη : (A + 4) / K ^ 2 ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * (A + 4) / η ≤ K := by rw [hK]; linarith
    rw [div_le_iff₀ η0] at h1
    nlinarith
  set t := η / (16 * (K + 1) ^ 2) with ht
  have t0 : 0 < t := by positivity
  have tK : t * (4 * (K + 1) ^ 2) = η / 4 := by rw [ht]; field_simp; norm_num
  -- Taylor's formula and uniform continuity
  set B : Set E4 := Metric.closedBall 0 (K + 1) with hB
  have Bc : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M, M0, hM⟩ := taylor3 isOpen_univ W_smooth.contDiffOn Bc (subset_univ _)
  obtain ⟨ρ1, ρ10, hρ1⟩ := Metric.uniformContinuousOn_iff.1 (Bc.uniformContinuousOn_of_continuous (f := fun y => W y ^ 3) (W_cont.pow 3).continuousOn) (t / 64) (by positivity)
  obtain ⟨ρ, ρ0, r1, r2, r3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < ρ1 ∧ 2 * M * ρ ≤ t / 32 := by
    refine ⟨min 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1)))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1))))).trans (min_le_left _ _); linarith
    · have := (min_le_right 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1))))).trans (min_le_right _ _)
      have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * M + 1)
      have e : (2 * M + 1) * (t / (32 * (2 * M + 1))) = t / 32 := by field_simp
      rw [e] at k
      exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans k
  set F := A + 2 + η with hF
  have F0 : 0 < F := by positivity
  set Z := 2 ^ 42 * C ^ 4 * (16 + 2 + A) + 2 ^ 25 * C ^ 4 * F with hZ
  have Z0 : 0 < Z := by positivity
  set κ0 := min (1 / (2 ^ 50 * C ^ 4)) (t * ρ ^ 2 / 16 / Z) with hκ0
  refine ⟨K + 1, κ0, min a1 (ρ / 2), by rw [hK]; linarith, by positivity, by positivity, (min_le_left _ _).trans a11, ?_⟩
  intro l mu a V hl a0 ha hκ reg
  have small : 2 ^ 50 * C ^ 4 * κ0 ≤ 1 := by
    have := min_le_left (1 / (2 ^ 50 * C ^ 4)) (t * ρ ^ 2 / 16 / Z)
    rw [← hκ0, le_div_iff₀ (by positivity)] at this; linarith
  have kZ : κ0 * Z ≤ t * ρ ^ 2 / 16 := by rw [← le_div_iff₀ Z0]; exact min_le_right _ _
  have κ00 : 0 < κ0 := by positivity
  have a1' : a ≤ a1 := ha.trans (min_le_left _ _)
  have aρ : 2 ≤ ρ / a := by rw [le_div_iff₀ a0]; have := ha.trans (min_le_right _ _); linarith
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  set U : Z4 → ℝ := Ug l mu J V (hW a) with hU
  have UA := fun x => (hA (mu := mu) hl a0 a1' V x).1
  have UF := fun x => (hA (mu := mu) hl a0 a1' V x).2
  have U0 : ∀ x, 0 ≤ U x := fun x => Ug_nn hl (hW_nn a) x
  -- the cubes
  set r := ⌊ρ / a⌋₊ with hr
  have rl : (r : ℝ) ≤ ρ / a := Nat.floor_le (by positivity)
  have ru : ρ / a / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ / a); rw [← hr] at this; linarith
  have r0' : (0 : ℝ) < r := by linarith
  have r0 : 0 < r := by exact_mod_cast r0'
  have ar : a * r ≤ ρ := by rw [le_div_iff₀ a0] at rl; linarith
  have ar' : ρ / 2 ≤ a * r := by have := mul_le_mul_of_nonneg_left ru a0.le; have e : a * (ρ / a / 2) = ρ / 2 := by field_simp
                                 linarith
  set H := ⌊1 / a⌋₊ with hH
  have rH : r ≤ H := Nat.floor_le_floor (by gcongr)
  have hκ' : l / (J : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ0 := by
    refine le_trans ?_ hκ
    have h1 : (H : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
    have h2 : 0 ≤ Real.log (1 + H) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg H))
    gcongr
  obtain ⟨p1, p2, p3, -, -⟩ := fac hl (I hl mu) hJ hκ' small r r0 rH
  -- one step
  set er := t * ρ ^ 2 * (5 / 32) with her
  have step : ∀ x : Z4, a * nrm x ≤ K → |U x - W (pt a x) - ∑ z ∈ zb r, E l mu J r z * (U (z + x) - W (pt a (z + x)))| ≤ er := fun x hx => by
    have near : ∀ z : Z4, nrm z ≤ r → a * nrm (z + x) ≤ K + ρ := fun z hz => by
      have h1 : nrm (z + x) ≤ nrm z + nrm x := by have := nrm_sub_le (z + x) x; have k := le_nrm_sub (z + x) x; rw [add_sub_cancel_right] at k; exact k
      have h1' : (nrm (z + x) : ℝ) ≤ r + nrm x := by exact_mod_cast h1.trans (Nat.add_le_add_right hz _)
      nlinarith
    have sub : cu x r ⊆ V := fun v hv => by
      have := near (v - x) (mem_cu.1 hv).le
      rw [sub_add_cancel] at this
      exact reg v (by linarith)
    set y := pt a x with hy
    have yB : y ∈ B := mem_closedBall_zero_iff.2 (by rw [hy, pt_norm a0.le]; linarith)
    have dz : ∀ z : Z4, nrm z ≤ r → ‖pt a z‖ ≤ ρ := fun z hz => by
      rw [pt_norm a0.le]
      have : (nrm z : ℝ) ≤ r := by exact_mod_cast hz
      nlinarith
    have pa : ∀ z : Z4, pt a (z + x) = y + pt a z := fun z => by ext i; simp only [hy, pt, Pi.add_apply]; push_cast; ring
    have os := one_step (H := H) hl (I hl mu) hJ hκ' small r0 rH sub (h := hW a) (w := fun x => W (pt a x)) (hW_nn a) (h0 := a ^ 2 * (2 * W y ^ 3)) (h1 := a ^ 2 * 16) (ω := a ^ 2 * (t / 32)) (τ := M * ρ ^ 3) (M := A) (W := 2)
      (fun v hv => ?_) ?_ (by linarith) (fun v _ _ => UA v) ?_ (c := fun i => a * fderiv ℝ W y (Pi.single i 1)) (B := fun i j => a ^ 2 * hess W y (Pi.single i 1) (Pi.single j 1)) ?_ fun z hz => ?_
    · refine os.trans ?_
      have rr : (a * r) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) ar 2
      have t1 : 2 * (r : ℝ) ^ 2 * (a ^ 2 * (t / 32)) ≤ t * ρ ^ 2 / 32 + t * ρ ^ 2 / 32 := by
        calc _ = (a * r) ^ 2 * (t / 16) := by ring
          _ ≤ ρ ^ 2 * (t / 16) := by gcongr
          _ = _ := by ring
      have t2 : 2 * (M * ρ ^ 3) ≤ t * ρ ^ 2 / 32 := by
        calc _ = 2 * M * ρ * ρ ^ 2 := by ring
          _ ≤ t / 32 * ρ ^ 2 := by gcongr
          _ = _ := by ring
      have t3 : 2 ^ 42 * C ^ 4 * κ0 * ((r : ℝ) ^ 2 * (a ^ 2 * 16) + 2 + A) ≤ t * ρ ^ 2 / 32 + t * ρ ^ 2 / 32 := by
        have : (r : ℝ) ^ 2 * (a ^ 2 * 16) ≤ 16 := by
          have : ρ ^ 2 ≤ 1 := pow_le_one₀ ρ0.le r1
          calc _ = (a * r) ^ 2 * 16 := by ring
            _ ≤ _ := by linarith
        calc _ ≤ 2 ^ 42 * C ^ 4 * κ0 * (16 + 2 + A) := by gcongr
          _ ≤ κ0 * Z := by rw [hZ]; have : 0 ≤ κ0 * (2 ^ 25 * C ^ 4 * F) := by positivity
                           linarith
          _ ≤ _ := kZ.trans (by linarith)
      rw [her]; linarith
    · have hv' : nrm (v - x) ≤ r := (mem_cu.1 hv).le
      have vB : pt a v ∈ B := mem_closedBall_zero_iff.2 (by
        rw [pt_norm a0.le]; have := near (v - x) hv'; rw [sub_add_cancel] at this; linarith)
      have d : dist (pt a v) y < ρ1 := by
        have := pa (v - x); rw [sub_add_cancel] at this
        rw [this, dist_self_add_left]; exact (dz _ hv').trans_lt r2
      have := hρ1 _ vB _ yB d
      rw [Real.dist_eq] at this
      unfold hW
      rw [show 2 * a ^ 2 * W (pt a v) ^ 3 - a ^ 2 * (2 * W y ^ 3) = a ^ 2 * (2 * (W (pt a v) ^ 3 - W y ^ 3)) by ring, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2), abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have := pow_le_pow_left₀ (W_pos y).le (W_two y) 3
      have := pow_pos (W_pos y) 3
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [abs_of_pos (W_pos _)]; exact W_two _
    · rw [← Finset.mul_sum, W_pde]; ring
    · have zr := mem_zb.1 hz
      have T := hM y (pt a z) fun s hs => ?_
      · have sm : pt a z = ∑ i, (a * (z i : ℝ)) • (Pi.single i 1 : E4) := by
          ext j; simp [pt, Finset.sum_apply, Pi.single_apply]
        have e2 : fderiv ℝ W y (pt a z) = ∑ i, a * fderiv ℝ W y (Pi.single i 1) * (z i : ℝ) := by
          rw [sm, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
        have e3 : hess W y (pt a z) (pt a z) = ∑ i, ∑ j, a ^ 2 * hess W y (Pi.single i 1) (Pi.single j 1) * ((z i : ℝ) * z j) := by
          rw [sm, map_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, _root_.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [e2, e3] at T
        refine le_trans (le_of_eq ?_) (T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (dz z zr) 3) M0))
        rw [pa]; congr 1; ring
      · refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
        have h1 : ‖y‖ ≤ K := by rw [hy, pt_norm a0.le]; exact hx
        have h2 : ‖s • pt a z‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact mul_le_one₀ hs.2 (norm_nonneg _) ((dz z zr).trans r1)
        linarith
  -- the maximum
  set q : Z4 → ℝ := fun x => a ^ 2 * ∑ i, (x i : ℝ) ^ 2 with hq
  have q0 : ∀ x, 0 ≤ q x := fun x => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have qK : ∀ x : Z4, a * nrm x ≤ K + 1 → t * q x ≤ η / 4 := fun x hx => by
    rw [← tK]
    refine mul_le_mul_of_nonneg_left ?_ t0.le
    calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq_nrm x) (by positivity)
      _ = 4 * (a * nrm x) ^ 2 := by ring
      _ ≤ _ := by gcongr
  set f : Z4 → ℝ := fun x => |U x - W (pt a x)| + t * q x with hf
  have big : ∀ x : Z4, K ≤ a * nrm x → a * nrm x ≤ K + 1 → f x ≤ η / 2 := fun x h1 h2 => by
    have u := UF x (K1.trans h1)
    have w := W_far a0 (by linarith : 0 < K) h1
    have w0 := W_pos (pt a x)
    have u0 := U0 x
    have u' : U x ≤ A / K ^ 2 := u.trans (by gcongr)
    have : |U x - W (pt a x)| ≤ (A + 4) / K ^ 2 := by
      rw [add_div, abs_le]
      have : 0 ≤ A / K ^ 2 := by positivity
      have : 0 ≤ 4 / K ^ 2 := by positivity
      constructor <;> linarith
    have := qK x h2
    simp only [hf]; linarith
  set D : Finset Z4 := zb ⌊(K + 1) / a⌋₊ with hD
  have mD : ∀ x : Z4, x ∈ D ↔ a * nrm x ≤ K + 1 := fun x => by
    rw [hD, mem_zb, Nat.le_floor_iff (by positivity), le_div_iff₀ a0, mul_comm]
  obtain ⟨x0, hx0, mx⟩ := Finset.exists_max_image D f ⟨0, (mD 0).2 (by rw [nrm_zero]; simp; linarith)⟩
  have top : f x0 ≤ η / 2 := by
    rcases le_or_gt K (a * nrm x0) with h | h
    · exact big x0 h ((mD x0).1 hx0)
    exfalso
    have s := step x0 h.le
    have fF : f x0 ≤ F := by
      have := qK x0 (by linarith)
      have : |U x0 - W (pt a x0)| ≤ A + 2 := by
        rw [abs_le]; have := U0 x0; have := UA x0; have := W_pos (pt a x0); have := W_two (pt a x0)
        constructor <;> linarith
      simp only [hf, hF]; linarith
    have f0 : 0 ≤ f x0 := add_nonneg (abs_nonneg _) (mul_nonneg t0.le (q0 _))
    have mz : ∀ z ∈ zb r, f (z + x0) ≤ f x0 := fun z hz => mx _ ((mD _).2 (by
      have k := le_nrm_sub (z + x0) x0; rw [add_sub_cancel_right] at k
      have h1' : (nrm (z + x0) : ℝ) ≤ r + nrm x0 := by exact_mod_cast k.trans (Nat.add_le_add_right (mem_zb.1 hz) _)
      nlinarith))
    -- the average of the square
    have avq : ∑ z ∈ zb r, E l mu J r z * q (z + x0) = ph l mu J r * q x0 + a ^ 2 * mo l mu J r := by
      have e : ∀ z : Z4, E l mu J r z * q (z + x0) = E l mu J r z * q x0 + a ^ 2 * (E l mu J r z * ∑ i, (z i : ℝ) ^ 2) + E l mu J r z * ∑ i, (2 * a ^ 2 * x0 i) * (z i : ℝ) := fun z => by
        simp only [hq]
        have : ∑ i, (((z + x0) i : ℤ) : ℝ) ^ 2 = ∑ i, (x0 i : ℝ) ^ 2 + ∑ i, (z i : ℝ) ^ 2 + ∑ i, 2 * (x0 i : ℝ) * (z i : ℝ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; push_cast; ring
        have e2 : ∑ i, (2 * a ^ 2 * x0 i) * (z i : ℝ) = a ^ 2 * ∑ i, 2 * (x0 i : ℝ) * (z i : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, e2]; ring
      rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib, av_lin hl, add_zero, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
    have mg := mo_ge (mu := mu) (J := J) hl r
    have gain : ρ ^ 2 / 4 ≤ a ^ 2 * mo l mu J r := by
      calc ρ ^ 2 / 4 = (ρ / 2) ^ 2 := by ring
        _ ≤ (a * r) ^ 2 := by gcongr
        _ = a ^ 2 * ((r : ℝ) ^ 2 * 1) := by ring
        _ ≤ a ^ 2 * mo l mu J r := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ mg) (by positivity)
          exact mul_le_mul_of_nonneg_left p1 (by positivity)
    have av : |∑ z ∈ zb r, E l mu J r z * (U (z + x0) - W (pt a (z + x0)))| ≤ ph l mu J r * f x0 - t * (ph l mu J r * q x0 + a ^ 2 * mo l mu J r) := by
      calc _ ≤ ∑ z ∈ zb r, E l mu J r z * (f x0 - t * q (z + x0)) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => by
            rw [abs_mul, abs_of_nonneg (E_nn hl r z)]
            refine mul_le_mul_of_nonneg_left ?_ (E_nn hl r z)
            have := mz z hz
            simp only [hf] at this ⊢; linarith)
        _ = _ := by
            rw [← avq, Finset.mul_sum]
            unfold Exit.ph
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun z _ => by ring
    have s1 := abs_sub_abs_le_abs_sub (U x0 - W (pt a x0)) (∑ z ∈ zb r, E l mu J r z * (U (z + x0) - W (pt a (z + x0))))
    have g1 : t * (ρ ^ 2 / 4) ≤ t * (a ^ 2 * mo l mu J r) := mul_le_mul_of_nonneg_left gain t0.le
    have g2 : (ph l mu J r - 1) * f x0 ≤ t * ρ ^ 2 / 16 := by
      calc _ ≤ 2 ^ 25 * C ^ 4 * κ0 * F := mul_le_mul (by linarith) fF f0 (by positivity)
        _ ≤ κ0 * Z := by rw [hZ]; have : 0 ≤ κ0 * (2 ^ 42 * C ^ 4 * (16 + 2 + A)) := by positivity
                         linarith
        _ ≤ _ := kZ
    have g3 : 0 ≤ (ph l mu J r - 1) * (t * q x0) := mul_nonneg (by linarith) (mul_nonneg t0.le (q0 _))
    have fe : |U x0 - W (pt a x0)| = f x0 - t * q x0 := by simp only [hf]; ring
    have tp : 0 < t * ρ ^ 2 := by positivity
    rw [her] at s
    nlinarith
  intro x hx
  have := mx x ((mD x).2 (by rw [hK]; linarith))
  have h2 := mul_nonneg t0.le (q0 x)
  simp only [hf] at this top
  linarith

end FlatTriviality
