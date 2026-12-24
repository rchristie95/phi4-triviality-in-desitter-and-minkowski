module

public import DSTriviality.ScaleProf
public import DSTriviality.FlatCmp

/-!
# The flat two-point function against the conformal factor, with its own constant

As `FlatCmp.lean`, but with one logarithm: the two-point function in a set that contains a large ball, summed against `2a² W(a·)³` and divided by the constant `ζ` of the cubes of size `r = ⌊ρ/a⌋`, is close to `W(a·)` on compact sets
(`cmpZ`).  With only one logarithm `ζ` is not known to be close to one.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

/-- **One step**, with the constant of the cube. -/
lemma one_stepZ {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l) (J0 : 0 < J) {θ : ℝ} {V : Finset Z4} {x : Z4} {r : ℕ} (r0 : 0 < r) (F : Fc l mu J θ r) (sub : cu x r ⊆ V) {h w : Z4 → ℝ} (hh : ∀ v, 0 ≤ h v) {h0 ω τ M W : ℝ} (hω : ∀ v ∈ cu x r, |h v - h0| ≤ ω)
    (M0 : 0 ≤ M) (hU : ∀ y ∈ V, nrm (y - x) ≤ r → Ug l mu J V h y ≤ zt l mu J r * M) (hW : |w x| ≤ W) {c : Fin 4 → ℝ} {B : Fin 4 → Fin 4 → ℝ} (hB : ∑ i, B i i = -h0)
    (hT : ∀ z ∈ zb r, |w (z + x) - w x - (∑ i, c i * (z i : ℝ) + 1 / 2 * ∑ i, ∑ j, B i j * ((z i : ℝ) * z j))| ≤ τ) :
    |Ug l mu J V h x - zt l mu J r * w x - ∑ z ∈ zb r, E l mu J r z * (Ug l mu J V h (z + x) - zt l mu J r * w (z + x))| ≤ zt l mu J r * ((r : ℝ) ^ 2 * ω + 2 * τ + θ * (W + M)) := by
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  set m := mo l mu J r with hm
  set N := NN l mu J r with hN
  set ζ := zt l mu J r with hζ
  have m1 : (r : ℝ) ^ 2 ≤ m := mo_low hl F
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) m1
  have m8 : m ≤ 8 * (r : ℝ) ^ 2 := mo_up hl F
  have N0 : 0 ≤ N := sum_nonneg fun _ _ => gg_nn hl _ _ _
  have Nz : N = ζ * (m / 8) := by
    rw [hζ]; unfold zt; change N = 8 * N / m * (m / 8); field_simp
  have ζ0 : 0 ≤ ζ := by rw [hζ]; unfold zt; positivity
  have N2 : N ≤ ζ * (r : ℝ) ^ 2 := by rw [Nz]; exact mul_le_mul_of_nonneg_left (by linarith) ζ0
  have p1 := F.one
  have p2 := F.up
  have θ0 : 0 ≤ θ := by linarith
  have ω0 : 0 ≤ ω := (abs_nonneg _).trans (hω x (mem_cu.2 (by rw [sub_self, nrm_zero]; exact r0)))
  -- the source in the cube
  have shift : ∀ F : Z4 → ℝ, ∑ v ∈ cu x r, gg l mu J (cu x r) x v * F v = ∑ v ∈ bl r, gg l mu J (bl r) 0 v * F (v + x) := fun F => by
    conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
    exact sum_congr rfl fun w _ => by
      have := gg_cu (mu := mu) (J := J) hl x r w
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]; rw [← this]; rfl
  have src : |∑ v ∈ cu x r, gg l mu J (cu x r) x v * h v - N * h0| ≤ ζ * ((r : ℝ) ^ 2 * ω) := by
    rw [shift, hN]; unfold NN
    rw [sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ v ∈ bl r, gg l mu J (bl r) 0 v * ω := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (gg_nn hl _ _ _)]
          exact mul_le_mul_of_nonneg_left (hω _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)) (gg_nn hl _ _ _))
      _ = N * ω := by rw [← sum_mul]; rfl
      _ ≤ ζ * (r : ℝ) ^ 2 * ω := mul_le_mul_of_nonneg_right N2 ω0
      _ = _ := by ring
  -- the walk
  have up := sum_step (mu := mu) hl J0 (V := V) (sub (mem_cu.2 (by rw [sub_self, nrm_zero]; exact r0))) r0 (F := h) fun v _ => hh v
  have up2 : ∑ v ∈ V, gg l mu J (cu x r) x v * h v = ∑ v ∈ cu x r, gg l mu J (cu x r) x v * h v := (sum_subset sub fun y _ hy => by rw [gg_out (Or.inr hy), zero_mul]).symm
  rw [up2] at up
  have lo := low_gen (mu := mu) hl J0 r0 sub F.m le_rfl hh (mul_nonneg ζ0 M0) hU
  change Ug l mu J V h x ≤ _ + ∑ z ∈ zb r, E l mu J r z * Ug l mu J V h (z + x) at up
  -- the smooth function
  have avw : |∑ z ∈ zb r, E l mu J r z * w (z + x) - (ph l mu J r * w x - h0 * (m / 8))| ≤ 2 * τ := by
    have e : ph l mu J r * w x - h0 * (m / 8) = ∑ z ∈ zb r, E l mu J r z * (w x + (∑ i, c i * (z i : ℝ) + 1 / 2 * ∑ i, ∑ j, B i j * ((z i : ℝ) * z j))) := by
      simp only [mul_add (E l mu J r _) (w x)]
      rw [sum_add_distrib, av_quad hl, hB, ← sum_mul]; unfold ph; ring
    rw [e, ← sum_sub_distrib]
    have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hT 0 (mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)))
    calc _ ≤ ∑ z ∈ zb r, E l mu J r z * τ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (E_nn hl r z)]
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hT z hz)) (E_nn hl r z)
          congr 1; ring)
      _ = ph l mu J r * τ := by rw [← sum_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [F.up']) τ0
  have E4 : |(ph l mu J r - 1) * w x| ≤ θ * W := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ph l mu J r - 1)]
    exact mul_le_mul (by linarith) hW (abs_nonneg _) θ0
  have E5 : l / (J : ℝ) ^ 2 * ((∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * (44 * (ζ * M))) ≤ ζ * (θ * M) := by
    calc _ = (l / (J : ℝ) ^ 2 * (∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * 352) * (ζ * M / 8) := by ring
      _ ≤ θ * (ζ * M / 8) := mul_le_mul_of_nonneg_right F.d (by positivity)
      _ ≤ _ := by have : 0 ≤ ζ * (θ * M) := by positivity
                  linarith
  have sp : ∑ z ∈ zb r, E l mu J r z * (Ug l mu J V h (z + x) - ζ * w (z + x)) = ∑ z ∈ zb r, E l mu J r z * Ug l mu J V h (z + x) - ζ * ∑ z ∈ zb r, E l mu J r z * w (z + x) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [sp]
  have a1 := abs_le.1 src
  obtain ⟨b1, b2⟩ := abs_le.1 avw
  obtain ⟨b3, b4⟩ := abs_le.1 E4
  have b1' := mul_le_mul_of_nonneg_left b1 ζ0
  have b2' := mul_le_mul_of_nonneg_left b2 ζ0
  have b3' := mul_le_mul_of_nonneg_left b3 ζ0
  have b4' := mul_le_mul_of_nonneg_left b4 ζ0
  have Nh : N * h0 = ζ * (h0 * (m / 8)) := by rw [Nz]; ring
  have M' : 0 ≤ ζ * (θ * M) := by positivity
  rw [abs_le]
  constructor <;> linarith

end DSTriviality.Exit

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (mx Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos)
open DSTriviality.S4 (W W_pos W_two W_cont W_den W_line dW_line ln ln_zero shift_deriv)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The two-point function summed against a source, by the profile: the near part and the far part. -/
lemma Ug_irZ {l mu D : ℝ} {J : ℝ≥0} (hl : 0 < l) {ζ : ℝ} {j : ℕ} (I : Prof l mu J ζ j D) (D0 : 0 ≤ D * ζ) (V : Finset Z4) {h : Z4 → ℝ} (h0 : ∀ v, 0 ≤ h v) (x : Z4) {m : ℕ} (m1 : 1 ≤ m) (mj : j ≤ 4 * m) {s S : ℝ} (hs : ∀ v, nrm (x - v) ≤ m → h v ≤ s) (hS : ∑ v ∈ V, h v ≤ S) :
    Ug l mu J V h x ≤ s * (D * ζ * (m : ℝ) ^ 2) + D * ζ / (m : ℝ) ^ 2 * S := by
  classical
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
      _ ≤ _ := mul_le_mul_of_nonneg_left (I.sum m m1 mj) s0
  · calc _ ≤ ∑ v ∈ V.filter fun v => ¬nrm (x - v) ≤ m, D * ζ / (m : ℝ) ^ 2 * h v := Finset.sum_le_sum fun v hv => by
          have n := not_le.1 (Finset.mem_filter.1 hv).2
          have q : nrm (x - v) ≤ mx (x - v) := le_max_right 1 _
          refine mul_le_mul_of_nonneg_right ((gg_le hl V x v).trans ((I.far _ (by omega)).trans ?_)) (h0 v)
          have : (m : ℝ) ≤ mx (x - v) := by exact_mod_cast n.le.trans q
          gcongr
      _ ≤ D * ζ / (m : ℝ) ^ 2 * ∑ v ∈ V, h v := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h0 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- The bounds on the sum from the profile. -/
lemma Ug_hWZ {C : ℝ} (C1 : 1 ≤ C) : ∃ A a₀ : ℝ, 1 ≤ A ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a ζ : ℝ} {J : ℝ≥0} {j : ℕ}, 0 < l → 0 < a → a ≤ a₀ → 0 < ζ → a * j ≤ 1 → Prof l mu J ζ j C → ∀ (V : Finset Z4) (x : Z4),
    Ug l mu J V (hW a) x ≤ ζ * A ∧ (1 ≤ a * nrm x → Ug l mu J V (hW a) x ≤ ζ * (A / (a * nrm x) ^ 2)) := by
  obtain ⟨a₀, h0, h1, hs⟩ := hW_sum one_pos
  set P := 8 * Real.pi ^ 2 + 1 with hP
  have P0 : 0 < P := by positivity
  refine ⟨C * (64 + P) + C * (2 ^ 13 + 16 * P), min a₀ (1 / 4), ?_, lt_min h0 (by norm_num), (min_le_left _ _).trans h1, fun {l mu a ζ J j} hl a0 ha ζ0 aj I V x => ?_⟩
  · nlinarith
  have a4 : a ≤ 1 / 4 := ha.trans (min_le_right _ _)
  have S : ∑ v ∈ V, hW a v ≤ P / a ^ 2 := by rw [le_div_iff₀ (by positivity), mul_comm]; exact hs a a0 (ha.trans (min_le_left _ _)) V
  have j1 : (j : ℝ) ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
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
    have mj : j ≤ m := by exact_mod_cast j1.trans l1
    have u := Ug_irZ hl I (by positivity) V (hW_nn a) x m1 (by omega) (s := 16 * a ^ 2) (fun v _ => by
      unfold hW
      have := pow_le_pow_left₀ (W_pos (pt a v)).le (W_two (pt a v)) 3
      nlinarith [sq_nonneg a]) S
    have e1 : 16 * a ^ 2 * (C * ζ * (m : ℝ) ^ 2) ≤ ζ * (C * 64) := by
      calc _ ≤ 16 * a ^ 2 * (C * ζ * (2 / a) ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    have e2 : C * ζ / (m : ℝ) ^ 2 * (P / a ^ 2) ≤ ζ * (C * P) := by
      calc _ ≤ C * ζ / (1 / a) ^ 2 * (P / a ^ 2) := by gcongr
        _ = _ := by field_simp
    have : 0 ≤ ζ * (C * (2 ^ 13 + 16 * P)) := by positivity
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
    have l1' : n ≤ 4 * m := by omega
    have l1 : (n : ℝ) / 4 ≤ m := by
      have : (n : ℝ) ≤ 4 * m := by exact_mod_cast l1'
      linarith
    have l2 : (m : ℝ) ≤ n / 2 := by
      have : 2 * m ≤ n := by omega
      have : 2 * (m : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have n0 : (0 : ℝ) < n := by linarith
    have mj : j ≤ 4 * m := by
      have : (j : ℝ) ≤ n := j1.trans (by rw [div_le_iff₀ a0]; linarith)
      exact (by exact_mod_cast this : j ≤ n).trans l1'
    set t := a * n with ht
    have t0 : 0 < t := by positivity
    have u := Ug_irZ hl I (by positivity) V (hW_nn a) x m1 mj (s := 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3) (fun v hv => by
      unfold hW
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le (W_far a0 (half_pos t0) ?_) 3) (by positivity)
      have : n ≤ nrm (x - v) + nrm v := le_nrm_sub x v
      have : n ≤ 2 * nrm v := by omega
      have : (n : ℝ) ≤ 2 * nrm v := by exact_mod_cast this
      rw [ht]; nlinarith) S
    have e1 : 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3 * (C * ζ * (m : ℝ) ^ 2) ≤ ζ * (C * 2 ^ 13 / t ^ 2) := by
      calc _ ≤ 2 * a ^ 2 * (4 / (t / 2) ^ 2) ^ 3 * (C * ζ * (n / 2) ^ 2) := by gcongr
        _ = ζ * (C * 2 ^ 11 / t ^ 2 * (1 / t ^ 2)) := by
            have : (n : ℝ) = t / a := by rw [ht]; field_simp
            rw [this]; field_simp; ring
        _ ≤ ζ * (C * 2 ^ 11 / t ^ 2 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) ζ0.le
            rw [div_le_one (by positivity)]; nlinarith
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) ζ0.le
    have e2 : C * ζ / (m : ℝ) ^ 2 * (P / a ^ 2) ≤ ζ * (C * (16 * P) / t ^ 2) := by
      calc _ ≤ C * ζ / (n / 4) ^ 2 * (P / a ^ 2) := by gcongr
        _ = _ := by rw [ht]; field_simp; norm_num
    have e3 : ζ * ((C * (64 + P) + C * (2 ^ 13 + 16 * P)) / t ^ 2) = ζ * (C * (64 + P) / t ^ 2) + ζ * (C * 2 ^ 13 / t ^ 2) + ζ * (C * (16 * P) / t ^ 2) := by ring
    have : 0 ≤ ζ * (C * (64 + P) / t ^ 2) := by positivity
    rw [e3]; linarith

set_option maxHeartbeats 8000000 in
/-- **The comparison with `W`**, for the two-point function divided by the constant of the cubes of size `⌊ρ/a⌋`, for all small `ρ`. -/
theorem cmpZ {C : ℝ} (C1 : 1 ≤ C) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ K ρ₀ : ℝ, R ≤ K ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ θ a₀ : ℝ, 0 < θ ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {J : ℝ≥0} {V : Finset Z4} {j r : ℕ}, 0 < l → 0 < J → 0 < a → a ≤ a₀ →
      r = ⌊ρ / a⌋₊ → a * j ≤ 1 → DSTriviality.Exit.Fc l mu J θ r → 0 < zt l mu J r → Prof l mu J (zt l mu J r) j C → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
      ∀ x : Z4, a * nrm x ≤ R → |Ug l mu J V (hW a) x / zt l mu J r - W (pt a x)| ≤ η := by
  obtain ⟨A, a1, A1, a10, a11, hA⟩ := Ug_hWZ C1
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
  obtain ⟨ρ₀, ρ₀0, q1, q2, q3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < ρ1 ∧ 2 * M * ρ ≤ t / 32 := by
    refine ⟨min 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1)))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1))))).trans (min_le_left _ _); linarith
    · have := (min_le_right 1 (min (ρ1 / 2) (t / (32 * (2 * M + 1))))).trans (min_le_right _ _)
      have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * M + 1)
      have e : (2 * M + 1) * (t / (32 * (2 * M + 1))) = t / 32 := by field_simp
      rw [e] at k
      exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans k
  refine ⟨K + 1, ρ₀, by rw [hK]; linarith, ρ₀0, q1, fun ρ ρ0 hρ => ?_⟩
  have r1 : ρ ≤ 1 := hρ.trans q1
  have r2 : ρ < ρ1 := hρ.trans_lt q2
  have r3 : 2 * M * ρ ≤ t / 32 := (mul_le_mul_of_nonneg_left hρ (by positivity)).trans q3
  set F := A + 2 + η with hF
  have F0 : 0 < F := by positivity
  set θ := t * ρ ^ 2 / 16 / F with hθ
  have θ0 : 0 < θ := by positivity
  have θF : θ * F = t * ρ ^ 2 / 16 := by rw [hθ]; field_simp
  refine ⟨θ, min a1 (ρ / 2), θ0, by positivity, (min_le_left _ _).trans a11, ?_⟩
  intro l mu a J V j r hl J0 a0 ha hr aj Fr ζ0 Pr reg
  have a1' : a ≤ a1 := ha.trans (min_le_left _ _)
  have aρ : 2 ≤ ρ / a := by rw [le_div_iff₀ a0]; have := ha.trans (min_le_right _ _); linarith
  set ζ := zt l mu J r with hζ
  set U : Z4 → ℝ := fun x => Ug l mu J V (hW a) x / ζ with hU
  have UA : ∀ x, U x ≤ A := fun x => by simp only [hU]; rw [div_le_iff₀ ζ0, mul_comm]; exact (hA hl a0 a1' ζ0 aj Pr V x).1
  have UF : ∀ x : Z4, 1 ≤ a * nrm x → U x ≤ A / (a * nrm x) ^ 2 := fun x h => by simp only [hU]; rw [div_le_iff₀ ζ0, mul_comm]; exact (hA hl a0 a1' ζ0 aj Pr V x).2 h
  have U0 : ∀ x, 0 ≤ U x := fun x => div_nonneg (Ug_nn hl (hW_nn a) x) ζ0.le
  -- the cubes
  have rl : (r : ℝ) ≤ ρ / a := by rw [hr]; exact Nat.floor_le (by positivity)
  have ru : ρ / a / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ / a); rw [← hr] at this; linarith
  have r0' : (0 : ℝ) < r := by linarith
  have r0 : 0 < r := by exact_mod_cast r0'
  have ar : a * r ≤ ρ := by rw [le_div_iff₀ a0] at rl; linarith
  have ar' : ρ / 2 ≤ a * r := by have := mul_le_mul_of_nonneg_left ru a0.le; have e : a * (ρ / a / 2) = ρ / 2 := by field_simp
                                 linarith
  have p1 := Fr.one
  have p2 := Fr.up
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
    have os := one_stepZ hl J0 r0 Fr sub (h := hW a) (w := fun x => W (pt a x)) (hW_nn a) (h0 := a ^ 2 * (2 * W y ^ 3)) (ω := a ^ 2 * (t / 32)) (τ := M * ρ ^ 3) (M := A) (W := 2)
      (fun v hv => ?_) (by linarith) (fun v _ _ => (hA hl a0 a1' ζ0 aj Pr V v).1) ?_ (c := fun i => a * fderiv ℝ W y (Pi.single i 1)) (B := fun i j => a ^ 2 * hess W y (Pi.single i 1) (Pi.single j 1)) ?_ fun z hz => ?_
    · have e : Ug l mu J V (hW a) x - ζ * W y - ∑ z ∈ zb r, E l mu J r z * (Ug l mu J V (hW a) (z + x) - ζ * W (pt a (z + x))) = ζ * (U x - W y - ∑ z ∈ zb r, E l mu J r z * (U (z + x) - W (pt a (z + x)))) := by
        have u1 : ∀ v, Ug l mu J V (hW a) v = ζ * U v := fun v => by simp only [hU]; field_simp
        rw [u1 x, mul_sub, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by rw [u1 (z + x)]; ring
      rw [← hy, ← hζ, e, abs_mul, abs_of_pos ζ0] at os
      refine (le_of_mul_le_mul_left os ζ0).trans ?_
      have rr : (a * r) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) ar 2
      have t1 : (r : ℝ) ^ 2 * (a ^ 2 * (t / 32)) ≤ t * ρ ^ 2 / 32 := by
        calc _ = (a * r) ^ 2 * (t / 32) := by ring
          _ ≤ ρ ^ 2 * (t / 32) := by gcongr
          _ = _ := by ring
      have t2 : 2 * (M * ρ ^ 3) ≤ t * ρ ^ 2 / 32 := by
        calc _ = 2 * M * ρ * ρ ^ 2 := by ring
          _ ≤ t / 32 * ρ ^ 2 := by gcongr
          _ = _ := by ring
      have t3 : θ * (2 + A) ≤ t * ρ ^ 2 / 16 := by
        rw [← θF]; exact mul_le_mul_of_nonneg_left (by linarith) θ0.le
      have tp : 0 ≤ t * ρ ^ 2 := by positivity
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
      have qd := quad (l := l) (mu := mu) (J := J) hl x0 r
      simp only [hq]
      have : ∀ z : Z4, E l mu J r z * (a ^ 2 * ∑ i, ((z + x0) i : ℝ) ^ 2) = a ^ 2 * (E l mu J r z * ∑ i, ((z + x0) i : ℝ) ^ 2) := fun z => by ring
      simp only [this]
      rw [← Finset.mul_sum, qd]; ring
    have mg := mo_low hl Fr
    have gain : ρ ^ 2 / 4 ≤ a ^ 2 * mo l mu J r := by
      calc ρ ^ 2 / 4 = (ρ / 2) ^ 2 := by ring
        _ ≤ (a * r) ^ 2 := by gcongr
        _ = a ^ 2 * (r : ℝ) ^ 2 := by ring
        _ ≤ a ^ 2 * mo l mu J r := mul_le_mul_of_nonneg_left mg (by positivity)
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
      rw [← θF]; exact mul_le_mul (by linarith) fF f0 θ0.le
    have g3 : 0 ≤ (ph l mu J r - 1) * (t * q x0) := mul_nonneg (by linarith) (mul_nonneg t0.le (q0 _))
    have fe : |U x0 - W (pt a x0)| = f x0 - t * q x0 := by simp only [hf]; ring
    have tp : 0 < t * ρ ^ 2 := by positivity
    rw [her] at s
    linarith
  intro x hx
  have := mx x ((mD x).2 (by rw [hK]; linarith))
  have h2 := mul_nonneg t0.le (q0 x)
  simp only [hf] at this
  change |U x - W (pt a x)| ≤ η
  linarith

end FlatTriviality
