module

public import DSTriviality.LowSize

/-!
# The ratio of the sum over a cube and its mean square exit distance

For the free field `NN j = mo j/8`.  `ratio_two`: at the critical coupling the difference is at most a multiple of `(l/J²) log² mo j`.
`low_gen`: the lower Simon-Lieb inequality summed against a nonnegative function.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- The two-point function in `B` summed against `h`. -/
noncomputable def Ug (l mu : ℝ) (J : ℝ≥0) (B : Finset Z4) (h : Z4 → ℝ) (y : Z4) : ℝ := ∑ v ∈ B, gg l mu J B y v * h v

section
variable (hl : 0 < l)
include hl

lemma Ug_out {B : Finset Z4} {h : Z4 → ℝ} {x : Z4} (hx : x ∉ B) : Ug l mu J B h x = 0 := sum_eq_zero fun v _ => by rw [gg_out (Or.inl hx), zero_mul]

lemma Ug_nn {B : Finset Z4} {h : Z4 → ℝ} (h0 : ∀ v, 0 ≤ h v) (x : Z4) : 0 ≤ Ug l mu J B h x := sum_nonneg fun _ _ => mul_nonneg (gg_nn hl _ _ _) (h0 _)

/-- **The lower Simon-Lieb inequality, summed against a nonnegative function.** -/
lemma low_gen (J0 : 0 < J) {B : Finset Z4} {x : Z4} {r : ℕ} (hr : 0 < r) (sub : cu x r ⊆ B) (m : ∀ v ∈ bl r, mB l mu J (bl r) (zb r) v ≤ 8)
    {T : ℝ} (D : ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T) {h : Z4 → ℝ} (h0 : ∀ v, 0 ≤ h v) {U : ℝ} (U0 : 0 ≤ U) (NU : ∀ y ∈ B, nrm (y - x) ≤ r → Ug l mu J B h y ≤ U) :
    ∑ v ∈ cu x r, gg l mu J (cu x r) x v * h v + ∑ w ∈ zb r, E l mu J r w * Ug l mu J B h (w + x) - l / (J : ℝ) ^ 2 * (T * (44 * U)) ≤ Ug l mu J B h x := by
  set Q := cu x r with hQ
  have xQ : x ∈ Q := mem_cu.2 (by rw [sub_self, nrm_zero]; exact hr)
  -- translation of the kernels
  have tr : ∀ v, ∀ F : Z4 → ℝ, (∀ z, 0 ≤ F z) → ∑ z ∈ B \ Q, ex l mu J Q (v + x) z * F z ≤ ∑ z ∈ zb r, ex l mu J (bl r) v z * F (z + x) := fun v F F0 => by
    have e : ∑ z ∈ zb r, ex l mu J (bl r) v z * F (z + x) = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex l mu J Q (v + x) z * F z := by
      rw [sum_map]
      refine sum_congr rfl fun z _ => ?_
      have := ex_equiv (l := l) (mu := mu) (J := J) hl (Equiv.addRight x) (fun a b => nn_add x a b) (bl r) v z
      simp only [Equiv.coe_addRight] at this
      change _ = ex l mu J Q (v + x) (z + x) * F (z + x)
      rw [← this]; rfl
    rw [e, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => mul_nonneg (ex_nn hl _ _ _) (F0 z)
    have h := left_ne_zero_of_mul (mem_filter.1 hz).2
    obtain ⟨-, u, hu, n⟩ := ex_near h
    refine Finset.mem_map.2 ⟨z - x, mem_zb.2 ?_, by simp⟩
    have a := (nn_nrm ((nn_iff _ _).1 ((nn_add (-x) _ _).2 n))).1
    have b := mem_cu.1 hu
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at a
    omega
  have xs : ∀ v, ∑ y ∈ B, xx l mu J B Q v y * h y = ∑ z ∈ B \ Q, ex l mu J Q v z * Ug l mu J B h z := fun v => by
    unfold xx Ug
    simp only [sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  have near : ∀ v ∈ Q, ∀ z, ex l mu J Q v z ≠ 0 → nrm (z - x) ≤ r := fun v _ z hz => by
    obtain ⟨-, u, hu, n⟩ := ex_near hz
    have a := (nn_nrm ((nn_iff _ _).1 ((nn_add (-x) _ _).2 n))).1
    have b := mem_cu.1 hu
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at a
    omega
  -- the main terms
  have a1 : ∑ y ∈ B, gg l mu J Q x y * h y = ∑ v ∈ Q, gg l mu J Q x v * h v := by
    rw [← sum_subset sub fun y _ hy => by rw [gg_out (Or.inr hy), zero_mul]]
  have a2 : ∑ y ∈ B, xx l mu J B Q x y * h y = ∑ w ∈ zb r, E l mu J r w * Ug l mu J B h (w + x) := by
    rw [xs]
    have e : ∑ w ∈ zb r, E l mu J r w * Ug l mu J B h (w + x) = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex l mu J Q x z * Ug l mu J B h z := by
      rw [sum_map]
      refine sum_congr rfl fun z _ => ?_
      change _ = ex l mu J (cu x r) x (z + x) * Ug l mu J B h (z + x)
      rw [ex_cu hl]
    rw [e, ← sum_filter_ne_zero, ← sum_filter_ne_zero (s := map _ _)]
    refine sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    simp only [mem_filter]
    refine and_congr_left fun h' => ?_
    have h1 := left_ne_zero_of_mul h'
    have h2 := right_ne_zero_of_mul h'
    have zB : z ∈ B := by by_contra c; exact h2 (Ug_out hl c)
    have zQ : z ∉ Q := (ex_near h1).1
    refine iff_of_true (mem_sdiff.2 ⟨zB, zQ⟩) ?_
    rw [← sub_add_cancel z x, ex_cu hl] at h1
    exact Finset.mem_map.2 ⟨z - x, mem_zb.2 (E_supp h1).le, by simp⟩
  -- the errors
  have b1 : ∀ v ∈ Q, ∑ y ∈ B, (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) * h y ≤ 44 * U := fun v hv => by
    have Uv := NU v (sub hv) (mem_cu.1 hv).le
    have e : ∑ y ∈ B, (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) * h y = 4 * (∑ y ∈ B, gg l mu J Q v y * h y + ∑ y ∈ B, xx l mu J B Q v y * h y) + 8 * ∑ y ∈ B, gg l mu J B v y * h y := by
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    rw [e, xs]
    have c1 : ∑ y ∈ B, gg l mu J Q v y * h y ≤ U := (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (gg_mono hl sub v y) (h0 y)).trans Uv
    have c2 : ∑ z ∈ B \ Q, ex l mu J Q v z * Ug l mu J B h z ≤ 8 * U := by
      have t := tr (v - x) (fun _ => U) fun _ => U0
      rw [sub_add_cancel] at t
      refine ((sum_le_sum fun z hz => ?_).trans t).trans ?_
      · by_cases k : ex l mu J Q v z = 0
        · rw [k, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (NU z (mem_sdiff.1 hz).1 (near v hv z k)) (ex_nn hl _ _ _)
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (m _ (mem_bl.2 (mem_cu.1 hv))) U0
    have c3 : ∑ y ∈ B, gg l mu J B v y * h y ≤ U := Uv
    linarith
  have b2 : ∀ v ∈ bl r, xx l mu J B Q (v + x) (v + x) ≤ dB l mu J (bl r) (zb r) v := fun v _ => by
    unfold xx
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (gg_le hl B z (v + x)) (ex_nn hl _ _ _)).trans ?_
    refine (tr v (fun z => g0 l mu J (z - (v + x))) fun z => g0_nn hl _).trans (le_of_eq ?_)
    unfold dB
    exact sum_congr rfl fun z _ => by rw [add_sub_add_right_eq_sub]
  have b3 : ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v ≤ T := by
    refine le_trans ?_ D
    conv_lhs => rw [show Q = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
    refine sum_le_sum fun v hv => ?_
    change gg l mu J (cu x r) x (v + x) * xx l mu J B Q (v + x) (v + x) ≤ _
    rw [gg_cu hl]
    exact mul_le_mul_of_nonneg_left (b2 v hv) (gg_nn hl _ _ _)
  have low := sum_le_sum fun y (hy : y ∈ B) => mul_le_mul_of_nonneg_right (sl_low (mu := mu) hl J0 sub xQ hy) (h0 y)
  have er : ∑ y ∈ B, (∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y)) * h y ≤ T * (44 * U) := by
    simp only [sum_mul]
    rw [sum_comm]
    calc _ = ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * ∑ y ∈ B, (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) * h y := sum_congr rfl fun v _ => by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (44 * U) := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (b1 v hv) (mul_nonneg (gg_nn hl _ _ _) (xx_nn hl _ _ _ _))
      _ ≤ T * (44 * U) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right b3 (by positivity)
  have := mul_le_mul_of_nonneg_left er (by positivity : 0 ≤ l / (J : ℝ) ^ 2)
  have e : ∑ y ∈ B, (gg l mu J Q x y + xx l mu J B Q x y - l / (J : ℝ) ^ 2 * ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y)) * h y
      = ∑ y ∈ B, gg l mu J Q x y * h y + ∑ y ∈ B, xx l mu J B Q x y * h y - l / (J : ℝ) ^ 2 * ∑ y ∈ B, (∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y)) * h y := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [e, a1, a2] at low
  unfold Ug at low ⊢
  linarith

open scoped Classical in
/-- The function whose sum against the two-point function of the cube is the exit average. -/
noncomputable def hB (j : ℕ) (F : Z4 → ℝ) (u : Z4) : ℝ := ∑ z ∈ zb j, if z ∈ bl j then 0 else if Spin.nn u z then F z else 0

omit hl in
lemma ex_sum {j : ℕ} {S : Finset Z4} (sub : S ⊆ bl j) (F : Z4 → ℝ) (x : Z4) : ∑ v ∈ S, gg l mu J S x v * hB j F v = ∑ z ∈ zb j, if z ∈ bl j then 0 else ex l mu J S x z * F z := by
  unfold hB
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with h
  · simp
  · unfold ex
    rw [ite_eq_right fun k => h (sub k), sum_mul]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp

/-- **One step for the exit average, from below.** -/
lemma ex_low (J0 : 0 < J) {j : ℕ} {x : Z4} {r : ℕ} (hr : 0 < r) (sub : cu x r ⊆ bl j) (m : ∀ v ∈ bl r, mB l mu J (bl r) (zb r) v ≤ 8) (mj : ∀ v ∈ bl j, mB l mu J (bl j) (zb j) v ≤ 8)
    {T : ℝ} (D : ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T) {F : Z4 → ℝ} (F0 : ∀ v, 0 ≤ F v) {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ v ∈ zb j, F v ≤ K) :
    ∑ w ∈ zb r, E l mu J r w * (if w + x ∈ bl j then ∑ z ∈ zb j, ex l mu J (bl j) (w + x) z * F z else F (w + x)) - l / (J : ℝ) ^ 2 * (T * (44 * (8 * K))) ≤ ∑ z ∈ zb j, ex l mu J (bl j) x z * F z := by
  have h0 : ∀ v, 0 ≤ hB j F v := fun v => sum_nonneg fun z _ => by split_ifs <;> first | exact le_rfl | exact F0 z
  have e : ∀ y, Ug l mu J (bl j) (hB j F) y = ∑ z ∈ zb j, ex l mu J (bl j) y z * F z := fun y => by
    unfold Ug
    rw [ex_sum (Finset.Subset.refl _)]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · unfold ex; rw [ite_eq_left h, zero_mul]
    · rfl
  have low := low_gen hl J0 hr sub m D h0 (U := 8 * K) (by positivity) fun y hy _ => by
    rw [e]
    refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hK z hz) (ex_nn hl _ _ _)).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mj y hy) K0
  rw [ex_sum sub, e] at low
  have k : ∑ w ∈ zb r, E l mu J r w * (if w + x ∈ bl j then ∑ z ∈ zb j, ex l mu J (bl j) (w + x) z * F z else F (w + x))
      ≤ ∑ w ∈ zb r, E l mu J r w * Ug l mu J (bl j) (hB j F) (w + x) + ∑ w ∈ zb r, (if w + x ∈ bl j then 0 else E l mu J r w * F (w + x)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    split_ifs with h
    · rw [e, add_zero]
    · rw [Ug_out hl h]; simp
  have k2 : ∑ w ∈ zb r, (if w + x ∈ bl j then 0 else E l mu J r w * F (w + x)) ≤ ∑ z ∈ zb j, if z ∈ bl j then 0 else ex l mu J (cu x r) x z * F z := by
    have a : ∑ w ∈ zb r, (if w + x ∈ bl j then 0 else E l mu J r w * F (w + x)) = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, if z ∈ bl j then 0 else ex l mu J (cu x r) x z * F z := by
      rw [sum_map]
      refine sum_congr rfl fun w _ => ?_
      change _ = if w + x ∈ bl j then 0 else ex l mu J (cu x r) x (w + x) * F (w + x)
      rw [ex_cu hl]
    rw [a, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (ex_nn hl _ _ _) (F0 z)]
    have h := (mem_filter.1 hz).2
    have hn : z ∉ bl j := fun k => h (ite_eq_left k)
    rw [ite_eq_right hn] at h
    obtain ⟨-, u, hu, n⟩ := ex_near (left_ne_zero_of_mul h)
    exact nbr_zb hl u (sub hu) z n
  linarith

/-- **From radii up to half the size to the full size, from above.** -/
lemma ratio_step_up {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64) (Pj : 1 ≤ ph l mu J j)
    {T : ℝ} (T0 : 0 < T) (D : ∀ r, 0 < r → 2 * r ≤ j + 1 → ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T) {η : ℝ}
    (hη : l / (J : ℝ) ^ 2 * (T * 1408) ≤ η) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1)
    (H : ∀ r, 0 < r → 2 * r ≤ j + 1 → NN l mu J r ≤ ρ * mo l mu J r) : NN l mu J j ≤ (ρ + 128 * η) * mo l mu J j := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have Jp : (0 : ℝ) < J := by exact_mod_cast J0
  have η0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  set F : Z4 → ℝ := fun z => ∑ i, (z i : ℝ) ^ 2 with hF
  have F0 : ∀ z, 0 ≤ F z := fun z => sum_nonneg fun _ _ => sq_nonneg _
  have F4 : ∀ z ∈ zb j, F z ≤ 4 * (j : ℝ) ^ 2 := fun z hz => (sq_nrm z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mem_zb.1 hz) 2) (by norm_num))
  set M : Z4 → ℝ := fun x => if x ∈ bl j then ∑ z ∈ zb j, ex l mu J (bl j) x z * F z else F x with hM
  set u : Z4 → ℝ := fun x => Nx l mu J (bl j) x - ρ * (M x - F x) with hu
  have mj := mB_le (mu := mu) hl J0 hj P
  have key := maxp (l := l) (mu := mu) (J := J) hl (V := bl j) (u := u) (w := fun x => 16 * η * (j : ℝ) ^ 2 * qs j x) (a := fun _ => η * (j : ℝ) ^ 2) (R := rad j)
    (fun x hx => by have := (qs_bd hj x).2 hx; positivity) (fun _ _ => by positivity)
    (fun x _ z _ h => by simp only [hu, hM, qs, ite_eq_right h, Nx_out hl h]; constructor <;> simp <;> positivity) (fun x hx => ?_) fun x hx => ?_
  · have z0 : (0 : Z4) ∈ bl j := mem_bl.2 (by rw [nrm_zero]; exact hj)
    have k := key 0 z0
    have e1 : F 0 = 0 := by simp [hF]
    have e2 : M 0 = mo l mu J j := by simp only [hM, ite_eq_left z0]; rfl
    have q8 := mul_le_mul_of_nonneg_left (qs_bd hj 0).1 (by positivity : 0 ≤ 16 * η * (j : ℝ) ^ 2)
    simp only [hu, e1, e2, sub_zero] at k
    change NN l mu J j - ρ * mo l mu J j ≤ _ at k
    have m := (le_mul_of_one_le_right (sq_nonneg (j : ℝ)) Pj).trans (mo_ge (l := l) (mu := mu) (J := J) hl j)
    have := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 128 * η)
    linarith
  · obtain ⟨r0, r1, s⟩ := rad_sub hx
    set r := rad j x
    have st := ex_low (mu := mu) hl J0 r0 s (mB_le hl J0 r0 fun r' h0 h1 => P r' h0 (by omega)) mj (D r r0 r1) F0 (K := 4 * (j : ℝ) ^ 2) (by positivity) F4
    have up := sum_step (mu := mu) hl J0 (V := bl j) hx r0 (F := fun _ => 1) fun _ _ => zero_le_one
    simp only [mul_one] at up
    have a1 : ∑ v ∈ bl j, gg l mu J (cu x r) x v = NN l mu J r := by
      rw [← sum_subset s fun y _ hy => gg_out (Or.inr hy)]
      unfold NN
      conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
      exact sum_congr rfl fun w _ => gg_cu hl x r w
    rw [a1] at up
    have h := H r r0 r1
    have qd := quad (l := l) (mu := mu) (J := J) hl x r
    have p1 := (P r r0 r1).1
    have ux : u x = Nx l mu J (bl j) x - ρ * (∑ z ∈ zb j, ex l mu J (bl j) x z * F z - F x) := by simp only [hu, hM, ite_eq_left hx]
    have su : ∑ z ∈ zb r, E l mu J r z * u (z + x) = ∑ z ∈ zb r, E l mu J r z * Nx l mu J (bl j) (z + x) - ρ * (∑ z ∈ zb r, E l mu J r z * M (z + x) - ∑ z ∈ zb r, E l mu J r z * F (z + x)) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by simp only [hu]; ring
    rw [ux, su]
    change ∑ z ∈ zb r, E l mu J r z * F (z + x) = mo l mu J r + ph l mu J r * F x at qd
    change ∑ z ∈ zb r, E l mu J r z * M (z + x) - _ ≤ _ at st
    change Nx l mu J (bl j) x ≤ NN l mu J r + ∑ z ∈ zb r, E l mu J r z * Nx l mu J (bl j) (z + x) at up
    rw [qd]
    have k1 := mul_le_mul_of_nonneg_left st ρ0
    have k2 : 0 ≤ ρ * ((ph l mu J r - 1) * F x) := mul_nonneg ρ0 (mul_nonneg (by linarith) (F0 x))
    have k3 : l / (J : ℝ) ^ 2 * (T * (44 * (8 * (4 * (j : ℝ) ^ 2)))) ≤ η * (j : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hη (sq_nonneg (j : ℝ)); linarith
    have k4 : ρ * (l / (J : ℝ) ^ 2 * (T * (44 * (8 * (4 * (j : ℝ) ^ 2))))) ≤ l / (J : ℝ) ^ 2 * (T * (44 * (8 * (4 * (j : ℝ) ^ 2)))) := mul_le_of_le_one_left (by positivity) ρ1
    linarith
  · obtain ⟨r0, r1, -⟩ := rad_sub hx
    have := qs_super (mu := mu) (J := J) hl hj hx (P _ r0 r1)
    have e : ∑ z ∈ zb (rad j x), E l mu J (rad j x) z * (16 * η * (j : ℝ) ^ 2 * qs j (z + x)) = 16 * η * (j : ℝ) ^ 2 * ∑ z ∈ zb (rad j x), E l mu J (rad j x) z * qs j (z + x) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => mul_left_comm _ _ _
    rw [e]
    have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * η * (j : ℝ) ^ 2)
    have : 0 < η * (j : ℝ) ^ 2 := by positivity
    linarith

open scoped Classical in
omit hl in
/-- The first cube, exactly. -/
lemma ratio_first : mo l mu J 1 = 8 * NN l mu J 1 := by
  have b1 : bl 1 = {(0 : Z4)} := by
    ext v; rw [mem_bl, mem_singleton]
    exact ⟨fun h => by by_contra n; have := nrm_pos n; omega, fun h => by rw [h, nrm_zero]; exact one_pos⟩
  have e : NN l mu J 1 = gg l mu J (bl 1) 0 0 := by unfold NN; nth_rw 1 [b1]; rw [sum_singleton]
  have E1 : ∀ z, E l mu J 1 z = if Spin.nn 0 z then gg l mu J (bl 1) 0 0 else 0 := fun z => by
    unfold E ex
    by_cases h : z ∈ bl 1
    · rw [ite_eq_left h]
      have : z = 0 := by rw [b1] at h; exact mem_singleton.1 h
      subst this
      rw [ite_eq_right (by rintro ⟨j, h, -⟩; simp at h)]
    · rw [ite_eq_right h]; nth_rw 1 [b1]; rw [sum_singleton]
  have key : (∑ z ∈ zb 1, if (∃ j : Fin 4, ((0 : Z4) j - z j = 1 ∨ z j - (0 : Z4) j = 1) ∧ ∀ l, l ≠ j → (0 : Z4) l = z l) then ∑ i, z i ^ 2 else 0) = 8 := by decide +kernel
  have key' : (∑ z ∈ zb 1, if Spin.nn 0 z then ∑ i, (z i : ℝ) ^ 2 else 0) = 8 := by
    have := congrArg (Int.cast : ℤ → ℝ) key
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : Spin.nn 0 z
    · rw [ite_eq_left h, ite_eq_left (show ∃ j : Fin 4, _ from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬∃ j : Fin 4, _ from h)]
  rw [e, ← key', sum_mul]
  unfold mo
  exact sum_congr rfl fun z _ => by rw [E1]; split_ifs <;> ring

/-- **`NN j` is `mo j/8` up to a small error**, at the critical coupling. -/
theorem ratio_two {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {L : ℕ} (small : 2 ^ 50 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + L)) ^ 2 ≤ 1) :
    ∀ j : ℕ, 0 < j → j ≤ L → |NN l mu J j - mo l mu J j / 8| ≤ 2 ^ 39 * (C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + L)) ^ 2) * mo l mu J j := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  set X := 1 + Real.log (1 + L) with hX
  have X1 : 1 ≤ X := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg L)))
  have Y0 : 0 ≤ C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2 := by positivity
  have P := ph_bound hl I hJ (L := L) (by linarith)
  have lr : ∀ r : ℕ, r ≤ L → 1 + Real.log (1 + r) ≤ X := fun r h => by
    have : Real.log (1 + r) ≤ Real.log (1 + L) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ L by exact_mod_cast h])
    linarith
  have pX : ∀ r, 0 < r → r ≤ L → ph l mu J r - 1 ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X := fun r h0 h1 => by
    have := mul_le_mul_of_nonneg_left (lr r h1) (by positivity : 0 ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2)); linarith [(P r h0 h1).2]
  have XX2 : C ^ 4 * (l / (J : ℝ) ^ 2) * X ≤ C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  set T := 2 ^ 19 * C ^ 2 * X with hT
  have T0 : 0 < T := by positivity
  set η := 2 ^ 30 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X) with hη
  have η0 : 0 ≤ η := by positivity
  have P64 : ∀ r, 0 < r → r ≤ L → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64 := fun r h0 h1 => ⟨(P r h0 h1).1, by linarith [pX r h0 h1]⟩
  have m0 : ∀ j, 0 ≤ mo l mu J j := fun j => sum_nonneg fun z _ => mul_nonneg (E_nn hl j z) (sum_nonneg fun _ _ => sq_nonneg _)
  have dT : ∀ r, 0 < r → r ≤ L → ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T := fun r a rL => by
    refine (dB_sum hl I J0 a fun r' a' b' => ?_).trans (mul_le_mul_of_nonneg_left (lr r rL) (by positivity))
    have r'L : r' ≤ L := by omega
    obtain ⟨p1, p2⟩ := P64 r' a' r'L
    refine ⟨p1, p2, ?_⟩
    have lj : 1 + Real.log (2 * r) ≤ 2 * X := by
      have jp : (0 : ℝ) < r := by exact_mod_cast a
      have : Real.log r ≤ Real.log (1 + L) := Real.log_le_log jp (by linarith [show (r : ℝ) ≤ L by exact_mod_cast rL])
      have t : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      rw [Real.log_mul two_ne_zero jp.ne']
      linarith
    calc _ ≤ (ph l mu J r' - 1) * (2 * X) := mul_le_mul_of_nonneg_left lj (by linarith)
      _ ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X * (2 * X) := mul_le_mul_of_nonneg_right (pX r' a' r'L) (by linarith)
      _ = 2 ^ 26 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2) := by ring
      _ ≤ _ := by linarith
  have c34 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
  have c24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
  have ind : ∀ k j : ℕ, 0 < j → j ≤ L → j ≤ 2 ^ k → (1 / 8 - 128 * η * k) * mo l mu J j ≤ NN l mu J j ∧ (128 * η * k ≤ 1 / 2 → NN l mu J j ≤ (1 / 8 + 128 * η * k) * mo l mu J j) := by
    intro k
    induction k with
    | zero =>
      intro j h0 _ h2
      have : j = 1 := by rw [pow_zero] at h2; omega
      subst this
      have := ratio_first (l := l) (mu := mu) (J := J)
      simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
      constructor <;> [skip; intro _] <;> linarith
    | succ k ih =>
      intro j h0 h1 h2
      have small' : ∀ r, 0 < r → 2 * r ≤ j + 1 → r ≤ L := fun r a b => by omega
      have two : ∀ r, 0 < r → 2 * r ≤ j + 1 → r ≤ 2 ^ k := fun r a b => by rw [pow_succ] at h2; omega
      constructor
      · by_cases neg : 1 / 8 - 128 * η * k < 0
        · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (m0 j)) (sum_nonneg fun _ _ => gg_nn hl _ _ _)
          push_cast; linarith
        have := ratio_step hl I J0 h0 (fun r a b => P64 r a (small' r a b)) (P j h0 h1).1 T0 (fun r a b => dT r a (small' r a b)) (η := η) (fun r a b => ?_) (ρ := 1 / 8 - 128 * η * k) (not_lt.1 neg) (by linarith [show 0 ≤ 128 * η * k by positivity])
          fun r a b => (ih r a (small' r a b) (two r a b)).1
        · refine le_trans (le_of_eq ?_) this
          push_cast; ring
        · have p := pX r a (small' r a b)
          have q : l / (J : ℝ) ^ 2 * (T * (176 * C)) ≤ 2 ^ 27 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X) := by
            calc _ = 2 ^ 19 * 176 * (C ^ 3 * (l / (J : ℝ) ^ 2 * X)) := by rw [hT]; ring
              _ ≤ 2 ^ 19 * 176 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr
              _ ≤ 2 ^ 19 * 256 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr; norm_num
              _ = _ := by ring
          rw [hη]; linarith
      · intro hk
        push_cast at hk
        have hk' : 128 * η * k ≤ 1 / 2 := by linarith
        have := ratio_step_up hl I J0 h0 (fun r a b => P64 r a (small' r a b)) (P j h0 h1).1 T0 (fun r a b => dT r a (small' r a b)) (η := η) ?_ (ρ := 1 / 8 + 128 * η * k) (by positivity) (by linarith)
          fun r a b => (ih r a (small' r a b) (two r a b)).2 hk'
        · refine this.trans (le_of_eq ?_)
          push_cast; ring
        · calc _ = 2 ^ 19 * 1408 * (C ^ 2 * (l / (J : ℝ) ^ 2 * X)) := by rw [hT]; ring
            _ ≤ 2 ^ 19 * 2048 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr; norm_num
            _ = _ := by rw [hη]; ring
  intro j j0 jL
  have K := ind (Nat.clog 2 j) j j0 jL (Nat.le_pow_clog one_lt_two j)
  have k2 : (Nat.clog 2 j : ℝ) ≤ 4 * X := by
    by_cases h1 : j = 1
    · subst h1; simp; linarith
    have a : 2 ^ (Nat.clog 2 j - 1) < j := Nat.pow_pred_clog_lt_self 2 (show 1 < j by omega)
    have b : ((2 : ℝ) ^ (Nat.clog 2 j - 1)) ≤ 1 + L := by
      have : (2 : ℝ) ^ (Nat.clog 2 j - 1) < j := by exact_mod_cast a
      linarith [show (j : ℝ) ≤ L by exact_mod_cast jL]
    have c := Real.log_le_log (by positivity) b
    rw [Real.log_pow] at c
    have d : (Nat.clog 2 j : ℝ) ≤ ((Nat.clog 2 j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : Nat.clog 2 j ≤ Nat.clog 2 j - 1 + 1)
    have t := Real.log_two_gt_d9
    have n0 : (0 : ℝ) ≤ ((Nat.clog 2 j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have r : 128 * η * Nat.clog 2 j ≤ 2 ^ 39 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2) := by
    refine (mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 128 * η)).trans (le_of_eq ?_)
    rw [hη]; ring
  have r' := mul_le_mul_of_nonneg_right r (m0 j)
  have K2 := K.2 (r.trans (by linarith))
  have K1 := K.1
  rw [abs_le]
  constructor <;> linarith

end

end DSTriviality.Exit
