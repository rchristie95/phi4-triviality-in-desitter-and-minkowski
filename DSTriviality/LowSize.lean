module

public import DSTriviality.PhiInd

/-!
# A lower bound for the sum of the two-point function over a cube

`NN_low`: at small coupling the sum of the two-point function of a cube of radius `j`, from its centre, is at least `2⁻¹⁰ j²`.
The sum and the second moment `mo j` of the exit kernel satisfy the same one-step relation up to errors, by the two halves of the Simon-Lieb inequality.  So their ratio changes by a small amount when the radius doubles.
This is Lemma 4 of the note on the decay near the boundary, with an induction over the doublings of the radius.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- The sum over the cube, from the centre. -/
noncomputable def NN (l mu : ℝ) (J : ℝ≥0) (j : ℕ) : ℝ := ∑ v ∈ bl j, gg l mu J (bl j) 0 v

/-- The sum over a set, from any point. -/
noncomputable def Nx (l mu : ℝ) (J : ℝ≥0) (B : Finset Z4) (x : Z4) : ℝ := ∑ v ∈ B, gg l mu J B x v

section
variable (hl : 0 < l)
include hl

lemma Nx_out {B : Finset Z4} {x : Z4} (h : x ∉ B) : Nx l mu J B x = 0 := sum_eq_zero fun v _ => gg_out (Or.inl h)

lemma Nx_nn (B : Finset Z4) (x : Z4) : 0 ≤ Nx l mu J B x := sum_nonneg fun _ _ => gg_nn hl _ _ _

lemma Nx_up {C : ℝ} (I : IR l mu J C) {j : ℕ} (hj : 0 < j) (x : Z4) : Nx l mu J (bl j) x ≤ 4 * C * (j : ℝ) ^ 2 := by
  have C1 := I.one
  by_cases hx : x ∈ bl j
  swap
  · rw [Nx_out hl hx]; positivity
  have h2 := I.sum (2 * j) (by omega)
  push_cast at h2
  refine le_trans ?_ (h2.trans (le_of_eq (by ring)))
  refine (sum_le_sum fun v _ => (gg_le hl (bl j) x v)).trans ?_
  have e : ∀ v, g0 l mu J (x - v) = g0 l mu J (v - x) := fun v => by rw [← g0_neg hl, neg_sub]
  simp only [e]
  refine le_trans (le_of_eq (sum_map (bl j) (Equiv.subRight x).toEmbedding (g0 l mu J)).symm) ?_
  refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => g0_nn hl w
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
  have := nrm_sub_le v x
  have := mem_bl.1 hv; have := mem_bl.1 hx
  exact mem_zb.2 (by change nrm (v - x) ≤ _; omega)

/-- The error terms of the lower Simon-Lieb inequality, summed. -/
lemma low_step {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) {x : Z4} (hx : x ∈ bl j) {r : ℕ} (hr : 0 < r) (sub : cu x r ⊆ bl j) (m : ∀ v ∈ bl r, mB l mu J (bl r) (zb r) v ≤ 8)
    {T : ℝ} (D : ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T) :
    NN l mu J r + ∑ w ∈ zb r, E l mu J r w * Nx l mu J (bl j) (w + x) - l / (J : ℝ) ^ 2 * (T * (176 * C * (j : ℝ) ^ 2)) ≤ Nx l mu J (bl j) x := by
  have C1 := I.one
  set B := bl j
  set Q := cu x r with hQ
  have xQ : x ∈ Q := mem_cu.2 (by rw [sub_self, nrm_zero]; exact hr)
  set U := 4 * C * (j : ℝ) ^ 2 with hU
  have U0 : 0 ≤ U := by positivity
  have NU : ∀ y, Nx l mu J B y ≤ U := fun y => Nx_up hl I hj y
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
  have xs : ∀ v, ∑ y ∈ B, xx l mu J B Q v y = ∑ z ∈ B \ Q, ex l mu J Q v z * Nx l mu J B z := fun v => by
    unfold xx Nx; rw [sum_comm]; exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
  -- the main terms
  have a1 : ∑ y ∈ B, gg l mu J Q x y = NN l mu J r := by
    rw [← sum_subset sub fun y _ hy => gg_out (Or.inr hy)]
    unfold NN
    conv_lhs => rw [show Q = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
    exact sum_congr rfl fun w _ => gg_cu hl x r w
  have a2 : ∑ y ∈ B, xx l mu J B Q x y = ∑ w ∈ zb r, E l mu J r w * Nx l mu J B (w + x) := by
    rw [xs]
    have e : ∑ w ∈ zb r, E l mu J r w * Nx l mu J B (w + x) = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex l mu J Q x z * Nx l mu J B z := by
      rw [sum_map]
      refine sum_congr rfl fun z _ => ?_
      change _ = ex l mu J (cu x r) x (z + x) * Nx l mu J B (z + x)
      rw [ex_cu hl]
    rw [e, ← sum_filter_ne_zero, ← sum_filter_ne_zero (s := map _ _)]
    refine sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    simp only [mem_filter]
    refine and_congr_left fun h => ?_
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have zB : z ∈ B := by by_contra c; exact h2 (Nx_out hl c)
    have zQ : z ∉ Q := (ex_near h1).1
    refine iff_of_true (mem_sdiff.2 ⟨zB, zQ⟩) ?_
    rw [← sub_add_cancel z x, ex_cu hl] at h1
    exact Finset.mem_map.2 ⟨z - x, mem_zb.2 (E_supp h1).le, by simp⟩
  -- the errors
  have b1 : ∀ v ∈ Q, ∑ y ∈ B, (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) ≤ 44 * U := fun v hv => by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, xs]
    have c1 : ∑ y ∈ B, gg l mu J Q v y ≤ U := (sum_le_sum fun y _ => gg_mono hl sub v y).trans (NU v)
    have c2 : ∑ z ∈ B \ Q, ex l mu J Q v z * Nx l mu J B z ≤ 8 * U := by
      have t := tr (v - x) (fun _ => U) fun _ => U0
      rw [sub_add_cancel] at t
      refine ((sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (NU z) (ex_nn hl _ _ _)).trans t).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (m _ (mem_bl.2 (mem_cu.1 hv))) U0
    have c3 : ∑ y ∈ B, gg l mu J B v y ≤ U := NU v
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
  have low := sum_le_sum fun y (hy : y ∈ B) => sl_low (mu := mu) hl J0 sub xQ hy
  rw [sum_sub_distrib, sum_add_distrib, a1, a2, ← mul_sum] at low
  have er : ∑ y ∈ B, ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) ≤ T * (176 * C * (j : ℝ) ^ 2) := by
    rw [sum_comm]
    calc _ = ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * ∑ y ∈ B, (4 * (gg l mu J Q v y + xx l mu J B Q v y) + 8 * gg l mu J B v y) := sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ ≤ ∑ v ∈ Q, gg l mu J Q x v * xx l mu J B Q v v * (44 * U) := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (b1 v hv) (mul_nonneg (gg_nn hl _ _ _) (xx_nn hl _ _ _ _))
      _ ≤ T * (44 * U) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right b3 (by positivity)
      _ = _ := by rw [hU]; ring
  have := mul_le_mul_of_nonneg_left er (by positivity : 0 ≤ l / (J : ℝ) ^ 2)
  unfold Nx at low ⊢
  linarith

/-- **From radii up to half the size to the full size.** -/
lemma ratio_step {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64) (Pj : 1 ≤ ph l mu J j)
    {T : ℝ} (T0 : 0 < T) (D : ∀ r, 0 < r → 2 * r ≤ j + 1 → ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ T) {η : ℝ}
    (hη : ∀ r, 0 < r → 2 * r ≤ j + 1 → l / (J : ℝ) ^ 2 * (T * (176 * C)) + 4 * (ph l mu J r - 1) ≤ η) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1)
    (H : ∀ r, 0 < r → 2 * r ≤ j + 1 → ρ * mo l mu J r ≤ NN l mu J r) : (ρ - 128 * η) * mo l mu J j ≤ NN l mu J j := by
  have C1 := I.one
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have Jp : (0 : ℝ) < J := by exact_mod_cast J0
  have η0 : 0 < η := by
    have a := hη 1 one_pos (by omega)
    have b := (P 1 one_pos (by omega)).1
    have : 0 < l / (J : ℝ) ^ 2 * (T * (176 * C)) := by positivity
    linarith
  set F : Z4 → ℝ := fun z => ∑ i, (z i : ℝ) ^ 2 with hF
  have F0 : ∀ z, 0 ≤ F z := fun z => sum_nonneg fun _ _ => sq_nonneg _
  set M : Z4 → ℝ := fun x => if x ∈ bl j then ∑ z ∈ zb j, ex l mu J (bl j) x z * F z else F x with hM
  set u : Z4 → ℝ := fun x => ρ * (M x - F x) - Nx l mu J (bl j) x with hu
  have key := maxp (l := l) (mu := mu) (J := J) hl (V := bl j) (u := u) (w := fun x => 16 * η * (j : ℝ) ^ 2 * qs j x) (a := fun _ => η * (j : ℝ) ^ 2) (R := rad j)
    (fun x hx => by have := (qs_bd hj x).2 hx; positivity) (fun _ _ => by positivity)
    (fun x _ z _ h => by simp only [hu, hM, qs, ite_eq_right h, Nx_out hl h]; constructor <;> simp <;> positivity) (fun x hx => ?_) fun x hx => ?_
  · have z0 : (0 : Z4) ∈ bl j := mem_bl.2 (by rw [nrm_zero]; exact hj)
    have k := key 0 z0
    have e1 : F 0 = 0 := by simp [hF]
    have e2 : M 0 = mo l mu J j := by simp only [hM, ite_eq_left z0]; rfl
    have q8 := mul_le_mul_of_nonneg_left (qs_bd hj 0).1 (by positivity : 0 ≤ 16 * η * (j : ℝ) ^ 2)
    simp only [hu, e1, e2, sub_zero] at k
    change ρ * mo l mu J j - NN l mu J j ≤ _ at k
    have m := (le_mul_of_one_le_right (sq_nonneg (j : ℝ)) Pj).trans (mo_ge (l := l) (mu := mu) (J := J) hl j)
    have := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 128 * η)
    linarith
  · obtain ⟨r0, r1, s⟩ := rad_sub hx
    set r := rad j x
    have st := ex_step (mu := mu) hl J0 (W := zb j) r0 s F0
    have lo := low_step hl I J0 hj hx r0 s (mB_le hl J0 r0 fun r' h0 h1 => P r' h0 (by omega)) (D r r0 r1)
    have h := H r r0 r1
    have e := hη r r0 r1
    have qd := quad (l := l) (mu := mu) (J := J) hl x r
    have p1 := (P r r0 r1).1
    have Fx : F x ≤ 4 * (j : ℝ) ^ 2 := (sq_nrm x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_bl.1 hx).le) 2) (by norm_num))
    have ux : u x = ρ * (∑ z ∈ zb j, ex l mu J (bl j) x z * F z - F x) - Nx l mu J (bl j) x := by simp only [hu, hM, ite_eq_left hx]
    have su : ∑ z ∈ zb r, E l mu J r z * u (z + x) = ρ * (∑ z ∈ zb r, E l mu J r z * M (z + x) - ∑ z ∈ zb r, E l mu J r z * F (z + x)) - ∑ z ∈ zb r, E l mu J r z * Nx l mu J (bl j) (z + x) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by simp only [hu]; ring
    rw [ux, su]
    change ∑ z ∈ zb r, E l mu J r z * F (z + x) = mo l mu J r + ph l mu J r * F x at qd
    change _ ≤ ∑ z ∈ zb r, E l mu J r z * M (z + x) at st
    rw [qd]
    have k1 := mul_le_mul_of_nonneg_left st ρ0
    have k2 : ρ * ((ph l mu J r - 1) * F x) ≤ 1 * ((ph l mu J r - 1) * (4 * (j : ℝ) ^ 2)) :=
      mul_le_mul ρ1 (mul_le_mul_of_nonneg_left Fx (by linarith)) (mul_nonneg (by linarith) (F0 x)) zero_le_one
    have k3 := mul_le_mul_of_nonneg_right e (sq_nonneg (j : ℝ))
    linarith
  · obtain ⟨r0, r1, -⟩ := rad_sub hx
    have := qs_super (mu := mu) (J := J) hl hj hx (P _ r0 r1)
    have e : ∑ z ∈ zb (rad j x), E l mu J (rad j x) z * (16 * η * (j : ℝ) ^ 2 * qs j (z + x)) = 16 * η * (j : ℝ) ^ 2 * ∑ z ∈ zb (rad j x), E l mu J (rad j x) z * qs j (z + x) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => mul_left_comm _ _ _
    rw [e]
    have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * η * (j : ℝ) ^ 2)
    have : 0 < η * (j : ℝ) ^ 2 := by positivity
    linarith

/-- The first cube. -/
lemma ratio_one : 1 / 512 * mo l mu J 1 ≤ NN l mu J 1 := by
  have b1 : bl 1 = {(0 : Z4)} := by
    ext v; rw [mem_bl, mem_singleton]
    exact ⟨fun h => by by_contra n; have := nrm_pos n; omega, fun h => by rw [h, nrm_zero]; exact one_pos⟩
  have g := gg_nn (mu := mu) (J := J) hl (bl 1) 0 0
  have e : NN l mu J 1 = gg l mu J (bl 1) 0 0 := by unfold NN; nth_rw 1 [b1]; rw [sum_singleton]
  have E1 : ∀ z, E l mu J 1 z ≤ gg l mu J (bl 1) 0 0 := fun z => by
    unfold E ex; split_ifs
    · exact g
    · nth_rw 1 [b1]; rw [sum_singleton]; split_ifs
      · exact le_rfl
      · exact g
  have m : mo l mu J 1 ≤ 81 * (gg l mu J (bl 1) 0 0 * 4) := by
    unfold mo
    refine (sum_le_card_nsmul _ _ (gg l mu J (bl 1) 0 0 * 4) fun z hz => ?_).trans (le_of_eq ?_)
    · refine mul_le_mul (E1 z) ((sq_nrm z).trans ?_) (sum_nonneg fun _ _ => sq_nonneg _) g
      have : (nrm z : ℝ) ≤ 1 := by exact_mod_cast mem_zb.1 hz
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      linarith
    · rw [zb_card, nsmul_eq_mul]; push_cast; ring
  rw [e]; linarith

/-- **The sum over a cube is at least a multiple of the square of the radius.** -/
theorem NN_low {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {L : ℕ} (small : 2 ^ 50 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + L)) ^ 2 ≤ 1) :
    ∀ j : ℕ, 0 < j → j ≤ L → 1 / 1024 * (j : ℝ) ^ 2 ≤ NN l mu J j := by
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
  set η := 2 ^ 28 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X) with hη
  have η0 : 0 ≤ η := by positivity
  have P64 : ∀ r, 0 < r → r ≤ L → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64 := fun r h0 h1 => ⟨(P r h0 h1).1, by linarith [pX r h0 h1]⟩
  have ind : ∀ k j : ℕ, 0 < j → j ≤ L → j ≤ 2 ^ k → (1 / 512 - 128 * η * k) * mo l mu J j ≤ NN l mu J j := by
    intro k
    induction k with
    | zero =>
      intro j h0 _ h2
      have : j = 1 := by rw [pow_zero] at h2; omega
      subst this
      simpa using ratio_one (mu := mu) (J := J) hl
    | succ k ih =>
      intro j h0 h1 h2
      have m0 : ∀ j, 0 ≤ mo l mu J j := fun j => sum_nonneg fun z _ => mul_nonneg (E_nn hl j z) (sum_nonneg fun _ _ => sq_nonneg _)
      by_cases neg : 1 / 512 - 128 * η * k < 0
      · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (m0 j)) (sum_nonneg fun _ _ => gg_nn hl _ _ _)
        push_cast; linarith
      have small' : ∀ r, 0 < r → 2 * r ≤ j + 1 → r ≤ L := fun r a b => by omega
      have := ratio_step hl I J0 h0 (fun r a b => P64 r a (small' r a b)) (P j h0 h1).1 T0 (fun r a b => ?_) (η := η) (fun r a b => ?_) (ρ := 1 / 512 - 128 * η * k) (not_lt.1 neg) (by linarith [show 0 ≤ 128 * η * k by positivity])
        fun r a b => ih r a (small' r a b) (by rw [pow_succ] at h2; omega)
      · refine le_trans (le_of_eq ?_) this
        push_cast; ring
      · refine (dB_sum hl I J0 a fun r' a' b' => ?_).trans (mul_le_mul_of_nonneg_left (lr r (small' r a b)) (by positivity))
        have rL := small' r a b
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
      · have p := pX r a (small' r a b)
        have q : l / (J : ℝ) ^ 2 * (T * (176 * C)) ≤ 2 ^ 27 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X) := by
          have c34 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
          calc _ = 2 ^ 19 * 176 * (C ^ 3 * (l / (J : ℝ) ^ 2 * X)) := by rw [hT]; ring
            _ ≤ 2 ^ 19 * 176 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr
            _ ≤ 2 ^ 19 * 256 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr; norm_num
            _ = _ := by ring
        rw [hη]; linarith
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
  have r : 1 / 1024 ≤ 1 / 512 - 128 * η * Nat.clog 2 j := by
    have : 128 * η * Nat.clog 2 j ≤ 128 * η * (4 * X) := mul_le_mul_of_nonneg_left k2 (by positivity)
    have e : 128 * η * (4 * X) = 2 ^ 37 * (C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2) := by rw [hη]; ring
    linarith
  have m := (le_mul_of_one_le_right (sq_nonneg (j : ℝ)) (P j j0 jL).1).trans (mo_ge (l := l) (mu := mu) (J := J) hl j)
  calc _ ≤ 1 / 1024 * mo l mu J j := mul_le_mul_of_nonneg_left m (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right r ((sq_nonneg _).trans m)
    _ ≤ _ := K

end

end DSTriviality.Exit
