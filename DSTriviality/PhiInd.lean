module

public import DSTriviality.PhiBound

/-!
# The induction for the mass of the exit kernel

`ph_bound`: the first half of Theorem 2 of the note on the decay near the boundary, for a coupling with `(l/J²) log²` small.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

section
variable (hl : 0 < l)
include hl

lemma nbr_zb {r : ℕ} : ∀ x ∈ bl r, ∀ y, Spin.nn x y → y ∈ zb r := fun x hx y n =>
  mem_zb.2 (by have := (nn_nrm ((nn_iff _ _).1 n)).1; have := mem_bl.1 hx; omega)

/-- `d(v)` at distance `ρ` from the outside of the cube. -/
lemma dB_le {C : ℝ} (I : IR l mu J C) {j : ℕ} {v : Z4} (hv : v ∈ bl j) {M : ℝ} (hM : mB l mu J (bl j) (zb j) v ≤ M) :
    dB l mu J (bl j) (zb j) v ≤ M * (C * (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹) := by
  have C1 := I.one
  have hv' := mem_bl.1 hv
  have p : (0 : ℝ) < (j - nrm v : ℕ) := by exact_mod_cast (by omega : 0 < j - nrm v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  unfold dB mB
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  by_cases e : ex l mu J (bl j) v z = 0
  · rw [e]; simp
  refine mul_le_mul_of_nonneg_left ?_ (ex_nn hl _ _ _)
  have hz' : j ≤ nrm z := by have := mt mem_bl.2 (ex_near e).1; omega
  have n : j - nrm v ≤ nrm (z - v) := by have := le_nrm_sub z v; omega
  have ne : z - v ≠ 0 := fun h => by rw [h, nrm_zero] at n; omega
  refine (I.far _ ne).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ p.le (by exact_mod_cast n) 2)) (by linarith)

omit hl in
/-- The distance to the outside is the height over one of the faces. -/
lemma dist_face {j : ℕ} {v : Z4} (hv : v ∈ bl j) : (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹ ≤ ∑ i : Fin 4, (((ht i 1 j v : ℤ) : ℝ) ^ 2)⁻¹ + ∑ i : Fin 4, (((ht i (-1) j v : ℤ) : ℝ) ^ 2)⁻¹ := by
  have hv' := mem_bl.1 hv
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (v i).natAbs
  change nrm v = _ at hi
  have p1 : ∀ σ, 0 ≤ ∑ i : Fin 4, (((ht i σ j v : ℤ) : ℝ) ^ 2)⁻¹ := fun σ => sum_nonneg fun _ _ => by positivity
  have s1 : ∀ σ, (((ht i σ j v : ℤ) : ℝ) ^ 2)⁻¹ ≤ ∑ i : Fin 4, (((ht i σ j v : ℤ) : ℝ) ^ 2)⁻¹ := fun σ => single_le_sum (f := fun i => (((ht i σ j v : ℤ) : ℝ) ^ 2)⁻¹) (fun _ _ => by positivity) (mem_univ i)
  rcases Int.natAbs_eq (v i) with q | q
  · have e : ht i (-1) j v = ((j - nrm v : ℕ) : ℤ) := by unfold ht; omega
    have := s1 (-1); rw [e, Int.cast_natCast] at this
    linarith [p1 1]
  · have e : ht i 1 j v = ((j - nrm v : ℕ) : ℤ) := by unfold ht; omega
    have := s1 1; rw [e, Int.cast_natCast] at this
    linarith [p1 (-1)]

/-- The sum of `d` against the two-point function of the cube. -/
lemma dB_sum {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64 ∧ (ph l mu J r - 1) * (1 + Real.log (2 * j)) ≤ 1 / 1024) :
    ∑ v ∈ bl j, gg l mu J (bl j) 0 v * dB l mu J (bl j) (zb j) v ≤ 2 ^ 19 * C ^ 2 * (1 + Real.log (1 + j)) := by
  have C1 := I.one
  have z0 : (0 : Z4) ∈ bl j := mem_bl.2 (by rw [nrm_zero]; omega)
  have m := mB_le (mu := mu) hl J0 hj fun r h0 h1 => ⟨(P r h0 h1).1, (P r h0 h1).2.1⟩
  have logs : ∀ i σ, (σ = 1 ∨ σ = -1) → ∑ v ∈ bl j, gg l mu J (bl j) 0 v * (((ht i σ j v : ℤ) : ℝ) ^ 2)⁻¹ ≤ 8192 * C * (1 + Real.log (1 + j)) := fun i σ hσ => by
    have b : ∀ y ∈ bl j, 1 ≤ ht i σ j y ∧ ht i σ j y ≤ ((2 * j - 1 : ℕ) : ℤ) := fun y hy => by
      have h1 := (le_nrm y i).trans_lt (mem_bl.1 hy)
      unfold ht; rcases hσ with rfl | rfl <;> omega
    have k := log_sum (mu := mu) hl I J0 (V := bl j) (i := i) (σ := σ) (c := j) hσ (H := 2 * j - 1) (fun y hy => (b y hy).1) (fun y hy => (b y hy).2) (fun r r0 r1 => ⟨(P r r0 (by omega)).1, by
      have := (P r r0 (by omega)).2.2
      have e : (1 : ℝ) + ((2 * j - 1 : ℕ) : ℝ) = 2 * j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [e]⟩) 0 z0
    have e : ((ht i σ j 0 : ℤ) : ℝ) = j := by unfold ht; simp
    rwa [e] at k
  calc _ ≤ ∑ v ∈ bl j, 8 * C * (∑ i : Fin 4, gg l mu J (bl j) 0 v * (((ht i 1 j v : ℤ) : ℝ) ^ 2)⁻¹ + ∑ i : Fin 4, gg l mu J (bl j) 0 v * (((ht i (-1) j v : ℤ) : ℝ) ^ 2)⁻¹) := sum_le_sum fun v hv => by
          rw [← mul_sum, ← mul_sum, ← mul_add]
          have a1 := dB_le hl I hv (m v hv)
          have a2 := dist_face hv
          have g := gg_nn (mu := mu) (J := J) hl (bl j) 0 v
          have a4 : dB l mu J (bl j) (zb j) v ≤ 8 * C * (∑ i : Fin 4, (((ht i 1 j v : ℤ) : ℝ) ^ 2)⁻¹ + ∑ i : Fin 4, (((ht i (-1) j v : ℤ) : ℝ) ^ 2)⁻¹) := by
            have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 8 * C); linarith
          exact (mul_le_mul_of_nonneg_left a4 g).trans (le_of_eq (by ring))
    _ = 8 * C * (∑ i : Fin 4, ∑ v ∈ bl j, gg l mu J (bl j) 0 v * (((ht i 1 j v : ℤ) : ℝ) ^ 2)⁻¹ + ∑ i : Fin 4, ∑ v ∈ bl j, gg l mu J (bl j) 0 v * (((ht i (-1) j v : ℤ) : ℝ) ^ 2)⁻¹) := by
          rw [← mul_sum, sum_add_distrib, sum_comm, sum_comm (t := univ)]
    _ ≤ 8 * C * (8 * (8192 * C * (1 + Real.log (1 + j)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have b1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => logs i 1 (Or.inl rfl)
          have b2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => logs i (-1) (Or.inr rfl)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b1 b2
          push_cast at b1 b2; linarith
    _ = _ := by ring

/-- The step of the induction. -/
lemma ph_step {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {j : ℕ} (hj : 2 ≤ j)
    (P : ∀ r : ℕ, 0 < r → r < j → ph l mu J r ≤ 1 + 1 / 64 ∧ (ph l mu J r - 1) * (1 + Real.log (2 * j)) ≤ 1 / 1024) :
    ph l mu J j ≤ 1 + 2 ^ 25 * C ^ 2 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j)) := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have one : ∀ r, 0 < r → 1 ≤ ph l mu J r := fun r hr => by rw [hJ]; exact one_le_ph hl hr
  have z0 : (0 : Z4) ∈ bl j := mem_bl.2 (by rw [nrm_zero]; omega)
  have h := mass_le (mu := mu) hl z0 (filter_subset _ _ : bl j ⊆ zb j) (nbr_zb hl) hJ
  change ph l mu J j ≤ _ at h
  have m := mB_le (mu := mu) hl J0 (by omega : 0 < j) fun r h0 h1 => ⟨one r h0, (P r h0 (by omega)).1⟩
  have D := dB_sum hl I J0 (by omega : 0 < j) fun r h0 h1 => ⟨one r h0, P r h0 (by omega)⟩
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have tot : ∑ v ∈ bl j, gg l mu J (bl j) 0 v * dB l mu J (bl j) (zb j) v * (4 * mB l mu J (bl j) (zb j) v + 8) ≤ 40 * (2 ^ 19 * C ^ 2 * (1 + Real.log (1 + j))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left D (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [mul_comm (40 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [m v hv]) (mul_nonneg (gg_nn hl _ _ _) (dB_nn hl _ _ _))
  have k := mul_le_mul_of_nonneg_left tot e0
  have L0 : 0 ≤ Real.log (1 + j) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg j))
  have : 0 ≤ C ^ 2 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j)) := by positivity
  linarith

/-- The first cube has one point. -/
lemma ph_one {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) : ph l mu J 1 ≤ 1 + 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) := by
  have C1 := I.one
  have b1 : bl 1 = {(0 : Z4)} := by
    ext v; rw [mem_bl, mem_singleton]
    exact ⟨fun h => by by_contra n; have := nrm_pos n; omega, fun h => by rw [h, nrm_zero]; exact one_pos⟩
  have z0 : (0 : Z4) ∈ bl 1 := by rw [b1]; exact mem_singleton_self _
  have h := mass_le (mu := mu) hl z0 (filter_subset _ _ : bl 1 ⊆ zb 1) (nbr_zb hl) hJ
  change ph l mu J 1 ≤ _ at h
  have g : gg l mu J (bl 1) 0 0 ≤ C := (gg_le hl _ _ _).trans (by rw [sub_zero]; exact I.zero)
  have m : mB l mu J (bl 1) (zb 1) 0 ≤ 81 * C := by
    unfold mB
    refine (sum_le_card_nsmul _ _ C fun z _ => ?_).trans (le_of_eq ?_)
    · unfold ex; split_ifs
      · linarith
      · rw [b1, sum_singleton]; split_ifs
        · rwa [b1] at g
        · linarith
    · rw [zb_card, nsmul_eq_mul]; push_cast; ring
  have d := dB_le hl I z0 m
  rw [nrm_zero] at d
  norm_num at d
  have m0 := mB_nn (mu := mu) (J := J) hl (bl 1) (zb 1) 0
  have d0 := dB_nn (mu := mu) (J := J) hl (bl 1) (zb 1) 0
  have g0 := gg_nn (mu := mu) (J := J) hl (bl 1) 0 0
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  rw [show ∑ v ∈ bl 1, gg l mu J (bl 1) 0 v * dB l mu J (bl 1) (zb 1) v * (4 * mB l mu J (bl 1) (zb 1) v + 8) = gg l mu J (bl 1) 0 0 * dB l mu J (bl 1) (zb 1) 0 * (4 * mB l mu J (bl 1) (zb 1) 0 + 8) by
    nth_rw 1 [b1]; rw [sum_singleton]] at h
  have t : gg l mu J (bl 1) 0 0 * dB l mu J (bl 1) (zb 1) 0 * (4 * mB l mu J (bl 1) (zb 1) 0 + 8) ≤ 2 ^ 25 * C ^ 4 := by
    calc _ ≤ C * (81 * C * C) * (4 * (81 * C) + 8 * C) := by gcongr; linarith
      _ = 26892 * C ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num
  have := mul_le_mul_of_nonneg_left t e0
  linarith

/-- **The mass of the exit kernel at small coupling.** -/
theorem ph_bound {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {L : ℕ} (small : 2 ^ 36 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + L)) ^ 2 ≤ 1) :
    ∀ j : ℕ, 0 < j → j ≤ L → 1 ≤ ph l mu J j ∧ ph l mu J j ≤ 1 + 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j)) := by
  have C1 := I.one
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro j0 jL
    refine ⟨by rw [hJ]; exact one_le_ph hl j0, ?_⟩
    have L0 : ∀ n : ℕ, 0 ≤ Real.log (1 + n) := fun n => Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have a0 : 0 ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) := by positivity
    by_cases h1 : j = 1
    · subst h1
      refine (ph_one hl I hJ).trans ?_
      have := le_mul_of_one_le_right a0 (by have := L0 1; linarith : 1 ≤ 1 + Real.log (1 + (1 : ℕ)))
      linarith
    have j2 : 2 ≤ j := by omega
    have le2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
    refine (ph_step hl I hJ j2 fun r r0 rj => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := ih r rj r0 (rj.le.trans jL)
      set X := 1 + Real.log (1 + L) with hX
      have X1 : 1 ≤ X := by have := L0 L; linarith
      have lr : 1 + Real.log (1 + r) ≤ X := by
        have : Real.log (1 + r) ≤ Real.log (1 + L) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ L by exact_mod_cast rj.le.trans jL])
        linarith
      have lj : 1 + Real.log (2 * j) ≤ 2 * X := by
        have jp : (0 : ℝ) < j := by exact_mod_cast j0
        have : Real.log j ≤ Real.log (1 + L) := Real.log_le_log jp (by linarith [show (j : ℝ) ≤ L by exact_mod_cast jL])
        have t : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        rw [Real.log_mul two_ne_zero jp.ne']
        have := L0 L; linarith
      have b : ph l mu J r - 1 ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X := by
        have := mul_le_mul_of_nonneg_left lr a0; linarith
      have q : 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2 ≤ 1 / 2048 := by linarith
      constructor
      · have : 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) a0
        linarith
      · calc _ ≤ (ph l mu J r - 1) * (2 * X) := mul_le_mul_of_nonneg_left lj (by linarith)
          _ ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X * (2 * X) := mul_le_mul_of_nonneg_right b (by linarith)
          _ = 2 * (2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2) * X ^ 2) := by ring
          _ ≤ _ := by linarith
    · have := L0 j
      gcongr

end

end DSTriviality.Exit
