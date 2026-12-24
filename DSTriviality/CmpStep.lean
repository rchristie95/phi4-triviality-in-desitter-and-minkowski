module

public import DSTriviality.RatioTwo
public import DSTriviality.RowSlab

/-!
# One step of the comparison with a smooth function

`fac`: the facts about the cubes at small coupling.  `one_step`: if `w` has a second-order expansion at `x` whose Laplacian is `-h₀`, and `h ≈ h₀` on the cube, then `U - w`, with `U = ∑ g_V h`, is almost equal to its average over the exit kernel.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

section
variable {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l)
include hl

/-- The averages of a function with a second-order expansion. -/
lemma av_quad (c : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) (r : ℕ) :
    ∑ z ∈ zb r, E l mu J r z * (∑ i, c i * (z i : ℝ) + 1 / 2 * ∑ i, ∑ j, B i j * ((z i : ℝ) * z j)) = (∑ i, B i i) * (mo l mu J r / 8) := by
  have e : ∀ z : Z4, E l mu J r z * (∑ i, c i * (z i : ℝ) + 1 / 2 * ∑ i, ∑ j, B i j * ((z i : ℝ) * z j)) = E l mu J r z * ∑ i, c i * (z i : ℝ) + ∑ i, ∑ j, 1 / 2 * B i j * (E l mu J r z * ((z i : ℝ) * z j)) := fun z => by
    rw [mul_add]; congr 1
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, av_lin hl, zero_add, sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · rw [← mul_sum]
    have := mo_one (l := l) (mu := mu) (J := J) hl i r
    simp only [sq] at this
    rw [this]; ring
  · intro j _ h; rw [← mul_sum, av_cross hl h.symm, mul_zero]
  · intro h; exact absurd (mem_univ i) h

/-- **The facts about the cubes at small coupling.** -/
lemma fac {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {H : ℕ} {κ : ℝ} (hκ : l / (J : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ) (small : 2 ^ 50 * C ^ 4 * κ ≤ 1) :
    ∀ r : ℕ, 0 < r → r ≤ H → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 2 ^ 25 * C ^ 4 * κ ∧ ph l mu J r ≤ 1 + 1 / 64 ∧ l / (J : ℝ) ^ 2 * ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ 2 ^ 19 * C ^ 4 * κ ∧
      |NN l mu J r - mo l mu J r / 8| ≤ 2 ^ 39 * C ^ 4 * κ * mo l mu J r := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  set X := 1 + Real.log (1 + H) with hX
  have X1 : 1 ≤ X := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg H)))
  have c4 : 0 ≤ C ^ 4 := by positivity
  have s1 : C ^ 4 * (l / (J : ℝ) ^ 2 * X ^ 2) ≤ C ^ 4 * κ := mul_le_mul_of_nonneg_left hκ c4
  have Y0 : 0 ≤ C ^ 4 * (l / (J : ℝ) ^ 2 * X ^ 2) := by positivity
  have s2 : C ^ 4 * (l / (J : ℝ) ^ 2 * X) ≤ C ^ 4 * (l / (J : ℝ) ^ 2 * X ^ 2) := by gcongr; nlinarith
  have P := ph_bound hl I hJ (L := H) (by linarith)
  have lr : ∀ r : ℕ, r ≤ H → 1 + Real.log (1 + r) ≤ X := fun r h => by
    have : Real.log (1 + r) ≤ Real.log (1 + H) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ H by exact_mod_cast h])
    linarith
  have pX : ∀ r, 0 < r → r ≤ H → ph l mu J r - 1 ≤ 2 ^ 25 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := fun r h0 h1 => by
    have := mul_le_mul_of_nonneg_left (lr r h1) (by positivity : 0 ≤ 2 ^ 25 * C ^ 4 * (l / (J : ℝ) ^ 2)); linarith [(P r h0 h1).2]
  have P64 : ∀ r, 0 < r → r ≤ H → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64 := fun r h0 h1 => ⟨(P r h0 h1).1, by linarith [pX r h0 h1]⟩
  intro r a rH
  refine ⟨(P r a rH).1, by linarith [pX r a rH], (P64 r a rH).2, ?_, ?_⟩
  · have d : ∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v ≤ 2 ^ 19 * C ^ 2 * X := by
      refine (dB_sum hl I J0 a fun r' a' b' => ?_).trans (mul_le_mul_of_nonneg_left (lr r rH) (by positivity))
      have r'H : r' ≤ H := by omega
      obtain ⟨p1, p2⟩ := P64 r' a' r'H
      refine ⟨p1, p2, ?_⟩
      have lj : 1 + Real.log (2 * r) ≤ 2 * X := by
        have jp : (0 : ℝ) < r := by exact_mod_cast a
        have : Real.log r ≤ Real.log (1 + H) := Real.log_le_log jp (by linarith [show (r : ℝ) ≤ H by exact_mod_cast rH])
        have t : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        rw [Real.log_mul two_ne_zero jp.ne']
        linarith
      calc _ ≤ (ph l mu J r' - 1) * (2 * X) := mul_le_mul_of_nonneg_left lj (by linarith)
        _ ≤ 2 ^ 25 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) * (2 * X) := mul_le_mul_of_nonneg_right (pX r' a' r'H) (by linarith)
        _ = 2 ^ 26 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X ^ 2)) := by ring
        _ ≤ _ := by linarith
    have c24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
    calc _ ≤ l / (J : ℝ) ^ 2 * (2 ^ 19 * C ^ 2 * X) := mul_le_mul_of_nonneg_left d e0
      _ = 2 ^ 19 * (C ^ 2 * (l / (J : ℝ) ^ 2 * X)) := by ring
      _ ≤ 2 ^ 19 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr
      _ ≤ _ := by linarith
  · have m0 : 0 ≤ mo l mu J r := sum_nonneg fun z _ => mul_nonneg (E_nn hl r z) (sum_nonneg fun _ _ => sq_nonneg _)
    refine (ratio_two hl I hJ (L := H) (by linarith) r a rH).trans (mul_le_mul_of_nonneg_right (by linarith) m0)

/-- **One step.** -/
lemma one_step {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {H : ℕ} {κ : ℝ} (hκ : l / (J : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ) (small : 2 ^ 50 * C ^ 4 * κ ≤ 1)
    {V : Finset Z4} {x : Z4} {r : ℕ} (r0 : 0 < r) (rH : r ≤ H) (sub : cu x r ⊆ V) {h w : Z4 → ℝ} (hh : ∀ v, 0 ≤ h v) {h0 h1 ω τ M W : ℝ} (hω : ∀ v ∈ cu x r, |h v - h0| ≤ ω) (hh0 : |h0| ≤ h1)
    (M0 : 0 ≤ M) (hU : ∀ y ∈ V, nrm (y - x) ≤ r → Ug l mu J V h y ≤ M) (hW : |w x| ≤ W) {c : Fin 4 → ℝ} {B : Fin 4 → Fin 4 → ℝ} (hB : ∑ i, B i i = -h0)
    (hT : ∀ z ∈ zb r, |w (z + x) - w x - (∑ i, c i * (z i : ℝ) + 1 / 2 * ∑ i, ∑ j, B i j * ((z i : ℝ) * z j))| ≤ τ) :
    |Ug l mu J V h x - w x - ∑ z ∈ zb r, E l mu J r z * (Ug l mu J V h (z + x) - w (z + x))| ≤ 2 * (r : ℝ) ^ 2 * ω + 2 * τ + 2 ^ 42 * C ^ 4 * κ * ((r : ℝ) ^ 2 * h1 + W + M) := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have F := fac hl I hJ hκ small
  obtain ⟨p1, p2, p3, p4, p5⟩ := F r r0 rH
  have κ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have K0 : 0 ≤ C ^ 4 * κ := by positivity
  set m := mo l mu J r with hm
  set N := NN l mu J r with hN
  have m0 : 0 ≤ m := sum_nonneg fun z _ => mul_nonneg (E_nn hl r z) (sum_nonneg fun _ _ => sq_nonneg _)
  have N0 : 0 ≤ N := sum_nonneg fun _ _ => gg_nn hl _ _ _
  have m8 : m ≤ 8 * (r : ℝ) ^ 2 := by
    have : m ≤ 4 * (r : ℝ) ^ 2 * ph l mu J r := by
      rw [hm]; unfold mo ph; rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((sq_nrm z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mem_zb.1 hz) 2) (by norm_num))) (E_nn hl r z)
    nlinarith [sq_nonneg (r : ℝ)]
  have N2 : N ≤ 2 * (r : ℝ) ^ 2 := by
    have := (abs_le.1 p5).2
    have s : 2 ^ 39 * C ^ 4 * κ * m ≤ 1 / 8 * m := mul_le_mul_of_nonneg_right (by linarith) m0
    linarith
  have ω0 : 0 ≤ ω := (abs_nonneg _).trans (hω x (mem_cu.2 (by rw [sub_self, nrm_zero]; exact r0)))
  -- the source in the cube
  have shift : ∀ F : Z4 → ℝ, ∑ v ∈ cu x r, gg l mu J (cu x r) x v * F v = ∑ v ∈ bl r, gg l mu J (bl r) 0 v * F (v + x) := fun F => by
    conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
    exact sum_congr rfl fun w _ => by
      have := gg_cu (mu := mu) (J := J) hl x r w
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]; rw [← this]; rfl
  have src : |∑ v ∈ cu x r, gg l mu J (cu x r) x v * h v - N * h0| ≤ 2 * (r : ℝ) ^ 2 * ω := by
    rw [shift, hN]; unfold NN
    rw [sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ v ∈ bl r, gg l mu J (bl r) 0 v * ω := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (gg_nn hl _ _ _)]
          exact mul_le_mul_of_nonneg_left (hω _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)) (gg_nn hl _ _ _))
      _ = N * ω := by rw [← sum_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right N2 ω0
  -- the walk
  have up := sum_step (mu := mu) hl J0 (V := V) (sub (mem_cu.2 (by rw [sub_self, nrm_zero]; exact r0))) r0 (F := h) fun v _ => hh v
  have up2 : ∑ v ∈ V, gg l mu J (cu x r) x v * h v = ∑ v ∈ cu x r, gg l mu J (cu x r) x v * h v := (sum_subset sub fun y _ hy => by rw [gg_out (Or.inr hy), zero_mul]).symm
  rw [up2] at up
  have lo := low_gen (mu := mu) hl J0 r0 sub (mB_le hl J0 r0 fun r' a b => ⟨(F r' a (by omega)).1, (F r' a (by omega)).2.2.1⟩) le_rfl hh M0 hU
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
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) τ0
  have E3 : |N * h0 - h0 * (m / 8)| ≤ 2 ^ 42 * C ^ 4 * κ * ((r : ℝ) ^ 2 * h1) := by
    have : N * h0 - h0 * (m / 8) = (N - m / 8) * h0 := by ring
    rw [this, abs_mul]
    have h1' : 0 ≤ h1 := (abs_nonneg _).trans hh0
    calc _ ≤ 2 ^ 39 * C ^ 4 * κ * (8 * (r : ℝ) ^ 2) * h1 := mul_le_mul (p5.trans (mul_le_mul_of_nonneg_left m8 (by positivity))) hh0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have E4 : |(ph l mu J r - 1) * w x| ≤ 2 ^ 42 * C ^ 4 * κ * W := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ph l mu J r - 1)]
    exact mul_le_mul (by linarith) hW (abs_nonneg _) (by positivity)
  have E5 : l / (J : ℝ) ^ 2 * ((∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * (44 * M)) ≤ 2 ^ 42 * C ^ 4 * κ * M := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right p4 (by positivity)).trans ?_
    have : 0 ≤ C ^ 4 * κ * M := mul_nonneg K0 M0
    linarith
  have sp : ∑ z ∈ zb r, E l mu J r z * (Ug l mu J V h (z + x) - w (z + x)) = ∑ z ∈ zb r, E l mu J r z * Ug l mu J V h (z + x) - ∑ z ∈ zb r, E l mu J r z * w (z + x) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ => mul_sub _ _ _
  rw [sp]
  have a1 := abs_le.1 src
  have a2 := abs_le.1 avw
  have a3 := abs_le.1 E3
  have a4 := abs_le.1 E4
  have M' : 0 ≤ 2 ^ 42 * C ^ 4 * κ * M := by positivity
  rw [abs_le]
  constructor <;> linarith
end

end DSTriviality.Exit
