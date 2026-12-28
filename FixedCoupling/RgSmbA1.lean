import FixedCoupling.RgFoA
import FixedCoupling.RgFoD
import FixedCoupling.RgBxTor

/-!
# P4, part 1: folding on the torus

`smb_fold` : if the site mass increases with every `|x_i|`, the sum of the two-point function over a cube around any point is at most `256` times the sum over the cube of
the same size around the origin. Nothing is needed about the size of the mass; so Prop. D at every place of the torus follows from Prop. D at the origin.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open DSTriviality DSTriviality.PhiFour DSTriviality.Spin
open DSTriviality.GS (nphi nphi_law ev_avg)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

section
variable {n : ℕ} [NeZero n]

/-- `|z|` on `ℤ/n`. -/
def smb_ab (z : ZMod n) : ℕ := z.valMinAbs.natAbs

lemma smb_ab_neg (z : ZMod n) : smb_ab (-z) = smb_ab z := ZMod.natAbs_valMinAbs_neg z

lemma smb_ab_eq {z w : ZMod n} (h : smb_ab z = smb_ab w) : z = w ∨ z = -w := by
  unfold smb_ab at h
  rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
  · left; rw [← ZMod.coe_valMinAbs z, ← ZMod.coe_valMinAbs w, h]
  · right; rw [← ZMod.coe_valMinAbs z, h, Int.cast_neg, ZMod.coe_valMinAbs]

lemma smb_ab_le (z : ZMod n) (m : ℤ) (h : (m : ZMod n) = z) : smb_ab z ≤ m.natAbs := by
  unfold smb_ab; exact ZMod.natAbs_min_of_le_div_two n _ _ (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le z)

/-- One of the neighbours of `z ≠ 0` is closer to the origin. -/
lemma smb_ab_nb (z : ZMod n) (hz : z ≠ 0) : smb_ab (z - 1) ≤ smb_ab z ∨ smb_ab (z + 1) ≤ smb_ab z := by
  have h0 : z.valMinAbs ≠ 0 := fun h => hz ((ZMod.valMinAbs_eq_zero z).1 h)
  rcases lt_or_gt_of_ne h0 with h | h
  · right
    refine (smb_ab_le (z + 1) (z.valMinAbs + 1) (by push_cast; rfl)).trans ?_
    unfold smb_ab; omega
  · left
    refine (smb_ab_le (z - 1) (z.valMinAbs - 1) (by push_cast; rfl)).trans ?_
    unfold smb_ab; omega

lemma smb_ab_one (z s : ZMod n) (hs : s = 1 ∨ s = -1) : smb_ab (z + s) ≤ smb_ab z + 1 := by
  rcases hs with rfl | rfl
  · refine (smb_ab_le (z + 1) (z.valMinAbs + 1) (by push_cast; rfl)).trans ?_
    unfold smb_ab; omega
  · refine (smb_ab_le (z + -1) (z.valMinAbs - 1) (by push_cast; ring)).trans ?_
    unfold smb_ab; omega

/-- The reflection `x_i ↦ k - x_i`. -/
def smb_th (i : Fin 4) (k : ZMod n) (x : Tor n) : Tor n := Function.update x i (k - x i)
/-- The side of the origin. -/
def smb_A (i : Fin 4) (k : ZMod n) : Finset (Tor n) := univ.filter fun x => smb_ab (x i) < smb_ab (k - x i)

lemma smb_A_mem {i : Fin 4} {k : ZMod n} {x : Tor n} : x ∈ smb_A i k ↔ smb_ab (x i) < smb_ab (k - x i) := by simp [smb_A]
@[simp] lemma smb_th_i (i : Fin 4) (k : ZMod n) (x : Tor n) : smb_th i k x i = k - x i := by simp [smb_th]
lemma smb_th_ne {i j : Fin 4} (h : j ≠ i) (k : ZMod n) (x : Tor n) : smb_th i k x j = x j := by simp [smb_th, h]
lemma smb_thA {i : Fin 4} {k : ZMod n} {x : Tor n} : smb_th i k x ∈ smb_A i k ↔ smb_ab (k - x i) < smb_ab (x i) := by
  rw [smb_A_mem, smb_th_i, sub_sub_cancel]

lemma smb_refl (i : Fin 4) {k : ZMod n} (hk : k ≠ 0) : ReflF (smb_th i k) (smb_A i k) where
  inv x := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · rw [smb_th_ne h, smb_th_ne h]
  dis x hx h := by rw [smb_thA] at h; rw [smb_A_mem] at hx; omega
  fix x h1 h2 := by
    rw [smb_thA] at h2; rw [smb_A_mem] at h1
    have e : k - x i = x i := by
      rcases smb_ab_eq (show smb_ab (k - x i) = smb_ab (x i) by omega) with h | h
      · exact h
      · exact absurd (by rw [sub_eq_iff_eq_add] at h; simpa using h) hk
    ext j
    by_cases h : j = i
    · subst h; rw [smb_th_i, e]
    · rw [smb_th_ne h]

/-- The couplings are invariant. -/
lemma smb_tK_th (i : Fin 4) (k : ZMod n) (x y : Tor n) : bx_tK n (smb_th i k x) (smb_th i k y) = bx_tK n x y := by
  unfold bx_tK
  simp only [Matrix.of_apply]
  have e1 : ∀ (j : Fin 4), j ≠ i → ∀ s : ZMod n, (smb_th i k y = smb_th i k x + Pi.single j s ↔ y = x + Pi.single j s) := fun j hj s => by
    simp only [funext_iff, Pi.add_apply]
    refine forall_congr' fun l => ?_
    by_cases h : l = i
    · subst h; rw [smb_th_i, smb_th_i, Pi.single_eq_of_ne hj.symm, add_zero, add_zero, sub_right_inj]
    · rw [smb_th_ne h, smb_th_ne h]
  have e2 : ∀ s : ZMod n, (smb_th i k y = smb_th i k x + Pi.single i s ↔ y = x - Pi.single i s) := fun s => by
    simp only [funext_iff, Pi.add_apply, Pi.sub_apply]
    refine forall_congr' fun l => ?_
    by_cases h : l = i
    · subst h; rw [smb_th_i, smb_th_i, Pi.single_eq_same]
      constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    · rw [smb_th_ne h, smb_th_ne h, Pi.single_eq_of_ne h, add_zero, sub_zero]
  have sn : ∀ (j : Fin 4) (z : Tor n), z - Pi.single j 1 = z + Pi.single j (-1) := fun j z => by rw [Pi.single_neg, sub_eq_add_neg]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [add_comm]
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [sn, e2, Pi.single_neg, sub_neg_eq_add]
    · exact if_congr (e2 1) rfl rfl
  · congr 1
    · exact if_congr (e1 j hj 1) rfl rfl
    · refine if_congr ?_ rfl rfl
      rw [sn, sn, e1 j hj]

/-- No bond joins two different sites through the plane of reflection. -/
lemma smb_cross (i : Fin 4) (k : ZMod n) {x y : Tor n} (hx : x ∈ smb_A i k) (hy : y ∈ smb_A i k) (h : x ≠ y) : bx_tK n x (smb_th i k y) = 0 := by
  rw [smb_A_mem] at hx hy
  have key : ∀ (j : Fin 4) (s : ZMod n), s = 1 ∨ s = -1 → smb_th i k y ≠ x + Pi.single j s := by
    intro j s hs e
    have ei := congrFun e i
    rw [smb_th_i, Pi.add_apply] at ei
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same] at ei
      have ex : k - x j = y j + s := by linear_combination ei
      rw [ei] at hy; rw [ex] at hx
      have a1 := smb_ab_one (x j) s hs
      have a2 := smb_ab_one (y j) s hs
      have q : x j = y j := by
        rcases smb_ab_eq (show smb_ab (x j) = smb_ab (y j) by omega) with q | q
        · exact q
        · by_contra ne
          have y0 : y j ≠ 0 := fun h => ne (by rw [q, h, neg_zero])
          have b1 : smb_ab (y j) < smb_ab (y j - s) := by
            have : smb_ab (y j - s) = smb_ab (x j + s) := by rw [q, ← smb_ab_neg]; congr 1; ring
            omega
          have b2 : smb_ab (y j) < smb_ab (y j + s) := by omega
          rcases smb_ab_nb (y j) y0 with b | b <;> rcases hs with rfl | rfl
          · omega
          · rw [← sub_eq_add_neg] at b2; omega
          · omega
          · rw [sub_neg_eq_add] at b1; omega
      refine h (funext fun l => ?_)
      by_cases hl : l = j
      · subst hl; exact q
      · have := congrFun e l
        rw [smb_th_ne hl, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero] at this
        exact this.symm
    · rw [Pi.single_eq_of_ne (Ne.symm hj), add_zero] at ei
      have ex : k - x i = y i := by linear_combination ei
      rw [ei] at hy; rw [ex] at hx; omega
  unfold bx_tK
  simp only [Matrix.of_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [ite_eq_right (key j 1 (Or.inl rfl)), ite_eq_right, add_zero]
  have := key j (-1) (Or.inr rfl)
  rwa [Pi.single_neg, ← sub_eq_add_neg] at this

/-- The function does not decrease when one `|x_i|` increases. -/
def smb_Inc (m : Tor n → ℝ) : Prop := ∀ (i : Fin 4) (x y : Tor n), smb_ab (x i) ≤ smb_ab (y i) → (∀ l, l ≠ i → x l = y l) → m x ≤ m y

lemma smb_folds {m : Tor n → ℝ} (hm : smb_Inc m) (i : Fin 4) {k : ZMod n} (hk : k ≠ 0) : fo_Folds (smb_th i k) (smb_A i k) (bx_tK n + Matrix.diagonal fun x => -m x) := by
  have R := smb_refl i hk
  have off : ∀ {x y : Tor n}, x ≠ y → (bx_tK n + Matrix.diagonal fun x => -m x) x y = bx_tK n x y := fun {x y} h => by
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
  have inj : ∀ {x y : Tor n}, smb_th i k x = smb_th i k y → x = y := fun {x y} h => by rw [← R.inv x, h, R.inv]
  have sw : ∀ x y : Tor n, bx_tK n (smb_th i k x) y = bx_tK n x (smb_th i k y) := fun x y => by
    conv_lhs => rw [← R.inv y]
    exact smb_tK_th i k x _
  have nA : ∀ {x y : Tor n}, x ∈ smb_A i k → y ∈ smb_A i k → x ≠ smb_th i k y := fun {x y} hx hy h => R.dis y hy (h ▸ hx)
  constructor
  · intro x hx y hy h
    rw [off (nA hx hy), off (nA hy hx).symm, off h, off fun q => h (inj q), sw, smb_cross i k hx hy h, smb_tK_th]
    have := bx_tK_nn x y
    simp; linarith
  · intro x hx y hy
    rw [off (nA hx hy), off (nA hy hx).symm, sw, sub_self, abs_zero, Matrix.add_apply, Matrix.add_apply, smb_tK_th]
    by_cases h : x = y
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      have := hm i x (smb_th i k x) (by rw [smb_th_i]; exact (smb_A_mem.1 hx).le) fun l hl => (smb_th_ne hl k x).symm
      linarith
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun q => h (inj q)]; simp
  · intro x hx p hp tp
    have ep := R.fix p hp tp
    have n1 : x ≠ p := fun h => hp (h ▸ hx)
    have n2 : smb_th i k x ≠ p := fun h => tp (by rw [← h, R.inv]; exact hx)
    rw [off n1, off n2, off n1.symm, off n2.symm]
    have e1 : bx_tK n (smb_th i k x) p = bx_tK n x p := by rw [sw, ep]
    have e2 : bx_tK n p (smb_th i k x) = bx_tK n p x := by rw [← sw, ep]
    rw [e1, e2, abs_of_nonneg (bx_tK_nn _ _), abs_of_nonneg (bx_tK_nn _ _)]
    exact ⟨le_rfl, le_rfl⟩
  · intro p q _ _ _ _ h
    rw [off h]; exact bx_tK_nn _ _
end
end Rg
