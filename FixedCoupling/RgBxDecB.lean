import FixedCoupling.RgBxDec
import DSTriviality.CritPhi
import DSTriviality.WalkPerturb
import DSTriviality.SrcState

/-!
# F2 of `final.md` in a finite box

`bx_decay_box` : in every finite set `Λ` of sites, at the critical mass, `⟨χ(x) X⟩ ≤ C max(1,t)³ (1 + ⟨X²⟩) Ω(x)`; the constant does not depend on `λ₀`, `Λ`, `a`, `t`.
Input: the first-step inequality `walk_SL` and the infrared bound `ir_unif`, both proved.
-/

open MeasureTheory Filter Topology FlatTriviality
open scoped NNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.GS
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_pos mx)

namespace Rg

/-- The couplings in the box `Λ`. -/
noncomputable def bx_KL (a t : ℝ) (Λ : Finset Site) : Matrix Λ Λ ℝ := Matrix.of fun x y => siteK 1 a (2 - t) x y

lemma bx_KL_apply (a t : ℝ) (Λ : Finset Site) (x y : Λ) : bx_KL a t Λ x y = siteK 1 a (2 - t) x y := rfl

/-- The two-point function in the box `Λ` with the lump, zero outside. -/
noncomputable def bx_G (l b a t : ℝ) (Λ : Finset Site) (x y : Site) : ℝ :=
  if h : x ∈ Λ ∧ y ∈ Λ then S2 (ι := Λ) (fun _ => l) (fun _ => 2 * b) (bx_KL a t Λ) ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- `m(x) = ⟨χ(x) X⟩ = a² ∑ Ω³ G`. -/
noncomputable def bx_mL (l b a t : ℝ) (Λ : Finset Site) (x : Site) : ℝ := a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * bx_G l b a t Λ x y

/-- `⟨X²⟩` in the box, `X = a³ ∑ Ω³ φ`. -/
noncomputable def bx_SL (l b a t : ℝ) (Λ : Finset Site) : ℝ := avg (ι := Λ) (fun _ => l) (fun _ => 2 * b) (bx_KL a t Λ) fun φ => (a ^ 3 * ∑ x : Λ, cf a x ^ 3 * φ x) ^ 2

variable {l b a t : ℝ} {Λ : Finset Site}

lemma bx_siteK_nn (t0 : 0 ≤ t) (x y : Site) : 0 ≤ siteK 1 a (2 - t) x y := by
  unfold siteK
  split_ifs
  · exact zero_le_one
  · have : -(1 * (a ^ 2 * (2 - t - 2) * cf a x ^ 2)) = t * a ^ 2 * cf a x ^ 2 := by ring
    rw [this]; positivity
  · exact le_rfl

lemma bx_G_nn (hl : 0 < l) (t0 : 0 ≤ t) (x y : Site) : 0 ≤ bx_G l b a t Λ x y := by
  unfold bx_G; split_ifs
  · exact S2_nonneg (fun _ => hl) (fun x y => bx_siteK_nn t0 _ _) _ _
  · exact le_rfl

lemma bx_cf_pos (a : ℝ) (x : Site) : 0 < cf a x := S4.W_pos (pt a x)

lemma bx_mL_nn (hl : 0 < l) (t0 : 0 ≤ t) (x : Site) : 0 ≤ bx_mL l b a t Λ x :=
  mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun y _ => mul_nonneg (pow_pos (bx_cf_pos a y) 3).le (bx_G_nn hl t0 x y))

/-- `⟨X²⟩ = a⁴ ∑ Ω³ m`. -/
lemma bx_SL_eq (hl : 0 < l) : bx_SL l b a t Λ = a ^ 4 * ∑ x ∈ Λ, cf a x ^ 3 * bx_mL l b a t Λ x := by
  unfold bx_SL bx_mL
  have e : (fun φ : Λ → ℝ => (a ^ 3 * ∑ x : Λ, cf a x ^ 3 * φ x) ^ 2) = fun φ => a ^ 6 * ((∑ x : Λ, cf a x ^ 3 * φ x) * ∑ x : Λ, cf a x ^ 3 * φ x) := by ext φ; ring
  rw [e, avg_smul', avg_two (fun _ => hl), ← Finset.sum_coe_sort Λ, show a ^ 6 = a ^ 4 * a ^ 2 by ring, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : bx_G l b a t Λ x y = S2 (ι := Λ) (fun _ => l) (fun _ => 2 * b) (bx_KL a t Λ) x y := by
    unfold bx_G; rw [dite_eq_left ⟨x.2, y.2⟩]
  rw [this]; ring

/-- The first-step inequality. -/
lemma bx_G_step (hl : 0 < l) (t0 : 0 ≤ t) (x y : Site) :
    bx_G l b a t Λ x y ≤ bx_G l b a 0 Λ x y + ∑ z ∈ Λ, bx_G l b a 0 Λ x z * (t * a ^ 2 * cf a z ^ 2) * bx_G l b a t Λ z y := by
  classical
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  swap
  · have : bx_G l b a t Λ x y = 0 := by unfold bx_G; exact dite_eq_right h
    rw [this]
    exact add_nonneg (bx_G_nn hl le_rfl x y) (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (bx_G_nn hl le_rfl x z) (by positivity)) (bx_G_nn hl t0 z y))
  obtain ⟨hx, hy⟩ := h
  have G1 : ∀ (t : ℝ) (x y : Λ), bx_G l b a t Λ x y = S2 (ι := Λ) (fun _ => l) (fun _ => 2 * b) (bx_KL a t Λ) x y := fun t x y => by
    unfold bx_G; rw [dite_eq_left ⟨x.2, y.2⟩]
  set J : Matrix Λ Λ ℝ := bx_KL a 0 Λ with hJ
  set v : Matrix Λ Λ ℝ := Matrix.diagonal fun z : Λ => t * a ^ 2 * cf a z ^ 2 with hv
  have nbs : ∀ x y : Site, nbr x y ↔ nbr y x := fun x y => by
    unfold nbr; rw [show ∑ i, (x i - y i).natAbs = ∑ i, (y i - x i).natAbs from Finset.sum_congr rfl fun i _ => by rw [← Int.natAbs_neg, neg_sub]]
  have sJ : J.IsSymm := Matrix.IsSymm.ext fun x y => by
    simp only [hJ, bx_KL_apply]; unfold siteK
    by_cases e : (x : Site) = y
    · rw [e]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; exact if_congr (nbs _ _) rfl rfl
  have eK : bx_KL a t Λ = J + v := by
    ext x y
    rw [Matrix.add_apply, hv, Matrix.diagonal_apply]
    simp only [hJ, bx_KL_apply]; unfold siteK
    by_cases e : x = y
    · subst e
      have : ¬ nbr (x : Site) x := by unfold nbr; simp
      rw [ite_eq_right this, ite_eq_left rfl, ite_eq_right this, ite_eq_left rfl, ite_eq_left rfl]; ring
    · have e' : ¬ (x : Site) = y := fun k => e (Subtype.ext k)
      rw [ite_eq_right e', ite_eq_right e]; simp
  have w := walk_SL (lam := fun _ : Λ => l) (J := J) (v := v) (fun _ => hl) (fun x y => bx_siteK_nn le_rfl _ _) sJ
    (fun x y => by rw [hv, Matrix.diagonal_apply]; split_ifs <;> positivity) (Matrix.isSymm_diagonal _) (fun _ => 2 * b) ⟨x, hx⟩ ⟨y, hy⟩
  have g1 := G1 t ⟨x, hx⟩ ⟨y, hy⟩
  have g0 := G1 0 ⟨x, hx⟩ ⟨y, hy⟩
  dsimp only at g1 g0
  rw [g1, g0, eK]
  refine w.trans (le_of_eq ?_)
  congr 1
  rw [← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 := G1 0 ⟨x, hx⟩ z
  have h2 := G1 t z ⟨y, hy⟩
  dsimp only at h1 h2
  rw [h1, h2, eK, Finset.sum_eq_single z]
  · rw [hv, Matrix.diagonal_apply_eq]
  · intro z' _ ne; rw [hv, Matrix.diagonal_apply_ne _ ne.symm]; ring
  · simp

/-- The infrared bound in the box. -/
lemma bx_G_ir : ∃ C : ℝ, 0 ≤ C ∧ ∀ {l b a : ℝ} (Λ : Finset Site), 0 < l → Critical (phiSpin (l / 4) b) 1 → ∀ x y, bx_G l b a 0 Λ x y ≤ C * bx_gr x y := by
  obtain ⟨C, hC⟩ := ir_unif
  have C1 := (hC one_pos 0).one
  refine ⟨5 * C, by linarith, fun {l b a} Λ hl hb x y => ?_⟩
  have hl4 : 0 < l / 4 := by positivity
  have J1 : (1 : ℝ) = Jc (nphi (l / 4) (2 * b)) := (crit_phi_eq hl4 b 1).1 hb
  have J1' : Jc (nphi (l / 4) (2 * b)) = 1 := by exact_mod_cast J1.symm
  have I := hC hl4 (2 * b)
  rw [J1'] at I
  have m1 := mx1 (x - y)
  have up : C / (mx (x - y) : ℝ) ^ 2 ≤ 5 * C * bx_gr x y := by
    unfold bx_gr
    have s : ∑ i, ((x i : ℝ) - y i) ^ 2 = sq2 (x - y) := by
      unfold sq2; exact Finset.sum_congr rfl fun i _ => by simp
    rw [s, mul_one_div]
    have s0 := sq2_nn (x - y)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 + sq2 (x - y) ≤ 5 * (mx (x - y) : ℝ) ^ 2 := by
      have a1 := sq2_up (x - y)
      have a2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (mx_nrm (x - y)) 2
      nlinarith
    nlinarith
  refine le_trans ?_ up
  refine le_trans ?_ (g0_mx I (x - y))
  refine le_trans (le_of_eq ?_) (gg_le hl4 Λ x y)
  unfold bx_G gg Spin.gV
  rw [NNReal.coe_one, one_mul]
  split_ifs with h
  · refine Eq.trans ?_ (Dom.G_S2 (mu := 2 * b) hl4 (Matrix.of fun u v : Λ => fl 1 (u : Site) v) ⟨x, h.1⟩ ⟨y, h.2⟩).symm
    have e1 : (fun _ : Λ => 4 * (l / 4)) = fun _ => l := by ext; ring
    rw [e1]
    congr 1
    ext u v
    rw [bx_KL_apply, Matrix.of_apply]
    unfold siteK fl
    have nn : nbr (u : Site) v ↔ Spin.nn (u : Site) v := nbr_iff _ _
    by_cases n : nbr (u : Site) v
    · rw [ite_eq_left n, ite_eq_left (nn.1 n), NNReal.coe_one]
    · rw [ite_eq_right n, ite_eq_right fun k => n (nn.2 k)]
      split_ifs
      · ring
      · rfl
  · rfl

/-- **Decay in a box**, at the critical mass. -/
theorem bx_decay_box : ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ ∀ (l b a t : ℝ) (Λ : Finset Site), 0 < l → Critical (phiSpin (l / 4) b) 1 → 0 < a → a ≤ a₀ → 0 ≤ t →
    ∀ x ∈ Λ, bx_mL l b a t Λ x ≤ C * max 1 t ^ 3 * (1 + bx_SL l b a t Λ) * cf a x := by
  obtain ⟨C, C0, hC⟩ := bx_G_ir
  obtain ⟨C', a₀, C0', a00, h⟩ := bx_decay C
  refine ⟨C', a₀, C0', a00, fun l b a t Λ hl hb a0 ha t0 => ?_⟩
  have S0 : 0 ≤ bx_SL l b a t Λ := avg_nonneg' (fun _ => hl) _ fun _ => sq_nonneg _
  have cp := bx_cf_pos a
  refine h a (max 1 t) _ Λ (bx_mL l b a t Λ) (bx_mL l b a 0 Λ) a0 ha (le_max_left _ _) S0 (bx_mL_nn hl t0) (bx_SL_eq hl).ge (fun x _ => ?_) fun x _ => ?_
  · unfold bx_mL
    calc _ ≤ a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * (C * bx_gr x y) := by
          gcongr with y _
          · exact (pow_pos (cp y) 3).le
          · exact hC Λ hl hb x y
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · have s1 : bx_mL l b a t Λ x ≤ bx_mL l b a 0 Λ x + ∑ z ∈ Λ, bx_G l b a 0 Λ x z * (t * a ^ 2 * cf a z ^ 2) * bx_mL l b a t Λ z := by
      calc _ ≤ a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * (bx_G l b a 0 Λ x y + ∑ z ∈ Λ, bx_G l b a 0 Λ x z * (t * a ^ 2 * cf a z ^ 2) * bx_G l b a t Λ z y) := by
            unfold bx_mL
            gcongr with y _
            · exact (pow_pos (cp y) 3).le
            · exact bx_G_step hl t0 x y
        _ = _ := by
            unfold bx_mL
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine s1.trans ?_
    gcongr
    calc _ ≤ ∑ z ∈ Λ, (C * bx_gr x z) * (max 1 t * a ^ 2 * cf a z ^ 2) * bx_mL l b a t Λ z := by
          gcongr with z _
          · exact bx_mL_nn hl t0 z
          · exact mul_nonneg C0 (by unfold bx_gr; positivity)
          · exact hC Λ hl hb x z
          · exact le_max_right _ _
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end Rg
