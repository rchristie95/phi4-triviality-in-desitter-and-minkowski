import FixedCoupling.RgCrB6
import FixedCoupling.RgCrB4
/-!
# Package C8, part 7: pointwise bounds of the last weight and of its second differences

`crB_point`: `|Z(ζ) - 1| ≤ g A e^{τ𝒦(ζ)}` and `|Z(ζ+sw) + Z(ζ-sw) - 2Z(ζ)| ≤ g A s² e^{τ𝒦(ζ)}` for `‖w‖_{ℓ,Φ} ≤ 1`, `|s| ≤ 1`;
`τ` depends on `P` only, `𝒦` is the sum over the blocks that `crB_mom` controls.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem crB_dd1 {f f' f'' : ℝ → ℂ} (h1 : ∀ r, HasDerivAt f (f' r) r) (h2 : ∀ r, HasDerivAt f' (f'' r) r) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r, |r| ≤ 1 → ‖f'' r‖ ≤ M) {s : ℝ} (hs : |s| ≤ 1) : ‖f s + f (-s) - 2 * f 0‖ ≤ 2 * M * s ^ 2 := by
  have cv : Convex ℝ (Set.Icc (-|s|) |s|) := convex_Icc _ _
  have m : ∀ r ∈ Set.Icc (-|s|) |s|, |r| ≤ 1 := fun r hr => (abs_le.2 hr).trans hs
  have a : ∀ r ∈ Set.Icc (-|s|) |s|, ‖f' r - f' (-r)‖ ≤ M * (2 * |s|) := fun r hr => by
    have hr' : -r ∈ Set.Icc (-|s|) |s| := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => hb x (m x hx)) hr' hr
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have := abs_le.2 hr; linarith
  have d : ∀ r, HasDerivAt (fun r => f r + f (-r)) (f' r - f' (-r)) r := fun r => by
    have := (h1 r).add ((h1 (-r)).scomp r (hasDerivAt_neg r))
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at this
    exact this
  have b := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) a (x := 0) (y := s)
    ⟨by simp, abs_nonneg _⟩ ⟨neg_abs_le s, le_abs_self s⟩
  have e : f s + f (-s) - 2 * f 0 = f s + f (-s) - (f 0 + f (-0)) := by rw [neg_zero]; ring
  rw [e]
  refine b.trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, ← sq_abs s]; ring

theorem crB_dd (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {w : E} (hw : p w ≤ 1) (ζ : E) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r : ℝ, |r| ≤ 1 → norm_T p G (ζ + r • w) ≤ ENNReal.ofReal M) {s : ℝ} (hs : |s| ≤ 1) :
    ‖G (ζ + s • w) + G (ζ + (-s) • w) - 2 * G ζ‖ ≤ 4 * M * s ^ 2 := by
  set F : E → ℂ := fun y => G (ζ + y) with hF
  have sF : ContDiff ℝ ∞ F := hG.comp (contDiff_const.add contDiff_id)
  have lf : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  have D := fun (m : ℕ) (t : ℝ) => norm_hasDeriv (F := F) (n := 0) (m := m) (sF.of_le (lf _)) w Fin.elim0 t
  have e0 : ∀ t : ℝ, iteratedFDeriv ℝ (0 + 0) F (t • w) (norm_vec w Fin.elim0 0) = G (ζ + t • w) := fun t => by
    show iteratedFDeriv ℝ 0 F (t • w) _ = _
    rw [iteratedFDeriv_zero_apply]
  have d0 := D 0
  simp only [e0] at d0
  have key := crB_dd1 (f := fun t => G (ζ + t • w)) d0 (D 1) (M := 2 * M) (by positivity) (fun r hr => ?_) hs
  · simp only [zero_smul, add_zero] at key
    exact key.trans (le_of_eq (by ring))
  · have e : iteratedFDeriv ℝ (0 + (1 + 1)) F (r • w) = iteratedFDeriv ℝ (0 + (1 + 1)) G (ζ + r • w) := by
      rw [hF, iteratedFDeriv_comp_add_left]
    rw [e]
    have h1 := (norm_A_le_T p G 2 (ζ + r • w)).trans (hb r hr)
    have h2 : norm_D p G (0 + (1 + 1)) (ζ + r • w) ≤ ENNReal.ofReal (2 * M) := by
      show norm_D p G 2 _ ≤ _
      rw [norm_D_eq, ENNReal.ofReal_mul (by norm_num)]
      gcongr; simp
    have h3 := norm_vec_le p G w (ζ + r • w) hw Fin.elim0 (fun i => i.elim0) (1 + 1) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)
    rw [one_pow, one_mul] at h3
    exact h3.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) h2)
end

section
variable {L N j : ℕ} [NeZero L]
theorem crB_cor_inj (hj : j ≤ N) : Function.Injective (st_cor : st_Blk L N j → norm_Site 4 (L ^ N)) := fun b b' h => by
  have L0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  funext i
  have h1 : ((L ^ j * (b i).val : ℕ) : ZMod (L ^ N)) = ((L ^ j * (b' i).val : ℕ) : ZMod (L ^ N)) := by
    have := congrFun h i
    simpa [st_cor, st_co, mom_pr_apply] using this
  have lt : ∀ c : ZMod (L ^ (N - j)), L ^ j * c.val < L ^ N := fun c => by
    calc _ < L ^ j * L ^ (N - j) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt _), Nat.mod_eq_of_lt (lt _)] at h1
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by positivity) h1)

/-- The corners of all blocks. -/
noncomputable def crB_X (L N j : ℕ) [NeZero L] : Finset (norm_Site 4 (L ^ N)) := (univ : Finset (st_Blk L N j)).image st_cor

theorem crB_X_grid : (crB_X L N j : Set (norm_Site 4 (L ^ N))) ⊆ mom_grid (L ^ j) := fun x hx => by
  obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact st_cor_grid b
theorem crB_X_card : (crB_X L (j + 2) (j + 1)).card ≤ L ^ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  have : j + 2 - (j + 1) = 1 := by omega
  simp [st_Blk, ZMod.card, this]
end

theorem crB_four {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : (2 + x) ^ 4 ≤ (8 + 2 / δ) ^ 2 * Real.exp (2 * δ * x ^ 2) := by
  have a : (2 + x) ^ 2 ≤ (8 + 2 / δ) * Real.exp (δ * x ^ 2) := by
    have e := Real.add_one_le_exp (δ * x ^ 2)
    have h : (2 + x) ^ 2 ≤ (8 + 2 / δ) * (δ * x ^ 2 + 1) := by
      have : (8 + 2 / δ) * (δ * x ^ 2 + 1) = 8 * δ * x ^ 2 + 8 + 2 * x ^ 2 + 2 / δ := by field_simp; ring
      rw [this]
      have : 0 ≤ 8 * δ * x ^ 2 + 2 / δ := by positivity
      nlinarith [sq_nonneg (x - 2)]
    exact h.trans (by gcongr)
  calc (2 + x) ^ 4 = ((2 + x) ^ 2) ^ 2 := by ring
    _ ≤ ((8 + 2 / δ) * Real.exp (δ * x ^ 2)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

end Rg
