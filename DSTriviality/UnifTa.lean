module

public import DSTriviality.RCrit
public import DSTriviality.UnifSmall

/-!
# What (R) says about the offset, for all `φ⁴` laws at once

`ta_bond`: for given `Σ` and `ε` there is one `a₁`, common to all critical `φ⁴` laws, such that (R) with `a ≤ a₁` implies `t a² ≤ ε` for the offset `t` in the couplings.
`ta_site`: for the offset in the site term, the critical coupling of the law with the mass lowered by `t J a²` is at least `J/(1 + ε)`.  Nothing is assumed about the bare couplings `l/J²`.
The growth of free boxes above the critical coupling has one scale for all laws (`free_unif`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS
open Spin (Law gInf gV Om Om_pos)

/-- The bound in a box, from (R), with one constant for all laws. -/
lemma phi_up : ∃ C : ℝ, 0 < C ∧ ∀ {l mu a : ℝ} {t : ℝ × ℝ} {Sig : ℝ≥0}, 0 < l → a ≤ 1 → PhiR Sig l mu a t → ∀ r : ℕ, 1 ≤ r → 2 * (a * r) ≤ 1 → 1 ≤ 4 * (a * r) →
    Jc (nphi l mu) * ∑ x ∈ zb r, ∑ y ∈ zb r, gV (nphi l mu) (cp (Jc (nphi l mu)) t a) (zb r) x y ≤ Sig * C * (r : ℝ) ^ 6 := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  refine ⟨2592 * (2400000000 * C₁), by positivity, fun {l mu a t Sig} hl a1 h r r1 r2 r4 => ?_⟩
  have G := F hl mu
  refine (box_R (B := 2400000000 * C₁) (nphi_law hl) (cp_nonneg h.2.1) (by positivity) h.2.2 (by rw [← Phi4.flat_fun hl]; exact S0_le (J := Jc (nphi l mu)) h.1 a1 (G.pos h2) h1.le G.C1 G.C1') r1 h.1 r2 r4).trans (le_of_eq ?_)
  ring

/-- The size of the box. -/
lemma rad_big {r₀ : ℕ} {a : ℝ} (h0 : 0 < a) (h : a ≤ 1 / (4 * (r₀ + 1))) : ∃ r : ℕ, r₀ ≤ r ∧ 1 ≤ r ∧ 2 * (a * r) ≤ 1 ∧ 1 ≤ 4 * (a * r) := by
  have p : (0 : ℝ) < 4 * (r₀ + 1) := by positivity
  rw [le_div_iff₀ p] at h
  have h4 : a ≤ 1 / 4 := by nlinarith [mul_nonneg h0.le (Nat.cast_nonneg (α := ℝ) r₀)]
  obtain ⟨r1, r2, r4⟩ := rad h0 h4
  refine ⟨_, ?_, r1, r2, r4⟩
  have : (r₀ : ℝ) + 1 ≤ ⌊1 / (2 * a)⌋₊ := by
    refine le_of_mul_le_mul_left (?_ : 4 * a * _ ≤ 4 * a * _) (by positivity)
    linarith
  exact_mod_cast (by linarith : (r₀ : ℝ) ≤ ⌊1 / (2 * a)⌋₊)

/-- **(R) implies that `t a²` is small**, for the offset in the couplings, with one bound for all critical `φ⁴` laws. -/
theorem ta_bond (Sig : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ 1 ∧ ∀ {l mu a : ℝ} {t : ℝ × ℝ}, 0 < l → a ≤ a₁ → PhiR Sig l mu a t → t.1 * a ^ 2 ≤ ε := by
  obtain ⟨C, C0, up⟩ := phi_up
  obtain ⟨r₀, h0⟩ := free_unif (ε := (ε / 8).toNNReal) (Real.toNNReal_pos.2 (by positivity)) (Sig * C + 1)
  refine ⟨1 / (4 * (r₀ + 1)), by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) r₀]), fun {l mu a t} hl ha h => ?_⟩
  by_contra k
  obtain ⟨r, hr, r1, r2, r4⟩ := rad_big h.1 ha
  have a1 : a ≤ 1 := by have : (1 : ℝ) ≤ r := by exact_mod_cast r1
                        nlinarith [h.1]
  have L := nphi_law (mu := mu) hl
  have x := up hl a1 h r r1 r2 r4
  have y : (Sig * C + 1) * (r : ℝ) ^ 6 ≤ Jc (nphi l mu) * ∑ x ∈ zb r, ∑ y ∈ zb r, gV (nphi l mu) (cp (Jc (nphi l mu)) t a) (zb r) x y := by
    refine (h0 L (lieb_phi hl _) (dcp_phi hl _) (refl_phi hl _) (wick_phi hl _) (fin_phi hl _) (bdd_phi hl _) r hr).trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    refine sum_comp L _ fl_nonneg fun x hx y hy => (bond_big hε.le (not_le.1 k).le h.1 r2 hx hy).trans ?_
    unfold bond cp Spin.cpl
    refine add_le_add_right ?_ _
    have t2 := h.2.1.2
    split_ifs with q
    · subst q
      exact mul_nonneg (mul_nonneg (mul_nonneg t2 (NNReal.coe_nonneg _)) (sq_nonneg _)) (mul_self_nonneg _)
    · exact le_rfl
  have : (0 : ℝ) < (r : ℝ) ^ 6 := by have : (0 : ℝ) < r := by exact_mod_cast r1
                                     positivity
  linarith

/-- **(R) and the offset in the site term**: lowering the mass by `t J a²` does not change the critical coupling much, with one bound for all critical `φ⁴` laws. -/
theorem ta_site (Sig : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) : ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ 1 ∧ ∀ {l mu a : ℝ} {t : ℝ × ℝ}, 0 < l → a ≤ a₁ → PhiR Sig l mu a t →
    Jc (nphi l mu) ≤ (1 + ε) * Jc (nphi l (mu - t.2 * Jc (nphi l mu) * a ^ 2)) := by
  obtain ⟨C, C0, up⟩ := phi_up
  obtain ⟨r₀, h0⟩ := free_unif hε (Sig * C + 1)
  refine ⟨1 / (4 * (r₀ + 1)), by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) r₀]), fun {l mu a t} hl ha h => ?_⟩
  by_contra k
  obtain ⟨r, hr, r1, r2, r4⟩ := rad_big h.1 ha
  have a1 : a ≤ 1 := by have : (1 : ℝ) ≤ r := by exact_mod_cast r1
                        nlinarith [h.1]
  set J := Jc (nphi l mu) with hJ
  set c := t.2 * J * a ^ 2 with hc
  set J' := Jc (nphi l (mu - c)) with hJ'
  have c0 : 0 ≤ c := mul_nonneg (mul_nonneg h.2.1.2 J.2) (sq_nonneg _)
  have L := nphi_law (mu := mu) hl
  have L' := nphi_law (mu := mu - c) hl
  have JJ : J' ≤ J := Jc_mono hl (by linarith)
  have x := up hl a1 h r r1 r2 r4
  have y : (Sig * C + 1) * (r : ℝ) ^ 6 ≤ J * ∑ x ∈ zb r, ∑ y ∈ zb r, gV (nphi l mu) (cp J t a) (zb r) x y := by
    refine (h0 L' (lieb_phi hl _) (dcp_phi hl _) (refl_phi hl _) (wick_phi hl _) (fin_phi hl _) (bdd_phi hl _) r hr).trans ?_
    have s1 : SM (nphi l (mu - c)) (J' + J' * ε) (zb r) ≤ SM (nphi l (mu - c)) J (zb r) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => gV_monoJ L' (by have := (not_le.1 k).le; calc _ = (1 + ε) * J' := by ring
                                                                                              _ ≤ _ := this) _ _ _
    have s2 : SM (nphi l (mu - c)) J (zb r) ≤ ∑ x ∈ zb r, ∑ y ∈ zb r, gV (nphi l mu) (cp J t a) (zb r) x y := by
      unfold SM
      simp only [gV_diag hl mu]
      refine sum_comp L _ (fun x y => add_nonneg (fl_nonneg x y) (by split_ifs; exacts [c0, le_rfl])) fun x hx y hy => ?_
      unfold fl cp Spin.cpl
      refine add_le_add ?_ ?_
      · split_ifs
        · refine le_mul_of_one_le_right J.2 (le_add_of_nonneg_right ?_)
          exact mul_nonneg (div_nonneg (mul_nonneg h.2.1.1 (sq_nonneg _)) (by norm_num)) (mul_nonneg (Spin.Om_pos _ _).le (Spin.Om_pos _ _).le)
        · exact le_rfl
      · split_ifs with q
        · exact le_mul_of_one_le_right c0 (one_le_mul_of_one_le_of_one_le (Om_one h.1 r2 hx) (Om_one h.1 r2 hx))
        · exact le_rfl
    have s0 : 0 ≤ SM (nphi l (mu - c)) (J' + J' * ε) (zb r) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Spin.gV_nonneg L' fl_nonneg _ _ _
    exact mul_le_mul (by exact_mod_cast JJ) (s1.trans s2) s0 J.2
  have : (0 : ℝ) < (r : ℝ) ^ 6 := by have : (0 : ℝ) < r := by exact_mod_cast r1
                                     positivity
  linarith

end DSTriviality.Flat
