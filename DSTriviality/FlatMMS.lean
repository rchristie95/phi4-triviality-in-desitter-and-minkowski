import DSTriviality.FoldFix
import DSTriviality.FlatTest
import DSTriviality.PhiBond

/-!
# Monotonicity of the flat two-point function (C3)

For every even single-site law and every coupling `J` the two-point function `S(x) = ⟨φ_0 φ_x⟩` of the nearest-neighbour model on `ℤ⁴` satisfies
`S(‖x‖₁ e_i) ≤ S(x) ≤ S(x_i e_i)` (`S_up`, `S_down`; Aizenman and Duminil-Copin, Proposition 5.1) and hence (C3) (`mono4_ising`, `mono4_phi`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gInf Om)

open Classical in
/-- The couplings of the flat model. -/
noncomputable def fl (J : ℝ≥0) (x y : Z4) : ℝ := if Spin.nn x y then (J : ℝ) else 0

/-- The flat two-point function. -/
noncomputable def SS (ρ : Measure ℝ) (J : ℝ≥0) (x : Z4) : ℝ≥0∞ := gInf ρ (fl J) x 0

variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma fl_nonneg (x y : Z4) : 0 ≤ fl J x y := by unfold fl; split_ifs; exacts [J.2, le_rfl]

lemma fl_symm (x y : Z4) : fl J x y = fl J y x := by unfold fl; rw [Spin.nn_symm (x := x)]

lemma fl_cpl : fl J = Spin.cpl (J : ℝ) 0 (fun _ => 0) fun _ => 0 := by ext x y; simp [fl, Spin.cpl]

lemma fl_inv {σ : Z4 → Z4} (h : ∀ x y, Spin.nn x y → Spin.nn (σ x) (σ y)) (i : ∀ x, σ (σ x) = x) (x y : Z4) : fl J (σ x) (σ y) = fl J x y := by
  have : Spin.nn (σ x) (σ y) ↔ Spin.nn x y := ⟨fun k => by have := h _ _ k; rwa [i, i] at this, h x y⟩
  unfold fl
  by_cases k : Spin.nn x y
  · rw [ite_eq_left k, ite_eq_left (this.2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt this.1 k)]

lemma S_flip (hρ : Law ρ) (i : Fin 4) (x : Z4) : SS ρ J (Spin.refl i 0 x) = SS ρ J x := by
  have z : Spin.refl i 0 (0 : Z4) = 0 := by ext l; by_cases h : l = i <;> simp [Spin.refl, h]
  have := Spin.gInf_equiv (K := fl J) hρ ⟨Spin.refl i 0, Spin.refl i 0, Spin.refl_refl i 0, Spin.refl_refl i 0⟩ (fl_inv (Spin.nn_refl i 0) (Spin.refl_refl i 0)) x 0
  change gInf ρ (fl J) (Spin.refl i 0 x) (Spin.refl i 0 0) = _ at this
  rwa [z] at this

/-- One coordinate. -/
lemma S_one (hρ : Law ρ) (i : Fin 4) {x y : Z4} (hi : |x i| ≤ |y i|) (ho : ∀ l, l ≠ i → x l = y l) : SS ρ J y ≤ SS ρ J x := by
  classical
  have F0 : ∀ k, Spin.Falls (d := 4) i k fun _ => 0 := fun k => ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
  set w : Z4 → ℝ := fun y => if y = 0 then 1 else 0 with hw
  have Fw : ∀ k, Spin.Falls i k w := fun k => ⟨fun y => by simp only [hw]; split_ifs <;> norm_num, fun y ny => by
    have : Spin.refl i k y ≠ 0 := fun h => by
      have := congrFun h i
      rw [Spin.refl_same, Pi.zero_apply] at this
      unfold Spin.near at ny; omega
    simp only [hw, this, ite_false]; split_ifs <;> norm_num⟩
  have e : ∀ x, Spin.resp ρ (fl J) w x = SS ρ J x := fun x => by
    unfold Spin.resp SS
    rw [tsum_eq_single 0 fun y hy => by simp [hw, hy]]
    simp [hw]
  rcases hi.lt_or_eq with k | k
  · have := Spin.resp_axis hρ (j := J) (s := 0) J.2 le_rfl (g := fun _ => 0) (f := fun _ => 0) (w := w) F0 F0 Fw k ho
    rwa [← fl_cpl, e, e] at this
  · rcases abs_eq_abs.1 k with q | q
    · have : x = y := funext fun l => by
        by_cases r : l = i
        · rw [r]; exact q
        · exact ho l r
      rw [this]
    · have : y = Spin.refl i 0 x := funext fun l => by
        by_cases r : l = i
        · rw [r, Spin.refl_same]; omega
        · rw [Spin.refl_other r]; exact (ho l r).symm
      rw [this, S_flip hρ]

/-- `S` does not increase if some `|x_i|` increase. -/
theorem S_mono (hρ : Law ρ) (x y : Z4) (h : ∀ i, |x i| ≤ |y i|) : SS ρ J y ≤ SS ρ J x := by
  have all : ∀ s : Finset (Fin 4), SS ρ J (fun l => if l ∈ s then y l else x l) ≤ SS ρ J x := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine (S_one hρ i (x := fun l => if l ∈ s then y l else x l) ?_ fun l hl => ?_).trans ih
      · simp only [hi, ite_false, mem_insert_self, ite_true]; exact h i
      · simp only [mem_insert, hl, false_or]
  simpa using all univ

/-- The reflection `(x_i, x_j) ↦ (L - x_j, L - x_i)`. -/
def dg (i j : Fin 4) (L : ℤ) (x : Z4) : Z4 := fun l => if l = i then L - x j else if l = j then L - x i else x l

section diag
variable {i j : Fin 4} (hij : i ≠ j) (L : ℤ)
include hij

lemma dg_i (x : Z4) : dg i j L x i = L - x j := by simp [dg]
lemma dg_j (x : Z4) : dg i j L x j = L - x i := by simp [dg, hij.symm]
omit hij in
lemma dg_o {l : Fin 4} (h1 : l ≠ i) (h2 : l ≠ j) (x : Z4) : dg i j L x l = x l := by simp [dg, h1, h2]

lemma dg_dg (x : Z4) : dg i j L (dg i j L x) = x := by
  ext l
  by_cases h1 : l = i
  · subst h1; rw [dg_i hij, dg_j hij]; ring
  · by_cases h2 : l = j
    · subst h2; rw [dg_j hij, dg_i hij]; ring
    · rw [dg_o L h1 h2, dg_o L h1 h2]

lemma dg_nn (x y : Z4) (h : Spin.nn x y) : Spin.nn (dg i j L x) (dg i j L y) := by
  obtain ⟨m, h, r⟩ := h
  by_cases h1 : m = i
  · subst h1
    refine ⟨j, by rw [dg_j hij, dg_j hij]; omega, fun l hl => ?_⟩
    by_cases k : l = m
    · subst k; rw [dg_i hij, dg_i hij, r j hij.symm]
    · rw [dg_o L k hl, dg_o L k hl]; exact r l k
  · by_cases h2 : m = j
    · subst h2
      refine ⟨i, by rw [dg_i hij, dg_i hij]; omega, fun l hl => ?_⟩
      by_cases k : l = m
      · subst k; rw [dg_j hij, dg_j hij, r i hij]
      · rw [dg_o L hl k, dg_o L hl k]; exact r l k
    · refine ⟨m, by rw [dg_o L h1 h2, dg_o L h1 h2]; exact h, fun l hl => ?_⟩
      by_cases k1 : l = i
      · subst k1; rw [dg_i hij, dg_i hij, r j (Ne.symm h2)]
      · by_cases k2 : l = j
        · subst k2; rw [dg_j hij, dg_j hij, r i (Ne.symm h1)]
        · rw [dg_o L k1 k2, dg_o L k1 k2]; exact r l hl

/-- Neighbours differ by at most one in `x_i + x_j`. -/
lemma nn_sum {x y : Z4} (h : Spin.nn x y) : x i + x j ≤ y i + y j + 1 ∧ y i + y j ≤ x i + x j + 1 := by
  obtain ⟨m, h, r⟩ := h
  by_cases h1 : m = i
  · subst h1; have := r j hij.symm; omega
  · by_cases h2 : m = j
    · subst h2; have := r i hij; omega
    · have := r i (Ne.symm h1); have := r j (Ne.symm h2); omega

/-- The diagonal reflection: for `0 ≤ L` and `z_i + z_j < L`. -/
lemma S_dg (hρ : Law ρ) (hL : 0 ≤ L) {z : Z4} (hz : z i + z j < L) : SS ρ J (dg i j L z) ≤ SS ρ J z := by
  refine Spin.refl_le hρ fl_nonneg (N := fun x => x i + x j < L) (dg_dg hij L) (fun x h => ?_) (fun x h1 h2 => ?_) (fl_inv (dg_nn hij L) (dg_dg hij L))
    (fun x y hx hy => ?_) hz ?_
  · rw [dg_i hij, dg_j hij]; omega
  · rw [dg_i hij, dg_j hij] at h2
    ext l
    by_cases k1 : l = i
    · subst k1; rw [dg_i hij]; omega
    · by_cases k2 : l = j
      · subst k2; rw [dg_j hij]; omega
      · rw [dg_o L k1 k2]
  · have a : ∀ {x y : Z4}, x i + x j < L → y i + y j < L → ¬ Spin.nn x (dg i j L y) := fun {x y} hx hy h => by
      have := nn_sum hij h
      rw [dg_i hij, dg_j hij] at this; omega
    unfold fl
    exact ⟨ite_eq_right (a hx hy), ite_eq_right fun h => a hy hx (Spin.nn_symm.1 h)⟩
  · rcases hL.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · refine Or.inr ?_
      subst h
      ext l
      by_cases k1 : l = i
      · subst k1; rw [dg_i hij]; simp
      · by_cases k2 : l = j
        · subst k2; rw [dg_j hij]; simp
        · rw [dg_o _ k1 k2]

end diag

/-- Moving the coordinate `j` into the coordinate `i`. -/
lemma S_merge (hρ : Law ρ) {i j : Fin 4} (hij : i ≠ j) {x : Z4} (hi : 0 ≤ x i) (hj : 0 ≤ x j) :
    SS ρ J (fun l => if l = i then x i + x j else if l = j then 0 else x l) ≤ SS ρ J x := by
  rcases hj.lt_or_eq with h | h
  · set z : Z4 := Function.update x j (-x j) with hz
    have zi : z i = x i := by simp [hz, hij]
    have zj : z j = -x j := by simp [hz]
    have e : (fun l => if l = i then x i + x j else if l = j then 0 else x l) = dg i j (x i) z := by
      ext l
      by_cases k1 : l = i
      · subst k1; rw [dg_i hij, zj]; simp
      · by_cases k2 : l = j
        · subst k2; rw [dg_j hij, zi]; simp [k1]
        · rw [dg_o _ k1 k2]; simp [hz, k1, k2]
    rw [e]
    refine (S_dg hij (x i) hρ hi (by rw [zi, zj]; omega)).trans (S_mono hρ _ _ fun l => ?_)
    by_cases k : l = j
    · subst k; rw [zj, abs_neg]
    · simp [hz, k]
  · refine le_of_eq (congrArg _ (funext fun l => ?_))
    by_cases k1 : l = i
    · subst k1; simp [← h]
    · by_cases k2 : l = j
      · subst k2; simp [k1, h]
      · simp [k1, k2]

/-- **`S(x) ≤ S(x_i e_i)`.** -/
theorem S_up (hρ : Law ρ) (x : Z4) (i : Fin 4) : SS ρ J x ≤ SS ρ J (Pi.single i (x i)) :=
  S_mono hρ _ _ fun l => by
    by_cases h : l = i
    · subst h; simp
    · simp [h]

/-- **`S(‖x‖₁ e_i) ≤ S(x)`.** -/
theorem S_down (hρ : Law ρ) (x : Z4) (i : Fin 4) : SS ρ J (Pi.single i (∑ l, |x l|)) ≤ SS ρ J x := by
  have all : ∀ s : Finset (Fin 4), i ∉ s → SS ρ J (fun l => if l = i then |x i| + ∑ m ∈ s, |x m| else if l ∈ s then 0 else |x l|) ≤ SS ρ J x := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine S_mono hρ _ _ fun l => ?_
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    | insert j s hj ih =>
      intro hi
      have ij : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
      have is : i ∉ s := fun h => hi (mem_insert_of_mem h)
      refine le_trans (le_of_eq (congrArg _ (funext fun l => ?_))) ((S_merge hρ ij (x := fun l => if l = i then |x i| + ∑ m ∈ s, |x m| else if l ∈ s then 0 else |x l|)
        ?_ ?_).trans (ih is))
      · by_cases k1 : l = i
        · subst k1; simp only [ite_true, ij.symm, ite_false, hj, sum_insert hj]; ring
        · by_cases k2 : l = j
          · subst k2; simp [k1]
          · simp [k1, k2]
      · simp only [ite_true]; positivity
      · simp [ij.symm, hj]
  refine le_trans (le_of_eq (congrArg _ (funext fun l => ?_))) (all (univ.erase i) (notMem_erase i _))
  by_cases h : l = i
  · subst h; simp only [Pi.single_eq_same, ite_true]; exact (add_sum_erase univ (fun m => |x m|) (mem_univ l)).symm
  · simp [h]

/-- (C3) for the two-point function in `[0, ∞]`. -/
theorem S_four (hρ : Law ρ) {v w : Z4} (h : 4 * nrm v ≤ nrm w) : SS ρ J w ≤ SS ρ J v := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (w i).natAbs
  refine (S_up hρ w i).trans (le_trans (S_mono hρ _ _ fun l => ?_) (S_down hρ v i))
  by_cases k : l = i
  · subst k
    simp only [Pi.single_eq_same]
    have a : ∑ l, |v l| ≤ 4 * (nrm v : ℤ) := by
      refine (sum_le_card_nsmul _ _ ((nrm v : ℕ) : ℤ) fun m _ => ?_).trans_eq (by simp)
      rw [Int.abs_eq_natAbs]; exact_mod_cast le_nrm v m
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _), Int.abs_eq_natAbs (w l)]
    have b : nrm w = (w l).natAbs := hi
    omega
  · simp [k]

/-! ### The two models -/

lemma isG_SS (x : Z4) : isG J 0 1 x 0 = SS (Spin.ising 1) J x := by
  have : bond J 0 1 = fl J := by ext x y; simp [bond, Spin.cpl, fl]
  unfold isG SS; rw [this]

lemma phG_SS (l mu : ℝ) (x : Z4) : Phi4.phG l mu J 0 1 x 0 = SS (GS.nphi l mu) J x := by
  have : GS.cp J 0 1 = fl J := by ext x y; simp [GS.cp, Spin.cpl, fl]
  unfold Phi4.phG SS; rw [this]

/-- **(C3) for the Ising model**, at every coupling. -/
theorem mono4_ising (J : ℝ≥0) : Mono4 (isG0 J) := fun v w h => by
  unfold isG0
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one le_rfl _ _)) ?_
  rw [isG_SS, isG_SS]; exact S_four (Spin.ising_law 1) h

/-- **(C3) for the `φ⁴` models**, at every coupling. -/
theorem mono4_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) : Mono4 (Phi4.phG0 l mu J) := fun v w h => by
  unfold Phi4.phG0
  refine ENNReal.toReal_mono (Phi4.phG_top hl le_rfl _ _) ?_
  rw [phG_SS, phG_SS]; exact S_four (GS.nphi_law hl) h

end DSTriviality.Flat
