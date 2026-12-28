import FixedCoupling.RgCrI3
import FixedCoupling.RgCrDef
/-!
# The reflections of a torus of any side `M ≥ 2`

The reflection `x_ν ↦ 2a+1-x_ν` exchanges the ends of the bond `a → a+1`. For even `M` it has a second plane of bonds, for odd `M` a plane of fixed sites;
both cases are covered by `crI_Refl`.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg
set_option linter.unusedSectionVars false

variable {M : ℕ} [NeZero M]

lemma crI_v1 (Y : ZMod M) : (-1 - Y).val = M - 1 - Y.val := by
  have h := ZMod.val_lt Y
  have e : (-1 - Y : ZMod M) = ((M - 1 - Y.val : ℕ) : ZMod M) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  rw [e, ZMod.val_cast_of_lt (by omega)]

lemma crI_v2 (Y : ZMod M) : (Y + 1).val = if Y.val + 1 < M then Y.val + 1 else 0 := by
  have h := ZMod.val_lt Y
  have e : (Y + 1 : ZMod M) = ((Y.val + 1 : ℕ) : ZMod M) := by push_cast; rw [ZMod.natCast_zmod_val]
  split_ifs with k
  · rw [e, ZMod.val_cast_of_lt k]
  · rw [e, show Y.val + 1 = M by omega, ZMod.natCast_self, ZMod.val_zero]

/-- The reflection. -/
def crI_th (ν : Fin 4) (a : ZMod M) (x : norm_Site 4 M) : norm_Site 4 M := fun i => if i = ν then a + (a + 1) - x i else x i
/-- The position along `ν`, counted from `a + 1`. -/
def crI_y (ν : Fin 4) (a : ZMod M) (x : norm_Site 4 M) : ℕ := (x ν - a - 1).val

variable (ν : Fin 4) (a : ZMod M)

lemma crI_y_th (x : norm_Site 4 M) : crI_y ν a (crI_th ν a x) = M - 1 - crI_y ν a x := by
  unfold crI_y crI_th
  rw [← crI_v1, ite_eq_left rfl]; congr 1; ring

lemma crI_y_lt (x : norm_Site 4 M) : crI_y ν a x < M := ZMod.val_lt _

lemma crI_y_ne {μ : Fin 4} (h : μ ≠ ν) (x : norm_Site 4 M) : crI_y ν a (x + Pi.single μ 1) = crI_y ν a x := by
  unfold crI_y
  rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero]

lemma crI_y_eq (x : norm_Site 4 M) : crI_y ν a (x + Pi.single ν 1) = if crI_y ν a x + 1 < M then crI_y ν a x + 1 else 0 := by
  unfold crI_y
  rw [← crI_v2, Pi.add_apply, Pi.single_eq_same]; congr 1; ring

lemma crI_inj {x z : norm_Site 4 M} (h : crI_y ν a x = crI_y ν a z) (k : ∀ i, i ≠ ν → x i = z i) : x = z := by
  funext i
  by_cases j : i = ν
  · subst j
    have := ZMod.val_injective M h
    linear_combination this
  · exact k i j

lemma crI_th_th (x : norm_Site 4 M) : crI_th ν a (crI_th ν a x) = x := by
  funext i; unfold crI_th
  by_cases j : i = ν
  · simp only [ite_eq_left j]; ring
  · simp only [ite_eq_right j]

lemma crI_th_ne {μ : Fin 4} (h : μ ≠ ν) (x : norm_Site 4 M) : crI_th ν a (x + Pi.single μ 1) = crI_th ν a x + Pi.single μ 1 := by
  funext i; unfold crI_th
  by_cases j : i = ν
  · subst j; simp only [ite_eq_left, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero]
  · simp only [ite_eq_right j, Pi.add_apply]

lemma crI_th_eq (x : norm_Site 4 M) : crI_th ν a (x + Pi.single ν 1) + Pi.single ν 1 = crI_th ν a x := by
  funext i; unfold crI_th
  by_cases j : i = ν
  · subst j; simp only [ite_eq_left, Pi.add_apply, Pi.single_eq_same]; ring
  · simp only [ite_eq_right j, Pi.add_apply, Pi.single_eq_of_ne j, add_zero]

lemma crI_th_fix {x : norm_Site 4 M} (h : 2 * crI_y ν a x + 1 = M) : crI_th ν a x = x :=
  crI_inj ν a (by rw [crI_y_th]; omega) fun i hi => by unfold crI_th; rw [ite_eq_right hi]

/-- The bond `b = (x, μ)` from `x` to `x + e_μ`. -/
def crI_s (b : norm_Site 4 M × Fin 4) : norm_Site 4 M := b.1
def crI_t (b : norm_Site 4 M × Fin 4) : norm_Site 4 M := b.1 + Pi.single b.2 1
def crI_ta (b : norm_Site 4 M × Fin 4) : norm_Site 4 M × Fin 4 := (if b.2 = ν then crI_th ν a (b.1 + Pi.single ν 1) else crI_th ν a b.1, b.2)
noncomputable def crI_l (b : norm_Site 4 M × Fin 4) : ℝ :=
  if b.2 = ν then (if 2 * crI_y ν a b.1 + 3 ≤ M then 1 else 0) else if 2 * crI_y ν a b.1 + 1 < M then 1 else if 2 * crI_y ν a b.1 + 1 = M then 1 / 2 else 0

theorem crI_tor (hM : 2 ≤ M) : crI_Refl (crI_s (M := M)) crI_t (crI_th ν a) (fun x => 2 * crI_y ν a x + 1 < M) (crI_ta ν a) (fun b => if b.2 = ν then -1 else 1) (crI_l ν a)
    (fun b => b.2 = ν ∧ (crI_y ν a b.1 + 1 = M ∨ 2 * crI_y ν a b.1 + 2 = M)) where
  inv := crI_th_th ν a
  dis x h := by have := crI_y_lt ν a x; rw [crI_y_th]; omega
  fix x h k := by have := crI_y_lt ν a x; rw [crI_y_th] at k; exact crI_th_fix ν a (by omega)
  tinv := by
    rintro ⟨x, μ⟩
    unfold crI_ta
    by_cases h : μ = ν
    · subst h; simp only [ite_eq_left]; rw [crI_th_eq, crI_th_th]
    · simp only [ite_eq_right h]; rw [crI_th_th]
  sq b := by split_ifs <;> norm_num
  sτ b := rfl
  grad := by
    rintro ⟨x, μ⟩ φ
    unfold crI_ta crI_t crI_s
    by_cases h : μ = ν
    · subst h; simp only [ite_eq_left]; rw [crI_th_eq]; ring
    · simp only [ite_eq_right h]; rw [crI_th_ne ν a h]; ring
  l0 b := by unfold crI_l; split_ifs <;> norm_num
  part := by
    rintro ⟨x, μ⟩
    have k := crI_y_lt ν a x
    unfold crI_ta crI_l
    by_cases h : μ = ν
    · subst h
      simp only [ite_eq_left, true_and, crI_y_th, crI_y_eq]
      rcases lt_trichotomy (2 * crI_y μ a x + 2) M with j | j | j
      · right
        refine ⟨by omega, ?_⟩
        rw [ite_eq_left (by omega : crI_y μ a x + 1 < M), ite_eq_left (by omega : 2 * crI_y μ a x + 3 ≤ M), ite_eq_right (by omega), add_zero]
      · left
        refine ⟨by omega, ite_eq_right (by omega), ?_⟩
        rw [ite_eq_left (by omega : crI_y μ a x + 1 < M), ite_eq_right (by omega)]
      · by_cases i : crI_y μ a x + 1 = M
        · left
          refine ⟨by omega, ite_eq_right (by omega), ?_⟩
          rw [ite_eq_right (by omega : ¬ crI_y μ a x + 1 < M), ite_eq_right (by omega)]
        · right
          refine ⟨by omega, ?_⟩
          rw [ite_eq_left (by omega : crI_y μ a x + 1 < M), ite_eq_right (by omega : ¬ 2 * crI_y μ a x + 3 ≤ M), ite_eq_left (by omega), zero_add]
    · right
      refine ⟨fun i => h i.1, ?_⟩
      simp only [ite_eq_right h, crI_y_th]
      rcases lt_trichotomy (2 * crI_y ν a x + 1) M with j | j | j
      · rw [ite_eq_left j, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (by omega), ite_eq_left j, ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
  sl := by
    rintro ⟨x, μ⟩ hl
    have k := crI_y_lt ν a x
    have key : ∀ z, 2 * crI_y ν a z + 1 ≤ M → 2 * crI_y ν a z + 1 < M ∨ crI_th ν a z = z := fun z hz => (lt_or_eq_of_le hz).imp_right (crI_th_fix ν a)
    unfold crI_l at hl
    unfold crI_s crI_t
    by_cases h : μ = ν
    · subst h
      simp only [ite_eq_left] at hl
      have j : 2 * crI_y μ a x + 3 ≤ M := by by_contra i; exact hl (ite_eq_right i)
      refine ⟨key _ (by dsimp only; omega), key _ ?_⟩
      dsimp only
      rw [crI_y_eq, ite_eq_left (by omega)]; omega
    · simp only [ite_eq_right h] at hl
      have j : 2 * crI_y ν a x + 1 ≤ M := by by_contra i; exact hl (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      refine ⟨key _ j, key _ ?_⟩
      dsimp only
      rw [crI_y_ne ν a h]; exact j
  both := by
    rintro ⟨x, μ⟩ h1 h2
    have k := crI_y_lt ν a x
    unfold crI_l at h1 h2
    unfold crI_ta at h2 ⊢
    by_cases h : μ = ν
    · subst h
      simp only [ite_eq_left, crI_y_th, crI_y_eq] at h1 h2
      have j : 2 * crI_y μ a x + 3 ≤ M := by by_contra i; exact h1 (ite_eq_right i)
      rw [ite_eq_left (by omega : crI_y μ a x + 1 < M)] at h2
      exact absurd (ite_eq_right (by omega)) h2
    · simp only [ite_eq_right h, crI_y_th] at h1 h2 ⊢
      have j : 2 * crI_y ν a x + 1 ≤ M := by by_contra i; exact h1 (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      have j' : 2 * (M - 1 - crI_y ν a x) + 1 ≤ M := by by_contra i; exact h2 (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      rw [crI_th_fix ν a (by omega)]
      exact ⟨rfl, trivial⟩
  cr := by
    rintro ⟨x, μ⟩ ⟨h, c⟩
    have k := crI_y_lt ν a x
    dsimp only at h c
    subst h
    unfold crI_s crI_t
    dsimp only
    constructor
    · refine crI_inj μ a ?_ fun i hi => ?_
      · rw [crI_y_th, crI_y_eq]; split_ifs <;> omega
      · unfold crI_th; rw [ite_eq_right hi, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    · rw [crI_y_eq]; split_ifs <;> omega

/-- **Gaussian domination on the torus**, for every side, every finite single-site measure and arbitrary sources on the bonds. -/
theorem crI_dom_tor {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hM : 2 ≤ M) (h : norm_Site 4 M × Fin 4 → ℝ) :
    crI_Z ρ (crI_s (M := M)) crI_t h ≤ crI_Z ρ (crI_s (M := M)) crI_t 0 :=
  crI_dom (fun b => ⟨_, _, _, _, _, _, crI_tor b.2 (b.1 b.2) hM, rfl, Or.inl (by
    unfold crI_y
    rw [show b.1 b.2 - b.1 b.2 - 1 = -1 - (0 : ZMod M) by ring, crI_v1, ZMod.val_zero]; omega)⟩) h
end Rg
