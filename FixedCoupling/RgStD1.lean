import FixedCoupling.RgStSpec9
import FixedCoupling.RgStSane
/-!
# Package 4, part 1: linear forms, the monomials as products of two linear forms, their Taylor norms
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section form
variable {M : ℕ} [NeZero M]
local notation "Fd" => norm_Site 4 M → ℝ

/-- Taylor norm of a linear form plus a number. -/
theorem stD_T_lin (p : Seminorm ℝ Fd) (l : Fd →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) (hl : ∀ f, |l f| ≤ a * p f) (s : ℝ) (φ : Fd) :
    ContDiff ℝ ∞ (fun ψ : Fd => ((l ψ + s : ℝ) : ℂ)) ∧
    norm_T p (fun ψ : Fd => ((l ψ + s : ℝ) : ℂ)) φ ≤ ENNReal.ofReal (|l φ + s| + a) := by
  let l' : Fd →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  let ev : Fd →L[ℝ] ℂ := Complex.ofRealCLM.comp l'
  have hF : (fun ψ : Fd => ((l ψ + s : ℝ) : ℂ)) = fun ψ => ev ψ + (s : ℂ) := by
    funext ψ; simp [ev, l']
  have hd : fderiv ℝ (fun ψ : Fd => ((l ψ + s : ℝ) : ℂ)) = fun _ => ev := by
    rw [hF]; funext ψ
    rw [fderiv_add_const]; exact ev.fderiv
  refine ⟨by rw [hF]; exact ev.contDiff.add contDiff_const, ?_⟩
  rw [norm_T_eq_add, tsum_eq_single 0]
  · rw [ENNReal.ofReal_add (abs_nonneg _) ha]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_A]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
      refine norm_D_le fun f hf => ?_
      rw [iteratedFDeriv_one_apply, hd]
      have h2 : ‖ev (f 0)‖ ≤ a := by
        have e : ‖ev (f 0)‖ = |l (f 0)| := by simp [ev, l']
        rw [e]
        exact (hl _).trans (mul_le_of_le_one_right ha (hf 0))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h2
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [norm_A]
    have : norm_D p (fun ψ : Fd => ((l ψ + s : ℝ) : ℂ)) (n.succ + 1) φ = 0 := by
      refine le_antisymm (norm_D_le fun f _ => ?_) zero_le
      rw [iteratedFDeriv_succ_apply_right, hd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
    rw [this, mul_zero]

/-- A form that vanishes on functions vanishing on `Y` is bounded by the norm on `Y`. -/
theorem stD_lin_Y {h R : ℝ≥0} {P : ℕ} {Y : Set (norm_Site 4 M)} (l : Fd →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ f, |l f| ≤ a * norm_Phi h R P f) (hY : ∀ f, (∀ x ∈ Y, f x = 0) → l f = 0) (f : Fd) :
    |l f| ≤ a * norm_PhiY h R P Y f := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simpa using hl f
  rw [← div_le_iff₀' ha']
  refine norm_le_inf _ _ f fun w hw => ?_
  rw [div_le_iff₀' ha']
  have := hl (f + w)
  rwa [map_add, hY w hw, add_zero] at this

/-! ### The forms -/
/-- Evaluation. -/
def stD_P (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ := LinearMap.proj x
/-- Difference in the direction `±e_μ`. -/
def stD_F (μ : Fin 4) (s : Bool) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ :=
  stD_P (if s then x + Pi.single μ 1 else x - Pi.single μ 1) - stD_P x
noncomputable def stD_D (μ : Fin 4) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (stD_P (x + Pi.single μ 1) - stD_P (x - Pi.single μ 1))
def stD_L (μ : Fin 4) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ :=
  stD_P (x + Pi.single μ 1) + stD_P (x - Pi.single μ 1) - (2 : ℝ) • stD_P x
noncomputable def stD_DD (μ ν : Fin 4) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (stD_D ν (x + Pi.single μ 1) - stD_D ν (x - Pi.single μ 1))

omit [NeZero M] in
theorem stD_F_eq (μ : Fin 4) (s : Bool) (x : norm_Site 4 M) (f : Fd) : stD_F μ s x f = norm_diff (μ, s) f x := by
  cases s
  · simp only [stD_F, stD_P, norm_diff, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ite_false,
      Pi.single_neg, sub_eq_add_neg]
    rfl
  · simp only [stD_F, stD_P, norm_diff, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk, ite_true]

theorem stD_word1 {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (f : Fd) (e : Fin 4 × Bool) (x : norm_Site 4 M) :
    |norm_diff e f x| ≤ h / R * norm_Phi h R P f := by
  have h1 := (norm_Phi_le_iff hh f (apply_nonneg (norm_Phi h R P) f)).1 le_rfl 1 (by omega) (fun _ => e) x
  have hR' : (0:ℝ) < R := by positivity
  simp only [norm_diffs, List.ofFn_succ, List.ofFn_zero, List.foldr, LinearMap.comp_apply, LinearMap.id_apply, pow_one] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hR']; linarith
theorem stD_word2 {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (f : Fd) (e e' : Fin 4 × Bool) (x : norm_Site 4 M) :
    |norm_diff e (norm_diff e' f) x| ≤ h / R ^ 2 * norm_Phi h R P f := by
  have h1 := (norm_Phi_le_iff hh f (apply_nonneg (norm_Phi h R P) f)).1 le_rfl 2 hP ![e, e'] x
  have hR' : (0:ℝ) < R := by positivity
  simp only [norm_diffs, List.ofFn_succ, List.ofFn_zero, List.foldr, LinearMap.comp_apply, LinearMap.id_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

theorem stD_P_le {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (x : norm_Site 4 M) (f : Fd) : |stD_P x f| ≤ h * norm_Phi h R P f := norm_abs_le_Phi hh P f x
theorem stD_F_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (μ s) (x : norm_Site 4 M) (f : Fd) :
    |stD_F μ s x f| ≤ h / R * norm_Phi h R P f := by rw [stD_F_eq]; exact stD_word1 hh hR hP f _ x
omit [NeZero M] in
theorem stD_D_eq (μ : Fin 4) (x : norm_Site 4 M) (f : Fd) : stD_D μ x f = (norm_diff (μ, true) f x - norm_diff (μ, false) f x) / 2 := by
  rw [← stD_F_eq, ← stD_F_eq]; simp [stD_F, stD_D, stD_P]; ring
theorem stD_D_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (μ) (x : norm_Site 4 M) (f : Fd) :
    |stD_D μ x f| ≤ h / R * norm_Phi h R P f := by
  rw [stD_D_eq]
  have a := abs_le.1 (stD_word1 hh hR hP f (μ, true) x)
  have b := abs_le.1 (stD_word1 hh hR hP f (μ, false) x)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
omit [NeZero M] in
theorem stD_L_eq (μ : Fin 4) (x : norm_Site 4 M) (f : Fd) : stD_L μ x f = -norm_diff (μ, true) (norm_diff (μ, false) f) x := by
  have e : ∀ g : Fd, norm_diff (μ, true) g x = g (x + Pi.single μ 1) - g x := fun g => by simp [norm_diff]
  rw [e, ← stD_F_eq, ← stD_F_eq]; simp [stD_F, stD_L, stD_P]; ring
theorem stD_L_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (μ) (x : norm_Site 4 M) (f : Fd) :
    |stD_L μ x f| ≤ h / R ^ 2 * norm_Phi h R P f := by
  rw [stD_L_eq, abs_neg]; exact stD_word2 hh hR hP f _ _ x
omit [NeZero M] in
theorem stD_DD_eq (μ ν : Fin 4) (x : norm_Site 4 M) (f : Fd) : stD_DD μ ν x f =
    (norm_diff (μ, true) (norm_diff (ν, true) f) x - norm_diff (μ, true) (norm_diff (ν, false) f) x -
      norm_diff (μ, false) (norm_diff (ν, true) f) x + norm_diff (μ, false) (norm_diff (ν, false) f) x) / 4 := by
  have e : ∀ g : Fd, norm_diff (μ, true) g x = g (x + Pi.single μ 1) - g x := fun g => by simp [norm_diff]
  have e' : ∀ g : Fd, norm_diff (μ, false) g x = g (x - Pi.single μ 1) - g x := fun g => by simp [norm_diff, sub_eq_add_neg, Pi.single_neg]
  rw [e, e, e', e']
  simp only [stD_DD, LinearMap.smul_apply, LinearMap.sub_apply, stD_D_eq, smul_eq_mul]; ring
theorem stD_DD_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (μ ν) (x : norm_Site 4 M) (f : Fd) :
    |stD_DD μ ν x f| ≤ h / R ^ 2 * norm_Phi h R P f := by
  rw [stD_DD_eq]
  have a := abs_le.1 (stD_word2 hh hR hP f (μ, true) (ν, true) x)
  have b := abs_le.1 (stD_word2 hh hR hP f (μ, true) (ν, false) x)
  have c := abs_le.1 (stD_word2 hh hR hP f (μ, false) (ν, true) x)
  have d := abs_le.1 (stD_word2 hh hR hP f (μ, false) (ν, false) x)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-! ### Monomials with two fields -/
/-- First and second form; two terms (`k`), for the average over `±` in the squared differences. -/
noncomputable def stD_l1 (S : sY_Idx 4) (k : Bool) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ := match S with
  | two => stD_P x | d1 _ => stD_P x | dd _ => stD_P x
  | gg p => if p.1.1 = p.1.2 then stD_F p.1.1 k x else stD_D p.1.1 x
  | _ => 0
noncomputable def stD_l2 (S : sY_Idx 4) (k : Bool) (x : norm_Site 4 M) : Fd →ₗ[ℝ] ℝ := match S with
  | two => stD_P x | d1 μ => stD_D μ x
  | dd p => if p.1.1 = p.1.2 then stD_L p.1.1 x else stD_DD p.1.1 p.1.2 x
  | gg p => if p.1.1 = p.1.2 then stD_F p.1.1 k x else stD_D p.1.2 x
  | _ => 0
/-- The number of differences in the first and in the second form. -/
def stD_q1 : sY_Idx 4 → ℕ | gg _ => 1 | _ => 0
def stD_q2 : sY_Idx 4 → ℕ | d1 _ => 1 | dd _ => 2 | gg _ => 1 | _ => 0
theorem stD_q (S : sY_Idx 4) : stD_q1 S + stD_q2 S = sY_dif S := by cases S <;> rfl

omit [NeZero M] in
theorem stD_mon (S : sY_Idx 4) (h1 : S ≠ one) (h4 : S ≠ four) (x : norm_Site 4 M) (f : Fd) :
    st_mon S f x = (stD_l1 S true x f * stD_l2 S true x f + stD_l1 S false x f * stD_l2 S false x f) / 2 := by
  have eP : ∀ y, stD_P y f = f y := fun y => rfl
  have eD : ∀ μ y, stD_D μ y f = st_D μ f y := fun μ y => by simp [stD_D, st_D, stD_P]; ring
  have eL : ∀ μ, stD_L μ x f = st_L μ f x := fun μ => by simp [stD_L, st_L, stD_P]
  have eDD : ∀ μ ν, stD_DD μ ν x f = st_D μ (st_D ν f) x := fun μ ν => by
    rw [stD_DD, LinearMap.smul_apply, LinearMap.sub_apply, eD, eD]; simp [st_D]; ring
  cases S with
  | one => exact absurd rfl h1
  | four => exact absurd rfl h4
  | two => simp only [stD_l1, stD_l2, st_mon, eP]; ring
  | d1 μ => simp only [stD_l1, stD_l2, st_mon, eP, eD]; ring
  | dd p => simp only [stD_l1, stD_l2, st_mon, eP]; split_ifs
            · rw [eL]; ring
            · rw [eDD]; ring
  | gg p => simp only [stD_l1, stD_l2, st_mon]; split_ifs
            · simp only [stD_F, LinearMap.sub_apply, eP, ite_true, Bool.false_eq_true, ite_false]; ring
            · rw [eD, eD]; ring

theorem stD_l1_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (S k) (x : norm_Site 4 M) (f : Fd) :
    |stD_l1 S k x f| ≤ h / R ^ stD_q1 S * norm_Phi h R P f := by
  have h0 : 0 ≤ (h : ℝ) * norm_Phi h R P f := by positivity
  cases S with
  | one => simpa [stD_l1, stD_q1] using h0
  | four => simpa [stD_l1, stD_q1] using h0
  | two => simpa [stD_l1, stD_q1] using stD_P_le hh P x f
  | d1 μ => simpa [stD_l1, stD_q1] using stD_P_le hh P x f
  | dd p => simpa [stD_l1, stD_q1] using stD_P_le hh P x f
  | gg p => simp only [stD_l1, stD_q1, pow_one]; split_ifs
            · exact stD_F_le hh hR hP _ _ x f
            · exact stD_D_le hh hR hP _ x f
theorem stD_l2_le {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (S k) (x : norm_Site 4 M) (f : Fd) :
    |stD_l2 S k x f| ≤ h / R ^ stD_q2 S * norm_Phi h R P f := by
  have h0 : 0 ≤ (h : ℝ) * norm_Phi h R P f := by positivity
  cases S with
  | one => simpa [stD_l2, stD_q2] using h0
  | four => simpa [stD_l2, stD_q2] using h0
  | two => simpa [stD_l2, stD_q2] using stD_P_le hh P x f
  | d1 μ => simpa [stD_l2, stD_q2] using stD_D_le hh hR hP μ x f
  | dd p => simp only [stD_l2, stD_q2]; split_ifs
            · exact stD_L_le hh hR hP _ x f
            · exact stD_DD_le hh hR hP _ _ x f
  | gg p => simp only [stD_l2, stD_q2, pow_one]; split_ifs
            · exact stD_F_le hh hR hP _ _ x f
            · exact stD_D_le hh hR hP _ x f

/-- The sites on which the monomials at `x` depend. -/
def stD_near (x : norm_Site 4 M) : Set (norm_Site 4 M) := {y | ∃ z : Fin 4 → ℤ, (∀ i, |z i| ≤ 1) ∧ y = fun i => x i + (z i : ZMod M)}
omit [NeZero M] in
theorem stD_near_self (x : norm_Site 4 M) : x ∈ stD_near x := ⟨0, by simp, by funext i; simp⟩
omit [NeZero M] in
theorem stD_near_add (x : norm_Site 4 M) (μ) : x + Pi.single μ 1 ∈ stD_near x ∧ x - Pi.single μ 1 ∈ stD_near x := by
  constructor
  · refine ⟨Pi.single μ 1, fun i => ?_, ?_⟩
    · by_cases h : i = μ
      · subst h; simp
      · simp [h]
    · funext i; by_cases h : i = μ
      · subst h; simp
      · simp [h]
  · refine ⟨Pi.single μ (-1), fun i => ?_, ?_⟩
    · by_cases h : i = μ
      · subst h; simp
      · simp [h]
    · funext i; by_cases h : i = μ
      · subst h; simp [sub_eq_add_neg]
      · simp [h]
omit [NeZero M] in
theorem stD_near_two (x : norm_Site 4 M) {μ ν : Fin 4} (hn : μ ≠ ν) (s t : ℤ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (x + Pi.single μ (s : ZMod M) + Pi.single ν (t : ZMod M) : norm_Site 4 M) ∈ stD_near x := by
  refine ⟨fun i => if i = μ then s else if i = ν then t else 0, fun i => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp [*]
  · funext i; by_cases h : i = μ
    · subst h; simp [hn]
    · by_cases h' : i = ν
      · subst h'; simp [h]
      · simp [h, h']

omit [NeZero M] in
private theorem stD_van_DD {Y : Set (norm_Site 4 M)} {x : norm_Site 4 M} (hY : stD_near x ⊆ Y) {μ ν : Fin 4} (hn : μ ≠ ν) (f : Fd)
    (hf : ∀ x ∈ Y, f x = 0) : stD_DD μ ν x f = 0 := by
  have a := hf _ (hY (stD_near_two x hn 1 1 (by simp) (by simp)))
  have b := hf _ (hY (stD_near_two x hn 1 (-1) (by simp) (by simp)))
  have c := hf _ (hY (stD_near_two x hn (-1) 1 (by simp) (by simp)))
  have d := hf _ (hY (stD_near_two x hn (-1) (-1) (by simp) (by simp)))
  simp only [Int.cast_one, Int.cast_neg, Pi.single_neg, ← sub_eq_add_neg] at a b c d
  simp [stD_DD, stD_D, stD_P, a, b, c, d]

omit [NeZero M] in
theorem stD_l_van {Y : Set (norm_Site 4 M)} {x : norm_Site 4 M} (hY : stD_near x ⊆ Y) (S : sY_Idx 4) (k) (f : Fd) (hf : ∀ x ∈ Y, f x = 0) :
    stD_l1 S k x f = 0 ∧ stD_l2 S k x f = 0 := by
  have a := hf _ (hY (stD_near_self x))
  have b := fun μ => hf _ (hY (stD_near_add x μ).1)
  have c := fun μ => hf _ (hY (stD_near_add x μ).2)
  have hF : ∀ μ s, stD_F μ s x f = 0 := fun μ s => by cases s <;> simp [stD_F, stD_P, a, b, c]
  have hD : ∀ μ, stD_D μ x f = 0 := fun μ => by simp [stD_D, stD_P, b, c]
  cases S with
  | one => simp [stD_l1, stD_l2]
  | four => simp [stD_l1, stD_l2]
  | two => simp [stD_l1, stD_l2, stD_P, a]
  | d1 μ => simp [stD_l1, stD_l2, stD_P, a, hD]
  | dd p => refine ⟨by simp [stD_l1, stD_P, a], ?_⟩
            simp only [stD_l2]; split_ifs with h
            · simp [stD_L, stD_P, a, b, c]
            · exact stD_van_DD hY h f hf
  | gg p => simp only [stD_l1, stD_l2]; split_ifs <;> simp [hF, hD]

/-- The forms bounded by the norm on `Y`. -/
theorem stD_l_Y {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) {Y : Set (norm_Site 4 M)} {x : norm_Site 4 M} (hY : stD_near x ⊆ Y)
    (S k) (f : Fd) : |stD_l1 S k x f| ≤ h / R ^ stD_q1 S * norm_PhiY h R P Y f ∧ |stD_l2 S k x f| ≤ h / R ^ stD_q2 S * norm_PhiY h R P Y f :=
  ⟨stD_lin_Y _ (by positivity) (stD_l1_le hh hR hP S k x) (fun f hf => (stD_l_van hY S k f hf).1) f,
    stD_lin_Y _ (by positivity) (stD_l2_le hh hR hP S k x) (fun f hf => (stD_l_van hY S k f hf).2) f⟩
end form
end Rg
