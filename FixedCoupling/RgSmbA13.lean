import FixedCoupling.RgSmbA12
import FixedCoupling.RgShDef3
import FixedCoupling.RgCrT12
/-!
# P4, part 13: the derivative of the monomials and of `V₁`
-/
open MeasureTheory Filter Topology Finset
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {M : ℕ} [NeZero M]

/-- Differences up to the order 2 at one place. -/
structure smb_B3 (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) (A s : ℝ) : Prop where
  z : |f x| ≤ A
  o : ∀ e, |norm_diff e f x| ≤ A / s
  t : ∀ e e', |norm_diff e (norm_diff e' f) x| ≤ A / s ^ 2

lemma smb_B3_of {f : norm_Site 4 M → ℝ} {x : norm_Site 4 M} {A s : ℝ} {P : ℕ} (s0 : 0 < s) (P2 : 2 ≤ P) (h : ∀ n ≤ P, ∀ w : Fin n → Fin 4 × Bool, s ^ n * |norm_diffs w f x| ≤ A) : smb_B3 f x A s where
  z := by simpa [norm_diffs] using h 0 (by omega) Fin.elim0
  o e := by
    have := h 1 (by omega) ![e]
    rw [le_div_iff₀ s0, mul_comm]; simpa [norm_diffs] using this
  t e e' := by
    have := h 2 (by omega) ![e, e']
    rw [le_div_iff₀ (by positivity), mul_comm]; simpa [norm_diffs] using this

lemma smb_D_eq (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : st_D μ f x = (norm_diff (μ, true) f x - norm_diff (μ, false) f x) / 2 := by
  change _ = ((f (x + Pi.single μ (if true then 1 else -1)) - f x) - (f (x + Pi.single μ (if false then 1 else -1)) - f x)) / 2
  unfold st_D; rw [ite_eq_left rfl, ite_eq_right (by decide), Pi.single_neg, ← sub_eq_add_neg]; ring
lemma smb_L_eq (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : st_L μ f x = -norm_diff (μ, true) (norm_diff (μ, false) f) x := by
  change _ = -((f (x + Pi.single μ (if true then 1 else -1) + Pi.single μ (if false then 1 else -1)) - f (x + Pi.single μ (if true then 1 else -1))) - (f (x + Pi.single μ (if false then 1 else -1)) - f x))
  unfold st_L; rw [ite_eq_left rfl, ite_eq_right (by decide), Pi.single_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_cancel_right]; ring
lemma smb_D2_eq (μ ν : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : st_D μ (st_D ν f) x =
    (norm_diff (μ, true) (norm_diff (ν, true) f) x - norm_diff (μ, true) (norm_diff (ν, false) f) x - norm_diff (μ, false) (norm_diff (ν, true) f) x + norm_diff (μ, false) (norm_diff (ν, false) f) x) / 4 := by
  rw [smb_D_eq]
  have : ∀ e : Fin 4 × Bool, norm_diff e (st_D ν f) x = (norm_diff e (norm_diff (ν, true) f) x - norm_diff e (norm_diff (ν, false) f) x) / 2 := fun e => by
    change st_D ν f (x + Pi.single e.1 (if e.2 then 1 else -1)) - st_D ν f x = _
    rw [smb_D_eq, smb_D_eq]
    change _ = ((norm_diff (ν, true) f (x + Pi.single e.1 (if e.2 then 1 else -1)) - norm_diff (ν, true) f x) - (norm_diff (ν, false) f (x + Pi.single e.1 (if e.2 then 1 else -1)) - norm_diff (ν, false) f x)) / 2
    ring
  rw [this, this]; ring

/-- The second factor of `dd p`. -/
noncomputable def smb_D2 (p : sY_Pr 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : ℝ := if p.1.1 = p.1.2 then st_L p.1.1 f x else st_D p.1.1 (st_D p.1.2 f) x

variable {f f' : norm_Site 4 M → ℝ} {x : norm_Site 4 M} {A A' s : ℝ}
lemma smb_B3.D (h : smb_B3 f x A s) (μ : Fin 4) : |st_D μ f x| ≤ A / s := by
  rw [smb_D_eq, abs_le]
  have h1 := abs_le.1 (h.o (μ, true)); have h2 := abs_le.1 (h.o (μ, false))
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
lemma smb_B3.D2 (h : smb_B3 f x A s) (p : sY_Pr 4) : |smb_D2 p f x| ≤ A / s ^ 2 := by
  unfold smb_D2
  split_ifs
  · rw [smb_L_eq, abs_neg]; exact h.t _ _
  · rw [smb_D2_eq, abs_le]
    have h1 := fun e e' => abs_le.1 (h.t e e')
    constructor <;> linarith [(h1 (p.1.1, true) (p.1.2, true)).1, (h1 (p.1.1, true) (p.1.2, true)).2, (h1 (p.1.1, true) (p.1.2, false)).1, (h1 (p.1.1, true) (p.1.2, false)).2,
      (h1 (p.1.1, false) (p.1.2, true)).1, (h1 (p.1.1, false) (p.1.2, true)).2, (h1 (p.1.1, false) (p.1.2, false)).1, (h1 (p.1.1, false) (p.1.2, false)).2]

/-- The derivative of a monomial in the direction `f`. -/
noncomputable def smb_dm : sY_Idx 4 → (norm_Site 4 M → ℝ) → (norm_Site 4 M → ℝ) → norm_Site 4 M → ℝ
  | one, _, _, _ => 0
  | two, χ, f, x => 2 * χ x * f x
  | four, χ, f, x => 4 * χ x ^ 3 * f x
  | d1 μ, χ, f, x => f x * st_D μ χ x + χ x * st_D μ f x
  | dd p, χ, f, x => f x * smb_D2 p χ x + χ x * smb_D2 p f x
  | gg p, χ, f, x => if p.1.1 = p.1.2 then
      norm_diff (p.1.1, true) χ x * norm_diff (p.1.1, true) f x + norm_diff (p.1.1, false) χ x * norm_diff (p.1.1, false) f x
      else st_D p.1.1 f x * st_D p.1.2 χ x + st_D p.1.1 χ x * st_D p.1.2 f x

lemma smb_ln (c d : ℝ) : HasDerivAt (fun τ : ℝ => c + τ * d) d 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c

lemma smb_mon_der (S : sY_Idx 4) (χ f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : HasDerivAt (fun τ : ℝ => st_mon S (χ + τ • f) x) (smb_dm S χ f x) 0 := by
  have l0 : ∀ y τ, (χ + τ • f) y = χ y + τ * f y := fun y τ => rfl
  have lD : ∀ μ (τ : ℝ), st_D μ (χ + τ • f) x = st_D μ χ x + τ * st_D μ f x := fun μ τ => by unfold st_D; simp only [l0]; ring
  have lD2 : ∀ p (τ : ℝ), smb_D2 p (χ + τ • f) x = smb_D2 p χ x + τ * smb_D2 p f x := fun p τ => by
    unfold smb_D2 st_L st_D; split_ifs <;> simp only [l0] <;> ring
  cases S with
  | one => exact hasDerivAt_const _ _
  | two => 
    have := (smb_ln (χ x) (f x)).pow 2
    refine (this.congr_deriv ?_); simp [smb_dm]
  | four =>
    have := (smb_ln (χ x) (f x)).pow 4
    refine (this.congr_deriv ?_); simp [smb_dm]
  | d1 μ =>
    have := (smb_ln (χ x) (f x)).mul (smb_ln (st_D μ χ x) (st_D μ f x))
    refine (this.congr_deriv (by simp [smb_dm])).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    change (χ + τ • f) x * st_D μ (χ + τ • f) x = _
    rw [lD]; rfl
  | dd p =>
    have := (smb_ln (χ x) (f x)).mul (smb_ln (smb_D2 p χ x) (smb_D2 p f x))
    refine (this.congr_deriv (by simp [smb_dm])).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    change (χ + τ • f) x * smb_D2 p (χ + τ • f) x = _
    rw [lD2]; rfl
  | gg p =>
    by_cases hp : p.1.1 = p.1.2
    · have := (((smb_ln (χ (x + Pi.single p.1.1 1) - χ x) (f (x + Pi.single p.1.1 1) - f x)).pow 2).add ((smb_ln (χ (x - Pi.single p.1.1 1) - χ x) (f (x - Pi.single p.1.1 1) - f x)).pow 2)).div_const 2
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      · have e1 : ∀ g : norm_Site 4 M → ℝ, norm_diff (p.1.1, true) g x = g (x + Pi.single p.1.1 1) - g x := fun g => rfl
        have e2 : ∀ g : norm_Site 4 M → ℝ, norm_diff (p.1.1, false) g x = g (x - Pi.single p.1.1 1) - g x := fun g => by
          change g (x + Pi.single p.1.1 (-1)) - g x = _; rw [Pi.single_neg, ← sub_eq_add_neg]
        simp only [smb_dm, hp, ite_true, e1, e2]
        simp only [← hp, e1, e2]; simp; ring
      · unfold st_mon; dsimp only; rw [ite_eq_left hp]; simp only [l0]
        change _ = ((χ (x + Pi.single p.1.1 1) - χ x + τ * (f (x + Pi.single p.1.1 1) - f x)) ^ 2 + (χ (x - Pi.single p.1.1 1) - χ x + τ * (f (x - Pi.single p.1.1 1) - f x)) ^ 2) / 2
        ring
    · have := (smb_ln (st_D p.1.1 χ x) (st_D p.1.1 f x)).mul (smb_ln (st_D p.1.2 χ x) (st_D p.1.2 f x))
      refine (this.congr_deriv (by simp [smb_dm, hp])).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      unfold st_mon; dsimp only; rw [ite_eq_right hp, lD, lD]; rfl

/-- The bounds of the derivatives. -/
lemma smb_dm_le (s1 : 1 ≤ s) (h : smb_B3 f x A s) (h' : smb_B3 f' x A' s) : (|smb_dm two f f' x| ≤ 2 * (A * A')) ∧ (|smb_dm four f f' x| ≤ 4 * (A ^ 3 * A')) ∧ (∀ μ, |smb_dm (d1 μ) f f' x| ≤ 2 * (A * A') / s) ∧
    (∀ p, |smb_dm (dd p) f f' x| ≤ 2 * (A * A') / s ^ 2) ∧ (∀ p, |smb_dm (gg p) f f' x| ≤ 2 * (A * A') / s ^ 2) := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans h.z
  have A0' : 0 ≤ A' := (abs_nonneg _).trans h'.z
  have s0 : 0 < s := by linarith
  have m : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun hu hv => by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  refine ⟨?_, ?_, fun μ => ?_, fun p => ?_, fun p => ?_⟩
  · dsimp only [smb_dm]; rw [mul_assoc, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (m h.z h'.z) two_pos.le
  · dsimp only [smb_dm]; rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine mul_le_mul_of_nonneg_left (m ?_ h'.z) (by norm_num)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h.z 3
  · dsimp only [smb_dm]
    refine (abs_add_le _ _).trans ((add_le_add (m h'.z (h.D μ)) (m h.z (h'.D μ))).trans (le_of_eq ?_)); ring
  · dsimp only [smb_dm]
    refine (abs_add_le _ _).trans ((add_le_add (m h'.z (h.D2 p)) (m h.z (h'.D2 p))).trans (le_of_eq ?_)); ring
  · dsimp only [smb_dm]
    split_ifs
    · refine (abs_add_le _ _).trans ((add_le_add (m (h.o _) (h'.o _)) (m (h.o _) (h'.o _))).trans (le_of_eq ?_)); field_simp; ring
    · refine (abs_add_le _ _).trans ((add_le_add (m (h'.D _) (h.D _)) (m (h.D _) (h'.D _))).trans (le_of_eq ?_)); field_simp; ring
end

/-- The derivative of `V₁`. -/
lemma smb_V1_der (E : fl_Par) (m : ℕ) (V : E.Pot) (χ f : E.Fld) : Differentiable ℝ (sh_V1 E m V) ∧ fderiv ℝ (sh_V1 E m V) χ f = ∑ x, ∑ S, (sh_U E m V x S).re * smb_dm S χ f x := by
  have e : sh_V1 E m V = fun χ => ∑ x, ∑ S, (sh_U E m V x S).re * st_mon S χ x := by
    funext χ
    unfold sh_V1 st_VX st_Vx
    rw [Finset.sum_apply, Complex.re_sum]
    exact sum_congr rfl fun x _ => by rw [Complex.re_sum]; exact sum_congr rfl fun S _ => Complex.re_mul_ofReal _ _
  have mc : ∀ (S : sY_Idx 4) (x : E.Site), Differentiable ℝ fun χ : E.Fld => st_mon S χ x := fun S x => by
    have := (Complex.reCLM.contDiff (n := ∞)).comp (crT_mon_smooth (L := E.L) (N := E.N) S x)
    exact this.differentiable (by simp)
  have d : Differentiable ℝ (sh_V1 E m V) := by
    rw [e]
    exact Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun S _ => (mc S x).const_mul _
  refine ⟨d, ?_⟩
  have h1 : HasDerivAt (fun τ : ℝ => sh_V1 E m V (χ + τ • f)) (fderiv ℝ (sh_V1 E m V) χ f) 0 := by
    have l : HasDerivAt (fun τ : ℝ => χ + τ • f) f 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const f).const_add χ
    have k : HasFDerivAt (sh_V1 E m V) (fderiv ℝ (sh_V1 E m V) χ) (χ + (0 : ℝ) • f) := by rw [zero_smul, add_zero]; exact (d χ).hasFDerivAt
    exact k.comp_hasDerivAt 0 l
  have h2 : HasDerivAt (fun τ : ℝ => sh_V1 E m V (χ + τ • f)) (∑ x, ∑ S, (sh_U E m V x S).re * smb_dm S χ f x) 0 := by
    rw [e]
    exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun S _ => (smb_mon_der S χ f x).const_mul _
  exact h1.unique h2
end Rg
