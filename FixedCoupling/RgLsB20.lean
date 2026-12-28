import FixedCoupling.RgCrS7
import FixedCoupling.RgLsB14
import FixedCoupling.RgLsB19
/-!
Package S4b (second half), part 20: `Q2` of the last step satisfies `lsB_Rp` (`lsB_Q2`), from the coefficients `sh_Coef` of `V₁`.
-/
open Finset MeasureTheory
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg
open sY_Idx

theorem lsB_Rp.smul {P : ℕ} {S : ℝ} {M : ℕ} [NeZero M] {ω0 : norm_Site 4 M → ℝ} {A : ℝ} {U : Set (norm_Site 4 M → ℝ)} {Q : (norm_Site 4 M → ℝ) → ℝ} {k}
    (h : lsB_Rp P S ω0 A U Q k) (ω00 : ∀ x, 0 ≤ ω0 x) {c : ℝ} (hc : |c| ≤ 1) : lsB_Rp P S ω0 A U (fun χ => c * Q χ) k where
  sm := contDiff_const.mul h.sm
  ev χ := by rw [h.ev]
  k0 := h.k0
  k3 := h.k3
  k4 := h.k4
  rep f H hf := by
    obtain ⟨c', h1, h2⟩ := h.rep f H hf
    refine ⟨fun i β y => c * c' i β y, fun χ => ?_, fun i β y => ?_⟩
    · have : fderiv ℝ (fun χ => c * Q χ) χ = c • fderiv ℝ Q χ := fderiv_const_mul (h.sm.differentiable (by simp) χ) c
      rw [this, _root_.smul_apply, h1, smul_eq_mul]
      simp only [mul_sum, mul_assoc]
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h2 i β y)
  J2 χ hχ f H f' H' hf hf' := by
    have h3 := iteratedFDeriv_const_smul_apply (i := 2) (a := c) ((h.sm.of_le (by exact_mod_cast mom_le 2)).contDiffAt (x := χ))
    have h4 : iteratedFDeriv ℝ 2 (fun χ => c * Q χ) χ ![f, f'] = c * iteratedFDeriv ℝ 2 Q χ ![f, f'] := congrArg (fun T => T ![f, f']) h3
    rw [h4, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.J2 χ hχ f H f' H' hf hf')

section alg
variable {L N : ℕ} [NeZero L]
/-- The coefficient of the term `τ = (S,i)`. -/
noncomputable def lsB_q (V : st_Pot L N) (τ : sY_Idx 4 × Fin 4) (x : norm_Site 4 (L ^ N)) : ℝ := (V x τ.1).re * (lsB_md τ.1 τ.2).1
lemma lsB_Vx_eq (V : st_Pot L N) (hr : ∀ x S, (V x S).im = 0) (h1 : ∀ x, V x one = 0) (x) :
    st_Vx V x = lsB_Vs (V x four).re (fun τ => lsB_q V τ x) (fun τ => (lsB_md τ.1 τ.2).2.1) (fun τ => (lsB_md τ.1 τ.2).2.2) x := by
  funext φ
  have hre : ∀ S, V x S = ((V x S).re : ℂ) := fun S => Complex.ext rfl (by simp [hr])
  simp only [st_Vx, lsB_Vs, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, crS_P4, crS_P2, lsB_fl_ap, mom_D_nil, Fintype.sum_prod_type]
  have e : ∀ S, V x S * (st_mon S φ x : ℂ) = (if S = four then ((V x four).re : ℂ) * (φ x : ℂ) ^ 4 else 0) +
      ∑ i, (lsB_q V (S, i) x : ℂ) * ((mom_D (lsB_md S i).2.1 φ x : ℂ) * (mom_D (lsB_md S i).2.2 φ x : ℂ)) := fun S => by
    by_cases c1 : S = one
    · subst c1; rw [h1]; simp [lsB_q, lsB_md]
    by_cases c4 : S = four
    · subst c4; rw [ite_eq_left rfl, ← hre]; simp [lsB_q, lsB_md, st_mon]
    · rw [ite_eq_right c4, zero_add, lsB_md_eq S c1 c4, hre S]
      push_cast [lsB_q]
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun S _ => e S, sum_add_distrib, sum_ite_eq' univ four, ite_eq_left (mem_univ _)]
lemma lsB_FC2 (C : st_Cov L N) (F : norm_Site 4 (L ^ N) → st_Fn L N) (hF : ∀ x, mom_pol 5 (F x)) (φ) :
    st_FC C (∑ x, F x) (∑ y, F y) φ = ∑ x, ∑ y, st_FC C (F x) (F y) φ := by
  rw [crS_FC_sum C (stA_pol_sum _ fun x _ => hF x) _ F hF, Finset.sum_apply, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [stA_FC_comm, crS_FC_sum C (hF y) _ F hF, Finset.sum_apply]
  exact sum_congr rfl fun x _ => by rw [stA_FC_comm]
lemma lsB_Cv {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) {A A' : st_Fn L N} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') : st_Cv Γ A A' = st_FC Γ (st_E Γ A) (st_E Γ A') := by
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have i := fun {F : st_Fn L N} (hF : mom_pol 20 F) => stA_heat_inv (-(1 / 2)) Γ hF
  simp only [neg_neg] at i
  rw [st_Cv, st_E_heat hΓ (m hA), st_E_heat hΓ (m hA'), st_E_heat hΓ (stA_mul (a := 4) (b := 4) (by omega) hA hA'), st_FC, i (m hA), i (m hA')]
end alg

variable {E : fl_Par} {m : ℕ}
theorem lsB_Q2_eq (hM : 3 ≤ E.L ^ E.N) (hΓ : (sh_Γ E m).PosSemidef) (V : E.Pot) (hr : ∀ x S, (sh_U E m V x S).im = 0) (φ) :
    sh_Q2 E m V φ = 1/2 * (∑ x, ∑ y, st_FC (sh_Γ E m) (lsB_Vs (sh_U E m V x four).re (fun τ => lsB_q (sh_U E m V) τ x) (fun τ => (lsB_md τ.1 τ.2).2.1) (fun τ => (lsB_md τ.1 τ.2).2.2) x)
      (lsB_Vs (sh_U E m V y four).re (fun τ => lsB_q (sh_U E m V) τ y) (fun τ => (lsB_md τ.1 τ.2).2.1) (fun τ => (lsB_md τ.1 τ.2).2.2) y) φ).re := by
  have h1 : ∀ x, sh_U E m V x one = 0 := fun x => by simp [sh_U, st_drop]
  have hd : ∀ x y, st_FC (sh_Γ E m) (st_Vx (st_EV (sh_Γ E m) V) x) (st_Vx (st_EV (sh_Γ E m) V) y) =
      st_FC (sh_Γ E m) (st_Vx (sh_U E m V) x) (st_Vx (sh_U E m V) y) := fun x y => by
    have := stA_FC_drop (x := x) (sh_Γ E m) (st_EV (sh_Γ E m) V) (st_EV (sh_Γ E m) V) {y}
    simp only [st_VX, sum_singleton] at this
    exact this.symm
  have e : st_Cv (sh_Γ E m) (st_VX V univ) (st_VX V univ) φ = ∑ x, ∑ y, st_FC (sh_Γ E m) (st_Vx (sh_U E m V) x) (st_Vx (sh_U E m V) y) φ := by
    rw [lsB_Cv hΓ (stA_VX_pol V univ) (stA_VX_pol V univ), ← crS_VX_EV hM hΓ, st_VX, lsB_FC2 _ _ fun x => stA_Vx_pol _ x]
    simp only [hd]
  rw [sh_Q2, e]
  simp only [lsB_Vx_eq _ hr h1]
  ring
end Rg
