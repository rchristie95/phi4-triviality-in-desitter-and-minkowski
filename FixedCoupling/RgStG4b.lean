import FixedCoupling.RgStG4
import FixedCoupling.RgStG9b
/-!
# Package 7: 7e (`ϖ` with its factor `Ĩ^X`), from 2b, 2h, 4i, 5f, 6f
Tools: `stG_ra_nv` (`(ℓ/h)² ‖A‖_h² ≤ K ε(h)²`), `stG_pow_exp`, `stG_ItX` (the product of all `Ĩ` in `X` with room).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_php0 (E : st_Env) (s : Bool) (Y : Set E.Site) (φ : E.Fld) : 0 ≤ E.php s Y φ := by unfold php; positivity
theorem stG_ph0 (E : st_Env) (s : Bool) (Y : Set E.Site) (φ : E.Fld) : 0 ≤ E.ph s Y φ := by unfold ph; positivity
theorem stG_nv0 (E : st_Env) (s : Bool) (A : E.Pot) : 0 ≤ E.nv s A := by unfold nv st_nV; positivity
theorem stG_nvp0 (E : st_Env) (s : Bool) (A : E.Pot) : 0 ≤ E.nvp s A := by unfold nvp st_nV; positivity
theorem stG_ra0 (E : st_Env) (s : Bool) : 0 ≤ E.ra s := by unfold ra; positivity
theorem stG_ra_false {E : st_Env} (hE : E.Ok) : E.ra false = 1 := by
  have : (E.H false : ℝ) ≠ 0 := by exact_mod_cast (st_H_pos hE false).1.ne'
  unfold ra; rw [div_self this, one_pow]
theorem stG_ra_true {E : st_Env} (hE : E.Ok) : E.ra true = (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) := by
  have hL : (0 : ℝ) < E.L := by have := hE.sc.hL; exact_mod_cast (by omega : 0 < E.L)
  have h0 := hE.g0; have hk := hE.k0
  have e1 : (E.H true : ℝ) = E.q.k₀ * E.g ^ (-1 / 4 : ℝ) * ((E.L : ℝ) ^ E.j)⁻¹ := by
    simp only [H, ite_true, st_h]; rw [Real.coe_toNNReal _ (by positivity)]
  have e2 : (E.H false : ℝ) = E.q.l₀ * ((E.L : ℝ) ^ E.j)⁻¹ := by
    simp only [H, Bool.false_eq_true, ite_false, mom_l]; push_cast; rfl
  rw [ra, e1, e2]
  exact norm_scale_ratio h0 (by positivity)

/-- `(ℓ/h)² ‖A‖_h²` is of order `ε(h)²` for good `A`. -/
theorem stG_ra_nv {E : st_Env} (hE : E.Ok) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {A : E.Pot} (hA : E.Gd c A)
    (h : E.nv true A ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) (s : Bool) :
    E.ra s * E.nv s A * E.nv s A ≤ ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + c ^ 2) * E.ep s ^ 2 := by
  have h0 := hE.g0; have hB := hE.B1
  have n0 := stG_nv0 E s A
  cases s
  · rw [stG_ra_false hE, one_mul]
    have := hA.nrm
    change E.nv false A ≤ _ at this
    simp only [ep, Bool.false_eq_true, ite_false]
    calc E.nv false A * E.nv false A ≤ (c * ((1 + E.B) * E.g)) * (c * ((1 + E.B) * E.g)) := by gcongr
      _ = c ^ 2 * ((1 + E.B) * E.g) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · rw [stG_ra_true hE]
    simp only [ep, ite_true]
    have e : (E.g ^ (1 / 4 : ℝ)) ^ 2 = E.g ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    calc _ ≤ (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) := by gcongr
      _ = ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2) * ((E.g ^ (1 / 4 : ℝ)) ^ 2 * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ^ 2) := by rw [e]; ring
      _ ≤ ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + c ^ 2) * ((E.g ^ (1 / 4 : ℝ)) ^ 2 * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ^ 2) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [mul_pow]

/-- `x^(2n) ≤ n! η^{-n} e^{η x²}`. -/
theorem stG_pow_exp {η : ℝ} (hη : 0 < η) (n : ℕ) (x : ℝ) : x ^ (2 * n) ≤ n.factorial * (η⁻¹) ^ n * Real.exp (η * x ^ 2) := by
  have := Real.pow_div_factorial_le_exp (x := η * x ^ 2) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at this
  calc x ^ (2 * n) = (η⁻¹) ^ n * (η * x ^ 2) ^ n := by rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, one_mul, pow_mul]
    _ ≤ (η⁻¹) ^ n * (Real.exp (η * x ^ 2) * n.factorial) := by gcongr
    _ = _ := by ring

theorem stG_R_empty (E : st_Env) (q : ℝ) (φ : E.Fld) : E.R true q ∅ φ = 1 := by
  simp only [R, ite_true, stG_RcG_eq, sum_empty, Real.exp_zero]
theorem stG_PB_eq (E : st_Env) (B : E.Bp) (φ : E.Fld) : E.PB B φ = 1 + E.php true (st_nb 15 B) φ := rfl

/-- **7e.** -/
theorem st_7e (h2b : Spec2b) (h2h : Spec2h) (h4i : Spec4i) (h5f : Spec5f) (h6f : Spec6f) : Spec7e := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and h4i (h5f 1 le_rfl))) (st_lvl1_and h2b h2h)
  have a1 := stG_gpow (fun C _ => 2 * C) (fun C _ h => by positivity) (x := 1 / 50) (by norm_num) a0
  have pos : ∀ (l₀ : ℝ≥0) (k₀ c : ℝ) (C : ℝ), 1 ≤ C → 1 ≤ C ^ 16 * C ^ 16 * C * (6 * (2 * C) ^ 3) * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1) := fun l₀ k₀ c C h => by
    have h1 : 1 ≤ C ^ 16 := one_le_pow₀ h
    have h2 : 1 ≤ 6 * (2 * C) ^ 3 := by nlinarith [one_le_pow₀ (n := 3) (by linarith : (1:ℝ) ≤ 2 * C)]
    have h3 : 1 ≤ (l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1 := by linarith [show 0 ≤ (l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 by positivity]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h1) h) h2) h3
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => C ^ 16 * C ^ 16 * C * (6 * (2 * C) ^ 3) * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1))
    (fun _ _ k₀ _ _ l₀ _ c C h => pos l₀ k₀ c C h) ?_ a1
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨C₁, c1, c1', f4i⟩, C₂, c2, c2', f5f⟩, D', dd, dd', ⟨C₃, c3, c3', f2b⟩, C₄, c4, c4', f2h⟩, hg⟩ γ A hA X hX B hB s
  clear a0 a1
  have hC0 : 0 < C := by linarith
  have k1 : C₁ ≤ C := c1'.trans d'
  have k2 : C₂ ≤ C := c2'.trans d'
  have k3 : C₃ ≤ C := c3'.trans dd'
  have k4 : C₄ ≤ C := c4'.trans dd'
  have hc := hE.c1
  have nvb := (f2b true A).2.2.2.1 hA.a
  have rn : E.ra s * E.nv s A * E.nv s A ≤ ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1) * E.ep s ^ 2 := by
    have hB := hE.B1; have h0 := hE.g0
    refine (stG_ra_nv hE hC0.le (by linarith) hA.a (nvb.trans (by gcongr)) s).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  set K := (E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1 with hK
  have K0 : 0 ≤ K := by positivity
  have sP : ContDiff ℝ ∞ (∏ B ∈ X, E.fItB A B) := stG_prod_smooth _ fun B _ => (h6f E hE γ A B).2.1.smooth
  have sv := ((h6f E hE γ A B).2.2.2.2.1 X).smooth
  have ra0 := stG_ra0 E s
  have nv0 := stG_nv0 E s A
  have ep0 := (stG_ep_pos hE s).le
  have hv : ∀ φ, E.Tp s (st_vpi E.Γ A B X) φ ≤ ENNReal.ofReal (C * (K * E.ep s ^ 2) * (1 + E.php s (st_nb 15 B) φ) ^ 6) := fun φ => by
    refine stG_Cv_vpi (fun T => ⟨(f2h s A B T φ).1.smooth, (f2h s A B T φ).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩) X
    have := stG_php0 E s (st_nb 15 B) φ
    rw [mul_assoc C₄, mul_assoc C₄]
    gcongr
  have hmul : ∀ φ, E.Tp s ((∏ B' ∈ X, E.fItB A B') * st_vpi E.Γ A B X) φ ≤ E.Tp s (∏ B' ∈ X, E.fItB A B') φ * E.Tp s (st_vpi E.Γ A B X) φ :=
    fun φ => norm_T_mul_le _ sP sv φ
  have cX : ∀ c : ℝ, 1 ≤ c → c ≤ C → c ^ X.card ≤ C ^ 16 := fun c h h' =>
    (pow_le_pow_right₀ h hX.2).trans (pow_le_pow_left₀ (by linarith) h' _)
  have eit : ∏ B' ∈ X, E.fItB A B' = ∏ b ∈ st_pre X \ ∅, E.fIt A b := by rw [stG_itB_prod, sdiff_empty]
  cases s
  · simp only [Bdp, Bool.false_eq_true, ite_false]
    refine (hmul 0).trans ?_
    have p1 := stG_It_pre h6f hE A X ∅ false 0 (m := fun _ => C₁) (fun _ => by linarith) fun B => (f4i γ A hA B _ sdiff_subset).2.1
    rw [prod_const, ← eit] at p1
    have p2 := hv 0
    have z : E.php false (st_nb 15 B) 0 = 0 := by unfold php; exact map_zero _
    rw [z, add_zero, one_pow, mul_one] at p2
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1:ℝ) ≤ C ^ 16 := one_le_pow₀ hC
    have h2 : 1 ≤ 6 * (2 * C) ^ 3 := by nlinarith [one_le_pow₀ (n := 3) (by linarith : (1:ℝ) ≤ 2 * C)]
    calc C₁ ^ X.card * (C * (K * E.ep false ^ 2)) ≤ C ^ 16 * (C * (K * E.ep false ^ 2)) := by gcongr; exact cX _ c1 k1
      _ = C ^ 16 * 1 * C * 1 * K * E.ep false ^ 2 := by ring
      _ ≤ _ := by gcongr
  · simp only [Bdp, ite_true]
    intro φ
    refine (hmul φ).trans ?_
    set P := ∑ B ∈ X, E.PB B φ ^ 2 with hP
    have p1 := stG_It_pre h6f hE A X ∅ true φ (m := fun B => C₁ * Real.exp (-3 * E.q.κ * E.u2 (st_pre {B} \ ∅) φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))
      (fun _ => by positivity) fun B => (f4i γ A hA B _ sdiff_subset).1 φ
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum, stG_u2_sum hE, ← eit] at p1
    have p2 := hv φ
    rw [← stG_PB_eq] at p2
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := f5f X ∅ (empty_subset _) φ
    rw [stG_R_empty, mul_one] at key
    have Rp0 := (stG_Rp_pos E true (1 / 2) X φ).le
    have e1 : E.PB B φ ^ 6 ≤ 6 * (2 * C) ^ 3 * Real.exp ((2 * C)⁻¹ * P) := by
      have := stG_pow_exp (η := (2 * C)⁻¹) (by positivity) 3 (E.PB B φ)
      rw [inv_inv] at this
      have e : (((3 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [e] at this
      refine this.trans ?_
      gcongr
      exact single_le_sum (f := fun B => E.PB B φ ^ 2) (fun _ _ => sq_nonneg _) hB
    have e2 : Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp ((2 * C)⁻¹ * P) ≤ Real.exp (C₂⁻¹ * P) := by
      have P0 : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.exp_add, ← add_mul]
      gcongr
      calc _ ≤ (2 * C)⁻¹ + (2 * C)⁻¹ := by linarith
        _ = C⁻¹ := by field_simp; norm_num
        _ ≤ _ := by gcongr
    set D₁ := Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ ∅) φ)
    calc _ ≤ C ^ 16 * D₁ * Real.exp (E.g ^ (1 / 50 : ℝ) * P) * (C * (K * E.ep true ^ 2) * (6 * (2 * C) ^ 3 * Real.exp ((2 * C)⁻¹ * P))) := by
          gcongr; exact cX _ c1 k1
      _ = C ^ 16 * (C * (K * E.ep true ^ 2) * (6 * (2 * C) ^ 3)) * ((Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp ((2 * C)⁻¹ * P)) * D₁) := by ring
      _ ≤ C ^ 16 * (C * (K * E.ep true ^ 2) * (6 * (2 * C) ^ 3)) * (Real.exp (C₂⁻¹ * P) * D₁) := by gcongr
      _ ≤ C ^ 16 * (C * (K * E.ep true ^ 2) * (6 * (2 * C) ^ 3)) * (C ^ 16 * E.Rp true (1 / 2) X φ) := by
          refine mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right (cX _ c2 k2) Rp0)) (by positivity)
      _ = _ := by ring
end Rg
