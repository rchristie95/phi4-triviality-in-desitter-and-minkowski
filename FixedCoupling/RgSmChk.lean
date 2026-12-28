import FixedCoupling.RgSmDef3

/-!
# Checks of the definitions: units, and the kernel `J` of the local propagator is a bump in the sense of Prop. S
-/
open Finset FlatTriviality
namespace Rg

/-- **The factors of `r`**: with `φ = √r_a φ'` the quartic coefficient `l φ⁴` becomes `g₀ φ'⁴`, and the site mass becomes `m² + ν₀ + t_x`: exactly the potential `fl_V0 (V 0) t` and the covariance `(-Δ+m²)⁻¹`. -/
theorem sm_units {F : sm_Fam} (B : sm_Base F) : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0), F.l * F.ra a ^ 2 = (F.V a 0).1 ∧
    ∀ t (x : F.Site a), F.ra a * (F.T 0).mass F.νc a t x = F.m2 a + (F.V a 0).2.2 + F.tl a t x := by
  have h := B.ra.eventually (lt_mem_nhds (show 0 < F.r by linarith [B.r0.1]))
  filter_upwards [B.good, h] with a g h
  refine ⟨g.start.2.symm, fun t x => ?_⟩
  have e : F.ra a * crit_nu (F.m2 a) (F.V a 0) = F.m2 a + (F.V a 0).2.2 := by
    have h' : 1 + (F.V a 0).2.1 ≠ 0 := h.ne'
    unfold crit_nu sm_Fam.ra; field_simp
  unfold sm_Fam.tl
  rw [mul_sub, e]; ring

/-- The lump in macroscopic units: `t_x/(a² z_*) = -2τΩ² + r_a 𝗆' + r_a(μ_c - μ)/(a² z_*)`. -/
theorem sm_lump_form {F : sm_Fam} {a t : ℝ} (a0 : a ≠ 0) (z : F.zs a ≠ 0) (x : F.Site a) :
    F.tl a t x / (a ^ 2 * F.zs a) = -2 * F.tau a t * F.Om a x ^ 2 + F.ra a * (F.w a x / F.zs a) + F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) / (a ^ 2 * F.zs a) := by
  have : (F.T 0).mass F.νc a t x = F.νc - t * a ^ 2 * F.Om a x ^ 2 * 1 + a ^ 2 * F.w a x := rfl
  unfold sm_Fam.tl sm_Fam.tau
  rw [this]; field_simp; ring

/-- `J_x/a⁴` satisfies the hypotheses of `sm_Sψ`. -/
theorem sm_J_bump {F : sm_Fam} {a C : ℝ} {J u : F.Site a → F.Site a → ℝ} (a0 : 0 < a) (hR : 0 < sm_Rb a) (h : sm_LP F a (sm_Rb a) C J u) (x : F.Site a) :
    (∀ y, 0 ≤ J x y / a ^ 4 ∧ (J x y / a ^ 4 ≠ 0 → F.dst a x y ≤ C * sm_Rb a)) ∧
    ∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) y, |norm_diffs w (J x) y / a ^ 4| ≤ C * (sm_Rb a)⁻¹ ^ 4 * (a / sm_Rb a) ^ n := by
  refine ⟨fun y => ⟨div_nonneg (h.J0 x y) (by positivity), fun k => h.Js x y fun e => k (by rw [e, zero_div])⟩, fun n hn w y => ?_⟩
  rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 4), div_le_iff₀ (by positivity)]
  refine (h.Jd n hn w x y).trans (le_of_eq ?_)
  rw [pow_add, div_pow a _ 4]; field_simp

/-- `M(x)` is the average of `χ` against `J_x/a⁴`. -/
theorem sm_M_lin {F : sm_Fam} {a : ℝ} (a0 : 0 < a) (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : sm_Mx J x χ = F.lin a (fun y => J x y / a ^ 4) χ := by
  unfold sm_Mx sm_Fam.lin
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  field_simp
end Rg
