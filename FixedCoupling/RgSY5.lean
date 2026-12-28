import FixedCoupling.RgSY4

/-!
**Proposition 1** of `t1_t7_localisation.md` (T1): existence, uniqueness and formulas of `Loc_X F`, and
Lemma 2 (a), (e).

`sY_loc_iff`: for a non-empty finite `X` and an even `F`, the coefficients `c` satisfy
`⟨F, f⟩₀ = ⟨∑_{x ∈ X} ∑_S c_S S_x, f⟩₀` for all test polynomials iff `c = sY_loc X F`, the formulas of
the proposition. The table of pairings (block-triangular) is in the lemmas `sY_G_11`, `sY_G_u`,
`sY_G_s`, `sY_G_t`.

DIFFERENCE FROM THE TEXT. More general: any dimension, any non-empty finite set `X` (not only small
polymers), `F` four times continuously differentiable. The bounds are in `RgSY9`, `RgSY10`.
-/

open Finset

namespace Rg
open sY_Idx

variable {d : ℕ} {Y : Finset (sY_Site d)}

/-- `Y` contains the cube of side 3 around `x`. -/
def sY_Near (Y : Finset (sY_Site d)) (x : sY_Site d) : Prop := ∀ a, (∀ i, |a i - x i| ≤ 1) → a ∈ Y

/-- The monomials at `x` see the field in the cube around `x` only. -/
lemma sY_near_mem {x : sY_Site d} (h : sY_Near Y x) :
    x ∈ Y ∧ (∀ μ, x + sY_e μ ∈ Y) ∧ (∀ μ, x - sY_e μ ∈ Y) ∧ ∀ μ ν, μ ≠ ν →
      x + sY_e μ + sY_e ν ∈ Y ∧ x + sY_e μ - sY_e ν ∈ Y ∧ x - sY_e μ + sY_e ν ∈ Y ∧
      x - sY_e μ - sY_e ν ∈ Y := by
  refine ⟨h _ (by simp), fun μ => h _ fun i => ?_, fun μ => h _ fun i => ?_, fun μ ν hμ =>
    ⟨h _ fun i => ?_, h _ fun i => ?_, h _ fun i => ?_, h _ fun i => ?_⟩⟩ <;>
  simp only [sY_e, Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split_ifs <;>
    first | (norm_num; done) | (exfalso; apply hμ; simp_all)

lemma sY_DD_res {x : sY_Site d} (h : sY_Near Y x) (μ ν : Fin d) (f : sY_Site d → ℝ) :
    sY_DD μ ν (sY_ext Y (sY_res Y f)) x = sY_DD μ ν f x := by
  obtain ⟨h0, h1, h2, h3⟩ := sY_near_mem h
  unfold sY_DD
  split_ifs with e
  · simp only [sY_L, sY_ext_res _ h0, sY_ext_res _ (h1 _), sY_ext_res _ (h2 _)]
  · obtain ⟨a, b, c, e⟩ := h3 μ ν e
    simp only [sY_D, sY_ext_res _ a, sY_ext_res _ b, sY_ext_res _ c, sY_ext_res _ e]

lemma sY_D_res {x : sY_Site d} (h : sY_Near Y x) (μ : Fin d) (f : sY_Site d → ℝ) :
    sY_D μ (sY_ext Y (sY_res Y f)) x = sY_D μ f x := by
  obtain ⟨_, h1, h2, _⟩ := sY_near_mem h
  simp only [sY_D, sY_ext_res _ (h1 _), sY_ext_res _ (h2 _)]

lemma sY_pol_res {x : sY_Site d} (h : sY_Near Y x) (S : sY_Idx d) (v w : sY_Site d → ℝ) :
    sY_pol S (sY_ext Y (sY_res Y v)) (sY_ext Y (sY_res Y w)) x = sY_pol S v w x := by
  obtain ⟨h0, h1, h2, _⟩ := sY_near_mem h
  cases S <;> simp only [sY_pol, sY_ext_res _ h0, sY_ext_res _ (h1 _), sY_ext_res _ (h2 _),
    sY_D_res h, sY_DD_res h]

/-! ### The table of pairings -/

lemma sY_u_add (z : Fin d → ℝ) (μ ρ : Fin d) (x : sY_Site d) :
    sY_u z μ (x + sY_e ρ) = sY_u z μ x + if ρ = μ then 1 else 0 := by
  simp only [sY_u, sY_e, Pi.add_apply, Pi.single_apply, eq_comm (a := μ)]; push_cast; ring

lemma sY_u_sub (z : Fin d → ℝ) (μ ρ : Fin d) (x : sY_Site d) :
    sY_u z μ (x - sY_e ρ) = sY_u z μ x - if ρ = μ then 1 else 0 := by
  simp only [sY_u, sY_e, Pi.sub_apply, Pi.single_apply, eq_comm (a := μ)]; push_cast; ring

/-- `κ`: 2 on the diagonal, 1 off it. -/
noncomputable def sY_kap (p : sY_Pr d) : ℝ := if p.1.1 = p.1.2 then 2 else 1

lemma sY_kap_ne (p : sY_Pr d) : sY_kap p ≠ 0 := by unfold sY_kap; split_ifs <;> norm_num

lemma sY_D_one (ρ : Fin d) (x : sY_Site d) : sY_D ρ 1 x = 0 := by simp [sY_D]

lemma sY_DD_one (ρ σ : Fin d) (x : sY_Site d) : sY_DD ρ σ 1 x = 0 := by
  unfold sY_DD; split_ifs <;> simp [sY_D, sY_L]; norm_num

lemma sY_D_u (z : Fin d → ℝ) (ρ μ : Fin d) (x : sY_Site d) :
    sY_D ρ (sY_u z μ) x = if ρ = μ then 1 else 0 := by
  simp only [sY_D, sY_u_add, sY_u_sub]; ring

lemma sY_DD_u (z : Fin d → ℝ) (ρ σ μ : Fin d) (x : sY_Site d) : sY_DD ρ σ (sY_u z μ) x = 0 := by
  unfold sY_DD; split_ifs
  · simp only [sY_L, sY_u_add, sY_u_sub]; ring
  · simp only [sY_D, sY_u_add, sY_u_sub]; ring

lemma sY_D_uu (z : Fin d → ℝ) (ρ μ ν : Fin d) (x : sY_Site d) :
    sY_D ρ (sY_u z μ * sY_u z ν) x =
      (if ρ = μ then 1 else 0) * sY_u z ν x + (if ρ = ν then 1 else 0) * sY_u z μ x := by
  simp only [sY_D, Pi.mul_apply, sY_u_add, sY_u_sub]; ring

lemma sY_DD_uu (z : Fin d → ℝ) (p q : sY_Pr d) (x : sY_Site d) :
    sY_DD p.1.1 p.1.2 (sY_u z q.1.1 * sY_u z q.1.2) x = if p = q then sY_kap q else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨μ, ν⟩, hμ⟩ := q
  simp only at hab hμ
  unfold sY_DD sY_kap
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs with e
  all_goals first
    | (simp only [sY_L, Pi.mul_apply, sY_u_add, sY_u_sub]; split_ifs <;> first | ring1 | omega)
    | (simp only [sY_D, Pi.mul_apply, sY_u_add, sY_u_sub]; split_ifs <;> first | ring1 | omega)

lemma sY_gg_uu (z : Fin d → ℝ) (p q : sY_Pr d) (x : sY_Site d) :
    sY_pol (gg p) (sY_u z q.1.1) (sY_u z q.1.2) x = if p = q then sY_kap q else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨μ, ν⟩, hμ⟩ := q
  simp only at hab hμ
  unfold sY_kap
  simp only [sY_pol, Subtype.mk.injEq, Prod.mk.injEq, sY_D_u, sY_u_add, sY_u_sub]
  split_ifs <;> first | ring1 | omega

lemma sY_gg_one (p : sY_Pr d) (v : sY_Site d → ℝ) (x : sY_Site d) : sY_pol (gg p) v 1 x = 0 := by
  simp only [sY_pol, sY_D_one]; simp

/-! ### The data of an element of `V` summed over `X` -/

lemma sY_G_B {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (c : sY_Idx d → ℝ)
    (v w : sY_Site d → ℝ) :
    sY_B (sY_G Y X c) v w = ∑ x ∈ X, ∑ S, c S * sY_pol S v w x := by
  rw [sY_B, sY_G_diff]
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun S _ => by
    rw [sY_mon_two, sY_pol_res (hX x hx)]

lemma sY_G_Q {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (c : sY_Idx d → ℝ) :
    sY_Q (sY_G Y X c) = 24 * (X.card * c four) := by
  rw [sY_Q, sY_G_diff]
  have : ∀ x ∈ X, ∑ S, c S * iteratedFDeriv ℝ 4 (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) 0
      (fun _ => sY_res Y 1) = 24 * c four := fun x hx => by
    rw [Finset.sum_eq_single four]
    · have := sY_mon_four (sY_near_mem (hX x hx)).1
      rw [sY_Q] at this; rw [this]; ring
    · intro S _ hS
      rw [sY_mon_diff_zero, mul_zero]
      cases S <;> simp_all [sY_deg]
    · simp
  rw [Finset.sum_congr rfl this]; simp; ring

lemma sY_G_zero (X : Finset (sY_Site d)) (c : sY_Idx d → ℝ) :
    sY_G Y X c 0 = X.card * c one := by
  have : ∀ x, ∑ S, c S * sY_mon S (sY_ext Y (0 : Y → ℝ)) x = c one := fun x => by
    rw [Finset.sum_eq_single one]
    · simp [sY_mon]
    · intro S _ hS
      cases S <;> simp_all [sY_mon, sY_D]
    · simp
  simp only [sY_G, this]; simp

lemma sY_G_even (X : Finset (sY_Site d)) (c : sY_Idx d → ℝ) (φ : Y → ℝ) :
    sY_G Y X c (-φ) = sY_G Y X c φ := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun S _ => ?_
  have := sY_mon_homog S x (-1) φ
  rw [neg_one_smul] at this
  rw [this]; cases S <;> norm_num [sY_deg]

/-- Barycentre of `X`. -/
noncomputable def sY_bar (X : Finset (sY_Site d)) (μ : Fin d) : ℝ := (∑ x ∈ X, (x μ : ℝ)) / X.card

/-- `M_{μν}`, the average of `u_μ u_ν` over `X`. -/
noncomputable def sY_M (X : Finset (sY_Site d)) (μ ν : Fin d) : ℝ :=
  (∑ x ∈ X, sY_u (sY_bar X) μ x * sY_u (sY_bar X) ν x) / X.card

lemma sY_sum_u {X : Finset (sY_Site d)} (hX : X.Nonempty) (μ : Fin d) :
    ∑ x ∈ X, sY_u (sY_bar X) μ x = 0 := by
  have : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  simp only [sY_u, Finset.sum_sub_distrib, Finset.sum_const, sY_bar, nsmul_eq_mul]; field_simp; simp

section
variable {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
include hX

lemma sY_G_11 (c : sY_Idx d → ℝ) : sY_B (sY_G Y X c) 1 1 = 2 * (X.card * c two) := by
  have : ∀ x, ∑ S, c S * sY_pol S 1 1 x = 2 * c two := fun x => by
    rw [sY_sum_idx]
    simp only [sY_gg_one, sY_pol, sY_D_one, sY_DD_one]; simp; ring
  rw [sY_G_B hX]; simp only [this]; simp; ring

include h0

lemma sY_G_u (c : sY_Idx d → ℝ) (μ : Fin d) :
    sY_B (sY_G Y X c) (sY_u (sY_bar X) μ) 1 = X.card * c (d1 μ) := by
  have : ∀ x, ∑ S, c S * sY_pol S (sY_u (sY_bar X) μ) 1 x =
      2 * c two * sY_u (sY_bar X) μ x + c (d1 μ) := fun x => by
    rw [sY_sum_idx]
    simp only [sY_gg_one, sY_pol, sY_D_one, sY_DD_one, sY_D_u, sY_DD_u]; simp; ring
  rw [sY_G_B hX]; simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sY_sum_u h0]; simp

lemma sY_G_s (c : sY_Idx d → ℝ) (q : sY_Pr d) :
    sY_B (sY_G Y X c) (sY_u (sY_bar X) q.1.1 * sY_u (sY_bar X) q.1.2) 1 =
      X.card * (2 * c two * sY_M X q.1.1 q.1.2 + sY_kap q * c (dd q)) := by
  have : ∀ x, ∑ S, c S * sY_pol S (sY_u (sY_bar X) q.1.1 * sY_u (sY_bar X) q.1.2) 1 x =
      2 * c two * (sY_u (sY_bar X) q.1.1 x * sY_u (sY_bar X) q.1.2 x) +
      c (d1 q.1.1) * sY_u (sY_bar X) q.1.2 x + c (d1 q.1.2) * sY_u (sY_bar X) q.1.1 x +
      sY_kap q * c (dd q) := fun x => by
    rw [sY_sum_idx]
    simp only [sY_gg_one, sY_pol, sY_D_one, sY_DD_one, sY_D_uu, sY_DD_uu]
    simp [mul_add, Finset.sum_add_distrib]; ring
  have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
  rw [sY_G_B hX]; simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sY_sum_u h0]
  simp only [sY_M, Finset.sum_const, nsmul_eq_mul]; field_simp; ring

lemma sY_G_t (c : sY_Idx d → ℝ) (q : sY_Pr d) :
    sY_B (sY_G Y X c) (sY_u (sY_bar X) q.1.1) (sY_u (sY_bar X) q.1.2) =
      X.card * (2 * c two * sY_M X q.1.1 q.1.2 + sY_kap q * c (gg q)) := by
  have : ∀ x, ∑ S, c S * sY_pol S (sY_u (sY_bar X) q.1.1) (sY_u (sY_bar X) q.1.2) x =
      2 * c two * (sY_u (sY_bar X) q.1.1 x * sY_u (sY_bar X) q.1.2 x) +
      c (d1 q.1.2) * sY_u (sY_bar X) q.1.1 x + c (d1 q.1.1) * sY_u (sY_bar X) q.1.2 x +
      sY_kap q * c (gg q) := fun x => by
    rw [sY_sum_idx]
    simp only [sY_gg_uu]
    simp only [sY_pol, sY_D_u, sY_DD_u]
    simp [mul_add, Finset.sum_add_distrib]; ring
  have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
  rw [sY_G_B hX]; simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sY_sum_u h0]
  simp only [sY_M, Finset.sum_const, nsmul_eq_mul]; field_simp; ring
end

/-- The coefficients of `Loc_X F`, by the formulas of Proposition 1. -/
noncomputable def sY_loc (X : Finset (sY_Site d)) (F : (Y → ℝ) → ℝ) : sY_Idx d → ℝ
  | one => F 0 / X.card
  | four => sY_pr 4 F (fun _ => 1) / X.card
  | two => sY_pr 2 F (fun _ => 1) / X.card
  | d1 μ => sY_pr 2 F (fun y => sY_u (sY_bar X) μ (y 0) + sY_u (sY_bar X) μ (y 1)) / X.card
  | dd p => (sY_kap p)⁻¹ * (sY_pr 2 F (fun y =>
      sY_u (sY_bar X) p.1.1 (y 0) * sY_u (sY_bar X) p.1.2 (y 0) +
      sY_u (sY_bar X) p.1.1 (y 1) * sY_u (sY_bar X) p.1.2 (y 1)) / X.card -
      2 * (sY_pr 2 F (fun _ => 1) / X.card) * sY_M X p.1.1 p.1.2)
  | gg p => (sY_kap p)⁻¹ * (sY_pr 2 F (fun y =>
      sY_u (sY_bar X) p.1.1 (y 0) * sY_u (sY_bar X) p.1.2 (y 1) +
      sY_u (sY_bar X) p.1.2 (y 0) * sY_u (sY_bar X) p.1.1 (y 1)) / X.card -
      2 * (sY_pr 2 F (fun _ => 1) / X.card) * sY_M X p.1.1 p.1.2)

/-- **Proposition 1**, existence, uniqueness and formulas. -/
theorem sY_loc_iff {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (eF : ∀ φ, F (-φ) = F φ) (c : sY_Idx d → ℝ) :
    sY_IsLoc X F c ↔ c = sY_loc X F := by
  have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
  have e1 : ∀ μ, sY_loc X F (d1 μ) = sY_B F (sY_u (sY_bar X) μ) 1 / X.card := fun μ => by
    simp only [sY_loc]
    rw [sY_pr_add, sY_pr_fst F (sY_u _ μ), sY_pr_snd hF (sY_u _ μ), add_halves]
  have e2 : ∀ p : sY_Pr d, sY_loc X F (dd p) = (sY_kap p)⁻¹ *
      (sY_B F (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2) 1 / X.card -
        2 * (sY_B F 1 1 / 2 / X.card) * sY_M X p.1.1 p.1.2) := fun p => by
    simp only [sY_loc]
    have a := sY_pr_fst F (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2)
    have b := sY_pr_snd hF (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2)
    simp only [Pi.mul_apply] at a b
    rw [sY_pr_add, a, b, add_halves, sY_pr_one_two]
  have e3 : ∀ p : sY_Pr d, sY_loc X F (gg p) = (sY_kap p)⁻¹ *
      (sY_B F (sY_u (sY_bar X) p.1.1) (sY_u (sY_bar X) p.1.2) / X.card -
        2 * (sY_B F 1 1 / 2 / X.card) * sY_M X p.1.1 p.1.2) := fun p => by
    simp only [sY_loc]
    rw [sY_pr_add, sY_pr_two, sY_pr_two, sY_B_symm hF (sY_u _ p.1.2), add_halves, sY_pr_one_two]
  rw [sY_IsLoc, sY_pair_iff hF (sY_G_contDiff X c) eF (sY_G_even X c) (sY_bar X)]
  constructor
  · rintro ⟨a0, a4, a1, au, as, at'⟩
    rw [sY_G_zero] at a0
    rw [sY_G_Q hX] at a4
    rw [sY_G_11 hX] at a1
    funext S
    cases S with
    | one => simp only [sY_loc]; rw [a0]; field_simp
    | two => simp only [sY_loc]; rw [sY_pr_one_two, a1]; field_simp
    | four => simp only [sY_loc]; rw [sY_pr_four, a4]; field_simp
    | d1 μ => rw [e1, au, sY_G_u hX h0]; field_simp
    | dd p => rw [e2, as, sY_G_s hX h0, a1]; have := sY_kap_ne p; field_simp; ring
    | gg p => rw [e3, at', sY_G_t hX h0, a1]; have := sY_kap_ne p; field_simp; ring
  · rintro rfl
    have hs : ∀ p : sY_Pr d, sY_B F (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2) 1 =
        sY_B (sY_G Y X (sY_loc X F)) (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2) 1 := fun p => by
      rw [sY_G_s hX h0, e2]; have := sY_kap_ne p
      simp only [sY_loc, sY_pr_one_two]; field_simp; ring
    have ht : ∀ p : sY_Pr d, sY_B F (sY_u (sY_bar X) p.1.1) (sY_u (sY_bar X) p.1.2) =
        sY_B (sY_G Y X (sY_loc X F)) (sY_u (sY_bar X) p.1.1) (sY_u (sY_bar X) p.1.2) := fun p => by
      rw [sY_G_t hX h0, e3]; have := sY_kap_ne p
      simp only [sY_loc, sY_pr_one_two]; field_simp; ring
    refine ⟨?_, ?_, ?_, fun μ => ?_, fun μ ν => ?_, fun μ ν => ?_⟩
    · rw [sY_G_zero]; simp only [sY_loc]; field_simp
    · rw [sY_G_Q hX]; simp only [sY_loc, sY_pr_four]; field_simp
    · rw [sY_G_11 hX]; simp only [sY_loc, sY_pr_one_two]; field_simp
    · rw [sY_G_u hX h0, e1]; field_simp
    · rcases le_total μ ν with h | h
      · exact hs ⟨(μ, ν), h⟩
      · rw [mul_comm]; exact hs ⟨(ν, μ), h⟩
    · rcases le_total μ ν with h | h
      · exact ht ⟨(μ, ν), h⟩
      · rw [sY_B_symm hF, sY_B_symm (sY_G_contDiff X _)]; exact ht ⟨(ν, μ), h⟩

/-- There is exactly one element of `V` with the pairings of `F`. -/
theorem sY_loc_unique {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (eF : ∀ φ, F (-φ) = F φ) :
    ∃! c : sY_Idx d → ℝ, sY_IsLoc X F c :=
  ⟨sY_loc X F, (sY_loc_iff hX h0 hF eF _).2 rfl, fun c hc => (sY_loc_iff hX h0 hF eF c).1 hc⟩

/-- **Lemma 2 (a)**: `Loc_X` is a projection. -/
theorem sY_loc_proj {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    (c : sY_Idx d → ℝ) : sY_loc X (sY_G Y X c) = c :=
  ((sY_loc_iff hX h0 (sY_G_contDiff X c) (sY_G_even X c) c).1 fun _ _ _ => rfl).symm

/-- **Lemma 2 (e)**: if the Taylor coefficients of order 0, 2, 4 vanish, `Loc_X F = 0`. -/
theorem sY_loc_zero (X : Finset (sY_Site d)) {F : (Y → ℝ) → ℝ} (h0 : F 0 = 0)
    (h2 : iteratedFDeriv ℝ 2 F 0 = 0) (h4 : iteratedFDeriv ℝ 4 F 0 = 0) : sY_loc X F = 0 := by
  have a : ∀ f, sY_pr 2 F f = 0 := fun f => by simp [sY_pr, h2]
  have b : ∀ f, sY_pr 4 F f = 0 := fun f => by simp [sY_pr, h4]
  funext S; cases S <;> simp [sY_loc, a, b, h0]

end Rg
