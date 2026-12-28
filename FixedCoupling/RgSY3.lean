import FixedCoupling.RgPoly

/-!
Definitions of Section 2 of `t1_t7_localisation.md`: the monomials, the pairing `⟨F, f⟩₀`, and the
derivatives of the monomials at zero field.

DIFFERENCE FROM THE TEXT. The dimension `d` is arbitrary (27 monomials for `d = 4`, `sY_card`). The
lattice is `ℤ^d`, and fields live on a finite set `Y` of sites (the region `X^sq`); this covers a torus
because the region does not wind around it. A field on `Y` is extended by zero (`sY_ext`); the
monomials are only used at sites `x` such that `Y` contains the cube of side 3 around `x`.
-/

open Finset

namespace Rg

/-- Sites of the lattice `ℤ^d`. -/
abbrev sY_Site (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- Unit vector. -/
def sY_e (μ : Fin d) : sY_Site d := Pi.single μ 1

/-- `D_μ f(x) = (f(x+e_μ) - f(x-e_μ))/2`. -/
noncomputable def sY_D (μ : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) : ℝ :=
  (f (x + sY_e μ) - f (x - sY_e μ)) / 2

/-- `Δ_μ f(x) = f(x+e_μ) + f(x-e_μ) - 2f(x)`. -/
noncomputable def sY_L (μ : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) : ℝ :=
  f (x + sY_e μ) + f (x - sY_e μ) - 2 * f x

/-- `Δ_μ` on the diagonal, `D_μ D_ν` off it. -/
noncomputable def sY_DD (μ ν : Fin d) (f : sY_Site d → ℝ) (x : sY_Site d) : ℝ :=
  if μ = ν then sY_L μ f x else sY_D μ (sY_D ν f) x

/-- Unordered pairs of directions. -/
abbrev sY_Pr (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- The labels of the monomials; for `d = 4` there are 27. -/
inductive sY_Idx (d : ℕ)
  | one | two | four
  | d1 (μ : Fin d)
  | dd (p : sY_Pr d)
  | gg (p : sY_Pr d)
  deriving DecidableEq

open sY_Idx

def sY_idxEquiv (d : ℕ) : (Fin 3 ⊕ Fin d) ⊕ (sY_Pr d ⊕ sY_Pr d) ≃ sY_Idx d where
  toFun
    | .inl (.inl i) => ![one, two, four] i
    | .inl (.inr μ) => d1 μ
    | .inr (.inl p) => dd p
    | .inr (.inr p) => gg p
  invFun
    | one => .inl (.inl 0) | two => .inl (.inl 1) | four => .inl (.inl 2)
    | d1 μ => .inl (.inr μ) | dd p => .inr (.inl p) | gg p => .inr (.inr p)
  left_inv := by
    rintro ((i | μ) | (p | p))
    · fin_cases i <;> rfl
    all_goals rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl

instance : Fintype (sY_Idx d) := Fintype.ofEquiv _ (sY_idxEquiv d)

/-- There are 27 monomials in four dimensions. -/
theorem sY_card : Fintype.card (sY_Idx 4) = 27 := by
  rw [Fintype.card_congr (sY_idxEquiv 4).symm]; decide

lemma sY_sum_idx {M : Type*} [AddCommMonoid M] (g : sY_Idx d → M) :
    ∑ S, g S = g one + g two + g four + ∑ μ, g (d1 μ) + (∑ p, g (dd p) + ∑ p, g (gg p)) := by
  rw [← (sY_idxEquiv d).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  rfl

/-- The monomials `S_x` as functions of a field on all of `ℤ^d`. -/
noncomputable def sY_mon : sY_Idx d → (sY_Site d → ℝ) → sY_Site d → ℝ
  | one, _, _ => 1
  | two, f, x => f x ^ 2
  | four, f, x => f x ^ 4
  | d1 μ, f, x => f x * sY_D μ f x
  | dd p, f, x => f x * sY_DD p.1.1 p.1.2 f x
  | gg p, f, x => if p.1.1 = p.1.2 then
      ((f (x + sY_e p.1.1) - f x) ^ 2 + (f (x - sY_e p.1.1) - f x) ^ 2) / 2
      else sY_D p.1.1 f x * sY_D p.1.2 f x

/-- The second derivative of `S_x` at zero field. -/
noncomputable def sY_pol : sY_Idx d → (sY_Site d → ℝ) → (sY_Site d → ℝ) → sY_Site d → ℝ
  | one, _, _, _ => 0
  | two, v, w, x => 2 * (v x * w x)
  | four, _, _, _ => 0
  | d1 μ, v, w, x => v x * sY_D μ w x + w x * sY_D μ v x
  | dd p, v, w, x => v x * sY_DD p.1.1 p.1.2 w x + w x * sY_DD p.1.1 p.1.2 v x
  | gg p, v, w, x => if p.1.1 = p.1.2 then
      (v (x + sY_e p.1.1) - v x) * (w (x + sY_e p.1.1) - w x)
        + (v (x - sY_e p.1.1) - v x) * (w (x - sY_e p.1.1) - w x)
      else sY_D p.1.1 v x * sY_D p.1.2 w x + sY_D p.1.1 w x * sY_D p.1.2 v x

variable (Y : Finset (sY_Site d))

/-- A field on `Y`, extended by zero. -/
noncomputable def sY_ext : (Y → ℝ) →ₗ[ℝ] (sY_Site d → ℝ) where
  toFun φ a := if h : a ∈ Y then φ ⟨a, h⟩ else 0
  map_add' φ ψ := by ext a; by_cases h : a ∈ Y <;> simp [h]
  map_smul' t φ := by ext a; by_cases h : a ∈ Y <;> simp [h]

/-- Restriction to `Y`. -/
def sY_res (f : sY_Site d → ℝ) : Y → ℝ := fun y => f y

variable {Y}

lemma sY_ext_res (f : sY_Site d → ℝ) {a : sY_Site d} (h : a ∈ Y) :
    sY_ext Y (sY_res Y f) a = f a := by simp [sY_ext, sY_res, h]

/-- The pairing `⟨F, f⟩₀` in order `n`: `(1/n!) D^n F(0)(f)`, with `D^n F(0)` extended linearly
from products to functions of `n` sites. -/
noncomputable def sY_pr (n : ℕ) (F : (Y → ℝ) → ℝ) (f : (Fin n → sY_Site d) → ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ y : Fin n → Y,
    f (fun i => y i) * iteratedFDeriv ℝ n F 0 (fun i => Pi.single (y i) 1)

/-- On products of functions of one site the pairing is the derivative in these directions. -/
theorem sY_pr_prod (n : ℕ) (F : (Y → ℝ) → ℝ) (g : Fin n → sY_Site d → ℝ) :
    sY_pr n F (fun y => ∏ i, g i (y i)) =
      (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n F 0 (fun i => sY_res Y (g i)) := by
  unfold sY_pr
  congr 1
  have : (fun i => sY_res Y (g i)) = fun i => ∑ y : Y, g i y • (Pi.single y 1 : Y → ℝ) := by
    ext i y
    simp [sY_res, Finset.sum_apply, Pi.single_apply]
  rw [this]
  change _ = (iteratedFDeriv ℝ n F 0).toMultilinearMap _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MultilinearMap.map_smul_univ]; rfl

lemma sY_pr_add (n : ℕ) (F : (Y → ℝ) → ℝ) (f g : (Fin n → sY_Site d) → ℝ) :
    sY_pr n F (fun y => f y + g y) = sY_pr n F f + sY_pr n F g := by
  simp only [sY_pr, add_mul, Finset.sum_add_distrib, mul_add]

lemma sY_pr_smul (n : ℕ) (F : (Y → ℝ) → ℝ) (c : ℝ) (f : (Fin n → sY_Site d) → ℝ) :
    sY_pr n F (fun y => c * f y) = c * sY_pr n F f := by
  simp only [sY_pr, mul_assoc, ← Finset.mul_sum]; ring

/-- The second derivative at zero, as a form on functions of a site. -/
noncomputable def sY_B (F : (Y → ℝ) → ℝ) (v w : sY_Site d → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 F 0 ![sY_res Y v, sY_res Y w]

lemma sY_pr_two (F : (Y → ℝ) → ℝ) (v w : sY_Site d → ℝ) :
    sY_pr 2 F (fun y => v (y 0) * w (y 1)) = sY_B F v w / 2 := by
  have := sY_pr_prod 2 F ![v, w]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this, sY_B, show (fun i => sY_res Y (![v, w] i)) = ![sY_res Y v, sY_res Y w] by
    ext i; fin_cases i <;> rfl]
  norm_num; ring

lemma sY_B_symm {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (v w : sY_Site d → ℝ) :
    sY_B F v w = sY_B F w v := by
  simp only [sY_B, iteratedFDeriv_two_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)) _ _

/-- The fourth derivative at zero in the direction of the constant function. -/
noncomputable def sY_Q (F : (Y → ℝ) → ℝ) : ℝ := iteratedFDeriv ℝ 4 F 0 fun _ => sY_res Y 1

lemma sY_pr_four (F : (Y → ℝ) → ℝ) : sY_pr 4 F (fun _ => 1) = sY_Q F / 24 := by
  have := sY_pr_prod 4 F (fun _ => 1)
  simp only [Pi.one_apply, Finset.prod_const_one] at this
  rw [this, sY_Q]; norm_num [Nat.factorial]; ring

lemma sY_pr_zero (F : (Y → ℝ) → ℝ) (f : (Fin 0 → sY_Site d) → ℝ) :
    sY_pr 0 F f = f 0 * F 0 := by
  simp [sY_pr, iteratedFDeriv_zero_apply]
  left; congr; ext i; exact i.elim0

/-- Homogeneity kills the derivatives of the wrong order. -/
lemma sY_homog {G : (Y → ℝ) → ℝ} {n : ℕ} (hG : ContDiff ℝ n G) {t s : ℝ}
    (h : ∀ φ, G (t • φ) = s * G φ) (hts : t ^ n ≠ s) (v : Fin n → Y → ℝ) :
    iteratedFDeriv ℝ n G 0 v = 0 := by
  have h1 := congrFun (congrArg DFunLike.coe ((t • ContinuousLinearMap.id ℝ (Y → ℝ)).iteratedFDeriv_comp_right
    hG 0 le_rfl)) v
  have h2 : G ∘ (t • ContinuousLinearMap.id ℝ (Y → ℝ)) = s • G := by
    ext φ; simpa using h φ
  rw [h2, iteratedFDeriv_const_smul_apply hG.contDiffAt] at h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h1
  have h3 : (fun i => (t • ContinuousLinearMap.id ℝ (Y → ℝ)) (v i)) = fun i => t • v i := by
    ext i; simp
  rw [h3, ContinuousMultilinearMap.map_smul_univ] at h1
  simp at h1
  exact h1.resolve_left fun e => hts e.symm

lemma sY_ext_contDiff (a : sY_Site d) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun φ : Y → ℝ => sY_ext Y φ a := by
  by_cases h : a ∈ Y
  · simp only [sY_ext, LinearMap.coe_mk, AddHom.coe_mk, h, dite_true]; fun_prop
  · simp only [sY_ext, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]; fun_prop

attribute [local fun_prop] sY_ext_contDiff

lemma sY_mon_contDiff (S : sY_Idx d) (x : sY_Site d) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x := by
  have h := fun a => sY_ext_contDiff (Y := Y) a (n := n)
  cases S <;> simp only [sY_mon, sY_DD, sY_D, sY_L] <;> (try split_ifs) <;> fun_prop

/-- Second derivative of a product of two linear forms. -/
lemma sY_two_lin (l m : (Y → ℝ) →L[ℝ] ℝ) (z v w : Y → ℝ) :
    iteratedFDeriv ℝ 2 (fun φ => l φ * m φ) z ![v, w] = l v * m w + l w * m v := by
  have h1 : fderiv ℝ (fun φ => l φ * m φ) = fun φ => l φ • m + m φ • l := by
    ext1 φ; exact (l.hasFDerivAt.mul m.hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun φ => l φ • m + m φ • l) (l.smulRight m + m.smulRight l) z :=
    (l.smulRight m).hasFDerivAt.add (m.smulRight l).hasFDerivAt
  rw [iteratedFDeriv_two_apply, h1, h2.fderiv]
  simp; ring

/-- The same, for linear forms given as functions. -/
lemma sY_two_lin' {l m : (Y → ℝ) → ℝ} (hl : IsLinearMap ℝ l) (hm : IsLinearMap ℝ m)
    (z v w : Y → ℝ) :
    iteratedFDeriv ℝ 2 (fun φ => l φ * m φ) z ![v, w] = l v * m w + l w * m v :=
  sY_two_lin (hl.mk' l).toContinuousLinearMap (hm.mk' m).toContinuousLinearMap z v w

lemma sY_lin_ext (a : sY_Site d) : IsLinearMap ℝ fun φ : Y → ℝ => sY_ext Y φ a :=
  ⟨fun φ ψ => by simp, fun t φ => by simp⟩

lemma sY_lin_D (μ : Fin d) (a : sY_Site d) : IsLinearMap ℝ fun φ : Y → ℝ => sY_D μ (sY_ext Y φ) a :=
  ⟨fun φ ψ => by simp [sY_D]; ring, fun t φ => by simp [sY_D]; ring⟩

lemma sY_lin_DD (μ ν : Fin d) (a : sY_Site d) :
    IsLinearMap ℝ fun φ : Y → ℝ => sY_DD μ ν (sY_ext Y φ) a := by
  unfold sY_DD
  split_ifs
  · exact ⟨fun φ ψ => by simp [sY_L]; ring, fun t φ => by simp [sY_L]; ring⟩
  · exact ⟨fun φ ψ => by simp [sY_D]; ring, fun t φ => by simp [sY_D]; ring⟩

lemma sY_lin_sub (a b : sY_Site d) :
    IsLinearMap ℝ fun φ : Y → ℝ => sY_ext Y φ a - sY_ext Y φ b :=
  ⟨fun φ ψ => by simp; ring, fun t φ => by simp; ring⟩

/-- The degree in the field. -/
def sY_deg : sY_Idx d → ℕ
  | one => 0 | four => 4 | _ => 2

lemma sY_mon_homog (S : sY_Idx d) (x : sY_Site d) (t : ℝ) (φ : Y → ℝ) :
    sY_mon S (sY_ext Y (t • φ)) x = t ^ sY_deg S * sY_mon S (sY_ext Y φ) x := by
  cases S <;> simp only [sY_mon, sY_DD, sY_D, sY_L, sY_deg, map_smul, Pi.smul_apply, smul_eq_mul] <;>
    (try split_ifs) <;> ring

lemma sY_mon_diff_zero (S : sY_Idx d) (x : sY_Site d) {n : ℕ} (h : n ≠ sY_deg S)
    (v : Fin n → Y → ℝ) :
    iteratedFDeriv ℝ n (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) 0 v = 0 :=
  sY_homog (t := 2) (s := 2 ^ sY_deg S) (sY_mon_contDiff S x) (sY_mon_homog S x 2)
    (fun h' => h (pow_right_injective₀ (by norm_num) (by norm_num) h')) v

lemma sY_half_add {A B : (Y → ℝ) → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (z : Y → ℝ) (v : Fin 2 → Y → ℝ) : iteratedFDeriv ℝ 2 (fun φ => (A φ + B φ) / 2) z v =
      (iteratedFDeriv ℝ 2 A z v + iteratedFDeriv ℝ 2 B z v) / 2 := by
  have e : (fun φ => (A φ + B φ) / 2) = (1 / 2 : ℝ) • (A + B) := by ext φ; simp; ring
  rw [e, iteratedFDeriv_const_smul_apply (f := A + B) (hA.add hB).contDiffAt,
    iteratedFDeriv_add_apply hA.contDiffAt hB.contDiffAt]
  simp; ring

lemma sY_mon_two' {S : sY_Idx d} (hS : S ≠ four) (x : sY_Site d) (z v w : Y → ℝ) :
    iteratedFDeriv ℝ 2 (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) z ![v, w] =
      sY_pol S (sY_ext Y v) (sY_ext Y w) x := by
  cases S with
  | one => simp only [sY_mon, sY_pol]; rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
  | four => exact absurd rfl hS
  | two =>
    simp only [sY_mon, sY_pol, pow_two]
    rw [sY_two_lin' (sY_lin_ext x) (sY_lin_ext x)]; ring
  | d1 μ => exact sY_two_lin' (sY_lin_ext x) (sY_lin_D μ x) z v w
  | dd p => exact sY_two_lin' (sY_lin_ext x) (sY_lin_DD _ _ x) z v w
  | gg p =>
    simp only [sY_mon, sY_pol]
    split_ifs with h
    · have h1 := sY_two_lin' (sY_lin_sub (Y := Y) (x + sY_e p.1.1) x) (sY_lin_sub (x + sY_e p.1.1) x) z v w
      have h2 := sY_two_lin' (sY_lin_sub (Y := Y) (x - sY_e p.1.1) x) (sY_lin_sub (x - sY_e p.1.1) x) z v w
      have e := sY_half_add (Y := Y) (((sY_ext_contDiff (x + sY_e p.1.1)).sub (sY_ext_contDiff x)).mul
        ((sY_ext_contDiff (x + sY_e p.1.1)).sub (sY_ext_contDiff x)))
        (((sY_ext_contDiff (x - sY_e p.1.1)).sub (sY_ext_contDiff x)).mul
        ((sY_ext_contDiff (x - sY_e p.1.1)).sub (sY_ext_contDiff x))) z ![v, w]
      simp only [pow_two]
      refine e.trans ?_
      refine (congrArg₂ (fun a b : ℝ => (a + b) / 2) h1 h2).trans ?_
      ring
    · exact sY_two_lin' (sY_lin_D _ x) (sY_lin_D _ x) z v w

lemma sY_mon_two (S : sY_Idx d) (x : sY_Site d) (v w : Y → ℝ) :
    iteratedFDeriv ℝ 2 (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) 0 ![v, w] =
      sY_pol S (sY_ext Y v) (sY_ext Y w) x := by
  by_cases h : S = four
  · subst h; exact sY_mon_diff_zero four x (by simp [sY_deg]) _
  · exact sY_mon_two' h x 0 v w

/-- Fourth derivative of `φ_x⁴` along the constant function. -/
lemma sY_mon_four {x : sY_Site d} (hx : x ∈ Y) :
    sY_Q (fun φ : Y → ℝ => sY_mon four (sY_ext Y φ) x) = 24 := by
  have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (sY_res Y 1)).iteratedFDeriv_comp_right
    (sY_mon_contDiff (Y := Y) four x (n := 4)) (0 : ℝ) (i := 4) le_rfl
  have h2 := congrFun (congrArg DFunLike.coe h1) fun _ => 1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  unfold sY_Q
  rw [← h2, ← iteratedDeriv_eq_iteratedFDeriv]
  have e : ((fun φ : Y → ℝ => sY_mon four (sY_ext Y φ) x) ∘
      (ContinuousLinearMap.toSpanSingleton ℝ (sY_res Y (1 : sY_Site d → ℝ)))) = fun t : ℝ => t ^ 4 := by
    ext t
    simp only [Function.comp, ContinuousLinearMap.toSpanSingleton_apply, sY_mon, map_smul,
      Pi.smul_apply, sY_ext_res _ hx]; simp
  rw [e, iteratedDeriv_fun_pow_zero]; norm_num [Nat.factorial]

/-- The functions of the field `∑_{x ∈ X} ∑_S c_S S_x`: the elements of `V`, summed over `X`. -/
noncomputable def sY_G (Y X : Finset (sY_Site d)) (c : sY_Idx d → ℝ) (φ : Y → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ S, c S * sY_mon S (sY_ext Y φ) x

lemma sY_G_contDiff (X : Finset (sY_Site d)) (c : sY_Idx d → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sY_G Y X c) :=
  ContDiff.sum fun x _ => ContDiff.sum fun S _ => contDiff_const.mul (sY_mon_contDiff S x)

lemma sY_G_diff (X : Finset (sY_Site d)) (c : sY_Idx d → ℝ) (n : ℕ) (z : Y → ℝ)
    (v : Fin n → Y → ℝ) : iteratedFDeriv ℝ n (sY_G Y X c) z v = ∑ x ∈ X, ∑ S, c S *
      iteratedFDeriv ℝ n (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) z v := by
  have e : sY_G Y X c = fun φ => ∑ x ∈ X, ∑ S, (fun φ : Y → ℝ => c S • sY_mon S (sY_ext Y φ) x) φ := rfl
  have h : ∀ S x, ContDiff ℝ n (fun φ : Y → ℝ => c S • sY_mon S (sY_ext Y φ) x) :=
    fun S x => contDiff_const.mul (sY_mon_contDiff S x)
  rw [e, iteratedFDeriv_sum fun x _ => ContDiff.sum fun S _ => h S x]
  simp only [Finset.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iteratedFDeriv_sum fun S _ => h S x]
  simp only [Finset.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (sY_mon_contDiff S x).contDiffAt]; rfl

end Rg
