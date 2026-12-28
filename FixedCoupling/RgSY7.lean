import FixedCoupling.RgSY6

/-!
**Lemma 2 (c)** of `t1_t7_localisation.md`: contraction with a translation invariant covariance maps
`V` to `V`, with coefficients that do not depend on the site, and `(1 - Loc) e^{Δ_C/2} P = 0`.

DIFFERENCE FROM THE TEXT. `C(a,b) = γ(a-b)` with any `γ`; symmetry of `C` is not needed. The sum over
`a, b` runs over the region `Y` of the field. `e^{Δ_C/2}` is the exponential series, which is proved to
converge (it stops after three terms). `X` is any non-empty finite set, a single site in the text.
-/

open Finset

namespace Rg
open sY_Idx

variable {d : ℕ} {Y : Finset (sY_Site d)}

/-- The quadratic form of a monomial applied to a kernel `K(p,q)` in place of `v(p) w(q)`. -/
noncomputable def sY_ker : sY_Idx d → (sY_Site d → sY_Site d → ℝ) → sY_Site d → ℝ
  | one, _, _ => 0
  | four, _, _ => 0
  | two, K, x => 2 * K x x
  | d1 μ, K, x => sY_D μ (K x) x + sY_D μ (fun p => K p x) x
  | dd p, K, x => sY_DD p.1.1 p.1.2 (K x) x + sY_DD p.1.1 p.1.2 (fun q => K q x) x
  | gg p, K, x => if p.1.1 = p.1.2 then
      (K (x + sY_e p.1.1) (x + sY_e p.1.1) - K (x + sY_e p.1.1) x - K x (x + sY_e p.1.1) + K x x) +
      (K (x - sY_e p.1.1) (x - sY_e p.1.1) - K (x - sY_e p.1.1) x - K x (x - sY_e p.1.1) + K x x)
      else sY_D p.1.1 (fun a => sY_D p.1.2 (K a) x) x +
        sY_D p.1.1 (fun b => sY_D p.1.2 (fun a => K a b) x) x

lemma sY_ker_prod (S : sY_Idx d) (v w : sY_Site d → ℝ) (x : sY_Site d) :
    sY_ker S (fun p q => v p * w q) x = sY_pol S v w x := by
  cases S <;> simp only [sY_ker, sY_pol, sY_DD, sY_D, sY_L] <;> (try split_ifs) <;> ring

/-- `sY_ker` as a linear map in the kernel. -/
noncomputable def sY_kerL (S : sY_Idx d) (x : sY_Site d) :
    (sY_Site d → sY_Site d → ℝ) →ₗ[ℝ] ℝ where
  toFun K := sY_ker S K x
  map_add' K K' := by
    cases S <;> simp only [sY_ker, sY_DD, sY_D, sY_L, Pi.add_apply] <;> (try split_ifs) <;> ring
  map_smul' t K := by
    cases S <;> simp only [sY_ker, sY_DD, sY_D, sY_L, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      (try split_ifs) <;> ring

/-- The value depends on the kernel near `x` only. -/
lemma sY_ker_congr {x : sY_Site d} (h : sY_Near Y x) {K K' : sY_Site d → sY_Site d → ℝ}
    (hK : ∀ p ∈ Y, ∀ q ∈ Y, K p q = K' p q) (S : sY_Idx d) : sY_ker S K x = sY_ker S K' x := by
  obtain ⟨h0, h1, h2, h3⟩ := sY_near_mem h
  cases S with
  | one => rfl
  | four => rfl
  | two => simp only [sY_ker, hK _ h0 _ h0]
  | d1 μ => simp only [sY_ker, sY_D, hK _ h0 _ (h1 _), hK _ h0 _ (h2 _), hK _ (h1 _) _ h0, hK _ (h2 _) _ h0]
  | dd p =>
    simp only [sY_ker, sY_DD]
    split_ifs with e
    · simp only [sY_L, hK _ h0 _ h0, hK _ h0 _ (h1 _), hK _ h0 _ (h2 _), hK _ (h1 _) _ h0, hK _ (h2 _) _ h0]
    · obtain ⟨a, b, c, e⟩ := h3 _ _ e
      simp only [sY_D, hK _ h0 _ a, hK _ h0 _ b, hK _ h0 _ c, hK _ h0 _ e, hK _ a _ h0, hK _ b _ h0,
        hK _ c _ h0, hK _ e _ h0]
  | gg p =>
    simp only [sY_ker]
    split_ifs with e
    · simp only [hK _ h0 _ h0, hK _ h0 _ (h1 _), hK _ h0 _ (h2 _), hK _ (h1 _) _ h0, hK _ (h2 _) _ h0,
        hK _ (h1 _) _ (h1 _), hK _ (h2 _) _ (h2 _)]
    · simp only [sY_D, hK _ (h1 _) _ (h1 _), hK _ (h2 _) _ (h2 _), hK _ (h1 _) _ (h2 _),
        hK _ (h2 _) _ (h1 _)]

/-- For a translation invariant kernel the value does not depend on `x`. -/
lemma sY_ker_trans (S : sY_Idx d) (γ : sY_Site d → ℝ) (x : sY_Site d) :
    sY_ker S (fun p q => γ (p - q)) x = sY_ker S (fun p q => γ (p - q)) 0 := by
  have e : ∀ K : sY_Site d → sY_Site d → ℝ, sY_ker S K x = sY_ker S (fun p q => K (x + p) (x + q)) 0 := by
    intro K
    cases S <;> simp only [sY_ker, sY_DD, sY_D, sY_L, sub_eq_add_neg, zero_add, add_zero, add_assoc]
  rw [e]; simp only [add_sub_add_left_eq_sub]

/-- The contraction `Δ_C = ∑_{a,b} C(a,b) ∂_a ∂_b` with `C(a,b) = γ(a-b)`. -/
noncomputable def sY_Lap (γ : sY_Site d → ℝ) (F : (Y → ℝ) → ℝ) (φ : Y → ℝ) : ℝ :=
  ∑ a : Y, ∑ b : Y, γ ((a : sY_Site d) - b) * iteratedFDeriv ℝ 2 F φ ![Pi.single a 1, Pi.single b 1]

/-- The action of the contraction on the coefficients. -/
noncomputable def sY_DC (γ : sY_Site d → ℝ) (c : sY_Idx d → ℝ) : sY_Idx d → ℝ
  | one => ∑ S, c S * sY_ker S (fun p q => γ (p - q)) 0
  | two => 12 * γ 0 * c four
  | _ => 0

lemma sY_ext_single (a : Y) (p : sY_Site d) :
    sY_ext Y (Pi.single a 1) p = if p = a then 1 else 0 := by
  by_cases h : p ∈ Y
  · simp [sY_ext, h, Pi.single_apply, Subtype.ext_iff]
  · have : p ≠ a := fun e => h (e ▸ a.2)
    simp [sY_ext, h, this]

lemma sY_sum_kernel (γ : sY_Site d → ℝ) {p q : sY_Site d} (hp : p ∈ Y) (hq : q ∈ Y) :
    ∑ a : Y, ∑ b : Y, γ ((a : sY_Site d) - b) *
      (sY_ext Y (Pi.single a 1) p * sY_ext Y (Pi.single b 1) q) = γ (p - q) := by
  simp only [sY_ext_single]
  rw [Finset.sum_eq_single ⟨p, hp⟩, Finset.sum_eq_single ⟨q, hq⟩]
  · simp
  · intro b _ hb
    have : q ≠ b := fun e => hb (Subtype.ext e.symm)
    simp [this]
  · simp
  · intro a _ ha
    have : p ≠ a := fun e => ha (Subtype.ext e.symm)
    simp [this]
  · simp

/-- Second derivative of a fourth power of a linear form. -/
lemma sY_two_pow (l : (Y → ℝ) →L[ℝ] ℝ) (z v w : Y → ℝ) :
    iteratedFDeriv ℝ 2 (fun φ => l φ ^ 4) z ![v, w] = 12 * l z ^ 2 * (l v * l w) := by
  have h1 : fderiv ℝ (fun φ => l φ ^ 4) = fun φ => (4 * l φ ^ 3) • l := by
    ext1 φ
    have := (hasDerivAt_pow 4 (l φ)).comp_hasFDerivAt φ (l.hasFDerivAt (x := φ))
    simp only [Function.comp_def] at this
    rw [this.fderiv]; ext; simp
  have h2 : HasFDerivAt (fun φ => (4 * l φ ^ 3) • l) ((4 * (3 * l z ^ 2)) • l.smulRight l) z := by
    have := (((hasDerivAt_pow 3 (l z)).comp_hasFDerivAt z (l.hasFDerivAt (x := z))).const_mul 4).smul_const l
    refine HasFDerivAt.congr_fderiv this ?_
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    change 4 * (((3 : ℕ) : ℝ) * l z ^ (3 - 1) * l a) * l b = 4 * (3 * l z ^ 2) * (l a * l b)
    push_cast; ring
  rw [iteratedFDeriv_two_apply, h1, h2.fderiv]
  change (4 * (3 * l z ^ 2)) * (l v * l w) = _; ring

lemma sY_Lap_mon (γ : sY_Site d → ℝ) (S : sY_Idx d) {x : sY_Site d} (hx : sY_Near Y x) (φ : Y → ℝ) :
    ∑ a : Y, ∑ b : Y, γ ((a : sY_Site d) - b) * iteratedFDeriv ℝ 2
      (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) φ ![Pi.single a 1, Pi.single b 1] =
      sY_ker S (fun p q => γ (p - q)) 0 +
        (if S = four then 12 * γ 0 else 0) * sY_mon two (sY_ext Y φ) x := by
  by_cases h : S = four
  · subst h
    have e : ∀ v w, iteratedFDeriv ℝ 2 (fun φ : Y → ℝ => sY_mon four (sY_ext Y φ) x) φ ![v, w] =
        12 * sY_ext Y φ x ^ 2 * (sY_ext Y v x * sY_ext Y w x) := fun v w =>
      sY_two_pow ((sY_lin_ext (Y := Y) x).mk' _).toContinuousLinearMap φ v w
    have := sY_sum_kernel γ (sY_near_mem hx).1 (sY_near_mem hx).1
    rw [sub_self] at this
    simp only [e]; simp only [sY_ker, sY_mon, ite_true, zero_add]
    rw [← this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [sY_mon_two' h, ite_eq_right h, zero_mul, add_zero, ← sY_ker_prod]
    rw [← sY_ker_trans S γ x, ← sY_ker_congr hx (K := ∑ a : Y, ∑ b : Y, γ ((a : sY_Site d) - b) •
      fun p q => sY_ext Y (Pi.single a 1) p * sY_ext Y (Pi.single b 1) q)]
    · change _ = sY_kerL S x _
      simp only [map_sum, map_smul]; rfl
    · intro p hp q hq
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sY_sum_kernel γ hp hq

/-- **Lemma 2 (c)**: `Δ_C` maps the element of `V` with coefficients `c` to the one with
coefficients `sY_DC γ c`, which do not depend on the site. -/
theorem sY_Lap_G (γ : sY_Site d → ℝ) {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x)
    (c : sY_Idx d → ℝ) : sY_Lap γ (sY_G Y X c) = sY_G Y X (sY_DC γ c) := by
  ext φ
  have h : sY_Lap γ (sY_G Y X c) φ = ∑ x ∈ X, ∑ S, c S * ∑ a : Y, ∑ b : Y,
      γ ((a : sY_Site d) - b) * iteratedFDeriv ℝ 2
        (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) φ ![Pi.single a 1, Pi.single b 1] := by
    simp only [sY_Lap, sY_G_diff, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [sY_Lap_mon γ _ (hX x hx), mul_add, Finset.sum_add_distrib]
  rw [sY_sum_idx fun S => sY_DC γ c S * _]
  simp only [sY_DC, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  · simp [sY_mon]
  · rw [Finset.sum_eq_single four]
    · simp; ring
    · intro S _ hS; simp [hS]
    · simp

/-- Coefficients of `e^{Δ_C/2} P`. -/
noncomputable def sY_eC (γ : sY_Site d → ℝ) (c : sY_Idx d → ℝ) : sY_Idx d → ℝ :=
  c + (1 / 2 : ℝ) • sY_DC γ c + (1 / 8 : ℝ) • sY_DC γ (sY_DC γ c)

lemma sY_DC_three (γ : sY_Site d → ℝ) (c : sY_Idx d → ℝ) :
    sY_DC γ (sY_DC γ (sY_DC γ c)) = 0 := by
  have h4 : ∀ c : sY_Idx d → ℝ, sY_DC γ c four = 0 := fun c => rfl
  have h2 : ∀ c : sY_Idx d → ℝ, sY_DC γ (sY_DC γ c) two = 0 := fun c => by simp [sY_DC]
  have h1 : ∀ c S, S ≠ one → sY_DC γ (sY_DC γ c) S = 0 := fun c S hS => by
    cases S with
    | one => exact absurd rfl hS
    | two => exact h2 c
    | _ => rfl
  funext S
  cases S with
  | one =>
    change ∑ S, _ = _
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : S = one
    · subst hS; simp [sY_ker]
    · rw [h1 c S hS, zero_mul]
  | two => simp [sY_DC]
  | _ => rfl

/-- The exponential series `e^{Δ_C/2} P` of an element of `V` converges (it has three terms) to
an element of `V` with coefficients that do not depend on the site. -/
theorem sY_exp_G (γ : sY_Site d → ℝ) {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x)
    (c : sY_Idx d → ℝ) (φ : Y → ℝ) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (1 / 2) ^ k * ((sY_Lap γ)^[k] (sY_G Y X c)) φ)
      (sY_G Y X (sY_eC γ c) φ) := by
  have it : ∀ k, (sY_Lap γ)^[k] (sY_G Y X c) = sY_G Y X ((sY_DC γ)^[k] c) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, sY_Lap_G γ hX, Function.iterate_succ_apply']
  have h0 : ∀ k, (sY_DC γ)^[k + 3] c = 0 := fun k => by
    induction k with
    | zero => exact sY_DC_three γ c
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by ring, Function.iterate_succ_apply', ih]
      funext S; cases S <;> simp [sY_DC]
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range 3)
    (f := fun k : ℕ => (k.factorial : ℝ)⁻¹ * (1 / 2) ^ k * ((sY_Lap γ)^[k] (sY_G Y X c)) φ)
    (fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (by simpa using hk))
      rw [it, h0]; simp [sY_G])
  convert hs using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, it, Function.iterate_succ_apply',
    Function.iterate_zero, id, sY_G, sY_eC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, zero_add]
  norm_num [Nat.factorial, mul_assoc]

/-- **Lemma 2 (c)**: `(1 - Loc) e^{Δ_C/2} P = 0` for `P` in `V` (for `X = {x}` this is the
statement of the note). -/
theorem sY_one_sub_loc_exp (γ : sY_Site d → ℝ) {X : Finset (sY_Site d)}
    (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty) (c : sY_Idx d → ℝ) :
    let E : (Y → ℝ) → ℝ := fun φ =>
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (1 / 2) ^ k * ((sY_Lap γ)^[k] (sY_G Y X c)) φ
    E - sY_G Y X (sY_loc X E) = 0 := by
  intro E
  have : E = sY_G Y X (sY_eC γ c) := funext fun φ => (sY_exp_G γ hX c φ).tsum_eq
  rw [this, sY_loc_proj hX h0, sub_self]

end Rg
