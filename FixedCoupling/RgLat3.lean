import Mathlib

/-!
# Algebra in the proof of Proposition `prop:step` of `small_coupling_revised.tex`, part 1

* `Rg.lat_heat` : `e^(½ Δ_C)` on polynomials, `Δ_C = ∑ C(x,y) ∂_x ∂_y`, and its group law.
* `Rg.lat_F_add` : `F_(w+Γ)[A;A'] = e^(½Δ_Γ) F_w[e^(-½Δ_Γ)A; e^(-½Δ_Γ)A'] + F_Γ[A;A']`.
* `Rg.lat_Wrec` : equation (Wrec).
* `Rg.lat_pert` : equation (pert), the perturbative identity, for every site.
* `Rg.lat_pert_poly` : (pert) for polynomials in the fields.
* `Rg.lat_lin2` : the splitting of `I (1-Loc)(K/I)` after (lin2) in Step 7.
* `Rg.lat_map5` : the formula for `Ĩ^B - I⁺(B)` in Map 5, and its bound.
* `Rg.lat_invariance` : the arithmetic of the paragraph *Invariance*.

Differences from the text. `Loc_x` is any linear map with `(1-Loc_x) e^(½Δ_Γ) Loc_x = 0`. This is a
hypothesis here; for the localisation of (T1) it is proved in `RgSY7` (`sY_one_sub_loc_exp`), for
functions on fields instead of polynomials. `E₊ θ A` for a polynomial `A` is `e^(½Δ_(Γ₊)) A`, and
`Cov₊[θA;θA']` is `e^(½Δ)(A A') - e^(½Δ)A · e^(½Δ)A'`; that this is the Gaussian expectation (Wick)
is not proved here. Nothing is assumed about the coefficients of the potentials, so they may vary
with the site, as claimed in the text.
-/

open Finset

namespace Rg

/-! ### `(pert)` for abstract operators -/

section Pert

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `F_C[A;A'] = e^(½Δ_C)(e^(-½Δ_C)A · e^(-½Δ_C)A') - A A'`, with `S = e^(½Δ_C)`. -/
def lat_F (S : R ≃ₗ[ℝ] R) (A A' : R) : R := S (S.symm A * S.symm A') - A * A'

/-- `W = ½ (1 - Loc) F_w`. -/
noncomputable def lat_W (S : R ≃ₗ[ℝ] R) (Loc : R →ₗ[ℝ] R) (A A' : R) : R :=
  (1 / 2 : ℝ) • (lat_F S A A' - Loc (lat_F S A A'))

/-- `Cov₊[θA;θA']`, with `T = E₊θ`. -/
def lat_Cv (T : R ≃ₗ[ℝ] R) (A A' : R) : R := T (A * A') - T A * T A'

theorem lat_F_add (Sw T : R ≃ₗ[ℝ] R) (A A' : R) :
    lat_F (Sw.trans T) A A' = T (lat_F Sw (T.symm A) (T.symm A')) + lat_F T A A' := by
  simp only [lat_F, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, map_sub]
  ring

/-- `Cov₊[θA;θA'] = F_(Γ₊)[E₊θA; E₊θA']`. -/
theorem lat_Cv_eq (T : R ≃ₗ[ℝ] R) (A A' : R) : lat_Cv T A A' = lat_F T (T A) (T A') := by
  simp [lat_Cv, lat_F]

/-- Equation (Wrec). -/
theorem lat_Wrec (Sw T : R ≃ₗ[ℝ] R) (Loc : R →ₗ[ℝ] R) (hL : ∀ a, T (Loc a) = Loc (T (Loc a)))
    (A A' : R) : lat_W (Sw.trans T) Loc A A' =
      (fun a => a - Loc a) (T (lat_W Sw Loc (T.symm A) (T.symm A')) + (1 / 2 : ℝ) • lat_F T A A') := by
  have h := hL (lat_F Sw (T.symm A) (T.symm A'))
  simp only [lat_W, lat_F_add, map_smul, map_sub, map_add]
  rw [← h]
  module

/-- Equation (pert): `E₊θW(x) + ½ Cov₊[θV_x;θV(Λ)] - P(x) = W₊[E₊θV](x)`,
`P(x) = Loc_x(E₊θW(x) + ½ Cov₊[θV_x;θV(Λ)])`. Here `A = V_x`, `A' = V(Λ)`, `Loc = Loc_x`. -/
theorem lat_pert (Sw T : R ≃ₗ[ℝ] R) (Loc : R →ₗ[ℝ] R) (hL : ∀ a, T (Loc a) = Loc (T (Loc a)))
    (A A' : R) :
    T (lat_W Sw Loc A A') + (1 / 2 : ℝ) • lat_Cv T A A'
      - Loc (T (lat_W Sw Loc A A') + (1 / 2 : ℝ) • lat_Cv T A A')
      = lat_W (Sw.trans T) Loc (T A) (T A') := by
  rw [lat_Wrec Sw T Loc hL, lat_Cv_eq]
  simp

end Pert

/-! ### The exponential of a locally nilpotent operator -/

section Heat

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `∑_(k<N) a^k p / k!`. -/
noncomputable def lat_eN (a : Module.End ℝ V) (N : ℕ) (p : V) : V :=
  ∑ k ∈ range N, (k.factorial : ℝ)⁻¹ • (a ^ k) p

theorem lat_pow_zero {a : Module.End ℝ V} {n m : ℕ} (h : n ≤ m) {p : V} (hp : (a ^ n) p = 0) :
    (a ^ m) p = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_apply_eq_comp, hp, map_zero]

theorem lat_eN_eq {a : Module.End ℝ V} {n m : ℕ} (h : n ≤ m) {p : V} (hp : (a ^ n) p = 0) :
    lat_eN a m p = lat_eN a n p := by
  unfold lat_eN
  symm
  refine sum_subset (range_subset_range.2 h) fun k _ hk => ?_
  rw [lat_pow_zero (by simpa using hk) hp, smul_zero]

/-- `e^a` for a locally nilpotent `a`. -/
noncomputable def lat_exp (a : Module.End ℝ V) (ha : ∀ p, ∃ n, (a ^ n) p = 0) : V →ₗ[ℝ] V where
  toFun p := lat_eN a (ha p).choose p
  map_add' p q := by
    let N := max (ha p).choose (max (ha q).choose (ha (p + q)).choose)
    have h1 : (ha p).choose ≤ N := le_max_left _ _
    have h2 : (ha q).choose ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : (ha (p + q)).choose ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    rw [← lat_eN_eq h1 (ha p).choose_spec, ← lat_eN_eq h2 (ha q).choose_spec,
      ← lat_eN_eq h3 (ha (p + q)).choose_spec]
    simp [lat_eN, sum_add_distrib]
  map_smul' r p := by
    let N := max (ha p).choose (ha (r • p)).choose
    have h1 : (ha p).choose ≤ N := le_max_left _ _
    have h2 : (ha (r • p)).choose ≤ N := le_max_right _ _
    rw [← lat_eN_eq h1 (ha p).choose_spec, ← lat_eN_eq h2 (ha (r • p)).choose_spec]
    simp only [lat_eN, map_smul, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun k _ => smul_comm _ _ _

theorem lat_exp_eq {a : Module.End ℝ V} (ha : ∀ p, ∃ n, (a ^ n) p = 0) {n : ℕ} {p : V}
    (hp : (a ^ n) p = 0) : lat_exp a ha p = lat_eN a n p := by
  change lat_eN a (ha p).choose p = _
  rw [← lat_eN_eq (le_max_left _ n) (ha p).choose_spec, ← lat_eN_eq (le_max_right _ n) hp]

/-- `e^(a+b) = e^a e^b` for commuting `a`, `b` such that long words in them kill every vector. -/
theorem lat_exp_add {a b : Module.End ℝ V} (hab : Commute a b)
    (h : ∀ p, ∃ n, ∀ i j, n ≤ i + j → (a ^ i) ((b ^ j) p) = 0)
    (ha : ∀ p, ∃ n, (a ^ n) p = 0) (hb : ∀ p, ∃ n, (b ^ n) p = 0)
    (hs : ∀ p, ∃ n, ((a + b) ^ n) p = 0) (p : V) :
    lat_exp (a + b) hs p = lat_exp a ha (lat_exp b hb p) := by
  obtain ⟨n, hn⟩ := h p
  have hbn : (b ^ n) p = 0 := by simpa using hn 0 n (by simp)
  have hpow : ∀ k, (k.factorial : ℝ)⁻¹ • ((a + b) ^ k) p =
      ∑ ij ∈ antidiagonal k, ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (a ^ ij.1) ((b ^ ij.2) p) := by
    intro k
    rw [hab.add_pow', LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun ij hij => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have hk := HasAntidiagonal.mem_antidiagonal.1 hij
    rw [← hk, Nat.cast_add_choose ℝ]
    have := Nat.factorial_ne_zero (ij.1 + ij.2)
    field_simp
  have hsn : ((a + b) ^ n) p = 0 := by
    have h1 := hpow n
    rw [sum_eq_zero fun ij hij => by rw [hn _ _ (HasAntidiagonal.mem_antidiagonal.1 hij).ge, smul_zero]] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by positivity)
  have han : (a ^ n) (lat_eN b n p) = 0 := by
    simp only [lat_eN, map_sum, map_smul]
    exact sum_eq_zero fun j _ => by rw [hn n j (by omega), smul_zero]
  rw [lat_exp_eq hs hsn, lat_exp_eq hb hbn, lat_exp_eq ha han]
  calc lat_eN (a + b) n p = ∑ k ∈ range n, ∑ ij ∈ antidiagonal k,
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (a ^ ij.1) ((b ^ ij.2) p) :=
        sum_congr rfl fun k _ => hpow k
    _ = ∑ ij ∈ (range n ×ˢ range n).filter (fun ij => ij.1 + ij.2 < n),
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (a ^ ij.1) ((b ^ ij.2) p) := by
        rw [sum_sigma']
        refine sum_nbij' (fun x => x.2) (fun ij => ⟨ij.1 + ij.2, ij⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨k, ij⟩ hx
          simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
          simp only [mem_filter, mem_product, mem_range]
          omega
        · intro ij hx
          simp only [mem_filter, mem_product, mem_range] at hx
          simpa using hx.2
        · rintro ⟨k, ij⟩ hx
          simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨-, rfl⟩ := hx
          rfl
        · intro ij _; rfl
        · intro x _; rfl
    _ = ∑ ij ∈ range n ×ˢ range n,
        ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (a ^ ij.1) ((b ^ ij.2) p) := by
        refine sum_subset (filter_subset _ _) fun ij h1 h2 => ?_
        rw [hn _ _ (by simp only [mem_filter, h1, true_and, not_lt] at h2; exact h2), smul_zero]
    _ = _ := by
        rw [sum_product]
        simp only [lat_eN, map_sum, map_smul, smul_sum, smul_smul]

end Heat

/-! ### The heat operator on polynomials -/

section Poly

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- `½ Δ_C`, `Δ_C = ∑_(x,y) C(x,y) ∂_x ∂_y`. -/
noncomputable def lat_lap (C : σ → σ → ℝ) : Module.End ℝ (MvPolynomial σ ℝ) :=
  (1 / 2 : ℝ) • ∑ x, ∑ y, C x y • ((pderiv x).toLinearMap * (pderiv y).toLinearMap)

theorem lat_lap_apply (C : σ → σ → ℝ) (p : MvPolynomial σ ℝ) :
    lat_lap C p = (1 / 2 : ℝ) • ∑ x, ∑ y, C x y • pderiv x (pderiv y p) := by
  simp [lat_lap, LinearMap.sum_apply]

theorem lat_lap_add (C C' : σ → σ → ℝ) : lat_lap (C + C') = lat_lap C + lat_lap C' := by
  simp only [lat_lap, Pi.add_apply, add_smul, sum_add_distrib, smul_add]

theorem lat_lap_comm (C C' : σ → σ → ℝ) : Commute (lat_lap C) (lat_lap C') := by
  have h : ∀ x y : σ, Commute (pderiv (R := ℝ) x).toLinearMap (pderiv y).toLinearMap := by
    intro x y
    refine LinearMap.ext fun p => ?_
    exact pderiv_comm x y p
  unfold lat_lap
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
  refine Commute.sum_right _ _ _ fun x' _ => Commute.sum_right _ _ _ fun y' _ => ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact ((h x x').mul_right (h x y')).mul_left ((h y x').mul_right (h y y'))

/-- Polynomials of degree less than `n`. -/
def lat_deg (σ : Type*) (n : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) where
  carrier := {p | ∀ m, p.coeff m ≠ 0 → m.degree < n}
  add_mem' := by
    intro p q hp hq m hm
    by_contra h
    have h1 : p.coeff m = 0 := by by_contra h1; exact h (hp m h1)
    have h2 : q.coeff m = 0 := by by_contra h2; exact h (hq m h2)
    simp [h1, h2] at hm
  zero_mem' := by intro m hm; simp at hm
  smul_mem' := by
    intro r p hp m hm
    refine hp m fun h => hm ?_
    simp [h]

omit [Fintype σ] in
theorem lat_deg_pderiv {n : ℕ} {p : MvPolynomial σ ℝ} (hp : p ∈ lat_deg σ (n + 1)) (x : σ) :
    pderiv x p ∈ lat_deg σ n := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h := hp (m + Finsupp.single x 1) fun h => hm (by simp [h])
  rw [map_add, Finsupp.degree_single] at h
  omega

omit [Fintype σ] in
theorem lat_deg_mono {n m : ℕ} (h : n ≤ m) : lat_deg σ n ≤ lat_deg σ m :=
  fun _ hp k hk => (hp k hk).trans_le h

omit [Fintype σ] in
theorem lat_deg_zero {p : MvPolynomial σ ℝ} (hp : p ∈ lat_deg σ 0) : p = 0 := by
  ext m
  by_contra h
  exact absurd (hp m (by simpa using h)) (Nat.not_lt_zero _)

omit [Fintype σ] in
theorem lat_deg_ex (p : MvPolynomial σ ℝ) : ∃ n, p ∈ lat_deg σ n := by
  refine ⟨p.support.sup (fun m => m.degree) + 1, fun m hm => Nat.lt_succ_of_le ?_⟩
  exact le_sup (f := fun m : σ →₀ ℕ => m.degree) (mem_support_iff.2 hm)

theorem lat_deg_lap (C : σ → σ → ℝ) {n : ℕ} {p : MvPolynomial σ ℝ} (hp : p ∈ lat_deg σ (n + 1)) :
    lat_lap C p ∈ lat_deg σ n := by
  rw [lat_lap_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ ?_)
  exact lat_deg_pderiv (lat_deg_mono (Nat.le_succ n) (lat_deg_pderiv hp y)) x

theorem lat_deg_pow (C : σ → σ → ℝ) (k n : ℕ) {p : MvPolynomial σ ℝ} (hp : p ∈ lat_deg σ n) :
    (lat_lap C ^ k) p ∈ lat_deg σ (n - k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rcases Nat.eq_zero_or_pos (n - k) with h | h
    · rw [h] at ih
      rw [lat_deg_zero ih, map_zero]; exact Submodule.zero_mem _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hm] at ih
      have : n - (k + 1) = m := by omega
      rw [this]; exact lat_deg_lap C ih

theorem lat_lap_nil (C : σ → σ → ℝ) (p : MvPolynomial σ ℝ) : ∃ n, (lat_lap C ^ n) p = 0 := by
  obtain ⟨n, hn⟩ := lat_deg_ex p
  exact ⟨n, lat_deg_zero (by simpa using lat_deg_pow C n n hn)⟩

theorem lat_heat_add' (C C' : σ → σ → ℝ) (p : MvPolynomial σ ℝ) :
    lat_exp _ (lat_lap_nil (C + C')) p = lat_exp _ (lat_lap_nil C) (lat_exp _ (lat_lap_nil C') p) := by
  have h := lat_exp_add (lat_lap_comm C C') (fun p => by
    obtain ⟨n, hn⟩ := lat_deg_ex p
    refine ⟨n, fun i j hij => lat_deg_zero ?_⟩
    have := lat_deg_pow C i _ (lat_deg_pow C' j n hn)
    rwa [show n - j - i = 0 by omega] at this) (lat_lap_nil C) (lat_lap_nil C')
    (fun p => by rw [← lat_lap_add]; exact lat_lap_nil _ p) p
  rw [← h]
  congr 1
  simp only [lat_lap_add]

theorem lat_heat_zero (p : MvPolynomial σ ℝ) : lat_exp _ (lat_lap_nil (0 : σ → σ → ℝ)) p = p := by
  have h0 : lat_lap (0 : σ → σ → ℝ) = 0 := by simp [lat_lap]
  rw [lat_exp_eq _ (n := 1) (by simp [h0])]
  simp [lat_eN]

/-- `e^(½ Δ_C)` on polynomials in the fields, `Δ_C = ∑_(x,y) C(x,y) ∂_x ∂_y`. Its inverse is
`e^(-½ Δ_C)`. -/
noncomputable def lat_heat (C : σ → σ → ℝ) : MvPolynomial σ ℝ ≃ₗ[ℝ] MvPolynomial σ ℝ :=
  LinearEquiv.ofLinearMap (lat_exp _ (lat_lap_nil C)) (lat_exp _ (lat_lap_nil (-C)))
    (LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, ← lat_heat_add', add_neg_cancel, lat_heat_zero]; rfl)
    (LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, ← lat_heat_add', neg_add_cancel, lat_heat_zero]; rfl)

/-- `e^(½Δ_(w+Γ)) = e^(½Δ_Γ) e^(½Δ_w)`. -/
theorem lat_heat_add (w Γ : σ → σ → ℝ) : lat_heat (w + Γ) = (lat_heat w).trans (lat_heat Γ) := by
  refine LinearEquiv.ext fun p => ?_
  rw [LinearEquiv.trans_apply, add_comm]
  exact lat_heat_add' Γ w p

/-- Equation (pert) for polynomials in the fields, with `e^(½Δ_C)` as in the text. -/
theorem lat_pert_poly (w Γ : σ → σ → ℝ) (Loc : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
    (hL : ∀ a, lat_heat Γ (Loc a) = Loc (lat_heat Γ (Loc a))) (A A' : MvPolynomial σ ℝ) :
    lat_heat Γ (lat_W (lat_heat w) Loc A A') + (1 / 2 : ℝ) • lat_Cv (lat_heat Γ) A A'
      - Loc (lat_heat Γ (lat_W (lat_heat w) Loc A A') + (1 / 2 : ℝ) • lat_Cv (lat_heat Γ) A A')
      = lat_W (lat_heat (w + Γ)) Loc (lat_heat Γ A) (lat_heat Γ A') := by
  rw [lat_heat_add]; exact lat_pert _ _ Loc hL A A'

end Poly

/-! ### Step 7: the linear part of `K^(2)` -/

/-- `I(1-Loc)(K/I) = K(1-Loc)(1-Iβ) + I(1-Loc)(βK)` if `Loc(1-Iβ) = 0` and
`Loc((I⁻¹-β)K) = 0`. -/
theorem lat_lin2 {R : Type*} [CommRing R] [Module ℝ R] (Loc : R →ₗ[ℝ] R) (I J β K : R) (hI : I * J = 1)
    (h1 : Loc (1 - I * β) = 0) (h2 : Loc ((J - β) * K) = 0) :
    I * (K * J - Loc (K * J)) =
      K * ((1 - I * β) - Loc (1 - I * β)) + I * (β * K - Loc (β * K)) := by
  have h3 : Loc (K * J) = Loc (β * K) := by
    have : K * J = (J - β) * K + β * K := by ring
    rw [this, map_add, h2, zero_add]
  rw [h1, h3]
  linear_combination K * hI

/-! ### Map 5 -/

/-- `Ĩ^B - I⁺(B) = e^(-U(B)) ∑_(|S| ≥ 2) ∏_(b∈S) W(b)`. -/
theorem lat_map5 {R ι : Type*} [CommRing R] [DecidableEq ι] (B : Finset ι) (e W : ι → R) :
    ∏ b ∈ B, e b * (1 + W b) - (∏ b ∈ B, e b) * (1 + ∑ b ∈ B, W b) =
      (∏ b ∈ B, e b) * ∑ S ∈ B.powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, W b := by
  have h1 : ∏ b ∈ B, (1 + W b) = ∑ S ∈ B.powerset, ∏ b ∈ S, W b := prod_one_add _
  have h2 : ∑ S ∈ B.powerset, ∏ b ∈ S, W b =
      (∑ S ∈ B.powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, W b) + (1 + ∑ b ∈ B, W b) := by
    rw [← sum_filter_add_sum_filter_not B.powerset (fun S => 2 ≤ S.card)]
    congr 1
    have h3 : B.powerset.filter (fun S => ¬ 2 ≤ S.card) = insert ∅ (B.image fun b => {b}) := by
      ext S
      simp only [mem_filter, mem_powerset, not_le, mem_insert, mem_image]
      constructor
      · rintro ⟨h, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h0 | h1
        · exact Or.inl (card_eq_zero.1 (by omega))
        · obtain ⟨b, rfl⟩ := card_eq_one.1 h1
          exact Or.inr ⟨b, by simpa using h, rfl⟩
      · rintro (rfl | ⟨b, hb, rfl⟩) <;> simp [*]
    rw [h3, sum_insert (by simp), prod_empty, sum_image (by simp)]
    simp
  rw [prod_mul_distrib, h1, h2]
  ring

/-- The bound for the sum in Map 5: with `w ≤ δ Q⁶` on at most `n` blocks it is at most
`n² δ² Q¹² exp(6 n δ^(1/6) Q)`. In the text `n = L⁴`, `Q = P_B`. -/
theorem lat_map5_bound {ι : Type*} [DecidableEq ι] (B : Finset ι) {n : ℕ} (hn : B.card ≤ n) {δ Q : ℝ}
    (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (w : ι → ℝ) (h0 : ∀ b ∈ B, 0 ≤ w b) (hw : ∀ b ∈ B, w b ≤ δ * Q ^ 6) :
    ∑ S ∈ B.powerset.filter (fun S => 2 ≤ S.card), ∏ b ∈ S, w b ≤
      n ^ 2 * δ ^ 2 * Q ^ 12 * Real.exp (6 * n * δ ^ (1 / 6 : ℝ) * Q) := by
  have key : ∀ B : Finset ι, (∀ b ∈ B, 0 ≤ w b) →
      ∏ b ∈ B, (1 + w b) - 1 ≤ (∑ b ∈ B, w b) * ∏ b ∈ B, (1 + w b) ∧
      ∏ b ∈ B, (1 + w b) - (1 + ∑ b ∈ B, w b) ≤ (∑ b ∈ B, w b) ^ 2 * ∏ b ∈ B, (1 + w b) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun b hb => h b (by simp [hb])
      have ha0 := h a (by simp)
      have hs0 : 0 ≤ ∑ b ∈ s, w b := sum_nonneg fun b hb => h b (by simp [hb])
      have hp1 : 1 ≤ ∏ b ∈ s, (1 + w b) := by
        have hh : ∏ _b ∈ s, (1:ℝ) ≤ ∏ b ∈ s, (1 + w b) := prod_le_prod₀ (fun _ _ => zero_le_one) fun b hb =>
          (le_add_of_nonneg_right (h b (by simp [hb])) : (1:ℝ) ≤ 1 + w b)
        rwa [prod_const_one] at hh
      rw [prod_insert ha, sum_insert ha]
      set p := ∏ b ∈ s, (1 + w b)
      set q := ∑ b ∈ s, w b
      constructor
      · nlinarith [mul_nonneg ha0 hs0, mul_nonneg (mul_nonneg ha0 hs0) (by linarith : 0 ≤ p),
          mul_nonneg (mul_nonneg ha0 ha0) (by linarith : 0 ≤ p)]
      · have p0 : 0 ≤ p := by linarith
        have e1 : 0 ≤ w a * (w a * p) := by positivity
        have e2 : 0 ≤ w a * (q * p) := by positivity
        have e3 : 0 ≤ (w a + q) ^ 2 * (w a * p) := by positivity
        have e4 := mul_le_mul_of_nonneg_left i1 ha0
        nlinarith
  have h1 := lat_map5 B (fun _ => (1 : ℝ)) w
  simp only [one_mul, prod_const_one] at h1
  rw [← h1]
  refine (key B h0).2.trans ?_
  have hs : ∑ b ∈ B, w b ≤ n * (δ * Q ^ 6) := by
    refine (sum_le_card_nsmul _ _ _ hw).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hs0 : 0 ≤ ∑ b ∈ B, w b := sum_nonneg h0
  have hy0 : 0 ≤ δ ^ (1 / 6 : ℝ) * Q := by positivity
  have e6 : δ * Q ^ 6 = (δ ^ (1 / 6 : ℝ) * Q) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast (δ ^ (1 / 6 : ℝ)), ← Real.rpow_mul hδ]; norm_num
  have hf : ∀ b ∈ B, 1 + w b ≤ Real.exp (6 * (δ ^ (1 / 6 : ℝ) * Q)) := by
    intro b hb
    set y := δ ^ (1 / 6 : ℝ) * Q
    calc 1 + w b ≤ 1 + y ^ 6 := by rw [← e6]; linarith [hw b hb]
      _ ≤ (1 + y) ^ 6 := by
          have : (1 + y) ^ 6 = 1 + y ^ 6 + (6 * y + 15 * y ^ 2 + 20 * y ^ 3 + 15 * y ^ 4 + 6 * y ^ 5) := by ring
          rw [this]; have : 0 ≤ 6 * y + 15 * y ^ 2 + 20 * y ^ 3 + 15 * y ^ 4 + 6 * y ^ 5 := by positivity
          linarith
      _ ≤ Real.exp y ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) 6
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hprod : ∏ b ∈ B, (1 + w b) ≤ Real.exp (6 * n * δ ^ (1 / 6 : ℝ) * Q) := by
    calc _ ≤ ∏ _b ∈ B, Real.exp (6 * (δ ^ (1 / 6 : ℝ) * Q)) :=
          prod_le_prod₀ (fun b hb => by have := h0 b hb; linarith) hf
      _ = Real.exp (B.card * (6 * (δ ^ (1 / 6 : ℝ) * Q))) := by rw [prod_const, ← Real.exp_natCast_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have : (B.card : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
  calc _ ≤ (n * (δ * Q ^ 6)) ^ 2 * Real.exp (6 * n * δ ^ (1 / 6 : ℝ) * Q) :=
        mul_le_mul (pow_le_pow_left₀ hs0 hs 2) hprod
          (prod_nonneg fun b hb => by have := h0 b hb; linarith) (by positivity)
    _ = _ := by ring

/-! ### Invariance of the ball for `K` -/

/-- Paragraph *Invariance* of Step 7: `‖K₊(V,0)‖ ≤ C_L (1+B)³g³` and
`‖D_K K₊‖ ≤ (1/32) L^(-1/2)` give the ball of radius `C_RG (1+B)³ g₊³` with `C_RG = 32 C_L`. -/
theorem lat_invariance {A : Type*} [SeminormedAddCommGroup A] {Kp : A → A} {K : A} {CL b g gp L : ℝ}
    (hC : 0 ≤ CL) (hb : 0 ≤ b) (hg : 0 ≤ g) (hggp : g ≤ 2 * gp) (hL : 1 ≤ L)
    (h0 : ‖Kp 0‖ ≤ CL * (1 + b) ^ 3 * g ^ 3)
    (h1 : ‖Kp K - Kp 0‖ ≤ 1 / 32 * L ^ (-(1 / 2) : ℝ) * ‖K‖)
    (hK : ‖K‖ ≤ 32 * CL * (1 + b) ^ 3 * g ^ 3) :
    ‖Kp K‖ ≤ 32 * CL * (1 + b) ^ 3 * gp ^ 3 := by
  have hL' : L ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h2 : ‖Kp K‖ ≤ ‖Kp 0‖ + ‖Kp K - Kp 0‖ := by
    calc ‖Kp K‖ = ‖Kp 0 + (Kp K - Kp 0)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h3 : 1 / 32 * L ^ (-(1 / 2) : ℝ) * ‖K‖ ≤ 1 / 32 * ‖K‖ := by
    have := norm_nonneg K; nlinarith
  have h4 : g ^ 3 ≤ (2 * gp) ^ 3 := pow_le_pow_left₀ hg hggp 3
  have h5 : CL * (1 + b) ^ 3 * g ^ 3 ≤ CL * (1 + b) ^ 3 * (2 * gp) ^ 3 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : 0 ≤ CL * (1 + b) ^ 3 * gp ^ 3 := by
    have : 0 ≤ gp := by linarith
    positivity
  nlinarith

end Rg
