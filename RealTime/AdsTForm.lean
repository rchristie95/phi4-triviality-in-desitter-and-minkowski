import RealTime.AdsTLim

/-!
# The covariance of the smeared lattice field on the half-space

`TwoPt D k S`: what is used about a two-point function `S` of a lattice field on the set `D` of sites with couplings `k`.  `lat_cov`: the covariance of the smeared field then satisfies `LatCov`.
-/

open Finset Filter Topology
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-- What is proved about the two-point function: nonnegative, with the symmetries of the couplings `k` that preserve `D`, and reflection positive. -/
structure TwoPt (D : Site → Prop) (k S : Site → Site → ℝ) : Prop where
  nonneg : ∀ x y, D x → D y → 0 ≤ S x y
  equiv : ∀ e : Site ≃ Site, (∀ x, D (e x) ↔ D x) → (∀ x y, k (e x) (e y) = k x y) → ∀ x y, D x → D y → S (e x) (e y) = S x y
  rp : ∀ (θ : Site → Site) (N : Site → Prop), (∀ x, θ (θ x) = x) → (∀ x, D x → D (θ x)) → (∀ x y, k (θ x) (θ y) = k x y) → (∀ x, N x → ¬ N (θ x)) → (∀ x, ¬ N x → ¬ N (θ x) → θ x = x) →
    (∀ x y, N x → N y → x ≠ y → k x (θ y) = 0) →
    ∀ (ι : Type) [Fintype ι] (x : ι → Site), (∀ a, D (x a)) → (∀ a, N (x a) ∨ θ (x a) = x a) → ∀ c : ι → ℝ, 0 ≤ ∑ a, ∑ b, c a * c b * S (x a) (θ (x b))

/-- The half-space. -/
def HD (x : Site) : Prop := 0 < x 3

/-- Couplings between neighbours and on the diagonal, which depend on the distances from the boundary only. -/
structure SymK (k : Site → Site → ℝ) : Prop where
  sym : ∀ e : Site ≃ Site, (∀ x y, nbr (e x) (e y) ↔ nbr x y) → (∀ x, e x 3 = x 3) → ∀ x y, k (e x) (e y) = k x y
  off : ∀ x y, x ≠ y → ¬ nbr x y → k x y = 0

lemma sym_phi (J M2 : ℝ) : SymK (phiK J M2) where
  sym e h1 h2 x y := by
    unfold phiK
    by_cases a : nbr x y
    · rw [ite_eq_left a, ite_eq_left ((h1 x y).2 a)]
    · rw [ite_eq_right a, ite_eq_right fun b => a ((h1 x y).1 b)]
      simp only [h2, e.injective.eq_iff]
  off x y h k := by unfold phiK; rw [ite_eq_right k, ite_eq_right h]

lemma sym_ising (J M2 : ℝ) : SymK (isingK J M2) where
  sym e h1 h2 x y := by
    unfold isingK
    by_cases a : nbr x y
    · rw [ite_eq_left a, ite_eq_left ((h1 x y).2 a), h2, h2]
    · rw [ite_eq_right a, ite_eq_right fun b => a ((h1 x y).1 b)]
  off x y _ k := by unfold isingK; rw [ite_eq_right k]

/-! ### Symmetries of the lattice -/

/-- The symmetry `x ↦ (s_i x_σ(i))_i` of `ℤ⁴`. -/
def latSym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) : Site ≃ Site where
  toFun x i := s i * x (σ i)
  invFun x i := s (σ.symm i) * x (σ.symm i)
  left_inv x := by
    ext i; beta_reduce
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul, σ.apply_symm_apply]
  right_inv x := by
    ext i; beta_reduce
    rw [σ.symm_apply_apply, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

lemma nbr_lat (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (x y : Site) : nbr (latSym σ s x) (latSym σ s y) ↔ nbr x y := by
  unfold nbr
  have : ∑ i, (latSym σ s x i - latSym σ s y i).natAbs = ∑ i, (x i - y i).natAbs := by
    rw [← Equiv.sum_comp σ fun i => (x i - y i).natAbs]
    refine sum_congr rfl fun i _ => ?_
    change ((s i : ℤ) * x (σ i) - s i * y (σ i)).natAbs = _
    rw [← mul_sub, Int.natAbs_mul, Int.units_natAbs, one_mul]
  rw [this]

lemma nbr_trans (a x y : Site) : nbr (x + a) (y + a) ↔ nbr x y := by unfold nbr; simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-! ### Weights -/

/-- The point of the continuum that belongs to the site `x`. -/
noncomputable def site (L : ℕ) (x : Site) : Fin 4 → ℝ := fun i => x i / L

/-- The weight `c z⁻³ f(x / L)` of the site `x`. -/
noncomputable def wfun (c : ℝ) (L : ℕ) (f : HTest) (x : Site) : ℝ := c * ((site L x 3 ^ 3)⁻¹ * f.1 (site L x))

lemma wfun_fin (c : ℝ) {L : ℕ} (hL : 0 < L) (f : HTest) : (Function.support (wfun c L f)).Finite := by
  obtain ⟨r, r0, h⟩ := supp_ball f.1
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨R, hR⟩ := exists_nat_ge (r * L)
  refine (Set.Finite.subset (Finset.finite_toSet (cube R)) fun x hx => ?_)
  have f0 : f.1 (site L x) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have k := h _ f0
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have a := (norm_le_pi_norm (site L x) i).trans k
  rw [site, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ l] at a
  have b := abs_le.1 (a.trans hR)
  constructor
  · have := b.1; exact_mod_cast this
  · have := b.2; exact_mod_cast this

/-- The weights as a finitely supported function. -/
noncomputable def wt (c : ℝ) {L : ℕ} (hL : 0 < L) (f : HTest) : Site →₀ ℝ := Finsupp.ofSupportFinite (wfun c L f) (wfun_fin c hL f)

section
variable (c : ℝ) {L : ℕ} (hL : 0 < L)

lemma wt_apply (f : HTest) (x : Site) : wt c hL f x = c * ((site L x 3 ^ 3)⁻¹ * f.1 (site L x)) := rfl

lemma wt_add (f g : HTest) : wt c hL (f + g) = wt c hL f + wt c hL g := Finsupp.ext fun x => by
  rw [add_apply, wt_apply, wt_apply, wt_apply, add_val]; ring

lemma wt_smul (r : ℝ) (f : HTest) : wt c hL (r • f) = r • wt c hL f := Finsupp.ext fun x => by
  rw [smul_apply, wt_apply, wt_apply, smul_val, smul_eq_mul]; ring

include hL in
lemma site_pos {x : Site} : 0 < site L x 3 ↔ HD x := by
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  unfold site HD; rw [lt_div_iff₀ l, zero_mul]; exact_mod_cast Iff.rfl

lemma wt_dom {f : HTest} {x : Site} (h : x ∈ (wt c hL f).support) : HD x := by
  have k := right_ne_zero_of_mul (right_ne_zero_of_mul (Finsupp.mem_support_iff.1 h))
  exact (site_pos hL).1 (f.2 (subset_tsupport _ k))

lemma wt_nn (c0 : 0 ≤ c) {f : HTest} (hf : ∀ y, 0 ≤ f.1 y) (x : Site) : 0 ≤ wt c hL f x := by
  rw [wt_apply]
  refine mul_nonneg c0 ?_
  by_cases k : f.1 (site L x) = 0
  · rw [k, mul_zero]
  · have : 0 < site L x 3 := f.2 (subset_tsupport _ k)
    have := hf (site L x)
    positivity

lemma wt_slide (k : Fin 3 → ℤ) (f : HTest) : wt c hL (slide (fun i => k i / L) f) = Finsupp.equivMapDomain (Equiv.addRight ![k 0, k 1, k 2, 0]) (wt c hL f) := Finsupp.ext fun x => by
  rw [Finsupp.equivMapDomain_apply, wt_apply, wt_apply, slide_val]
  have e : site L ((Equiv.addRight ![k 0, k 1, k 2, 0]).symm x) = site L x - hvec fun i => k i / L := by
    ext i
    simp only [site, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    fin_cases i <;> simp [hvec] <;> ring
  rw [e, show (site L x - hvec fun i => k i / L) 3 = site L x 3 by rw [Pi.sub_apply, hvec_three, sub_zero]]

lemma site_sym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (x : Site) : site L (latSym σ s x) = cubeSym σ s (site L x) := by
  ext i
  change (((s i : ℤ) * x (σ i) : ℤ) : ℝ) / L = ((s i : ℤ) : ℝ) * (x (σ i) / L)
  push_cast; ring

lemma wt_csym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (hσ : σ 3 = 3) (hs : s 3 = 1) (f : HTest) : wt c hL (csym σ s hσ hs f) = Finsupp.equivMapDomain (latSym σ s).symm (wt c hL f) := Finsupp.ext fun x => by
  rw [Finsupp.equivMapDomain_apply, wt_apply, wt_apply, Equiv.symm_symm, site_sym]
  have : cubeSym σ s (site L x) 3 = site L x 3 := by
    change ((s 3 : ℤ) : ℝ) * site L x (σ 3) = _
    rw [hσ, hs]; simp
  rw [this]; rfl

end

/-! ### The form -/

/-- `∑ u_x v_y S(x, y)`. -/
noncomputable def Bf (S : Site → Site → ℝ) (u v : Site →₀ ℝ) : ℝ := u.sum fun x a => v.sum fun y b => a * b * S x y

section
variable {S : Site → Site → ℝ}

lemma Bf_add (u v w : Site →₀ ℝ) : Bf S (u + v) w = Bf S u w + Bf S v w :=
  Finsupp.sum_add_index' (fun x => by simp [Finsupp.sum]) fun x a b => by simp only [Finsupp.sum, ← sum_add_distrib, add_mul]

lemma Bf_smul (r : ℝ) (u v : Site →₀ ℝ) : Bf S (r • u) v = r * Bf S u v := by
  unfold Bf
  rw [Finsupp.sum_smul_index' fun x => by simp [Finsupp.sum], Finsupp.sum, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum, Finsupp.sum, mul_sum]
  exact sum_congr rfl fun y _ => by rw [smul_eq_mul]; ring

lemma Bf_symm (h : ∀ x y, S x y = S y x) (u v : Site →₀ ℝ) : Bf S u v = Bf S v u := by
  unfold Bf Finsupp.sum
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp only; rw [h y x]; ring

lemma Bf_equiv {D : Site → Prop} (e : Site ≃ Site) (h : ∀ x y, D x → D y → S (e x) (e y) = S x y) {u v : Site →₀ ℝ} (hu : ∀ x ∈ u.support, D x) (hv : ∀ x ∈ v.support, D x) :
    Bf S (Finsupp.equivMapDomain e u) (Finsupp.equivMapDomain e v) = Bf S u v := by
  unfold Bf
  rw [Finsupp.sum_equivMapDomain]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [Finsupp.sum_equivMapDomain]
  exact sum_congr rfl fun y hy => by dsimp only; rw [h x y (hu x hx) (hv y hy)]

/-- **The covariance of the smeared lattice field.** -/
theorem lat_cov {k : Site → Site → ℝ} (T : TwoPt HD k S) (K : SymK k) (sS : ∀ x y, S x y = S y x) (psd : ∀ u : Site →₀ ℝ, 0 ≤ Bf S u u) {c : ℝ} (c0 : 0 ≤ c) {L : ℕ} (hL : 0 < L) :
    LatCov L fun f g => Bf S (wt c hL f) (wt c hL g) where
  symm f g := Bf_symm sS _ _
  add f g h := by rw [wt_add, Bf_add]
  smul r f g := by rw [wt_smul, Bf_smul]
  nonneg f := psd _
  transl m f g := by
    rw [wt_slide, wt_slide]
    have e3 : ∀ x, (Equiv.addRight ![m 0, m 1, m 2, 0] : Site ≃ Site) x 3 = x 3 := fun x => by
      change x 3 + 0 = x 3; rw [add_zero]
    exact Bf_equiv _ (T.equiv _ (fun x => by unfold HD; rw [e3]) (K.sym _ (fun x y => nbr_trans _ x y) e3)) (fun _ => wt_dom c hL) fun _ => wt_dom c hL
  cube σ s hσ hs f g := by
    rw [wt_csym, wt_csym]
    have e3 : ∀ x, (latSym σ s) x 3 = x 3 := fun x => by
      change (s 3 : ℤ) * x (σ 3) = _; rw [hσ, hs, Units.val_one, one_mul]
    have e3' : ∀ x, (latSym σ s).symm x 3 = x 3 := fun x => by rw [← e3 ((latSym σ s).symm x), Equiv.apply_symm_apply]
    exact Bf_equiv _ (T.equiv _ (fun x => by unfold HD; rw [e3']) (K.sym _ (fun x y => by rw [← nbr_lat σ s, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) e3')) (fun _ => wt_dom c hL) fun _ => wt_dom c hL
  refl_pos f hf := by
    set e : Site ≃ Site := latSym 1 (Function.update 1 0 (-1)) with he
    have e0 : ∀ x, e x 0 = -x 0 := fun x => by
      change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) 0 : ℤˣ) : ℤ) * x 0 = _; simp
    have ej : ∀ x (i : Fin 4), i ≠ 0 → e x i = x i := fun x i hi => by
      change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * x i = _; simp [Function.update_of_ne hi]
    have inv : ∀ x, e (e x) = x := fun x => by
      ext i
      by_cases hi : i = 0
      · subst hi; rw [e0, e0, neg_neg]
      · rw [ej _ _ hi, ej _ _ hi]
    have e3 : ∀ x, e x 3 = x 3 := fun x => ej x 3 (by decide)
    have es : e.symm = e := Equiv.ext fun x => by rw [Equiv.symm_apply_eq, inv]
    have w : wt c hL (trefl f) = Finsupp.equivMapDomain e (wt c hL f) := by
      conv_rhs => rw [← es]
      exact wt_csym c hL _ _ _ _ f
    have l : (0 : ℝ) < L := by exact_mod_cast hL
    have N0 : ∀ x ∈ (wt c hL f).support, 0 < x 0 := fun x hx => by
      have := hf _ (right_ne_zero_of_mul (right_ne_zero_of_mul (Finsupp.mem_support_iff.1 hx)))
      unfold site at this
      rw [lt_div_iff₀ l, zero_mul] at this
      exact_mod_cast this
    have key := T.rp e (fun x => 0 < x 0) inv (fun x h => by unfold HD; rw [e3]; exact h) (K.sym e (nbr_lat _ _) e3) (fun x h => by rw [e0]; omega) (fun x h h' => by
      rw [e0] at h'
      ext i
      by_cases hi : i = 0
      · subst hi; rw [e0]; omega
      · exact ej x i hi) (fun x y hx hy ne => by
      have n0 : 1 < (x 0 - e y 0).natAbs := by rw [e0]; omega
      refine K.off _ _ (fun h => ?_) fun h => ?_
      · rw [h, sub_self] at n0; simp at n0
      · have := single_le_sum (f := fun i => (x i - e y i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 4))
        rw [show ∑ i, (x i - e y i).natAbs = 1 from h] at this; omega)
      (wt c hL f).support (fun a => a) (fun a => wt_dom c hL a.2) (fun a => Or.inl (N0 a a.2)) fun a => wt c hL f a
    change 0 ≤ Bf S (wt c hL (trefl f)) (wt c hL f)
    rw [w, Bf_symm sS]
    refine key.trans_eq ?_
    unfold Bf
    rw [Finsupp.sum, ← sum_coe_sort (wt c hL f).support]
    refine sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_equivMapDomain, Finsupp.sum, ← sum_coe_sort (wt c hL f).support]
  pos f g hf hg := sum_nonneg fun x hx => sum_nonneg fun y hy => mul_nonneg (mul_nonneg (wt_nn c hL c0 hf x) (wt_nn c hL c0 hg y)) (T.nonneg x y (wt_dom c hL hx) (wt_dom c hL hy))

end

end RealTime.AdsT
