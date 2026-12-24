module

public import DSTriviality.PhiHom
public import DSTriviality.Growth
public import DSTriviality.LyLaw
public import DSTriviality.PhiVar

/-!
# Growth of the susceptibility in homogeneous systems

`X(s) = ∑_y G_s(o,y)` is the susceptibility with the couplings `M - s Q`.  `ising_grow`: `X² ≤ B (κ D + X)` for Ising spins, and `phi_grow`: `X² ≤ (1 + 12 l B) D` for `φ⁴`,
where `D = - dX/ds` and `B = ∑_y G_s(o,y)²`.  They follow from the growth inequality by a sum over `x` and `y`.
`riccati` integrates such an inequality.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.GS

open Current Src
open PhiFour (nsq pair)
open Spin (Tm G G4 ev ising ising_law Law)

section hom
variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ} {M Q : Matrix V V ℝ} {o : V} {q S : ℝ}

/-- The truncated correlation of two pairs. -/
noncomputable def c4 (ρ : Measure ℝ) (K : Matrix V V ℝ) (x y u v : V) : ℝ := G4 ρ K x y u v - G ρ K x y * G ρ K u v

/-- `- dX/ds`. -/
noncomputable def XD (ρ : Measure ℝ) (M Q : Matrix V V ℝ) (o : V) (s : ℝ) : ℝ := 1 / 2 * ∑ u, ∑ v, Q u v * ∑ y, c4 ρ (Ks M Q s) o y u v

lemma us0 (ρ : Measure ℝ) (M Q : Matrix V V ℝ) (s : ℝ) (f : (V → ℝ) → ℝ) : ∫ φ, f φ ∂us ρ M Q s 0 = ev ρ (Ks M Q s) f := st_ev ρ (Ks M Q s) f

lemma G_ds (hρ : Law ρ) (M Q : Matrix V V ℝ) (x y : V) (s : ℝ) :
    HasDerivAt (fun s => G ρ (Ks M Q s) x y) (-(1 / 2 * ∑ u, ∑ v, Q u v * c4 ρ (Ks M Q s) x y u v)) s := by
  have := (st_derivK hρ M Q 0 ((Spin.tm_coord x).mul (Spin.tm_coord y)) (-s)).comp s (hasDerivAt_neg s)
  simp only [st_ev] at this
  refine this.congr_deriv ?_
  rw [mul_neg_one]; rfl

lemma X_ds (hρ : Law ρ) (M Q : Matrix V V ℝ) (o : V) (s : ℝ) : HasDerivAt (fun s => ∑ y, G ρ (Ks M Q s) o y) (-XD ρ M Q o s) s := by
  refine (HasDerivAt.fun_sum fun y _ => G_ds hρ M Q o y s).congr_deriv ?_
  unfold XD
  rw [sum_neg_distrib, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm

lemma c4_inv (hρ : Law ρ) {σ : V ≃ V} (hσ : Pres M Q σ) (s : ℝ) (x y u v : V) : c4 ρ (Ks M Q s) (σ x) (σ y) (σ u) (σ v) = c4 ρ (Ks M Q s) x y u v := by
  unfold c4 G4 G
  simp only [← us0]
  rw [← us_inv hρ hσ s 0 fun φ => φ x * φ y * (φ u * φ v), ← us_inv hρ hσ s 0 fun φ => φ x * φ y, ← us_inv hρ hσ s 0 fun φ => φ u * φ v]

/-- One row is enough. -/
theorem XD_row (hρ : Law ρ) (H : Hom M Q o q S) (s : ℝ) (u : V) : 1 / 2 * ∑ v, Q u v * ∑ x, ∑ y, c4 ρ (Ks M Q s) x y u v = XD ρ M Q o s := by
  have r : ∀ u, ∑ v, Q u v * ∑ x, ∑ y, c4 ρ (Ks M Q s) x y u v = ∑ v, Q o v * ∑ x, ∑ y, c4 ρ (Ks M Q s) x y o v := fun u => by
    obtain ⟨σ, rfl, p⟩ := H.tr u
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun v _ => ?_
    rw [p.2, ← Equiv.sum_comp σ]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp σ]
    exact sum_congr rfl fun y _ => c4_inv hρ p s x y o v
  have w : ∀ x, ∑ u, ∑ v, Q u v * ∑ y, c4 ρ (Ks M Q s) x y u v = ∑ u, ∑ v, Q u v * ∑ y, c4 ρ (Ks M Q s) o y u v := fun x => by
    obtain ⟨σ, rfl, p⟩ := H.tr x
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun v _ => ?_
    rw [p.2, ← Equiv.sum_comp σ]
    congr 1
    exact sum_congr rfl fun y _ => c4_inv hρ p s o y u v
  have t : ∑ u, ∑ v, Q u v * ∑ x, ∑ y, c4 ρ (Ks M Q s) x y u v = ∑ x, ∑ u, ∑ v, Q u v * ∑ y, c4 ρ (Ks M Q s) x y u v := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
  rw [sum_congr rfl fun u _ => r u, sum_congr rfl fun x _ => w x, Finset.sum_const, Finset.sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at t
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  rw [r u, mul_left_cancel₀ n0.ne' t]
  rfl

lemma G_row (hρ : Law ρ) (H : Hom M Q o q S) (s : ℝ) (u : V) : ∑ y, G ρ (Ks M Q s) u y = ∑ y, G ρ (Ks M Q s) o y := by rw [G_sum_eq hρ H, G_sum_eq hρ H]

lemma G_col (hρ : Law ρ) (H : Hom M Q o q S) (s : ℝ) (u : V) : ∑ y, G ρ (Ks M Q s) y u = ∑ y, G ρ (Ks M Q s) o y := by
  rw [← G_row hρ H s u]; exact sum_congr rfl fun y _ => Spin.G_symm _ _ _ _

/-- **Ising spins.** -/
theorem ising_grow {A : V → V → ℝ≥0} (dA : ∀ x, A x x = 0) (H : Hom M (mJ A) o q S) {s : ℝ} {κ : ℝ≥0} (hκ : Ks M (mJ A) s = (κ : ℝ) • mJ A) :
    (∑ y, G (ising 1) (Ks M (mJ A) s) o y) ^ 2 ≤ (∑ y, G (ising 1) (Ks M (mJ A) s) o y ^ 2) * (κ * XD (ising 1) M (mJ A) o s + ∑ y, G (ising 1) (Ks M (mJ A) s) o y) := by
  have I := ising_law 1
  have sA : ∀ x y, A x y = A y x := fun x y => NNReal.eq (H.sy x y)
  let K : Sym2 V → ℝ≥0 := Sym2.lift ⟨fun x y => κ * A x y, fun x y => congrArg _ (sA x y)⟩
  have k0 : ∀ x y, K s(x, y) = κ * A x y := fun _ _ => rfl
  have kd : ∀ x, K s(x, x) = 0 := fun x => by rw [k0, dA, mul_zero]
  have eK : (fun x y => (K s(x, y) : ℝ)) = Ks M (mJ A) s := by rw [hκ]; ext x y; simp [k0, mJ]
  have nn : ∀ x y, 0 ≤ Ks M (mJ A) s x y := fun x y => by rw [← eK]; exact NNReal.coe_nonneg _
  set g := G (ising 1) (Ks M (mJ A) s) with hg
  have g0 : ∀ x y, 0 ≤ g x y := fun x y => Spin.G_nonneg I nn _ _
  have r2 : ∀ a b, rc K (dl a + dl b) = g a b := fun a b => by
    have := cr_ising K kd (dl a + dl b) (f := fun φ => φ a * φ b) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]
    unfold rc; rw [this, eK]; exact ENNReal.toReal_ofReal (g0 a b)
  have r4 : ∀ a b c d, rc K (dl a + dl b + (dl c + dl d)) = G4 (ising 1) (Ks M (mJ A) s) a b c d := fun a b c d => by
    have := cr_ising K kd (dl a + dl b + (dl c + dl d)) (f := fun φ => φ a * φ b * (φ c * φ d)) (by fun_prop) fun s => by
      rw [chi_add, chi_add, chi_add, chi_dl, chi_dl, chi_dl, chi_dl]
    unfold rc; rw [this, eK]; exact ENNReal.toReal_ofReal (Spin.G4_nonneg I nn _ _ _ _)
  have dd : ∀ a : V, (dl a + dl a : V → ZMod 2) = 0 := fun a => funext fun i => CharTwo.add_self_eq_zero _
  have gs : ∀ a b, g a b = g b a := fun a b => Spin.G_symm _ _ _ _
  have tf : ∀ u w a b, av K u w a b ≠ ∞ := fun u w a b => ep_top K fun _ _ => by split_ifs <;> simp
  -- the first term vanishes
  have a1 : ∀ u x y, (av K u x u y).toReal = 0 := fun u x y => by
    have h := av_real K u x u y
    have e : (dl u + dl x + (dl u + dl y) : V → ZMod 2) = dl x + dl y := by rw [add_add_add_comm, dd, zero_add]
    rw [e, dd, rc_zero, r2, r2, r2, r2] at h
    rw [gs x u] at h
    linarith
  have a2 : ∀ l x k y, 2 * (av K l x k y).toReal = g l x * g k y + c4 (ising 1) (Ks M (mJ A) s) x y l k - g x k * g l y := fun l x k y => by
    have h := av_real K l x k y
    rw [r2, r2, r4, r2, r2, r2, r2] at h
    have e : G4 (ising 1) (Ks M (mJ A) s) l x k y = G4 (ising 1) (Ks M (mJ A) s) x y l k := by
      unfold G4; congr 1; ext φ; ring
    rw [h, e]; unfold c4; ring
  -- the inequality for real numbers
  have main : ∀ x y, g o x * g o y ≤ ∑ l, ∑ k, (K s(k, l) : ℝ) * (g o l ^ 2 * (av K l x k y).toReal) + g x y * g o y ^ 2 := fun x y => by
    have h := growth_cr K x y o o
    have t3 : ∑ l, ∑ k, (K s(k, l) : ℝ≥0∞) * (cr K (dl l + dl o) * cr K (dl l + dl o) * av K l x k y) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun l _ => ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)) (tf _ _ _ _))
    have t4 : cr K (dl x + dl y) * cr K (dl y + dl o) * cr K (dl y + dl o) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)) (cr_top K _)
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨tf _ _ _ _, t3⟩, t4⟩) h
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨tf _ _ _ _, t3⟩) t4, ENNReal.toReal_add (tf _ _ _ _) t3, a1, zero_add, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun l _ => ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)) (tf _ _ _ _))] at h'
    have r2' : ∀ a b, (cr K (dl a + dl b)).toReal = g a b := r2
    rw [r2', r2', r2', r2'] at h'
    refine h'.trans_eq ?_
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      rw [ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)) (tf _ _ _ _))]
      refine sum_congr rfl fun k _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, r2', ENNReal.coe_toReal, gs l o]; ring
    · rw [gs y o]; ring
  -- the sum over `x` and `y`
  set X := ∑ y, g o y with hX
  have s1 : ∀ l k, ∑ x, ∑ y, (av K l x k y).toReal = 1 / 2 * ∑ x, ∑ y, c4 (ising 1) (Ks M (mJ A) s) x y l k := fun l k => by
    have e : ∀ x y, (av K l x k y).toReal = 1 / 2 * c4 (ising 1) (Ks M (mJ A) s) x y l k + 1 / 2 * (g l x * g k y) - 1 / 2 * (g x k * g l y) := fun x y => by
      have := a2 l x k y; linarith
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    have r : ∀ u, ∑ y, g u y = X := fun u => G_row I H s u
    have c : ∀ u, ∑ y, g y u = X := fun u => G_col I H s u
    rw [r, r, c]; ring
  have s2 : ∀ l, ∑ k, (K s(k, l) : ℝ) * ∑ x, ∑ y, (av K l x k y).toReal = κ * XD (ising 1) M (mJ A) o s := fun l => by
    rw [← XD_row I H s l, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [s1, k0, sA k l]; simp only [mJ]; push_cast; ring
  have L : X ^ 2 = ∑ x, ∑ y, g o x * g o y := by rw [sq, hX, sum_mul_sum]
  have R1 : ∑ x, ∑ y, ∑ l, ∑ k, (K s(k, l) : ℝ) * (g o l ^ 2 * (av K l x k y).toReal) = (∑ l, g o l ^ 2) * (κ * XD (ising 1) M (mJ A) o s) := by
    have e : (∑ l, g o l ^ 2) * (κ * XD (ising 1) M (mJ A) o s) = ∑ l, g o l ^ 2 * ∑ k, (K s(k, l) : ℝ) * ∑ x, ∑ y, (av K l x k y).toReal := by
      rw [sum_mul]; exact sum_congr rfl fun l _ => by rw [s2 l]
    rw [e]
    simp only [mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have R2 : ∑ x, ∑ y, g x y * g o y ^ 2 = (∑ l, g o l ^ 2) * X := by
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    have c := G_col I H s y
    rw [← sum_mul, c, mul_comm]
  calc X ^ 2 = _ := L
    _ ≤ ∑ x, ∑ y, (∑ l, ∑ k, (K s(k, l) : ℝ) * (g o l ^ 2 * (av K l x k y).toReal) + g x y * g o y ^ 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => main x y
    _ = _ := by simp only [sum_add_distrib]; rw [R1, R2]; ring

end hom

section phi
variable {V : Type} [Fintype V] [DecidableEq V] {o : V} {l : ℝ}

/-- The parameter `s` is a change of the mass. -/
lemma ev_Ks (hl : 0 < l) (mu : ℝ) (M : Matrix V V ℝ) (s : ℝ) (f : (V → ℝ) → ℝ) : ev (nphi l mu) (Ks M 1 s) f = ev (nphi l (mu + s)) M f := by
  have := Phi4.ev_mass (mu := mu) hl M (-s) f
  rw [sub_neg_eq_add] at this
  rw [← this]
  congr 1
  ext x y
  simp only [Ks, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **`φ⁴`.** -/
theorem phi_grow (hl : 0 < l) (mu : ℝ) {J : V → V → ℝ≥0} (sJ : ∀ x y, J x y = J y x) {S : ℝ} (H : Hom (mJ J) 1 o 1 S) (s : ℝ) :
    (∑ y, G (nphi l mu) (Ks (mJ J) 1 s) o y) ^ 2 ≤ (1 + 12 * l * ∑ y, G (nphi l mu) (Ks (mJ J) 1 s) o y ^ 2) * XD (nphi l mu) (mJ J) 1 o s := by
  have I : Law (nphi l mu) := nphi_law hl
  have e : ∀ f, ev (nphi l (mu + s)) (mJ J) f = ev (nphi l mu) (Ks (mJ J) 1 s) f := fun f => (ev_Ks hl mu _ s f).symm
  set g := G (nphi l mu) (Ks (mJ J) 1 s) with hg
  have main : ∀ x y, g o x * g o y ≤ 1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y o o + 12 * l * ∑ k, g o k ^ 2 * (1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y k k) := fun x y => by
    have h := growth_hom hl (mu + s) J sJ x y o
    have t : ∀ k, TT (nphi l (mu + s)) (mJ J) k x y = 1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y k k := fun k => by
      unfold TT c4 G4 G
      simp only [e]
      have : (fun φ : V → ℝ => φ k * φ x * (φ k * φ y)) = fun φ => φ x * φ y * (φ k * φ k) := by ext φ; ring
      rw [this]; ring
    have gg : ∀ a b, G (nphi l (mu + s)) (mJ J) a b = g a b := fun a b => e _
    change G (nphi l (mu + s)) (mJ J) o x * G (nphi l (mu + s)) (mJ J) o y ≤ TT (nphi l (mu + s)) (mJ J) o x y
      + 12 * l * ∑ k, G (nphi l (mu + s)) (mJ J) o k ^ 2 * TT (nphi l (mu + s)) (mJ J) k x y at h
    simpa only [gg, t] using h
  have r : ∀ k, ∑ x, ∑ y, 1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y k k = XD (nphi l mu) (mJ J) 1 o s := fun k => by
    rw [← XD_row I H s k]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  calc _ = ∑ x, ∑ y, g o x * g o y := by rw [sq, sum_mul_sum]
    _ ≤ ∑ x, ∑ y, (1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y o o + 12 * l * ∑ k, g o k ^ 2 * (1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y k k)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => main x y
    _ = XD (nphi l mu) (mJ J) 1 o s + 12 * l * ∑ k, g o k ^ 2 * XD (nphi l mu) (mJ J) 1 o s := by
        simp only [sum_add_distrib]
        rw [r o]
        congr 1
        have e : ∑ k, g o k ^ 2 * XD (nphi l mu) (mJ J) 1 o s = ∑ k, g o k ^ 2 * ∑ x, ∑ y, 1 / 2 * c4 (nphi l mu) (Ks (mJ J) 1 s) x y k k :=
          sum_congr rfl fun k _ => by rw [r k]
        rw [e]
        simp only [← mul_sum univ _ (12 * l)]
        congr 1
        simp only [mul_sum]
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    _ = _ := by rw [← sum_mul]; ring

end phi

/-- An inequality of Riccati's type. -/
theorem riccati {W D : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (c0 : 0 < c) (hW : ∀ s ∈ Set.Icc a b, HasDerivAt W (-D s) s) (W0 : ∀ s ∈ Set.Icc a b, 0 ≤ W s)
    (h : ∀ s ∈ Set.Icc a b, W s ^ 2 ≤ c * D s) : (b - a) * W b ≤ c := by
  have D0 : ∀ s ∈ Set.Icc a b, 0 ≤ D s := fun s hs => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h s hs)) c0
  have cW : ContinuousOn W (Set.Icc a b) := fun s hs => (hW s hs).continuousAt.continuousWithinAt
  have an : AntitoneOn W (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b) cW (fun s hs => (hW s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs => by rw [(hW s (interior_subset hs)).deriv]; linarith [D0 s (interior_subset hs)]
  have mb := Set.right_mem_Icc.2 hab.le
  have ma := Set.left_mem_Icc.2 hab.le
  rcases (W0 b mb).eq_or_lt with k | k
  · rw [← k, mul_zero]; exact c0.le
  have p : ∀ s ∈ Set.Icc a b, 0 < W s := fun s hs => k.trans_le (an hs mb hs.2)
  have d : ∀ s ∈ Set.Icc a b, HasDerivAt (fun s => (W s)⁻¹ - s / c) (-(-D s) / W s ^ 2 - 1 / c) s := fun s hs => ((hW s hs).inv (p s hs).ne').sub ((hasDerivAt_id s).div_const c)
  have mo : MonotoneOn (fun s => (W s)⁻¹ - s / c) (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => by
      have hs := interior_subset hs
      rw [(d s hs).deriv, sub_nonneg, div_le_div_iff₀ c0 (pow_pos (p s hs) 2)]
      linarith [h s hs]
  have := mo ma mb hab.le
  simp only at this
  have i := inv_pos.2 (p a ma)
  have q : (b - a) / c ≤ (W b)⁻¹ := by rw [sub_div]; linarith
  rw [div_le_iff₀ c0, inv_mul_eq_div, le_div_iff₀ k] at q
  exact q

end DSTriviality.GS
