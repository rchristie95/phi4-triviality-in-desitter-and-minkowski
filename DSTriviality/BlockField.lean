module

public import DSTriviality.FieldGhost
public import DSTriviality.Homog
public import DSTriviality.PhiBlock

/-!
# Blocks of Ising spins in a field

`blk_law`: the block law is a law in the sense of `Spin.Law`.  `st_block`: a system with the block law in a uniform field is an Ising system in a uniform field.
`r1` to `r5`: means, covariances and cumulants of the Ising spins in terms of those of the block spins.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.GS

open Current Src
open PhiFour (nsq pair)
open Spin (Tm G G4 ising ising_law Law)

/-- The block law is a law. -/
theorem blk_law (θ q : ℝ) (b : ℕ) : Law (blk θ q b) where
  fin := inferInstance
  ne := IsProbabilityMeasure.ne_zero _
  even := by
    refine ⟨measurable_neg, ?_⟩
    have : IsProbabilityMeasure ((blk θ q b).map fun x : ℝ => -x) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_neg.aemeasurable f.continuous.measurable.aestronglyMeasurable, blk_integral _ _ _ f.continuous.measurable,
      blk_integral _ _ _ (f := fun x => f (-x)) (f.continuous.measurable.comp measurable_neg)]
    congr 1
    have su : ∀ s : Fin b → ZMod 2, Su (s + 1) = -Su s := fun s => by
      unfold Su
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, sg_add]
      have : sg ((1 : Fin b → ZMod 2) i) = -1 := by simp [sg]
      rw [this]; ring
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin b → ZMod 2))]
    refine sum_congr rfl fun s _ => ?_
    simp only [Equiv.coe_addRight, su]
    rw [mul_neg, neg_neg, neg_sq]
  gauss c := blk_int _ _ _ (by fun_prop)

/-! ### Uniform fields -/

section unif
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-- The derivative in a uniform field. -/
lemma un_deriv (K : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) (h : ℝ) :
    HasDerivAt (fun h : ℝ => ∫ φ, f φ ∂st ρ K fun _ => h) (∑ y, (∫ φ, f φ * φ y ∂st ρ K (fun _ => h) - (∫ φ, f φ ∂st ρ K fun _ => h) * mn (st ρ K fun _ => h) y)) h := by
  have e : ∀ h : ℝ, (0 + h • fun _ => 1 : ι → ℝ) = fun _ => h := fun h => by ext x; simp
  have := st_deriv hρ K 0 (fun _ => 1) hf h
  simp only [e] at this
  refine this.congr_deriv ?_
  rw [int_lin hρ K _ _ hf, ev_lin hρ, sum_sub_distrib, mul_sum]
  simp only [one_mul]

lemma st_inv {K : Matrix ι ι ℝ} {σ : ι ≃ ι} (hσ : ∀ a b, K (σ a) (σ b) = K a b) (h : ℝ) (f : (ι → ℝ) → ℝ) :
    ∫ φ, f (fun x => φ (σ x)) ∂st ρ K (fun _ => h) = ∫ φ, f φ ∂st ρ K fun _ => h := by
  have := us_inv hρ (M := K) (Q := 0) ⟨hσ, fun _ _ => rfl⟩ 0 h f
  unfold us Ks at this
  rwa [smul_zero, add_zero] at this

end unif

/-! ### The block spins -/

variable {V : Type*} [Fintype V] [DecidableEq V] {θ q : ℝ≥0} {J : V → V → ℝ≥0} {sJ : ∀ x y, J x y = J y x} {b : ℕ}

/-- The couplings between the block spins. -/
def mJ (J : V → V → ℝ≥0) : Matrix V V ℝ := fun x y => J x y

variable (θ q J sJ b) in
/-- The state of the Ising spins, in the field `h q`. -/
noncomputable def nu (h : ℝ) : Measure (V × Fin b → ℝ) := st (ising 1) (mt (KB θ q J sJ b)) fun _ => h * q

variable (θ q J b) in
/-- The state of the block spins, in the field `h`. -/
noncomputable def nb (h : ℝ) : Measure (V → ℝ) := st (blk θ q b) (mJ J) fun _ => h

local notation "ν" => nu θ q J sJ b
local notation "ν'" => nb θ q J b

theorem st_block (h : ℝ) {f : (V → ℝ) → ℝ} (hf : Measurable f) : ∫ φ, f (fun x => q * ∑ i, φ (x, i)) ∂ν h = ∫ φ, f φ ∂ν' h := by
  have l : ∀ φ : V × Fin b → ℝ, lin (fun _ => h * q) φ = lin (fun _ => h) fun x => q * ∑ i, φ (x, i) := fun φ => by
    unfold lin
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, mul_assoc]
  unfold nu nb
  rw [st_evl (ising_law 1), st_evl (blk_law _ _ _)]
  have a := ev_block (θ := θ) (Q := q) (J := J) (sJ := sJ) (b := b) (f := fun φ => f φ * Real.exp (lin (fun _ => h) φ)) (hf.mul (lin_meas _).exp)
  have c := ev_block (θ := θ) (Q := q) (J := J) (sJ := sJ) (b := b) (f := fun φ => Real.exp (lin (fun _ => h) φ)) (lin_meas _).exp
  simp only [l]
  exact congrArg₂ (· / ·) a c

/-- Permutations inside the blocks. -/
def bpp (π : V → Equiv.Perm (Fin b)) : V × Fin b ≃ V × Fin b := Equiv.prodShear (Equiv.refl V) π

lemma KB_inv (π : V → Equiv.Perm (Fin b)) (p r : V × Fin b) : mt (KB θ q J sJ b) (bpp π p) (bpp π r) = mt (KB θ q J sJ b) p r := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := r
  change ((KB θ q J sJ b s((x, π x i), (y, π y j)) : ℝ≥0) : ℝ) = KB θ q J sJ b s((x, i), (y, j))
  rw [KB_mk, KB_mk]
  congr 1
  by_cases h : x = y
  · subst h; simp
  · simp [h]

lemma nu_inv (π : V → Equiv.Perm (Fin b)) (h : ℝ) (f : (V × Fin b → ℝ) → ℝ) : ∫ φ, f (fun x => φ (bpp π x)) ∂ν h = ∫ φ, f φ ∂ν h :=
  st_inv (ising_law 1) (KB_inv π) _ f

lemma nu_int (h : ℝ) {f : (V × Fin b → ℝ) → ℝ} (hf : Tm nsq f) : Integrable f (ν h) := st_int (ising_law 1) _ _ hf

/-- The mean of one Ising spin. -/
lemma r1 (h : ℝ) (a : V) (i : Fin b) : (b * q : ℝ) * mn (ν h) (a, i) = mn (ν' h) a := by
  have s : ∀ j, mn (ν h) (a, j) = mn (ν h) (a, i) := fun j => by
    have := nu_inv (θ := θ) (q := q) (J := J) (sJ := sJ) (fun _ : V => Equiv.swap i j) h fun φ => φ (a, i)
    simp only [bpp, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.swap_apply_left] at this
    exact this
  have k := st_block (θ := θ) (q := q) (J := J) (sJ := sJ) (b := b) h (f := fun φ => φ a) (by fun_prop)
  unfold mn at s ⊢
  rw [← k, integral_const_mul, integral_finsetSum _ fun j _ => nu_int h (Spin.tm_coord _), sum_congr rfl fun j _ => s j]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The derivative in the field of the block spins. -/
lemma nu_deriv {f : (V × Fin b → ℝ) → ℝ} (hf : Tm nsq f) (h : ℝ) :
    HasDerivAt (fun h : ℝ => ∫ φ, f φ ∂ν h) (q * ∑ y, (∫ φ, f φ * φ y ∂ν h - (∫ φ, f φ ∂ν h) * mn (ν h) y)) h := by
  have := (un_deriv (ising_law 1) (mt (KB θ q J sJ b)) hf (h * q)).comp h ((hasDerivAt_id h).mul_const (q : ℝ))
  refine this.congr_deriv ?_
  unfold nu
  ring

/-- The sum of the covariances with one Ising spin. -/
lemma r2 (h : ℝ) (a : V) (i : Fin b) : (b * q : ℝ) * (q * ∑ x, cv (ν h) (a, i) x) = ∑ c, cv (ν' h) a c := by
  have d1 := (nu_deriv (θ := θ) (q := q) (J := J) (sJ := sJ) (Spin.tm_coord (a, i)) h).const_mul (b * q : ℝ)
  have d2 := un_deriv (blk_law θ q b) (mJ J) (Spin.tm_coord a) h
  have e : (fun h : ℝ => (b * q : ℝ) * ∫ φ, φ (a, i) ∂ν h) = fun h => ∫ φ, φ a ∂st (blk θ q b) (mJ J) fun _ => h := funext fun h => r1 h a i
  rw [e] at d1
  exact d1.unique d2

/-- The sum of the third cumulants with one Ising spin. -/
lemma r3 (h : ℝ) (a : V) (i : Fin b) : (b * q : ℝ) * (q ^ 2 * ∑ x, ∑ y, k3 (ν h) (a, i) x y) = ∑ c, ∑ d, k3 (ν' h) a c d := by
  have d1 := ((HasDerivAt.fun_sum fun y (_ : y ∈ univ) => cv_deriv (ising_law 1) (mt (KB θ q J sJ b)) 0 (fun _ => 1) (a, i) y (h * q)).comp h ((hasDerivAt_id h).mul_const (q : ℝ))).const_mul (b * q * q : ℝ)
  have d2 := HasDerivAt.fun_sum fun y (_ : y ∈ univ) => cv_deriv (blk_law θ q b) (mJ J) 0 (fun _ => 1) a y h
  have e1 : ∀ h : ℝ, (0 + h • fun _ => 1 : V × Fin b → ℝ) = fun _ => h := fun h => by ext x; simp
  have e2 : ∀ h : ℝ, (0 + h • fun _ => 1 : V → ℝ) = fun _ => h := fun h => by ext x; simp
  simp only [e1, e2, one_mul] at d1 d2
  have e : (fun h : ℝ => (b * q * q : ℝ) * ((fun s => ∑ y, cv (st (ising 1) (mt (KB θ q J sJ b)) fun _ => s) (a, i) y) ∘ fun y => id y * (q : ℝ)) h)
      = fun h => ∑ y, cv (st (blk θ q b) (mJ J) fun _ => h) a y := funext fun h => by
    have := r2 (θ := θ) (q := q) (J := J) (sJ := sJ) h a i
    rw [← mul_assoc] at this
    exact this
  rw [e] at d1
  refine Eq.trans ?_ (d1.unique d2)
  unfold nu
  ring

/-- The square of a block spin. -/
lemma sq_block (h : ℝ) (a c : V) : (q : ℝ) ^ 2 * ∑ i, ∑ j, ∫ φ, φ (a, i) * φ (c, j) ∂ν h = ∫ φ, φ a * φ c ∂ν' h := by
  have k := st_block (θ := θ) (q := q) (J := J) (sJ := sJ) (b := b) h (f := fun φ => φ a * φ c) (by fun_prop)
  rw [← k]
  have e : ∀ φ : V × Fin b → ℝ, (q * ∑ i, φ (a, i)) * (q * ∑ i, φ (c, i)) = (q : ℝ) ^ 2 * ∑ i, ∑ j, φ (a, i) * φ (c, j) := fun φ => by
    rw [← sum_mul_sum]; ring
  simp only [e]
  have t : ∀ i j, Integrable (fun φ : V × Fin b → ℝ => φ (a, i) * φ (c, j)) (ν h) := fun i j => nu_int h ((Spin.tm_coord _).mul (Spin.tm_coord _))
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j]
  congr 1
  exact sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => t i j).symm

lemma ct3_mul {κ : Type*} (m : Measure (κ → ℝ)) (y u v : κ) : ct3 m y u v = ∫ φ, φ u * φ v * φ y ∂m - (∫ φ, φ u * φ v ∂m) * mn m y := by
  unfold ct3 mn
  rw [mul_comm (∫ φ, φ y ∂m)]
  congr 2
  ext φ; ring

/-- `∑_{i,j} ⟨·; σ_i σ_j⟩` in one block. -/
lemma r5 (h : ℝ) (a c : V) : (q : ℝ) ^ 2 * ∑ i, ∑ j, q * ∑ y, ct3 (ν h) y (a, i) (c, j) = ∑ d, ct3 (ν' h) d a c := by
  have d0 : ∀ i j, HasDerivAt (fun h : ℝ => ∫ φ, φ (a, i) * φ (c, j) ∂ν h) (q * ∑ y, ct3 (ν h) y (a, i) (c, j)) h := fun i j =>
    (nu_deriv ((Spin.tm_coord (a, i)).mul (Spin.tm_coord (c, j))) h).congr_deriv (congrArg _ (sum_congr rfl fun y _ => (ct3_mul _ _ _ _).symm))
  have d1 : HasDerivAt (fun h : ℝ => (q : ℝ) ^ 2 * ∑ i, ∑ j, ∫ φ, φ (a, i) * φ (c, j) ∂ν h) ((q : ℝ) ^ 2 * ∑ i, ∑ j, q * ∑ y, ct3 (ν h) y (a, i) (c, j)) h :=
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => d0 i j).const_mul _
  have d2 : HasDerivAt (fun h : ℝ => ∫ φ, φ a * φ c ∂ν' h) (∑ d, ct3 (ν' h) d a c) h :=
    (un_deriv (blk_law θ q b) (mJ J) ((Spin.tm_coord a).mul (Spin.tm_coord c)) h).congr_deriv (sum_congr rfl fun y _ => (ct3_mul _ _ _ _).symm)
  have e : (fun h : ℝ => (q : ℝ) ^ 2 * ∑ i, ∑ j, ∫ φ, φ (a, i) * φ (c, j) ∂ν h) = fun h => ∫ φ, φ a * φ c ∂ν' h := funext fun h => sq_block h a c
  rw [e] at d1
  exact d1.unique d2

/-- The two-point function of the Ising spins, summed over one block. -/
lemma r4 (h : ℝ) (a c : V) (p : Fin b) : (b * q ^ 2 : ℝ) * ∑ i, ∫ φ, φ (a, i) * φ (c, p) ∂ν h = ∫ φ, φ a * φ c ∂ν' h := by
  have s : ∀ j, ∑ i, ∫ φ, φ (a, i) * φ (c, j) ∂ν h = ∑ i, ∫ φ, φ (a, i) * φ (c, p) ∂ν h := fun j => by
    rw [← Equiv.sum_comp (Equiv.swap p j)]
    refine sum_congr rfl fun i _ => ?_
    have := nu_inv (θ := θ) (q := q) (J := J) (sJ := sJ) (fun _ : V => Equiv.swap p j) h fun φ => φ (a, i) * φ (c, p)
    simp only [bpp, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.swap_apply_left] at this
    exact this
  rw [← sq_block (sJ := sJ), sum_comm, sum_congr rfl fun j _ => s j]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Two different Ising spins. -/
lemma r6 (h : ℝ) (P0 : ∀ u v, 0 ≤ ∫ φ, φ u * φ v ∂ν h) {u k : V × Fin b} (ne : u ≠ k) : (b * q ^ 2 : ℝ) * ((b - 1) * ∫ φ, φ u * φ k ∂ν h) ≤ ∫ φ, φ u.1 * φ k.1 ∂ν' h := by
  obtain ⟨a, i⟩ := u
  obtain ⟨c, p⟩ := k
  rw [← r4 (sJ := sJ) h a c p]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases e : a = c
  · subst e
    have ip : i ≠ p := fun e => ne (by rw [e])
    have s : ∀ j ∈ univ.erase p, ∫ φ, φ (a, j) * φ (a, p) ∂ν h = ∫ φ, φ (a, i) * φ (a, p) ∂ν h := fun j hj => by
      have := nu_inv (θ := θ) (q := q) (J := J) (sJ := sJ) (fun _ : V => Equiv.swap i j) h fun φ => φ (a, i) * φ (a, p)
      simp only [bpp, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ip.symm (ne_of_mem_erase hj).symm] at this
      exact this
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset p univ) fun j _ _ => P0 _ _)
    rw [sum_congr rfl s, Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := p.2; omega), Nat.cast_one]
  · have s : ∀ j, ∫ φ, φ (a, j) * φ (c, p) ∂ν h = ∫ φ, φ (a, i) * φ (c, p) ∂ν h := fun j => by
      have := nu_inv (θ := θ) (q := q) (J := J) (sJ := sJ) (fun x : V => if x = a then Equiv.swap i j else 1) h fun φ => φ (a, i) * φ (c, p)
      simp only [bpp, Equiv.prodShear_apply, Equiv.refl_apply, ite_true, Equiv.swap_apply_left, Ne.symm e, ite_false, Equiv.Perm.coe_one, id] at this
      exact this
    simp only [s, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (P0 _ _)

end DSTriviality.GS
