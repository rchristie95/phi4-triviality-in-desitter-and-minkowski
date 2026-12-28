import Mathlib

/-!
Taylor norm of `notes/t2_t4_norms.md`, Section 2, and Lemma 1 (submultiplicativity).

`E` is the space of fields: any real normed space. In the note it is the space of functions on the
finitely many sites; the topology of `E` is used only to differentiate. The norm of the test
functions `‖·‖_(h,Φ)` is an arbitrary seminorm `p` on `E`. (The lattice norm of the note, with the
factor `h⁻¹`, is such a `p`, and so are `‖·‖_(h,Φ(Y))` and `‖·‖_(h,Φ~(Y))`: see `RgNorm4`.)

* `norm_D p F n φ` is `‖Dⁿ F(φ)‖_h`, the supremum of `|Dⁿ F(φ)(f₁, …, fₙ)|` over `p (f i) ≤ 1`.
* `norm_T p F φ` is `‖F‖_(h,T(φ)) = ∑ₙ (1/n!) ‖Dⁿ F(φ)‖_h`.

Both have values in `[0, ∞]`, so nothing about convergence has to be assumed.

`norm_T_mul_le` is Lemma 1. Differences from the text: the activities take values in any commutative
real Banach algebra (the text: `ℂ`), and "smooth" is `ContDiff ℝ ∞`. `norm_T_smul` says that the
seminorm `h⁻¹ p` gives the weights `hⁿ/n!`.
-/

open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
local notation:10000 n "!" => Nat.factorial n
open Finset

namespace Rg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `‖Dⁿ F(φ)‖`: supremum over directions in the unit ball of `p`. -/
noncomputable def norm_D (p : Seminorm ℝ E) (F : E → A) (n : ℕ) (φ : E) : ℝ≥0∞ :=
  ⨆ f : Fin n → E, ⨆ _ : ∀ i, p (f i) ≤ 1, ‖iteratedFDeriv ℝ n F φ f‖ₑ

/-- The Taylor coefficient `(1/n!) ‖Dⁿ F(φ)‖`. -/
noncomputable def norm_A (p : Seminorm ℝ E) (F : E → A) (n : ℕ) (φ : E) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * norm_D p F n φ

/-- The Taylor norm `‖F‖_(T(φ))`. -/
noncomputable def norm_T (p : Seminorm ℝ E) (F : E → A) (φ : E) : ℝ≥0∞ :=
  ∑' n, norm_A p F n φ

theorem norm_le_D (p : Seminorm ℝ E) (F : E → A) {n : ℕ} (φ : E) (f : Fin n → E)
    (hf : ∀ i, p (f i) ≤ 1) : ‖iteratedFDeriv ℝ n F φ f‖ₑ ≤ norm_D p F n φ :=
  le_iSup₂_of_le f hf le_rfl

theorem norm_D_le {p : Seminorm ℝ E} {F : E → A} {n : ℕ} {φ : E} {C : ℝ≥0∞}
    (h : ∀ f : Fin n → E, (∀ i, p (f i) ≤ 1) → ‖iteratedFDeriv ℝ n F φ f‖ₑ ≤ C) :
    norm_D p F n φ ≤ C := iSup₂_le h

theorem norm_A_le_T (p : Seminorm ℝ E) (F : E → A) (n : ℕ) (φ : E) :
    norm_A p F n φ ≤ norm_T p F φ :=
  le_tsum (fun n => norm_A p F n φ) n

theorem norm_fact_ne (n : ℕ) : (n ! : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast n.factorial_ne_zero

theorem norm_D_eq (p : Seminorm ℝ E) (F : E → A) (n : ℕ) (φ : E) :
    norm_D p F n φ = n ! * norm_A p F n φ := by
  rw [norm_A, ← mul_assoc, ENNReal.mul_inv_cancel (norm_fact_ne n) (ENNReal.natCast_ne_top _),
    one_mul]

theorem norm_D_zero (p : Seminorm ℝ E) (F : E → A) (φ : E) : norm_D p F 0 φ = ‖F φ‖ₑ := by
  refine le_antisymm (norm_D_le fun f _ => by simp) ?_
  simpa using norm_le_D p F φ (n := 0) Fin.elim0 (fun i => i.elim0)

theorem norm_A_zero (p : Seminorm ℝ E) (F : E → A) (φ : E) : norm_A p F 0 φ = ‖F φ‖ₑ := by
  simp [norm_A, norm_D_zero]

/-- The value of `F` is bounded by the Taylor norm. -/
theorem norm_enorm_le_T (p : Seminorm ℝ E) (F : E → A) (φ : E) : ‖F φ‖ₑ ≤ norm_T p F φ :=
  norm_A_zero p F φ ▸ norm_A_le_T p F 0 φ

/-- `‖F‖ = |F(φ)| + ` higher orders. -/
theorem norm_T_eq_add (p : Seminorm ℝ E) (F : E → A) (φ : E) :
    norm_T p F φ = ‖F φ‖ₑ + ∑' n, norm_A p F (n + 1) φ := by
  rw [norm_T, tsum_eq_zero_add' CompleteLattice.summable, norm_A_zero]

/-- A larger seminorm has a smaller unit ball: the first half of Lemma 2 (b). -/
theorem norm_D_anti {p p' : Seminorm ℝ E} (h : p ≤ p') (F : E → A) (n : ℕ) (φ : E) :
    norm_D p' F n φ ≤ norm_D p F n φ :=
  norm_D_le fun f hf => norm_le_D p F φ f fun i => (h (f i)).trans (hf i)

theorem norm_T_anti {p p' : Seminorm ℝ E} (h : p ≤ p') (F : E → A) (φ : E) :
    norm_T p' F φ ≤ norm_T p F φ :=
  tsum_le_tsum fun n => mul_le_mul_right (norm_D_anti h F n φ) _

/-- Directions outside the unit ball, by homogeneity. -/
theorem norm_apply_le_prod (p : Seminorm ℝ E) (F : E → A) {n : ℕ} (φ : E) (f : Fin n → E)
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hf : ∀ i, p (f i) ≤ r i) :
    ‖iteratedFDeriv ℝ n F φ f‖ₑ ≤ ENNReal.ofReal (∏ i, r i) * norm_D p F n φ := by
  have h1 : iteratedFDeriv ℝ n F φ f
      = (∏ i, r i) • iteratedFDeriv ℝ n F φ (fun i => (r i)⁻¹ • f i) := by
    rw [ContinuousMultilinearMap.map_smul_univ, smul_smul, ← Finset.prod_mul_distrib]
    simp [fun i => (hr i).ne']
  have h0 : 0 ≤ ∏ i, r i := Finset.prod_nonneg fun i _ => (hr i).le
  rw [h1, eNorm_smul, Real.eNorm_eq_ofReal h0]
  refine mul_le_mul_right (norm_le_D p F φ _ fun i => ?_) _
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 (hr i)).le, inv_mul_le_iff₀ (hr i), mul_one]
  exact hf i

/-- Directions with possibly vanishing seminorm, if the supremum is finite. -/
theorem norm_apply_le (p : Seminorm ℝ E) (F : E → A) {n : ℕ} (φ : E) (hn : norm_D p F n φ ≠ ⊤)
    (f : Fin n → E) (r : Fin n → ℝ) (hf : ∀ i, p (f i) ≤ r i) :
    ‖iteratedFDeriv ℝ n F φ f‖ ≤ (∏ i, r i) * (norm_D p F n φ).toReal := by
  have key : ∀ ε : ℝ, 0 < ε → ‖iteratedFDeriv ℝ n F φ f‖
      ≤ (∏ i, (r i + ε)) * (norm_D p F n φ).toReal := by
    intro ε hε
    have hr : ∀ i, 0 < r i + ε := fun i => by linarith [apply_nonneg p (f i), hf i]
    have := norm_apply_le_prod p F φ f (fun i => r i + ε) hr (fun i => by linarith [hf i])
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) this
    rwa [toReal_eNorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (hr i).le)] at h2
  have hc : Continuous fun ε : ℝ => (∏ i, (r i + ε)) * (norm_D p F n φ).toReal := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => key ε h)

/-! ### Restriction to finitely many directions -/

/-- `x ↦ ∑ xᵢ fᵢ` from `ℓ¹`. -/
noncomputable def norm_L {n : ℕ} (f : Fin n → E) : PiLp 1 (fun _ : Fin n => ℝ) →L[ℝ] E :=
  ∑ i, (PiLp.proj 1 (fun _ : Fin n => ℝ) i).smulRight (f i)

theorem norm_L_apply {n : ℕ} (f : Fin n → E) (x : PiLp 1 (fun _ : Fin n => ℝ)) :
    norm_L f x = ∑ i, x i • f i := by
  simp [norm_L]

theorem norm_L_ball (p : Seminorm ℝ E) {n : ℕ} (f : Fin n → E) (hf : ∀ i, p (f i) ≤ 1)
    (x : PiLp 1 (fun _ : Fin n => ℝ)) (hx : ‖x‖ ≤ 1) : p (norm_L f x) ≤ 1 := by
  rw [norm_L_apply]
  calc p (∑ i, x i • f i) ≤ ∑ i, p (x i • f i) := map_sum_le_sum p _ _
    _ ≤ ∑ i, ‖x i‖ := Finset.sum_le_sum fun i _ => by
        rw [map_smul_eq_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf i)
    _ = ‖x‖ := by rw [PiLp.norm_eq_sum (by norm_num)]; simp
    _ ≤ 1 := hx

theorem norm_L_single {n : ℕ} (f : Fin n → E) (i : Fin n) :
    norm_L f (PiLp.single 1 i (1 : ℝ)) = f i := by
  rw [norm_L_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operator norm is determined on the unit ball. -/
theorem norm_op_le {n : ℕ} (B : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) A) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ m : Fin n → V, (∀ i, ‖m i‖ ≤ 1) → ‖B m‖ ≤ C) : ‖B‖ ≤ C := by
  refine B.opNorm_le_bound hC fun m => ?_
  by_cases hm : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm
    rw [B.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at hm
    have h1 : B m = (∏ i, ‖m i‖) • B fun i => ‖m i‖⁻¹ • m i := by
      rw [ContinuousMultilinearMap.map_smul_univ, smul_smul, ← Finset.prod_mul_distrib]
      simp [hm]
    have h2 := h (fun i => ‖m i‖⁻¹ • m i) fun i => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hm i))]
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr

theorem norm_pull_apply (F : E → A) {n k : ℕ} (hF : ContDiff ℝ k F) (φ : E) (f : Fin n → E)
    (m : Fin k → PiLp 1 (fun _ : Fin n => ℝ)) :
    iteratedFDeriv ℝ k (fun x => F (φ + norm_L f x)) 0 m
      = iteratedFDeriv ℝ k F φ fun i => norm_L f (m i) := by
  have h1 : (fun x => F (φ + norm_L f x)) = (fun y => F (φ + y)) ∘ (norm_L f) := rfl
  have h2 : ContDiff ℝ k fun y => F (φ + y) := by fun_prop
  rw [h1, (norm_L f).iteratedFDeriv_comp_right h2 0 le_rfl]
  simp [iteratedFDeriv_comp_add_left]

theorem norm_pull_le (p : Seminorm ℝ E) (F : E → A) {n k : ℕ} (hF : ContDiff ℝ k F) (φ : E)
    (f : Fin n → E) (hf : ∀ i, p (f i) ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun x => F (φ + norm_L f x)) 0‖ₑ ≤ norm_D p F k φ := by
  by_cases ht : norm_D p F k φ = ⊤
  · simp [ht]
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_of_le_toReal (norm_op_le _ ENNReal.toReal_nonneg fun m hm => ?_)
  rw [norm_pull_apply F hF φ f m, ← toReal_eNorm]
  exact ENNReal.toReal_mono ht (norm_le_D p F φ _ fun i => norm_L_ball p f hf _ (hm i))

/-- It is enough to bound the operator norms of the restrictions. -/
theorem norm_D_le_of_pull {p : Seminorm ℝ E} {F : E → A} {n : ℕ} (hF : ContDiff ℝ n F) {φ : E}
    {C : ℝ≥0∞} (h : ∀ f : Fin n → E, (∀ i, p (f i) ≤ 1) →
      ‖iteratedFDeriv ℝ n (fun x => F (φ + norm_L f x)) 0‖ₑ ≤ C) : norm_D p F n φ ≤ C := by
  refine norm_D_le fun f hf => (le_trans ?_ (h f hf))
  have h1 := norm_pull_apply F hF φ f fun i => PiLp.single 1 i (1 : ℝ)
  simp only [norm_L_single] at h1
  rw [← h1, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
  simp

/-! ### Lemma 1 -/

section mul
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem norm_D_mul_le (p : Seminorm ℝ E) {F₁ F₂ : E → R} {n : ℕ} (h₁ : ContDiff ℝ n F₁)
    (h₂ : ContDiff ℝ n F₂) (φ : E) :
    norm_D p (fun y => F₁ y * F₂ y) n φ
      ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ≥0∞) * norm_D p F₁ i φ * norm_D p F₂ (n - i) φ := by
  refine norm_D_le_of_pull (h₁.mul h₂) fun f hf => ?_
  have hle : ∀ k ≤ n, ((k : ℕ) : ℕ∞ω) ≤ n := fun k hk => by exact_mod_cast hk
  have g₁ : ContDiff ℝ n fun x => F₁ (φ + norm_L f x) := by fun_prop
  have g₂ : ContDiff ℝ n fun x => F₂ (φ + norm_L f x) := by fun_prop
  have := norm_iteratedFDeriv_mul_le g₁ g₂ 0 (n := n) le_rfl
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal this).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm]
  gcongr
  · exact norm_pull_le p F₁ (h₁.of_le (hle i hi')) φ f hf
  · exact norm_pull_le p F₂ (h₂.of_le (hle _ (Nat.sub_le _ _))) φ f hf

theorem norm_A_mul_le (p : Seminorm ℝ E) {F₁ F₂ : E → R} {n : ℕ} (h₁ : ContDiff ℝ n F₁)
    (h₂ : ContDiff ℝ n F₂) (φ : E) :
    norm_A p (fun y => F₁ y * F₂ y) n φ
      ≤ ∑ ij ∈ antidiagonal n, norm_A p F₁ ij.1 φ * norm_A p F₂ ij.2 φ := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => norm_A p F₁ i φ * norm_A p F₂ j φ)]
  rw [norm_A]
  refine (mul_le_mul_right (norm_D_mul_le p h₁ h₂ φ) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => le_of_eq ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have hc : (n.choose i : ℝ≥0∞) * i ! * (n - i)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [norm_D_eq p F₁, norm_D_eq p F₂]
  calc _ = (n ! : ℝ≥0∞)⁻¹ * ((n.choose i : ℝ≥0∞) * i ! * (n - i)!)
        * (norm_A p F₁ i φ * norm_A p F₂ (n - i) φ) := by ring
    _ = _ := by
      rw [hc, ENNReal.inv_mul_cancel (norm_fact_ne n) (ENNReal.natCast_ne_top _), one_mul]

/-- **Lemma 1.** The Taylor norm is submultiplicative. -/
theorem norm_T_mul_le (p : Seminorm ℝ E) {F₁ F₂ : E → R} (h₁ : ContDiff ℝ ∞ F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (φ : E) :
    norm_T p (fun y => F₁ y * F₂ y) φ ≤ norm_T p F₁ φ * norm_T p F₂ φ := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  calc norm_T p (fun y => F₁ y * F₂ y) φ
      ≤ ∑' n, ∑ ij ∈ antidiagonal n, norm_A p F₁ ij.1 φ * norm_A p F₂ ij.2 φ :=
        tsum_le_tsum fun n => norm_A_mul_le p (h₁.of_le (hi n)) (h₂.of_le (hi n)) φ
    _ = ∑' x : Σ n, antidiagonal n, norm_A p F₁ x.2.1.1 φ * norm_A p F₂ x.2.1.2 φ := by
        rw [tsum_sigma (fun (n : ℕ) (x : antidiagonal n) => norm_A p F₁ x.1.1 φ * norm_A p F₂ x.1.2 φ)]
        refine tsum_congr fun n => ?_
        rw [tsum_fintype]
        exact (Finset.sum_coe_sort (antidiagonal n)
          (fun ij => norm_A p F₁ ij.1 φ * norm_A p F₂ ij.2 φ)).symm
    _ = ∑' x : ℕ × ℕ, norm_A p F₁ x.1 φ * norm_A p F₂ x.2 φ :=
        Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun x : ℕ × ℕ => norm_A p F₁ x.1 φ * norm_A p F₂ x.2 φ)
    _ = norm_T p F₁ φ * norm_T p F₂ φ := by
        rw [tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rfl

theorem norm_D_const (p : Seminorm ℝ E) (c : A) (n : ℕ) (φ : E) :
    norm_D p (fun _ => c) (n + 1) φ = 0 := by
  refine le_antisymm (norm_D_le fun f _ => ?_) zero_le
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp

theorem norm_T_const (p : Seminorm ℝ E) (c : A) (φ : E) : norm_T p (fun _ => c) φ = ‖c‖ₑ := by
  rw [norm_T_eq_add]; simp [norm_A, norm_D_const]

/-- Lemma 1 for finite products. -/
theorem norm_T_prod_le [NormOneClass R] {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι)
    {F : ι → E → R} (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (φ : E) :
    norm_T p (fun y => ∏ i ∈ s, F i y) φ ≤ ∏ i ∈ s, norm_T p (F i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    refine (norm_T_mul_le p (h a (by simp)) (contDiff_prod fun i hi => h i (by simp [hi])) φ).trans ?_
    gcongr
    exact ih fun i hi => h i (by simp [hi])

end mul

/-! ### Triangle inequality and the weights `hⁿ/n!` -/

theorem norm_A_add_le (p : Seminorm ℝ E) {F₁ F₂ : E → A} {n : ℕ} (h₁ : ContDiff ℝ n F₁)
    (h₂ : ContDiff ℝ n F₂) (φ : E) :
    norm_A p (fun y => F₁ y + F₂ y) n φ ≤ norm_A p F₁ n φ + norm_A p F₂ n φ := by
  rw [norm_A, norm_A, norm_A, ← mul_add]
  refine mul_le_mul_right (norm_D_le fun f hf => ?_) _
  rw [show (fun y => F₁ y + F₂ y) = F₁ + F₂ from rfl,
    iteratedFDeriv_add_apply h₁.contDiffAt h₂.contDiffAt]
  exact (eNorm_add_le _ _).trans (add_le_add (norm_le_D p F₁ φ f hf) (norm_le_D p F₂ φ f hf))

theorem norm_T_add_le (p : Seminorm ℝ E) {F₁ F₂ : E → A} (h₁ : ContDiff ℝ ∞ F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (φ : E) :
    norm_T p (fun y => F₁ y + F₂ y) φ ≤ norm_T p F₁ φ + norm_T p F₂ φ := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  rw [norm_T, norm_T, norm_T, ← tsum_add]
  exact tsum_le_tsum fun n => norm_A_add_le p (h₁.of_le (hi n)) (h₂.of_le (hi n)) φ

/-- With test functions of size `h` for `p`, that is with the seminorm `h⁻¹ p`, the coefficient of
order `n` gets the factor `hⁿ`. -/
theorem norm_D_smul (p : Seminorm ℝ E) (F : E → A) (n : ℕ) (φ : E) (h : ℝ≥0) (hh : h ≠ 0) :
    norm_D (h⁻¹ • p) F n φ = (h : ℝ≥0∞) ^ n * norm_D p F n φ := by
  have key : ∀ (q : Seminorm ℝ E) (t : ℝ≥0), t ≠ 0 →
      norm_D (t⁻¹ • q) F n φ ≤ (t : ℝ≥0∞) ^ n * norm_D q F n φ := by
    intro q t ht
    have ht' : (0 : ℝ) < t := by positivity
    refine norm_D_le fun f hf => ?_
    have := norm_apply_le_prod q F φ f (fun _ => (t : ℝ)) (fun _ => ht') fun i => by
      have := hf i
      rw [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
        inv_mul_le_iff₀ ht', mul_one] at this
      exact this
    simpa [ENNReal.ofReal_pow ht'.le] using this
  refine le_antisymm (key p h hh) ?_
  have h2 := key (h⁻¹ • p) h⁻¹ (inv_ne_zero hh)
  rw [inv_inv, smul_smul, mul_inv_cancel₀ hh, one_smul] at h2
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  have h3 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hh
  rw [← mul_assoc, ← mul_pow, ENNReal.coe_inv hh, ENNReal.mul_inv_cancel h3 ENNReal.coe_ne_top,
    one_pow, one_mul]

/-- The weights `hⁿ/n!`. -/
theorem norm_T_smul (p : Seminorm ℝ E) (F : E → A) (φ : E) (h : ℝ≥0) (hh : h ≠ 0) :
    norm_T (h⁻¹ • p) F φ = ∑' n : ℕ, (h : ℝ≥0∞) ^ n / n ! * norm_D p F n φ := by
  refine tsum_congr fun n => ?_
  rw [norm_A, norm_D_smul p F n φ h hh, ENNReal.div_eq_inv_mul]; ring

end Rg
