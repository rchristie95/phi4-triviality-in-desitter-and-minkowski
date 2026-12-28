import FixedCoupling.RgNorm4

/-!
`notes/t2_t4_norms.md`, **Proposition 8 (T2, the contraction)**: the abstract core, Steps 1 to 3 of the
proof. `RgCon2` and `RgCon3` have the Taylor approximation of the test functions on the lattice, `RgCon4` the
passage to the torus, `RgCon5` and `RgCon6` the statement on the torus, where every hypothesis of the present file is discharged.

`E` is the space of fields, `p = ‖·‖_(h,Φ(X^□))`, `p' = ‖·‖_(h₊,Φ₊(X^□))`, `Q = (Loc_X F)(X)`,
`θ = h₊/h`.

* `con_core` is Steps 2 and 3: orders `n ≥ k` have the factor `θ^k`, and the orders `n < k` at `φ` are
  reduced to those at `φ = 0` by Taylor's formula in the field.
* `con_step1` is the expansion in Step 1 for one order `n`: `f_i = P_(i,0) + … + P_(i,D) + e_i`.
* `con_abs` is Proposition 8 with these named hypotheses:
  `hpair` (T1: `F - Q` pairs to zero with products of test polynomials of total degree `< 5 - n`),
  `hbd` (T1: the bound of `Loc`, order by order), `hQ5` (`Loc` has degree at most 4), `eF`, `eQ`
  (evenness), and `dec2`, `dec0` (the Taylor approximation of a test function to the orders 2 and 0,
  with the gains `L^(-3)` and `L^(-1)`).

DIFFERENCE FROM THE TEXT. This file is abstract (any normed space of fields, any two seminorms); the
constant is explicit. Values are in any real normed space. `Pol k ⊆ E` stands for the polynomials of
degree at most `k` in the lattice variable.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma con_le (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top

/-- The orders `n ≥ k` do not see a polynomial of degree less than `k`. -/
lemma con_A_sub (p : Seminorm ℝ E) {F Q : E → A} {k : ℕ} (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q)
    (hQk : ∀ ψ, iteratedFDeriv ℝ k Q ψ = 0) {n : ℕ} (hn : k ≤ n) (φ : E) :
    norm_A p (fun ψ => F ψ - Q ψ) n φ = norm_A p F n φ := by
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have : iteratedFDeriv ℝ n (fun ψ => F ψ - Q ψ) φ = iteratedFDeriv ℝ n F φ := by
    rw [show (fun ψ => F ψ - Q ψ) = F - Q from rfl,
      iteratedFDeriv_sub_apply (hF.of_le hle).contDiffAt (hQ.of_le hle).contDiffAt,
      norm_deriv_zero hQk n hn, sub_zero]
  unfold norm_A norm_D
  rw [this]

/-- **Steps 2 and 3** of Proposition 8, for any order `k` (the text: `k = 5`). `κ` is the gain of Step 1
at `φ = 0`. -/
theorem con_core {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ ≤ 1) (h : p ≤ θ • p')
    {F Q : E → A} {k : ℕ} (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q)
    (hQk : ∀ ψ, iteratedFDeriv ℝ k Q ψ = 0) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤)
    (h1 : ∑ n ∈ range k, norm_A p' (fun ψ => F ψ - Q ψ) n 0 ≤ κ * norm_T p F 0) (φ : E) :
    norm_T p' (fun ψ => F ψ - Q ψ) φ ≤ (κ + (θ : ℝ≥0∞) ^ k) * (1 + ENNReal.ofReal (p' φ)) ^ k *
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) := by
  set X := ENNReal.ofReal (p' φ)
  set S := ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) with hS
  set G : E → A := fun ψ => F ψ - Q ψ with hG
  have hGc : ContDiff ℝ ∞ G := hF.sub hQ
  have hX : (1 + X) ^ k ≠ 0 := pow_ne_zero _ (by simp)
  have hθk : (θ : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hθ)
  by_cases hSt : S = ⊤
  · rw [hSt, ENNReal.mul_top (mul_ne_zero (by simp [hθ]) hX)]; exact le_top
  have hSle : ∀ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) ≤ S := fun t ht =>
    le_iSup₂_of_le t ht le_rfl
  have hS0 : norm_T p F 0 ≤ S := by simpa using hSle 0 (by simp)
  have h1' : ∑ n ∈ range k, norm_A p' G n 0 ≤ κ * S := h1.trans (by gcongr)
  have h0 : ∀ n < k, norm_A p' G n 0 ≠ ⊤ := fun n hn =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hκ hSt)
      ((Finset.single_le_sum (f := fun n => norm_A p' G n 0) (fun _ _ => zero_le)
        (Finset.mem_range.2 hn)).trans h1')
  have hM : (θ : ℝ≥0∞) ^ k * S ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hSt
  have h2 : ∀ n ∈ range k, norm_A p' G n φ ≤ ∑ m ∈ range (k - n),
      ((n + m).choose n : ℝ≥0∞) * X ^ m * norm_A p' G (n + m) 0
        + (k.choose n : ℝ≥0∞) * X ^ (k - n) * ((θ : ℝ≥0∞) ^ k * S) := by
    intro n hn
    have hn' : n + (k - n) = k := by have := Finset.mem_range.1 hn; omega
    have hle := con_le (n + (k - n))
    have := norm_A_taylor p' n (k - n) (hGc.of_le hle) φ hM
      (fun m hm => h0 _ (by omega))
      (fun t ht => by
        rw [hn', hG, con_A_sub p' hF hQ hQk le_rfl]
        refine (norm_A_scale hθ h F k _).trans ?_
        gcongr
        exact (norm_A_le_T p F k _).trans (hSle t ht))
    rwa [hn'] at this
  have hsplit : norm_T p' G φ = ∑ n ∈ range k, norm_A p' G n φ + ∑' n, norm_A p' G (n + k) φ :=
    (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n => norm_A p' G n φ)).symm
  have htail : ∑' n, norm_A p' G (n + k) φ ≤ (θ : ℝ≥0∞) ^ k * S := by
    have e : ∀ n, norm_A p' G (n + k) φ = norm_A p' F (n + k) φ := fun n =>
      con_A_sub p' hF hQ hQk (by omega) φ
    simp only [e]
    refine (norm_tail_scale hθ hθ1 h F φ k).trans ?_
    gcongr
    simpa using hSle 1 (by simp)
  have hb : ∑ n ∈ range k, (k.choose n : ℝ≥0∞) * X ^ (k - n) + 1 = (1 + X) ^ k := by
    rw [← norm_binom, Finset.sum_range_succ]; simp
  rw [hsplit]
  calc _ ≤ (∑ r ∈ range k, (1 + X) ^ r * norm_A p' G r 0
        + (∑ n ∈ range k, (k.choose n : ℝ≥0∞) * X ^ (k - n)) * ((θ : ℝ≥0∞) ^ k * S))
        + (θ : ℝ≥0∞) ^ k * S := by
        refine add_le_add ((Finset.sum_le_sum h2).trans (le_of_eq ?_)) htail
        rw [Finset.sum_add_distrib, norm_double_sum X (fun r => norm_A p' G r 0), Finset.sum_mul]
    _ = ∑ r ∈ range k, (1 + X) ^ r * norm_A p' G r 0 + (1 + X) ^ k * ((θ : ℝ≥0∞) ^ k * S) := by
        rw [← hb]; ring
    _ ≤ (1 + X) ^ k * (κ * S) + (1 + X) ^ k * ((θ : ℝ≥0∞) ^ k * S) := by
        gcongr
        refine le_trans ?_ (mul_le_mul_right h1' _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have : r ≤ k := (Finset.mem_range.1 hr).le
        gcongr
        simp
    _ = _ := by ring

/-- **Step 1**, one order `n`: the expansion of the test functions into polynomials and a remainder. -/
theorem con_step1 {p p' : Seminorm ℝ E} {F : E → A} {n D : ℕ} {C θ L : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    (hL : 1 ≤ L) (Pol : ℕ → Set E)
    (dec : ∀ f, p' f ≤ 1 → ∃ g : Fin (D + 2) → E, f = ∑ k, g k ∧
      (∀ k, p (g k) ≤ C * θ / L ^ (k : ℕ)) ∧ ∀ k : Fin (D + 2), (k : ℕ) ≤ D → g k ∈ Pol k)
    (hpair : ∀ (g : Fin n → E) (r : Fin n → ℕ), (∀ i, g i ∈ Pol (r i)) → ∑ i, r i ≤ D →
      iteratedFDeriv ℝ n F 0 g = 0) :
    norm_A p' F n 0 ≤ ENNReal.ofReal ((D + 2) ^ n * (C * θ) ^ n / L ^ (D + 1)) * norm_A p F n 0 := by
  have hL0 : 0 < L := by linarith
  have hc : 0 < (D + 2 : ℝ) ^ n * (C * θ) ^ n / L ^ (D + 1) := by positivity
  suffices hs : norm_D p' F n 0 ≤
      ENNReal.ofReal ((D + 2) ^ n * (C * θ) ^ n / L ^ (D + 1)) * norm_D p F n 0 by
    rw [norm_A, norm_A]
    exact (mul_le_mul_right hs _).trans (le_of_eq (by ring))
  by_cases ht : norm_D p F n 0 = ⊤
  · rw [ht, ENNReal.mul_top (by simpa using hc)]; exact le_top
  refine norm_D_le fun f hf => ?_
  choose g h1 h2 h3 using fun i => dec (f i) (hf i)
  rw [show f = fun i => ∑ k, g i k from funext h1]
  rw [ContinuousMultilinearMap.map_sum, ← ofReal_norm, ← ENNReal.ofReal_toReal ht,
    ← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set N := (norm_D p F n 0).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have key : ∀ r : Fin n → Fin (D + 2), ‖iteratedFDeriv ℝ n F 0 fun i => g i (r i)‖ ≤
      (C * θ) ^ n / L ^ (D + 1) * N := by
    intro r
    by_cases hr : ∑ i, (r i : ℕ) ≤ D
    · rw [hpair _ (fun i => (r i : ℕ)) (fun i => h3 i _ ?_) hr, norm_zero]
      · positivity
      · exact (Finset.single_le_sum (f := fun i => (r i : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hr
    · refine (norm_apply_le p F 0 ht _ _ fun i => h2 i (r i)).trans ?_
      gcongr
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hL (by omega))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ => key r).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The odd derivatives of an even function vanish at zero. -/
lemma con_odd {F : E → A} (hF : ContDiff ℝ ∞ F) (eF : ∀ φ, F (-φ) = F φ) {n : ℕ} (hn : Odd n) :
    iteratedFDeriv ℝ n F 0 = 0 := by
  have h1 := (-ContinuousLinearMap.id ℝ E).iteratedFDeriv_comp_right (hF.of_le
    (by exact_mod_cast le_top : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) (0 : E) (i := n) le_rfl
  have e : F ∘ (-ContinuousLinearMap.id ℝ E) = F := by ext φ; simp [eF]
  have h : iteratedFDeriv ℝ n F 0 = -iteratedFDeriv ℝ n F 0 := by
    ext v
    have h3 := congrFun (congrArg DFunLike.coe h1) v
    rw [e] at h3
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
    have h4 : (fun i => (-ContinuousLinearMap.id ℝ E) (v i)) = fun i => (-1 : ℝ) • v i := by ext i; simp
    rw [h4, ContinuousMultilinearMap.map_smul_univ] at h3
    simpa [hn.neg_one_pow] using h3
  have h2 : (2 : ℝ) • iteratedFDeriv ℝ n F 0 = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma con_A_of_zero (p : Seminorm ℝ E) {F : E → A} {n : ℕ} {φ : E}
    (h : iteratedFDeriv ℝ n F φ = 0) : norm_A p F n φ = 0 := by
  have : norm_D p F n φ ≤ 0 := norm_D_le fun f _ => by simp [h]
  rw [norm_A, le_antisymm this zero_le, mul_zero]

lemma con_A_sub_le (p : Seminorm ℝ E) {F Q : E → A} {n : ℕ} (hF : ContDiff ℝ ∞ F)
    (hQ : ContDiff ℝ ∞ Q) (φ : E) :
    norm_A p (fun ψ => F ψ - Q ψ) n φ ≤ norm_A p F n φ + norm_A p Q n φ := by
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [norm_A, norm_A, norm_A, ← mul_add]
  gcongr
  refine norm_D_le fun f hf => ?_
  rw [show (fun ψ => F ψ - Q ψ) = F - Q from rfl,
    iteratedFDeriv_sub_apply (hF.of_le hle).contDiffAt (hQ.of_le hle).contDiffAt]
  exact (eNorm_sub_le).trans (add_le_add (norm_le_D p F φ f hf) (norm_le_D p Q φ f hf))

/-- **Proposition 8 (T2)**, abstract form. The hypotheses are listed in the docstring of the file. -/
theorem con_abs {p p' : Seminorm ℝ E} {θ : ℝ≥0} {L C : ℝ} {C₁ : ℝ≥0} (hθ : θ ≠ 0) (hL : 2 ≤ L)
    (hθL : (θ : ℝ) ≤ 2 / L) (hC : 0 < C) (h : p ≤ θ • p')
    {F Q : E → A} (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q)
    (hQ5 : ∀ ψ, iteratedFDeriv ℝ 5 Q ψ = 0) (eF : ∀ φ, F (-φ) = F φ) (eQ : ∀ φ, Q (-φ) = Q φ)
    (Pol : ℕ → Set E)
    (hpair : ∀ (n : ℕ) (g : Fin n → E) (r : Fin n → ℕ), (∀ i, g i ∈ Pol (r i)) → ∑ i, r i + n < 5 →
      iteratedFDeriv ℝ n (fun ψ => F ψ - Q ψ) 0 g = 0)
    (hbd : ∀ n, n = 2 ∨ n = 4 → norm_A p Q n 0 ≤ C₁ * norm_A p F n 0)
    (dec2 : ∀ f, p' f ≤ 1 → ∃ g : Fin (2 + 2) → E, f = ∑ k, g k ∧
      (∀ k, p (g k) ≤ C * θ / L ^ (k : ℕ)) ∧ ∀ k : Fin (2 + 2), (k : ℕ) ≤ 2 → g k ∈ Pol k)
    (dec0 : ∀ f, p' f ≤ 1 → ∃ g : Fin (0 + 2) → E, f = ∑ k, g k ∧
      (∀ k, p (g k) ≤ C * θ / L ^ (k : ℕ)) ∧ ∀ k : Fin (0 + 2), (k : ℕ) ≤ 0 → g k ∈ Pol k) (φ : E) :
    norm_T p' (fun ψ => F ψ - Q ψ) φ ≤
      ENNReal.ofReal (((64 * C ^ 2 + 256 * C ^ 4) * (1 + C₁) + 32) * (L ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (p' φ)) ^ 5 * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) := by
  have hL0 : 0 < L := by linarith
  have hθ0 : (0 : ℝ) < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have : (2 : ℝ) / L ≤ 1 := by rw [div_le_one hL0]; exact hL
    exact_mod_cast hθL.trans this
  set G : E → A := fun ψ => F ψ - Q ψ with hG
  have eG : ∀ φ, G (-φ) = G φ := fun φ => by simp only [hG, eF, eQ]
  have hodd : ∀ n, Odd n → norm_A p' G n 0 = 0 := fun n hn => con_A_of_zero p' (con_odd (hF.sub hQ) eG hn)
  have hzero : norm_A p' G 0 0 = 0 := by
    refine con_A_of_zero p' ?_
    ext g
    rw [hpair 0 g Fin.elim0 (fun i => i.elim0) (by simp)]; rfl
  have hGb : ∀ n, n = 2 ∨ n = 4 → norm_A p G n 0 ≤ (1 + C₁ : ℝ≥0) * norm_T p F 0 := fun n hn => by
    refine (con_A_sub_le p hF hQ 0).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add (norm_A_le_T p F n 0) ((hbd n hn).trans ?_)
    gcongr; exact norm_A_le_T p F n 0
  have h2 : norm_A p' G 2 0 ≤ ENNReal.ofReal (64 * C ^ 2 * (L ^ 5)⁻¹) * ((1 + C₁ : ℝ≥0) * norm_T p F 0) := by
    refine (con_step1 (n := 2) (D := 2) hC hθ0 (by linarith) Pol dec2
      (fun g r hg hr => hpair 2 g r hg (by omega))).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hGb 2 (.inl rfl))
    calc _ ≤ ((2 : ℕ) + 2 : ℝ) ^ 2 * (C * (2 / L)) ^ 2 / L ^ (2 + 1) := by gcongr
      _ = _ := by push_cast; field_simp; norm_num
  have h4 : norm_A p' G 4 0 ≤ ENNReal.ofReal (256 * C ^ 4 * (L ^ 5)⁻¹) * ((1 + C₁ : ℝ≥0) * norm_T p F 0) := by
    refine (con_step1 (n := 4) (D := 0) hC hθ0 (by linarith) Pol dec0
      (fun g r hg hr => hpair 4 g r hg (by omega))).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hGb 4 (.inr rfl))
    calc _ ≤ ((0 : ℕ) + 2 : ℝ) ^ 4 * (C * (2 / L)) ^ 4 / L ^ (0 + 1) := by gcongr
      _ = _ := by push_cast; field_simp; norm_num
  have hsum : ∑ n ∈ range 5, norm_A p' G n 0 ≤
      ENNReal.ofReal ((64 * C ^ 2 + 256 * C ^ 4) * (1 + C₁) * (L ^ 5)⁻¹) * norm_T p F 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, hodd 1 (by decide), hodd 3 (by decide), hzero]
    simp only [zero_add, add_zero]
    refine (add_le_add h2 h4).trans (le_of_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; push_cast; ring
  refine (con_core hθ hθ1 h hF hQ hQ5 ENNReal.ofReal_ne_top hsum φ).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hθ0.le, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (θ : ℝ) ^ 5 ≤ (2 / L) ^ 5 := by gcongr
  rw [div_pow] at this
  rw [add_mul _ (32 : ℝ)]
  refine add_le_add le_rfl (this.trans_eq ?_)
  norm_num [div_eq_mul_inv]

end Rg
