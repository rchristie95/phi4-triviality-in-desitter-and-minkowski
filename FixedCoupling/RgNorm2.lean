import FixedCoupling.RgNorm

/-!
`notes/t2_t4_norms.md`, Section 3: Lemma 2 (a) and (b) (polynomials, monotonicity), Lemma 3
(interpolation, (interp) of the draft) and Lemma 4 (exponentials, (T5) of the draft).

* `norm_T_poly` is Lemma 2 (a): a polynomial of degree `k` is a function of the field with
  `D^(k+1) F = 0`. `norm_poly_deriv` (`RgNorm3`) proves this for polynomials in finitely many variables.
* `norm_T_mono` is Lemma 2 (b): the two norms of test functions are seminorms `p`, `p'` with
  `p ≤ θ p'`, `θ = h₊/h ≤ 1` (proved for the lattice norms in `RgNorm4`).
* `norm_interp` is Lemma 3 with constant 1, `θ = h'/h`. (`k ≥ 1` and `θ ≤ 1` are used as in the
  text; `k = 0` is allowed.) `F` is `C^k`.
* `norm_T_exp_neg` is Lemma 4. Here `‖F‖_(T(φ)) < ∞` is assumed: otherwise the right side is `∞`.
  The proof differs from the text, which uses the exponential series: the recursion for the
  derivatives of `e^G` is compared with a differential inequality for the partial sums.

The seminorms are arbitrary, so the statements "if `F` depends on the field in `Y` only,
`Φ(Y)` may be used" follow by taking the infimum seminorm (`norm_T_quot` in `RgNorm4`).
-/

open scoped NNReal ContDiff
open Finset
local notation:10000 n "!" => Nat.factorial n
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-! ### Taylor's formula with a sharp remainder -/

theorem norm_taylor_one {C : ℝ} : ∀ (K : ℕ) (u : ℕ → ℝ → A)
    (_ : ∀ m < K, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (u m) (u (m + 1) t) t)
    (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u K t‖ ≤ C), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ‖u 0 t‖ ≤ ∑ m ∈ range K, ‖u m 0‖ * (t ^ m / m !) + C * (t ^ K / K !) := by
  intro K
  induction K with
  | zero => intro u _ hC t ht; simpa using hC t ht
  | succ K ih =>
    intro u hu hC
    have h1 := ih (fun m => u (m + 1)) (fun m hm => hu (m + 1) (by omega)) hC
    have hpow : ∀ (m : ℕ) (x : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (m + 1) / (m + 1)!) (x ^ m / m !) x := by
      intro m x
      have := (hasDerivAt_pow (m + 1) x).div_const ((m + 1)! : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have : (m ! : ℝ) ≠ 0 := by positivity
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun t => u 1 t)
      (B' := fun t => ∑ m ∈ range K, ‖u (m + 1) 0‖ * (t ^ m / m !) + C * (t ^ K / K !))
      (fun t ht => (hu 0 (by omega) t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hu 0 (by omega) t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ?_ ?_
      (fun t ht => h1 t ⟨ht.1, ht.2.le⟩)
    · simp [Finset.sum_range_succ']
    · intro x
      refine HasDerivAt.add ?_ ((hpow K x).const_mul C)
      have e : (fun t : ℝ => ∑ m ∈ range (K + 1), ‖u m 0‖ * (t ^ m / (Nat.factorial m : ℝ)))
          = fun t => ∑ m ∈ range K, ‖u (m + 1) 0‖ * (t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) + ‖u 0 0‖ := by
        funext t; rw [Finset.sum_range_succ']; simp
      change HasDerivAt (fun t : ℝ => ∑ m ∈ range (K + 1), ‖u m 0‖ * (t ^ m / (Nat.factorial m : ℝ))) _ x
      rw [e]
      refine HasDerivAt.add_const _ ?_
      exact HasDerivAt.fun_sum fun m _ => (hpow m x).const_mul _

/-- `φ, …, φ, f₁, …, fₙ`. -/
def norm_vec (φ : E) {n : ℕ} (f : Fin n → E) : (m : ℕ) → Fin (n + m) → E
  | 0 => f
  | m + 1 => Fin.cons (α := fun _ : Fin (n + m + 1) => E) φ (norm_vec φ f m)

theorem norm_hasDeriv {F : E → A} {n m : ℕ} (hF : ContDiff ℝ (n + m + 1 : ℕ) F) (φ : E)
    (f : Fin n → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ (n + m) F (s • φ) (norm_vec φ f m))
      (iteratedFDeriv ℝ (n + (m + 1)) F (t • φ) (norm_vec φ f (m + 1))) t := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + m) F) (t • φ) :=
    (hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)) _
  have h2 : HasDerivAt (fun s : ℝ => s • φ) φ t := by
    simpa using (hasDerivAt_id t).smul_const φ
  have h3 := h1.hasFDerivAt.comp_hasDerivAt t h2
  have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + m) => E) A
    (norm_vec φ f m)).hasFDerivAt.comp_hasDerivAt t h3
  have h5 : iteratedFDeriv ℝ (n + (m + 1)) F (t • φ) (norm_vec φ f (m + 1))
      = fderiv ℝ (iteratedFDeriv ℝ (n + m) F) (t • φ) φ (norm_vec φ f m) := by
    change iteratedFDeriv ℝ (n + m + 1) F (t • φ)
      (Fin.cons (α := fun _ : Fin (n + m + 1) => E) φ (norm_vec φ f m)) = _
    rw [iteratedFDeriv_succ_apply_left]
    simp
  rw [h5]
  exact h4

theorem norm_vec_le (p : Seminorm ℝ E) (F : E → A) (φ ψ : E) {x : ℝ} (hx : p φ ≤ x) {n : ℕ}
    (f : Fin n → E) (hf : ∀ i, p (f i) ≤ 1) (m : ℕ) (hn : norm_D p F (n + m) ψ ≠ ⊤) :
    ‖iteratedFDeriv ℝ (n + m) F ψ (norm_vec φ f m)‖ ≤ x ^ m * (norm_D p F (n + m) ψ).toReal := by
  have key : ∀ m, ∃ r : Fin (n + m) → ℝ, (∀ i, p (norm_vec φ f m i) ≤ r i) ∧ ∏ i, r i = x ^ m := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => 1, hf, by simp⟩
    | succ m ih =>
      obtain ⟨r, h1, h2⟩ := ih
      refine ⟨Fin.cons (α := fun _ : Fin (n + m + 1) => ℝ) x r, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa [norm_vec] using hx
        · simpa [norm_vec] using h1 j
      · change ∏ i : Fin (n + m + 1), _ = _
        rw [Fin.prod_univ_succ]; simp [h2, pow_succ, mul_comm]
  obtain ⟨r, h1, h2⟩ := key m
  have := norm_apply_le p F ψ hn _ r h1
  rwa [h2] at this

/-- Taylor's formula in the field, for the coefficients of the norm. -/
theorem norm_A_taylor (p : Seminorm ℝ E) {F : E → A} (n K : ℕ) (hF : ContDiff ℝ (n + K : ℕ) F)
    (φ : E) {M : ℝ≥0∞} (hM : M ≠ ⊤) (h0 : ∀ m < K, norm_A p F (n + m) 0 ≠ ⊤)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, norm_A p F (n + K) (t • φ) ≤ M) :
    norm_A p F n φ ≤ ∑ m ∈ range K, ((n + m).choose n : ℝ≥0∞) * ENNReal.ofReal (p φ) ^ m
        * norm_A p F (n + m) 0
      + ((n + K).choose n : ℝ≥0∞) * ENNReal.ofReal (p φ) ^ K * M := by
  have hx : 0 ≤ p φ := apply_nonneg p φ
  have hD : ∀ j ψ, norm_A p F j ψ ≠ ⊤ → norm_D p F j ψ ≠ ⊤ := fun j ψ h => by
    rw [norm_D_eq]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h
  have hDr : ∀ j ψ, (norm_D p F j ψ).toReal = j ! * (norm_A p F j ψ).toReal := fun j ψ => by
    rw [norm_D_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  set x := p φ with hxdef
  have hmain : norm_D p F n φ ≤ ENNReal.ofReal (∑ m ∈ range K,
      (x ^ m * ((n + m)! * (norm_A p F (n + m) 0).toReal)) * (1 / m !)
        + (x ^ K * ((n + K)! * M.toReal)) * (1 / K !)) := by
    refine norm_D_le fun f hf => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := norm_taylor_one (C := x ^ K * ((n + K)! * M.toReal)) K
      (fun m t => iteratedFDeriv ℝ (n + m) F (t • φ) (norm_vec φ f m))
      (fun m hm t _ => norm_hasDeriv (hF.of_le (by exact_mod_cast (by omega : n + m + 1 ≤ n + K)))
        φ f t)
      (fun t ht => ?_) 1 (by simp)
    · simp only [one_pow, one_smul, zero_smul] at this
      refine this.trans (add_le_add_left (Finset.sum_le_sum fun m hm => ?_) _)
      have hm' := h0 m (by simpa using hm)
      have h2 := norm_vec_le p F φ 0 le_rfl f hf m (hD _ _ hm')
      rw [hDr] at h2
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    · have h2 := ne_top_of_le_ne_top hM (h1 t ht)
      refine (norm_vec_le p F φ (t • φ) le_rfl f hf K (hD _ _ h2)).trans ?_
      rw [hDr]
      gcongr
      exact h1 t ht
  rw [norm_A]
  refine (mul_le_mul_right hmain _).trans (le_of_eq ?_)
  have hbin : ∀ m : ℕ, (n ! : ℝ)⁻¹ * ((n + m)! * (1 / m !)) = (n + m).choose n := by
    intro m
    have h := Nat.add_choose_mul_factorial_mul_factorial n m
    have h' : ((n + m).choose m : ℝ) * n ! * m ! = (n + m)! := by exact_mod_cast h
    rw [← h', Nat.choose_symm_add]
    have h3 : (n ! : ℝ) ≠ 0 := by positivity
    have h4 : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
  have hfin : (n ! : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n ! : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hR : (n ! : ℝ)⁻¹ * (∑ m ∈ range K,
      (x ^ m * ((n + m)! * (norm_A p F (n + m) 0).toReal)) * (1 / m !)
        + (x ^ K * ((n + K)! * M.toReal)) * (1 / K !))
      = ∑ m ∈ range K, ((n + m).choose n : ℝ) * x ^ m * (norm_A p F (n + m) 0).toReal
        + ((n + K).choose n : ℝ) * x ^ K * M.toReal := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hbin m]; ring
    · rw [← hbin K]; ring
  rw [hfin, ← ENNReal.ofReal_mul (by positivity), hR, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx, ENNReal.ofReal_toReal (h0 m (by simpa using hm))]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx, ENNReal.ofReal_toReal hM]

theorem norm_binom (X : ℝ≥0∞) (r : ℕ) :
    ∑ n ∈ range (r + 1), (r.choose n : ℝ≥0∞) * X ^ (r - n) = (1 + X) ^ r := by
  rw [add_pow]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The binomial sum in the proofs of Lemmas 2 and 3. -/
theorem norm_double_sum (X : ℝ≥0∞) (a : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑ n ∈ range k, ∑ m ∈ range (k - n), ((n + m).choose n : ℝ≥0∞) * X ^ m * a (n + m)
      = ∑ r ∈ range k, (1 + X) ^ r * a r := by
  rw [← Finset.sum_range_diag_flip k fun n m => ((n + m).choose n : ℝ≥0∞) * X ^ m * a (n + m)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← norm_binom, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : n + (r - n) = r := by have := Finset.mem_range.1 hn; omega
  rw [this]

/-! ### Lemma 2 (a), (b) -/

theorem norm_deriv_zero {F : E → A} {k : ℕ} (hk : ∀ ψ, iteratedFDeriv ℝ k F ψ = 0) :
    ∀ n, k ≤ n → ∀ ψ, iteratedFDeriv ℝ n F ψ = 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hk
  | succ n _ ih =>
    intro ψ
    ext f
    rw [iteratedFDeriv_succ_apply_left, show iteratedFDeriv ℝ n F = fun _ => 0 from funext ih]
    simp

/-- **Lemma 2 (a).** Polynomials of degree at most `k` in the field. -/
theorem norm_T_poly (p : Seminorm ℝ E) {F : E → A} {k : ℕ} (hF : ContDiff ℝ (k + 1 : ℕ) F)
    (hk : ∀ ψ, iteratedFDeriv ℝ (k + 1) F ψ = 0) (φ : E) :
    norm_T p F φ ≤ norm_T p F 0 * (1 + ENNReal.ofReal (p φ)) ^ k := by
  set X := ENNReal.ofReal (p φ)
  by_cases ht : norm_T p F 0 = ⊤
  · rw [ht, ENNReal.top_mul (pow_ne_zero _ (by simp))]; exact le_top
  have h0 : ∀ n, norm_A p F n 0 ≠ ⊤ := fun n => ne_top_of_le_ne_top ht (norm_A_le_T p F n 0)
  have hz : ∀ n, k + 1 ≤ n → ∀ ψ, norm_A p F n ψ = 0 := fun n hn ψ => by
    have : norm_D p F n ψ ≤ 0 := norm_D_le fun f _ => by simp [norm_deriv_zero hk n hn ψ]
    rw [norm_A, le_antisymm this zero_le, mul_zero]
  have h1 : norm_T p F φ = ∑ n ∈ range (k + 1), norm_A p F n φ :=
    tsum_eq_sum fun n hn => hz n (by simpa using hn) φ
  have h2 : ∀ n ∈ range (k + 1), norm_A p F n φ ≤ ∑ m ∈ range (k + 1 - n),
      ((n + m).choose n : ℝ≥0∞) * X ^ m * norm_A p F (n + m) 0 := by
    intro n hn
    have hn' : n + (k + 1 - n) = k + 1 := by have := Finset.mem_range.1 hn; omega
    have := norm_A_taylor p n (k + 1 - n) (by rwa [hn']) φ (M := 0) (by simp) (fun m _ => h0 _)
      (fun t _ => by rw [hn', hz _ le_rfl])
    simpa using this
  rw [h1]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [norm_double_sum X (fun r => norm_A p F r 0), norm_T, mul_comm]
  refine le_trans ?_ (mul_le_mul_right (sum_le_tsum (range (k + 1))) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have : r ≤ k := by simpa [Nat.lt_succ_iff] using hr
  gcongr
  simp

theorem norm_D_scale {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (h : p ≤ θ • p') (F : E → A)
    (n : ℕ) (φ : E) : norm_D p' F n φ ≤ (θ : ℝ≥0∞) ^ n * norm_D p F n φ := by
  rw [← norm_D_smul p F n φ θ hθ]
  refine norm_D_anti (fun f => ?_) F n φ
  have h1 := h f
  have hθ' : (0 : ℝ) < θ := by positivity
  rw [smul_apply, NNReal.smul_def, smul_eq_mul] at h1 ⊢
  rw [NNReal.coe_inv, inv_mul_le_iff₀ hθ']
  exact h1

theorem norm_A_scale {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (h : p ≤ θ • p') (F : E → A)
    (n : ℕ) (φ : E) : norm_A p' F n φ ≤ (θ : ℝ≥0∞) ^ n * norm_A p F n φ := by
  rw [norm_A, norm_A]
  exact (mul_le_mul_right (norm_D_scale hθ h F n φ) _).trans (le_of_eq (by ring))

/-- **Lemma 2 (b).** `p` is the norm at scale `h`, `p'` the one at scale `h₊`, `θ = h₊/h ≤ 1`.
The second assertion of the lemma is the hypothesis `p ≤ θ p'` itself. -/
theorem norm_T_mono {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ ≤ 1)
    (h : p ≤ θ • p') (F : E → A) (φ : E) : norm_T p' F φ ≤ norm_T p F φ := by
  refine tsum_le_tsum fun n => (norm_A_scale hθ h F n φ).trans ?_
  refine mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by exact_mod_cast hθ1))

/-- The tail of the norm at the smaller scale. -/
theorem norm_tail_scale {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ ≤ 1)
    (h : p ≤ θ • p') (F : E → A) (φ : E) (k : ℕ) :
    ∑' n, norm_A p' F (n + k) φ ≤ (θ : ℝ≥0∞) ^ k * norm_T p F φ := by
  have hθ1' : (θ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hθ1
  calc ∑' n, norm_A p' F (n + k) φ ≤ ∑' n, (θ : ℝ≥0∞) ^ k * norm_A p F (n + k) φ := by
        refine tsum_le_tsum fun n => (norm_A_scale hθ h F (n + k) φ).trans ?_
        refine mul_le_mul_left ?_ _
        exact pow_le_pow_of_le_one zero_le hθ1' (Nat.le_add_left k n)
    _ = (θ : ℝ≥0∞) ^ k * ∑' n, norm_A p F (n + k) φ := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        exact tsum_comp_le_tsum_of_injective (add_left_injective k) (fun n => norm_A p F n φ)

/-! ### Lemma 3 -/

/-- **Lemma 3 (interpolation).** `p` is the norm at `h`, `p'` the one at `h'`, `θ = h'/h`. -/
theorem norm_interp {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ ≤ 1)
    (h : p ≤ θ • p') {F : E → A} {k : ℕ} (hF : ContDiff ℝ k F) (φ : E) :
    norm_T p' F φ ≤ (1 + ENNReal.ofReal (p' φ)) ^ k *
      (norm_T p' F 0 + (θ : ℝ≥0∞) ^ k * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ)) := by
  set X := ENNReal.ofReal (p' φ)
  set S := ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) with hS
  have hX : (1 + X) ^ k ≠ 0 := pow_ne_zero _ (by simp)
  have hθk : (θ : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hθ)
  by_cases ht : norm_T p' F 0 = ⊤
  · rw [ht, top_add, ENNReal.mul_top hX]; exact le_top
  by_cases hSt : S = ⊤
  · rw [hSt, ENNReal.mul_top hθk, add_top, ENNReal.mul_top hX]; exact le_top
  have h0 : ∀ n, norm_A p' F n 0 ≠ ⊤ := fun n => ne_top_of_le_ne_top ht (norm_A_le_T p' F n 0)
  have hSle : ∀ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) ≤ S := fun t ht =>
    le_iSup₂_of_le t ht le_rfl
  have hM : (θ : ℝ≥0∞) ^ k * S ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hSt
  have h2 : ∀ n ∈ range k, norm_A p' F n φ ≤ ∑ m ∈ range (k - n),
      ((n + m).choose n : ℝ≥0∞) * X ^ m * norm_A p' F (n + m) 0
        + (k.choose n : ℝ≥0∞) * X ^ (k - n) * ((θ : ℝ≥0∞) ^ k * S) := by
    intro n hn
    have hn' : n + (k - n) = k := by have := Finset.mem_range.1 hn; omega
    have := norm_A_taylor p' n (k - n) (by rwa [hn']) φ hM (fun m _ => h0 _)
      (fun t ht => by
        rw [hn']
        refine (norm_A_scale hθ h F k _).trans ?_
        gcongr
        exact (norm_A_le_T p F k _).trans (hSle t ht))
    rwa [hn'] at this
  have hsplit : norm_T p' F φ = ∑ n ∈ range k, norm_A p' F n φ + ∑' n, norm_A p' F (n + k) φ :=
    (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n => norm_A p' F n φ)).symm
  have htail : ∑' n, norm_A p' F (n + k) φ ≤ (θ : ℝ≥0∞) ^ k * S := by
    refine (norm_tail_scale hθ hθ1 h F φ k).trans ?_
    gcongr
    simpa using hSle 1 (by simp)
  have hb : ∑ n ∈ range k, (k.choose n : ℝ≥0∞) * X ^ (k - n) + 1 = (1 + X) ^ k := by
    rw [← norm_binom, Finset.sum_range_succ]; simp
  rw [hsplit]
  calc _ ≤ (∑ r ∈ range k, (1 + X) ^ r * norm_A p' F r 0
        + (∑ n ∈ range k, (k.choose n : ℝ≥0∞) * X ^ (k - n)) * ((θ : ℝ≥0∞) ^ k * S))
        + (θ : ℝ≥0∞) ^ k * S := by
        refine add_le_add ((Finset.sum_le_sum h2).trans (le_of_eq ?_)) htail
        rw [Finset.sum_add_distrib, norm_double_sum X (fun r => norm_A p' F r 0), Finset.sum_mul]
    _ = ∑ r ∈ range k, (1 + X) ^ r * norm_A p' F r 0 + (1 + X) ^ k * ((θ : ℝ≥0∞) ^ k * S) := by
        rw [← hb]; ring
    _ ≤ (1 + X) ^ k * norm_T p' F 0 + (1 + X) ^ k * ((θ : ℝ≥0∞) ^ k * S) := by
        gcongr
        refine le_trans ?_ (mul_le_mul_right (sum_le_tsum (range k)) _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have : r ≤ k := (Finset.mem_range.1 hr).le
        gcongr
        simp
    _ = _ := by ring

/-! ### Lemma 4 -/

/-- A differential inequality for partial sums of power series. -/
theorem norm_exp_majorant (a g : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n : ℕ, ((n : ℕ) + 1 : ℝ) * a (n + 1) ≤ ∑ i ∈ range (n + 1), a i * (((n - i : ℕ) : ℝ) + 1) * g (n - i + 1))
    (N : ℕ) : ∑ n ∈ range (N + 1), a n ≤ a 0 * Real.exp (∑ n ∈ range N, g (n + 1)) := by
  set P : ℝ → ℝ := fun t => ∑ n ∈ range (N + 1), a n * t ^ n with hP
  set γ : ℝ → ℝ := fun t => ∑ l ∈ range N, g (l + 1) * t ^ (l + 1) with hγ
  have dP : ∀ t, HasDerivAt P (∑ n ∈ range N, (n + 1) * a (n + 1) * t ^ n) t := by
    intro t
    have h1 : P = fun t => ∑ n ∈ range N, a (n + 1) * t ^ (n + 1) + a 0 := by
      funext t; simp [hP, Finset.sum_range_succ']
    rw [h1]
    refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_)
    convert (hasDerivAt_pow (n + 1) t).const_mul (a (n + 1)) using 1
    push_cast; ring
  have dγ : ∀ t, HasDerivAt γ (∑ l ∈ range N, (l + 1) * g (l + 1) * t ^ l) t := by
    intro t
    refine HasDerivAt.fun_sum fun n _ => ?_
    convert (hasDerivAt_pow (n + 1) t).const_mul (g (n + 1)) using 1
    push_cast; ring
  have hle : ∀ t, 0 ≤ t → ∑ n ∈ range N, (n + 1) * a (n + 1) * t ^ n
      ≤ P t * ∑ l ∈ range N, (l + 1) * g (l + 1) * t ^ l := by
    intro t ht
    calc ∑ n ∈ range N, (n + 1) * a (n + 1) * t ^ n
        ≤ ∑ n ∈ range N, ∑ i ∈ range (n + 1),
            (a i * t ^ i) * (((n - i : ℕ) + 1) * g (n - i + 1) * t ^ (n - i)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans (le_of_eq ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have : t ^ n = t ^ i * t ^ (n - i) := by
            rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
          rw [this]; ring
      _ = ∑ i ∈ range N, ∑ l ∈ range (N - i),
            (a i * t ^ i) * (((l : ℕ) + 1) * g (l + 1) * t ^ l) :=
          Finset.sum_range_diag_flip N fun i l =>
            (a i * t ^ i) * (((l : ℕ) + 1) * g (l + 1) * t ^ l)
      _ ≤ ∑ i ∈ range (N + 1), ∑ l ∈ range N,
            (a i * t ^ i) * (((l : ℕ) + 1) * g (l + 1) * t ^ l) := by
          refine (Finset.sum_le_sum fun i _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N)) ?_)
          · refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.sub_le N i)) fun l _ _ => ?_
            have := ha i; have := hg (l + 1); positivity
          · intro i _ _
            refine Finset.sum_nonneg fun l _ => ?_
            have := ha i; have := hg (l + 1); positivity
      _ = _ := by rw [Finset.sum_mul_sum]
  have dH : ∀ t, HasDerivAt (fun t => P t * Real.exp (-γ t))
      ((∑ n ∈ range N, (n + 1) * a (n + 1) * t ^ n) * Real.exp (-γ t)
        + P t * (Real.exp (-γ t) * -(∑ l ∈ range N, (l + 1) * g (l + 1) * t ^ l))) t :=
    fun t => (dP t).mul ((dγ t).neg.exp)
  have hanti : AntitoneOn (fun t => P t * Real.exp (-γ t)) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (dH t).continuousAt.continuousWithinAt)
      (fun t _ => (dH t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(dH t).deriv]
    have := mul_le_mul_of_nonneg_right (hle t ht.1.le) (Real.exp_pos (-γ t)).le
    linarith
  have h01 := hanti (by simp) (by simp) zero_le_one
  have hP1 : P 1 = ∑ n ∈ range (N + 1), a n := by simp [hP]
  have hP0 : P 0 = a 0 := by simp [hP, Finset.sum_range_succ']
  have hγ0 : γ 0 = 0 := by simp [hγ]
  have hγ1 : γ 1 = ∑ n ∈ range N, g (n + 1) := by simp [hγ]
  simp only [hP0, hγ0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h01
  rw [← hP1, ← hγ1]
  exact (mul_inv_le_iff₀ (Real.exp_pos _)).1 h01

/-- The recursion for the derivatives of an exponential. -/
theorem norm_D_exp_succ (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) (n : ℕ) (φ : E) :
    norm_D p (fun y => Complex.exp (G y)) (n + 1) φ ≤ ∑ i ∈ range (n + 1),
      (n.choose i : ℝ≥0∞) * norm_D p (fun y => Complex.exp (G y)) i φ
        * norm_D p G (n - i + 1) φ := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  have hE : ContDiff ℝ ∞ fun y => Complex.exp (G y) := hG.cexp
  refine norm_D_le_of_pull (hE.of_le (hi _)) fun f hf => ?_
  set g : PiLp 1 (fun _ : Fin (n + 1) => ℝ) → ℂ := fun x => G (φ + norm_L f x) with hg
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hes : ContDiff ℝ ∞ fun x => Complex.exp (g x) := hgs.cexp
  have hfd : fderiv ℝ (fun x => Complex.exp (g x)) = fun x => Complex.exp (g x) • fderiv ℝ g x := by
    funext x
    exact ((hgs.differentiable (by simp)) x).hasFDerivAt.cexp.fderiv
  have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := n) (hes.of_le (hi n))
    (hgs.fderiv_right (m := n) (by exact_mod_cast le_top)) 0 (n := n) le_rfl
  rw [← ofReal_norm, ← norm_iteratedFDeriv_fderiv]
  change ENNReal.ofReal ‖iteratedFDeriv ℝ n (fderiv ℝ fun x => Complex.exp (g x)) 0‖ ≤ _
  rw [hfd]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_iteratedFDeriv_fderiv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm]
  gcongr
  · exact norm_pull_le p (fun y => Complex.exp (G y)) (hE.of_le (hi _)) φ f hf
  · exact norm_pull_le p G (hG.of_le (hi _)) φ f hf

theorem norm_A_exp_succ (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) (n : ℕ) (φ : E) :
    (n + 1 : ℝ≥0∞) * norm_A p (fun y => Complex.exp (G y)) (n + 1) φ ≤ ∑ i ∈ range (n + 1),
      norm_A p (fun y => Complex.exp (G y)) i φ * (((n - i : ℕ) : ℝ≥0∞) + 1) * norm_A p G (n - i + 1) φ := by
  have h := norm_D_exp_succ p hG n φ
  have hne := norm_fact_ne n
  have hnt : (n ! : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [norm_D_eq] at h
  have h2 := mul_le_mul_right h (n ! : ℝ≥0∞)⁻¹
  have h3 : (n ! : ℝ≥0∞)⁻¹ * ((n + 1)! * norm_A p (fun y => Complex.exp (G y)) (n + 1) φ)
      = (n + 1 : ℝ≥0∞) * norm_A p (fun y => Complex.exp (G y)) (n + 1) φ := by
    rw [Nat.factorial_succ]; push_cast
    calc _ = ((n ! : ℝ≥0∞)⁻¹ * n !) *
          ((n + 1 : ℝ≥0∞) * norm_A p (fun y => Complex.exp (G y)) (n + 1) φ) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hne hnt, one_mul]
  rw [h3] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have hc : (n.choose i : ℝ≥0∞) * i ! * (n - i)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [norm_D_eq p _ i, norm_D_eq p _ (n - i + 1), Nat.factorial_succ]
  push_cast
  calc _ = (n ! : ℝ≥0∞)⁻¹ * ((n.choose i : ℝ≥0∞) * i ! * (n - i)!)
        * (norm_A p (fun y => Complex.exp (G y)) i φ * ((n - i : ℕ) + 1)
          * norm_A p G (n - i + 1) φ) := by push_cast; ring
    _ = _ := by rw [hc, ENNReal.inv_mul_cancel hne hnt, one_mul]; push_cast; ring

/-- `‖e^G‖ ≤ |e^(G(φ))| exp(‖G‖ - |G(φ)|)`. -/
theorem norm_T_exp (p : Seminorm ℝ E) {G : E → ℂ} (hG : ContDiff ℝ ∞ G) (φ : E)
    (hT : norm_T p G φ ≠ ⊤) :
    norm_T p (fun y => Complex.exp (G y)) φ
      ≤ ENNReal.ofReal (Real.exp ((G φ).re + (norm_T p G φ).toReal - ‖G φ‖)) := by
  set a := fun n => norm_A p (fun y => Complex.exp (G y)) n φ with ha
  set g := fun n => norm_A p G n φ with hg
  have hgt : ∀ n, g n ≠ ⊤ := fun n => ne_top_of_le_ne_top hT (norm_A_le_T p G n φ)
  have hat : ∀ n, a n ≠ ⊤ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [ha, norm_A_zero]
      | succ n =>
        have h1 := norm_A_exp_succ p hG n φ
        have h2 : (n + 1 : ℝ≥0∞) * a (n + 1) ≠ ⊤ := by
          refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i hi => ?_) h1
          refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ih i (Finset.mem_range.1 hi)) ?_)
            (hgt _)
          exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
        exact fun h3 => h2 (by rw [h3]; exact ENNReal.mul_top (by simp))
  have hrec : ∀ n : ℕ, (n + 1 : ℝ) * (a (n + 1)).toReal
      ≤ ∑ i ∈ range (n + 1), (a i).toReal * ((n - i : ℕ) + 1) * (g (n - i + 1)).toReal := by
    intro n
    have hfin : ∀ i ∈ range (n + 1), a i * ((n - i : ℕ) + 1) * g (n - i + 1) ≠ ⊤ := fun i _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hat i)
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)) (hgt _)
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) (norm_A_exp_succ p hG n φ)
    rw [ENNReal.toReal_sum hfin] at h1
    have e : ∀ m : ℕ, ((m : ℝ≥0∞) + 1).toReal = m + 1 := fun m => by
      rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]; simp
    simpa only [ENNReal.toReal_mul, e] using h1
  have hsum : ∀ N, ∑ n ∈ range N, g (n + 1) ≤ ∑' n, g (n + 1) := fun N => sum_le_tsum _
  have hTe : norm_T p G φ = ‖G φ‖ₑ + ∑' n, g (n + 1) := norm_T_eq_add p G φ
  have htt : ∑' n, g (n + 1) ≠ ⊤ := fun h => hT (by rw [hTe, h, add_top])
  have hTr : (norm_T p G φ).toReal = ‖G φ‖ + (∑' n, g (n + 1)).toReal := by
    rw [hTe, ENNReal.toReal_add (by simp) htt, toReal_eNorm]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hmaj := norm_exp_majorant (fun n => (a n).toReal) (fun n => (g n).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hrec N
  have ha0 : (a 0).toReal = Real.exp (G φ).re := by
    simp [ha, norm_A_zero, Complex.norm_exp]
  have hgs : ∑ n ∈ range N, (g (n + 1)).toReal ≤ (∑' n, g (n + 1)).toReal := by
    rw [← ENNReal.toReal_sum fun i _ => hgt _]
    exact ENNReal.toReal_mono htt (hsum N)
  calc ∑ n ∈ range N, a n ≤ ∑ n ∈ range (N + 1), a n :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
    _ = ENNReal.ofReal (∑ n ∈ range (N + 1), (a n).toReal) := by
        rw [← ENNReal.toReal_sum fun i _ => hat i,
          ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun i _ => hat i)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (hmaj.trans ?_)
        rw [ha0, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [hTr]; linarith

theorem norm_T_neg (p : Seminorm ℝ E) (F : E → A) (φ : E) :
    norm_T p (fun y => -F y) φ = norm_T p F φ := by
  refine tsum_congr fun n => ?_
  simp only [norm_A, norm_D]
  congr 1
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  rw [show (fun y => -F y) = -F from rfl, iteratedFDeriv_neg]
  simp

/-- **Lemma 4 (T5).** `‖e^(-F)‖_(T(φ)) ≤ exp(-2 Re F(φ) + ‖F‖_(T(φ)))`. -/
theorem norm_T_exp_neg (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (φ : E)
    (hT : norm_T p F φ ≠ ⊤) :
    norm_T p (fun y => Complex.exp (-F y)) φ
      ≤ ENNReal.ofReal (Real.exp (-2 * (F φ).re + (norm_T p F φ).toReal)) := by
  have h := norm_T_exp p (G := fun y => -F y) hF.neg φ (by rwa [norm_T_neg])
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [norm_T_neg, norm_neg, Complex.neg_re]
  have := Complex.re_le_norm (F φ)
  linarith

end Rg
