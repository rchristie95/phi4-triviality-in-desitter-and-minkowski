module

public import DSTriviality.FlatTest
public import DSTriviality.IsingVar

/-!
# The scaling limits of the critical Ising model on `ℤ⁴` are Gaussian

This is the theorem of Aizenman and Duminil-Copin (Theorem 1.2) for the nearest-neighbour Ising model at the critical coupling, *conditionally* on the
cited facts (C1) to (C6) on the critical two-point function (`Facts`).  As in the original, `T_{f,L} = Σ_L^{-1/2} ∑_x f(x/L) σ_x` with
`Σ_L = ⟨(∑_{x ∈ Λ_L} σ_x)²⟩`, for continuous `f` of compact support.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Om Om_pos)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ}

/-- The variance of the sum of the spins in the box `Λ_L`. -/
noncomputable def isSig (μ : ProbabilityMeasure Conf) (L : ℕ) : ℝ := ∫ σ, (∑ x ∈ zb L, (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf)

/-- The random variables `T_{f,L}`. -/
noncomputable def isT (μ : ProbabilityMeasure Conf) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (σ : Conf) : ℝ :=
  1 / √(isSig μ L) * ∑' x : Z4, f (pt L x) * (σ x : ℝ)

/-- The constant in (R). -/
noncomputable def cR (c₄ : ℝ) : ℝ≥0 := (500000000000000 * c₄).toNNReal

lemma isG_flat (J : ℝ≥0) (a : ℝ) : isG J 0 a = isG J 0 1 := isG_zero a

/-- A state of the flat model does not depend on the spacing. -/
lemma is_state {J : ℝ≥0} (a : ℝ) {μ : ProbabilityMeasure Conf} (h : IsState J 0 1 μ) : IsState J 0 a μ := by
  have e : bond J 0 a = bond J 0 1 := by ext x y; exact bond_zero a x y
  have : ∀ V, Current.law J 0 a V = Current.law J 0 1 V := fun V => by
    apply Subtype.ext
    change lawM J 0 a V = lawM J 0 1 V
    unfold lawM Current.pt wt
    simp only [e]
  unfold IsState at h ⊢
  simpa only [this] using h

/-- At `t = 0` the hypotheses of the theorem on the sphere are the cited facts alone. -/
lemma Facts.ising {J : ℝ≥0} {a : ℝ} (h : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J (isG0 J)) (c0 : 0 < c₂) (h4 : 0 < c₄) (ha : 0 < a) (h1 : a ≤ 1) :
    IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ (cR c₄) a J 0 where
  pos := ha
  t0 := le_rfl
  t2 := by norm_num
  C1 := h.C1
  C1' := h.C1'
  C2 := h.C2
  C3 := h.C3
  C4 := h.C4
  crit := h.crit
  R x := by
    rw [isG_flat, ← flat_fun]
    exact resp_flat ha h1 (h.pos c0) h4.le h.C3 h.C4 x

section seq
variable {J : ℕ → ℝ≥0} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure Conf}

lemma inv_lim (hL : Tendsto L atTop atTop) : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)
  simpa only [one_div, Function.comp_def] using this

/-- **`W/S² → 0`** for the flat critical models. -/
theorem flat_triv (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (isG0 (J n))) : Triv (fun n => 1 / (L n : ℝ)) (fun _ => 0) J := by
  refine ising_triv (P := P) (c₀ := c₀) (c₅ := c₅) (Sig := cR c₄) C0 c0 h4 h6 (inv_lim hL) ?_ fun ℓ δ hδ => Eventually.of_forall fun n x y _ => ?_
  · filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have l : (1 : ℝ) ≤ L n := by exact_mod_cast hn
    exact (h n).ising c0 h4 (by positivity) (div_le_one_of_le₀ l (by positivity))
  · have p := (h n).pos c0 (x - y)
    have e : (isG (J n) 0 (1 / (L n : ℝ)) x y).toReal = isG0 (J n) (x - y) := by
      rw [isG_flat, ← flat_is, flat, ENNReal.toReal_ofReal p.le]
    rw [e, div_self p.ne', sub_self, abs_zero]; exact hδ.le

/-- `Phi(f(x/L)/Ω³) = a³ √J ∑_x f(x/L) σ_x`. -/
lemma phi_lift (J : ℝ≥0) (r a : ℝ) (L : ℕ) (e : a = 1 / L) (f : (Fin 4 → ℝ) → ℝ) (σ : Conf) :
    Current.Phi J a (fun x => r * lift L f x) σ = a ^ 3 * √J * r * ∑' x : Z4, f (pt L x) * (σ x : ℝ) := by
  unfold Current.Phi fld
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have := (Om_pos (1 / (L : ℝ)) x).ne'
  subst e
  unfold ww lift
  field_simp

lemma phi_box (J : ℝ≥0) (a : ℝ) (L : ℕ) (e : a = 1 / L) (σ : Conf) : Current.Phi J a (box L) σ = a ^ 3 * √J * ∑ x ∈ zb L, (σ x : ℝ) := by
  unfold Current.Phi fld
  rw [tsum_eq_sum (s := zb L) fun x hx => by unfold ww box; rw [ite_eq_right hx, mul_zero, zero_mul], mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have := (Om_pos (1 / (L : ℝ)) x).ne'
  subst e
  unfold ww box
  rw [ite_eq_left hx]
  field_simp

/-- **`Σ_L` is at least of the order of `S`.** -/
theorem sig_ge (c0 : 0 < c₂) (h4 : 0 < c₄) : ∃ c : ℝ, 0 < c ∧ ∀ {J : ℝ≥0} {L : ℕ} {μ : ProbabilityMeasure Conf},
    Facts C₁ c₂ c₄ P c₀ c₅ c₆ J (isG0 J) → 8 ≤ L → IsState J 0 1 μ → c * Sr J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * isSig μ L := by
  obtain ⟨c, hc, H⟩ := var_low (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) (Sig := cR c₄) c0 h4 (δ := 1 / 8) (ρ := 1) (K := 0) (by norm_num) one_pos le_rfl le_rfl
  refine ⟨c, hc, fun {J L μ} h hL hμ => ?_⟩
  have l : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have a8 : 1 / (L : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) l
  have := H (z := 0) (h := box L) (H := 20) (h.ising c0 h4 (by positivity : 0 < 1 / (L : ℝ)) (by linarith)) a8 (is_state _ hμ) (box_nonneg L) (box_le (by omega)) (by simp)
    fun x hx => box_ge (by omega) x hx
  refine this.trans_eq ?_
  simp only [phi_box J _ L rfl, mul_pow]
  rw [integral_const_mul]; rfl

variable {k : ℕ}

/-- The normalisations of the original paper and of the sphere paper differ by a bounded factor. -/
lemma to_vec (hL : Tendsto L atTop atTop) (hJ : ∀ n, 0 < J n) {c : ℝ} (hc0 : 0 < c)
    (low : ∀ n, 8 ≤ L n → c * Sr (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * isSig (μ n) (L n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ∃ (H : ℝ) (g : Fin k → ℕ → Z4 → ℝ), (∀ i n x, |g i n x| ≤ H) ∧
      ∀ᶠ n in atTop, ∀ σ, (fun i => isT (μ n) (L n) (f i) σ) = vec (fun n => 1 / (L n : ℝ)) (fun _ => 0) J g n σ := by
  choose B hB0 hB using fun i => lift_le (hc i) (hs i)
  set r : ℕ → ℝ := fun n => √(Sr (J n) 0 (1 / (L n : ℝ))) / ((1 / (L n : ℝ)) ^ 3 * √(J n) * √(isSig (μ n) (L n))) with hr
  set r' : ℕ → ℝ := fun n => if 8 ≤ L n then r n else 0 with hr'
  have r0 : ∀ n, 0 ≤ r n := fun n => by simp only [hr]; positivity
  have key : ∀ n, 8 ≤ L n → 0 < 1 / (L n : ℝ) ∧ 0 < Sr (J n) 0 (1 / (L n : ℝ)) ∧ 0 < isSig (μ n) (L n) := fun n hn => by
    have l : (8 : ℝ) ≤ L n := by exact_mod_cast hn
    have a0 : 0 < 1 / (L n : ℝ) := by positivity
    have S0 := S_pos (t := 0) a0 (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl (hJ n)
    exact ⟨a0, S0, pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (low n hn)) (sq_nonneg _)⟩
  have rb : ∀ n, |r' n| ≤ 1 / √c := fun n => by
    simp only [hr']
    split_ifs with hn
    · obtain ⟨a0, S0, V0⟩ := key n hn
      have J0 : (0 : ℝ) < J n := hJ n
      rw [abs_of_nonneg (r0 n)]
      simp only [hr]
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hc0), one_mul, ← Real.sqrt_mul S0.le]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt V0.le, mul_comm]
      exact low n hn
    · rw [abs_zero]; positivity
  refine ⟨1 / √c * ∑ i, B i, fun i n x => r' n * lift (L n) (f i) x, fun i n x => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (rb n) ((hB i _ x).trans (single_le_sum (f := B) (fun j _ => hB0 j) (mem_univ i))) (abs_nonneg _) (by positivity)
  · filter_upwards [hL.eventually_ge_atTop 8] with n hn σ
    obtain ⟨a0, S0, V0⟩ := key n hn
    have J0 : (0 : ℝ) < J n := hJ n
    ext i
    unfold vec isT
    rw [phi_lift (J n) (r' n) _ (L n) rfl]
    simp only [hr', ite_eq_left hn, hr]
    have q1 := (Real.sqrt_pos.2 S0).ne'
    have q2 := (Real.sqrt_pos.2 V0).ne'
    have q3 := (Real.sqrt_pos.2 J0).ne'
    have q4 := a0.ne'
    set s1 := √(Sr (J n) 0 (1 / (L n : ℝ)))
    set s2 := √(isSig (μ n) (L n))
    set b := 1 / (L n : ℝ)
    field_simp

/-- `gauss_of`, with a lower bound for the variance. -/
theorem gauss_of' (hL : Tendsto L atTop atTop) (T : Triv (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Sr (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * isSig (μ n) (L n)) (hμ : ∀ n, IsState (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (∀ b : ℝ, (∀ᶠ m in atTop, b ≤ ∫ σ, (∑ i, c i * isT (μ (ns m)) (L (ns m)) (f i) σ) ^ 2 ∂(μ (ns m) : Measure Conf)) → b ≤ v) ∧
      (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨H, g, gb, ge⟩ := to_vec hL hJ b0 low hc hs
  obtain ⟨v, h1, h2⟩ := ising_vec' T (Eventually.of_forall fun n => is_state _ (hμ n)) gb hn (fun F => (lim F).congr' (by
    filter_upwards [hn.eventually ge] with m hm
    simp only [hm])) c
  refine ⟨v, fun b hb => h1 b ?_, h2⟩
  filter_upwards [hn.eventually ge, hb] with m hm h
  refine h.trans_eq (integral_congr_ae (ae_of_all _ fun σ => ?_))
  have : ∀ i, isT (μ (ns m)) (L (ns m)) (f i) σ = _ := congrFun (hm σ)
  simp only [this]

/-- The scaling limits are Gaussian if `W/S² → 0` and `Σ_L` is of the order of `S`. -/
theorem gauss_of (hL : Tendsto L atTop atTop) (T : Triv (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Sr (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * isSig (μ n) (L n)) (hμ : ∀ n, IsState (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨v, -, h⟩ := gauss_of' hL T hJ b0 low hμ hc hs hn lim c
  exact ⟨v, h⟩

/-- The scaling limits exist along subsequences if `W/S² → 0` and `Σ_L` is of the order of `S`. -/
theorem limits_of (hL : Tendsto L atTop atTop) (T : Triv (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Sr (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * isSig (μ n) (L n)) (hμ : ∀ n, IsState (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Conf)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨H, g, gb, ge⟩ := to_vec hL hJ b0 low hc hs
  obtain ⟨φ, hφ, ρ, lim⟩ := ising_tight T (Eventually.of_forall fun n => is_state _ (hμ n)) gb hn
  refine ⟨φ, hφ, ρ, fun F => (lim F).congr' ?_⟩
  filter_upwards [(hn.comp hφ.tendsto_atTop).eventually ge] with m hm
  simp only [Function.comp_apply] at hm
  simp only [hm]

/-- **Aizenman and Duminil-Copin, Theorem 1.2, for the critical Ising model on `ℤ⁴`, conditionally on `Facts`.**  Let `L_n → ∞`, let `μ_n` be the state of the
flat Ising model with coupling `J_n`, and let the cited facts hold with common constants.  If for test functions `f_1, …, f_k` the vectors `(T_{f_i, L_n})_i`
converge in law along a subsequence, then the limit is a centred Gaussian vector. -/
theorem ising_gaussian (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (isG0 (J n))) (hμ : ∀ n, IsState (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨b, b0, low⟩ := sig_ge (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) c0 h4
  exact gauss_of hL (flat_triv C0 c0 h4 h6 hL h) (fun n => (h n).J_pos) b0 (fun n hn => low (h n) hn (hμ n)) hμ hc hs hn lim c

/-- **Limits exist**: along every subsequence the vectors `(T_{f_i, L_n})_i` have a further subsequence that converges in law. -/
theorem ising_limits (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (isG0 (J n))) (hμ : ∀ n, IsState (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Conf)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨b, b0, low⟩ := sig_ge (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) c0 h4
  exact limits_of hL (flat_triv C0 c0 h4 h6 hL h) (fun n => (h n).J_pos) b0 (fun n hn => low (h n) hn (hμ n)) hμ hc hs hn

end seq

end DSTriviality.Flat
