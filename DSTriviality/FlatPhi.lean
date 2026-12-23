module

public import DSTriviality.FlatIsing
public import DSTriviality.PhiVar

/-!
# The scaling limits of the critical `φ⁴` models on `ℤ⁴` are Gaussian

This is the theorem of Aizenman and Duminil-Copin (Theorem 1.2) for the lattice `φ⁴` models with single-site density `exp(-l φ⁴ - ½ μ φ²)` at the critical
coupling, *conditionally* on the cited facts (C1) to (C6) on the critical two-point function (`Facts`).  The parameters `l`, `μ`, `J` may vary along
the sequence.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Phi4 GS
open Spin (Om Om_pos)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ}

/-- The variance of the sum of the field in the box `Λ_L`. -/
noncomputable def phSig (μ : ProbabilityMeasure Cfg) (L : ℕ) : ℝ := ∫ σ, (∑ x ∈ zb L, σ x) ^ 2 ∂(μ : Measure Cfg)

/-- The random variables `T_{f,L}`. -/
noncomputable def phT (μ : ProbabilityMeasure Cfg) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (σ : Cfg) : ℝ :=
  1 / √(phSig μ L) * ∑' x : Z4, f (pt L x) * σ x

/-- A state of the flat model does not depend on the spacing. -/
lemma ph_state {l mu : ℝ} {J : ℝ≥0} (a : ℝ) {μ : ProbabilityMeasure Cfg} (h : Phi4.IsState l mu J 0 1 μ) : Phi4.IsState l mu J 0 a μ := by
  have e : cp J 0 a = cp J 0 1 := by ext x y; exact Phi4.bond_zero a x y
  obtain ⟨hl, m, hm, k⟩ := h
  refine ⟨hl, m, hm, ?_⟩
  have : ∀ V, Phi4.law mu J 0 a hl V = Phi4.law mu J 0 1 hl V := fun V => by
    apply Subtype.ext
    change Phi4.lawM l mu J 0 a V = Phi4.lawM l mu J 0 1 V
    unfold Phi4.lawM Phi4.gib Phi4.Zf
    simp only [e]
  simpa only [this] using k

/-- At `t = 0` the hypotheses of the theorem on the sphere are the cited facts alone. -/
lemma Facts.phi {l mu : ℝ} {J : ℝ≥0} {a : ℝ} (h : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J (phG0 l mu J)) (hl : 0 < l) (c0 : 0 < c₂) (h4 : 0 < c₄) (ha : 0 < a) (h1 : a ≤ 1) :
    PhiInp C₁ c₂ c₄ P c₀ c₅ c₆ (cR c₄) l mu a J 0 where
  lpos := hl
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
    rw [phG_zero, ← Phi4.flat_fun hl]
    exact resp_flat ha h1 (h.pos c0) h4.le h.C3 h.C4 x

section seq
variable {l mu : ℕ → ℝ} {J : ℕ → ℝ≥0} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure Cfg}

/-- **`W/S² → 0`** for the flat critical models. -/
theorem phi_flat_triv (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < l n) (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (phG0 (l n) (mu n) (J n))) : Phi4.Triv l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J := by
  refine phi_triv (P := P) (c₀ := c₀) (c₅ := c₅) (Sig := cR c₄) C0 c0 h4 h6 (inv_lim hL) ?_ fun ℓ δ hδ => Eventually.of_forall fun n x y _ => ?_
  · filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have l : (1 : ℝ) ≤ L n := by exact_mod_cast hn
    exact (h n).phi (hl n) c0 h4 (by positivity) (div_le_one_of_le₀ l (by positivity))
  · have p := (h n).pos c0 (x - y)
    have e : (phG (l n) (mu n) (J n) 0 (1 / (L n : ℝ)) x y).toReal = phG0 (l n) (mu n) (J n) (x - y) := by
      rw [phG_zero, ← Phi4.flat_is (hl n), flat, ENNReal.toReal_ofReal p.le]
    rw [e, div_self p.ne', sub_self, abs_zero]; exact hδ.le

/-- `Phi(f(x/L)/Ω³) = a³ √J ∑_x f(x/L) σ_x`. -/
lemma phi_lift' (J : ℝ≥0) (r a : ℝ) (L : ℕ) (e : a = 1 / L) (f : (Fin 4 → ℝ) → ℝ) {σ : Cfg} (g : Good a σ) :
    Phi4.Phi J a (fun x => r * lift L f x) σ = a ^ 3 * √J * r * ∑' x : Z4, f (pt L x) * σ x := by
  unfold Phi4.Phi
  rw [ite_eq_left g]
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have := (Om_pos (1 / (L : ℝ)) x).ne'
  subst e
  unfold ww lift
  field_simp

lemma phi_box' (J : ℝ≥0) (a : ℝ) (L : ℕ) (e : a = 1 / L) {σ : Cfg} (g : Good a σ) : Phi4.Phi J a (box L) σ = a ^ 3 * √J * ∑ x ∈ zb L, σ x := by
  unfold Phi4.Phi
  rw [ite_eq_left g]
  rw [tsum_eq_sum (s := zb L) fun x hx => by unfold ww box; rw [ite_eq_right hx, mul_zero, zero_mul], mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have := (Om_pos (1 / (L : ℝ)) x).ne'
  subst e
  unfold ww box
  rw [ite_eq_left hx]
  field_simp

/-- **`Σ_L` is at least of the order of `S`.** -/
theorem phi_sig_ge (c0 : 0 < c₂) (h4 : 0 < c₄) : ∃ c : ℝ, 0 < c ∧ ∀ {l mu : ℝ} {J : ℝ≥0} {L : ℕ} {μ : ProbabilityMeasure Cfg},
    0 < l → Facts C₁ c₂ c₄ P c₀ c₅ c₆ J (phG0 l mu J) → 8 ≤ L → Phi4.IsState l mu J 0 1 μ → c * Phi4.Sr l mu J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * phSig μ L := by
  obtain ⟨c, hc, H⟩ := Phi4.var_low (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) (Sig := cR c₄) c0 h4 (δ := 1 / 8) (ρ := 1) (K := 0) (by norm_num) one_pos le_rfl le_rfl
  refine ⟨c, hc, fun {l mu J L μ} hl h hL hμ => ?_⟩
  have l : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have a8 : 1 / (L : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) l
  have := H (z := 0) (h := box L) (H := 20) ((h.phi hl c0 h4 (by positivity : 0 < 1 / (L : ℝ)) (by linarith))).toPhiInp0 a8 (ph_state _ hμ) (box_nonneg L) (box_le (by omega)) (by simp)
    fun x hx => box_ge (by omega) x hx
  refine this.trans_eq ?_
  have l1 : 1 / (L : ℝ) ≤ 1 := by linarith
  have ae : ∀ᵐ σ ∂(μ : Measure Cfg), Phi4.Phi J (1 / (L : ℝ)) (box L) σ ^ 2 = ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * (∑ x ∈ zb L, σ x) ^ 2 := by
    filter_upwards [good_ae (by positivity) l1 le_rfl (ph_state _ hμ)] with σ g
    rw [phi_box' J _ L rfl g, mul_pow]
  rw [integral_congr_ae ae, integral_const_mul]; rfl

variable {k : ℕ}

/-- The normalisations of the original paper and of the sphere paper differ by a bounded factor. -/
lemma phi_to_vec (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < l n) (hJ : ∀ n, 0 < J n) {c : ℝ} (hc0 : 0 < c)
    (low : ∀ n, 8 ≤ L n → c * Phi4.Sr (l n) (mu n) (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * phSig (μ n) (L n))
    (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ∃ (H : ℝ) (g : Fin k → ℕ → Z4 → ℝ), (∀ i n x, |g i n x| ≤ H) ∧
      ∀ᶠ n in atTop, ∀ᵐ σ ∂(μ n : Measure Cfg), (fun i => phT (μ n) (L n) (f i) σ) = Phi4.vec l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J g n σ := by
  choose B hB0 hB using fun i => lift_le (hc i) (hs i)
  set r : ℕ → ℝ := fun n => √(Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ))) / ((1 / (L n : ℝ)) ^ 3 * √(J n) * √(phSig (μ n) (L n))) with hr
  set r' : ℕ → ℝ := fun n => if 8 ≤ L n then r n else 0 with hr'
  have r0 : ∀ n, 0 ≤ r n := fun n => by simp only [hr]; positivity
  have key : ∀ n, 8 ≤ L n → 0 < 1 / (L n : ℝ) ∧ 0 < Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ)) ∧ 0 < phSig (μ n) (L n) := fun n hn => by
    have l : (8 : ℝ) ≤ L n := by exact_mod_cast hn
    have a0 : 0 < 1 / (L n : ℝ) := by positivity
    have S0 := Phi4.S_pos (mu := mu n) (t := 0) (hl n) a0 (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl (hJ n)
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
  · filter_upwards [hL.eventually_ge_atTop 8] with n hn
    obtain ⟨a0, S0, V0⟩ := key n hn
    have a1 : 1 / (L n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ L n)) (by positivity)
    filter_upwards [good_ae a0 a1 le_rfl (ph_state _ (hμ n))] with σ gd
    have J0 : (0 : ℝ) < J n := hJ n
    ext i
    unfold Phi4.vec phT
    rw [phi_lift' (J n) (r' n) _ (L n) rfl _ gd]
    simp only [hr', ite_eq_left hn, hr]
    have q1 := (Real.sqrt_pos.2 S0).ne'
    have q2 := (Real.sqrt_pos.2 V0).ne'
    have q3 := (Real.sqrt_pos.2 J0).ne'
    have q4 := a0.ne'
    set s1 := √(Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ)))
    set s2 := √(phSig (μ n) (L n))
    set b := 1 / (L n : ℝ)
    field_simp

/-- `phi_gauss_of`, with a lower bound for the variance. -/
theorem phi_gauss_of' (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < l n) (T : Phi4.Triv l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Phi4.Sr (l n) (mu n) (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * phSig (μ n) (L n)) (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (∀ b : ℝ, (∀ᶠ m in atTop, b ≤ ∫ σ, (∑ i, c i * phT (μ (ns m)) (L (ns m)) (f i) σ) ^ 2 ∂(μ (ns m) : Measure Cfg)) → b ≤ v) ∧
      (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨H, g, gb, ge⟩ := phi_to_vec hL hl hJ b0 low hμ hc hs
  obtain ⟨v, h1, h2⟩ := phi_vec' T (Eventually.of_forall fun n => ph_state _ (hμ n)) gb hn (fun F => (lim F).congr' (by
    filter_upwards [hn.eventually ge] with m hm
    exact integral_congr_ae (hm.mono fun σ e => by exact congrArg F e))) c
  refine ⟨v, fun b hb => h1 b ?_, h2⟩
  filter_upwards [hn.eventually ge, hb] with m hm h
  refine h.trans_eq (integral_congr_ae (hm.mono fun σ e => ?_))
  have : ∀ i, phT (μ (ns m)) (L (ns m)) (f i) σ = _ := congrFun e
  simp only [this]

/-- The scaling limits are Gaussian if `W/S² → 0` and `Σ_L` is of the order of `S`. -/
theorem phi_gauss_of (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < l n) (T : Phi4.Triv l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Phi4.Sr (l n) (mu n) (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * phSig (μ n) (L n)) (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨v, -, h⟩ := phi_gauss_of' hL hl T hJ b0 low hμ hc hs hn lim c
  exact ⟨v, h⟩

/-- The scaling limits exist along subsequences if `W/S² → 0` and `Σ_L` is of the order of `S`. -/
theorem phi_limits_of (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < l n) (T : Phi4.Triv l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J) (hJ : ∀ n, 0 < J n) {b : ℝ} (b0 : 0 < b)
    (low : ∀ n, 8 ≤ L n → b * Phi4.Sr (l n) (mu n) (J n) 0 (1 / L n) ≤ ((1 / (L n : ℝ)) ^ 3 * √(J n)) ^ 2 * phSig (μ n) (L n)) (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Cfg)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨H, g, gb, ge⟩ := phi_to_vec hL hl hJ b0 low hμ hc hs
  obtain ⟨φ, hφ, ρ, lim⟩ := phi_tight T (Eventually.of_forall fun n => ph_state _ (hμ n)) gb hn
  refine ⟨φ, hφ, ρ, fun F => (lim F).congr' ?_⟩
  filter_upwards [(hn.comp hφ.tendsto_atTop).eventually ge] with m hm
  exact integral_congr_ae (hm.mono fun σ e => by exact congrArg F e.symm)

/-- **Aizenman and Duminil-Copin, Theorem 1.2, for the critical `φ⁴` models on `ℤ⁴`, conditionally on `Facts`.**  Let `L_n → ∞`, let `μ_n` be the state of the
flat `φ⁴` model with parameters `l_n`, `μ_n` and coupling `J_n`, and let the cited facts hold with common constants.  If for test functions `f_1, …, f_k` the vectors `(T_{f_i, L_n})_i`
converge in law along a subsequence, then the limit is a centred Gaussian vector. -/
theorem phi_gaussian (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < l n) (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (phG0 (l n) (mu n) (J n))) (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨b, b0, low⟩ := phi_sig_ge (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) c0 h4
  exact phi_gauss_of hL hl (phi_flat_triv C0 c0 h4 h6 hL hl h) (fun n => (h n).J_pos) b0 (fun n hn => low (hl n) (h n) hn (hμ n)) hμ hc hs hn lim c

/-- **Limits exist**: along every subsequence the vectors `(T_{f_i, L_n})_i` have a further subsequence that converges in law. -/
theorem phi_limits (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < l n) (h : ∀ n, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (J n) (phG0 (l n) (mu n) (J n))) (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Cfg)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨b, b0, low⟩ := phi_sig_ge (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) c0 h4
  exact phi_limits_of hL hl (phi_flat_triv C0 c0 h4 h6 hL hl h) (fun n => (h n).J_pos) b0 (fun n hn => low (hl n) (h n) hn (hμ n)) hμ hc hs hn

end seq

end DSTriviality.Flat
