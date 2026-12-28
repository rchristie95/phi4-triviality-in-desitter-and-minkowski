import FixedCoupling.RgFlow4

/-!
# The recursion of Lemma `Vdecides`, the backward sums, the derivative of the mass

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`: the proof of Lemma `lem:Vdecides`; the sums for `z̄_j`, `μ̄_j`
in the proof of Lemma `lem:crcont` and their bounds `|z̄_j|, |μ̄_j| ≤ C_* χ_j ḡ_j` (Proposition 1.2 of arXiv 1211.2477);
and Proposition `prop:flow`, "The product" (the induction for the derivatives with respect to the initial mass).

Proved, under `flow_A1`, `flow_Rec` of `RgFlow3`:
* `flow_ball`: `k_{j+1} ≤ R χ_{j+1} g_{j+1}³ + κ k_j`, `k_0 = 0`, `R < a (1 - 2κ)` and `g_0` small give `k_j ≤ a χ_j g_j³`
  ("`K_j` and `K̄_j` stay in the ball");
* `flow_Delta`: `Δ_{j+1} ≤ κ Δ_j + M g_j⁴ |log g_j|`, `Δ_0 = 0` give `Δ_j ≤ 2M/(1-κ) g_j⁴ |log g_j|`;
* `flow_Vdecides`: the two together for maps `ψ_j` between normed spaces: the bound on `V_j` implies the one on `K_j` in (fbd);
* `flow_back_z`, `flow_back_mu`, `flow_back_factor`: the backward sums solve the recursions, are `O(χ_j g_j)`, and are the only
  solutions that tend to zero (bounded, for `μ`);
* `flow_tri_solution`: existence, uniqueness and the bound `C_* χ_j ḡ_j` for the triangular flow, `C_*` explicit;
* `flow_mass_deriv`: if the derivatives satisfy the inequalities that the third-order flow and the bounds of `K` give, then those
  of `ǧ, ž, K` are `O(g_l²)` times that of `μ̌`, and `μ̌'_i / (Λ^i μ̌'_0)` is comparable to `(g_i/g_0)^γ`.

Differences from the text.
In `flow_Vdecides` the norms are `d_j^(-3/2) ‖·‖`, as for `Δ_j` in the text; its hypotheses are the conclusions of
Proposition `prop:contin` (a), and its conclusion is the bound on `K_j` in (fbd); the last sentence of the text's proof
("uniqueness in the theorem finishes the proof") uses Theorem 1.4 of arXiv 1211.2477, which is not formalised.
In `flow_mass_deriv` the derivatives are numbers `x_l, k_l, y_l` with inequalities as hypotheses; the derivation of these from the map
is not formalised, and the term `n_l N` that the text mentions there is left out. The expansion factor is `Λ ≥ 18` (in the text `Λ = L² ≥ 81²`).
-/

open Finset Filter Topology

namespace Rg

section
variable {β g : ℕ → ℝ} {B c : ℝ} {N : ℕ} {J : ℕ∞}

theorem flow_cube (hr : flow_Rec β g B) (j : ℕ) : (1 - 3 * B * g 0) * g j ^ 3 ≤ g (j + 1) ^ 3 := by
  have h0 := flow_g_pos hr j
  have h1 := flow_bg hr j
  have h2 := mul_le_mul_of_nonneg_left (flow_g_pos_le hr j).2 hr.B0.le
  have h3 := flow_g_ratio hr j
  set t := B * g j
  have t0 : 0 ≤ t := h1.1.trans h1.2.1
  have h4 : ((1 - t) * g j) ^ 3 ≤ g (j + 1) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) h0.le) h3 3
  have h5 : 1 - 3 * B * g 0 ≤ (1 - t) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 3 - t)]
  calc _ ≤ (1 - t) ^ 3 * g j ^ 3 := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = ((1 - t) * g j) ^ 3 := by ring
    _ ≤ _ := h4

/-- `K_j` stays in the ball. The smallness condition holds for small `g_0` as soon as `R < a (1 - 2κ)`. -/
theorem flow_ball (hr : flow_Rec β g B) {R a κ : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hs : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g 0)) (hs' : 3 * B * g 0 < 1) {k : ℕ → ℝ} (h0 : k 0 ≤ 0)
    (hk : ∀ j, k j ≤ a * (flow_chi J j * g j ^ 3) →
      k (j + 1) ≤ R * (flow_chi J (j + 1) * g (j + 1) ^ 3) + κ * k j) (j : ℕ) :
    k j ≤ a * (flow_chi J j * g j ^ 3) := by
  have pos : ∀ j, 0 < flow_chi J j * g j ^ 3 := fun j =>
    mul_pos (flow_chi_pos J j) (pow_pos (flow_g_pos hr j) 3)
  induction j with
  | zero => exact h0.trans (mul_nonneg ha (pos 0).le)
  | succ j ih =>
    refine (hk j ih).trans ?_
    have c1 := flow_chi_succ J j
    have c2 := flow_cube hr j
    have p1 := flow_chi_pos J j
    have p2 := flow_chi_pos J (j + 1)
    have p3 := pow_pos (flow_g_pos hr j) 3
    have s0 : 0 < 1 - 3 * B * g 0 := by linarith
    have a1 := mul_le_mul_of_nonneg_left ih hκ
    set X := flow_chi J (j + 1) * g (j + 1) ^ 3
    have a2 : (1 - 3 * B * g 0) * (flow_chi J j * g j ^ 3) ≤ 2 * X := by
      calc _ = flow_chi J j * ((1 - 3 * B * g 0) * g j ^ 3) := by ring
        _ ≤ (2 * flow_chi J (j + 1)) * g (j + 1) ^ 3 := mul_le_mul c1 c2 (by positivity) (by positivity)
        _ = _ := by simp only [X]; ring
    have a3 : κ * (a * (flow_chi J j * g j ^ 3)) ≤ (a - R) * X := by
      refine le_of_mul_le_mul_left ?_ s0
      calc _ = κ * a * ((1 - 3 * B * g 0) * (flow_chi J j * g j ^ 3)) := by ring
        _ ≤ κ * a * (2 * X) := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = 2 * κ * a * X := by ring
        _ ≤ (a - R) * (1 - 3 * B * g 0) * X := mul_le_mul_of_nonneg_right hs (pos (j + 1)).le
        _ = _ := by ring
    linarith

/-- **The recursion of Lemma `Vdecides`.** -/
theorem flow_Delta (hr : flow_Rec β g B) {κ M : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hM : 0 ≤ M)
    (hs : 8 * (B * g 0) ≤ 1 - κ) {Δ : ℕ → ℝ} (h0 : Δ 0 ≤ 0)
    (hΔ : ∀ j, Δ (j + 1) ≤ κ * Δ j + M * (g j ^ 4 * |Real.log (g j)|)) (j : ℕ) :
    Δ j ≤ 2 * M / (1 - κ) * (g j ^ 4 * |Real.log (g j)|) := by
  have k0 : 0 < 1 - κ := by linarith
  set C := 2 * M / (1 - κ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hCM : C * (1 - κ) = 2 * M := by rw [hC]; field_simp
  induction j with
  | zero => exact h0.trans (by positivity)
  | succ j ih =>
    have p0 := flow_g_pos hr j
    have p1 := flow_g_pos hr (j + 1)
    have h1 := flow_bg hr j
    have h2 := mul_le_mul_of_nonneg_left (flow_g_pos_le hr j).2 hr.B0.le
    have h3 := flow_g_ratio hr j
    have t0 : 0 ≤ B * g j := h1.1.trans h1.2.1
    have q1 : (1 - 4 * (B * g j)) * g j ^ 4 ≤ g (j + 1) ^ 4 := by
      have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - B * g j) p0.le) h3 4
      have h5 : 1 - 4 * (B * g j) ≤ (1 - B * g j) ^ 4 := by
        have := one_add_mul_le_pow (a := -(B * g j)) (by linarith) 4
        have e : 1 + -(B * g j) = 1 - B * g j := by ring
        rw [e] at this; push_cast at this; linarith
      calc _ ≤ (1 - B * g j) ^ 4 * g j ^ 4 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = ((1 - B * g j) * g j) ^ 4 := by ring
        _ ≤ _ := h4
    have q2 : |Real.log (g j)| ≤ |Real.log (g (j + 1))| := by
      rw [abs_of_nonpos (Real.log_nonpos p0.le (flow_g_le_one hr j)),
        abs_of_nonpos (Real.log_nonpos p1.le (flow_g_le_one hr _))]
      linarith [Real.log_le_log p1 (flow_g_anti hr (Nat.le_succ j))]
    have q3 : (1 + κ) / 2 * (g j ^ 4 * |Real.log (g j)|) ≤ g (j + 1) ^ 4 * |Real.log (g (j + 1))| := by
      rw [← mul_assoc]
      refine mul_le_mul (le_trans ?_ q1) q2 (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    set Y := g j ^ 4 * |Real.log (g j)|
    calc Δ (j + 1) ≤ κ * (C * Y) + M * Y :=
          (hΔ j).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hκ) _)
      _ = C * ((1 + κ) / 2 * Y) := by linear_combination (-(1 / 2) * Y) * hCM
      _ ≤ _ := mul_le_mul_of_nonneg_left q3 hC0

/-- **The bounds on `V_j` decide.** `ψ_j` maps `(K, V)` to the next `K`; the norms are those with the factor `d_j^(-3/2)`.
`(K_j, V_j)` and `(K̄_j, V̄_j)` are sequences with the same start `0`, `V_j, V̄_j` in the domain, at distance at most
`H g_j² |log g_j|`. Then `‖K_j‖, ‖K̄_j‖ ≤ a g_j³` and `‖K_j - K̄_j‖ ≤ ρ g_j³` for any given `ρ > 0`, for small `g_0`. -/
theorem flow_Vdecides {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] {W : Type*} [NormedAddCommGroup W]
    (hr : flow_Rec β g B) (ψ : ∀ j, E j → W → E (j + 1)) (D : ℕ → Set W) {R a κ M H ρ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (ha : 0 ≤ a) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (h0 : ∀ j, ∀ V ∈ D j, ‖ψ j 0 V‖ ≤ R * g (j + 1) ^ 3)
    (hL : ∀ j, ∀ V ∈ D j, ∀ V' ∈ D j, ∀ K K', ‖K‖ ≤ a * g j ^ 3 → ‖K'‖ ≤ a * g j ^ 3 →
      ‖ψ j K V - ψ j K' V'‖ ≤ κ * ‖K - K'‖ + M * g j ^ 2 * ‖V - V'‖)
    (s1 : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g 0)) (s2 : 3 * B * g 0 < 1) (s3 : 8 * (B * g 0) ≤ 1 - κ)
    (s4 : g 0 ≤ Real.exp (-2)) (s5 : 2 * (M * H) / (1 - κ) * (g 0 * |Real.log (g 0)|) ≤ ρ)
    {K K' : ∀ j, E j} {V V' : ℕ → W} (hK0 : K 0 = 0) (hK0' : K' 0 = 0)
    (hK : ∀ j, K (j + 1) = ψ j (K j) (V j)) (hK' : ∀ j, K' (j + 1) = ψ j (K' j) (V' j))
    (hV : ∀ j, V j ∈ D j) (hV' : ∀ j, V' j ∈ D j)
    (hVV : ∀ j, ‖V j - V' j‖ ≤ H * (g j ^ 2 * |Real.log (g j)|)) (j : ℕ) :
    ‖K j‖ ≤ a * g j ^ 3 ∧ ‖K' j‖ ≤ a * g j ^ 3 ∧ ‖K j - K' j‖ ≤ ρ * g j ^ 3 := by
  have ball : ∀ {K : ∀ j, E j} {V : ℕ → W}, K 0 = 0 → (∀ j, K (j + 1) = ψ j (K j) (V j)) →
      (∀ j, V j ∈ D j) → ∀ j, ‖K j‖ ≤ a * g j ^ 3 := by
    intro K V e0 e hV j
    have := flow_ball (J := ⊤) hr hκ ha s1 s2 (k := fun j => ‖K j‖) (by simp [e0]) (fun j hj => by
      simp only [flow_chi_top, one_mul] at hj ⊢
      have z : ‖(0 : E j)‖ ≤ a * g j ^ 3 := by
        rw [norm_zero]; have := flow_g_pos hr j; positivity
      have h1 := hL j _ (hV j) _ (hV j) (K j) 0 hj z
      rw [sub_self, norm_zero, mul_zero, add_zero, sub_zero, ← e] at h1
      have h2 := norm_sub_norm_le (K (j + 1)) (ψ j 0 (V j))
      linarith [h0 j _ (hV j)]) j
    simpa [flow_chi_top] using this
  have b1 := ball hK0 hK hV
  have b2 := ball hK0' hK' hV'
  refine ⟨b1 j, b2 j, ?_⟩
  have := flow_Delta hr hκ hκ1 (mul_nonneg hM hH) s3 (Δ := fun j => ‖K j - K' j‖) (by simp [hK0, hK0'])
    (fun j => by
      rw [hK, hK']
      refine (hL j _ (hV j) _ (hV' j) _ _ (b1 j) (b2 j)).trans ?_
      have g0 := flow_g_pos hr j
      have := mul_le_mul_of_nonneg_left (hVV j) (by positivity : 0 ≤ M * g j ^ 2)
      refine add_le_add_right (this.trans (le_of_eq (by ring))) _) j
  refine this.trans ?_
  have g0 := flow_g_pos hr
  have m : g j * |Real.log (g j)| ≤ g 0 * |Real.log (g 0)| := by
    have e : ∀ l, g l * |Real.log (g l)| = √(g l) * (√(g l) * |Real.log (g l)|) := fun l => by
      rw [← mul_assoc, Real.mul_self_sqrt (g0 l).le]
    have w := flow_sqrt_log_mono 1 (g0 j) (flow_g_pos_le hr j).2 (by simpa using s4)
    rw [pow_one, pow_one] at w
    rw [e, e]
    exact mul_le_mul (Real.sqrt_le_sqrt (flow_g_pos_le hr j).2) w (by positivity) (by positivity)
  have k0 : 0 < 1 - κ := by linarith
  have C0 : 0 ≤ 2 * (M * H) / (1 - κ) := by positivity
  calc _ = 2 * (M * H) / (1 - κ) * (g j * |Real.log (g j)|) * g j ^ 3 := by ring
    _ ≤ ρ * g j ^ 3 := by
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left m C0).trans s5) ?_
      exact pow_nonneg (g0 j).le 3

/-! ### Backward sums -/

/-- **`z̄_j = ∑_{l ≥ j} θ_l g_l²`.** -/
theorem flow_back_z (h : flow_A1 β J B c N) (hr : flow_Rec β g B) {θ : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hθ : ∀ l, |θ l| ≤ T * flow_chi J l) :
    let z : ℕ → ℝ := fun j => ∑' l, θ (l + j) * g (l + j) ^ 2
    (∀ j, z (j + 1) = z j - θ j * g j ^ 2) ∧ (∀ j, |z j| ≤ T * flow_cs c N * (flow_chi J j * g j)) ∧
    Tendsto z atTop (𝓝 0) ∧
    ∀ z' : ℕ → ℝ, (∀ j, z' (j + 1) = z' j - θ j * g j ^ 2) → Tendsto z' atTop (𝓝 0) → z' = z := by
  intro z
  obtain ⟨sm, bd⟩ := flow_tail h hr (a := fun l => θ l * g l ^ 2) hT (fun l => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (g l)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hθ l) (sq_nonneg _))
  have st : ∀ j, z (j + 1) = z j - θ j * g j ^ 2 := by
    intro j
    have := ((summable_nat_add_iff (f := fun l => θ l * g l ^ 2) j).2 sm).tsum_eq_zero_add
    simp only [zero_add] at this
    simp only [z]
    rw [this, add_sub_cancel_left]
    exact tsum_congr fun l => by rw [show l + (j + 1) = l + 1 + j by ring]
  have lim : Tendsto z atTop (𝓝 0) := tendsto_sum_nat_add fun l => θ l * g l ^ 2
  refine ⟨st, bd, lim, fun z' h1 h2 => ?_⟩
  have cst : ∀ j n, z' (j + n) - z (j + n) = z' j - z j := by
    intro j n
    induction n with
    | zero => rfl
    | succ n ih => rw [← add_assoc, h1, st, ← ih]; ring
  funext j
  have l1 : Tendsto (fun n => z' (j + n) - z (j + n)) atTop (𝓝 0) := by
    have := (h2.sub lim).comp (tendsto_add_atTop_nat j)
    rw [sub_zero] at this
    exact this.congr fun n => by simp [add_comm]
  simp only [cst] at l1
  linarith [tendsto_nhds_unique l1 tendsto_const_nhds]

/-- **The equation `μ_{l+1} = λ_l μ_l + s_l` solved backwards**, `λ_l ≥ q > 1`:
`μ̄_j = -∑_{l≥j} (∏_{i=j}^{l} λ_i)⁻¹ s_l` (with `l = j + n`). -/
theorem flow_back_mu (hr : flow_Rec β g B) {lm s : ℕ → ℝ} {q S : ℝ} (hq : 1 < q) (hS : 0 ≤ S)
    (hl : ∀ l, q ≤ lm l) (hs : ∀ l, |s l| ≤ S * (flow_chi J l * g l)) :
    let μ : ℕ → ℝ := fun j => -∑' n, (∏ i ∈ range (n + 1), lm (j + i))⁻¹ * s (j + n)
    (∀ j, μ (j + 1) = lm j * μ j + s j) ∧ (∀ j, |μ j| ≤ S / (q - 1) * (flow_chi J j * g j)) ∧
    ∀ μ' : ℕ → ℝ, (∀ j, μ' (j + 1) = lm j * μ' j + s j) → (∃ A, ∀ j, |μ' j| ≤ A) → μ' = μ := by
  intro μ
  have q0 : 0 < q := by linarith
  have P : ∀ j n, q ^ n ≤ ∏ i ∈ range n, lm (j + i) := by
    intro j n
    have := Finset.prod_le_prod₀ (s := range n) (f := fun _ => q) (g := fun i => lm (j + i)) (fun _ _ => q0.le)
      (fun i _ => hl (j + i))
    simpa using this
  have Ppos : ∀ j n, 0 < ∏ i ∈ range n, lm (j + i) := fun j n => (pow_pos q0 n).trans_le (P j n)
  have gp := flow_g_pos hr
  have term : ∀ j n, |(∏ i ∈ range (n + 1), lm (j + i))⁻¹ * s (j + n)| ≤
      S * (flow_chi J j * g j) * q⁻¹ * q⁻¹ ^ n := by
    intro j n
    rw [abs_mul, abs_of_pos (inv_pos.2 (Ppos j _))]
    have a1 : (∏ i ∈ range (n + 1), lm (j + i))⁻¹ ≤ q⁻¹ ^ (n + 1) := by
      rw [inv_pow]; exact inv_anti₀ (pow_pos q0 _) (P j _)
    have a2 : |s (j + n)| ≤ S * (flow_chi J j * g j) := (hs _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (flow_chi_anti J (by omega)) (flow_g_anti hr (by omega)) (gp _).le (flow_chi_pos _ _).le) hS)
    refine (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]; ring
  have qi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have geo := summable_geometric_of_lt_one (inv_nonneg.2 q0.le) qi
  have sm : ∀ j, Summable fun n => (∏ i ∈ range (n + 1), lm (j + i))⁻¹ * s (j + n) := fun j =>
    Summable.of_norm_bounded (geo.mul_left _) (term j)
  have st : ∀ j, μ (j + 1) = lm j * μ j + s j := by
    intro j
    have l0 : lm j ≠ 0 := (q0.trans_le (hl j)).ne'
    have e := (sm j).tsum_eq_zero_add
    have e2 : ∀ n, (∏ i ∈ range (n + 1 + 1), lm (j + i))⁻¹ * s (j + (n + 1)) =
        (lm j)⁻¹ * ((∏ i ∈ range (n + 1), lm (j + 1 + i))⁻¹ * s (j + 1 + n)) := by
      intro n
      rw [prod_range_succ', mul_inv, add_zero, show j + (n + 1) = j + 1 + n by ring]
      rw [prod_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]]
      ring
    simp only [e2, tsum_mul_left] at e
    simp only [μ]
    rw [e]
    simp only [zero_add, prod_range_one, add_zero]
    field_simp
    ring
  have bd : ∀ j, |μ j| ≤ S / (q - 1) * (flow_chi J j * g j) := by
    intro j
    simp only [μ, abs_neg]
    refine (norm_tsum_le_tsum_norm (sm j).norm).trans
      (((sm j).norm.tsum_le_tsum (term j) (geo.mul_left _)).trans (le_of_eq ?_))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.2 q0.le) qi]
    have : q - 1 ≠ 0 := by linarith
    have h1 : 1 - q⁻¹ ≠ 0 := by linarith
    field_simp
  refine ⟨st, bd, fun μ' h1 ⟨A, hA⟩ => ?_⟩
  funext j
  by_contra hne
  have d0 : 0 < |μ' j - μ j| := abs_pos.2 (sub_ne_zero.2 hne)
  have gr : ∀ n, q ^ n * |μ' j - μ j| ≤ |μ' (j + n) - μ (j + n)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, h1, st, show ∀ x y z w : ℝ, x * y + z - (x * w + z) = x * (y - w) by intros; ring,
        abs_mul, abs_of_pos (q0.trans_le (hl _)), pow_succ']
      calc _ = q * (q ^ n * |μ' j - μ j|) := by ring
        _ ≤ _ := mul_le_mul (hl _) ih (by positivity) (q0.trans_le (hl _)).le
  have ub : ∀ n, |μ' (j + n) - μ (j + n)| ≤ A + S / (q - 1) := by
    intro n
    refine (abs_sub _ _).trans (add_le_add (hA _) ((bd _).trans ?_))
    have : 0 ≤ S / (q - 1) := div_nonneg hS (by linarith)
    exact mul_le_of_le_one_right this
      ((mul_le_of_le_one_left (gp _).le (flow_chi_le_one J _)).trans (flow_g_le_one hr _))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((A + S / (q - 1)) / |μ' j - μ j|) hq
  rw [div_lt_iff₀ d0] at hn
  linarith [gr n, ub n]

/-- The factors in `μ̄_j` are at most `L^(-2(l-j+1)) (1 + C g_0)^(l-j+1)`, `C = 2 γ B`, `l = j + n`. -/
theorem flow_back_factor (hr : flow_Rec β g B) {Λ γ : ℝ} (hΛ : 0 < Λ) (hγ : 0 ≤ γ)
    (hs : γ * (B * g 0) ≤ 1 / 2) (j n : ℕ) :
    (∏ i ∈ range (n + 1), Λ * (1 - γ * (β (j + i) * g (j + i))))⁻¹ ≤
      Λ⁻¹ ^ (n + 1) * (1 + 2 * γ * B * g 0) ^ (n + 1) := by
  rw [← mul_pow, ← prod_inv_distrib, ← card_range (n + 1), ← prod_const]
  simp only [card_range]
  have p : ∀ l, 0 < 1 - γ * (β l * g l) := fun l => by linarith [flow_gbg hr hγ hs l]
  refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (mul_pos hΛ (p _)).le) fun i _ => ?_
  rw [mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hΛ.le)
  rw [inv_le_iff_one_le_mul₀ (p _)]
  have h1 := flow_bg hr (j + i)
  have h2 := mul_le_mul_of_nonneg_left (flow_g_pos_le hr (j + i)).2 hr.B0.le
  have h3 := mul_le_mul_of_nonneg_left (h1.2.1.trans h2) hγ
  have h4 := mul_nonneg hγ h1.1
  nlinarith

/-- **The triangular flow** `g ↦ g - β g²`, `z ↦ z - θ g²`, `μ ↦ Λ μ (1 - γ β g) + η g - ξ g² - π g z` has, for given
`g_0`, exactly one solution with `z_∞ = μ_∞ = 0`, and `|z̄_j|, |μ̄_j| ≤ C_* χ_j ḡ_j`. `C_*` depends only on `c, N, T`. -/
theorem flow_tri_solution (h : flow_A1 β J B c N) (hr : flow_Rec β g B) {θ η ξ π : ℕ → ℝ} {T Λ γ : ℝ}
    (hT : 0 ≤ T) (hθ : ∀ l, |θ l| ≤ T * flow_chi J l) (hη : ∀ l, |η l| ≤ T * flow_chi J l)
    (hξ : ∀ l, |ξ l| ≤ T * flow_chi J l) (hπ : ∀ l, |π l| ≤ T * flow_chi J l)
    (hΛ : 4 ≤ Λ) (hγ : 0 ≤ γ) (hs : γ * (B * g 0) ≤ 1 / 2) :
    ∃! p : (ℕ → ℝ) × (ℕ → ℝ),
      ((∀ j, p.1 (j + 1) = p.1 j - θ j * g j ^ 2) ∧
       (∀ j, p.2 (j + 1) = Λ * p.2 j * (1 - γ * β j * g j) + η j * g j - ξ j * g j ^ 2 - π j * g j * p.1 j) ∧
       Tendsto p.1 atTop (𝓝 0) ∧ Tendsto p.2 atTop (𝓝 0)) ∧
      ∀ j, |p.1 j| ≤ T * flow_cs c N * (flow_chi J j * g j) ∧
        |p.2 j| ≤ T * (2 + T * flow_cs c N) * (flow_chi J j * g j) := by
  obtain ⟨z1, z2, z3, z4⟩ := flow_back_z h hr hT hθ
  set z : ℕ → ℝ := fun j => ∑' l, θ (l + j) * g (l + j) ^ 2
  have cs := flow_cs_pos h
  have gp := flow_g_pos hr
  have cg : ∀ j, 0 ≤ flow_chi J j * g j ∧ flow_chi J j * g j ≤ 1 := fun j =>
    ⟨mul_nonneg (flow_chi_pos J j).le (gp j).le,
      (mul_le_of_le_one_left (gp j).le (flow_chi_le_one J j)).trans (flow_g_le_one hr j)⟩
  let s : ℕ → ℝ := fun l => η l * g l - ξ l * g l ^ 2 - π l * g l * z l
  have hsl : ∀ l, |s l| ≤ T * (2 + T * flow_cs c N) * (flow_chi J l * g l) := by
    intro l
    have g1 := flow_g_le_one hr l
    have gl := gp l
    have ch := (flow_chi_pos J l).le
    have b1 : |η l * g l| ≤ T * flow_chi J l * g l := by
      rw [abs_mul, abs_of_pos gl]; exact mul_le_mul_of_nonneg_right (hη l) gl.le
    have b2 : |ξ l * g l ^ 2| ≤ T * flow_chi J l * g l := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (g l))]
      exact mul_le_mul (hξ l) (by nlinarith) (sq_nonneg _) (by positivity)
    have b3 : |π l * g l * z l| ≤ T * flow_chi J l * g l * (T * flow_cs c N) := by
      rw [abs_mul, abs_mul, abs_of_pos gl]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (hπ l) gl.le) ?_ (abs_nonneg _) (by positivity)
      exact (z2 l).trans (mul_le_of_le_one_right (by positivity) (cg l).2)
    calc |s l| ≤ |η l * g l| + |ξ l * g l ^ 2| + |π l * g l * z l| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by nlinarith
  have hl : ∀ l, (2 : ℝ) ≤ Λ * (1 - γ * (β l * g l)) := fun l => by
    have := flow_gbg hr hγ hs l; nlinarith
  obtain ⟨m1, m2, m3⟩ := flow_back_mu (J := J) hr one_lt_two (by positivity) hl hsl
  set μ : ℕ → ℝ := fun j => -∑' n, (∏ i ∈ range (n + 1), Λ * (1 - γ * (β (j + i) * g (j + i))))⁻¹ * s (j + n)
  have m2' : ∀ j, |μ j| ≤ T * (2 + T * flow_cs c N) * (flow_chi J j * g j) := fun j =>
    (m2 j).trans (le_of_eq (by norm_num))
  refine ⟨(z, μ), ⟨⟨z1, fun j => ?_, z3, ?_⟩, fun j => ⟨z2 j, m2' j⟩⟩, ?_⟩
  · have := m1 j
    simp only [s] at this
    dsimp only
    rw [this]; ring
  · refine squeeze_zero_norm m2' ?_
    simpa using (flow_chi_g_tendsto h hr).const_mul (T * (2 + T * flow_cs c N))
  · rintro ⟨z', μ'⟩ ⟨⟨a1, a2, a3, a4⟩, -⟩
    have ez : z' = z := z4 z' a1 a3
    subst ez
    have : μ' = μ := m3 μ' (fun j => by
      have := a2 j
      simp only [s]
      dsimp only at this
      rw [this]; ring) (by
        obtain ⟨A, hA⟩ := a4.norm.bddAbove_range
        exact ⟨A, fun j => hA ⟨j, rfl⟩⟩)
    rw [this]

/-! ### The derivative with respect to the initial mass -/

/-- **The induction in "The product".** `x_l` bounds the derivatives of `ǧ_l, ž_l`, `k_l` that of `K_l`, `y_l` is that of `μ̌_l`.
Up to scale `i` with `χ = 1` before it: `x_l, k_l = O(g_l²) |y_l|`, one step multiplies `y_l` by `Λ (1 - γ β_l g_l + O(g_l² |log g_l|))`,
and `y_i/(Λ^i y_0)` is comparable to `(g_i/g_0)^γ`. -/
theorem flow_mass_deriv (h : flow_A1 β J B c N) (hr : flow_Rec β g B) {γ M κ Λ : ℝ} (hγ : 0 ≤ γ)
    (hM : 0 ≤ M) (hκ1 : κ ≤ 1) (hΛ : 18 ≤ Λ) (he : g 0 ≤ Real.exp (-2))
    (s1 : γ * (B * g 0) ≤ 1 / 2) (s2 : M * g 0 ≤ 1 / 2) (s3 : 2 * M * (2 * M + 1) * g 0 ≤ 1)
    (s4 : M * (2 * M * (2 * M + 1) + 2 * M + 1) * g 0 ≤ 1 / 4)
    {x k y : ℕ → ℝ} (x0 : x 0 = 0) (k0 : k 0 = 0) (y0 : y 0 ≠ 0) (xn : ∀ l, 0 ≤ x l) (kn : ∀ l, 0 ≤ k l)
    (hx : ∀ l, x (l + 1) ≤ (1 + M * g l) * x l + M * k l + M * g l ^ 2 * |y l|)
    (hk : ∀ l, k (l + 1) ≤ κ * k l + M * g l ^ 2 * (x l + |y l|))
    (hy : ∀ l, |y (l + 1) - Λ * (1 - γ * (β l * g l)) * y l| ≤
      M * (x l + k l) + M * (g l ^ 2 * |Real.log (g l)|) * |y l|)
    (i : ℕ) (hi : ∀ l < i, (l : ℕ∞) ≤ J) :
    x i ≤ 2 * M * (2 * M + 1) * g i ^ 2 * |y i| ∧ k i ≤ 2 * M * g i ^ 2 * |y i| ∧
    let D := flow_cp γ B (M * (2 * M * (2 * M + 1) + 2 * M + 1)) c N
    Real.exp (-D) * (g i / g 0) ^ γ ≤ y i / (Λ ^ i * y 0) ∧
      y i / (Λ ^ i * y 0) ≤ Real.exp D * (g i / g 0) ^ γ := by
  have gp := flow_g_pos hr
  set A := 2 * M * (2 * M + 1) with hA
  set P := M * (A + 2 * M + 1) with hP
  have A0 : 0 ≤ A := by positivity
  have P0 : 0 ≤ P := by positivity
  have L0 : 0 < Λ := by linarith
  have lg : ∀ l, 1 ≤ |Real.log (g l)| := fun l => by
    have : Real.log (g l) ≤ -2 := (Real.log_le_iff_le_exp (gp l)).2 ((flow_g_pos_le hr l).2.trans he)
    rw [abs_of_neg (by linarith)]; linarith
  -- one step, given the bounds
  have one : ∀ l, x l ≤ A * g l ^ 2 * |y l| → k l ≤ 2 * M * g l ^ 2 * |y l| →
      |y (l + 1) - Λ * (1 - γ * (β l * g l)) * y l| ≤ P * (g l ^ 2 * |Real.log (g l)|) * |y l| := by
    intro l h1 h2
    refine (hy l).trans ?_
    have Y := abs_nonneg (y l)
    have q : g l ^ 2 * |y l| ≤ g l ^ 2 * |Real.log (g l)| * |y l| :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (lg l)) Y
    have q1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hM
    have q2 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ M * (A + 2 * M))
    calc _ ≤ M * (A * g l ^ 2 * |y l| + 2 * M * g l ^ 2 * |y l|)
          + M * (g l ^ 2 * |Real.log (g l)|) * |y l| := by linarith
      _ = M * (A + 2 * M) * (g l ^ 2 * |y l|) + M * (g l ^ 2 * |Real.log (g l)|) * |y l| := by ring
      _ ≤ M * (A + 2 * M) * (g l ^ 2 * |Real.log (g l)| * |y l|)
          + M * (g l ^ 2 * |Real.log (g l)|) * |y l| := by linarith
      _ = _ := by rw [hP]; ring
  have G : ∀ l, P * (g l ^ 2 * |Real.log (g l)|) ≤ 1 := fun l => by
    have a1 := flow_mul_log_le (gp l) (flow_g_le_one hr l)
    have a2 := (flow_g_pos_le hr l).2
    have a3 := (gp l).le
    have a4 := (gp 0).le
    calc _ = P * (g l * (g l * |Real.log (g l)|)) := by ring
      _ ≤ P * (g 0 * 1) := by gcongr
      _ ≤ _ := by linarith
  have main : ∀ l, y l ≠ 0 ∧ x l ≤ A * g l ^ 2 * |y l| ∧ k l ≤ 2 * M * g l ^ 2 * |y l| := by
    intro l
    induction l with
    | zero =>
      refine ⟨y0, ?_, ?_⟩
      · rw [x0]; positivity
      · rw [k0]; positivity
    | succ l ih =>
      obtain ⟨n, h1, h2⟩ := ih
      have Y : 0 < |y l| := abs_pos.2 n
      have gl := gp l
      have b1 := (one l h1 h2).trans (mul_le_of_le_one_left Y.le (G l))
      have b2 := flow_gbg hr hγ s1 l
      have b3 : 8 * |y l| ≤ |y (l + 1)| := by
        have t := abs_sub_abs_le_abs_sub (Λ * (1 - γ * (β l * g l)) * y l) (y (l + 1))
        rw [abs_sub_comm] at t
        rw [abs_mul, abs_of_pos (mul_pos L0 (by linarith))] at t
        have : 9 ≤ Λ * (1 - γ * (β l * g l)) := by nlinarith
        have := mul_le_mul_of_nonneg_right this Y.le
        linarith
      have b4 : 1 / 4 * g l ^ 2 ≤ g (l + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (flow_g_half hr l) 2
        calc _ = (1 / 2 * g l) ^ 2 := by ring
          _ ≤ _ := this
      have b5 : 2 * (g l ^ 2 * |y l|) ≤ g (l + 1) ^ 2 * |y (l + 1)| := by
        have := mul_le_mul b4 b3 (by positivity) (sq_nonneg _)
        linarith
      set Z := g l ^ 2 * |y l| with hZ
      have Z0 : 0 ≤ Z := by positivity
      have e1 : A * g l ^ 2 * |y l| = A * Z := by rw [hZ]; ring
      have e2 : 2 * M * g l ^ 2 * |y l| = 2 * M * Z := by rw [hZ]; ring
      rw [e1] at h1
      rw [e2] at h2
      have mg : M * g l ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (flow_g_pos_le hr l).2 hM).trans s2
      refine ⟨abs_pos.1 (by linarith), ?_, ?_⟩
      · calc x (l + 1) ≤ (1 + M * g l) * x l + M * k l + M * g l ^ 2 * |y l| := hx l
          _ ≤ (1 + 1 / 2) * (A * Z) + M * (2 * M * Z) + M * Z := by
            have c1 : (1 + M * g l) * x l ≤ (1 + 1 / 2) * (A * Z) :=
              mul_le_mul (by linarith) h1 (xn l) (by norm_num)
            have c2 := mul_le_mul_of_nonneg_left h2 hM
            have c3 : M * g l ^ 2 * |y l| = M * Z := by rw [hZ]; ring
            linarith
          _ = A * (2 * Z) := by rw [hA]; ring
          _ ≤ A * (g (l + 1) ^ 2 * |y (l + 1)|) := mul_le_mul_of_nonneg_left b5 A0
          _ = _ := by ring
      · have c4 : x l ≤ |y l| := by
          refine h1.trans ?_
          rw [hZ, ← mul_assoc]
          refine mul_le_of_le_one_left Y.le ?_
          have t1 := (flow_g_pos_le hr l).2
          have t2 : g l ^ 2 ≤ g 0 := by nlinarith [flow_g_le_one hr l]
          exact (mul_le_mul_of_nonneg_left t2 A0).trans s3
        calc k (l + 1) ≤ κ * k l + M * g l ^ 2 * (x l + |y l|) := hk l
          _ ≤ 1 * (2 * M * Z) + M * g l ^ 2 * (|y l| + |y l|) := by
            have c1 : κ * k l ≤ 1 * (2 * M * Z) := mul_le_mul hκ1 h2 (kn l) zero_le_one
            have c2 : M * g l ^ 2 * (x l + |y l|) ≤ M * g l ^ 2 * (|y l| + |y l|) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
          _ = 2 * M * (2 * Z) := by rw [hZ]; ring
          _ ≤ 2 * M * (g (l + 1) ^ 2 * |y (l + 1)|) := mul_le_mul_of_nonneg_left b5 (by positivity)
          _ = _ := by ring
  refine ⟨(main i).2.1, (main i).2.2, ?_⟩
  intro D
  have cmp := flow_prod_comparable (j := 0) (k := i) (m := fun l => y (l + 1) / (Λ * y l)) h hr hγ s1 P0
    s4 he (Nat.zero_le i) (fun l hl => by
      obtain ⟨n, h1, h2⟩ := main l
      have Y : 0 < |y l| := abs_pos.2 n
      have o := one l h1 h2
      rw [flow_chi_of_le (hi l (mem_Ico.1 hl).2), one_mul]
      have e : y (l + 1) / (Λ * y l) - (1 - γ * (β l * g l)) =
          (y (l + 1) - Λ * (1 - γ * (β l * g l)) * y l) / (Λ * y l) := by field_simp
      rw [e, abs_div, div_le_iff₀ (abs_pos.2 (mul_ne_zero L0.ne' n)), abs_mul, abs_of_pos L0]
      refine o.trans ?_
      have : 0 ≤ P * (g l ^ 2 * |Real.log (g l)|) * |y l| := by positivity
      nlinarith)
  have tel : ∏ l ∈ Ico 0 i, y (l + 1) / (Λ * y l) = y i / (Λ ^ i * y 0) := by
    rw [← range_eq_Ico]
    clear cmp hi
    induction i with
    | zero => simp [div_self y0]
    | succ i ih =>
      rw [prod_range_succ, ih]
      have := (main i).1
      rw [pow_succ]
      field_simp
  rw [tel] at cmp
  exact ⟨cmp.1, cmp.2.1⟩

end

end Rg
