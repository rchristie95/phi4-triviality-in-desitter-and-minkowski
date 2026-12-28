import FixedCoupling.RgFlow3

/-!
# The product `∏ (1 - γ β_l g_l)`

Text: Lemma 2.1 (iii) of arXiv 1211.2477 and its use in `notes/small_coupling_revised.tex`, Proposition `prop:flow`,
"The product": `∏_{l<i} m_l` is of order `(g_i/g_0)^(1/3)`, where `m_l = 1 - ⅓ β_l ḡ_l + O(ḡ_l² |log ḡ_l|)`.

Proved, under `flow_A1`, `flow_Rec` (see `RgFlow3`), for any `γ ≥ 0`, `γ B g_0 ≤ ½`:
* `flow_prod_exact`: `∏_{j≤l<k} (1 - γ β_l g_l) = (g_k/g_j)^γ e^s` with `|s| ≤ C χ_j g_j`;
* `flow_prod_source`: Lemma 2.1 (iii): there are `c_j = 1 + O(χ_j g_j)` with
  `∏_{j≤l<k} (1 - γ β_l g_l)⁻¹ = (g_j/g_k)^γ (c_j + O(χ_k g_k))`;
* `flow_prod_pert`: the same with factors `m_l`, `|m_l - (1 - γ β_l g_l)| ≤ M χ_l g_l² |log g_l|`, error
  `|s| ≤ C χ_j g_j |log g_j|`;
* `flow_prod_comparable`, `flow_prod_third`: so `e^(-D) (g_k/g_j)^γ ≤ ∏ m_l ≤ e^D (g_k/g_j)^γ`, `D` independent of
  `J, g_0, j, k`; `γ = 1/3` is the case of the text.

Differences: products over `j ≤ l < k`, so the source's `ḡ_{k+1}`, `χ_k ḡ_k` are `g_k`, `χ_k g_k` here. `β_j ≥ 0` as in
`RgFlow3`. Smallness of `g_0` is explicit.
-/

open Finset Filter Topology

namespace Rg

theorem flow_mul_log_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : t * |Real.log t| ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos h0.le h1)]
  have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h0) h0.le
  rw [mul_sub, mul_inv_cancel₀ h0.ne'] at this
  linarith

theorem flow_log_one_sub {y : ℝ} (_h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    -(2 * y ^ 2) ≤ Real.log (1 - y) + y ∧ Real.log (1 - y) + y ≤ 0 := by
  have h2 : 0 < 1 - y := by linarith
  constructor
  · have := Real.one_sub_inv_le_log_of_pos h2
    have h3 : (1 - y)⁻¹ ≤ 1 + y + 2 * y ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h2]; nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]
    linarith
  · linarith [Real.log_le_sub_one_of_pos h2]

/-- one factor -/
theorem flow_factor {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hγx : γ * x ≤ 1 / 2) :
    |Real.log (1 - γ * x) - γ * Real.log (1 - x)| ≤ 2 * (γ ^ 2 + γ) * x ^ 2 := by
  have h1 := flow_log_one_sub (mul_nonneg hγ hx) hγx
  have h2 := flow_log_one_sub hx hx1
  have h3 := mul_le_mul_of_nonneg_left h2.1 hγ
  have h4 := mul_le_mul_of_nonneg_left h2.2 hγ
  have h5 := mul_nonneg (sq_nonneg γ) (sq_nonneg x)
  have h6 := mul_nonneg hγ (sq_nonneg x)
  rw [abs_le]
  constructor <;> nlinarith

/-- a perturbed factor -/
theorem flow_factor_pert {p m r : ℝ} (hp : 1 / 2 ≤ p) (hm : |m - p| ≤ r) (hr : r ≤ 1 / 4) :
    0 < m ∧ |Real.log m - Real.log p| ≤ 4 * r := by
  have h := abs_le.1 hm
  have p0 : 0 < p := by linarith
  have m0 : 1 / 4 ≤ m := by linarith
  have m1 : 0 < m := by linarith
  refine ⟨m1, ?_⟩
  rw [← Real.log_div m1.ne' p0.ne', abs_le]
  have a1 := Real.log_le_sub_one_of_pos (div_pos m1 p0)
  have a2 := Real.one_sub_inv_le_log_of_pos (div_pos m1 p0)
  rw [inv_div] at a2
  have b1 : m / p ≤ 1 + 4 * r := by rw [div_le_iff₀ p0]; nlinarith
  have b2 : p / m ≤ 1 + 4 * r := by rw [div_le_iff₀ m1]; nlinarith
  constructor <;> linarith

theorem flow_exp_sub_one (s : ℝ) : |Real.exp s - 1| ≤ |s| * Real.exp |s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  · have h1 := Real.add_one_le_exp s
    have h2 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.2 h)) (neg_nonneg.2 h)
    linarith

section
variable {β g : ℕ → ℝ} {B c : ℝ} {N : ℕ} {J : ℕ∞}

/-- the constant of the sums -/
noncomputable def flow_cs (c : ℝ) (N : ℕ) : ℝ := 2 / c + N + 2

theorem flow_cs_pos (h : flow_A1 β J B c N) : 0 < flow_cs c N := by
  have := h.c0; unfold flow_cs; positivity

/-- `∑ χ_l g_l² ≤ C χ_j g_j` -/
theorem flow_sum_sq (h : flow_A1 β J B c N) (hr : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, flow_chi J l * g l ^ 2 ≤ flow_cs c N * (flow_chi J j * g j) := by
  have := flow_sum_ge2 h hr 0 0 (by simpa using hr.g1) hjk
  simpa [flow_cs, mul_assoc] using this

/-- **Tails.** If `|a_l| ≤ D χ_l g_l²`, the series converges and its tail from `j` on is `O(χ_j g_j)`. -/
theorem flow_tail (h : flow_A1 β J B c N) (hr : flow_Rec β g B) {a : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ l, |a l| ≤ D * (flow_chi J l * g l ^ 2)) :
    Summable a ∧ ∀ j, |∑' l, a (l + j)| ≤ D * flow_cs c N * (flow_chi J j * g j) := by
  have fin : ∀ j n, ∑ l ∈ range n, |a (l + j)| ≤ D * flow_cs c N * (flow_chi J j * g j) := by
    intro j n
    have e : ∑ l ∈ range n, |a (l + j)| = ∑ l ∈ Ico j (j + n), |a l| := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun l _ => by rw [add_comm]
    rw [e, mul_assoc]
    calc _ ≤ ∑ l ∈ Ico j (j + n), D * (flow_chi J l * g l ^ 2) := sum_le_sum fun l _ => ha l
      _ = D * ∑ l ∈ Ico j (j + n), flow_chi J l * g l ^ 2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (flow_sum_sq h hr (by omega)) hD
  have sm : ∀ j, Summable fun l => |a (l + j)| := fun j =>
    summable_of_sum_range_le (fun _ => abs_nonneg _) (fin j)
  refine ⟨(sm 0).of_abs, fun j => ?_⟩
  exact (norm_tsum_le_tsum_norm (f := fun l => a (l + j)) (sm j)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (fin j))

/-- `χ_j g_j → 0`, in both cases `J = ⊤` and `J < ⊤`. -/
theorem flow_chi_g_tendsto (h : flow_A1 β J B c N) (hr : flow_Rec β g B) :
    Tendsto (fun j => flow_chi J j * g j) atTop (𝓝 0) := by
  have pos : ∀ l, 0 ≤ flow_chi J l * g l ^ 2 := fun l => mul_nonneg (flow_chi_pos J l).le (sq_nonneg _)
  have h1 := (flow_tail h hr (a := fun l => flow_chi J l * g l ^ 2) zero_le_one
    (fun l => by rw [one_mul, abs_of_nonneg (pos l)])).1.tendsto_atTop_zero
  have h2 : Tendsto (fun j => (flow_chi J j * g j) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => sq_nonneg _) (fun j => ?_) h1
    have := flow_chi_pos J j
    have q := mul_le_mul_of_nonneg_left (flow_chi_le_one J j) (pos j)
    calc _ = flow_chi J j * g j ^ 2 * flow_chi J j := by ring
      _ ≤ _ := by linarith
  have h3 := h2.sqrt
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun j => Real.sqrt_sq (mul_nonneg (flow_chi_pos J j).le (flow_g_pos hr j).le)

theorem flow_log_tel (hr : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, Real.log (1 - β l * g l) = Real.log (g k / g j) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [div_self (flow_g_pos hr j).ne']
  | succ k hk ih =>
    have h1 := flow_bg hr k
    have h2 := flow_g_pos hr k
    have h3 := flow_g_pos hr j
    have h4 : 0 < 1 - β k * g k := by linarith
    rw [sum_Ico_succ_top hk, ih, flow_g_step hr, ← Real.log_mul (by positivity) h4.ne']
    congr 1; ring

/-- the correction in one factor -/
noncomputable def flow_cor (β g : ℕ → ℝ) (γ : ℝ) (l : ℕ) : ℝ :=
  Real.log (1 - γ * (β l * g l)) - γ * Real.log (1 - β l * g l)

theorem flow_gbg {γ : ℝ} (hr : flow_Rec β g B) (hγ : 0 ≤ γ) (hs : γ * (B * g 0) ≤ 1 / 2) (l : ℕ) :
    γ * (β l * g l) ≤ 1 / 2 := by
  have h1 := flow_bg hr l
  have h2 := mul_le_mul_of_nonneg_left (flow_g_pos_le hr l).2 hr.B0.le
  exact (mul_le_mul_of_nonneg_left (h1.2.1.trans h2) hγ).trans hs

theorem flow_cor_le {γ : ℝ} (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (hγ : 0 ≤ γ)
    (hs : γ * (B * g 0) ≤ 1 / 2) (l : ℕ) :
    |flow_cor β g γ l| ≤ 2 * (γ ^ 2 + γ) * B ^ 2 * (flow_chi J l * g l ^ 2) := by
  have h1 := flow_bg hr l
  refine (flow_factor hγ h1.1 (by linarith) (flow_gbg hr hγ hs l)).trans ?_
  have c0 := (flow_chi_pos J l).le
  have q : β l ^ 2 ≤ B ^ 2 * flow_chi J l := by
    calc β l ^ 2 ≤ (B * flow_chi J l) ^ 2 := pow_le_pow_left₀ (h.nonneg l) (h.le l) 2
      _ = B ^ 2 * flow_chi J l * flow_chi J l := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (flow_chi_le_one J l)
  calc _ = 2 * (γ ^ 2 + γ) * (β l ^ 2 * g l ^ 2) := by ring
    _ ≤ 2 * (γ ^ 2 + γ) * (B ^ 2 * flow_chi J l * g l ^ 2) := by gcongr
    _ = _ := by ring

theorem flow_prod_eq {γ : ℝ} (hr : flow_Rec β g B) (hγ : 0 ≤ γ) (hs : γ * (B * g 0) ≤ 1 / 2)
    {j k : ℕ} (hjk : j ≤ k) :
    ∏ l ∈ Ico j k, (1 - γ * (β l * g l)) =
      (g k / g j) ^ γ * Real.exp (∑ l ∈ Ico j k, flow_cor β g γ l) := by
  have hp : ∀ l, 0 < 1 - γ * (β l * g l) := fun l => by linarith [flow_gbg hr hγ hs l]
  have hq : 0 < g k / g j := div_pos (flow_g_pos hr k) (flow_g_pos hr j)
  rw [Real.rpow_def_of_pos hq, ← Real.exp_add, ← flow_log_tel hr hjk]
  simp only [flow_cor, sum_sub_distrib, ← mul_sum]
  rw [show ∀ x y : ℝ, x * γ + (y - γ * x) = y by intros; ring, Real.exp_sum]
  exact prod_congr rfl fun l _ => (Real.exp_log (hp l)).symm

/-- **The product, exact factors.** -/
theorem flow_prod_exact {γ : ℝ} (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (hγ : 0 ≤ γ)
    (hs : γ * (B * g 0) ≤ 1 / 2) {j k : ℕ} (hjk : j ≤ k) :
    ∃ s : ℝ, |s| ≤ 2 * (γ ^ 2 + γ) * B ^ 2 * flow_cs c N * (flow_chi J j * g j) ∧
      ∏ l ∈ Ico j k, (1 - γ * (β l * g l)) = (g k / g j) ^ γ * Real.exp s := by
  refine ⟨_, ?_, flow_prod_eq hr hγ hs hjk⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => flow_cor_le h hr hγ hs l).trans ?_)
  rw [← mul_sum, mul_assoc _ (flow_cs c N)]
  exact mul_le_mul_of_nonneg_left (flow_sum_sq h hr hjk) (by positivity)

/-- **Lemma 2.1 (iii) of the source.** -/
theorem flow_prod_source {γ : ℝ} (h : flow_A1 β J B c N) (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ g : ℕ → ℝ, flow_Rec β g B → γ * (B * g 0) ≤ 1 / 2 → ∃ cc : ℕ → ℝ,
      (∀ j, |cc j - 1| ≤ C * (flow_chi J j * g j)) ∧
      ∀ j k, j ≤ k → ∃ e, |e| ≤ C * (flow_chi J k * g k) ∧
        ∏ l ∈ Ico j k, (1 - γ * (β l * g l))⁻¹ = (g j / g k) ^ γ * (cc j + e) := by
  have cs := flow_cs_pos h
  set D := 2 * (γ ^ 2 + γ) * B ^ 2 with hDdef
  have hD : 0 ≤ D := by positivity
  set F := D * flow_cs c N with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨F * Real.exp F * Real.exp F, by positivity, fun g hr hs => ?_⟩
  obtain ⟨sa, tl⟩ := flow_tail h hr hD (flow_cor_le h hr hγ hs)
  let T : ℕ → ℝ := fun j => ∑' l, flow_cor β g γ (l + j)
  have cg : ∀ j, 0 ≤ flow_chi J j * g j ∧ flow_chi J j * g j ≤ 1 := fun j =>
    ⟨mul_nonneg (flow_chi_pos J j).le (flow_g_pos hr j).le,
      (mul_le_of_le_one_left (flow_g_pos hr j).le (flow_chi_le_one J j)).trans (flow_g_le_one hr j)⟩
  have T1 : ∀ j, |T j| ≤ F * (flow_chi J j * g j) := tl
  have T2 : ∀ j, |T j| ≤ F := fun j => (T1 j).trans (mul_le_of_le_one_right hF0 (cg j).2)
  have E1 : 1 ≤ Real.exp F := Real.one_le_exp hF0
  have ex : ∀ s j, |s| = |T j| → |Real.exp s - 1| ≤ F * Real.exp F * (flow_chi J j * g j) := by
    intro s j hsj
    refine (flow_exp_sub_one s).trans ?_
    rw [hsj]
    calc _ ≤ F * (flow_chi J j * g j) * Real.exp F := by
          have := T1 j; have := T2 j; have := mul_nonneg hF0 (cg j).1; gcongr
      _ = _ := by ring
  refine ⟨fun j => Real.exp (-T j), fun j => ?_, fun j k hjk => ?_⟩
  · refine (ex _ j (abs_neg _)).trans ?_
    have := (cg j).1
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) E1) this
  · refine ⟨Real.exp (-T j) * (Real.exp (T k) - 1), ?_, ?_⟩
    · rw [abs_mul, Real.abs_exp]
      have a1 : Real.exp (-T j) ≤ Real.exp F := Real.exp_le_exp.2 (by linarith [neg_abs_le (T j), T2 j])
      calc _ ≤ Real.exp F * (F * Real.exp F * (flow_chi J k * g k)) := by
            have := ex (T k) k rfl; gcongr
        _ = _ := by ring
    · have hsum : ∑ l ∈ Ico j k, flow_cor β g γ l = T j - T k := by
        have e1 := sa.sum_add_tsum_nat_add j
        have e2 := sa.sum_add_tsum_nat_add k
        have e3 := sum_range_add_sum_Ico (flow_cor β g γ) hjk
        simp only [T]; linarith
      have hq : 0 < g k / g j := div_pos (flow_g_pos hr k) (flow_g_pos hr j)
      rw [prod_inv_distrib, flow_prod_eq hr hγ hs hjk, hsum, mul_inv, ← Real.inv_rpow hq.le, inv_div,
        ← Real.exp_neg]
      congr 1
      rw [mul_sub, mul_one, ← Real.exp_add]
      rw [show -(T j - T k) = -T j + T k by ring]; ring

/-- the constant of `flow_prod_pert` -/
noncomputable def flow_cp (γ B M c : ℝ) (N : ℕ) : ℝ := (2 * (γ ^ 2 + γ) * B ^ 2 + 4 * M) * flow_cs c N

/-- **The product, perturbed factors.** The condition on `m_l` is only needed for `j ≤ l < k`. -/
theorem flow_prod_pert {γ M : ℝ} (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (hγ : 0 ≤ γ)
    (hs : γ * (B * g 0) ≤ 1 / 2) (hM : 0 ≤ M) (hM' : M * g 0 ≤ 1 / 4) (he : g 0 ≤ Real.exp (-2))
    {j k : ℕ} (hjk : j ≤ k) {m : ℕ → ℝ}
    (hm : ∀ l ∈ Ico j k, |m l - (1 - γ * (β l * g l))| ≤ M * (flow_chi J l * (g l ^ 2 * |Real.log (g l)|))) :
    (∀ l ∈ Ico j k, 0 < m l) ∧ ∃ s : ℝ,
      |s| ≤ flow_cp γ B M c N * (flow_chi J j * (g j * |Real.log (g j)|)) ∧
      ∏ l ∈ Ico j k, m l = (g k / g j) ^ γ * Real.exp s := by
  have g0 := flow_g_pos hr
  have fac : ∀ l ∈ Ico j k, 0 < m l ∧ |Real.log (m l) - Real.log (1 - γ * (β l * g l))|
      ≤ 4 * (M * (flow_chi J l * (g l ^ 2 * |Real.log (g l)|))) := by
    intro l hl
    refine flow_factor_pert (by linarith [flow_gbg hr hγ hs l]) (hm l hl) ?_
    have a1 := flow_mul_log_le (g0 l) (flow_g_le_one hr l)
    have a2 := (flow_g_pos_le hr l).2
    have a3 := (g0 l).le
    calc _ = M * (flow_chi J l * (g l * (g l * |Real.log (g l)|))) := by ring
      _ ≤ M * (1 * (g 0 * 1)) := by
        have := flow_chi_le_one J l
        have := (flow_chi_pos J l).le
        have := (g0 0).le
        gcongr
      _ ≤ _ := by linarith
  refine ⟨fun l hl => (fac l hl).1,
    ∑ l ∈ Ico j k, (flow_cor β g γ l + (Real.log (m l) - Real.log (1 - γ * (β l * g l)))), ?_, ?_⟩
  · have S := flow_sum_ge2 h hr 0 1 (by simpa using he) hjk
    simp only [zero_add, pow_one] at S
    have pt : ∀ l ∈ Ico j k, |flow_cor β g γ l + (Real.log (m l) - Real.log (1 - γ * (β l * g l)))| ≤
        (2 * (γ ^ 2 + γ) * B ^ 2 + 4 * M) * (flow_chi J l * (g l ^ 2 * |Real.log (g l)|)) := by
      intro l hl
      have a1 := flow_cor_le h hr hγ hs l
      have a2 := (fac l hl).2
      have lg : 1 ≤ |Real.log (g l)| := by
        have : Real.log (g l) ≤ -2 := (Real.log_le_iff_le_exp (g0 l)).2 ((flow_g_pos_le hr l).2.trans he)
        rw [abs_of_neg (by linarith)]; linarith
      have a3 : flow_chi J l * g l ^ 2 ≤ flow_chi J l * (g l ^ 2 * |Real.log (g l)|) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) lg) (flow_chi_pos J l).le
      have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 2 * (γ ^ 2 + γ) * B ^ 2)
      refine (abs_add_le _ _).trans ?_
      linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum pt).trans ?_)
    rw [← mul_sum]
    have S' := mul_le_mul_of_nonneg_left S (by positivity : 0 ≤ 2 * (γ ^ 2 + γ) * B ^ 2 + 4 * M)
    refine S'.trans (le_of_eq ?_)
    rw [flow_cp, flow_cs]; ring
  · rw [sum_add_distrib, Real.exp_add, ← mul_assoc, ← flow_prod_eq hr hγ hs hjk, Real.exp_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun l hl => ?_
    have p : 0 < 1 - γ * (β l * g l) := by linarith [flow_gbg hr hγ hs l]
    rw [Real.exp_sub, Real.exp_log (fac l hl).1, Real.exp_log p, mul_div_cancel₀ _ p.ne']

/-- **The product is comparable to `(g_k/g_j)^γ`**, with a constant that does not depend on `J, g_0, j, k`. -/
theorem flow_prod_comparable {γ M : ℝ} (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (hγ : 0 ≤ γ)
    (hs : γ * (B * g 0) ≤ 1 / 2) (hM : 0 ≤ M) (hM' : M * g 0 ≤ 1 / 4) (he : g 0 ≤ Real.exp (-2))
    {j k : ℕ} (hjk : j ≤ k) {m : ℕ → ℝ}
    (hm : ∀ l ∈ Ico j k, |m l - (1 - γ * (β l * g l))| ≤ M * (flow_chi J l * (g l ^ 2 * |Real.log (g l)|))) :
    Real.exp (-flow_cp γ B M c N) * (g k / g j) ^ γ ≤ ∏ l ∈ Ico j k, m l ∧
    ∏ l ∈ Ico j k, m l ≤ Real.exp (flow_cp γ B M c N) * (g k / g j) ^ γ ∧
    |∏ l ∈ Ico j k, m l - (g k / g j) ^ γ| ≤
      flow_cp γ B M c N * Real.exp (flow_cp γ B M c N) * (g j * |Real.log (g j)|) * (g k / g j) ^ γ := by
  obtain ⟨-, s, h1, h2⟩ := flow_prod_pert h hr hγ hs hM hM' he hjk hm
  have g0 := flow_g_pos hr
  have D0 : 0 ≤ flow_cp γ B M c N := by
    have := flow_cs_pos h; unfold flow_cp; positivity
  have q : 0 ≤ (g k / g j) ^ γ := Real.rpow_nonneg (div_pos (g0 k) (g0 j)).le _
  have a1 := flow_mul_log_le (g0 j) (flow_g_le_one hr j)
  have a0 : 0 ≤ g j * |Real.log (g j)| := mul_nonneg (g0 j).le (abs_nonneg _)
  have b1 : |s| ≤ flow_cp γ B M c N * (g j * |Real.log (g j)|) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left a0 (flow_chi_le_one J j)) D0)
  have b2 : |s| ≤ flow_cp γ B M c N := b1.trans (mul_le_of_le_one_right D0 a1)
  have b3 := abs_le.1 b2
  rw [h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 b3.1) q
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 b3.2) q
  · rw [show (g k / g j) ^ γ * Real.exp s - (g k / g j) ^ γ = (Real.exp s - 1) * (g k / g j) ^ γ by ring,
      abs_mul, abs_of_nonneg q]
    refine mul_le_mul_of_nonneg_right ((flow_exp_sub_one s).trans ?_) q
    calc _ ≤ flow_cp γ B M c N * (g j * |Real.log (g j)|) * Real.exp (flow_cp γ B M c N) := by gcongr
      _ = _ := by ring

/-- The case of the text: `γ = 1/3`, `j = 0`, factors `m_l = 1 - ⅓ β_l g_l + O(g_l² |log g_l|)` at the scales `l < i ≤ J + 1`. -/
theorem flow_prod_third {M : ℝ} (h : flow_A1 β J B c N) (hr : flow_Rec β g B)
    (hM : 0 ≤ M) (hM' : M * g 0 ≤ 1 / 4) (he : g 0 ≤ Real.exp (-2)) {i : ℕ}
    (hi : ∀ l < i, (l : ℕ∞) ≤ J) {m : ℕ → ℝ}
    (hm : ∀ l < i, |m l - (1 - 1 / 3 * (β l * g l))| ≤ M * (g l ^ 2 * |Real.log (g l)|)) :
    Real.exp (-flow_cp (1 / 3) B M c N) * (g i / g 0) ^ (1 / 3 : ℝ) ≤ ∏ l ∈ range i, m l ∧
    ∏ l ∈ range i, m l ≤ Real.exp (flow_cp (1 / 3) B M c N) * (g i / g 0) ^ (1 / 3 : ℝ) := by
  have := flow_prod_comparable (γ := 1 / 3) h hr (by norm_num) (by linarith [hr.small]) hM hM' he
    (Nat.zero_le i) (m := m) (fun l hl => by
      have hl := (mem_Ico.1 hl).2
      rw [flow_chi_of_le (hi l hl), one_mul]; exact hm l hl)
  rw [range_eq_Ico]
  exact ⟨this.1, this.2.1⟩

end

end Rg
