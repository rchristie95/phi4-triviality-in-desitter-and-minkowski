import Mathlib

/-!
# The recursion `g_{l+1} = g_l - β_l g_l²`

Text: Lemma 2.1 (i), (ii) of arXiv 1211.2477 (Bauerschmidt, Brydges, Slade), in the form used in
`notes/small_coupling_revised.tex`, Proposition `prop:flow` ("The product") and Appendix `sec:crit` ("The limit").

`χ_j = 2^(-(j - J)₊)` is `flow_chi J j`, `J = j_Ω`, `J = ⊤` allowed (critical case). The assumptions are the structure
`flow_A1`: `0 ≤ β_j ≤ B χ_j`, and `β_j ≥ c` for `j ≤ J` outside a finite set of at most `N` indices. All constants below are
explicit in `B, c, N` and do not depend on `J` or `g_0`.

Proved, for `0 < g_0 ≤ 1`, `B g_0 ≤ ½`:
* `flow_g_pos`, `flow_g_anti`, `flow_g_half`: positivity, monotonicity, `g_{j+1} ≥ (1 - B g_j) g_j ≥ ½ g_j`;
* `flow_inv_lower/upper/log`: `1/g_j + S ≤ 1/g_k ≤ 1/g_j + S/(1 - B g_j)` and `≤ 1/g_j + S + 2 B log(g_j/g_k)`, `S = ∑_{j≤l<k} β_l`;
* `flow_g_asymp`: if `S_j / j → β' > 0` then `j g_j → 1/β'`; `flow_g_asymp_pert` the same for `1/g_{j+1} = 1/g_j + β_j + e_j`,
  `e_j → 0`; `flow_g_asymp_near` for every sequence with `|g_j - ḡ_j| ≤ h ḡ_j² |log ḡ_j|`;
* `flow_sum_ge2`: `∑_{j≤l<k} χ_l g_l^(p+2) |log g_l|^m ≤ (2/c + N + 2) χ_j g_j^(p+1) |log g_j|^m` if `g_0 ≤ e^(-2m)`;
* `flow_sum_one`: `∑_{j≤l<k} χ_l g_l |log g_l|^m ≤ (1/c + N + 2) |log g_k|^(m+1)` if `g_0 ≤ e^(-1)`.

Differences from the source: it allows `β_j` of either sign at a bounded number of scales; here `β_j ≥ 0`, which holds in the
text by (betaj). `|β_j| ≤ B χ_j` is assumed directly; in the source it is the definition of `j_Ω`. The sums run over `j ≤ l < k`
(the source: `≤ k`). `g_0 ≤ e^(-2m)` replaces "g_0 small".
-/

open Finset Filter Topology

namespace Rg

/-- `χ_j = 2^(-(j - J)₊)`. -/
noncomputable def flow_chi (J : ℕ∞) (j : ℕ) : ℝ := (1 / 2) ^ ((j : ℕ∞) - J).toNat

theorem flow_chi_pos (J : ℕ∞) (j : ℕ) : 0 < flow_chi J j := by unfold flow_chi; positivity

theorem flow_chi_le_one (J : ℕ∞) (j : ℕ) : flow_chi J j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem flow_chi_top (j : ℕ) : flow_chi ⊤ j = 1 := by simp [flow_chi]

theorem flow_chi_coe (n j : ℕ) : flow_chi n j = (1 / 2) ^ (j - n) := by
  rw [flow_chi, ← ENat.natCast_sub, ENat.toNat_natCast]

theorem flow_chi_of_le {J : ℕ∞} {j : ℕ} (h : (j : ℕ∞) ≤ J) : flow_chi J j = 1 := by
  rw [flow_chi, tsub_eq_zero_of_le h]; simp

theorem flow_chi_anti (J : ℕ∞) : Antitone (flow_chi J) := by
  intro i j hij
  rcases eq_or_ne J ⊤ with rfl | hJ
  · simp [flow_chi_top]
  · lift J to ℕ using hJ
    rw [flow_chi_coe, flow_chi_coe]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem flow_chi_succ (J : ℕ∞) (j : ℕ) : flow_chi J j ≤ 2 * flow_chi J (j + 1) := by
  rcases eq_or_ne J ⊤ with rfl | hJ
  · simp [flow_chi_top]
  · lift J to ℕ using hJ
    rw [flow_chi_coe, flow_chi_coe]
    have : (1 / 2 : ℝ) ^ (j - J + 1) ≤ (1 / 2) ^ (j + 1 - J) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at this; linarith

/-- Assumptions on the coefficients `β_j`. -/
structure flow_A1 (β : ℕ → ℝ) (J : ℕ∞) (B c : ℝ) (N : ℕ) : Prop where
  B0 : 0 < B
  c0 : 0 < c
  nonneg : ∀ j, 0 ≤ β j
  le : ∀ j, β j ≤ B * flow_chi J j
  ge : ∃ E : Finset ℕ, E.card ≤ N ∧ ∀ j : ℕ, (j : ℕ∞) ≤ J → j ∉ E → c ≤ β j

/-- The recursion, with small positive start. Only `0 ≤ β_j ≤ B` is used here. -/
structure flow_Rec (β g : ℕ → ℝ) (B : ℝ) : Prop where
  B0 : 0 < B
  nonneg : ∀ j, 0 ≤ β j
  le : ∀ j, β j ≤ B
  g0 : 0 < g 0
  g1 : g 0 ≤ 1
  small : B * g 0 ≤ 1 / 2
  step : ∀ j, g (j + 1) = g j - β j * g j ^ 2

section Rec
variable {β g : ℕ → ℝ} {B : ℝ}

theorem flow_g_pos_le (h : flow_Rec β g B) (j : ℕ) : 0 < g j ∧ g j ≤ g 0 := by
  induction j with
  | zero => exact ⟨h.g0, le_rfl⟩
  | succ j ih =>
    have h1 := h.nonneg j
    have h2 := h.le j
    have h3 : β j * g j ≤ 1 / 2 := (mul_le_mul h2 ih.2 ih.1.le h.B0.le).trans h.small
    rw [h.step]
    constructor <;> nlinarith [mul_nonneg h1 (sq_nonneg (g j))]

theorem flow_g_pos (h : flow_Rec β g B) (j : ℕ) : 0 < g j := (flow_g_pos_le h j).1

theorem flow_g_le_one (h : flow_Rec β g B) (j : ℕ) : g j ≤ 1 := (flow_g_pos_le h j).2.trans h.g1

theorem flow_g_anti (h : flow_Rec β g B) : Antitone g := antitone_nat_of_succ_le fun j => by
  rw [h.step]; nlinarith [mul_nonneg (h.nonneg j) (sq_nonneg (g j))]

/-- shifted recursion -/
theorem flow_Rec.shift (h : flow_Rec β g B) (j : ℕ) : flow_Rec (fun l => β (j + l)) (fun l => g (j + l)) B where
  B0 := h.B0
  nonneg _ := h.nonneg _
  le _ := h.le _
  g0 := flow_g_pos h _
  g1 := flow_g_le_one h _
  small := (mul_le_mul_of_nonneg_left (flow_g_pos_le h _).2 h.B0.le).trans h.small
  step l := h.step (j + l)

theorem flow_bg (h : flow_Rec β g B) (j : ℕ) : 0 ≤ β j * g j ∧ β j * g j ≤ B * g j ∧ B * g j ≤ 1 / 2 := by
  have h0 := flow_g_pos h j
  exact ⟨mul_nonneg (h.nonneg j) h0.le, mul_le_mul_of_nonneg_right (h.le j) h0.le,
    (mul_le_mul_of_nonneg_left (flow_g_pos_le h j).2 h.B0.le).trans h.small⟩

theorem flow_g_step (h : flow_Rec β g B) (j : ℕ) : g (j + 1) = g j * (1 - β j * g j) := by
  rw [h.step]; ring

theorem flow_g_ratio (h : flow_Rec β g B) (j : ℕ) : (1 - B * g j) * g j ≤ g (j + 1) := by
  rw [flow_g_step h]
  have := flow_bg h j
  have := flow_g_pos h j
  nlinarith

theorem flow_g_half (h : flow_Rec β g B) (j : ℕ) : 1 / 2 * g j ≤ g (j + 1) := by
  have := flow_g_ratio h j
  have := flow_bg h j
  have := flow_g_pos h j
  nlinarith

theorem flow_inv_step (h : flow_Rec β g B) (j : ℕ) : 1 / g (j + 1) = 1 / g j + β j / (1 - β j * g j) := by
  have h0 := flow_g_pos h j
  have h1 := flow_bg h j
  have h2 : 1 - β j * g j ≠ 0 := by linarith
  rw [flow_g_step h, div_add_div _ _ h0.ne' h2, div_eq_div_iff (mul_ne_zero h0.ne' h2) (mul_ne_zero h0.ne' h2)]
  ring

theorem flow_inv_lower (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    1 / g j + ∑ l ∈ Ico j k, β l ≤ 1 / g k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, flow_inv_step h]
    have h1 := flow_bg h k
    have : β k ≤ β k / (1 - β k * g k) := le_div_self (h.nonneg k) (by linarith) (by linarith)
    linarith

theorem flow_inv_upper (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    1 / g k ≤ 1 / g j + (∑ l ∈ Ico j k, β l) / (1 - B * g j) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, flow_inv_step h, add_div]
    have h1 := flow_bg h k
    have h2 := flow_bg h j
    have h3 := mul_le_mul_of_nonneg_left (flow_g_anti h hk) h.B0.le
    have : β k / (1 - β k * g k) ≤ β k / (1 - B * g j) :=
      div_le_div_of_nonneg_left (h.nonneg k) (by linarith) (by linarith)
    linarith

/-- lower bound for `g`: `g_k ≥ g_j / (1 + 2 g_j ∑ β)`, and upper bound `g_k ≤ g_j / (1 + g_j ∑ β)` -/
theorem flow_g_two_sided (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    g j / (1 + 2 * g j * ∑ l ∈ Ico j k, β l) ≤ g k ∧ g k ≤ g j / (1 + g j * ∑ l ∈ Ico j k, β l) := by
  have h0 := flow_g_pos h j
  have h1 := flow_g_pos h k
  have hS : 0 ≤ ∑ l ∈ Ico j k, β l := sum_nonneg fun l _ => h.nonneg l
  have a := flow_inv_lower h hjk
  have b := flow_inv_upper h hjk
  have h2 := flow_bg h j
  have b' : (∑ l ∈ Ico j k, β l) / (1 - B * g j) ≤ 2 * ∑ l ∈ Ico j k, β l := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : 1 / g k ≤ 1 / g j + 2 * ∑ l ∈ Ico j k, β l := by linarith
    rw [div_le_iff₀ h1] at this
    have := mul_le_mul_of_nonneg_left this h0.le
    have e : g j * ((1 / g j + 2 * ∑ l ∈ Ico j k, β l) * g k) = g k * (1 + 2 * g j * ∑ l ∈ Ico j k, β l) := by
      field_simp
    linarith
  · rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ h1] at a
    have := mul_le_mul_of_nonneg_left a h0.le
    have e : g j * ((1 / g j + ∑ l ∈ Ico j k, β l) * g k) = g k * (1 + g j * ∑ l ∈ Ico j k, β l) := by
      field_simp
    linarith

/-- `∑ β_l g_l² = g_j - g_k` -/
theorem flow_tel (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, β l * g l ^ 2 = g j - g k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk, ih, h.step k]; ring

/-- `∑ β_l g_l ≤ log (g_j/g_k) ≤ 2 ∑ β_l g_l` -/
theorem flow_tel_log (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, β l * g l ≤ Real.log (g j / g k) ∧
    Real.log (g j / g k) ≤ 2 * ∑ l ∈ Ico j k, β l * g l := by
  induction k, hjk using Nat.le_induction with
  | base => simp [div_self (flow_g_pos h j).ne']
  | succ k hk ih =>
    have h0 := flow_g_pos h k
    have h1 := flow_bg h k
    have h2 : 0 < 1 - β k * g k := by linarith
    have e : Real.log (g j / g (k + 1)) = Real.log (g j / g k) - Real.log (1 - β k * g k) := by
      rw [flow_g_step h, Real.log_div (flow_g_pos h j).ne' (by positivity),
        Real.log_div (flow_g_pos h j).ne' h0.ne', Real.log_mul h0.ne' h2.ne']; ring
    have a1 := Real.log_le_sub_one_of_pos h2
    have a2 := Real.one_sub_inv_le_log_of_pos h2
    have a3 : (1 - β k * g k)⁻¹ ≤ 1 + 2 * (β k * g k) := by
      rw [inv_le_iff_one_le_mul₀ h2]; nlinarith
    rw [sum_Ico_succ_top hk, e]
    constructor <;> linarith [ih.1, ih.2]

theorem flow_inv_log (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    1 / g k ≤ 1 / g j + ∑ l ∈ Ico j k, β l + 2 * B * Real.log (g j / g k) := by
  have key : 1 / g k ≤ 1 / g j + ∑ l ∈ Ico j k, β l + 2 * B * ∑ l ∈ Ico j k, β l * g l := by
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, sum_Ico_succ_top hk, flow_inv_step h]
      have h1 := flow_bg h k
      have h0 := flow_g_pos h k
      have : β k / (1 - β k * g k) ≤ β k + 2 * B * (β k * g k) := by
        rw [div_le_iff₀ (by linarith)]
        have := h.nonneg k
        have q := mul_nonneg h1.1 (sub_nonneg.2 (h.le k))
        have q2 := mul_nonneg (mul_nonneg h.B0.le h1.1) (by linarith : (0:ℝ) ≤ 1 / 2 - β k * g k)
        nlinarith
      linarith
  have := (flow_tel_log h hjk).1
  have := mul_le_mul_of_nonneg_left this (by linarith [h.B0] : 0 ≤ 2 * B)
  linarith

/-- `∑ β_l g_l^(3/2) ≤ 2 g_j^(1/2)` -/
theorem flow_tel_sqrt (h : flow_Rec β g B) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, β l * (g l * √(g l)) ≤ 2 * √(g j) - 2 * √(g k) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have h0 := flow_g_pos h k
    have h1 := flow_g_pos h (k + 1)
    have s0 := Real.sqrt_pos.2 h0
    have s1 := Real.sqrt_pos.2 h1
    have e0 := Real.sq_sqrt h0.le
    have e1 := Real.sq_sqrt h1.le
    have hs : √(g (k + 1)) ≤ √(g k) := Real.sqrt_le_sqrt (flow_g_anti h (Nat.le_succ k))
    have hst := h.step k
    -- `β g² = (s - s')(s + s') ≤ (s - s') 2 s`
    have q : β k * g k ^ 2 ≤ (√(g k) - √(g (k + 1))) * (2 * √(g k)) := by nlinarith
    have q' : (β k * (g k * √(g k))) * √(g k) ≤ (2 * √(g k) - 2 * √(g (k + 1))) * √(g k) := by
      have : β k * (g k * √(g k)) * √(g k) = β k * g k ^ 2 := by
        calc _ = β k * g k * √(g k) ^ 2 := by ring
          _ = _ := by rw [e0]; ring
      rw [this]; linarith
    linarith [le_of_mul_le_mul_right q' s0]

end Rec

/-- `√t |log t|^m` increases on `(0, e^(-2m)]`. -/
theorem flow_sqrt_log_mono (m : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ Real.exp (-(2 * m))) :
    √s * |Real.log s| ^ m ≤ √t * |Real.log t| ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.sqrt_le_sqrt hst
  have ht0 : 0 < t := hs.trans_le hst
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have l1 : Real.log t ≤ -(2 * m) := (Real.log_le_iff_le_exp ht0).2 ht
  have l2 : Real.log s ≤ Real.log t := Real.log_le_log hs hst
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
  set a := -Real.log s
  set b := -Real.log t with hb
  have hb0 : 0 < b := by linarith
  have ha : b ≤ a := by linarith
  have e1 : √s = √t * Real.exp (-((a - b) / 2)) := by
    rw [← Real.exp_log hs, ← Real.exp_log ht0, ← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
    congr 1; simp only [a, b]; ring
  have e2 : a ^ m ≤ b ^ m * Real.exp ((a - b) / 2) := by
    have h1 : a / b ≤ Real.exp (a / b - 1) := by linarith [Real.add_one_le_exp (a / b - 1)]
    have h2 : (a / b) ^ m ≤ Real.exp ((a - b) / 2) := by
      calc (a / b) ^ m ≤ Real.exp (a / b - 1) ^ m := by
            have : 0 ≤ a / b := by apply div_nonneg <;> linarith
            gcongr
        _ = Real.exp (m * (a / b - 1)) := by rw [← Real.exp_natCast_mul]
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : m * (a / b - 1) = m * (a - b) / b := by field_simp
          rw [this, div_le_iff₀ hb0]
          nlinarith
    rw [div_pow, div_le_iff₀ (by positivity)] at h2
    linarith
  rw [e1]
  have p := Real.exp_pos ((a - b) / 2)
  have s0 := Real.sqrt_nonneg t
  calc √t * Real.exp (-((a - b) / 2)) * a ^ m
      ≤ √t * Real.exp (-((a - b) / 2)) * (b ^ m * Real.exp ((a - b) / 2)) := by
        gcongr
    _ = √t * b ^ m := by rw [Real.exp_neg]; field_simp

section Chi
variable {β g : ℕ → ℝ} {B c : ℝ} {N : ℕ} {J : ℕ∞}

theorem flow_geom (n : ℕ) {m k : ℕ} (hn : n ≤ m) (hk : m ≤ k) :
    ∑ l ∈ Ico m k, flow_chi n l + 2 * flow_chi n k = 2 * flow_chi n m := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have : flow_chi n (k + 1) = flow_chi n k / 2 := by
      rw [flow_chi_coe, flow_chi_coe, show k + 1 - n = k - n + 1 by omega, pow_succ]; ring
    linarith

/-- The comparison of `∑ χ_l u_l` with `∑ β_l u_l`. -/
theorem flow_chi_sum (h : flow_A1 β J B c N) {u : ℕ → ℝ} (hu : Antitone u) (hu0 : ∀ l, 0 ≤ u l)
    {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, flow_chi J l * u l ≤
      flow_chi J j * (c⁻¹ * ∑ l ∈ Ico j k, β l * u l + (N + 2) * u j) := by
  obtain ⟨E, hE, hc⟩ := h.ge
  have c0 := h.c0
  have pos : ∀ a b, 0 ≤ ∑ l ∈ Ico a b, β l * u l := fun a b =>
    sum_nonneg fun l _ => mul_nonneg (h.nonneg l) (hu0 l)
  -- scales up to `J`
  have A : ∀ a b : ℕ, (∀ l ∈ Ico a b, (l : ℕ∞) ≤ J) →
      ∑ l ∈ Ico a b, flow_chi J l * u l ≤ c⁻¹ * ∑ l ∈ Ico a b, β l * u l + N * u a := by
    intro a b hl
    have h1 : ∀ l ∈ Ico a b, flow_chi J l * u l ≤ c⁻¹ * (β l * u l) + if l ∈ E then u a else 0 := by
      intro l hlm
      rw [flow_chi_of_le (hl l hlm), one_mul]
      have := mul_nonneg (inv_nonneg.2 c0.le) (mul_nonneg (h.nonneg l) (hu0 l))
      split_ifs with hE'
      · linarith [hu (mem_Ico.1 hlm).1]
      · have h2 := hc l (hl l hlm) hE'
        have : 1 ≤ c⁻¹ * β l := by rw [← div_eq_inv_mul, le_div_iff₀ c0]; linarith
        nlinarith [hu0 l]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul]
    have : ((Ico a b ∩ E).card : ℝ) ≤ N := by exact_mod_cast (card_le_card inter_subset_right).trans hE
    linarith [mul_le_mul_of_nonneg_right this (hu0 a)]
  -- scales after `J`
  have A2 : ∀ n : ℕ, J = n → ∀ a b, n ≤ a → a ≤ b →
      ∑ l ∈ Ico a b, flow_chi J l * u l ≤ 2 * flow_chi J a * u a := by
    rintro n rfl a b hna hab
    calc _ ≤ ∑ l ∈ Ico a b, flow_chi n l * u a := sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hu (mem_Ico.1 hl).1) (flow_chi_pos _ _).le
      _ = (∑ l ∈ Ico a b, flow_chi n l) * u a := by rw [sum_mul]
      _ ≤ _ := by
          have := flow_geom n hna hab
          have := flow_chi_pos n b
          exact mul_le_mul_of_nonneg_right (by linarith) (hu0 a)
  have uj := hu0 j
  have I := mul_nonneg (inv_nonneg.2 c0.le) (pos j k)
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hall : ∀ l ∈ Ico j k, (l : ℕ∞) ≤ J
  · rcases hjk.eq_or_lt with rfl | hlt
    · simp; have := (flow_chi_pos J j).le; positivity
    · rw [flow_chi_of_le (hall j (mem_Ico.2 ⟨le_rfl, hlt⟩)), one_mul]
      linarith [A j k hall]
  · push Not at hall
    obtain ⟨l, hl, hJl⟩ := hall
    have hJ : J ≠ ⊤ := fun e => by simp [e] at hJl
    lift J to ℕ using hJ
    have hJl : J < l := by exact_mod_cast hJl
    rcases le_total J j with hj | hj
    · refine (A2 J rfl j k hj hjk).trans ?_
      have := (flow_chi_pos J j).le
      have q : 2 * u j ≤ c⁻¹ * ∑ l ∈ Ico j k, β l * u l + (N + 2) * u j := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left q this]
    · have hJk : J ≤ k := by have := (mem_Ico.1 hl).2; omega
      rw [← sum_Ico_consecutive _ hj hJk, flow_chi_of_le (by exact_mod_cast hj), one_mul]
      have a1 := A j J (fun l hl => by exact_mod_cast (mem_Ico.1 hl).2.le)
      have a2 := A2 J rfl J k le_rfl hJk
      rw [flow_chi_of_le le_rfl, mul_one] at a2
      have a3 := hu hj
      have a4 : ∑ l ∈ Ico j k, β l * u l = ∑ l ∈ Ico j J, β l * u l + ∑ l ∈ Ico J k, β l * u l :=
        (sum_Ico_consecutive _ hj hJk).symm
      have a5 := mul_nonneg (inv_nonneg.2 c0.le) (pos J k)
      rw [a4, mul_add]
      linarith

/-- the recursion under the full assumptions -/
theorem flow_A1.toRec (h : flow_A1 β J B c N) (g0 : 0 < g 0) (g1 : g 0 ≤ 1) (small : B * g 0 ≤ 1 / 2)
    (step : ∀ j, g (j + 1) = g j - β j * g j ^ 2) : flow_Rec β g B :=
  ⟨h.B0, h.nonneg, fun j => (h.le j).trans (mul_le_of_le_one_right h.B0.le (flow_chi_le_one J j)), g0, g1,
    small, step⟩

/-- **Lemma 2.1 (ii), case `n = p + 2 > 1`.** -/
theorem flow_sum_ge2 (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (p m : ℕ)
    (hm : g 0 ≤ Real.exp (-(2 * m))) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, flow_chi J l * (g l ^ (p + 2) * |Real.log (g l)| ^ m) ≤
      (2 / c + N + 2) * flow_chi J j * (g j ^ (p + 1) * |Real.log (g j)| ^ m) := by
  have g0 := flow_g_pos hr
  have an := flow_g_anti hr
  have wmono : Antitone fun l => √(g l) * |Real.log (g l)| ^ m := fun a b hab =>
    flow_sqrt_log_mono m (g0 b) (an hab) ((flow_g_pos_le hr a).2.trans hm)
  have w0 : ∀ l, 0 ≤ √(g l) * |Real.log (g l)| ^ m := fun l => by positivity
  have sq : ∀ l, √(g l) * √(g l) = g l := fun l => Real.mul_self_sqrt (g0 l).le
  let u : ℕ → ℝ := fun l => (√(g l) * |Real.log (g l)| ^ m) * (g l * √(g l)) * g l ^ p
  have eu : ∀ l, g l ^ (p + 2) * |Real.log (g l)| ^ m = u l := fun l => by
    calc _ = |Real.log (g l)| ^ m * g l * g l ^ p * (g l) := by ring
      _ = |Real.log (g l)| ^ m * g l * g l ^ p * (√(g l) * √(g l)) := by rw [sq]
      _ = _ := by simp only [u]; ring
  have hu0 : ∀ l, 0 ≤ u l := fun l => by have := g0 l; simp only [u]; positivity
  have hu : Antitone u := fun a b hab => by
    have h1 := wmono hab
    have h2 := an hab
    have h3 : √(g b) ≤ √(g a) := Real.sqrt_le_sqrt h2
    have := (g0 b).le; have := (g0 a).le
    exact mul_le_mul (mul_le_mul h1 (mul_le_mul h2 h3 (Real.sqrt_nonneg _) this) (by positivity) (w0 a))
      (pow_le_pow_left₀ (g0 b).le h2 p) (by positivity) (by have := w0 a; positivity)
  have S := flow_chi_sum h hu hu0 hjk
  have T : ∑ l ∈ Ico j k, β l * u l ≤ 2 * (g j ^ (p + 1) * |Real.log (g j)| ^ m) := by
    calc _ ≤ ∑ l ∈ Ico j k, (√(g j) * |Real.log (g j)| ^ m * g j ^ p) * (β l * (g l * √(g l))) := by
          refine sum_le_sum fun l hl => ?_
          have hl := (mem_Ico.1 hl).1
          have h4 : √(g l) * |Real.log (g l)| ^ m * g l ^ p ≤ √(g j) * |Real.log (g j)| ^ m * g j ^ p :=
            mul_le_mul (wmono hl) (pow_le_pow_left₀ (g0 l).le (an hl) p)
              (pow_nonneg (g0 l).le _) (w0 j)
          have h5 : 0 ≤ β l * (g l * √(g l)) :=
            mul_nonneg (h.nonneg l) (mul_nonneg (g0 l).le (Real.sqrt_nonneg _))
          calc β l * u l = (√(g l) * |Real.log (g l)| ^ m * g l ^ p) * (β l * (g l * √(g l))) := by
                simp only [u]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5
      _ = (√(g j) * |Real.log (g j)| ^ m * g j ^ p) * ∑ l ∈ Ico j k, β l * (g l * √(g l)) := by
          rw [mul_sum]
      _ ≤ (√(g j) * |Real.log (g j)| ^ m * g j ^ p) * (2 * √(g j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w0 j) (pow_nonneg (g0 j).le _))
          linarith [flow_tel_sqrt hr hjk, Real.sqrt_nonneg (g k)]
      _ = 2 * (g j ^ p * |Real.log (g j)| ^ m) * (√(g j) * √(g j)) := by ring
      _ = _ := by rw [sq]; ring
  have U : u j ≤ g j ^ (p + 1) * |Real.log (g j)| ^ m := by
    rw [← eu]
    have : g j ^ (p + 2) ≤ g j ^ (p + 1) :=
      pow_le_pow_of_le_one (g0 j).le (flow_g_le_one hr j) (by omega)
    gcongr
  simp only [eu]
  refine S.trans ?_
  have ci := inv_nonneg.2 h.c0.le
  have chi := (flow_chi_pos J j).le
  have q : c⁻¹ * ∑ l ∈ Ico j k, β l * u l + (N + 2) * u j ≤
      (2 / c + N + 2) * (g j ^ (p + 1) * |Real.log (g j)| ^ m) := by
    have q1 := mul_le_mul_of_nonneg_left T ci
    have q2 := mul_le_mul_of_nonneg_left U (by positivity : (0 : ℝ) ≤ N + 2)
    rw [div_eq_mul_inv]; linarith
  rw [mul_right_comm, mul_comm]
  rw [mul_comm] 
  linarith [mul_le_mul_of_nonneg_left q chi]

/-- **Lemma 2.1 (ii), case `n = 1`.** -/
theorem flow_sum_one (h : flow_A1 β J B c N) (hr : flow_Rec β g B) (m : ℕ)
    (hm : g 0 ≤ Real.exp (-1)) {j k : ℕ} (hjk : j ≤ k) :
    ∑ l ∈ Ico j k, flow_chi J l * (g l * |Real.log (g l)| ^ m) ≤
      (1 / c + N + 2) * |Real.log (g k)| ^ (m + 1) := by
  have g0 := flow_g_pos hr
  have an := flow_g_anti hr
  have L : ∀ l, Real.log (g l) ≤ -1 := fun l =>
    (Real.log_le_iff_le_exp (g0 l)).2 ((flow_g_pos_le hr l).2.trans hm)
  have La : ∀ l, |Real.log (g l)| = -Real.log (g l) := fun l => abs_of_neg (by linarith [L l])
  have S := flow_chi_sum h an (fun l => (g0 l).le) hjk
  have T := (flow_tel_log hr hjk).1
  rw [Real.log_div (g0 j).ne' (g0 k).ne'] at T
  have ci := inv_nonneg.2 h.c0.le
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have G : ∑ l ∈ Ico j k, flow_chi J l * g l ≤ (1 / c + N + 2) * |Real.log (g k)| := by
    have q0 : ∑ l ∈ Ico j k, β l * g l ≤ |Real.log (g k)| := by rw [La]; linarith [L j]
    have q1 := mul_le_mul_of_nonneg_left q0 ci
    have q2 : g j ≤ |Real.log (g k)| := by rw [La]; linarith [L k, flow_g_le_one hr j]
    have q3 := mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ N + 2)
    have q4 : 0 ≤ c⁻¹ * ∑ l ∈ Ico j k, β l * g l + (N + 2) * g j :=
      add_nonneg (mul_nonneg ci (sum_nonneg fun l _ => mul_nonneg (h.nonneg l) (g0 l).le))
        (mul_nonneg (by positivity) (g0 j).le)
    have q5 := mul_le_mul_of_nonneg_right (flow_chi_le_one J j) q4
    rw [one_div]; linarith
  calc _ ≤ ∑ l ∈ Ico j k, flow_chi J l * g l * |Real.log (g k)| ^ m := by
        refine sum_le_sum fun l hl => ?_
        have : |Real.log (g l)| ≤ |Real.log (g k)| := by
          rw [La, La]
          linarith [Real.log_le_log (g0 k) (an (mem_Ico.1 hl).2.le)]
        have p1 := (flow_chi_pos J l).le
        have p2 := (g0 l).le
        rw [mul_assoc]; gcongr
    _ = (∑ l ∈ Ico j k, flow_chi J l * g l) * |Real.log (g k)| ^ m := by rw [sum_mul]
    _ ≤ _ := by rw [pow_succ']; rw [← mul_assoc]; gcongr

end Chi

/-! ### Asymptotics -/

/-- `1/g_{j+1} = 1/g_j + β_j + e_j`, `e_j → 0`, `(∑_{i<j} β_i)/j → β' > 0` imply `j g_j → 1/β'`. -/
theorem flow_g_asymp_pert {β g e : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hs : ∀ j, 1 / g (j + 1) = 1 / g j + β j + e j) (he : Tendsto e atTop (𝓝 0))
    (hβ : Tendsto (fun j : ℕ => (∑ i ∈ range j, β i) / j) atTop (𝓝 b)) :
    Tendsto (fun j : ℕ => j * g j) atTop (𝓝 (1 / b)) := by
  have h1 : ∀ j, 1 / g j = 1 / g 0 + ∑ i ∈ range j, β i + ∑ i ∈ range j, e i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [hs, ih, sum_range_succ, sum_range_succ]; ring
  have h2 : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * ∑ i ∈ range j, e i) atTop (𝓝 0) := by
    simpa using he.cesaro
  have h3 : Tendsto (fun j : ℕ => (1 / g j) / j) atTop (𝓝 b) := by
    have h4 : Tendsto (fun j : ℕ => (1 / g 0) / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := (h4.add hβ).add h2
    rw [zero_add, add_zero] at this
    refine this.congr fun j => ?_
    rw [h1 j]; ring
  have := h3.inv₀ hb.ne'
  rw [one_div]
  refine this.congr fun j => ?_
  rw [one_div, inv_div, div_inv_eq_mul]

theorem flow_sum_tendsto {β : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hβ : Tendsto (fun j : ℕ => (∑ i ∈ range j, β i) / j) atTop (𝓝 b)) :
    Tendsto (fun j : ℕ => ∑ i ∈ range j, β i) atTop atTop := by
  have := hβ.pos_mul_atTop hb tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have : (j : ℝ) ≠ 0 := by positivity
  field_simp

/-- `g_j → 0` if `∑ β = ∞`. -/
theorem flow_g_tendsto_zero {β g : ℕ → ℝ} {B : ℝ} (h : flow_Rec β g B)
    (hS : Tendsto (fun j : ℕ => ∑ i ∈ range j, β i) atTop atTop) : Tendsto g atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => 1 / g j) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      have := flow_inv_lower h (Nat.zero_le j)
      rw [← range_eq_Ico] at this
      have := one_div_pos.2 h.g0
      linarith) hS
  refine h1.inv_tendsto_atTop.congr fun j => ?_
  simp

/-- **`g_j ~ 1/(β' j)`** if the mean of the `β_i` tends to `β' > 0`. -/
theorem flow_g_asymp {β g : ℕ → ℝ} {B b : ℝ} (h : flow_Rec β g B) (hb : 0 < b)
    (hβ : Tendsto (fun j : ℕ => (∑ i ∈ range j, β i) / j) atTop (𝓝 b)) :
    Tendsto (fun j : ℕ => j * g j) atTop (𝓝 (1 / b)) := by
  have g0 := flow_g_tendsto_zero h (flow_sum_tendsto hb hβ)
  refine flow_g_asymp_pert (e := fun j => β j / (1 - β j * g j) - β j) hb
    (fun j => by rw [flow_inv_step h]; ring) ?_ hβ
  refine squeeze_zero (g := fun j => 2 * B ^ 2 * g j) (fun j => ?_) (fun j => ?_)
    (by simpa using g0.const_mul (2 * B ^ 2))
  · have h1 := flow_bg h j
    linarith [le_div_self (h.nonneg j) (by linarith : 0 < 1 - β j * g j) (by linarith)]
  · have h1 := flow_bg h j
    have b0 := h.nonneg j
    have b1 := h.le j
    have gp := flow_g_pos h j
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    have q : β j ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ b0 b1 2
    have q1 := mul_le_mul_of_nonneg_right q gp.le
    have q2 : 0 ≤ (B ^ 2 * g j) * (1 / 2 - β j * g j) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith

/-- The domain (fdom) of the text keeps the asymptotics: `|g_j - ḡ_j| ≤ h ḡ_j² |log ḡ_j|`. -/
theorem flow_g_asymp_near {β g g' : ℕ → ℝ} {B b H : ℝ} (h : flow_Rec β g B) (hb : 0 < b)
    (hβ : Tendsto (fun j : ℕ => (∑ i ∈ range j, β i) / j) atTop (𝓝 b))
    (hg : ∀ j, |g' j - g j| ≤ H * (g j ^ 2 * |Real.log (g j)|)) :
    Tendsto (fun j : ℕ => j * g' j) atTop (𝓝 (1 / b)) := by
  have g0 := flow_g_tendsto_zero h (flow_sum_tendsto hb hβ)
  have a := flow_g_asymp h hb hβ
  have gp := flow_g_pos h
  have l0 : Tendsto (fun j => |Real.log (g j) * g j|) atTop (𝓝 0) := by
    have := ((Real.continuous_mul_log.tendsto 0).comp g0).abs
    simp only [zero_mul, abs_zero] at this
    exact this.congr fun j => by simp only [Function.comp, mul_comm]
  have : Tendsto (fun j : ℕ => j * (g' j - g j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j : ℕ => H * ((j * g j) * |Real.log (g j) * g j|)) (fun j => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j)]
      refine (mul_le_mul_of_nonneg_left (hg j) (Nat.cast_nonneg j)).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (gp j)]; ring
    · simpa using (a.mul l0).const_mul H
  have := a.add this
  rw [add_zero] at this
  exact this.congr fun j => by ring

end Rg
