import FixedCoupling.RgStSpec5
/-!
# Package 5, file 1: scales, regulators as exponentials of sums, 5h, 5i
* `stE_mk`: how to prove a level 0 statement. * `stE_H_true` … : the field scales as real numbers.
* `stE_RcG`, `stE_RG`: regulators as `exp ∑_b`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- Proof of a level 0 statement: `C`, `L ≥ Ls` depend on `P, Nc, k₀, κ₀`; `g ≤ gs` also on `L, ℓ₀`. -/
theorem stE_mk {Φ : st_Env → ℝ → Prop}
    (H : ∀ (P Nc : ℕ) (k₀ κ : ℝ), 3 ≤ P → 2 * P + 15 ≤ 2 * Nc → 0 < k₀ → k₀ ≤ 1 → 0 < κ → ∃ C : ℝ, 1 ≤ C ∧ ∃ Ls : ℕ,
      ∃ gs : ℕ → ℝ≥0 → ℝ, (∀ L l, 0 < gs L l) ∧ ∀ E : st_Env, E.Ok → E.q.P = P → E.Nc = Nc → E.q.k₀ = k₀ → E.q.κ = κ →
        Ls ≤ E.L → E.g ≤ gs E.L E.q.l₀ → Φ E C) : st_lvl0 Φ := fun P Nc k₀ => by
  refine ⟨1, one_pos, fun κ _ => ?_⟩
  by_cases h : 3 ≤ P ∧ 2 * P + 15 ≤ 2 * Nc ∧ 0 < k₀ ∧ k₀ ≤ 1 ∧ 0 < κ
  · obtain ⟨C, hC, Ls, gs, hgs, H⟩ := H P Nc k₀ κ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    refine ⟨C, hC, Ls, fun L hL l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨gs L l₀, hgs _ _, ?_⟩⟩⟩⟩
    rintro E ⟨a1, a2, a3, a4, -, -, -, -, -, a10⟩
    refine H E a1 (by rw [a2]) a3 (by rw [a2]) (by rw [a2]) (by rw [a4]; exact hL) ?_
    rw [a2, a4]; exact a10
  · refine ⟨1, le_rfl, 0, fun L _ l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, ?_⟩⟩⟩⟩
    rintro E ⟨a1, a2, a3, -⟩
    have h1 := a1.hP; have h2 := a1.hNc; have h3 := a1.k0; have h4 := a1.k1; have h5 := a1.κ0
    rw [a2] at h1 h2 h3 h4 h5; rw [a3] at h2
    exact absurd ⟨h1, h2, h3, h4, h5⟩ h

section scales
variable {E : st_Env}
theorem stE_L (hE : E.Ok) : (81 : ℝ) ≤ E.L := by exact_mod_cast hE.sc.hL
theorem stE_j (hE : E.Ok) : E.j + 1 < E.N := hE.sc.hj
theorem stE_gp (hE : E.Ok) : 0 < E.gp := by linarith [hE.gp0, hE.g0]
theorem stE_l0 (hE : E.Ok) : 1 ≤ (E.q.l₀ : ℝ) := by
  refine le_trans ?_ hE.l0
  exact one_le_pow₀ (by linarith [stE_L hE])
theorem stE_Hc_true (hE : E.Ok) (i : ℕ) {g : ℝ} (hg : 0 < g) :
    (st_h E.q.k₀ E.L i g : ℝ) = E.q.k₀ * g ^ (-1 / 4 : ℝ) * ((E.L : ℝ) ^ i)⁻¹ := by
  have := hE.k0
  rw [st_h, Real.coe_toNNReal]; positivity
theorem stE_H_true (hE : E.Ok) : (E.H true : ℝ) = E.q.k₀ * E.g ^ (-1 / 4 : ℝ) * ((E.L : ℝ) ^ E.j)⁻¹ := stE_Hc_true hE _ hE.g0
theorem stE_Hp_true (hE : E.Ok) : (E.Hp true : ℝ) = E.q.k₀ * E.gp ^ (-1 / 4 : ℝ) * ((E.L : ℝ) ^ (E.j + 1))⁻¹ :=
  stE_Hc_true hE _ (stE_gp hE)
theorem stE_H_false (E : st_Env) : (E.H false : ℝ) = E.q.l₀ * ((E.L : ℝ) ^ E.j)⁻¹ := by
  simp [st_Env.H, mom_l, div_eq_mul_inv]
theorem stE_Hp_false (E : st_Env) : (E.Hp false : ℝ) = E.q.l₀ * ((E.L : ℝ) ^ (E.j + 1))⁻¹ := by
  simp [st_Env.Hp, mom_l, div_eq_mul_inv]
theorem stE_H_pos (hE : E.Ok) (s : Bool) : 0 < (E.H s : ℝ) := by
  have h1 := stE_L hE; have h2 := stE_l0 hE; have h3 := hE.k0; have h4 := hE.g0
  cases s
  · rw [stE_H_false]; positivity
  · rw [stE_H_true hE]; positivity
theorem stE_Hp_pos (hE : E.Ok) (s : Bool) : 0 < (E.Hp s : ℝ) := by
  have h1 := stE_L hE; have h2 := stE_l0 hE; have h3 := hE.k0; have h4 := stE_gp hE
  cases s
  · rw [stE_Hp_false]; positivity
  · rw [stE_Hp_true hE]; positivity
theorem stE_H_ne (hE : E.Ok) (s : Bool) : E.H s ≠ 0 := fun h => by have := stE_H_pos hE s; rw [h] at this; simp at this
theorem stE_Hp_ne (hE : E.Ok) (s : Bool) : E.Hp s ≠ 0 := fun h => by have := stE_Hp_pos hE s; rw [h] at this; simp at this

theorem stE_Hp_le (hE : E.Ok) (s : Bool) : E.Hp s ≤ E.H s := by
  have hL := stE_L hE
  have hLj : (0 : ℝ) < (E.L : ℝ) ^ E.j := by positivity
  rw [← NNReal.coe_le_coe]
  cases s
  · rw [stE_H_false, stE_Hp_false, pow_succ]
    gcongr
    exact le_mul_of_one_le_right hLj.le (by linarith)
  · have hg := hE.g0; have hgp := stE_gp hE; have hk := hE.k0
    rw [stE_H_true hE, stE_Hp_true hE, pow_succ, mul_inv]
    have h0 : (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h1 : E.gp ^ (-1 / 4 : ℝ) ≤ 2 * E.g ^ (-1 / 4 : ℝ) := by
      calc E.gp ^ (-1 / 4 : ℝ) ≤ (E.g / 2) ^ (-1 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hE.gp0 (by norm_num)
        _ = E.g ^ (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.mul_rpow hg.le (by norm_num)]; congr 1; ring
        _ ≤ E.g ^ (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = _ := by rw [Real.rpow_neg_one]; ring
    have h2 : (E.L : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hx : 0 < E.g ^ (-1 / 4 : ℝ) := by positivity
    calc _ ≤ E.q.k₀ * (2 * E.g ^ (-1 / 4 : ℝ)) * (((E.L : ℝ) ^ E.j)⁻¹ * (1 / 2)) := by gcongr
      _ = _ := by ring
theorem stE_R_le (E : st_Env) : ((E.L ^ E.j : ℕ) : ℝ≥0) ≤ ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) := by
  exact_mod_cast Nat.pow_le_pow_right (NeZero.pos E.L) (Nat.le_succ _)

/-- `g ≤ g_*(ℓ₀, k₀, A)` gives `A (ℓ/𝔥)² ≤ 1` at both scales. -/
theorem stE_small (k₀ A : ℝ) (hA : 0 ≤ A) : ∃ gs : ℝ≥0 → ℝ, (∀ l, 0 < gs l) ∧ ∀ E : st_Env, E.Ok → E.q.k₀ = k₀ → E.g ≤ gs E.q.l₀ →
    A * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1 ∧ A * ((E.Hp false : ℝ) / E.Hp true) ^ 2 ≤ 1 := by
  choose g₀ h1 h2 using fun l : ℝ≥0 => mom_g_small (l₀ := l) (k₀ := k₀) hA
  refine ⟨fun l => g₀ l / 2, fun l => by have := h1 l; positivity, fun E hE hk hg => ?_⟩
  have hL := stE_L hE
  subst hk
  constructor
  · rw [stE_H_false, stE_H_true hE]
    exact h2 _ _ _ hE.g0 (by linarith [h1 E.q.l₀]) (by positivity)
  · rw [stE_Hp_false, stE_Hp_true hE]
    exact h2 _ _ _ (stE_gp hE) (by linarith [hE.gp1]) (by positivity)
end scales

section reg
variable {L N j : ℕ} [NeZero L]
/-- `𝒢^(γ)` as an exponential of a sum over blocks. -/
theorem stE_RcG (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ = Real.exp (∑ b ∈ X, (γ / 2 * norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2 -
      q.κ / γ * norm_avg (st_bl b) (st_h q.k₀ L j g) φ)) := by
  rw [st_RcG, norm_cG_eq, sum_sub_distrib, ← mul_sum, ← mul_sum]
/-- `G^γ` as an exponential of a sum over blocks. -/
theorem stE_RG (q : st_Prm) (γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RG q X φ ^ γ = Real.exp (∑ b ∈ X, γ * norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2) := by
  rw [st_RG, norm_G_rpow, ← mul_sum]
theorem stE_avg_nn {d M : ℕ} (S : Finset (norm_Site d M)) (h : ℝ≥0) (φ : norm_Site d M → ℝ) : 0 ≤ norm_avg S h φ :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
theorem stE_RcG_mono {q : st_Prm} (hκ : 0 ≤ q.κ) (g : ℝ) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RcG q g γ X φ ≤ st_RcG q g γ' X φ := by
  rw [stE_RcG, stE_RcG]
  refine Real.exp_le_exp.2 (sum_le_sum fun b _ => ?_)
  have h1 := stE_avg_nn (st_bl b) (st_h q.k₀ L j g) φ
  have h2 : q.κ / γ' ≤ q.κ / γ := div_le_div_of_nonneg_left hκ h0 h
  have h3 := mul_le_mul_of_nonneg_right h2 h1
  have h4 := mul_le_mul_of_nonneg_right (show γ / 2 ≤ γ' / 2 by linarith) (sq_nonneg
    (norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ))
  linarith
theorem stE_RG_mono (q : st_Prm) {γ γ' : ℝ} (h : γ ≤ γ') (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    st_RG q X φ ^ γ ≤ st_RG q X φ ^ γ' := by
  rw [stE_RG, stE_RG]
  exact Real.exp_le_exp.2 (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right h (sq_nonneg _))
theorem stE_RcG_pos (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : 0 < st_RcG q g γ X φ := by
  rw [stE_RcG]; exact Real.exp_pos _
theorem stE_RG_pos (q : st_Prm) (γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : 0 < st_RG q X φ ^ γ := by
  rw [stE_RG]; exact Real.exp_pos _

theorem stE_RcG_union [DecidableEq (st_Blk L N j)] (q : st_Prm) (g γ : ℝ) {X Y : Finset (st_Blk L N j)} (h : Disjoint X Y) (φ : st_Fld L N) :
    st_RcG q g γ (X ∪ Y) φ = st_RcG q g γ X φ * st_RcG q g γ Y φ := by
  simp only [stE_RcG]; rw [sum_union h, Real.exp_add]

theorem stE_RG_union [DecidableEq (st_Blk L N j)] (q : st_Prm) (γ : ℝ) {X Y : Finset (st_Blk L N j)} (h : Disjoint X Y) (φ : st_Fld L N) :
    st_RG q (X ∪ Y) φ ^ γ = st_RG q X φ ^ γ * st_RG q Y φ ^ γ := by
  simp only [stE_RG]; rw [sum_union h, Real.exp_add]
end reg

section blocks
variable {L N j : ℕ} [NeZero L]
/-- The block of scale `j+1` contains its blocks of scale `j`, with the corners in order. -/
theorem stE_corner (hj : j + 1 ≤ N) {b : st_Blk L N j} {B : st_Blk L N (j + 1)} (h : st_up b = B) (i : Fin 4) :
    st_co B i ≤ st_co b i ∧ st_co b i + (L ^ j : ℕ) ≤ st_co B i + (L ^ (j + 1) : ℕ) := by
  have h1 := sob_mem_sub.1 ((st_up_iff hj b B).1 h) i
  rw [st_e_symm_val, st_e_symm_val] at h1
  have hL := NeZero.pos L
  have h2 : L * (B i).val ≤ (b i).val := by rw [← h1]; exact Nat.mul_div_le _ _
  have h3 : (b i).val + 1 ≤ L * (B i).val + L := by
    rw [← h1]; have := Nat.lt_mul_div_succ (b i).val hL; rw [mul_add, mul_one] at this; omega
  have a2 := Nat.mul_le_mul_left (L ^ j) h2
  have a3 := Nat.mul_le_mul_left (L ^ j) h3
  simp only [st_co]
  constructor
  · rw [pow_succ]; exact_mod_cast (by linarith : L ^ j * L * (B i).val ≤ L ^ j * (b i).val)
  · rw [pow_succ]; exact_mod_cast (by linarith : L ^ j * (b i).val + L ^ j ≤ L ^ j * L * (B i).val + L ^ j * L)
/-- `b^□ ⊆ B^□`. -/
theorem stE_nb_sub (hj : j + 1 ≤ N) {b : st_Blk L N j} {B : st_Blk L N (j + 1)} (h : st_up b = B) (k : ℕ) :
    st_nb k b ⊆ st_nb k B := by
  rintro x ⟨n, hn, rfl⟩
  refine ⟨n, fun i => ?_, rfl⟩
  have h1 := hn i
  have h2 := stE_corner hj h i
  have h3 : ((k * L ^ j : ℕ) : ℤ) ≤ (k * L ^ (j + 1) : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos L) (Nat.le_succ _))
  simp only [sob_sh] at h1 ⊢
  push_cast at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
theorem stE_mem_pre {B : st_Blk L N (j + 1)} {b : st_Blk L N j} : b ∈ st_pre {B} ↔ st_up b = B := by simp [st_pre]
end blocks

/-- **5h.** -/
theorem st_5h : Spec5h := fun E hE => by
  have hj := (stE_j hE).le
  refine ⟨fun s q X Y φ h => ?_, fun s q X Y φ h => ?_, fun s q q' X φ h0 h => ?_, fun s q q' X φ h0 h => ?_, fun s F φ => ?_, fun B b hb φ => ⟨?_, ?_⟩⟩
  · cases s
    · exact stE_RG_union E.q q h φ
    · exact stE_RcG_union E.q _ q h φ
  · cases s
    · exact stE_RG_union E.q q h φ
    · exact stE_RcG_union E.q _ q h φ
  · cases s
    · exact stE_RG_mono E.q h X φ
    · exact stE_RcG_mono hE.κ0.le E.g h0 h X φ
  · cases s
    · exact stE_RG_mono E.q h X φ
    · exact stE_RcG_mono hE.κ0.le E.gp h0 h X φ
  · exact norm_T_mono_Phi (stE_H_ne hE s) (stE_Hp_ne hE s) (stE_Hp_le hE s) (stE_R_le E) _ F φ
  · exact stE_nb_sub hj (stE_mem_pre.1 hb) 15
  · have h1 := norm_PhiY_le (stE_H_ne hE true) (stE_Hp_ne hE true) (stE_R_le E) E.q.P (st_nb 15 b) φ
    have h2 := sob_PhiY_mono (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (stE_nb_sub hj (stE_mem_pre.1 hb) 15) φ
    have h3 : ((E.Hp true / E.H true : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_div, div_le_one (stE_H_pos hE true)]; exact stE_Hp_le hE true
    have h4 : 0 ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ := apply_nonneg _ _
    rw [st_Env.ph, st_Env.PB]
    refine add_le_add_right (h1.trans ((?_ : _ ≤ _).trans h2)) 1
    exact (mul_le_mul_of_nonneg_right h3 h4).trans_eq (one_mul _)

/-! ### Powers -/
/-- `(1+x)^k ≤ C(k,ε) e^{ε x²}`. -/
theorem stE_pow (k : ℕ) {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) : (1 + x) ^ k ≤ Real.exp ((k : ℝ) ^ 2 / (4 * ε)) * Real.exp (ε * x ^ 2) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ k ≤ Real.exp x ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp (k * x) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp ((k : ℝ) ^ 2 / (4 * ε) + ε * x ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have : (k : ℝ) ^ 2 / (4 * ε) + ε * x ^ 2 - k * x = (k / (2 * ε) - x) ^ 2 * ε := by field_simp; ring
        nlinarith [mul_nonneg (sq_nonneg (k / (2 * ε) - x)) hε.le]
    _ = _ := Real.exp_add _ _

/-- Sobolev at scale `j+1`: `‖φ‖²_{𝔥₊,Φ₊(B^□)} ≤ C (avg_B (φ/𝔥₊)² + ‖φ‖²_{ℓ₊,Φ~₊})`. -/
theorem stE_sob (P : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ E : st_Env, E.Ok → E.q.P = P → 1 * ((E.Hp false : ℝ) / E.Hp true) ^ 2 ≤ 1 →
    ∀ (B : E.Bp) (φ : E.Fld), E.php true (st_nb 15 B) φ ^ 2 ≤ C * (norm_avg (st_bl B) (E.Hp true) φ +
      norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) P (st_nb 16 B) (st_cht B) φ ^ 2) := by
  obtain ⟨C, hC, H⟩ := sob_lemma5 4 P 16
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  rintro E hE rfl hs B φ
  have hL := hE.sc.hL
  have h1 := H (E.L ^ E.N) (E.L ^ (E.j + 1)) (by
    calc 2 ≤ E.L ^ 1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)) (sob_wind (stE_j hE) (by omega)) (st_co B) (E.Hp true) (stE_Hp_ne hE _) 2 (by norm_num) φ
  have h2 := (sob_PhiY_mono (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (sob_nb_mono (M := E.L ^ E.N) (st_co B) (E.L ^ (E.j + 1)) (show 15 ≤ 16 by norm_num)) φ).trans h1
  have h3 := sob_Lq_two (st_bl B) (E.Hp true) φ
  have hp := stE_Hp_pos hE true
  have h4 : norm_PhiA (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ≤
      norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ := by
    have h5 := norm_inf_mono (norm_Phi_le (stE_Hp_ne hE true) (stE_Hp_ne hE false) (le_refl ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0)) E.q.P)
      (norm_aff (st_nb 16 B) (st_cht B)) φ
    have h6 : ((E.Hp false / E.Hp true : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_div]; exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by linarith)
    exact h5.trans ((mul_le_mul_of_nonneg_right h6 (apply_nonneg _ _)).trans_eq (one_mul _))
  set x := E.php true (st_nb 15 B) φ with hx
  have hx0 : 0 ≤ x := apply_nonneg _ _
  set v := norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ
  set u := sob_Lq (st_bl B) (E.Hp true) 2 φ
  have h5 : x ≤ C * (u + v) := h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right h4 _) hC.le)
  rw [← h3]
  calc x ^ 2 ≤ (C * (u + v)) ^ 2 := pow_le_pow_left₀ hx0 h5 2
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (u - v))]

/-- **5i.** -/
theorem st_5i : Spec5i := fun k => stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨C, hC, H⟩ := stE_sob P
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ 1 zero_le_one
  set ε := min κ (1 / 4) / C with hε
  have hε0 : 0 < ε := by positivity
  have hεC : ε * C = min κ (1 / 4) := by rw [hε]; field_simp
  refine ⟨Real.exp ((k : ℝ) ^ 2 / (4 * ε)) + Real.exp ((k : ℝ) ^ 2 / (4 * (1 / 2))), ?_, 0, fun _ l => gs l, fun _ l => hgs l, ?_⟩
  · have := Real.one_le_exp (x := (k : ℝ) ^ 2 / (4 * ε)) (by positivity)
    linarith [Real.exp_pos ((k : ℝ) ^ 2 / (4 * (1 / 2)))]
  rintro E hE hEP - hEk rfl - hg s X B hB φ
  have hs := (Hg E hE hEk hg).2
  have hx : 0 ≤ E.php s (st_nb 15 B) φ := apply_nonneg _ _
  -- it is enough to bound the quotient by one block
  have key : ∀ (K ε : ℝ) (f f' : E.Bp → ℝ), 0 < K → 0 < ε → (∀ b, f b ≤ f' b) →
      ε * E.php s (st_nb 15 B) φ ^ 2 ≤ f' B - f B → Real.exp ((k : ℝ) ^ 2 / (4 * ε)) ≤ K →
      (1 + E.php s (st_nb 15 B) φ) ^ k * Real.exp (∑ b ∈ X, f b) ≤ K * Real.exp (∑ b ∈ X, f' b) := by
    intro K ε f f' hK hε h1 h2 h3
    have h4 : f' B - f B ≤ ∑ b ∈ X, (f' b - f b) :=
      single_le_sum (f := fun b => f' b - f b) (fun b _ => sub_nonneg.2 (h1 b)) hB
    calc _ ≤ (Real.exp ((k : ℝ) ^ 2 / (4 * ε)) * Real.exp (ε * E.php s (st_nb 15 B) φ ^ 2)) * Real.exp (∑ b ∈ X, f b) := by
          gcongr; exact stE_pow k hε hx
      _ ≤ (K * Real.exp (∑ b ∈ X, (f' b - f b))) * Real.exp (∑ b ∈ X, f b) := by gcongr; linarith
      _ = _ := by rw [mul_assoc, ← Real.exp_add, sum_sub_distrib, sub_add_cancel]
  cases s
  · change _ * st_RG E.q X φ ^ (1 / 2 : ℝ) ≤ _ * st_RG E.q X φ ^ (1 : ℝ)
    rw [stE_RG, stE_RG]
    refine key _ (1 / 2) _ _ (by positivity) (by norm_num) (fun b => ?_) ?_ (by linarith [Real.exp_pos ((k : ℝ) ^ 2 / (4 * ε))])
    · nlinarith [sq_nonneg (norm_PhiY (mom_l E.q.l₀ E.L (E.j + 1)) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) φ)]
    · have h1 : E.php false (st_nb 15 B) φ ≤ norm_PhiY (mom_l E.q.l₀ E.L (E.j + 1)) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) φ :=
        sob_PhiY_mono _ _ _ (sob_nb_mono (M := E.L ^ E.N) (st_co B) (E.L ^ (E.j + 1)) (show 15 ≤ 16 by norm_num)) φ
      have h2 := pow_le_pow_left₀ hx h1 2
      linarith
  · change _ * st_RcG E.q E.gp (1 / 2 : ℝ) X φ ≤ _ * st_RcG E.q E.gp (1 : ℝ) X φ
    rw [stE_RcG, stE_RcG]
    refine key _ ε _ _ (by positivity) hε0 (fun b => ?_) ?_ (by linarith [Real.exp_pos ((k : ℝ) ^ 2 / (4 * (1 / 2)))])
    · have h1 := mul_nonneg hκ.le (stE_avg_nn (st_bl b) (st_h E.q.k₀ E.L (E.j + 1) E.gp) φ)
      have h2 := sq_nonneg (norm_PhiA (mom_l E.q.l₀ E.L (E.j + 1)) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ)
      rw [show E.q.κ / (1 / 2) = 2 * E.q.κ by ring, div_one]
      linarith
    · have h0 := H E hE hEP hs B φ
      subst hEP
      have h1 := stE_avg_nn (st_bl B) (E.Hp true) φ
      have h2 := sq_nonneg (norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ)
      have h3 := mul_le_mul_of_nonneg_left h0 hε0.le
      rw [← mul_assoc, hεC, mul_add] at h3
      have h4 := mul_le_mul_of_nonneg_right (min_le_left E.q.κ (1 / 4)) h1
      have h5 := mul_le_mul_of_nonneg_right (min_le_right E.q.κ (1 / 4)) h2
      change _ ≤ 1 / 2 * norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2 -
        E.q.κ / 1 * norm_avg (st_bl B) (E.Hp true) φ - (1 / 2 / 2 * norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2 -
        E.q.κ / (1 / 2) * norm_avg (st_bl B) (E.Hp true) φ)
      rw [show E.q.κ / (1 / 2) = 2 * E.q.κ by ring, div_one]
      linarith
end Rg
