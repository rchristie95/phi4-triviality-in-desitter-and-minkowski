import FixedCoupling.RgStD2b
/-!
# Package 4, part 6: 4e and 4n
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {L N : ℕ} [NeZero L]
/-- `F` and `F (1+W)`, from the bound for `F` with 6 more powers. -/
theorem stD_oneW (p : Seminorm ℝ (st_Fld L N)) {F W : st_Fn L N} (hF : ContDiff ℝ ∞ F) (hW : ContDiff ℝ ∞ W) {φ : st_Fld L N} {V v D X : ℝ} (hv : 0 ≤ v)
    (hvV : v ≤ V) {k : ℕ} (hX : 0 ≤ X) (h1 : ENNReal.ofReal ((1 + V) ^ (k + 6) * X) * norm_T p F φ ≤ ENNReal.ofReal D)
    (h2 : norm_T p W φ ≤ ENNReal.ofReal ((1 + v) ^ 6)) :
    ENNReal.ofReal ((1 + v) ^ k * X) * (norm_T p (fun ψ => F ψ * (1 + W ψ)) φ + norm_T p F φ) ≤ ENNReal.ofReal (3 * D) := by
  have hv1 : 1 ≤ (1 + v) ^ 6 := one_le_pow₀ (by linarith)
  have e1 : norm_T p (fun ψ => F ψ * (1 + W ψ)) φ ≤ norm_T p F φ * ENNReal.ofReal (2 * (1 + v) ^ 6) := by
    refine (norm_T_mul_le p hF (contDiff_const.add hW) φ).trans (mul_le_mul_right ?_ _)
    refine (norm_T_add_le p contDiff_const hW φ).trans ?_
    rw [norm_T_const, two_mul, ENNReal.ofReal_add (by linarith) (by linarith)]
    refine add_le_add ?_ h2
    rw [eNorm_one, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv1
  have e2 : norm_T p F φ ≤ norm_T p F φ * ENNReal.ofReal ((1 + v) ^ 6) := le_mul_of_one_le_right zero_le (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv1)
  calc _ ≤ ENNReal.ofReal ((1 + v) ^ k * X) * (norm_T p F φ * ENNReal.ofReal (3 * (1 + v) ^ 6)) := by
        refine mul_le_mul_right ((add_le_add e1 e2).trans (le_of_eq ?_)) _
        rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
    _ = ENNReal.ofReal (3 * ((1 + v) ^ (k + 6) * X)) * norm_T p F φ := by
        rw [mul_comm (norm_T p F φ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    _ ≤ ENNReal.ofReal (3 * ((1 + V) ^ (k + 6) * X)) * norm_T p F φ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have : (1 + v) ^ (k + 6) ≤ (1 + V) ^ (k + 6) := pow_le_pow_left₀ (by linarith) (by linarith) _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hX) (by norm_num)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (p := (3:ℝ)) (by norm_num), ENNReal.ofReal_mul (p := (3:ℝ)) (by norm_num), mul_assoc]
        exact mul_le_mul_right h1 _
theorem stD_VX_smooth (V : st_Pot L N) (s : Finset (norm_Site 4 (L ^ N))) : ContDiff ℝ ∞ (st_VX V s) := by
  have : st_VX V s = fun ψ => ∑ x ∈ s, ∑ S, V x S * (st_mon S ψ x : ℂ) := by funext ψ; simp only [st_VX, Finset.sum_apply]; rfl
  rw [this]
  refine ContDiff.sum fun x _ => ContDiff.sum fun S _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
  cases S <;> simp only [st_mon, st_D, st_L] <;> (try split_ifs) <;> fun_prop
theorem stD_exp_smooth {F : st_Fn L N} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun ψ => Complex.exp (-F ψ)) := Complex.contDiff_exp.comp h.neg
theorem stD_WB_smooth {i : ℕ} {w : st_Cov L N} {V : st_Pot L N} (h : ∀ x, ContDiff ℝ ∞ (st_Wb w V V x)) (b : st_Blk L N i) :
    ContDiff ℝ ∞ (st_WB w V b) := by
  have : st_WB w V b = fun ψ => ∑ x ∈ st_bl b, st_Wb w V V x ψ := by funext ψ; simp only [st_WB, Finset.sum_apply]; rfl
  rw [this]; exact ContDiff.sum fun x _ => h x
end

section scl
variable {E : st_Env}
theorem stD_scl (hE : E.Ok) (hj : 1 ≤ E.j) : stD_Scl E.q E.L E.N E.j E.g :=
  ⟨hE.sc.hL, hj, by have := hE.sc.hj; omega, by have := hE.hP; omega, hE.k0, hE.k1, (stD_l0 hE).1, hE.g0, hE.g1⟩
theorem stD_gp (hE : E.Ok) : 0 < E.gp := by linarith [hE.g0, hE.gp0]
/-- From `g` to `g₊`: twice the constant. -/
theorem stD_gp_K (hE : E.Ok) {K : ℝ} (hK0 : 1 ≤ K) (h : 2 * K * E.g ^ (1 / 100 : ℝ) ≤ 1) : E.gp ≤ 1 ∧ K * E.gp ^ (1 / 100 : ℝ) ≤ 1 := by
  have hg := hE.g0
  have p := stD_gp hE
  have h2 : (2:ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 100 : ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by simp
  have h1 : E.gp ^ (1 / 100 : ℝ) ≤ 2 * E.g ^ (1 / 100 : ℝ) := by
    calc E.gp ^ (1 / 100 : ℝ) ≤ (2 * E.g) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow p.le hE.gp1 (by norm_num)
      _ = 2 ^ (1 / 100 : ℝ) * E.g ^ (1 / 100 : ℝ) := Real.mul_rpow (by norm_num) hg.le
      _ ≤ _ := by gcongr
  have h3 : K * E.gp ^ (1 / 100 : ℝ) ≤ 1 := by nlinarith
  refine ⟨?_, h3⟩
  have g0 : 0 < E.gp ^ (1 / 100 : ℝ) := by positivity
  have h4 : E.gp ^ (1 / 100 : ℝ) ≤ 1 := by nlinarith
  by_contra h5
  exact absurd h4 (not_le.2 (Real.one_lt_rpow (not_le.1 h5) (by norm_num)))
theorem stD_sclp (hE : E.Ok) (h1 : E.gp ≤ 1) : stD_Scl E.q E.L E.N (E.j + 1) E.gp :=
  ⟨hE.sc.hL, by omega, by have := hE.sc.hj; omega, by have := hE.hP; omega, hE.k0, hE.k1, (stD_l0 hE).1, stD_gp hE, h1⟩
theorem stD_KS_one {q : st_Prm} {cB : ℝ} (h : 0 ≤ cB) (hk : 0 < q.k₀) : 1 ≤ stD_KS q cB := by
  unfold stD_KS
  have e8 := stD_e8_pos q.P
  have : 0 ≤ 144 * cB / stD_e8 q.P := by positivity
  have : (0:ℝ) ≤ 20000 * q.l₀ ^ 4 := by positivity
  have : 0 ≤ (q.l₀:ℝ) / q.k₀ := by positivity
  linarith
/-- `C (ℓ/h)² ‖A‖²` is small. -/
theorem stD_ranv (hE : E.Ok) {cB C : ℝ} (hc : 0 ≤ cB) (hC : 0 ≤ C) {K : ℝ} (hK : K * E.g ^ (1 / 100 : ℝ) ≤ 1) (hK1 : (E.q.l₀:ℝ) / E.q.k₀ ≤ K)
    (hK2 : 256 * C * (E.q.l₀ / E.q.k₀) ^ 2 ≤ K) (hK3 : 4 * C * cB ^ 2 ≤ K) {n : Bool → ℝ} (h0 : ∀ s, 0 ≤ n s) (ht : n true ≤ 16) (hf : n false ≤ 2 * cB * E.g) :
    ∀ s, 0 ≤ C * E.ra s * n s * n s ∧ C * E.ra s * n s * n s ≤ 1 := by
  obtain ⟨l1, l2, -⟩ := stD_l0 hE
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stD_h (L := E.L) (i := E.j) hE.k0 hE.k1 l1 hE.g0 hE.g1 hK hK1
  have hg := hE.g0
  have hg1 := hE.g1
  intro s
  have r0 : 0 ≤ E.ra s := sq_nonneg _
  have := h0 s
  refine ⟨by positivity, ?_⟩
  cases s
  · have hr : E.ra false = 1 := by unfold st_Env.ra; rw [div_self l2.ne', one_pow]
    rw [hr]
    have := stD_gpow (x := 1) (y := 0) hg hg1 hK hK3 (by norm_num)
    rw [Real.rpow_one, Real.rpow_zero] at this
    calc C * 1 * n false * n false ≤ C * 1 * (2 * cB * E.g) * (2 * cB * E.g) := by gcongr
      _ = 4 * C * cB ^ 2 * E.g * E.g := by ring
      _ ≤ 4 * C * cB ^ 2 * E.g * 1 := by gcongr
      _ ≤ 1 := by linarith
  · have hr : E.ra true = (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) := p5
    rw [hr]
    have := stD_gpow (x := 1 / 2) (y := 0) hg hg1 hK hK2 (by norm_num)
    rw [Real.rpow_zero] at this
    have hr0 : 0 ≤ C * ((E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ)) := by positivity
    calc _ ≤ C * ((E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ)) * 16 * 16 := by gcongr
      _ ≤ 1 := by linarith
theorem stD_nv_T {i : ℕ} {q : st_Prm} {L N : ℕ} [NeZero L] {g : ℝ} (S : stD_Scl q L N i g) {c B : ℝ} (hc : 0 ≤ c * (1 + B))
    (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1) {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) :
    st_nV i (st_h q.k₀ L i g) A ≤ 16 := by
  obtain ⟨hL, i1, iN, P2, hk, hk1, l1, hg, hg1⟩ := S
  set cB := c * (1 + B) with hcB
  have e8 := stD_e8_pos q.P
  have t1 : 0 ≤ (q.l₀:ℝ) / q.k₀ := by positivity
  have t2 : 0 ≤ 144 * cB / stD_e8 q.P := by positivity
  have t3 : (0:ℝ) ≤ 20000 * q.l₀ ^ 4 := by positivity
  have hKe : stD_KS q cB = 2 + q.l₀ / q.k₀ + 144 * cB + 144 * cB / stD_e8 q.P + 20000 * q.l₀ ^ 4 + 64 * 146 * cB := rfl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stD_h (L := L) (i := i) hk hk1 l1 hg hg1 hK (by linarith)
  have m1 : cB * g ^ (1 / 2 : ℝ) ≤ 1 := by
    have := stD_gpow (a := cB) (x := 1 / 2) (y := 0) hg hg1 hK (by linarith) (by norm_num)
    rwa [Real.rpow_zero] at this
  refine stD_nV_h p1 (by exact_mod_cast p2) hA m1 ?_ (by rw [p4]; exact pow_le_one₀ hk.le hk1)
  calc _ = cB * (((st_h q.k₀ L i g : ℝ) / mom_l q.l₀ L i) ^ 2 * g) := by rw [hcB]; ring
    _ ≤ _ := by gcongr

/-- The function of `P, Nc, k₀, κ₀` in 4e, 4n. -/
noncomputable def stD_C4 (k P : ℕ) (k₀ κ : ℝ) : ℝ := 3 * (stD_CA (k + 6) (if 0 < k₀ then k₀ ^ 4 else 1) (2 * max κ 0) (1 / 8) (stD_C5 P) + (k + 6).factorial * Real.exp 11)
theorem stD_C4_ge (k P : ℕ) (k₀ κ : ℝ) : 1 ≤ stD_CA (k + 6) (if 0 < k₀ then k₀ ^ 4 else 1) (2 * max κ 0) (1 / 8) (stD_C5 P) :=
  stD_CA_one _ (by split_ifs with h; exacts [by positivity, one_pos]) (by norm_num)
theorem stD_C4_one (k P : ℕ) (k₀ κ : ℝ) : 1 ≤ stD_C4 k P k₀ κ := by
  unfold stD_C4
  have := stD_C4_ge k P k₀ κ
  have : 0 ≤ ((k + 6).factorial : ℝ) * Real.exp 11 := by positivity
  linarith

/-- Stability at one scale with everything used later: power `k`, small exponential, regulator of power `γ`, room `e^{-…}`. -/
theorem stD_stab {q : st_Prm} {i : ℕ} {L N : ℕ} [NeZero L] {g : ℝ} (S : stD_Scl q L N i g) (hκ : 0 < q.κ) {c B : ℝ} (hc : 0 ≤ c * (1 + B)) (hK : stD_KS q (c * (1 + B)) * g ^ (1 / 100 : ℝ) ≤ 1)
    {A : st_Pot L N} (hA : st_Good i (mom_l q.l₀ L i) g B c A) (b : st_Blk L N i) {W : st_Fn L N} (hW : ContDiff ℝ ∞ W) (s : Bool) (φ : st_Fld L N) (k : ℕ)
    {θ : ℝ} (hθ : θ ≤ stD_e8 q.P) (hθ' : θ ≤ 1 / 64) {v : ℝ}
    (hv : v = norm_PhiY (if s then st_h q.k₀ L i g else mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 15 b) φ)
    (h2 : norm_T (st_Ph q N i (if s then st_h q.k₀ L i g else mom_l q.l₀ L i)) W φ ≤ ENNReal.ofReal ((1 + v) ^ 6)) :
    ENNReal.ofReal ((1 + v) ^ k * Real.exp (θ * (1 + v) ^ 2)) *
      (norm_T (st_Ph q N i (if s then st_h q.k₀ L i g else mom_l q.l₀ L i)) (fun ψ => Complex.exp (-st_Vb A b ψ) * (1 + W ψ)) φ +
        norm_T (st_Ph q N i (if s then st_h q.k₀ L i g else mom_l q.l₀ L i)) (fun ψ => Complex.exp (-st_Vb A b ψ)) φ) ≤
    ENNReal.ofReal (stD_C4 k q.P q.k₀ q.κ * if s then Real.exp (-2 * q.κ * norm_avg (st_bl b) (st_h q.k₀ L i g) φ +
      1 / 8 * norm_PhiA (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2) else
      Real.exp (1 / 8 * norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2)) := by
  -- it is enough to have `θ ≥ 0`
  wlog h0 : 0 ≤ θ generalizing θ
  · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (this (θ := 0) (stD_e8_pos _).le (by norm_num) le_rfl)
    have : 0 ≤ (1 + v) ^ k := by rw [hv]; positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) this
    exact mul_le_mul_of_nonneg_right (not_le.1 h0).le (sq_nonneg _)
  have hC := stD_C4_ge k q.P q.k₀ q.κ
  have hF := stD_exp_smooth (stD_VX_smooth A (st_bl b))
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  set V := norm_PhiY (if s then st_h q.k₀ L i g else mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ with hV
  have hvV : v ≤ V := by rw [hv]; exact sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) φ
  have hX : Real.exp (θ * (1 + v) ^ 2) ≤ Real.exp (θ * (1 + V) ^ 2) := Real.exp_le_exp.2 (by gcongr)
  have hV1 : 0 ≤ (1 + V) ^ (k + 6) := by positivity
  cases s
  · have h1 := stD_sF S hc hK hA b φ (k + 6) (θ := θ) hθ'
    refine (stD_oneW _ hF hW hv0 hvV (Real.exp_pos _).le (le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hX hV1)) _) h1) h2).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Bool.false_eq_true, ite_false, stD_C4]
    have := Real.exp_pos (1 / 8 * norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2)
    nlinarith
  · have h1 := stD_sT S hc hK hA b φ (k + 6) (κ := 2 * q.κ) (θ := θ) (by positivity) hθ
    refine (stD_oneW _ hF hW hv0 hvV (Real.exp_pos _).le (le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hX hV1)) _) h1) h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 0 ≤ ((k + 6).factorial : ℝ) * Real.exp 11 := by positivity
    simp only [ite_true, stD_C4, S.k0, max_eq_left hκ.le, neg_mul]
    have := Real.exp_pos (-(2 * q.κ * norm_avg (st_bl b) (st_h q.k₀ L i g) φ) +
      1 / 8 * norm_PhiA (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) this.le
/-- Comparison with the regulator of power `γ ∈ [1/2, 1]`. -/
theorem stD_reg {q : st_Prm} {i : ℕ} {L N : ℕ} [NeZero L] (g : ℝ) (hκ : 0 < q.κ) {γ : ℝ} (h1 : 1 / 2 ≤ γ) (h2 : γ ≤ 1) (b : st_Blk L N i) (s : Bool) (φ : st_Fld L N) :
    (if s then Real.exp (-2 * q.κ * norm_avg (st_bl b) (st_h q.k₀ L i g) φ +
      1 / 8 * norm_PhiA (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ ^ 2) else
      Real.exp (1 / 8 * norm_PhiY (mom_l q.l₀ L i) ((L ^ i : ℕ) : ℝ≥0) q.P (st_nb 16 b) φ ^ 2)) ≤
    if s then st_RcG q g γ {b} φ else st_RG q {b} φ ^ γ := by
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    rw [stD_G1]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · simp only [ite_true]
    rw [stD_R1]
    refine Real.exp_le_exp.2 (add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
    refine mul_le_mul_of_nonneg_right ?_ (norm_avg_nonneg _ _ _)
    have : q.κ / γ ≤ 2 * q.κ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

/-- The constant used for `g` in 4e, 4n. -/
noncomputable def stD_K4 (C : ℝ) (q : st_Prm) (cB : ℝ) : ℝ := 2 * (stD_KS q cB + C * (256 * (q.l₀ / q.k₀) ^ 2 + 4 * cB ^ 2))
theorem stD_K4_le {C : ℝ} (hC : 0 ≤ C) {q : st_Prm} {cB : ℝ} (h : 0 ≤ cB) (hk : 0 < q.k₀) : 2 * stD_KS q cB ≤ stD_K4 C q cB ∧
    (q.l₀:ℝ) / q.k₀ ≤ stD_K4 C q cB ∧ 256 * C * (q.l₀ / q.k₀) ^ 2 ≤ stD_K4 C q cB ∧ 4 * C * cB ^ 2 ≤ stD_K4 C q cB ∧ cB ≤ stD_K4 C q cB := by
  unfold stD_K4 stD_KS
  have e8 := stD_e8_pos q.P
  have : 0 ≤ 144 * cB / stD_e8 q.P := by positivity
  have : (0:ℝ) ≤ 20000 * q.l₀ ^ 4 := by positivity
  have : 0 ≤ (q.l₀:ℝ) / q.k₀ := by positivity
  have h1 : 0 ≤ C * (256 * (q.l₀ / q.k₀) ^ 2) := by positivity
  have h2 : 0 ≤ C * (4 * cB ^ 2) := by positivity
  have h3 : C * (256 * ((q.l₀:ℝ) / q.k₀) ^ 2 + 4 * cB ^ 2) = C * (256 * (q.l₀ / q.k₀) ^ 2) + C * (4 * cB ^ 2) := by ring
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
theorem st_4e (h2e : Spec2e) (h2f : Spec2f) : Spec4e := by
  intro k
  refine stD_lvl10 (fun P Nc k₀ κ => stD_C4 k P k₀ κ) (fun P Nc k₀ κ => stD_C4_one _ _ _ _) (fun _ _ _ _ => 0)
    (fun C q _ _ c _ _ B => stD_K4 C q (c * (1 + B))) h2f ?_
  intro E hE _ C₁ hC h2 hK hj A hA b s φ
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  obtain ⟨k1, k2, k3, k4, k5⟩ := stD_K4_le (by linarith : 0 ≤ C₁) hcB hE.k0
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg hE.g0.le _
  have hKS : stD_KS E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1 := by
    have := stD_KS_one hcB hE.k0; nlinarith
  have S := stD_scl hE hj
  have r := stD_ranv hE hcB (by linarith : 0 ≤ C₁) hK k2 k3 k4 (n := fun s => E.nv s A) (fun s => stD_nV_nonneg _ _ _)
    (stD_nv_T S hcB hKS hA) (hA.nrm.trans (by have := hE.g0; nlinarith)) s
  have hs := stD_stab (W := st_WB E.w A b) S hE.κ0 hcB hKS hA b (stD_WB_smooth (fun x => (h2e E hE A A x).2.2.1.smooth) b) s φ k (θ := 0) (stD_e8_pos _).le (by norm_num) rfl
    (((h2 s A A φ).1 b).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by unfold st_Env.ph; positivity) r.2)))
  rw [zero_mul, Real.exp_zero, mul_one] at hs
  exact hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (stD_reg E.g hE.κ0 (by norm_num) le_rfl b s φ) (by linarith [stD_C4_one k E.q.P E.q.k₀ E.q.κ])))

set_option maxHeartbeats 800000 in
theorem st_4n (h2e : Spec2e) (h2f : Spec2f) : Spec4n := by
  intro k
  refine stD_lvl10 (fun P Nc k₀ κ => stD_C4 k P k₀ κ) (fun P Nc k₀ κ => stD_C4_one _ _ _ _) (fun _ _ _ _ => 0)
    (fun C q _ _ c _ _ B => stD_K4 C q (c * (1 + B))) h2f ?_
  intro E hE _ C₁ hC h2 hK A hA B s φ
  have hcB : 0 ≤ E.c * (1 + E.B) := by have := hE.c1; have := hE.B1; positivity
  obtain ⟨k1, k2, k3, k4, k5⟩ := stD_K4_le (by linarith : 0 ≤ C₁) hcB hE.k0
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_nonneg hE.g0.le _
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE (stD_KS_one hcB hE.k0) ((mul_le_mul_of_nonneg_right k1 g0).trans hK)
  have S := stD_sclp hE gp1
  have r := stD_ranv hE hcB (by linarith : 0 ≤ C₁) hK k2 k3 k4 (n := fun s => E.nvp s A) (fun s => stD_nV_nonneg _ _ _)
    (stD_nv_T S hcB hKS hA) (hA.nrm.trans (by have := hE.gp1; nlinarith)) s
  have hs := stD_stab (W := st_WB (E.w + E.Γ) A B) S hE.κ0 hcB hKS hA B (stD_WB_smooth (fun x => (h2e E hE A A x).2.2.2.smooth) B) s φ k (θ := 0) (stD_e8_pos _).le (by norm_num) rfl
    (((h2 s A A φ).2.2 B).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by unfold st_Env.php; positivity) r.2)))
  rw [zero_mul, Real.exp_zero, mul_one] at hs
  exact hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (stD_reg E.gp hE.κ0 le_rfl (by norm_num) B s φ) (by linarith [stD_C4_one k E.q.P E.q.k₀ E.q.κ])))
end scl
end Rg
