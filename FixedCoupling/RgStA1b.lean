import FixedCoupling.RgStA1
import FixedCoupling.RgStSane
import FixedCoupling.RgSob6
/-!
# Package 1, Spec1j: the elementary bound of a potential by its norm. The constant is `54`.
General form for any scale `i ≤ N` and `P ≥ 2`: `stA_mon_T`, `stA_Vx_T`, `stA_Vx_T_phi`, `stA_Vb_T_phi`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The Taylor norm of a linear form at zero field. -/
theorem stA_T_lin (p : Seminorm ℝ E) (l : E →L[ℝ] ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ f, ‖l f‖ ≤ C * p f) :
    norm_T p (fun φ => l φ) 0 ≤ ENNReal.ofReal C := by
  have hd : fderiv ℝ (fun φ => l φ) = fun _ => l := by funext ψ; exact l.fderiv
  rw [norm_T_eq_add, tsum_eq_single 0]
  · rw [map_zero, eNorm_zero, zero_add, norm_A]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    refine norm_D_le fun f hf => ?_
    rw [iteratedFDeriv_one_apply, hd, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h _).trans (mul_le_of_le_one_right hC (hf 0)))
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [norm_A]
    have : norm_D p (fun φ => l φ) (n.succ + 1) 0 = 0 := by
      refine le_antisymm (norm_D_le fun f _ => ?_) zero_le
      rw [iteratedFDeriv_succ_apply_right, hd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
    rw [this, mul_zero]
end

section forms
variable {M : ℕ} [NeZero M] {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (x : norm_Site 4 M) (f : norm_Site 4 M → ℝ)
include hh
lemma stA_B0 : |f x| ≤ h * norm_Phi h R P f := norm_abs_le_Phi hh P f x
include hR hP
lemma stA_B1 (μ : Fin 4) (s : Bool) : |f (x + Pi.single μ (if s then 1 else -1)) - f x| ≤ h / R * norm_Phi h R P f := by
  have h1 := (norm_Phi_le_iff hh f (apply_nonneg (norm_Phi h R P) f)).1 le_rfl 1 (by omega) ![(μ, s)] x
  have hR' : (0 : ℝ) < R := by positivity
  simp only [norm_diffs, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, List.foldr_cons, List.foldr_nil, LinearMap.comp_id, norm_diff, LinearMap.coe_mk, AddHom.coe_mk, pow_one] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hR']; linarith
lemma stA_B2 (μ ν : Fin 4) (s t : Bool) : |(f (x + Pi.single μ (if s then 1 else -1) + Pi.single ν (if t then 1 else -1)) - f (x + Pi.single μ (if s then 1 else -1))) -
    (f (x + Pi.single ν (if t then 1 else -1)) - f x)| ≤ h / R ^ 2 * norm_Phi h R P f := by
  have h1 := (norm_Phi_le_iff hh f (apply_nonneg (norm_Phi h R P) f)).1 le_rfl 2 (by omega) ![(μ, s), (ν, t)] x
  have hR' : (0 : ℝ) < R := by positivity
  simp only [norm_diffs, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, List.foldr_cons, List.foldr_nil, LinearMap.comp_id, norm_diff, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
lemma stA_Bfd (μ : Fin 4) (s : Bool) : ‖stA_fd x (x + Pi.single μ (if s then 1 else -1)) f‖ ≤ h / R * norm_Phi h R P f := by
  have := stA_B1 hh hR hP x f μ s
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at this
lemma stA_BD (μ : Fin 4) : |st_D μ f x| ≤ h / R * norm_Phi h R P f := by
  have h1 := stA_B1 hh hR hP x f μ true
  have h2 := stA_B1 hh hR hP x f μ false
  simp only [ite_true, Bool.false_eq_true, ite_false, Pi.single_neg, ← sub_eq_add_neg] at h1 h2
  rw [st_D]; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
lemma stA_BDD (p : sY_Pr 4) : ‖stA_fDD p x f‖ ≤ h / R ^ 2 * norm_Phi h R P f := by
  rw [stA_fDD_apply, Complex.norm_real, Real.norm_eq_abs]
  have H := fun s t => stA_B2 hh hR hP x f p.1.1 p.1.2 s t
  split_ifs with e
  · have h1 := H true false
    rw [← e] at h1
    simp only [ite_true, Bool.false_eq_true, ite_false, Pi.single_neg, ← sub_eq_add_neg, add_sub_cancel_right] at h1
    rw [st_L]; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2]
  · have h1 := H true true
    have h2 := H true false
    have h3 := H false true
    have h4 := H false false
    simp only [ite_true, Bool.false_eq_true, ite_false, Pi.single_neg, ← sub_eq_add_neg] at h1 h2 h3 h4
    simp only [st_D]; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
end forms

section mon
/-- Product of two factors. -/
theorem stA_T_mm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) {F G : E → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {φ : E}
    {A B C : ℝ} (ha : norm_T p F φ ≤ ENNReal.ofReal A) (hb : norm_T p G φ ≤ ENNReal.ofReal B) (hA : 0 ≤ A) (e : A * B = C) :
    norm_T p (fun φ => F φ * G φ) φ ≤ ENNReal.ofReal C := by
  rw [← e, ENNReal.ofReal_mul hA]; exact (norm_T_mul_le p hF hG φ).trans (mul_le_mul' ha hb)
variable {M : ℕ} [NeZero M] {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) (x : norm_Site 4 M)
include hh
lemma stA_Te0 : norm_T (norm_Phi h R P) (fun φ => stA_ev x φ) 0 ≤ ENNReal.ofReal h :=
  stA_T_lin _ _ (NNReal.coe_nonneg h) fun f => by rw [stA_ev_apply, Complex.norm_real]; exact stA_B0 hh x f
include hR hP
lemma stA_Te1 (μ) : norm_T (norm_Phi h R P) (fun φ => stA_fD μ x φ) 0 ≤ ENNReal.ofReal (h / R) :=
  stA_T_lin _ _ (by positivity) fun f => by rw [stA_fD_apply, Complex.norm_real]; exact stA_BD hh hR hP x f μ
lemma stA_Te2 (p) : norm_T (norm_Phi h R P) (fun φ => stA_fDD p x φ) 0 ≤ ENNReal.ofReal (h / R ^ 2) :=
  stA_T_lin _ _ (by positivity) fun f => stA_BDD hh hR hP x f p
lemma stA_Bfd' (μ) (y : norm_Site 4 M) (hy : y = x + Pi.single μ 1 ∨ y = x - Pi.single μ 1) (f) : ‖stA_fd x y f‖ ≤ h / R * norm_Phi h R P f := by
  rcases hy with rfl | rfl
  · exact stA_Bfd hh hR hP x f μ true
  · have := stA_Bfd hh hR hP x f μ false
    simpa only [Bool.false_eq_true, ite_false, Pi.single_neg, ← sub_eq_add_neg] using this
lemma stA_Te3 (μ) (y : norm_Site 4 M) (hy : y = x + Pi.single μ 1 ∨ y = x - Pi.single μ 1) :
    norm_T (norm_Phi h R P) (fun φ => stA_fd x y φ) 0 ≤ ENNReal.ofReal (h / R) :=
  stA_T_lin _ _ (by positivity) fun f => stA_Bfd' hh hR hP x μ y hy f
lemma stA_Te4 (μ) (y : norm_Site 4 M) (hy : y = x + Pi.single μ 1 ∨ y = x - Pi.single μ 1) :
    norm_T (norm_Phi h R P) (fun φ => ((1 / 2 : ℝ) • stA_fd x y) φ) 0 ≤ ENNReal.ofReal (h / R) :=
  stA_T_lin _ _ (by positivity) fun f => by
    have := stA_Bfd' hh hR hP x μ y hy f
    change ‖(1 / 2 : ℝ) • stA_fd x y f‖ ≤ _
    rw [norm_smul]; norm_num; linarith [norm_nonneg (stA_fd x y f)]
lemma stA_T_quad (S : sY_Idx 4) (i : Fin 2) :
    norm_T (norm_Phi h R P) (fun φ => stA_a S x i φ * stA_b S x i φ) 0 ≤ ENNReal.ofReal ((h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S) := by
  have hR' : (0 : ℝ) < R := by positivity
  have hh' : (0 : ℝ) ≤ h := NNReal.coe_nonneg h
  have sm : ∀ l : (norm_Site 4 M → ℝ) →L[ℝ] ℂ, ContDiff ℝ ∞ fun φ => l φ := fun l => l.contDiff
  have hhR : (0 : ℝ) ≤ h / R := by positivity
  have z : ∀ (l : (norm_Site 4 M → ℝ) →L[ℝ] ℂ) (C : ℝ), norm_T (norm_Phi h R P) (fun φ : norm_Site 4 M → ℝ => (0 : (norm_Site 4 M → ℝ) →L[ℝ] ℂ) φ * l φ) 0 ≤ ENNReal.ofReal C := by
    intro l C
    have := norm_T_const (norm_Phi h R P : Seminorm ℝ (norm_Site 4 M → ℝ)) (0 : ℂ) 0
    have e : (fun φ : norm_Site 4 M → ℝ => (0 : (norm_Site 4 M → ℝ) →L[ℝ] ℂ) φ * l φ) = fun _ => 0 := by funext φ; simp
    rw [e, this]; simp
  cases S with
  | one => exact z _ _
  | four => exact z _ _
  | two =>
    simp only [stA_a, stA_b]
    split_ifs
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te0 hh x) (stA_Te0 hh x) hh' (by simp [sY_deg, sY_dif]; ring)
    · exact z _ _
  | d1 μ =>
    simp only [stA_a, stA_b]
    split_ifs
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te0 hh x) (stA_Te1 hh hR hP x μ) hh' (by simp [sY_deg, sY_dif]; ring)
    · exact z _ _
  | dd p =>
    simp only [stA_a, stA_b]
    split_ifs
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te0 hh x) (stA_Te2 hh hR hP x p) hh' (by simp [sY_deg, sY_dif]; ring)
    · exact z _ _
  | gg p =>
    have e : (h : ℝ) / R * (h / R) = (h : ℝ) ^ 2 / (R : ℝ) ^ 2 := by ring
    simp only [stA_a, stA_b]
    split_ifs
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te4 hh hR hP x _ _ (.inl rfl)) (stA_Te3 hh hR hP x _ _ (.inl rfl)) hhR e
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te4 hh hR hP x _ _ (.inr rfl)) (stA_Te3 hh hR hP x _ _ (.inr rfl)) hhR e
    · exact stA_T_mm _ (sm _) (sm _) (stA_Te1 hh hR hP x _) (stA_Te1 hh hR hP x _) hhR e
    · exact z _ _

lemma stA_mon_T4 : norm_T (norm_Phi h R P) (fun φ : norm_Site 4 M → ℝ => (st_mon four φ x : ℂ)) 0 ≤ ENNReal.ofReal ((h : ℝ) ^ 4) := by
  have sm : ContDiff ℝ ∞ fun φ : norm_Site 4 M → ℝ => stA_ev x φ := (stA_ev x).contDiff
  have e : (fun φ : norm_Site 4 M → ℝ => (st_mon four φ x : ℂ)) = fun φ => (fun φ => stA_ev x φ * stA_ev x φ) φ * (fun φ => stA_ev x φ * stA_ev x φ) φ := by
    funext φ; simp only [st_mon, stA_ev_apply]; push_cast; ring
  have hh' : (0 : ℝ) ≤ h := NNReal.coe_nonneg h
  have e2 := stA_T_mm _ sm sm (stA_Te0 (R := R) (P := P) hh x) (stA_Te0 hh x) hh' rfl
  rw [e]
  exact stA_T_mm _ (sm.mul sm) (sm.mul sm) e2 e2 (by positivity) (by ring)
/-- The Taylor norm of a monomial at zero field. -/
theorem stA_mon_T (S : sY_Idx 4) :
    norm_T (norm_Phi h R P) (fun φ => (st_mon S φ x : ℂ)) 0 ≤ ENNReal.ofReal (2 * ((h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S)) := by
  have sm : ∀ l : (norm_Site 4 M → ℝ) →L[ℝ] ℂ, ContDiff ℝ ∞ fun φ => l φ := fun l => l.contDiff
  have h0 : 0 ≤ (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S := by positivity
  by_cases h1 : S = one
  · subst h1
    simp only [st_mon, Complex.ofReal_one, norm_T_const, sY_deg, sY_dif]
    rw [eNorm_one, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  by_cases h4 : S = four
  · subst h4
    refine (stA_mon_T4 hh hR hP x).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [sY_deg, sY_dif, pow_zero, div_one] at h0 ⊢
    linarith
  have e : (fun φ : norm_Site 4 M → ℝ => (st_mon S φ x : ℂ)) = fun φ => (fun φ => stA_a S x 0 φ * stA_b S x 0 φ) φ + (fun φ => stA_a S x 1 φ * stA_b S x 1 φ) φ := by
    funext φ; rw [stA_mon_eq]; simp [h1, h4]
  rw [e, two_mul, ENNReal.ofReal_add h0 h0]
  exact (norm_T_add_le _ ((sm _).mul (sm _)) ((sm _).mul (sm _)) 0).trans (add_le_add (stA_T_quad hh hR hP x S 0) (stA_T_quad hh hR hP x S 1))
end mon

section pot
variable {L N : ℕ} [NeZero L]
/-- A coefficient by the norm. -/
theorem stA_coef_le {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (V : st_Pot L N) (x) (S : sY_Idx 4) :
    ‖V x S‖ * (h ^ sY_deg S / ((L : ℝ) ^ i) ^ sY_dif S) ≤ ((L : ℝ) ^ (4 * i))⁻¹ * st_nV i h V := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : ‖(st_w L i h S : ℂ) * V x S‖ ≤ st_nV i h V :=
    (norm_le_pi_norm (fun S => (st_w L i h S : ℂ) * V x S) S).trans (norm_le_pi_norm (fun x S => (st_w L i h S : ℂ) * V x S) x)
  have h2 : 1 ≤ st_fac S := by cases S <;> norm_num [st_fac]
  have h3 : 0 ≤ st_w L i h S := by unfold st_w; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3, st_w] at h1
  rw [le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ h1
  have h4 : 0 ≤ (L : ℝ) ^ (4 * i) * (h ^ sY_deg S / ((L : ℝ) ^ i) ^ sY_dif S) * ‖V x S‖ := by positivity
  calc (L : ℝ) ^ (4 * i) * (‖V x S‖ * (h ^ sY_deg S / ((L : ℝ) ^ i) ^ sY_dif S))
      = 1 * ((L : ℝ) ^ (4 * i) * (h ^ sY_deg S / ((L : ℝ) ^ i) ^ sY_dif S) * ‖V x S‖) := by ring
    _ ≤ st_fac S * ((L : ℝ) ^ (4 * i) * (h ^ sY_deg S / ((L : ℝ) ^ i) ^ sY_dif S) * ‖V x S‖) := by gcongr
    _ = _ := by ring
theorem stA_nV_nonneg (i : ℕ) (h : ℝ) (V : st_Pot L N) : 0 ≤ st_nV i h V := norm_nonneg _

variable {h : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (hP : 2 ≤ P) (i : ℕ)
include hh hP
/-- `V_x` at zero field. -/
theorem stA_Vx_T (V : st_Pot L N) (x) : norm_T (norm_Phi h ((L ^ i : ℕ) : ℝ≥0) P) (st_Vx V x) 0 ≤
    ENNReal.ofReal (54 * ((L : ℝ) ^ (4 * i))⁻¹ * st_nV i h V) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hR : ((L ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (pow_pos hL i).ne'
  have sm : ∀ S, ContDiff ℝ ∞ fun φ : st_Fld L N => (st_mon S φ x : ℂ) := fun S => (stA_mon_pol S x).1
  refine (sob_T_sum _ univ (F := fun S (φ : st_Fld L N) => V x S * (st_mon S φ x : ℂ)) (fun S => contDiff_const.mul (sm S)) 0).trans ?_
  have key : ∀ S ∈ (univ : Finset (sY_Idx 4)), norm_T (norm_Phi h ((L ^ i : ℕ) : ℝ≥0) P) (fun φ : st_Fld L N => V x S * (st_mon S φ x : ℂ)) 0 ≤
      ENNReal.ofReal (2 * (((L : ℝ) ^ (4 * i))⁻¹ * st_nV i h V)) := fun S _ => by
    rw [sd_T_csmul _ (sm S), ← ofReal_norm]
    refine (mul_le_mul' le_rfl (stA_mon_T hh hR hP x S)).trans ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := stA_coef_le (NNReal.coe_nonneg h) i V x S
    push_cast; linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, card_univ, sY_card, nsmul_eq_mul, show ((27 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 27 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem stA_ofReal_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : ENNReal.ofReal a * (1 + ENNReal.ofReal b) ^ k = ENNReal.ofReal (a * (1 + b) ^ k) := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one]

/-- The unit neighbourhood of a site of a block lies in `b^□`. -/
theorem stA_near_nb {i : ℕ} {b : st_Blk L N i} {x y : norm_Site 4 (L ^ N)} (hx : x ∈ st_bl b) (hy : ∀ k, |st_ctr x y k| ≤ 1) : y ∈ st_nb 15 b := by
  rw [st_bl, sob_mem_bl] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  have hR : (1 : ℤ) ≤ (L ^ i : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)
  refine ⟨fun k => n k + (y k - sob_pi (L ^ N) n k).valMinAbs, fun k => ?_, ?_⟩
  · have h1 := hn k
    have h2 := hy k
    rw [st_ctr] at h2
    have h3 : |(y k - sob_pi (L ^ N) n k).valMinAbs| ≤ 1 := by exact_mod_cast h2
    rw [abs_le] at h3
    simp only [sob_sh]; push_cast at h1 hR ⊢; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · funext k
    have : sob_pi (L ^ N) (fun k => n k + (y k - sob_pi (L ^ N) n k).valMinAbs) k = (n k : ZMod (L ^ N)) + (((y k - sob_pi (L ^ N) n k).valMinAbs : ℤ) : ZMod (L ^ N)) := by
      rw [sob_pi]; push_cast; rfl
    rw [this, ZMod.coe_valMinAbs]
    have : sob_pi (L ^ N) n k = (n k : ZMod (L ^ N)) := rfl
    rw [this]; ring

/-- `V_x` at all fields; `k = 4`, or `k = 2` without quartic term. -/
theorem stA_Vx_T_phi (V : st_Pot L N) {b : st_Blk L N i} {x} (hx : x ∈ st_bl b) {k : ℕ} (hk : mom_pol (k + 1) (st_Vx V x)) (φ) :
    norm_T (norm_Phi h ((L ^ i : ℕ) : ℝ≥0) P) (st_Vx V x) φ ≤
    ENNReal.ofReal (54 * ((L : ℝ) ^ (4 * i))⁻¹ * st_nV i h V * (1 + norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 15 b) φ) ^ k) := by
  have hd : norm_Dep (st_Vx V x) (st_nb 15 b) := fun φ ψ e => (stA_Vx_reg V x).dep φ ψ fun y hy => e y (stA_near_nb hh hP hx hy)
  refine (norm_poly_Y h _ P hk.1 hk.2 hd φ).trans ((mul_le_mul' (stA_Vx_T hh hP i V x) le_rfl).trans ?_)
  have := stA_nV_nonneg i h V
  rw [stA_ofReal_pow hh hP (by positivity) (apply_nonneg _ _)]
theorem stA_Vb_T_phi (hi : i ≤ N) (V : st_Pot L N) (b : st_Blk L N i) {k : ℕ} (hk : ∀ x, mom_pol (k + 1) (st_Vx V x)) (φ) :
    norm_T (norm_Phi h ((L ^ i : ℕ) : ℝ≥0) P) (st_Vb V b) φ ≤
    ENNReal.ofReal (54 * st_nV i h V * (1 + norm_PhiY h ((L ^ i : ℕ) : ℝ≥0) P (st_nb 15 b) φ) ^ k) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : st_Vb V b = fun φ => ∑ x ∈ st_bl b, st_Vx V x φ := by funext φ; simp [st_Vb, st_VX, Finset.sum_apply]
  rw [e]
  refine (sob_T_sum _ _ (fun x => (stA_Vx_pol V x).1) φ).trans ((sum_le_sum fun x hx => stA_Vx_T_phi hh hP i V hx (hk x) φ).trans ?_)
  have hc : (st_bl b).card = (L ^ i) ^ 4 := sob_bl_card (Nat.pow_le_pow_right hL hi) _
  rw [sum_const, hc, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : (L : ℝ) ≠ 0 := hL'.ne'
  push_cast; field_simp; ring
end pot

/-- **Spec1j**, constant `54`. -/
theorem st_1j : Spec1j := fun P Nc k₀ => by
  refine ⟨1, one_pos, fun κ _ => ⟨54, by norm_num, 0, fun L _ l₀ Cp c => ⟨1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos, fun E hE => ?_⟩⟩⟩⟩⟩
  have hO := hE.1
  have hP : 2 ≤ E.q.P := by have := hO.hP; omega
  have hj : E.j + 1 ≤ E.N := hO.sc.hj.le
  have hL : 0 < E.L := NeZero.pos E.L
  have hR : ∀ i, ((E.L ^ i : ℕ) : ℝ≥0) ≠ 0 := fun i => by exact_mod_cast (pow_pos hL i).ne'
  intro s
  have h1 := (st_H_pos hO s).1.ne'
  have h2 := (st_H_pos hO s).2.ne'
  refine ⟨fun x S => ⟨?_, ?_⟩, fun A φ => ⟨fun b x hx => ?_, fun b x hx => ?_, fun b => ?_, fun b => ?_, fun h4 => ⟨fun b => ?_, fun b => ?_⟩⟩⟩
  · refine (stA_mon_T h1 (hR _) hP x S).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (E.H s : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ E.j) ^ sY_dif S := by positivity
    push_cast; rw [mul_div_assoc]; linarith
  · refine (stA_mon_T h2 (hR _) hP x S).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (E.Hp s : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ (E.j + 1)) ^ sY_dif S := by positivity
    push_cast; rw [mul_div_assoc]; linarith
  · exact stA_Vx_T_phi h1 hP E.j A hx (stA_Vx_pol A x) φ
  · exact stA_Vx_T_phi h2 hP (E.j + 1) A hx (stA_Vx_pol A x) φ
  · exact stA_Vb_T_phi h1 hP E.j (by omega) A b (stA_Vx_pol A) φ
  · exact stA_Vb_T_phi h2 hP (E.j + 1) hj A b (stA_Vx_pol A) φ
  · exact stA_Vb_T_phi h1 hP E.j (by omega) A b (fun x => stA_Vx_pol3 A x (h4 x)) φ
  · exact stA_Vb_T_phi h2 hP (E.j + 1) hj A b (fun x => stA_Vx_pol3 A x (h4 x)) φ
end Rg
