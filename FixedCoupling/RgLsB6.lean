import FixedCoupling.RgLsB5
import FixedCoupling.RgLnG2
import FixedCoupling.RgNorm8
/-!
Package S4b (second half), part 6: derivatives of a function that depends on the fields near `Y` only, in directions that are controlled near `Y` only.
-/
open Finset Filter Topology
open scoped Nat ContDiff NNReal
namespace Rg

section quot
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- `norm_deriv_quot` for a function that is smooth on an open set only. -/
theorem lsB_quot {F : E → ℝ} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {χ : E} (hχ : χ ∈ U) {W : Submodule ℝ E}
    (hW : ∀ ψ, ∀ w ∈ W, F (ψ + w) = F ψ) {n : ℕ} (f w : Fin n → E) (hw : ∀ i, w i ∈ W) :
    iteratedFDeriv ℝ n F χ (fun i => f i + w i) = iteratedFDeriv ℝ n F χ f := by
  obtain ⟨F', h1, h2⟩ := ln_ext hU hF hχ
  have hi : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [← (h2.iteratedFDeriv ℝ n).eq_of_nhds]
  have a1 := norm_pull_apply F' (h1.of_le hi) χ (fun i => f i + w i) fun i => PiLp.single 1 i (1 : ℝ)
  have a2 := norm_pull_apply F' (h1.of_le hi) χ f fun i => PiLp.single 1 i (1 : ℝ)
  simp only [norm_L_single] at a1 a2
  rw [← a1, ← a2]
  have ht : ∀ g : Fin n → E, Tendsto (fun x : PiLp 1 (fun _ : Fin n => ℝ) => χ + norm_L g x) (𝓝 0) (𝓝 χ) := fun g => by
    have : Continuous fun x : PiLp 1 (fun _ : Fin n => ℝ) => χ + norm_L g x := by fun_prop
    simpa using this.tendsto 0
  have h3 : (fun x => F' (χ + norm_L (fun i => f i + w i) x)) =ᶠ[𝓝 0] fun x => F' (χ + norm_L f x) := by
    filter_upwards [(ht fun i => f i + w i).eventually h2, (ht f).eventually h2] with x hx hx'
    rw [hx, hx']
    have : χ + norm_L (fun i => f i + w i) x = (χ + norm_L f x) + ∑ i, x i • w i := by
      simp only [norm_L_apply, smul_add, Finset.sum_add_distrib]; abel
    rw [this]
    exact hW _ _ (W.sum_mem fun i _ => W.smul_mem _ (hw i))
  rw [(h3.iteratedFDeriv ℝ n).eq_of_nhds]
end quot

variable {L N j : ℕ} [NeZero L]

lemma lsB_N_add {k m : ℕ} (hj : j ≤ N) {Y : Finset (st_Blk L N j)} {x y : norm_Site 4 (L ^ N)} (hx : lsB_N k Y x) (h : cov_len (y - x) ≤ m * L ^ j) : lsB_N (k + m) Y y := by
  obtain ⟨b, hb, h1⟩ := hx
  exact ⟨b, hb, crT_box_trans h1 (lsB_far hj h)⟩
lemma lsB_len_pr (P : ℕ) (k : Fin 4 → ℤ) (hk : ∀ i, |k i| ≤ P) : cov_len (mom_pr (L ^ N) k) ≤ 4 * P := by
  refine (lsB_len_pi (n := L ^ N) k).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin 4)), (k i).natAbs ≤ P := fun i _ => by have := hk i; zify; exact this
  refine (sum_le_sum this).trans ?_
  simp
lemma lsB_sh_le (l : List (Fin 4 × Bool)) (i : Fin 4) : |mom_sh l i| ≤ l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [mom_sh_cons, Pi.add_apply, List.length_cons]; push_cast
    have := mom_st_le e i
    exact (abs_add_le _ _).trans (by linarith)

/-- Localisation of a direction near `Y`. -/
theorem lsB_loc (hj : j ≤ N) (P : ℕ) (Y : Finset (st_Blk L N j)) : ∃ η : norm_Site 4 (L ^ N) → ℝ, (∀ x ∈ norm_nbU (st_nb 1) Y, η x = 1) ∧
    ∀ (f : norm_Site 4 (L ^ N) → ℝ) (Mh : ℝ), 0 ≤ Mh →
      (∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) x, lsB_N (20 * P + 1) Y x → ((L:ℝ) ^ j) ^ n * |norm_diffs w f x| ≤ Mh) →
      ∀ h : ℝ, 0 < h → norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P (η * f) ≤ 4 ^ P * (Mh / h) := by
  have hl : 1 ≤ L ^ j := Nat.one_le_pow _ _ (NeZero.pos L)
  have hS : ((L ^ j : ℕ) : ℝ) = (L:ℝ) ^ j := by push_cast; rfl
  have S0 : (0:ℝ) < (L:ℝ) ^ j := by rw [← hS]; exact_mod_cast hl
  obtain ⟨η, h1, h2, h3⟩ := lsB_cutoff (M := L ^ N) P hl {x | lsB_N (4 * P + 1) Y x}
  have hc : ∀ {x y : norm_Site 4 (L ^ N)}, (cov_len (y - x) : ℝ) ≤ 4 * P * (L ^ j : ℕ) → cov_len (y - x) ≤ (4 * P) * L ^ j := fun h => by exact_mod_cast h
  refine ⟨η, fun x hx => h1 x fun y hy => ?_, fun f Mh hM hf h h0 => ?_⟩
  · obtain ⟨b, hb, hx⟩ := hx
    have : lsB_N (1 + 4 * P) Y y := lsB_N_add hj ⟨b, hb, (st_mem_nb hj 1).1 hx⟩ (hc hy)
    rwa [add_comm] at this
  have hs : ∀ l : List (Fin 4 × Bool), l.length ≤ P → ∀ y, mom_D l η y ≠ 0 → lsB_N (20 * P + 1) Y (y + mom_pr _ (mom_sh l)) := fun l hl' y hy => by
    obtain ⟨k, hk, hu⟩ := mom_D_supp l η y hy
    have h4 : ∃ z, (cov_len (z - (y + mom_pr _ (mom_sh l) - mom_pr _ k)) : ℝ) ≤ 4 * P * (L ^ j : ℕ) ∧ lsB_N (4 * P + 1) Y z := by
      by_contra hcon; push Not at hcon
      exact hu (h2 _ fun z hz => hcon z hz)
    obtain ⟨z, hz, hz'⟩ := h4
    have h5 := lsB_N_add hj hz' (by rw [lsB_len_symm]; exact hc hz)
    have h6 : cov_len ((y + mom_pr (L ^ N) (mom_sh l)) - (y + mom_pr _ (mom_sh l) - mom_pr _ k)) ≤ 4 * P * L ^ j := by
      rw [sub_sub_cancel]
      refine (lsB_len_pr P k fun i => (hk i).trans (by exact_mod_cast hl')).trans (Nat.le_mul_of_pos_right _ hl)
    have h7 := lsB_N_add hj h5 h6
    obtain ⟨b, hb, hbb⟩ := h7
    exact ⟨b, hb, bnd_box_mono (by omega) _ hbb⟩
  have hh : h.toNNReal ≠ 0 := by simpa using h0
  refine (norm_Phi_le_iff hh _ (by positivity)).2 fun q hq w x => ?_
  rw [Real.coe_toNNReal _ h0.le, NNReal.coe_natCast, hS, mom_diffs_eq]
  have h8 := mom_leib (List.ofFn w) η f ((L:ℝ) ^ j)⁻¹ (2 ^ P * Mh) (fun l₁ l₂ hl y => by
    rw [List.length_ofFn] at hl
    by_cases hz : mom_D l₁ η y = 0
    · rw [hz, abs_zero, zero_mul]; positivity
    · have a1 := h3 l₁ (by omega) y
      have a2 := hf l₂.length (by omega) l₂.get _ (hs l₁ (by omega) y hz)
      rw [mom_diffs_eq, List.ofFn_get] at a2
      rw [hS] at a1
      rw [pow_add, inv_pow, inv_pow]
      have b1 : |mom_D l₁ η y| ≤ 2 ^ P * (((L:ℝ) ^ j) ^ l₁.length)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact a1
      have b2 : |mom_D l₂ f (y + mom_pr _ (mom_sh l₁))| ≤ Mh * (((L:ℝ) ^ j) ^ l₂.length)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact a2
      calc _ ≤ _ := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        _ = _ := by ring) x
  rw [List.length_ofFn] at h8
  have h9 : (2:ℝ) ^ q ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hq
  calc _ ≤ ((L:ℝ) ^ j) ^ q * (2 ^ q * (2 ^ P * Mh) * ((L:ℝ) ^ j)⁻¹ ^ q) := by gcongr
    _ = 2 ^ q * (2 ^ P * Mh) := by rw [inv_pow]; field_simp
    _ ≤ 2 ^ P * (2 ^ P * Mh) := by gcongr
    _ = _ := by rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp

/-- **Derivatives in locally controlled directions.** -/
theorem lsB_der (hj : j ≤ N) (P : ℕ) {Y : Finset (st_Blk L N j)} {F : (norm_Site 4 (L ^ N) → ℝ) → ℝ} {U : Set (norm_Site 4 (L ^ N) → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hD : norm_Dep F (norm_nbU (st_nb 1) Y)) {χ} (hχ : χ ∈ U) {h b : ℝ} (h0 : 0 < h) (b0 : 0 ≤ b)
    (hT : norm_T (norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P) F χ ≤ ENNReal.ofReal b) {n : ℕ} (v : Fin n → norm_Site 4 (L ^ N) → ℝ) (Mh : Fin n → ℝ) (hM : ∀ i, 0 ≤ Mh i)
    (hv : ∀ i, ∀ q ≤ P, ∀ (w : Fin q → Fin 4 × Bool) x, lsB_N (20 * P + 1) Y x → ((L:ℝ) ^ j) ^ q * |norm_diffs w (v i) x| ≤ Mh i) :
    |iteratedFDeriv ℝ n F χ v| ≤ n ! * b * ∏ i, (4 ^ P * (Mh i / h)) := by
  obtain ⟨η, h1, h2⟩ := lsB_loc hj P Y
  have e : iteratedFDeriv ℝ n F χ v = iteratedFDeriv ℝ n F χ fun i => η * v i := by
    rw [← lsB_quot hU hF hχ (norm_Dep_van hD) (fun i => η * v i) (fun i => v i - η * v i) fun i x hx => by simp [h1 x hx]]
    congr 1; funext i; abel
  set p := norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P (d := 4) (M := L ^ N)
  have h3 : norm_D p F n χ ≤ ENNReal.ofReal (n ! * b) := by
    rw [norm_D_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_right ((norm_A_le_T p F n χ).trans hT) _
  have h4 := norm_apply_le p F χ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) (fun i => η * v i) (fun i => 4 ^ P * (Mh i / h)) fun i => h2 _ _ (hM i) (hv i) h h0
  rw [e, ← Real.norm_eq_abs]
  refine h4.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => by have := hM i; positivity)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
end Rg
