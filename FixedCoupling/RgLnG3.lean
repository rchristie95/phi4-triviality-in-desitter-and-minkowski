import FixedCoupling.RgLnG2
/-!
Package S4a, Lemma 8 of `laststep.md`: the logarithm. If `DL = G DF` with `F G = 1` and `‖F - 1‖ ≤ κ < 1`, then `‖L‖ ≤ κ/(1-κ)` provided this
holds for the value `L(χ)`. And the logarithm in the Banach algebra `C(K, ℂ)`.
-/
open Finset Filter Topology
open scoped Nat ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- The product rule for a bilinear map of norm `≤ 1`. -/
lemma ln_bil {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (b : R →ₗ[ℝ] W →ₗ[ℝ] W)
    (hb : ∀ a l, ‖b a l‖ ≤ 1 * ‖a‖ * ‖l‖) {f : V → R} {g : V → W} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : V) :
    ‖iteratedFDeriv ℝ n (fun y => b (f y) (g y)) x‖ ≤
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ :=
  (b.mkContinuous₂ 1 hb).norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x le_rfl (b.mkContinuous₂_norm_le zero_le_one hb)

/-- `(a, l) ↦ a l`. -/
noncomputable def ln_B (V R : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedCommRing R] [NormedAlgebra ℝ R] :
    R →ₗ[ℝ] (V →L[ℝ] R) →ₗ[ℝ] (V →L[ℝ] R) :=
  LinearMap.mk₂ ℝ (fun a l => (ContinuousLinearMap.mul ℝ R a).comp l) (fun a b l => by ext v; simp [add_mul]) (fun c a l => by ext v; simp)
    (fun a l l' => by ext v; simp [mul_add]) (fun c a l => by ext v; simp)

lemma ln_B_apply (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (a : R) (l : V →L[ℝ] R) (v : V) : ln_B V R a l v = a * l v := rfl

lemma ln_B_norm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (a : R) (l : V →L[ℝ] R) : ‖ln_B V R a l‖ ≤ 1 * ‖a‖ * ‖l‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ln_B_apply, one_mul, mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (l.le_opNorm v) (norm_nonneg _))

/-- The recursion for the derivatives of a logarithm. -/
theorem ln_D_log_succ (p : Seminorm ℝ E) {L G F : E → R} (hL : ContDiff ℝ ∞ L) (hG : ContDiff ℝ ∞ G) (hF : ContDiff ℝ ∞ F) {w : E}
    (h : ∀ᶠ ψ in 𝓝 w, ∀ v, fderiv ℝ L ψ v = G ψ * fderiv ℝ F ψ v) (n : ℕ) :
    norm_D p L (n + 1) w ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ≥0∞) * norm_D p G i w * norm_D p F (n - i + 1) w := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  refine norm_D_le_of_pull (hL.of_le (hi _)) fun f hf => ?_
  set V := PiLp 1 (fun _ : Fin (n + 1) => ℝ)
  set l : V → R := fun x => L (w + norm_L f x) with hl
  set g : V → R := fun x => G (w + norm_L f x) with hg
  set k : V → R := fun x => F (w + norm_L f x) with hk
  have hks : ContDiff ℝ ∞ k := by fun_prop
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hch : ∀ (H : E → R), ContDiff ℝ ∞ H → ∀ x v, fderiv ℝ (fun x : V => H (w + norm_L f x)) x v = fderiv ℝ H (w + norm_L f x) (norm_L f v) := by
    intro H hH x v
    have h1 : HasFDerivAt (fun x : V => w + norm_L f x) (norm_L f) x := (norm_L f).hasFDerivAt.const_add w
    have h2 := (hH.differentiable (by simp) (w + norm_L f x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun x : V => H (w + norm_L f x)) x = (fderiv ℝ H (w + norm_L f x)).comp (norm_L f) := h2.fderiv
    rw [h3]; rfl
  have hfd : fderiv ℝ l =ᶠ[𝓝 0] fun x => ln_B V R (g x) (fderiv ℝ k x) := by
    have hc : Tendsto (fun x : V => w + norm_L f x) (𝓝 0) (𝓝 w) := by
      have : Continuous fun x : V => w + norm_L f x := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually h] with x hx
    ext v
    rw [ln_B_apply, hl, hk, hch L hL, hch F hF, hx]
  have h1 := ln_bil (ln_B V R) (ln_B_norm V) (hgs.of_le (hi n))
    (hks.fderiv_right (m := n) (by exact_mod_cast le_top)) 0
  rw [← ofReal_norm, ← norm_iteratedFDeriv_fderiv]
  change ENNReal.ofReal ‖iteratedFDeriv ℝ n (fderiv ℝ l) 0‖ ≤ _
  rw [(hfd.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_iteratedFDeriv_fderiv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm]
  gcongr
  · exact norm_pull_le p G (hG.of_le (hi _)) w f hf
  · exact norm_pull_le p F (hF.of_le (hi _)) w f hf

theorem ln_A_log_succ (p : Seminorm ℝ E) {L G F : E → R} (hL : ContDiff ℝ ∞ L) (hG : ContDiff ℝ ∞ G) (hF : ContDiff ℝ ∞ F) {w : E}
    (h : ∀ᶠ ψ in 𝓝 w, ∀ v, fderiv ℝ L ψ v = G ψ * fderiv ℝ F ψ v) (n : ℕ) :
    norm_A p L (n + 1) w ≤ ∑ i ∈ range (n + 1), norm_A p G i w * norm_A p F (n - i + 1) w := by
  have h0 := ln_D_log_succ p hL hG hF h n
  rw [norm_A]
  refine (mul_le_mul_right h0 _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have hc : (n.choose i : ℝ≥0∞) * i ! * (n - i)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [norm_D_eq p _ i, norm_D_eq p _ (n - i + 1), Nat.factorial_succ (n - i)]
  have h1 : ((n - i + 1 : ℕ) : ℝ≥0∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : n - i + 1 ≤ n + 1)
  calc _ = ((n + 1)! : ℝ≥0∞)⁻¹ * (((n.choose i : ℝ≥0∞) * i ! * (n - i)!) * ((n - i + 1 : ℕ) : ℝ≥0∞)) * (norm_A p G i w * norm_A p F (n - i + 1) w) := by
        push_cast; ring
    _ ≤ ((n + 1)! : ℝ≥0∞)⁻¹ * ((n ! : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)) * (norm_A p G i w * norm_A p F (n - i + 1) w) := by rw [hc]; gcongr
    _ = _ := by
        have : (n ! : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) = ((n + 1)! : ℝ≥0∞) := by rw [Nat.factorial_succ]; push_cast; ring
        rw [this, ENNReal.inv_mul_cancel (norm_fact_ne _) (ENNReal.natCast_ne_top _), one_mul]

/-- The Taylor norm of a logarithm. -/
theorem ln_T_log [FiniteDimensional ℝ E] [NormOneClass R] {U : Set E} (hU : IsOpen U) (p : Seminorm ℝ E) {χ : E} (hχ : χ ∈ U) {L G F : E → R}
    (hL : ContDiffOn ℝ ∞ L U) (hG : ContDiffOn ℝ ∞ G U) (hF : ContDiffOn ℝ ∞ F U) (h1 : ∀ ψ ∈ U, F ψ * G ψ = 1)
    (hd : ∀ ψ ∈ U, ∀ v, fderiv ℝ L ψ v = G ψ * fderiv ℝ F ψ v) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hT : norm_T p (fun x => F x - 1) χ ≤ ENNReal.ofReal κ) (hv : ‖L χ‖ ≤ ‖F χ - 1‖ / (1 - κ)) :
    norm_T p L χ ≤ ENNReal.ofReal (κ / (1 - κ)) := by
  have hF1 : ContDiffOn ℝ ∞ (fun x => F x - 1) U := hF.sub contDiffOn_const
  obtain ⟨L', l1, l2⟩ := ln_ext hU hL hχ
  obtain ⟨G', g1, g2⟩ := ln_ext hU hG hχ
  obtain ⟨F', f1, f2⟩ := ln_ext hU hF1 hχ
  have hinv := ln_T_inv hU p hχ hF hG h1 hκ hκ0 hT
  have hh : ∀ᶠ ψ in 𝓝 χ, ∀ v, fderiv ℝ L' ψ v = G' ψ * fderiv ℝ F' ψ v := by
    filter_upwards [l2.eventuallyEq_nhds, g2, f2.eventuallyEq_nhds, hU.mem_nhds hχ] with ψ a b c d v
    rw [a.fderiv_eq, b, c.fderiv_eq, hd ψ d v, fderiv_sub_const]
  have hrec : ∀ n, norm_A p L (n + 1) χ ≤ ∑ i ∈ range (n + 1), norm_A p G i χ * norm_A p (fun x => F x - 1) (n - i + 1) χ := fun n => by
    have := ln_A_log_succ p l1 g1 f1 hh n
    simpa only [ln_A_congr p l2, ln_A_congr p g2, ln_A_congr p f2] using this
  set b := ∑' n, norm_A p (fun x => F x - 1) (n + 1) χ with hb
  have h2 : ‖F χ - 1‖ₑ + b ≤ ENNReal.ofReal κ := by rw [hb]; exact (norm_T_eq_add p _ χ).symm.le.trans hT
  have h3 : ∑' n, norm_A p L (n + 1) χ ≤ norm_T p G χ * b := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => (sum_le_sum fun n _ => hrec n).trans ?_
    exact (ln_conv (fun i => norm_A p G i χ) (fun k => norm_A p (fun x => F x - 1) (k + 1) χ) N).trans (mul_le_mul_right (sum_le_tsum _) _)
  have hκ1 : 0 < 1 - κ := by linarith
  rw [norm_T_eq_add]
  calc _ ≤ ENNReal.ofReal (1 / (1 - κ)) * ‖F χ - 1‖ₑ + ENNReal.ofReal (1 / (1 - κ)) * b := by
        refine add_le_add ?_ (h3.trans (mul_le_mul_left hinv _))
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hv.trans (le_of_eq (by ring)))
    _ = ENNReal.ofReal (1 / (1 - κ)) * (‖F χ - 1‖ₑ + b) := by ring
    _ ≤ ENNReal.ofReal (1 / (1 - κ)) * ENNReal.ofReal κ := mul_le_mul_right h2 _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
end

section CK
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

open Classical in
/-- The pointwise logarithm in `C(K, ℂ)`. -/
noncomputable def ln_lg (f : C(K, ℂ)) : C(K, ℂ) := if h : ∀ k, f k ∈ Complex.slitPlane then ⟨fun k => Complex.log (f k), f.continuous.clog h⟩ else 0

lemma ln_slit {f : C(K, ℂ)} (h : ‖f - 1‖ < 1) (k : K) : f k ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one (z := f k - 1) ?_ |> fun h => by simpa using h
  exact ((f - 1).norm_coe_le_norm k).trans_lt h

lemma ln_lg_apply {f : C(K, ℂ)} (h : ‖f - 1‖ < 1) (k : K) : ln_lg f k = Complex.log (f k) := by
  rw [ln_lg, dite_eq_left (ln_slit h)]; rfl

lemma ln_exp_apply (f : C(K, ℂ)) (k : K) : NormedSpace.exp f k = Complex.exp (f k) := by
  have h1 := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ k : C(K, ℂ) →ₐ[ℂ] ℂ) (continuous_eval_const k) f
  rw [Complex.exp_eq_exp_ℂ]; exact h1

lemma ln_exp_lg {f : C(K, ℂ)} (h : ‖f - 1‖ < 1) : NormedSpace.exp (ln_lg f) = f := by
  ext k; rw [ln_exp_apply, ln_lg_apply h, Complex.exp_log (Complex.slitPlane_ne_zero (ln_slit h k))]

lemma ln_lg_exp {g : C(K, ℂ)} (h : ‖NormedSpace.exp g - 1‖ < 1) (hg : ‖g‖ < 2) : ln_lg (NormedSpace.exp g) = g := by
  ext k; rw [ln_lg_apply h, ln_exp_apply, Complex.log_exp]
  · have := (Complex.abs_im_le_norm (g k)).trans (g.norm_coe_le_norm k)
    have := (abs_le.1 this).1; linarith [Real.pi_gt_three]
  · have := (Complex.abs_im_le_norm (g k)).trans (g.norm_coe_le_norm k)
    have := (abs_le.1 this).2; linarith [Real.pi_gt_three]

lemma ln_lg_norm {f : C(K, ℂ)} {κ : ℝ} (hκ : κ < 1) (h : ‖f - 1‖ ≤ κ) : ‖ln_lg f‖ ≤ ‖f - 1‖ / (1 - κ) := by
  have h1 : 0 < 1 - κ := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
  have h2 := (f - 1).norm_coe_le_norm k
  have h3 : ‖f k - 1‖ ≤ κ := h2.trans h
  rw [ln_lg_apply (h.trans_lt hκ)]
  have h4 := Complex.norm_log_one_add_le (z := f k - 1) (h3.trans_lt hκ)
  rw [add_sub_cancel] at h4
  set t := ‖f k - 1‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have h5 : 0 < 1 - t := by linarith
  calc _ ≤ t ^ 2 * (1 - t)⁻¹ / 2 + t := h4
    _ ≤ t / (1 - t) := by
        rw [le_div_iff₀ h5]
        have : (t ^ 2 * (1 - t)⁻¹ / 2 + t) * (1 - t) = t ^ 2 / 2 + t * (1 - t) := by field_simp
        rw [this]; nlinarith
    _ ≤ ‖f - 1‖ / (1 - κ) := div_le_div₀ (norm_nonneg _) h2 h1 (by linarith)
end CK
end Rg
