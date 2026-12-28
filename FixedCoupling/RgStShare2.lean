import FixedCoupling.RgStSpecU
/-!
# Shared PROVED tools 2: germs at zero field, chain rule for one-parameter families, the Gaussian integral of a polynomial
* `st_T_germ_mul`: `‖FG‖_T(φ) ≤ ‖F‖ ‖G‖` for functions smooth at `φ` only. `norm_T_mul_le` is for globally smooth functions.
* `st_T_germ`: the Taylor norm depends on the germ.
* `st_Germ_ext`: a germ has a globally smooth, even extension depending on the same set. For `K/I^X`.
* `st_Germ_mul`, `st_Reg.germ`.
* `st_chain3`: derivative along the diagonal of an analytic function of three parameters. For 8j.
* `st_E_heat`: `E₊θF = e^{½Δ}F` on polynomials, with the truncation used in `st_heat`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem st_germ_cut {F : E → ℂ} {φ : E} (n : ℕ) (h : ContDiffAt ℝ n F φ) : ∃ F' : E → ℂ, ContDiff ℝ n F' ∧ F' =ᶠ[𝓝 φ] F := by
  obtain ⟨u, hu, hF⟩ := h.contDiffOn (m := n) le_rfl (by simp)
  try rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hu
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hu
  let χ : ContDiffBump φ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun x => (χ x : ℝ) • F x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ Metric.ball φ ε
    · exact χ.contDiffAt.smul ((hF.mono hb).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have h0 : (fun x => (χ x : ℝ) • F x) =ᶠ[𝓝 x] fun _ => 0 := by
        have : (Metric.closedBall φ (ε / 2))ᶜ ∈ 𝓝 x := Metric.isClosed_closedBall.isOpen_compl.mem_nhds (by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_le, not_lt] at hx ⊢; linarith)
        filter_upwards [this] with y hy
        rw [χ.zero_of_le_dist (by simpa using (le_of_lt (by simpa using hy)))]; simp
      exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq h0
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy]; simp
theorem st_germ_A {F G : E → ℂ} {φ : E} (p : Seminorm ℝ E) (h : F =ᶠ[𝓝 φ] G) (n : ℕ) : norm_A p F n φ = norm_A p G n φ := by
  unfold norm_A norm_D; rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
theorem st_T_germ_mul (p : Seminorm ℝ E) {F G : E → ℂ} {φ : E} (hF : ContDiffAt ℝ ∞ F φ) (hG : ContDiffAt ℝ ∞ G φ) :
    norm_T p (fun y => F y * G y) φ ≤ norm_T p F φ * norm_T p G φ := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  calc norm_T p (fun y => F y * G y) φ
      ≤ ∑' n, ∑ ij ∈ antidiagonal n, norm_A p F ij.1 φ * norm_A p G ij.2 φ := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        obtain ⟨F', a, a'⟩ := st_germ_cut n (hF.of_le (hi n))
        obtain ⟨G', b, b'⟩ := st_germ_cut n (hG.of_le (hi n))
        have := norm_A_mul_le p a b φ
        rw [st_germ_A p (F := fun y => F' y * G' y) (G := fun y => F y * G y) (a'.mul b')] at this
        simpa only [st_germ_A p a', st_germ_A p b'] using this
    _ = ∑' x : ℕ × ℕ, norm_A p F x.1 φ * norm_A p G x.2 φ := by
        rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun x : ℕ × ℕ => norm_A p F x.1 φ * norm_A p G x.2 φ),
          ENNReal.tsum_sigma']
        refine tsum_congr fun n => ?_
        rw [tsum_fintype]
        exact (Finset.sum_coe_sort (antidiagonal n) (fun ij => norm_A p F ij.1 φ * norm_A p G ij.2 φ)).symm
    _ = norm_T p F φ * norm_T p G φ := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rfl
theorem st_T_germ {F G : E → ℂ} {φ : E} (p : Seminorm ℝ E) (h : F =ᶠ[𝓝 φ] G) : norm_T p F φ = norm_T p G φ :=
  tsum_congr fun n => st_germ_A p h n
end

section germ
variable {L N : ℕ} [NeZero L] {Y : Set (norm_Site 4 (L ^ N))} {F G : st_Fn L N}
theorem st_Reg.germ (h : st_Reg F Y) : st_Germ F Y := ⟨Filter.Eventually.of_forall fun _ => h.smooth.contDiffAt, h.even, h.dep⟩
theorem st_Germ_mul (hF : st_Germ F Y) (hG : st_Germ G Y) : st_Germ (F * G) Y :=
  ⟨by filter_upwards [hF.smooth, hG.smooth] with φ a b using a.mul b, fun φ => by simp [hF.even φ, hG.even φ],
    fun φ ψ h => by simp [hF.dep φ ψ h, hG.dep φ ψ h]⟩
open Classical in
/-- **Extension of germs.** -/
theorem st_Germ_ext (h : st_Germ F Y) : ∃ F' : st_Fn L N, st_Reg F' Y ∧ F' =ᶠ[𝓝 0] F := by
  let P : st_Fld L N →L[ℝ] st_Fld L N := ContinuousLinearMap.pi fun x => if x ∈ Y then ContinuousLinearMap.proj x else 0
  have hP : ∀ φ x, P φ x = if x ∈ Y then φ x else 0 := fun φ x => by
    simp only [P, ContinuousLinearMap.coe_pi']; split_ifs <;> rfl
  have hPY : ∀ φ, F (P φ) = F φ := fun φ => h.dep _ _ fun x hx => by rw [hP, ite_eq_left hx]
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h.smooth
  -- an even cutoff, a function of `P φ`
  let E' := EuclideanSpace ℝ (norm_Site 4 (L ^ N))
  let ι : st_Fld L N ≃L[ℝ] E' := (EuclideanSpace.equiv _ ℝ).symm
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ φ : st_Fld L N, ‖ι φ‖ < δ → ‖φ‖ < ε := by
    have hc : ContinuousAt ι.symm 0 := ι.symm.continuous.continuousAt
    obtain ⟨δ, h1, h2⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨δ, h1, fun φ hφ => ?_⟩
    have := h2 (x := ι φ) (by simpa using hφ)
    simpa using this
  let χ : ContDiffBump (0 : E') := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ fun φ => (χ (ι (P φ)) : ℝ) := χ.contDiff.comp (ι.contDiff.comp P.contDiff)
  refine ⟨fun φ => (χ (ι (P φ)) : ℝ) • F φ, ⟨contDiff_iff_contDiffAt.2 fun φ => ?_, fun φ => ?_, fun φ ψ hY => ?_⟩, ?_⟩
  · by_cases hφ : ‖ι (P φ)‖ < δ
    · refine hχ.contDiffAt.smul ?_
      have h1 : ContDiffAt ℝ ∞ F (P φ) := hb _ (by simpa using hd _ hφ)
      have h2 : ContDiffAt ℝ ∞ (fun ψ => F (P ψ)) φ := ContDiffAt.comp φ h1 P.contDiff.contDiffAt
      simpa only [hPY] using h2
    · have h0 : (fun φ => (χ (ι (P φ)) : ℝ) • F φ) =ᶠ[𝓝 φ] fun _ => 0 := by
        have hc : ContinuousAt (fun φ => ‖ι (P φ)‖) φ := (ι.continuous.comp P.continuous).norm.continuousAt
        filter_upwards [hc.eventually (lt_mem_nhds (show δ / 2 < ‖ι (P φ)‖ by linarith))] with ψ hψ
        rw [χ.zero_of_le_dist (by simpa using hψ.le), zero_smul]
      exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq h0
  · simp only [h.even, map_neg]
    congr 1
    exact χ.neg _
  · have : P φ = P ψ := funext fun x => by rw [hP, hP]; split_ifs with hx; · exact hY x hx
                                           · rfl
    simp only [this, h.dep φ ψ hY]
  · have hc : Filter.Tendsto (fun φ => ι (P φ)) (𝓝 0) (𝓝 0) := by
      have : Filter.Tendsto (fun φ => ι (P φ)) (𝓝 0) (𝓝 (ι (P 0))) := (ι.continuous.comp P.continuous).tendsto 0
      rwa [map_zero, map_zero] at this
    filter_upwards [hc.eventually χ.eventuallyEq_one] with φ hφ
    rw [hφ]; simp
end germ

/-- The chain rule in the form used in 8j: `F(t₁,t₂,t₃) = K₊(V - t₁Q, t₂ K⁽²⁾(V, t₃k)/t₃)`. -/
theorem st_chain3 {F : (Fin 3 → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (h3 : ∀ᶠ t in 𝓝 (0:ℂ), F ![0, 0, t] = F 0) :
    HasDerivAt (fun t => F ![t, t, t]) (deriv (fun t => F ![t, 0, 0]) 0 + deriv (fun t => F ![0, t, 0]) 0) 0 := by
  have hd := hF.differentiableAt.hasFDerivAt
  have key : ∀ v : Fin 3 → ℂ, HasDerivAt (fun t : ℂ => F (t • v)) (fderiv ℂ F 0 v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by simpa using (hasDerivAt_id (0:ℂ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt (0:ℂ) (by simpa using hd) h1
  have e : ∀ (a b c t : ℂ), t • ![a, b, c] = ![t * a, t * b, t * c] := fun a b c t => by
    funext i; fin_cases i <;> simp
  have k1 := key ![1, 0, 0]
  have k2 := key ![0, 1, 0]
  have k3 := key ![0, 0, 1]
  have k := key ![1, 1, 1]
  simp only [e, mul_one, mul_zero] at k1 k2 k3 k
  have k30 : fderiv ℂ F 0 ![0, 0, 1] = 0 :=
    k3.unique ((hasDerivAt_const (0:ℂ) (F 0)).congr_of_eventuallyEq h3)
  rw [k1.deriv, k2.deriv]
  convert k using 1
  rw [show (![1, 1, 1] : Fin 3 → ℂ) = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] by funext i; fin_cases i <;> simp, map_add, map_add, k30, add_zero]

section heat
variable {L N : ℕ} [NeZero L]
/-- **`E₊θF = e^{½Δ_Γ}F`** for polynomials of degree at most 19: the first half of 1d. The ten terms of `st_heat` are enough. -/
theorem st_E_heat {Γ : st_Cov L N} (hΓ : Γ.PosSemidef) {F : st_Fn L N} (hF : mom_pol 20 F) : st_E Γ F = st_heat (1 / 2) Γ F := by
  funext φ
  rw [st_E, mom_heat hΓ hF φ, st_heat, mom_eDl, mom_eDl]
  refine (sum_subset (range_mono (by norm_num)) fun m _ hm => ?_).symm
  have h1 : 10 ≤ m := by simpa using hm
  rw [mom_Dl_iter_zero hΓ m ⟨hF.1, norm_deriv_zero hF.2 _ (by omega)⟩, Pi.zero_apply, smul_zero]
end heat
end Rg
