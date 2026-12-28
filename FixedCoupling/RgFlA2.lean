import FixedCoupling.RgFlA1
import FixedCoupling.RgStD9b
import FixedCoupling.RgStH2c
import FixedCoupling.RgFlDef
/-!
# Package STEPOK, part 2: `Q` along a line of potentials

* `flA_Qan`: `t ↦ Q(V₀ + t v, K)` is holomorphic (`stH_8a`).
* `flA_Qquad`: `‖Q(V,K) - Q(V₀,K) - D_V Q(V₀,K)[V-V₀]‖ ≤ 12 C M (e g)⁻² ‖V-V₀‖²` for `‖K‖ ≤ M`.
-/
open Finset MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx
variable {E : st_Env}

theorem flA_Qan (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (V₀ v : E.Pot) {K : E.Act} (hK : st_Adm K) (x S) :
    Differentiable ℂ fun t : ℂ => st_Q E.w (V₀ + t • v) K x S := by
  obtain ⟨-, u, -⟩ := stH_8a h1g h2a h2e E hE (n := 1) (O := Set.univ) (V := fun z => V₀ + z 0 • v) (K := fun _ => K) isOpen_univ
    (fun _ _ => hK.smooth) (fun x S => by
      have : AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => z 0) Set.univ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticOnNhd _
      exact analyticOnNhd_const.add (this.mul analyticOnNhd_const)) (fun _ _ _ _ _ => analyticOnNhd_const)
  have h1 : Differentiable ℂ fun z : Fin 1 → ℂ => st_Vh E.w (V₀ + z 0 • v) K x S := fun z => ((u x S) z trivial).differentiableAt
  have h2 : Differentiable ℂ fun t : ℂ => st_Vh E.w (V₀ + t • v) K x S :=
    h1.comp (g := fun z : Fin 1 → ℂ => st_Vh E.w (V₀ + z 0 • v) K x S) (f := fun t : ℂ => fun _ : Fin 1 => t) (by fun_prop)
  have e : (fun t : ℂ => st_Q E.w (V₀ + t • v) K x S) = fun t => (V₀ x S + t * v x S) - st_Vh E.w (V₀ + t • v) K x S := by
    funext t; simp [st_Vh]
  rw [e]
  exact ((differentiable_const _).add (differentiable_id.mul_const _)).sub h2

/-- `D_V Q(V₀,K)[v]`. -/
noncomputable def flA_dQ (E : st_Env) (V₀ v : E.Pot) (K : E.Act) : E.Pot := fun x S => deriv (fun t : ℂ => st_Q E.w (V₀ + t • v) K x S) 0

theorem flA_Qquad (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (H : stD_H E C) {V V₀ : E.Pot}
    (hV : st_DB E.j E.g E.B E.Cp V) (h0 : st_DB E.j E.g E.B E.Cp V₀) {K : E.Act} (hK : st_Adm K) {M : ℝ} (hM : 0 ≤ M)
    (hKM : st_nK E.q 1 E.g K ≤ ENNReal.ofReal M) :
    E.nv false (st_Q E.w V K - st_Q E.w V₀ K - flA_dQ E V₀ (V - V₀) K) ≤ 12 * C * M / (E.e * E.g) ^ 2 * E.nv false (V - V₀) ^ 2 := by
  have hg := hE.g0
  have he := hE.e0
  have l2 := (stD_l0 hE).2.1
  set v := V - V₀ with hv
  set r := E.e * E.g with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := by rw [hr]; nlinarith [hE.e1, hE.g1]
  have C0 : 0 < C := by linarith
  -- for every `d > ‖v‖`
  have key : ∀ d : ℝ, E.nv false v < d → E.nv false (st_Q E.w V K - st_Q E.w V₀ K - flA_dQ E V₀ v K) ≤ 12 * C * M / r ^ 2 * d ^ 2 := by
    intro d hd
    have d0 : 0 < d := (stD_nV_nonneg _ _ _).trans_lt hd
    have hb : ∀ z ∈ ball (0 : ℂ) (r / d), st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) (V₀ + z • v) := fun z hz => by
      refine ⟨V₀, h0, ?_⟩
      rw [add_sub_cancel_left, stD_nV_smul]
      have hz' : ‖z‖ < r / d := by simpa using hz
      calc _ ≤ r / d * d := mul_le_mul hz'.le hd.le (stD_nV_nonneg _ _ _) (by positivity)
        _ = r := by field_simp
    have hbd : ∀ x S, ∀ z ∈ ball (0 : ℂ) (r / d), ‖(st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S‖ ≤ C * M := fun x S z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg _ _ l2.le S)]
      exact (stD_coef E.j l2.le _ x S).trans (H.Q _ (hb z hz) K hK M hM hKM).1
    have hdf : ∀ x S, Differentiable ℂ fun z : ℂ => (st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S := fun x S =>
      (flA_Qan h1g h2a h2e hE V₀ v hK x S).const_mul _
    have hde : ∀ x S, deriv (fun z : ℂ => (st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w (V₀ + z • v) K x S) 0 =
        (st_w E.L E.j (E.H false) S : ℂ) * flA_dQ E V₀ v K x S := fun x S => deriv_const_mul _ (flA_Qan h1g h2a h2e hE V₀ v hK x S 0)
    have e1 : V₀ + (1 : ℂ) • v = V := by rw [one_smul, hv]; abel
    have e0 : V₀ + (0 : ℂ) • v = V₀ := by rw [zero_smul, add_zero]
    have hr2 : r / (2 * d) < r / d := by gcongr; linarith
    have hr3 : 0 < r / (2 * d) := by positivity
    rcases le_or_gt d (r / 2) with hd2 | hd2
    · refine stD_nV_le l2.le (by positivity) fun x S => ?_
      have h1 := flA_taylor (r := r / (2 * d)) (by rw [le_div_iff₀ (by positivity)]; linarith) hr2 (hdf x S).differentiableOn (hbd x S)
      simp only [hde, e1, e0] at h1
      calc _ = ‖(st_w E.L E.j (E.H false) S : ℂ) * (st_Q E.w V K - st_Q E.w V₀ K - flA_dQ E V₀ v K) x S‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg _ _ l2.le S)]
        _ = ‖(st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w V K x S - (st_w E.L E.j (E.H false) S : ℂ) * st_Q E.w V₀ K x S -
              (st_w E.L E.j (E.H false) S : ℂ) * flA_dQ E V₀ v K x S‖ := by congr 1; simp only [Pi.sub_apply]; ring
        _ ≤ _ := h1
        _ = _ := by field_simp; ring
    · have h1 := (H.Q V (stD_DBc_self hE hV) K hK M hM hKM).2.1 V₀ (stD_DBc_self hE h0)
      have h2 : E.nv false (flA_dQ E V₀ v K) ≤ C * M / (r / (2 * d)) := by
        refine stD_nV_le l2.le (by positivity) fun x S => ?_
        have h3 := flA_cauchy hr3 hr2 (hdf x S).differentiableOn (hbd x S)
        rw [hde, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stD_w_nonneg _ _ l2.le S)] at h3
        exact h3
      refine (stD_nV_sub _ _ _ _).trans ((add_le_add h1 h2).trans ?_)
      have h4 : C * M * E.nv false (V - V₀) ≤ C * M * d := by gcongr
      have h5 : 1 ≤ 2 * d / r := by rw [le_div_iff₀ r0]; linarith
      have h6 : d ≤ d / r := by rw [le_div_iff₀ r0]; nlinarith
      have h7 : 0 ≤ C * M := by positivity
      have h8 : 0 ≤ d / r := by positivity
      calc _ ≤ C * M * (d / r) + 2 * (C * M) * (d / r) := by
            refine add_le_add (h4.trans (by gcongr)) (le_of_eq ?_)
            field_simp
        _ = 3 * (C * M) * (d / r) * 1 := by ring
        _ ≤ 3 * (C * M) * (d / r) * (2 * d / r) := by gcongr
        _ = 6 * (C * M) * (d / r) ^ 2 := by ring
        _ ≤ 12 * (C * M) * (d / r) ^ 2 := by gcongr; norm_num
        _ = _ := by field_simp
  have hc : Filter.Tendsto (fun d : ℝ => 12 * C * M / r ^ 2 * d ^ 2) (𝓝[>] (E.nv false v)) (𝓝 (12 * C * M / r ^ 2 * E.nv false v ^ 2)) := by
    have : Continuous fun d : ℝ => 12 * C * M / r ^ 2 * d ^ 2 := by fun_prop
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun d hd => key d hd)
end Rg
