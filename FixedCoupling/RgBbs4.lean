import FixedCoupling.RgBbs3

/-!
# Flow near a non-hyperbolic fixed point, part 4: the theorem quoted from arXiv 1211.2477

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, "What the flow theorem says, and what it needs" (Theorem 1.4 of the source, with (fdom), (A3), (fbd)), and Lemma
`lem:Vdecides`.

**`bbs_flow_theorem`.** Let `R < a_* (1 - 2κ)`, `a_* < a`, `0 < b < 1`. There is `H_*`, and for `H ≥ H_*` a `g_* > 0`, such that for all data with
`0 < g_0 ≤ g_*` there is a flow with `K_0 = 0`, first coordinate `g_0`, `z_∞ = μ_∞ = 0`, for which (fbd) holds:
`‖K_j - K̄_j‖ ≤ b (a - a_*) χ_j ḡ_j³` and the bounds on `V_j` with `b H`; also `‖K̄_j‖ ≤ a_* χ_j ḡ_j³`. It is the only flow with `K_0 = 0`, first
coordinate `g_0` and the bounds on `V_j` in (fdom) with `H`: nothing is assumed about `K_j`, and this is Lemma `lem:Vdecides` including its last step.
`H_*` depends on `B, c, N, T, Λ, γ, M, a, b` only and `g_*` on these, `R, κ, a_*` and `H`; not on the Banach spaces, the maps, `j_Ω` or `g_0`.

Hypotheses, compared with the text:
* (A1) `flow_A1`: `0 ≤ β_j ≤ B χ_j`, `β_j ≥ c` for `j ≤ j_Ω` outside at most `N` scales. The text proves this in "(A1)" (with `β_j ≤ C d_j` and `|j_Ω - j_m| ≤ C`).
* (A2) `|θ_j|, |η_j|, |ξ_j|, |π_j| ≤ T χ_j`: text "(A2) and the third-order error". `Λ = L² ≥ 4`, `γ = 1/3`.
* (A3) `bbs_A3a` (values, first derivatives) and `bbs_A3bd` (second derivatives; needed for the derivative in `g_0` only): Fréchet derivatives
  within `D_j`. The bounds are those of the display (A3) for `n + m ≤ 2`. Third derivatives and continuity of the derivatives are not needed.
  `bbs_A3a.lip`: (A3) gives `bbs_Lip`, the hypothesis of the theorem; `bbs_taylor`: Taylor's formula from the second derivatives.
* the triangular flow `V̄` exists: `bbs_Data_exists`.

Differences from the text: `H_*` may depend on `b` (the text does not say; for `lem:Vdecides` and `lem:crcont` `b` is fixed). `0 ≤ R`, `0 < a_*` are
written out. The source's statement on derivatives in `g_0` is in `RgBbs6`, `RgBbs7`.
-/

open Finset Filter Topology

namespace Rg

/-! ### (A3) with derivatives -/

section A3
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable {J : ℕ∞} {g zb mb : ℕ → ℝ} {a H R κ M : ℝ}

/-- (A3), values and first derivatives. `ψ', ρ'` are Fréchet derivatives within `D_j`. -/
structure bbs_A3a (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H R κ M : ℝ)
    (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (ψ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] E (j + 1)))
    (ρ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) : Prop where
  dpsi : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j,
    HasFDerivWithinAt (ψ j) (ψ' j p) (bbs_Dom J g zb mb a H j) p
  drho : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j,
    HasFDerivWithinAt (ρ j) (ρ' j p) (bbs_Dom J g zb mb a H j) p
  psi0 : ∀ j V, ((0 : E j), V) ∈ bbs_Dom (E := E) J g zb mb a H j → ‖ψ j (0, V)‖ ≤ R * bbs_u J g (j + 1)
  psiK : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ k, ‖ψ' j p (k, 0)‖ ≤ κ * ‖k‖
  psiV : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ v,
    ‖ψ' j p (0, v)‖ ≤ M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v‖
  rho0 : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ‖ρ j p‖ ≤ M * bbs_u J g (j + 1)
  rhoK : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ k, ‖ρ' j p (k, 0)‖ ≤ M * ‖k‖
  rhoV : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ v,
    ‖ρ' j p (0, v)‖ ≤ M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v‖

/-- The bounds of (A3) for the second derivative `f''` of one of the maps, `n + m = 2`:
`M (χ g³)^(1-n) (g² |log g|)^(-m)` at scale `j + 1`. -/
structure bbs_A3bd {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set (X × ℝ × ℝ × ℝ)) (u w M : ℝ)
    (f' : X × ℝ × ℝ × ℝ → (X × ℝ × ℝ × ℝ →L[ℝ] F))
    (f'' : X × ℝ × ℝ × ℝ → (X × ℝ × ℝ × ℝ →L[ℝ] X × ℝ × ℝ × ℝ →L[ℝ] F)) : Prop where
  d : ∀ p ∈ S, HasFDerivWithinAt f' (f'' p) S p
  kk : ∀ p ∈ S, ∀ k k', ‖f'' p (k, 0) (k', 0)‖ ≤ M * u⁻¹ * ‖k‖ * ‖k'‖
  kv : ∀ p ∈ S, ∀ k v, ‖f'' p (k, 0) (0, v)‖ ≤ M * w⁻¹ * ‖k‖ * ‖v‖
  vk : ∀ p ∈ S, ∀ v k, ‖f'' p (0, v) (k, 0)‖ ≤ M * w⁻¹ * ‖v‖ * ‖k‖
  vv : ∀ p ∈ S, ∀ v v', ‖f'' p (0, v) (0, v')‖ ≤ M * u * w⁻¹ ^ 2 * ‖v‖ * ‖v'‖

theorem bbs_dom_convex (j : ℕ) : Convex ℝ (bbs_Dom (E := E) J g zb mb a H j) := by
  have e : bbs_Dom (E := E) J g zb mb a H j =
      (Prod.fst ⁻¹' Metric.closedBall (0 : E j) (a * bbs_u J g j)) ∩
      (((fun p : E j × ℝ × ℝ × ℝ => p.2.1) ⁻¹' Metric.closedBall (g j) (H * bbs_w g j)) ∩
      (((fun p : E j × ℝ × ℝ × ℝ => p.2.2.1) ⁻¹' Metric.closedBall (zb j) (H * (flow_chi J j * bbs_w g j))) ∩
      ((fun p : E j × ℝ × ℝ × ℝ => p.2.2.2) ⁻¹' Metric.closedBall (mb j) (H * (flow_chi J j * bbs_w g j))))) := by
    ext p
    simp [bbs_Dom, Real.dist_eq]
  rw [e]
  refine ((convex_closedBall _ _).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter
    (((convex_closedBall _ _).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter
    (((convex_closedBall _ _).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter
    ((convex_closedBall _ _).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩)))

theorem bbs_line {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set X} (hS : Convex ℝ S) {f : X → F} {f' : X → (X →L[ℝ] F)} (hf : ∀ p ∈ S, HasFDerivWithinAt f (f' p) S p)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, p + s • (q - p) ∈ S) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (p + s • (q - p))) (f' (p + s • (q - p)) (q - p))
      (Set.Icc 0 1) s := by
  have m : ∀ s ∈ Set.Icc (0 : ℝ) 1, p + s • (q - p) ∈ S := fun s hs => hS.add_smul_sub_mem hp hq hs
  refine ⟨m, fun s hs => ?_⟩
  have l : HasDerivWithinAt (fun s : ℝ => p + s • (q - p)) (q - p) (Set.Icc 0 1) s := by
    simpa using (((hasDerivAt_id s).smul_const (q - p)).const_add p).hasDerivWithinAt
  exact (hf _ (m s hs)).comp_hasDerivWithinAt s l m

theorem bbs_split {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X × ℝ × ℝ × ℝ →L[ℝ] F) (d : X × ℝ × ℝ × ℝ) : L d = L (d.1, 0) + L (0, d.2) := by
  rw [← map_add]; simp

theorem bbs_mv {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (X × ℝ × ℝ × ℝ)} (hS : Convex ℝ S) {f : X × ℝ × ℝ × ℝ → F}
    {f' : X × ℝ × ℝ × ℝ → (X × ℝ × ℝ × ℝ →L[ℝ] F)} {A A' : ℝ} (hf : ∀ p ∈ S, HasFDerivWithinAt f (f' p) S p)
    (h1 : ∀ p ∈ S, ∀ k, ‖f' p (k, 0)‖ ≤ A * ‖k‖) (h2 : ∀ p ∈ S, ∀ v, ‖f' p (0, v)‖ ≤ A' * ‖v‖) {p q}
    (hp : p ∈ S) (hq : q ∈ S) : ‖f p - f q‖ ≤ A * ‖p.1 - q.1‖ + A' * ‖p.2 - q.2‖ := by
  obtain ⟨m, d⟩ := bbs_line hS hf hq hp
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' d (C := A * ‖p.1 - q.1‖ + A' * ‖p.2 - q.2‖)
    (fun s hs => by
      rw [bbs_split]
      have m' := m s ⟨hs.1, hs.2.le⟩
      exact (norm_add_le _ _).trans (add_le_add (h1 _ m' _) (h2 _ m' _)))
  simpa using this

/-- (A3) for the first derivatives gives the Lipschitz bounds. -/
theorem bbs_A3a.lip {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {ψ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] E (j + 1))}
    {ρ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)}
    (h : bbs_A3a J g zb mb a H R κ M ψ ρ ψ' ρ') : bbs_Lip J g zb mb a H R κ M ψ ρ := by
  exact ⟨h.psi0, fun j p hp q hq => bbs_mv (bbs_dom_convex j) (h.dpsi j) (h.psiK j) (h.psiV j) hp hq, h.rho0,
    fun j p hp q hq => bbs_mv (bbs_dom_convex j) (h.drho j) (h.rhoK j) (h.rhoV j) hp hq⟩

/-- (A3) for the second derivatives gives Taylor's formula with a remainder. -/
theorem bbs_taylor {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (X × ℝ × ℝ × ℝ)} (hS : Convex ℝ S) {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (hM : 0 ≤ M)
    {f : X × ℝ × ℝ × ℝ → F} {f' f''}
    (hf : ∀ p ∈ S, HasFDerivWithinAt f (f' p) S p) (h : bbs_A3bd S u w M f' f'') {p q} (hp : p ∈ S) (hq : q ∈ S) :
    ‖f q - f p - f' p (q - p)‖ ≤ M * u * (‖q.1 - p.1‖ / u + ‖q.2 - p.2‖ / w) ^ 2 := by
  obtain ⟨m, d⟩ := bbs_line hS hf hp hq
  set C := M * u * (‖q.1 - p.1‖ / u + ‖q.2 - p.2‖ / w) ^ 2 with hC
  have C0 : 0 ≤ C := by positivity
  obtain ⟨-, d'⟩ := bbs_line hS h.d hp hq
  have d2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f' (p + s • (q - p)) (q - p))
      (f'' (p + s • (q - p)) (q - p) (q - p)) (Set.Icc 0 1) s := fun s hs => by
    simpa using (d' s hs).clm_apply (hasDerivWithinAt_const s _ (q - p))
  have b2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f'' (p + s • (q - p)) (q - p) (q - p)‖ ≤ C := by
    intro s hs
    have m' := m s hs
    rw [bbs_split (f'' (p + s • (q - p))) (q - p), show ∀ (L L' : X × ℝ × ℝ × ℝ →L[ℝ] F) d, (L + L') d = L d + L' d from fun _ _ _ => rfl,
      bbs_split (f'' (p + s • (q - p)) ((q - p).1, 0)) (q - p),
      bbs_split (f'' (p + s • (q - p)) (0, (q - p).2)) (q - p)]
    have k1 := h.kk _ m' (q - p).1 (q - p).1
    have k2 := h.kv _ m' (q - p).1 (q - p).2
    have k3 := h.vk _ m' (q - p).2 (q - p).1
    have k4 := h.vv _ m' (q - p).2 (q - p).2
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    rw [Prod.fst_sub, Prod.snd_sub] at *
    calc _ ≤ _ := add_le_add (add_le_add k1 k2) (add_le_add k3 k4)
      _ = _ := by rw [hC]; field_simp
  have b1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f' (p + s • (q - p)) (q - p) - f' p (q - p)‖ ≤ C := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' d2 (fun x hx => b2 x ⟨hx.1, hx.2.le⟩) s hs
    simp only [zero_smul, add_zero, sub_zero] at this
    exact this.trans (mul_le_of_le_one_right C0 hs.2)
  have d3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (p + s • (q - p)) - s • f' p (q - p))
      (f' (p + s • (q - p)) (q - p) - f' p (q - p)) (Set.Icc 0 1) s := fun s hs => by
    have := ((hasDerivAt_id s).smul_const (f' p (q - p))).hasDerivWithinAt (s := Set.Icc 0 1)
    simp only [id, one_smul] at this
    exact (d s hs).sub this
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' d3 (fun x hx => b1 x ⟨hx.1, hx.2.le⟩)
  simp only [one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero] at this
  rwa [sub_right_comm] at this

end A3

/-! ### The conditions of smallness hold -/

/-- `x log² x → 0` -/
theorem bbs_eps_tendsto : Tendsto (fun x : ℝ => x * |Real.log x| ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 4 * (√x * Real.log √x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun x : ℝ => 4 * (√x * Real.log √x) ^ 2 :=
      continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
    have := c.tendsto 0
    simp only [Real.sqrt_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : (0 : ℝ) < x := hx
  rw [Real.log_sqrt hx.le, sq_abs, mul_pow, Real.sq_sqrt hx.le]; ring

/-- For `H ≥ H_*` and `g_0 ≤ g_*(H)` the conditions of smallness hold. -/
theorem bbs_small {C0 C3 B a H R κ M b : ℝ} (hC0 : 0 ≤ C0) (_hC3 : 0 ≤ C3) (ha : 0 < a) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hRa : R < a * (1 - 2 * κ)) (hb : 0 < b) (hb1 : b ≤ 1)
    (hH : 1 + 2 * C0 * (M * a + 1) + C0 * (M + 2) / b ≤ H) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), bbs_Small C0 C3 B a H R κ M 1 ((1 + 2 * κ) / 2) b x := by
  have q : 0 < 1 - 2 * κ := by
    by_contra hh; push Not at hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hh]
  have h1 : 0 ≤ 2 * C0 * (M * a + 1) := by positivity
  have h2 : 0 ≤ C0 * (M + 2) / b := by positivity
  have H0 : 0 < H := by linarith
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun x : ℝ => 1 - 3 * B * x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ide.const_mul (3 * B)).const_sub 1
  have e1 := t3.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have e2 := (t3.const_mul (a - R)).eventually (lt_mem_nhds (show 2 * κ * a < (a - R) * 1 by linarith))
  have e3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * κ * a / (1 - 3 * B * x) + 4 * M * H * (x * |Real.log x| ^ 2) <
      (1 + 2 * κ) / 2 * a := by
    have := ((tendsto_const_nhds (x := 2 * κ * a)).div t3 one_ne_zero).add (bbs_eps_tendsto.const_mul (4 * M * H))
    exact this.eventually (gt_mem_nhds (by rw [div_one, mul_zero, add_zero]; nlinarith))
  have e4 := (bbs_eps_tendsto.const_mul (M * H + C3 * H ^ 2)).eventually
    (gt_mem_nhds (show (M * H + C3 * H ^ 2) * 0 < 1 by norm_num))
  filter_upwards [e1, e2, e3, e4, self_mem_nhdsWithin] with x x1 x2 x3 x4 x5
  have x5 : (0 : ℝ) < x := x5
  have ε0 : 0 ≤ x * |Real.log x| ^ 2 := by positivity
  refine ⟨ha, H0, hκ, hM, by linarith, by linarith, hb1, by linarith, x2.le, x3.le, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show M * a + (M * H + C3 * H ^ 2) * (x * |Real.log x| ^ 2) ≤ M * a + 1 by
      linarith) hC0
    nlinarith
  · have y : C3 * H ^ 2 * (x * |Real.log x| ^ 2) ≤ 1 := by
      have : 0 ≤ M * H * (x * |Real.log x| ^ 2) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left (show 1 + (M + C3 * H ^ 2 * (x * |Real.log x| ^ 2)) ≤ M + 2 by linarith) hC0
    have h3 : C0 * (M + 2) ≤ b * H := by
      rw [← div_le_iff₀' hb]; linarith
    linarith

/-- Assumptions (A1), (A2) and the triangular flow, without any smallness of `g_0`. -/
structure bbs_Data (c : bbs_Coef) (J : ℕ∞) (B cc : ℝ) (N : ℕ) (T : ℝ) (g zb mb : ℕ → ℝ) : Prop where
  A1 : flow_A1 c.β J B cc N
  hθ : ∀ l, |c.θ l| ≤ T * flow_chi J l
  hη : ∀ l, |c.η l| ≤ T * flow_chi J l
  hξ : ∀ l, |c.ξ l| ≤ T * flow_chi J l
  hπ : ∀ l, |c.π l| ≤ T * flow_chi J l
  hΛ : 4 ≤ c.Λ
  hγ : 0 ≤ c.γ
  recur : ∀ j, bbs_Vb g zb mb (j + 1) = bbs_phi c j (bbs_Vb g zb mb j)
  zl : Tendsto zb atTop (𝓝 0)
  ml : Tendsto mb atTop (𝓝 0)

theorem bbs_Data.hyp {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ}
    (h : bbs_Data c J B cc N T g zb mb) (g0 : 0 < g 0) (g1 : g 0 ≤ Real.exp (-4)) (g2 : B * g 0 ≤ 1 / 2)
    (g3 : c.γ * (B * g 0) ≤ 1 / 2) : bbs_Hyp c J B cc N T g zb mb where
  A1 := h.A1
  rc := h.A1.toRec g0 (g1.trans (Real.exp_le_one_iff.2 (by norm_num))) g2 fun j => congrArg Prod.fst (h.recur j)
  T0 := by
    by_contra hh; push Not at hh
    have := mul_neg_of_neg_of_pos hh (flow_chi_pos J 0)
    linarith [h.hθ 0, abs_nonneg (c.θ 0)]
  hθ := h.hθ
  hη := h.hη
  hξ := h.hξ
  hπ := h.hπ
  hΛ := h.hΛ
  hγ := h.hγ
  e4 := g1
  sγ := g3
  zr j := congrArg (fun p => p.2.1) (h.recur j)
  mr j := congrArg (fun p => p.2.2) (h.recur j)
  zl := h.zl
  ml := h.ml

/-- (A1), (A2) data exist for every small `g_0`: the triangular flow of `flow_tri_solution`. -/
theorem bbs_Data_exists {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T g0 : ℝ} (A1 : flow_A1 c.β J B cc N)
    (T0 : 0 ≤ T) (hθ : ∀ l, |c.θ l| ≤ T * flow_chi J l) (hη : ∀ l, |c.η l| ≤ T * flow_chi J l)
    (hξ : ∀ l, |c.ξ l| ≤ T * flow_chi J l) (hπ : ∀ l, |c.π l| ≤ T * flow_chi J l) (hΛ : 4 ≤ c.Λ)
    (hγ : 0 ≤ c.γ) (h0 : 0 < g0) (h1 : g0 ≤ 1) (h2 : B * g0 ≤ 1 / 2) (h3 : c.γ * (B * g0) ≤ 1 / 2) :
    ∃ g zb mb : ℕ → ℝ, g 0 = g0 ∧ bbs_Data c J B cc N T g zb mb := by
  let g : ℕ → ℝ := fun n => Nat.rec g0 (fun j v => v - c.β j * v ^ 2) n
  have hr : flow_Rec c.β g B := A1.toRec h0 h1 h2 fun _ => rfl
  obtain ⟨p, ⟨⟨p1, p2, p3, p4⟩, -⟩, -⟩ := flow_tri_solution A1 hr T0 hθ hη hξ hπ hΛ hγ h3
  exact ⟨g, p.1, p.2, rfl, A1, hθ, hη, hξ, hπ, hΛ, hγ, fun j =>
    Prod.ext rfl (Prod.ext (p1 j) (p2 j)), p3, p4⟩

/-! ### The bounds on `V` decide -/

section
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- the bounds on `V_j` in (fdom) -/
def bbs_VDom (J : ℕ∞) (g zb mb : ℕ → ℝ) (H : ℝ) (V : ℕ → ℝ × ℝ × ℝ) : Prop := ∀ j,
  |(V j).1 - g j| ≤ H * bbs_w g j ∧ |(V j).2.1 - zb j| ≤ H * (flow_chi J j * bbs_w g j) ∧
  |(V j).2.2 - mb j| ≤ H * (flow_chi J j * bbs_w g j)

/-- `K_j` stays in the ball of radius `a'`, `a' ≤ a`, if `V_j` is in the domain. -/
theorem bbs_K_ball (h : bbs_Hyp c J B cc N T g zb mb) (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {a' : ℝ}
    (ha : 0 ≤ a') (haa : a' ≤ a) (hκ : 0 ≤ κ) (k1 : 3 * B * g 0 < 1)
    (k2 : 2 * κ * a' ≤ (a' - R) * (1 - 3 * B * g 0)) {K : ∀ j, E j} {V : ℕ → ℝ × ℝ × ℝ} (K0 : K 0 = 0)
    (hK : ∀ j, K (j + 1) = ψ j (K j, V j)) (hV : bbs_VDom J g zb mb H V) (j : ℕ) :
    ‖K j‖ ≤ a' * bbs_u J g j := by
  refine flow_ball (J := J) h.rc hκ ha k2 k1 (k := fun j => ‖K j‖) (by simp [K0]) (fun j hj => ?_) j
  have up := (bbs_u_pos h j).le
  have d1 : (K j, V j) ∈ bbs_Dom (E := E) J g zb mb a H j :=
    ⟨hj.trans (mul_le_mul_of_nonneg_right haa up), hV j⟩
  have d0 : ((0 : E j), V j) ∈ bbs_Dom (E := E) J g zb mb a H j :=
    ⟨by rw [norm_zero]; exact mul_nonneg (ha.trans haa) up, hV j⟩
  have q1 := hl.psiL j _ d1 _ d0
  have q2 := hl.psi0 j _ d0
  simp only [sub_self, norm_zero, mul_zero, add_zero, sub_zero] at q1
  have q3 := norm_sub_norm_le (ψ j (K j, V j)) (ψ j (0, V j))
  rw [hK]
  change _ ≤ R * bbs_u J g (j + 1) + _
  linarith

/-- **The bound on `K_j - K̄_j` in (fbd)**: it follows from the bounds on `V_j`. -/
theorem bbs_K_diff (h : bbs_Hyp c J B cc N T g zb mb) (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {δ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (k1 : 3 * B * g 0 < 1)
    (k2 : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g 0))
    (k3 : 2 * κ * δ ≤ (δ - 4 * M * H * (g 0 * |Real.log (g 0)| ^ 2)) * (1 - 3 * B * g 0))
    {K K' : ∀ j, E j} {V : ℕ → ℝ × ℝ × ℝ} (K0 : K 0 = 0) (K0' : K' 0 = 0)
    (hK : ∀ j, K (j + 1) = ψ j (K j, V j)) (hK' : ∀ j, K' (j + 1) = ψ j (K' j, bbs_Vb g zb mb j))
    (hV : bbs_VDom J g zb mb H V) (j : ℕ) :
    ‖K j - K' j‖ ≤ δ * bbs_u J g j := by
  have hVb : bbs_VDom J g zb mb H (bbs_Vb g zb mb) := fun j => by
    have hp := bbs_pos h ha hH
    simp only [bbs_Vb, sub_self, abs_zero]
    exact ⟨hp.x j, hp.y j, hp.y j⟩
  have b1 := bbs_K_ball h hl ha le_rfl hκ k1 k2 K0 hK hV
  have b2 := bbs_K_ball h hl ha le_rfl hκ k1 k2 K0' hK' hVb
  refine flow_ball (J := J) h.rc hκ hδ k3 k1 (k := fun j => ‖K j - K' j‖) (by simp [K0, K0']) (fun j _ => ?_) j
  have q := hl.psiL j _ (show (K j, V j) ∈ _ from ⟨b1 j, hV j⟩) _
    (show (K' j, bbs_Vb g zb mb j) ∈ _ from ⟨b2 j, hVb j⟩)
  rw [← hK, ← hK'] at q
  refine q.trans ?_
  have v : ‖V j - bbs_Vb g zb mb j‖ ≤ H * bbs_w g j := by
    have hp := bbs_pos h ha hH
    exact max_le (hV j).1 (max_le ((hV j).2.1.trans (hp.yx j)) ((hV j).2.2.trans (hp.yx j)))
  have ch := flow_chi_pos J (j + 1)
  have : M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖V j - bbs_Vb g zb mb j‖ ≤
      4 * M * H * (g 0 * |Real.log (g 0)| ^ 2) * (flow_chi J (j + 1) * g (j + 1) ^ 3) := by
    calc _ ≤ M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * (H * (4 * bbs_w g (j + 1))) := by
          have := v.trans (mul_le_mul_of_nonneg_left (bbs_w_half h j) hH)
          gcongr
      _ = 4 * M * H * flow_chi J (j + 1) * (g (j + 1) ^ 2 * bbs_w g (j + 1)) := by ring
      _ ≤ 4 * M * H * flow_chi J (j + 1) * ((g 0 * |Real.log (g 0)| ^ 2) * g (j + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left (bbs_ww h (j + 1)).2 (by positivity)
      _ = _ := by ring
  simp only at this ⊢
  linarith

end

/-- **Theorem 1.4 of the source, as quoted in the text.** See the module docstring. -/
theorem bbs_flow_theorem {B cc T Λ γ R κ M a as b : ℝ} (N : ℕ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T)
    (hΛ : 4 ≤ Λ) (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (has : 0 < as)
    (hRa : R < as * (1 - 2 * κ)) (haa : as < a) (hb : 0 < b) (hb1 : b < 1) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ H, Hs ≤ H → ∃ gs : ℝ, 0 < gs ∧
      ∀ (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, CompleteSpace (E j)] (c : bbs_Coef) (J : ℕ∞)
        (g zb mb : ℕ → ℝ) (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
        c.Λ = Λ → c.γ = γ → bbs_Data c J B cc N T g zb mb → 0 < g 0 → g 0 ≤ gs →
        bbs_Lip J g zb mb a H R κ M ψ ρ →
        ∃ (K : ∀ j, E j) (V : ℕ → ℝ × ℝ × ℝ),
          (K 0 = 0 ∧ (V 0).1 = g 0 ∧ bbs_Flow c ψ ρ K V) ∧
          Tendsto (fun j => (V j).2.1) atTop (𝓝 0) ∧ Tendsto (fun j => (V j).2.2) atTop (𝓝 0) ∧
          bbs_VDom J g zb mb (b * H) V ∧
          (∀ Kb : ∀ j, E j, Kb 0 = 0 → (∀ j, Kb (j + 1) = ψ j (Kb j, bbs_Vb g zb mb j)) → ∀ j,
            ‖Kb j‖ ≤ as * bbs_u J g j ∧ ‖K j - Kb j‖ ≤ b * (a - as) * bbs_u J g j) ∧
          ∀ (K' : ∀ j, E j) (V' : ℕ → ℝ × ℝ × ℝ), K' 0 = 0 → (V' 0).1 = g 0 → bbs_Flow c ψ ρ K' V' →
            bbs_VDom J g zb mb H V' → K' = K ∧ V' = V := by
  set C0 := bbs_C0 Λ γ B cc N T with hC0
  set C3 := bbs_C3 Λ γ B T with hC3
  have L0 : 0 ≤ Λ := by linarith
  have p0 : 0 ≤ C0 := by
    rw [hC0]; unfold bbs_C0 bbs_A bbs_Cy bbs_Cx bbs_Z flow_cs; positivity
  have p3 : 0 ≤ C3 := by rw [hC3]; unfold bbs_C3; positivity
  have q : 0 < 1 - 2 * κ := by
    by_contra hh; push Not at hh
    linarith [mul_nonpos_of_nonneg_of_nonpos has.le hh]
  have ha : 0 < a := has.trans haa
  have hRa' : R < a * (1 - 2 * κ) := hRa.trans (mul_lt_mul_of_pos_right haa q)
  have z1 : 0 ≤ 2 * C0 * (M * a + 1) := by positivity
  have z2 : 0 ≤ C0 * (M + 2) / b := by positivity
  refine ⟨1 + 2 * C0 * (M * a + 1) + C0 * (M + 2) / b, by linarith, fun H hH => ?_⟩
  have H0 : 0 < H := by linarith
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun x : ℝ => 1 - 3 * B * x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ide.const_mul (3 * B)).const_sub 1
  have e1 := bbs_small (B := B) p0 p3 ha hκ hM hR hRa' hb hb1.le hH
  have e2 := ide.eventually (gt_mem_nhds (Real.exp_pos (-4)))
  have e3 := (ide.const_mul B).eventually (gt_mem_nhds (show B * 0 < 1 / 2 by norm_num))
  have e4 := ((ide.const_mul B).const_mul γ).eventually (gt_mem_nhds (show γ * (B * 0) < 1 / 2 by norm_num))
  have e5 := (t3.const_mul (as - R)).eventually (lt_mem_nhds (show 2 * κ * as < (as - R) * 1 by linarith))
  have d0 : 0 < b * (a - as) := mul_pos hb (by linarith)
  have e6 := (((bbs_eps_tendsto.const_mul (4 * M * H)).const_sub (b * (a - as))).mul t3).eventually
    (lt_mem_nhds (show 2 * κ * (b * (a - as)) < (b * (a - as) - 4 * M * H * 0) * 1 by nlinarith))
  obtain ⟨gs, gs0, hgs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (((((e1.and e2).and e3).and e4).and e5).and e6)
  refine ⟨gs, gs0, fun E _ _ c J g zb mb ψ ρ cΛ cγ hd g0 g1 hl => ?_⟩
  obtain ⟨⟨⟨⟨⟨s, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hgs (show g 0 ∈ Set.Ioc 0 gs from ⟨g0, g1⟩)
  subst cΛ cγ
  have h := hd.hyp g0 s2.le s3.le s4.le
  obtain ⟨p, p1, p2, p4⟩ := bbs_exists_unique (t := 0) h s hl (by simp; positivity)
  rw [add_zero] at p1 p4
  have hv : bbs_VDom J g zb mb (b * H) p.2 := fun j => (p2 j).2
  have bH : b * H ≤ H := mul_le_of_le_one_left H0.le hb1.le
  have hv' : bbs_VDom J g zb mb H p.2 := fun j => by
    have wp := (bbs_w_pos h j).le
    have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
    obtain ⟨i1, i2, i3⟩ := hv j
    exact ⟨i1.trans (mul_le_mul_of_nonneg_right bH wp), i2.trans (mul_le_mul_of_nonneg_right bH cw),
      i3.trans (mul_le_mul_of_nonneg_right bH cw)⟩
  refine ⟨p.1, p.2, p1, ?_, ?_, hv, fun Kb k0 k1 j => ⟨?_, ?_⟩, fun K' V' k0 v0 f d => ?_⟩
  · simpa using (bbs_dom_lim h H0.le fun j => (hv' j).2.1).add h.zl
  · simpa using (bbs_dom_lim h H0.le fun j => (hv' j).2.2).add h.ml
  · refine bbs_K_ball h hl has.le haa.le hκ s.k1 s5.le k0 k1 (fun j => ?_) j
    have hp := bbs_pos h ha.le H0.le
    simp only [bbs_Vb, sub_self, abs_zero]
    exact ⟨hp.x j, hp.y j, hp.y j⟩
  · exact bbs_K_diff h hl ha.le hκ hM H0.le d0.le s.k1 s.k2 s6.le p1.1 k0 p1.2.2.hK k1 hv' j
  · have := p4 (K', V') ⟨k0, v0, f⟩ fun j => ⟨bbs_K_ball h hl ha.le le_rfl hκ s.k1 s.k2 k0 f.hK d j, d j⟩
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end Rg
