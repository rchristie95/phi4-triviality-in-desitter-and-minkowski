import FixedCoupling.RgBbs5

/-!
# Flow near a non-hyperbolic fixed point, part 6: differentiability in `g_0` at a fixed reference

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, last sentences of the quoted Theorem 1.4, and the last paragraph of the proof of Lemma `lem:crcont`.

* `bbs_quot_cauchy`: the quotients of differences `(P t - P 0)/t` of flows with start `g_0 + t` are Cauchy in the weighted norm;
* `bbs_diff`: so `K_j` and `V_j` are differentiable in the start at `g_0`, and `‖∂V_j‖ ≤ C_r g_j²/g_0²`; at `j = 0` this is `≤ C_r`.

Hypotheses: `bbs_Lip` and the Taylor bounds `bbs_Tay`, which follow from (A3) with `n + m ≤ 2` (`bbs_A3a.tay`).
Difference from the source: differentiability at each point, with a bound; continuity of the derivative is not stated. The text uses only the bound.
-/

open Finset Filter Topology

namespace Rg

/-- the derivative of `bbs_Q` at `v` in the direction `d` -/
def bbs_dQ (c : bbs_Coef) (j : ℕ) (v d : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(c.β j * (v.1 * d.1 + v.1 * d.1)), -(c.θ j * (v.1 * d.1 + v.1 * d.1)),
    -(c.Λ * c.γ * c.β j * (v.1 * d.2.2 + v.2.2 * d.1)) - c.ξ j * (v.1 * d.1 + v.1 * d.1)
      - c.π j * (v.1 * d.2.1 + v.2.1 * d.1))

theorem bbs_Q_quot (c : bbs_Coef) (j : ℕ) (v d d' : ℝ × ℝ × ℝ) {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) :
    t⁻¹ • (bbs_Q c j (v + t • d) - bbs_Q c j v) - s⁻¹ • (bbs_Q c j (v + s • d') - bbs_Q c j v) =
      bbs_dQ c j v (d - d') + (t • bbs_Q c j d - s • bbs_Q c j d') := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · simp only [bbs_Q, bbs_dQ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    field_simp
    ring

section
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

theorem bbs_dQ_le (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) {v d : ℝ × ℝ × ℝ} {S : ℝ} (hv : ‖v‖ ≤ S) :
    ‖bbs_dQ c j v d‖ ≤ bbs_C3 c.Λ c.γ B T * flow_chi J j * S * ‖d‖ := by
  have S0 : 0 ≤ S := (norm_nonneg v).trans hv
  have T0 := h.T0
  have B0 := h.A1.B0
  have hγ := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith [h.hΛ]
  have ch := (flow_chi_pos J j).le
  have x1 : |v.1| ≤ S := (norm_fst_le v).trans hv
  have y1 : |v.2.1| ≤ S := ((norm_fst_le v.2).trans (norm_snd_le v)).trans hv
  have z1 : |v.2.2| ≤ S := ((norm_snd_le v.2).trans (norm_snd_le v)).trans hv
  have dx : |d.1| ≤ ‖d‖ := norm_fst_le d
  have dy : |d.2.1| ≤ ‖d‖ := (norm_fst_le d.2).trans (norm_snd_le d)
  have dz : |d.2.2| ≤ ‖d‖ := (norm_snd_le d.2).trans (norm_snd_le d)
  have mulb : ∀ {x x' y y' : ℝ}, |x| ≤ S → |y| ≤ ‖d‖ → |x'| ≤ S → |y'| ≤ ‖d‖ →
      |x * y + x' * y'| ≤ 2 * S * ‖d‖ := by
    intro x x' y y' h1 h2 h3 h4
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul h1 h2 (abs_nonneg _) S0
    have a2 := mul_le_mul h3 h4 (abs_nonneg _) S0
    linarith
  have xx := mulb x1 dx x1 dx
  have xy := mulb x1 dy y1 dx
  have xz := mulb x1 dz z1 dx
  have hb : |c.β j| ≤ B * flow_chi J j := by rw [abs_of_nonneg (h.A1.nonneg j)]; exact h.A1.le j
  have t : ∀ {co A p : ℝ}, |co| ≤ A * flow_chi J j → |p| ≤ 2 * S * ‖d‖ → 0 ≤ A →
      |co * p| ≤ A * (2 * flow_chi J j * S * ‖d‖) := by
    intro co A p h1 h2 hA
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  set X := 2 * flow_chi J j * S * ‖d‖ with hX
  have hC : bbs_C3 c.Λ c.γ B T * flow_chi J j * S * ‖d‖ = ((1 + c.Λ * c.γ) * B + 3 * T) * X := by
    rw [bbs_C3, hX]; ring
  rw [hC]
  have q1 : 0 ≤ c.Λ * c.γ * B * X := by positivity
  have q2 : 0 ≤ T * X := by positivity
  have q3 : 0 ≤ B * X := by positivity
  have g1 := t hb xx B0.le
  have g2 := t (h.hθ j) xx T0
  have g3 : |c.Λ * c.γ * c.β j * (v.1 * d.2.2 + v.2.2 * d.1)| ≤ c.Λ * c.γ * B * X := by
    rw [mul_assoc (c.Λ * c.γ) (c.β j), abs_mul, abs_of_nonneg (by positivity : 0 ≤ c.Λ * c.γ),
      mul_assoc (c.Λ * c.γ) B]
    exact mul_le_mul_of_nonneg_left (t hb xz B0.le) (by positivity)
  have g4 := t (h.hξ j) xx T0
  have g5 := t (h.hπ j) xy T0
  refine max_le ?_ (max_le ?_ ?_)
  · change |-(c.β j * (v.1 * d.1 + v.1 * d.1))| ≤ _
    rw [abs_neg]; linarith
  · change |-(c.θ j * (v.1 * d.1 + v.1 * d.1))| ≤ _
    rw [abs_neg]; linarith
  · change |-(c.Λ * c.γ * c.β j * (v.1 * d.2.2 + v.2.2 * d.1)) - c.ξ j * (v.1 * d.1 + v.1 * d.1)
      - c.π j * (v.1 * d.2.1 + v.2.1 * d.1)| ≤ _
    refine ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
    rw [abs_neg]
    linarith

theorem bbs_LinFlow.smul {x y m : ℕ → ℝ} {r : ℕ → ℝ × ℝ × ℝ} (h : bbs_LinFlow c g zb mb x y m r) (t : ℝ) :
    bbs_LinFlow c g zb mb (fun j => t * x j) (fun j => t * y j) (fun j => t * m j) (fun j => t • r j) where
  hx j := by rw [h.hx, Prod.smul_fst, smul_eq_mul]; ring
  hy j := by rw [h.hy, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
  hm j := by rw [h.hm, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]; ring
  yl := by simpa using h.yl.const_mul t
  mb := by
    obtain ⟨A, hA⟩ := h.mb
    exact ⟨|t| * A, fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg t)⟩

/-- quotients of differences that are Cauchy give a derivative -/
theorem bbs_deriv_of_cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F}
    {C η : ℝ} (hη : 0 < η)
    (h : ∀ t s : ℝ, t ≠ 0 → s ≠ 0 → |t| ≤ η → |s| ≤ η →
      ‖t⁻¹ • (f t - f 0) - s⁻¹ • (f s - f 0)‖ ≤ C * (|t| + |s|)) :
    ∃ f', HasDerivAt f f' 0 := by
  let q : ℝ → F := fun t => t⁻¹ • (f t - f 0)
  have hc : Cauchy (map q (𝓝[≠] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    set δ := min η (ε / (2 * (|C| + 1))) with hδ
    have C1 : 0 < |C| + 1 := by positivity
    have δ0 : 0 < δ := lt_min hη (by positivity)
    refine ⟨q '' {t | t ≠ 0 ∧ |t| < δ}, image_mem_map ?_, ?_⟩
    · have : {t : ℝ | |t| < δ} ∈ 𝓝 (0 : ℝ) := by
        have := Metric.ball_mem_nhds (0 : ℝ) δ0
        simpa [Metric.ball, Real.dist_eq] using this
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with t h1 h2 using ⟨h1, h2⟩
    · rintro _ ⟨t, ⟨t1, t2⟩, rfl⟩ _ ⟨s, ⟨s1, s2⟩, rfl⟩
      rw [dist_eq_norm]
      refine (h t s t1 s1 (t2.le.trans (min_le_left _ _)) (s2.le.trans (min_le_left _ _))).trans_lt ?_
      have u : |t| + |s| < 2 * (ε / (2 * (|C| + 1))) := by
        have := min_le_right η (ε / (2 * (|C| + 1)))
        linarith
      have p : 0 ≤ |t| + |s| := by positivity
      calc C * (|t| + |s|) ≤ (|C| + 1) * (|t| + |s|) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) p
        _ < (|C| + 1) * (2 * (ε / (2 * (|C| + 1)))) := mul_lt_mul_of_pos_left u C1
        _ = ε := by field_simp
  obtain ⟨f', hf'⟩ := CompleteSpace.complete hc
  refine ⟨f', hasDerivAt_iff_tendsto_slope.2 ?_⟩
  refine Tendsto.congr (fun t => ?_) (show Tendsto q (𝓝[≠] 0) (𝓝 f') from hf')
  simp [q, slope_def_module]

end

section
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Second-order Taylor bounds of the maps along the points `p_j = (K_j, V_j)`: what is used of (A3) for the derivative in `g_0`. -/
structure bbs_Tay (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H κ M : ℝ) (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1))
    (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : bbs_St E) (L : ∀ j, E j × ℝ × ℝ × ℝ →L[ℝ] E (j + 1))
    (L' : ∀ j, E j × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) : Prop where
  lk : ∀ j d, ‖L j d‖ ≤ κ * ‖d.1‖ + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖d.2‖
  lk' : ∀ j d, ‖L' j d‖ ≤ M * ‖d.1‖ + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖d.2‖
  tay : ∀ j, ∀ q ∈ bbs_Dom (E := E) J g zb mb a H j, ‖ψ j q - ψ j (p.1 j, p.2 j) - L j (q - (p.1 j, p.2 j))‖ ≤
    M * bbs_u J g (j + 1) * (‖q.1 - p.1 j‖ / bbs_u J g (j + 1) + ‖q.2 - p.2 j‖ / bbs_w g (j + 1)) ^ 2
  tay' : ∀ j, ∀ q ∈ bbs_Dom (E := E) J g zb mb a H j, ‖ρ j q - ρ j (p.1 j, p.2 j) - L' j (q - (p.1 j, p.2 j))‖ ≤
    M * bbs_u J g (j + 1) * (‖q.1 - p.1 j‖ / bbs_u J g (j + 1) + ‖q.2 - p.2 j‖ / bbs_w g (j + 1)) ^ 2

/-- (A3) gives the Taylor bounds at every sequence of points in the domains. -/
theorem bbs_A3a.tay (h : bbs_Hyp c J B cc N T g zb mb) (hM : 0 ≤ M)
    {ψ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] E (j + 1))}
    {ρ' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)}
    {ψ'' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] E j × ℝ × ℝ × ℝ →L[ℝ] E (j + 1))}
    {ρ'' : ∀ j, E j × ℝ × ℝ × ℝ → (E j × ℝ × ℝ × ℝ →L[ℝ] E j × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)}
    (h1 : bbs_A3a J g zb mb a H R κ M ψ ρ ψ' ρ')
    (h2 : ∀ j, bbs_A3bd (bbs_Dom (E := E) J g zb mb a H j) (bbs_u J g (j + 1)) (bbs_w g (j + 1)) M (ψ' j) (ψ'' j))
    (h3 : ∀ j, bbs_A3bd (bbs_Dom (E := E) J g zb mb a H j) (bbs_u J g (j + 1)) (bbs_w g (j + 1)) M (ρ' j) (ρ'' j))
    {p : bbs_St E} (hp : ∀ j, (p.1 j, p.2 j) ∈ bbs_Dom J g zb mb a H j) :
    bbs_Tay J g zb mb a H κ M ψ ρ p (fun j => ψ' j (p.1 j, p.2 j)) (fun j => ρ' j (p.1 j, p.2 j)) where
  lk j d := by
    rw [bbs_split]
    exact (norm_add_le _ _).trans (add_le_add (h1.psiK j _ (hp j) _) (h1.psiV j _ (hp j) _))
  lk' j d := by
    rw [bbs_split]
    exact (norm_add_le _ _).trans (add_le_add (h1.rhoK j _ (hp j) _) (h1.rhoV j _ (hp j) _))
  tay j _ hq := bbs_taylor (bbs_dom_convex j) (bbs_u_pos h _) (bbs_w_pos h _) hM (h1.dpsi j) (h2 j) (hp j) hq
  tay' j _ hq := bbs_taylor (bbs_dom_convex j) (bbs_u_pos h _) (bbs_w_pos h _) hM (h1.drho j) (h3 j) (hp j) hq

theorem bbs_three {F : Type*} [NormedAddCommGroup F] (x y u v : F) : x - y = (u - v) + ((x - u) - (y - v)) := by
  abel

/-- quotient of a difference of sequences -/
noncomputable def bbs_sc (t : ℝ) (p q : bbs_St E) : bbs_St E :=
  (fun j => t⁻¹ • (p.1 j - q.1 j), fun j => t⁻¹ • (p.2 j - q.2 j))

theorem bbs_N.sc {D t : ℝ} {p q : bbs_St E} (h : bbs_N J g a H (D * |t|) p q) (ht : t ≠ 0) :
    bbs_N J g a H D (bbs_sc t p q) (fun _ => 0, fun _ => 0) := by
  have t0 : 0 < |t| := abs_pos.2 ht
  have e : ∀ {x A : ℝ}, |x| ≤ D * |t| * A → |t⁻¹ * x| ≤ D * A := by
    intro x A hx
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ t0]; linarith
  intro j
  obtain ⟨h1, h2, h3, h4⟩ := h j
  simp only [bbs_sc, sub_zero, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub, norm_smul]
  refine ⟨?_, e h2, e h3, e h4⟩
  rw [Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ t0]; linarith

/-- error of one map -/
theorem bbs_quot_err {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x y e : F} {t C : ℝ} (ht : t ≠ 0)
    (h : ‖x - y‖ ≤ C * |t| ^ 2) (he : t⁻¹ • y = e) : ‖t⁻¹ • x - e‖ ≤ C * |t| := by
  have t0 : 0 < |t| := abs_pos.2 ht
  rw [← he, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ t0]
  linarith

/-- **The quotients of differences in `g_0` are Cauchy**, uniformly in the weighted norm. -/
theorem bbs_quot_cauchy (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {P : ℝ → bbs_St E} {η : ℝ} (hη : 0 ≤ η)
    (hP : ∀ t, |t| ≤ η → bbs_N J g a H 1 (P t) (bbs_o E g zb mb) ∧ bbs_Rel c g zb mb ψ ρ t (P t) (P t))
    {L L'} (ht : bbs_Tay J g zb mb a H κ M ψ ρ (P 0) L L') :
    ∃ C, ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 → |t₁| ≤ η → |t₂| ≤ η →
      bbs_N J g a H (C * (|t₁| + |t₂|)) (bbs_sc t₁ (P t₁) (P 0)) (bbs_sc t₂ (P t₂) (P 0)) := by
  have C0 := bbs_C0_pos h
  have C3 := bbs_C3_pos h
  have a0 := s.a0
  have H0 := s.H0
  have M0 := s.M0
  have gp := bbs_gp h
  have ch := flow_chi_pos J
  have q0 : 0 < 1 - θ := by linarith [s.θ1]
  have k1 : 0 < 1 - 3 * B * g 0 := by linarith [s.k1]
  have g20 : 0 < g 0 ^ 2 := pow_pos (gp 0) 2
  have hp := bbs_pos h a0.le H0.le
  set C1 := 1 / a + bbs_C0 c.Λ c.γ B cc N T / H with hC1
  have C10 : 0 < C1 := by positivity
  set A := C1 / g 0 ^ 2 / (1 - θ) with hA
  have A0 : 0 < A := by positivity
  obtain ⟨d0, r0⟩ := hP 0 (by simpa using hη)
  have dv0 := bbs_dom_v h a0.le H0.le d0
  set ε := g 0 * |Real.log (g 0)| ^ 2 with hε
  have ε0 : 0 ≤ ε := by have := gp 0; positivity
  set E1 := M * (A * (a * (2 / (1 - 3 * B * g 0)) + 4 * H)) ^ 2 with hE1
  set E2 := bbs_C3 c.Λ c.γ B T * A ^ 2 * H ^ 2 * ε with hE2
  have E10 : 0 ≤ E1 := by positivity
  have E20 : 0 ≤ E2 := by positivity
  have cmp : ∀ t, |t| ≤ η → bbs_N J g a H (A * |t|) (P t) (P 0) := by
    intro t ht'
    obtain ⟨d, r⟩ := hP t ht'
    have := bbs_compare h s hl d d0 r r0 (τ' := |t| / g 0 ^ 2) (by rw [sub_zero, div_mul_cancel₀ _ g20.ne'])
    refine this.mono hp (le_of_eq ?_)
    rw [hA, hC1]; field_simp
  -- the remainder of Taylor's formula
  have rem : ∀ t, |t| ≤ η → ∀ j, M * bbs_u J g (j + 1) *
      (‖(P t).1 j - (P 0).1 j‖ / bbs_u J g (j + 1) + ‖(P t).2 j - (P 0).2 j‖ / bbs_w g (j + 1)) ^ 2 ≤
      E1 * bbs_u J g (j + 1) * |t| ^ 2 := by
    intro t ht' j
    have up := bbs_u_pos h (j + 1)
    have wp := bbs_w_pos h (j + 1)
    have cm := cmp t ht'
    have b1 : ‖(P t).1 j - (P 0).1 j‖ / bbs_u J g (j + 1) ≤ A * |t| * (a * (2 / (1 - 3 * B * g 0))) := by
      rw [div_le_iff₀ up]
      refine (cm j).1.trans ?_
      have uu : bbs_u J g j ≤ 2 / (1 - 3 * B * g 0) * bbs_u J g (j + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ k1]; linarith [bbs_uu h s.k1 j]
      calc _ ≤ A * |t| * (a * (2 / (1 - 3 * B * g 0) * bbs_u J g (j + 1))) := by gcongr
        _ = _ := by ring
    have b2 : ‖(P t).2 j - (P 0).2 j‖ / bbs_w g (j + 1) ≤ A * |t| * (4 * H) := by
      rw [div_le_iff₀ wp]
      refine (cm.norm_v hp (by positivity) j).trans ?_
      calc _ ≤ A * |t| * (H * (4 * bbs_w g (j + 1))) := by have := bbs_w_half h j; gcongr
        _ = _ := by ring
    have b3 : 0 ≤ ‖(P t).1 j - (P 0).1 j‖ / bbs_u J g (j + 1) + ‖(P t).2 j - (P 0).2 j‖ / bbs_w g (j + 1) := by
      positivity
    calc _ ≤ M * bbs_u J g (j + 1) * (A * |t| * (a * (2 / (1 - 3 * B * g 0))) + A * |t| * (4 * H)) ^ 2 := by
          gcongr
      _ = _ := by rw [hE1]; ring
  refine ⟨C1 * (E1 + E2) / (1 - θ), fun t₁ t₂ n1 n2 l1 l2 => ?_⟩
  obtain ⟨d1, r1⟩ := hP t₁ l1
  obtain ⟨d2, r2⟩ := hP t₂ l2
  have s1 := (cmp t₁ l1).sc n1
  have s2 := (cmp t₂ l2).sc n2
  set q₁ := bbs_sc t₁ (P t₁) (P 0) with hq1
  set q₂ := bbs_sc t₂ (P t₂) (P 0) with hq2
  have ab : 0 ≤ |t₁| + |t₂| := by positivity
  have ep : ∀ t, t ≠ 0 → ∀ j, ((P t).1 j, (P t).2 j) - ((P 0).1 j, (P 0).2 j) =
      t • ((bbs_sc t (P t) (P 0)).1 j, (bbs_sc t (P t) (P 0)).2 j) := by
    intro t n j
    simp only [bbs_sc, Prod.smul_mk, smul_inv_smul₀ n, Prod.mk_sub_mk]
  have T1 : ∀ t, t ≠ 0 → |t| ≤ η → ∀ j, ‖t⁻¹ • (ψ j ((P t).1 j, (P t).2 j) - ψ j ((P 0).1 j, (P 0).2 j)) -
      L j ((bbs_sc t (P t) (P 0)).1 j, (bbs_sc t (P t) (P 0)).2 j)‖ ≤ E1 * bbs_u J g (j + 1) * |t| := by
    intro t n l j
    refine bbs_quot_err n ((ht.tay j _ (bbs_mem_dom.1 (hP t l).1 j)).trans (rem t l j)) ?_
    rw [ep t n j, map_smul, inv_smul_smul₀ n]
  have T2 : ∀ t, t ≠ 0 → |t| ≤ η → ∀ j, ‖t⁻¹ • (ρ j ((P t).1 j, (P t).2 j) - ρ j ((P 0).1 j, (P 0).2 j)) -
      L' j ((bbs_sc t (P t) (P 0)).1 j, (bbs_sc t (P t) (P 0)).2 j)‖ ≤ E1 * bbs_u J g (j + 1) * |t| := by
    intro t n l j
    refine bbs_quot_err n ((ht.tay' j _ (bbs_mem_dom.1 (hP t l).1 j)).trans (rem t l j)) ?_
    rw [ep t n j, map_smul, inv_smul_smul₀ n]
  have it := bbs_iter (p := q₁) (q := q₂) (e := C1 * ((E1 + E2) * (|t₁| + |t₂|))) (D := A + A) hp s.θ0 s.θ1
    (by positivity) (by positivity) (s1.trans s2.symm) (fun D hD hN => by
      have st := bbs_stab h s (D := D) (e := (E1 + E2) * (|t₁| + |t₂|)) (t := 0) hD (by positivity)
        (kn := fun j => ‖q₁.1 j - q₂.1 j‖) (kn' := fun j => ‖q₁.1 j - q₂.1 j‖) (v := fun j => q₁.2 j - q₂.2 j)
        (r := fun j => t₁⁻¹ • (bbs_r c g zb mb ρ (P t₁) j - bbs_r c g zb mb ρ (P 0) j)
          - t₂⁻¹ • (bbs_r c g zb mb ρ (P t₂) j - bbs_r c g zb mb ρ (P 0) j))
        (x := fun j => (q₁.2 j).1 - (q₂.2 j).1) (y := fun j => (q₁.2 j).2.1 - (q₂.2 j).2.1)
        (m := fun j => (q₁.2 j).2.2 - (q₂.2 j).2.2)
        (fun j => (hN j).1) (hN.norm_v hp hD) ?_ ?_ ?_ ?_ ?_
      · intro j
        have := st j
        rwa [zero_add] at this
      · simp [hq1, hq2, bbs_sc, r0.k0, r1.k0, r2.k0]
      · intro j
        have e1 : q₁.1 (j + 1) = t₁⁻¹ • (ψ j ((P t₁).1 j, (P t₁).2 j) - ψ j ((P 0).1 j, (P 0).2 j)) := by
          rw [← r1.ks, ← r0.ks]; rfl
        have e2 : q₂.1 (j + 1) = t₂⁻¹ • (ψ j ((P t₂).1 j, (P t₂).2 j) - ψ j ((P 0).1 j, (P 0).2 j)) := by
          rw [← r2.ks, ← r0.ks]; rfl
        have f1 := T1 t₁ n1 l1 j
        have f2 := T1 t₂ n2 l2 j
        rw [← e1] at f1
        rw [← e2] at f2
        rw [bbs_three (q₁.1 (j + 1)) (q₂.1 (j + 1)) (L j (q₁.1 j, q₁.2 j)) (L j (q₂.1 j, q₂.2 j)), ← map_sub]
        refine (norm_add_le _ _).trans (add_le_add (ht.lk j _) ((norm_sub_le _ _).trans ?_))
        have up := (bbs_u_pos h (j + 1)).le
        have : 0 ≤ E2 * (|t₁| + |t₂|) * bbs_u J g (j + 1) := by positivity
        calc _ ≤ _ := add_le_add f1 f2
          _ ≤ _ := by linarith
      · simp only [hq1, hq2, bbs_sc, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, r1.v0, r2.v0, r0.v0]
        rw [show g 0 + t₁ - (g 0 + 0) = t₁ by ring, show g 0 + t₂ - (g 0 + 0) = t₂ by ring,
          inv_mul_cancel₀ n1, inv_mul_cancel₀ n2]
        simp
      · have := ((r1.lin.sub r0.lin).smul t₁⁻¹).sub ((r2.lin.sub r0.lin).smul t₂⁻¹)
        convert this using 2 <;>
        simp only [hq1, hq2, bbs_sc, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
          sub_sub_sub_cancel_right]
      · intro j
        have ev : ∀ t, t ≠ 0 → (P t).2 j - bbs_Vb g zb mb j =
            ((P 0).2 j - bbs_Vb g zb mb j) + t • (bbs_sc t (P t) (P 0)).2 j := by
          intro t n
          simp only [bbs_sc, smul_inv_smul₀ n]; abel
        have sp : t₁⁻¹ • (bbs_r c g zb mb ρ (P t₁) j - bbs_r c g zb mb ρ (P 0) j)
            - t₂⁻¹ • (bbs_r c g zb mb ρ (P t₂) j - bbs_r c g zb mb ρ (P 0) j) =
            (t₁⁻¹ • (bbs_Q c j ((P t₁).2 j - bbs_Vb g zb mb j) - bbs_Q c j ((P 0).2 j - bbs_Vb g zb mb j)) -
             t₂⁻¹ • (bbs_Q c j ((P t₂).2 j - bbs_Vb g zb mb j) - bbs_Q c j ((P 0).2 j - bbs_Vb g zb mb j))) +
            (t₁⁻¹ • (ρ j ((P t₁).1 j, (P t₁).2 j) - ρ j ((P 0).1 j, (P 0).2 j)) -
             t₂⁻¹ • (ρ j ((P t₂).1 j, (P t₂).2 j) - ρ j ((P 0).1 j, (P 0).2 j))) := by
          simp only [bbs_r, smul_sub, smul_add]; abel
        have cj := ch j
        have wp := bbs_w_pos h j
        have q4 : ∀ (q : bbs_St E) (t : ℝ), bbs_N J g a H A q (fun _ => 0, fun _ => 0) →
            ‖t • bbs_Q c j (q.2 j)‖ ≤ E2 * bbs_u J g j * |t| := by
          intro q t hq
          have nv := hq.norm_v hp A0.le j
          simp only [sub_zero] at nv
          have := bbs_Q_lip h j (v' := 0) nv (by rw [norm_zero]; positivity)
          have z : bbs_Q c j 0 = 0 := by simp [bbs_Q]
          rw [z, sub_zero, sub_zero] at this
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right (this.trans ?_) (abs_nonneg t)
          calc _ ≤ bbs_C3 c.Λ c.γ B T * flow_chi J j * (A * (H * bbs_w g j)) * (A * (H * bbs_w g j)) := by gcongr
            _ = bbs_C3 c.Λ c.γ B T * A ^ 2 * H ^ 2 * flow_chi J j * (bbs_w g j * bbs_w g j) := by ring
            _ ≤ bbs_C3 c.Λ c.γ B T * A ^ 2 * H ^ 2 * flow_chi J j * (ε * g j ^ 3) :=
                mul_le_mul_of_nonneg_left (bbs_ww h j).1 (by positivity)
            _ = _ := by rw [hE2, bbs_u]; ring
        have f1 := T2 t₁ n1 l1 j
        have f2 := T2 t₂ n2 l2 j
        have uu := bbs_u_anti h j
        rw [sp, ev t₁ n1, ev t₂ n2, bbs_Q_quot c j _ _ _ n1 n2,
          bbs_three (t₁⁻¹ • (ρ j ((P t₁).1 j, (P t₁).2 j) - ρ j ((P 0).1 j, (P 0).2 j))) _
            (L' j (q₁.1 j, q₁.2 j)) (L' j (q₂.1 j, q₂.2 j)), ← map_sub]
        have g1 := bbs_dQ_le h j (d := q₁.2 j - q₂.2 j) (dv0 j)
        have g2 := (norm_sub_le (t₁ • bbs_Q c j (q₁.2 j)) (t₂ • bbs_Q c j (q₂.2 j))).trans
          (add_le_add (q4 q₁ t₁ s1) (q4 q₂ t₂ s2))
        have g3 := ht.lk' j ((q₁.1 j, q₁.2 j) - (q₂.1 j, q₂.2 j))
        have g4 := (norm_sub_le _ _).trans (add_le_add f1 f2)
        have g5 : E1 * bbs_u J g (j + 1) * |t₁| + E1 * bbs_u J g (j + 1) * |t₂| ≤
            E1 * bbs_u J g j * (|t₁| + |t₂|) := by
          have := mul_le_mul_of_nonneg_left uu (mul_nonneg E10 ab)
          linarith
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
        simp only [Prod.fst_sub, Prod.snd_sub] at g3
        calc _ ≤ _ := add_le_add (add_le_add g1 g2) (add_le_add g3 (g4.trans g5))
          _ = _ := by ring)
  refine it.mono hp (le_of_eq ?_)
  field_simp

/-- **Differentiability in `g_0`**, at a fixed reference flow: for a family `P t` of flows with start `g_0 + t` in the domain,
all `K_j` and `V_j` are differentiable at `t = 0`, and `|∂V_j| ≤ C_r g_j²/g_0²` with `C_r` independent of `g_0`. For `j = 0` this
bounds `∂z_0/∂g_0` and `∂μ_0/∂g_0`. -/
theorem bbs_diff [∀ j, CompleteSpace (E j)] (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (s' : bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M θ (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {P : ℝ → bbs_St E} {η : ℝ} (hη : 0 < η)
    (hP : ∀ t, |t| ≤ η → bbs_N J g a H 1 (P t) (bbs_o E g zb mb) ∧ bbs_Rel c g zb mb ψ ρ t (P t) (P t))
    {L L'} (ht : bbs_Tay J g zb mb a H κ M ψ ρ (P 0) L L') (j : ℕ) :
    (∃ K', HasDerivAt (fun t => (P t).1 j) K' 0) ∧ ∃ V' : ℝ × ℝ × ℝ, HasDerivAt (fun t => (P t).2 j) V' 0 ∧
      ‖V'‖ ≤ bbs_Cr c.Λ c.γ B cc N T * (g j ^ 2 / g 0 ^ 2) := by
  obtain ⟨C, hC⟩ := bbs_quot_cauchy h s hl hη.le hP ht
  have hp := bbs_pos h s.a0.le s.H0.le
  have g20 : 0 < g 0 ^ 2 := pow_pos (bbs_gp h 0) 2
  have C0 : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 → |t₁| ≤ η → |t₂| ≤ η →
      bbs_N J g a H (|C| * (|t₁| + |t₂|)) (bbs_sc t₁ (P t₁) (P 0)) (bbs_sc t₂ (P t₂) (P 0)) :=
    fun t₁ t₂ n1 n2 l1 l2 => (hC t₁ t₂ n1 n2 l1 l2).mono hp
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  constructor
  · refine bbs_deriv_of_cauchy (C := |C| * (a * bbs_u J g j)) hη fun t₁ t₂ n1 n2 l1 l2 => ?_
    have := (C0 t₁ t₂ n1 n2 l1 l2 j).1
    exact this.trans (le_of_eq (by ring))
  · obtain ⟨V', hV'⟩ := bbs_deriv_of_cauchy (f := fun t => (P t).2 j) (C := |C| * (H * bbs_w g j)) hη
      fun t₁ t₂ n1 n2 l1 l2 => by
        have := (C0 t₁ t₂ n1 n2 l1 l2).norm_v hp (by positivity) j
        exact this.trans (le_of_eq (by ring))
    refine ⟨V', hV', ?_⟩
    have sl := (hasDerivAt_iff_tendsto_slope.1 hV').norm
    refine le_of_tendsto sl ?_
    have nb : {t : ℝ | |t| < η} ∈ 𝓝 (0 : ℝ) := by
      have := Metric.ball_mem_nhds (0 : ℝ) hη
      simpa [Metric.ball, Real.dist_eq] using this
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nb] with t t1 t2
    have t0 : 0 < |t| := abs_pos.2 t1
    have Cr0 : 0 ≤ bbs_Cr c.Λ c.γ B cc N T := by
      obtain ⟨-, A0, -, -⟩ := bbs_const_pos h
      have := h.T0
      have := flow_cs_pos h.A1
      unfold bbs_Cr; positivity
    obtain ⟨d, r⟩ := hP t (le_of_lt t2)
    obtain ⟨d0, r0⟩ := hP 0 (by simpa using hη.le)
    obtain ⟨b1, b2, b3⟩ := bbs_refine h s s' hl d d0 r r0 (τ' := |t| / g 0 ^ 2)
      (by rw [sub_zero, div_mul_cancel₀ _ g20.ne']) j
    have e : ∀ {y : ℝ}, y ≤ bbs_Cr c.Λ c.γ B cc N T * (|t| / g 0 ^ 2) * (flow_chi J j * g j ^ 2) →
        y ≤ bbs_Cr c.Λ c.γ B cc N T * (|t| / g 0 ^ 2) * g j ^ 2 := fun hy =>
      hy.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (flow_chi_le_one J j)) (by positivity))
    have nn : ‖(P t).2 j - (P 0).2 j‖ ≤ bbs_Cr c.Λ c.γ B cc N T * (|t| / g 0 ^ 2) * g j ^ 2 :=
      max_le b1 (max_le (e b2) (e b3))
    rw [slope_def_module, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ t0]
    exact nn.trans (le_of_eq (by ring))

end
end Rg
