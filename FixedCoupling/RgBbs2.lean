import FixedCoupling.RgBbs

/-!
# Flow near a non-hyperbolic fixed point, part 2: fixed point and basic estimate

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, Theorem 1.4 of arXiv 1211.2477 as quoted there.

* `bbs_N`: distance of two sequences `(K_j, V_j)` in the norm with weights `a χ_j g_j³`, `H w_j`, `H χ_j w_j`, `H χ_j w_j`;
  the unit ball around `(0, V̄)` is the product of the domains `D_j` of (fdom) (`bbs_Dom`);
* `bbs_fix`: fixed point of a contraction in this norm, `E_j` complete;
* `bbs_Lip`: the part of (A3) that is used for existence and uniqueness: `‖ψ_j(0,V)‖ ≤ R χ_{j+1} g_{j+1}³`, `‖ρ_j‖ ≤ M χ_{j+1} g_{j+1}³`, and
  Lipschitz bounds with `κ, M` in `K` and `M χ_{j+1} g_{j+1}²` in `V`;
* `bbs_Small`: explicit conditions of smallness;
* `bbs_stab`: one step of the estimate for differences of flows, with an error term.

Difference: the text's (A3) has derivatives; `bbs_A3a.lip` in `RgBbs4` derives `bbs_Lip` from them.
-/

open Finset Filter Topology

namespace Rg

/-! ### A fixed point of a contraction in weighted sequences -/
section Fix
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]

/-- sequences `(K_j)_j`, `(v_j)_j` -/
abbrev bbs_St (E : ℕ → Type*) := (∀ j, E j) × (ℕ → ℝ × ℝ × ℝ)

/-- distance at most `D` in the norm with the weights `a χ_j g_j³` for `K`, `H w_j` for `g`, `H χ_j w_j` for `z, μ` -/
def bbs_N (J : ℕ∞) (g : ℕ → ℝ) (a H D : ℝ) (p q : bbs_St E) : Prop := ∀ j,
  ‖p.1 j - q.1 j‖ ≤ D * (a * bbs_u J g j) ∧ |(p.2 j).1 - (q.2 j).1| ≤ D * (H * bbs_w g j) ∧
  |(p.2 j).2.1 - (q.2 j).2.1| ≤ D * (H * (flow_chi J j * bbs_w g j)) ∧
  |(p.2 j).2.2 - (q.2 j).2.2| ≤ D * (H * (flow_chi J j * bbs_w g j))

variable {J : ℕ∞} {g : ℕ → ℝ} {a H D D' : ℝ} {p q r : bbs_St E}

theorem bbs_N.symm (h : bbs_N J g a H D p q) : bbs_N J g a H D q p := fun j => by
  obtain ⟨h1, h2, h3, h4⟩ := h j
  exact ⟨by rwa [norm_sub_rev], by rwa [abs_sub_comm], by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

theorem bbs_N.trans (h : bbs_N J g a H D p q) (h' : bbs_N J g a H D' q r) : bbs_N J g a H (D + D') p r :=
  fun j => by
  obtain ⟨h1, h2, h3, h4⟩ := h j
  obtain ⟨k1, k2, k3, k4⟩ := h' j
  rw [add_mul, add_mul, add_mul]
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 k1),
    (abs_sub_le _ _ _).trans (add_le_add h2 k2), (abs_sub_le _ _ _).trans (add_le_add h3 k3),
    (abs_sub_le _ _ _).trans (add_le_add h4 k4)⟩

/-- the weights are nonnegative -/
structure bbs_Pos (J : ℕ∞) (g : ℕ → ℝ) (a H : ℝ) : Prop where
  k : ∀ j, 0 ≤ a * bbs_u J g j
  x : ∀ j, 0 ≤ H * bbs_w g j
  y : ∀ j, 0 ≤ H * (flow_chi J j * bbs_w g j)
  yx : ∀ j, H * (flow_chi J j * bbs_w g j) ≤ H * bbs_w g j

theorem bbs_N.mono (hp : bbs_Pos J g a H) (h : bbs_N J g a H D p q) (hD : D ≤ D') : bbs_N J g a H D' p q :=
  fun j => by
  obtain ⟨h1, h2, h3, h4⟩ := h j
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hD (hp.k j)), h2.trans (mul_le_mul_of_nonneg_right hD (hp.x j)),
    h3.trans (mul_le_mul_of_nonneg_right hD (hp.y j)), h4.trans (mul_le_mul_of_nonneg_right hD (hp.y j))⟩

theorem bbs_N.norm_v (hp : bbs_Pos J g a H) (hD : 0 ≤ D) (h : bbs_N J g a H D p q) (j : ℕ) :
    ‖p.2 j - q.2 j‖ ≤ D * (H * bbs_w g j) := by
  obtain ⟨-, h2, h3, h4⟩ := h j
  have := mul_le_mul_of_nonneg_left (hp.yx j) hD
  exact max_le h2 (max_le (h3.trans this) (h4.trans this))

/-- a closed condition -/
theorem bbs_N_closed {s : ℕ → bbs_St E} {x : bbs_St E} (h1 : ∀ j, Tendsto (fun n => (s n).1 j) atTop (𝓝 (x.1 j)))
    (h2 : ∀ j, Tendsto (fun n => (s n).2 j) atTop (𝓝 (x.2 j))) (h : ∀ᶠ n in atTop, bbs_N J g a H D (s n) p) :
    bbs_N J g a H D x p := fun j => by
  have a1 := ((h1 j).sub_const (p.1 j)).norm
  have v1 := (h2 j).fst_nhds
  have v2 := (h2 j).snd_nhds.fst_nhds
  have v3 := (h2 j).snd_nhds.snd_nhds
  exact ⟨le_of_tendsto a1 (h.mono fun n hn => (hn j).1),
    le_of_tendsto (v1.sub_const _).abs (h.mono fun n hn => (hn j).2.1),
    le_of_tendsto (v2.sub_const _).abs (h.mono fun n hn => (hn j).2.2.1),
    le_of_tendsto (v3.sub_const _).abs (h.mono fun n hn => (hn j).2.2.2)⟩

theorem bbs_N_eq (h : ∀ D, 0 < D → bbs_N J g a H D p q) : p = q := by
  have lim : ∀ A : ℝ, Tendsto (fun D : ℝ => D * A) (𝓝[>] 0) (𝓝 0) := fun A => by
    have : Tendsto (fun D : ℝ => D * A) (𝓝 0) (𝓝 (0 * A)) := tendsto_id.mul_const A
    rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have z : ∀ {t A : ℝ}, (∀ D, 0 < D → |t| ≤ D * A) → t = 0 := fun {t A} ht =>
    abs_nonpos_iff.1 (ge_of_tendsto (lim A) (ev.mono ht))
  refine Prod.ext (funext fun j => ?_) (funext fun j => Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact sub_eq_zero.1 (norm_eq_zero.1 (z fun D hD => by rw [abs_norm]; exact (h D hD j).1))
  · exact sub_eq_zero.1 (z fun D hD => (h D hD j).2.1)
  · exact sub_eq_zero.1 (z fun D hD => (h D hD j).2.2.1)
  · exact sub_eq_zero.1 (z fun D hD => (h D hD j).2.2.2)

/-- **Fixed point of a contracting relation on the unit ball around `o`.** -/
theorem bbs_fix [∀ j, CompleteSpace (E j)] (hp : bbs_Pos J g a H) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (o : bbs_St E) (Rel : bbs_St E → bbs_St E → Prop)
    (ex : ∀ x, bbs_N J g a H 1 x o → ∃ y, bbs_N J g a H 1 y o ∧ Rel x y)
    (con : ∀ x x' y y' D, 0 ≤ D → bbs_N J g a H 1 x o → bbs_N J g a H 1 x' o → bbs_N J g a H D x x' →
      Rel x y → Rel x' y' → bbs_N J g a H (θ * D) y y') :
    ∃ x, bbs_N J g a H 1 x o ∧ Rel x x := by
  choose f f1 f2 using ex
  let F : {x // bbs_N J g a H 1 x o} → {x // bbs_N J g a H 1 x o} := fun x => ⟨f x.1 x.2, f1 x.1 x.2⟩
  have F2 : ∀ x, Rel x.1 (F x).1 := fun x => f2 x.1 x.2
  have o1 : bbs_N J g a H 1 o o := fun j => by
    simpa using ⟨hp.k j, hp.x j, hp.y j⟩
  let s : ℕ → {x // bbs_N J g a H 1 x o} := fun n => F^[n] ⟨o, o1⟩
  have ss : ∀ n, s (n + 1) = F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have st : ∀ n, bbs_N J g a H (θ ^ n) (s n).1 (s (n + 1)).1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact (s 1).2.symm
    | succ n ih =>
      have := con _ _ _ _ _ (pow_nonneg h0 n) (s n).2 (s (n + 1)).2 ih (F2 _) (F2 _)
      rwa [← ss, ← ss, ← pow_succ'] at this
  have q0 : 0 < 1 - θ := by linarith
  have tr : ∀ n k, bbs_N J g a H (θ ^ n * (1 - θ ^ k) / (1 - θ)) (s n).1 (s (n + k)).1 := by
    intro n k
    induction k with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, zero_div, add_zero]
      intro j; simp
    | succ k ih =>
      refine ((ih.trans (st (n + k)))).mono hp (le_of_eq ?_)
      rw [pow_add, pow_succ]; field_simp; ring
  have tr' : ∀ n k, bbs_N J g a H (θ ^ n / (1 - θ)) (s n).1 (s (n + k)).1 := fun n k =>
    (tr n k).mono hp (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg h0 n) (by linarith [pow_nonneg h0 k])) q0.le)
  have c1 : ∀ j, CauchySeq fun n => (s n).1.1 j := fun j =>
    cauchySeq_of_le_geometric θ (a * bbs_u J g j) h1 fun n => by
      rw [dist_eq_norm, mul_comm]; exact (st n j).1
  have c2 : ∀ j, CauchySeq fun n => (s n).1.2 j := fun j =>
    cauchySeq_of_le_geometric θ (H * bbs_w g j) h1 fun n => by
      rw [dist_eq_norm, mul_comm]; exact (st n).norm_v hp (pow_nonneg h0 n) j
  choose K hK using fun j => cauchySeq_tendsto_of_complete (c1 j)
  choose v hv using fun j => cauchySeq_tendsto_of_complete (c2 j)
  let x : bbs_St E := (K, v)
  have xb : bbs_N J g a H 1 x o := bbs_N_closed hK hv (Eventually.of_forall fun n => (s n).2)
  have xs : ∀ n, bbs_N J g a H (θ ^ n / (1 - θ)) x (s n).1 := fun n =>
    bbs_N_closed hK hv (eventually_atTop.2 ⟨n, fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact (tr' n k).symm⟩)
  have e : f x xb = x := by
    refine bbs_N_eq (J := J) (g := g) (a := a) (H := H) fun D hD => ?_
    have l : Tendsto (fun n => θ * (θ ^ n / (1 - θ)) + θ ^ (n + 1) / (1 - θ)) atTop (𝓝 0) := by
      have a1 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).div_const (1 - θ)
      have a2 := a1.const_mul θ
      have a3 := a1.comp (tendsto_add_atTop_nat 1)
      simpa using a2.add a3
    obtain ⟨n, hn⟩ := (l.eventually (gt_mem_nhds hD)).exists
    have c := con _ _ _ _ _ (div_nonneg (pow_nonneg h0 n) q0.le) xb (s n).2 (xs n) (f2 x xb) (F2 (s n))
    rw [← ss] at c
    exact (c.trans (xs (n + 1)).symm).mono hp hn.le
  exact ⟨x, xb, by have := f2 x xb; rwa [e] at this⟩

end Fix

/-! ### The perturbed map -/

/-- the reference triangular flow as a sequence in `ℝ³` -/
def bbs_Vb (g zb mb : ℕ → ℝ) (j : ℕ) : ℝ × ℝ × ℝ := (g j, zb j, mb j)

/-- quadratic part of `φ̄_j(V̄_j + v) - φ̄_j(V̄_j)` -/
def bbs_Q (c : bbs_Coef) (j : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(c.β j * (v.1 * v.1)), -(c.θ j * (v.1 * v.1)),
    -(c.Λ * c.γ * c.β j * (v.1 * v.2.2)) - c.ξ j * (v.1 * v.1) - c.π j * (v.1 * v.2.1))

/-- The domain `D_j`, formula (fdom). -/
def bbs_Dom {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H : ℝ) (j : ℕ) :
    Set (E j × ℝ × ℝ × ℝ) :=
  {p | ‖p.1‖ ≤ a * bbs_u J g j ∧ |p.2.1 - g j| ≤ H * bbs_w g j ∧
    |p.2.2.1 - zb j| ≤ H * (flow_chi J j * bbs_w g j) ∧ |p.2.2.2 - mb j| ≤ H * (flow_chi J j * bbs_w g j)}

/-- The part of (A3) that is used for existence and uniqueness, with Lipschitz bounds in place of first derivatives. -/
structure bbs_Lip {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H R κ M : ℝ)
    (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  psi0 : ∀ j V, ((0 : E j), V) ∈ bbs_Dom (E := E) J g zb mb a H j → ‖ψ j (0, V)‖ ≤ R * bbs_u J g (j + 1)
  psiL : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ q ∈ bbs_Dom (E := E) J g zb mb a H j,
    ‖ψ j p - ψ j q‖ ≤ κ * ‖p.1 - q.1‖ + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖p.2 - q.2‖
  rho : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ‖ρ j p‖ ≤ M * bbs_u J g (j + 1)
  rhoL : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ q ∈ bbs_Dom (E := E) J g zb mb a H j,
    ‖ρ j p - ρ j q‖ ≤ M * ‖p.1 - q.1‖ + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖p.2 - q.2‖

/-- A flow of the maps `(K, V) ↦ (ψ_j(K,V), φ̄_j(V) + ρ_j(K,V))`. -/
structure bbs_Flow {E : ℕ → Type*} (c : bbs_Coef) (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1))
    (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : ∀ j, E j) (V : ℕ → ℝ × ℝ × ℝ) : Prop where
  hK : ∀ j, K (j + 1) = ψ j (K j, V j)
  hV : ∀ j, V (j + 1) = bbs_phi c j (V j) + ρ j (K j, V j)

/-- constant of the quadratic part -/
def bbs_C3 (Λ γ B T : ℝ) : ℝ := 2 * ((1 + Λ * γ) * B + 3 * T)

/-- The conditions of smallness. `τ` allows for a start `g_0 + t`, `|t| ≤ τ g_0²`. `θ` is the rate of contraction, `b H` the size of
the solution. For `H` large and `g_0` small they hold, see `bbs_small`. -/
structure bbs_Small (C0 C3 B a H R κ M τ θ b g0 : ℝ) : Prop where
  a0 : 0 < a
  H0 : 0 < H
  κ0 : 0 ≤ κ
  M0 : 0 ≤ M
  θ0 : 0 ≤ θ
  θ1 : θ < 1
  b1 : b ≤ 1
  k1 : 3 * B * g0 < 1
  k2 : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g0)
  k3 : 2 * κ * a / (1 - 3 * B * g0) + 4 * M * H * (g0 * |Real.log g0| ^ 2) ≤ θ * a
  v1 : C0 * (M * a + (M * H + C3 * H ^ 2) * (g0 * |Real.log g0| ^ 2)) ≤ θ * H
  v2 : C0 * (τ + (M + C3 * H ^ 2 * (g0 * |Real.log g0| ^ 2))) ≤ b * H

section
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

theorem bbs_pos (h : bbs_Hyp c J B cc N T g zb mb) (ha : 0 ≤ a) (hH : 0 ≤ H) : bbs_Pos J g a H where
  k j := mul_nonneg ha (bbs_u_pos h j).le
  x j := mul_nonneg hH (bbs_w_pos h j).le
  y j := mul_nonneg hH (mul_nonneg (flow_chi_pos J j).le (bbs_w_pos h j).le)
  yx j := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (bbs_w_pos h j).le (flow_chi_le_one J j)) hH

theorem bbs_C0_pos (h : bbs_Hyp c J B cc N T g zb mb) : 0 < bbs_C0 c.Λ c.γ B cc N T := by
  obtain ⟨-, A0, X1, Y0⟩ := bbs_const_pos h
  have := h.T0
  have X0 : 0 ≤ bbs_Cx cc N := by linarith
  have : 0 ≤ bbs_A c.Λ c.γ B cc N T * bbs_Cx cc N + T * bbs_Cy cc N T := by positivity
  rw [bbs_C0]; linarith

theorem bbs_C3_pos (h : bbs_Hyp c J B cc N T g zb mb) : 0 ≤ bbs_C3 c.Λ c.γ B T := by
  have := h.T0
  have := h.A1.B0
  have := h.hγ
  have : 0 ≤ c.Λ := by linarith [h.hΛ]
  unfold bbs_C3; positivity

/-- `w_j² ≤ (g_0 log² g_0) g_j³` and `g_j² w_j ≤ (g_0 log² g_0) g_j³` -/
theorem bbs_ww (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) :
    bbs_w g j * bbs_w g j ≤ (g 0 * |Real.log (g 0)| ^ 2) * g j ^ 3 ∧
    g j ^ 2 * bbs_w g j ≤ (g 0 * |Real.log (g 0)| ^ 2) * g j ^ 3 := by
  have p := pow_pos (bbs_gp h j) 3
  have h2 := mul_le_mul_of_nonneg_right (bbs_glog h 2 le_rfl j) p.le
  have h1 := mul_le_mul_of_nonneg_right (bbs_glog h 1 (by norm_num) j) p.le
  rw [bbs_w]
  constructor
  · refine le_trans (le_of_eq (by ring)) h2
  · refine le_trans (le_of_eq (by ring)) h1

/-- the quadratic part is Lipschitz with a small constant -/
theorem bbs_Q_lip (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) {v v' : ℝ × ℝ × ℝ} {S : ℝ} (hv : ‖v‖ ≤ S)
    (hv' : ‖v'‖ ≤ S) :
    ‖bbs_Q c j v - bbs_Q c j v'‖ ≤ bbs_C3 c.Λ c.γ B T * flow_chi J j * S * ‖v - v'‖ := by
  have S0 : 0 ≤ S := (norm_nonneg v).trans hv
  have T0 := h.T0
  have B0 := h.A1.B0
  have hγ := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith [h.hΛ]
  have ch := (flow_chi_pos J j).le
  have mulb : ∀ {x x' y y' : ℝ}, |x| ≤ S → |y'| ≤ S → |x - x'| ≤ ‖v - v'‖ → |y - y'| ≤ ‖v - v'‖ →
      |x * y - x' * y'| ≤ 2 * S * ‖v - v'‖ := by
    intro x x' y y' h1 h2 h3 h4
    rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul h1 h4 (abs_nonneg _) S0
    have a2 := mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _)
    linarith
  have x1 : |v.1| ≤ S := (norm_fst_le v).trans hv
  have x2 : |v'.1| ≤ S := (norm_fst_le v').trans hv'
  have y2 : |v'.2.1| ≤ S := ((norm_fst_le v'.2).trans (norm_snd_le v')).trans hv'
  have z2 : |v'.2.2| ≤ S := ((norm_snd_le v'.2).trans (norm_snd_le v')).trans hv'
  have dx : |v.1 - v'.1| ≤ ‖v - v'‖ := norm_fst_le (v - v')
  have dy : |v.2.1 - v'.2.1| ≤ ‖v - v'‖ := (norm_fst_le (v - v').2).trans (norm_snd_le (v - v'))
  have dz : |v.2.2 - v'.2.2| ≤ ‖v - v'‖ := (norm_snd_le (v - v').2).trans (norm_snd_le (v - v'))
  have xx := mulb x1 x2 dx dx
  have xy := mulb x1 y2 dx dy
  have xz := mulb x1 z2 dx dz
  have hb : |c.β j| ≤ B * flow_chi J j := by rw [abs_of_nonneg (h.A1.nonneg j)]; exact h.A1.le j
  have t : ∀ {co A p : ℝ}, |co| ≤ A * flow_chi J j → |p| ≤ 2 * S * ‖v - v'‖ → 0 ≤ A →
      |co * p| ≤ A * (2 * flow_chi J j * S * ‖v - v'‖) := by
    intro co A p h1 h2 hA
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  set X := 2 * flow_chi J j * S * ‖v - v'‖ with hX
  have X0 : 0 ≤ X := by positivity
  have hC : bbs_C3 c.Λ c.γ B T * flow_chi J j * S * ‖v - v'‖ = ((1 + c.Λ * c.γ) * B + 3 * T) * X := by
    rw [bbs_C3, hX]; ring
  rw [hC]
  have q1 : 0 ≤ c.Λ * c.γ * B * X := by positivity
  have q2 : 0 ≤ T * X := by positivity
  have q3 : 0 ≤ B * X := by positivity
  have g1 := t hb xx B0.le
  have g2 := t (h.hθ j) xx T0
  have g3 : |c.Λ * c.γ * c.β j * (v.1 * v.2.2 - v'.1 * v'.2.2)| ≤ c.Λ * c.γ * B * X := by
    rw [mul_assoc (c.Λ * c.γ) (c.β j), abs_mul, abs_of_nonneg (by positivity : 0 ≤ c.Λ * c.γ), mul_assoc (c.Λ * c.γ) B]
    exact mul_le_mul_of_nonneg_left (t hb xz B0.le) (by positivity)
  have g4 := t (h.hξ j) xx T0
  have g5 := t (h.hπ j) xy T0
  refine max_le ?_ (max_le ?_ ?_)
  · change |-(c.β j * (v.1 * v.1)) - -(c.β j * (v'.1 * v'.1))| ≤ _
    rw [show -(c.β j * (v.1 * v.1)) - -(c.β j * (v'.1 * v'.1)) = -(c.β j * (v.1 * v.1 - v'.1 * v'.1)) by ring,
      abs_neg]
    linarith
  · change |-(c.θ j * (v.1 * v.1)) - -(c.θ j * (v'.1 * v'.1))| ≤ _
    rw [show -(c.θ j * (v.1 * v.1)) - -(c.θ j * (v'.1 * v'.1)) = -(c.θ j * (v.1 * v.1 - v'.1 * v'.1)) by ring,
      abs_neg]
    linarith
  · change |-(c.Λ * c.γ * c.β j * (v.1 * v.2.2)) - c.ξ j * (v.1 * v.1) - c.π j * (v.1 * v.2.1)
      - (-(c.Λ * c.γ * c.β j * (v'.1 * v'.2.2)) - c.ξ j * (v'.1 * v'.1) - c.π j * (v'.1 * v'.2.1))| ≤ _
    rw [show -(c.Λ * c.γ * c.β j * (v.1 * v.2.2)) - c.ξ j * (v.1 * v.1) - c.π j * (v.1 * v.2.1)
      - (-(c.Λ * c.γ * c.β j * (v'.1 * v'.2.2)) - c.ξ j * (v'.1 * v'.1) - c.π j * (v'.1 * v'.2.1))
      = -(c.Λ * c.γ * c.β j * (v.1 * v.2.2 - v'.1 * v'.2.2)) - c.ξ j * (v.1 * v.1 - v'.1 * v'.1)
        - c.π j * (v.1 * v.2.1 - v'.1 * v'.2.1) by ring]
    refine ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
    rw [abs_neg]
    linarith

/-- **One step of the estimate.** Old sequences `kn, v` of size `D`, new ones `kn', (x, y, m)` with an error `e`. -/
theorem bbs_stab (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    {D e t : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) {kn kn' : ℕ → ℝ} {v r : ℕ → ℝ × ℝ × ℝ} {x y m : ℕ → ℝ}
    (hk : ∀ j, kn j ≤ D * (a * bbs_u J g j)) (hv : ∀ j, ‖v j‖ ≤ D * (H * bbs_w g j))
    (k0 : kn' 0 ≤ 0)
    (ks : ∀ j, kn' (j + 1) ≤ κ * kn j + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v j‖ + e * bbs_u J g (j + 1))
    (x0 : |x 0| ≤ t * g 0 ^ 2) (hf : bbs_LinFlow c g zb mb x y m r)
    (hr : ∀ j, ‖r j‖ ≤ M * kn j + M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v j‖
      + bbs_C3 c.Λ c.γ B T * flow_chi J j * (H * bbs_w g j) * ‖v j‖ + e * bbs_u J g j) (j : ℕ) :
    kn' j ≤ (θ * D + (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * (t + e)) * (a * bbs_u J g j) ∧
    |x j| ≤ (θ * D + (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * (t + e)) * (H * bbs_w g j) ∧
    |y j| ≤ (θ * D + (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * (t + e)) * (H * (flow_chi J j * bbs_w g j)) ∧
    |m j| ≤ (θ * D + (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * (t + e)) * (H * (flow_chi J j * bbs_w g j)) := by
  have C0 := bbs_C0_pos h
  have C3 := bbs_C3_pos h
  set c0 := bbs_C0 c.Λ c.γ B cc N T
  set c3 := bbs_C3 c.Λ c.γ B T
  have t0 := bbs_tau h x0
  have a0 := s.a0
  have H0 := s.H0
  have M0 := s.M0
  have κ0 := s.κ0
  have θ0 := s.θ0
  set ε := g 0 * |Real.log (g 0)| ^ 2 with hε
  have ε0 : 0 ≤ ε := by have := bbs_gp h 0; positivity
  have up := bbs_u_pos h
  have wp := bbs_w_pos h
  have ch := flow_chi_pos J
  -- K
  have K : ∀ j, kn' j ≤ (θ * D + e / a) * (a * bbs_u J g j) := by
    intro j
    cases j with
    | zero => exact k0.trans (by have := up 0; positivity)
    | succ j =>
      refine (ks j).trans ?_
      have q := flow_cube h.rc j
      have q1 : 0 < 1 - 3 * B * g 0 := by linarith [s.k1]
      have uu : bbs_u J g j ≤ 2 / (1 - 3 * B * g 0) * bbs_u J g (j + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ q1]
        calc _ = flow_chi J j * ((1 - 3 * B * g 0) * g j ^ 3) := by rw [bbs_u]; ring
          _ ≤ (2 * flow_chi J (j + 1)) * g (j + 1) ^ 3 := mul_le_mul (flow_chi_succ J j) q
              (mul_nonneg q1.le (pow_pos (bbs_gp h j) 3).le) (by have := ch (j + 1); positivity)
          _ = _ := by rw [bbs_u]; ring
      have a1 : κ * kn j ≤ 2 * κ * a / (1 - 3 * B * g 0) * (D * bbs_u J g (j + 1)) := by
        calc _ ≤ κ * (D * (a * bbs_u J g j)) := mul_le_mul_of_nonneg_left (hk j) κ0
          _ ≤ κ * (D * (a * (2 / (1 - 3 * B * g 0) * bbs_u J g (j + 1)))) := by gcongr
          _ = _ := by ring
      have a2 : M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v j‖ ≤ 4 * M * H * ε * (D * bbs_u J g (j + 1)) := by
        have := ch (j + 1)
        have ww := (bbs_ww h (j + 1)).2
        calc _ ≤ M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * (D * (H * (4 * bbs_w g (j + 1)))) := by
              have := (hv j).trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (bbs_w_half h j) H0.le) hD)
              gcongr
          _ = 4 * M * H * D * flow_chi J (j + 1) * (g (j + 1) ^ 2 * bbs_w g (j + 1)) := by ring
          _ ≤ 4 * M * H * D * flow_chi J (j + 1) * (ε * g (j + 1) ^ 3) := by gcongr
          _ = _ := by rw [bbs_u]; ring
      have a3 := mul_le_mul_of_nonneg_right s.k3 (mul_nonneg hD (up (j + 1)).le)
      calc _ ≤ θ * a * (D * bbs_u J g (j + 1)) + e * bbs_u J g (j + 1) := by linarith
        _ = _ := by field_simp
  -- V
  have Rb : ∀ j, ‖r j‖ ≤ ((M * a + (M * H + c3 * H ^ 2) * ε) * D + e) * bbs_u J g j := by
    intro j
    refine (hr j).trans ?_
    obtain ⟨w1, w2⟩ := bbs_ww h j
    have cj := ch j
    have vj := hv j
    have b1 : M * kn j ≤ M * a * (D * bbs_u J g j) :=
      (mul_le_mul_of_nonneg_left (hk j) M0).trans (le_of_eq (by ring))
    have b2 : M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖v j‖ ≤ M * H * ε * (D * bbs_u J g j) := by
      have e1 := flow_chi_anti J (Nat.le_succ j)
      have e2 := pow_le_pow_left₀ (bbs_gp h (j + 1)).le (flow_g_anti h.rc (Nat.le_succ j)) 2
      calc _ ≤ M * (flow_chi J j * g j ^ 2) * (D * (H * bbs_w g j)) := by gcongr
        _ = M * H * D * flow_chi J j * (g j ^ 2 * bbs_w g j) := by ring
        _ ≤ M * H * D * flow_chi J j * (ε * g j ^ 3) := by gcongr
        _ = _ := by rw [bbs_u]; ring
    have b3 : c3 * flow_chi J j * (H * bbs_w g j) * ‖v j‖ ≤ c3 * H ^ 2 * ε * (D * bbs_u J g j) := by
      have := wp j
      calc _ ≤ c3 * flow_chi J j * (H * bbs_w g j) * (D * (H * bbs_w g j)) := by gcongr
        _ = c3 * H ^ 2 * D * flow_chi J j * (bbs_w g j * bbs_w g j) := by ring
        _ ≤ c3 * H ^ 2 * D * flow_chi J j * (ε * g j ^ 3) := by gcongr
        _ = _ := by rw [bbs_u]; ring
    linarith
  obtain ⟨X, Y, Mm⟩ := bbs_lin h (by positivity) x0 hf Rb j
  have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (ch j).le (wp j).le
  have G : c0 * (t + ((M * a + (M * H + c3 * H ^ 2) * ε) * D + e)) ≤ (θ * D + (1 / a + c0 / H) * (t + e)) * H := by
    have := mul_le_mul_of_nonneg_right s.v1 hD
    have e1 : (θ * D + (1 / a + c0 / H) * (t + e)) * H = θ * H * D + (H / a + c0) * (t + e) := by field_simp
    have : 0 ≤ H / a * (t + e) := by positivity
    rw [e1]; linarith
  refine ⟨(K j).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg a0.le (up j).le)), X.trans ?_, Y.trans ?_,
    Mm.trans ?_⟩
  · have : 0 ≤ t / a + c0 / H * (t + e) := by positivity
    have e1 : (1 / a + c0 / H) * (t + e) = e / a + (t / a + c0 / H * (t + e)) := by ring
    linarith
  · exact (mul_le_mul_of_nonneg_right G (wp j).le).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_right G cw).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_right G cw).trans (le_of_eq (by ring))

end
end Rg
