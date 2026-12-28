import FixedCoupling.RgBbs2

/-!
# Flow near a non-hyperbolic fixed point, part 3: existence and uniqueness with explicit conditions

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, Theorem 1.4 of arXiv 1211.2477 as quoted there.

* `bbs_rel_iff`: flows in the domain are the fixed points of the map "solve the linearised flow with the residuals of the old sequence";
* `bbs_exists_unique`: for a start `g_0 + t`, `|t| ≤ τ g_0²`, there is a flow with `K_0 = 0` in the domain with `b H`, and it is the only one in the
  domain with `H`;
* `bbs_compare`: two flows with starts `g_0 + t`, `g_0 + t'` differ by `O(|t - t'|/g_0²)` in the weighted norm.

Difference from the text: the start may differ from the reference `g_0` (needed for the derivative in `g_0`).
-/

open Finset Filter Topology

namespace Rg

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem bbs_LinFlow.sub {x y m x' y' m' : ℕ → ℝ} {r r' : ℕ → ℝ × ℝ × ℝ} (h : bbs_LinFlow c g zb mb x y m r)
    (h' : bbs_LinFlow c g zb mb x' y' m' r') :
    bbs_LinFlow c g zb mb (fun j => x j - x' j) (fun j => y j - y' j) (fun j => m j - m' j)
      (fun j => r j - r' j) where
  hx j := by rw [h.hx, h'.hx, Prod.fst_sub]; ring
  hy j := by rw [h.hy, h'.hy, Prod.snd_sub, Prod.fst_sub]; ring
  hm j := by rw [h.hm, h'.hm, Prod.snd_sub, Prod.snd_sub]; ring
  yl := by simpa using h.yl.sub h'.yl
  mb := by
    obtain ⟨A, hA⟩ := h.mb
    obtain ⟨A', hA'⟩ := h'.mb
    exact ⟨A + A', fun j => (abs_sub _ _).trans (add_le_add (hA j) (hA' j))⟩

/-- the centre `(0, V̄)` of the domain -/
def bbs_o (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)] (g zb mb : ℕ → ℝ) : bbs_St E :=
  (fun _ => 0, bbs_Vb g zb mb)

theorem bbs_mem_dom {p : bbs_St E} :
    bbs_N J g a H 1 p (bbs_o E g zb mb) ↔ ∀ j, (p.1 j, p.2 j) ∈ bbs_Dom J g zb mb a H j := by
  refine forall_congr' fun j => ?_
  simp only [bbs_o, bbs_Vb, sub_zero, one_mul, bbs_Dom, Set.mem_ofPred_eq]

/-- residual of the linearised flow -/
def bbs_r (c : bbs_Coef) (g zb mb : ℕ → ℝ) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : bbs_St E) (j : ℕ) :
    ℝ × ℝ × ℝ := bbs_Q c j (p.2 j - bbs_Vb g zb mb j) + ρ j (p.1 j, p.2 j)

/-- The map between sequences, whose fixed points are the flows: `q` is the solution of the linearised flow
with the residuals taken at `p`. -/
structure bbs_Rel (c : bbs_Coef) (g zb mb : ℕ → ℝ) (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1))
    (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) (p q : bbs_St E) : Prop where
  k0 : q.1 0 = 0
  ks : ∀ j, q.1 (j + 1) = ψ j (p.1 j, p.2 j)
  v0 : (q.2 0).1 = g 0 + t
  lin : bbs_LinFlow c g zb mb (fun j => (q.2 j).1 - g j) (fun j => (q.2 j).2.1 - zb j)
    (fun j => (q.2 j).2.2 - mb j) (bbs_r c g zb mb ρ p)

/-- `φ̄_j(V̄_j + v) = V̄_{j+1} + ` linear part `+` quadratic part -/
theorem bbs_expand (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) (V : ℝ × ℝ × ℝ) :
    bbs_phi c j V = bbs_Vb g zb mb (j + 1) + ((1 - 2 * (c.β j * g j)) * (V.1 - g j),
      (V.2.1 - zb j) - 2 * c.θ j * g j * (V.1 - g j),
      c.Λ * (1 - c.γ * (c.β j * g j)) * (V.2.2 - mb j)
      + ((-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j) * (V.1 - g j)
      - c.π j * g j * (V.2.1 - zb j))) + bbs_Q c j (V - bbs_Vb g zb mb j) := by
  obtain ⟨x, y, m⟩ := V
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [bbs_phi, bbs_Vb, bbs_Q, Prod.fst_add, Prod.fst_sub, h.rc.step j]; ring
  · simp only [bbs_phi, bbs_Vb, bbs_Q, Prod.fst_add, Prod.fst_sub, Prod.snd_add, h.zr j]; ring
  · simp only [bbs_phi, bbs_Vb, bbs_Q, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, h.mr j]; ring

theorem bbs_dom_lim (h : bbs_Hyp c J B cc N T g zb mb) (hH : 0 ≤ H) {v : ℕ → ℝ}
    (hv : ∀ j, |v j| ≤ H * (flow_chi J j * bbs_w g j)) : Tendsto v atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun j => H * (flow_chi J j * g j)) (fun j => (hv j).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bbs_w_le h j) (flow_chi_pos J j).le) hH
  · simpa using (flow_chi_g_tendsto h.A1 h.rc).const_mul H

/-- In the domain, the flows with `K_0 = 0`, `g`-coordinate `g_0 + t` at `0`, are the fixed points. -/
theorem bbs_rel_iff (h : bbs_Hyp c J B cc N T g zb mb) (hH : 0 ≤ H) {t : ℝ} {p : bbs_St E}
    (hp : bbs_N J g a H 1 p (bbs_o E g zb mb)) :
    bbs_Rel c g zb mb ψ ρ t p p ↔ p.1 0 = 0 ∧ (p.2 0).1 = g 0 + t ∧ bbs_Flow c ψ ρ p.1 p.2 := by
  constructor
  · intro r
    refine ⟨r.k0, r.v0, r.ks, fun j => ?_⟩
    have e1 := r.lin.hx j
    have e2 := r.lin.hy j
    have e3 := r.lin.hm j
    rw [bbs_expand h]
    simp only [bbs_r, Prod.fst_add, Prod.snd_add] at e1 e2 e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [bbs_Vb, Prod.fst_add] at e1 ⊢; linarith
    · simp only [bbs_Vb, Prod.fst_add, Prod.snd_add] at e2 ⊢; linarith
    · simp only [bbs_Vb, Prod.snd_add] at e3 ⊢; linarith
  · rintro ⟨h1, h2, f⟩
    have y3 : ∀ j, |(p.2 j).2.1 - zb j| ≤ H * (flow_chi J j * bbs_w g j) := fun j => by
      simpa [bbs_o, bbs_Vb] using (hp j).2.2.1
    have y4 : ∀ j, |(p.2 j).2.2 - mb j| ≤ H * (flow_chi J j * bbs_w g j) := fun j => by
      simpa [bbs_o, bbs_Vb] using (hp j).2.2.2
    refine ⟨h1, f.hK, h2, ⟨fun j => ?_, fun j => ?_, fun j => ?_, bbs_dom_lim h hH y3, ?_⟩⟩
    · have := congrArg Prod.fst (f.hV j)
      rw [bbs_expand h] at this
      simp only [bbs_r, bbs_Vb, Prod.fst_add] at this ⊢
      linarith
    · have := congrArg (fun q => q.2.1) (f.hV j)
      rw [bbs_expand h] at this
      simp only [bbs_r, bbs_Vb, Prod.fst_add, Prod.snd_add] at this ⊢
      linarith
    · have := congrArg (fun q => q.2.2) (f.hV j)
      rw [bbs_expand h] at this
      simp only [bbs_r, bbs_Vb, Prod.snd_add] at this ⊢
      linarith
    · obtain ⟨A, hA⟩ := (bbs_dom_lim h hH y4).norm.bddAbove_range
      exact ⟨A, fun j => hA ⟨j, rfl⟩⟩

theorem bbs_dom_v (h : bbs_Hyp c J B cc N T g zb mb) (ha : 0 ≤ a) (hH : 0 ≤ H) {p : bbs_St E}
    (hp : bbs_N J g a H 1 p (bbs_o E g zb mb)) (j : ℕ) : ‖p.2 j - bbs_Vb g zb mb j‖ ≤ H * bbs_w g j := by
  simpa [bbs_o] using hp.norm_v (bbs_pos h ha hH) zero_le_one j

/-- The estimate for two pairs of sequences. -/
theorem bbs_step_diff (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {x x' y y' : bbs_St E} {D t t' τ' : ℝ} (hD : 0 ≤ D)
    (hx : bbs_N J g a H 1 x (bbs_o E g zb mb)) (hx' : bbs_N J g a H 1 x' (bbs_o E g zb mb))
    (hN : bbs_N J g a H D x x') (r : bbs_Rel c g zb mb ψ ρ t x y) (r' : bbs_Rel c g zb mb ψ ρ t' x' y')
    (ht : |t - t'| ≤ τ' * g 0 ^ 2) :
    bbs_N J g a H (θ * D + (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * τ') y y' := by
  have hv := bbs_dom_v h s.a0.le s.H0.le hx
  have hv' := bbs_dom_v h s.a0.le s.H0.le hx'
  rw [bbs_mem_dom] at hx hx'
  have st := bbs_stab h s (D := D) (e := 0) (t := τ') hD le_rfl (kn := fun j => ‖x.1 j - x'.1 j‖)
    (kn' := fun j => ‖y.1 j - y'.1 j‖) (v := fun j => x.2 j - x'.2 j) (fun j => (hN j).1)
    (hN.norm_v (bbs_pos h s.a0.le s.H0.le) hD) (by simp [r.k0, r'.k0])
    (fun j => by
      rw [r.ks, r'.ks]
      have := hl.psiL j _ (hx j) _ (hx' j)
      simpa using this)
    (by rw [r.v0, r'.v0, show g 0 + t - g 0 - (g 0 + t' - g 0) = t - t' by ring]; exact ht)
    (r.lin.sub r'.lin) (fun j => by
      have q1 := bbs_Q_lip h j (hv j) (hv' j)
      have q2 := hl.rhoL j _ (hx j) _ (hx' j)
      rw [sub_sub_sub_cancel_right] at q1
      simp only [bbs_r]
      rw [add_sub_add_comm]
      refine (norm_add_le _ _).trans ?_
      simp only at q2
      linarith)
  rw [add_zero] at st
  intro j
  obtain ⟨s1, s2, s3, s4⟩ := st j
  rw [sub_sub_sub_cancel_right] at s2 s3 s4
  exact ⟨s1, s2, s3, s4⟩

theorem bbs_uu (h : bbs_Hyp c J B cc N T g zb mb) (k1 : 3 * B * g 0 < 1) (j : ℕ) :
    (1 - 3 * B * g 0) * bbs_u J g j ≤ 2 * bbs_u J g (j + 1) := by
  calc _ = flow_chi J j * ((1 - 3 * B * g 0) * g j ^ 3) := by rw [bbs_u]; ring
    _ ≤ (2 * flow_chi J (j + 1)) * g (j + 1) ^ 3 := mul_le_mul (flow_chi_succ J j) (flow_cube h.rc j)
        (mul_nonneg (by linarith) (pow_pos (bbs_gp h j) 3).le) (by have := flow_chi_pos J (j + 1); positivity)
    _ = _ := by rw [bbs_u]; ring

/-- the map sends the unit ball to itself, with radius `b H` for `V` -/
theorem bbs_self (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {t : ℝ} (ht : |t| ≤ τ * g 0 ^ 2) {x : bbs_St E}
    (hx : bbs_N J g a H 1 x (bbs_o E g zb mb)) :
    (∃ y, bbs_Rel c g zb mb ψ ρ t x y) ∧ ∀ y, bbs_Rel c g zb mb ψ ρ t x y →
      bbs_N J g a H 1 y (bbs_o E g zb mb) ∧ bbs_N J g a (b * H) 1 y (bbs_o E g zb mb) := by
  have hv := bbs_dom_v h s.a0.le s.H0.le hx
  rw [bbs_mem_dom] at hx
  have C3 := bbs_C3_pos h
  have H0 := s.H0
  have a0 := s.a0
  have M0 := s.M0
  have ε0 : 0 ≤ g 0 * |Real.log (g 0)| ^ 2 := by have := bbs_gp h 0; positivity
  have S0 : 0 ≤ M + bbs_C3 c.Λ c.γ B T * H ^ 2 * (g 0 * |Real.log (g 0)| ^ 2) := by positivity
  have hr : ∀ j, ‖bbs_r c g zb mb ρ x j‖ ≤
      (M + bbs_C3 c.Λ c.γ B T * H ^ 2 * (g 0 * |Real.log (g 0)| ^ 2)) * bbs_u J g j := by
    intro j
    have wp := bbs_w_pos h j
    have cj := flow_chi_pos J j
    have q1 := bbs_Q_lip h j (v' := 0) (hv j) (by rw [norm_zero]; positivity)
    have z : bbs_Q c j 0 = 0 := by simp [bbs_Q]
    rw [z, sub_zero, sub_zero] at q1
    have q2 := (hl.rho j _ (hx j)).trans (mul_le_mul_of_nonneg_left (bbs_u_anti h j) M0)
    have q3 : bbs_C3 c.Λ c.γ B T * flow_chi J j * (H * bbs_w g j) * ‖x.2 j - bbs_Vb g zb mb j‖ ≤
        bbs_C3 c.Λ c.γ B T * H ^ 2 * (g 0 * |Real.log (g 0)| ^ 2) * bbs_u J g j := by
      calc _ ≤ bbs_C3 c.Λ c.γ B T * flow_chi J j * (H * bbs_w g j) * (H * bbs_w g j) :=
            mul_le_mul_of_nonneg_left (hv j) (by positivity)
        _ = bbs_C3 c.Λ c.γ B T * H ^ 2 * flow_chi J j * (bbs_w g j * bbs_w g j) := by ring
        _ ≤ bbs_C3 c.Λ c.γ B T * H ^ 2 * flow_chi J j * ((g 0 * |Real.log (g 0)| ^ 2) * g j ^ 3) :=
            mul_le_mul_of_nonneg_left (bbs_ww h j).1 (by positivity)
        _ = _ := by rw [bbs_u]; ring
    refine (norm_add_le _ _).trans ?_
    linarith
  constructor
  · obtain ⟨x', y', m', e0, lf⟩ := bbs_lin_exists h t S0 hr
    refine ⟨(fun n => Nat.casesOn n 0 fun j => ψ j (x.1 j, x.2 j),
      fun j => (g j + x' j, zb j + y' j, mb j + m' j)), rfl, fun j => rfl, by rw [← e0], ?_⟩
    simpa only [add_sub_cancel_left] using lf
  · intro y r
    have K : ∀ j, ‖y.1 j‖ ≤ a * bbs_u J g j := by
      intro j
      cases j with
      | zero => rw [r.k0, norm_zero]; exact mul_nonneg a0.le (bbs_u_pos h 0).le
      | succ j =>
        rw [r.ks]
        have d0 : ((0 : E j), x.2 j) ∈ bbs_Dom (E := E) J g zb mb a H j :=
          ⟨by rw [norm_zero]; exact mul_nonneg a0.le (bbs_u_pos h j).le, (hx j).2⟩
        have q1 := hl.psiL j _ (hx j) _ d0
        have q2 := hl.psi0 j _ d0
        simp only [sub_self, norm_zero, mul_zero, add_zero, sub_zero] at q1
        have q3 := norm_sub_norm_le (ψ j (x.1 j, x.2 j)) (ψ j (0, x.2 j))
        have q4 := mul_le_mul_of_nonneg_left (hx j).1 s.κ0
        have q5 := bbs_uu h s.k1 j
        have k0 : 0 < 1 - 3 * B * g 0 := by linarith [s.k1]
        have up := bbs_u_pos h (j + 1)
        have κ0 := s.κ0
        have q6 : κ * (a * bbs_u J g j) ≤ (a - R) * bbs_u J g (j + 1) := by
          refine le_of_mul_le_mul_left ?_ k0
          calc _ = κ * a * ((1 - 3 * B * g 0) * bbs_u J g j) := by ring
            _ ≤ κ * a * (2 * bbs_u J g (j + 1)) := mul_le_mul_of_nonneg_left q5 (by positivity)
            _ = 2 * κ * a * bbs_u J g (j + 1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right s.k2 up.le
            _ = _ := by ring
        simp only at q4
        linarith
    have L := bbs_lin h S0 (τ := τ) (by rw [r.v0, add_sub_cancel_left]; exact ht) r.lin hr
    have G := s.v2
    have V : bbs_N J g a (b * H) 1 y (bbs_o E g zb mb) := by
      intro j
      obtain ⟨l1, l2, l3⟩ := L j
      have wp := (bbs_w_pos h j).le
      have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
      simp only [one_mul, bbs_o, sub_zero, bbs_Vb]
      exact ⟨K j, l1.trans (mul_le_mul_of_nonneg_right G wp), l2.trans (mul_le_mul_of_nonneg_right G cw),
        l3.trans (mul_le_mul_of_nonneg_right G cw)⟩
    refine ⟨fun j => ?_, V⟩
    obtain ⟨l1, l2, l3, l4⟩ := V j
    have bH : b * H ≤ H := mul_le_of_le_one_left H0.le s.b1
    have wp := (bbs_w_pos h j).le
    have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
    simp only [one_mul] at l1 l2 l3 l4 ⊢
    exact ⟨l1, l2.trans (mul_le_mul_of_nonneg_right bH wp), l3.trans (mul_le_mul_of_nonneg_right bH cw),
      l4.trans (mul_le_mul_of_nonneg_right bH cw)⟩

/-- `D ↦ θ D + e` iterated -/
theorem bbs_iter {p q : bbs_St E} (hp : bbs_Pos J g a H) (h0 : 0 ≤ θ) (h1 : θ < 1) {e D : ℝ} (he : 0 ≤ e)
    (hD : 0 ≤ D) (hN : bbs_N J g a H D p q)
    (hs : ∀ D, 0 ≤ D → bbs_N J g a H D p q → bbs_N J g a H (θ * D + e) p q) :
    bbs_N J g a H (e / (1 - θ)) p q := by
  have q0 : 0 < 1 - θ := by linarith
  have it : ∀ n : ℕ, bbs_N J g a H (θ ^ n * D + e / (1 - θ)) p q := by
    intro n
    induction n with
    | zero => exact hN.mono hp (by rw [pow_zero, one_mul]; have := div_nonneg he q0.le; linarith)
    | succ n ih =>
      refine (hs _ (by positivity) ih).mono hp (le_of_eq ?_)
      rw [pow_succ]; field_simp; ring
  have lim : Tendsto (fun n : ℕ => θ ^ n * D + e / (1 - θ)) atTop (𝓝 (e / (1 - θ))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const D).add_const (e / (1 - θ))
  have l2 : ∀ A : ℝ, Tendsto (fun n : ℕ => (θ ^ n * D + e / (1 - θ)) * A) atTop (𝓝 (e / (1 - θ) * A)) :=
    fun A => lim.mul_const A
  intro j
  exact ⟨ge_of_tendsto' (l2 _) fun n => (it n j).1, ge_of_tendsto' (l2 _) fun n => (it n j).2.1,
    ge_of_tendsto' (l2 _) fun n => (it n j).2.2.1, ge_of_tendsto' (l2 _) fun n => (it n j).2.2.2⟩

/-- **Lipschitz dependence on the start**, and uniqueness: two flows in the domain. -/
theorem bbs_compare (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {p q : bbs_St E} {t t' τ' : ℝ}
    (hp : bbs_N J g a H 1 p (bbs_o E g zb mb)) (hq : bbs_N J g a H 1 q (bbs_o E g zb mb))
    (r : bbs_Rel c g zb mb ψ ρ t p p) (r' : bbs_Rel c g zb mb ψ ρ t' q q) (ht : |t - t'| ≤ τ' * g 0 ^ 2) :
    bbs_N J g a H ((1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * τ' / (1 - θ)) p q := by
  have C0 := bbs_C0_pos h
  have a0 := s.a0
  have H0 := s.H0
  have t0 := bbs_tau h ht
  exact bbs_iter (bbs_pos h a0.le H0.le) s.θ0 s.θ1 (by positivity) (by norm_num) (hp.trans hq.symm)
    fun D hD hN => bbs_step_diff h s hl hD hp hq hN r r' ht

/-- **Existence and uniqueness**, with explicit conditions of smallness and start `g_0 + t`. -/
theorem bbs_exists_unique [∀ j, CompleteSpace (E j)] (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {t : ℝ} (ht : |t| ≤ τ * g 0 ^ 2) :
    ∃ p : bbs_St E, (p.1 0 = 0 ∧ (p.2 0).1 = g 0 + t ∧ bbs_Flow c ψ ρ p.1 p.2) ∧
      (∀ j, (p.1 j, p.2 j) ∈ bbs_Dom J g zb mb a (b * H) j) ∧
      ∀ q : bbs_St E, (q.1 0 = 0 ∧ (q.2 0).1 = g 0 + t ∧ bbs_Flow c ψ ρ q.1 q.2) →
        (∀ j, (q.1 j, q.2 j) ∈ bbs_Dom J g zb mb a H j) → q = p := by
  have hp := bbs_pos h s.a0.le s.H0.le
  obtain ⟨x, x1, x2⟩ := bbs_fix hp s.θ0 s.θ1 (bbs_o E g zb mb) (bbs_Rel c g zb mb ψ ρ t)
    (fun x hx => by
      obtain ⟨⟨y, hy⟩, hs⟩ := bbs_self h s hl ht hx
      exact ⟨y, (hs y hy).1, hy⟩)
    (fun x x' y y' D hD hx hx' hN r r' => by
      have := bbs_step_diff h s hl hD hx hx' hN r r' (τ' := 0) (by simp)
      rwa [mul_zero, add_zero] at this)
  refine ⟨x, (bbs_rel_iff h s.H0.le x1).1 x2, bbs_mem_dom.1 ((bbs_self h s hl ht x1).2 x x2).2, fun q hq hd => ?_⟩
  have hd' := bbs_mem_dom.2 hd
  have := bbs_compare h s hl hd' x1 ((bbs_rel_iff h s.H0.le hd').2 hq) x2 (τ' := 0) (by simp)
  rw [mul_zero, zero_div] at this
  exact bbs_N_eq fun D hD => this.mono hp hD.le

end Rg
