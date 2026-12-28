import FixedCoupling.RgBbs6

/-!
# Flow near a non-hyperbolic fixed point, part 7: `V` decides; differentiability of `z_0`, `μ_0` in `g_0`

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, Lemma `lem:Vdecides` and the last paragraph of the proof of Lemma `lem:crcont`.

In the text the norms depend on the point `(m², g_0)`, the maps do not. Here `F_j` is a set of activities without a norm, `Ψ_j, Φ_j` are the
maps on it, and `bbs_Model` says that `ψ_j, ρ_j` on the normed spaces `E_j` of a point are these maps, on the domain. `bbs_VFlow`: `V` is the coupling
part of a flow with `K_0 = 0`; no norm occurs in it.
* `bbs_V_unique`: exactly one such `V` has first coordinate `g_0` and the bounds on `V_j` (Lemma `lem:Vdecides`, no published theorem used);
* `bbs_ref_cmp`: `V̄_j` for neighbouring values of `g_0`;
* `bbs_diff_g0`: if `V x` is, for `x` near `g_0`, the flow that belongs to `x` with its own reference flow, then `x ↦ V x j` is differentiable at `g_0`
  with derivative at most `C_r g_j²/g_0²`. Only the norms of the point `g_0` are used.
-/

open Finset Filter Topology

namespace Rg

/-! ### Flows of `V` alone, in a space of activities without a norm -/

section Amb
variable {F : ℕ → Type*} {c : bbs_Coef}

/-- `K_j` as a function of the sequence `V`: `K_0 = 0`, `K_{j+1} = Ψ_j(K_j, V_j)`. `F_j` is the set of all activities. -/
def bbs_KK (o : F 0) (Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)) (V : ℕ → ℝ × ℝ × ℝ) : ∀ j, F j
  | 0 => o
  | j + 1 => Ψ j (bbs_KK o Ψ V j, V j)

/-- `V` is the coupling part of a flow with `K_0 = 0`. No norm occurs in this definition. -/
def bbs_VFlow (c : bbs_Coef) (o : F 0) (Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)) (Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (V : ℕ → ℝ × ℝ × ℝ) : Prop := ∀ j, V (j + 1) = bbs_phi c j (V j) + Φ j (bbs_KK o Ψ V j, V j)

/-- The maps `Ψ, Φ` between activities, read in the normed spaces `E_j` that belong to one point `(m², g_0)`. -/
structure bbs_Model {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H : ℝ)
    (o : F 0) (Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)) (Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ι : ∀ j, E j → F j)
    (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  zero : ι 0 0 = o
  psi : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ι (j + 1) (ψ j p) = Ψ j (ι j p.1, p.2)
  rho : ∀ j, ∀ p ∈ bbs_Dom (E := E) J g zb mb a H j, ρ j p = Φ j (ι j p.1, p.2)

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {o : F 0} {Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)} {Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ι : ∀ j, E j → F j}

theorem bbs_KK_eq (hm : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ) {K : ∀ j, E j} {V : ℕ → ℝ × ℝ × ℝ} (K0 : K 0 = 0)
    (hK : ∀ j, K (j + 1) = ψ j (K j, V j)) (hd : ∀ j, (K j, V j) ∈ bbs_Dom J g zb mb a H j) (j : ℕ) :
    ι j (K j) = bbs_KK o Ψ V j := by
  induction j with
  | zero => rw [K0]; exact hm.zero
  | succ j ih => rw [hK, hm.psi j _ (hd j), ih]; rfl

/-- **`V` decides**: if `V` is the coupling part of a flow with `K_0 = 0` and satisfies the bounds on `V` in (fdom),
then the `K_j`, constructed in the normed spaces of the point, stay in the ball. -/
theorem bbs_lift (h : bbs_Hyp c J B cc N T g zb mb) (hl : bbs_Lip J g zb mb a H R κ M ψ ρ)
    (hm : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (k1 : 3 * B * g 0 < 1)
    (k2 : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g 0)) {V : ℕ → ℝ × ℝ × ℝ} (hV : bbs_VDom J g zb mb H V) :
    (∀ j, (bbs_KK (F := E) 0 ψ V j, V j) ∈ bbs_Dom J g zb mb a H j) ∧
    (bbs_VFlow c o Ψ Φ V ↔ bbs_Flow c ψ ρ (bbs_KK (F := E) 0 ψ V) V) := by
  have hd : ∀ j, (bbs_KK (F := E) 0 ψ V j, V j) ∈ bbs_Dom J g zb mb a H j := fun j =>
    ⟨bbs_K_ball h hl ha le_rfl hκ k1 k2 (K := bbs_KK (F := E) 0 ψ V) rfl (fun _ => rfl) hV j, hV j⟩
  have e := bbs_KK_eq hm (K := bbs_KK (F := E) 0 ψ V) rfl (fun _ => rfl) hd
  refine ⟨hd, fun f => ⟨fun _ => rfl, fun j => ?_⟩, fun f j => ?_⟩
  · rw [f j, hm.rho j _ (hd j), ← e]
  · rw [f.hV j, hm.rho j _ (hd j), ← e]

/-- **Lemma `Vdecides`** without the published theorem: there is exactly one flow `V` with `K_0 = 0`, first coordinate `g_0`
and the bounds on `V_j`; it satisfies them with `b H`. -/
theorem bbs_V_unique [∀ j, CompleteSpace (E j)] (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0)) (hτ : 0 ≤ τ)
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) (hm : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ) :
    ∃ V, bbs_VFlow c o Ψ Φ V ∧ (V 0).1 = g 0 ∧ bbs_VDom J g zb mb (b * H) V ∧
      ∀ V', bbs_VFlow c o Ψ Φ V' → (V' 0).1 = g 0 → bbs_VDom J g zb mb H V' → V' = V := by
  obtain ⟨p, p1, p2, p4⟩ := bbs_exists_unique (t := 0) h s hl
    (by simp only [abs_zero]; exact mul_nonneg hτ (sq_nonneg _))
  rw [add_zero] at p1 p4
  have hv : bbs_VDom J g zb mb (b * H) p.2 := fun j => (p2 j).2
  have bH : b * H ≤ H := mul_le_of_le_one_left s.H0.le s.b1
  have hv' : bbs_VDom J g zb mb H p.2 := fun j => by
    have wp := (bbs_w_pos h j).le
    have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
    obtain ⟨i1, i2, i3⟩ := hv j
    exact ⟨i1.trans (mul_le_mul_of_nonneg_right bH wp), i2.trans (mul_le_mul_of_nonneg_right bH cw),
      i3.trans (mul_le_mul_of_nonneg_right bH cw)⟩
  have eK : p.1 = bbs_KK (F := E) 0 ψ p.2 := by
    funext j
    induction j with
    | zero => exact p1.1
    | succ j ih => rw [p1.2.2.hK, ih]; rfl
  refine ⟨p.2, ?_, p1.2.1, hv, fun V' f v0 d => ?_⟩
  · rw [(bbs_lift h hl hm s.a0.le s.κ0 s.k1 s.k2 hv').2, ← eK]; exact p1.2.2
  · obtain ⟨l1, l2⟩ := bbs_lift h hl hm s.a0.le s.κ0 s.k1 s.k2 d
    exact congrArg Prod.snd (p4 (bbs_KK (F := E) 0 ψ V', V') ⟨rfl, v0, l2.1 f⟩ l1)

end Amb

/-! ### The triangular flow at neighbouring values of `g_0` -/

section Tri
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

/-- uniqueness of the triangular flow -/
theorem bbs_tri_unique (h : bbs_Hyp c J B cc N T g zb mb) {V : ℕ → ℝ × ℝ × ℝ} (v0 : (V 0).1 = g 0)
    (hV : ∀ j, V (j + 1) = bbs_phi c j (V j)) (zl : Tendsto (fun j => (V j).2.1) atTop (𝓝 0))
    (ml : Tendsto (fun j => (V j).2.2) atTop (𝓝 0)) : V = bbs_Vb g zb mb := by
  have e1 : ∀ j, (V j).1 = g j := by
    intro j
    induction j with
    | zero => exact v0
    | succ j ih => rw [hV, h.rc.step, ← ih]; rfl
  obtain ⟨-, -, -, z4⟩ := flow_back_z h.A1 h.rc h.T0 h.hθ
  have e2 : (fun j => (V j).2.1) = zb := by
    rw [z4 zb h.zr h.zl, z4 (fun j => (V j).2.1) (fun j => by rw [hV, ← e1 j]; rfl) zl]
  have e2' : ∀ j, (V j).2.1 = zb j := fun j => congrFun e2 j
  have e3 : ∀ j, (V j).2.2 = mb j := by
    intro i
    by_contra hne
    have d0 : 0 < |mb i - (V i).2.2| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have gr : ∀ n, |mb i - (V i).2.2| ≤ |mb (i + n) - (V (i + n)).2.2| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have st : (V (i + n + 1)).2.2 = c.Λ * (V (i + n)).2.2 * (1 - c.γ * c.β (i + n) * g (i + n))
            + c.η (i + n) * g (i + n) - c.ξ (i + n) * g (i + n) ^ 2 - c.π (i + n) * g (i + n) * zb (i + n) := by
          rw [hV, ← e1 (i + n), ← e2' (i + n)]; rfl
        rw [← add_assoc, h.mr, st,
          show ∀ x y u s t r w : ℝ, x * y * u + s - t - r - (x * w * u + s - t - r)
            = (x * u) * (y - w) by intros; ring, abs_mul]
        have e := bbs_lam h (i + n)
        rw [mul_assoc c.γ, abs_of_pos (by linarith : 0 < c.Λ * (1 - c.γ * (c.β (i + n) * g (i + n))))]
        nlinarith [abs_nonneg (mb (i + n) - (V (i + n)).2.2)]
    have l1 : Tendsto (fun n => |mb (i + n) - (V (i + n)).2.2|) atTop (𝓝 0) := by
      have := ((h.ml.sub ml).comp (tendsto_add_atTop_nat i)).abs
      simp only [sub_zero, abs_zero] at this
      exact this.congr fun n => by simp [add_comm]
    have := ge_of_tendsto' l1 gr
    linarith
  funext j
  exact Prod.ext (e1 j) (Prod.ext (e2' j) (e3 j))

theorem bbs_Cr_pos (h : bbs_Hyp c J B cc N T g zb mb) : 0 < bbs_Cr c.Λ c.γ B cc N T := by
  obtain ⟨-, A0, -, -⟩ := bbs_const_pos h
  have := h.T0
  have := flow_cs_pos h.A1
  unfold bbs_Cr; positivity

/-- `V̄_j` as a function of `g_0`: the difference is `O(|t| g_j²/g_0²)`. It is `bbs_refine` for the maps `ψ = 0`, `ρ = 0`. -/
theorem bbs_ref_cmp (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0)) (hR : 0 ≤ R)
    (s' : bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M θ (g 0))
    {g' zb' mb' : ℕ → ℝ} (h' : bbs_Hyp c J B cc N T g' zb' mb') {τ' : ℝ} (ht : |g' 0 - g 0| ≤ τ' * g 0 ^ 2)
    (hτ : τ' ≤ τ) (j : ℕ) :
    |g' j - g j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * g j ^ 2 ∧
    |zb' j - zb j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * (flow_chi J j * g j ^ 2) ∧
    |mb' j - mb j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * (flow_chi J j * g j ^ 2) := by
  have up := bbs_u_pos h
  have ch := flow_chi_pos J
  have M0 := s.M0
  have κ0 := s.κ0
  have gp := bbs_gp h
  let ψ : ∀ j : ℕ, ℝ × ℝ × ℝ × ℝ → ℝ := fun _ _ => 0
  let ρ : ∀ j : ℕ, ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ _ => 0
  have hl : bbs_Lip (E := fun _ => ℝ) J g zb mb a H R κ M ψ ρ :=
    ⟨fun j _ _ => by have := up (j + 1); simp only [ψ, norm_zero]; positivity,
     fun j _ _ _ _ => by have := ch (j + 1); simp only [ψ, sub_self, norm_zero]; positivity,
     fun j _ _ => by have := up (j + 1); simp only [ρ, norm_zero]; positivity,
     fun j _ _ _ _ => by have := ch (j + 1); simp only [ρ, sub_self, norm_zero]; positivity⟩
  have t0 := bbs_tau h ht
  have sol : ∀ {g₁ z₁ m₁ : ℕ → ℝ}, bbs_Hyp c J B cc N T g₁ z₁ m₁ → |g₁ 0 - g 0| ≤ τ * g 0 ^ 2 →
      ∃ p : bbs_St fun _ => ℝ, bbs_N J g a H 1 p (bbs_o _ g zb mb) ∧
        bbs_Rel c g zb mb ψ ρ (g₁ 0 - g 0) p p ∧ p.2 = bbs_Vb g₁ z₁ m₁ := by
    intro g₁ z₁ m₁ h₁ hh
    obtain ⟨p, p1, p2, -⟩ := bbs_exists_unique h s hl hh
    have bH : b * H ≤ H := mul_le_of_le_one_left s.H0.le s.b1
    have hd : ∀ j, (p.1 j, p.2 j) ∈ bbs_Dom (E := fun _ => ℝ) J g zb mb a H j := fun j => by
      have wp := (bbs_w_pos h j).le
      have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (ch j).le wp
      obtain ⟨i0, i1, i2, i3⟩ := p2 j
      exact ⟨i0, i1.trans (mul_le_mul_of_nonneg_right bH wp), i2.trans (mul_le_mul_of_nonneg_right bH cw),
        i3.trans (mul_le_mul_of_nonneg_right bH cw)⟩
    have hN := bbs_mem_dom.2 hd
    refine ⟨p, hN, (bbs_rel_iff h s.H0.le hN).2 p1, ?_⟩
    refine bbs_tri_unique h₁ (by rw [p1.2.1]; ring) (fun j => by
      have := p1.2.2.hV j; simpa [ρ] using this) ?_ ?_
    · simpa using (bbs_dom_lim h s.H0.le fun j => (hd j).2.2.1).add h.zl
    · simpa using (bbs_dom_lim h s.H0.le fun j => (hd j).2.2.2).add h.ml
  have τ0 : 0 ≤ τ := t0.trans hτ
  obtain ⟨p, p1, p2, p3⟩ := sol h' (ht.trans (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)))
  obtain ⟨q, q1, q2, q3⟩ := sol h (by rw [sub_self, abs_zero]; positivity)
  have := bbs_refine h s s' hl p1 q1 p2 q2 (τ' := τ') (by rwa [sub_self, sub_zero]) j
  rw [p3, q3] at this
  exact this

/-- the weight `w` at neighbouring values -/
theorem bbs_w_cmp {x y e : ℝ} (hx : 0 < x) (hlx : 1 ≤ |Real.log x|) (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hxy : |y - x| ≤ e * x) : y ^ 2 * |Real.log y| ≤ (1 + 7 * e) * (x ^ 2 * |Real.log x|) := by
  have h := abs_le.1 hxy
  have y0 : 0 < y := by nlinarith
  have l : |Real.log y| ≤ (1 + 2 * e) * |Real.log x| := by
    have e1 : Real.log y = Real.log x + Real.log (y / x) := by rw [Real.log_div y0.ne' hx.ne']; ring
    have p : 0 < y / x := div_pos y0 hx
    have a1 : y / x ≤ 1 + e := by rw [div_le_iff₀ hx]; linarith
    have a2 : 1 - e ≤ y / x := by rw [le_div_iff₀ hx]; linarith
    have b1 := Real.log_le_sub_one_of_pos p
    have b2 := Real.one_sub_inv_le_log_of_pos p
    have b3 : (y / x)⁻¹ ≤ 1 + 2 * e := by rw [inv_le_iff_one_le_mul₀ p]; nlinarith
    have b4 : |Real.log (y / x)| ≤ 2 * e := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have s : y ^ 2 ≤ ((1 + e) * x) ^ 2 := pow_le_pow_left₀ y0.le (by linarith) 2
  have k : (1 + e) ^ 2 * (1 + 2 * e) ≤ 1 + 7 * e := by
    nlinarith [mul_nonneg he (sub_nonneg.2 he1), mul_nonneg (mul_nonneg he he) (sub_nonneg.2 he1)]
  calc _ ≤ ((1 + e) * x) ^ 2 * ((1 + 2 * e) * |Real.log x|) := mul_le_mul s l (abs_nonneg _) (by positivity)
    _ = (1 + e) ^ 2 * (1 + 2 * e) * (x ^ 2 * |Real.log x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k (by positivity)

end Tri

/-! ### Differentiability in `g_0`, each flow with its own reference -/

section
variable {F : ℕ → Type*} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {o : F 0} {Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)} {Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ι : ∀ j, E j → F j}

/-- **The second statement of Lemma `crcont`.** `m²` is fixed. For `x` near `g_0` let `(G x, Z x, Mb x)` be the triangular flow
that starts at `x`, and `V x` a flow with `K_0 = 0`, first coordinate `x`, that satisfies the bounds on `V` belonging to `x`, with
`b H`, `b < 1`. Only the norms of the point `g_0` are used. Then `x ↦ V x j` is differentiable at `g_0` for every `j`,
with derivative at most `C_r g_j²/g_0²`. For `j = 0`: `∂z_0/∂g_0`, `∂μ_0/∂g_0` exist and are at most `C_r`. -/
theorem bbs_diff_g0 [∀ j, CompleteSpace (E j)] (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0)) (hR : 0 ≤ R)
    (hτ : 0 < τ) (hb : 0 ≤ b) (hb1 : b < 1)
    (s' : bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M θ (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) (hm : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ)
    (hT : ∀ p : bbs_St E, (∀ j, (p.1 j, p.2 j) ∈ bbs_Dom J g zb mb a H j) → ∃ L L', bbs_Tay J g zb mb a H κ M ψ ρ p L L')
    {η : ℝ} (hη : 0 < η) {G Z Mb : ℝ → ℕ → ℝ} {V : ℝ → ℕ → ℝ × ℝ × ℝ}
    (hG : ∀ x, |x - g 0| ≤ η → bbs_Hyp c J B cc N T (G x) (Z x) (Mb x) ∧ G x 0 = x)
    (hV : ∀ x, |x - g 0| ≤ η → bbs_VFlow c o Ψ Φ (V x) ∧ (V x 0).1 = x ∧ bbs_VDom J (G x) (Z x) (Mb x) (b * H) (V x))
    (j : ℕ) :
    ∃ V' : ℝ × ℝ × ℝ, HasDerivAt (fun x => V x j) V' (g 0) ∧
      ‖V'‖ ≤ bbs_Cr c.Λ c.γ B cc N T * (g j ^ 2 / g 0 ^ 2) := by
  have Cr := bbs_Cr_pos h
  have H0 := s.H0
  have g20 : 0 < g 0 ^ 2 := pow_pos (bbs_gp h 0) 2
  set Cr' := bbs_Cr c.Λ c.γ B cc N T
  -- the size `e = C_r |t| / g_0²`
  set e₀ := min (1 / 2) ((1 - b) * H / (7 * (b * H) + 1)) with he₀
  have bH0 : 0 ≤ b * H := by positivity
  have e00 : 0 < e₀ := lt_min (by norm_num) (div_pos (mul_pos (by linarith) H0) (by positivity))
  set η' := min η (min (τ * g 0 ^ 2) (e₀ / Cr' * g 0 ^ 2)) with hη'
  have η0 : 0 < η' := lt_min hη (lt_min (by positivity) (by positivity))
  let P : ℝ → bbs_St E := fun t => (bbs_KK (F := E) 0 ψ (V (g 0 + t)), V (g 0 + t))
  have hd : ∀ t, |t| ≤ η' → bbs_VDom J g zb mb H (V (g 0 + t)) := by
    intro t ht
    have l1 : |g 0 + t - g 0| ≤ η := by rw [add_sub_cancel_left]; exact ht.trans (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hG _ l1
    obtain ⟨-, -, hv⟩ := hV _ l1
    set τ' := |t| / g 0 ^ 2 with hτ'
    have τ0 : 0 ≤ τ' := by positivity
    have t1 : τ' ≤ τ := by
      rw [hτ', div_le_iff₀ g20]; exact ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have t2 : Cr' * τ' ≤ e₀ := by
      have : τ' ≤ e₀ / Cr' := by
        rw [hτ', div_le_iff₀ g20]; exact ht.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀' Cr] at this
    set e := Cr' * τ' with he
    have e0 : 0 ≤ e := by positivity
    have eh : e ≤ 1 / 2 := t2.trans (min_le_left _ _)
    have key : b * H * (1 + 7 * e) + e ≤ H := by
      have := t2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    intro i
    obtain ⟨c1, c2, c3⟩ := bbs_ref_cmp h s hR s' h1 (τ' := τ')
      (by rw [h2, add_sub_cancel_left, hτ', div_mul_cancel₀ _ g20.ne']) t1 i
    obtain ⟨v1, v2, v3⟩ := hv i
    have gp := bbs_gp h i
    have wp := bbs_w_pos h i
    have ch := flow_chi_pos J i
    have g1 := flow_g_le_one h.rc i
    have wc : bbs_w (G (g 0 + t)) i ≤ (1 + 7 * e) * bbs_w g i :=
      bbs_w_cmp gp (by linarith [bbs_lg h i]) e0 eh (c1.trans
        (mul_le_mul_of_nonneg_left (by nlinarith) e0))
    have gw := bbs_g2_le_w h i
    have cw : 0 ≤ flow_chi J i * bbs_w g i := by positivity
    have tri : ∀ {x y z W W' : ℝ}, |x - y| ≤ b * H * W' → |y - z| ≤ e * W → W' ≤ (1 + 7 * e) * W → 0 ≤ W →
        |x - z| ≤ H * W := by
      intro x y z W W' q1 q2 q3 q4
      have q5 := mul_le_mul_of_nonneg_left q3 bH0
      have q6 := mul_le_mul_of_nonneg_right key q4
      calc |x - z| ≤ |x - y| + |y - z| := abs_sub_le _ _ _
        _ ≤ (b * H * (1 + 7 * e) + e) * W := by linarith
        _ ≤ _ := q6
    have cwc : flow_chi J i * bbs_w (G (g 0 + t)) i ≤ (1 + 7 * e) * (flow_chi J i * bbs_w g i) :=
      (mul_le_mul_of_nonneg_left wc ch.le).trans (le_of_eq (by ring))
    have cg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gw ch.le) e0
    exact ⟨tri v1 (c1.trans (mul_le_mul_of_nonneg_left gw e0)) wc wp.le, tri v2 (c2.trans cg) cwc cw,
      tri v3 (c3.trans cg) cwc cw⟩
  have hP : ∀ t, |t| ≤ η' → bbs_N J g a H 1 (P t) (bbs_o E g zb mb) ∧ bbs_Rel c g zb mb ψ ρ t (P t) (P t) := by
    intro t ht
    have l1 : |g 0 + t - g 0| ≤ η := by rw [add_sub_cancel_left]; exact ht.trans (min_le_left _ _)
    obtain ⟨f, v0, -⟩ := hV _ l1
    obtain ⟨d, i⟩ := bbs_lift h hl hm s.a0.le s.κ0 s.k1 s.k2 (hd t ht)
    have hN := (bbs_mem_dom (p := P t)).2 d
    exact ⟨hN, (bbs_rel_iff h H0.le hN).2 ⟨rfl, v0, i.1 f⟩⟩
  obtain ⟨L, L', ht⟩ := hT (P 0) (bbs_mem_dom.1 (hP 0 (by simpa using η0.le)).1)
  obtain ⟨-, V', d1, d2⟩ := bbs_diff h s s' hl η0 hP ht j
  refine ⟨V', ?_, d2⟩
  have q : HasDerivAt (fun x : ℝ => x - g 0) 1 (g 0) := (hasDerivAt_id _).sub_const _
  have d1' : HasDerivAt (fun t => (P t).2 j) V' (g 0 - g 0) := by rwa [sub_self]
  have := HasDerivAt.scomp (g 0) (h := fun x : ℝ => x - g 0) d1' q
  rw [one_smul] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [P])

end

/-- The second set of conditions holds for small `g_0` too. -/
theorem bbs_small2 {C0 C3 B cs a H κ M : ℝ} (hκ1 : κ < 1 / 2) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), bbs_Small2 C0 C3 B cs a H κ M ((1 + 2 * κ) / 2) x := by
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (fun x : ℝ => 1 - 4 * B * x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ide.const_mul (4 * B)).const_sub 1
  have e1 := t3.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have e2 := (t3.const_mul ((1 + 2 * κ) / 2)).eventually
    (lt_mem_nhds (show 2 * κ < (1 + 2 * κ) / 2 * 1 by linarith))
  have e3 := ((bbs_eps_tendsto.const_mul ((1 / a + C0 / H) / (1 - (1 + 2 * κ) / 2) *
    (4 * M ^ 2 * H / (1 - (1 + 2 * κ) / 2) + M * H + C3 * H ^ 2))).const_mul (4 * cs + 1)).eventually
    (gt_mem_nhds (show _ < (1 : ℝ) by rw [mul_zero, mul_zero]; norm_num))
  filter_upwards [e1, e2, e3] with x x1 x2 x3 using ⟨by linarith, x2.le, x3.le⟩

end Rg
