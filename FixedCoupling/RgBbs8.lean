import FixedCoupling.RgBbs7

/-!
# Flow near a non-hyperbolic fixed point, part 8: continuity in `(m², g_0)`

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, Lemma `lem:crcont`, first statement.

* `bbs_Vbar_cont`: `V̄'_j → V̄_j` if the coefficients and `g_0` converge and `χ'_n ≤ K χ_n`;
* `bbs_crcont`: `V'_j → V_j` for all `j`, in particular `z_0, μ_0` are continuous. Proof as in the text: a limit point of `V'_0` starts a flow at the given
  point that satisfies the bounds with `K H`, so it is the flow of the theorem there;
* `bbs_all_small`: all conditions of smallness hold for `H ≥ H_*`, `g_0 ≤ g_*(H)`.

Hypotheses, compared with the text: `bbs_CoefTendsto`: the coefficients are continuous in `m²` at every scale; `hK`: `|j'_Ω - j_Ω| ≤ k`, `K = 2^k`;
`bbs_MapCont`: Proposition `prop:contin` (b): in the norms of the given point the maps are jointly continuous in the parameter and `(K, V)` at the points of the
domain, which lies in the interior of the domain of that proposition. That proposition itself is a hypothesis here.
-/

open Finset Filter Topology

namespace Rg

section
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

/-- `μ̄_j` is the backward sum of `flow_back_mu`. -/
theorem bbs_mb_eq (h : bbs_Hyp c J B cc N T g zb mb) :
    ∃ S, S = T * (2 + bbs_Z cc N T) ∧ (∀ l, |c.η l * g l - c.ξ l * g l ^ 2 - c.π l * g l * zb l| ≤ S) ∧
    mb = fun j => -∑' n, (∏ i ∈ range (n + 1), c.Λ * (1 - c.γ * (c.β (j + i) * g (j + i))))⁻¹ *
      (c.η (j + n) * g (j + n) - c.ξ (j + n) * g (j + n) ^ 2 - c.π (j + n) * g (j + n) * zb (j + n)) := by
  obtain ⟨Z0, -, -, -⟩ := bbs_const_pos h
  have T0 := h.T0
  have b : ∀ l, |c.η l * g l - c.ξ l * g l ^ 2 - c.π l * g l * zb l| ≤
      T * (2 + bbs_Z cc N T) * (flow_chi J l * g l) := by
    intro l
    have gl := bbs_gp h l
    have g1 := flow_g_le_one h.rc l
    have ch := (flow_chi_pos J l).le
    have b1 : |c.η l * g l| ≤ T * flow_chi J l * g l := by
      rw [abs_mul, abs_of_pos gl]; exact mul_le_mul_of_nonneg_right (h.hη l) gl.le
    have b2 : |c.ξ l * g l ^ 2| ≤ T * flow_chi J l * g l := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (g l))]
      exact mul_le_mul (h.hξ l) (by nlinarith) (sq_nonneg _) (by positivity)
    have cg : flow_chi J l * g l ≤ 1 := (mul_le_of_le_one_left gl.le (flow_chi_le_one J l)).trans g1
    have b3 : |c.π l * g l * zb l| ≤ T * flow_chi J l * g l * bbs_Z cc N T := by
      rw [abs_mul, abs_mul, abs_of_pos gl]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (h.hπ l) gl.le)
        ((bbs_Vbar_bound h l).1.trans (mul_le_of_le_one_right Z0 cg)) (abs_nonneg _) (by positivity)
    calc _ ≤ |c.η l * g l| + |c.ξ l * g l ^ 2| + |c.π l * g l * zb l| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by nlinarith
  have S0 : 0 ≤ T * (2 + bbs_Z cc N T) := by positivity
  refine ⟨_, rfl, fun l => (b l).trans (mul_le_of_le_one_right S0 ?_), ?_⟩
  · exact (mul_le_of_le_one_left (bbs_gp h l).le (flow_chi_le_one J l)).trans (flow_g_le_one h.rc l)
  · obtain ⟨-, -, m3⟩ := flow_back_mu (J := J) h.rc one_lt_two S0
      (lm := fun j => c.Λ * (1 - c.γ * (c.β j * g j))) (bbs_lam h) b
    refine m3 mb (fun j => by rw [h.mr j]; ring) ?_
    obtain ⟨A, hA⟩ := h.ml.norm.bddAbove_range
    exact ⟨A, fun j => hA ⟨j, rfl⟩⟩

/-- convergence of the coefficients at every scale -/
structure bbs_CoefTendsto {P : Type*} (Fl : Filter P) (cp : P → bbs_Coef) (c : bbs_Coef) : Prop where
  β : ∀ j, Tendsto (fun p => (cp p).β j) Fl (𝓝 (c.β j))
  θ : ∀ j, Tendsto (fun p => (cp p).θ j) Fl (𝓝 (c.θ j))
  η : ∀ j, Tendsto (fun p => (cp p).η j) Fl (𝓝 (c.η j))
  ξ : ∀ j, Tendsto (fun p => (cp p).ξ j) Fl (𝓝 (c.ξ j))
  π : ∀ j, Tendsto (fun p => (cp p).π j) Fl (𝓝 (c.π j))
  Λ : Tendsto (fun p => (cp p).Λ) Fl (𝓝 c.Λ)
  γ : Tendsto (fun p => (cp p).γ) Fl (𝓝 c.γ)

/-- **"Also `V̄'_j → V̄_j` for every `j`".** -/
theorem bbs_Vbar_cont {P : Type*} {Fl : Filter P} {cp : P → bbs_Coef} {Jp : P → ℕ∞} {gp zp mp : P → ℕ → ℝ} {K : ℝ}
    (h : bbs_Hyp c J B cc N T g zb mb) (hp : ∀ p, bbs_Hyp (cp p) (Jp p) B cc N T (gp p) (zp p) (mp p))
    (hc : bbs_CoefTendsto Fl cp c) (h0 : Tendsto (fun p => gp p 0) Fl (𝓝 (g 0)))
    (hK : ∀ p n, flow_chi (Jp p) n ≤ K * flow_chi J n) (j : ℕ) :
    Tendsto (fun p => bbs_Vb (gp p) (zp p) (mp p) j) Fl (𝓝 (bbs_Vb g zb mb j)) := by
  have G := flow_g_cont h.rc (fun p => (hp p).rc) hc.β h0
  have ez : ∀ {c' : bbs_Coef} {J' : ℕ∞} {g' z' m' : ℕ → ℝ}, bbs_Hyp c' J' B cc N T g' z' m' →
      z' = fun j => ∑' l, c'.θ (l + j) * g' (l + j) ^ 2 := fun h' => by
    obtain ⟨-, -, -, z4⟩ := flow_back_z h'.A1 h'.rc h'.T0 h'.hθ
    exact z4 _ h'.zr h'.zl
  have Zc : ∀ j, Tendsto (fun p => zp p j) Fl (𝓝 (zb j)) := by
    intro j
    have := flow_back_z_cont h.A1 h.rc (fun p => (hp p).A1) (fun p => (hp p).rc) h.T0 h.hθ
      (fun p => (hp p).hθ) hK G hc.θ j
    rw [ez h]
    exact this.congr fun p => by rw [ez (hp p)]
  have Mc : Tendsto (fun p => mp p j) Fl (𝓝 (mb j)) := by
    obtain ⟨S, eS, -, e⟩ := bbs_mb_eq h
    rw [e]
    have := flow_back_mu_cont (F := Fl) (lm := fun j => c.Λ * (1 - c.γ * (c.β j * g j)))
      (s := fun l => c.η l * g l - c.ξ l * g l ^ 2 - c.π l * g l * zb l)
      (lmp := fun p j => (cp p).Λ * (1 - (cp p).γ * ((cp p).β j * gp p j)))
      (sp := fun p l => (cp p).η l * gp p l - (cp p).ξ l * gp p l ^ 2 - (cp p).π l * gp p l * zp p l)
      one_lt_two (S := S) (bbs_lam h) (fun p => bbs_lam (hp p))
      (fun p l => by obtain ⟨S', eS', b, -⟩ := bbs_mb_eq (hp p); rw [eS, ← eS']; exact b l)
      (fun l => hc.Λ.mul ((hc.γ.mul ((hc.β l).mul (G l))).const_sub 1))
      (fun l => (((hc.η l).mul (G l)).sub ((hc.ξ l).mul ((G l).pow 2))).sub (((hc.π l).mul (G l)).mul (Zc l))) j
    refine this.congr fun p => ?_
    obtain ⟨-, -, -, e'⟩ := bbs_mb_eq (hp p)
    exact (congrFun e' j).symm
  exact (G j).prodMk_nhds ((Zc j).prodMk_nhds Mc)

theorem bbs_phi_cont {P : Type*} {Fl : Filter P} {cp : P → bbs_Coef} (hc : bbs_CoefTendsto Fl cp c)
    {v : P → ℝ × ℝ × ℝ} {v₀ : ℝ × ℝ × ℝ} (hv : Tendsto v Fl (𝓝 v₀)) (j : ℕ) :
    Tendsto (fun p => bbs_phi (cp p) j (v p)) Fl (𝓝 (bbs_phi c j v₀)) := by
  have v1 := hv.fst_nhds
  have v2 := hv.snd_nhds.fst_nhds
  have v3 := hv.snd_nhds.snd_nhds
  refine (v1.sub ((hc.β j).mul (v1.pow 2))).prodMk_nhds ((v2.sub ((hc.θ j).mul (v1.pow 2))).prodMk_nhds ?_)
  exact ((((hc.Λ.mul v3).mul (((hc.γ.mul (hc.β j)).mul v1).const_sub 1)).add ((hc.η j).mul v1)).sub
    ((hc.ξ j).mul (v1.pow 2))).sub (((hc.π j).mul v1).mul v2)

end

section
variable {F : ℕ → Type*} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H H₂ R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {o : F 0} {Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)} {Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ι : ∀ j, E j → F j}

/-- one step of the ball -/
theorem bbs_ball1 (h : bbs_Hyp c J B cc N T g zb mb) (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (k1 : 3 * B * g 0 < 1) (k2 : 2 * κ * a ≤ (a - R) * (1 - 3 * B * g 0)) {j : ℕ}
    {p : E j × ℝ × ℝ × ℝ} (hp : p ∈ bbs_Dom J g zb mb a H j) : ‖ψ j p‖ ≤ a * bbs_u J g (j + 1) := by
  have d0 : ((0 : E j), p.2) ∈ bbs_Dom (E := E) J g zb mb a H j :=
    ⟨by rw [norm_zero]; exact mul_nonneg ha (bbs_u_pos h j).le, hp.2⟩
  have q1 := hl.psiL j _ hp _ d0
  have q2 := hl.psi0 j _ d0
  simp only [sub_self, norm_zero, mul_zero, add_zero, sub_zero] at q1
  have q3 := norm_sub_norm_le (ψ j p) (ψ j (0, p.2))
  have q4 := mul_le_mul_of_nonneg_left hp.1 hκ
  have q5 := bbs_uu h k1 j
  have k0 : 0 < 1 - 3 * B * g 0 := by linarith
  have up := bbs_u_pos h (j + 1)
  have q6 : κ * (a * bbs_u J g j) ≤ (a - R) * bbs_u J g (j + 1) := by
    refine le_of_mul_le_mul_left ?_ k0
    calc _ = κ * a * ((1 - 3 * B * g 0) * bbs_u J g j) := by ring
      _ ≤ κ * a * (2 * bbs_u J g (j + 1)) := mul_le_mul_of_nonneg_left q5 (by positivity)
      _ = 2 * κ * a * bbs_u J g (j + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 up.le
      _ = _ := by ring
  linarith

/-- Continuity of the maps in the parameter, at the points of the domain of the given point `(m², g_0)` and in its norms.
`ψp p, ρp p` are the maps at the parameter `p`, read in the spaces `E_j` of the given point. -/
structure bbs_MapCont {P : Type*} (Fl : Filter P) (J : ℕ∞) (g zb mb : ℕ → ℝ) (a H : ℝ)
    (Ψp : P → ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)) (Φp : P → ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ι : ∀ j, E j → F j)
    (ψp : P → ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρp : P → ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  psi : ∀ j, ∀ x ∈ bbs_Dom (E := E) J g zb mb a H j,
    Tendsto (fun q : P × (E j × ℝ × ℝ × ℝ) => ψp q.1 j q.2) (Fl ×ˢ 𝓝 x) (𝓝 (ψ j x))
  rho : ∀ j, ∀ x ∈ bbs_Dom (E := E) J g zb mb a H j,
    Tendsto (fun q : P × (E j × ℝ × ℝ × ℝ) => ρp q.1 j q.2) (Fl ×ˢ 𝓝 x) (𝓝 (ρ j x))
  mod : ∀ j, ∀ x ∈ bbs_Dom (E := E) J g zb mb a H j, ∀ᶠ q : P × (E j × ℝ × ℝ × ℝ) in Fl ×ˢ 𝓝 x,
    ι (j + 1) (ψp q.1 j q.2) = Ψp q.1 j (ι j q.2.1, q.2.2) ∧ ρp q.1 j q.2 = Φp q.1 j (ι j q.2.1, q.2.2)

theorem bbs_MapCont.mono {P : Type*} {Fl Fl' : Filter P} {Ψp Φp ψp ρp}
    (h : bbs_MapCont (F := F) Fl J g zb mb a H Ψp Φp ι ψp ρp ψ ρ) (hF : Fl' ≤ Fl) :
    bbs_MapCont Fl' J g zb mb a H Ψp Φp ι ψp ρp ψ ρ :=
  ⟨fun j x hx => (h.psi j x hx).mono_left (prod_mono hF le_rfl),
   fun j x hx => (h.rho j x hx).mono_left (prod_mono hF le_rfl),
   fun j x hx => (h.mod j x hx).filter_mono (prod_mono hF le_rfl)⟩

/-- **Lemma `crcont`, first statement: `z_0` and `μ_0` are continuous in `(m², g_0)`.** -/
theorem bbs_crcont [∀ j, CompleteSpace (E j)] {P : Type*} {Fl : Filter P} {cp : P → bbs_Coef} {Jp : P → ℕ∞}
    {gp zp mp : P → ℕ → ℝ} {Ψp : P → ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)} {Φp : P → ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {ψp : P → ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρp : P → ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : ℝ}
    -- the point `(m², g_0)`
    (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H₂ R κ M τ θ b (g 0)) (hτ : 0 ≤ τ)
    (hl : bbs_Lip J g zb mb a H₂ R κ M ψ ρ) (hm : bbs_Model J g zb mb a H₂ o Ψ Φ ι ψ ρ)
    {V : ℕ → ℝ × ℝ × ℝ} (hV : bbs_VFlow c o Ψ Φ V ∧ (V 0).1 = g 0 ∧ bbs_VDom J g zb mb H₂ V)
    -- the neighbouring points
    (hp : ∀ p, bbs_Hyp (cp p) (Jp p) B cc N T (gp p) (zp p) (mp p))
    (hc : bbs_CoefTendsto Fl cp c) (h0 : Tendsto (fun p => gp p 0) Fl (𝓝 (g 0)))
    (hK : ∀ p n, flow_chi (Jp p) n ≤ K * flow_chi J n) (hK1 : 1 ≤ K) (hH : 0 ≤ H) (hKH : K * H ≤ H₂)
    (hcont : bbs_MapCont Fl J g zb mb a H₂ Ψp Φp ι ψp ρp ψ ρ)
    {Vp : P → ℕ → ℝ × ℝ × ℝ} (hVp : ∀ p, bbs_VFlow (cp p) o (Ψp p) (Φp p) (Vp p) ∧ (Vp p 0).1 = gp p 0 ∧
      bbs_VDom (Jp p) (gp p) (zp p) (mp p) H (Vp p)) (j : ℕ) :
    Tendsto (fun p => Vp p j) Fl (𝓝 (V j)) := by
  have vb := bbs_Vbar_cont h hp hc h0 hK
  have Gc : ∀ i, Tendsto (fun p => gp p i) Fl (𝓝 (g i)) := fun i => (vb i).fst_nhds
  have wc : ∀ i, Tendsto (fun p => bbs_w (gp p) i) Fl (𝓝 (bbs_w g i)) := fun i => by
    have g0 := bbs_gp h i
    exact ((Gc i).pow 2).mul ((Real.continuousAt_log g0.ne').tendsto.comp (Gc i)).abs
  have ch := flow_chi_pos J
  have H20 := s.H0
  -- the bounds that pass to the limit
  have bd : ∀ p i, |(Vp p i).1 - gp p i| ≤ H₂ * bbs_w (gp p) i ∧
      |(Vp p i).2.1 - zp p i| ≤ H₂ * (flow_chi J i * bbs_w (gp p) i) ∧
      |(Vp p i).2.2 - mp p i| ≤ H₂ * (flow_chi J i * bbs_w (gp p) i) := by
    intro p i
    obtain ⟨b1, b2, b3⟩ := (hVp p).2.2 i
    have wp := (bbs_w_pos (hp p) i).le
    have cw : 0 ≤ flow_chi J i * bbs_w (gp p) i := mul_nonneg (ch i).le wp
    have hh : H ≤ H₂ := (le_mul_of_one_le_left hH hK1).trans hKH
    have e : H * (flow_chi (Jp p) i * bbs_w (gp p) i) ≤ H₂ * (flow_chi J i * bbs_w (gp p) i) := by
      calc _ ≤ H * ((K * flow_chi J i) * bbs_w (gp p) i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK p i) wp) hH
        _ = (K * H) * (flow_chi J i * bbs_w (gp p) i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKH cw
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right hh wp), b2.trans e, b3.trans e⟩
  -- limits along a finer filter
  have core : ∀ {U : Filter P} [U.NeBot], U ≤ Fl → ∀ {v : ℝ × ℝ × ℝ}, Tendsto (fun p => Vp p 0) U (𝓝 v) →
      ∀ i, Tendsto (fun p => Vp p i) U (𝓝 (V i)) := by
    intro U _ hU v hv
    have hcU := hcont.mono hU
    have ccU : bbs_CoefTendsto U cp c := ⟨fun j => (hc.β j).mono_left hU, fun j => (hc.θ j).mono_left hU,
      fun j => (hc.η j).mono_left hU, fun j => (hc.ξ j).mono_left hU, fun j => (hc.π j).mono_left hU,
      hc.Λ.mono_left hU, hc.γ.mono_left hU⟩
    let X : ∀ i, E i × ℝ × ℝ × ℝ := fun i => Nat.rec (motive := fun i => E i × ℝ × ℝ × ℝ) (0, v)
      (fun i x => (ψ i x, bbs_phi c i x.2 + ρ i x)) i
    have X1 : ∀ i, X (i + 1) = (ψ i (X i), bbs_phi c i (X i).2 + ρ i (X i)) := fun _ => rfl
    have lim_dom : ∀ i, Tendsto (fun p => Vp p i) U (𝓝 (X i).2) → |(X i).2.1 - g i| ≤ H₂ * bbs_w g i ∧
        |(X i).2.2.1 - zb i| ≤ H₂ * (flow_chi J i * bbs_w g i) ∧
        |(X i).2.2.2 - mb i| ≤ H₂ * (flow_chi J i * bbs_w g i) := by
      intro i hi
      have w1 := (wc i).mono_left hU
      have vb1 := (vb i).mono_left hU
      exact ⟨le_of_tendsto_of_tendsto' (hi.fst_nhds.sub vb1.fst_nhds).abs (w1.const_mul H₂) fun p => (bd p i).1,
        le_of_tendsto_of_tendsto' (hi.snd_nhds.fst_nhds.sub vb1.snd_nhds.fst_nhds).abs
          ((w1.const_mul _).const_mul H₂) fun p => (bd p i).2.1,
        le_of_tendsto_of_tendsto' (hi.snd_nhds.snd_nhds.sub vb1.snd_nhds.snd_nhds).abs
          ((w1.const_mul _).const_mul H₂) fun p => (bd p i).2.2⟩
    have main : ∀ i, Tendsto (fun p => (bbs_KK (F := E) 0 (ψp p) (Vp p) i, Vp p i)) U (𝓝 (X i)) ∧
        X i ∈ bbs_Dom (E := E) J g zb mb a H₂ i ∧
        ∀ᶠ p in U, ι i (bbs_KK (F := E) 0 (ψp p) (Vp p) i) = bbs_KK o (Ψp p) (Vp p) i := by
      intro i
      induction i with
      | zero =>
        refine ⟨tendsto_const_nhds.prodMk_nhds hv, ⟨?_, lim_dom 0 hv⟩, Eventually.of_forall fun p => hm.zero⟩
        change ‖(0 : E 0)‖ ≤ _
        rw [norm_zero]; exact mul_nonneg s.a0.le (bbs_u_pos h 0).le
      | succ i ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        have pr : Tendsto (fun p => (p, (bbs_KK (F := E) 0 (ψp p) (Vp p) i, Vp p i))) U (U ×ˢ 𝓝 (X i)) :=
          tendsto_id.prodMk i1
        have k1 := (hcU.psi i _ i2).comp pr
        have r1 := (hcU.rho i _ i2).comp pr
        have m1 := pr.eventually (hcU.mod i _ i2)
        have v1 : Tendsto (fun p => Vp p (i + 1)) U (𝓝 (X (i + 1)).2) := by
          refine ((bbs_phi_cont ccU i1.snd_nhds i).add r1).congr' ?_
          filter_upwards [m1, i3] with p p1 p2
          rw [(hVp p).1 i, ← p2]
          exact congrArg _ p1.2
        refine ⟨k1.prodMk_nhds v1, ⟨?_, lim_dom (i + 1) v1⟩, ?_⟩
        · exact bbs_ball1 h hl s.a0.le s.κ0 s.k1 s.k2 i2
        · filter_upwards [m1, i3] with p p1 p2
          change ι (i + 1) (ψp p i _) = Ψp p i _
          rw [← p2]; exact p1.1
    -- the limit is a flow at the given point
    obtain ⟨W, -, -, -, W4⟩ := bbs_V_unique h s hτ hl hm
    have eK : ∀ i, (X i).1 = bbs_KK (F := E) 0 ψ (fun i => (X i).2) i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [X1]; change ψ i (X i) = ψ i (_, (X i).2); rw [← ih]
    have dX : bbs_VDom J g zb mb H₂ fun i => (X i).2 := fun i => (main i).2.1.2
    have fX : bbs_VFlow c o Ψ Φ fun i => (X i).2 := by
      rw [(bbs_lift h hl hm s.a0.le s.κ0 s.k1 s.k2 dX).2]
      refine ⟨fun _ => rfl, fun i => ?_⟩
      rw [← eK]
    have sX : (X 0).2.1 = g 0 := by
      refine tendsto_nhds_unique (main 0).1.snd_nhds.fst_nhds ?_
      exact (h0.mono_left hU).congr fun p => ((hVp p).2.1).symm
    have e : (fun i => (X i).2) = V := (W4 _ fX sX dX).trans (W4 _ hV.1 hV.2.1 hV.2.2).symm
    intro i
    have := (main i).1.snd_nhds
    rwa [show (X i).2 = V i from congrFun e i] at this
  -- compactness of bounded sets in `ℝ³`
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  have cb : ∀ᶠ p in Fl, Vp p 0 ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (‖bbs_Vb g zb mb 0‖ + 1 + H₂ * (bbs_w g 0 + 1)) := by
    have e1 := (vb 0).norm.eventually (gt_mem_nhds (lt_add_one ‖bbs_Vb g zb mb 0‖))
    have e2 := (wc 0).eventually (gt_mem_nhds (lt_add_one (bbs_w g 0)))
    filter_upwards [e1, e2] with p p1 p2
    rw [mem_closedBall_zero_iff]
    obtain ⟨b1, b2, b3⟩ := bd p 0
    have wp := (bbs_w_pos (hp p) 0).le
    have q : H₂ * (flow_chi J 0 * bbs_w (gp p) 0) ≤ H₂ * bbs_w (gp p) 0 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left wp (flow_chi_le_one J 0)) H20.le
    have n : ‖Vp p 0 - bbs_Vb (gp p) (zp p) (mp p) 0‖ ≤ H₂ * bbs_w (gp p) 0 :=
      max_le b1 (max_le (b2.trans q) (b3.trans q))
    have t := norm_le_norm_add_norm_sub' (Vp p 0) (bbs_Vb (gp p) (zp p) (mp p) 0)
    have := mul_le_mul_of_nonneg_left p2.le H20.le
    linarith
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) _).ultrafilter_le_nhds
    (U.map fun p => Vp p 0) (le_principal_iff.2 (hU cb))
  exact core hU hv j

end

/-- **All conditions of smallness at once.** Constants: those of (A1), (A2), (A3). `H_*` depends on them and on `b`, `g_*` also
on `H`. -/
theorem bbs_all_small {B cc T Λ γ R κ M a b : ℝ} (N : ℕ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T)
    (hΛ : 4 ≤ Λ) (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (ha : 0 < a) (hRa : R < a * (1 - 2 * κ))
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ H, Hs ≤ H → ∃ gs : ℝ, 0 < gs ∧ ∀ (c : bbs_Coef) (J : ℕ∞) (g zb mb : ℕ → ℝ),
      c.Λ = Λ → c.γ = γ → bbs_Data c J B cc N T g zb mb → 0 < g 0 → g 0 ≤ gs →
      bbs_Hyp c J B cc N T g zb mb ∧
      bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M 1 ((1 + 2 * κ) / 2) b (g 0) ∧
      bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M ((1 + 2 * κ) / 2) (g 0) := by
  set C0 := bbs_C0 Λ γ B cc N T with hC0
  set C3 := bbs_C3 Λ γ B T with hC3
  have L0 : 0 ≤ Λ := by linarith
  have p0 : 0 ≤ C0 := by
    rw [hC0]; unfold bbs_C0 bbs_A bbs_Cy bbs_Cx bbs_Z flow_cs; positivity
  have p3 : 0 ≤ C3 := by rw [hC3]; unfold bbs_C3; positivity
  have q : 0 < 1 - 2 * κ := by
    by_contra hh; push Not at hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hh]
  have z1 : 0 ≤ 2 * C0 * (M * a + 1) := by positivity
  have z2 : 0 ≤ C0 * (M + 2) / b := by positivity
  refine ⟨1 + 2 * C0 * (M * a + 1) + C0 * (M + 2) / b, by linarith, fun H hH => ?_⟩
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e1 := bbs_small (B := B) p0 p3 ha hκ hM hR hRa hb hb1.le hH
  have e2 := ide.eventually (gt_mem_nhds (Real.exp_pos (-4)))
  have e3 := (ide.const_mul B).eventually (gt_mem_nhds (show B * 0 < 1 / 2 by norm_num))
  have e4 := ((ide.const_mul B).const_mul γ).eventually (gt_mem_nhds (show γ * (B * 0) < 1 / 2 by norm_num))
  have e5 := bbs_small2 (C0 := C0) (C3 := C3) (B := B) (cs := flow_cs cc N) (a := a) (H := H) (M := M)
    (show κ < 1 / 2 by linarith)
  obtain ⟨gs, gs0, hgs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((((e1.and e2).and e3).and e4).and e5)
  refine ⟨gs, gs0, fun c J g zb mb cΛ cγ hd g0 g1 => ?_⟩
  obtain ⟨⟨⟨⟨s, s2⟩, s3⟩, s4⟩, s5⟩ := hgs (show g 0 ∈ Set.Ioc 0 gs from ⟨g0, g1⟩)
  subst cΛ cγ
  exact ⟨hd.hyp g0 s2.le s3.le s4.le, s, s5⟩

end Rg
