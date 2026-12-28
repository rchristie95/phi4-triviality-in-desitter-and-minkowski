import FixedCoupling.RgBbs8

/-!
# Flow near a non-hyperbolic fixed point, part 9: Lemmas `Vdecides` and `crcont` together

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, Lemmas `lem:Vdecides` and `lem:crcont`, with everything that they use of arXiv 1211.2477.

`bbs_Point` lists what is assumed at one point `(m², g_0)`; `bbs_crcont_full` is the result: existence, uniqueness, continuity of
`(m², g_0) ↦ (z_0, μ_0)`, differentiability in `g_0` with `|∂z_0/∂g_0|, |∂μ_0/∂g_0| ≤ C_r`, uniform constants.

Differences from the text: the parameters form any topological space `X`. (A3) is assumed with `k H` in place of `H`, `k` a bound for
`χ'_j/χ_j` (`2^k` in the text, which also needs `g_*(2^k h)`); (A3) in the text holds for every `h` if `g_0` is small. What the text derives from
Proposition `prop:contin` and the decomposition, namely `bbs_Point`, `bbs_CoefTendsto`, `bbs_MapCont`, is assumed, not proved.
-/

open Finset Filter Topology

namespace Rg

section
variable {F : ℕ → Type*} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H H₂ R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {o : F 0} {Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)} {Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ι : ∀ j, E j → F j}

theorem bbs_VDom_mono (h : bbs_Hyp c J B cc N T g zb mb) (hH : H ≤ H₂) {V : ℕ → ℝ × ℝ × ℝ}
    (hV : bbs_VDom J g zb mb H V) : bbs_VDom J g zb mb H₂ V := fun j => by
  have wp := (bbs_w_pos h j).le
  have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
  obtain ⟨i1, i2, i3⟩ := hV j
  exact ⟨i1.trans (mul_le_mul_of_nonneg_right hH wp), i2.trans (mul_le_mul_of_nonneg_right hH cw),
    i3.trans (mul_le_mul_of_nonneg_right hH cw)⟩

theorem bbs_Dom_mono (h : bbs_Hyp c J B cc N T g zb mb) (hH : H ≤ H₂) (j : ℕ) :
    bbs_Dom (E := E) J g zb mb a H j ⊆ bbs_Dom J g zb mb a H₂ j := fun p hp => by
  have wp := (bbs_w_pos h j).le
  have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le wp
  obtain ⟨i0, i1, i2, i3⟩ := hp
  exact ⟨i0, i1.trans (mul_le_mul_of_nonneg_right hH wp), i2.trans (mul_le_mul_of_nonneg_right hH cw),
    i3.trans (mul_le_mul_of_nonneg_right hH cw)⟩

theorem bbs_Lip.mono (h : bbs_Hyp c J B cc N T g zb mb) (hH : H ≤ H₂) (hl : bbs_Lip J g zb mb a H₂ R κ M ψ ρ) :
    bbs_Lip J g zb mb a H R κ M ψ ρ :=
  have i := fun j => bbs_Dom_mono (E := E) (a := a) h hH j
  ⟨fun j V hV => hl.psi0 j V (i j hV), fun j p hp q hq => hl.psiL j p (i j hp) q (i j hq),
    fun j p hp => hl.rho j p (i j hp), fun j p hp q hq => hl.rhoL j p (i j hp) q (i j hq)⟩

theorem bbs_Model.mono (h : bbs_Hyp c J B cc N T g zb mb) (hH : H ≤ H₂)
    (hm : bbs_Model J g zb mb a H₂ o Ψ Φ ι ψ ρ) : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ :=
  have i := fun j => bbs_Dom_mono (E := E) (a := a) h hH j
  ⟨hm.zero, fun j p hp => hm.psi j p (i j hp), fun j p hp => hm.rho j p (i j hp)⟩

end

/-- **What is assumed at one point `(m², g_0)`**, and where the text proves it.
* `data`: (A1), (A2) for the coefficients of the decomposition, text "(A2) and the third-order error", "(A1)"; `V̄` is the triangular
  flow with `z̄_∞ = μ̄_∞ = 0`, which exists by `bbs_Data_exists`.
* `a3`: (A3), values and first derivatives, on the domain `D_j` with `H`: Proposition `prop:contin` (a), text "(A3)".
* `a3psi`, `a3rho`: (A3), second derivatives (the third ones are not needed): the same.
* `model`: the maps `ψ_j, ρ_j` of the normed spaces are the maps `Ψ_j, Φ_j` between activities, which do not depend on `g_0`. -/
structure bbs_Point {F : ℕ → Type*} {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (c : bbs_Coef) (J : ℕ∞) (B cc : ℝ) (N : ℕ) (T : ℝ) (g zb mb : ℕ → ℝ) (a H R κ M : ℝ)
    (o : F 0) (Ψ : ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1)) (Φ : ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ι : ∀ j, E j → F j)
    (ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)) (ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  data : bbs_Data c J B cc N T g zb mb
  a3 : ∃ ψ' ρ', bbs_A3a J g zb mb a H R κ M ψ ρ ψ' ρ' ∧
    (∀ j, ∃ ψ'', bbs_A3bd (bbs_Dom (E := E) J g zb mb a H j) (bbs_u J g (j + 1)) (bbs_w g (j + 1)) M (ψ' j) ψ'') ∧
    ∀ j, ∃ ρ'', bbs_A3bd (bbs_Dom (E := E) J g zb mb a H j) (bbs_u J g (j + 1)) (bbs_w g (j + 1)) M (ρ' j) ρ''
  model : bbs_Model J g zb mb a H o Ψ Φ ι ψ ρ

/-- **Lemmas `Vdecides` and `crcont` together.** `X` is the space of the points `x = (m², g_0)`, with a normed space
`E x j` for each point and scale. `k` is a bound for the ratio of the `χ_j` of neighbouring points (`2^k` in the text).
(1) There is a family `V x` of flows with `K_0 = 0` and first coordinate `g_0(x)`, satisfying the bounds with `b H`; `V x` is the
only such flow with the bounds on `V` in (fdom), even with `k H` in place of `H`; `z_∞ = μ_∞ = 0`.
(2) `x ↦ V x j` is continuous at `x₀`, if the coefficients, `g_0` and the maps (in the norms of `x₀`) are.
(3) Along a curve `x(t)` with fixed `m²` and `g_0(x(t)) = t` it is differentiable, with `‖∂V_0‖ ≤ C_r`. -/
theorem bbs_crcont_full {B cc T Λ γ R κ M a b k : ℝ} (N : ℕ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T)
    (hΛ : 4 ≤ Λ) (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (ha : 0 < a) (hRa : R < a * (1 - 2 * κ))
    (hb : 0 < b) (hb1 : b < 1) (hk : 1 ≤ k) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ H, Hs ≤ H → ∃ gs : ℝ, 0 < gs ∧
      ∀ (X : Type*) [TopologicalSpace X] (F : ℕ → Type*) (E : X → ℕ → Type*) [∀ x j, NormedAddCommGroup (E x j)]
        [∀ x j, NormedSpace ℝ (E x j)] [∀ x j, CompleteSpace (E x j)] (c : X → bbs_Coef) (J : X → ℕ∞)
        (g zb mb : X → ℕ → ℝ) (o : F 0) (Ψ : X → ∀ j, F j × ℝ × ℝ × ℝ → F (j + 1))
        (Φ : X → ∀ j, F j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ι : ∀ x j, E x j → F j)
        (ψ : ∀ x j, E x j × ℝ × ℝ × ℝ → E x (j + 1)) (ρ : ∀ x j, E x j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
        (∀ x, (c x).Λ = Λ ∧ (c x).γ = γ ∧ 0 < g x 0 ∧ g x 0 ≤ gs ∧
          bbs_Point (c x) (J x) B cc N T (g x) (zb x) (mb x) a (k * H) R κ M o (Ψ x) (Φ x) (ι x) (ψ x) (ρ x)) →
        ∃ V : X → ℕ → ℝ × ℝ × ℝ,
          (∀ x, bbs_VFlow (c x) o (Ψ x) (Φ x) (V x) ∧ (V x 0).1 = g x 0 ∧
            bbs_VDom (J x) (g x) (zb x) (mb x) (b * H) (V x) ∧
            Tendsto (fun j => (V x j).2.1) atTop (𝓝 0) ∧ Tendsto (fun j => (V x j).2.2) atTop (𝓝 0) ∧
            ∀ V', bbs_VFlow (c x) o (Ψ x) (Φ x) V' → (V' 0).1 = g x 0 →
              bbs_VDom (J x) (g x) (zb x) (mb x) (k * H) V' → V' = V x) ∧
          (∀ x₀, bbs_CoefTendsto (𝓝 x₀) c (c x₀) → ContinuousAt (fun x => g x 0) x₀ →
            (∀ᶠ x in 𝓝 x₀, ∀ n, flow_chi (J x) n ≤ k * flow_chi (J x₀) n) →
            (∃ ψp ρp, bbs_MapCont (𝓝 x₀) (J x₀) (g x₀) (zb x₀) (mb x₀) a (k * H) Ψ Φ (ι x₀) ψp ρp (ψ x₀) (ρ x₀)) →
            ∀ j, ContinuousAt (fun x => V x j) x₀) ∧
          ∀ (x : ℝ → X) (t₀ : ℝ), (∀ᶠ t in 𝓝 t₀, c (x t) = c (x t₀) ∧ J (x t) = J (x t₀) ∧ Ψ (x t) = Ψ (x t₀) ∧
              Φ (x t) = Φ (x t₀) ∧ g (x t) 0 = t) →
            ∀ j, ∃ V', HasDerivAt (fun t => V (x t) j) V' t₀ ∧
              ‖V'‖ ≤ bbs_Cr Λ γ B cc N T * (g (x t₀) j ^ 2 / t₀ ^ 2) := by
  obtain ⟨Hs, Hs0, hs⟩ := bbs_all_small N hB hcc hT hΛ hγ hR hκ hM ha hRa hb hb1
  refine ⟨Hs, Hs0, fun H hH => ?_⟩
  have H0 : 0 < H := Hs0.trans_le hH
  have HkH : H ≤ k * H := le_mul_of_one_le_left H0.le hk
  obtain ⟨g1, g10, hg1⟩ := hs H hH
  obtain ⟨g2, g20, hg2⟩ := hs (k * H) (hH.trans HkH)
  refine ⟨min g1 g2, lt_min g10 g20, fun X _ F E _ _ _ c J g zb mb o Ψ Φ ι ψ ρ hx => ?_⟩
  have h1 := fun x => hg1 (c x) (J x) (g x) (zb x) (mb x) (hx x).1 (hx x).2.1 (hx x).2.2.2.2.data (hx x).2.2.1
    ((hx x).2.2.2.1.trans (min_le_left _ _))
  have h2 := fun x => hg2 (c x) (J x) (g x) (zb x) (mb x) (hx x).1 (hx x).2.1 (hx x).2.2.2.2.data (hx x).2.2.1
    ((hx x).2.2.2.1.trans (min_le_right _ _))
  have hl : ∀ x, bbs_Lip (J x) (g x) (zb x) (mb x) a (k * H) R κ M (ψ x) (ρ x) := fun x => by
    obtain ⟨-, -, -, -, ⟨-, ⟨ψ', ρ', q, -, -⟩, -⟩⟩ := hx x
    exact q.lip
  have hm := fun x => (hx x).2.2.2.2.model
  have hl1 := fun x => (hl x).mono (h1 x).1 HkH
  have hm1 := fun x => (hm x).mono (h1 x).1 HkH
  choose V v1 v2 v3 _ using fun x => bbs_V_unique (h1 x).1 (h1 x).2.1 zero_le_one (hl1 x) (hm1 x)
  have bH : b * H ≤ H := mul_le_of_le_one_left H0.le hb1.le
  have dH : ∀ x, bbs_VDom (J x) (g x) (zb x) (mb x) H (V x) := fun x => bbs_VDom_mono (h1 x).1 bH (v3 x)
  have dk : ∀ x, bbs_VDom (J x) (g x) (zb x) (mb x) (k * H) (V x) := fun x => bbs_VDom_mono (h1 x).1 HkH (dH x)
  refine ⟨V, fun x => ⟨v1 x, v2 x, v3 x, ?_, ?_, fun V' f s d => ?_⟩, fun x₀ cc' cg cχ hcm j => ?_, fun x t₀ hev j => ?_⟩
  · simpa using (bbs_dom_lim (h1 x).1 H0.le fun j => (dH x j).2.1).add (h1 x).1.zl
  · simpa using (bbs_dom_lim (h1 x).1 H0.le fun j => (dH x j).2.2).add (h1 x).1.ml
  · obtain ⟨W, -, -, -, W4⟩ := bbs_V_unique (h2 x).1 (h2 x).2.1 zero_le_one (hl x) (hm x)
    exact (W4 _ f s d).trans (W4 _ (v1 x) (v2 x) (dk x)).symm
  · obtain ⟨ψp, ρp, hcm⟩ := hcm
    let P := {x : X // ∀ n, flow_chi (J x) n ≤ k * flow_chi (J x₀) n}
    let Fl : Filter P := comap Subtype.val (𝓝 x₀)
    have tv : Tendsto (Subtype.val : P → X) Fl (𝓝 x₀) := tendsto_comap
    have pv : ∀ {Y : Type _} (l : Filter Y), Tendsto (fun q : P × Y => (q.1.val, q.2)) (Fl ×ˢ l) (𝓝 x₀ ×ˢ l) :=
      fun l => tv.prodMap tendsto_id
    have hc2 : bbs_MapCont Fl (J x₀) (g x₀) (zb x₀) (mb x₀) a (k * H) (fun p : P => Ψ p.1) (fun p : P => Φ p.1)
        (ι x₀) (fun p : P => ψp p.1) (fun p : P => ρp p.1) (ψ x₀) (ρ x₀) :=
      ⟨fun j y hy => (hcm.psi j y hy).comp (pv _), fun j y hy => (hcm.rho j y hy).comp (pv _),
        fun j y hy => (pv _).eventually (hcm.mod j y hy)⟩
    have := bbs_crcont (P := P) (Fl := Fl) (H := H) (cp := fun p => c p.1) (Jp := fun p => J p.1)
      (gp := fun p => g p.1) (zp := fun p => zb p.1) (mp := fun p => mb p.1) (Vp := fun p => V p.1)
      (h2 x₀).1 (h2 x₀).2.1 zero_le_one (hl x₀) (hm x₀) ⟨v1 x₀, v2 x₀, dk x₀⟩ (fun p => (h1 p.1).1)
      ⟨fun j => (cc'.β j).comp tv, fun j => (cc'.θ j).comp tv, fun j => (cc'.η j).comp tv,
        fun j => (cc'.ξ j).comp tv, fun j => (cc'.π j).comp tv, cc'.Λ.comp tv, cc'.γ.comp tv⟩
      (cg.tendsto.comp tv) (fun p => p.2) hk H0.le le_rfl hc2 (fun p => ⟨v1 p.1, v2 p.1, dH p.1⟩) j
    have mc : map (Subtype.val : P → X) Fl = 𝓝 x₀ := map_comap_of_mem (by
      filter_upwards [cχ] with y hy using ⟨⟨y, hy⟩, rfl⟩)
    change Tendsto (fun x => V x j) (𝓝 x₀) (𝓝 (V x₀ j))
    rw [← mc]
    exact this
  · obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 hev
    have g00 : g (x t₀) 0 = t₀ := (hη (by simpa using η0)).2.2.2.2
    obtain ⟨-, -, -, -, ⟨-, ⟨ψ', ρ', q, q1, q2⟩, -⟩⟩ := hx (x t₀)
    choose ψ'' hψ using q1
    choose ρ'' hρ using q2
    have ev : ∀ t, |t - g (x t₀) 0| ≤ η / 2 → c (x t) = c (x t₀) ∧ J (x t) = J (x t₀) ∧ Ψ (x t) = Ψ (x t₀) ∧
        Φ (x t) = Φ (x t₀) ∧ g (x t) 0 = t := fun t ht => hη (by
      rw [Real.dist_eq, ← g00]; linarith)
    have := bbs_diff_g0 (h2 (x t₀)).1 (h2 (x t₀)).2.1 hR one_pos hb.le hb1 (h2 (x t₀)).2.2 (hl (x t₀)) (hm (x t₀))
      (fun p hp => ⟨_, _, q.tay (h2 (x t₀)).1 hM hψ hρ hp⟩) (half_pos η0) (G := fun t => g (x t))
      (Z := fun t => zb (x t)) (Mb := fun t => mb (x t)) (V := fun t => V (x t))
      (fun t ht => by
        obtain ⟨e1, e2, -, -, e5⟩ := ev t ht
        refine ⟨?_, e5⟩
        have := (h1 (x t)).1
        rwa [e1, e2] at this)
      (fun t ht => by
        obtain ⟨e1, e2, e3, e4, e5⟩ := ev t ht
        refine ⟨?_, (v2 (x t)).trans e5, ?_⟩
        · have := v1 (x t)
          rwa [e1, e3, e4] at this
        · have := bbs_VDom_mono (h1 (x t)).1 (mul_le_mul_of_nonneg_left HkH hb.le) (v3 (x t))
          rwa [e2] at this) j
    rw [(hx (x t₀)).1, (hx (x t₀)).2.1] at this
    rw [g00] at this
    exact this

end Rg
