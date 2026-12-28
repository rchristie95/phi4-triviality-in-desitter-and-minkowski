import FixedCoupling.RgInf2

/-!
**Proposition 3 (T7)** of `notes/t1_t7_localisation.md`, and (T7) of `notes/small_coupling_revised.tex`, on
`ℤ⁴`, with infinitely many polymers, the weights `A^α`, `A^α'` and the regulators of the text:
`inf_T7_G` for `G^γ`, `G^γ'` on blocks of any side `R ≥ 1` (single sites included), `inf_T7_cG` for
`𝒢^(γ)`, `𝒢^(γ')` on blocks of side `R ≥ 2`.

An activity `K` is a function of a polymer `X`, that is a finite set of blocks, and of a field on all
of `ℤ⁴`; only connected `X` matter. Hypotheses as in the text: `F a X` depends on the field in `X^□` only
and is smooth (`inf_On`); invariance under translations by blocks (`inf_Inv`);
`‖F_a(X)‖_(vh,T(φ)) ≤ M A^α(X) Reg_γ(X,φ)`; `a ↦ F_a(X,φ)` continuous at `a₀` for each `(X,φ)`.
Conclusion: `‖F_a - F_(a₀)‖' → 0` as `a → a₀`, where `‖·‖'` is the supremum over connected `X` and all
fields `φ` on `ℤ⁴`, with values in `[0,∞]`.

Proof: `Rg.norm_T7` for the polymers that contain the block `0`, with the fields on `X^(□,1)` as the
finite-dimensional space of the polymer `X`; then translations.

Differences from the text: the parameter space is any topological space; the side `R` of the blocks is
any natural number and not only `L^j`; `𝒢` for `R ≥ 2` (the text: `j ≥ 1`); `α` and `α'` are any real
numbers with `α' < α`; `P` is any number of differences; the values are in any real normed space. The
text's torus version is `Rg.norm_T7_G`, `Rg.norm_T7_cG`.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The weight `A(X)^α`. -/
noncomputable def inf_A (ρ α : ℝ) (X : Finset (sY_Site 4)) : ℝ := wt grid ρ X ^ α

/-- `sup ‖K(X)‖_(h,T(φ)) / W(X,φ)` over connected polymers and all fields on `ℤ⁴`. -/
noncomputable def inf_N (P : ℕ) (h : ℝ) (R : ℕ) (W : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → ℝ)
    (K : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → A) : ℝ≥0∞ :=
  ⨆ X, ⨆ _ : Conn grid X, ⨆ φ, inf_T P h R (K X) φ / ENNReal.ofReal (W X φ)

/-- Invariance under translations by blocks: `K(X + v)(φ) = K(X)(φ(· + v))`. -/
def inf_Inv (R : ℕ) (K : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → A) : Prop :=
  ∀ v X, Conn grid X → ∀ φ, K (inf_tr v X) φ = K X (inf_sh (inf_bv R v) φ)

theorem inf_A_eq (ρ α : ℝ) {X : Finset (sY_Site 4)} (hX : Conn grid X) :
    inf_A ρ α X = (ρ ^ (X.card - 16)) ^ α := by rw [inf_A, clos_wt grid ρ X hX]

theorem inf_A_pos {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) {X : Finset (sY_Site 4)} (hX : Conn grid X) :
    0 < inf_A ρ α X := by rw [inf_A_eq ρ α hX]; positivity

theorem inf_A_tr (ρ α : ℝ) (v : sY_Site 4) {X : Finset (sY_Site 4)} (hX : Conn grid X) :
    inf_A ρ α (inf_tr v X) = inf_A ρ α X := by
  rw [inf_A_eq ρ α hX, inf_A_eq ρ α (inf_conn_tr v hX), inf_card_tr]

/-- Step 1 of the proof: `A^α/A^α'` is small, except for finitely many polymers that contain a given
block. -/
theorem inf_A_tail {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α α' : ℝ} (hα : α' < α) (ε : ℝ) (hε : 0 < ε) :
    {X : {X : Finset (sY_Site 4) // Conn grid X ∧ 0 ∈ X} |
      ε < inf_A ρ α X.1 / inf_A ρ α' X.1}.Finite := by
  have h1 : Tendsto (fun m : ℕ => (ρ ^ (α - α')) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one hρ.le hρ1 (by linarith))
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have h2 : (⋃ n ∈ Finset.range (N + 17), {X : Finset (Fin 4 → ℤ) |
      Conn grid X ∧ (0 : Fin 4 → ℤ) ∈ X ∧ X.card = n}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => (clos_count_grid 0 n).1
  refine (h2.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun X hX => ?_
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨X.1.card, ?_, X.2.1, X.2.2, rfl⟩
  rw [Finset.mem_range]
  by_contra hc
  have h3 := hN (X.1.card - 16) (by omega)
  rw [Set.mem_ofPred_eq, inf_A_eq ρ α X.2.1, inf_A_eq ρ α' X.2.1, ← Real.rpow_sub (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_comm, Real.rpow_mul hρ.le, Real.rpow_natCast]
    at hX
  exact absurd hX (not_lt.2 h3.le)

/-- (T7) on `ℤ⁴` for a pair of regulators with the properties `inf_Reg`. -/
theorem inf_T7 {𝒜 : Type*} [TopologicalSpace 𝒜] (P : ℕ) {h v : ℝ} (hh : 0 < h) (hv : 1 < v) (R : ℕ)
    {Reg Reg' : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → ℝ} (hReg : inf_Reg R Reg Reg')
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α α' : ℝ} (hα : α' < α)
    {F : 𝒜 → Finset (sY_Site 4) → (sY_Site 4 → ℝ) → A}
    (hF : ∀ a X, Conn grid X → inf_On (inf_nb R X 15) (F a X)) (hinv : ∀ a, inf_Inv R (F a))
    {M : ℝ} (hb : ∀ a X, Conn grid X → ∀ φ,
      inf_T P (v * h) R (F a X) φ ≤ ENNReal.ofReal (M * inf_A ρ α X * Reg X φ))
    (a₀ : 𝒜) (hc : ∀ X, Conn grid X → ∀ φ, ContinuousAt (fun a => F a X φ) a₀) :
    Tendsto (fun a => inf_N P h R (fun X φ => inf_A ρ α' X * Reg' X φ)
      fun X φ => F a X φ - F a₀ X φ) (𝓝 a₀) (𝓝 0) := by
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hv0 : 0 < v := by linarith
  have hvh : 0 < v * h := by positivity
  set V : ℝ≥0 := ⟨v, hv0.le⟩ with hV
  have hV0 : 0 < V := by exact_mod_cast hv0
  have hV1 : V⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hv)
  let ι := {X : Finset (sY_Site 4) // Conn grid X ∧ 0 ∈ X}
  let Y : ι → Finset (sY_Site 4) := fun X => inf_nb R X.1 16
  have hOn : ∀ a (X : ι), inf_On (Y X) (F a X.1) := fun a X =>
    (hF a X.1 X.2.1).mono (inf_nb_mono R X.1 (by norm_num))
  -- a field on `Y X`, extended by zero
  have hY : ∀ (X : ι) (φ : sY_Site 4 → ℝ), ∀ x ∈ inf_nb R X.1 16,
      sY_ext (Y X) (sY_res (Y X) φ) x = φ x := fun X φ => inf_ext_res φ
  have main : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝 a₀, ∀ (X : ι) (φ : sY_Site 4 → ℝ),
      inf_T P h R (fun φ => F a X.1 φ - F a₀ X.1 φ) φ
        ≤ ENNReal.ofReal (ε * (inf_A ρ α' X.1 * Reg' X.1 φ)) := by
    intro ε hε
    have hbd : ∀ a (X : ι) (ψ : Y X → ℝ), norm_T (V⁻¹ • inf_p P (Y X) hh hR0)
        (fun ψ => F a X.1 (sY_ext (Y X) ψ)) ψ
          ≤ ENNReal.ofReal (max M 0 * inf_A ρ α X.1 * Reg X.1 (sY_ext (Y X) ψ)) := by
      intro a X ψ
      have h1 := inf_T_eq (P := P) hvh hR0 (hOn a X) (sY_ext (Y X) ψ)
      rw [inf_res_ext] at h1
      rw [← inf_p_scale hh hR0 hV0 hvh]
      refine h1.symm.le.trans ((hb a X.1 X.2.1 _).trans (ENNReal.ofReal_le_ofReal ?_))
      have := (inf_A_pos hρ α X.2.1).le
      have := (hReg.pos X.1 (sY_ext (Y X) ψ)).le
      gcongr
      exact le_max_left _ _
    have h2 := norm_T7 (ι := ι) (E := fun X => (Y X → ℝ)) (l := 𝓝 a₀)
      (fun X => inf_p P (Y X) hh hR0) (fun X => ⟨h, hh, inf_p_norm hh hR0⟩)
      (inv_ne_zero hV0.ne') hV1
      (F := fun a X ψ => F a X.1 (sY_ext (Y X) ψ)) (F₀ := fun X ψ => F a₀ X.1 (sY_ext (Y X) ψ))
      (fun a X => (hOn a X).smooth) (fun X => (hOn a₀ X).smooth) (fun X => ⊥)
      (fun a X φ w hw => by rw [(Submodule.mem_bot ℝ).1 hw, add_zero])
      (fun X φ w hw => by rw [(Submodule.mem_bot ℝ).1 hw, add_zero])
      (w := fun X => inf_A ρ α X.1) (w' := fun X => inf_A ρ α' X.1)
      (fun X => inf_A_pos hρ α X.2.1) (fun X => inf_A_pos hρ α' X.2.1)
      (Reg := fun X ψ => Reg X.1 (sY_ext (Y X) ψ)) (Reg' := fun X ψ => Reg' X.1 (sY_ext (Y X) ψ))
      (fun X ψ => hReg.pos _ _) (fun X ψ => hReg.pos' _ _) (K := max M 0) (le_max_right _ _)
      hbd (hbd a₀) (fun X ψ => hc X.1 X.2.1 _) (inf_A_tail hρ hρ1 hα) (fun X ψ => hReg.le _ _)
      (fun X r => by
        obtain ⟨C, hC⟩ := hReg.ball X.1 r
        refine ⟨C, fun ψ hψ => hC _ fun x hx => ?_⟩
        rw [mem_closedBall_zero_iff] at hψ
        have h3 := (norm_le_pi_norm ψ ⟨x, hx⟩).trans hψ
        have h4 : sY_ext (Y X) ψ x = ψ ⟨x, hx⟩ := by
          have : x ∈ Y X := hx
          simp [sY_ext, this]
        rw [h4]; exact h3)
      (fun X ε hε => by
        obtain ⟨r, c, hc, hco⟩ := hReg.coer X.1 ε hε
        refine ⟨max r 0, c, hc, fun ψ => (hco (sY_ext (Y X) ψ)).imp_right fun h3 =>
          ⟨h3.1, 0, Submodule.zero_mem _, ?_⟩⟩
        rw [add_zero]
        refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun y => ?_
        have h4 := h3.2 y y.2
        have h5 : sY_ext (Y X) ψ y = ψ y := by simp [sY_ext]
        rw [h5] at h4
        exact h4.trans (le_max_left _ _)) ε hε
    filter_upwards [h2] with a ha X φ
    have h3 := ha X (sY_res (Y X) φ)
    rw [inf_T_eq hh hR0 ((hOn a X).sub (hOn a₀ X))]
    refine h3.trans (le_of_eq ?_)
    rw [hReg.dep' X.1 _ φ (hY X φ)]
  -- translations
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ e := by
    by_cases ht : e = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  filter_upwards [main ε hε] with a ha
  refine le_trans ?_ hεe
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun φ => ?_
  have hpos : 0 < inf_A ρ α' X * Reg' X φ := mul_pos (inf_A_pos hρ α' hX) (hReg.pos' _ _)
  rw [ENNReal.div_le_iff (by simpa using hpos) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hε.le]
  obtain ⟨⟨b, hb⟩⟩ := hX.nonempty
  -- the translate that contains `0`
  set X₀ := inf_tr (-b) X with hX₀
  have hX₀c : Conn grid X₀ := inf_conn_tr (-b) hX
  have h0 : (0 : sY_Site 4) ∈ X₀ := by
    rw [hX₀, inf_tr, Finset.mem_map]
    exact ⟨b, hb, by simp⟩
  have hXX : X = inf_tr b X₀ := by
    rw [hX₀, inf_tr, inf_tr, Finset.map_map]
    ext x
    simp [Equiv.addRight]
  have h1 := ha ⟨X₀, hX₀c, h0⟩ (inf_sh (inf_bv R b) φ)
  have h2 : (fun ψ => F a X ψ - F a₀ X ψ)
      = fun ψ => (fun χ => F a X₀ χ - F a₀ X₀ χ) (inf_sh (inf_bv R b) ψ) := by
    funext ψ
    simp only
    rw [← hinv a b X₀ hX₀c ψ, ← hinv a₀ b X₀ hX₀c ψ, ← hXX]
  beta_reduce
  rw [h2, inf_T_sh (fun χ => F a X₀ χ - F a₀ X₀ χ)]
  refine h1.trans (le_of_eq ?_)
  rw [← hReg.tr' b X₀ φ, ← hXX]
  have h3 : inf_A ρ α' X₀ = inf_A ρ α' X := inf_A_tr ρ α' (-b) hX
  simp only [h3]

/-- **Proposition 3 (T7)** on `ℤ⁴` for the regulators `G^γ`; blocks of any side, single sites included. -/
theorem inf_T7_G {𝒜 : Type*} [TopologicalSpace 𝒜] (P : ℕ) {h v l : ℝ} (hh : 0 < h) (hv : 1 < v)
    (hl : 0 < l) (R : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α α' : ℝ} (hα : α' < α) {γ γ' : ℝ}
    (hγ : 0 < γ) (hγ' : γ < γ') {F : 𝒜 → Finset (sY_Site 4) → (sY_Site 4 → ℝ) → A}
    (hF : ∀ a X, Conn grid X → inf_On (inf_nb R X 15) (F a X)) (hinv : ∀ a, inf_Inv R (F a))
    {M : ℝ} (hb : ∀ a X, Conn grid X → ∀ φ,
      inf_T P (v * h) R (F a X) φ ≤ ENNReal.ofReal (M * inf_A ρ α X * inf_G P l R X φ ^ γ))
    (a₀ : 𝒜) (hc : ∀ X, Conn grid X → ∀ φ, ContinuousAt (fun a => F a X φ) a₀) :
    Tendsto (fun a => inf_N P h R (fun X φ => inf_A ρ α' X * inf_G P l R X φ ^ γ')
      fun X φ => F a X φ - F a₀ X φ) (𝓝 a₀) (𝓝 0) :=
  inf_T7 P hh hv R (inf_Reg_G hl hγ hγ') hρ hρ1 hα hF hinv hb a₀ hc

/-- **Proposition 3 (T7)** on `ℤ⁴` for the regulators `𝒢^(γ)`; blocks of side at least 2. -/
theorem inf_T7_cG {𝒜 : Type*} [TopologicalSpace 𝒜] (P : ℕ) {h v l 𝔥 κ : ℝ} (hh : 0 < h) (hv : 1 < v)
    (hl : 0 < l) (h𝔥 : 0 < 𝔥) (hκ : 0 < κ) {R : ℕ} (hR : 2 ≤ R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {α α' : ℝ} (hα : α' < α) {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : γ < γ')
    {F : 𝒜 → Finset (sY_Site 4) → (sY_Site 4 → ℝ) → A}
    (hF : ∀ a X, Conn grid X → inf_On (inf_nb R X 15) (F a X)) (hinv : ∀ a, inf_Inv R (F a))
    {M : ℝ} (hb : ∀ a X, Conn grid X → ∀ φ,
      inf_T P (v * h) R (F a X) φ ≤ ENNReal.ofReal (M * inf_A ρ α X * inf_cG κ 𝔥 P l R γ X φ))
    (a₀ : 𝒜) (hc : ∀ X, Conn grid X → ∀ φ, ContinuousAt (fun a => F a X φ) a₀) :
    Tendsto (fun a => inf_N P h R (fun X φ => inf_A ρ α' X * inf_cG κ 𝔥 P l R γ' X φ)
      fun X φ => F a X φ - F a₀ X φ) (𝓝 a₀) (𝓝 0) :=
  inf_T7 P hh hv R (inf_Reg_cG hl h𝔥 hκ hR hγ hγ') hρ hρ1 hα hF hinv hb a₀ hc

end Rg
