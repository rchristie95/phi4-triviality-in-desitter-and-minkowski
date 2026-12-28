import FixedCoupling.RgInf3

/-!
**Lemma 4 (completeness)** of `notes/t1_t7_localisation.md` on `ℤ⁴`: the space of all even activities
`K(X)`, `X` connected, smooth, depending on the field in `X^□`, with `‖K‖ = ‖K‖_ℓ + g^(9/4) ‖K‖_𝔥`
finite is a Banach space, and so is the subspace of those that are invariant under a given set of
lattice symmetries that preserve the blocks.

* `inf_Par`: the parameters `P`, `R`, `ℓ`, `𝔥`, `κ₀`, `ρ`, `g`. The side `R` of the blocks is any natural
  number, so `j = 0` (`R = 1`) is included.
* `inf_NN q K` is `‖K‖` with values in `[0,∞]`, with the norms, weights and regulators on `ℤ⁴` themselves.
* `inf_Space A q` is the space of the lemma: evenness, smoothness and the dependence on `X^□` are part of
  the definition. `inf_Space_norm`: its norm is `‖K‖`. `inf_Space_complete`: it is complete.
* `inf_closed`: relations `K(X)(φ) = K(X')(φ')` between values define closed sets.
* `inf_BSym R`: a bijection `σ` of the sites together with the automorphism `β` of the graph of blocks
  that it induces. `inf_SymSub q S`: the activities with `K(β X)(φ) = K(X)(φ ∘ σ)` for all `(σ,β) ∈ S`; closed
  (`inf_sym_closed`) and complete (`inf_sym_complete`).
* `inf_torus_complete`: the same closed conditions for the space `norm_lat_complete` on the torus.

Differences from the text: values in any real Banach space `A` (`ℂ` in the text), real scalars.
`σ` need not be an isometry; `RgInf7` shows that every isometry that maps blocks to blocks gives an `inf_BSym`.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation "ℝ≥0∞" => ENNReal

namespace Rg

/-- Connected polymers on `ℤ⁴`. -/
abbrev inf_Pol := {X : Finset (sY_Site 4) // Conn grid X}

/-- The parameters of the norm of activities. -/
structure inf_Par where
  P : ℕ
  R : ℕ
  l : ℝ
  hl : 0 < l
  𝔥 : ℝ
  h𝔥 : 0 < 𝔥
  κ : ℝ
  hκ : 0 < κ
  ρ : ℝ
  hρ : 0 < ρ
  g : ℝ
  hg : 0 < g

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (q : inf_Par)

/-- `sup_(X,φ) ‖K(X)‖_(h,T(φ)) / (A(X) Reg(X,φ))`. -/
noncomputable def inf_N1 (h : ℝ) (Reg : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → ℝ)
    (K : inf_Pol → (sY_Site 4 → ℝ) → A) : ℝ≥0∞ :=
  ⨆ X : inf_Pol, ⨆ φ, inf_T q.P h q.R (K X) φ / ENNReal.ofReal (wt grid q.ρ X.1 * Reg X.1 φ)

/-- `‖K‖ = ‖K‖_ℓ + g^(9/4) ‖K‖_𝔥`. -/
noncomputable def inf_NN (K : inf_Pol → (sY_Site 4 → ℝ) → A) : ℝ≥0∞ :=
  inf_N1 q q.l (inf_G q.P q.l q.R) K
    + ENNReal.ofReal (q.g ^ (9 / 4 : ℝ)) * inf_N1 q q.𝔥 (inf_cG q.κ q.𝔥 q.P q.l q.R 1) K

theorem inf_wt_pos (X : inf_Pol) : 0 < wt grid q.ρ X.1 := by
  rw [clos_wt grid q.ρ X.1 X.2]; exact pow_pos q.hρ _

/-- The region of the regulators of `X`. -/
abbrev inf_Y (X : inf_Pol) : Finset (sY_Site 4) := inf_nb q.R X.1 16

/-- The data of `norm_Dat`: the fields of `X` are those on `X^(□,1)`. -/
noncomputable def inf_dat : norm_Dat inf_Pol Bool fun X => (inf_Y q X → ℝ) where
  p i X := if i then inf_p q.P (inf_Y q X) q.h𝔥 (Nat.cast_nonneg q.R)
    else inf_p q.P (inf_Y q X) q.hl (Nat.cast_nonneg q.R)
  c i := if i then Real.toNNReal (q.g ^ (9 / 4 : ℝ)) else 1
  c_ne i := by
    cases i
    · simp
    · have : 0 < q.g ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos q.hg _
      simpa using this
  R i X ψ := wt grid q.ρ X.1 * if i then inf_cG q.κ q.𝔥 q.P q.l q.R 1 X.1 (sY_ext _ ψ)
    else inf_G q.P q.l q.R X.1 (sY_ext _ ψ)
  R_pos i X ψ := by
    refine mul_pos (inf_wt_pos q X) ?_
    cases i
    · simp only [Bool.false_eq_true, ite_false, inf_G]; exact Real.exp_pos _
    · simp only [ite_true, inf_cG_eq]; exact Real.exp_pos _
  p_def i X := by
    cases i
    · exact ⟨q.l, q.hl, inf_p_norm q.hl _⟩
    · exact ⟨q.𝔥, q.h𝔥, inf_p_norm q.h𝔥 _⟩
  R_bdd i X r := by
    have key : ∀ ψ ∈ Metric.closedBall (0 : inf_Y q X → ℝ) r, ∀ x ∈ inf_nb q.R X.1 16,
        |sY_ext (inf_Y q X) ψ x| ≤ r := fun ψ hψ x hx => by
      rw [mem_closedBall_zero_iff] at hψ
      have h3 := (norm_le_pi_norm ψ ⟨x, hx⟩).trans hψ
      have h4 : sY_ext (inf_Y q X) ψ x = ψ ⟨x, hx⟩ := by
        have : x ∈ inf_Y q X := hx
        simp only [sY_ext, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left this]
      rw [h4]; exact h3
    cases i
    · obtain ⟨C, hC⟩ := (inf_Reg_G (P := q.P) (R := q.R) q.hl one_pos one_lt_two).ball X.1 r
      refine ⟨wt grid q.ρ X.1 * C, fun ψ hψ => mul_le_mul_of_nonneg_left ?_ (inf_wt_pos q X).le⟩
      simpa using hC _ (key ψ hψ)
    · obtain ⟨C, hC⟩ := inf_cG_ball (P := q.P) (𝔥 := q.𝔥) (R := q.R) q.hl q.hκ one_pos X.1 r
      exact ⟨wt grid q.ρ X.1 * C, fun ψ hψ =>
        mul_le_mul_of_nonneg_left (hC _ (key ψ hψ)) (inf_wt_pos q X).le⟩

/-- An activity as a function of the fields on `X^(□,1)`. -/
noncomputable def inf_low (K : inf_Pol → (sY_Site 4 → ℝ) → A) : ∀ X, (inf_Y q X → ℝ) → A :=
  fun X ψ => K X (sY_ext _ ψ)

/-- Smooth activities that depend on the field in `X^□` only. -/
def inf_Good (K : inf_Pol → (sY_Site 4 → ℝ) → A) : Prop := ∀ X, inf_On (inf_nb q.R X.1 15) (K X)

variable {q}

lemma inf_Good.on {K : inf_Pol → (sY_Site 4 → ℝ) → A} (hK : inf_Good q K) (X : inf_Pol) :
    inf_On (inf_Y q X) (K X) := (hK X).mono (inf_nb_mono q.R X.1 (by norm_num))

lemma inf_N1_eq {K : inf_Pol → (sY_Site 4 → ℝ) → A} (hK : inf_Good q K) {h : ℝ} (hh : 0 < h)
    {Reg : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → ℝ}
    (hd : ∀ X φ ψ, (∀ x ∈ inf_nb q.R X 16, φ x = ψ x) → Reg X φ = Reg X ψ) :
    inf_N1 q h Reg K = ⨆ X : inf_Pol, ⨆ ψ : inf_Y q X → ℝ,
      norm_T (inf_p q.P (inf_Y q X) hh (Nat.cast_nonneg q.R)) (inf_low q K X) ψ
        / ENNReal.ofReal (wt grid q.ρ X.1 * Reg X.1 (sY_ext _ ψ)) := by
  refine iSup_congr fun X => le_antisymm (iSup_le fun φ => ?_) (iSup_le fun ψ => ?_)
  · refine le_iSup_of_le (sY_res (inf_Y q X) φ) (le_of_eq ?_)
    rw [inf_T_eq hh (Nat.cast_nonneg q.R) (hK.on X), hd X.1 _ φ (inf_ext_res φ)]; rfl
  · refine le_iSup_of_le (sY_ext (inf_Y q X) ψ) (le_of_eq ?_)
    rw [inf_T_eq hh (Nat.cast_nonneg q.R) (hK.on X), inf_res_ext]; rfl

/-- The norm on `ℤ⁴` is the norm of the abstract space. -/
theorem inf_NN_eq {K : inf_Pol → (sY_Site 4 → ℝ) → A} (hK : inf_Good q K) :
    inf_NN q K = norm_NN (inf_dat q) (inf_low q K) := by
  rw [norm_NN, Fintype.sum_bool, add_comm, inf_NN, inf_N1_eq hK q.hl fun X φ ψ => inf_G_dep X φ ψ,
    inf_N1_eq hK q.h𝔥 fun X φ ψ => inf_cG_dep 1 X φ ψ]
  congr 1
  simp only [inf_dat, Bool.false_eq_true, ite_false, ENNReal.coe_one, one_mul]
  rfl

lemma inf_Good.add {K K' : inf_Pol → (sY_Site 4 → ℝ) → A} (hK : inf_Good q K) (hK' : inf_Good q K') :
    inf_Good q (K + K') := fun X =>
  ⟨fun φ ψ h => by simp only [Pi.add_apply, (hK X).dep φ ψ h, (hK' X).dep φ ψ h],
    (hK X).smooth.add (hK' X).smooth⟩

lemma inf_Good.smul {K : inf_Pol → (sY_Site 4 → ℝ) → A} (hK : inf_Good q K) (r : ℝ) :
    inf_Good q (r • K) := fun X =>
  ⟨fun φ ψ h => by simp only [Pi.smul_apply, (hK X).dep φ ψ h], (hK X).smooth.const_smul r⟩

lemma inf_Good.zero : inf_Good q (0 : inf_Pol → (sY_Site 4 → ℝ) → A) := fun _ =>
  ⟨fun _ _ _ => rfl, contDiff_const⟩

variable (A q)

/-- The even activities of finite norm, as a set of functions. -/
def inf_Sub : Submodule ℝ (inf_Pol → (sY_Site 4 → ℝ) → A) where
  carrier := {K | inf_Good q K ∧ (∀ X φ, K X (-φ) = K X φ) ∧ inf_NN q K ≠ ⊤}
  add_mem' := fun {K K'} h h' => ⟨h.1.add h'.1, fun X φ => by simp [h.2.1 X φ, h'.2.1 X φ], by
    have h1 := h.2.2; have h2 := h'.2.2
    rw [inf_NN_eq h.1] at h1; rw [inf_NN_eq h'.1] at h2
    rw [inf_NN_eq (h.1.add h'.1)]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
      (norm_NN_add (inf_dat q) (fun X => (h.1.on X).smooth) fun X => (h'.1.on X).smooth)⟩
  zero_mem' := ⟨inf_Good.zero, fun _ _ => rfl, by
    rw [inf_NN_eq inf_Good.zero]
    have := norm_NN_zero (A := A) (inf_dat q)
    exact ne_of_eq_of_ne this ENNReal.zero_ne_top⟩
  smul_mem' := fun r K h => ⟨h.1.smul r, fun X φ => by simp [h.2.1 X φ], by
    have h1 := h.2.2
    rw [inf_NN_eq h.1] at h1
    rw [inf_NN_eq (h.1.smul r)]
    have := norm_NN_smul (inf_dat q) (fun X => (h.1.on X).smooth) r
    exact ne_of_eq_of_ne this (ENNReal.mul_ne_top (by simp) h1)⟩

/-- The space of Lemma 4: even activities on `ℤ⁴`, smooth, depending on the field in `X^□`, of finite
norm. (A type of its own, because its topology is not that of pointwise convergence.) -/
def inf_Space : Type _ := ↥(inf_Sub A q)

noncomputable instance : AddCommGroup (inf_Space A q) := inferInstanceAs (AddCommGroup ↥(inf_Sub A q))
noncomputable instance : Module ℝ (inf_Space A q) := inferInstanceAs (Module ℝ ↥(inf_Sub A q))

/-- The map to the abstract space. -/
noncomputable def inf_toN : inf_Space A q →ₗ[ℝ] norm_Space A (inf_dat q) where
  toFun K := ⟨inf_low q K.1, fun X => (K.2.1.on X).smooth, by
    rw [← inf_NN_eq K.2.1]; exact K.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inf_toN_inj : Function.Injective (inf_toN A q) := by
  intro K K' h
  refine Subtype.ext (funext fun X => funext fun φ => ?_)
  have h1 := congrFun (congrFun (congrArg Subtype.val h) X) (sY_res (inf_Y q X) φ)
  change K.1 X (sY_ext _ (sY_res _ φ)) = K'.1 X (sY_ext _ (sY_res _ φ)) at h1
  rwa [(K.2.1.on X).res, (K'.2.1.on X).res] at h1

noncomputable instance : NormedAddCommGroup (inf_Space A q) :=
  NormedAddCommGroup.induced _ _ (inf_toN A q) (inf_toN_inj A q)
noncomputable instance : NormedSpace ℝ (inf_Space A q) :=
  NormedSpace.induced ℝ _ _ (inf_toN A q)

variable {A q}

/-- The norm of the space is the norm of the text. -/
theorem inf_Space_norm (K : inf_Space A q) : ‖K‖ = (inf_NN q K.1).toReal := by
  change ‖inf_toN A q K‖ = _
  rw [norm_Space_norm, inf_NN_eq K.2.1]; rfl

theorem inf_toN_isometry : Isometry (inf_toN A q) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ => rfl

theorem inf_eval_continuous (X : inf_Pol) (φ : sY_Site 4 → ℝ) :
    Continuous fun K : inf_Space A q => K.1 X φ := by
  have h1 : (fun K : inf_Space A q => K.1 X φ)
      = (fun K' : norm_Space A (inf_dat q) => K'.1 X (sY_res (inf_Y q X) φ)) ∘ inf_toN A q :=
    funext fun K => ((K.2.1.on X).res φ).symm
  rw [h1]
  exact (norm_eval_continuous _ _ _).comp inf_toN_isometry.continuous

/-- Relations between values are closed conditions. -/
theorem inf_closed {κ : Type*} (X X' : κ → inf_Pol) (φ φ' : κ → sY_Site 4 → ℝ) :
    IsClosed {K : inf_Space A q | ∀ k, K.1 (X k) (φ k) = K.1 (X' k) (φ' k)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_eq (inf_eval_continuous _ _) (inf_eval_continuous _ _)

/-- The image in the abstract space: evenness and dependence on `X^□` are closed conditions. -/
theorem inf_range : Set.range (inf_toN A q)
    = {K | ∀ k : {k : Σ X : inf_Pol, (inf_Y q X → ℝ) × (inf_Y q X → ℝ) //
          ∀ x (hx : x ∈ inf_Y q k.1), x ∈ inf_nb q.R k.1.1 15 → k.2.1 ⟨x, hx⟩ = k.2.2 ⟨x, hx⟩},
          K.1 k.1.1 k.1.2.1 = K.1 k.1.1 k.1.2.2}
      ∩ {K | ∀ k : Σ X : inf_Pol, (inf_Y q X → ℝ), K.1 k.1 (-k.2) = K.1 k.1 k.2} := by
  ext K'
  constructor
  · rintro ⟨K, rfl⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · refine (K.2.1 k.1.1).dep _ _ fun x hx => ?_
      have hx' : x ∈ inf_Y q k.1.1 := inf_nb_mono q.R k.1.1.1 (by norm_num) hx
      simp only [sY_ext, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hx']
      exact k.2 x hx' hx
    · change K.1 k.1 (sY_ext _ (-k.2)) = K.1 k.1 (sY_ext _ k.2)
      rw [map_neg]; exact K.2.2.1 _ _
  · rintro ⟨h1, h2⟩
    have hsub : ∀ X : inf_Pol, inf_nb q.R X.1 15 ⊆ inf_Y q X := fun X =>
      inf_nb_mono q.R X.1 (by norm_num)
    let K : inf_Pol → (sY_Site 4 → ℝ) → A := fun X φ => K'.1 X (sY_res _ φ)
    have hlow : inf_low q K = K'.1 := by
      funext X ψ
      change K'.1 X (sY_res _ (sY_ext _ ψ)) = _
      rw [inf_res_ext]
    have hg : inf_Good q K := by
      intro X
      refine ⟨fun φ ψ h => h1 ⟨⟨X, sY_res _ φ, sY_res _ ψ⟩, fun x _ hx => h x hx⟩, ?_⟩
      refine (K'.2.1 X).comp ?_
      let T : (inf_nb q.R X.1 15 → ℝ) →ₗ[ℝ] (inf_Y q X → ℝ) :=
        { toFun := fun ψ => sY_res _ (sY_ext _ ψ)
          map_add' := fun a b => by rw [map_add]; rfl
          map_smul' := fun r a => by rw [map_smul]; rfl }
      exact (LinearMap.toContinuousLinearMap T).contDiff
    have hN : inf_NN q K ≠ ⊤ := by rw [inf_NN_eq hg, hlow]; exact K'.2.2
    exact ⟨⟨K, hg, fun X φ => h2 ⟨X, sY_res _ φ⟩, hN⟩, Subtype.ext hlow⟩

/-- **Lemma 4** on `ℤ⁴`: the space of the even activities is complete. -/
theorem inf_Space_complete [CompleteSpace A] : CompleteSpace (inf_Space A q) := by
  have : CompleteSpace (norm_Space A (inf_dat q)) := norm_complete _
  refine inf_toN_isometry.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  rw [inf_range]
  exact (norm_closed (inf_dat q) _ _ _ _).inter (norm_closed (inf_dat q) _ _ _ _)

/-! ### Lattice symmetries -/

/-- A bijection of the sites that maps blocks to blocks, with the automorphism of the graph of blocks. -/
structure inf_BSym (R : ℕ) where
  σ : sY_Site 4 ≃ sY_Site 4
  β : grid ≃g grid
  comp : ∀ x, up R (σ x) = β (up R x)

/-- The action on polymers. -/
def inf_BSym.pol {R : ℕ} (s : inf_BSym R) (X : inf_Pol) : inf_Pol :=
  ⟨X.1.map s.β.toEquiv.toEmbedding, inf_conn_iso s.β X.2⟩

variable (A q) in
/-- The activities that are invariant under the symmetries in `S`. -/
def inf_SymSub (S : Set (inf_BSym q.R)) : Submodule ℝ (inf_Space A q) where
  carrier := {K | ∀ s ∈ S, ∀ X φ, K.1 (s.pol X) φ = K.1 X (φ ∘ s.σ)}
  add_mem' := fun h h' s hs X φ => congrArg₂ (· + ·) (h s hs X φ) (h' s hs X φ)
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := fun r _ h s hs X φ => congrArg (r • ·) (h s hs X φ)

theorem inf_sym_closed (S : Set (inf_BSym q.R)) :
    IsClosed (inf_SymSub A q S : Set (inf_Space A q)) := by
  have := inf_closed (A := A) (q := q) (κ := S × inf_Pol × (sY_Site 4 → ℝ)) (fun k => k.1.1.pol k.2.1)
    (fun k => k.2.1) (fun k => k.2.2) (fun k => k.2.2 ∘ k.1.1.σ)
  convert this using 1
  ext K
  exact ⟨fun h k => h k.1.1 k.1.2 k.2.1 k.2.2, fun h s hs X φ => h ⟨⟨s, hs⟩, X, φ⟩⟩

/-- **Lemma 4** on `ℤ⁴`, with symmetries. -/
theorem inf_sym_complete [CompleteSpace A] (S : Set (inf_BSym q.R)) :
    CompleteSpace (inf_SymSub A q S) := by
  have : CompleteSpace (inf_Space A q) := inf_Space_complete
  exact (inf_sym_closed S).completeSpace_coe

/-! ### The torus -/

section torus
variable {d M : ℕ} [NeZero M] {β ι : Type*}

/-- On the torus: the even activities that depend on the field in `Ysq X` only (`X^□` in the text) and are
invariant under a set `S` of symmetries; a symmetry is a bijection of the sites with its action on
polymers. -/
def inf_torSub (D : norm_Dat ι Bool fun _ => norm_Site d M → ℝ) (Ysq : ι → Set (norm_Site d M))
    (S : Set ((norm_Site d M ≃ norm_Site d M) × (ι → ι))) : Submodule ℝ (norm_Space A D) where
  carrier := {K | (∀ X, norm_Dep (K.1 X) (Ysq X)) ∧ (∀ X φ, K.1 X (-φ) = K.1 X φ) ∧
    ∀ s ∈ S, ∀ X φ, K.1 (s.2 X) φ = K.1 X (φ ∘ s.1)}
  add_mem' := fun h h' => ⟨fun X φ ψ he => congrArg₂ (· + ·) (h.1 X φ ψ he) (h'.1 X φ ψ he),
    fun X φ => congrArg₂ (· + ·) (h.2.1 X φ) (h'.2.1 X φ),
    fun s hs X φ => congrArg₂ (· + ·) (h.2.2 s hs X φ) (h'.2.2 s hs X φ)⟩
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' := fun r _ h => ⟨fun X φ ψ he => congrArg (r • ·) (h.1 X φ ψ he),
    fun X φ => congrArg (r • ·) (h.2.1 X φ), fun s hs X φ => congrArg (r • ·) (h.2.2 s hs X φ)⟩

/-- **Lemma 4** on the torus, for the space of the text: even activities that depend on the field in
`X^□`, invariant under any set of lattice symmetries. -/
theorem inf_torus_complete [CompleteSpace A] (bX : ι → Finset β) (bl : β → Finset (norm_Site d M))
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ) {l 𝔥 : ℝ≥0} (hl : l ≠ 0)
    (h𝔥 : 𝔥 ≠ 0) (R : ℝ≥0) (P : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ι → ℝ} (ha : ∀ X, 0 < a X) {g : ℝ≥0}
    (hg : g ≠ 0) (Ysq : ι → Set (norm_Site d M))
    (S : Set ((norm_Site d M ≃ norm_Site d M) × (ι → ι))) :
    CompleteSpace (inf_torSub (A := A) (norm_latDat bX bl nb c hl h𝔥 R P hκ ha hg) Ysq S) := by
  set D := norm_latDat bX bl nb c hl h𝔥 R P hκ ha hg
  have h0 : CompleteSpace (norm_Space A D) := norm_complete _
  have h1 := norm_closed (A := A) D (κ := {k : ι × (norm_Site d M → ℝ) × (norm_Site d M → ℝ) //
    ∀ x ∈ Ysq k.1, k.2.1 x = k.2.2 x}) (fun k => k.1.1) (fun k => k.1.1) (fun k => k.1.2.1)
    (fun k => k.1.2.2)
  have h2 := norm_closed (A := A) D (κ := ι × (norm_Site d M → ℝ)) (fun k => k.1) (fun k => k.1)
    (fun k => -k.2) (fun k => k.2)
  have h3 := norm_closed (A := A) D (κ := S × ι × (norm_Site d M → ℝ)) (fun k => k.1.1.2 k.2.1)
    (fun k => k.2.1) (fun k => k.2.2) (fun k => k.2.2 ∘ k.1.1.1)
  have h4 : IsClosed (inf_torSub (A := A) D Ysq S : Set (norm_Space A D)) := by
    convert h1.inter (h2.inter h3) using 1
    ext K
    exact ⟨fun h => ⟨fun k => h.1 _ _ _ k.2, fun k => h.2.1 _ _, fun k => h.2.2 _ k.1.2 _ _⟩,
      fun h => ⟨fun X φ ψ he => h.1 ⟨⟨X, φ, ψ⟩, he⟩, fun X φ => h.2.1 ⟨X, φ⟩,
        fun s hs X φ => h.2.2 ⟨⟨s, hs⟩, X, φ⟩⟩⟩
  exact h4.completeSpace_coe

end torus

end Rg
