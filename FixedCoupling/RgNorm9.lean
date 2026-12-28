import FixedCoupling.RgNorm8

/-!
Lemma 4 of `notes/t1_t7_localisation.md`: the space of activities is complete.

* `norm_Dat` collects the data: polymers `X : ι` with their finite-dimensional spaces of fields `E X`,
  and finitely many (index `J`, in the note two: `ℓ` and `𝔥`) norms of test functions `p i X`, weights
  `R i X φ` (in the note `A(X) G(X,φ)` and `A(X) 𝒢(X,φ)`) and factors `c i` (in the note `1` and
  `g^(9/4)`).
* `norm_NN D K = ∑ᵢ cᵢ sup_(X,φ) ‖K(X)‖_(T(φ)) / R i X φ`, with values in `[0, ∞]`.
* `norm_Space D` is the space of the smooth `K` with `norm_NN D K < ∞`. It is a normed space with this
  norm, and `norm_complete` says that it is complete.
* `norm_closed`: every subspace that is defined by equations between values,
  `K X φ = K X' φ'` for given pairs, is closed. Evenness, dependence on the field in `X^□` only, and
  invariance under lattice symmetries are of this form.
* `norm_latDat` is the case of the note on the torus.

Differences: the values are in any real Banach space `A`, the scalars are real. On `ℤ⁴`, `E X` has to be
the space of the functions on a finite neighbourhood of `X`. Evenness and the dependence on `X^□` are not
part of the definition of the space but closed conditions, by `norm_closed`.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation:10000 n "!" => Nat.factorial n
local notation "ℝ≥0∞" => ENNReal

namespace Rg

section limit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- If all derivatives converge uniformly on bounded sets, the limit is smooth and its derivatives are
the limits. -/
theorem norm_lim_smooth {f : ℕ → E → A} (hf : ∀ k, ContDiff ℝ ∞ (f k)) {K : E → A}
    (G : ∀ n : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) A)
    (hK : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (K z)))
    (hG : ∀ (n : ℕ) (ρ : ℝ), TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (f k)) (G n) atTop
      (Metric.ball 0 ρ)) : (∀ n, iteratedFDeriv ℝ n K = G n) ∧ ContDiff ℝ ∞ K := by
  have hpt : ∀ n z, Tendsto (fun k => iteratedFDeriv ℝ n (f k) z) atTop (𝓝 (G n z)) := fun n z =>
    (hG n (‖z‖ + 1)).tendsto_at (by simp)
  have hfd : ∀ (n : ℕ) (z : E), HasFDerivAt (G n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) A (G (n + 1) z)) z := by
    intro n z
    refine hasFDerivAt_of_tendstoUniformlyOn (𝕜 := ℝ) (l := atTop)
      (s := Metric.ball (0 : E) (‖z‖ + 1)) (f := fun k => iteratedFDeriv ℝ n (f k))
      (f' := fun k => fderiv ℝ (iteratedFDeriv ℝ n (f k)))
      (g' := fun z => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) A
        (G (n + 1) z)) (x := z) Metric.isOpen_ball ?_
      (fun k x _ => ((hf k).differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top n) x).hasFDerivAt) (fun x _ => hpt n x) (by simp)
    have h1 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
      A).isometry.uniformContinuous.comp_tendstoUniformlyOn (hG (n + 1) (‖z‖ + 1))
    refine h1.congr (Eventually.of_forall fun k x _ => ?_)
    simp only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have h1 : ∀ n, iteratedFDeriv ℝ n K = G n := by
    intro n
    induction n with
    | zero =>
      funext z
      ext m
      have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) A
        m).continuous.continuousAt.tendsto.comp (hpt 0 z)
      exact tendsto_nhds_unique (hK z) h2
    | succ n ih =>
      funext z
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hfd n z).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  refine ⟨h1, contDiff_of_differentiable_iteratedFDeriv fun n _ => ?_⟩
  rw [h1 n]
  exact fun z => (hfd n z).differentiableAt

end limit

variable {ι J : Type*} {E : ι → Type*} [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]

/-- The data of the norm of activities. -/
structure norm_Dat (ι J : Type*) (E : ι → Type*) [∀ X, NormedAddCommGroup (E X)]
    [∀ X, NormedSpace ℝ (E X)] where
  p : J → ∀ X, Seminorm ℝ (E X)
  c : J → ℝ≥0
  c_ne : ∀ i, c i ≠ 0
  R : J → ∀ X, E X → ℝ
  R_pos : ∀ i X φ, 0 < R i X φ
  p_def : ∀ i X, ∃ C > 0, ∀ x, ‖x‖ ≤ C * p i X x
  R_bdd : ∀ i X (ρ : ℝ), ∃ C, ∀ φ ∈ Metric.closedBall 0 ρ, R i X φ ≤ C

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (D : norm_Dat ι J E)

/-- One of the norms. -/
noncomputable def norm_N (i : J) (K : ∀ X, E X → A) : ℝ≥0∞ :=
  ⨆ X, ⨆ φ, norm_T (D.p i X) (K X) φ / ENNReal.ofReal (D.R i X φ)

/-- The norm of activities, in `[0, ∞]`. -/
noncomputable def norm_NN [Fintype J] (K : ∀ X, E X → A) : ℝ≥0∞ := ∑ i, D.c i * norm_N D i K

theorem norm_N_le_iff (i : J) (K : ∀ X, E X → A) (e : ℝ≥0∞) :
    norm_N D i K ≤ e ↔ ∀ X φ, norm_T (D.p i X) (K X) φ ≤ e * ENNReal.ofReal (D.R i X φ) := by
  simp only [norm_N, iSup_le_iff]
  refine forall_congr' fun X => forall_congr' fun φ => ?_
  exact ENNReal.div_le_iff (by simpa using D.R_pos i X φ) ENNReal.ofReal_ne_top

theorem norm_T_le_N (i : J) (K : ∀ X, E X → A) (X : ι) (φ : E X) :
    norm_T (D.p i X) (K X) φ ≤ norm_N D i K * ENNReal.ofReal (D.R i X φ) :=
  (norm_N_le_iff D i K _).1 le_rfl X φ

theorem norm_N_le_NN [Fintype J] (i : J) (K : ∀ X, E X → A) :
    D.c i * norm_N D i K ≤ norm_NN D K :=
  Finset.single_le_sum (f := fun i => (D.c i : ℝ≥0∞) * norm_N D i K) (fun _ _ => zero_le)
    (Finset.mem_univ i)

theorem norm_N_add (i : J) {K₁ K₂ : ∀ X, E X → A} (h₁ : ∀ X, ContDiff ℝ ∞ (K₁ X))
    (h₂ : ∀ X, ContDiff ℝ ∞ (K₂ X)) : norm_N D i (K₁ + K₂) ≤ norm_N D i K₁ + norm_N D i K₂ := by
  refine (norm_N_le_iff D i _ _).2 fun X φ => ?_
  rw [add_mul]
  exact (norm_T_add_le _ (h₁ X) (h₂ X) φ).trans
    (add_le_add (norm_T_le_N D i K₁ X φ) (norm_T_le_N D i K₂ X φ))

theorem norm_T_const_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : Seminorm ℝ V)
    {F : V → A} (hF : ContDiff ℝ ∞ F) (r : ℝ) (φ : V) :
    norm_T p (r • F) φ = ‖r‖ₑ * norm_T p F φ := by
  rw [norm_T, norm_T, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h1 : iteratedFDeriv ℝ n (r • F) φ = r • iteratedFDeriv ℝ n F φ :=
    iteratedFDeriv_const_smul_apply ((hF.of_le (by exact_mod_cast le_top)).contDiffAt)
  have h2 : norm_D p (r • F) n φ = ‖r‖ₑ * norm_D p F n φ := by
    simp only [norm_D, h1, ENNReal.mul_iSup]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    rw [smul_apply, eNorm_smul]
  rw [norm_A, norm_A, h2]; ring

theorem norm_NN_smul [Fintype J] {K : ∀ X, E X → A} (hK : ∀ X, ContDiff ℝ ∞ (K X)) (r : ℝ) :
    norm_NN D (r • K) = ‖r‖ₑ * norm_NN D K := by
  rw [norm_NN, norm_NN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : norm_N D i (r • K) = ‖r‖ₑ * norm_N D i K := by
    simp only [norm_N, ENNReal.mul_iSup]
    refine iSup_congr fun X => iSup_congr fun φ => ?_
    rw [Pi.smul_apply, norm_T_const_smul _ (hK X), mul_div_assoc]
  rw [this]; ring

theorem norm_NN_add [Fintype J] {K₁ K₂ : ∀ X, E X → A} (h₁ : ∀ X, ContDiff ℝ ∞ (K₁ X))
    (h₂ : ∀ X, ContDiff ℝ ∞ (K₂ X)) : norm_NN D (K₁ + K₂) ≤ norm_NN D K₁ + norm_NN D K₂ := by
  rw [norm_NN, norm_NN, norm_NN, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  gcongr
  exact norm_N_add D i h₁ h₂

theorem norm_NN_zero [Fintype J] : norm_NN D (0 : ∀ X, E X → A) = 0 := by
  have := norm_NN_smul D (K := (0 : ∀ X, E X → A)) (fun X => contDiff_const) 0
  simpa using this

/-- The space of the smooth activities of finite norm, as a set of functions. -/
def norm_Sub [Fintype J] : Submodule ℝ (∀ X, E X → A) where
  carrier := {K | (∀ X, ContDiff ℝ ∞ (K X)) ∧ norm_NN D K ≠ ⊤}
  add_mem' := fun {K₁ K₂} h₁ h₂ => ⟨fun X => (h₁.1 X).add (h₂.1 X),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₁.2, h₂.2⟩) (norm_NN_add D h₁.1 h₂.1)⟩
  zero_mem' := ⟨fun X => contDiff_const, by rw [norm_NN_zero]; simp⟩
  smul_mem' := fun r K h => ⟨fun X => (h.1 X).const_smul r, by
    rw [norm_NN_smul D h.1]; exact ENNReal.mul_ne_top (by simp) h.2⟩

variable (A) in
/-- The space of the smooth activities of finite norm. (A type of its own, because its topology is not
that of pointwise convergence.) -/
def norm_Space [Fintype J] : Type _ := ↥(norm_Sub (A := A) D)

noncomputable instance [Fintype J] : AddCommGroup (norm_Space A D) :=
  inferInstanceAs (AddCommGroup ↥(norm_Sub (A := A) D))
noncomputable instance [Fintype J] : Module ℝ (norm_Space A D) :=
  inferInstanceAs (Module ℝ ↥(norm_Sub (A := A) D))
noncomputable instance [Fintype J] : Norm (norm_Space A D) := ⟨fun K => (norm_NN D K.1).toReal⟩

theorem norm_Space_norm [Fintype J] (K : norm_Space A D) : ‖K‖ = (norm_NN D K.1).toReal := rfl

/-- Values are controlled by the norm. -/
theorem norm_eval_le [Fintype J] (i : J) (K : norm_Space A D) (X : ι) (φ : E X) :
    ‖K.1 X φ‖ ≤ (D.c i : ℝ)⁻¹ * D.R i X φ * ‖K‖ := by
  have hc : (0 : ℝ) < D.c i := by have := D.c_ne i; positivity
  have h1 := norm_N_le_NN D i K.1
  have h2 : norm_N D i K.1 ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by exact_mod_cast D.c_ne i)] at h1
    exact K.2.2 (top_le_iff.1 h1)
  have h3 := ENNReal.toReal_mono K.2.2 h1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top)
    ((norm_enorm_le_T (D.p i X) (K.1 X) φ).trans (norm_T_le_N D i K.1 X φ))
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.R_pos i X φ).le] at h4
  have h5 : (norm_N D i K.1).toReal ≤ (D.c i : ℝ)⁻¹ * ‖K‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h3
  calc _ ≤ _ := h4
    _ ≤ (D.c i : ℝ)⁻¹ * ‖K‖ * D.R i X φ := by have := (D.R_pos i X φ).le; gcongr
    _ = _ := by ring

theorem norm_Space_core [Fintype J] [Nonempty J] : NormedSpace.Core ℝ (norm_Space A D) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul r K := by
    rw [norm_Space_norm, norm_Space_norm, ← toReal_eNorm r, ← ENNReal.toReal_mul,
      ← norm_NN_smul D K.2.1]
    rfl
  norm_triangle K₁ K₂ := by
    rw [norm_Space_norm, norm_Space_norm, norm_Space_norm, ← ENNReal.toReal_add K₁.2.2 K₂.2.2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨K₁.2.2, K₂.2.2⟩)
      (norm_NN_add D K₁.2.1 K₂.2.1)
  norm_eq_zero_iff K := by
    constructor
    · intro h
      refine Subtype.ext (funext fun X => funext fun φ => ?_)
      have := norm_eval_le D (Classical.arbitrary J) K X φ
      rw [h, mul_zero] at this
      exact norm_le_zero_iff.1 this
    · rintro rfl
      rw [norm_Space_norm]
      change (norm_NN D (0 : ∀ X, E X → A)).toReal = 0
      rw [norm_NN_zero]; rfl

noncomputable instance [Fintype J] [Nonempty J] : NormedAddCommGroup (norm_Space A D) :=
  NormedAddCommGroup.ofCore (norm_Space_core D)
noncomputable instance [Fintype J] [Nonempty J] : NormedSpace ℝ (norm_Space A D) :=
  NormedSpace.ofCore (norm_Space_core D)

/-- Convergence in the norm implies pointwise convergence, so subspaces defined by equations between
values are closed. -/
theorem norm_eval_continuous [Fintype J] [Nonempty J] (X : ι) (φ : E X) :
    Continuous fun K : norm_Space A D => K.1 X φ := by
  let i := Classical.arbitrary J
  let T : norm_Space A D →ₗ[ℝ] A :=
    { toFun := fun K => K.1 X φ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (T.mkContinuous _ (norm_eval_le D i · X φ)).continuous

theorem norm_closed [Fintype J] [Nonempty J] {κ : Type*} (X X' : κ → ι) (φ : ∀ k, E (X k))
    (φ' : ∀ k, E (X' k)) :
    IsClosed {K : norm_Space A D | ∀ k, K.1 (X k) (φ k) = K.1 (X' k) (φ' k)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k =>
    isClosed_eq (norm_eval_continuous D _ _) (norm_eval_continuous D _ _)

/-- **Lemma 4** (completeness). -/
theorem norm_complete [Fintype J] [Nonempty J] [∀ X, FiniteDimensional ℝ (E X)] [CompleteSpace A] :
    CompleteSpace (norm_Space A D) := by
  refine Metric.complete_of_cauchySeq_tendsto fun K hK => ?_
  have hsm : ∀ k X, ContDiff ℝ ∞ ((K k).1 X) := fun k X => (K k).2.1 X
  -- differences
  have hdif : ∀ i k m, norm_N D i ((K k).1 - (K m).1)
      ≤ ENNReal.ofReal ((D.c i : ℝ)⁻¹ * ‖K k - K m‖) := by
    intro i k m
    have hc : (0 : ℝ) < D.c i := by have := D.c_ne i; positivity
    have h1 : D.c i * norm_N D i ((K k).1 - (K m).1) ≤ ENNReal.ofReal ‖K k - K m‖ := by
      rw [norm_Space_norm, ENNReal.ofReal_toReal (K k - K m).2.2]
      exact norm_N_le_NN D i ((K k) - (K m)).1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast D.c_ne i))
      (Or.inl ENNReal.coe_ne_top)).2 (by rwa [mul_comm])
  have hdT : ∀ i k m X φ, norm_T (D.p i X) (fun y => (K k).1 X y - (K m).1 X y) φ
      ≤ ENNReal.ofReal ((D.c i : ℝ)⁻¹ * ‖K k - K m‖ * D.R i X φ) := by
    intro i k m X φ
    refine (norm_T_le_N D i ((K k).1 - (K m).1) X φ).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (hdif i k m) _
  -- uniform Cauchy property of the derivatives
  let i₀ := Classical.arbitrary J
  have hop : ∀ X (n : ℕ) (ρ : ℝ), ∃ B, 0 ≤ B ∧ ∀ k m, ∀ φ ∈ Metric.ball (0 : E X) ρ,
      ‖iteratedFDeriv ℝ n ((K k).1 X) φ - iteratedFDeriv ℝ n ((K m).1 X) φ‖
        ≤ B * ‖K k - K m‖ := by
    intro X n ρ
    obtain ⟨C, hC, hpC⟩ := norm_fin_bound (D.p i₀ X)
    obtain ⟨Q, hQ⟩ := D.R_bdd i₀ X ρ
    refine ⟨C ^ n * (n ! * ((D.c i₀ : ℝ)⁻¹ * max Q 0)), by positivity, fun k m φ hφ => ?_⟩
    have h1 := hdT i₀ k m X φ
    have h2 := norm_op_le_T (D.p i₀ X) hC.le hpC _ n φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    have hle : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have h3 : iteratedFDeriv ℝ n (fun y => (K k).1 X y - (K m).1 X y) φ
        = iteratedFDeriv ℝ n ((K k).1 X) φ - iteratedFDeriv ℝ n ((K m).1 X) φ :=
      iteratedFDeriv_sub_apply ((hsm k X).of_le hle).contDiffAt ((hsm m X).of_le hle).contDiffAt
    rw [h3] at h2
    refine h2.trans ?_
    have h4 : (norm_T (D.p i₀ X) (fun y => (K k).1 X y - (K m).1 X y) φ).toReal
        ≤ (D.c i₀ : ℝ)⁻¹ * ‖K k - K m‖ * max Q 0 := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
      gcongr
      exact (hQ φ (Metric.ball_subset_closedBall hφ)).trans (le_max_left _ _)
    calc _ ≤ C ^ n * (n ! * ((D.c i₀ : ℝ)⁻¹ * ‖K k - K m‖ * max Q 0)) := by gcongr
      _ = _ := by ring
  have hUC : ∀ X (n : ℕ) (ρ : ℝ), UniformCauchySeqOn (fun k => iteratedFDeriv ℝ n ((K k).1 X)) atTop
      (Metric.ball 0 ρ) := by
    intro X n ρ
    obtain ⟨B, hB, hBk⟩ := hop X n ρ
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hK (ε / (B + 1)) (by positivity)
    refine ⟨N, fun k hk m hm φ hφ => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN k hk m hm
    rw [dist_eq_norm] at h1
    calc _ ≤ B * ‖K k - K m‖ := hBk k m φ hφ
      _ ≤ (B + 1) * ‖K k - K m‖ := by gcongr; linarith
      _ < (B + 1) * (ε / (B + 1)) := by gcongr
      _ = ε := by field_simp
  have hlim : ∀ X (n : ℕ) (φ : E X), ∃ G, Tendsto (fun k => iteratedFDeriv ℝ n ((K k).1 X) φ) atTop
      (𝓝 G) := fun X n φ =>
    cauchySeq_tendsto_of_complete ((hUC X n (‖φ‖ + 1)).cauchySeq (by simp))
  choose G hG using hlim
  have hKev : ∀ X (φ : E X), Tendsto (fun k => (K k).1 X φ) atTop (𝓝 (G X 0 φ 0)) := by
    intro X φ
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E X) A
      0).continuous.continuousAt.tendsto.comp (hG X 0 φ)).congr fun k => by simp
  set K' : ∀ X, E X → A := fun X φ => G X 0 φ 0 with hK'
  have hsmooth := fun X => norm_lim_smooth (fun k => hsm k X) (K := K' X) (G X) (hKev X)
    fun n ρ => (hUC X n ρ).tendstoUniformlyOn_of_tendsto fun φ _ => hG X n φ
  have hK's : ∀ X, ContDiff ℝ ∞ (K' X) := fun X => (hsmooth X).2
  -- the norm of the difference to the limit
  have hlsc : ∀ (e : ℝ) (N : ℕ), (∀ k ≥ N, ∀ m ≥ N, ‖K k - K m‖ ≤ e) → ∀ i, ∀ k ≥ N,
      norm_N D i ((K k).1 - K') ≤ ENNReal.ofReal ((D.c i : ℝ)⁻¹ * e) := by
    intro e N he i k hk
    refine (norm_N_le_iff D i _ _).2 fun X φ => ?_
    refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    obtain ⟨C, hC, hpC⟩ := D.p_def i X
    have h1 : ∀ m ≥ N, ∑ n ∈ range M, norm_A (D.p i X) (((K k).1 - K') X) n φ
        ≤ ENNReal.ofReal ((D.c i : ℝ)⁻¹ * e) * ENNReal.ofReal (D.R i X φ)
          + ∑ n ∈ range M, ENNReal.ofReal (C ^ n * ‖iteratedFDeriv ℝ n ((K m).1 X) φ - G X n φ‖) := by
      intro m hm
      have h2 : ∀ n, norm_A (D.p i X) (((K k).1 - K') X) n φ
          ≤ norm_A (D.p i X) (fun y => (K k).1 X y - (K m).1 X y) n φ
            + ENNReal.ofReal (C ^ n * ‖iteratedFDeriv ℝ n ((K m).1 X) φ - G X n φ‖) := by
        intro n
        have hle : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
        have h3 := norm_A_add_le (D.p i X) (n := n)
          (((hsm k X).sub (hsm m X)).of_le hle) (((hsm m X).sub (hK's X)).of_le hle) φ
        have h4 : (fun y => ((K k).1 X y - (K m).1 X y) + ((K m).1 X y - K' X y))
            = ((K k).1 - K') X := by
          funext y; simp
        rw [h4] at h3
        refine h3.trans (add_le_add_right ((norm_A_le_op _ hC hpC _ n φ).trans (le_of_eq ?_)) _)
        have h5 : iteratedFDeriv ℝ n (fun y => (K m).1 X y - K' X y) φ
            = iteratedFDeriv ℝ n ((K m).1 X) φ - iteratedFDeriv ℝ n (K' X) φ :=
          iteratedFDeriv_sub_apply ((hsm m X).of_le hle).contDiffAt ((hK's X).of_le hle).contDiffAt
        rw [h5, (hsmooth X).1 n]
      refine (Finset.sum_le_sum fun n _ => h2 n).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add_left ((sum_le_tsum (range M)).trans ((hdT i k m X φ).trans ?_)) _
      rw [← ENNReal.ofReal_mul' (D.R_pos i X φ).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (D.R_pos i X φ).le
      gcongr
      exact he k hk m hm
    have h6 : Tendsto (fun m => ENNReal.ofReal ((D.c i : ℝ)⁻¹ * e) * ENNReal.ofReal (D.R i X φ)
        + ∑ n ∈ range M, ENNReal.ofReal (C ^ n * ‖iteratedFDeriv ℝ n ((K m).1 X) φ - G X n φ‖)) atTop
        (𝓝 (ENNReal.ofReal ((D.c i : ℝ)⁻¹ * e) * ENNReal.ofReal (D.R i X φ)
          + ∑ n ∈ range M, 0)) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun n _ => ?_)
      have h7 := ((hG X n φ).sub_const (G X n φ)).norm.const_mul (C ^ n)
      rw [sub_self, norm_zero, mul_zero] at h7
      simpa using ENNReal.tendsto_ofReal h7
    rw [Finset.sum_const_zero, add_zero] at h6
    exact ge_of_tendsto h6 (Filter.eventually_of_mem (Filter.Ici_mem_atTop N) h1)
  have hlscNN : ∀ (e : ℝ), 0 ≤ e → ∀ N : ℕ, (∀ k ≥ N, ∀ m ≥ N, ‖K k - K m‖ ≤ e) → ∀ k ≥ N,
      norm_NN D ((K k).1 - K') ≤ ENNReal.ofReal (Fintype.card J * e) := by
    intro e he0 N he k hk
    calc norm_NN D ((K k).1 - K') ≤ ∑ _i : J, ENNReal.ofReal e := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hc : (0 : ℝ) < D.c i := by have := D.c_ne i; positivity
          refine (mul_le_mul_right (hlsc e N he i k hk) _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc.le]
          congr 1; field_simp
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hmem : (∀ X, ContDiff ℝ ∞ (K' X)) ∧ norm_NN D K' ≠ ⊤ := by
    refine ⟨hK's, ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hK 1 one_pos
    have h1 := hlscNN 1 zero_le_one N (fun k hk m hm => by
      have := hN k hk m hm; rw [dist_eq_norm] at this; exact this.le) N le_rfl
    have h2 : K' = (K N).1 + (-1 : ℝ) • ((K N).1 - K') := by simp
    have h3 : ∀ X, ContDiff ℝ ∞ (((K N).1 - K') X) := fun X => (hsm N X).sub (hK's X)
    rw [h2]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(K N).2.2, ?_⟩)
      (norm_NN_add D (K N).2.1 fun X => (h3 X).const_smul (-1 : ℝ))
    rw [norm_NN_smul D h3]
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  let K₀ : norm_Space A D := (⟨K', hmem⟩ : ↥(norm_Sub (A := A) D))
  refine ⟨K₀, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  set e := ε / 2 / (Fintype.card J + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hK e he0
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 := hlscNN e he0.le N (fun k hk m hm => by
    have := hN k hk m hm; rw [dist_eq_norm] at this; exact this.le) k hk
  have h2 : ‖K k - K₀‖ ≤ Fintype.card J * e :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  refine h2.trans_lt ?_
  have h3 : (Fintype.card J : ℝ) * e ≤ (Fintype.card J + 1) * e := by gcongr; linarith
  have h4 : (Fintype.card J + 1 : ℝ) * e = ε / 2 := by rw [he]; field_simp
  linarith

/-! ### The space of the note on the torus -/

section lattice
variable {d M : ℕ} [NeZero M] {β : Type*} {ι : Type*}

/-- The data of the note: `‖K‖ = ‖K‖_ℓ + g^(9/4) ‖K‖_𝔥`, `G` in the first and `𝒢 = 𝒢^(1)` in the second
norm. `a X` is the weight `A(X)`, `bX X` the set of the blocks of `X`. The blocks may be single sites. -/
noncomputable def norm_latDat (bX : ι → Finset β) (bl : β → Finset (norm_Site d M))
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ) {l 𝔥 : ℝ≥0} (hl : l ≠ 0)
    (h𝔥 : 𝔥 ≠ 0) (R : ℝ≥0) (P : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ι → ℝ} (ha : ∀ X, 0 < a X) {g : ℝ≥0}
    (hg : g ≠ 0) : norm_Dat ι Bool fun _ => norm_Site d M → ℝ where
  p i _ := if i then norm_Phi 𝔥 R P else norm_Phi l R P
  c i := if i then g ^ (9 / 4 : ℝ) else 1
  c_ne i := by
    cases i
    · simp
    · have : 0 < g ^ (9 / 4 : ℝ) := NNReal.rpow_pos (pos_iff_ne_zero.2 hg)
      simpa using this.ne'
  R i X φ := a X * if i then norm_cG κ 𝔥 l R P bl nb c 1 (bX X) (fun _ => φ)
    else norm_G l R P nb (bX X) fun _ => φ
  R_pos i X φ := by
    refine mul_pos (ha X) ?_
    cases i
    · simp only [Bool.false_eq_true, ite_false, norm_G]; exact Real.exp_pos _
    · simp only [ite_true, norm_cG_eq]; exact Real.exp_pos _
  p_def i X := by
    cases i
    · exact ⟨l, by positivity, norm_sup_le_Phi hl P⟩
    · exact ⟨𝔥, by positivity, norm_sup_le_Phi h𝔥 P⟩
  R_bdd i X ρ := by
    cases i
    · obtain ⟨C, hC⟩ := norm_G_ball (l := l) (R := R) (P := P) (nb := nb) (X := bX X) one_pos ρ
      refine ⟨a X * C, fun φ hφ => mul_le_mul_of_nonneg_left ?_ (ha X).le⟩
      simpa using hC φ hφ
    · obtain ⟨C, hC⟩ := norm_cG_ball (𝔥 := 𝔥) (l := l) (R := R) (P := P) (bl := bl) (nb := nb)
        (c := c) (X := bX X) hκ one_pos ρ
      exact ⟨a X * C, fun φ hφ => mul_le_mul_of_nonneg_left (hC φ hφ) (ha X).le⟩

/-- **Lemma 4** on the torus. -/
theorem norm_lat_complete [CompleteSpace A] (bX : ι → Finset β) (bl : β → Finset (norm_Site d M))
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ) {l 𝔥 : ℝ≥0} (hl : l ≠ 0)
    (h𝔥 : 𝔥 ≠ 0) (R : ℝ≥0) (P : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ι → ℝ} (ha : ∀ X, 0 < a X) {g : ℝ≥0}
    (hg : g ≠ 0) : CompleteSpace (norm_Space A (norm_latDat bX bl nb c hl h𝔥 R P hκ ha hg)) :=
  norm_complete _

end lattice

end Rg
