import RealTime.WickHowe
import DSTriviality.ConePoinc

/-!
# The theorem of Howe and Moore for the massless particle on Minkowski space

* `trans_mix`: the matrix elements of the translations of space-time in `L²(d³p/2|p|)` tend to zero at infinity, in all directions, also timelike and lightlike ones.
* `poin_mix`: the matrix elements of the Poincaré group tend to zero along every family of transformations that leaves all compact sets.
-/

open Filter Topology MeasureTheory
open scoped Matrix ComplexConjugate RealInnerProductSpace

namespace RealTime.Wick

open DSTriviality DSTriviality.Mink DSTriviality.Flat

/-! ### Translations -/

lemma exp_mem : MemLp (fun p : P => ((Real.exp (-‖p‖) : ℝ) : ℂ)) 2 cone := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ((cone_dec two_pos).congr (ae_of_all _ fun p => ?_))
  simp only
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- The vector `e^{-|p|}`. -/
noncomputable def eg : OneP := exp_mem.toLp

lemma eg_ae : eg =ᵐ[cone] fun p => ((Real.exp (-‖p‖) : ℝ) : ℂ) := exp_mem.coeFn_toLp

lemma eg_dense : Dense (Submodule.span ℂ (Set.range fun a => U a 1 eg) : Set OneP) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have fin : ∀ᵐ p : P, ENNReal.ofReal (1 / (2 * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have I : Integrable (fun p => ((Real.exp (-‖p‖) : ℝ) : ℂ) * ψ p) cone := ((Lp.memLp ψ).integrable_mul exp_mem).congr (ae_of_all _ fun p => mul_comm _ _)
  have J := (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable fin).1 I
  have K := fourier_inj J fun w => by
    have a := (Submodule.mem_orthogonal _ _).1 hψ (U (emb w) 1 eg) (Submodule.subset_span ⟨emb w, rfl⟩)
    rw [ip_eq] at a
    have b : ∫ p, conj (U (emb w) 1 eg p) * ψ p ∂cone = ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * (((Real.exp (-‖p‖) : ℝ) : ℂ) * ψ p) ∂cone := by
      refine integral_congr_ae ?_
      filter_upwards [lor_one' (emb w) eg, eg_ae] with p hp hq
      rw [hp, hq, map_mul, Complex.conj_ofReal, mul_assoc]
      congr 1
      rw [DSTriviality.Mink.ph, sp_emb, ← Complex.exp_conj]; congr 1
      simp [emb]
    rw [b] at a
    unfold cone at a
    rw [integral_withDensity_eq_integral_toReal_smul cone_dens fin] at a
    rw [← a]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Complex.real_smul]; exact mul_left_comm _ _ _
  refine Lp.ext ?_
  have : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [K, ae_ne0] with p hp h0
    have h1 := norm_pos_iff.2 h0
    have h2 := (smul_eq_zero.1 hp).resolve_left (by rw [ENNReal.toReal_ofReal (by positivity)]; positivity)
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast (Real.exp_pos _).ne')
  have : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le this
  filter_upwards [this, Lp.coeFn_zero ℂ 2 cone] with p a b
  rw [a, b]; rfl

/-- The matrix elements of the translations between the vectors `U b 1 eg`. -/
lemma eg_kern (b a : Fin 4 → ℝ) : inner ℂ (U b 1 eg) (U a 1 eg) = 2 * Real.pi / (((2 : ℂ) - Complex.I * ((a - b) 0 : ℝ)) ^ 2 + (‖sp (a - b)‖ : ℂ) ^ 2) := by
  rw [U_ip, ← norm_neg (sp (a - b)), ← cone_kern' (by simp)]
  refine integral_congr_ae ?_
  filter_upwards [eg_ae] with p hp
  rw [hp, Complex.conj_ofReal, DSTriviality.Mink.ph, ← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add, inner_neg_left]
  congr 1; push_cast; ring

lemma den_inf : Tendsto (fun v : Fin 4 → ℝ => ‖((2 : ℂ) - Complex.I * (v 0 : ℝ)) ^ 2 + (‖sp v‖ : ℂ) ^ 2‖) (cocompact _) atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have t : Tendsto (fun v : Fin 4 → ℝ => ‖v‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [t.eventually_gt_atTop (1 + |R| + |R| ^ 2)] with v hv
  by_contra k
  push Not at k
  set z := ((2 : ℂ) - Complex.I * (v 0 : ℝ)) ^ 2 + (‖sp v‖ : ℂ) ^ 2 with hz
  have re : z.re = 4 - v 0 ^ 2 + ‖sp v‖ ^ 2 := by
    rw [hz]; simp [pow_two]; ring
  have im : z.im = -(4 * v 0) := by
    rw [hz]; simp [pow_two]; ring
  have h1 := (Complex.abs_re_le_norm z).trans (k.le.trans (le_abs_self R))
  have h2 := (Complex.abs_im_le_norm z).trans (k.le.trans (le_abs_self R))
  rw [re] at h1
  rw [im, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
  have h1 := (abs_le.1 h1).2
  rw [sp_norm] at h1
  have h3 : v 0 ^ 2 ≤ |R| ^ 2 := by rw [← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (v 0)]) 2
  have h4 : ∀ i, v i ^ 2 ≤ |R| + |R| ^ 2 := fun i => by
    have := abs_nonneg R
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h5 : ‖v‖ ≤ 1 + |R| + |R| ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have := h4 i
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have p : 0 ≤ |R| + |R| ^ 2 := by positivity
    nlinarith
  linarith

/-- The set of the vectors for which matrix elements tend to zero is closed under linear combinations and limits. -/
lemma mix_ext {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type*} {l : Filter ι} {V : ι → K →L[ℂ] K} (hV : ∀ i x, ‖V i x‖ = ‖x‖) {A : Set K} (hA : Dense (Submodule.span ℂ A : Set K))
    (h : ∀ x ∈ A, ∀ y ∈ A, Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0)) (x y : K) : Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0) := by
  have s1 : ∀ x ∈ A, ∀ y, Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0) := fun x hx y => by
    have c : IsClosed {y | Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0)} := closed_lim (C := ‖x‖) fun i y y' => by
      rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hV])
    refine closure_minimal (fun y hy => ?_) c (hA y)
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simpa using tendsto_const_nhds
    | add y z _ _ hy hz => simpa only [Set.mem_ofPred_eq, map_add, inner_add_right, add_zero] using Tendsto.add hy hz
    | smul c y _ hy => simpa only [Set.mem_ofPred_eq, map_smul, inner_smul_right, mul_zero] using Tendsto.const_mul c hy
  have c : IsClosed {x | Tendsto (fun i => inner ℂ x (V i y)) l (𝓝 0)} := closed_lim (C := ‖y‖) fun i x x' => by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hV, mul_comm])
  refine closure_minimal (fun x hx => ?_) c (hA x)
  induction hx using Submodule.span_induction with
  | mem x hx => exact s1 x hx y
  | zero => simpa using tendsto_const_nhds
  | add x z _ _ hx hz => simpa only [Set.mem_ofPred_eq, inner_add_left, add_zero] using Tendsto.add hx hz
  | smul c x _ hx => simpa only [Set.mem_ofPred_eq, inner_smul_left, mul_zero] using Tendsto.const_mul (conj c) hx

lemma U_norm {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : Lor Λ) (a : Fin 4 → ℝ) (x : OneP) : ‖U a Λ x‖ = ‖x‖ := by rw [@norm_eq_sqrt_re_inner ℂ, U_iso h, ← @norm_eq_sqrt_re_inner ℂ]

/-- **The translations of space-time are mixing**: the matrix elements tend to zero at infinity, in all directions. -/
theorem trans_mix (x y : OneP) : Tendsto (fun a : Fin 4 → ℝ => inner ℂ x (U a 1 y)) (cocompact _) (𝓝 0) := by
  refine mix_ext (fun a => U_norm lor_one a) eg_dense ?_ x y
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  have e : ∀ a, inner ℂ (U b 1 eg) (U a 1 (U c 1 eg)) = 2 * Real.pi / (((2 : ℂ) - Complex.I * ((a + (c - b)) 0 : ℝ)) ^ 2 + (‖sp (a + (c - b))‖ : ℂ) ^ 2) := fun a => by
    have := congrArg (fun L : OneP →L[ℂ] OneP => L eg) (U_mul lor_one lor_one a c)
    have this : U a 1 (U c 1 eg) = U (a + c) 1 eg := by simpa using this
    rw [this, eg_kern, show a + c - b = a + (c - b) by abel]
  have t : Tendsto (fun a : Fin 4 → ℝ => a + (c - b)) (cocompact _) (cocompact _) := (Homeomorph.addRight (c - b)).isClosedEmbedding.tendsto_cocompact
  have i := tendsto_norm_atTop_iff_cobounded.1 (den_inf.comp t)
  have := (tendsto_inv₀_cobounded.comp i).const_mul (2 * Real.pi : ℂ)
  rw [mul_zero] at this
  exact this.congr fun a => (e a).symm

/-! ### The Poincaré group -/

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

lemma lor_closed : IsClosed {Λ : M4 | Lor Λ} := by
  have e : {Λ : M4 | Lor Λ} = {Λ | Λᵀ * eta * Λ = eta} ∩ {Λ | 0 ≤ Λ 0 0} := by
    ext Λ
    refine ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 fun k => ?_⟩⟩
    have := congrFun (congrFun h.1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, eta, Matrix.diagonal] at this
    rw [← k] at this
    nlinarith [sq_nonneg (Λ 1 0), sq_nonneg (Λ 2 0), sq_nonneg (Λ 3 0)]
  rw [e]
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    (isClosed_le continuous_const ((continuous_apply 0).comp (continuous_apply 0)))

/-- The sum of the squares of the matrix elements that map space to time. -/
def bo4 (M : M4) : ℝ := M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2

lemma bo4_eq {M : M4} (h : Lor M) : hs M = 4 + 4 * bo4 M := by
  have a := fun i => congrFun (congrFun h.tr.1 i) i
  have c0 := congrFun (congrFun h.1 0) 0
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  simp [eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] at a0 a1 a2 a3 c0
  simp only [hs, Fin.sum_univ_four, bo4]; linarith

lemma hs_lor {M : M4} (h : Lor M) : hs M⁻¹ = hs M := by
  rw [h.inv_eq]; simp [hs, eta, Fin.sum_univ_four, Matrix.diagonal, Matrix.mul_apply]; ring

/-- The lightlike vectors with time component one. -/
def nulls : Set (Fin 4 → ℝ) := {n | n 0 = 1 ∧ Q n = 0}

lemma nulls_compact : IsCompact nulls := by
  have c : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  refine c.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by unfold Q; fun_prop) continuous_const)) fun n h i _ => ?_
  obtain ⟨a, b⟩ := h
  unfold Q at b
  rw [a] at b
  refine abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ?_)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3)]

/-- A large Lorentz transformation contracts a lightlike vector. -/
lemma null_small {M : M4} (h : Lor M) (b0 : 0 < bo4 M) : ∃ n ∈ nulls, ∀ i, (M *ᵥ n) i ^ 2 ≤ 1 / bo4 M := by
  have e : bo4 M = M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 := rfl
  have r := h.row
  rw [← e] at r
  have s0 : 0 < √(bo4 M) := Real.sqrt_pos.2 b0
  have s2 : √(bo4 M) ^ 2 = bo4 M := Real.sq_sqrt b0.le
  have M0 : M 0 0 = √(1 + bo4 M) := by rw [r, add_sub_cancel, Real.sqrt_sq h.2.le]
  set n : Fin 4 → ℝ := ![1, -M 0 1 / √(bo4 M), -M 0 2 / √(bo4 M), -M 0 3 / √(bo4 M)] with hn
  have q : Q n = 0 := by
    simp [Q, hn]; field_simp; rw [s2, e]; ring
  have t : (M *ᵥ n) 0 = √(1 + bo4 M) - √(bo4 M) := by
    rw [← M0]; simp [hn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; field_simp; linear_combination s2 + e
  have q' := h.Q n
  rw [q] at q'
  unfold Q at q'
  have nr := near_root b0
  rw [← t] at nr
  have l : 1 / (4 * bo4 M) ≤ 1 / bo4 M := one_div_le_one_div_of_le b0 (by linarith)
  refine ⟨n, ⟨rfl, q⟩, fun i => (?_ : _ ≤ _).trans (nr.trans l)⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg ((M *ᵥ n) 1), sq_nonneg ((M *ᵥ n) 2), sq_nonneg ((M *ᵥ n) 3)]

lemma fst_inf {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : Filter ι} {a : ι → X} {b : ι → Y} (inf : Tendsto (fun i => (a i, b i)) g (cocompact (X × Y))) {K : Set Y} (hK : IsCompact K)
    (h : ∀ᶠ i in g, b i ∈ K) : Tendsto a g (cocompact X) := fun s hs' => by
  obtain ⟨k, hk, ks⟩ := mem_cocompact.1 hs'
  have m' : ∀ᶠ i in g, (a i, b i) ∈ (k ×ˢ K)ᶜ := inf (hk.prod hK).compl_mem_cocompact
  exact mem_map.2 ((m'.and h).mono fun i hi => ks fun m => hi.1 (Set.mk_mem_prod m hi.2))

/-- A continuous function on a subtype. -/
lemma sub_lim {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Prop} {f : X → Y} (c : Continuous fun x : {x // p x} => f x.1) {g : Filter ι} {b : ι → X} {x : X} (hb : ∀ i, p (b i)) (hx : p x)
    (lim : Tendsto b g (𝓝 x)) : Tendsto (fun i => f (b i)) g (𝓝 (f x)) := by
  have t : Tendsto (fun i => (⟨b i, hb i⟩ : {x // p x})) g (𝓝 ⟨x, hx⟩) := tendsto_subtype_rng.2 lim
  exact (c.tendsto ⟨x, hx⟩).comp t

/-- **Howe and Moore, for the massless particle**: the matrix elements of the Poincaré group tend to zero along every family of transformations that leaves all compact sets. -/
theorem poin_mix {ι : Type*} {l : Filter ι} {a : ι → Fin 4 → ℝ} {Λ : ι → M4} (hΛ : ∀ i, Lor (Λ i)) (inf : Tendsto (fun i => (a i, Λ i)) l (cocompact ((Fin 4 → ℝ) × M4))) (x y : OneP) :
    Tendsto (fun i => inner ℂ x (U (a i) (Λ i) y)) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have inf := inf.mono_left hg
  by_cases bd : ∃ R, ∀ᶠ i in (g : Filter ι), hs (Λ i) ≤ R
  · -- the Lorentz transformations converge, and the translations go to infinity
    obtain ⟨R, hR⟩ := bd
    obtain ⟨κ, -, lim⟩ := (hs_compact R).ultrafilter_le_nhds (g.map Λ) (le_principal_iff.2 (mem_map.2 hR))
    have lim : Tendsto Λ g (𝓝 κ) := lim
    have iκ : Lor κ := lor_closed.mem_of_tendsto lim (Eventually.of_forall hΛ)
    have ta : Tendsto a g (cocompact _) := fst_inf inf (hs_compact R) hR
    have s : Tendsto (fun i => U 0 (Λ i) y) g (𝓝 (U 0 κ y)) := sub_lim (p := Lor) (f := fun Λ => U 0 Λ y) (lor_cont y) hΛ iκ lim
    have t1 : Tendsto (fun i => inner ℂ x (U (a i) 1 (U 0 (Λ i) y - U 0 κ y))) g (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => ‖x‖ * ‖U 0 (Λ i) y - U 0 κ y‖) (fun i => (norm_inner_le_norm _ _).trans_eq (by rw [U_norm lor_one])) ?_
      have := (tendsto_iff_norm_sub_tendsto_zero.1 s).const_mul ‖x‖
      rwa [mul_zero] at this
    have := t1.add ((trans_mix x (U 0 κ y)).comp ta)
    rw [zero_add] at this
    refine this.congr fun i => ?_
    rw [Function.comp, ← inner_add_right, ← map_add, sub_add_cancel, ← U_split (hΛ i)]
  · -- the Lorentz transformations go to infinity
    push Not at bd
    have big : Tendsto (fun i => bo4 (Λ i)⁻¹) g atTop := by
      have a : Tendsto (fun i => hs (Λ i)) g atTop := tendsto_atTop.2 fun R => (bd R).mono fun i h => h.le
      have b : ∀ i, bo4 (Λ i)⁻¹ = (hs (Λ i) - 4) / 4 := fun i => by rw [← hs_lor (hΛ i), bo4_eq (hΛ i).inv]; ring
      simp only [b]
      exact (tendsto_atTop_add_const_right _ (-4) a).atTop_div_const (by norm_num)
    have ex : ∀ i, ∃ n ∈ nulls, 0 < bo4 (Λ i)⁻¹ → ∀ j, ((Λ i)⁻¹ *ᵥ n) j ^ 2 ≤ 1 / bo4 (Λ i)⁻¹ := fun i => by
      by_cases h : 0 < bo4 (Λ i)⁻¹
      · obtain ⟨n, a, b⟩ := null_small (hΛ i).inv h; exact ⟨n, a, fun _ => b⟩
      · exact ⟨![1, 1, 0, 0], ⟨rfl, by simp [Q]⟩, fun k => absurd k h⟩
    choose n hn sm using ex
    obtain ⟨ν, hν, lim⟩ := nulls_compact.ultrafilter_le_nhds (g.map n) (le_principal_iff.2 (mem_map.2 (univ_mem' hn)))
    have lim : Tendsto n g (𝓝 ν) := lim
    have small : Tendsto (fun i => (Λ i)⁻¹ *ᵥ n i) g (𝓝 0) := tendsto_pi_nhds.2 fun j => by
      have s : Tendsto (fun i => ((Λ i)⁻¹ *ᵥ n i) j ^ 2) g (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ((big.eventually_gt_atTop 0).mono fun i h => sm i h j) ?_
        simp only [one_div]; exact tendsto_inv_atTop_zero.comp big
      have := (Real.continuous_sqrt.tendsto 0).comp s
      rw [Real.sqrt_zero] at this
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 (this.congr fun i => Real.sqrt_sq_eq_abs _)
    refine mautner g (V := fun i => U (a i) (Λ i)) (fun i => U_norm (hΛ i) _) (A := fun t => U (t • ν) 1) (A' := fun i t => U (t • n i) 1) (B := fun i t => U (t • ((Λ i)⁻¹ *ᵥ n i)) 1)
      (fun i t => U_iso lor_one _) (fun i t y => ?_) (fun t x => ((trans_cont x).tendsto _).comp (lim.const_smul t)) (fun t y => ?_) (fun x y => (trans_mix x y).comp ?_) x y
    · have e1 := U_mul lor_one (hΛ i) (t • n i) (a i)
      have e2 := U_mul (hΛ i) lor_one (a i) (t • ((Λ i)⁻¹ *ᵥ n i))
      rw [Matrix.one_mulVec, one_mul] at e1
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hΛ i).det, Matrix.one_mulVec, mul_one, add_comm] at e2
      exact congrArg (fun L : OneP →L[ℂ] OneP => L y) (e1.trans e2.symm)
    · have := ((trans_cont y).tendsto _).comp (small.const_smul t)
      rw [smul_zero, U_one] at this; exact this
    · have ν0 : ν ≠ 0 := fun k => by have := hν.1; rw [k] at this; simp at this
      refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right (Metric.cobounded_eq_cocompact (α := Fin 4 → ℝ)).le
      simp only [norm_smul]
      exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.2 ν0)

end RealTime.Wick
