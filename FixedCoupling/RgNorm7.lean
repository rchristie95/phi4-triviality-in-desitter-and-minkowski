import FixedCoupling.RgNorm6

/-!
(T7), Proposition 3 of `notes/t1_t7_localisation.md`, abstract form: steps 1 to 5 of the proof.
`RgNorm8` has the lattice statement for the regulators `G` and `𝒢` on the torus.

* `norm_unif` is the core (steps 3 to 5): on bounded sets of fields, a uniform bound of the norm at
  `v h`, `v > 1`, and pointwise convergence give convergence in the norm at `h`, uniformly.
* `norm_T7` is the proposition. The polymers are the elements of an index type `ι`; the fields of the
  polymer `X` are a finite-dimensional space `E X`, `w X`, `w' X` are the weights `A^α(X)`,
  `A^α'(X)`, and `Reg`, `Reg'` the regulators with `γ < γ'`. What the proof uses of them is assumed:
  `htail` (step 1: outside a finite set of polymers `w/w'` is small; on `ℤ⁴` `ι` is the set of
  classes modulo translations), `hle`, `hbd` (regulators are bounded on bounded sets), and `hcoer`
  (steps 2 and 3: `Reg/Reg'` is small unless `Reg'` is not small and the field, up to a part `W X` on
  which nothing depends, is bounded).

Differences from the text: the parameter `a` runs through any set with a filter `l` (the text:
`a → a₀` in a metric space), and the text's difference quotients of order `n` are replaced by an
induction over the order.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation:10000 n "!" => Nat.factorial n
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {𝒜 : Type*}

/-- `‖DG(x)‖ ≤ 2η/t + C t` if `‖G‖ ≤ η` near `x` and `DG` is Lipschitz with constant `C`. -/
theorem norm_landau {G : E → A} (hG : Differentiable ℝ G) {x : E} {t η C : ℝ} (ht : 0 < t)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (h0 : ∀ z, ‖z - x‖ ≤ t → ‖G z‖ ≤ η)
    (h1 : ∀ z, ‖z - x‖ ≤ t → ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ C * ‖z - x‖) :
    ‖fderiv ℝ G x‖ ≤ 2 * η / t + C * t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := (t / ‖v‖) • v with hu
  have hun : ‖u‖ = t := by rw [hu, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hs : ∀ z ∈ Metric.closedBall x t, ‖z - x‖ ≤ t := fun z hz => by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hmv := (convex_closedBall x t).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G)
    (f' := fderiv ℝ G) (φ := fderiv ℝ G x) (C := C * t) (x := x) (y := x + u)
    (fun z _ => (hG z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (h1 z (hs z hz)).trans (by gcongr; exact hs z hz))
    (Metric.mem_closedBall_self ht.le) (by simp [hun])
  rw [add_sub_cancel_left, hun] at hmv
  have h2 : ‖fderiv ℝ G x u‖ ≤ 2 * η + C * t * t := by
    have a1 := h0 (x + u) (by simp [hun])
    have a2 := h0 x (by simp [ht.le])
    calc ‖fderiv ℝ G x u‖ = ‖(G (x + u) - G x) - (G (x + u) - G x - fderiv ℝ G x u)‖ := by
          congr 1; abel
      _ ≤ (‖G (x + u)‖ + ‖G x‖) + ‖G (x + u) - G x - fderiv ℝ G x u‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ _ := by linarith
  have h3 : v = (‖v‖ / t) • u := by rw [hu, smul_smul]; field_simp; simp
  calc ‖fderiv ℝ G x v‖ = ‖v‖ / t * ‖fderiv ℝ G x u‖ := by
        conv_lhs => rw [h3]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖v‖ / t * (2 * η + C * t * t) := by gcongr
    _ = _ := by field_simp

/-- Differences of `D^(n+1)`, from a bound of `D^(n+2)`. -/
theorem norm_iter_lip {g : E → A} (hg : ContDiff ℝ ∞ g) (n : ℕ) {s : Set E} (hs : Convex ℝ s)
    {C : ℝ} (hC : ∀ z ∈ s, ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ n g y - iteratedFDeriv ℝ n g x‖ ≤ C * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)) z)
    (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hC z hz) hx hy

/-- Step 5: all derivatives converge to 0 uniformly on bounded sets. -/
theorem norm_unif_deriv [FiniteDimensional ℝ E] {l : Filter 𝒜} {g : 𝒜 → E → A}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hb : ∀ (n : ℕ) (ρ : ℝ), ∃ C, ∀ a, ∀ z ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ n (g a) z‖ ≤ C) (h0 : ∀ z, Tendsto (fun a => g a z) l (𝓝 0)) (n : ℕ) :
    ∀ ρ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ z ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ n (g a) z‖ ≤ ε := by
  induction n with
  | zero =>
    intro ρ ε hε
    obtain ⟨C, hC⟩ := hb 1 ρ
    set C' := max C 0 with hC'
    set δ := ε / 2 / (C' + 1) with hδ
    have hC0 : 0 ≤ C' := le_max_right _ _
    have hδ0 : 0 < δ := by positivity
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨t, hts, htf, hcov⟩ := (isCompact_closedBall (0 : E) ρ).finite_cover_balls hδ0
    have h1 : ∀ᶠ a in l, ∀ z ∈ t, ‖g a z‖ ≤ ε / 2 :=
      (Filter.eventually_all_finite htf).2 fun z _ => by
        have := (h0 z).norm
        rw [norm_zero] at this
        exact (this.eventually (gt_mem_nhds (half_pos hε))).mono fun a ha => le_of_lt ha
    filter_upwards [h1] with a ha z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hcov hz)
    rw [Metric.mem_ball, dist_eq_norm] at hzy
    have h2 := norm_iter_lip (hg a) 0 (convex_closedBall (0 : E) ρ) (C := C')
      (fun w hw => (hC a w hw).trans (le_max_left _ _)) (hts hy) hz
    have h3 : ‖g a y‖ = ‖iteratedFDeriv ℝ 0 (g a) y‖ := (norm_iteratedFDeriv_zero).symm
    have h4 := ha y hy
    rw [h3] at h4
    have h5 : C' * ‖z - y‖ ≤ ε / 2 := by
      calc C' * ‖z - y‖ ≤ (C' + 1) * δ := by gcongr; linarith
        _ = ε / 2 := by rw [hδ]; field_simp
    calc _ = ‖(iteratedFDeriv ℝ 0 (g a) z - iteratedFDeriv ℝ 0 (g a) y)
          + iteratedFDeriv ℝ 0 (g a) y‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  | succ n ih =>
    intro ρ ε hε
    obtain ⟨C, hC⟩ := hb (n + 2) (ρ + 1)
    set C' := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set t := min 1 (ε / 2 / (C' + 1)) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : C' * t ≤ ε / 2 := by
      calc C' * t ≤ (C' + 1) * (ε / 2 / (C' + 1)) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ = ε / 2 := by field_simp
    filter_upwards [ih (ρ + 1) (ε * t / 4) (by positivity)] with a ha z hz
    rw [mem_closedBall_zero_iff] at hz
    have hball : ∀ y, ‖y - z‖ ≤ t → y ∈ Metric.closedBall (0 : E) (ρ + 1) := fun y hy => by
      rw [mem_closedBall_zero_iff]
      calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ρ + 1 := by linarith
    have hz' := hball z (by simp [ht0.le])
    have h1 := norm_landau (G := iteratedFDeriv ℝ n (g a)) (x := z) (t := t) (η := ε * t / 4)
      (C := C')
      ((hg a).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)) ht0
      (by positivity) hC0 (fun y hy => ha y (hball y hy)) (fun y hy => by
        have h2 := norm_iter_lip (hg a) (n + 1) (convex_closedBall (0 : E) (ρ + 1)) (C := C')
          (fun w hw => (hC a w hw).trans (le_max_left _ _)) hz' (hball y hy)
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply,
          ← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm] at h2
        exact h2)
    rw [norm_fderiv_iteratedFDeriv] at h1
    refine h1.trans ?_
    have h3 : 2 * (ε * t / 4) / t = ε / 2 := by field_simp; norm_num
    linarith

theorem norm_fin_bound [FiniteDimensional ℝ E] (p : Seminorm ℝ E) :
    ∃ C, 0 < C ∧ ∀ x, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let T : ∀ i, E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨∑ i, ‖T i‖ * p (b i) + 1, ?_, fun x => ?_⟩
  · have : 0 ≤ ∑ i, ‖T i‖ * p (b i) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  · calc p x = p (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ ≤ ∑ i, p (b.repr x i • b i) := map_sum_le_sum p _ _
      _ ≤ ∑ i, ‖T i‖ * p (b i) * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul_eq_mul]
          have h1 : ‖b.repr x i‖ ≤ ‖T i‖ * ‖x‖ := (T i).le_opNorm x
          calc _ ≤ ‖T i‖ * ‖x‖ * p (b i) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; linarith

theorem norm_A_le_op (p : Seminorm ℝ E) {c : ℝ} (hc : 0 < c) (hp : ∀ x, ‖x‖ ≤ c * p x) (F : E → A)
    (n : ℕ) (φ : E) : norm_A p F n φ ≤ ENNReal.ofReal (c ^ n * ‖iteratedFDeriv ℝ n F φ‖) := by
  have h1 : norm_D p F n φ ≤ ENNReal.ofReal (c ^ n * ‖iteratedFDeriv ℝ n F φ‖) := by
    refine norm_D_le fun f hf => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
    rw [mul_comm]
    gcongr
    calc ∏ i, ‖f i‖ ≤ ∏ _i : Fin n, c :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
            (hp _).trans (mul_le_of_le_one_right hc.le (hf i))
      _ = c ^ n := by simp
  refine le_trans ?_ h1
  rw [norm_A]
  refine mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 ?_)
  exact_mod_cast n.factorial_pos

/-- Steps 3 to 5: convergence of the norm at `h` on bounded sets, from bounds of the norm at `v h`
(`θ = 1/v`) and pointwise convergence. -/
theorem norm_unif [FiniteDimensional ℝ E] {l : Filter 𝒜} (p : Seminorm ℝ E) {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, ‖x‖ ≤ c * p x) {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ < 1) {g : 𝒜 → E → A}
    (hg : ∀ a, ContDiff ℝ ∞ (g a))
    (hb : ∀ ρ : ℝ, ∃ K : ℝ, ∀ a, ∀ z ∈ Metric.closedBall 0 ρ,
      norm_T (θ • p) (g a) z ≤ ENNReal.ofReal K)
    (h0 : ∀ z, Tendsto (fun a => g a z) l (𝓝 0)) (ρ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ z ∈ Metric.closedBall 0 ρ, norm_T p (g a) z ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hpC⟩ := norm_fin_bound (θ • p)
  have hbd : ∀ (n : ℕ) (ρ : ℝ), ∃ C, ∀ a, ∀ z ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ n (g a) z‖ ≤ C := by
    intro n ρ
    obtain ⟨K, hK⟩ := hb ρ
    refine ⟨C ^ n * (n ! * max K 0), fun a z hz => ?_⟩
    have h1 := hK a z hz
    refine (norm_op_le_T _ hC.le hpC _ n z (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).trans ?_
    gcongr
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (h1.trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hu := norm_unif_deriv hg hbd h0
  obtain ⟨K, hK⟩ := hb ρ
  set K' := max K 0
  have hθ1' : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  -- step 4
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (θ : ℝ) ^ N * K' ≤ ε / 2 := by
    have h1 : Tendsto (fun N : ℕ => (θ : ℝ) ^ N * K') atTop (𝓝 (0 * K')) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one θ.2 hθ1').mul_const _
    rw [zero_mul] at h1
    exact ((h1.eventually (gt_mem_nhds (half_pos hε))).exists).imp fun N h => le_of_lt h
  have h2 : ∀ᶠ a in l, ∀ n ∈ range N, ∀ z ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ n (g a) z‖ ≤ ε / 2 / (N + 1) / c ^ n :=
    (Filter.eventually_all_finset _).2 fun n _ => hu n ρ _ (by positivity)
  filter_upwards [h2] with a ha z hz
  have hsplit : norm_T p (g a) z
      = ∑ n ∈ range N, norm_A p (g a) n z + ∑' n, norm_A p (g a) (n + N) z :=
    (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n => norm_A p (g a) n z)).symm
  have h3 : ∑ n ∈ range N, norm_A p (g a) n z ≤ ENNReal.ofReal (ε / 2) := by
    calc ∑ n ∈ range N, norm_A p (g a) n z
        ≤ ∑ _n ∈ range N, ENNReal.ofReal (ε / 2 / (N + 1)) := by
          refine Finset.sum_le_sum fun n hn => (norm_A_le_op p hc hp _ n z).trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have := ha n hn z hz
          rw [le_div_iff₀ (by positivity)] at this
          linarith
      _ = ENNReal.ofReal (N * (ε / 2 / (N + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have h4 : ∑' n, norm_A p (g a) (n + N) z ≤ ENNReal.ofReal (ε / 2) := by
    refine (norm_tail_scale hθ hθ1.le le_rfl (g a) z N).trans ?_
    refine (mul_le_mul_right (hK a z hz) _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg θ), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hN)
    gcongr
    exact le_max_left _ _
  rw [hsplit]
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem norm_sub_T_le (p : Seminorm ℝ E) {F₁ F₂ : E → A} (h₁ : ContDiff ℝ ∞ F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (φ : E) :
    norm_T p (fun y => F₁ y - F₂ y) φ ≤ norm_T p F₁ φ + norm_T p F₂ φ := by
  have := norm_T_add_le p h₁ h₂.neg φ
  rw [norm_T_neg] at this
  simpa only [sub_eq_add_neg] using this

theorem norm_T_shift (p : Seminorm ℝ E) {F : E → A} {w : E} (hw : ∀ φ, F (φ + w) = F φ) (φ : E) :
    norm_T p F (φ + w) = norm_T p F φ := by
  refine tsum_congr fun n => ?_
  have h1 : (fun y => F (y + w)) = F := funext hw
  have h2 : iteratedFDeriv ℝ n F (φ + w) = iteratedFDeriv ℝ n F φ := by
    conv_rhs => rw [← h1]
    rw [iteratedFDeriv_comp_add_right]
  simp only [norm_A, norm_D, h2]

/-- **Proposition 3 (T7)**, abstract form. The conclusion is convergence of `F a` to `F₀` in the norm
`sup_(X,φ) ‖F(X)‖_(h,T(φ)) / (w'(X) Reg'(X,φ))`. The norm at `v h` is that of `θ p`, `θ = 1/v`. -/
theorem norm_T7 {ι : Type*} {E : ι → Type*} [∀ X, NormedAddCommGroup (E X)]
    [∀ X, NormedSpace ℝ (E X)] [∀ X, FiniteDimensional ℝ (E X)] {l : Filter 𝒜}
    (p : ∀ X, Seminorm ℝ (E X)) (hp : ∀ X, ∃ c > 0, ∀ x, ‖x‖ ≤ c * p X x)
    {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ < 1)
    {F : 𝒜 → ∀ X, E X → A} {F₀ : ∀ X, E X → A} (hF : ∀ a X, ContDiff ℝ ∞ (F a X))
    (hF₀ : ∀ X, ContDiff ℝ ∞ (F₀ X)) (W : ∀ X, Submodule ℝ (E X))
    (hW : ∀ a X φ, ∀ w ∈ W X, F a X (φ + w) = F a X φ)
    (hW₀ : ∀ X φ, ∀ w ∈ W X, F₀ X (φ + w) = F₀ X φ)
    {w w' : ι → ℝ} (hw : ∀ X, 0 < w X) (hw' : ∀ X, 0 < w' X)
    {Reg Reg' : ∀ X, E X → ℝ} (hR : ∀ X φ, 0 < Reg X φ) (hR' : ∀ X φ, 0 < Reg' X φ)
    {K : ℝ} (hK : 0 ≤ K)
    -- the uniform bound and the pointwise convergence
    (hb : ∀ a X φ, norm_T (θ • p X) (F a X) φ ≤ ENNReal.ofReal (K * w X * Reg X φ))
    (hb₀ : ∀ X φ, norm_T (θ • p X) (F₀ X) φ ≤ ENNReal.ofReal (K * w X * Reg X φ))
    (h0 : ∀ X φ, Tendsto (fun a => F a X φ) l (𝓝 (F₀ X φ)))
    -- weights and regulators
    (htail : ∀ ε > 0, {X | ε < w X / w' X}.Finite) (hle : ∀ X φ, Reg X φ ≤ Reg' X φ)
    (hbd : ∀ X (ρ : ℝ), ∃ C, ∀ φ ∈ Metric.closedBall 0 ρ, Reg X φ ≤ C)
    (hcoer : ∀ X, ∀ ε > 0, ∃ ρ c : ℝ, 0 < c ∧ ∀ φ, Reg X φ ≤ ε * Reg' X φ ∨
      (c ≤ Reg' X φ ∧ ∃ u ∈ W X, ‖φ + u‖ ≤ ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ X φ, norm_T (p X) (fun y => F a X y - F₀ X y) φ
      ≤ ENNReal.ofReal (ε * (w' X * Reg' X φ)) := by
  set g : 𝒜 → ∀ X, E X → A := fun a X y => F a X y - F₀ X y with hgdef
  have hg : ∀ a X, ContDiff ℝ ∞ (g a X) := fun a X => (hF a X).sub (hF₀ X)
  have hgb : ∀ a X φ, norm_T (θ • p X) (g a X) φ ≤ ENNReal.ofReal (2 * K * w X * Reg X φ) := by
    intro a X φ
    refine (norm_sub_T_le _ (hF a X) (hF₀ X) φ).trans ((add_le_add (hb a X φ) (hb₀ X φ)).trans ?_)
    have := (hw X).le; have := (hR X φ).le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hgb1 : ∀ a X φ, norm_T (p X) (g a X) φ ≤ ENNReal.ofReal (2 * K * w X * Reg X φ) :=
    fun a X φ => (norm_T_mono hθ hθ1.le le_rfl _ φ).trans (hgb a X φ)
  -- step 1
  set K' := 2 * K + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  set S := (htail (ε / K') (by positivity)).toFinset with hS
  have hlarge : ∀ a X, X ∉ S → ∀ φ, norm_T (p X) (g a X) φ
      ≤ ENNReal.ofReal (ε * (w' X * Reg' X φ)) := by
    intro a X hX φ
    have h1 : w X / w' X ≤ ε / K' := by simpa [hS] using hX
    rw [div_le_div_iff₀ (hw' X) hK'0] at h1
    refine (hgb1 a X φ).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * K * w X * Reg X φ ≤ (w X * K') * Reg' X φ := by
          have := hle X φ; have := (hw X).le; have := (hR X φ).le
          rw [mul_comm (w X)]
          gcongr
          linarith
      _ ≤ (ε * w' X) * Reg' X φ := by have := (hR' X φ).le; gcongr
      _ = _ := by ring
  -- steps 2 to 5 for one polymer
  have hsmall : ∀ X, ∀ᶠ a in l, ∀ φ, norm_T (p X) (g a X) φ
      ≤ ENNReal.ofReal (ε * (w' X * Reg' X φ)) := by
    intro X
    have hwX := hw X
    have hwX' := hw' X
    obtain ⟨ρ, c, hc, hco⟩ := hcoer X (ε * w' X / (K' * w X)) (by positivity)
    obtain ⟨c', hc', hpc⟩ := hp X
    have hu := norm_unif (p X) hc' hpc hθ hθ1 (fun a => hg a X) (l := l) (fun ρ => by
      obtain ⟨C, hC⟩ := hbd X ρ
      refine ⟨2 * K * w X * C, fun a z hz => (hgb a X z).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      gcongr
      exact hC z hz) (fun z => by
        have := (h0 X z).sub_const (F₀ X z); rwa [sub_self] at this)
      ρ (ε * (w' X * c)) (by positivity)
    filter_upwards [hu] with a ha φ
    rcases hco φ with h1 | ⟨h1, u, huW, hun⟩
    · refine (hgb1 a X φ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hRp := (hR' X φ).le
      calc 2 * K * w X * Reg X φ ≤ K' * w X * (ε * w' X / (K' * w X) * Reg' X φ) := by
            have := (hR X φ).le
            gcongr
            linarith
        _ = _ := by field_simp
    · have h2 : norm_T (p X) (g a X) φ = norm_T (p X) (g a X) (φ + u) :=
        (norm_T_shift _ (fun ψ => by simp only [hgdef, hW a X ψ u huW, hW₀ X ψ u huW]) φ).symm
      rw [h2]
      refine (ha _ (mem_closedBall_zero_iff.2 hun)).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
  have hall : ∀ᶠ a in l, ∀ X ∈ S, ∀ φ, norm_T (p X) (g a X) φ
      ≤ ENNReal.ofReal (ε * (w' X * Reg' X φ)) :=
    (Filter.eventually_all_finset S).2 fun X _ => hsmall X
  filter_upwards [hall] with a ha X φ
  by_cases hX : X ∈ S
  · exact ha X hX φ
  · exact hlarge a X hX φ

end Rg
