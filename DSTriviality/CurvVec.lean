module

public import DSTriviality.CurvQuad
public import DSTriviality.Fock

/-!
# The one-particle space of the free field on de Sitter and anti-de Sitter space

For a complex point `Z` of the space, `kc N S Z` is a vector of `L²(d³p/2|p|)`.  The inner products are the two-point function `wight/N` (`kc_ip`), and the vectors are
total (`kc_total`).  Since the two-point function is invariant, the isometries act by unitary operators `US N S Λ` (`US_kc`, `US_iso`, `US_mul`, `US_cont`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality OS

lemma phc_mem {w : Fin 4 → ℂ} (h : Tb w) : MemLp (phc w) 2 cone := by
  refine (memLp_two_iff_integrable_sq_norm (phc_c2 w).aestronglyMeasurable).2 ((phc_int h h).1.norm.congr (ae_of_all _ fun p => ?_))
  simp only [norm_mul, Complex.norm_conj, sq]

/-- The plane wave as a vector. -/
noncomputable def kpt (w : Fin 4 → ℂ) : OneP := open Classical in if h : Tb w then (phc_mem h).toLp (phc w) else 0

lemma kpt_ae {w : Fin 4 → ℂ} (h : Tb w) : kpt w =ᵐ[cone] phc w := by
  unfold kpt; rw [dite_eq_left h]; exact (phc_mem h).coeFn_toLp

lemma kpt_ip {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : inner ℂ (kpt v) (kpt w) = 2 * Real.pi / -Qc (fun i => w i - conj (v i)) := by
  rw [eq_div_iff (neg_ne_zero.2 (Qc_ne hv hw)), mul_comm, ← (phc_int hv hw).2, ip_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [kpt_ae hv, kpt_ae hw] with p a b
  rw [a, b]

/-- Vectors with continuous inner products are continuous. -/
lemma cont_of_ip {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Y → H} (c : Continuous fun x : Y × Y => inner ℂ (v x.1) (v x.2)) : Continuous v := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have n : ∀ x, ‖v x‖ ^ 2 = (inner ℂ (v x) (v x)).re := fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (v x)).symm
  have q : ∀ x, ‖v x - v y‖ = √((inner ℂ (v x) (v x)).re - 2 * (inner ℂ (v x) (v y)).re + (inner ℂ (v y) (v y)).re) := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg (v x - v y)), @norm_sub_sq ℂ, n, n]; rfl
  simp only [q]
  have c1 : Continuous fun x => inner ℂ (v x) (v x) := c.comp (continuous_id.prodMk continuous_id)
  have c2 : Continuous fun x => inner ℂ (v x) (v y) := c.comp (continuous_id.prodMk continuous_const)
  have k : Continuous fun x => √((inner ℂ (v x) (v x)).re - 2 * (inner ℂ (v x) (v y)).re + (inner ℂ (v y) (v y)).re) := by fun_prop
  have := k.tendsto y
  rwa [show (inner ℂ (v y) (v y)).re - 2 * (inner ℂ (v y) (v y)).re + (inner ℂ (v y) (v y)).re = 0 by ring, Real.sqrt_zero] at this

lemma Qc_cont : Continuous Qc := by unfold Qc; fun_prop

lemma kpt_cont : Continuous fun w : {w // Tb w} => kpt w.1 := by
  refine cont_of_ip ?_
  have : ∀ x : {w // Tb w} × {w // Tb w}, inner ℂ (kpt x.1.1) (kpt x.2.1) = 2 * Real.pi / -Qc (fun i => x.2.1 i - conj (x.1.1 i)) := fun x => kpt_ip x.1.2 x.2.2
  simp only [this]
  have c : Continuous fun x : {w // Tb w} × {w // Tb w} => fun i => x.2.1 i - conj (x.1.1 i) := continuous_pi fun i =>
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).sub (Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)))
  refine Continuous.div₀ continuous_const (Qc_cont.comp c).neg fun x => neg_ne_zero.2 (Qc_ne x.1.2 x.2.2)

lemma kpt_contOn : ContinuousOn kpt {w | Tb w} := continuousOn_iff_continuous_domRestrict.2 kpt_cont

/-- A vector orthogonal to all plane waves at the imaginary time `i` vanishes. -/
lemma kpt_total' {ψ : OneP} (h : ∀ x : P, inner ℂ (kpt ![Complex.I, x 0, x 1, x 2]) ψ = 0) : ψ = 0 := by
  have t : ∀ x : P, Tb ![Complex.I, x 0, x 1, x 2] := fun x => by
    have : spi ![Complex.I, (x 0 : ℂ), x 1, x 2] = 0 := by ext i; fin_cases i <;> simp [spi, sp]
    unfold Tb; rw [this]; simp
  have fin : ∀ᵐ p : P, ENNReal.ofReal (1 / (2 * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have I : Integrable (fun p : P => ((Real.exp (-‖p‖) : ℝ) : ℂ) * ψ p) cone := by
    refine (ip_int (kpt ![Complex.I, 0, 0, 0]) ψ).congr ?_
    have := t 0
    simp only [PiLp.zero_apply, Complex.ofReal_zero] at this
    filter_upwards [kpt_ae this] with p hp
    rw [hp]; congr 1
    unfold phc
    rw [← Complex.exp_conj, Complex.ofReal_exp]; congr 1
    simp [← mul_assoc]
  have J : Integrable fun p : P => (ENNReal.ofReal (1 / (2 * ‖p‖))).toReal • (((Real.exp (-‖p‖) : ℝ) : ℂ) * ψ p) := (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable fin).1 I
  have z := fourier_inj J fun x => by
    have o := h x
    rw [ip_eq] at o
    have : ∫ p, conj (kpt ![Complex.I, (x 0 : ℂ), x 1, x 2] p) * ψ p ∂cone = ∫ p, Complex.exp (Complex.I * ⟪x, p⟫) * (((Real.exp (-‖p‖) : ℝ) : ℂ) * ψ p) ∂cone := by
      refine integral_congr_ae ?_
      filter_upwards [kpt_ae (t x)] with p hp
      rw [hp, ← mul_assoc]; congr 1
      unfold phc
      rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_add, ← mul_assoc]; ring_nf; simp only [Complex.I_sq]; ring
    rw [this] at o
    change ∫ p, _ ∂(volume.withDensity _) = _ at o
    rw [integral_withDensity_eq_integral_toReal_smul cone_dens fin] at o
    rw [← o]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Complex.real_smul]; ring
  refine Lp.ext ?_
  have a : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [z, ae_ne0] with p hp n
    have n := norm_pos_iff.2 n
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_zero] at hp
    refine (mul_eq_zero.1 (hp.resolve_left (by positivity))).resolve_left ?_
    exact_mod_cast (Real.exp_pos _).ne'
  have b : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le a
  filter_upwards [b, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := cone)] with p h1 h2
  rw [h1, h2]; rfl

lemma kpt_total {ψ : OneP} (h : ∀ w, Tb w → inner ℂ (kpt w) ψ = 0) : ψ = 0 := kpt_total' fun x => h _ (by
  have : spi ![Complex.I, (x 0 : ℂ), x 1, x 2] = 0 := by ext i; fin_cases i <;> simp [spi, sp]
  unfold Tb; rw [this]; simp)

/-- The span is dense if only zero is orthogonal. -/
lemma dense_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : Set H} (h : ∀ ψ : H, (∀ x ∈ s, inner ℂ x ψ = 0) → ψ = 0) : Dense (Submodule.span ℂ s : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact fun ψ hψ => h ψ fun x hx => (Submodule.mem_orthogonal _ _).1 hψ x (Submodule.subset_span hx)

/-- Holomorphic dependence for total families: if the matrix elements with a total set are holomorphic, so are all. -/
lemma holo_of_total {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : Set H} (d : Dense (Submodule.span ℂ s : Set H)) {Ω : Set ℂ} (o : IsOpen Ω) {f : ℂ → H}
    (c : ContinuousOn f Ω) (h : ∀ x ∈ s, DifferentiableOn ℂ (fun z => inner ℂ x (f z)) Ω) (x : H) : DifferentiableOn ℂ (fun z => inner ℂ x (f z)) Ω := by
  have k : ∀ y ∈ Submodule.span ℂ s, DifferentiableOn ℂ (fun z => inner ℂ y (f z)) Ω := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp only [inner_zero_left]; fun_prop
    | add a b _ _ ha hb => simp only [inner_add_left]; exact ha.add hb
    | smul c a _ ha => simp only [inner_smul_left]; exact ha.const_mul _
  choose y hy hd using fun n : ℕ => Metric.dense_iff.1 d x (1 / ((n : ℝ) + 1)) (by positivity)
  have hy : ∀ n, ‖x - y n‖ < 1 / ((n : ℝ) + 1) := fun n => by
    have := hy n
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at this
  have lim : TendstoLocallyUniformlyOn (fun n (z : ℂ) => inner ℂ (y n) (f z)) (fun z => inner ℂ x (f z)) atTop Ω := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z0 hz
    set B := ‖f z0‖ + 1 with hB
    have B0 : 0 < B := by positivity
    have ev : ∀ᶠ z in 𝓝[Ω] z0, ‖f z‖ < B := (c z0 hz).norm.eventually (gt_mem_nhds (by linarith))
    refine ⟨{z | ‖f z‖ < B}, ev, ?_⟩
    obtain ⟨n0, hN⟩ := exists_nat_one_div_lt (div_pos hε B0)
    filter_upwards [eventually_ge_atTop n0] with n hn z hc
    have hc : ‖f z‖ < B := hc
    rw [dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    have nn : (n0 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have a : ‖x - y n‖ < ε / B := (hy n).trans_le ((one_div_le_one_div_of_le (by positivity) nn).trans hN.le)
    calc _ ≤ ‖x - y n‖ * B := mul_le_mul_of_nonneg_left hc.le (norm_nonneg _)
      _ < ε / B * B := mul_lt_mul_of_pos_right a B0
      _ = ε := div_mul_cancel₀ _ B0.ne'
  exact lim.differentiableOn (Eventually.of_forall fun n => k _ (hd n)) o

lemma diff_div {Ω : Set ℂ} (c : ℂ) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f Ω) (n : ∀ z ∈ Ω, f z ≠ 0) : DifferentiableOn ℂ (fun z => c / f z) Ω := (differentiableOn_const c).div h n

lemma cont_div {X : Type*} [TopologicalSpace X] (c : ℂ) {f : X → ℂ} (h : Continuous f) (n : ∀ z, f z ≠ 0) : Continuous fun z => c / f z := continuous_const.div₀ h n

/-- Plane waves depend holomorphically on the point. -/
theorem kpt_holo (ψ : OneP) {Ω : Set ℂ} (o : IsOpen Ω) {w : ℂ → Fin 4 → ℂ} (t : ∀ z ∈ Ω, Tb (w z)) (d : ∀ i, DifferentiableOn ℂ (fun z => w z i) Ω) :
    DifferentiableOn ℂ (fun z => inner ℂ ψ (kpt (w z))) Ω := by
  have wc : ContinuousOn w Ω := continuousOn_pi.2 fun i => (d i).continuousOn
  refine holo_of_total (s := kpt '' {w | Tb w}) (dense_of_orth fun χ h => kpt_total fun w hw => h _ ⟨w, hw, rfl⟩) o ?_ ?_ ψ
  · exact kpt_contOn.comp wc t
  · rintro _ ⟨v, hv, rfl⟩
    refine DifferentiableOn.congr (f := fun z => 2 * Real.pi / -Qc (fun i => w z i - conj (v i))) ?_ fun z hz => kpt_ip hv (t z hz)
    have e : ∀ i, DifferentiableOn ℂ (fun z => (w z i - conj (v i)) ^ 2) Ω := fun i => ((d i).sub_const _).pow 2
    have q : DifferentiableOn ℂ (fun z => Qc fun i => w z i - conj (v i)) Ω := by unfold Qc; exact (((e 0).sub (e 1)).sub (e 2)).sub (e 3)
    exact diff_div _ q.neg fun z hz => neg_ne_zero.2 (Qc_ne hv (t z hz))

/-! ### Vectors of points of the curved spaces -/

/-- The normalisation. -/
noncomputable def cn (N : ℝ) : ℝ := (√(8 * Real.pi ^ 3 * N))⁻¹

lemma cn_pos {N : ℝ} (h : 0 < N) : 0 < cn N := by have := Real.pi_pos; unfold cn; positivity

lemma cn_sq {N : ℝ} (h : 0 < N) : cn N * cn N * (8 * Real.pi ^ 3 * N) = 1 := by
  have := Real.pi_pos
  have p : 0 < 8 * Real.pi ^ 3 * N := by positivity
  have k := Real.mul_self_sqrt p.le
  have q := Real.sqrt_pos.2 p
  unfold cn; rw [← mul_inv, k, inv_mul_cancel₀ p.ne']

/-- The vector of a complex point. -/
noncomputable def kc (N : ℝ) (S : Space) (Z : Fin 5 → ℂ) : OneP := ((cn N : ℂ) * (lc S Z)⁻¹) • kpt (ch S Z)

variable {N : ℝ} {S : Space}

lemma ker_ne {V Z : Fin 5 → ℂ} (hV : Tube S V) (hZ : Tube S Z) : (S.sgn : ℂ) - formC S Z (cj V) ≠ 0 := fun h => by
  have u' : lc S (cj V) ≠ 0 := by rw [lc_cj]; exact (map_ne_zero _).2 (lc_ne hV)
  have k := ch_ker S hZ.1 (by rw [formC_cj, hV.1, sgn_conj]) (lc_ne hZ) u'
  rw [ch_cj, (sub_eq_zero.1 h).symm, sub_self, mul_zero] at k
  exact mul_ne_zero (mul_ne_zero (lc_ne hZ) u') (Qc_ne (ch_tube hV) (ch_tube hZ)) k

theorem kc_ip (hN : 0 < N) {V Z : Fin 5 → ℂ} (hV : Tube S V) (hZ : Tube S Z) : inner ℂ (kc N S V) (kc N S Z) = wight S (formC S Z (cj V)) / N := by
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have u' : conj (lc S V) ≠ 0 := (map_ne_zero _).2 (lc_ne hV)
  have k := ch_ker S hZ.1 (V := cj V) (by rw [formC_cj, hV.1, sgn_conj]) (lc_ne hZ) (by rw [lc_cj]; exact u')
  rw [lc_cj, ch_cj] at k
  have c : (cn N : ℂ) * cn N * (8 * Real.pi ^ 3 * N) = 1 := by exact_mod_cast cn_sq hN
  have q := Qc_ne (ch_tube hV) (ch_tube hZ)
  have d := ker_ne hV hZ
  have uz := lc_ne hZ
  unfold kc
  rw [inner_smul_left, inner_smul_right, kpt_ip (ch_tube hV) (ch_tube hZ), wight, map_mul, Complex.conj_ofReal, map_inv₀]
  change _ * (_ * (2 * Real.pi / -Qc (fun i => ch S Z i - cj (ch S V) i))) = _
  change Qc (fun i => ch S Z i - cj (ch S V) i) ≠ 0 at q
  generalize Qc (fun i => ch S Z i - cj (ch S V) i) = A at *
  generalize formC S Z (cj V) = b at *
  have e : A = -(2 * (S.sgn - b)) / (lc S Z * conj (lc S V)) := by rw [eq_div_iff (mul_ne_zero uz u')]; linear_combination k
  rw [e]
  field_simp
  linear_combination c

/-- The set of complex points. -/
abbrev Tp (S : Space) := {Z : Fin 5 → ℂ // Tube S Z}

lemma formC_cont : Continuous fun x : (Fin 5 → ℂ) × (Fin 5 → ℂ) => formC S x.1 (cj x.2) := by unfold formC cj; fun_prop

lemma wight_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ} (h : Continuous f) (n : ∀ x, (S.sgn : ℂ) - f x ≠ 0) : Continuous fun x => wight S (f x) / N := by
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have k : Continuous fun x => (8 * Real.pi ^ 2 * (S.sgn - f x) : ℂ) := continuous_const.mul (continuous_const.sub h)
  exact (cont_div 1 k fun x => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi0)) (n x)).div_const _

lemma ker_neT (x : Tp S × Tp S) : (S.sgn : ℂ) - formC S x.2.1 (cj x.1.1) ≠ 0 := by
  obtain ⟨⟨V, hV⟩, ⟨Z, hZ⟩⟩ := x
  exact ker_ne hV hZ

lemma ker_cont : Continuous fun x : Tp S × Tp S => wight S (formC S x.2.1 (cj x.1.1)) / N := by
  have a : Continuous fun x : Tp S × Tp S => x.2.1 := continuous_subtypeVal.comp continuous_snd
  have b : Continuous fun x : Tp S × Tp S => x.1.1 := continuous_subtypeVal.comp continuous_fst
  have c : Continuous fun x : Tp S × Tp S => formC S x.2.1 (cj x.1.1) :=
    Continuous.comp (g := fun y : (Fin 5 → ℂ) × (Fin 5 → ℂ) => formC S y.1 (cj y.2)) (f := fun x : Tp S × Tp S => (x.2.1, x.1.1)) formC_cont (Continuous.prodMk a b)
  exact wight_cont c ker_neT

lemma kc_cont (hN : 0 < N) : Continuous fun Z : Tp S => kc N S Z.1 := by
  refine cont_of_ip ?_
  simp only [fun x : Tp S × Tp S => kc_ip hN x.1.2 x.2.2]
  exact ker_cont

lemma kc_hc {w : Fin 4 → ℂ} (h : el S w ≠ 0) : kc N S (hc S w) = ((cn N : ℂ) * el S w) • kpt w := by
  unfold kc; rw [ch_hc h, lc_hc, inv_inv]

/-- Only zero is orthogonal to the vectors of all points. -/
lemma kc_orth (hN : 0 < N) {ψ : OneP} (h : ∀ Z, Tube S Z → inner ℂ (kc N S Z) ψ = 0) : ψ = 0 := by
  have c0 : (cn N : ℂ) ≠ 0 := by exact_mod_cast (cn_pos hN).ne'
  have a : ∀ w, Tb w → el S w ≠ 0 → inner ℂ (kpt w) ψ = 0 := fun w t e => by
    have := h _ (hc_tube t e)
    rw [kc_hc e, inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (mul_ne_zero c0 e))
  refine kpt_total fun w t => ?_
  cases S
  · refine a w t (neg_ne_zero.2 fun k => ?_)
    unfold Tb at t; rw [k] at t; exact absurd t (not_lt.2 (norm_nonneg _))
  · set W : ℝ → Fin 4 → ℂ := fun s => ![w 0, w 1, w 2, w 3 + s] with hW
    have tW : ∀ s, Tb (W s) := fun s => by
      have : spi (W s) = spi w := by ext i; fin_cases i <;> simp [spi, sp, hW]
      unfold Tb; rw [this]; exact t
    have c : Continuous fun s : ℝ => (⟨W s, tW s⟩ : {w // Tb w}) := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i <;> simp only [hW] <;> simp <;> fun_prop
    have cc : Continuous fun s : ℝ => inner ℂ (kpt (W s)) ψ := (kpt_cont.comp c).inner continuous_const
    have W0 : W 0 = w := by funext i; fin_cases i <;> simp [hW]
    have l : Tendsto (fun s : ℝ => inner ℂ (kpt (W s)) ψ) (𝓝[≠] 0) (𝓝 (inner ℂ (kpt w) ψ)) := by
      have := cc.tendsto 0
      rw [W0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
    have ev : ∀ᶠ s : ℝ in 𝓝[≠] 0, w 3 + s ≠ 0 := by
      by_cases k : w 3 = 0
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [k, zero_add]; exact_mod_cast hs
      · have : Tendsto (fun s : ℝ => w 3 + s) (𝓝 0) (𝓝 (w 3)) := by
          have := (by fun_prop : Continuous fun s : ℝ => w 3 + s).tendsto 0
          simpa using this
        exact (this.eventually_ne k).filter_mono nhdsWithin_le_nhds
    filter_upwards [ev] with s hs
    exact (a (W s) (tW s) hs).symm

theorem kc_total (hN : 0 < N) : Dense (Submodule.span ℂ (kc N S '' {Z | Tube S Z}) : Set OneP) :=
  dense_of_orth fun _ h => kc_orth hN fun Z hZ => h _ ⟨Z, hZ, rfl⟩

/-- Holomorphic dependence on the point. -/
theorem kc_holo (ψ : OneP) {Ω : Set ℂ} (o : IsOpen Ω) {Z : ℂ → Fin 5 → ℂ} (t : ∀ z ∈ Ω, Tube S (Z z)) (d : ∀ i, DifferentiableOn ℂ (fun z => Z z i) Ω) :
    DifferentiableOn ℂ (fun z => inner ℂ ψ (kc N S (Z z))) Ω := by
  have h0 := d 0; have h1 := d 1; have h2 := d 2; have h3 := d 3; have h4 := d 4
  have dl : DifferentiableOn ℂ (fun z => lc S (Z z)) Ω := by
    cases S
    · exact h0.add h4
    · exact h3.add h4
  have dc : ∀ i, DifferentiableOn ℂ (fun z => ch S (Z z) i) Ω := fun i => by
    have n : ∀ z ∈ Ω, lc S (Z z) ≠ 0 := fun z hz => lc_ne (t z hz)
    have q : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω → DifferentiableOn ℂ (fun z => f z / lc S (Z z)) Ω := fun h => DifferentiableOn.div h dl n
    cases S
    · have a : ∀ z, ch .dS (Z z) i = (![-1, Z z 1, Z z 2, Z z 3] : Fin 4 → ℂ) i / lc .dS (Z z) := fun z => by fin_cases i <;> simp [ch]
      simp only [a]
      refine q ?_
      fin_cases i
      exacts [differentiableOn_const _, h1, h2, h3]
    · have a : ∀ z, ch .adS (Z z) i = (![Z z 0, Z z 1, Z z 2, 1] : Fin 4 → ℂ) i / lc .adS (Z z) := fun z => by fin_cases i <;> simp [ch]
      simp only [a]
      refine q ?_
      fin_cases i
      exacts [h0, h1, h2, differentiableOn_const _]
  have k := kpt_holo ψ o (fun z hz => ch_tube (t z hz)) dc
  have c : DifferentiableOn ℂ (fun z => (cn N : ℂ) * (lc S (Z z))⁻¹) Ω := (dl.inv fun z hz => lc_ne (t z hz)).const_mul _
  refine (c.mul k).congr fun z _ => ?_
  unfold kc; exact inner_smul_right _ _ _

/-! ### The unitary representation -/

/-- The two-point function as a kernel. -/
noncomputable def KT (N : ℝ) (S : Space) : Matrix (Tp S) (Tp S) ℂ := .of fun V Z => wight S (formC S Z.1 (cj V.1)) / N

lemma kc_rep (hN : 0 < N) : Rep (KT N S) OneP fun Z : Tp S => kc N S Z.1 where
  ip V Z := kc_ip hN V.2 Z.2
  dense := by
    refine (kc_total (S := S) hN).mono ?_
    rw [← LinearMap.coe_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨Finsupp.single ⟨Z, hZ⟩ 1, by simp⟩

/-- The action of `Λ` on the points. -/
noncomputable def mvT (S : Space) (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Z : Tp S) : Tp S := open Classical in if h : Isom S Λ then ⟨mv Λ Z.1, iso_tube h Z.2⟩ else Z

/-- The unitary operator of an isometry. -/
noncomputable def US (N : ℝ) (S : Space) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : OneP →L[ℂ] OneP := op (fun Z : Tp S => kc N S Z.1) (mvT S Λ)

variable {Λ M : Matrix (Fin 5) (Fin 5) ℝ}

lemma mv_cj (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Z) : cj (mv Λ Z) = mv Λ (cj Z) := by
  funext i; simp [cj, mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

lemma mvT_val (h : Isom S Λ) (Z : Tp S) : (mvT S Λ Z).1 = mv Λ Z.1 := by unfold mvT; rw [dite_eq_left h]

lemma mvT_sym (h : Isom S Λ) (V Z : Tp S) : KT N S (mvT S Λ V) (mvT S Λ Z) = KT N S V Z := by
  simp only [KT, Matrix.of_apply, mvT_val h, mv_cj, iso_formC h]

theorem US_kc (hN : 0 < N) (h : Isom S Λ) {Z : Fin 5 → ℂ} (hZ : Tube S Z) : US N S Λ (kc N S Z) = kc N S (mv Λ Z) := by
  have R := kc_rep (S := S) hN
  have := R.op_v (R.contr_sym (mvT_sym h)) ⟨Z, hZ⟩
  rw [mvT_val h] at this; exact this

theorem US_iso (hN : 0 < N) (h : Isom S Λ) (χ ψ : OneP) : inner ℂ (US N S Λ χ) (US N S Λ ψ) = inner ℂ χ ψ := (kc_rep hN).op_inner (mvT_sym h) χ ψ

lemma US_le (hN : 0 < N) (h : Isom S Λ) (ψ : OneP) : ‖US N S Λ ψ‖ ≤ ‖ψ‖ := (kc_rep hN).op_norm ((kc_rep hN).contr_sym (mvT_sym h)) ψ

/-- Two operators that agree on the vectors of points are equal. -/
lemma kc_ext (hN : 0 < N) {A B : OneP →L[ℂ] OneP} (h : ∀ Z, Tube S Z → A (kc N S Z) = B (kc N S Z)) : A = B := (kc_rep hN).ext fun Z => h Z.1 Z.2

lemma gm_mul (S : Space) : gm S * gm S = 1 := by
  rw [gm, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1
  funext i; cases S <;> fin_cases i <;> simp [Space.sgn]

/-- The image of a point of the domain shows the direction of time. -/
lemma isom_of (h : Λᵀ * gm S * Λ = gm S) (t : ∀ Z, Tube S Z → Tube S (mv Λ Z)) : Isom S Λ := by
  refine ⟨h, ?_⟩
  cases S
  · have z : Tube .dS ![Complex.I, 0, 0, 0, 0] := ⟨by simp [formC, Space.sgn], by simp [form, Space.sgn], by simp⟩
    have := (t _ z).2.2
    simpa [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using this
  · set Z : Fin 5 → ℂ := fun i => ((![0, 0, 0, 0, 5 / 4] : Fin 5 → ℝ) i : ℂ) + ((![3 / 4, 0, 0, 0, 0] : Fin 5 → ℝ) i : ℂ) * Complex.I with hZ
    have r1 : rp Z = ![0, 0, 0, 0, 5 / 4] := by funext i; simp [rp, hZ]
    have r2 : ip Z = ![3 / 4, 0, 0, 0, 0] := by funext i; simp [ip, hZ]
    have z : Tube .adS Z := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [formC, Space.sgn, hZ, Matrix.cons_val]; push_cast; linear_combination (-(9 / 16) : ℂ) * Complex.I_sq
      · change form .adS (ip Z) (ip Z) < 0
        rw [r2]; simp [form, Space.sgn]
      · change 0 < (Z 0 * conj (Z 4)).im
        rw [im_mul_conj]
        change 0 < ip Z 0 * rp Z 4 - rp Z 0 * ip Z 4
        rw [r1, r2]; simp
    have k : 0 < (mv Λ Z 0 * conj (mv Λ Z 4)).im := (t _ z).2.2
    rw [im_mul_conj] at k
    change 0 < ip (mv Λ Z) 0 * rp (mv Λ Z) 4 - rp (mv Λ Z) 0 * ip (mv Λ Z) 4 at k
    rw [mv_ip, mv_rp, r1, r2] at k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] at k
    change 0 < Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0
    nlinarith

lemma isom_one : Isom S 1 := isom_of (by simp) fun Z h => by rwa [mv_one]

lemma isom_mul (h : Isom S Λ) (k : Isom S M) : Isom S (Λ * M) := isom_of (by
    calc (Λ * M)ᵀ * gm S * (Λ * M) = Mᵀ * (Λᵀ * gm S * Λ) * M := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = gm S := by rw [h.1, k.1]) fun Z z => by
  rw [mv_mul]; exact iso_tube h (iso_tube k z)

theorem US_mul (hN : 0 < N) (h : Isom S Λ) (k : Isom S M) : US N S Λ * US N S M = US N S (Λ * M) := kc_ext (S := S) hN fun Z z => by
  change US N S Λ (US N S M _) = _
  rw [US_kc hN k z, US_kc hN h (iso_tube k z), US_kc hN (isom_mul h k) z, mv_mul]

theorem US_one (hN : 0 < N) : US N S 1 = 1 := kc_ext (S := S) hN fun Z z => by rw [US_kc hN isom_one z, mv_one]; rfl

theorem US_cont (hN : 0 < N) (ψ : OneP) : Continuous fun Λ : {Λ // Isom S Λ} => US N S Λ.1 ψ := continuous_iff_continuousAt.2 fun Λ => by
  refine strong_tot (kc_total (S := S) hN) (fun Λ => US_le hN Λ.2) (US_le hN Λ.2) ?_ ψ
  rintro _ ⟨Z, z, rfl⟩
  have e : ∀ Λ : {Λ // Isom S Λ}, US N S Λ.1 (kc N S Z) = kc N S (mv Λ.1 Z) := fun Λ => US_kc hN Λ.2 z
  simp only [e]
  have c : Continuous fun Λ : {Λ // Isom S Λ} => (⟨mv Λ.1 Z, iso_tube Λ.2 z⟩ : Tp S) := by
    refine Continuous.subtype_mk ?_ _
    unfold mv
    exact ((continuous_subtypeVal (p := Isom S)).matrix_map Complex.continuous_ofReal).matrix_mulVec continuous_const
  exact ((kc_cont hN).comp c).tendsto Λ

end DSTriviality.Mink
