import DSTriviality.IsingBond
import DSTriviality.GaussLimit
import DSTriviality.IsingNewman

/-!
# Infinite-volume states of the Ising bond model

The configuration space is `ℤ⁴ → [-1, 1]`; in a finite volume the spins outside are set to `0`.  A *state* is any limit in law of the finite-volume laws
along boxes (`IsState`).  States exist by compactness (`exists_state`), and their two- and four-point functions are those of
`IsingBond.lean` (`state_two`, `state_four`).  For a summable weight `w`, `fld w σ = ∑ w_x σ_x`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos gInf gV g4Inf g4V ising ising_law)
open PhiFour (pair)

/-- Configurations. -/
abbrev Conf := Z4 → Set.Icc (-1 : ℝ) 1

lemma sg_mem (s : ZMod 2) : sg s ∈ Set.Icc (-1 : ℝ) 1 := by unfold sg; split_ifs <;> norm_num

/-- A configuration in `V`, extended by `0`. -/
noncomputable def ext (V : Finset Z4) (s : V → ZMod 2) : Conf := fun x => if h : x ∈ V then ⟨sg (s ⟨x, h⟩), sg_mem _⟩ else ⟨0, by norm_num⟩

lemma ext_in {V : Finset Z4} (s : V → ZMod 2) (x : V) : ((ext V s x : Set.Icc (-1 : ℝ) 1) : ℝ) = sg (s x) := by simp [ext]

lemma ext_out {V : Finset Z4} (s : V → ZMod 2) {x : Z4} (h : x ∉ V) : ((ext V s x : Set.Icc (-1 : ℝ) 1) : ℝ) = 0 := by simp [ext, h]

variable (J : ℝ≥0) (t a : ℝ)

/-- The weight of a configuration. -/
noncomputable def wt (V : Finset Z4) (s : V → ZMod 2) : ℝ := Real.exp (pair (fun x y : V => bond J t a x y) fun x => sg (s x))

noncomputable def pt (V : Finset Z4) : ℝ := ∑ s, wt J t a V s

lemma pt_pos (V : Finset Z4) : 0 < pt J t a V := LeeYang.part_ising_pos fun x y : V => bond J t a x y

/-- The law in the finite volume `V` with free boundary. -/
noncomputable def lawM (V : Finset Z4) : Measure Conf := ∑ s : V → ZMod 2, ENNReal.ofReal (wt J t a V s / pt J t a V) • Measure.dirac (ext V s)

lemma wt_nonneg (V : Finset Z4) (s : V → ZMod 2) : 0 ≤ wt J t a V s / pt J t a V := div_nonneg (Real.exp_pos _).le (pt_pos J t a V).le

instance (V : Finset Z4) : IsProbabilityMeasure (lawM J t a V) := ⟨by
  unfold lawM
  rw [sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => wt_nonneg J t a V s, ← sum_div]
  change ENNReal.ofReal (pt J t a V / pt J t a V) = 1
  rw [div_self (pt_pos J t a V).ne', ENNReal.ofReal_one]⟩

noncomputable def law (V : Finset Z4) : ProbabilityMeasure Conf := ⟨lawM J t a V, inferInstance⟩

lemma law_int (V : Finset Z4) (F : Conf → ℝ) : ∫ σ, F σ ∂(law J t a V : Measure Conf) = (∑ s, F (ext V s) * wt J t a V s) / pt J t a V := by
  change ∫ σ, F σ ∂lawM J t a V = _
  unfold lawM
  rw [integral_finsetSum_measure fun s _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (wt_nonneg J t a V s), smul_eq_mul]; ring

/-- Averages of the finite-volume law. -/
lemma law_ev (V : Finset Z4) {F : Conf → ℝ} {f : (V → ℝ) → ℝ} (hf : Measurable f) (h : ∀ s : V → ZMod 2, F (ext V s) = f fun x => sg (s x)) :
    ∫ σ, F σ ∂(law J t a V : Measure Conf) = Spin.ev (ising 1) (fun x y : V => bond J t a x y) f := by
  rw [law_int, LeeYang.ev_sum (fun x y : V => bond J t a x y) hf]
  simp only [h]; rfl

/-- A state: a limit in law of the finite-volume laws along boxes. -/
def IsState (μ : ProbabilityMeasure Conf) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun k => law J t a (zb (m k))) atTop (𝓝 μ)

theorem exists_state : ∃ μ, IsState J t a μ := by
  obtain ⟨μ, φ, hφ, h⟩ := CompactSpace.tendsto_subseq fun n => law J t a (zb n)
  exact ⟨μ, φ, hφ.tendsto_atTop, h⟩

variable {J t a} {μ : ProbabilityMeasure Conf}

lemma cont_int (F : Conf → ℝ) (hF : Continuous F) (ν : Measure Conf) [IsFiniteMeasure ν] : Integrable F ν :=
  (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩).integrable ν

lemma cont_lim {ν : ℕ → ProbabilityMeasure Conf} (h : Tendsto ν atTop (𝓝 μ)) {F : Conf → ℝ} (hF : Continuous F) :
    Tendsto (fun k => ∫ σ, F σ ∂(ν k : Measure Conf)) atTop (𝓝 (∫ σ, F σ ∂(μ : Measure Conf))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

lemma state_two (ht : 0 ≤ t) (h : IsState J t a μ) (x y : Z4) : ∫ σ, (σ x : ℝ) * σ y ∂(μ : Measure Conf) = (isG J t a x y).toReal := by
  obtain ⟨m, hm, L⟩ := h
  have l1 := cont_lim L (F := fun σ => (σ x : ℝ) * σ y) (by fun_prop)
  have l2 := (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a) ht x y))).comp ((isG_lim ht x y).comp hm)
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hm.eventually (eventually_ge_atTop (nrm x)), hm.eventually (eventually_ge_atTop (nrm y))] with k h1 h2
  have vx : x ∈ zb (m k) := mem_zb.2 h1
  have vy : y ∈ zb (m k) := mem_zb.2 h2
  rw [law_ev J t a (zb (m k)) (f := fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩) (by fun_prop) fun s => by rw [ext_in s ⟨x, vx⟩, ext_in s ⟨y, vy⟩]]
  have e : gV (ising 1) (bond J t a) (zb (m k)) x y = Spin.ev (ising 1) (fun u v : zb (m k) => bond J t a u v) fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ := by
    unfold gV; rw [dite_eq_left ⟨vx, vy⟩]; rfl
  rw [← e]
  exact ENNReal.toReal_ofReal (Spin.gV_nonneg (ising_law 1) (bond_nonneg ht) _ _ _)

lemma state_four (ht : 0 ≤ t) (h : IsState J t a μ) (x y z w : Z4) :
    ∫ σ, (σ x : ℝ) * σ y * (σ z * σ w) ∂(μ : Measure Conf) = (g4Inf (ising 1) (bond J t a) x y z w).toReal := by
  obtain ⟨m, hm, L⟩ := h
  have l1 := cont_lim L (F := fun σ => (σ x : ℝ) * σ y * (σ z * σ w)) (by fun_prop)
  have T : g4Inf (ising 1) (bond J t a) x y z w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun V => g4V_le_one (J := J) (a := a) ht V x y z w)
  have l2 := (ENNReal.tendsto_toReal T).comp ((is4_lim ht x y z w).comp hm)
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hm.eventually (eventually_ge_atTop (nrm x)), hm.eventually (eventually_ge_atTop (nrm y)),
    hm.eventually (eventually_ge_atTop (nrm z)), hm.eventually (eventually_ge_atTop (nrm w))] with k h1 h2 h3 h4
  have vx : x ∈ zb (m k) := mem_zb.2 h1
  have vy : y ∈ zb (m k) := mem_zb.2 h2
  have vz : z ∈ zb (m k) := mem_zb.2 h3
  have vw : w ∈ zb (m k) := mem_zb.2 h4
  rw [law_ev J t a (zb (m k)) (f := fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ * (φ ⟨z, vz⟩ * φ ⟨w, vw⟩)) (by fun_prop) fun s => by
    rw [ext_in s ⟨x, vx⟩, ext_in s ⟨y, vy⟩, ext_in s ⟨z, vz⟩, ext_in s ⟨w, vw⟩]]
  have e : g4V (ising 1) (bond J t a) (zb (m k)) x y z w
      = Spin.ev (ising 1) (fun u v : zb (m k) => bond J t a u v) fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ * (φ ⟨z, vz⟩ * φ ⟨w, vw⟩) := by
    unfold g4V; rw [dite_eq_left ⟨⟨vx, vy⟩, vz, vw⟩]; rfl
  rw [← e]
  refine ENNReal.toReal_ofReal ?_
  rw [e]
  exact Spin.G4_nonneg (ι := zb (m k)) (ising_law 1) (fun u v => bond_nonneg ht _ _) _ _ _ _

/-- `σ ↦ -σ`. -/
def flipC (σ : Conf) : Conf := fun x => ⟨-(σ x : ℝ), by have := (σ x).2; constructor <;> linarith [this.1, this.2]⟩

lemma flipC_cont : Continuous flipC := by unfold flipC; fun_prop

/-- States are symmetric. -/
lemma state_sym (h : IsState J t a μ) : (μ : Measure Conf).map flipC = μ := by
  have : IsProbabilityMeasure ((μ : Measure Conf).map flipC) := (Measure.isProbabilityMeasure_map_iff flipC_cont.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map flipC_cont.measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  obtain ⟨m, hm, L⟩ := h
  refine tendsto_nhds_unique (cont_lim L (F.continuous.comp flipC_cont)) ((cont_lim L F.continuous).congr fun k => ?_)
  set V := zb (m k)
  rw [law_int, law_int]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1 : V → ZMod 2))]
  refine sum_congr rfl fun s _ => ?_
  have n : ∀ b : ZMod 2, sg (b + 1) = -sg b := fun b => by
    have : b = 0 ∨ b = 1 := by revert b; decide
    rcases this with rfl | rfl
    · simp [sg]
    · have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this]; simp [sg]
  have e1 : ext V (Equiv.addRight (1 : V → ZMod 2) s) = flipC (ext V s) := by
    ext x
    by_cases hx : x ∈ V
    · rw [ext_in _ ⟨x, hx⟩]
      change _ = -((ext V s x : Set.Icc (-1 : ℝ) 1) : ℝ)
      rw [ext_in s ⟨x, hx⟩]; exact n _
    · rw [ext_out _ hx]
      change _ = -((ext V s x : Set.Icc (-1 : ℝ) 1) : ℝ)
      rw [ext_out _ hx, neg_zero]
  have e2 : wt J t a V (Equiv.addRight (1 : V → ZMod 2) s) = wt J t a V s := by
    unfold wt pair
    congr 2
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    change _ * sg (s x + 1) * sg (s y + 1) = _
    rw [n, n]; ring
  rw [e1, e2]

/-! ### Linear functions of the field -/

/-- `∑ w_x σ_x`. -/
noncomputable def fld (w : Z4 → ℝ) (σ : Conf) : ℝ := ∑' x, w x * σ x

variable {w : Z4 → ℝ}

lemma fld_bd (σ : Conf) (x : Z4) : ‖w x * σ x‖ ≤ |w x| := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 (σ x).2)

lemma fld_sum (hw : Summable w) (σ : Conf) : Summable fun x => w x * (σ x : ℝ) := Summable.of_norm_bounded hw.abs (fld_bd σ)

lemma fld_cont (hw : Summable w) : Continuous (fld w) := continuous_tsum (fun x => by fun_prop) hw.abs fun x σ => fld_bd σ x

lemma fld_abs (hw : Summable w) (σ : Conf) : |fld w σ| ≤ ∑' x, |w x| := tsum_of_norm_bounded hw.abs.hasSum (fld_bd σ)

lemma fld_add {v : Z4 → ℝ} (hw : Summable w) (hv : Summable v) (p q : ℝ) (σ : Conf) :
    fld (fun x => p * w x + q * v x) σ = p * fld w σ + q * fld v σ := by
  unfold fld
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((fld_sum hw σ).mul_left p).tsum_add ((fld_sum hv σ).mul_left q)]
  exact tsum_congr fun x => by ring

lemma fld_flip (σ : Conf) : fld w (flipC σ) = -fld w σ := by
  unfold fld
  rw [← tsum_neg]
  refine tsum_congr fun x => ?_
  change w x * -(σ x : ℝ) = _
  ring

lemma fld_ext (V : Finset Z4) (s : V → ZMod 2) : fld w (ext V s) = ∑ x : V, w x * sg (s x) := by
  unfold fld
  rw [tsum_eq_sum (s := V) fun x hx => by rw [ext_out _ hx, mul_zero], ← sum_coe_sort V]
  exact sum_congr rfl fun x _ => by rw [ext_in]

/-- **Newman's inequalities in infinite volume.** -/
theorem state_newman (ht : 0 ≤ t) (h : IsState J t a μ) (hw : Summable w) (w0 : ∀ x, 0 ≤ w x) :
    (∫ σ, fld w σ ^ 2 ∂(μ : Measure Conf)) / 2 - (3 * (∫ σ, fld w σ ^ 2 ∂(μ : Measure Conf)) ^ 2 - ∫ σ, fld w σ ^ 4 ∂(μ : Measure Conf)) / 24
      ≤ Real.log (∫ σ, Real.exp (fld w σ) ∂(μ : Measure Conf))
    ∧ Real.log (∫ σ, Real.exp (fld w σ) ∂(μ : Measure Conf)) ≤ (∫ σ, fld w σ ^ 2 ∂(μ : Measure Conf)) / 2 := by
  obtain ⟨m, hm, L⟩ := h
  have c := fld_cont hw
  have l2 := cont_lim L (c.pow 2)
  have l4 := cont_lim L (c.pow 4)
  have le := cont_lim L c.rexp
  have ep : 0 < ∫ σ, Real.exp (fld w σ) ∂(μ : Measure Conf) := integral_exp_pos (cont_int _ c.rexp _)
  have ll := le.log ep.ne'
  have N : ∀ k, (∫ σ, fld w σ ^ 2 ∂(law J t a (zb (m k)) : Measure Conf)) / 2 - (3 * (∫ σ, fld w σ ^ 2 ∂(law J t a (zb (m k)) : Measure Conf)) ^ 2
        - ∫ σ, fld w σ ^ 4 ∂(law J t a (zb (m k)) : Measure Conf)) / 24 ≤ Real.log (∫ σ, Real.exp (fld w σ) ∂(law J t a (zb (m k)) : Measure Conf))
      ∧ Real.log (∫ σ, Real.exp (fld w σ) ∂(law J t a (zb (m k)) : Measure Conf)) ≤ (∫ σ, fld w σ ^ 2 ∂(law J t a (zb (m k)) : Measure Conf)) / 2 := fun k => by
    have n := LeeYang.ising_newman (K := fun x y : zb (m k) => bond J t a x y) (fun x y => bond_nonneg ht _ _) (fun x y => bond_symm _ _)
      (c := fun x => w x) (fun x => w0 x) 1
    rw [law_ev J t a (zb (m k)) (f := fun φ => (∑ x : zb (m k), w x * φ x) ^ 2) (by fun_prop) fun s => by rw [fld_ext],
      law_ev J t a (zb (m k)) (f := fun φ => (∑ x : zb (m k), w x * φ x) ^ 4) (by fun_prop) fun s => by rw [fld_ext],
      law_ev J t a (zb (m k)) (f := fun φ => Real.exp (1 * ∑ x : zb (m k), w x * φ x)) (by fun_prop) fun s => by rw [fld_ext, one_mul]]
    simpa only [one_pow, mul_one] using n
  exact ⟨le_of_tendsto_of_tendsto' ((l2.div_const 2).sub ((((l2.pow 2).const_mul 3).sub l4).div_const 24)) ll fun k => (N k).1,
    le_of_tendsto_of_tendsto' ll (l2.div_const 2) fun k => (N k).2⟩

/-! ### Moments -/

lemma zb_top : Tendsto zb atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ h => zb_mono h) fun x => ⟨nrm x, mem_zb.2 le_rfl⟩

/-- Moments of the field are limits of finite sums. -/
lemma mom_lim (hw : Summable w) (n : ℕ) (ν : ProbabilityMeasure Conf) :
    Tendsto (fun N => ∫ σ, (∑ x ∈ zb N, w x * (σ x : ℝ)) ^ n ∂(ν : Measure Conf)) atTop (𝓝 (∫ σ, fld w σ ^ n ∂(ν : Measure Conf))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (∑' x, |w x|) ^ n) (fun N => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
    (fun N => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => ?_)
  · rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) n
    exact (sum_le_sum fun x _ => fld_bd σ x).trans (hw.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
  · exact (((fld_sum hw σ).hasSum.comp zb_top).pow n)

lemma two_fin (ht : 0 ≤ t) (h : IsState J t a μ) (V : Finset Z4) (w v : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) * (∑ x ∈ V, v x * (σ x : ℝ)) ∂(μ : Measure Conf) = ∑ x ∈ V, ∑ y ∈ V, w x * v y * (isG J t a x y).toReal := by
  simp only [sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun y _ => ?_
  rw [← state_two ht h, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; ring)

lemma four_fin (ht : 0 ≤ t) (h : IsState J t a μ) (V : Finset Z4) (w : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 4 ∂(μ : Measure Conf)
      = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (g4Inf (ising 1) (bond J t a) x y z u).toReal := by
  have e : ∀ σ : Conf, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 4 = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * ((σ x : ℝ) * σ y * (σ z * σ u)) := fun σ => by
    rw [show ∀ r : ℝ, r ^ 4 = (r * r) * (r * r) from fun r => by ring, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun u _ => cont_int _ (by fun_prop) _]
  refine sum_congr rfl fun u _ => ?_
  rw [← state_four ht h, integral_const_mul]

/-- `3 s² - f` is at most the sum of `-U₄`, for a nonnegative weight. -/
lemma cum_fin (ht : 0 ≤ t) (h : IsState J t a μ) (V : Finset Z4) (w0 : ∀ x, 0 ≤ w x) :
    3 * (∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf)) ^ 2 - ∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 4 ∂(μ : Measure Conf)
      ≤ ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (isU J t a x y z u).toReal := by
  set g : Z4 → Z4 → ℝ := fun x y => (isG J t a x y).toReal with hg
  have s2 : ∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf) = ∑ x ∈ V, ∑ y ∈ V, w x * w y * g x y := by
    rw [← two_fin ht h]; simp only [sq]
  set s := ∑ x ∈ V, ∑ y ∈ V, w x * w y * g x y with hs
  have q1 : s ^ 2 = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (g x y * g z u) := by
    rw [sq, hs]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  have q2 : s ^ 2 = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (g x z * g y u) := by
    rw [q1]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  have q3 : s ^ 2 = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (g x u * g y z) := by
    rw [q2]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  rw [s2, four_fin ht h, show 3 * s ^ 2 = s ^ 2 + s ^ 2 + s ^ 2 by ring]
  nth_rewrite 1 [q1]
  nth_rewrite 1 [q2]
  rw [q3]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun u _ => ?_
  rw [← mul_add, ← mul_add, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by have := w0 x; have := w0 y; have := w0 z; have := w0 u; positivity)
  have T := fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a) ht x y)
  have m := fun x y z u => ENNReal.mul_ne_top (T x y) (T z u)
  have T4 : g4Inf (ising 1) (bond J t a) x y z u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun V => g4V_le_one (J := J) (a := a) ht V x y z u)
  have k := ENNReal.le_toReal_sub (a := isG J t a x y * isG J t a z u + isG J t a x z * isG J t a y u + isG J t a x u * isG J t a y z) T4
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨m _ _ _ _, m _ _ _ _⟩) (m _ _ _ _), ENNReal.toReal_add (m _ _ _ _) (m _ _ _ _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at k
  exact k

end DSTriviality.Current
