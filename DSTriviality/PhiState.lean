import DSTriviality.PhiBond
import DSTriviality.IsingGauss

/-!
# Infinite-volume states of the `φ⁴` models

The spins are real numbers, so compactness is replaced by the bound `⟨exp(h φ_x)⟩ ≤ exp(h² M / 2)`, uniform in the volume (`SubG`, `law_sub`).
A *state* is a limit in law of the finite-volume laws along boxes, with the spins outside set to `0` (`IsState`).  `exists_state`: states exist.  `state_two`, `state_four`: their two-
and four-point functions are `phG` and the four-point function in infinite volume.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om Om_pos gInf gV g4Inf g4V Tm)
open PhiFour (pair nsq)

/-- Configurations. -/
abbrev Cfg := Z4 → ℝ

/-- A configuration in `V`, extended by `0`. -/
noncomputable def ext (V : Finset Z4) (φ : V → ℝ) : Cfg := fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0

lemma ext_in {V : Finset Z4} (φ : V → ℝ) (x : V) : ext V φ x = φ x := by simp [ext]

lemma ext_out {V : Finset Z4} (φ : V → ℝ) {x : Z4} (h : x ∉ V) : ext V φ x = 0 := by simp [ext, h]

lemma ext_meas (V : Finset Z4) : Measurable (ext V) := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold ext
  by_cases h : x ∈ V
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

variable (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ)

/-- The normalising constant. -/
noncomputable def Zf (V : Finset Z4) : ℝ := ∫ φ, Real.exp (pair (fun x y : V => cp J t a x y) φ) ∂Spin.free V (nphi l mu)

/-- The law in the finite volume `V` with free boundary, on configurations in `V`. -/
noncomputable def gib (V : Finset Z4) : Measure (V → ℝ) :=
  (Spin.free V (nphi l mu)).withDensity fun φ => ENNReal.ofReal (Real.exp (pair (fun x y : V => cp J t a x y) φ) / Zf l mu J t a V)

/-- The same with the spins outside set to `0`. -/
noncomputable def lawM (V : Finset Z4) : Measure Cfg := (gib l mu J t a V).map (ext V)

variable {l mu J t a}

lemma Zf_pos (hl : 0 < l) (V : Finset Z4) : 0 < Zf l mu J t a V := Spin.Z_pos (nphi_law hl) _

lemma gib_dens_meas (V : Finset Z4) : Measurable fun φ : V → ℝ => ENNReal.ofReal (Real.exp (pair (fun x y : V => cp J t a x y) φ) / Zf l mu J t a V) :=
  ((PhiFour.measurable_pair _).exp.div_const _).ennreal_ofReal

lemma gib_prob (hl : 0 < l) (V : Finset Z4) : IsProbabilityMeasure (gib l mu J t a V) := ⟨by
  have p := Zf_pos (mu := mu) (J := J) (t := t) (a := a) hl V
  have i := Tm.int (Spin.nsq_int (nphi_law (mu := mu) hl)) (Spin.tm_exp (ι := V) fun x y : V => cp J t a x y)
  unfold gib
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (ae_of_all _ fun s => div_nonneg (Real.exp_pos _).le p.le), integral_div]
  change ENNReal.ofReal (Zf l mu J t a V / Zf l mu J t a V) = 1
  rw [div_self p.ne', ENNReal.ofReal_one]⟩

lemma lawM_prob (hl : 0 < l) (V : Finset Z4) : IsProbabilityMeasure (lawM l mu J t a V) :=
  have := gib_prob (mu := mu) (J := J) (t := t) (a := a) hl V
  (Measure.isProbabilityMeasure_map_iff (ext_meas V).aemeasurable).2 inferInstance

/-- The finite-volume law. -/
noncomputable def law (mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) (hl : 0 < l) (V : Finset Z4) : ProbabilityMeasure Cfg := ⟨lawM l mu J t a V, lawM_prob hl V⟩

/-- Averages of the finite-volume law. -/
lemma law_ev (hl : 0 < l) (V : Finset Z4) {F : Cfg → ℝ} {f : (V → ℝ) → ℝ} (hF : Measurable F) (h : ∀ φ : V → ℝ, F (ext V φ) = f φ) :
    ∫ σ, F σ ∂(law mu J t a hl V : Measure Cfg) = Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) f := by
  have p := Zf_pos (mu := mu) (J := J) (t := t) (a := a) hl V
  change ∫ σ, F σ ∂(gib l mu J t a V).map (ext V) = _
  rw [integral_map (ext_meas V).aemeasurable hF.aestronglyMeasurable]
  simp only [h]
  unfold gib
  rw [integral_withDensity_eq_integral_toReal_smul (gib_dens_meas V) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold Spin.ev
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]
  unfold Zf; ring

lemma law_int (hl : 0 < l) (V : Finset Z4) {F : Cfg → ℝ} (hF : Measurable F) (h : Tm nsq fun φ : V → ℝ => F (ext V φ)) : Integrable F (law mu J t a hl V : Measure Cfg) := by
  have p := Zf_pos (mu := mu) (J := J) (t := t) (a := a) hl V
  change Integrable F ((gib l mu J t a V).map (ext V))
  rw [integrable_map_measure hF.aestronglyMeasurable (ext_meas V).aemeasurable]
  unfold gib
  rw [integrable_withDensity_iff_integrable_smul' (gib_dens_meas V) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((Spin.ev_int (nphi_law (mu := mu) hl) (fun x y : V => cp J t a x y) h).div_const (Zf l mu J t a V)).congr (ae_of_all _ fun φ => ?_)
  dsimp only [Function.comp]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]; ring

/-- `φ ↦ -φ` does not change averages. -/
lemma ev_neg (hl : 0 < l) (V : Finset Z4) (f : (V → ℝ) → ℝ) :
    Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) (fun φ => f (-φ)) = Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) f := by
  have L := nphi_law (mu := mu) hl
  have := L.fin
  have m : MeasurePreserving (fun φ : V → ℝ => fun x => -φ x) (Spin.free V (nphi l mu)) (Spin.free V (nphi l mu)) := measurePreserving_pi _ _ fun _ => L.even
  have me : MeasurableEmbedding (fun φ : V → ℝ => fun x => -φ x) := (MeasurableEquiv.neg (V → ℝ)).measurableEmbedding
  unfold Spin.ev
  congr 1
  rw [← m.integral_comp me fun φ => f φ * Real.exp (pair (fun x y : V => cp J t a x y) φ)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  have e : pair (fun x y : V => cp J t a x y) (fun x => -φ x) = pair (fun x y : V => cp J t a x y) φ := by
    unfold PhiFour.pair; congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; rfl

/-! ### Gaussian domination of exponential moments -/

/-- `⟨exp(h φ_x)⟩ ≤ exp(h² M / 2)` for all `x` and all real `h`. -/
def SubG (M : ℝ) (μ : Measure Cfg) : Prop := ∀ x h, Integrable (fun σ : Cfg => Real.exp (h * σ x)) μ ∧ ∫ σ, Real.exp (h * σ x) ∂μ ≤ Real.exp (h ^ 2 * M / 2)

lemma tm_ext (V : Finset Z4) (x : Z4) : Tm nsq fun φ : V → ℝ => ext V φ x := by
  unfold ext
  by_cases h : x ∈ V
  · simp only [h, dite_true]; exact Spin.tm_coord (ι := V) _
  · simp only [h, dite_false]; exact Tm.const _

lemma tm_ext_exp (V : Finset Z4) (x : Z4) (h : ℝ) : Tm nsq fun φ : V → ℝ => Real.exp (h * ext V φ x) := by
  refine ⟨((tm_ext V x).1.const_mul h).exp, Real.exp (h ^ 2), 1, (Real.exp_pos _).le, zero_le_one, fun φ => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have b : ext V φ x ^ 2 ≤ nsq φ := by
    by_cases k : x ∈ V
    · rw [ext_in φ ⟨x, k⟩]; exact PhiFour.sq_le_nsq φ _
    · rw [ext_out φ k]; simpa using PhiFour.nsq_nonneg φ
  nlinarith [sq_nonneg (h - ext V φ x), sq_nonneg (h + ext V φ x)]

theorem law_sub (hl : 0 < l) (ht : 0 ≤ t) (V : Finset Z4) : SubG (MB l mu J t a) (law mu J t a hl V : Measure Cfg) := by
  intro x h
  have me : Measurable fun σ : Cfg => Real.exp (h * σ x) := by fun_prop
  refine ⟨law_int hl V me (tm_ext_exp V x h), ?_⟩
  have M1 := MB_pos (mu := mu) (J := J) (a := a) hl ht
  rw [law_ev (f := fun φ => Real.exp (h * ext V φ x)) hl V me fun φ => rfl]
  have pos : ∀ h : ℝ, 0 ≤ h → Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) (fun φ => Real.exp (h * ext V φ x)) ≤ Real.exp (h ^ 2 * MB l mu J t a / 2) := fun h h0 => by
    by_cases k : x ∈ V
    · set c : V → ℝ := fun y => if y = ⟨x, k⟩ then h else 0 with hc
      have s : ∀ φ : V → ℝ, ∑ y, c y * φ y = h * φ ⟨x, k⟩ := fun φ => by simp [hc]
      have n := (phi_newman (mu := mu) hl (J := fun x y : V => cp J t a x y) (fun _ _ => cp_nonneg ht _ _) (fun _ _ => cp_symm _ _) (c := c)
        fun y => by simp only [hc]; split_ifs <;> [exact h0; exact le_rfl]).2
      have p := ev_exp_pos (mu := mu) hl (fun x y : V => cp J t a x y) c
      simp only [s] at n p
      have e : ∀ φ : V → ℝ, ext V φ x = φ ⟨x, k⟩ := fun φ => ext_in φ ⟨x, k⟩
      simp only [e]
      refine (Real.log_le_iff_le_exp p).1 (n.trans ?_)
      have q : Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) (fun φ => (h * φ ⟨x, k⟩) ^ 2) = h ^ 2 * Spin.G (nphi l mu) (fun x y : V => cp J t a x y) ⟨x, k⟩ ⟨x, k⟩ := by
        exact (congrArg (Spin.ev (nphi l mu) fun x y : V => cp J t a x y) (funext fun φ => by ring)).trans (Spin.ev_mul (ρ := nphi l mu) (fun x y : V => cp J t a x y) (h ^ 2) fun φ => φ ⟨x, k⟩ * φ ⟨x, k⟩)
      rw [q]
      have := mul_le_mul_of_nonneg_left (diag_bound (mu := mu) (J := J) (a := a) hl ht V ⟨x, k⟩) (sq_nonneg h)
      linarith
    · have e : ∀ φ : V → ℝ, ext V φ x = 0 := fun φ => ext_out φ k
      simp only [e, mul_zero, Real.exp_zero]
      have : Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) (fun _ => 1) = 1 := by
        unfold Spin.ev; simp only [one_mul]; exact div_self (Spin.Z_pos (nphi_law hl) _).ne'
      rw [this]
      exact Real.one_le_exp (by positivity)
  rcases le_total 0 h with k | k
  · exact pos h k
  · have := pos (-h) (by linarith)
    rw [← ev_neg hl V, neg_sq] at this
    refine le_of_eq_of_le ?_ this
    congr 1; ext φ
    have : ext V (-φ) x = -ext V φ x := by unfold ext; split_ifs <;> simp
    rw [this]; congr 1; ring

section sub
variable {M : ℝ} {μ : ProbabilityMeasure Cfg}

lemma exp_abs_le (y : ℝ) : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
  rcases abs_choice y with h | h <;> rw [h]
  · linarith [Real.exp_pos (-y)]
  · linarith [Real.exp_pos y]

/-- Finite sums `∑ w_x |φ_x|` have exponential moments, with a bound that depends only on `∑ w_x`. -/
lemma sub_fin (h : SubG M (μ : Measure Cfg)) (M0 : 0 ≤ M) (s : Finset Z4) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) {W : ℝ} (hW : ∑ x ∈ s, w x ≤ W) :
    Integrable (fun σ : Cfg => Real.exp (∑ x ∈ s, w x * |σ x|)) (μ : Measure Cfg) ∧ ∫ σ, Real.exp (∑ x ∈ s, w x * |σ x|) ∂(μ : Measure Cfg) ≤ 2 * Real.exp (W ^ 2 * M / 2) := by
  set S := ∑ x ∈ s, w x with hS
  have S0 : 0 ≤ S := sum_nonneg fun x _ => w0 x
  have big : 2 * Real.exp (S ^ 2 * M / 2) ≤ 2 * Real.exp (W ^ 2 * M / 2) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S0 hW 2) M0
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  rcases S0.eq_or_lt with k | k
  · have z : ∀ x ∈ s, w x = 0 := (sum_eq_zero_iff_of_nonneg fun x _ => w0 x).1 (hS.symm.trans k.symm)
    have e : ∀ σ : Cfg, ∑ x ∈ s, w x * |σ x| = 0 := fun σ => sum_eq_zero fun x hx => by rw [z x hx, zero_mul]
    simp only [e, Real.exp_zero]
    refine ⟨integrable_const _, le_trans ?_ big⟩
    have := Real.one_le_exp (by positivity : 0 ≤ S ^ 2 * M / 2)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]; linarith
  · have i : ∀ x, Integrable (fun σ : Cfg => Real.exp (S * σ x) + Real.exp (-S * σ x)) (μ : Measure Cfg) := fun x => (h x S).1.add (h x (-S)).1
    have B : ∀ σ : Cfg, Real.exp (∑ x ∈ s, w x * |σ x|) ≤ ∑ x ∈ s, w x / S * (Real.exp (S * σ x) + Real.exp (-S * σ x)) := fun σ => by
      have c := convexOn_exp.map_sum_le (t := s) (w := fun x => w x / S) (p := fun x => S * |σ x|) (fun x _ => div_nonneg (w0 x) S0)
        (by rw [← sum_div, ← hS, div_self k.ne']) fun x _ => Set.mem_univ _
      simp only [smul_eq_mul] at c
      have e : ∑ x ∈ s, w x / S * (S * |σ x|) = ∑ x ∈ s, w x * |σ x| := sum_congr rfl fun x _ => by field_simp
      rw [e] at c
      refine c.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg (w0 x) S0))
      have := exp_abs_le (S * σ x)
      rwa [abs_mul, abs_of_pos k, ← neg_mul] at this
    have I : Integrable (fun σ : Cfg => ∑ x ∈ s, w x / S * (Real.exp (S * σ x) + Real.exp (-S * σ x))) (μ : Measure Cfg) := integrable_finsetSum _ fun x _ => (i x).const_mul _
    have I1 : Integrable (fun σ : Cfg => Real.exp (∑ x ∈ s, w x * |σ x|)) (μ : Measure Cfg) :=
      I.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun σ => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact B σ)
    refine ⟨I1, (integral_mono I1 I B).trans (le_trans ?_ big)⟩
    rw [integral_finsetSum _ fun x _ => (i x).const_mul _]
    calc _ ≤ ∑ x ∈ s, w x / S * (2 * Real.exp (S ^ 2 * M / 2)) := sum_le_sum fun x _ => by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (w0 x) S0)
            have b1 := (h x S).2
            have b2 := (h x (-S)).2
            rw [neg_sq] at b2
            have e := integral_add (h x S).1 (h x (-S)).1
            refine (le_of_eq e).trans ?_
            linarith
      _ = _ := by rw [← sum_mul, ← sum_div, ← hS, div_self k.ne', one_mul]

end sub

/-! ### Limits -/

/-- Functions of finitely many spins, of at most exponential growth. -/
def Loc (s : Finset Z4) (F : Cfg → ℝ) : Prop := Continuous F ∧ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ σ, |F σ| ≤ C * Real.exp (∑ x ∈ s, c * |σ x|)

lemma loc_int {M : ℝ} (M0 : 0 ≤ M) {ν : ℕ → ProbabilityMeasure Cfg} {μ : ProbabilityMeasure Cfg} (hν : ∀ n, SubG M (ν n : Measure Cfg)) (L : Tendsto ν atTop (𝓝 μ))
    {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) :
    Integrable F (μ : Measure Cfg) ∧ Tendsto (fun n => ∫ σ, F σ ∂(ν n : Measure Cfg)) atTop (𝓝 (∫ σ, F σ ∂(μ : Measure Cfg))) := by
  obtain ⟨Fc, C, c, C0, c0, h⟩ := hF
  set E : Cfg → ℝ := fun σ => C * Real.exp (∑ x ∈ s, c * |σ x|) with hE
  have Ec : Continuous E := by rw [hE]; fun_prop
  have E0 : ∀ σ, 0 ≤ E σ := fun σ => by rw [hE]; positivity
  have sf := fun n => sub_fin (hν n) M0 s (w := fun _ => 2 * c) (fun _ => by positivity) le_rfl
  set K := 2 * Real.exp ((∑ _x ∈ s, 2 * c) ^ 2 * M / 2) with hK
  have sqE : ∀ σ : Cfg, (2 * E σ) ^ 2 = 4 * C ^ 2 * Real.exp (∑ x ∈ s, 2 * c * |σ x|) := fun σ => by
    rw [hE]
    dsimp only
    rw [show ∀ r : ℝ, (2 * (C * r)) ^ 2 = 4 * C ^ 2 * r ^ 2 from fun r => by ring, ← Real.exp_natCast_mul, mul_sum]
    congr 2; exact sum_congr rfl fun x _ => by push_cast; ring
  -- a nonnegative function below `2E`
  have pos : ∀ {g : Cfg → ℝ}, Continuous g → (∀ σ, 0 ≤ g σ) → (∀ σ, g σ ≤ 2 * E σ) →
      (∀ n, Integrable g (ν n : Measure Cfg)) ∧ Integrable g (μ : Measure Cfg) ∧ Tendsto (fun n => ∫ σ, g σ ∂(ν n : Measure Cfg)) atTop (𝓝 (∫ σ, g σ ∂(μ : Measure Cfg))) := fun {g} gc g0 gE => by
    have b : ∀ σ, g σ ^ 2 ≤ 4 * C ^ 2 * Real.exp (∑ x ∈ s, 2 * c * |σ x|) := fun σ => (pow_le_pow_left₀ (g0 σ) (gE σ) 2).trans_eq (sqE σ)
    have i2 : ∀ n, Integrable (fun σ => g σ ^ 2) (ν n : Measure Cfg) := fun n =>
      ((sf n).1.const_mul (4 * C ^ 2)).mono' (by fun_prop) (ae_of_all _ fun σ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b σ)
    have r := GaussLimit.tendsto_int L gc g0 (K := 4 * C ^ 2 * K) i2 fun n => by
      refine (integral_mono (i2 n) ((sf n).1.const_mul (4 * C ^ 2)) b).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (sf n).2 (by positivity)
    refine ⟨fun n => ?_, r.1, r.2⟩
    refine ((integrable_const (1 : ℝ)).add (i2 n)).mono' (by fun_prop) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 σ), Pi.add_apply]; nlinarith [sq_nonneg (g σ - 1), g0 σ]
  obtain ⟨a1, a2, a3⟩ := pos (g := fun σ => F σ + E σ) (Fc.add Ec) (fun σ => by linarith [(abs_le.1 (h σ)).1]) fun σ => by linarith [(abs_le.1 (h σ)).2]
  obtain ⟨b1, b2, b3⟩ := pos (g := E) Ec E0 fun σ => by linarith [E0 σ]
  have e : F = fun σ => (F σ + E σ) - E σ := by ext σ; ring
  refine ⟨by rw [e]; exact a2.sub b2, ?_⟩
  rw [e]
  simp only [integral_sub a2 b2]
  exact (a3.sub b3).congr fun n => (integral_sub (a1 n) (b1 n)).symm

/-! ### States -/

/-- A state: a limit in law of the finite-volume laws along boxes. -/
def IsState (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) (μ : ProbabilityMeasure Cfg) : Prop :=
  ∃ (hl : 0 < l) (m : ℕ → ℕ), Tendsto m atTop atTop ∧ Tendsto (fun k => law mu J t a hl (zb (m k))) atTop (𝓝 μ)

/-- **States exist.** -/
theorem exists_state (hl : 0 < l) (ht : 0 ≤ t) : ∃ μ, IsState l mu J t a μ := by
  set M := MB l mu J t a with hM
  have M1 : 1 ≤ M := MB_pos hl ht
  set ν : ℕ → ProbabilityMeasure Cfg := fun n => law mu J t a hl (zb n) with hν
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure Cfg) : Measure Cfg) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' Z4
    have pick : ∀ x, ∃ R : ℝ, 2 * Real.exp (M / 2) * Real.exp (-R) ≤ δ x := fun x => by
      have l : Tendsto (fun R : ℝ => 2 * Real.exp (M / 2) * Real.exp (-R)) atTop (𝓝 0) := by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * Real.exp (M / 2))
      exact (l.eventually (ge_mem_nhds (by exact_mod_cast δ0 x))).exists
    choose R hR using pick
    refine ⟨Set.univ.pi fun x => Set.Icc (-R x) (R x), isCompact_univ_pi fun x => isCompact_Icc, fun μ' hμ' => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    have sg := law_sub (mu := mu) (J := J) (a := a) hl ht (zb n)
    have sub : (Set.univ.pi fun x => Set.Icc (-R x) (R x))ᶜ ⊆ ⋃ x, {σ : Cfg | Real.exp (R x) ≤ Real.exp (1 * σ x) + Real.exp (-1 * σ x)} := fun σ hσ => by
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hσ
      obtain ⟨x, hx⟩ := hσ
      refine Set.mem_iUnion.2 ⟨x, ?_⟩
      have : R x < |σ x| := by by_contra k; exact hx (abs_le.1 (not_lt.1 k))
      have := (Real.exp_le_exp.2 this.le).trans (exp_abs_le (σ x))
      change _ ≤ Real.exp (1 * σ x) + Real.exp (-1 * σ x)
      rwa [one_mul, neg_one_mul]
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ((_root_.tsum_le_tsum fun x => ?_).trans hδ.le))
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := (ν n : Measure Cfg)) (ae_of_all _ fun σ : Cfg => (add_pos (Real.exp_pos (1 * σ x)) (Real.exp_pos (-1 * σ x))).le) ((sg x 1).1.add (sg x (-1)).1) (Real.exp (R x))
    have e : ∫ σ : Cfg, (Real.exp (1 * σ x) + Real.exp (-1 * σ x)) ∂(ν n : Measure Cfg) ≤ 2 * Real.exp (M / 2) := by
      rw [integral_add (sg x 1).1 (sg x (-1)).1]
      have b1 := (sg x 1).2
      have b2 := (sg x (-1)).2
      norm_num at b1 b2 ⊢
      linarith
    rw [← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hR x))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact mk.trans e
  obtain ⟨μ, -, φ, hφ, h⟩ := (isCompact_closure_of_isTightMeasureSet T).tendsto_subseq (x := ν) fun k => subset_closure ⟨_, rfl⟩
  exact ⟨μ, hl, φ, hφ.tendsto_atTop, h⟩

variable {μ : ProbabilityMeasure Cfg}

/-- Averages of local functions in a state. -/
lemma state_lim (h : IsState l mu J t a μ) (ht : 0 ≤ t) : ∃ (hl : 0 < l) (m : ℕ → ℕ), Tendsto m atTop atTop ∧ ∀ {s : Finset Z4} {F : Cfg → ℝ}, Loc s F →
    Integrable F (μ : Measure Cfg) ∧ Tendsto (fun k => ∫ σ, F σ ∂(law mu J t a hl (zb (m k)) : Measure Cfg)) atTop (𝓝 (∫ σ, F σ ∂(μ : Measure Cfg))) := by
  obtain ⟨hl, m, hm, L⟩ := h
  exact ⟨hl, m, hm, fun hF => loc_int (zero_le_one.trans (MB_pos hl ht)) (fun k => law_sub hl ht _) L hF⟩

lemma loc_exp (x : Z4) (h : ℝ) : Loc {x} fun σ => Real.exp (h * σ x) :=
  ⟨by fun_prop, 1, |h|, zero_le_one, abs_nonneg _, fun σ => by
    rw [abs_of_pos (Real.exp_pos _), one_mul, sum_singleton, ← abs_mul]; exact Real.exp_le_exp.2 (le_abs_self _)⟩

theorem state_sub (h : IsState l mu J t a μ) (ht : 0 ≤ t) : SubG (MB l mu J t a) (μ : Measure Cfg) := by
  obtain ⟨hl, m, hm, L⟩ := state_lim h ht
  exact fun x h => ⟨(L (loc_exp x h)).1, le_of_tendsto' (L (loc_exp x h)).2 fun k => (law_sub hl ht (zb (m k)) x h).2⟩

lemma loc_coord (x : Z4) : Loc {x} fun σ => σ x :=
  ⟨by fun_prop, 1, 1, zero_le_one, zero_le_one, fun σ => by rw [one_mul, sum_singleton, one_mul]; linarith [Real.add_one_le_exp |σ x|]⟩

lemma Loc.mono {s u : Finset Z4} {F : Cfg → ℝ} (h : Loc s F) (k : s ⊆ u) : Loc u F := by
  obtain ⟨Fc, C, c, C0, c0, b⟩ := h
  exact ⟨Fc, C, c, C0, c0, fun σ => (b σ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg k fun _ _ _ => by positivity)) C0)⟩

lemma Loc.mul {s : Finset Z4} {F G : Cfg → ℝ} (hF : Loc s F) (hG : Loc s G) : Loc s fun σ => F σ * G σ := by
  obtain ⟨Fc, C, c, C0, c0, b⟩ := hF
  obtain ⟨Gc, D, d, D0, d0, e⟩ := hG
  refine ⟨Fc.mul Gc, C * D, c + d, by positivity, by positivity, fun σ => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (b σ) (e σ) (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [add_mul, sum_add_distrib, Real.exp_add]; ring

lemma state_two (ht : 0 ≤ t) (h : IsState l mu J t a μ) (x y : Z4) : ∫ σ, σ x * σ y ∂(μ : Measure Cfg) = (phG l mu J t a x y).toReal := by
  obtain ⟨hl, m, hm, L⟩ := state_lim h ht
  have l1 := (L (((loc_coord x).mono (u := {x, y}) (by simp)).mul ((loc_coord y).mono (by simp)))).2
  have l2 := (ENNReal.tendsto_toReal (phG_top (mu := mu) (J := J) (a := a) hl ht x y)).comp ((phG_lim hl ht x y).comp hm)
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hm.eventually (eventually_ge_atTop (nrm x)), hm.eventually (eventually_ge_atTop (nrm y))] with k h1 h2
  have vx : x ∈ zb (m k) := mem_zb.2 h1
  have vy : y ∈ zb (m k) := mem_zb.2 h2
  rw [law_ev hl (zb (m k)) (f := fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩) (by fun_prop) fun s => by rw [ext_in s ⟨x, vx⟩, ext_in s ⟨y, vy⟩]]
  have e : gV (nphi l mu) (cp J t a) (zb (m k)) x y = Spin.ev (nphi l mu) (fun u v : zb (m k) => cp J t a u v) fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ := by
    unfold gV; rw [dite_eq_left ⟨vx, vy⟩]; rfl
  rw [← e]
  exact ENNReal.toReal_ofReal (Spin.gV_nonneg (nphi_law hl) (cp_nonneg ht) _ _ _)

lemma loc_four (x y z w : Z4) : Loc {x, y, z, w} fun σ => σ x * σ y * (σ z * σ w) :=
  (((loc_coord x).mono (by simp)).mul ((loc_coord y).mono (by simp))).mul (((loc_coord z).mono (by simp)).mul ((loc_coord w).mono (by simp)))

lemma state_four (ht : 0 ≤ t) (h : IsState l mu J t a μ) (x y z w : Z4) :
    ∫ σ, σ x * σ y * (σ z * σ w) ∂(μ : Measure Cfg) = (g4Inf (nphi l mu) (cp J t a) x y z w).toReal := by
  obtain ⟨hl, m, hm, L⟩ := state_lim h ht
  have l1 := (L (loc_four x y z w)).2
  have l2 := (ENNReal.tendsto_toReal (ph4_top (mu := mu) (J := J) (a := a) hl ht x y z w)).comp ((ph4_lim hl ht x y z w).comp hm)
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hm.eventually (eventually_ge_atTop (nrm x)), hm.eventually (eventually_ge_atTop (nrm y)),
    hm.eventually (eventually_ge_atTop (nrm z)), hm.eventually (eventually_ge_atTop (nrm w))] with k h1 h2 h3 h4
  have vx : x ∈ zb (m k) := mem_zb.2 h1
  have vy : y ∈ zb (m k) := mem_zb.2 h2
  have vz : z ∈ zb (m k) := mem_zb.2 h3
  have vw : w ∈ zb (m k) := mem_zb.2 h4
  rw [law_ev hl (zb (m k)) (f := fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ * (φ ⟨z, vz⟩ * φ ⟨w, vw⟩)) (by fun_prop) fun s => by
    rw [ext_in s ⟨x, vx⟩, ext_in s ⟨y, vy⟩, ext_in s ⟨z, vz⟩, ext_in s ⟨w, vw⟩]]
  have e : g4V (nphi l mu) (cp J t a) (zb (m k)) x y z w
      = Spin.ev (nphi l mu) (fun u v : zb (m k) => cp J t a u v) fun φ => φ ⟨x, vx⟩ * φ ⟨y, vy⟩ * (φ ⟨z, vz⟩ * φ ⟨w, vw⟩) := by
    unfold g4V; rw [dite_eq_left ⟨⟨vx, vy⟩, vz, vw⟩]; rfl
  rw [← e]
  refine ENNReal.toReal_ofReal ?_
  rw [e]
  exact Spin.G4_nonneg (ι := zb (m k)) (nphi_law hl) (fun u v => cp_nonneg ht _ _) _ _ _ _

/-- States are symmetric. -/
lemma state_sym (h : IsState l mu J t a μ) : (μ : Measure Cfg).map Neg.neg = μ := by
  have : IsProbabilityMeasure ((μ : Measure Cfg).map Neg.neg) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map measurable_neg.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  obtain ⟨hl, m, hm, L⟩ := h
  have c := fun G => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 L G
  refine tendsto_nhds_unique (c (F.compContinuous ⟨Neg.neg, continuous_neg⟩)) ((c F).congr fun k => ?_)
  rw [law_ev hl _ (f := fun φ => F (ext _ φ)) F.continuous.measurable fun _ => rfl, ← ev_neg hl]
  symm
  refine law_ev hl _ (F.compContinuous ⟨Neg.neg, continuous_neg⟩).continuous.measurable fun φ => ?_
  change F (-ext _ φ) = F (ext _ (-φ))
  congr 1; ext x
  unfold ext; rw [Pi.neg_apply]; split_ifs <;> simp

/-! ### Newman's inequalities and moments for finite sums -/

lemma loc_lin (s : Finset Z4) (w : Z4 → ℝ) : Loc s fun σ => ∑ x ∈ s, w x * σ x := by
  refine ⟨by fun_prop, 1, ∑ x ∈ s, |w x|, zero_le_one, sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  rw [one_mul]
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun x => |w x|) (fun _ _ => abs_nonneg _) hx) (abs_nonneg _)

lemma Loc.pow {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) (n : ℕ) : Loc s fun σ => F σ ^ n := by
  induction n with
  | zero => exact ⟨by simp only [pow_zero]; exact continuous_const, 1, 0, zero_le_one, le_rfl, fun σ => by simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul hF

lemma loc_lexp (s : Finset Z4) (w : Z4 → ℝ) : Loc s fun σ => Real.exp (∑ x ∈ s, w x * σ x) := by
  refine ⟨by fun_prop, 1, ∑ x ∈ s, |w x|, zero_le_one, sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  rw [one_mul, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun x => |w x|) (fun _ _ => abs_nonneg _) hx) (abs_nonneg _)

/-- **Newman's inequalities** for finite sums, in a state. -/
theorem state_newman_fin (ht : 0 ≤ t) (h : IsState l mu J t a μ) (s : Finset Z4) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) :
    (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg)) / 2 - (3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(μ : Measure Cfg)) / 24
      ≤ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(μ : Measure Cfg))
    ∧ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(μ : Measure Cfg)) ≤ (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg)) / 2 := by
  obtain ⟨hl, m, hm, L⟩ := state_lim h ht
  have l2 := (L ((loc_lin s w).pow 2)).2
  have l4 := (L ((loc_lin s w).pow 4)).2
  obtain ⟨ie, le⟩ := L (loc_lexp s w)
  have ll := le.log (integral_exp_pos ie).ne'
  have N : ∀ k, _ ∧ _ := fun k => by
    set V := zb (m k) with hV
    set c : V → ℝ := fun x => if (x : Z4) ∈ s then w x else 0 with hc
    have e : ∀ φ : V → ℝ, ∑ x ∈ s, w x * ext V φ x = ∑ x : V, c x * φ x := fun φ => by
      have a1 : ∑ x : V, c x * φ x = ∑ x ∈ V, if x ∈ s then w x * ext V φ x else 0 := by
        rw [← sum_coe_sort V]
        exact sum_congr rfl fun x _ => by rw [ext_in]; simp only [hc]; split_ifs <;> simp
      rw [a1, ← sum_filter, filter_mem_eq_inter, inter_comm]
      refine (sum_subset inter_subset_left fun x hx k => ?_).symm
      rw [ext_out φ fun hv => k (mem_inter.2 ⟨hx, hv⟩), mul_zero]
    have n := phi_newman (mu := mu) hl (J := fun x y : V => cp J t a x y) (fun x y => cp_nonneg ht _ _) (fun x y => cp_symm _ _) (c := c)
      fun x => by simp only [hc]; split_ifs <;> [exact w0 _; exact le_rfl]
    rw [← law_ev (F := fun σ => (∑ x ∈ s, w x * σ x) ^ 2) hl V (by fun_prop) fun φ => by rw [e],
      ← law_ev (F := fun σ => (∑ x ∈ s, w x * σ x) ^ 4) hl V (by fun_prop) fun φ => by rw [e],
      ← law_ev (F := fun σ => Real.exp (∑ x ∈ s, w x * σ x)) hl V (by fun_prop) fun φ => by rw [e]] at n
    exact n
  exact ⟨le_of_tendsto_of_tendsto' ((l2.div_const 2).sub ((((l2.pow 2).const_mul 3).sub l4).div_const 24)) ll fun k => (N k).1,
    le_of_tendsto_of_tendsto' ll (l2.div_const 2) fun k => (N k).2⟩

lemma two_fin (ht : 0 ≤ t) (h : IsState l mu J t a μ) (V : Finset Z4) (w v : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * σ x) * (∑ x ∈ V, v x * σ x) ∂(μ : Measure Cfg) = ∑ x ∈ V, ∑ y ∈ V, w x * v y * (phG l mu J t a x y).toReal := by
  have i : ∀ x y, Integrable (fun σ : Cfg => w x * σ x * (v y * σ y)) (μ : Measure Cfg) := fun x y => by
    obtain ⟨hl, m, hm, L⟩ := state_lim h ht
    refine ((L (((loc_coord x).mono (u := {x, y}) (by simp)).mul ((loc_coord y).mono (by simp)))).1.const_mul (w x * v y)).congr (ae_of_all _ fun σ => by dsimp only; ring)
  simp only [sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => i x y]
  refine sum_congr rfl fun y _ => ?_
  rw [← state_two ht h, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; ring)

lemma four_fin (ht : 0 ≤ t) (h : IsState l mu J t a μ) (V : Finset Z4) (w : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * σ x) ^ 4 ∂(μ : Measure Cfg)
      = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (g4Inf (nphi l mu) (cp J t a) x y z u).toReal := by
  have i : ∀ x y z u, Integrable (fun σ : Cfg => w x * w y * (w z * w u) * (σ x * σ y * (σ z * σ u))) (μ : Measure Cfg) := fun x y z u => by
    obtain ⟨hl, m, hm, L⟩ := state_lim h ht
    exact (L (loc_four x y z u)).1.const_mul _
  have e : ∀ σ : Cfg, (∑ x ∈ V, w x * σ x) ^ 4 = ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (σ x * σ y * (σ z * σ u)) := fun σ => by
    rw [show ∀ r : ℝ, r ^ 4 = (r * r) * (r * r) from fun r => by ring, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun u _ => i x y z u]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun u _ => i x y z u]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun u _ => i x y z u]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun u _ => i x y z u]
  refine sum_congr rfl fun u _ => ?_
  rw [← state_four ht h, integral_const_mul]

/-- `3 s² - f` is at most the sum of `-U₄`, for a nonnegative weight. -/
lemma cum_fin (ht : 0 ≤ t) (h : IsState l mu J t a μ) (V : Finset Z4) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) :
    3 * (∫ σ, (∑ x ∈ V, w x * σ x) ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ V, w x * σ x) ^ 4 ∂(μ : Measure Cfg)
      ≤ ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, ∑ u ∈ V, w x * w y * (w z * w u) * (phU l mu J t a x y z u).toReal := by
  have hl : 0 < l := h.choose
  set g : Z4 → Z4 → ℝ := fun x y => (phG l mu J t a x y).toReal with hg
  have s2 : ∫ σ, (∑ x ∈ V, w x * σ x) ^ 2 ∂(μ : Measure Cfg) = ∑ x ∈ V, ∑ y ∈ V, w x * w y * g x y := by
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
  have T := fun x y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (phG_le (mu := mu) (J := J) (a := a) hl ht x y)
  have m := fun x y z u => ENNReal.mul_ne_top (T x y) (T z u)
  have T4 : g4Inf (nphi l mu) (cp J t a) x y z u ≠ ∞ := ph4_top hl ht x y z u
  have k := ENNReal.le_toReal_sub (a := phG l mu J t a x y * phG l mu J t a z u + phG l mu J t a x z * phG l mu J t a y u + phG l mu J t a x u * phG l mu J t a y z) T4
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨m _ _ _ _, m _ _ _ _⟩) (m _ _ _ _), ENNReal.toReal_add (m _ _ _ _) (m _ _ _ _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at k
  exact k

end DSTriviality.Phi4
