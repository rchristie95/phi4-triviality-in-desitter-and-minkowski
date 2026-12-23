module

public import DSTriviality.PhiField

/-!
# Gaussian limits for the `φ⁴` models on the sphere

The statements and proofs are those of `IsingGauss.lean`, with the `φ⁴` law `exp(-l φ⁴ - ½ μ φ²)` at each site; `l`, `μ` and `J` may depend on `n`.
From `W/S² → 0`: Gaussian limits for bounded test functions of any sign (`phi_gauss`), for the total average (`phi_total`), and consequence (a) (`phi_vec`, `phi_tight`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om Om_pos Tm)
open GaussLimit (qf diff_gauss)

/-- The variance `S` of the total average, as a real number. -/
noncomputable def Sr (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : ℝ := (SP J (phG l mu J t a) a).toReal

variable {l mu : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} {μ : ProbabilityMeasure Cfg}

/-- `⟨φ_x²⟩ > 0`. -/
lemma G_pos (hl : 0 < l) (ht : 0 ≤ t) (x : Z4) : 0 < (phG l mu J t a x x).toReal := by
  have L := nphi_law (mu := mu) hl
  have := nphi_prob (mu := mu) hl
  have v0 : x ∈ ({x} : Finset Z4) := mem_singleton_self x
  have p : 0 < Spin.ev (nphi l mu) (fun u v : ({x} : Finset Z4) => cp J t a u v) fun φ => φ ⟨x, v0⟩ * φ ⟨x, v0⟩ := by
    unfold Spin.ev
    refine div_pos ?_ (Spin.Z_pos L _)
    have i := Spin.ev_int L (fun u v : ({x} : Finset Z4) => cp J t a u v) ((Spin.tm_coord (ι := ({x} : Finset Z4)) ⟨x, v0⟩).mul (Spin.tm_coord ⟨x, v0⟩))
    rw [integral_pos_iff_support_of_nonneg (fun φ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) i]
    have n0 : nphi l mu {0} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ))
    have z : Spin.free ({x} : Finset Z4) (nphi l mu) (Function.eval ⟨x, v0⟩ ⁻¹' {0}) = 0 := Measure.pi_eval_preimage_null _ n0
    have u : Spin.free ({x} : Finset Z4) (nphi l mu) Set.univ = 1 := by unfold Spin.free; exact measure_univ
    have s : (Set.univ : Set (({x} : Finset Z4) → ℝ)) ⊆ (Function.support fun φ : ({x} : Finset Z4) → ℝ => φ ⟨x, v0⟩ * φ ⟨x, v0⟩ * Real.exp (PhiFour.pair (fun u v : ({x} : Finset Z4) => cp J t a u v) φ))
        ∪ Function.eval ⟨x, v0⟩ ⁻¹' {0} := fun φ _ => by
      by_cases h : φ ⟨x, v0⟩ = 0
      · exact Or.inr h
      · exact Or.inl (mul_ne_zero (mul_ne_zero h h) (Real.exp_pos _).ne')
    have b := (measure_mono s).trans (measure_union_le (μ := Spin.free ({x} : Finset Z4) (nphi l mu)) _ _)
    rw [z, u, add_zero] at b
    exact lt_of_lt_of_le one_pos b
  have e : Spin.gV (nphi l mu) (cp J t a) {x} x x = Spin.ev (nphi l mu) (fun u v : ({x} : Finset Z4) => cp J t a u v) fun φ => φ ⟨x, v0⟩ * φ ⟨x, v0⟩ := by
    unfold Spin.gV; rw [dite_eq_left ⟨v0, v0⟩]; rfl
  refine ENNReal.toReal_pos ?_ (phG_top hl ht x x)
  refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (e ▸ p)) (le_iSup (fun V => ENNReal.ofReal (Spin.gV (nphi l mu) (cp J t a) V x x)) {x})).ne'

lemma SI_fin (hl : 0 < l) (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) : SI (phG l mu J t a) a ≠ ∞ := by
  have o : ∑' x : Z4, (omw a x : ℝ≥0∞) ≠ ∞ := by
    simp only [omw_enn]
    exact (Om_summable ha h1).tsum_ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top o o) (ENNReal.ofReal_ne_top (r := MB l mu J t a))) ?_
  unfold SI
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine le_trans (_root_.tsum_le_tsum (g := fun q : Z4 × Z4 => (omw a q.1 : ℝ≥0∞) * omw a q.2 * ENNReal.ofReal (MB l mu J t a)) fun q => mul_le_mul_right (phG_le hl ht _ _) _) ?_
  rw [_root_.tsum_prod (f := fun x y : Z4 => (omw a x : ℝ≥0∞) * omw a y * ENNReal.ofReal (MB l mu J t a))]
  exact le_of_eq (tsum_congr fun x => by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left])

lemma SP_fin (hl : 0 < l) (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) : SP J (phG l mu J t a) a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (SI_fin hl ha h1 ht)

/-- Finite sums are at most `S`. -/
lemma S_fin_le (hl : 0 < l) (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (V : Finset Z4) :
    ∑ x ∈ V, ∑ y ∈ V, ww J a 1 x * ww J a 1 y * (phG l mu J t a x y).toReal ≤ Sr l mu J t a := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have k := ENNReal.toReal_mono (SI_fin (mu := mu) (J := J) hl ha h1 ht) (_root_.sum_le_tsum (V ×ˢ V))
  rw [ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (phG_top hl ht _ _), sum_product] at k
  unfold Sr SP
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (by positivity))
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, omw_coe, omw_coe]
  unfold ww
  rw [Pi.one_apply, Pi.one_apply]
  have : √(J : ℝ) * √J = J := Real.mul_self_sqrt J0
  calc _ = a ^ 6 * (√(J : ℝ) * √J) * (Om a x ^ 3 * Om a y ^ 3 * (phG l mu J t a x y).toReal) := by ring
    _ = _ := by rw [this]

/-- `S = ⟨Phi(1)²⟩`. -/
theorem S_eq (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) : ∫ σ, Phi J a 1 σ ^ 2 ∂(μ : Measure Cfg) = Sr l mu J t a := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have hl : 0 < l := hμ.choose
  have L := mom_lim (J := J) (h := 1) (H := 1) ha h1 ht hμ (fun x => by simp) 2
  have e : ∀ N, ∫ σ, (∑ x ∈ zb N, ww J a 1 x * σ x) ^ 2 ∂(μ : Measure Cfg) = ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a 1 x * ww J a 1 y * (phG l mu J t a x y).toReal := fun N => by
    rw [← two_fin ht hμ]; simp only [sq]
  simp only [PN, e] at L
  refine tendsto_nhds_unique L ?_
  have hs := (ENNReal.summable_toReal (SI_fin (mu := mu) (J := J) (t := t) hl ha h1 ht)).hasSum
  rw [← ENNReal.tsum_toReal_eq fun q => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (phG_top hl ht _ _)] at hs
  have p : Tendsto (fun N => zb N ×ˢ zb N) atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (zb_mono h) (zb_mono h)) fun q =>
    ⟨max (nrm q.1) (nrm q.2), mem_product.2 ⟨mem_zb.2 (le_max_left _ _), mem_zb.2 (le_max_right _ _)⟩⟩
  have l2 := (hs.comp p).const_mul (a ^ 6 * (J : ℝ))
  have r : a ^ 6 * (J : ℝ) * (∑' q : Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2 * phG l mu J t a q.1 q.2).toReal = Sr l mu J t a := by
    unfold Sr SP SI; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [r] at l2
  refine l2.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, omw_coe, omw_coe]
  unfold ww
  rw [Pi.one_apply, Pi.one_apply]
  have : √(J : ℝ) * √J = J := Real.mul_self_sqrt J0
  symm
  calc _ = a ^ 6 * (√(J : ℝ) * √J) * (Om a x ^ 3 * Om a y ^ 3 * (phG l mu J t a x y).toReal) := by ring
    _ = _ := by rw [this]

/-- `S > 0`. -/
lemma S_pos (hl : 0 < l) (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hJ : 0 < J) : 0 < Sr l mu J t a := by
  have g := G_pos (mu := mu) (J := J) (t := t) (a := a) hl ht 0
  have k := S_fin_le (mu := mu) (J := J) hl ha h1 ht {0}
  simp only [sum_singleton] at k
  refine lt_of_lt_of_le ?_ k
  have := Om_pos a (0 : Z4)
  have : (0 : ℝ) < J := hJ
  unfold ww
  rw [Pi.one_apply]
  positivity

lemma state_S (hμ : IsState l mu J t a μ) (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hJ : 0 < J) : 0 < Sr l mu J t a := S_pos hμ.choose ha h1 ht hJ

/-- For nonnegative `h ≤ H`: `3 ⟨Phi²⟩² - ⟨Phi⁴⟩ ≤ H⁴ W`. -/
lemma cum_le (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ H)
    (hW : WP J (phU l mu J t a) a ≠ ∞) :
    3 * (∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, Phi J a h σ ^ 4 ∂(μ : Measure Cfg) ≤ H ^ 4 * (WP J (phU l mu J t a) a).toReal := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have H0 : 0 ≤ H := (h0 0).trans (hh 0)
  have hl : 0 < l := hμ.choose
  have ab : ∀ x, |h x| ≤ H := fun x => by rw [abs_of_nonneg (h0 x)]; exact hh x
  have w0 : ∀ x, 0 ≤ ww J a h x := fun x => by have := Om_pos a x; have := h0 x; unfold ww; positivity
  refine le_of_tendsto' ((((mom_lim ha h1 ht hμ ab 2).pow 2).const_mul 3).sub (mom_lim ha h1 ht hμ ab 4)) fun N => (cum_fin ht hμ (zb N) w0).trans ?_
  set V := zb N
  have UT : ∀ x y z u, phU l mu J t a x y z u ≠ ∞ := fun x y z u => by
    have T := fun x y => phG_top (mu := mu) (J := J) (a := a) hl ht x y
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (T x y) (T z u), ENNReal.mul_ne_top (T x z) (T y u)⟩, ENNReal.mul_ne_top (T x u) (T y z)⟩) tsub_le_self
  have k := ENNReal.toReal_mono hW (mul_le_mul_right (_root_.sum_le_tsum (f := fun q : Z4 × Z4 × Z4 × Z4 =>
    (omw a q.1 : ℝ≥0∞) * omw a q.2.1 * omw a q.2.2.1 * omw a q.2.2.2 * phU l mu J t a q.1 q.2.1 q.2.2.1 q.2.2.2) (V ×ˢ V ×ˢ V ×ˢ V)) (ENNReal.ofReal (a ^ 12 * (J : ℝ) ^ 2)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top (by finiteness) (UT _ _ _ _), sum_product] at k
  simp only [sum_product] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun u _ => ?_
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, omw_coe]
  have U0 : 0 ≤ (phU l mu J t a x y z u).toReal := ENNReal.toReal_nonneg
  have o := fun x : Z4 => Om_pos a x
  have sJ : √(J : ℝ) ^ 4 = J ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt J0]
  have hp : h x * h y * (h z * h u) ≤ H ^ 4 := by
    calc _ ≤ H * H * (H * H) := mul_le_mul (mul_le_mul (hh x) (hh y) (h0 y) H0) (mul_le_mul (hh z) (hh u) (h0 u) H0) (mul_nonneg (h0 z) (h0 u)) (mul_nonneg H0 H0)
      _ = _ := by ring
  have C0 : 0 ≤ a ^ 12 * (J : ℝ) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (phU l mu J t a x y z u).toReal) := by
    have := o x; have := o y; have := o z; have := o u; positivity
  unfold ww
  calc _ = h x * h y * (h z * h u) * (a ^ 12 * √(J : ℝ) ^ 4 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (phU l mu J t a x y z u).toReal)) := by ring
    _ = h x * h y * (h z * h u) * (a ^ 12 * (J : ℝ) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (phU l mu J t a x y z u).toReal)) := by rw [sJ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp C0

/-- `⟨Phi(h)²⟩ ≤ H² S`. -/
lemma var_le (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState l mu J t a μ) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) :
    ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Cfg) ≤ H ^ 2 * Sr l mu J t a := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine le_of_tendsto' (mom_lim ha h1 ht hμ hh 2) fun N => ?_
  have e : ∫ σ, (∑ x ∈ zb N, ww J a h x * σ x) ^ 2 ∂(μ : Measure Cfg) = ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * (phG l mu J t a x y).toReal := by
    rw [← two_fin ht hμ]; simp only [sq]
  unfold PN
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S_fin_le hμ.choose ha h1 ht (zb N)) (sq_nonneg H))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hp : h x * h y ≤ H ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]; exact mul_le_mul (hh x) (hh y) (abs_nonneg _) H0
  have := Om_pos a x
  have := Om_pos a y
  have g0 : 0 ≤ (phG l mu J t a x y).toReal := ENNReal.toReal_nonneg
  have C0 : 0 ≤ (a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (phG l mu J t a x y).toReal) := by positivity
  unfold ww
  rw [Pi.one_apply, Pi.one_apply]
  calc _ = h x * h y * ((a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (phG l mu J t a x y).toReal)) := by ring
    _ ≤ H ^ 2 * ((a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (phG l mu J t a x y).toReal)) := mul_le_mul_of_nonneg_right hp C0
    _ = _ := by ring

/-- The moment generating function for a nonnegative test function. -/
lemma mgf_near (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hJ : 0 < J) (hμ : IsState l mu J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ H)
    (hW : WP J (phU l mu J t a) a ≠ ∞) :
    |∫ σ, Real.exp (Phi J a h σ / √(Sr l mu J t a)) ∂(μ : Measure Cfg) - Real.exp ((∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Cfg)) / Sr l mu J t a / 2)|
      ≤ Real.exp (H ^ 2 / 2) * (H ^ 4 / 24) * ((WP J (phU l mu J t a) a).toReal / Sr l mu J t a ^ 2) := by
  set S := Sr l mu J t a with hS
  have S0 : 0 < S := S_pos hμ.choose ha h1 ht hJ
  have sS : 0 < √S := Real.sqrt_pos.2 S0
  have ha' : ∀ x, |h x| ≤ H := fun x => by rw [abs_of_nonneg (h0 x)]; exact hh x
  obtain ⟨n1, n2⟩ := state_newman ha h1 ht hμ h0 ha' sS
  simp only [div_pow] at n1 n2
  have s2 : √S ^ 2 = S := Real.sq_sqrt S0.le
  have s4 : √S ^ 4 = S ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2]
  rw [s2, integral_div] at n1 n2
  rw [s4, integral_div] at n1
  set v := ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Cfg) with hv
  set f := ∫ σ, Phi J a h σ ^ 4 ∂(μ : Measure Cfg) with hf
  have c := cum_le ha h1 ht hμ h0 hh hW
  have V := var_le ha h1 ht hμ ha'
  rw [← hv, ← hf] at c
  rw [← hv, ← hS] at V
  have te : Tm (NN a) fun σ => Real.exp (Phi J a h σ / √S) := (congrArg (Tm (NN a)) (funext fun σ => by congr 1; ring)).mp (tm_exp2 (J := J) ha ha' ha' (1 / √S) 0)
  have ep : 0 < ∫ σ, Real.exp (Phi J a h σ / √S) ∂(μ : Measure Cfg) := integral_exp_pos (tm_int ha h1 ht hμ te)
  set M := ∫ σ, Real.exp (Phi J a h σ / √S) ∂(μ : Measure Cfg) with hM
  set w := (WP J (phU l mu J t a) a).toReal with hw'
  have d : (3 * (v / S) ^ 2 - f / S ^ 2) / 24 ≤ H ^ 4 / 24 * (w / S ^ 2) := by
    have : (3 * (v / S) ^ 2 - f / S ^ 2) / 24 = (3 * v ^ 2 - f) / S ^ 2 / 24 := by ring
    rw [this]
    have := div_le_div_of_nonneg_right c (sq_nonneg S)
    calc _ ≤ H ^ 4 * w / S ^ 2 / 24 := by linarith
      _ = _ := by ring
  have up : M ≤ Real.exp (v / S / 2) := (Real.log_le_iff_le_exp ep).1 n2
  have lo : Real.exp (v / S / 2 - H ^ 4 / 24 * (w / S ^ 2)) ≤ M := (Real.le_log_iff_exp_le ep).1 (by linarith)
  have vb : Real.exp (v / S / 2) ≤ Real.exp (H ^ 2 / 2) := Real.exp_le_exp.2 (by
    have : v / S ≤ H ^ 2 := (div_le_iff₀ S0).2 V
    linarith)
  have w1 : 0 ≤ w := ENNReal.toReal_nonneg
  have D0 : 0 ≤ H ^ 4 / 24 * (w / S ^ 2) := by positivity
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have l2 : Real.exp (v / S / 2) * (1 - H ^ 4 / 24 * (w / S ^ 2)) ≤ Real.exp (v / S / 2 - H ^ 4 / 24 * (w / S ^ 2)) := by
    rw [sub_eq_add_neg (v / S / 2), Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (-(H ^ 4 / 24 * (w / S ^ 2)))]
  calc _ ≤ Real.exp (v / S / 2) * (H ^ 4 / 24 * (w / S ^ 2)) := by linarith
    _ ≤ Real.exp (H ^ 2 / 2) * (H ^ 4 / 24 * (w / S ^ 2)) := mul_le_mul_of_nonneg_right vb D0
    _ = _ := by ring

/-- **Gaussian limits**, for bounded test functions `h_n` of any sign, from `W/S² → 0`. -/
theorem gauss_core {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0} {μ : ℕ → ProbabilityMeasure Cfg} (ha : ∀ n, 0 < a n) (h1 : ∀ n, a n ≤ 1) (ht : ∀ n, 0 ≤ t n) (hJ : ∀ n, 0 < J n)
    (hμ : ∀ n, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) (hW : ∀ n, WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n) ≠ ∞)
    (lim : Tendsto (fun n => (WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n)).toReal / Sr (l n) (mu n) (J n) (t n) (a n) ^ 2) atTop (𝓝 0))
    {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) (h n) σ / √(Sr (l n) (mu n) (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Cfg)
      - (Real.exp (-((∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Cfg)) / Sr (l n) (mu n) (J n) (t n) (a n)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0 0)
  set S : ℕ → ℝ := fun n => Sr (l n) (mu n) (J n) (t n) (a n) with hS
  have S0 : ∀ n, 0 < S n := fun n => S_pos (hμ n).choose (ha n) (h1 n) (ht n) (hJ n)
  -- positive and negative parts
  set hp : ℕ → Z4 → ℝ := fun n x => max (h n x) 0 with hhp
  set hm : ℕ → Z4 → ℝ := fun n x => max (-h n x) 0 with hhm
  have p0 : ∀ n x, 0 ≤ hp n x := fun _ _ => le_max_right _ _
  have m0 : ∀ n x, 0 ≤ hm n x := fun _ _ => le_max_right _ _
  have pH : ∀ n x, hp n x ≤ H := fun n x => max_le ((le_abs_self _).trans (hh n x)) H0
  have mH : ∀ n x, hm n x ≤ H := fun n x => max_le ((neg_le_abs _).trans (hh n x)) H0
  have pa : ∀ n x, |hp n x| ≤ H := fun n x => by rw [abs_of_nonneg (p0 n x)]; exact pH n x
  have ma : ∀ n x, |hm n x| ≤ H := fun n x => by rw [abs_of_nonneg (m0 n x)]; exact mH n x
  set A : ℕ → Cfg → ℝ := fun n σ => Phi (J n) (a n) (hp n) σ / √(S n) with hA
  set B : ℕ → Cfg → ℝ := fun n σ => Phi (J n) (a n) (hm n) σ / √(S n) with hB
  have q0 : ∀ n, 0 ≤ NN (a n) := fun n σ => NN_nonneg σ
  have dv : ∀ n {g : Z4 → ℝ}, (∀ x, |g x| ≤ H) → Tm (NN (a n)) fun σ => Phi (J n) (a n) g σ / √(S n) := fun n g hg => by
    simp only [div_eq_mul_inv]; exact (tm_Phi (J := J n) (ha n) hg).mul (Tm.const _)
  have Ac : ∀ n, Tm (NN (a n)) (A n) := fun n => dv n (pa n)
  have Bc : ∀ n, Tm (NN (a n)) (B n) := fun n => dv n (ma n)
  have Pc : ∀ n, Measurable fun σ => (A n σ, B n σ) := fun n => (Ac n).1.prodMk (Bc n).1
  have I : ∀ n {F : Cfg → ℝ}, Tm (NN (a n)) F → Integrable F (μ n : Measure Cfg) := fun n _ hF => tm_int (ha n) (h1 n) (ht n) (hμ n) hF
  have AB : ∀ n σ, A n σ - B n σ = Phi (J n) (a n) (h n) σ / √(S n) := fun n σ => by
    have := Phi_add (J := J n) (ha n) (pa n) (ma n) 1 (-1) σ
    have e : (fun x => 1 * hp n x + -1 * hm n x) = h n := by
      ext x
      simp only [hhp, hhm]
      rcases le_total 0 (h n x) with k | k
      · rw [max_eq_left k, max_eq_right (by linarith)]; ring
      · rw [max_eq_right k, max_eq_left (by linarith)]; ring
    rw [e] at this
    rw [this]; simp only [hA, hB]; ring
  let ν : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨(μ n : Measure Cfg).map fun σ => (A n σ, B n σ),
    (Measure.isProbabilityMeasure_map_iff (Pc n).aemeasurable).2 inferInstance⟩
  have νi : ∀ n {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E), AEStronglyMeasurable F (ν n : Measure (ℝ × ℝ)) →
      ∫ x, F x ∂(ν n : Measure (ℝ × ℝ)) = ∫ σ, F (A n σ, B n σ) ∂(μ n : Measure Cfg) := fun n E _ _ F hF => integral_map (Pc n).aemeasurable hF
  -- the quadratic form
  set α : ℕ → ℝ := fun n => ∫ σ, A n σ ^ 2 ∂(μ n : Measure Cfg) with hα
  set β : ℕ → ℝ := fun n => ∫ σ, A n σ * B n σ ∂(μ n : Measure Cfg) with hβ
  set γ : ℕ → ℝ := fun n => ∫ σ, B n σ ^ 2 ∂(μ n : Measure Cfg) with hγ
  have quad : ∀ n p q, ∫ σ, (p * A n σ + q * B n σ) ^ 2 ∂(μ n : Measure Cfg) = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := fun n p q => by
    have ac := Ac n
    have bc := Bc n
    have e : ∀ σ, (p * A n σ + q * B n σ) ^ 2 = p ^ 2 * A n σ ^ 2 + 2 * p * q * (A n σ * B n σ) + q ^ 2 * B n σ ^ 2 := fun σ => by ring
    simp only [e]
    have i1 := (I n (ac.pow 2)).const_mul (p ^ 2)
    have i2 := (I n (ac.mul bc)).const_mul (2 * p * q)
    have i3 := (I n (bc.pow 2)).const_mul (q ^ 2)
    have i4 : Integrable (fun σ => p ^ 2 * A n σ ^ 2 + 2 * p * q * (A n σ * B n σ)) (μ n : Measure Cfg) := i1.add i2
    rw [integral_add i4 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [hα, hβ, hγ]; ring
  have sq2 : ∀ n, √(S n) ^ 2 = S n := fun n => Real.sq_sqrt (S0 n).le
  have vb : ∀ n {g : Z4 → ℝ}, (∀ x, |g x| ≤ H) → ∫ σ, (Phi (J n) (a n) g σ / √(S n)) ^ 2 ∂(μ n : Measure Cfg) ≤ H ^ 2 := fun n g hg => by
    simp only [div_pow, sq2]
    rw [integral_div, div_le_iff₀ (S0 n)]
    exact var_le (ha n) (h1 n) (ht n) (hμ n) hg
  have α0 : ∀ n, 0 ≤ α n := fun n => integral_nonneg fun _ => sq_nonneg _
  have γ0 : ∀ n, 0 ≤ γ n := fun n => integral_nonneg fun _ => sq_nonneg _
  have αH : ∀ n, α n ≤ H ^ 2 := fun n => vb n (pa n)
  have γH : ∀ n, γ n ≤ H ^ 2 := fun n => vb n (ma n)
  have bd : ∀ n, |α n| ≤ H ^ 2 ∧ |β n| ≤ H ^ 2 ∧ |γ n| ≤ H ^ 2 := fun n => by
    refine ⟨by rw [abs_of_nonneg (α0 n)]; exact αH n, ?_, by rw [abs_of_nonneg (γ0 n)]; exact γH n⟩
    have q1 : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * 1 + γ n * 1 ^ 2 := by rw [← quad]; exact integral_nonneg fun _ => sq_nonneg _
    have q2 : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * (-1) + γ n * (-1) ^ 2 := by rw [← quad]; exact integral_nonneg fun _ => sq_nonneg _
    rw [abs_le]
    constructor <;> linarith [αH n, γH n]
  have int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (ν n : Measure (ℝ × ℝ)) := fun n p q => by
    refine (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (Pc n).aemeasurable).2 ?_
    exact I n ((congrArg (Tm (NN (a n))) (funext fun σ => by simp only [Function.comp, hA, hB]; congr 1; ring)).mp (tm_exp2 (J := J n) (ha n) (pa n) (ma n) (p / √(S n)) (q / √(S n))))
  have sym : ∀ n, (ν n : Measure (ℝ × ℝ)).map Neg.neg = ν n := fun n => by
    change ((μ n : Measure Cfg).map fun σ => (A n σ, B n σ)).map Neg.neg = (μ n : Measure Cfg).map fun σ => (A n σ, B n σ)
    rw [Measure.map_map measurable_neg (Pc n)]
    conv_rhs => rw [← state_sym (hμ n), Measure.map_map (Pc n) measurable_neg]
    congr 1
    ext σ
    · simp only [Function.comp_apply, hA, Phi_flip, Prod.fst_neg]; ring
    · simp only [Function.comp_apply, hB, Phi_flip, Prod.snd_neg]; ring
  have key : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0) := fun p q p1 q1 => by
    set K := (p + q) * H with hK
    refine squeeze_zero_norm (a := fun n => Real.exp (K ^ 2 / 2) * (K ^ 4 / 24) * ((WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n)).toReal / Sr (l n) (mu n) (J n) (t n) (a n) ^ 2)) (fun n => ?_)
      (by simpa using lim.const_mul (Real.exp (K ^ 2 / 2) * (K ^ 4 / 24)))
    have m := mgf_near (ha n) (h1 n) (ht n) (hJ n) (hμ n) (h := fun x => p * hp n x + q * hm n x) (H := K)
      (fun x => add_nonneg (mul_nonneg p1 (p0 n x)) (mul_nonneg q1 (m0 n x)))
      (fun x => by rw [hK, add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (pH n x) p1) (mul_le_mul_of_nonneg_left (mH n x) q1)) (hW n)
    have e : ∀ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ / √(S n) = p * A n σ + q * B n σ := fun σ => by
      rw [Phi_add (ha n) (pa n) (ma n)]; simp only [hA, hB]; ring
    have e2 : (∫ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ ^ 2 ∂(μ n : Measure Cfg)) / S n / 2 = qf (α n) (β n) (γ n) p q := by
      unfold qf
      rw [← quad, ← integral_div]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [← e, div_pow, sq2]
    change |∫ σ, Real.exp (Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ / √(S n)) ∂(μ n : Measure Cfg)
      - Real.exp ((∫ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ ^ 2 ∂(μ n : Measure Cfg)) / S n / 2)| ≤ _ at m
    simp only [e, e2] at m
    rw [Real.norm_eq_abs, νi n (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (Continuous.aestronglyMeasurable (by fun_prop))]
    exact m
  refine (diff_gauss int sym bd key u).congr fun n => ?_
  rw [νi n (fun x : ℝ × ℝ => Complex.exp ((u * (x.1 - x.2) : ℝ) * Complex.I)) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [AB]
  congr 5
  have q := quad n 1 (-1)
  have e : ∀ σ, (1 * A n σ + -1 * B n σ) ^ 2 = Phi (J n) (a n) (h n) σ ^ 2 / S n := fun σ => by
    rw [show 1 * A n σ + -1 * B n σ = A n σ - B n σ by ring, AB, div_pow, sq2]
  simp only [e] at q
  rw [integral_div] at q
  rw [q]; ring

/-- What the Gaussian limits need from the sequence: `W/S² → 0`. -/
structure Triv (l mu a : ℕ → ℝ) (t : ℕ → ℝ × ℝ) (J : ℕ → ℝ≥0) : Prop where
  ev : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ 0 ≤ t n ∧ 0 < J n ∧ WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n) ≠ ∞
  lim : Tendsto (fun n => (WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n)).toReal / Sr (l n) (mu n) (J n) (t n) (a n) ^ 2) atTop (𝓝 0)

lemma Triv.comp {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0} (h : Triv l mu a t J) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Triv (fun k => l (ns k)) (fun k => mu (ns k)) (fun k => a (ns k)) (fun k => t (ns k)) fun k => J (ns k) := ⟨hn.eventually h.ev, h.lim.comp hn⟩

/-- `Triv` from the statement in `ℝ≥0∞`. -/
lemma triv_of {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) (h : ∀ᶠ n in atTop, 0 < l n ∧ 0 < a n ∧ 0 ≤ t n ∧ 0 < J n)
    (w : Tendsto (fun n => WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n) / SP (J n) (phG (l n) (mu n) (J n) (t n) (a n)) (a n) ^ 2) atTop (𝓝 0)) : Triv l mu a t J := by
  have g : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ 0 ≤ t n ∧ 0 < J n ∧ WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n) ≠ ∞ := by
    filter_upwards [h, ha.eventually (ge_mem_nhds one_pos), w.eventually (gt_mem_nhds one_pos)] with n hn h1 hw
    refine ⟨hn.2.1, h1, hn.2.2.1, hn.2.2.2, fun e => ?_⟩
    rw [e, ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top (SP_fin hn.1 hn.2.1 h1 hn.2.2.1))] at hw
    exact absurd hw (by simp)
  refine ⟨g, ?_⟩
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_pow, Sr]

/-- `Triv` for the `φ⁴` models, from the hypotheses of `phi_w`. -/
theorem phi_triv {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0} (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0}
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ᶠ n in atTop, PhiInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (l n) (mu n) (a n) (J n) (t n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG (l n) (mu n) (J n) (t n) (a n) x y).toReal / phG0 (l n) (mu n) (J n) (x - y) - 1| ≤ δ) : Triv l mu a t J := by
  refine triv_of ha (h.mono fun n hn => ⟨hn.lpos, hn.pos, hn.t0, pos_iff_ne_zero.2 fun e => ?_⟩) (phi_w C0 c0 h4 h6 ha h flt)
  have := hn.crit.C10
  rw [e] at this
  norm_num at this

variable {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0} {μ : ℕ → ProbabilityMeasure Cfg}

/-- **Gaussian limits**: `⟨exp(i u Phi(h_n)/√S_n)⟩ - exp(-½ u² ⟨Phi(h_n)²⟩/S_n) → 0` for bounded `h_n` of any sign. -/
theorem phi_gauss (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) (h n) σ / √(Sr (l n) (mu n) (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Cfg)
      - (Real.exp (-((∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Cfg)) / Sr (l n) (mu n) (J n) (t n) (a n)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T.ev.and hμ)
  have k := fun n => hN (n + N) (Nat.le_add_left _ _)
  rw [← tendsto_add_atTop_iff_nat N]
  exact gauss_core (l := fun n => l (n + N)) (mu := fun n => mu (n + N)) (a := fun n => a (n + N)) (t := fun n => t (n + N)) (J := fun n => J (n + N)) (μ := fun n => μ (n + N)) (fun n => (k n).1.1)
    (fun n => (k n).1.2.1) (fun n => (k n).1.2.2.1) (fun n => (k n).1.2.2.2.1) (fun n => (k n).2) (fun n => (k n).1.2.2.2.2)
    (T.lim.comp (tendsto_add_atTop_nat N)) (h := fun n => h (n + N)) (fun n => hh _) u

/-- The variance of `Phi(h)/√S` is at most `H²`. -/
lemma var_ratio (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) :
    ∀ᶠ n in atTop, (∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Cfg)) / Sr (l n) (mu n) (J n) (t n) (a n) ∈ Set.Icc 0 (H ^ 2) := by
  filter_upwards [T.ev, hμ] with n ⟨h1, h2, h3, h4, _⟩ h5
  have S0 := state_S h5 h1 h2 h3 h4
  exact ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) S0.le, (div_le_iff₀ S0).2 (var_le h1 h2 h3 h5 (hh n))⟩

/-- The normalised total average, for `h = 1`: its characteristic function tends to `exp(-u²/2)`. -/
theorem phi_total (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) 1 σ / √(Sr (l n) (mu n) (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Cfg)) atTop
      (𝓝 (charFun (gaussianReal 0 1) u)) := by
  have g := phi_gauss T hμ (h := fun _ => 1) (H := 1) (fun n x => by simp) u
  have e : charFun (gaussianReal 0 1) u = (Real.exp (-1 * u ^ 2 / 2) : ℂ) := by
    rw [charFun_gaussianReal]; push_cast; congr 1; ring
  rw [e]
  have := g.add_const (Real.exp (-1 * u ^ 2 / 2) : ℂ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [T.ev, hμ] with n ⟨h1, h2, h3, h4, _⟩ h5
  rw [S_eq h1 h2 h3 h5, div_self (state_S h5 h1 h2 h3 h4).ne', sub_add_cancel]

section vec
variable {k : ℕ} {h : Fin k → ℕ → Z4 → ℝ} {H : ℝ}

/-- The vector `(Phi(h_1), …, Phi(h_k))/√S`. -/
noncomputable def vec (l mu a : ℕ → ℝ) (t : ℕ → ℝ × ℝ) (J : ℕ → ℝ≥0) (h : Fin k → ℕ → Z4 → ℝ) (n : ℕ) (σ : Cfg) (i : Fin k) : ℝ :=
  Phi (J n) (a n) (h i n) σ / √(Sr (l n) (mu n) (J n) (t n) (a n))

/-- `phi_vec`, with a lower bound for the variance: a bound that holds along the sequence for all large `n` holds in the limit. -/
theorem phi_vec' (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (L : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec l mu a t J h (ns m) σ) ∂(μ (ns m) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (∀ b : ℝ, (∀ᶠ m in atTop, b ≤ ∫ σ, (∑ i, c i * vec l mu a t J h (ns m) σ i) ^ 2 ∂(μ (ns m) : Measure Cfg)) → b ≤ v) ∧
      (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  set g : ℕ → Z4 → ℝ := fun n x => ∑ i, c i * h i n x with hg
  set K := ∑ i, |c i| * H with hK
  have gK : ∀ n x, |g n x| ≤ K := fun n x => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh i n x) (abs_nonneg _))
  have T' := T.comp hn
  have hμ' := hn.eventually hμ
  -- linearity
  have lin : ∀ᶠ m in atTop, ∀ σ, ∑ i, c i * vec l mu a t J h (ns m) σ i = Phi (J (ns m)) (a (ns m)) (g (ns m)) σ / √(Sr (l (ns m)) (mu (ns m)) (J (ns m)) (t (ns m)) (a (ns m))) := by
    filter_upwards [T'.ev] with m ⟨h1, h2, _⟩ σ
    have : Phi (J (ns m)) (a (ns m)) (g (ns m)) σ = ∑ i, c i * Phi (J (ns m)) (a (ns m)) (h i (ns m)) σ := by
      by_cases gd : Good (a (ns m)) σ
      · unfold Phi
        simp only [ite_eq_left gd, ← tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun i _ => (good_sum h1 (hh i (ns m)) gd).mul_left (c i)]
        refine tsum_congr fun x => ?_
        unfold ww
        simp only [hg, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      · unfold Phi; simp only [ite_eq_right gd, mul_zero, sum_const_zero]
    rw [this, sum_div]
    exact sum_congr rfl fun i _ => by unfold vec; ring
  set V : ℕ → ℝ := fun m => (∫ σ, Phi (J (ns m)) (a (ns m)) (g (ns m)) σ ^ 2 ∂(μ (ns m) : Measure Cfg)) / Sr (l (ns m)) (mu (ns m)) (J (ns m)) (t (ns m)) (a (ns m)) with hV
  have Vb : ∀ᶠ m in atTop, V m ∈ Set.Icc 0 (K ^ 2) := hn.eventually (var_ratio T hμ gK)
  -- a convergent subsequence of the variances
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, fun b hb => ?_, ?_⟩
  · rw [Real.coe_toNNReal v hv.1]
    refine ge_of_tendsto Lv ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hb.and lin)] with m ⟨h1, h2⟩
    refine h1.trans_eq ?_
    simp only [h2, div_pow, Function.comp_apply, hV]
    rw [integral_div, Real.sq_sqrt (show 0 ≤ Sr _ _ _ _ _ from ENNReal.toReal_nonneg)]
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ρ : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let F : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := (L F).comp hφ.tendsto_atTop
  have l2 := (phi_gauss T' hμ' (h := fun m => g (ns m)) (fun m => gK _) u).comp hφ.tendsto_atTop
  have l3 : Tendsto (fun m => (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((Lv.neg.mul_const _).div_const 2))
  have l4 := l2.add l3
  rw [zero_add] at l4
  have e := tendsto_nhds_unique l1 (l4.congr' ?_)
  · have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ρ : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
      rw [← e]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
      push_cast; rfl
    rw [e', Real.coe_toNNReal v hv.1]
    push_cast; congr 1; ring
  · filter_upwards [hφ.tendsto_atTop.eventually lin] with m hm
    simp only [Function.comp_apply]
    change _ - (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ) + _ = _
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * vec l mu a t J h (ns (φ m)) σ i : ℝ) * Complex.I)
    rw [hm]

/-- **Consequence (a)**: let `h_1, …, h_k` be bounded test functions of any sign (they may depend on `n`).  If the vectors
`(Phi(h_1), …, Phi(h_k))/√S` converge in law along a subsequence `ns`, then the limit `ρ` is a centred Gaussian vector, possibly degenerate: every
linear combination of the coordinates has a centred normal law. -/
theorem phi_vec (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (L : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec l mu a t J h (ns m) σ) ∂(μ (ns m) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨v, -, h⟩ := phi_vec' T hμ hh hn L c
  exact ⟨v, h⟩

/-- **Tightness**: along every subsequence the vectors have a further subsequence that converges in law. -/
theorem phi_tight (T : Triv l mu a t J) (hμ : ∀ᶠ n in atTop, IsState (l n) (mu n) (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec l mu a t J h (ns (φ m)) σ) ∂(μ (ns (φ m)) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  have T' := T.comp hn
  have hμ' := hn.eventually hμ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T'.ev.and hμ')
  have g := fun m => hN (m + N) (Nat.le_add_left _ _)
  have vi : ∀ m i, Tm (NN (a (ns (m + N)))) fun σ => vec l mu a t J h (ns (m + N)) σ i := fun m i => by
    unfold vec; simp only [div_eq_mul_inv]; exact (tm_Phi (g m).1.1 (hh i _)).mul (Tm.const _)
  have vc : ∀ m, Measurable (vec l mu a t J h (ns (m + N))) := fun m => measurable_pi_iff.2 fun i => (vi m i).1
  let ν : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun m => ⟨(μ (ns (m + N)) : Measure Cfg).map (vec l mu a t J h (ns (m + N))),
    (Measure.isProbabilityMeasure_map_iff (vc m).aemeasurable).2 inferInstance⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) | μ ∈ Set.range ν} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal (k * H ^ 2 / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (k * H ^ 2 : ℝ)) |>.div_atTop (tendsto_pow_atTop (two_ne_zero)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hμ'
    obtain ⟨⟨h1, h2, h3, h4, _⟩, h5⟩ := g m
    have S0 := state_S h5 h1 h2 h3 h4
    set Q : Cfg → ℝ := fun σ => ∑ i, vec l mu a t J h (ns (m + N)) σ i ^ 2 with hQ
    have c := vc m
    have Qi : ∀ i, Integrable (fun σ => vec l mu a t J h (ns (m + N)) σ i ^ 2) (μ (ns (m + N)) : Measure Cfg) := fun i => tm_int h1 h2 h3 h5 ((vi m i).pow 2)
    have QI : Integrable Q (μ (ns (m + N)) : Measure Cfg) := by rw [hQ]; exact integrable_finsetSum _ fun i _ => Qi i
    have q0 : ∀ σ, 0 ≤ Q σ := fun σ => sum_nonneg fun _ _ => sq_nonneg _
    have qi : ∫ σ, Q σ ∂(μ (ns (m + N)) : Measure Cfg) ≤ k * H ^ 2 := by
      rw [hQ, integral_finsetSum _ fun i _ => Qi i]
      refine (sum_le_card_nsmul _ _ (H ^ 2) fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
      unfold vec
      simp only [div_pow, Real.sq_sqrt S0.le]
      rw [integral_div, div_le_iff₀ S0]
      exact var_le h1 h2 h3 h5 (hh i _)
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (μ (ns (m + N)) : Measure Cfg).map (vec l mu a t J h (ns (m + N))) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply c (measurableSet_lt measurable_const measurable_norm)]
    have sub : vec l mu a t J h (ns (m + N)) ⁻¹' {x | r < ‖x‖} ⊆ {σ | r ^ 2 ≤ Q σ} := fun σ hσ => by
      have hσ : r < ‖vec l mu a t J h (ns (m + N)) σ‖ := hσ
      change r ^ 2 ≤ Q σ
      by_contra k'
      rw [not_le] at k'
      refine absurd hσ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (single_le_sum (f := fun i => vec l mu a t J h (ns (m + N)) σ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ρ, -, ψ, hψ, L⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := ν) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + N, fun x y h => Nat.add_lt_add_right (hψ h) N, ρ, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 L F).congr fun m => ?_
  exact integral_map (vc (ψ m)).aemeasurable F.continuous.aestronglyMeasurable

end vec

end DSTriviality.Phi4
