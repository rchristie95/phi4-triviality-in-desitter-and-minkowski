module

public import DSTriviality.IsingState

/-!
# Gaussian limits for the Ising bond model on the sphere

`Phi J a h σ = a³ √J ∑ Ω(x)³ h(x) σ_x` is the average of the field against `h`, and `S = ⟨Phi(1)²⟩` is its variance for `h = 1`.
From `W/S² → 0` and Newman's inequalities (proved in `IsingNewman.lean`), for bounded test functions `h_n` of any sign,
`⟨exp(i u Phi(h_n)/√S_n)⟩ - exp(-½ u² ⟨Phi(h_n)²⟩/S_n) → 0` (`gauss_core`, `ising_gauss`).  So the normalised total average converges in law to a standard
Gaussian (`ising_total`), and every limit in law of `(Phi(h_1), …, Phi(h_k))/√S` is a centred Gaussian vector (`ising_vec`); such limits exist (`ising_tight`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos ising ising_law)
open GaussLimit (qf diff_gauss)

/-- The weight `a³ √J Ω³ h`. -/
noncomputable def ww (J : ℝ≥0) (a : ℝ) (h : Z4 → ℝ) (x : Z4) : ℝ := a ^ 3 * √J * Om a x ^ 3 * h x

/-- The average of the field against `h`. -/
noncomputable def Phi (J : ℝ≥0) (a : ℝ) (h : Z4 → ℝ) (σ : Conf) : ℝ := fld (ww J a h) σ

/-- The variance `S` of the total average, as a real number. -/
noncomputable def Sr (J : ℝ≥0) (t a : ℝ) : ℝ := (SP J (isG J t a) a).toReal

variable {J : ℝ≥0} {t a : ℝ} {μ : ProbabilityMeasure Conf}

lemma Om_summable (ha : 0 < a) (h1 : a ≤ 1) : Summable fun x : Z4 => Om a x ^ 3 :=
  summable_of_sum_le (c := 40000 / a ^ 4) (fun x => by have := Om_pos a x; positivity) fun s => by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact sum_Om ha h1 s

lemma ww_summable (ha : 0 < a) (h1 : a ≤ 1) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) : Summable (ww J a h) := by
  refine Summable.of_norm_bounded (((Om_summable ha h1).mul_left (a ^ 3 * √J)).mul_right H) fun x => ?_
  have := Om_pos a x
  have k : 0 ≤ a ^ 3 * √J * Om a x ^ 3 := by positivity
  unfold ww
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg k]
  exact mul_le_mul_of_nonneg_left (hh x) k

lemma SI_fin (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) : SI (isG J t a) a ≠ ∞ := by
  have o : ∑' x : Z4, (omw a x : ℝ≥0∞) ≠ ∞ := by
    simp only [omw_enn]
    exact (Om_summable ha h1).tsum_ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top o o) ?_
  unfold SI
  rw [← ENNReal.tsum_mul_right]
  refine le_trans (_root_.tsum_le_tsum (g := fun q : Z4 × Z4 => (omw a q.1 : ℝ≥0∞) * omw a q.2) fun q => mul_le_of_le_one_right zero_le (isG_le_one ht _ _)) ?_
  rw [_root_.tsum_prod (f := fun x y : Z4 => (omw a x : ℝ≥0∞) * omw a y)]
  exact le_of_eq (tsum_congr fun x => ENNReal.tsum_mul_left)

lemma SP_fin (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) : SP J (isG J t a) a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (SI_fin ha h1 ht)

/-- Finite sums are at most `S`. -/
lemma S_fin_le (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (V : Finset Z4) :
    ∑ x ∈ V, ∑ y ∈ V, ww J a 1 x * ww J a 1 y * (isG J t a x y).toReal ≤ Sr J t a := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have k := ENNReal.toReal_mono (SI_fin (J := J) ha h1 ht) (_root_.sum_le_tsum (V ×ˢ V))
  rw [ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one ht _ _)), sum_product] at k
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
  calc _ = a ^ 6 * (√(J : ℝ) * √J) * (Om a x ^ 3 * Om a y ^ 3 * (isG J t a x y).toReal) := by ring
    _ = _ := by rw [this]

/-- `S = ⟨Phi(1)²⟩`. -/
theorem S_eq (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState J t a μ) : ∫ σ, Phi J a 1 σ ^ 2 ∂(μ : Measure Conf) = Sr J t a := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have hw : Summable (ww J a 1) := ww_summable (H := 1) ha h1 fun x => by simp
  have l := mom_lim hw 2 μ
  have e : ∀ N, ∫ σ, (∑ x ∈ zb N, ww J a 1 x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf) = ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a 1 x * ww J a 1 y * (isG J t a x y).toReal := fun N => by
    rw [← two_fin ht hμ]; simp only [sq]
  simp only [e] at l
  refine tendsto_nhds_unique l ?_
  have hs := (ENNReal.summable_toReal (SI_fin (J := J) (t := t) ha h1 ht)).hasSum
  rw [← ENNReal.tsum_toReal_eq fun q => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one ht _ _))] at hs
  have p : Tendsto (fun N => zb N ×ˢ zb N) atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (zb_mono h) (zb_mono h)) fun q =>
    ⟨max (nrm q.1) (nrm q.2), mem_product.2 ⟨mem_zb.2 (le_max_left _ _), mem_zb.2 (le_max_right _ _)⟩⟩
  have l2 := (hs.comp p).const_mul (a ^ 6 * (J : ℝ))
  have r : a ^ 6 * (J : ℝ) * (∑' q : Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2 * isG J t a q.1 q.2).toReal = Sr J t a := by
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
  calc _ = a ^ 6 * (√(J : ℝ) * √J) * (Om a x ^ 3 * Om a y ^ 3 * (isG J t a x y).toReal) := by ring
    _ = _ := by rw [this]

/-- `S > 0`. -/
lemma S_pos (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hJ : 0 < J) : 0 < Sr J t a := by
  obtain ⟨μ, hμ⟩ := exists_state J t a
  have g : (isG J t a 0 0).toReal = 1 := by
    rw [← state_two ht hμ]
    obtain ⟨m, hm, L⟩ := hμ
    refine tendsto_nhds_unique (cont_lim L (F := fun σ => (σ 0 : ℝ) * σ 0) (by fun_prop)) (tendsto_const_nhds.congr fun k => ?_)
    have v0 : (0 : Z4) ∈ zb (m k) := mem_zb.2 (by simp [nrm])
    rw [law_int]
    have : ∀ s : zb (m k) → ZMod 2, ((ext (zb (m k)) s 0 : Set.Icc (-1 : ℝ) 1) : ℝ) * (ext (zb (m k)) s 0 : Set.Icc (-1 : ℝ) 1) = 1 := fun s => by
      rw [ext_in s ⟨0, v0⟩]; unfold sg; split_ifs <;> norm_num
    simp only [this, one_mul]
    exact (div_self (pt_pos J t a _).ne').symm
  have k := S_fin_le (J := J) ha h1 ht {0}
  simp only [sum_singleton, g, mul_one] at k
  refine lt_of_lt_of_le ?_ k
  have := Om_pos a (0 : Z4)
  have : (0 : ℝ) < J := hJ
  unfold ww
  rw [Pi.one_apply]
  positivity

/-- For nonnegative `h ≤ H`: `3 ⟨Phi²⟩² - ⟨Phi⁴⟩ ≤ H⁴ W`. -/
lemma cum_le (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ H)
    (hW : WP J (isU J t a) a ≠ ∞) :
    3 * (∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf)) ^ 2 - ∫ σ, Phi J a h σ ^ 4 ∂(μ : Measure Conf) ≤ H ^ 4 * (WP J (isU J t a) a).toReal := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have H0 : 0 ≤ H := (h0 0).trans (hh 0)
  have hw : Summable (ww J a h) := ww_summable (H := H) ha h1 fun x => by rw [abs_of_nonneg (h0 x)]; exact hh x
  have w0 : ∀ x, 0 ≤ ww J a h x := fun x => by have := Om_pos a x; have := h0 x; unfold ww; positivity
  refine le_of_tendsto' ((((mom_lim hw 2 μ).pow 2).const_mul 3).sub (mom_lim hw 4 μ)) fun N => (cum_fin ht hμ (zb N) w0).trans ?_
  set V := zb N
  have UT : ∀ x y z u, isU J t a x y z u ≠ ∞ := fun x y z u => by
    have T := fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a) ht x y)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (T x y) (T z u), ENNReal.mul_ne_top (T x z) (T y u)⟩, ENNReal.mul_ne_top (T x u) (T y z)⟩) tsub_le_self
  have k := ENNReal.toReal_mono hW (mul_le_mul_right (_root_.sum_le_tsum (f := fun q : Z4 × Z4 × Z4 × Z4 =>
    (omw a q.1 : ℝ≥0∞) * omw a q.2.1 * omw a q.2.2.1 * omw a q.2.2.2 * isU J t a q.1 q.2.1 q.2.2.1 q.2.2.2) (V ×ˢ V ×ˢ V ×ˢ V)) (ENNReal.ofReal (a ^ 12 * (J : ℝ) ^ 2)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top (by finiteness) (UT _ _ _ _), sum_product] at k
  simp only [sum_product] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun u _ => ?_
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, omw_coe]
  have U0 : 0 ≤ (isU J t a x y z u).toReal := ENNReal.toReal_nonneg
  have o := fun x : Z4 => Om_pos a x
  have sJ : √(J : ℝ) ^ 4 = J ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt J0]
  have hp : h x * h y * (h z * h u) ≤ H ^ 4 := by
    calc _ ≤ H * H * (H * H) := mul_le_mul (mul_le_mul (hh x) (hh y) (h0 y) H0) (mul_le_mul (hh z) (hh u) (h0 u) H0) (mul_nonneg (h0 z) (h0 u)) (mul_nonneg H0 H0)
      _ = _ := by ring
  have C0 : 0 ≤ a ^ 12 * (J : ℝ) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (isU J t a x y z u).toReal) := by
    have := o x; have := o y; have := o z; have := o u; positivity
  unfold ww
  calc _ = h x * h y * (h z * h u) * (a ^ 12 * √(J : ℝ) ^ 4 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (isU J t a x y z u).toReal)) := by ring
    _ = h x * h y * (h z * h u) * (a ^ 12 * (J : ℝ) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * Om a z ^ 3 * Om a u ^ 3 * (isU J t a x y z u).toReal)) := by rw [sJ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp C0

/-- `⟨Phi(h)²⟩ ≤ H² S`. -/
lemma var_le (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState J t a μ) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) :
    ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf) ≤ H ^ 2 * Sr J t a := by
  have hw : Summable (ww J a h) := ww_summable (H := H) ha h1 hh
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0)
  refine le_of_tendsto' (mom_lim hw 2 μ) fun N => ?_
  have e : ∫ σ, (∑ x ∈ zb N, ww J a h x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf) = ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * (isG J t a x y).toReal := by
    rw [← two_fin ht hμ]; simp only [sq]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S_fin_le ha h1 ht (zb N)) (sq_nonneg H))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hp : h x * h y ≤ H ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]; exact mul_le_mul (hh x) (hh y) (abs_nonneg _) H0
  have := Om_pos a x
  have := Om_pos a y
  have g0 : 0 ≤ (isG J t a x y).toReal := ENNReal.toReal_nonneg
  have C0 : 0 ≤ (a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (isG J t a x y).toReal) := by positivity
  unfold ww
  rw [Pi.one_apply, Pi.one_apply]
  calc _ = h x * h y * ((a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (isG J t a x y).toReal)) := by ring
    _ ≤ H ^ 2 * ((a ^ 3 * √(J : ℝ)) ^ 2 * (Om a x ^ 3 * Om a y ^ 3 * (isG J t a x y).toReal)) := mul_le_mul_of_nonneg_right hp C0
    _ = _ := by ring

lemma Phi_cont (ha : 0 < a) (h1 : a ≤ 1) {h : Z4 → ℝ} {H : ℝ} (hh : ∀ x, |h x| ≤ H) : Continuous (Phi J a h) := fld_cont (ww_summable ha h1 hh)

lemma Phi_add (ha : 0 < a) (h1 : a ≤ 1) {h g : Z4 → ℝ} {H G : ℝ} (hh : ∀ x, |h x| ≤ H) (hg : ∀ x, |g x| ≤ G) (p q : ℝ) (σ : Conf) :
    Phi J a (fun x => p * h x + q * g x) σ = p * Phi J a h σ + q * Phi J a g σ := by
  unfold Phi
  rw [← fld_add (ww_summable ha h1 hh) (ww_summable ha h1 hg)]
  congr 1; ext x; unfold ww; ring

/-- The moment generating function for a nonnegative test function. -/
lemma mgf_near (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hJ : 0 < J) (hμ : IsState J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ H)
    (hW : WP J (isU J t a) a ≠ ∞) :
    |∫ σ, Real.exp (Phi J a h σ / √(Sr J t a)) ∂(μ : Measure Conf) - Real.exp ((∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf)) / Sr J t a / 2)|
      ≤ Real.exp (H ^ 2 / 2) * (H ^ 4 / 24) * ((WP J (isU J t a) a).toReal / Sr J t a ^ 2) := by
  set S := Sr J t a with hS
  have S0 : 0 < S := S_pos ha h1 ht hJ
  have sS : 0 < √S := Real.sqrt_pos.2 S0
  have ha' : ∀ x, |h x| ≤ H := fun x => by rw [abs_of_nonneg (h0 x)]; exact hh x
  have hw := ww_summable (J := J) ha h1 ha'
  have w0 : ∀ x, 0 ≤ ww J a h x := fun x => by have := Om_pos a x; have := h0 x; unfold ww; positivity
  have e : ∀ σ, fld (fun x => 1 / √S * ww J a h x + 0 * ww J a h x) σ = Phi J a h σ / √S := fun σ => by
    rw [fld_add hw hw]; unfold Phi; ring
  obtain ⟨n1, n2⟩ := state_newman ht hμ (w := fun x => 1 / √S * ww J a h x + 0 * ww J a h x) ((hw.mul_left _).add (hw.mul_left _)) fun x => by
    have := w0 x; positivity
  simp only [e, div_pow] at n1 n2
  have s2 : √S ^ 2 = S := Real.sq_sqrt S0.le
  have s4 : √S ^ 4 = S ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2]
  rw [s2, integral_div] at n1 n2
  rw [s4, integral_div] at n1
  set v := ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf) with hv
  set f := ∫ σ, Phi J a h σ ^ 4 ∂(μ : Measure Conf) with hf
  have c := cum_le ha h1 ht hμ h0 hh hW
  have V := var_le ha h1 ht hμ ha'
  rw [← hv, ← hf] at c
  rw [← hv, ← hS] at V
  have pc : Continuous (Phi J a h) := Phi_cont ha h1 ha'
  have ep : 0 < ∫ σ, Real.exp (Phi J a h σ / √S) ∂(μ : Measure Conf) := integral_exp_pos (cont_int _ (by fun_prop) _)
  set M := ∫ σ, Real.exp (Phi J a h σ / √S) ∂(μ : Measure Conf) with hM
  set w := (WP J (isU J t a) a).toReal with hw'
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
theorem gauss_core {a t : ℕ → ℝ} {J : ℕ → ℝ≥0} {μ : ℕ → ProbabilityMeasure Conf} (ha : ∀ n, 0 < a n) (h1 : ∀ n, a n ≤ 1) (ht : ∀ n, 0 ≤ t n) (hJ : ∀ n, 0 < J n)
    (hμ : ∀ n, IsState (J n) (t n) (a n) (μ n)) (hW : ∀ n, WP (J n) (isU (J n) (t n) (a n)) (a n) ≠ ∞)
    (lim : Tendsto (fun n => (WP (J n) (isU (J n) (t n) (a n)) (a n)).toReal / Sr (J n) (t n) (a n) ^ 2) atTop (𝓝 0))
    {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) (h n) σ / √(Sr (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Conf)
      - (Real.exp (-((∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Conf)) / Sr (J n) (t n) (a n)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hh 0 0)
  set S : ℕ → ℝ := fun n => Sr (J n) (t n) (a n) with hS
  have S0 : ∀ n, 0 < S n := fun n => S_pos (ha n) (h1 n) (ht n) (hJ n)
  -- positive and negative parts
  set hp : ℕ → Z4 → ℝ := fun n x => max (h n x) 0 with hhp
  set hm : ℕ → Z4 → ℝ := fun n x => max (-h n x) 0 with hhm
  have p0 : ∀ n x, 0 ≤ hp n x := fun _ _ => le_max_right _ _
  have m0 : ∀ n x, 0 ≤ hm n x := fun _ _ => le_max_right _ _
  have pH : ∀ n x, hp n x ≤ H := fun n x => max_le ((le_abs_self _).trans (hh n x)) H0
  have mH : ∀ n x, hm n x ≤ H := fun n x => max_le ((neg_le_abs _).trans (hh n x)) H0
  have pa : ∀ n x, |hp n x| ≤ H := fun n x => by rw [abs_of_nonneg (p0 n x)]; exact pH n x
  have ma : ∀ n x, |hm n x| ≤ H := fun n x => by rw [abs_of_nonneg (m0 n x)]; exact mH n x
  set A : ℕ → Conf → ℝ := fun n σ => Phi (J n) (a n) (hp n) σ / √(S n) with hA
  set B : ℕ → Conf → ℝ := fun n σ => Phi (J n) (a n) (hm n) σ / √(S n) with hB
  have Ac : ∀ n, Continuous (A n) := fun n => (Phi_cont (ha n) (h1 n) (pa n)).div_const _
  have Bc : ∀ n, Continuous (B n) := fun n => (Phi_cont (ha n) (h1 n) (ma n)).div_const _
  have Pc : ∀ n, Continuous fun σ => (A n σ, B n σ) := fun n => (Ac n).prodMk (Bc n)
  have AB : ∀ n σ, A n σ - B n σ = Phi (J n) (a n) (h n) σ / √(S n) := fun n σ => by
    have := Phi_add (J := J n) (ha n) (h1 n) (pa n) (ma n) 1 (-1) σ
    have e : (fun x => 1 * hp n x + -1 * hm n x) = h n := by
      ext x
      simp only [hhp, hhm]
      rcases le_total 0 (h n x) with k | k
      · rw [max_eq_left k, max_eq_right (by linarith)]; ring
      · rw [max_eq_right k, max_eq_left (by linarith)]; ring
    rw [e] at this
    rw [this]; simp only [hA, hB]; ring
  let ν : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨(μ n : Measure Conf).map fun σ => (A n σ, B n σ),
    (Measure.isProbabilityMeasure_map_iff (Pc n).measurable.aemeasurable).2 inferInstance⟩
  have νi : ∀ n {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E), AEStronglyMeasurable F (ν n : Measure (ℝ × ℝ)) →
      ∫ x, F x ∂(ν n : Measure (ℝ × ℝ)) = ∫ σ, F (A n σ, B n σ) ∂(μ n : Measure Conf) := fun n E _ _ F hF => integral_map (Pc n).measurable.aemeasurable hF
  -- the quadratic form
  set α : ℕ → ℝ := fun n => ∫ σ, A n σ ^ 2 ∂(μ n : Measure Conf) with hα
  set β : ℕ → ℝ := fun n => ∫ σ, A n σ * B n σ ∂(μ n : Measure Conf) with hβ
  set γ : ℕ → ℝ := fun n => ∫ σ, B n σ ^ 2 ∂(μ n : Measure Conf) with hγ
  have quad : ∀ n p q, ∫ σ, (p * A n σ + q * B n σ) ^ 2 ∂(μ n : Measure Conf) = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := fun n p q => by
    have ac := Ac n
    have bc := Bc n
    have e : ∀ σ, (p * A n σ + q * B n σ) ^ 2 = p ^ 2 * A n σ ^ 2 + 2 * p * q * (A n σ * B n σ) + q ^ 2 * B n σ ^ 2 := fun σ => by ring
    simp only [e]
    rw [integral_add (cont_int _ (by fun_prop) _) (cont_int _ (by fun_prop) _), integral_add (cont_int _ (by fun_prop) _) (cont_int _ (by fun_prop) _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [hα, hβ, hγ]; ring
  have sq2 : ∀ n, √(S n) ^ 2 = S n := fun n => Real.sq_sqrt (S0 n).le
  have vb : ∀ n {g : Z4 → ℝ}, (∀ x, |g x| ≤ H) → ∫ σ, (Phi (J n) (a n) g σ / √(S n)) ^ 2 ∂(μ n : Measure Conf) ≤ H ^ 2 := fun n g hg => by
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
    have ac := Ac n
    have bc := Bc n
    refine (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (Pc n).measurable.aemeasurable).2 ?_
    exact cont_int (fun σ => Real.exp (p * A n σ + q * B n σ)) (by fun_prop) _
  have sym : ∀ n, (ν n : Measure (ℝ × ℝ)).map Neg.neg = ν n := fun n => by
    change ((μ n : Measure Conf).map fun σ => (A n σ, B n σ)).map Neg.neg = (μ n : Measure Conf).map fun σ => (A n σ, B n σ)
    rw [Measure.map_map measurable_neg (Pc n).measurable]
    conv_rhs => rw [← state_sym (hμ n), Measure.map_map (Pc n).measurable flipC_cont.measurable]
    congr 1
    ext σ
    · simp only [Function.comp_apply, hA, Phi, fld_flip, Prod.fst_neg]; ring
    · simp only [Function.comp_apply, hB, Phi, fld_flip, Prod.snd_neg]; ring
  have key : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(ν n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0) := fun p q p1 q1 => by
    set K := (p + q) * H with hK
    refine squeeze_zero_norm (a := fun n => Real.exp (K ^ 2 / 2) * (K ^ 4 / 24) * ((WP (J n) (isU (J n) (t n) (a n)) (a n)).toReal / Sr (J n) (t n) (a n) ^ 2)) (fun n => ?_)
      (by simpa using lim.const_mul (Real.exp (K ^ 2 / 2) * (K ^ 4 / 24)))
    have m := mgf_near (ha n) (h1 n) (ht n) (hJ n) (hμ n) (h := fun x => p * hp n x + q * hm n x) (H := K)
      (fun x => add_nonneg (mul_nonneg p1 (p0 n x)) (mul_nonneg q1 (m0 n x)))
      (fun x => by rw [hK, add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (pH n x) p1) (mul_le_mul_of_nonneg_left (mH n x) q1)) (hW n)
    have e : ∀ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ / √(S n) = p * A n σ + q * B n σ := fun σ => by
      rw [Phi_add (ha n) (h1 n) (pa n) (ma n)]; simp only [hA, hB]; ring
    have e2 : (∫ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ ^ 2 ∂(μ n : Measure Conf)) / S n / 2 = qf (α n) (β n) (γ n) p q := by
      unfold qf
      rw [← quad, ← integral_div]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [← e, div_pow, sq2]
    change |∫ σ, Real.exp (Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ / √(S n)) ∂(μ n : Measure Conf)
      - Real.exp ((∫ σ, Phi (J n) (a n) (fun x => p * hp n x + q * hm n x) σ ^ 2 ∂(μ n : Measure Conf)) / S n / 2)| ≤ _ at m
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
structure Triv (a t : ℕ → ℝ) (J : ℕ → ℝ≥0) : Prop where
  ev : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ 0 ≤ t n ∧ 0 < J n ∧ WP (J n) (isU (J n) (t n) (a n)) (a n) ≠ ∞
  lim : Tendsto (fun n => (WP (J n) (isU (J n) (t n) (a n)) (a n)).toReal / Sr (J n) (t n) (a n) ^ 2) atTop (𝓝 0)

lemma Triv.comp {a t : ℕ → ℝ} {J : ℕ → ℝ≥0} (h : Triv a t J) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Triv (fun k => a (ns k)) (fun k => t (ns k)) fun k => J (ns k) := ⟨hn.eventually h.ev, h.lim.comp hn⟩

/-- `Triv` for the Ising bond model, from the hypotheses of `ising_w`. -/
theorem ising_triv {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0} (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {a t : ℕ → ℝ} {J : ℕ → ℝ≥0}
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ᶠ n in atTop, IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) (J n) (t n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ →
      |(isG (J n) (t n) (a n) x y).toReal / isG0 (J n) (x - y) - 1| ≤ δ) : Triv a t J := by
  have w := ising_w C0 c0 h4 h6 ha h flt
  have g : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ 1 ∧ 0 ≤ t n ∧ 0 < J n ∧ WP (J n) (isU (J n) (t n) (a n)) (a n) ≠ ∞ := by
    filter_upwards [h, ha.eventually (ge_mem_nhds one_pos), w.eventually (gt_mem_nhds one_pos)] with n hn h1 hw
    refine ⟨hn.pos, h1, hn.t0, ?_, fun e => ?_⟩
    · rcases eq_or_ne (J n) 0 with e | e
      · have := hn.crit.C10
        rw [e] at this
        norm_num at this
      · exact pos_iff_ne_zero.2 e
    · rw [e, ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top (SP_fin hn.pos h1 hn.t0))] at hw
      exact absurd hw (by simp)
  refine ⟨g, ?_⟩
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_pow, Sr]

variable {a t : ℕ → ℝ} {J : ℕ → ℝ≥0} {μ : ℕ → ProbabilityMeasure Conf}

/-- **Gaussian limits**: `⟨exp(i u Phi(h_n)/√S_n)⟩ - exp(-½ u² ⟨Phi(h_n)²⟩/S_n) → 0` for bounded `h_n` of any sign. -/
theorem ising_gauss (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) (h n) σ / √(Sr (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Conf)
      - (Real.exp (-((∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Conf)) / Sr (J n) (t n) (a n)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T.ev.and hμ)
  have k := fun n => hN (n + N) (Nat.le_add_left _ _)
  rw [← tendsto_add_atTop_iff_nat N]
  exact gauss_core (a := fun n => a (n + N)) (t := fun n => t (n + N)) (J := fun n => J (n + N)) (μ := fun n => μ (n + N)) (fun n => (k n).1.1)
    (fun n => (k n).1.2.1) (fun n => (k n).1.2.2.1) (fun n => (k n).1.2.2.2.1) (fun n => (k n).2) (fun n => (k n).1.2.2.2.2)
    (T.lim.comp (tendsto_add_atTop_nat N)) (h := fun n => h (n + N)) (fun n => hh _) u

/-- The variance of `Phi(h)/√S` is at most `H²`. -/
lemma var_ratio (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) {h : ℕ → Z4 → ℝ} {H : ℝ} (hh : ∀ n x, |h n x| ≤ H) :
    ∀ᶠ n in atTop, (∫ σ, Phi (J n) (a n) (h n) σ ^ 2 ∂(μ n : Measure Conf)) / Sr (J n) (t n) (a n) ∈ Set.Icc 0 (H ^ 2) := by
  filter_upwards [T.ev, hμ] with n ⟨h1, h2, h3, h4, _⟩ h5
  have S0 := S_pos h1 h2 h3 h4
  exact ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) S0.le, (div_le_iff₀ S0).2 (var_le h1 h2 h3 h5 (hh n))⟩

/-- The normalised total average, for `h = 1`: its characteristic function tends to `exp(-u²/2)`. -/
theorem ising_total (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * (Phi (J n) (a n) 1 σ / √(Sr (J n) (t n) (a n))) : ℝ) * Complex.I) ∂(μ n : Measure Conf)) atTop
      (𝓝 (charFun (gaussianReal 0 1) u)) := by
  have g := ising_gauss T hμ (h := fun _ => 1) (H := 1) (fun n x => by simp) u
  have e : charFun (gaussianReal 0 1) u = (Real.exp (-1 * u ^ 2 / 2) : ℂ) := by
    rw [charFun_gaussianReal]; push_cast; congr 1; ring
  rw [e]
  have := g.add_const (Real.exp (-1 * u ^ 2 / 2) : ℂ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [T.ev, hμ] with n ⟨h1, h2, h3, h4, _⟩ h5
  rw [S_eq h1 h2 h3 h5, div_self (S_pos h1 h2 h3 h4).ne', sub_add_cancel]

section vec
variable {k : ℕ} {h : Fin k → ℕ → Z4 → ℝ} {H : ℝ}

/-- The vector `(Phi(h_1), …, Phi(h_k))/√S`. -/
noncomputable def vec (a t : ℕ → ℝ) (J : ℕ → ℝ≥0) (h : Fin k → ℕ → Z4 → ℝ) (n : ℕ) (σ : Conf) (i : Fin k) : ℝ :=
  Phi (J n) (a n) (h i n) σ / √(Sr (J n) (t n) (a n))

/-- `ising_vec`, with a lower bound for the variance: a bound that holds along the sequence for all large `n` holds in the limit. -/
theorem ising_vec' (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (L : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec a t J h (ns m) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (∀ b : ℝ, (∀ᶠ m in atTop, b ≤ ∫ σ, (∑ i, c i * vec a t J h (ns m) σ i) ^ 2 ∂(μ (ns m) : Measure Conf)) → b ≤ v) ∧
      (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  set g : ℕ → Z4 → ℝ := fun n x => ∑ i, c i * h i n x with hg
  set K := ∑ i, |c i| * H with hK
  have gK : ∀ n x, |g n x| ≤ K := fun n x => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh i n x) (abs_nonneg _))
  have T' := T.comp hn
  have hμ' := hn.eventually hμ
  -- linearity
  have lin : ∀ᶠ m in atTop, ∀ σ, ∑ i, c i * vec a t J h (ns m) σ i = Phi (J (ns m)) (a (ns m)) (g (ns m)) σ / √(Sr (J (ns m)) (t (ns m)) (a (ns m))) := by
    filter_upwards [T'.ev] with m ⟨h1, h2, _⟩ σ
    have : Phi (J (ns m)) (a (ns m)) (g (ns m)) σ = ∑ i, c i * Phi (J (ns m)) (a (ns m)) (h i (ns m)) σ := by
      unfold Phi fld
      simp only [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun i _ => (fld_sum (ww_summable h1 h2 (hh i (ns m))) σ).mul_left (c i)]
      refine tsum_congr fun x => ?_
      unfold ww
      simp only [hg, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [this, sum_div]
    exact sum_congr rfl fun i _ => by unfold vec; ring
  set V : ℕ → ℝ := fun m => (∫ σ, Phi (J (ns m)) (a (ns m)) (g (ns m)) σ ^ 2 ∂(μ (ns m) : Measure Conf)) / Sr (J (ns m)) (t (ns m)) (a (ns m)) with hV
  have Vb : ∀ᶠ m in atTop, V m ∈ Set.Icc 0 (K ^ 2) := hn.eventually (var_ratio T hμ gK)
  -- a convergent subsequence of the variances
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, fun b hb => ?_, ?_⟩
  · rw [Real.coe_toNNReal v hv.1]
    refine ge_of_tendsto Lv ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hb.and lin)] with m ⟨h1, h2⟩
    refine h1.trans_eq ?_
    simp only [h2, div_pow, Function.comp_apply, hV]
    rw [integral_div, Real.sq_sqrt (show 0 ≤ Sr _ _ _ from ENNReal.toReal_nonneg)]
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ρ : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let F : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := (L F).comp hφ.tendsto_atTop
  have l2 := (ising_gauss T' hμ' (h := fun m => g (ns m)) (fun m => gK _) u).comp hφ.tendsto_atTop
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
    change _ = Complex.exp ((u * ∑ i, c i * vec a t J h (ns (φ m)) σ i : ℝ) * Complex.I)
    rw [hm]

/-- **Consequence (a)**: let `h_1, …, h_k` be bounded test functions of any sign (they may depend on `n`).  If the vectors
`(Phi(h_1), …, Phi(h_k))/√S` converge in law along a subsequence `ns`, then the limit `ρ` is a centred Gaussian vector, possibly degenerate: every
linear combination of the coordinates has a centred normal law. -/
theorem ising_vec (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (L : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec a t J h (ns m) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨v, -, h⟩ := ising_vec' T hμ hh hn L c
  exact ⟨v, h⟩

/-- **Tightness**: along every subsequence the vectors have a further subsequence that converges in law. -/
theorem ising_tight (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) (hh : ∀ i n x, |h i n x| ≤ H)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (vec a t J h (ns (φ m)) σ) ∂(μ (ns (φ m)) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  have T' := T.comp hn
  have hμ' := hn.eventually hμ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T'.ev.and hμ')
  have g := fun m => hN (m + N) (Nat.le_add_left _ _)
  have vc : ∀ m, Continuous (vec a t J h (ns (m + N))) := fun m => continuous_pi fun i => (Phi_cont (g m).1.1 (g m).1.2.1 (hh i _)).div_const _
  let ν : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun m => ⟨(μ (ns (m + N)) : Measure Conf).map (vec a t J h (ns (m + N))),
    (Measure.isProbabilityMeasure_map_iff (vc m).measurable.aemeasurable).2 inferInstance⟩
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
    have S0 := S_pos h1 h2 h3 h4
    set Q : Conf → ℝ := fun σ => ∑ i, vec a t J h (ns (m + N)) σ i ^ 2 with hQ
    have c := vc m
    have Qc : Continuous Q := by rw [hQ]; fun_prop
    have q0 : ∀ σ, 0 ≤ Q σ := fun σ => sum_nonneg fun _ _ => sq_nonneg _
    have qi : ∫ σ, Q σ ∂(μ (ns (m + N)) : Measure Conf) ≤ k * H ^ 2 := by
      rw [hQ, integral_finsetSum _ fun i _ => cont_int _ (by fun_prop) _]
      refine (sum_le_card_nsmul _ _ (H ^ 2) fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
      unfold vec
      simp only [div_pow, Real.sq_sqrt S0.le]
      rw [integral_div, div_le_iff₀ S0]
      exact var_le h1 h2 h3 h5 (hh i _)
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) (cont_int Q Qc (μ (ns (m + N)) : Measure Conf)) (r ^ 2)
    change (μ (ns (m + N)) : Measure Conf).map (vec a t J h (ns (m + N))) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply c.measurable (measurableSet_lt measurable_const measurable_norm)]
    have sub : vec a t J h (ns (m + N)) ⁻¹' {x | r < ‖x‖} ⊆ {σ | r ^ 2 ≤ Q σ} := fun σ hσ => by
      have hσ : r < ‖vec a t J h (ns (m + N)) σ‖ := hσ
      change r ^ 2 ≤ Q σ
      by_contra k'
      rw [not_le] at k'
      refine absurd hσ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (single_le_sum (f := fun i => vec a t J h (ns (m + N)) σ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ρ, -, ψ, hψ, L⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := ν) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + N, fun x y h => Nat.add_lt_add_right (hψ h) N, ρ, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 L F).congr fun m => ?_
  exact integral_map (vc (ψ m)).measurable.aemeasurable F.continuous.aestronglyMeasurable

end vec

end DSTriviality.Current
