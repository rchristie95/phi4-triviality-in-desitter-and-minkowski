import RealTime.AdsMLim
import RealTime.WallSmall
import DSTriviality.SmallLim
/-!
# The limits are Gaussian

`gauss_law`: for the half-space model at small coupling with masses `m_n ≥ 0`, if the two-point functions converge, the characteristic functions converge to those of the Gaussian field.
The known theorem is for the spacings `1/L`; it is used with `L = ⌊1/a⌋`, and the difference of the smeared fields is small in mean square.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped NNReal
namespace RealTime.AdsM
open RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat DSTriviality.Dom RealTime.Gap
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg)

/-- A test function at a slightly different spacing. -/
lemma scale_near {f : E4 → ℝ} (hf : Inside f) : ∃ χ : E4 → ℝ, Inside χ ∧ (∀ y, 0 ≤ χ y) ∧ (∃ K : ℝ, 0 < K ∧ ∀ y, |f y| ≤ K * χ y) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ c in 𝓝 (1 : ℝ), ∀ y, |f y - c ^ 3 * f (c • y)| ≤ ε * χ y := by
  obtain ⟨δ, R, K, δ0, K0, H, M⟩ := cut_one hf
  obtain ⟨ρ, δ', M', T⟩ := tst_in hf
  have R1 : R ≤ 4 * |R| := by have := le_abs_self R; have := abs_nonneg R; linarith
  have one : ∀ {c : ℝ}, 1 / 2 < c → c < 2 → ∀ y, f y ≠ 0 ∨ f (c • y) ≠ 0 → chI δ (4 * |R|) y = 1 := fun {c} c1 c2 y hy => by
    rcases hy with k | k
    · obtain ⟨a, b⟩ := H y k
      exact chI_one δ0 (by linarith) (b.trans R1)
    · obtain ⟨a, b⟩ := H _ k
      have a : δ ≤ c * y 3 := a
      have b : ∑ i, (c * y i) ^ 2 ≤ R := b
      simp only [mul_pow] at b
      rw [← Finset.mul_sum] at b
      have S0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine chI_one δ0 (by nlinarith) ?_
      have := le_abs_self R
      have c4 : 1 / 4 ≤ c ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right c4 S0
      linarith
  refine ⟨chI δ (4 * |R|), chI_in δ0 _, chI_nn _ _, ⟨K, K0, fun y => ?_⟩, fun ε ε0 => ?_⟩
  · by_cases k : f y = 0
    · rw [k, abs_zero]; exact mul_nonneg K0.le (chI_nn _ _ _)
    · rw [one (c := 1) (by norm_num) (by norm_num) y (Or.inl k), mul_one]; exact M y
  have U := hf.1.uniformContinuous_of_tendsto_cocompact hf.2.1.is_zero_at_infty
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 U (ε / 2) (half_pos ε0)
  have ρ0 := T.ρ0
  have t1 : Tendsto (fun c : ℝ => |1 - c| * (2 * ρ + 1)) (𝓝 1) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t2 : Tendsto (fun c : ℝ => |1 - c ^ 3| * K) (𝓝 1) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num), gt_mem_nhds (show (1 : ℝ) < 2 by norm_num), t1.eventually (gt_mem_nhds η0), t2.eventually (gt_mem_nhds (half_pos ε0))] with c c1 c2 h1 h2 y
  by_cases k : f y ≠ 0 ∨ f (c • y) ≠ 0
  · rw [one c1 c2 y k, mul_one]
    have yb : ‖y‖ ≤ 2 * ρ := by
      rcases k with k | k
      · linarith [T.far y k]
      · have := T.far _ k
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
        nlinarith [norm_nonneg y]
    have d : dist y (c • y) < η := by
      rw [dist_eq_norm, show y - c • y = (1 - c) • y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      refine lt_of_le_of_lt ?_ h1
      gcongr; linarith
    have a := (hη d).le
    rw [Real.dist_eq] at a
    have b : |(1 - c ^ 3) * f (c • y)| ≤ ε / 2 := by
      rw [abs_mul]; exact le_trans (by gcongr; exact M _) h2.le
    calc |f y - c ^ 3 * f (c • y)| = |(f y - f (c • y)) + (1 - c ^ 3) * f (c • y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · push Not at k
    rw [k.1, k.2]; simpa using mul_nonneg ε0.le (chI_nn _ _ _)

/-- The characteristic functions of two fields that are close in mean square. -/
lemma chf_near {σ : ProbabilityMeasure Cfg} {X Y : Cfg → ℝ} (mX : MemLp X 2 (σ : Measure Cfg)) (mY : MemLp Y 2 (σ : Measure Cfg)) :
    ‖∫ φ, Complex.exp (Complex.I * (X φ : ℂ)) ∂(σ : Measure Cfg) - ∫ φ, Complex.exp (Complex.I * (Y φ : ℂ)) ∂(σ : Measure Cfg)‖ ≤ √(∫ φ, (X φ - Y φ) ^ 2 ∂(σ : Measure Cfg)) := by
  have im : ∀ {Z : Cfg → ℝ}, MemLp Z 2 (σ : Measure Cfg) → Integrable (fun φ => Complex.exp (Complex.I * (Z φ : ℂ))) (σ : Measure Cfg) := fun {Z} h => by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun φ => by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le)
    exact Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).const_mul _)
  have mD := mX.sub mY
  rw [← integral_sub (im mX) (im mY)]
  have pt : ∀ φ, ‖Complex.exp (Complex.I * (X φ : ℂ)) - Complex.exp (Complex.I * (Y φ : ℂ))‖ ≤ |X φ - Y φ| := fun φ => by
    have e : Complex.exp (Complex.I * (X φ : ℂ)) - Complex.exp (Complex.I * (Y φ : ℂ)) = Complex.exp ((Y φ : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((X φ - Y φ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc _ ≤ ∫ φ, |X φ - Y φ| ∂(σ : Measure Cfg) := norm_integral_le_of_norm_le (mD.integrable one_le_two).abs (ae_of_all _ pt)
    _ ≤ _ := by
      refine Real.le_sqrt_of_sq_le ?_
      have i2 : Integrable (fun φ => |X φ - Y φ| ^ 2) (σ : Measure Cfg) := mD.integrable_sq.congr (ae_of_all _ fun φ => (sq_abs _).symm)
      have := ProbabilityTheory.variance_nonneg (fun φ => |X φ - Y φ|) (σ : Measure Cfg)
      rw [ProbabilityTheory.variance_eq_sub (by simpa using mD.norm)] at this
      simp only [Pi.pow_apply, sq_abs] at this
      linarith

lemma aver_L2 {l b m a : ℝ} (hl : 0 < l) (a0 : 0 < a) (m0 : 0 ≤ m) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ) {f : E4 → ℝ} (kf : HasCompactSupport f) : MemLp (aver a f) 2 (σ : Measure Cfg) := by
  obtain ⟨s, h1, -⟩ := sites a0 kf kf
  have L := lin_loc s fun x => a ^ 3 * f fun i => a * x i
  rw [aver_sum h1]
  exact (memLp_two_iff_integrable_sq L.1.aestronglyMeasurable).2 (by simpa only [sq] using (st_half hl hσ).loc hl (fun x hx => (half_bd m0 hx).1) (L.mul L))

theorem gauss_law {l b r : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) (A : Scale.AllScales (phiSpin l b) r) (r0 : 0 < r) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n)
    (hσ : ∀ n, AdsState (phiSpin l b) (phiK 1 (-2 + m n)) (σ n)) {T : (E4 → ℝ) → (E4 → ℝ) → ℝ} (H : ∀ f h, Inside f → Inside h → Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 (T f h))) {f : E4 → ℝ} (hf : Inside f) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (aver (a n) f φ : ℂ)) ∂(σ n : Measure Cfg)) atTop (𝓝 (Real.exp (-T f f / 2) : ℂ)) := by
  have g := good_phi hl b
  set L : ℕ → ℕ := fun n => ⌊1 / a n⌋₊ with hL
  have ia : Tendsto (fun n => 1 / a n) atTop atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩)
  have Lt : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp ia
  have L1 : ∀ᶠ n in atTop, 0 < L n := Lt.eventually_gt_atTop 0
  have aL : Tendsto (fun n => a n * L n) atTop (𝓝 1) := by
    have low : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by simpa using ha.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (1 / a n)) (a0 n)
      rw [mul_one_div_cancel (a0 n).ne'] at this
      change 1 - a n ≤ a n * (⌊1 / a n⌋₊ : ℝ); linarith
    · have := mul_le_mul_of_nonneg_left (Nat.floor_le (by have := a0 n; positivity : 0 ≤ 1 / a n)) (a0 n).le
      rwa [mul_one_div_cancel (a0 n).ne'] at this
  set c : ℕ → ℝ := fun n => (a n * L n)⁻¹ with hc
  have ct : Tendsto c atTop (𝓝 1) := by have := aL.inv₀ one_ne_zero; rwa [inv_one] at this
  obtain ⟨χ, iχ, χ0, ⟨K, K0, fK⟩, near⟩ := scale_near hf
  set D : ℕ → E4 → ℝ := fun n y => f y - c n ^ 3 * f (c n • y) with hD
  -- the difference is small
  have DD : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |D n y| ≤ ε * χ y := fun ε ε0 => ct.eventually (near ε ε0)
  have kD : ∀ᶠ n in atTop, HasCompactSupport (D n) := (DD 1 one_pos).mono fun n h => iχ.2.1.mono fun y hy => by
    by_contra k
    have k : χ y = 0 := by simpa using k
    have := h y
    rw [k, mul_zero] at this
    exact hy (abs_nonpos_iff.1 this)
  have t := fun n => st_half hl (hσ n)
  have g0 := fun n x (hx : HS x) => (half_bd (m0 n) hx).1
  have gU := fun n x (hx : HS x) => (half_bd (m0 n) hx).2
  have bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |A2 (σ n) (a n) f (D n)| ≤ K * ε * A2 (σ n) (a n) χ χ ∧ |A2 (σ n) (a n) (D n) (D n)| ≤ ε * ε * A2 (σ n) (a n) χ χ := fun ε ε0 => by
    filter_upwards [DD ε ε0] with n h
    have z : ∀ x : Z4, ¬ HS x → χ (fun i => a n * x i) = 0 := fun x hx => ins_zero (a0 n) (ins_out iχ) hx
    have zD : ∀ x : Z4, ¬ HS x → D n (fun i => a n * x i) = 0 := fun x hx => by
      have := h fun i => a n * x i
      rw [z x hx, mul_zero] at this; exact abs_nonpos_iff.1 this
    have sc : ∀ p q : ℝ, A2 (σ n) (a n) (fun y => p * χ y) (fun y => q * χ y) = p * q * A2 (σ n) (a n) χ χ := fun p q => by
      have e1 := A2_lin hl (a0 n) (t n) (g0 n) iχ.2.1 iχ.2.1 (cmul_cpt iχ.2.1 q) p 0
      have e2 := A2_lin hl (a0 n) (t n) (g0 n) iχ.2.1 iχ.2.1 iχ.2.1 q 0
      simp only [zero_mul, add_zero] at e1 e2
      rw [e1, A2_symm, e2]; ring
    constructor
    · rw [← sc]
      exact A2_abs hl (a0 n) (t n) (g0 n) (gU n) (cmul_cpt iχ.2.1 K) (cmul_cpt iχ.2.1 ε) fK h fun x hx => ⟨ins_zero (a0 n) (ins_out hf) hx, zD x hx, by rw [z x hx, mul_zero], by rw [z x hx, mul_zero]⟩
    · rw [← sc]
      exact A2_abs hl (a0 n) (t n) (g0 n) (gU n) (cmul_cpt iχ.2.1 ε) (cmul_cpt iχ.2.1 ε) h h fun x hx => ⟨zD x hx, zD x hx, by rw [z x hx, mul_zero], by rw [z x hx, mul_zero]⟩
  have Xb := (H χ χ iχ iχ).eventually (gt_mem_nhds (show T χ χ < |T χ χ| + 1 by linarith [le_abs_self (T χ χ)]))
  have small : ∀ q : ℝ, 0 < q → ∃ ε : ℝ, 0 < ε ∧ K * ε * (|T χ χ| + 1) ≤ q ∧ ε * ε * (|T χ χ| + 1) ≤ q := fun q q0 => by
    have B0 : 0 < |T χ χ| + 1 := by positivity
    refine ⟨min 1 (q / ((K + 1) * (|T χ χ| + 1))), by positivity, ?_, ?_⟩
    · calc _ ≤ (K + 1) * (q / ((K + 1) * (|T χ χ| + 1))) * (|T χ χ| + 1) := by gcongr; · linarith
                                                                               · exact min_le_right _ _
        _ = q := by field_simp
    · calc _ ≤ (K + 1) * (q / ((K + 1) * (|T χ χ| + 1))) * (|T χ χ| + 1) := by gcongr; · exact (min_le_left _ _).trans (by linarith)
                                                                               · exact min_le_right _ _
        _ = q := by field_simp
  have z1 : Tendsto (fun n => A2 (σ n) (a n) f (D n)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun q q0 => by
    obtain ⟨ε, ε0, e1, -⟩ := small (q / 2) (half_pos q0)
    filter_upwards [bound ε ε0, Xb] with n h1 h2
    rw [Real.dist_eq, sub_zero]
    have : K * ε * A2 (σ n) (a n) χ χ ≤ K * ε * (|T χ χ| + 1) := by gcongr
    linarith [h1.1]
  have z2 : Tendsto (fun n => A2 (σ n) (a n) (D n) (D n)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun q q0 => by
    obtain ⟨ε, ε0, -, e1⟩ := small (q / 2) (half_pos q0)
    filter_upwards [bound ε ε0, Xb] with n h1 h2
    rw [Real.dist_eq, sub_zero]
    have : ε * ε * A2 (σ n) (a n) χ χ ≤ ε * ε * (|T χ χ| + 1) := by gcongr
    linarith [h1.2]
  -- the field at the spacing 1/L
  have Yv : ∀ᶠ n in atTop, ∀ φ, aver (a n) f φ - aver (a n) (D n) φ = aver (1 / L n) f φ := by
    filter_upwards [L1, kD] with n hn kd φ
    obtain ⟨s, h1, h2⟩ := sites (a0 n) hf.2.1 kd
    have l : (L n : ℝ) ≠ 0 := by positivity
    have an := (a0 n).ne'
    have ps : ∀ x : Z4, c n • (fun i => a n * (x i : ℝ)) = fun i => 1 / (L n : ℝ) * x i := fun x => by
      ext i; simp only [hc, Pi.smul_apply, smul_eq_mul]; field_simp
    have h3 : ∀ x ∉ s, f (fun i => 1 / (L n : ℝ) * x i) = 0 := fun x hx => by
      have := h2 x hx
      simp only [hD] at this
      rw [h1 x hx, ps] at this
      have c0 : c n ^ 3 ≠ 0 := by simp only [hc]; positivity
      simpa [c0] using this
    rw [aver_sum h1, aver_sum h2, aver_sum h3]
    unfold lin
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hD]
    rw [ps]
    have : a n ^ 3 * c n ^ 3 = (1 / (L n : ℝ)) ^ 3 := by simp only [hc]; field_simp
    linear_combination (f fun i => 1 / (L n : ℝ) * x i) * φ x * this
  have V : Tendsto (fun n => ∫ φ, aver (1 / L n) f φ ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 (T f f)) := by
    have := ((H f f hf hf).sub (z1.const_mul 2)).add z2
    rw [mul_zero, sub_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [Yv, kD] with n h kd
    have i1 := aver_L2 hl (a0 n) (m0 n) (hσ n) hf.2.1
    have i2 := aver_L2 hl (a0 n) (m0 n) (hσ n) kd
    simp only [← h]
    unfold A2
    have j1 : Integrable (fun φ => aver (a n) f φ * aver (a n) f φ) (σ n : Measure Cfg) := i1.integrable_mul i1
    have j2 : Integrable (fun φ => 2 * (aver (a n) f φ * aver (a n) (D n) φ)) (σ n : Measure Cfg) := (i1.integrable_mul i2).const_mul 2
    have j3 : Integrable (fun φ => aver (a n) (D n) φ * aver (a n) (D n) φ) (σ n : Measure Cfg) := i2.integrable_mul i2
    have j4 : Integrable (fun φ => aver (a n) f φ * aver (a n) f φ - 2 * (aver (a n) f φ * aver (a n) (D n) φ)) (σ n : Measure Cfg) := j1.sub j2
    rw [← integral_const_mul, ← integral_sub j1 j2, ← integral_add j4 j3]
    congr 1; ext φ; ring
  -- the known theorem
  obtain ⟨μ, hμ⟩ := (mod_phi hl b).ex2
  have j1 : ((Jc (GS.nphi l (2 * b)) : ℝ≥0) : ℝ) = 1 := ((mod_phi hl b).crit 1).1 c1 |>.symm
  rw [j1] at hμ
  have U : Tendsto (fun n => Sig μ (L n) / (L n : ℝ) ^ 6) atTop (𝓝 (r * unit)) := (A.unit (fun _ => μ) fun _ => hμ).comp Lt
  have R0 : 0 < r * unit := mul_pos r0 Gap.unit_pos
  have S : Seq (phiSpin l b) phiK (fun _ => 1) (fun n => -2 + m n) L (fun _ => μ) σ := ⟨fun _ => c1.1, fun n => by linarith [m0 n], Lt, fun _ => hμ, hσ⟩
  obtain ⟨-, G⟩ := near_core le_phi (seq_fixH g S) (F := f) hf.1 hf.2.1 fun L hL x hx => by
    have p := hf.2.2 (subset_tsupport _ hx)
    have l : (0 : ℝ) < L := by exact_mod_cast hL
    have : (0 : ℝ) < x 3 := by
      have p : 0 < (x 3 : ℝ) / L := p
      rwa [lt_div_iff₀ l, zero_mul] at p
    exact_mod_cast this
  have TTe : ∀ᶠ n in atTop, ∀ φ, √(Sig μ (L n)) / (L n : ℝ) ^ 3 * TT (Sig μ (L n)) (L n) f φ = aver (1 / L n) f φ := by
    filter_upwards [L1, U.eventually (lt_mem_nhds R0)] with n hn hu φ
    have l : (0 : ℝ) < L n := by exact_mod_cast hn
    have sp : 0 < Sig μ (L n) := by
      by_contra k
      exact absurd hu (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 k) (by positivity)))
    have := (Real.sqrt_pos.2 sp).ne'
    have e : (∑' x : Site, f (fun i => (x i : ℝ) / L n) * φ x) = ∑' x : Site, f (fun i => 1 / (L n : ℝ) * x i) * φ x := tsum_congr fun x => by
      congr 2; ext i; ring
    unfold TT aver
    rw [e]; field_simp
  have s1 : Tendsto (fun n => √(Sig μ (L n)) / (L n : ℝ) ^ 3) atTop (𝓝 √(r * unit)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp U).congr fun n => ?_
    simp only [Function.comp]
    rw [Real.sqrt_div' _ (by positivity), show (L n : ℝ) ^ 6 = ((L n : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have mT : ∀ n, MemLp (TT (Sig μ (L n)) (L n) f) 2 (σ n : Measure Cfg) := fun n => by
    by_cases hn : 0 < L n
    · have l : (0 : ℝ) < L n := by exact_mod_cast hn
      have e : TT (Sig μ (L n)) (L n) f = fun φ => (L n : ℝ) ^ 3 / √(Sig μ (L n)) * aver (1 / L n) f φ := funext fun φ => by
        unfold TT aver
        have e : (∑' x : Site, f (fun i => (x i : ℝ) / L n) * φ x) = ∑' x : Site, f (fun i => 1 / (L n : ℝ) * x i) * φ x := tsum_congr fun x => by
          congr 2; ext i; ring
        rw [e]; field_simp
      rw [e]
      exact (aver_L2 hl (by positivity) (m0 n) (hσ n) hf.2.1).const_mul _
    · have l : (L n : ℝ) = 0 := by exact_mod_cast Nat.le_zero.1 (not_lt.1 hn)
      have z : f 0 = 0 := by
        by_contra k
        exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : E4) 3 from hf.2.2 (subset_tsupport _ k))
      have e : TT (Sig μ (L n)) (L n) f = fun _ => 0 := funext fun φ => by
        unfold TT
        simp only [l, div_zero]
        rw [show (fun _ : Fin 4 => (0 : ℝ)) = 0 from rfl, z]; simp
      rw [e]; exact MemLp.zero'
  have C := Small.chf_lim (ν := σ) (X := fun n => TT (Sig μ (L n)) (L n) f) (s := fun n => √(Sig μ (L n)) / (L n : ℝ) ^ 3) (r := √(r * unit)) (v := T f f)
    (eventually_atTop.2 ⟨0, fun n _ => (mT n).aestronglyMeasurable⟩) (eventually_atTop.2 ⟨0, fun n _ => (mT n).integrable_sq⟩) s1 (Real.sqrt_pos.2 R0) (by
      refine V.congr' (TTe.mono fun n k => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [← k]; ring) (G √(r * unit))
  have C' : Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (aver (1 / L n) f φ : ℂ)) ∂(σ n : Measure Cfg)) atTop (𝓝 (Real.exp (-T f f / 2) : ℂ)) := C.congr' (TTe.mono fun n k => by simp only [k])
  have df : Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (aver (a n) f φ : ℂ)) ∂(σ n : Measure Cfg) - ∫ φ, Complex.exp (Complex.I * (aver (1 / L n) f φ : ℂ)) ∂(σ n : Measure Cfg)) atTop (𝓝 0) := by
    have q : Tendsto (fun n => √(A2 (σ n) (a n) (D n) (D n))) atTop (𝓝 0) := by have := (Real.continuous_sqrt.tendsto 0).comp z2; rwa [Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ q
    filter_upwards [Yv, kD] with n h kd
    have i1 := aver_L2 hl (a0 n) (m0 n) (hσ n) hf.2.1
    have i2 := aver_L2 hl (a0 n) (m0 n) (hσ n) kd
    have e : aver (1 / L n) f = fun φ => aver (a n) f φ - aver (a n) (D n) φ := funext fun φ => (h φ).symm
    rw [e]
    refine (chf_near i1 (i1.sub i2)).trans (le_of_eq ?_)
    unfold A2
    congr 2; ext φ
    simp only [Pi.sub_apply]; ring
  have := df.add C'
  rw [zero_add] at this
  exact this.congr fun n => sub_add_cancel _ _

end RealTime.AdsM
