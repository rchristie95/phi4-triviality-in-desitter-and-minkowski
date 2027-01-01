import RealTime.GapBridge3

/-!
# From the proofs to the statements: the limit in law under the criterion, the sphere, comparability, and most scales
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law Om Om_pos)
open DSTriviality.GS (LiebLaw)
open DSTriviality.S4 (qa ph)

/-- A finite sum. -/
lemma qa_nur {G : Z4 → ℝ} {a : ℝ} (a0 : 0 < a) (c : ℝ) (f : Test) : qa G a (fun x => c * f (ptr a x) / conf (ptr a x) ^ 3) = c ^ 2 * nur G a f f := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset Z4, ∀ x ∉ V, f (ptr a x) = 0 := by
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball 0
    obtain ⟨V, hV⟩ := ptr_fin a0 R
    refine ⟨V, fun x hx => ?_⟩
    by_contra h
    have := hR (subset_tsupport _ (Function.mem_support.2 h))
    rw [mem_ball_zero_iff] at this
    exact absurd (hV x hx) (not_le.2 this)
  rw [nur_sum hV hV]
  unfold qa
  rw [tsum_eq_sum (s := V ×ˢ V) fun q hq => ?_, sum_product, mul_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold S4.ph
    rw [S4.Om_W, S4.Om_W]
    change c * f (ptr a x) / conf (ptr a x) ^ 3 * (c * f (ptr a y) / conf (ptr a y) ^ 3) * (conf (ptr a x) ^ 3 * conf (ptr a y) ^ 3 * G (x - y)) = _
    have p : ∀ x, conf (ptr a x) ≠ 0 := fun x => by unfold conf; positivity
    have := p x; have := p y
    field_simp
  · rcases not_and_or.1 (fun h => hq (mem_product.2 h)) with h | h <;> simp [hV _ h]

lemma conf_bd (f : Test) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |f y / conf y ^ 3| ≤ B := by
  have p : ∀ y : Fin 4 → ℝ, conf y ≠ 0 := fun y => by unfold conf; positivity
  have cc : Continuous (conf : (Fin 4 → ℝ) → ℝ) := 
    continuous_const.div (by fun_prop : Continuous fun y : Fin 4 → ℝ => 1 + ∑ i, y i ^ 2) fun y => (by positivity : (0 : ℝ) < 1 + ∑ i, y i ^ 2).ne'
  have c : Continuous fun y => f y / conf y ^ 3 := f.continuous.div (cc.pow 3) fun y => pow_ne_zero 3 (p y)
  have s : HasCompactSupport fun y => f y / conf y ^ 3 := f.hasCompactSupport.mono fun y hy h => hy (by simp only [h, zero_div])
  obtain ⟨B, hB⟩ := c.bounded_above_of_compact_support s
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

lemma Mod.T2 : Two (GJ ρ' (Jc ρ')) := M.pd _ (by exact_mod_cast M.Jpos) le_rfl

lemma Mod.qp {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : 0 < qa (GJ ρ' (Jc ρ')) a 1 := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit M.law M.lieb M.fin M.bdd
  exact S4.qa_pos M.T2.pos F'.C3 a0 a1

section lim
variable {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ (Jc ρ') a)
include ap a0 cr

/-- The unit of the sphere in units of `ζ(a)`. -/
lemma unit_lim {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ (Jc ρ') (μ n)) :
    Tendsto (fun n => unitS (Jc ρ') (a n) (μ n) / zeta ρ (Jc ρ') (a n)) atTop (𝓝 (∫ z : S4 × S4, green z.1 z.2 ∂area.prod area)) := by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  have q := qa_zeta M.law M.lieb M.fin M.bdd gl hg ap a0 (M.slow_iff.1 cr) M.T2 1
  simp only [_root_.one_apply, one_mul] at q
  refine q.congr' ?_
  filter_upwards [a0.eventually_le_const one_pos] with n h
  rw [M.unit _ _ (ap n) h (hμ n), zeta_eq]
  have gen : ∀ A J Q z : ℝ, J ≠ 0 → A * Q / z = A * J * Q / (J * z) := fun A J Q z h => by field_simp
  exact gen _ _ _ _ M.Jpos.ne'

/-- **The limit in law under the criterion.** -/
theorem critA_law {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ (Jc ρ') (μ n)) (f : Test) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (chi (Jc ρ') (a n) f φ / √(zeta ρ (Jc ρ') (a n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(massless f f) / 2))) := by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  have Jp := M.Jpos
  obtain ⟨B, B0, hB⟩ := conf_bd f
  have U := unit_lim M ap a0 cr hμ
  set Gm := ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area
  set s : ℕ → ℝ := fun n => if unitS (Jc ρ') (a n) (μ n) / zeta ρ (Jc ρ') (a n) ≤ Gm + 1 then √(unitS (Jc ρ') (a n) (μ n) / zeta ρ (Jc ρ') (a n)) else 0 with hs
  have s0 : ∀ n, |s n| ≤ √(Gm + 1) := fun n => by
    rw [hs]; dsimp only
    split_ifs with h
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt h
    · rw [abs_zero]; exact Real.sqrt_nonneg _
  have G := M.gs a μ ap a0 hμ (fun n x => s n * f (ptr (a n) x) / conf (ptr (a n) x) ^ 3) (√(Gm + 1) * B) fun n x => by
    rw [mul_div_assoc, abs_mul]; exact mul_le_mul (s0 n) (hB _) (abs_nonneg _) (Real.sqrt_nonneg _)
  have ev : ∀ᶠ n in atTop, s n = √(unitS (Jc ρ') (a n) (μ n) / zeta ρ (Jc ρ') (a n)) ∧ 0 < unitS (Jc ρ') (a n) (μ n) ∧ 0 < zeta ρ (Jc ρ') (a n) ∧ 0 < qa (GJ ρ' (Jc ρ')) (a n) 1 ∧
      unitS (Jc ρ') (a n) (μ n) = a n ^ 6 * Jc ρ' * qa (GJ ρ' (Jc ρ')) (a n) 1 := by
    filter_upwards [U.eventually_le_const (lt_add_one Gm), a0.eventually_le_const one_pos] with n h1 h2
    have q := M.qp (ap n) h2
    have u := M.unit _ _ (ap n) h2 (hμ n)
    refine ⟨ite_eq_left h1, ?_, ?_, q, u⟩
    · rw [u]; have := ap n; positivity
    · rw [zeta_eq]; exact mul_pos Jp (M.zp (ap n) (by linarith [Real.pi_gt_three]))
  refine S4.finish (V := fun n => qa (GJ ρ' (Jc ρ')) (a n) (fun x => s n * f (ptr (a n) x) / conf (ptr (a n) x) ^ 3) / qa (GJ ρ' (Jc ρ')) (a n) 1) ?_ (G.congr' ?_)
  · have e : massless f f = ∫ z, f z.1 * f z.2 ∂kmu := by
      rw [kmu_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have gen : ∀ F p s : ℝ, F * (1 / (4 * p * s)) = (4 * p)⁻¹ * (F * (1 / s)) := fun F p s => by rw [one_div, mul_inv, one_div]; ring
      exact gen _ _ _
    rw [e]
    refine (crit_dist M.law M.lieb M.fin M.bdd gl hg ap a0 (M.slow_iff.1 cr) f f).congr' ?_
    filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
    rw [qa_nur (ap n), h1, Real.sq_sqrt (div_pos h2 h3).le, h5]
    rw [zeta_eq] at h3 ⊢
    have z0 : zc (critHat ρ (Jc ρ')) (a n) ≠ 0 := (pos_of_mul_pos_right h3 Jp.le).ne'
    have gen : ∀ A N z J q : ℝ, J ≠ 0 → q ≠ 0 → z ≠ 0 → A * N / z = A * J * q / (J * z) * N / q := fun A N z J q h1 h2 h3 => by field_simp
    exact gen _ _ _ _ _ Jp.ne' h4.ne' z0
  · filter_upwards [ev] with n ⟨h1, h2, h3, h4, h5⟩
    refine congrArg (fun w : ℂ => w - _) ?_
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    refine congrArg (fun w : ℝ => Complex.exp (Complex.I * (w : ℂ))) ?_
    have t : ∑' x : Site, conf (fun i => a n * x i) ^ 3 * (s n * f (ptr (a n) x) / conf (ptr (a n) x) ^ 3) * φ x = s n * ∑' x : Site, f (fun i => a n * x i) * φ x := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      have p : conf (ptr (a n) x) ≠ 0 := by unfold conf; positivity
      change conf (ptr (a n) x) ^ 3 * (s n * f (ptr (a n) x) / conf (ptr (a n) x) ^ 3) * φ x = s n * (f (ptr (a n) x) * φ x)
      field_simp
    rw [t, h1, Real.sqrt_div h2.le]
    unfold chi
    have u0 := (Real.sqrt_pos.2 h2).ne'
    have z0 := (Real.sqrt_pos.2 h3).ne'
    field_simp

/-- **The sphere.** -/
theorem sph_law {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (O : Off ρ ρ' K) {t : ℕ → ℝ} (t0 : ∀ n, 0 ≤ t n) (ht : Tendsto (fun n => t n * zeta ρ (Jc ρ') (a n)) atTop (𝓝 0))
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK ρ (K (Jc ρ') (a n) (2 - t n)) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (√(Jc ρ' : ℝ) * a n ^ 3 * sphField (a n) h φ / √(zeta ρ (Jc ρ') (a n)) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area) / 2))) := by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  have Jp := M.Jpos
  obtain ⟨μ, hμ⟩ := M.ex2
  have U := unit_lim M ap a0 cr (μ := fun _ => μ) fun _ => hμ
  have Gp := S4.green_pos
  set Gm := ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area with hGm
  have zp : ∀ᶠ n in atTop, 0 < zeta ρ (Jc ρ') (a n) ∧ a n ≤ 1 := by
    filter_upwards [a0.eventually_le_const one_pos] with n h2
    exact ⟨by rw [zeta_eq]; exact mul_pos Jp (M.zp (ap n) (by linarith [Real.pi_gt_three])), h2⟩
  obtain ⟨R, L⟩ := O a t ap a0 t0 (fun f g => (crit_cov_free M.law M.lieb M.fin M.bdd gl hg ap a0 (M.slow_iff.1 cr) f g).1) (fun _ => μ) σ (fun _ => hμ) hσ (by
    have := ht.mul U
    rw [zero_mul] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    have := hn.1.ne'
    field_simp)
  -- the variance of the average over the sphere in units of `ζ`
  have V : Tendsto (fun n => Jc ρ' * a n ^ 6 * (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / zeta ρ (Jc ρ') (a n)) atTop (𝓝 Gm) := by
    have := R.mul U
    rw [one_mul] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    have u : 0 < unitS (Jc ρ') (a n) μ := by rw [M.unit _ _ (ap n) hn.2 hμ]; have := ap n; have := M.qp (ap n) hn.2; positivity
    have u' : ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ)) ≠ 0 := fun h => by unfold unitS at u; rw [h, mul_zero] at u; exact lt_irrefl _ u
    have := hn.1.ne'
    unfold unitS
    field_simp
  have V2 := (Real.continuous_sqrt.tendsto _).comp V
  have W := char_scale (μ := σ) (X := fun n => sphT (σ n) (a n) h) (v := sphCov h h) (fun n => (sph_meas _ h).div_const _) (S4.cov_nn h) (fun u => ?_) V2
  · have e : √Gm ^ 2 * sphCov h h = ∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area := by
      rw [Real.sq_sqrt Gp.le]; unfold sphCov; rw [← hGm, mul_div_cancel₀ _ Gp.ne']
    rw [e] at W
    have vp : ∀ᶠ n in atTop, 0 < Jc ρ' * a n ^ 6 * (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / zeta ρ (Jc ρ') (a n) := V.eventually_const_lt Gp
    refine W.congr' ?_
    filter_upwards [zp, vp] with n ⟨h1, h2⟩ h3
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    congr 3
    have a1 := ap n
    have I0 : 0 ≤ ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ)) := integral_nonneg fun _ => sq_nonneg _
    have I1 : ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≠ 0 := fun h => by rw [h, mul_zero, zero_div] at h3; exact lt_irrefl _ h3
    have I2 := (Real.sqrt_pos.2 (I0.lt_of_ne' I1)).ne'
    have z0 := (Real.sqrt_pos.2 h1).ne'
    simp only [Function.comp_apply]
    unfold sphT
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul Jp.le, show a n ^ 6 = (a n ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  · refine ((L (u • h)).congr fun n => integral_congr_ae (ae_of_all _ fun φ => ?_)).trans_eq ?_
    · unfold sphT
      simp only [sph_smul, mul_div_assoc]
    · congr 2
      unfold sphCov
      have : ∀ z : S4 × S4, (u • h) z.1 * (u • h) z.2 * green z.1 z.2 = u ^ 2 * (h z.1 * h z.2 * green z.1 z.2) := fun z => by
        simp only [_root_.smul_apply, smul_eq_mul]; ring
      simp only [this, integral_const_mul, mul_div_assoc]

end lim

/-- **Comparability.** -/
theorem comparable_of {C : ℝ} (hC : 4 * cUp * Real.pi ^ 2 ≤ C) (hC' : 500000000000 * cSl * (4 * cUp * Real.pi ^ 2) ≤ C) : Comparable ρ (cLo / 64 * (2 / 5) ^ 6) C := fun J hJ a a0 a1 => by
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  obtain rfl := (M.crit J).1 hJ
  have Jp := M.Jpos
  have c0 := cLo_pos
  have zp := M.zp a0 (by linarith [Real.pi_gt_three])
  set z := zc (critHat ρ (Jc ρ')) a with hz
  have le1 : cLo / 64 * (2 / 5) ^ 6 ≤ cLo / 4 := by nlinarith
  rw [zeta_eq, ← hz, M.tpc]
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨h1, h2⟩ := cmp_s M.law M.lieb M.fin M.bdd gl hg a0 a1
    have e : a ^ 4 * ∑ x ∈ cube ⌊1 / a⌋₊, (Jc ρ' : ℝ) * GJ ρ' (Jc ρ') x / a ^ 2 = Jc ρ' * (a ^ 2 * chiB (GJ ρ' (Jc ρ')) ⌊1 / a⌋₊) := by
      unfold chiB
      change _ * ∑ x ∈ zb _, _ = _
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      field_simp
    rw [e]
    constructor
    · calc _ = Jc ρ' * (cLo / 64 * (2 / 5) ^ 6 * z) := by ring
        _ ≤ Jc ρ' * (cLo / 4 * z) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 Jp.le
    · calc _ ≤ Jc ρ' * (4 * cUp * Real.pi ^ 2 * z) := mul_le_mul_of_nonneg_left h2 Jp.le
        _ ≤ Jc ρ' * (C * z) := by gcongr
        _ = _ := by ring
  · obtain ⟨h1, h2⟩ := cmp_S0 M.law M.lieb M.fin M.bdd gl hg M.T2 a0 a1
    have e : unitS (Jc ρ') a μ = Jc ρ' * (a ^ 6 * qa (GJ ρ' (Jc ρ')) a 1) := by rw [M.unit _ _ a0 a1 hμ]; ring
    rw [e]
    constructor
    · calc _ = Jc ρ' * (cLo / 64 * (2 / 5) ^ 6 * z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 Jp.le
    · calc _ ≤ Jc ρ' * (500000000000 * cSl * (4 * cUp * Real.pi ^ 2) * z) := mul_le_mul_of_nonneg_left h2 Jp.le
        _ ≤ Jc ρ' * (C * z) := by gcongr
        _ = _ := by ring

theorem critA_of : CritA ρ := fun J hJ a ap a0 cr => by
  obtain rfl := (M.crit J).1 hJ
  obtain ⟨h1, h2, h3⟩ := critA_cov M ap a0 cr
  exact ⟨h1, h2, h3, fun μ hμ f => critA_law M ap a0 cr hμ f⟩

theorem sphereCrit_of {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (O : Off ρ ρ' K) : SphereCrit ρ K := fun J hJ a ap a0 cr t t0 ht σ hσ h => by
  obtain rfl := (M.crit J).1 hJ
  exact sph_law M ap a0 cr O t0 ht hσ h

end RealTime.Gap
