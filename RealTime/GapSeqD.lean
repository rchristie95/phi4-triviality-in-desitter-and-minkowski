import RealTime.GapSeqC
import RealTime.GapSeqM
import RealTime.GapBridge4
import DSTriviality.BridgeCritSeq

/-!
# Critical models that change with the spacing: laws in flat space and on the sphere, in units of `ζ(a)`
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Dom (lin lin_loc TT)
open DSTriviality.S4 (qa KK)
open DSTriviality.GS (nphi nphi_law lieb_phi)
open DSTriviality.Phi4 (Cfg)

/-- The sphere with offsets, for a sequence of models. -/
def OffSeq (ρ ρ' : ℕ → Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
  (∀ f g : Test, Tendsto (fun n => cov (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) → ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (ρ n) (Jc (ρ' n)) (μ n)) →
  (∀ n, StateK (ρ n) (K (Jc (ρ' n)) (a n) (2 - t n)) (σ n)) → Tendsto (fun n => t n * unitS (Jc (ρ' n)) (a n) (μ n)) atTop (𝓝 0) →
    Tendsto (fun n => (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 1) ∧
    ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

lemma massless_kmu (f g : Test) : massless f g = ∫ z, f z.1 * g z.2 ∂kmu := by
  rw [kmu_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have gen : ∀ F p s : ℝ, F * (1 / (4 * p * s)) = (4 * p)⁻¹ * (F * (1 / s)) := fun F p s => by rw [one_div, mul_inv, one_div]; ring
  exact gen _ _ _

section seq
variable {ρ ρ' : ℕ → Measure ℝ} (M : ∀ n, Mod (ρ n) (ρ' n)) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
  (sw : ∀ k : ℝ, 0 < k → Tendsto (fun n => zeta (ρ n) (Jc (ρ' n)) (k * a n) / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 1))
include M ap a0 sw

omit ap a0 in
lemma sw_zc (k : ℝ) (k0 : 0 < k) : Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) (a n * k) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 1) :=
  (sw k k0).congr fun n => by rw [(M n).zeta_ratio, mul_comm]

/-- The two-point function. -/
theorem seq_cov : (∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => a n * x n j) atTop (𝓝 (u j))) →
      Tendsto (fun n => (zeta (ρ n) (Jc (ρ' n)) (a n))⁻¹ * (Jc (ρ' n) * twoPt (ρ n) (Jc (ρ' n)) (x n) / a n ^ 2)) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2)))) ∧
    (∀ f g : Test, Tendsto (fun n => Jc (ρ' n) * a n ^ 6 * nur (GJ (ρ' n) (Jc (ρ' n))) (a n) f g / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 (massless f g))) := by
  have cr := sw_zc M sw
  have Jp := fun n => (M n).Jpos
  refine ⟨fun x u u0 hx => (crit_pt_seq M ap a0 cr u0 hx).congr fun n => ?_, fun f f' => ?_⟩
  · rw [zeta_eq, (M n).tpc]
    have gen : ∀ J G a z : ℝ, J ≠ 0 → G / (a ^ 2 * z) = (J * z)⁻¹ * (J * G / a ^ 2) := fun J G a z h => by field_simp
    exact gen _ _ _ _ (Jp n).ne'
  · rw [massless_kmu]
    refine (crit_dist_seq M ap a0 cr f f').congr fun n => ?_
    rw [zeta_eq]
    have gen : ∀ J A N z : ℝ, J ≠ 0 → A * N / z = J * A * N / (J * z) := fun J A N z h => by field_simp
    exact gen _ _ _ _ (Jp n).ne'

/-- The two-point function in momentum space. -/
theorem seq_mom {p : Fin 4 → ℝ} (p0 : p ≠ 0) : Tendsto (fun n => a n ^ 2 * (Jc (ρ' n) * critHat (ρ n) (Jc (ρ' n)) fun i => a n * p i) / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 (1 / ∑ i, p i ^ 2)) := by
  refine (mom_cr_seq (fun n => (M n).law) (fun n => (M n).lieb) (fun n => (M n).fin) (fun n => (M n).bdd) (fun n => (M n).hat.1) (fun n => (M n).hat.2.2.2.2) ap a0 (sw_zc M sw) p0).congr fun n => ?_
  rw [zeta_eq, mul_left_comm, mul_div_mul_left _ _ (M n).Jpos.ne']

omit sw in
/-- All scales. -/
theorem seq_all : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Set.Ioi 0) ∧ κ 1 = 1 ∧
    (∃ ν : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure ν ∧ ∀ r : ℝ, 0 < r → κ r = ∫ v, 1 / (1 - (v : ℝ) + v * r ^ 2) ∂ν) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → Tendsto (fun n => a (φ n) ^ 2 * (Jc (ρ' (φ n)) * critHat (ρ (φ n)) (Jc (ρ' (φ n))) fun i => a (φ n) * p i) / zeta (ρ (φ n)) (Jc (ρ' (φ n))) (a (φ n))) atTop (𝓝 (κ √(∑ i, p i ^ 2))) := by
  obtain ⟨φ, mono, κ, c, o, r, l⟩ := mom_all_seq (fun n => (M n).law) (fun n => (M n).lieb) (fun n => (M n).fin) (fun n => (M n).bdd) (fun n => (M n).hat.1) (fun n => (M n).hat.2.2.2.2) ap a0
  refine ⟨φ, mono, κ, c, o, r, fun p p0 => (l p p0).congr fun n => ?_⟩
  rw [zeta_eq, mul_left_comm, mul_div_mul_left _ _ (M _).Jpos.ne']

omit a0 sw in
lemma nur_form (f g : Test) (n : ℕ) : (zeta (ρ n) (Jc (ρ' n)) (a n))⁻¹ * (a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) * (Jc (ρ' n) * twoPt (ρ n) (Jc (ρ' n)) (x - y) / a n ^ 2))
    = Jc (ρ' n) * a n ^ 6 * nur (GJ (ρ' n) (Jc (ρ' n))) (a n) f g / zeta (ρ n) (Jc (ρ' n)) (a n) := by
  rw [(M n).tpc]
  have e : ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * g (fun i => a n * y i) * (Jc (ρ' n) * GJ (ρ' n) (Jc (ρ' n)) (x - y) / a n ^ 2) = Jc (ρ' n) / a n ^ 2 * nur (GJ (ρ' n) (Jc (ρ' n))) (a n) f g := by
    unfold nur
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    change f (ptr (a n) x) * g (ptr (a n) y) * _ = _
    ring
  rw [e]
  have := (ap n).ne'
  field_simp

/-- **The fields, in law.** -/
theorem seq_law (g : ∀ n, Good (ρ n) (ρ' n)) (g2 : ∀ n, Good2 (ρ n) (ρ' n)) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (ρ n) (Jc (ρ' n)) (μ n))
    (ch : ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) ⌊1 / a n⌋₊ f φ) ∂(μ n : Measure (Site → ℝ)) - (Real.exp (-(cov (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ f f) / 2) : ℂ)) atTop (𝓝 0)) (f : Test) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (chi (Jc (ρ' n)) (a n) f φ / √(zeta (ρ n) (Jc (ρ' n)) (a n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(massless f f) / 2))) := by
  have cr := sw_zc M sw
  have Jp := fun n => (M n).Jpos
  have cs := crit_cov_seq M ap a0 cr
  have Lt := S4.fl_top a0 ap
  have sq : ∀ n (s : Finset Z4) (w : Z4 → ℝ), _ := fun n s w => flat_sq (g n) (g2 n).fin (Jp n).le (hμ n) s w
  simp only [Real.toNNReal_coe] at sq
  have sgp : ∀ n, 0 < sg (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ := fun n => sg_pos (M n).T2
  have sS : ∀ n, Sig (μ n) ⌊1 / a n⌋₊ = sg (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ := fun n => by
    have := sig_sg (g n) (g2 n) (((M n).crit _).2 rfl).1 (hμ n) ⌊1 / a n⌋₊
    rwa [Real.toNNReal_coe] at this
  have v2 : ∀ᶠ n in atTop, ∀ f : Test, ∫ φ, T (μ n) ⌊1 / a n⌋₊ f φ ^ 2 ∂(μ n : Measure Cfg) = cov (GJ (ρ' n) (Jc (ρ' n))) ⌊1 / a n⌋₊ f f := by
    filter_upwards [Lt.eventually_ge_atTop 1] with n hn f
    rw [← (var_cov (P := (μ n : Measure Cfg)) (X := fun σ x => σ x) hn (sgp n) f fun V w => (sq n V w).2).2]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    unfold T Flat.pt
    rw [sS, one_div_mul_eq_div]
  have sm : ∀ n (u : ℝ) φ, T (μ n) ⌊1 / a n⌋₊ (u • f : Test) φ = u * T (μ n) ⌊1 / a n⌋₊ f φ := fun n u φ => by
    unfold T
    rw [← mul_div_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun x => ?_
    change u * f _ * _ = _
    ring
  have b : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT (Sig (μ n) ⌊1 / a n⌋₊) ⌊1 / a n⌋₊ f φ : ℝ) * Complex.I) ∂(μ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT (Sig (μ n) ⌊1 / a n⌋₊) ⌊1 / a n⌋₊ f φ ^ 2 ∂(μ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := fun u => by
    refine (ch (u • f)).congr' ?_
    filter_upwards [v2] with n hn
    rw [← hn (u • f)]
    simp only [sm, mul_pow, integral_const_mul]
    congr 1
    · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [mul_comm Complex.I]; rfl
    · change ((Real.exp (-(u ^ 2 * ∫ φ, T (μ n) ⌊1 / a n⌋₊ f φ ^ 2 ∂(μ n : Measure Cfg)) / 2) : ℝ) : ℂ) = ((Real.exp (-(∫ φ, T (μ n) ⌊1 / a n⌋₊ f φ ^ 2 ∂(μ n : Measure Cfg)) * u ^ 2 / 2) : ℝ) : ℂ)
      congr 3; ring
  have zp : ∀ᶠ n in atTop, 0 < zeta (ρ n) (Jc (ρ' n)) (a n) := (a0.eventually_lt_const Real.pi_pos).mono fun n h => zeta_pos (M n) (ap n) h
  have D := (seq_cov M ap a0 sw).2
  obtain ⟨-, R⟩ := real_scale (J := fun n => (Jc (ρ' n) : ℝ)) Jp (S := fun n => GJ (ρ' n) (Jc (ρ' n))) (fun n x => ENNReal.toReal_nonneg) zp ap a0 (N := fun n => Sig (μ n) ⌊1 / a n⌋₊) (fun n => by rw [sS]; exact sgp n)
    (r2 := (Flat.kmu (Flat.bx 1)).toReal) ((cs 0 0).2.congr fun n => by
      rw [sS, zeta_eq]
      have gen : ∀ J A N z : ℝ, J ≠ 0 → A * N / z = J * A * N / (J * z) := fun J A N z h => by field_simp
      exact gen _ _ _ _ (Jp n).ne') (σ := μ) (fun n s w => (sq n s w).1)
    (fun n s w v hw => by have := flat_le (g n) (g2 n).fin (Jp n).le (hμ n) s w v hw; rwa [Real.toNNReal_coe] at this)
    (fun R => ⟨_, D (cub R) (cub R)⟩) (F := f) (C := free f f + 1) (by
      filter_upwards [v2, (cs f f).1.eventually_le_const (lt_add_one _)] with n h1 h2
      exact (h1 f).trans_le h2) b
  -- the variance
  have V : Tendsto (fun n => ∫ φ, (chi (Jc (ρ' n)) (a n) f φ / √(zeta (ρ n) (Jc (ρ' n)) (a n))) ^ 2 ∂(μ n : Measure Cfg)) atTop (𝓝 (massless f f)) := by
    refine (D f f).congr' ?_
    filter_upwards [zp] with n hz
    obtain ⟨R, -, f0, -⟩ := test_sup f
    obtain ⟨V, hV⟩ := ptr_fin (ap n) (R + 1)
    have hV : ∀ x ∉ V, f (ptr (a n) x) = 0 := fun x hx => f0 _ (by linarith [hV x hx])
    simp only [div_pow, Real.sq_sqrt hz.le, integral_div, chi_fin f hV]
    rw [(sq n _ _).2, nur_sum hV hV, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have := Real.sq_sqrt (Jp n).le
    linear_combination (-(a n ^ 6 * f (ptr (a n) x) * f (ptr (a n) y) * GJ (ρ' n) (Jc (ρ' n)) (x - y))) * this
  have E : Tendsto (fun n => (Real.exp (-(∫ φ, (chi (Jc (ρ' n)) (a n) f φ / √(zeta (ρ n) (Jc (ρ' n)) (a n))) ^ 2 ∂(μ n : Measure Cfg)) * 1 ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-(massless f f) / 2) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (V.neg.div_const 2))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, one_pow, mul_one]
  have := (R 1).add E
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [sub_add_cancel]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [one_mul, mul_comm]

/-- The unit of the sphere in units of `ζ(a)`. -/
lemma seq_unit {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (ρ n) (Jc (ρ' n)) (μ n)) :
    Tendsto (fun n => unitS (Jc (ρ' n)) (a n) (μ n) / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 (∫ z : S4 × S4, green z.1 z.2 ∂area.prod area)) := by
  have cs := crit_cov_seq M ap a0 (sw_zc M sw)
  have C3 : ∀ n, Mono4 (GJ (ρ' n) (Jc (ρ' n))) := fun n => by
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (M n).law (M n).lieb (M n).fin (M n).bdd
    exact F'.C3
  have A := S4.qa_limS (fun n => (M n).T2) C3 (fun n => S4.mono_top (C3 n)) a0 ap (fun f f' => (cs f f').1) (h := 1) continuous_const (M := 1) fun y => by simp
  have e : KK 1 * (Flat.kmu (Flat.bx 1)).toReal = ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area := by
    have c := S4.chart_cov 1 1
    simp only [_root_.one_apply, one_mul] at c
    unfold KK
    rw [div_mul_cancel₀ _ bx_pos.ne', c]; rfl
  have := A.mul (cs 0 0).2
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [a0.eventually_le_const one_pos] with n h
  rw [(M n).unit _ _ (ap n) h (hμ n), zeta_eq]
  have p := (Flat.sg_pos (L := ⌊1 / a n⌋₊) (M n).T2).ne'
  have gen : ∀ q s A z J : ℝ, s ≠ 0 → J ≠ 0 → q / s * (A * s / z) = A * J * q / (J * z) := fun q s A z J h1 h2 => by field_simp
  exact gen _ _ _ _ _ p (M n).Jpos.ne'

/-- **The sphere.** -/
theorem seq_sph {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (O : OffSeq ρ ρ' K) {t : ℕ → ℝ} (t0 : ∀ n, 0 ≤ t n) (ht : Tendsto (fun n => t n * zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 0))
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK (ρ n) (K (Jc (ρ' n)) (a n) (2 - t n)) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (√(Jc (ρ' n) : ℝ) * a n ^ 3 * sphField (a n) h φ / √(zeta (ρ n) (Jc (ρ' n)) (a n)) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area) / 2))) := by
  have Jp := fun n => (M n).Jpos
  choose μ hμ using fun n => (M n).ex2
  have U := seq_unit M ap a0 sw hμ
  have Gp := S4.green_pos
  set Gm := ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area with hGm
  have zp : ∀ᶠ n in atTop, 0 < zeta (ρ n) (Jc (ρ' n)) (a n) ∧ a n ≤ 1 := by
    filter_upwards [a0.eventually_le_const one_pos] with n h2
    exact ⟨zeta_pos (M n) (ap n) (by linarith [Real.pi_gt_three]), h2⟩
  obtain ⟨R, L⟩ := O a t ap a0 t0 (fun f g => (crit_cov_seq M ap a0 (sw_zc M sw) f g).1) μ σ hμ hσ (by
    have := ht.mul U
    rw [zero_mul] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    have := hn.1.ne'
    field_simp)
  have V : Tendsto (fun n => Jc (ρ' n) * a n ^ 6 * (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / zeta (ρ n) (Jc (ρ' n)) (a n)) atTop (𝓝 Gm) := by
    have := R.mul U
    rw [one_mul] at this
    refine this.congr' (zp.mono fun n hn => ?_)
    have u : 0 < unitS (Jc (ρ' n)) (a n) (μ n) := by rw [(M n).unit _ _ (ap n) hn.2 (hμ n)]; have := ap n; have := (M n).qp (ap n) hn.2; have := Jp n; positivity
    have u' : ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ)) ≠ 0 := fun h => by unfold unitS at u; rw [h, mul_zero] at u; exact lt_irrefl _ u
    have := hn.1.ne'
    unfold unitS
    field_simp
  have V2 := (Real.continuous_sqrt.tendsto _).comp V
  have W := char_scale (μ := σ) (X := fun n => sphT (σ n) (a n) h) (v := sphCov h h) (fun n => (sph_meas _ h).div_const _) (S4.cov_nn h) (fun u => ?_) V2
  · have e : √Gm ^ 2 * sphCov h h = ∫ z : S4 × S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area := by
      rw [Real.sq_sqrt Gp.le]; unfold sphCov; rw [← hGm, mul_div_cancel₀ _ Gp.ne']
    rw [e] at W
    have vp : ∀ᶠ n in atTop, 0 < Jc (ρ' n) * a n ^ 6 * (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / zeta (ρ n) (Jc (ρ' n)) (a n) := V.eventually_const_lt Gp
    refine W.congr' ?_
    filter_upwards [zp, vp] with n ⟨h1, h2⟩ h3
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    congr 3
    have a1 := ap n
    have Jp := Jp n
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

end seq

/-! ### `φ⁴` models -/

lemma offseq {l b : ℕ → ℝ} (hl : ∀ n, 0 < l n) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = GS.cp J (i t) a x y) : OffSeq (fun n => phiSpin (l n) (b n)) (fun n => nphi (l n) (2 * b n)) K :=
  fun a t a0 ha t0 H μ σ hμ hσ ts => S4.phi_off_seq (l := l) (mu := fun n => 2 * b n) hl (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1) H (fun n => state_nphi (hl n) (hμ n))
    (fun n => (phi_stateK (hl n) fun x y => hK _ (t n) (a n) x y (t0 n)).1 (hσ n)) (ts.congr fun n => by rw [(hi _ (t0 n)).2]; rfl)

lemma phi_ch {l b : ℕ → ℝ} (hl : ∀ n, 0 < l n) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin (l n) (b n)) (Jc (nphi (l n) (2 * b n))) (μ n)) (f : Test) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ)) - (Real.exp (-(cov (GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n)))) (L n) f f) / 2) : ℂ)) atTop (𝓝 0) := by
  refine (phi_char_seq (l := l) (mu := fun n => 2 * b n) hl hL (fun n => state_nphi (hl n) (hμ n)) f).congr fun n => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold phT T phSig Sig Flat.pt
  rw [one_div, inv_mul_eq_div]; rfl

/-- **Critical `φ⁴` models that change with the spacing.** -/
theorem crit_laws : CritLaws := by
  obtain ⟨C, card⟩ := zw_card
  refine ⟨C, fun l b => bad (zw (phiSpin l b) (Jc (nphi l (2 * b)))), fun l b hl N hN => card (mod_phi hl b) N hN, fun l b J s a ap a0 => ?_⟩
  have hl := s.quartic
  have M := fun n => mod_phi (hl n) (b n)
  obtain rfl : J = fun n => (Jc (nphi (l n) (2 * b n)) : ℝ) := funext fun n => ((M n).crit _).1 (s.crit n)
  refine ⟨seq_all M ap a0, fun hE k k0 => (slow_seq M ap a0 hE k0).congr fun n => by rw [mul_comm (a n) k], fun sw => ⟨⟨fun p p0 => seq_mom M ap a0 sw p0, (seq_cov M ap a0 sw).1, fun f g => ?_, fun μ hμ f => ?_⟩, fun t t0 ht σ hσ h => ?_, fun t t0 ht σ hσ h => ?_⟩⟩
  · exact ((seq_cov M ap a0 sw).2 f g).congr fun n => (nur_form M ap f g n).symm
  · exact seq_law M ap a0 sw (fun n => good_phi (hl n) (b n)) (fun n => good2_phi (hl n) (b n)) hμ (fun f => phi_ch hl (S4.fl_top a0 ap) hμ f) f
  · exact seq_sph M ap a0 sw (offseq hl (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) fun J t a x y _ => siteK_cp J t a x y) t0 ht hσ h
  · exact seq_sph M ap a0 sw (offseq hl (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) fun J _ a x y ht => bondK_cp J ht a x y) t0 ht hσ h

/-- **Bounds for `ζ`**, with the same constants for all models. -/
theorem zeta_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ {ρ ρ' : Measure ℝ}, Mod ρ ρ' → ZetaBounds ρ c C := by
  obtain ⟨c, c0, low⟩ := zeta_low
  refine ⟨c, 131072 * cIR, c0, fun {ρ ρ'} M J hJ a a0 a1 => ?_⟩
  obtain rfl := (M.crit J).1 hJ
  exact ⟨low M a0 a1, zeta_up M a0 a1⟩

end RealTime.Gap
