import RealTime.DsMThHv3
import RealTime.DsMThTail3

/-!
# The ringing of a heavy field at late times

`tail_bd_hv`: the limit at real times.  `particle_ring`: for every realisation and every observer.  `particle_rate_hv`: the rate `3/2`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

/-- The overlaps in the coordinates of Minkowski space. -/
noncomputable def ovpC (Δ : ℂ) (g : (Fin 4 → ℝ) → ℝ) : ℂ := ∫ x, (g x : ℂ) * ((-x 0 : ℝ) : ℂ) ^ Δ

/-- The overlaps in the coordinates of Minkowski space. -/
noncomputable def ovmC (Δ : ℂ) (f : (Fin 4 → ℝ) → ℝ) : ℂ := ∫ y, (f y : ℂ) * ((qr y / -y 0 : ℝ) : ℂ) ^ (-Δ)

section
variable {f g : (Fin 4 → ℝ) → ℝ}

lemma LH_val (cf : InC f) (cg : InC g) {ν : ℂ} (hν : ν.re = 0) (n0 : ν ≠ 0) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    LH f g ν θ = CH ν * (ovpC (3 / 2 - ν) g * ovmC (3 / 2 - ν) f) * cexp (I * ((3 / 2 - ν) * (Real.pi - θ))) := by
  set E := cexp (I * ((3 / 2 - ν) * (Real.pi - θ))) with hE
  have two : (2 : ℂ) ^ (ν - 3 / 2) * 2 ^ (3 / 2 - ν) = 1 := by rw [← cpow_add _ _ two_ne_zero, sub_add_sub_cancel, sub_self, cpow_zero]
  have e : ∀ x, (g x : ℂ) * ∫ y, (f y : ℂ) * (((C3 * (3 / 4) : ℝ) : ℂ) / ν * JH (1 + ν) (-(cexp (θ * I) * al x y))) = ((g x : ℂ) * ((-x 0 : ℝ) : ℂ) ^ (3 / 2 - ν)) * (CH ν * ovmC (3 / 2 - ν) f * E) := fun x => by
    by_cases k : g x = 0
    · simp [k]
    have hx := cg.neg (subset_tsupport _ k)
    have i : ∀ y, (f y : ℂ) * (((C3 * (3 / 4) : ℝ) : ℂ) / ν * JH (1 + ν) (-(cexp (θ * I) * al x y))) = ((f y : ℂ) * ((qr y / -y 0 : ℝ) : ℂ) ^ (-(3 / 2 - ν))) * (((-x 0 : ℝ) : ℂ) ^ (3 / 2 - ν) * (CH ν * E)) := fun y => by
      by_cases k' : f y = 0
      · simp [k']
      have hy := subset_tsupport _ k'
      have sl : -(cexp (θ * I) * al x y) ∈ slitPlane := by
        right
        rw [neg_im, im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
        exact neg_ne_zero.2 (mul_pos (Real.sin_pos_of_pos_of_lt_pi t0 t1) (al_pos cf cg (subset_tsupport _ k) hy)).ne'
      rw [JH_eq (by simp [hν]) sl, show 1 + ν - 5 / 2 = -(3 / 2 - ν) by ring, al_powC t0 t1 hx (cf.neg hy) (qr_pos (cf y hy)), ← hE, ← mul_assoc (_ / ν), CH_eq hν n0]
      linear_combination (CH ν * (f y : ℂ) * ((qr y / -y 0 : ℝ) : ℂ) ^ (-(3 / 2 - ν)) * ((-x 0 : ℝ) : ℂ) ^ (3 / 2 - ν) * E) * two
    simp only [i]
    rw [integral_mul_const]
    change (g x : ℂ) * (ovmC (3 / 2 - ν) f * _) = _
    ring
  unfold LH
  simp only [e]
  rw [integral_mul_const]
  change ovpC (3 / 2 - ν) g * _ = _
  ring

/-- The amplitude in the coordinates of Minkowski space. -/
noncomputable def RH (f g : (Fin 4 → ℝ) → ℝ) (ν : ℂ) : ℂ := CH ν * (ovpC (3 / 2 - ν) g * ovmC (3 / 2 - ν) f) * cexp (I * ((3 / 2 - ν) * Real.pi))

/-- **The leading terms at real times.** -/
theorem tail_bd_hv (hm : 9 / 4 < m) (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {μ : ℝ} (hμ : μ = √(m - 9 / 4)) :
    Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g s) - (cexp (I * μ * s) * RH f g (I * μ) + cexp (-(I * μ) * s) * RH f g (-(I * μ)))) atTop (𝓝 0) := by
  have km : kap m < 3 / 2 := by rw [kap_hv hm]; norm_num
  have m0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (by linarith)
  have mc : I * (μ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 m0.ne')
  have r1 : (I * (μ : ℂ)).re = 0 := by simp
  have r2 : (-(I * (μ : ℂ))).re = 0 := by simp
  have n1 : ∀ s : ℝ, ‖cexp (I * μ * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal, r1, zero_mul, Real.exp_zero]
  have n2 : ∀ s : ℝ, ‖cexp (-(I * μ) * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal, r2, zero_mul, Real.exp_zero]
  obtain ⟨C, C0, hC⟩ := Wz_late_hv hm hf cf (gL_tf hg) (gL_inC cg)
  set L : ℂ → ℝ → ℂ := fun ν θ => CH ν * (ovpC (3 / 2 - ν) g * ovmC (3 / 2 - ν) f) * cexp (I * ((3 / 2 - ν) * (Real.pi - θ))) with hL
  have L0 : ∀ ν, RH f g ν = L ν 0 := fun ν => by simp only [hL, RH, ofReal_zero, sub_zero]
  have cL : ∀ ν, Continuous (L ν) := fun ν => by simp only [hL]; fun_prop
  refine tendsto_approx fun ε e0 => ?_
  have ev : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖L (I * μ) θ - L (I * μ) 0‖ < ε / 4 ∧ ‖L (-(I * μ)) θ - L (-(I * μ)) 0‖ < ε / 4 ∧ C * θ < ε / 4 ∧ θ ∈ Ioo 0 Real.pi := by
    have a : ∀ ν, ∀ᶠ θ : ℝ in 𝓝 0, ‖L ν θ - L ν 0‖ < ε / 4 := fun ν => by
      filter_upwards [Metric.tendsto_nhds.1 ((cL ν).tendsto 0) (ε / 4) (by positivity)] with θ h
      rwa [dist_eq_norm] at h
    have b : ∀ᶠ θ : ℝ in 𝓝 0, C * θ < ε / 4 := by
      have t := (by fun_prop : Continuous fun θ : ℝ => C * θ).tendsto 0
      rw [mul_zero] at t
      exact t.eventually (gt_mem_nhds (by positivity))
    exact ((a _).filter_mono nhdsWithin_le_nhds).and (((a _).filter_mono nhdsWithin_le_nhds).and ((b.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT Real.pi_pos)))
  obtain ⟨θ, a1, a2, b, t0, t1⟩ := ev.exists
  have T := tail_in_hv hm hf cf hg cg hμ t0 t1
  rw [LH_val cf cg r1 mc t0 t1, LH_val cf cg r2 (neg_ne_zero.2 mc) t0 t1] at T
  change Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) - (cexp (I * μ * s) * L (I * μ) θ + cexp (-(I * μ) * s) * L (-(I * μ)) θ)) atTop (𝓝 0) at T
  refine ⟨_, 0, T, fun s => ?_, by rw [sub_zero, norm_zero]; exact e0.le⟩
  have n := Wz_near km hg cg (Wz m f 0) (b := 3 / 2) hC s t0 t1
  have n' : ‖(Real.exp (3 / 2 * s) : ℂ) * (inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) - inner ℂ (Wz m f 0) (Wz m g s))‖ ≤ ε / 4 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (3 / 2 * s) * (C * Real.exp (-(3 / 2 * s)) * θ) := mul_le_mul_of_nonneg_left n (Real.exp_pos _).le
      _ = C * θ * (Real.exp (3 / 2 * s) * Real.exp (-(3 / 2 * s))) := by ring
      _ = C * θ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := b.le
  rw [L0, L0]
  have n3 : ‖cexp (I * μ * s) * (L (I * μ) θ - L (I * μ) 0)‖ ≤ ε / 4 := by rw [norm_mul, n1, one_mul]; exact a1.le
  have n4 : ‖cexp (-(I * μ) * s) * (L (-(I * μ)) θ - L (-(I * μ)) 0)‖ ≤ ε / 4 := by rw [norm_mul, n2, one_mul]; exact a2.le
  calc _ = ‖-((Real.exp (3 / 2 * s) : ℂ) * (inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) - inner ℂ (Wz m f 0) (Wz m g s))) + cexp (I * μ * s) * (L (I * μ) θ - L (I * μ) 0) + cexp (-(I * μ) * s) * (L (-(I * μ)) θ - L (-(I * μ)) 0)‖ := by congr 1; ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := (norm_add₃_le).trans (by rw [norm_neg]; linarith)
    _ ≤ ε := by linarith
end

/-! ### The overlaps -/

lemma ov_oneC (Δ : ℂ) (σ : ℝ) {f f' : TestFn} (e : ∀ X, Pt .dS X → f.1 X = f'.1 X) :
    overlapC 1 Δ σ f = ∫ x, (gch f'.1 x : ℂ) * (((rhc .dS x) 4 + σ * (rhc .dS x) 0 : ℝ) : ℂ) ^ (-Δ) := by
  have a : overlapC 1 Δ σ f = ∫ X, (f'.1 X : ℂ) * ((X 4 + σ * X 0 : ℝ) : ℂ) ^ (-Δ) ∂vol .dS := by
    unfold overlapC
    refine integral_congr_ae ?_
    filter_upwards [vol_pt .dS] with X hX
    rw [e X hX, inv_one, Matrix.one_mulVec]
  have mf : Measurable fun X : Fin 5 → ℝ => (f'.1 X : ℂ) * ((X 4 + σ * X 0 : ℝ) : ℂ) ^ (-Δ) := by
    have h1 := f'.2.1.continuous.measurable
    have h2 : Measurable fun X : Fin 5 → ℝ => ((X 4 + σ * X 0 : ℝ) : ℂ) := by fun_prop
    exact (measurable_ofReal.comp h1).mul (h2.pow_const _)
  rw [a, vol_int mf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [gch_val]; push_cast; ring

/-- The overlaps in the coordinates of Minkowski space. -/
theorem ov_chartC (Δ : ℂ) {f f' : TestFn} (e : ∀ X, Pt .dS X → f.1 X = f'.1 X) (c : InC (gch f'.1)) : overlapC 1 Δ 1 f = ovpC Δ (gch f'.1) ∧ overlapC 1 Δ (-1) f = ovmC Δ (gch f'.1) := by
  rw [ov_oneC Δ 1 e, ov_oneC Δ (-1) e]
  constructor
  all_goals
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    by_cases k : gch f'.1 x = 0
    · simp [k]
    have x0 := c.neg (subset_tsupport _ k)
    have n := (neg_pos.1 x0).ne
    congr 1
  · have : (rhc .dS x) 4 + 1 * (rhc .dS x) 0 = (-x 0)⁻¹ := by simp only [rhc, Matrix.cons_val]; field_simp; ring
    rw [this, inv_pow_neg x0]
  · have : (rhc .dS x) 4 + -1 * (rhc .dS x) 0 = qr x / -x 0 := by simp only [rhc, qr, Matrix.cons_val]; field_simp; ring
    rw [this]

theorem ov_pullC {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (Δ : ℂ) (σ : ℝ) {f f' : TestFn} (c : Carried .dS Λ f' f) : overlapC Λ Δ σ f = overlapC 1 Δ σ f' := by
  obtain ⟨-, a, b⟩ := inv_isom l
  unfold overlapC
  rw [← (vol_inv l).integral_comp (mulVec_emb b)]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt .dS] with X hX
  rw [c X hX, Matrix.mulVec_mulVec, b, inv_one]

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K}

/-- **The ringing at late times**, for every realisation and every observer. -/
theorem particle_ring (hm : 9 / 4 < m) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) {μ : ℝ}
    (hμ : μ = √(m - 9 / 4)) {R : ℂ → ℂ} (hR : ∀ ν, R ν = r * CH ν * cexp (I * (Real.pi * (3 / 2 - ν))) * (overlapC Λ (3 / 2 - ν) (-1) f * overlapC Λ (3 / 2 - ν) 1 g)) :
    Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g)) - (cexp (I * μ * s) * R (I * μ) + cexp (-(I * μ) * s) * R (-(I * μ)))) atTop (𝓝 0) := by
  have km : kap m < 3 / 2 := by rw [kap_hv hm]; norm_num
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨f'', e1, -, tf, ic, ef⟩ := exists_orbit' km f1
  obtain ⟨g'', e2, -, tg, ic', eg⟩ := exists_orbit' km g1
  have hR' : ∀ ν, R ν = r * RH (gch f''.1) (gch g''.1) ν := fun ν => by
    rw [hR, ov_pullC l _ _ cf, ov_pullC l _ _ cg, (ov_chartC _ e1 ic).2, (ov_chartC _ e2 ic').1, RH, mul_comm (3 / 2 - ν) (Real.pi : ℂ)]; ring
  have t := (tail_bd_hv hm tf ic tg ic' hμ).const_mul (r : ℂ)
  rw [mul_zero] at t
  refine t.congr fun s => ?_
  rw [hR', hR', Wz_orb km tg ic', ef, eg, time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0]; ring

/-- **The rate `3/2` for heavy fields.** -/
theorem particle_rate_hv (hm : 9 / 4 < m) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-(3 / 2 * |s|)) := by
  have km : kap m < 3 / 2 := by rw [kap_hv hm]; norm_num
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨f'', tf, ic, ef⟩ := exists_orbit km f1
  obtain ⟨g'', tg, ic', eg⟩ := exists_orbit km g1
  obtain ⟨C, -, hC⟩ := Wz_late_hv hm tf ic tg ic'
  obtain ⟨C', -, hC'⟩ := Wz_late_hv hm tg ic' tf ic
  have st : ∀ s : ℝ, (s : ℂ) ∈ strip Real.pi := fun s => ⟨by simp, by simpa using Real.pi_pos.le⟩
  have B := both (boost_grp km) (x := Wz m f'' 0) (y := Wz m g'' 0) (δ := 3 / 2) (C := C) (C' := C') (fun s _ => by rw [← Wz_orb km tg ic']; simpa using hC s (st s)) fun s _ => by
    rw [← Wz_orb km tf ic]; simpa using hC' s (st s)
  rw [ef, eg] at B
  refine ⟨r * max C C', fun s => ?_⟩
  rw [time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0, norm_mul, norm_real, Real.norm_of_nonneg r0.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (B s) r0.le
end

end RealTime.DsM.Th
