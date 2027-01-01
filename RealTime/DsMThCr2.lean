import RealTime.DsMThCr1
import RealTime.DsMThTail3

/-!
# The critical mass `M² = 9/4`: the asymptotics at late times

`particle_cr`: `s⁻¹ e^{3s/2} ⟨φ(f) φ(g moved by s)⟩` converges to `r/(4π²) e^{3πi/2}` times the product of the overlaps with `(X₄ ∓ X₀)^{-3/2}`, for every realisation and every observer.
`particle_rate_cr`: the bound `C (1 + |s|) e^{-3|s|/2}` for all times.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

/-- Uniform approximation of a limit, at late times. -/
lemma tendsto_approx' {F : Filter ℝ} {f : ℝ → ℂ} {L : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ (f' : ℝ → ℂ) (L' : ℂ), Tendsto f' F (𝓝 L') ∧ (∀ᶠ s in F, ‖f s - f' s‖ ≤ ε) ∧ ‖L - L'‖ ≤ ε) : Tendsto f F (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨f', L', t, a, b⟩ := h (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 t (ε / 4) (by positivity), a] with s hs as
  rw [dist_eq_norm] at *
  calc ‖f s - L‖ = ‖(f s - f' s) + (f' s - L') - (L - L')‖ := by congr 1; ring
    _ ≤ ‖f s - f' s‖ + ‖f' s - L'‖ + ‖L - L'‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

section
variable {f g : (Fin 4 → ℝ) → ℝ}

lemma KC_meas (s : ℝ) (z : ℂ) : Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => KC s (bz z p.1 p.2) := by
  have mb := bz_meas z
  refine (StronglyMeasurable.integral_prod_right (f := fun (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v : ℝ) => (((Real.exp (-s) * Real.cosh (s * v) : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * bz z p.1 p.2) ^ ((-(3 / 2) : ℝ) : ℂ)) (Measurable.stronglyMeasurable ?_)).measurable
  have a : Measurable fun q : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ => ((Real.exp (-s) * Real.cosh (s * q.2) : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * bz z q.1.1 q.1.2 :=
    (by fun_prop : Measurable fun q : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ => ((Real.exp (-s) * Real.cosh (s * q.2) : ℝ) : ℂ)).sub ((mb.comp measurable_fst).const_mul _)
  exact a.pow_const _

/-- **The limit inside the strip.** -/
theorem tail_in_cr (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * inner ℂ (Wz (9 / 4) f 0) (Wz (9 / 4) g (s + θ * I))) atTop
      (𝓝 (((2 * C3 * 2 ^ (3 / 2 : ℝ) * (ovp (3 / 2) g * ovm (3 / 2) f) : ℝ) : ℂ) * cexp (I * ((3 / 2 * (Real.pi - θ) : ℝ) : ℂ)))) := by
  have km : kap (9 / 4) < 3 / 2 := by rw [kap_cr]; norm_num
  obtain ⟨δ, S, d, H⟩ := bz_low hf cf hg cg t0 t1
  have H' : ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, Low δ ((Real.exp (-s) : ℂ) * bz (s + θ * I) x y) := H
  have L : Tendsto (fun s => ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * (C3 * KC s (bz (s + θ * I) x y))) atTop (𝓝 (∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * (((2 * C3 : ℝ) : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-(3 / 2) : ℝ) : ℂ)))) := by
    refine ker_lim hf hg (S := max S 1) (B := C3 * (δ ^ (-(3 / 2) : ℝ) * ∫ v, gC v)) (k := fun s x y => C3 * KC s (bz (s + θ * I) x y)) (l := fun x y => ((2 * C3 : ℝ) : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-(3 / 2) : ℝ) : ℂ))
      (fun s => (KC_meas _ _).const_mul _) (fun s hs x hx y hy => ?_) fun x hx y hy => ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg C3_pos.le]
      exact mul_le_mul_of_nonneg_left (KC_le ((le_max_right _ _).trans hs) d (H' s ((le_max_left _ _).trans hs) x hx y hy)) C3_pos.le
    · have a0 := al_pos cf cg hx hy
      have T := (KC_lim d (b := fun s => bz (s + θ * I) x y) (A := cexp (θ * I) * al x y) ?_ ((eventually_ge_atTop S).mono fun s hs => H' s hs x hx y hy) ?_).const_mul (C3 : ℂ)
      · refine T.trans_eq ?_
        congr 1; push_cast; ring
      · right
        rw [neg_im, im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
        exact neg_ne_zero.2 (mul_pos (Real.sin_pos_of_pos_of_lt_pi t0 t1) a0).ne'
      · have t : Tendsto (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
          rw [ofReal_zero] at this; exact this
        have l := ((t.mul_const (bl x y : ℂ)).const_add (cexp (θ * I) * al x y)).add (((t.pow 2).mul_const (cexp (-(θ * I)))).mul_const (al y x : ℂ))
        simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at l
        refine l.congr fun s => ?_
        rw [bz_scale (by have := cg.neg hx; intro h; simp [h] at this) (by have := cf.neg hy; intro h; simp [h] at this)]
  rw [tail_val cf cg _ _ t0 t1] at L
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop S, eventually_gt_atTop 0] with s hs s0
  rw [pair_bz km hf cf hg cg (z := s + θ * I) ⟨by simpa using t0, by simpa using t1⟩, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases q : g x = 0
  · simp [q]
  rw [mul_left_comm]
  refine congrArg ((g x : ℂ) * ·) (Eq.symm ((integral_const_mul _ _).symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))))
  simp only
  by_cases q' : f y = 0
  · simp [q']
  have e := FM_cr s0 d (H' s hs x (subset_tsupport _ q) y (subset_tsupport _ q'))
  have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
  rw [mul_left_comm, ofReal_div, div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ sc]

/-- The approach to the boundary, with a general bound. -/
theorem Wz_near' (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) {B : ℝ → ℝ} (hC : ∀ z ∈ strip Real.pi, ‖inner ℂ χ (Wz m (gL g) z)‖ ≤ B z.re) (s : ℝ) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    ‖inner ℂ χ (Wz m g (s + θ * I)) - inner ℂ χ (Wz m g s)‖ ≤ B s * θ := by
  have real_mem : (s : ℂ) ∈ strip Real.pi := ⟨by simp, by simpa using (t0.trans t1).le⟩
  have t := (((ip_cont km h c χ) s real_mem).tendsto.comp (edge_path s).1).const_sub (inner ℂ χ (Wz m g (s + θ * I)))
  have mem : ∀ u ∈ Ioo 0 Real.pi, (s : ℂ) + (u : ℝ) * I ∈ strip' Real.pi := fun u hu => ⟨by simpa using hu.1, by simpa using hu.2⟩
  have C0 : 0 ≤ B s := (norm_nonneg _).trans (by simpa using hC s real_mem)
  refine le_of_tendsto t.norm ?_
  filter_upwards [Ioo_mem_nhdsGT t0] with ε hε
  have d : ∀ u ∈ Ioo 0 Real.pi, HasDerivWithinAt (fun u : ℝ => inner ℂ χ (Wz m g (s + u * I))) (inner ℂ χ (Wz m (gL g) (s + u * I)) * I) (Ioo 0 Real.pi) u := fun u hu => by
    have a := Wz_der km h c χ (mem u hu)
    have b : HasDerivAt (fun u : ℝ => (s : ℂ) + u * I) I u := by simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (s : ℂ)
    exact (a.comp u b).hasDerivWithinAt
  have := (convex_Ioo 0 Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le d (C := B s) (fun u hu => by
    rw [norm_mul, norm_I, mul_one]; simpa using hC _ (strip'_sub _ (mem u hu))) ⟨hε.1, hε.2.trans t1⟩ ⟨t0, t1⟩
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C0)
  rw [Real.norm_of_nonneg (by linarith [hε.2])]; linarith [hε.1]

/-- The constant is `1/(4π²)`. -/
lemma C3_two : 2 * C3 * 2 ^ (3 / 2 : ℝ) = 1 / (4 * Real.pi ^ 2) := by
  have t : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have := Real.pi_pos
  have : 0 < √(2 : ℝ) := by positivity
  rw [t, C3]; field_simp; norm_num

/-- **The limit at real times.** -/
theorem tail_bd_cr (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) :
    Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * inner ℂ (Wz (9 / 4) f 0) (Wz (9 / 4) g s)) atTop
      (𝓝 (((1 / (4 * Real.pi ^ 2) * (ovp (3 / 2) g * ovm (3 / 2) f) : ℝ) : ℂ) * -I)) := by
  have km : kap (9 / 4) < 3 / 2 := by rw [kap_cr]; norm_num
  obtain ⟨C, C0, hC⟩ := Wz_late_cr kap_cr hf cf (gL_tf hg) (gL_inC cg)
  set L : ℝ → ℂ := fun θ => ((1 / (4 * Real.pi ^ 2) * (ovp (3 / 2) g * ovm (3 / 2) f) : ℝ) : ℂ) * cexp (I * ((3 / 2 * (Real.pi - θ) : ℝ) : ℂ)) with hL
  have cL : Continuous L := by fun_prop
  have L0 : ((1 / (4 * Real.pi ^ 2) * (ovp (3 / 2) g * ovm (3 / 2) f) : ℝ) : ℂ) * -I = L 0 := by
    have : cexp (I * ((3 / 2 * (Real.pi - 0) : ℝ) : ℂ)) = -I := by
      rw [show I * ((3 / 2 * (Real.pi - 0) : ℝ) : ℂ) = Real.pi * I + (Real.pi / 2 : ℂ) * I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [hL]; simp only [this]
  rw [L0]
  refine tendsto_approx' fun ε e0 => ?_
  have ev : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖L 0 - L θ‖ < ε ∧ 2 * C * θ < ε ∧ θ ∈ Ioo 0 Real.pi := by
    have a : ∀ᶠ θ : ℝ in 𝓝 0, ‖L 0 - L θ‖ < ε := (by fun_prop : Continuous fun θ => ‖L 0 - L θ‖).continuousAt.eventually (gt_mem_nhds (by simpa using e0))
    have b : ∀ᶠ θ : ℝ in 𝓝 0, 2 * C * θ < ε := (by fun_prop : Continuous fun θ : ℝ => 2 * C * θ).continuousAt.eventually (gt_mem_nhds (by simpa using e0))
    exact (a.filter_mono nhdsWithin_le_nhds).and ((b.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT Real.pi_pos))
  obtain ⟨θ, a, b, t0, t1⟩ := ev.exists
  refine ⟨_, L θ, by have T := tail_in_cr hf cf hg cg t0 t1; rw [C3_two] at T; exact T, ?_, a.le⟩
  filter_upwards [eventually_ge_atTop 1] with s s1
  have s0 : 0 < s := by linarith
  rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev]
  have n := Wz_near' km hg cg (Wz (9 / 4) f 0) (B := fun x => C * (1 + |x|) * Real.exp (-(3 / 2 * x))) hC s t0 t1
  rw [abs_of_pos s0] at n
  calc _ ≤ Real.exp (3 / 2 * s) / s * (C * (1 + s) * Real.exp (-(3 / 2 * s)) * θ) := mul_le_mul_of_nonneg_left n (by positivity)
    _ = C * θ * ((1 + s) / s) * (Real.exp (3 / 2 * s) * Real.exp (-(3 / 2 * s))) := by ring
    _ = C * θ * ((1 + s) / s) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ C * θ * 2 := by gcongr; rw [div_le_iff₀ s0]; linarith
    _ ≤ ε := by linarith
end

/-- From one direction of time to both, with a general bound. -/
lemma both' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : ℝ → E →L[ℂ] E} (hV : UGroup V) {x y : E} {B : ℝ → ℝ} (B0 : ∀ s, 0 ≤ B s) {C C' : ℝ} (h : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ x (V s y) : ℂ)‖ ≤ C * B s)
    (h' : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ y (V s x) : ℂ)‖ ≤ C' * B s) (s : ℝ) : ‖(inner ℂ x (V s y) : ℂ)‖ ≤ max C C' * B |s| := by
  rcases le_total 0 s with k | k
  · rw [abs_of_nonneg k]
    exact (h s k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (B0 _))
  · rw [abs_of_nonpos k, ← hV.adj, ← norm_inner_symm]
    exact (h' (-s) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (B0 _))

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K}

/-- **The asymptotics at the critical mass**, for every realisation and every observer. -/
theorem particle_cr (r0 : 0 < r) (P : Particle .dS (dSW (9 / 4) r) 0 (sphereM (9 / 4) r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g))) atTop
      (𝓝 (((r / (4 * Real.pi ^ 2) * (overlap Λ (3 / 2) (-1) f * overlap Λ (3 / 2) 1 g) : ℝ) : ℂ) * -I)) := by
  have km : kap (9 / 4) < 3 / 2 := by rw [kap_cr]; norm_num
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨f'', e1, -, tf, ic, ef⟩ := exists_orbit' km f1
  obtain ⟨g'', e2, -, tg, ic', eg⟩ := exists_orbit' km g1
  rw [ov_pull l _ _ cf, ov_pull l _ _ cg, (ov_chart _ e1 ic).2, (ov_chart _ e2 ic').1]
  have t := (tail_bd_cr tf ic tg ic').const_mul (r : ℂ)
  refine (t.congr fun s => ?_).trans_eq ?_
  · rw [Wz_orb km tg ic', ef, eg, time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0]; ring
  · congr 1; push_cast; ring

/-- **The bound at the critical mass.** -/
theorem particle_rate_cr (r0 : 0 < r) (P : Particle .dS (dSW (9 / 4) r) 0 (sphereM (9 / 4) r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|))) := by
  have km : kap (9 / 4) < 3 / 2 := by rw [kap_cr]; norm_num
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨f'', tf, ic, ef⟩ := exists_orbit km f1
  obtain ⟨g'', tg, ic', eg⟩ := exists_orbit km g1
  obtain ⟨C, -, hC⟩ := Wz_late_cr kap_cr tf ic tg ic'
  obtain ⟨C', -, hC'⟩ := Wz_late_cr kap_cr tg ic' tf ic
  have st : ∀ s : ℝ, (s : ℂ) ∈ strip Real.pi := fun s => ⟨by simp, by simpa using Real.pi_pos.le⟩
  have B := both' (boost_grp km) (x := Wz (9 / 4) f'' 0) (y := Wz (9 / 4) g'' 0) (B := fun s => (1 + |s|) * Real.exp (-(3 / 2 * s))) (fun s => by positivity) (C := C) (C' := C')
    (fun s _ => by rw [← Wz_orb km tg ic', ← mul_assoc]; simpa using hC s (st s)) fun s _ => by
      rw [← Wz_orb km tf ic, ← mul_assoc]; simpa using hC' s (st s)
  rw [ef, eg] at B
  refine ⟨r * max C C', fun s => ?_⟩
  have Bs := B s
  rw [abs_abs] at Bs
  rw [time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0, norm_mul, norm_real, Real.norm_of_nonneg r0.le, mul_assoc r]
  exact mul_le_mul_of_nonneg_left Bs r0.le
end

end RealTime.DsM.Th
