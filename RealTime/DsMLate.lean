import RealTime.DsMThFt
import RealTime.DsMStatement

/-!
# The critical mass and the leading terms in Fock space: proofs

`critical_tail`, `field_tail`.
-/

open Set Filter Topology MeasureTheory FlatTriviality
open scoped ComplexConjugate Matrix

namespace RealTime.DsM

lemma tailC_eq {m r : ℝ} (h0 : 0 < m) (h1 : m < 9 / 4) : r * Th.CL (kap m) = tailC r (3 / 2 - kap m) := by
  have k0 : 0 < kap m := Real.sqrt_pos.2 (by linarith)
  rw [Th.CL_eq k0 (kap_lt h0), tailC, sub_sub_cancel]

/-- **The critical mass.** -/
theorem critical_tail : CriticalTail := by
  intro r r0 K _ _ _ k w U q P Λ l
  refine ⟨fun f hf g hg => ⟨Th.particle_cr r0 P l hf hg, Th.particle_rate_cr r0 P l hf hg, fun f0 fn g0 gn => ?_⟩, ?_⟩
  · have p1 := (Th.ov_pos l (3 / 2) hf f0 fn).2
    have p2 := (Th.ov_pos l (3 / 2) hg g0 gn).1
    refine ⟨p1, p2, ?_⟩
    have pi0 := Real.pi_pos
    have t := (Complex.continuous_im.tendsto _).comp (Th.particle_cr r0 P l hf hg)
    have v : ((((r / (4 * Real.pi ^ 2) * (Th.overlap Λ (3 / 2) (-1) f * Th.overlap Λ (3 / 2) 1 g) : ℝ) : ℂ) * -Complex.I)).im = -(r / (4 * Real.pi ^ 2) * (Th.overlap Λ (3 / 2) (-1) f * Th.overlap Λ (3 / 2) 1 g)) := by
      rw [Complex.im_ofReal_mul]; simp
    rw [v] at t
    filter_upwards [t.eventually (gt_mem_nhds (show -(r / (4 * Real.pi ^ 2) * (Th.overlap Λ (3 / 2) (-1) f * Th.overlap Λ (3 / 2) 1 g)) < 0 by rw [neg_lt_zero]; positivity)), eventually_gt_atTop 0] with s hs s0
    simp only [Function.comp] at hs
    rw [Complex.im_ofReal_mul] at hs
    exact (pos_iff_neg_of_mul_neg hs).1 (div_pos (Real.exp_pos _) s0)
  · intro H _ _ _ e Γ Φ F f hf g hg h hh
    exact (Th.field_weyl P F l).rate_cr (Th.particle_rate_cr r0 P l hf hg) (Th.particle_rate_cr r0 P l hh hg)

/-- The leading term in Fock space from the ones for one particle. -/
lemma field_gen {M2 r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K}
    {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K} (P : Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H} (F : FreeTheory .dS (sphereM M2 r) w U q e Γ Φ)
    {f g h : TestFn} {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) {R R' : ℝ → ℂ} {B B' : ℝ} (b : ∀ s, ‖R s‖ ≤ B) (b' : ∀ s, ‖R' s‖ ≤ B')
    (t : Tendsto (fun s : ℝ => (a s : ℂ) * inner ℂ (w f) (U (Th.time Λ s) (w g)) - R s) atTop (𝓝 0)) (t' : Tendsto (fun s : ℝ => (a s : ℂ) * inner ℂ (w h) (U (Th.time Λ s) (w g)) - R' s) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ => (a s : ℂ) * (inner ℂ (Φ f (e 0)) (Γ (Th.time Λ s) (Φ g (Γ (Th.time Λ (-s)) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0))) -
      inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) * (R s - conj (R' s))) atTop (𝓝 0) := by
  have W := Th.field_weyl P F l
  have c := (Complex.continuous_conj.tendsto _).comp t'
  rw [map_zero] at c
  have d := t.sub c
  rw [sub_zero] at d
  have T := Th.exp_tail ha (z := fun s => inner ℂ (w f) (U (Th.time Λ s) (w g)) - conj (inner ℂ (w h) (U (Th.time Λ s) (w g)))) (R := fun s => R s - conj (R' s)) (B := B + B')
    (fun s => (norm_sub_le _ _).trans (add_le_add (b s) (by rw [RCLike.norm_conj]; exact b' s))) (d.congr fun s => by
      simp only [Function.comp, map_sub, map_mul, Complex.conj_ofReal]; ring) (inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)))
  refine T.congr fun s => ?_
  rw [show inner ℂ (Φ f (e 0)) (Γ (Th.time Λ s) (Φ g (Γ (Th.time Λ (-s)) (Φ h (e 0))))) = _ from W.exact f g h s]

/-- The same with a limit. -/
lemma field_gen' {M2 r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K}
    {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K} (P : Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H} (F : FreeTheory .dS (sphereM M2 r) w U q e Γ Φ)
    {f g h : TestFn} {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) {L L' : ℂ}
    (t : Tendsto (fun s : ℝ => (a s : ℂ) * inner ℂ (w f) (U (Th.time Λ s) (w g))) atTop (𝓝 L)) (t' : Tendsto (fun s : ℝ => (a s : ℂ) * inner ℂ (w h) (U (Th.time Λ s) (w g))) atTop (𝓝 L')) :
    Tendsto (fun s : ℝ => (a s : ℂ) * (inner ℂ (Φ f (e 0)) (Γ (Th.time Λ s) (Φ g (Γ (Th.time Λ (-s)) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)))) atTop
      (𝓝 (inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) * (L - conj L'))) := by
  have T := field_gen P l F ha (fun _ => le_rfl) (fun _ => le_rfl) (tendsto_sub_nhds_zero_iff.2 t) (tendsto_sub_nhds_zero_iff.2 t')
  exact tendsto_sub_nhds_zero_iff.1 T

lemma exp_top {c : ℝ} (h : 0 < c) : Tendsto (fun s : ℝ => Real.exp (c * s)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h)

lemma zero_patch (Λ : Matrix (Fin 5) (Fin 5) ℝ) : (0 : TestFn) ∈ Th.patch Λ := fun X hX => by
  have : tsupport (0 : TestFn).1 = ∅ := by rw [tsupport_eq_empty_iff]; rfl
  rw [this] at hX; exact hX.elim

lemma exp_I_norm (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma osc_bd (μ : ℝ) (a b : ℂ) (s : ℝ) : ‖Complex.exp (Complex.I * μ * s) * a + Complex.exp (-(Complex.I * μ) * s) * b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  have e1 := exp_I_norm (μ * s)
  have e2 := exp_I_norm (-(μ * s))
  rw [show Complex.I * ((μ * s : ℝ) : ℂ) = Complex.I * μ * s by push_cast; ring] at e1
  rw [show Complex.I * ((-(μ * s) : ℝ) : ℂ) = -(Complex.I * μ) * s by push_cast; ring] at e2
  rw [norm_mul, norm_mul, e1, e2, one_mul, one_mul]

/-- **The leading terms for the field operators.** -/
theorem field_tail : FieldTail := by
  intro M2 r h0 r0 K _ _ _ k w U q P Λ l H _ _ _ e Γ Φ F E G hE hG
  have W := Th.field_weyl P F l
  have E0 : ∀ f g h, E f g h ≠ 0 := fun f g h => by rw [hE]; exact W.fac_ne f g h
  have pi0 := Real.pi_pos
  refine ⟨fun f g h => ⟨E0 f g h, fun s => by rw [hE, hG]; exact W.exact f g h s⟩, fun h1 Δ hΔ => ?_, fun h1 => ?_, fun h1 μ hμ R hR => ?_⟩
  · have hΔ : Δ = 3 / 2 - kap M2 := hΔ
    have k0 : 0 < kap M2 := Real.sqrt_pos.2 (by linarith)
    have k1 := kap_lt h0
    have c0 : 0 < tailC r Δ := by
      have a := Real.Gamma_pos_of_pos (show 0 < 3 / 2 - Δ by linarith)
      have b := Real.Gamma_pos_of_pos (show 0 < Δ by linarith)
      unfold tailC; positivity
    have T := fun (f : TestFn) (hf : f ∈ Th.patch Λ) (g : TestFn) (hg : g ∈ Th.patch Λ) => Th.particle_tail h0 h1 r0 P l hf hg
    simp only [← hΔ] at T
    have X : ∀ f ∈ Th.patch Λ, ∀ g ∈ Th.patch Λ, ∀ h ∈ Th.patch Λ, Tendsto (fun s : ℝ => (Real.exp (Δ * s) : ℂ) * (G f g h s - E f g h)) atTop (𝓝 (E f g h * (tailC r Δ *
        (Complex.exp (Complex.I * (Real.pi * Δ : ℝ)) * Th.overlap Λ Δ (-1) f - Complex.exp (-(Complex.I * (Real.pi * Δ : ℝ))) * Th.overlap Λ Δ (-1) h) * Th.overlap Λ Δ 1 g))) := fun f hf g hg h hh => by
      have t := field_gen' P l F (exp_top (show 0 < Δ by linarith)) (T f hf g hg) (T h hh g hg)
      simp only [← hE, ← hG] at t
      refine t.trans_eq (congrArg (fun z => 𝓝 (E f g h * z)) ?_)
      have c := tailC_eq (r := r) h0 h1
      rw [← hΔ] at c
      rw [c, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm Δ Real.pi, neg_mul]
      push_cast; ring
    refine ⟨X, ?_⟩
    obtain ⟨f, hf, ne⟩ := Th.ov_ex l
    refine ⟨f, hf, f, hf, fun z => ?_⟩
    have u := tendsto_nhds_unique z (X f hf f hf 0 (zero_patch Λ))
    rw [Th.ov_zero, Complex.ofReal_zero, mul_zero, sub_zero] at u
    exact mul_ne_zero (E0 _ _ _) (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 c0.ne') (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (ne Δ).2))) (Complex.ofReal_ne_zero.2 (ne Δ).1)) u.symm
  · subst h1
    have at1 : Tendsto (fun s : ℝ => Real.exp (3 / 2 * s) / s) atTop atTop := by
      have := tendsto_exp_mul_div_rpow_atTop 1 (3 / 2) (by norm_num)
      simpa only [Real.rpow_one] using this
    have X : ∀ f ∈ Th.patch Λ, ∀ g ∈ Th.patch Λ, ∀ h ∈ Th.patch Λ, Tendsto (fun s : ℝ => ((Real.exp (3 / 2 * s) / s : ℝ) : ℂ) * (G f g h s - E f g h)) atTop (𝓝 (E f g h *
        (((r / (4 * Real.pi ^ 2) * ((Th.overlap Λ (3 / 2) (-1) f + Th.overlap Λ (3 / 2) (-1) h) * Th.overlap Λ (3 / 2) 1 g) : ℝ) : ℂ) * -Complex.I))) := fun f hf g hg h hh => by
      have t := field_gen' P l F at1 (Th.particle_cr r0 P l hf hg) (Th.particle_cr r0 P l hh hg)
      simp only [← hE, ← hG] at t
      refine t.trans_eq (congrArg (fun z => 𝓝 (E f g h * z)) ?_)
      rw [map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
      push_cast; ring
    refine ⟨X, ?_⟩
    obtain ⟨f, hf, ne⟩ := Th.ov_ex l
    refine ⟨f, hf, f, hf, fun z => ?_⟩
    have u := tendsto_nhds_unique z (X f hf f hf 0 (zero_patch Λ))
    rw [Th.ov_zero, add_zero] at u
    exact mul_ne_zero (E0 _ _ _) (mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (by positivity) (mul_ne_zero (ne _).2 (ne _).1))) (neg_ne_zero.2 Complex.I_ne_zero)) u.symm
  · have m0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (by linarith)
    have mc : Complex.I * (μ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 m0.ne')
    have bd : ∀ f g, ∃ B : ℝ, ∀ s, ‖R f g s‖ ≤ B := fun f g => ⟨_, fun s => by rw [hR]; exact osc_bd μ _ _ s⟩
    have T := fun (f : TestFn) (hf : f ∈ Th.patch Λ) (g : TestFn) (hg : g ∈ Th.patch Λ) => Th.particle_ring h1 r0 P l hf hg hμ (R := fun ν => ringC r ν * (Th.overlapC Λ (3 / 2 - ν) (-1) f * Th.overlapC Λ (3 / 2 - ν) 1 g)) fun ν => rfl
    simp only [← hR] at T
    have X : ∀ f ∈ Th.patch Λ, ∀ g ∈ Th.patch Λ, ∀ h ∈ Th.patch Λ, Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * (G f g h s - E f g h) - E f g h * (R f g s - conj (R h g s))) atTop (𝓝 0) := fun f hf g hg h hh => by
      obtain ⟨B, b⟩ := bd f g
      obtain ⟨B', b'⟩ := bd h g
      have t := field_gen P l F (exp_top (show (0 : ℝ) < 3 / 2 by norm_num)) b b' (T f hf g hg) (T h hh g hg)
      simpa only [← hE, ← hG] using t
    refine ⟨X, ?_⟩
    obtain ⟨f, hf, N⟩ := Th.ovC_ex l μ
    refine ⟨f, hf, f, hf, fun z => ?_⟩
    have R0 : ∀ s, R 0 f s = 0 := fun s => by rw [hR, Th.ovC_zero, Th.ovC_zero]; ring
    have u := (z.sub (X f hf f hf 0 (zero_patch Λ))).const_mul (E f f 0)⁻¹
    simp only [sub_sub_cancel, R0, map_zero, sub_zero, mul_zero] at u
    have u' := u.congr fun s => (inv_mul_cancel_left₀ (E0 f f 0) (R f f s)).trans (hR f f s)
    have a := (Th.osc_zero m0 u').1
    refine mul_ne_zero ?_ (mul_ne_zero (N (Complex.I * μ) (by simp [abs_of_pos m0])).2 (N (Complex.I * μ) (by simp [abs_of_pos m0])).1) a
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 r0.ne') (Th.CH_ne (by simp) mc)) (Complex.exp_ne_zero _)

end RealTime.DsM
