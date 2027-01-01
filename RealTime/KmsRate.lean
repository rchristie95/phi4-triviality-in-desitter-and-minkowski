import RealTime.KmsDom
import RealTime.KmsConcM

/-!
# The rate of the return to equilibrium

`ds_rate`: for test functions `f`, `g` in the static patch `⟨φ(f) φ(g moved by the time s)⟩ = O(e^{-|s|})`.  Minkowski space and the field are in `KmsRateM.lean`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix RealInnerProductSpace

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

/-- The Fourier transform of a Schwartz function on the light cone decays. -/
lemma wf_dec (h : 𝓢(R4, ℝ)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ k * ‖wf h p‖ ≤ C := by
  obtain ⟨F, hF⟩ := wf_fourier h
  obtain ⟨A, A0, hA⟩ := F.decay 0 0
  obtain ⟨B, B0, hB⟩ := F.decay k 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at hA hB
  have pi0 := Real.pi_pos
  refine ⟨2 ^ (k - 1) * (A + (2 * Real.pi) ^ k * B), by positivity, fun p => ?_⟩
  have a1 := hA (qv p)
  have a2 := hB (qv p)
  rw [← hF] at a1 a2
  have a3 : ‖p‖ ^ k ≤ (2 * Real.pi) ^ k * ‖qv p‖ ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
    have := mul_le_mul_of_nonneg_left (qv_norm p) (by positivity : 0 ≤ 2 * Real.pi)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have a4 : ‖p‖ ^ k * ‖wf h p‖ ≤ (2 * Real.pi) ^ k * B := by
    calc _ ≤ (2 * Real.pi) ^ k * ‖qv p‖ ^ k * ‖wf h p‖ := mul_le_mul_of_nonneg_right a3 (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have a5 := _root_.add_pow_le zero_le_one (norm_nonneg p) k
  rw [one_pow] at a5
  calc _ ≤ 2 ^ (k - 1) * (1 + ‖p‖ ^ k) * ‖wf h p‖ := mul_le_mul_of_nonneg_right a5 (norm_nonneg _)
    _ = 2 ^ (k - 1) * (‖wf h p‖ + ‖p‖ ^ k * ‖wf h p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add a1 a4) (by positivity)

lemma wf_int (h : 𝓢(R4, ℝ)) : Integrable (wf h) cone := by
  obtain ⟨C, C0, hC⟩ := wf_dec h 4
  refine (dec_int.const_mul C).mono' (wf_cont h).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have q : 0 < 1 + ‖p‖ := by positivity
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg q.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hC p

/-! ### De Sitter space -/

lemma qd_lap (h : 𝓢(R4, ℝ)) (s : ℝ) (p : P) : ‖lap (co h) (qd s p)‖ ≤ ∫ x, ‖cr h x‖ := by
  unfold lap
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
  have : ∀ i, (qd s p i).im = 0 := fun i => by
    have e : qd s p i = ((Real.exp (-s) : ℝ) : ℂ) * q0 p i := by unfold qd; push_cast; rfl
    rw [e, im_ofReal_mul]
    have : (q0 p i).im = 0 := by fin_cases i <;> simp [q0]
    rw [this, mul_zero]
  simp only [norm_mul, exp_norm, this, zero_mul, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one, norm_real]
  rfl

/-- One direction of time, in the standard realisation. -/
lemma wd_rate {N : ℝ} {h g : 𝓢(R4, ℝ)} (wh : InC h) (wg : InC g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖(inner ℂ (wd N h 0) (wd N g s) : ℂ)‖ ≤ C * Real.exp (-s) := by
  have pi0 := Real.pi_pos.le
  refine ⟨(∫ p, ‖wf h p‖ ∂cone) * (|cn N| * |cn N| * ∫ x, ‖cr g x‖), mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity), fun s => ?_⟩
  rw [ip_eq]
  refine (norm_integral_le_of_norm_le (((wf_int h).norm.mul_const (|cn N| * |cn N| * ∫ x, ‖cr g x‖)).mul_const (Real.exp (-s))) ?_).trans (le_of_eq ?_)
  · filter_upwards [wd_ae (N := N) wh (z := 0) ⟨le_rfl, pi0⟩, wd_ae (N := N) wg (z := s) ⟨by simp, by simpa using pi0⟩] with p h1 h2
    have e : lap (co h) (qd 0 p) = wf h p := by rw [wf_lap]; congr 1; funext i; simp [qd]
    rw [h1, h2, e, neg_zero, Complex.exp_zero, mul_one, norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_exp]
    have k : (-(s : ℂ)).re = -s := by simp
    rw [k]
    have q := qd_lap g s p
    calc |cn N| * ‖wf h p‖ * (|cn N| * Real.exp (-s) * ‖lap (co g) (qd s p)‖) ≤ |cn N| * ‖wf h p‖ * (|cn N| * Real.exp (-s) * ∫ x, ‖cr g x‖) := by gcongr
      _ = _ := by ring
  · rw [integral_mul_const, integral_mul_const]

/-- From one direction of time to both. -/
lemma both {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : ℝ → E →L[ℂ] E} (hV : UGroup V) {x y : E} {C C' : ℝ} (h : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ x (V s y) : ℂ)‖ ≤ C * Real.exp (-s))
    (h' : ∀ s : ℝ, 0 ≤ s → ‖(inner ℂ y (V s x) : ℂ)‖ ≤ C' * Real.exp (-s)) (s : ℝ) : ‖(inner ℂ x (V s y) : ℂ)‖ ≤ max C C' * Real.exp (-|s|) := by
  rcases le_total 0 s with k | k
  · rw [abs_of_nonneg k]
    exact (h s k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos k, ← hV.adj, ← norm_inner_symm]
    exact (h' (-s) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

lemma ds_rate0 {N : ℝ} (hN : 0 < N) {f g : TestFn} (hf : f ∈ patch 1) (hg : g ∈ patch 1) : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (wS N .dS f) (US N .dS (boost s) (wS N .dS g)) : ℂ)‖ ≤ C * Real.exp (-|s|) := by
  have key : ∀ f ∈ patch 1, ∃ h : 𝓢(R4, ℝ), InC h ∧ wd N h 0 = wS N .dS f := fun f hf => by
    obtain ⟨f', e, s⟩ := cut hf
    have c : InCh .dS f'.1 := ⟨f'.2, fun X hX => by
      have := (abs_lt.1 (s X hX)).1
      change X 0 + X 4 ≠ 0
      linarith⟩
    obtain ⟨h, -, hh⟩ := hch_schwartz c
    have w := patch_chart s hh
    exact ⟨h, w, (wd_zero hN c hh w).trans ((wS_eq hN (isV_congr (wS_ip hN f) e)).symm ▸ rfl)⟩
  obtain ⟨h, wh, eh⟩ := key f hf
  obtain ⟨h', wh', eh'⟩ := key g hg
  have sh : ∀ {h : 𝓢(R4, ℝ)}, InC h → ∀ s : ℝ, US N .dS (boost s) (wd N h 0) = wd N h s := fun w s => by
    have := (wd_orbit hN w).shift 0 ⟨le_rfl, Real.pi_pos.le⟩ s
    rw [zero_add] at this; exact this.symm
  obtain ⟨C, -, hC⟩ := wd_rate (N := N) wh wh'
  obtain ⟨C', -, hC'⟩ := wd_rate (N := N) wh' wh
  rw [← eh, ← eh']
  exact ⟨_, both (boost_grp hN) (fun s _ => by rw [sh wh']; exact hC s) fun s _ => by rw [sh wh]; exact hC' s⟩

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}

/-- **The rate in de Sitter space**, for one particle. -/
theorem ds_rate [CompleteSpace K] (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-|s|) := by
  obtain ⟨J, L⟩ := exists_lift P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨C, hC⟩ := ds_rate0 DSTriviality.Mink.NS_pos f1 g1
  refine ⟨C, fun s => ?_⟩
  have h := (P.U_mul _ _ (time_isom l s) l).2
  have h' := (P.U_mul _ _ l (boost_isom s)).2
  rw [time_mul l, ← h'] at h
  have e : U (time Λ s) (w g) = U Λ (U (boost s) (w g')) := by
    rw [← P.cov Λ g' g l cg]; exact congrArg (fun A : K →L[ℂ] K => A (w g')) h
  rw [e, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test]
  exact hC s
end

end RealTime.Kms
