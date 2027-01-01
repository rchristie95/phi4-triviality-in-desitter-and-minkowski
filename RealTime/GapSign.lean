import RealTime.GapCont

/-!
# The reflection inequality for test functions that change sign

The inequality for `f, h ≥ 0` is applied to the positive and negative parts.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

/-! ### Positive and negative parts -/

/-- The positive part of `f`. -/
noncomputable def posT (f : Test) : Test := ⟨⟨fun y => max (f y) 0, by have := f.continuous; fun_prop⟩, f.hasCompactSupport.mono fun y hy h => hy (by change max (f y) 0 = 0; rw [h, max_self])⟩

lemma posT_in {f : Test} (hf : In f) : PosIn (posT f) := by
  have s : Function.support (posT f) ⊆ Function.support f := fun y hy h => hy (by change max (f y) 0 = 0; rw [h, max_self])
  exact ⟨fun _ => le_max_right _ _, (closure_mono s).trans hf⟩

lemma neg_in {f : Test} (hf : In f) : In (-f) := by
  have s : Function.support (-f : Test) ⊆ Function.support f := fun y hy h => hy (by change -f y = 0; rw [h, neg_zero])
  exact (closure_mono s).trans hf

lemma posT_sub (f : Test) : f + posT (-f) = posT f := by
  ext y
  change f y + max (-f y) 0 = max (f y) 0
  rcases le_total (f y) 0 with h | h <;> simp [h]

lemma posT_abs (f : Test) : absT f = posT f + posT (-f) := by
  ext y
  change |f y| = max (f y) 0 + max (-f y) 0
  rcases le_total (f y) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]

/-- Additive in both arguments. -/
structure Bil (B : Test → Test → ℝ) : Prop where
  left : ∀ f g k, B (f + g) k = B f k + B g k
  right : ∀ f g k, B f (g + k) = B f g + B f k

lemma Bil.smul {B : Test → Test → ℝ} (b : Bil B) (c : ℝ) : Bil fun f g => c * B f g :=
  ⟨fun f g k => by rw [b.left]; ring, fun f g k => by rw [b.right]; ring⟩

lemma Bil.refl {B : Test → Test → ℝ} (b : Bil B) : Bil fun f h => B f (h.comp thR) :=
  ⟨fun f g k => b.left _ _ _, fun f g k => b.right f (g.comp thR) (k.comp thR)⟩

/-- From positive functions to all functions. -/
lemma sign_bound {E C R : Test → Test → ℝ} (bE : Bil E) (bC : Bil C) (bR : Bil R) {e : ℝ} (e0 : 0 ≤ e) (f h : Test)
    (H : (C (posT f) (posT h) - R (posT f) (posT h) - e ≤ E (posT f) (posT h) ∧ E (posT f) (posT h) ≤ C (posT f) (posT h) + e) ∧
      (C (posT f) (posT (-h)) - R (posT f) (posT (-h)) - e ≤ E (posT f) (posT (-h)) ∧ E (posT f) (posT (-h)) ≤ C (posT f) (posT (-h)) + e) ∧
      (C (posT (-f)) (posT h) - R (posT (-f)) (posT h) - e ≤ E (posT (-f)) (posT h) ∧ E (posT (-f)) (posT h) ≤ C (posT (-f)) (posT h) + e) ∧
      (C (posT (-f)) (posT (-h)) - R (posT (-f)) (posT (-h)) - e ≤ E (posT (-f)) (posT (-h)) ∧ E (posT (-f)) (posT (-h)) ≤ C (posT (-f)) (posT (-h)) + e)) :
    |E f h - C f h| ≤ R (absT f) (absT h) + 12 * e := by
  have sp : ∀ {B : Test → Test → ℝ}, Bil B → B f h = B (posT f) (posT h) - B (posT f) (posT (-h)) - B (posT (-f)) (posT h) + B (posT (-f)) (posT (-h)) := fun {B} b => by
    have h1 := b.left f (posT (-f)) h
    have h2 := b.right (posT f) h (posT (-h))
    have h3 := b.right (posT (-f)) h (posT (-h))
    rw [posT_sub] at h1 h2 h3
    linarith
  rw [posT_abs f, posT_abs h, bR.left, bR.right, bR.right, sp bE, sp bC]
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := H
  rw [abs_le]
  constructor <;> linarith [e0]

/-! ### The bilinear forms -/

lemma bil_symm {B : Test → Test → ℝ} (a : ∀ f g k, B (f + g) k = B f k + B g k) (s : ∀ f g, B f g = B g f) : Bil B :=
  ⟨a, fun f g k => by rw [s, a, s g, s k]⟩

lemma massless_bil : Bil massless := by
  have e : ∀ f g, massless f g = 1 / (4 * Real.pi ^ 2) * ((∫ z in boxes 1, invSq z) * freeCov f g) := fun f g => by
    unfold massless freeCov
    rw [mul_div_cancel₀ _ box_int_pos.ne', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    unfold invSq
    dsimp only
    rw [one_div, mul_inv, one_div]; ring
  refine bil_symm (fun f g k => ?_) fun f g => ?_
  · rw [e, e, e, free_euclid.add]; ring
  · rw [e, e, free_euclid.symm]

/-- The covariance of a smeared field is bilinear. -/
lemma fld_bil {p : Site → Fin 4 → ℝ} (fin : ∀ f : Test, ∃ s : Finset Site, ∀ x ∉ s, f (p x) = 0) {c : ℝ} {X : Test → Cfg → ℝ} (hX : ∀ f φ, X f φ = c * ∑' x, f (p x) * φ x)
    {σ : ProbabilityMeasure Cfg} (I : ∀ (s : Finset Z4) (w v : Z4 → ℝ), Integrable (fun φ => lin s w φ * lin s v φ) (σ : Measure Cfg)) : Bil fun f h => ∫ φ, X f φ * X h φ ∂(σ : Measure Cfg) := by
  classical
  have e : ∀ (f : Test) (s : Finset Site), (∀ x ∉ s, f (p x) = 0) → ∀ φ, X f φ = lin s (fun x => c * f (p x)) φ := fun f s hs φ => by
    rw [hX, tsum_eq_sum (s := s) fun x hx => by rw [hs x hx, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have i : ∀ f h : Test, Integrable (fun φ => X f φ * X h φ) (σ : Measure Cfg) := fun f h => by
    obtain ⟨s, hs⟩ := fin f
    obtain ⟨t, ht⟩ := fin h
    have a := e f (s ∪ t) fun x hx => hs x fun k => hx (Finset.mem_union_left _ k)
    have b := e h (s ∪ t) fun x hx => ht x fun k => hx (Finset.mem_union_right _ k)
    simp only [a, b]
    exact I _ _ _
  have add : ∀ (f g : Test) φ, X (f + g) φ = X f φ + X g φ := fun f g φ => by
    obtain ⟨s, hs⟩ := fin f
    obtain ⟨t, ht⟩ := fin g
    have a : ∀ x ∉ s ∪ t, f (p x) = 0 := fun x hx => hs x fun k => hx (Finset.mem_union_left _ k)
    have b : ∀ x ∉ s ∪ t, g (p x) = 0 := fun x hx => ht x fun k => hx (Finset.mem_union_right _ k)
    rw [e f _ a, e g _ b, e (f + g) (s ∪ t) fun x hx => by rw [CompactlySupportedContinuousMap.add_apply, a x hx, b x hx, add_zero]]
    unfold lin
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [CompactlySupportedContinuousMap.add_apply]; ring
  refine ⟨fun f g k => ?_, fun f g k => ?_⟩
  · rw [← integral_add (i f k) (i g k)]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [add]; ring)
  · rw [← integral_add (i f g) (i f k)]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [add]; ring)

/-- Only finitely many points of `b ℤ⁴` are in the support. -/
lemma fin_scale {b : ℝ} (b0 : 0 < b) (f : Test) : ∃ s : Finset Site, ∀ x ∉ s, f (fun i => b * x i) = 0 := by
  obtain ⟨R, hR⟩ := supp_cube f.hasCompactSupport
  refine ⟨zb ⌈(R : ℝ) / b⌉₊, fun x hx => ?_⟩
  by_contra k
  refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
  have t := hR _ k i
  rw [abs_mul, abs_of_pos b0, ← le_div_iff₀' b0] at t
  have t := t.trans (Nat.le_ceil _)
  have t' : |x i| ≤ ((⌈(R : ℝ) / b⌉₊ : ℕ) : ℤ) := by exact_mod_cast t
  rw [Int.abs_eq_natAbs] at t'
  exact_mod_cast t'

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (kl : Le K) (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

include g kl in
lemma lin_II {J : ℝ} (hJ : 0 ≤ J) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) (s : Finset Z4) (w v : Z4 → ℝ) : Integrable (fun φ => lin s w φ * lin s v φ) (σ : Measure Cfg) := by
  obtain ⟨B, hB⟩ := g.bdd J.toNNReal
  exact lim_int g.nice (kl _ _ hJ (le_refl (-2 : ℝ))) hB (lim_half g hσ) ((lin_loc _ _).mul (lin_loc _ _))

include g kl in
lemma chi_bil {J : ℝ} (hJ : 0 ≤ J) {b : ℝ} (b0 : 0 < b) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) : Bil fun f h => ∫ φ, chi J b f φ * chi J b h φ ∂(σ : Measure (Site → ℝ)) :=
  fld_bil (fin_scale b0) (fun _ _ => rfl) (lin_II g kl hJ hσ)

include g kl in
lemma T_bil {J : ℝ} (hJ : 0 ≤ J) {L : ℕ} (hL : 1 ≤ L) (μ : ProbabilityMeasure (Site → ℝ)) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) : Bil fun f h => ∫ φ, T μ L f φ * T μ L h φ ∂(σ : Measure (Site → ℝ)) :=
  fld_bil (p := fun x i => x i / L) (c := 1 / √(Sig μ L)) (fun f => pt_fin f.hasCompactSupport hL) (fun f φ => by unfold T; ring) (lin_II g kl hJ hσ)

include g g2 hK in
/-- The bounds for one scale, for functions that are not negative. -/
lemma half_pos {J : ℝ} (hJ : AtMostCritical ρ J) {μ σ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (hσ : AdsState ρ (K J (-2)) σ) {L : ℕ} (hL : 1 ≤ L) {f h : Test} (hf : PosIn f) (hh : PosIn h) :
    Flat.cov (GJ ρ' J.toNNReal) L f h - Flat.cov (GJ ρ' J.toNNReal) L f (h.comp thR) ≤ ∫ φ, T μ L f φ * T μ L h φ ∂(σ : Measure Cfg) ∧
      ∫ φ, T μ L f φ * T μ L h φ ∂(σ : Measure Cfg) ≤ Flat.cov (GJ ρ' J.toNNReal) L f h := by
  have := between g g2 hK hJ hμ hσ (L := L) (by omega) (up3_in hf.2) (up3_in hh.2) (up3_nn hf) (up3_nn hh)
  simp only [TA_up3 hf.2, TA_up3 hh.2, WW_up3 hf.2, WW_up3 hh.2] at this
  exact this

include M g g2 kl hK in
/-- The bound for one scale. -/
lemma half_sign {J : ℝ} (hJ : AtMostCritical ρ J) {μ σ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (hσ : AdsState ρ (K J (-2)) σ) {L : ℕ} (hL : 1 ≤ L) {f h : Test} (hf : In f) (hh : In h) :
    |∫ φ, T μ L f φ * T μ L h φ ∂(σ : Measure Cfg) - Flat.cov (GJ ρ' J.toNNReal) L f h| ≤ Flat.cov (GJ ρ' J.toNNReal) L (absT f) ((absT h).comp thR) := by
  have P := posT_in hf
  have P' := posT_in (neg_in hf)
  have Q := posT_in hh
  have Q' := posT_in (neg_in hh)
  have two := M.pd _ (Real.toNNReal_pos.2 hJ.1) (M.le _ hJ)
  have bC : Bil (Flat.cov (GJ ρ' J.toNNReal) L) := bil_symm (fun f g k => Flat.cov_add f g k hL) fun f g => Flat.cov_symm two f g hL
  have H := fun {f h : Test} (hf : PosIn f) (hh : PosIn h) => half_pos g g2 hK hJ hμ hσ hL hf hh
  have := sign_bound (e := 0) (T_bil g kl hJ.1.le hL μ hσ) bC bC.refl le_rfl f h
    (by simp only [sub_zero, add_zero]; exact ⟨H P Q, H P Q', H P' Q, H P' Q'⟩)
  simpa using this

end main
end RealTime.Gap
