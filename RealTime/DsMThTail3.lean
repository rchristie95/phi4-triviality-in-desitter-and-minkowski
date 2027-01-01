import RealTime.DsMThTail2

/-!
# The overlaps with the modes at late times

`ov_chart`: the overlaps with `(X₄ ± X₀)^(-Δ)` in the coordinates of Minkowski space.  `ov_pull`: for the other observers.  `ov_pos`: they are positive for positive test functions.  `particle_tail`: the
asymptotics at late times for every realisation and every observer.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

/-- A test function in the patch in the coordinates of Minkowski space. -/
theorem exists_orbit' (km : kap m < 3 / 2) {f : TestFn} (hf : f ∈ patch 1) : ∃ f' : TestFn, (∀ X, Pt .dS X → f.1 X = f'.1 X) ∧ (∀ X ∈ tsupport f'.1, |X 0| < X 4) ∧ Tf (gch f'.1) ∧ InC (gch f'.1) ∧
    Wz m (gch f'.1) 0 = wd m f := by
  obtain ⟨f', e, s⟩ := cut hf
  have c : InCh .dS f'.1 := ⟨f'.2, fun X hX => by
    have := (abs_lt.1 (s X hX)).1
    change X 0 + X 4 ≠ 0
    linarith⟩
  have ic := patch_chart c s
  obtain ⟨t, n⟩ := gch_tf c
  refine ⟨f', e, s, t, ic, ?_⟩
  have h1 := isVm_congr (isVm_chart km c) fun X hX => (e X hX).symm
  rw [wd_eq km h1]
  exact Subtype.ext ((Wz_val km t ic ⟨le_rfl, Real.pi_pos.le⟩).trans (vec_zero m _))

lemma ov_one (Δ σ : ℝ) {f f' : TestFn} (e : ∀ X, Pt .dS X → f.1 X = f'.1 X) :
    overlap 1 Δ σ f = ∫ x, gch f'.1 x * ((rhc .dS x) 4 + σ * (rhc .dS x) 0) ^ (-Δ) := by
  have a : overlap 1 Δ σ f = ∫ X, f'.1 X * (X 4 + σ * X 0) ^ (-Δ) ∂vol .dS := by
    unfold overlap
    refine integral_congr_ae ?_
    filter_upwards [vol_pt .dS] with X hX
    rw [e X hX, inv_one, Matrix.one_mulVec]
  have mf : Measurable fun X : Fin 5 → ℝ => ((f'.1 X * (X 4 + σ * X 0) ^ (-Δ) : ℝ) : ℂ) := by
    have := f'.2.1.continuous.measurable; fun_prop
  have v := vol_int (S := .dS) mf
  rw [integral_complex_ofReal] at v
  rw [a]
  apply ofReal_injective
  rw [v, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [gch_val]; push_cast; ring

/-- **The overlaps in the coordinates of Minkowski space.** -/
theorem ov_chart (Δ : ℝ) {f f' : TestFn} (e : ∀ X, Pt .dS X → f.1 X = f'.1 X) (c : InC (gch f'.1)) : overlap 1 Δ 1 f = ovp Δ (gch f'.1) ∧ overlap 1 Δ (-1) f = ovm Δ (gch f'.1) := by
  rw [ov_one Δ 1 e, ov_one Δ (-1) e]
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
    rw [this, Real.inv_rpow x0.le, Real.rpow_neg x0.le, inv_inv]
  · have : (rhc .dS x) 4 + -1 * (rhc .dS x) 0 = qr x / -x 0 := by simp only [rhc, qr, Matrix.cons_val]; field_simp; ring
    rw [this]

/-- The overlaps for the other observers. -/
theorem ov_pull {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (Δ σ : ℝ) {f f' : TestFn} (c : Carried .dS Λ f' f) : overlap Λ Δ σ f = overlap 1 Δ σ f' := by
  obtain ⟨-, a, b⟩ := inv_isom l
  unfold overlap
  rw [← (vol_inv l).integral_comp (mulVec_emb b)]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt .dS] with X hX
  rw [c X hX, Matrix.mulVec_mulVec, b, inv_one]

/-- A positive function has a positive integral against a positive weight. -/
lemma int_pos {g w : (Fin 4 → ℝ) → ℝ} (h : Tf g) (cw : ContinuousOn w (tsupport g)) (w0 : ∀ x ∈ tsupport g, 0 < w x) (g0 : ∀ x, 0 ≤ g x) (ne : ∃ x, g x ≠ 0) : 0 < ∫ x, g x * w x := by
  have i : Integrable fun x => g x * w x := by
    have a : IntegrableOn (fun x => g x * w x) (tsupport g) := (h.1.continuous.continuousOn.mul cw).integrableOn_compact h.2.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => subset_tsupport _ ?_).1 a
    exact left_ne_zero_of_mul hx
  have nn : ∀ x, 0 ≤ g x * w x := fun x => by
    by_cases k : g x = 0
    · simp [k]
    · exact mul_nonneg (g0 x) (w0 x (subset_tsupport _ k)).le
  refine (integral_pos_iff_support_of_nonneg nn i).2 ?_
  have o : IsOpen {x | g x ≠ 0} := isOpen_ne_fun h.1.continuous continuous_const
  refine (o.measure_pos volume ne).trans_le (measure_mono fun x hx => ?_)
  exact mul_ne_zero hx (w0 x (subset_tsupport _ hx)).ne'

lemma ov_pos1 (Δ : ℝ) {f : TestFn} (hf : f ∈ patch 1) (f0 : ∀ X, Pt .dS X → 0 ≤ f.1 X) (ne : ∃ X, Pt .dS X ∧ f.1 X ≠ 0) : 0 < overlap 1 Δ 1 f ∧ 0 < overlap 1 Δ (-1) f := by
  obtain ⟨f', e, s, t, c, -⟩ := exists_orbit' (m := 2) kap_two hf
  have g0 : ∀ x, 0 ≤ gch f'.1 x := fun x => by
    by_cases k : gch f'.1 x = 0
    · rw [k]
    have n := c.neg (subset_tsupport _ k)
    rw [gch_val, ← e _ (real_pt (neg_pos.1 n).ne).1]
    exact mul_nonneg (by positivity) (f0 _ (real_pt (neg_pos.1 n).ne).1)
  have g1 : ∃ x, gch f'.1 x ≠ 0 := by
    obtain ⟨X, hX, k⟩ := ne
    rw [e X hX] at k
    have a := (abs_lt.1 (s X (subset_tsupport _ k))).1
    have u : rlc .dS X ≠ 0 := by change X 0 + X 4 ≠ 0; linarith
    refine ⟨rch .dS X, ?_⟩
    have q : rel .dS (rch .dS X) ≠ 0 := fun h => by
      have := rlc_rhc .dS (rch .dS X)
      rw [rhc_rch hX u, h, inv_zero] at this; exact u this
    rw [gch_val, rhc_rch hX u]
    exact mul_ne_zero (by positivity) k
  obtain ⟨a, b⟩ := ov_chart Δ e c
  rw [a, b]
  have n : ∀ x ∈ tsupport (gch f'.1), -x 0 ≠ 0 := fun x hx => (c.neg hx).ne'
  refine ⟨int_pos t ?_ (fun x hx => Real.rpow_pos_of_pos (c.neg hx) _) g0 g1, int_pos t ?_ (fun x hx => Real.rpow_pos_of_pos (qr_div_pos c hx) _) g0 g1⟩
  · exact (by fun_prop : Continuous fun x : Fin 4 → ℝ => -x 0).continuousOn.rpow_const fun x hx => Or.inl (n x hx)
  · refine ContinuousOn.rpow_const ?_ fun x hx => Or.inl (qr_div_pos c hx).ne'
    unfold qr
    exact (by fun_prop : Continuous fun x : Fin 4 → ℝ => x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2).continuousOn.div₀ (by fun_prop : Continuous fun x : Fin 4 → ℝ => -x 0).continuousOn n

/-- **The overlaps of positive test functions are positive.** -/
theorem ov_pos {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (Δ : ℝ) {f : TestFn} (hf : f ∈ patch Λ) (f0 : ∀ X, Pt .dS X → 0 ≤ f.1 X) (ne : ∃ X, Pt .dS X ∧ f.1 X ≠ 0) :
    0 < overlap Λ Δ 1 f ∧ 0 < overlap Λ Δ (-1) f := by
  obtain ⟨-, a, b⟩ := inv_isom l
  obtain ⟨f', f1, c⟩ := patch_pull l hf
  rw [ov_pull l Δ 1 c, ov_pull l Δ (-1) c]
  refine ov_pos1 Δ f1 (fun X hX => ?_) ?_
  · rw [← c X hX]; exact f0 _ (isom_pt l hX)
  · obtain ⟨X, hX, k⟩ := ne
    have hX' := isom_pt (inv_isom l).1 hX
    refine ⟨Λ⁻¹ *ᵥ X, hX', ?_⟩
    rw [← c _ hX', Matrix.mulVec_mulVec, a, Matrix.one_mulVec]; exact k

/-- The time translations map the test functions of the static patch to each other. -/
lemma patch_move {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) {g : TestFn} (hg : g ∈ patch Λ) : ∃ g' ∈ patch Λ, Carried .dS (time Λ s) g g' := by
  have i := time_isom l s
  have a : time Λ s * time Λ (-s) = 1 := by rw [← time_add l, add_neg_cancel, time_zero l]
  have b : time Λ (-s) * time Λ s = 1 := by rw [← time_add l, neg_add_cancel, time_zero l]
  obtain ⟨t1, t2⟩ := test_comp (time Λ (-s)) b a g.2
  refine ⟨⟨_, t1⟩, fun X hX hp => ?_, fun X _ => ?_⟩
  · have := inPatch_time l _ s (hg _ (t2 X hX) (isom_pt (time_isom l (-s)) hp))
    rwa [Matrix.mulVec_mulVec, a, Matrix.one_mulVec] at this
  · change g.1 (time Λ (-s) *ᵥ (time Λ s *ᵥ X)) = g.1 X
    rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K}

/-- **The asymptotics at late times**, for every realisation and every observer. -/
theorem particle_tail (h0 : 0 < m) (h1 : m < 9 / 4) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ)
    (hg : g ∈ patch Λ) :
    Tendsto (fun s : ℝ => (Real.exp ((3 / 2 - kap m) * s) : ℂ) * inner ℂ (w f) (U (time Λ s) (w g))) atTop
      (𝓝 (((r * CL (kap m) * (overlap Λ (3 / 2 - kap m) (-1) f * overlap Λ (3 / 2 - kap m) 1 g) : ℝ) : ℂ) * cexp (I * (((3 / 2 - kap m) * Real.pi : ℝ) : ℂ)))) := by
  have km := kap_lt h0
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  obtain ⟨f'', e1, -, tf, ic, ef⟩ := exists_orbit' km f1
  obtain ⟨g'', e2, -, tg, ic', eg⟩ := exists_orbit' km g1
  rw [ov_pull l _ _ cf, ov_pull l _ _ cg, (ov_chart _ e1 ic).2, (ov_chart _ e2 ic').1]
  have t := (tail_bd h0 h1 tf ic tg ic').const_mul (r : ℂ)
  refine (t.congr fun s => ?_).trans_eq ?_
  · rw [Wz_orb km tg ic', ef, eg, time_back P l cg, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0]; ring
  · congr 1; push_cast; ring
end

end RealTime.DsM.Th
