import RealTime.AdsTNear
import RealTime.AdsTRun

/-!
# The renormalisation group acts on the theories in real time

`theory_scale`: a theory for `C` gives a theory for `c² C(D f, D g)`, `D f(y) = e^(-pt) f(e^(-t) y)`, on the same Hilbert spaces, with the Hamiltonian multiplied by `e^t` and the field multiplied by `c`.
`rg_eq`: if the normalised lattice fields at the scales `L_n` have the limit `C` and those at the scales `m L_n` have the limit `C'`, then `C'(f, g) = κ C(f(·/m), g(·/m))` with a number `κ` between two positive constants.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

/-! ### Theories at another scale -/

section scale
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : HTest → H} {E : ℂ → H →L[ℂ] H} {W : (Fin 3 → ℝ) → H →L[ℂ] H}

lemma dil_undo (p : ℕ) (t : ℝ) {c : ℝ} (c0 : c ≠ 0) (f : HTest) : c • dil p t (c⁻¹ • dil p (-t) f) = f := by
  have s : ∀ (r : ℝ) (g : HTest), dil p t (r • g) = r • dil p t g := fun r g => ext_val fun y => by simp only [dil_val, smul_val]; ring
  rw [s, smul_smul, mul_inv_cancel₀ c0, one_smul, dil_dil, add_neg_cancel, dil_zero]

theorem dyn_scale (D : Dynamics v E W) (p : ℕ) (t : ℝ) {c : ℝ} (c0 : c ≠ 0) :
    Dynamics (fun f => v (c • dil p t f)) (fun z => E ((Real.exp t : ℝ) * z)) fun a => W (Real.exp t • a) := by
  have e0 := Real.exp_pos t
  have re : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ (((Real.exp t : ℝ) : ℂ) * z).re := fun {z} h => by rw [Complex.re_ofReal_mul]; positivity
  have pos : ∀ {f}, PosT f → PosT (c • dil p t f) := fun {f} hf => posT_smul c (pos_dil p t hf)
  have sl : ∀ b f, c • dil p t (slide b f) = slide (Real.exp t • b) (c • dil p t f) := fun b f => by rw [dil_slide]; rfl
  refine ⟨?_, fun s hs f hf => ?_, by rw [mul_zero]; exact D.zero, fun z w hz hw => by rw [mul_add]; exact D.add _ _ (re hz) (re hw), fun z hz x => D.contr _ (re hz) x, fun z hz x y => ?_, ?_, fun x => ?_, fun s x y => ?_, fun a ha f hf => ?_,
    fun a ha x y => D.space_unitary _ (by simp [ha]) x y, fun a b ha hb => by rw [smul_add]; exact D.space_add _ _ (by simp [ha]) (by simp [hb]), fun a ha z hz => D.space_comm _ (by simp [ha]) _ (re hz), fun x => ?_⟩
  · have : (fun f => v (c • dil p t f)) '' {f | PosT f} = v '' {f | PosT f} := by
      ext x; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨_, pos hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨c⁻¹ • dil p (-t) f, posT_smul _ (pos_dil p (-t) hf), by dsimp only; rw [dil_undo p t c0]⟩
    rw [this]; exact D.dense
  · rw [sl, tvec_smul, ← D.euclid _ (by positivity) _ (pos hf)]; push_cast; rfl
  · have := D.adj _ (re hz) x y
    rwa [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at this
  · exact D.holo.comp (differentiableOn_id.const_mul _) fun z hz => by
      have hz : 0 < z.re := hz
      change 0 < (((Real.exp t : ℝ) : ℂ) * z).re
      rw [Complex.re_ofReal_mul]; positivity
  · exact (D.cont x).comp (continuous_const.mul continuous_id).continuousOn fun z hz => re hz
  · have := D.unitary (Real.exp t * s) x y
    have e : Complex.I * ((Real.exp t * s : ℝ) : ℂ) = ((Real.exp t : ℝ) : ℂ) * (Complex.I * s) := by push_cast; ring
    rwa [e] at this
  · rw [sl, D.space _ (by simp [ha]) _ (pos hf)]
  · exact (D.space_cont x).comp (continuous_const_smul (Real.exp t)).continuousOn fun a ha => by
      have ha : a 0 = 0 := ha
      change (Real.exp t • a) 0 = 0; simp [ha]

end scale

/-- **The theory at another scale**, on the same Hilbert spaces: `H` is replaced by `m H`, momenta by `m` times the momenta, and the field `φ(f)` by `√κ φ(f(·/m))`. -/
theorem theory_scale {C : HTest → HTest → ℝ} (h : HalfCov C) {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {v : HTest → H} {E : ℂ → H →L[ℂ] H} {W : (Fin 3 → ℝ) → H →L[ℂ] H} {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {W₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (T : Theory C v E W k E₁ W₁) {κ m : ℝ} (κ0 : 0 < κ) (m0 : 0 < m) :
    Theory (rgC κ m C) (fun f => v (√κ • dil 0 (Real.log m) f)) (fun z => E (m * z)) (fun a => W (m • a)) (fun f => k (√κ • dil 0 (Real.log m) f)) (fun z => E₁ (m * z)) fun a => W₁ (m • a) := by
  set t := Real.log m with ht
  have et : Real.exp t = m := Real.exp_log m0
  have c0 : √κ ≠ 0 := (Real.sqrt_pos.2 κ0).ne'
  have cc : √κ * √κ = κ := Real.mul_self_sqrt κ0.le
  have D := dyn_scale T.dyn 0 t c0
  have D₁ := dyn_scale T.dyn_one 0 t c0
  rw [et] at D D₁
  have pos : ∀ {f}, PosT f → PosT (√κ • dil 0 t f) := fun {f} hf => posT_smul _ (pos_dil 0 t hf)
  have val : ∀ f g, C (√κ • dil 0 t f) (√κ • dil 0 t g) = rgC κ m C f g := fun f g => by
    rw [h.smul, smul_r h, ← mul_assoc, cc]; rfl
  have z0 : √κ • dil 0 t 0 = 0 := ext_val fun y => by simp [dil_val]
  have re : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ ((m : ℂ) * z).re := fun {z} h => by rw [Complex.re_ofReal_mul]; positivity
  have tr : ∀ f, trefl (√κ • dil 0 t f) = √κ • dil 0 t (trefl f) := fun f => by rw [trefl_smul, trefl_dil]
  refine ⟨fun f g hf hg => ?_, D, by rw [z0]; exact T.vac_norm, fun z hz => by rw [z0]; exact T.vac_time _ (re hz), fun a ha => by rw [z0]; exact T.vac_space _ (by simp [ha]), fun f g hf hg => ?_, D₁, fun z hz f g hf hg => ?_⟩
  · have e : √κ • dil 0 t g - trefl (√κ • dil 0 t f) = √κ • dil 0 t (g - trefl f) := by
      rw [tr]; exact ext_val fun y => by simp only [sub_val, smul_val, dil_val]; ring
    rw [T.inner_field _ _ (pos hf) (pos hg), e, val]
  · rw [T.inner_one _ _ (pos hf) (pos hg), tr, val]
  · rw [T.free _ (re hz) _ _ (pos hf) (pos hg), val, val]

/-! ### The change of scale on the lattice -/

lemma TA_scale {S S' : ℝ} (S0 : 0 < S) {L m : ℕ} (m0 : 0 < m) (f : HTest) (φ : Site → ℝ) : TA S' (m * L) f.1 φ = (m : ℝ) ^ 3 * √S / √S' * TA S L (dil 0 (Real.log m) f).1 φ := by
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  have s0 : √S ≠ 0 := (Real.sqrt_pos.2 S0).ne'
  have e : ∑' x : Site, ((x 3 / (m * L : ℕ) : ℝ) ^ 4)⁻¹ * f.1 (fun i => x i / (m * L : ℕ)) * ((x 3 / (m * L : ℕ) : ℝ) * φ x)
      = (m : ℝ) ^ 3 * ∑' x : Site, ((x 3 / L : ℝ) ^ 4)⁻¹ * (dil 0 (Real.log m) f).1 (fun i => x i / L) * ((x 3 / L : ℝ) * φ x) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have a : (fun i => (x i : ℝ) / (m * L : ℕ)) = Real.exp (-Real.log m) • fun i => (x i : ℝ) / L := by
      ext i
      rw [Real.exp_neg, Real.exp_log mp, Pi.smul_apply, smul_eq_mul]; push_cast; rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
    rw [dil_val, a, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    have b : (x 3 : ℝ) / (m * L : ℕ) = (x 3 / L) / m := by push_cast; rw [div_mul_eq_div_div_swap]
    rw [b]
    by_cases k : (x 3 : ℝ) / L = 0
    · rw [k]; simp
    · field_simp
  unfold TA
  rw [e]; field_simp

section low
variable {S : Z4 → ℝ} {J c C : ℝ} (H : Low S J c C) (c0 : 0 ≤ c)
include H c0

/-- The size in a larger box, from the sliding-scale infrared bound. -/
lemma sg_big {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m) : sg S (m * L) ≤ 2916 * c * m ^ 6 * sg S L := by
  set h := L / 2 with hh
  have h1 : 1 ≤ h := by omega
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  have h3 : (L : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : L ≤ 3 * h)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have mL : 1 ≤ m * L := Nat.mul_pos hm (by omega)
  have mL' : (1 : ℝ) ≤ m * L := by exact_mod_cast mL
  have χ0 := H.chi0 h
  have row : ∀ x ∈ zb (m * L), ∑ y ∈ zb (m * L), S (x - y) ≤ chiB S (2 * (m * L)) := fun x hx => by
    simpa [chiB] using row_le H.nonneg hx fun _ => True
  have a := Finset.sum_le_card_nsmul _ _ _ row
  rw [zb_card, nsmul_eq_mul] at a
  have u := H.up h1 (r := 2 * (m * L)) (by have := Nat.le_mul_of_pos_left L hm; omega)
  have u' : chiB S (2 * (m * L)) ≤ 36 * c * m ^ 2 * chiB S h := by
    refine le_of_mul_le_mul_left (u.trans ?_) (show (0 : ℝ) < h ^ 2 by positivity)
    push_cast
    have : (L : ℝ) ^ 2 ≤ 9 * h ^ 2 := by nlinarith
    calc c * (2 * (m * L : ℝ)) ^ 2 * chiB S h = 4 * c * m ^ 2 * chiB S h * L ^ 2 := by ring
      _ ≤ 4 * c * m ^ 2 * chiB S h * (9 * h ^ 2) := by gcongr
      _ = _ := by ring
  have e4 : (((2 * (m * L) + 1) ^ 4 : ℕ) : ℝ) ≤ 81 * m ^ 4 * L ^ 4 := by
    push_cast
    exact (pow_le_pow_left₀ (by positivity) (show (2 * (m * L) + 1 : ℝ) ≤ 3 * (m * L) by linarith) 4).trans_eq (by ring)
  calc sg S (m * L) ≤ 81 * m ^ 4 * L ^ 4 * (36 * c * m ^ 2 * chiB S h) := a.trans (mul_le_mul e4 u' (H.chi0 _) (by positivity))
    _ = 2916 * c * m ^ 6 * (L ^ 4 * chiB S h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sg_low H.nonneg L) (by positivity)

end low

section fl
variable {ρ ρ' : ℕ → Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
include F

/-- The ratio of the normalisations. -/
lemma Fl.ratio {m : ℕ} (m0 : 0 < m) : ∀ᶠ n in atTop, 0 < Sig (μ n) (L n) ∧ 0 < Sig (μ n) (m * L n) ∧ 1 / (2916 * c) ≤ (m : ℝ) ^ 6 * (Sig (μ n) (L n) / Sig (μ n) (m * L n)) ∧ (m : ℝ) ^ 6 * (Sig (μ n) (L n) / Sig (μ n) (m * L n)) ≤ m ^ 6 := by
  have c0 : 0 < c := zero_lt_one.trans_le F.c1
  filter_upwards [F.s.scale.eventually_ge_atTop 8] with n hn
  have p := F.pos n hn
  have le : Sig (μ n) (L n) ≤ Sig (μ n) (m * L n) := by
    rw [F.size, F.size]
    have sub := Current.zb_mono (Nat.le_mul_of_pos_left (L n) m0)
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (F.low n).nonneg _).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Finset.sum_nonneg fun _ _ => (F.low n).nonneg _)
  have p' := p.trans_le le
  refine ⟨p, p', ?_, mul_le_of_le_one_right (by positivity) ((div_le_one p').2 le)⟩
  have b := sg_big (F.low n) c0.le (L := L n) (m := m) (by omega) m0
  rw [← F.size, ← F.size] at b
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) p']; linarith

lemma Fl.ratio_lim {m : ℕ} (m0 : 0 < m) {C : HTest → HTest → ℝ}
    (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g))) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {κ : ℝ}
    (lim : Tendsto ((fun n => (m : ℝ) ^ 6 * (Sig (μ n) (L n) / Sig (μ n) (m * L n))) ∘ ns) atTop (𝓝 κ)) (f g : HTest) :
    Tendsto ((fun n => ∫ φ, TA (Sig (μ n) (m * L n)) (m * L n) f.1 φ * TA (Sig (μ n) (m * L n)) (m * L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) ∘ ns) atTop (𝓝 (rgC κ m C f g)) := by
  refine (lim.mul ((two (dil 0 (Real.log m) f) (dil 0 (Real.log m) g)).comp hn)).congr' ?_
  filter_upwards [hn.eventually (F.ratio m0)] with n h
  obtain ⟨p, p', -, -⟩ := h
  simp only [Function.comp_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [TA_scale p m0 f, TA_scale p m0 g]
  have a := Real.mul_self_sqrt p.le
  have b := Real.mul_self_sqrt p'.le
  have : ∀ x y : ℝ, (m : ℝ) ^ 3 * √(Sig (μ (ns n)) (L (ns n))) / √(Sig (μ (ns n)) (m * L (ns n))) * x * ((m : ℝ) ^ 3 * √(Sig (μ (ns n)) (L (ns n))) / √(Sig (μ (ns n)) (m * L (ns n))) * y)
      = (m : ℝ) ^ 6 * ((√(Sig (μ (ns n)) (L (ns n))) * √(Sig (μ (ns n)) (L (ns n)))) / (√(Sig (μ (ns n)) (m * L (ns n))) * √(Sig (μ (ns n)) (m * L (ns n))))) * (x * y) := fun x y => by
    have := (Real.sqrt_pos.2 p').ne'
    field_simp
  rw [this, a, b]

/-- **The limits at two scales.** -/
theorem rg_eq {m : ℕ} (m0 : 0 < m) {C C' : HTest → HTest → ℝ}
    (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g)))
    (two' : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (m * L n)) (m * L n) f.1 φ * TA (Sig (μ n) (m * L n)) (m * L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C' f g))) :
    ∃ κ : ℝ, 1 / (2916 * c) ≤ κ ∧ κ ≤ m ^ 6 ∧ C' = rgC κ m C := by
  obtain ⟨κ, hκ, ns, mono, lim⟩ := (isCompact_Icc (a := 1 / (2916 * c)) (b := (m : ℝ) ^ 6)).tendsto_subseq' (((F.ratio m0).mono fun n h => h.2.2).frequently)
  refine ⟨κ, hκ.1, hκ.2, funext fun f => funext fun g => ?_⟩
  exact tendsto_nhds_unique ((two' f g).comp mono.tendsto_atTop) (F.ratio_lim m0 two mono.tendsto_atTop lim f g)

end fl

/-! ### No anomalous dimension at the critical coupling -/

/-- The flat covariances at two scales. -/
lemma flat_scale {S : Z4 → ℝ} {L m : ℕ} (s0 : 0 < sg S L) (s1 : 0 < sg S (m * L)) {χ χ' : Test} (e : ∀ y, χ' y = χ ((1 / m : ℝ) • y)) : cov S (m * L) χ χ = sg S L / sg S (m * L) * cov S L χ' χ' := by
  have p : ∀ x, χ (Flat.pt (m * L) x) = χ' (Flat.pt L x) := fun x => by
    rw [e]; congr 1; ext i
    unfold Flat.pt
    rw [Pi.smul_apply, smul_eq_mul]; push_cast; rw [div_mul_eq_div_div_swap, one_div_mul_eq_div]
  unfold cov
  simp only [p]
  field_simp

/-- **Canonical scaling at the critical coupling**: `m⁶ Σ_L / Σ_(mL) → 1`, if both scales are outside the exceptional set. -/
lemma ratio_one {S : Z4 → ℝ} {L : ℕ → ℕ} {m : ℕ} (m0 : 0 < m) (s0 : ∀ L, 0 < sg S L) (h : ∀ f g : Test, Tendsto (fun n => cov S (L n) f g) atTop (𝓝 (freeCov f g))) (h' : ∀ f g : Test, Tendsto (fun n => cov S (m * L n) f g) atTop (𝓝 (freeCov f g))) :
    Tendsto (fun n => (m : ℝ) ^ 6 * (sg S (L n) / sg S (m * L n))) atTop (𝓝 1) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  obtain ⟨χ, χ0, χ1⟩ := exists_one
  have A0 : 0 < freeCov χ χ := free_pos χ0 χ0 ⟨0, by rw [χ1 0 (by simp)]; exact one_ne_zero⟩ ⟨0, by rw [χ1 0 (by simp)]; exact one_ne_zero⟩
  let χ' : Test := χ.comp (Homeomorph.smulOfNeZero (1 / m : ℝ) (by positivity))
  have e : ∀ y, χ' y = χ ((1 / m : ℝ) • y) := fun _ => rfl
  have fs := free_scale χ χ' (m := 1 / m) (by positivity) e
  have B0 : 0 < freeCov χ' χ' := by rw [fs]; positivity
  have l := ((h' χ χ).div (h χ' χ') B0.ne').const_mul ((m : ℝ) ^ 6)
  have v : (m : ℝ) ^ 6 * (freeCov χ χ / freeCov χ' χ') = 1 := by rw [fs]; field_simp
  rw [v] at l
  refine l.congr' ?_
  filter_upwards [(h χ' χ').eventually_const_lt B0] with n hn
  rw [Pi.div_apply, flat_scale (s0 _) (s0 _) e, mul_div_cancel_right₀ _ hn.ne']

/-! ### The statements -/

lemma rg_theory {C : HTest → HTest → ℝ} (h : HalfCov C) {κ m : ℝ} (κ0 : 0 < κ) (m0 : 0 < m) : RgTheory κ m C := fun _ _ _ _ _ _ _ _ _ _ _ _ T => theory_scale h T κ0 m0

/-- The sequence of scales `m L_n`. -/
lemma scale_mul {L : ℕ → ℕ} (h : Tendsto L atTop atTop) {m : ℕ} (m0 : 0 < m) : Tendsto (fun n => m * L n) atTop atTop := h.const_mul_atTop' m0

theorem rg_step {ρ ρ' : ℕ → Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
    (T : TimeLim M2 L μ σ) (T' : ∀ m : ℕ, 0 < m → TimeLim M2 (fun n => m * L n) μ σ) : RgStep (1 / (2916 * c)) L μ σ := fun m m0 C hC => by
  have c0 : 0 < c := zero_lt_one.trans_le F.c1
  refine ⟨(T' m m0).1, fun ns C' mono hC' => ?_⟩
  have hC₁ : FieldLim (L ∘ id) (μ ∘ id) (σ ∘ id) C := hC
  have h := ((T.2 id C strictMono_id hC₁).1).1
  obtain ⟨κ, h1, h2, e⟩ := rg_eq (F.sub mono.tendsto_atTop) m0 (fun f g => (hC.two f g).comp mono.tendsto_atTop) hC'.two
  exact ⟨κ, h1, h2, e, rg_theory h (lt_of_lt_of_le (by positivity) h1) (by exact_mod_cast m0)⟩

end RealTime.AdsT
