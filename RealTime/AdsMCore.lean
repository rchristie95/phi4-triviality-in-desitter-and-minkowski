import RealTime.AdsMStatement
import RealTime.AdsMInj
import RealTime.AdsMGs
/-!
# The mass law for one family

`law_core`, `time_core`: the statements of `RealTime/AdsMStatement.lean` for the field strength and the scale of the tori.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped NNReal
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat DSTriviality.Dom RealTime.Gap RealTime.AdsT
open Light (greenA)
open DSTriviality.Phi4 (Cfg)

lemma ww_in {f : E4 → ℝ} (hf : Inside f) : Inside (WW hf) := ⟨(WW hf).continuous, (WW hf).hasCompactSupport, WW_in hf⟩

lemma chiH_aver {f : E4 → ℝ} (hf : Inside f) {a : ℝ} (a0 : 0 < a) (φ : Site → ℝ) : chiH 1 a f φ = aver a (WW hf) φ := by rw [chiH_eq hf a0, ← Wall.aver_chi]

lemma covA_TG {α : ℝ} {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : covA (greenA α) f h = TG α (WW hf) (WW hh) := by
  have e : ∀ {u : E4 → ℝ} (hu : Inside u), (fun y => WW hu y * y 3 ^ 3) = u := fun {u} hu => funext fun y => by
    change ww u y * y 3 ^ 3 = u y
    by_cases k : u y = 0
    · simp [ww, k]
    · have : 0 < y 3 := hu.2.2 (subset_tsupport _ k)
      unfold ww; field_simp
  unfold covA TG
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have := dens_TG (α := α) (ww_in hf) (ww_in hh) z
  rw [e hf, e hh] at this
  exact this

lemma Del_al (M2 : ℝ) : Del M2 - 1 = al (M2 + 2) := by
  unfold Del al; rw [show (9 / 4 + M2 : ℝ) = 1 / 4 + (M2 + 2) by ring]; ring

lemma two_eq {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) {a : ℝ} (a0 : 0 < a) (σ : ProbabilityMeasure (Site → ℝ)) : ∫ φ, chiH 1 a f φ * chiH 1 a h φ ∂(σ : Measure (Site → ℝ)) = A2 σ a (WW hf) (WW hh) := by
  simp only [chiH_aver hf a0, chiH_aver hh a0]; rfl

lemma covA_two' {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : covA green2 f h = TG 1 (WW hf) (WW hh) := by
  rw [← form_TG (ww_in hf) (ww_in hh)]; exact (Wall.form_dir hf hh).symm

/-- From the forms to the fields. -/
lemma free_of {l b r : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) (A : Scale.AllScales (phiSpin l b) r) (r0 : 0 < r) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n)
    (hσ : ∀ n, AdsState (phiSpin l b) (phiK 1 (-2 + m n)) (σ n)) {α : ℝ} (α1 : 1 ≤ α) (H : ∀ f h, Inside f → Inside h → Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 (r * TG α f h)))
    {G : ℝ → ℝ} (hG : ∀ f h (hf : Inside f) (hh : Inside h), covA G f h = TG α (WW hf) (WW hh)) : FreeLim a σ r G := by
  refine ⟨fun f h hf hh => ?_, fun k f hf c => ?_⟩
  · simp only [fun n => two_eq hf hh (a0 n) (σ n)]
    rw [hG f h hf hh]; exact H _ _ (ww_in hf) (ww_in hh)
  · set F : Test := ∑ i, c i • WW (hf i) with hF
    have iF : Inside F := ⟨F.continuous, F.hasCompactSupport, comb_in (fun i => WW_in (hf i)) c⟩
    have g := gauss_law hl c1 A r0 a0 ha m0 hσ H iF
    have P := PF_TG α1 r0.le
    have ap : ∀ y, F y = ∑ i, c i * WW (hf i) y := fun y => by rw [hF, CompactlySupportedContinuousMap.sum_apply]; rfl
    have lin : ∀ (s : Finset (Fin k)) (u : E4 → ℝ), Inside u → Inside (fun y => ∑ i ∈ s, c i * WW (hf i) y) ∧ r * TG α (fun y => ∑ i ∈ s, c i * WW (hf i) y) u = ∑ i ∈ s, c i * (r * TG α (WW (hf i)) u) := fun s u iu => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        have z : Inside fun _ : E4 => (0 : ℝ) := ⟨continuous_const, HasCompactSupport.zero, by simp⟩
        refine ⟨by simpa using z, ?_⟩
        have := P.lin z z iu 0 0
        simpa using this
      | insert i s hi ih =>
        obtain ⟨i1, e1⟩ := ih
        have e : (fun y => ∑ j ∈ insert i s, c j * WW (hf j) y) = fun y => c i * WW (hf i) y + 1 * ∑ j ∈ s, c j * WW (hf j) y := funext fun y => by rw [Finset.sum_insert hi, one_mul]
        rw [e, Finset.sum_insert hi, ← e1]
        exact ⟨lin_in (ww_in (hf i)) i1 _ _, (P.lin (ww_in (hf i)) i1 iu _ _).trans (by ring)⟩
    have Fe : (F : E4 → ℝ) = fun y => ∑ i, c i * WW (hf i) y := funext ap
    have q : r * TG α F F = r * ∑ i, ∑ j, c i * c j * covA G (f i) (f j) := by
      have s1 := (lin Finset.univ F iF).2
      rw [← Fe] at s1
      rw [s1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have s2 := (lin Finset.univ (WW (hf i)) (ww_in (hf i))).2
      rw [← Fe] at s2
      rw [P.symm, s2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG _ _ (hf i) (hf j), TG_symm]; ring
    rw [q] at g
    refine g.congr fun n => integral_congr_ae (ae_of_all _ fun φ => ?_)
    have : aver (a n) F φ = ∑ i, c i * chiH 1 (a n) (f i) φ := by
      rw [Wall.aver_chi, chi_comb (a0 n)]
      exact Finset.sum_congr rfl fun i _ => by rw [chiH_eq (hf i) (a0 n)]
    dsimp only
    rw [this, mul_comm]

lemma covA_M (M2 : ℝ) : ∀ f h (hf : Inside f) (hh : Inside h), covA (greenM M2) f h = TG (al (M2 + 2)) (WW hf) (WW hh) := fun f h hf hh => by unfold greenM; rw [Del_al]; exact covA_TG hf hh

section main
variable {F : sm_Fam} {b : ℝ} (C : Ctx F b) (HS' : FamS F) (A : Scale.AllScales (phiSpin (F.l / 4) b) F.r) {Z : ℝ → ℝ} (hZ : Tendsto (fun a => scl F a / Z a) (𝓝[>] 0) (𝓝 1))
include C HS' hZ

omit HS' in
/-- The ratio of the two scales. -/
lemma ratio {a m : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : ∀ᶠ n in atTop, 0 < scl F (a n) ∧ 0 < Z (a n) ∧ m n / scl F (a n) = m n / Z (a n) * (scl F (a n) / Z (a n))⁻¹ := by
  have t : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  filter_upwards [t.eventually (scl_pos C), (hZ.comp t).eventually (lt_mem_nhds one_pos)] with n h1 h2
  have h2 : 0 < scl F (a n) / Z (a n) := h2
  have z : 0 < Z (a n) := by
    by_contra k
    exact absurd h2 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 k)))
  exact ⟨h1, z, by field_simp⟩

include A in
theorem law_core (hT : Tendsto Z (𝓝[>] 0) atTop) : MassLawAdS F.l b F.r Z := by
  have T : ∀ {a : ℕ → ℝ}, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => (scl F (a n) / Z (a n))) atTop (𝓝 1) := fun {a} a0 ha => hZ.comp (show Tendsto a atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩)
  have free : ∀ (a m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ m n) → (∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n)) →
      ∀ M : ℝ, 0 ≤ M → Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 M) → ∀ G : ℝ → ℝ, (∀ f h (hf : Inside f) (hh : Inside h), covA G f h = TG (al M) (WW hf) (WW hh)) → FreeLim a σ F.r G := fun a m σ a0 ha m0 hσ M M0 hM G hG =>
    free_of C.l0 C.hb A C.r0 a0 ha m0 hσ (al_one M0) (fun f h hf hh => two_law C a0 ha m0 hσ HS' (al_one M0) (by rw [al_eq M0]; exact hM) hf hh) hG
  refine ⟨fun a m σ a0 ha m0 hσ M2 h2 hM => ?_, fun a m σ a0 ha m0 hσ B hB => ?_, fun a m σ a0 ha m0 hσ hM f h hf hh => ?_, fun a m σ a0 ha m0 hσ S H => ?_⟩
  · refine free a m σ a0 ha m0 hσ (M2 + 2) (by linarith) ?_ _ (covA_M M2)
    have := hM.mul ((T a0 ha).inv₀ one_ne_zero)
    rw [inv_one, mul_one] at this
    exact this.congr' ((ratio C hZ a0 ha).mono fun n h => h.2.2.symm)
  · refine free a m σ a0 ha m0 hσ 0 le_rfl ?_ _ fun f h hf hh => ?_
    · have t : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
      have s : Tendsto (fun n => scl F (a n)) atTop atTop := ((T a0 ha).pos_mul_atTop one_pos (hT.comp t)).congr' ((ratio (m := m) C hZ a0 ha).mono fun n h => by
        have := h.2.1.ne'; simp only [Function.comp_apply]; field_simp)
      refine squeeze_zero' (t.eventually (scl_pos C) |>.mono fun n h => div_nonneg (m0 n) h.le) ((t.eventually (scl_pos C)).mono fun n h => div_le_div_of_nonneg_right (hB n) h.le) (s.const_div_atTop B)
    · rw [covA_two' hf hh, show al 0 = 1 by unfold al; rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
  · simp only [fun n => two_eq hf hh (a0 n) (σ n)]
    refine inf_law C HS' a0 ha m0 hσ ?_ (ww_in hf) (ww_in hh)
    refine (hM.atTop_mul_pos one_pos (by simpa using (T a0 ha).inv₀ one_ne_zero)).congr' ((ratio C hZ a0 ha).mono fun n h => h.2.2.symm)
  · -- the forms on test functions of the other convention
    have H' : ∀ f h, Inside f → Inside h → Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 (S (fun y => f y * y 3 ^ 3) fun y => h y * y 3 ^ 3)) := fun f h hf hh => by
      refine (H _ _ (cube_in hf) (cube_in hh)).congr fun n => ?_
      have e : ∀ {u : E4 → ℝ} (hu : Inside u), (WW (cube_in hu) : E4 → ℝ) = u := fun {u} hu => funext fun y => by
        change ww (fun y => u y * y 3 ^ 3) y = u y
        by_cases k : u y = 0
        · simp [ww, k]
        · have : 0 < y 3 := hu.2.2 (subset_tsupport _ k)
          unfold ww; field_simp
      rw [two_eq (cube_in hf) (cube_in hh) (a0 n), e hf, e hh]
    have e : ∀ {u : E4 → ℝ} (hu : Inside u), (fun y => WW hu y * y 3 ^ 3) = u := fun {u} hu => funext fun y => by
      change ww u y * y 3 ^ 3 = u y
      by_cases k : u y = 0
      · simp [ww, k]
      · have : 0 < y 3 := hu.2.2 (subset_tsupport _ k)
        unfold ww; field_simp
    have back : Tendsto (fun n => scl F (a n) / Z (a n)) atTop (𝓝 1) := T a0 ha
    have rr : ∀ᶠ n in atTop, m n / Z (a n) = m n / scl F (a n) * (scl F (a n) / Z (a n)) := (ratio (m := m) C hZ a0 ha).mono fun n h => by
      have := h.1.ne'; have := h.2.1.ne'; field_simp
    rcases any_limit C HS' a0 ha m0 hσ H' with ⟨h1, h2⟩ | ⟨M, M0, h1, h2⟩
    · refine Or.inl ⟨(h1.atTop_mul_pos one_pos back).congr' (rr.mono fun n h => h.symm), fun f h hf hh => ?_⟩
      have := h2 _ _ (ww_in hf) (ww_in hh)
      rwa [e hf, e hh] at this
    · refine Or.inr ⟨M - 2, by linarith, ?_, fun f h hf hh => ?_⟩
      · have := h1.mul back
        rw [mul_one] at this
        rw [sub_add_cancel]; exact this.congr' (rr.mono fun n h => h.symm)
      · have := h2 _ _ (ww_in hf) (ww_in hh)
        rw [e hf, e hh] at this
        rw [this, covA_M (M - 2) f h hf hh, sub_add_cancel]

include A in
/-- The scales `L_n` and the theories in real time. -/
theorem time_core (hT : Tendsto Z (𝓝[>] 0) atTop) : MassTime F.l b Z := fun M2 h2 => by
  have hl := C.l0
  have α1 : 1 ≤ al (M2 + 2) := al_one (by linarith)
  have fh : AdsT.SF 0 fun f h : HTest => covH (greenM M2) f.1 h.1 := by
    unfold greenM; rw [Del_al]
    exact field_H (α := al (M2 + 2)) (by linarith) (greenA_only (by linarith)).1
  refine ⟨fh.field, fun m L μ σ m0 s hM => ?_⟩
  set a : ℕ → ℝ := fun n => 1 / (max (L n) 1 : ℕ) with ha
  have ap : ∀ n, 0 < a n := fun n => by have : 0 < max (L n) 1 := by omega
                                        simp only [a]; positivity
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp (tendsto_atTop_mono (fun n => le_max_left (L n) 1) s.scale)
  have an : ∀ᶠ n in atTop, a n = 1 / (L n : ℝ) ∧ 0 < L n := (s.scale.eventually_gt_atTop 0).mono fun n h2 => ⟨by simp only [a]; rw [max_eq_left (by omega)], h2⟩
  have G := ((law_core C HS' A hZ hT).free a m σ ap a0 m0 s.ads M2 h2 (hM.congr' (an.mono fun n h => by dsimp only; rw [h.1]))).1
  have U : Tendsto (fun n => Sig (μ n) (L n) / (L n : ℝ) ^ 6) atTop (𝓝 (F.r * unit)) := by
    obtain ⟨μ0, h0⟩ := (mod_phi hl b).ex2
    have j1 : ((Jc (GS.nphi (F.l / 4) (2 * b)) : ℝ≥0) : ℝ) = 1 := ((mod_phi hl b).crit 1).1 C.hb |>.symm
    rw [j1] at h0
    have := (A.unit (fun _ => μ0) fun _ => h0).comp s.scale
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [sig_sg (good_phi hl b) (good2_phi hl b) zero_le_one h0, sig_sg (good_phi hl b) (good2_phi hl b) zero_le_one (s.flat n)]
  have R0 : 0 < F.r * unit := mul_pos C.r0 Gap.unit_pos
  have tw : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covH (greenM M2) f.1 g.1)) := fun f g => by
    have V := (G f.1 g.1 (Wall.inside f) (Wall.inside g)).div U R0.ne'
    have e : F.r * covA (greenM M2) f.1 g.1 / (F.r * unit) = covH (greenM M2) f.1 g.1 := by
      rw [covA_eq, mul_div_mul_left _ _ C.r0.ne', mul_div_cancel_left₀ _ Gap.unit_pos.ne']
    rw [e] at V
    refine V.congr' ?_
    filter_upwards [an, U.eventually (lt_mem_nhds R0)] with n ⟨h1, h2⟩ h3
    have lp : (0 : ℝ) < L n := by exact_mod_cast h2
    have Sp : 0 < Sig (μ n) (L n) := by
      by_contra k
      exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 k) (by positivity)))
    have sq := Real.mul_self_sqrt Sp.le
    have e2 : ∀ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ = (L n : ℝ) ^ 6 / Sig (μ n) (L n) * (chiH 1 (a n) f.1 φ * chiH 1 (a n) g.1 φ) := fun φ => by
      rw [Wall.TA_chiH h2, Wall.TA_chiH h2, h1]
      have s0 := (Real.sqrt_pos.2 Sp).ne'
      calc _ = (L n : ℝ) ^ 6 / (√(Sig (μ n) (L n)) * √(Sig (μ n) (L n))) * (chiH 1 (1 / (L n : ℝ)) f.1 φ * chiH 1 (1 / (L n : ℝ)) g.1 φ) := by field_simp
        _ = _ := by rw [sq]
    simp only [e2, Pi.div_apply]
    rw [integral_const_mul, div_div_eq_mul_div]; ring
  exact ⟨tw, fun k f => law_limit goodK_phi (seq_fixH (good_phi hl b) s) fh.h (fun f => by simpa only [sq] using tw f f) f⟩

end main
end RealTime.AdsM
