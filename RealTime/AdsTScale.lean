import RealTime.AdsTFree
import RealTime.AdsTReal
import RealTime.AdsTDec
import RealTime.AdsTStatement
import DSTriviality.BridgeCov
import DSTriviality.AdSGreen

/-!
# The free fields on the half-space in real time, with dilatations
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality DSTriviality Light

namespace RealTime.AdsT

lemma one_vacuum {C : HTest → HTest → ℝ} (cl : Cluster C) : OneVacuum C := fun _ _ _ _ _ _ _ _ _ _ _ _ T => ⟨vac_one T cl, vac_fock T cl, fun _ => vac_one_fix T cl, fun _ => vac_fock_fix T cl⟩

/-- The properties of the covariance. -/
structure SF (p : ℕ) (C : HTest → HTest → ℝ) : Prop where
  h : HalfCov C
  d : DilInv p C
  cl : Cluster C
  pp : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → (∃ y, f.1 y ≠ 0) → 0 < C (trefl f) f

lemma SF.field {p : ℕ} {C : HTest → HTest → ℝ} (s : SF p C) : ScaleField p C := ⟨s.h, s.d, real_time_scale s.h s.d, one_vacuum s.cl, s.pp⟩

/-- **The free field with `Δ = α + 1 > 1/2`.** -/
theorem field_green {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) : SF 0 (covD g) :=
  ⟨half_green hα hg, covD_dil g, cluster_covD (green_tail (by linarith) hg), fun _ h0 hp ne => green_particle hα hg h0 hp ne⟩

/-- The change of the convention. -/
theorem field_up {C : HTest → HTest → ℝ} (h : SF 0 C) : SF 3 fun f g => C (upH f) (upH g) :=
  ⟨half_up h.h, dil_up h.d, cluster_up h.cl, fun f h0 hp ⟨y, hy⟩ => by
    have e : upH (trefl f) = trefl (upH f) := upH_csym _ _ _ _ f
    change 0 < C (upH (trefl f)) (upH f)
    rw [e]
    have y3 : 0 < y 3 := f.2 (subset_tsupport _ hy)
    exact h.pp _ (upH_nn h0) (upH_pos hp) ⟨y, by rw [upH_val]; exact mul_ne_zero (pow_pos y3 3).ne' hy⟩⟩

theorem field_mul {p : ℕ} {C : HTest → HTest → ℝ} (h : SF p C) {c : ℝ} (c0 : 0 < c) : SF p fun f g => C f g * c :=
  ⟨half_scale h.h c0.le, fun t f g => by rw [h.d], fun f g => by simpa only [zero_mul] using (h.cl f g).mul_const c, fun f h0 hp ne => mul_pos (h.pp f h0 hp ne) c0⟩

theorem half_add {C D : HTest → HTest → ℝ} (h : HalfCov C) (k : HalfCov D) : HalfCov fun f g => C f g + D f g where
  symm f g := by rw [h.symm, k.symm]
  add f g l := by rw [h.add, k.add]; ring
  smul c f g := by rw [h.smul, k.smul]; ring
  nonneg f := add_nonneg (h.nonneg f) (k.nonneg f)
  bound r := by
    obtain ⟨A, hA⟩ := h.bound r
    obtain ⟨B, hB⟩ := k.bound r
    refine ⟨A + B, fun f g hf hg M N hM hN => ?_⟩
    have a := hA f g hf hg M N hM hN
    have b := hB f g hf hg M N hM hN
    calc _ ≤ |C f g| + |D f g| := abs_add_le _ _
      _ ≤ A * M * N + B * M * N := add_le_add a b
      _ = _ := by ring
  transl b f g := by rw [h.transl, k.transl]
  cube σ s hσ hs f g := by rw [h.cube, k.cube]
  refl_pos f hf := add_nonneg (h.refl_pos f hf) (k.refl_pos f hf)
  pos f g hf hg := add_nonneg (h.pos f g hf hg) (k.pos f g hf hg)

theorem field_add {p : ℕ} {C D : HTest → HTest → ℝ} (h : SF p C) (k : SF p D) : SF p fun f g => C f g + D f g :=
  ⟨half_add h.h k.h, fun t f g => by rw [h.d, k.d], fun f g => by simpa only [add_zero] using (h.cl f g).add (k.cl f g), fun f h0 hp ne => add_pos (h.pp f h0 hp ne) (k.pp f h0 hp ne)⟩

/-- The two conventions for the smeared field. -/
lemma covF_eq (g : ℝ → ℝ) (f h : HTest) : covF g f.1 h.1 = covD g (upH f) (upH h) := by
  unfold covF covD
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold dens
  dsimp only
  rw [upH_val, upH_val]
  by_cases hf : f.1 z.1 = 0
  · rw [hf]; ring
  by_cases hh : h.1 z.2 = 0
  · rw [hh]; ring
  have a : 0 < z.1 3 := f.2 (subset_tsupport _ hf)
  have b : 0 < z.2 3 := h.2 (subset_tsupport _ hh)
  field_simp

theorem field_F {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) : SF 3 fun f h => covF g f.1 h.1 := by
  simp only [covF_eq]; exact field_up (field_green hα hg)

/-- In units of the flat field. -/
theorem field_H {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) : SF 0 fun f h => covH g f.1 h.1 := by
  have := field_mul (field_green hα hg) (inv_pos.2 greens.2.2.1)
  exact this

lemma field_one : SF 0 fun f h => covH green1 f.1 h.1 := field_H (α := 0) (by norm_num) (by rw [zero_add]; exact greens.1.1)
lemma field_two : SF 0 fun f h => covH green2 f.1 h.1 := field_H (α := 1) (by norm_num) (by rw [one_add_one_eq_two]; exact greens.2.1.1)

lemma field_half : SF 0 fun f h => covH greenHalf f.1 h.1 := by
  have := field_mul (field_add field_one field_two) (one_half_pos (α := ℝ))
  have e : ∀ f h : HTest, covH greenHalf f.1 h.1 = (covH green1 f.1 h.1 + covH green2 f.1 h.1) * (1 / 2) := fun f h => by
    rw [(fc_image (inside f) (inside h)).2.2.2]; ring
  simpa only [e] using this

/-- **The free field in real Poincaré time, for all `Δ > 1/2`.** -/
theorem ads_free_time : AdsFreeTime := by
  have one : ∀ Δ : ℝ, 1 / 2 < Δ → (∃ g, IsGreen Δ g) ∧ ∀ g, IsGreen Δ g → ScaleField 0 (covD g) ∧ ScaleField 3 fun f h => covF g f.1 h.1 := fun Δ hΔ => by
    obtain ⟨α, rfl⟩ : ∃ α, Δ = α + 1 := ⟨Δ - 1, by ring⟩
    have hα : -(1 / 2) < α := by linarith
    exact ⟨⟨greenA α, (greenA_only hα).1⟩, fun g hg => ⟨(field_green hα hg).field, (field_F hα hg).field⟩⟩
  exact ⟨one, field_one.field, field_two.field, field_half.field⟩

theorem ads_weak_time : AdsWeakTime := fun α hα => ⟨greenA α, weak_free_all hα, (field_green hα (greenA_only hα).1).field⟩

theorem ads_small_time : AdsSmallTime := by
  obtain ⟨K, K0, H⟩ := ads_cov
  refine ⟨K, K0, fun α h1 h2 h3 => ?_⟩
  obtain ⟨g, hg, G⟩ := H α h1 h2 h3
  refine ⟨g, hg, (field_F (by linarith) hg).field, fun c₀ l b J t L H V μ σ s a b => ?_⟩
  obtain ⟨two, law⟩ := G c₀ l _ J t L H V μ σ s a b
  exact ⟨fun f h => two f.1 h.1 (inside f) (inside h), fun k f c => law k (fun i => (f i).1) (fun i => inside (f i)) c⟩

end RealTime.AdsT
