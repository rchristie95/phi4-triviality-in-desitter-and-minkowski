import RealTime.AdsTLim
import DSTriviality.StatementAdS3

/-!
# Covariances given by a function of the hyperbolic distance

`halfcov_of`: the bound in `HalfCov` follows from positivity.  `covD g f h = ∬ f(x) h(y) g(cosh d(x, y))` with the volume `d⁴x/x₃⁴` is invariant under translations, under the symmetries of the cube that
fix `y₃`, and under dilatations.  `upH`: multiplication of test functions by `y₃³`.
-/

open Filter Topology MeasureTheory
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

theorem halfcov_of {C : HTest → HTest → ℝ} (symm : ∀ f g, C f g = C g f) (add : ∀ f g h, C (f + g) h = C f h + C g h) (smul : ∀ (c : ℝ) f g, C (c • f) g = c * C f g) (nonneg : ∀ f, 0 ≤ C f f)
    (transl : ∀ b f g, C (slide b f) (slide b g) = C f g) (cube : ∀ σ s hσ hs f g, C (csym σ s hσ hs f) (csym σ s hσ hs g) = C f g) (refl_pos : ∀ f, PosT f → 0 ≤ C (trefl f) f)
    (pos : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → 0 ≤ C f g) : HalfCov C := by
  refine ⟨symm, add, smul, nonneg, fun r => ?_, transl, cube, refl_pos, pos⟩
  by_cases r0 : 0 < r
  · obtain ⟨χ, h0, h1⟩ := exists_chi r0
    exact ⟨C χ χ, fun f g hf hg M N hM hN => pos_bound symm add smul pos (fun y => (h0 y).1) h1 hf hg hM hN⟩
  · refine ⟨0, fun f g hf _ M N _ _ => ?_⟩
    have z : f = (0 : ℝ) • f := ext_val fun y => by
      by_contra k
      have f0 : f.1 y ≠ 0 := fun e => k (by rw [smul_val, e, mul_zero])
      have y3 : 0 < y 3 := f.2 (subset_tsupport _ f0)
      have y0 : y = 0 := norm_le_zero_iff.1 ((hf y f0).1.trans (not_lt.1 r0))
      rw [y0] at y3; exact lt_irrefl _ y3
    rw [z, smul]; simp

lemma inside (f : HTest) : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩

/-! ### Multiplication by `y₃³` -/

/-- The function `y₃³ f(y)`. -/
def upH (f : HTest) : HTest := ⟨⟨⟨fun y => y 3 ^ 3 * f.1 y, by have := f.1.continuous; fun_prop⟩, f.1.hasCompactSupport.mul_left⟩, by
  change tsupport (fun y => y 3 ^ 3 * f.1 y) ⊆ _
  exact (tsupport_mul_subset_right (f := fun y : Fin 4 → ℝ => y 3 ^ 3) (g := f.1)).trans f.2⟩

lemma upH_val (f : HTest) (y) : (upH f).1 y = y 3 ^ 3 * f.1 y := rfl

lemma upH_add (f g : HTest) : upH (f + g) = upH f + upH g := ext_val fun y => by simp only [upH_val, add_val]; ring
lemma upH_smul (c : ℝ) (f : HTest) : upH (c • f) = c • upH f := ext_val fun y => by simp only [upH_val, smul_val]; ring
lemma upH_slide (b) (f : HTest) : upH (slide b f) = slide b (upH f) := ext_val fun y => by
  simp only [upH_val, slide_val]; rw [show (y - hvec b) 3 = y 3 by rw [Pi.sub_apply, hvec_three, sub_zero]]

lemma cub_three {σ : Equiv.Perm (Fin 4)} {s : Fin 4 → ℤˣ} (hσ : σ 3 = 3) (hs : s 3 = 1) (y : Fin 4 → ℝ) : cubeSym σ s y 3 = y 3 := by
  change ((s 3 : ℤ) : ℝ) * y (σ 3) = _
  rw [hσ, hs]; simp

lemma upH_csym (σ s hσ hs) (f : HTest) : upH (csym σ s hσ hs f) = csym σ s hσ hs (upH f) := ext_val fun y => by
  change y 3 ^ 3 * f.1 (cubeSym σ s y) = cubeSym σ s y 3 ^ 3 * f.1 (cubeSym σ s y)
  rw [cub_three hσ hs]

lemma upH_dil (t : ℝ) (f : HTest) : upH (dil 3 t f) = dil 0 t (upH f) := ext_val fun y => by
  rw [upH_val, dil_val, dil_val, upH_val]
  have : (Real.exp (-t) • y) 3 = Real.exp (-t) * y 3 := rfl
  rw [this, mul_pow, ← Real.exp_natCast_mul]
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, mul_neg]; ring

lemma upH_pos {f : HTest} (h : PosT f) : PosT (upH f) := fun y hy => h y (right_ne_zero_of_mul hy)

lemma upH_nn {f : HTest} (h : ∀ y, 0 ≤ f.1 y) (y) : 0 ≤ (upH f).1 y := by
  rw [upH_val]
  by_cases k : f.1 y = 0
  · rw [k, mul_zero]
  · exact mul_nonneg (pow_nonneg (f.2 (subset_tsupport _ k) : 0 < y 3).le 3) (h y)

theorem half_up {C : HTest → HTest → ℝ} (h : HalfCov C) : HalfCov fun f g => C (upH f) (upH g) :=
  halfcov_of (fun f g => h.symm _ _) (fun f g k => by rw [upH_add, h.add]) (fun c f g => by rw [upH_smul, h.smul]) (fun f => h.nonneg _) (fun b f g => by rw [upH_slide, upH_slide, h.transl])
    (fun σ s hσ hs f g => by rw [upH_csym, upH_csym, h.cube]) (fun f hf => by
      have : upH (trefl f) = trefl (upH f) := upH_csym _ _ _ _ f
      rw [this]; exact h.refl_pos _ (upH_pos hf)) fun f g hf hg => h.pos _ _ (upH_nn hf) (upH_nn hg)

theorem dil_up {C : HTest → HTest → ℝ} (h : DilInv 0 C) : DilInv 3 fun f g => C (upH f) (upH g) := fun t f g => by
  dsimp only; rw [upH_dil, upH_dil, h t]

theorem half_scale {C : HTest → HTest → ℝ} (h : HalfCov C) {c : ℝ} (c0 : 0 ≤ c) : HalfCov fun f g => C f g * c :=
  halfcov_of (fun f g => by rw [h.symm]) (fun f g k => by rw [h.add, add_mul]) (fun r f g => by rw [h.smul, mul_assoc]) (fun f => mul_nonneg (h.nonneg _) c0) (fun b f g => by rw [h.transl])
    (fun σ s hσ hs f g => by rw [h.cube]) (fun f hf => mul_nonneg (h.refl_pos f hf) c0) fun f g hf hg => mul_nonneg (h.pos _ _ hf hg) c0

/-! ### Functions of the hyperbolic distance -/

/-- `∬ f(x) h(y) g(cosh d(x, y))` with the volume `d⁴x/x₃⁴`. -/
noncomputable def covD (g : ℝ → ℝ) (f h : HTest) : ℝ := ∫ z, dens g f.1 h.1 z

variable (g : ℝ → ℝ)

instance : Measure.IsAddHaarMeasure (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) := Measure.prod.instIsAddHaarMeasure _ _

lemma covD_transl (b) (f h : HTest) : covD g (slide b f) (slide b h) = covD g f h := by
  unfold covD
  rw [← integral_sub_right_eq_self (μ := volume) (dens g f.1 h.1) (hvec b, hvec b)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold dens coshD
  simp only [slide_val, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, hvec_three, sub_zero, sub_sub_sub_cancel_right]

lemma cub_mp (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) : MeasurePreserving (cubeSym σ s) volume volume := by
  have a := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm
  have b : MeasurePreserving (fun (y : Fin 4 → ℝ) i => ((s i : ℤ) : ℝ) * y i) volume volume :=
    volume_preserving_pi fun i => by
      rcases Int.units_eq_one_or (s i) with h | h <;> rw [h]
      · have : (HMul.hMul (((1 : ℤˣ) : ℤ) : ℝ) : ℝ → ℝ) = id := by ext x; simp
        rw [this]; exact MeasurePreserving.id _
      · have : (HMul.hMul (((-1 : ℤˣ) : ℤ) : ℝ) : ℝ → ℝ) = Neg.neg := by ext x; simp
        rw [this]; exact Measure.measurePreserving_neg _
  have c := b.comp a
  have e : (cubeSym σ s : (Fin 4 → ℝ) → Fin 4 → ℝ) = (fun (y : Fin 4 → ℝ) i => ((s i : ℤ) : ℝ) * y i) ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm := by
    funext y i
    change ((s i : ℤ) : ℝ) * y (σ i) = ((s i : ℤ) : ℝ) * (Equiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm y) i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) σ.symm y (σ i)
    rw [Equiv.symm_apply_apply] at this
    rw [this]
  rw [e]; exact c

lemma covD_cube (σ s hσ hs) (f h : HTest) : covD g (csym σ s hσ hs f) (csym σ s hσ hs h) = covD g f h := by
  unfold covD
  have m := (cub_mp σ s).prod (cub_mp σ s)
  have em : MeasurableEmbedding (Prod.map (cubeSym σ s) (cubeSym σ s)) := ((cubeSym σ s).prodCongr (cubeSym σ s)).measurableEmbedding
  rw [← Measure.volume_eq_prod] at m
  refine Eq.trans ?_ (m.integral_comp em (dens g f.1 h.1))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have q : ∑ i, (cubeSym σ s z.1 i - cubeSym σ s z.2 i) ^ 2 = ∑ i, (z.1 i - z.2 i) ^ 2 := by
    rw [← Equiv.sum_comp σ fun i => (z.1 i - z.2 i) ^ 2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((s i : ℤ) : ℝ) * z.1 (σ i) - ((s i : ℤ) : ℝ) * z.2 (σ i)) ^ 2 = _
    rcases Int.units_eq_one_or (s i) with h | h <;> rw [h] <;> simp
    ring
  unfold dens coshD
  simp only [Prod.map_fst, Prod.map_snd, q, cub_three hσ hs]
  rfl

lemma covD_dil : DilInv 0 (covD g) := fun t f h => by
  unfold covD
  have e : ∀ z, dens g (dil 0 t f).1 (dil 0 t h).1 z = Real.exp (-t) ^ 8 * dens g f.1 h.1 (Real.exp (-t) • z) := fun z => by
    have ep := (Real.exp_pos (-t)).ne'
    have c : coshD (Real.exp (-t) • z).1 (Real.exp (-t) • z).2 = coshD z.1 z.2 := by
      unfold coshD
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← Finset.mul_sum]
      congr 1
      rw [show 2 * (Real.exp (-t) * z.1 3) * (Real.exp (-t) * z.2 3) = Real.exp (-t) ^ 2 * (2 * z.1 3 * z.2 3) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 ep)]
    unfold dens
    rw [c, dil_val, dil_val]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow, mul_inv, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    field_simp
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul]
  have d : Module.finrank ℝ ((Fin 4 → ℝ) × (Fin 4 → ℝ)) = 8 := by simp
  have ep := pow_pos (Real.exp_pos (-t)) 8
  rw [d, smul_eq_mul, abs_of_pos (inv_pos.2 ep), mul_inv_cancel_left₀ ep.ne']

end RealTime.AdsT
