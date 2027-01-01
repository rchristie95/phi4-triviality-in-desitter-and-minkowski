import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Stieltjes functions, characterised by positivity

`PosSti F`: if a finite combination `∑ c_z / (z + u)` is nonnegative for all `u ≥ 0`, then `∑ c_z F(z) ≥ 0`.  This property passes to pointwise limits.
It is equivalent to a representation `F(z) = ∫ 1/(1 - v + v z) dν(v)` with a finite measure on `[0, 1]`; `sti_rep` is the direction that is used.
-/

open MeasureTheory Filter Topology

namespace RealTime.Gap

/-- Positivity of the functional `1/(z + u) ↦ F(z)`. -/
def PosSti (F : ℝ → ℝ) : Prop := ∀ (s : Finset ℝ) (c : ℝ → ℝ), (∀ z ∈ s, 0 < z) → (∀ u : ℝ, 0 ≤ u → 0 ≤ ∑ z ∈ s, c z / (z + u)) → 0 ≤ ∑ z ∈ s, c z * F z

/-- The property passes to pointwise limits. -/
lemma PosSti.lim {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ} {G : ℝ → ℝ} (h : ∀ᶠ n in l, PosSti (F n)) (t : ∀ z, 0 < z → Tendsto (fun n => F n z) l (𝓝 (G z))) : PosSti G := fun s c hs hu => by
  refine ge_of_tendsto (tendsto_finsetSum s fun z hz => (t z (hs z hz)).const_mul (c z)) ?_
  filter_upwards [h] with n hn using hn s c hs hu

abbrev X01 := Set.Icc (0 : ℝ) 1

lemma den_pos01 (v : X01) {z : ℝ} (hz : 0 < z) : 0 < 1 - (v : ℝ) + v * z := by
  have h0 := v.2.1
  have h1 := v.2.2
  rcases h1.lt_or_eq with h | h
  · have := mul_nonneg h0 hz.le; linarith
  · rw [h]; linarith

/-- The point `1`. -/
def o1 : Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.2 one_pos⟩

/-- The kernel as a function on `[0, 1]`. -/
noncomputable def kerC (z : Set.Ioi (0 : ℝ)) : CompactlySupportedContinuousMap X01 ℝ :=
  CompactlySupportedContinuousMap.continuousMapEquiv ⟨fun v => 1 / (1 - (v : ℝ) + v * z), by
    refine Continuous.div continuous_const ((continuous_const.sub continuous_subtypeVal).add (continuous_subtypeVal.mul continuous_const)) fun v => (den_pos01 v z.2).ne'⟩

lemma kerC_apply (z : Set.Ioi (0 : ℝ)) (v : X01) : kerC z v = 1 / (1 - (v : ℝ) + v * z) := rfl

noncomputable def kT : (Set.Ioi (0 : ℝ) →₀ ℝ) →ₗ[ℝ] CompactlySupportedContinuousMap X01 ℝ := Finsupp.linearCombination ℝ kerC

noncomputable def kF (F : ℝ → ℝ) : (Set.Ioi (0 : ℝ) →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun z : Set.Ioi (0 : ℝ) => F z

lemma cs_sum (s : Finset (Set.Ioi (0 : ℝ))) (f : Set.Ioi (0 : ℝ) → CompactlySupportedContinuousMap X01 ℝ) (v : X01) : (∑ z ∈ s, f z) v = ∑ z ∈ s, f z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CompactlySupportedContinuousMap.add_apply, ih]

lemma kT_apply (g : Set.Ioi (0 : ℝ) →₀ ℝ) (v : X01) : kT g v = ∑ z ∈ g.support, g z / (1 - (v : ℝ) + v * z) := by
  unfold kT
  rw [Finsupp.linearCombination_apply, Finsupp.sum, cs_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [CompactlySupportedContinuousMap.smul_apply, kerC_apply, smul_eq_mul, mul_one_div]

lemma kF_nonneg {F : ℝ → ℝ} (h : PosSti F) (g : Set.Ioi (0 : ℝ) →₀ ℝ) (hg : ∀ v, 0 ≤ kT g v) : 0 ≤ kF F g := by
  classical
  have k := h (g.support.map (Function.Embedding.subtype _)) (fun z => if hz : 0 < z then g ⟨z, hz⟩ else 0) (fun z hz => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz; exact y.2) fun u hu => by
      have u1 : 0 < 1 + u := by linarith
      have := mul_nonneg (inv_pos.2 u1).le (hg ⟨1 / (1 + u), by positivity, by rw [div_le_one u1]; linarith⟩)
      rw [kT_apply, Finset.mul_sum] at this
      rw [Finset.sum_map]
      refine this.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      have z0 : 0 < (z : ℝ) := z.2
      have e : (1 : ℝ) - 1 / (1 + u) + 1 / (1 + u) * z = (z + u) / (1 + u) := by field_simp; ring
      change (1 + u)⁻¹ * (g z / (1 - 1 / (1 + u) + 1 / (1 + u) * z)) = (if hz : 0 < (z : ℝ) then g ⟨z, hz⟩ else 0) / (z + u)
      rw [dite_eq_left z0, e]
      field_simp
  rw [Finset.sum_map] at k
  refine k.trans_eq ?_
  unfold kF
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have z0 : 0 < (z : ℝ) := z.2
  change (if hz : 0 < (z : ℝ) then g ⟨z, hz⟩ else 0) * F z = _
  rw [dite_eq_left z0, smul_eq_mul]

/-- **The representation.** -/
theorem sti_rep {F : ℝ → ℝ} (h : PosSti F) : ∃ ν : Measure X01, IsFiniteMeasure ν ∧ ∀ z : ℝ, 0 < z → F z = ∫ v, 1 / (1 - (v : ℝ) + v * z) ∂ν := by
  have ker : LinearMap.ker kT ≤ LinearMap.ker (kF F) := fun g hg => by
    have e : kT g = 0 := hg
    have a := kF_nonneg h g fun v => by rw [e]; simp
    have b := kF_nonneg h (-g) fun v => by rw [map_neg, e]; simp
    rw [map_neg] at b
    exact le_antisymm (by linarith) a
  -- the functional on the range
  let φ : LinearMap.range kT →ₗ[ℝ] ℝ := ((LinearMap.ker kT).liftQ (kF F) ker).comp (LinearMap.quotKerEquivRange kT).symm.toLinearMap
  have hφ : ∀ g, φ ⟨kT g, LinearMap.mem_range_self kT g⟩ = kF F g := fun g => by
    have : (LinearMap.quotKerEquivRange kT).symm ⟨kT g, LinearMap.mem_range_self kT g⟩ = (LinearMap.ker kT).mkQ g := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker kT).liftQ (kF F) ker ((LinearMap.quotKerEquivRange kT).symm ⟨kT g, LinearMap.mem_range_self kT g⟩) = _
    rw [this]; rfl
  let s : PointedCone ℝ (CompactlySupportedContinuousMap X01 ℝ) :=
    { carrier := {f | ∀ v, 0 ≤ f v}
      zero_mem' := fun v => by simp
      add_mem' := fun {a b} ha hb v => by simpa using add_nonneg (ha v) (hb v)
      smul_mem' := fun c f hf v => by
        have := mul_nonneg c.2 (hf v)
        exact this }
  have one : ∀ v, kerC o1 v = 1 := fun v => by rw [kerC_apply]; change 1 / (1 - (v : ℝ) + v * 1) = 1; simp
  obtain ⟨Λ, h1, h2⟩ := riesz_extension s ⟨LinearMap.range kT, φ⟩ (by
      rintro ⟨_, g, rfl⟩ hg
      change 0 ≤ φ ⟨kT g, LinearMap.mem_range_self kT g⟩
      rw [hφ]; exact kF_nonneg h g hg) fun y => by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v, |y v| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_univ (X := X01)).exists_bound_of_continuousOn y.continuous.continuousOn
      exact ⟨C, fun v => hC v (Set.mem_univ v)⟩
    refine ⟨⟨kT (Finsupp.single o1 C), LinearMap.mem_range_self _ _⟩, fun v => ?_⟩
    have e : kT (Finsupp.single o1 C) = C • kerC o1 := by unfold kT; rw [Finsupp.linearCombination_single]
    change 0 ≤ (kT (Finsupp.single o1 C) + y) v
    rw [e, CompactlySupportedContinuousMap.add_apply, CompactlySupportedContinuousMap.smul_apply, one, smul_eq_mul, mul_one]
    linarith [(abs_le.1 (hC v)).1]
  let Λ' : CompactlySupportedContinuousMap X01 ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ fun f hf => h2 f fun v => hf v
  refine ⟨RealRMK.rieszMeasure Λ', inferInstance, fun z hz => ?_⟩
  have a := RealRMK.integral_rieszMeasure Λ' (kerC ⟨z, hz⟩)
  have b := h1 ⟨kT (Finsupp.single ⟨z, hz⟩ 1), LinearMap.mem_range_self _ _⟩
  have e : kT (Finsupp.single ⟨z, hz⟩ 1) = kerC ⟨z, hz⟩ := by unfold kT; rw [Finsupp.linearCombination_single, one_smul]
  have c : kF F (Finsupp.single ⟨z, hz⟩ 1) = F z := by unfold kF; rw [Finsupp.linearCombination_single, one_smul]
  have d : Λ' (kerC ⟨z, hz⟩) = Λ (kerC ⟨z, hz⟩) := rfl
  have b' : Λ (kT (Finsupp.single ⟨z, hz⟩ 1)) = φ ⟨kT (Finsupp.single ⟨z, hz⟩ 1), LinearMap.mem_range_self _ _⟩ := b
  rw [hφ, e, c] at b'
  rw [← b', ← d, ← a]
  rfl

end RealTime.Gap
