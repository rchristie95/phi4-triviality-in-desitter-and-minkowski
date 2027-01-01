import RealTime.AdsTTent
import DSTriviality.CritScale

/-!
# The criterion for particles

`Spread`: the two-point function of the model on `ℤ⁴` is not concentrated at distances much smaller than the scale `L`.  `thin_of`: then the variances of thin slices go to zero, so with `particle_all` every positive test
function at positive times gives a particle.  `spread_crit`: the criterion holds at the critical coupling for scales outside a set of density zero, and for couplings in a window below it.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

section fl
variable {ρ ρ' : ℕ → Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
  (hK : Le K) {C : HTest → HTest → ℝ} (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g)))
include F hK two

theorem thin_of (sp : Spread L μ) : Thin C := fun f f0 ε ε0 => by
  obtain ⟨R₁, hR₁⟩ := Dom.supp_cube (ww_supp (inside f))
  set R := max R₁ 1
  have R1 : 1 ≤ R := le_max_right _ _
  have Rp : (1 : ℝ) ≤ R := by exact_mod_cast R1
  have r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨M, M0, hM⟩ := bdd_abs (WW (inside f))
  have c0 : 0 ≤ c := zero_le_one.trans F.c1
  set A := 1296 * M ^ 2 * R ^ 4 * (16 * c + 1) with hA
  have A0 : 0 ≤ A := by positivity
  obtain ⟨m, m0, hm⟩ := sp (ε / (A + 1)) (by positivity)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  set θ : ℝ := 1 / (6000 * R ^ 3 * m ^ 4) with hθ
  have θ0 : 0 < θ := by positivity
  refine ⟨2 / θ, by positivity, fun M' n₀ => ?_⟩
  have l : Tendsto (fun n => ∑ i ∈ range M', ∫ φ, TA (Sig (μ n) (L n)) (L n) (pc (2 / θ) n₀ f i).1 φ * TA (Sig (μ n) (L n)) (L n) (pc (2 / θ) n₀ f i).1 φ ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (∑ i ∈ range M', C (pc (2 / θ) n₀ f i) (pc (2 / θ) n₀ f i))) := tendsto_finsetSum _ fun i _ => two _ _
  refine le_of_tendsto l ?_
  have wv : ∀ i y, WW (inside (pc (2 / θ) n₀ f i)) y = bmp i (y 0 * (2 / θ) + n₀) * ww f.1 y := fun i y => by rw [WW_val]; simp only [ww, pc_val]; ring
  have p0 : ∀ i y, 0 ≤ (pc (2 / θ) n₀ f i).1 y := fun i y => mul_nonneg (bmp_nn i _) (f0 y)
  have big : ∀ᶠ n in atTop, 1 ≤ θ * L n := ((tendsto_natCast_atTop_atTop.comp F.s.scale).const_mul_atTop θ0).eventually_ge_atTop _
  filter_upwards [hm, big, F.s.scale.eventually_ge_atTop (8 * m)] with n hn b1 b2
  have s0 : 0 < sg (GJ (ρ' n) (J n).toNNReal) (L n) := by rw [← F.size]; exact F.pos n (by omega)
  rw [F.size, F.size] at hn
  refine (sum_le_sum fun i _ => cov_up (F.s.good n) (F.g2 n) hK (F.s.J0 n) (F.s.mass n) (F.s.flat n) (F.s.ads n) (by omega) (p0 i) (p0 i)).trans ?_
  refine (slices_le (F.low n) c0 m0 R1 θ0 (by rw [hθ, one_div_mul_cancel (by positivity)]) b2 b1 s0 (range M') (fun i => WW (inside (pc (2 / θ) n₀ f i))) (M := M) (fun i y hy => ?_) fun y y' => ?_).trans ?_
  · exact r1 y (right_ne_zero_of_mul (by rw [← wv]; exact hy))
  · simp only [wv]
    have e : ∑ i ∈ range M', bmp i (y 0 * (2 / θ) + n₀) * ww f.1 y * (bmp i (y' 0 * (2 / θ) + n₀) * ww f.1 y') = (∑ i ∈ range M', bmp i (y 0 * (2 / θ) + n₀) * bmp i (y' 0 * (2 / θ) + n₀)) * (ww f.1 y * ww f.1 y') := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    have q0 := mul_nonneg (ww_nn f0 y) (ww_nn f0 y')
    have q1 : ww f.1 y * ww f.1 y' ≤ M ^ 2 := by rw [pow_two]; exact mul_le_mul ((le_abs_self _).trans (hM y)) ((le_abs_self _).trans (hM y')) (ww_nn f0 _) M0
    refine (mul_le_mul_of_nonneg_right (bmp_prod M' _ _) q0).trans ?_
    have eq : |y 0 * (2 / θ) + n₀ - (y' 0 * (2 / θ) + n₀)| ≤ 2 ↔ |y 0 - y' 0| ≤ θ := by
      rw [add_sub_add_right_eq_sub, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / θ), ← mul_div_assoc, div_le_iff₀ θ0, mul_comm 2 θ]
      exact mul_le_mul_iff_left₀ two_pos
    by_cases k : |y 0 - y' 0| ≤ θ
    · rw [ite_eq_left (eq.2 k), ite_eq_left k, one_mul]; exact q1
    · rw [ite_eq_right fun h => k (eq.1 h), ite_eq_right k, zero_mul]
  · rw [← hA]
    have h1 : (m : ℝ) ^ 4 * sg (GJ (ρ' n) (J n).toNNReal) (L n / m) / sg (GJ (ρ' n) (J n).toNNReal) (L n) ≤ ε / (A + 1) := (div_le_iff₀ s0).2 hn
    refine (mul_le_mul_of_nonneg_left h1 A0).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

end fl

/-! ### The critical coupling -/

/-- The massless free field on `ℝ⁴` has dimension one. -/
lemma free_scale (χ χ' : Test) {m : ℝ} (m0 : 0 < m) (e : ∀ y, χ' y = χ (m • y)) : freeCov χ' χ' = freeCov χ χ / m ^ 6 := by
  unfold freeCov
  rw [div_right_comm]; congr 1
  have i : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), χ' z.1 * χ' z.2 * invSq z = m ^ 2 * (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => χ z.1 * χ z.2 * invSq z) (m • z) := fun z => by
    have : invSq z = m ^ 2 * invSq (m • z) := by
      unfold invSq
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← mul_sum]
      by_cases k : ∑ i, (z.1 i - z.2 i) ^ 2 = 0
      · rw [k]; simp
      · field_simp
    dsimp only
    rw [this, e, e]; simp only [Prod.smul_fst, Prod.smul_snd]; ring
  simp only [i]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => χ z.1 * χ z.2 * invSq z) m]
  have d : Module.finrank ℝ ((Fin 4 → ℝ) × (Fin 4 → ℝ)) = 8 := by simp
  rw [d, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- A test function that is one on the cube `|y_i| ≤ 1`. -/
lemma exists_one : ∃ χ : Test, (∀ y, 0 ≤ χ y) ∧ ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) → χ y = 1 := by
  refine ⟨⟨⟨fun y => max 0 (min 1 (2 - ‖y‖)), by fun_prop⟩, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 4 → ℝ) 2) fun y hy => mem_closedBall_zero_iff.2 ?_⟩, fun y => le_max_left (0 : ℝ) _, fun y hy => ?_⟩
  · by_contra k
    exact hy (max_eq_left ((min_le_right _ _).trans (by linarith [not_le.1 k])))
  · have : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hy
    change max (0 : ℝ) (min 1 (2 - ‖y‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The size of a smaller block. -/
lemma sg_small {S : Z4 → ℝ} (S0 : ∀ v, 0 ≤ S v) {L m : ℕ} (hL : 0 < L) (m0 : 0 < m) (s0 : 0 < sg S L) {χ : Test} (χ0 : ∀ y, 0 ≤ χ y) (χ1 : ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1 / m) → χ y = 1) : sg S (L / m) ≤ cov S L χ χ * sg S L := by
  obtain ⟨R, hR⟩ := Dom.supp_cube χ.hasCompactSupport
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  set V := zb ((R + 1) * L) with hV
  have o : ∀ x ∉ V, χ (Flat.pt L x) = 0 := pt_out (F := χ) (fun y hy i => (hR y hy i).trans (by push_cast; linarith)) hL
  have sub : zb (L / m) ⊆ V := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have one : ∀ x ∈ zb (L / m), χ (Flat.pt L x) = 1 := fun x hx => χ1 _ fun i => by
    have a := nrm_le.1 (mem_zb.1 hx) i
    have b : ((x i).natAbs : ℝ) ≤ L / m := (Nat.cast_le.2 a).trans Nat.cast_div_le
    unfold Flat.pt
    rw [abs_div, Nat.abs_cast, div_le_iff₀ l0, one_div_mul_eq_div]
    rwa [Nat.cast_natAbs, Int.cast_abs] at b
  rw [cov_sum o o, div_mul_cancel₀ _ s0.ne']
  unfold sg
  have nn : ∀ x y, 0 ≤ χ (Flat.pt L x) * χ (Flat.pt L y) * S (x - y) := fun x y => mul_nonneg (mul_nonneg (χ0 _) (χ0 _)) (S0 _)
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sum_nonneg fun y _ => nn x y)
  refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset_of_nonneg sub fun y _ _ => nn x y)
  rw [one x hx, one y hy, one_mul, one_mul]

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') (hL : GS.LiebLaw ρ') (bd : BddAbove (Sub ρ'))
include g g2 hL bd

/-- **The window below the critical coupling**: for every scale `L` the second moment `Σ_L` is continuous in the coupling from the left. -/
lemma window {J₀ : ℝ} (e : J₀.toNNReal = Jc ρ') (J0 : 0 < J₀) (L : ℕ) : 0 < sg (GJ ρ' (Jc ρ')) L ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ J, J₀ - ε ≤ J → J ≤ J₀ → sg (GJ ρ' (Jc ρ')) L ≤ 2 * sg (GJ ρ' J.toNNReal) L := by
  have hρ := g.nice.law
  have p : 0 < sg (GJ ρ' (Jc ρ')) L := by
    have z : (0 : Z4) ∈ zb L := mem_zb.2 (by rw [nrm_zero]; omega)
    exact sum_pos (fun x _ => sum_pos (fun y _ => GJ_pos hρ hL g2.fin bd _) ⟨0, z⟩) ⟨0, z⟩
  have t : Tendsto (fun J => sg (GJ ρ' J) L) (𝓝[<] (Jc ρ')) (𝓝 (sg (GJ ρ' (Jc ρ')) L)) := tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => SS_left hρ hL g2.fin bd (x - y)
  have jp : 0 < Jc ρ' := by rw [← e]; exact Real.toNNReal_pos.2 J0
  obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' jp).1 (t.eventually_const_lt (half_lt_self p))
  have je : ((Jc ρ' : ℝ≥0) : ℝ) = J₀ := by rw [← e, Real.coe_toNNReal _ J0.le]
  have lj : (l : ℝ) < J₀ := by rw [← je]; exact_mod_cast hl
  refine ⟨p, (J₀ - l) / 2, by linarith, fun J h1 h2 => ?_⟩
  have l0 : (0 : ℝ) ≤ l := l.2
  rcases h2.eq_or_lt with h | h
  · rw [h, e]; linarith
  · have m : J.toNNReal ∈ Set.Ioo l (Jc ρ') := by
      refine ⟨NNReal.coe_lt_coe.1 ?_, NNReal.coe_lt_coe.1 ?_⟩
      · rw [Real.coe_toNNReal _ (by linarith)]; linarith
      · rw [Real.coe_toNNReal _ (by linarith), je]; exact h
    have := hs m
    change sg (GJ ρ' (Jc ρ')) L / 2 < sg (GJ ρ' J.toNNReal) L at this
    linarith

theorem spread_crit (D : CovLim ρ ρ') (crit : ∀ J, Critical ρ J → J.toNNReal = Jc ρ') : ∃ E : Set ℕ, DensityZero E ∧ ∀ J₀, Critical ρ J₀ → ∃ ε : ℕ → ℝ, (∀ L, 0 < ε L) ∧
    ∀ {K : ℝ → ℝ → Site → Site → ℝ} {J M2 L μ σ}, Seq ρ K J M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → (∀ n, J₀ - ε (L n) ≤ J n) → Spread L μ := by
  obtain ⟨E, d, H⟩ := D
  have hρ := g.nice.law
  refine ⟨E, d, fun J₀ hJ => ?_⟩
  have e := crit J₀ hJ
  choose p ε ε0 hε using fun L => window g g2 hL bd e hJ.1.1 L
  refine ⟨ε, ε0, fun {K J M2 L μ σ} s hE near η η0 => ?_⟩
  have le : ∀ n, J n ≤ J₀ := fun n => not_lt.1 fun k => hJ.2 _ k (s.crit n)
  obtain ⟨χ, χ0, χ1⟩ := exists_one
  set A := freeCov χ χ with hA
  have A0 : 0 ≤ A := (free_pos χ0 χ0 ⟨0, by rw [χ1 0 (by simp)]; exact one_ne_zero⟩ ⟨0, by rw [χ1 0 (by simp)]; exact one_ne_zero⟩).le
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (A + 1) / η)
  have mp : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have m0 : 0 < m := by exact_mod_cast mp
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  let χm : Test := χ.comp (Homeomorph.smulOfNeZero (m : ℝ) mp.ne')
  have cm : ∀ y, χm y = χ ((m : ℝ) • y) := fun _ => rfl
  have lim := H J₀ hJ L s.scale hE χm χm
  rw [free_scale χ χm mp cm, e] at lim
  have big : A / m ^ 6 < (A + 1) / m ^ 6 := div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨m, m0, ?_⟩
  filter_upwards [lim.eventually_lt_const big, s.scale.eventually_gt_atTop 0] with n hn l0
  rw [sig_sg g g2 (s.crit n).1.le (s.flat n), sig_sg g g2 (s.crit n).1.le (s.flat n)]
  have jl : (J n).toNNReal ≤ Jc ρ' := by rw [← e]; exact Real.toNNReal_le_toNNReal (le n)
  have a1 : sg (GJ ρ' (J n).toNNReal) (L n / m) ≤ sg (GJ ρ' (Jc ρ')) (L n / m) := sum_le_sum fun x _ => sum_le_sum fun y _ => ENNReal.toReal_mono (g2.fin _ _) (SS_le hρ jl _)
  have a2 := sg_small (S := GJ ρ' (Jc ρ')) (fun v => ENNReal.toReal_nonneg) l0 m0 (p (L n)) (χ := χm) (fun y => χ0 _) fun y hy => by
    rw [cm]
    refine χ1 _ fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left (hy i) mp.le
    rwa [mul_one_div_cancel mp.ne'] at this
  have a3 := hε (L n) (J n) (near n) (le n)
  have s1 : 0 ≤ sg (GJ ρ' (J n).toNNReal) (L n) := by linarith [p (L n)]
  have a4 : (m : ℝ) ^ 4 * ((A + 1) / m ^ 6) * 2 ≤ η := by
    have : (m : ℝ) ^ 4 * ((A + 1) / m ^ 6) * 2 = 2 * (A + 1) / m ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ η0] at hm
    nlinarith
  calc (m : ℝ) ^ 4 * sg (GJ ρ' (J n).toNNReal) (L n / m) ≤ m ^ 4 * ((A + 1) / m ^ 6 * (2 * sg (GJ ρ' (J n).toNNReal) (L n))) := by
        refine mul_le_mul_of_nonneg_left (a1.trans (a2.trans ?_)) (by positivity)
        exact mul_le_mul hn.le a3 (p _).le (by positivity)
    _ = m ^ 4 * ((A + 1) / m ^ 6) * 2 * sg (GJ ρ' (J n).toNNReal) (L n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a4 s1

end main

end RealTime.AdsT
