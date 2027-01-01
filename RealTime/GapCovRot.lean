import RealTime.GapNu

/-!
# The covariance at large scales is invariant under all rotations

`cov_rot_sub`: for any two-point functions `S n` (reflection positive in both directions, summable, symmetric) and scales `L n → ∞` the normalised covariance of smeared fields
is invariant under rotations up to an error that tends to zero.  `crit_cov_rot`: the same for the lattice models at all couplings `0 < J n ≤ J_c`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law gInf gV)
open DSTriviality.GS (LiebLaw)

section rotation
variable (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1)

lemma rot_mp : MeasurePreserving (rot O h) (volume : Measure (Fin 4 → ℝ)) volume := by
  have dt : |O.det| = 1 := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg O.det) two_ne_zero).1 (by rw [sq_abs, sq]; exact this)
  refine ⟨(rot O h).continuous.measurable, ?_⟩
  have d0 : O.det ≠ 0 := fun k => by rw [k, abs_zero] at dt; exact zero_ne_one dt
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi d0
  rw [abs_inv, dt, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

include h in
lemma mul_sq (v : Fin 4 → ℝ) : ∑ i, O.mulVec v i ^ 2 = ∑ i, v i ^ 2 := by
  have b : ∀ v : Fin 4 → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => sum_congr rfl fun i _ => sq _
  rw [b, b, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]

/-- The matrix as an isometry. -/
noncomputable def isoO : E4R ≃ₗᵢ[ℝ] E4R :=
  LinearIsometry.toLinearIsometryEquiv ⟨Matrix.toEuclideanLin O, fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_sq O h (WithLp.ofLp v)⟩ rfl

lemma ra_iso (y : Fin 4 → ℝ) : ra (isoO O h) y = rot O h y := rfl

lemma cwf_rot (f g : Test) (v : Fin 4 → ℝ) : cwf (f.comp (rot O h)) (g.comp (rot O h)) v = cwf f g (rot O h v) := by
  refine Eq.trans ?_ ((rot_mp O h).integral_comp (rot O h).measurableEmbedding fun y => f (rot O h v + y) * g y)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change f (O.mulVec (v + y)) * g (O.mulVec y) = f (O.mulVec v + O.mulVec y) * g (O.mulVec y)
  rw [Matrix.mulVec_add]

end rotation

lemma cov_nu (S : Z4 → ℝ) (L : ℕ) (f g : Test) : Flat.cov S L f g = Flat.nu S L f g / Flat.sg S L := rfl

/-- **Rotations**, along sequences with a limit `K`. -/
theorem cov_rot_lim {S : ℕ → Z4 → ℝ} {L : ℕ → ℕ} {K : (Fin 4 → ℝ) → ℝ} (H : LimK S (fun n => (L n : ℝ)⁻¹) K) (f g : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) :
    Tendsto (fun n => Flat.cov (S n) (L n) (f.comp (rot O h)) (g.comp (rot O h)) - Flat.cov (S n) (L n) f g) atTop (𝓝 0) := by
  have L1 : ∀ n, 1 ≤ L n := fun n => by have := inv_pos.1 (H.apos n); exact_mod_cast this
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have Lt : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [ev_small H.lim0 m 1 one_pos] with n hn
    rw [inv_mul_eq_div, div_le_one (L0 n)] at hn
    exact_mod_cast hn
  have E : ∀ f g : Test, Tendsto (fun n => Flat.nu (S n) (L n) f g / ((L n : ℝ) ^ 4 * Fh (S n) (ax1 (L n : ℝ)⁻¹)) - mw (S n) (L n : ℝ)⁻¹ (cw f g)) atTop (𝓝 0) := fun f g => by
    refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
    obtain ⟨M, hM⟩ := nu_cw f g (half_pos ε0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Lt.eventually_ge_atTop M)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (hM _ (hN n hn.le) _ (H.fld n) (H.pos n)).trans_lt (half_lt_self ε0)
  have T := test_rot H (cw f g) (isoO O h)
  have e : (fun y => cw f g (ra (isoO O h) y)) = cw (f.comp (rot O h)) (g.comp (rot O h)) := by
    ext y; exact (cwf_rot O h f g y).symm
  rw [e] at T
  have D := ((E (f.comp (rot O h)) (g.comp (rot O h))).add T).sub (E f g)
  simp only [add_zero, sub_zero] at D
  have D := D.abs.mul_const (1 / cLo)
  rw [abs_zero, zero_mul] at D
  refine squeeze_zero_norm (fun n => ?_) D
  have N := Fh_inv_pos (H.fld n) (H.pos n) (L1 n)
  have c0 := cLo_pos
  have P : 0 < (L n : ℝ) ^ 4 * Fh (S n) (ax1 (L n : ℝ)⁻¹) := mul_pos (pow_pos (L0 n) 4) N
  have G := sg_ge (H.fld n) (L1 n)
  have G0 : 0 < Flat.sg (S n) (L n) := (mul_pos c0 P).trans_le G
  rw [cov_nu, cov_nu, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos G0]
  have gen : ∀ x y p a b : ℝ, x / p - a + (a - b) - (y / p - b) = (x - y) / p := fun x y p a b => by rw [sub_div]; ring
  rw [gen, abs_div, abs_of_pos P, div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos P c0) (by rw [mul_comm]; exact G)

/-- **Rotations**, for every sequence. -/
theorem cov_rot_sub {S : ℕ → Z4 → ℝ} (F : ∀ n, Fld (S n)) (s0 : ∀ n, 0 < S n 0) {L : ℕ → ℕ} (Lt : Tendsto L atTop atTop) (f g : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) :
    Tendsto (fun n => Flat.cov (S n) (L n) (f.comp (rot O h)) (g.comp (rot O h)) - Flat.cov (S n) (L n) f g) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((Lt.comp hns).eventually_ge_atTop 1)
  have L1 : ∀ n, 1 ≤ L (ns (n + M)) := fun n => hM _ (by omega)
  have Lt' : Tendsto (fun n => L (ns (n + M))) atTop atTop := (Lt.comp hns).comp (tendsto_add_atTop_nat M)
  obtain ⟨φ, mono, K, HK⟩ := Kn_sub (S := fun n => S (ns (n + M))) (a := fun n => (L (ns (n + M)) : ℝ)⁻¹) (fun n => F _) (fun n => s0 _) (fun n => inv_pos.2 (by exact_mod_cast L1 n))
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Lt'))
  exact ⟨fun n => φ n + M, cov_rot_lim (S := fun n => S (ns (φ n + M))) (L := fun n => L (ns (φ n + M))) HK f g O h⟩

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

/-- The covariance is continuous from the left at the critical coupling. -/
lemma cov_left {L : ℕ} (L1 : 1 ≤ L) (f g : Test) : Tendsto (fun J => Flat.cov (GJ ρ J) L f g) (𝓝[<] (Jc ρ)) (𝓝 (Flat.cov (GJ ρ (Jc ρ)) L f g)) := by
  classical
  obtain ⟨V, hV⟩ := supp L1 f
  obtain ⟨W, hW⟩ := supp L1 g
  have a : ∀ x ∉ V ∪ W, f (Flat.pt L x) = 0 := fun x hx => hV x fun k => hx (mem_union_left _ k)
  have b : ∀ x ∉ V ∪ W, g (Flat.pt L x) = 0 := fun x hx => hW x fun k => hx (mem_union_right _ k)
  simp only [cov_sum a b]
  refine Tendsto.div (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (SS_left hρ hL fin bd _).const_mul _) (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => SS_left hρ hL fin bd _) ?_
  have p := GJ_pos hρ hL fin bd
  exact (sum_pos (fun x _ => sum_pos (fun y _ => p _) ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩) ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩).ne'

/-- **Lattice models at all couplings up to the critical one**: the covariance at scale `L n → ∞` is invariant under rotations up to an error that tends to zero. -/
theorem crit_cov_rot (gp : ∀ J, 0 < J → 0 < SS ρ J 0) {J : ℕ → ℝ≥0} (J0 : ∀ n, 0 < J n) (J1 : ∀ n, J n ≤ Jc ρ) {L : ℕ → ℕ} (Lt : Tendsto L atTop atTop) (f g : Test) (O : Matrix (Fin 4) (Fin 4) ℝ) (h : O.transpose * O = 1) :
    Tendsto (fun n => Flat.cov (GJ ρ (J n)) (L n) (f.comp (rot O h)) (g.comp (rot O h)) - Flat.cov (GJ ρ (J n)) (L n) f g) atTop (𝓝 0) := by
  have nbt : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩
  set f' := f.comp (rot O h)
  set g' := g.comp (rot O h)
  have ex : ∀ n, ∃ J' : ℝ≥0, Fld (GJ ρ J') ∧ 0 < GJ ρ J' 0 ∧ (1 ≤ L n → |Flat.cov (GJ ρ (J n)) (L n) f g - Flat.cov (GJ ρ J') (L n) f g| ≤ 1 / ((n : ℝ) + 1) ∧
      |Flat.cov (GJ ρ (J n)) (L n) f' g' - Flat.cov (GJ ρ J') (L n) f' g'| ≤ 1 / ((n : ℝ) + 1)) := fun n => by
    have np : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases (J1 n).lt_or_eq with lt | eq
    · exact ⟨J n, fld_J hρ hL fin bd lt, ENNReal.toReal_pos (gp _ (J0 n)).ne' (fin _ _), fun _ => by simp only [sub_self, abs_zero]; exact ⟨np.le, np.le⟩⟩
    · rw [eq]
      have pos := (SS_left hρ hL fin bd 0).eventually_const_lt (GJ_pos hρ hL fin bd 0)
      have near : ∀ f g : Test, 1 ≤ L n → ∀ᶠ J' in 𝓝[<] (Jc ρ), |Flat.cov (GJ ρ (Jc ρ)) (L n) f g - Flat.cov (GJ ρ J') (L n) f g| ≤ 1 / ((n : ℝ) + 1) := fun f g l1 => by
        have t := ((cov_left hρ hL fin bd l1 f g).const_sub (Flat.cov (GJ ρ (Jc ρ)) (L n) f g)).abs
        rw [sub_self, abs_zero] at t
        exact t.eventually_le_const np
      have lt : ∀ᶠ J' in 𝓝[<] (Jc ρ), J' < Jc ρ := self_mem_nhdsWithin
      by_cases l1 : 1 ≤ L n
      · obtain ⟨J', h1, h2, h3, h4⟩ := (lt.and (pos.and ((near f g l1).and (near f' g' l1)))).exists
        exact ⟨J', fld_J hρ hL fin bd h1, h2, fun _ => ⟨h3, h4⟩⟩
      · obtain ⟨J', h1, h2⟩ := (lt.and pos).exists
        exact ⟨J', fld_J hρ hL fin bd h1, h2, fun k => absurd k l1⟩
  choose J' F s0 cl using ex
  have R := cov_rot_sub F s0 Lt f g O h
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have L1 := Lt.eventually_ge_atTop 1
  have d1 : Tendsto (fun n => Flat.cov (GJ ρ (J n)) (L n) f g - Flat.cov (GJ ρ (J' n)) (L n) f g) atTop (𝓝 0) := squeeze_zero_norm' (L1.mono fun n hn => (cl n hn).1) z
  have d2 : Tendsto (fun n => Flat.cov (GJ ρ (J n)) (L n) f' g' - Flat.cov (GJ ρ (J' n)) (L n) f' g') atTop (𝓝 0) := squeeze_zero_norm' (L1.mono fun n hn => (cl n hn).2) z
  have := (d2.add R).sub d1
  rw [add_zero, sub_zero] at this
  exact this.congr fun n => by ring

end crit
end RealTime.Gap
