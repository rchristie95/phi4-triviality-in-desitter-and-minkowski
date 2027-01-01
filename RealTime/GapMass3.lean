import RealTime.GapMass2
import RealTime.GapBridge2

/-!
# The correlation length and the mass gap of the scaling limits: the statements
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality

lemma abs_le_nrm (x : Site) (i : Fin 4) : |(x i : ℝ)| ≤ nrm x := by
  have := le_nrm x i
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this

lemma nrm_eq_abs (x : Site) : ∃ i, (nrm x : ℝ) = |(x i : ℝ)| := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) ⟨0, mem_univ _⟩ fun i => (x i).natAbs
  refine ⟨i, ?_⟩
  have hi : nrm x = (x i).natAbs := hi
  rw [hi, Nat.cast_natAbs, Int.cast_abs]

variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ')
include M

lemma Mod.inv_lim {J : ℝ} (J0 : 0 < J) (hJ : J ≤ Jc ρ') : Tendsto (fun n : ℕ => -Real.log (twoPt ρ J (onAxis n)) / n) atTop (𝓝 (ml ρ' J.toNNReal)) := by
  rw [M.tp J0.le]
  exact ml_lim M.law (M.fin _) (M.pp (Real.toNNReal_pos.2 J0) (Real.toNNReal_le_iff_le_coe.2 hJ))

lemma Mod.inv_eq {J : ℝ} (J0 : 0 < J) (hJ : J ≤ Jc ρ') : invLen ρ J = ml ρ' J.toNNReal := (M.inv_lim J0 hJ).limUnder_eq

omit M in
lemma toN' {J : ℝ} (J0 : 0 ≤ J) : J < Jc ρ' ↔ J.toNNReal < Jc ρ' := (Real.toNNReal_lt_iff_lt_coe J0).symm

/-- **The correlation length.** -/
theorem corrLen_of : CorrLen ρ := fun J hJ => by
  obtain rfl := (M.crit J).1 hJ
  have Jp : 0 < Jc ρ' := Jc_pos M.law M.lieb M.fin M.bdd
  have maps : Set.MapsTo Real.toNNReal (Set.Ioc 0 (Jc ρ' : ℝ)) (Set.Ioc 0 (Jc ρ')) := fun J hJ => ⟨Real.toNNReal_pos.2 hJ.1, Real.toNNReal_le_iff_le_coe.2 hJ.2⟩
  have eq : Set.EqOn (invLen ρ) (ml ρ' ∘ Real.toNNReal) (Set.Ioc 0 (Jc ρ' : ℝ)) := fun J hJ => M.inv_eq hJ.1 hJ.2
  refine ⟨fun J J0 hJ => ⟨by rw [M.inv_eq J0 hJ]; exact M.inv_lim J0 hJ, fun x i => ?_⟩, fun J J0 hJ => ?_, ?_, fun J hJ K hK h => ?_, ?_, ?_, fun m m0 => ?_, fun J J0 => ?_⟩
  · have p := M.pp (Real.toNNReal_pos.2 J0) (Real.toNNReal_le_iff_le_coe.2 hJ)
    rw [M.inv_eq J0 hJ, M.tp J0.le]
    refine (dec_all M.law (M.fin _) p x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (p 0).le)
    exact mul_le_mul_of_nonneg_left (abs_le_nrm x i) (ml_nonneg M.law (M.fin _) p)
  · rw [M.inv_eq J0 hJ.le]; exact M.ml_pos (Real.toNNReal_pos.2 J0) ((toN' (ρ' := ρ') J0.le).1 hJ)
  · rw [M.inv_eq (by exact_mod_cast Jp) le_rfl, Real.toNNReal_coe, M.ml_zero]
  · rw [eq hJ, eq hK]; exact M.ml_anti (maps hJ).1 (Real.toNNReal_le_toNNReal h) (maps hK).2
  · exact (M.ml_cont.comp continuous_real_toNNReal.continuousOn maps).congr eq
  · have t : Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_real_toNNReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [Real.toNNReal_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with J hJ using Real.toNNReal_pos.2 hJ
    refine (M.ml_top.comp t).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < Jc ρ' by exact_mod_cast Jp)] with J hJ using (eq hJ).symm
  · obtain ⟨J, J0, J1, e⟩ := M.ml_surj m0
    have J0' : (0 : ℝ) < J := by exact_mod_cast J0
    exact ⟨J, J0', by exact_mod_cast J1, by rw [M.inv_eq J0' (by exact_mod_cast J1.le), Real.toNNReal_coe, e]⟩
  · rw [toN' (ρ' := ρ') J0, ← M.dec_iff, M.tp J0]
    constructor
    · rintro ⟨C, m, m0, h⟩
      refine ⟨C, m, m0, fun x => ?_⟩
      obtain ⟨i, e⟩ := nrm_eq_abs x
      rw [e]; exact h x i
    · rintro ⟨C, m, m0, h⟩
      refine ⟨C, m, m0, fun x i => (h x).trans ?_⟩
      have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans (h 0)) (Real.exp_pos _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (abs_le_nrm x i) m0.le))) C0

/-- **The gap of the limits.** -/
theorem gapLimits_of : GapLimits ρ := fun J hJ L hL μ hμ m hm ns C mono eu char => by
  have Jp : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have Jl : ∀ n, (J n).toNNReal ≤ Jc ρ' := fun n => M.le _ (hJ n)
  have Lt := hL.comp mono.tendsto_atTop
  -- the covariances converge
  have dg : ∀ f, Tendsto (fun n => Flat.cov (GJ ρ' (J (ns n)).toNNReal) (L (ns n)) f f) atTop (𝓝 (C f f)) := fun f => by
    have a := (M.char J L μ hJ hL hμ f).comp mono.tendsto_atTop
    have b := (char f).sub a
    rw [sub_zero] at b
    have c : Tendsto (fun n => Real.exp (-(Flat.cov (GJ ρ' (J (ns n)).toNNReal) (L (ns n)) f f) / 2)) atTop (𝓝 (Real.exp (-(C f f) / 2))) := by
      refine (Complex.continuous_re.tendsto _).comp b |>.congr fun n => ?_
      simp only [Function.comp_apply, sub_sub_cancel, Complex.ofReal_re]
    have l := (c.log (Real.exp_pos _).ne').const_mul (-2)
    simp only [Real.log_exp] at l
    have e : ∀ x : ℝ, -2 * (-x / 2) = x := fun x => by ring
    simpa only [e] using l
  have two : ∀ n, Two (GJ ρ' (J n).toNNReal) := fun n => M.pd _ (Jp n) (Jl n)
  have lim : ∀ f g, Tendsto (fun n => Flat.cov (GJ ρ' (J (ns n)).toNNReal) (L (ns n)) f g) atTop (𝓝 (C f g)) := fun f g => by
    have := (((dg (f + g)).sub (dg f)).sub (dg g)).div_const 2
    rw [eu.add, OS.add_r eu, OS.add_r eu, eu.symm g f, show (C f f + C f g + (C f g + C g g) - C f f - C g g) / 2 = C f g by ring] at this
    refine this.congr' ?_
    filter_upwards [Lt.eventually_ge_atTop 1] with n hn
    have hn : 1 ≤ L (ns n) := hn
    rw [cov_add _ _ _ hn, cov_radd (two _) hn, cov_radd (two _) hn, cov_symm (two _) g f hn]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Lt.eventually_ge_atTop 2)
  have shN := tendsto_add_atTop_nat N
  have d : Dec C m := fun f hf t t0 => by
    refine lim_dec (S := fun n => GJ ρ' (J (ns (n + N))).toNNReal) (fun n => two _) (L := fun n => L (ns (n + N))) (fun n => hN _ (Nat.le_add_left _ _)) (Lt.comp shN)
      (A := fun n => GJ ρ' (J (ns (n + N))).toNNReal 0) (m := fun n => ml ρ' (J (ns (n + N))).toNNReal) (fun n => ml_nonneg M.law (M.fin _) (two _).pos) (fun n x => dec_all M.law (M.fin _) (two _).pos x)
      (fun f g => (lim f g).comp shN) (fun ε hε => ?_) hf t0
    filter_upwards [(mono.tendsto_atTop.comp shN).eventually (hm ε hε)] with n hn
    simp only [Function.comp_apply] at hn
    rwa [M.inv_eq (hJ _).1 (by have := Jl (ns (n + N)); rwa [Real.toNNReal_le_iff_le_coe] at this)] at hn
  exact ⟨fun K _ _ k E₁ ip ev t t0 x => one_gap eu ip ev d t0 x, fun H _ _ v E ip ev t t0 x hx => fock_gap eu ip ev d t0 hx⟩

/-- **Limits with a gap for every `M > 0`.** -/
theorem massiveLimits_of (hs : StatesExist ρ) : MassiveLimits ρ := fun m m0 L L1 hL => by
  obtain ⟨-, pos, zero, anti, -, -, surj, -⟩ := corrLen_of M _ ((M.crit _).2 rfl)
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  choose J J0 J1 e using fun n => surj (m / L n) (div_pos m0 (L0 n))
  have cr := ((M.crit _).2 rfl : Critical ρ (Jc ρ')).1
  have hJ : ∀ n, AtMostCritical ρ (J n) := fun n => ⟨J0 n, fun J' h1 h2 => cr.2 J' h1 (h2.trans (J1 n))⟩
  have e' : ∀ n, invLen ρ (J n) * L n = m := fun n => by rw [e n, div_mul_cancel₀ _ (L0 n).ne']
  refine ⟨J, fun n => ⟨hJ n, cr.2 _ (J0 n).le (J1 n), e' n⟩, fun Jc' h => ?_, ?_, fun μ hμ => ?_⟩
  · obtain rfl := (M.crit _).1 h
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (J1 n).trans ha⟩
    set b := max a (Jc ρ' / 2) with hb
    have b0 : 0 < b := lt_of_lt_of_le (half_pos M.Jpos) (le_max_right _ _)
    have b1 : b < Jc ρ' := max_lt ha (half_lt_self M.Jpos)
    have t : Tendsto (fun n => m / L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
    filter_upwards [t.eventually_lt_const (pos b b0 b1)] with n hn
    by_contra k
    have := anti ⟨J0 n, (J1 n).le⟩ ⟨b0, b1.le⟩ ((not_lt.1 k).trans (le_max_left _ _))
    rw [e n] at this
    linarith
  · choose μ hμ using fun n => hs (J n) (J0 n).le
    exact ⟨μ, hμ⟩
  · obtain ⟨ns, C, mono, eu, rt, ch, low, real⟩ := rot_real M hJ hL hμ
    exact ⟨ns, C, mono, eu, rt, ch, low, real, gapLimits_of M J hJ L hL μ hμ m (fun ε hε => Eventually.of_forall fun n => by rw [e' n]; linarith) ns C mono eu ch⟩

end RealTime.Gap
