import RealTime.ScaleId
import RealTime.ScaleStatement
import DSTriviality.BridgeRight

/-!
# The limit of `ζ(k)`

`zeta_lim`: if `G_c(x) 4π²|x|² → Z > 0`, then `θ(2^{-j})` at the coupling `J` is close to `Z` for large `j` and all `J < J_c` close enough to `J_c`.
`zeta_all`: the statement `ZetaLimit`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat DSTriviality.Hankel
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm nrm_zero chiB zb_card)
open DSTriviality.Spin (Law gV)
open DSTriviality.GS (LiebLaw nphi nphi_law lieb_phi)
open FlatTriviality (sq2 onAxis phiSpin TwoPoint two_phi)

variable {ρ : Measure ℝ}

section crit
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

/-- For every ultrafilter of couplings below the critical one the limit of `θ` is the constant in the decay. -/
lemma ultra_Z {Z : ℝ} (Z0 : 0 < Z) (dec : Tendsto (fun x => GJ ρ (Jc ρ) x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 Z)) {U : Ultrafilter ℝ≥0} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) :
    ∃ Tc : ℕ → ℝ, (∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j))) ∧ Antitone Tc ∧ Tendsto Tc atTop (𝓝 Z) := by
  have pi0 := Real.pi_pos
  have lt : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have ex : ∀ j, ∃ t, Tendsto (fun J => TJ ρ J j) U (𝓝 t) := fun j => by
    have : ((U.map fun J => TJ ρ J j : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (131072 * GJ ρ (Jc ρ) 0)) := le_principal_iff.2 (by
      change ∀ᶠ J in (U : Filter ℝ≥0), _
      filter_upwards [lt] with J hJ
      exact ⟨Th_nonneg (fld_J hρ hL fin bd hJ) _, TJ_bd hρ hL fin bd hJ (two_inv j).1.le (two_inv j).2⟩)
    obtain ⟨z, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds _ this
    exact ⟨z, h⟩
  choose Tc hT using ex
  have anti : Antitone Tc := fun i j h => le_of_tendsto_of_tendsto (hT j) (hT i) (lt.mono fun J hJ => TJ_anti hρ hL fin bd hJ h)
  have Tn : ∀ j, 0 ≤ Tc j := fun j => ge_of_tendsto (hT j) (lt.mono fun J hJ => Th_nonneg (fld_J hρ hL fin bd hJ) _)
  refine ⟨Tc, hT, anti, ?_⟩
  obtain ⟨T, T0, -, hl⟩ := theta_lim hρ hL fin bd hU hT anti Tn
  -- a positive lower bound, from the growth of the susceptibility in boxes
  have m4 := mono_crit hρ hL fin bd
  set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ ∫ q, pb q := integral_nonneg pb_nonneg
    positivity
  have axt : Tendsto (fun i : ℕ => onAxis (16 * 2 ^ i)) atTop cofinite :=
    ax_cof (tendsto_atTop_mono (fun i => (by have := (Nat.lt_two_pow_self (n := i)); omega : i ≤ 16 * 2 ^ i)) tendsto_id)
  set c := Z / (32 * Real.pi ^ 2) / (K + 1) with hc
  have c0 : 0 < c := by positivity
  have low : ∀ᶠ i in atTop, c ≤ Tc (i + 3) := by
    filter_upwards [(dec.comp axt).eventually_const_lt (half_lt_self Z0)] with i hi
    have a := chi_ge m4 (v := onAxis (16 * 2 ^ i)) (r := 4 * 2 ^ i) (by rw [nrm_ax]; omega)
    have b := a.trans (chi_Tc hρ hL fin bd hU hT i)
    rw [← hK] at b
    simp only [Function.comp_apply, sq2_ax] at hi
    push_cast at b hi
    set q : ℝ := 2 ^ i with hq
    have q0 : 0 < q := by positivity
    set g := GJ ρ (Jc ρ) (onAxis (16 * 2 ^ i)) with hg
    have g0 : 0 ≤ g := ENNReal.toReal_nonneg
    have c1 : 4096 * q ^ 4 * g ≤ (2 * (4 * q) + 1) ^ 4 * g := by
      refine mul_le_mul_of_nonneg_right ?_ g0
      calc 4096 * q ^ 4 = (8 * q) ^ 4 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have e2 : ((2 : ℝ) ^ (i + 3)) ^ 2 = 64 * q ^ 2 := by rw [pow_add, ← hq]; ring
    rw [e2] at b
    have c2 : q ^ 2 * (Z / 2) ≤ q ^ 2 * (16 * Real.pi ^ 2 * (K * Tc (i + 3))) := by
      have h1 := mul_le_mul_of_nonneg_left hi.le (by positivity : 0 ≤ q ^ 2)
      have h2 := mul_le_mul_of_nonneg_left (c1.trans b) (by positivity : 0 ≤ Real.pi ^ 2 / 4)
      nlinarith
    have c3 := le_of_mul_le_mul_left c2 (by positivity)
    rw [hc, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have := Tn (i + 3)
    have p2 : 0 ≤ Real.pi ^ 2 * Tc (i + 3) := by positivity
    nlinarith
  have cT : c ≤ T := ge_of_tendsto (hl.comp (tendsto_add_atTop_nat 3)) low
  have lo : ∀ j : ℕ, c / (1 + j) ≤ Tc j := fun j => by
    have a : T ≤ Tc j := anti.le_of_tendsto hl j
    exact (div_le_self c0.le (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans (cT.trans a)
  have Tp : 0 < T := c0.trans_le cT
  have d := decay_of_blocks (mon_of hρ (fin _)) Tp fun L hLt m hm k => blocks_T hρ hL fin bd hU hT c0 lo Tp hl hLt hm k
  rwa [tendsto_nhds_unique dec d]

/-- **The limit of `θ` at small momenta**, uniformly for couplings close to the critical one. -/
theorem zeta_lim {Z : ℝ} (Z0 : 0 < Z) (dec : Tendsto (fun x => GJ ρ (Jc ρ) x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 Z)) {ε : ℝ} (e0 : 0 < ε) :
    ∃ j0 : ℕ, ∀ j, j0 ≤ j → ∀ᶠ J in 𝓝[<] (Jc ρ), |TJ ρ J j - Z| ≤ ε := by
  have nb : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩
  have lower : ∀ j, ∀ᶠ J in 𝓝[<] (Jc ρ), Z - ε ≤ TJ ρ J j := fun j => by
    by_contra h
    rw [not_eventually] at h
    have n2 : (𝓝[<] (Jc ρ) ⊓ 𝓟 {J | ¬ Z - ε ≤ TJ ρ J j}).NeBot := frequently_mem_iff_neBot.1 h
    have hU := Ultrafilter.of_le (𝓝[<] (Jc ρ) ⊓ 𝓟 {J | ¬ Z - ε ≤ TJ ρ J j})
    obtain ⟨Tc, hT, anti, hl⟩ := ultra_Z hρ hL fin bd Z0 dec (hU.trans inf_le_left)
    have a : Z ≤ Tc j := anti.le_of_tendsto hl j
    have b : Tc j ≤ Z - ε := le_of_tendsto (hT j) (mem_of_superset (hU.trans inf_le_right (mem_principal_self _)) fun J hJ => (not_le.1 hJ).le)
    linarith
  have upper : ∃ j, ∀ᶠ J in 𝓝[<] (Jc ρ), TJ ρ J j ≤ Z + ε := by
    by_contra! h
    set A : ℕ → Set ℝ≥0 := fun j => {J | J < Jc ρ ∧ Z + ε < TJ ρ J j} with hA
    have n2 : ∀ j, (𝓝[<] (Jc ρ) ⊓ 𝓟 (A j)).NeBot := fun j => by
      refine frequently_mem_iff_neBot.1 ?_
      exact ((h j).and_eventually self_mem_nhdsWithin).mono fun J hJ => ⟨hJ.2, hJ.1⟩
    have mo : ∀ i j, i ≤ j → A j ⊆ A i := fun i j ij J hJ => ⟨hJ.1, hJ.2.trans_le (TJ_anti hρ hL fin bd hJ.1 ij)⟩
    have n3 : (⨅ j, 𝓝[<] (Jc ρ) ⊓ 𝓟 (A j)).NeBot := iInf_neBot_of_directed (fun i j => ⟨max i j,
      inf_le_inf_left _ (principal_mono.2 (mo _ _ (le_max_left _ _))), inf_le_inf_left _ (principal_mono.2 (mo _ _ (le_max_right _ _)))⟩) n2
    have hU := Ultrafilter.of_le (⨅ j, 𝓝[<] (Jc ρ) ⊓ 𝓟 (A j))
    obtain ⟨Tc, hT, anti, hl⟩ := ultra_Z hρ hL fin bd Z0 dec (hU.trans ((iInf_le _ 0).trans inf_le_left))
    have b : ∀ j, Z + ε ≤ Tc j := fun j => ge_of_tendsto (hT j) (mem_of_superset (hU.trans ((iInf_le _ j).trans inf_le_right) (mem_principal_self _)) fun J hJ => hJ.2.le)
    have := ge_of_tendsto' hl b
    linarith
  obtain ⟨j0, h0⟩ := upper
  refine ⟨j0, fun j hj => ?_⟩
  filter_upwards [lower j, h0, self_mem_nhdsWithin] with J h1 h2 h3
  have := TJ_anti hρ hL fin bd h3 hj
  rw [abs_le]; constructor <;> linarith

end crit

/-- **The statement `ZetaLimit`** for the critical `φ⁴` models at the coupling `1`. -/
theorem zeta_all {l b Z : ℝ} (hl : 0 < l) (hJ : Jc (nphi l (2 * b)) = 1) (Z0 : 0 < Z) (dec : Tendsto (fun x => GJ (nphi l (2 * b)) 1 x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 Z)) :
    ZetaLimit (phiSpin l b) Z := by
  have hρ := nphi_law (mu := 2 * b) hl
  have hL : LiebLaw (nphi l (2 * b)) := lieb_phi hl (2 * b)
  have fin := fin_phi hl (2 * b)
  have bd := bdd_phi hl (2 * b)
  intro ε e0
  obtain ⟨j0, H⟩ := zeta_lim hρ hL fin bd Z0 (by rw [hJ]; exact dec) (half_pos e0)
  have pi3 := Real.pi_gt_three
  refine ⟨((2 : ℝ) ^ j0)⁻¹, by positivity, fun k k0 k1 => ?_⟩
  -- `k` lies between two consecutive powers
  obtain ⟨j, hj, a1, a2⟩ : ∃ j, j0 ≤ j ∧ ((2 : ℝ) ^ (j + 1))⁻¹ ≤ k ∧ k ≤ ((2 : ℝ) ^ j)⁻¹ := by
    have ex : ∃ i : ℕ, ((2 : ℝ) ^ i)⁻¹ ≤ k := by
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt k⁻¹ (one_lt_two (α := ℝ))
      exact ⟨i, inv_le_of_inv_le₀ k0 hi.le⟩
    classical
    have m := Nat.find_spec ex
    set i := Nat.find ex with hi
    rcases le_or_gt i j0 with h | h
    · refine ⟨j0, le_rfl, le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))) m, k1⟩
    · refine ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact m, (not_le.1 (Nat.find_min ex (by omega : i - 1 < i))).le⟩
  have e := (H j hj).and ((H (j + 1) (by omega)).and self_mem_nhdsWithin)
  rw [hJ] at e
  obtain ⟨m, hm, sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := ℝ≥0))).1 e
  have m1 : (m : ℝ) < 1 := by exact_mod_cast hm
  set δ := min (min (1 - (m : ℝ)) (1 / 2)) (ε / (2 * (Z + ε))) with hδ
  have d0 : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  refine ⟨δ, d0, (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), fun J J1 J2 => ?_⟩
  have d1 : δ ≤ 1 - m := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ ε / (2 * (Z + ε)) := min_le_right _ _
  have J0 : 0 < J := by linarith
  set I : ℝ≥0 := ⟨J, J0.le⟩ with hI
  have hIc : I < Jc (nphi l (2 * b)) := by rw [hJ]; exact_mod_cast J2
  obtain ⟨b1, b2, -⟩ := sub (show I ∈ Set.Ioo m 1 from ⟨by rw [← NNReal.coe_lt_coe]; change (m : ℝ) < J; linarith, by exact_mod_cast J2⟩)
  have F := fld_J hρ hL fin bd hIc
  have t := two_phi hl b J J0.le
  have eI : J.toNNReal = I := Real.toNNReal_of_nonneg J0.le
  rw [eI] at t
  refine ⟨GJ (nphi l (2 * b)) I, t, F.sum, ?_⟩
  have u1 : TJ (nphi l (2 * b)) I (j + 1) ≤ Th (GJ (nphi l (2 * b)) I) k := Th_mono F (two_inv _).1.le a1 (a2.trans (two_inv _).2)
  have u2 : Th (GJ (nphi l (2 * b)) I) k ≤ TJ (nphi l (2 * b)) I j := Th_mono F k0.le a2 (two_inv _).2
  have ez : zeta J (GJ (nphi l (2 * b)) I) k = J * Th (GJ (nphi l (2 * b)) I) k := by
    have e1 : ∀ x : Z4, dt ![k, 0, 0, 0] x = k * x 0 := fun x => by simp [dt, Fin.sum_univ_four]
    unfold zeta Th Fh
    simp only [e1]
    exact mul_assoc _ _ _
  rw [ez]
  set v := Th (GJ (nphi l (2 * b)) I) k with hv
  have v0 : 0 ≤ v := Th_nonneg F _
  have w1 := (abs_le.1 b1).2
  have w2 := (abs_le.1 b2).1
  have w3 : (1 - J) * v ≤ ε / 2 := by
    have p1 : 1 - J ≤ ε / (2 * (Z + ε)) := by linarith
    have p2 : v ≤ Z + ε := by linarith
    calc (1 - J) * v ≤ ε / (2 * (Z + ε)) * (Z + ε) := mul_le_mul p1 p2 v0 (by positivity)
      _ = ε / 2 := by field_simp
  have w4 : 0 ≤ (1 - J) * v := mul_nonneg (by linarith) v0
  rw [abs_le]
  constructor <;> nlinarith

end RealTime.Scale
