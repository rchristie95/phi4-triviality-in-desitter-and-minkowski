module

public import DSTriviality.BoxFirst
public import DSTriviality.BridgeAdS2

/-!
# Free boxes above the critical coupling

`free_super`: if `J > J_c`, then `∑_{x,y ∈ Λ_r} ⟨φ_x φ_y⟩_{Λ_r}` with free boundary is, for large `r`, larger than any given multiple of `r⁶`.  Neither percolation in slabs nor
the uniqueness of Gibbs states is used.  This is weaker than long-range order, which would be a lower bound by a multiple of `r⁸`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV)
open GS (WickLaw LiebLaw)

variable {ρ : Measure ℝ}

/-- At the critical coupling a free box of radius `M m` contains a fixed part of `∑_{|x|,|y| ≤ m} S(x - y)`. -/
lemma crit_box (hρ : Law ρ) (hR : ReflLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) {J : ℝ≥0} {c C : ℝ} (c1 : 1 ≤ c) (H : Low (fun x => (SS ρ J x).toReal) J c C) {M m : ℕ} (M8 : 8 ≤ M)
    (hM : 5 ^ 8 * (36 * c) ≤ 8 * (M : ℝ) ^ 2) (hm : 1 ≤ m) : 8 * (m : ℝ) ^ 4 * chiB (fun x => (SS ρ J x).toReal) m ≤ SM ρ J (zb (M * m)) := by
  set χ := chiB (fun x => (SS ρ J x).toReal) m with hχ
  have χ0 : 0 ≤ χ := H.chi0 m
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have r8 : 8 * m ≤ M * m := Nat.mul_le_mul_right m M8
  set E := 4 * c * χ / (m : ℝ) ^ 2 with hE
  have E0 : 0 ≤ E := by positivity
  have cmp : ∀ x ∈ QQ 0 m, ∀ y ∈ QQ 0 m, (SS ρ J (x - y)).toReal ≤ gV ρ (fl J) (zb (M * m)) x y + 9 * E / ((M * m : ℕ) : ℝ) ^ 2 := fun x hx y hy => by
    rw [mem_QQ, sub_zero] at hx hy
    refine box_compare hρ hR (fin J) (by omega) (s := 2 * m) (by omega) E0 (fun v hv => ?_) hx hy
    have f := H.far hm (r := nrm v / 4) (by omega) (v := v) (by omega)
    have n3 : (nrm v : ℝ) ≤ 3 * (2 * (nrm v / 4 : ℕ) + 1) := by exact_mod_cast (by omega : nrm v ≤ 3 * (2 * (nrm v / 4) + 1))
    have v0 : (0 : ℝ) < nrm v := by exact_mod_cast (by omega : 0 < nrm v)
    have S0 := H.nonneg v
    rw [hE, div_div, le_div_iff₀ (by positivity)]
    have n9 := pow_le_pow_left₀ v0.le n3 2
    change 0 ≤ (SS ρ J v).toReal at S0
    change 4 * (m : ℝ) ^ 2 * (2 * (nrm v / 4 : ℕ) + 1) ^ 2 * (SS ρ J v).toReal ≤ c * χ at f
    calc (SS ρ J v).toReal * ((m : ℝ) ^ 2 * (nrm v : ℝ) ^ 2) ≤ (SS ρ J v).toReal * ((m : ℝ) ^ 2 * (3 * (2 * (nrm v / 4 : ℕ) + 1)) ^ 2) := by gcongr
      _ = 9 / 4 * (4 * (m : ℝ) ^ 2 * (2 * (nrm v / 4 : ℕ) + 1) ^ 2 * (SS ρ J v).toReal) := by ring
      _ ≤ 9 / 4 * (c * χ) := mul_le_mul_of_nonneg_left f (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ c) χ0]
  have a := H.main hm 0
  have b := sum_le_sum fun x hx => sum_le_sum fun y hy => cmp x hx y hy
  simp only [sum_add_distrib, sum_const, QQ_card, nsmul_eq_mul] at b
  have g0 := fun x y => Spin.gV_nonneg hρ (K := fl J) fl_nonneg (zb (M * m)) x y
  have sub : QQ 0 m ⊆ zb (M * m) := fun x hx => by rw [mem_QQ, sub_zero] at hx; exact mem_zb.2 (by omega)
  have d : ∑ x ∈ QQ 0 m, ∑ y ∈ QQ 0 m, gV ρ (fl J) (zb (M * m)) x y ≤ SM ρ J (zb (M * m)) :=
    (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg sub fun y _ _ => g0 x y).trans (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sum_nonneg fun y _ => g0 x y)
  have e : (((4 * m + 1) ^ 4 : ℕ) : ℝ) * ((((4 * m + 1) ^ 4 : ℕ) : ℝ) * (9 * E / ((M * m : ℕ) : ℝ) ^ 2)) ≤ 8 * (m : ℝ) ^ 4 * χ := by
    push_cast
    have p : (4 * (m : ℝ) + 1) ^ 8 ≤ (5 * m) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    calc _ = (4 * (m : ℝ) + 1) ^ 8 * (36 * c * χ / ((m : ℝ) ^ 4 * M ^ 2)) := by rw [hE]; field_simp; ring
      _ ≤ (5 * m) ^ 8 * (36 * c * χ / ((m : ℝ) ^ 4 * M ^ 2)) := mul_le_mul_of_nonneg_right p (by positivity)
      _ = 5 ^ 8 * (36 * c) / M ^ 2 * ((m : ℝ) ^ 4 * χ) := by field_simp
      _ ≤ 8 * ((m : ℝ) ^ 4 * χ) := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 hM) (by positivity)
      _ = _ := by ring
  linarith

/-- The box of radius `r` as a cube. -/
lemma Xc_zb (hρ : Law ρ) (J : ℝ≥0) (r : ℕ) : Xc ρ J (2 * r + 1) * ((2 * r + 1 : ℕ) : ℝ) ^ 4 = SM ρ J (zb r) := by
  have e : zb r = Bx (fun _ => -(r : ℤ)) fun _ => 2 * r + 1 := by
    ext x
    rw [mem_zb, mem_Bx, nrm_le]
    exact forall_congr' fun j => by push_cast; omega
  unfold Xc dn
  rw [e, SM_Bx hρ (fun _ => -(r : ℤ)) 0]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [div_mul_cancel₀ _ (by positivity)]

/-- **The first scale.** -/
theorem first_scale (hρ : Law ρ) (hL : LiebLaw ρ) (hD : DCPLaw ρ) (hR : ReflLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) (A : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ A * m ≤ Xc ρ (Jc ρ) m := by
  obtain ⟨c, C, c1, low⟩ := FlatTriviality.low_of hρ hL fin bd
  have H : Low (fun x => (SS ρ (Jc ρ) x).toReal) (Jc ρ) c C := low _ le_rfl
  obtain ⟨C₁, _, _, _, _, _, _, hC, -, -, -, F⟩ := facts_crit hρ hL fin bd
  obtain ⟨c₀, c0, ll⟩ := low_log hρ hL hD fin bd hC.le F.C1
  have J0 : (0 : ℝ) < Jc ρ := by exact_mod_cast Jc_pos hρ hL fin bd
  obtain ⟨M', hM'⟩ := exists_nat_gt (5 ^ 8 * (36 * c))
  set M := M' + 8 with hMd
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM : 5 ^ 8 * (36 * c) ≤ 8 * (M : ℝ) ^ 2 := by
    have : (M' : ℝ) ≤ M := by exact_mod_cast (by omega : M' ≤ M)
    nlinarith
  set B := |A| * 243 * (M : ℝ) ^ 5 with hB
  have B0 : 0 ≤ B := by positivity
  -- the logarithm
  have lg : ∀ᶠ R : ℕ in atTop, 4 * B * Jc ρ * (1 + Real.log R) ≤ c₀ * R := by
    have t : Tendsto (fun R : ℕ => (4 * B * Jc ρ * (1 + Real.log R)) / R) atTop (𝓝 0) := by
      have a := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have b := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
      have := (b.add a).const_mul (4 * B * Jc ρ)
      simp only [add_zero, mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id]; ring
    filter_upwards [t.eventually_le_const c0, eventually_ge_atTop 1] with R h R1
    rwa [div_le_iff₀ (by exact_mod_cast R1)] at h
  obtain ⟨R, h1, h2, R1⟩ := (ll.and (lg.and (eventually_ge_atTop 1))).exists
  have R0 : (0 : ℝ) < R := by exact_mod_cast R1
  set m := 4 * R with hm
  have m1 : 1 ≤ m := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  set χ := chiB (fun x => (SS ρ (Jc ρ) x).toReal) m with hχ
  have g : B * m ≤ χ := by
    have L0 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
    rw [div_le_iff₀ (by positivity)] at h1
    have : (1 + Real.log R) * (Jc ρ * (B * m)) ≤ (1 + Real.log R) * (Jc ρ * χ) := by
      have q := mul_le_mul_of_nonneg_right h2 R0.le
      calc _ = 4 * B * Jc ρ * (1 + Real.log R) * R := by rw [hm]; push_cast; ring
        _ ≤ c₀ * R * R := q
        _ = c₀ * (R : ℝ) ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left this (by positivity)) J0
  have k := crit_box hρ hR fin c1 H (M := M) (m := m) (by omega) hM m1
  rw [← Xc_zb hρ] at k
  refine ⟨2 * (M * m) + 1, by omega, ?_⟩
  set N := 2 * (M * m) + 1 with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; positivity
  have Mm : (1 : ℝ) ≤ M * m := by nlinarith [(by exact_mod_cast m1 : (1 : ℝ) ≤ m)]
  have N3 : (N : ℝ) ≤ 3 * (M * m) := by rw [hN]; push_cast; linarith
  have : A * N * (N : ℝ) ^ 4 ≤ Xc ρ (Jc ρ) N * (N : ℝ) ^ 4 := by
    refine le_trans ?_ k
    calc A * N * (N : ℝ) ^ 4 ≤ |A| * (N : ℝ) ^ 5 := by rw [show A * N * (N : ℝ) ^ 4 = A * (N : ℝ) ^ 5 by ring]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      _ ≤ |A| * (3 * (M * m)) ^ 5 := by gcongr
      _ = (m : ℝ) ^ 4 * (B * m) := by rw [hB]; ring
      _ ≤ (m : ℝ) ^ 4 * χ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 4) (H.chi0 m)]
  exact le_of_mul_le_mul_right this (by positivity)

/-- **Free boxes above the critical coupling.** -/
theorem free_super (hρ : Law ρ) (hL : LiebLaw ρ) (hD : DCPLaw ρ) (hR : ReflLaw ρ) (hw : WickLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {J : ℝ≥0} (hJ : Jc ρ < J) (K : ℝ) :
    ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ 6 ≤ SM ρ J (zb r) := by
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ Jc ρ + δ = J := ⟨J - Jc ρ, tsub_pos_of_lt hJ, add_tsub_cancel_of_le hJ.le⟩
  have d0 : (0 : ℝ) < δ := by exact_mod_cast δ0
  obtain ⟨m, m1, h⟩ := first_scale hρ hL hD hR fin bd (512 / δ)
  refine box_super hρ hw δ0 m1 ?_ K
  have := mul_le_mul_of_nonneg_right h d0.le
  refine le_trans (le_of_eq ?_) this
  field_simp

end DSTriviality.Flat
