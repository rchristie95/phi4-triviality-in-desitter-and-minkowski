import RealTime.AdsMWb
/-!
# The data for the upper bound

`bar_data`: a test function `f ≥ 0` is written as `c (-ΔB + V B) + c ρ - p`, where `V` is a part of the mass term and `ρ, p ≥ 0`, so that the form of the remainders is small.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)

lemma scl_pos {F : sm_Fam} {b : ℝ} (C : Ctx F b) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < scl F a := by
  obtain ⟨C₁, B, -⟩ := C.fam ⟨fun _ => 0, fun _ => rfl, fun _ => le_rfl, fun _ => zero_le_one, ⟨0, le_rfl, by simp⟩, 1, le_rfl⟩
  filter_upwards [sm_ev B] with a ev
  exact div_pos ev.2.2.2.2.1 (lt_of_lt_of_le (by norm_num) ev.2.2.1)

lemma TG_add {α : ℝ} (α1 : 1 ≤ α) {f g h : E4 → ℝ} (hf : Inside f) (hg : Inside g) (hh : Inside h) (p q : ℝ) : TG α (fun y => p * f y + q * g y) h = p * TG α f h + q * TG α g h := by
  have e : ∀ {f : E4 → ℝ}, Inside f → TG α f h = ∫ z : E4 × E4, f z.1 * h z.2 * KH α z := fun hf => integral_congr_ae (KH_TG hf hh)
  have hl : Inside fun y => p * f y + q * g y := ⟨(continuous_const.mul hf.1).add (continuous_const.mul hg.1), (cmul_cpt hf.2.1 p).add (cmul_cpt hg.2.1 q),
    (tsupport_add _ _).trans (Set.union_subset ((tsupport_mul_subset_right (f := fun _ => p)).trans hf.2.2) ((tsupport_mul_subset_right (f := fun _ => q)).trans hg.2.2))⟩
  rw [e hf, e hg, e hl, ← integral_const_mul, ← integral_const_mul, ← integral_add ((TG_int α1 hf hh).const_mul p) ((TG_int α1 hg hh).const_mul q)]
  congr 1; ext z; ring

lemma lin_in {f g : E4 → ℝ} (hf : Inside f) (hg : Inside g) (p q : ℝ) : Inside fun y => p * f y + q * g y :=
  ⟨(continuous_const.mul hf.1).add (continuous_const.mul hg.1), (cmul_cpt hf.2.1 p).add (cmul_cpt hg.2.1 q),
    (tsupport_add _ _).trans (Set.union_subset ((tsupport_mul_subset_right (f := fun _ => p)).trans hf.2.2) ((tsupport_mul_subset_right (f := fun _ => q)).trans hg.2.2))⟩

lemma TG_nn {α : ℝ} (α1 : 1 ≤ α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) : 0 ≤ TG α f h := by
  rw [uG_TG α1 hf hh]; exact integral_nonneg fun y => mul_nonneg (uG_nn α1 f0 y) (h0 y)

lemma div_in {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (hF : Inside F) (m : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun y => m / y 3 ^ 2 * F y) ∧ Inside fun y => m / y 3 ^ 2 * F y :=
  ⟨pot_smooth sF hF.2.2 m, (pot_smooth sF hF.2.2 m).continuous, hF.2.1.mul_left, (tsupport_mul_subset_right (f := fun y : E4 => m / y 3 ^ 2)).trans hF.2.2⟩

/-- The barrier is a multiple of `f` from above. -/
lemma bar_f {f : E4 → ℝ} (hf : Inside f) : ∃ c w : ℝ, 0 ≤ c ∧ 0 < w ∧ ∀ y, f y ≠ 0 → 2 * w ≤ uW y ∧ f y ≤ c * Jg y := by
  obtain ⟨ρ, δ, M, T⟩ := tst_in hf
  have δ0 := T.δ0; have M0 := T.M0; have ρ0 := T.ρ0
  set L := 2 / (1 + 4 * ρ ^ 2) with hL
  have L0 : 0 < L := by positivity
  refine ⟨M / (6 * L ^ 4 * δ), L * (L * δ) / 2, by positivity, by positivity, fun y hy => ?_⟩
  have y3 := T.low y hy
  have y0 : 0 < y 3 := δ0.trans_le y3
  have Wp := (S4.W_pos y).le
  have WL : L ≤ S4.W y := by
    rw [hL]; unfold S4.W
    have : ∑ i, y i ^ 2 ≤ 4 * ρ ^ 2 := by
      calc _ ≤ ∑ _i : Fin 4, ρ ^ 2 := Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans (T.far y hy)) 2
        _ = _ := by simp
    gcongr
  constructor
  · rw [uW_eq y0]; unfold Wg
    calc _ = L * (L * δ) := by ring
      _ ≤ _ := by gcongr
  · have : 6 * L ^ 4 * δ ≤ Jg y := by unfold Jg; gcongr
    calc f y ≤ M := (le_abs_self _).trans (T.bd y)
      _ = M / (6 * L ^ 4 * δ) * (6 * L ^ 4 * δ) := by field_simp
      _ ≤ _ := by gcongr

/-- The data of the barrier. -/
structure Bar (α r η : ℝ) (f h : E4 → ℝ) (c M' : ℝ) (B ρ V p : E4 → ℝ) : Prop where
  c0 : 0 ≤ c
  M0 : 0 ≤ M'
  Mz : α * (α - 1) = 0 → M' = 0
  Ml : 0 < α * (α - 1) → M' < α * (α - 1)
  sB : ContDiff ℝ (⊤ : ℕ∞) B
  iB : Inside B
  sρ : ContDiff ℝ (⊤ : ℕ∞) ρ
  iρ : Inside ρ
  ρ0 : ∀ y, 0 ≤ ρ y
  sV : ContDiff ℝ (⊤ : ℕ∞) V
  kV : HasCompactSupport V
  V0 : ∀ y, 0 ≤ V y
  Vl : ∀ y : E4, V y ≤ M' / y 3 ^ 2
  sp : ContDiff ℝ (⊤ : ℕ∞) p
  ip : Inside p
  p0 : ∀ y, 0 ≤ p y
  eq : ∀ y, f y = c * (-lap B y + V y * B y) + c * ρ y - p y
  fin : r * (c * ∫ y, B y * h y) + r * (c * Soft.form greenDir ρ h) - r * TG α p h ≤ r * TG α f h + η / 4

theorem bar_data {α r η : ℝ} (α1 : 1 ≤ α) (r0 : 0 < r) (η0 : 0 < η) {f h : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y) :
    ∃ (c M' : ℝ) (B ρ V p : E4 → ℝ), Bar α r η f h c M' B ρ V p := by
  obtain ⟨M, hMd⟩ : ∃ M, M = α * (α - 1) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hMd]; exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨c, w, c0, w0, hc⟩ := bar_f hf
  obtain ⟨D, D0, hD⟩ := rb_dir sh hh
  -- the level of the barrier
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min w (η / (8 * (r * c * D + 1))) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δw : δ ≤ w := by rw [hδ]; exact min_le_left _ _
  have e1 : r * (c * (D * δ)) ≤ η / 8 := by
    have h1 : δ ≤ η / (8 * (r * c * D + 1)) := by rw [hδ]; exact min_le_right _ _
    have h2 : r * c * D * δ ≤ (r * c * D + 1) * (η / (8 * (r * c * D + 1))) := by gcongr; linarith
    have h3 : (r * c * D + 1) * (η / (8 * (r * c * D + 1))) = η / 8 := by field_simp
    linarith
  obtain ⟨d, R, d0, R0, lev, sB, iB⟩ := Fb_in δ0
  have B0 : ∀ y, 0 ≤ Fb δ y := fun y => Ph_nn δ0 _
  have Bz : ∀ y, Fb δ y ≠ 0 → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R := fun y hy => lev y (by by_contra k; exact hy (Ph_zero δ0 (not_le.1 k).le))
  obtain ⟨sr, ir⟩ := rb_in δ0
  have rn := rb_nn δ0
  obtain ⟨sd, id⟩ := dJ_in δ0
  -- the part of the mass
  obtain ⟨s2, i2⟩ := div_in sB iB 1
  have n2 : ∀ y : E4, 0 ≤ 1 / y 3 ^ 2 * Fb δ y := fun y => mul_nonneg (by positivity) (B0 y)
  obtain ⟨T2, hT2⟩ : ∃ T, T = TG α (fun y => 1 / y 3 ^ 2 * Fb δ y) h := ⟨_, rfl⟩
  have T20 : 0 ≤ T2 := by rw [hT2]; exact TG_nn α1 i2 hh n2 h0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / 2) (η / (8 * (r * c * M * T2 + 1))) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have e2 : r * (c * (κ * M * T2)) ≤ η / 8 := by
    have h1 : κ ≤ η / (8 * (r * c * M * T2 + 1)) := by rw [hκ]; exact min_le_right _ _
    have h2 : r * c * M * T2 * κ ≤ (r * c * M * T2 + 1) * (η / (8 * (r * c * M * T2 + 1))) := by gcongr; linarith
    have h3 : (r * c * M * T2 + 1) * (η / (8 * (r * c * M * T2 + 1))) = η / 8 := by field_simp
    linarith
  obtain ⟨M', hM'⟩ : ∃ M', M' = M * (1 - κ) := ⟨_, rfl⟩
  have M'0 : 0 ≤ M' := by rw [hM']; exact mul_nonneg M0 (by linarith)
  obtain ⟨sV, iV⟩ := div_in (chI_smooth d R) (chI_in d0 R) M'
  have V0 : ∀ y : E4, 0 ≤ M' / y 3 ^ 2 * chI d R y := fun y => mul_nonneg (by positivity) (chI_nn _ _ _)
  have PB : ∀ y, M' / y 3 ^ 2 * chI d R y * Fb δ y = M' / y 3 ^ 2 * Fb δ y := fun y => by
    by_cases k : Fb δ y = 0
    · rw [k]; simp
    · obtain ⟨k1, k2⟩ := Bz y k
      rw [chI_one d0 (by linarith) k2, mul_one]
  obtain ⟨s3, i3⟩ := div_in sB iB M'
  have sp : ContDiff ℝ (⊤ : ℕ∞) fun y => c * (dPh δ (uW y) * Jg y) + 1 * (c * (M' / y 3 ^ 2 * Fb δ y) + (-1) * f y) := (contDiff_const.mul sd).add (contDiff_const.mul ((contDiff_const.mul s3).add (contDiff_const.mul sf)))
  have ip := lin_in id (lin_in i3 hf c (-1)) c 1
  refine ⟨c, M', Fb δ, rb δ, fun y => M' / y 3 ^ 2 * chI d R y, fun y => c * (dPh δ (uW y) * Jg y) + 1 * (c * (M' / y 3 ^ 2 * Fb δ y) + (-1) * f y),
    c0, M'0, fun z => by rw [hM', hMd, z, zero_mul], fun z => by rw [← hMd] at z ⊢; rw [hM']; nlinarith, sB, iB, sr, ir, rn, sV, iV.2.1, V0, fun y => mul_le_of_le_one_right (by positivity) (chI_le _ _ _), sp, ip, fun y => ?_, fun y => ?_, ?_⟩
  · have b1 : 0 ≤ c * (M' / y 3 ^ 2 * Fb δ y) := mul_nonneg c0 (mul_nonneg (by positivity) (B0 y))
    have b2 : 0 ≤ dPh δ (uW y) * Jg y := by
      by_cases y0 : 0 < y 3
      · exact mul_nonneg (dPh_nn _ _) (by unfold Jg; have := (S4.W_pos y).le; positivity)
      · rw [dPh_zero δ0 (by rw [uW_out (not_lt.1 y0)]; exact δ0.le), zero_mul]
    by_cases k : f y = 0
    · rw [k]; nlinarith
    · obtain ⟨k1, k2⟩ := hc y k
      rw [dPh_one δ0 (show 2 * δ ≤ uW y by linarith)]; linarith
  · rw [PB]; unfold rb; ring
  · have S := src_A α1 sB iB hh
    rw [← hMd] at S
    obtain ⟨-, iL⟩ := Lo_in sB iB M
    have pe : (fun y => c * (dPh δ (uW y) * Jg y) + 1 * (c * (M' / y 3 ^ 2 * Fb δ y) + (-1) * f y)) = fun y => 1 * (c * Lo M (Fb δ) y + c * rb δ y) + 1 * ((-(c * (κ * M))) * (1 / y 3 ^ 2 * Fb δ y) + (-1) * f y) := by
      funext y; unfold Lo rb; rw [hM']; ring
    have Tp := TG_add α1 (lin_in iL ir c c) (lin_in i2 hf (-(c * (κ * M))) (-1)) hh 1 1
    rw [← pe, TG_add α1 iL ir hh, TG_add α1 i2 hf hh, S, ← hT2] at Tp
    rw [Tp]
    have a1 := mul_nonneg r0.le (mul_nonneg c0 (TG_nn α1 ir hh rn h0))
    have a2 : r * (c * Soft.form greenDir (rb δ) h) ≤ r * (c * (D * δ)) := by gcongr; exact hD δ δ0
    linarith

end RealTime.AdsM
