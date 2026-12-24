module

public import DSTriviality.NearBound
public import DSTriviality.PosTwo
public import DSTriviality.CritThm
public import DSTriviality.UnifFacts

/-!
# Gaussian scaling limits at and below the critical coupling, without hypotheses

The theorem of Aizenman and Duminil-Copin (arXiv:1912.07973) on `ℤ⁴` for *every* sequence of couplings `0 < J_n ≤ J_c` and every sequence of scales `L_n → ∞`.  The
original assumes in addition that `L_n` is at most the correlation length; no relation between `J_n` and `L_n` is needed here.  The two cases, couplings near `J_c` and
couplings away from it, are treated by `near_w` and `far_w`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf gV ising ising_law)
open GS (LiebLaw nphi nphi_law lieb_ising lieb_phi)

variable {ρ : Measure ℝ}

/-- The two-point function as a real function. -/
noncomputable def GJ (ρ : Measure ℝ) (J : ℝ≥0) (x : Z4) : ℝ := (SS ρ J x).toReal

section unif
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) (gp : ∀ J, 0 < J → ∀ x, 0 < SS ρ J x)

include hρ fin in
lemma flat_GJ (J : ℝ≥0) (x y : Z4) : flat (GJ ρ J) x y = gInf ρ (fl J) x y := by
  unfold flat GJ
  rw [ENNReal.ofReal_toReal (fin _ _), gInf_trans hρ]

include hρ hL fin bd

lemma slide_le {J : ℝ≥0} (h : J ≤ Jc ρ) : Slide (GJ ρ J) cSl := by
  rcases h.lt_or_eq with h | h
  · exact slide_of hρ (lt_Jc hρ hL fin bd h)
  · rw [h]; exact slide_crit hρ hL fin bd

end unif

/-- The input of `near_w` and `far_w`, with one constant for all laws and all couplings up to `J_c`. -/
theorem ninp_all : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) → (∀ J, 0 < J → ∀ x, 0 < SS ρ J x) →
    ∀ {J : ℝ≥0} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞}, 0 < J → J ≤ Jc ρ → Approx J (flat (GJ ρ J)) U →
    (∀ (a : ℝ) (x y : Z4), (∀ i, |x i| ≤ |y i|) → HI (flat (GJ ρ J)) a y ≤ HI (flat (GJ ρ J)) a x) → NInp C₁ cSl J (GJ ρ J) U := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_unif
  refine ⟨C₁, h1, fun {ρ} hρ hL fin bd gp {J U} J0 hJ A f => ?_⟩
  have F := F hρ hL fin bd
  have le : ∀ v, (J : ℝ) * GJ ρ J v ≤ Jc ρ * (SS ρ (Jc ρ) v).toReal := fun v =>
    mul_le_mul (by exact_mod_cast hJ) (ENNReal.toReal_mono (fin _ _) (SS_le hρ hJ v)) ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
  exact ⟨J0, fun v => ENNReal.toReal_pos (gp J J0 v).ne' (fin _ _), fun v w h => ENNReal.toReal_mono (fin _ _) (S_four hρ h), slide_le hρ hL fin bd hJ,
    fun v hv => (le v).trans (F.C1 v hv), (le 0).trans F.C1', A, f⟩

/-- **`W ≤ ε S²` for small spacings, uniformly in the law and in all couplings `0 < J ≤ J_c`.**  Either `Y_r > ½` for all `r ≤ 4m`, and `near_w` applies, or `Y_r ≤ ½` for some
`r ≤ 4m`, and then `J χ` is bounded in terms of `m` and `far_w` applies. -/
theorem w_all {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) → (∀ J, 0 < J → ∀ x, 0 < SS ρ J x) →
    ∀ {U : ℝ≥0 → Z4 → Z4 → Z4 → Z4 → ℝ≥0∞}, (∀ J, Approx J (flat (GJ ρ J)) (U J)) →
    (∀ (J : ℝ≥0) (a : ℝ) (x y : Z4), (∀ i, |x i| ≤ |y i|) → HI (flat (GJ ρ J)) a y ≤ HI (flat (GJ ρ J)) a x) →
    ∀ {J : ℝ≥0} {a : ℝ}, 0 < J → J ≤ Jc ρ → 0 < a → a < a₀ → WP J (U J) a ≤ ENNReal.ofReal ε * SP J (flat (GJ ρ J)) a ^ 2 := by
  obtain ⟨C₁, C0, inp⟩ := ninp_all
  have c1 : 1 ≤ cSl := by unfold cSl; nlinarith [Real.pi_gt_three]
  obtain ⟨m, a₁, a10, near⟩ := near_w (c₂ := 1 / (16 * 9 ^ 3)) C0 (by norm_num) c1 hε
  obtain ⟨a₂, a20, far⟩ := far_w C0 c1 (2 * (8 * m + 1 : ℝ) ^ 4 * C₁) hε
  refine ⟨min a₁ a₂, lt_min a10 a20, fun {ρ} hρ hL fin bd gp {U} hA hf {J a} J0 hJ ha h => ?_⟩
  have I := inp hρ hL fin bd gp J0 hJ (hA J) (hf J)
  by_cases Y : ∀ r ∈ range (4 * m + 1), 1 / 2 < Yf ρ J r
  · have low : ∀ {r : ℕ} {v : Z4}, r ≤ 4 * m → 4 * nrm v ≤ r → 1 / 2 ≤ 8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J v) := fun {r v} hr hv =>
      (Y r (mem_range.2 (by omega))).le.trans (Y_le hρ fin J hv)
    refine near I ⟨J0, mon_of hρ (fin J), I.C3, I.C4, I.up, I.up0, fun v hv vm => ?_⟩ ?_ ha (h.trans_le (min_le_left _ _))
    · have r1 := nrm_pos hv
      have r0 : (1 : ℝ) ≤ nrm v := by exact_mod_cast r1
      have a := low (r := 4 * nrm v) (v := v) (by omega) le_rfl
      have p : 0 ≤ (J : ℝ) * GJ ρ J v := mul_nonneg (NNReal.coe_nonneg _) (I.pos v).le
      have q : (2 * ((4 * nrm v : ℕ) : ℝ) + 1) ^ 3 ≤ (9 * nrm v) ^ 3 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
      have t : 1 / 2 ≤ 8 * (9 * (nrm v : ℝ)) ^ 3 * (J * GJ ρ J v) := a.trans (by gcongr)
      rw [div_le_iff₀ (by positivity), div_le_iff₀ (by norm_num)]
      linarith
    · have := low (r := 0) (v := 0) (Nat.zero_le _) (by rw [nrm_zero])
      norm_num at this; linarith
  · push Not at Y
    obtain ⟨r, hr, hY⟩ := Y
    have rm : (r : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
    have G0 : 0 ≤ GJ ρ J 0 := ENNReal.toReal_nonneg
    have Jn : (0 : ℝ) ≤ J := J.2
    refine far I (fun R => ?_) ha (h.trans_le (min_le_right _ _))
    have s0 := sum_Y_le hρ hL (fin J) (hY.trans_lt (by norm_num))
    have s1 : chiB (GJ ρ J) R ≤ (2 * r + 1 : ℝ) ^ 4 * GJ ρ J 0 / (1 - Yf ρ J r) := by
      unfold chiB
      simp only [GJ]
      rw [← ENNReal.toReal_sum fun x _ => fin _ _]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg (by positivity) G0) (by linarith)) ((_root_.sum_le_tsum _).trans s0)
    have s2 : (2 * r + 1 : ℝ) ^ 4 * GJ ρ J 0 / (1 - Yf ρ J r) ≤ 2 * ((2 * r + 1 : ℝ) ^ 4 * GJ ρ J 0) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ (2 * r + 1 : ℝ) ^ 4 * GJ ρ J 0 := by positivity
      nlinarith
    calc (J : ℝ) * chiB (GJ ρ J) R ≤ J * (2 * ((2 * r + 1 : ℝ) ^ 4 * GJ ρ J 0)) := mul_le_mul_of_nonneg_left (s1.trans s2) Jn
      _ = 2 * (2 * r + 1 : ℝ) ^ 4 * (J * GJ ρ J 0) := by ring
      _ ≤ 2 * (8 * m + 1 : ℝ) ^ 4 * C₁ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) zero_le_two) I.up0 (mul_nonneg Jn G0) (by positivity)

/-- **The variance of a box is at least of the order of `S`.** -/
lemma box_low {G₀ : Z4 → ℝ} {J : ℝ≥0} (pos : ∀ v, 0 < G₀ v) (C3 : Mono4 G₀) (C4 : Slide G₀ cSl) {L : ℕ} (hL : 8 ≤ L) :
    1 / (4500000000000 * cSl) * (SP J (flat G₀) (1 / L)).toReal ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * ∑ x ∈ zb L, ∑ y ∈ zb L, G₀ (x - y) := by
  have cp := cSl_pos
  have l8 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have l0 : (0 : ℝ) < L := by linarith
  have J0 : (0 : ℝ) ≤ J := J.2
  set h := L / 2 with hh
  have h1 : 1 ≤ h := by omega
  have h2 : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : L ≤ 2 * h + 1)
  have h3 : (L : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : L ≤ 3 * h)
  have h4 : (h : ℝ) ≤ L := by exact_mod_cast (by omega : h ≤ L)
  have χ0 : 0 ≤ chiB G₀ h := chiB_nonneg (fun v => (pos v).le) _
  have up := ENNReal.toReal_le_of_le_ofReal (by positivity) (S0_le_chi (J := J) (by positivity : 0 < 1 / (L : ℝ)) (div_le_one_of_le₀ (by linarith) l0.le) pos cp.le C3 C4 h1
    (by rw [mul_one_div]; exact div_le_one_of_le₀ h4 l0.le))
  have low : (L : ℝ) ^ 4 * chiB G₀ h ≤ ∑ x ∈ zb L, ∑ y ∈ zb L, G₀ (x - y) := by
    have one : ∀ x ∈ zb h, chiB G₀ h ≤ ∑ y ∈ zb L, G₀ (x - y) := fun x hx => by
      have e : chiB G₀ h = ∑ y ∈ (zb h).image fun v => x - v, G₀ (x - y) := by
        rw [sum_image fun u _ v _ k => sub_right_injective k]
        exact sum_congr rfl fun v _ => by rw [sub_sub_cancel]
      rw [e]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => ?_) fun _ _ _ => (pos _).le
      refine mem_zb.2 (nrm_le.2 fun i => ?_)
      have a := nrm_le.1 (mem_zb.1 hx) i
      have b := nrm_le.1 (mem_zb.1 hv) i
      rw [Pi.sub_apply]; omega
    have s := card_nsmul_le_sum _ _ _ one
    rw [zb_card, nsmul_eq_mul] at s
    push_cast at s
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le h2 4) χ0).trans (s.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (zb_sub (by omega)) fun _ _ _ => sum_nonneg fun _ _ => (pos _).le
  have h0 : (0 : ℝ) < h := by linarith
  have q : 1 / (h : ℝ) ^ 2 ≤ 9 / (L : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ l0.le h3 2
    linarith
  calc _ ≤ 1 / (4500000000000 * cSl) * (500000000000 * cSl * (J * (chiB G₀ h / (h : ℝ) ^ 2))) := mul_le_mul_of_nonneg_left up (by positivity)
    _ = 1 / 9 * (J * chiB G₀ h) * (1 / (h : ℝ) ^ 2) := by field_simp; ring
    _ ≤ 1 / 9 * (J * chiB G₀ h) * (9 / (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left q (by positivity)
    _ = (1 / (L : ℝ)) ^ 6 * J * ((L : ℝ) ^ 4 * chiB G₀ h) := by field_simp
    _ ≤ (1 / (L : ℝ)) ^ 6 * J * ∑ x ∈ zb L, ∑ y ∈ zb L, G₀ (x - y) := mul_le_mul_of_nonneg_left low (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt J0]; ring

/-- `W/S² → 0` from the uniform bound. -/
lemma lim_of {W S : ℕ → ℝ≥0∞} (hS : ∀ᶠ n in atTop, S n ≠ 0 ∧ S n ≠ ∞) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, W n ≤ ENNReal.ofReal ε * S n ^ 2) :
    Tendsto (fun n => W n / S n ^ 2) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, δ0, hδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have d : 0 < δ := ENNReal.ofReal_pos.1 hδ.1
  filter_upwards [hS, h δ d] with n s w
  exact (ENNReal.div_le_of_le_mul w).trans hδ.2.le

variable {L : ℕ → ℕ} {J : ℕ → ℝ≥0} {k : ℕ}

/-! ### The Ising model -/

lemma GJ_ising (J : ℝ≥0) : GJ (ising 1) J = isG0 J := by ext x; unfold GJ isG0; rw [isG_SS]

lemma flat_ising (J : ℝ≥0) (a : ℝ) : flat (GJ (ising 1) J) = isG J 0 a := by
  ext x y; rw [GJ_ising, flat_is, isG_flat J a]

/-- **`W/S² → 0`** for the Ising model, for all couplings at most `J_c`. -/
theorem ising_near_triv (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (ising 1)) : Triv (fun n => 1 / (L n : ℝ)) (fun _ => 0) J := by
  have ha := inv_lim hL
  have w1 : ∀ᶠ n in atTop, 0 < 1 / (L n : ℝ) ∧ 1 / (L n : ℝ) ≤ 1 := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have l : (1 : ℝ) ≤ L n := by exact_mod_cast hn
    exact ⟨by positivity, div_le_one_of_le₀ l (by positivity)⟩
  have uU : ∀ (J : ℝ≥0) (a : ℝ), isU J 0 a = isU J 0 1 := fun J a => by
    have e : bond J 0 a = bond J 0 1 := by ext x y; exact bond_zero a x y
    ext x y z w; unfold isU; simp only [isG_flat J a, e]
  have w : Tendsto (fun n => WP (J n) (isU (J n) 0 (1 / (L n : ℝ))) (1 / (L n : ℝ)) / SP (J n) (isG (J n) 0 (1 / (L n : ℝ))) (1 / (L n : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine lim_of ?_ fun ε hε => ?_
    · filter_upwards [w1] with n hn
      exact ⟨fun e => (S_pos hn.1 hn.2 le_rfl (J0 n)).ne' (by unfold Sr; rw [e]; rfl), SP_fin hn.1 hn.2 le_rfl⟩
    · obtain ⟨a₀, a00, w⟩ := w_all hε
      have h := fun {J : ℝ≥0} {a : ℝ} => w (ising_law 1) lieb_ising fin_ising bdd_ising (fun J h x => ising_pos h x) (U := fun J => isU J 0 1)
        (fun J => by rw [flat_ising J 1]; exact bond_approx le_rfl (by norm_num)) (fun J a x y hxy => by rw [flat_ising J a]; exact bond_mono le_rfl x y hxy) (J := J) (a := a)
      filter_upwards [w1, ha.eventually_lt_const a00] with n hn h1
      have := h (J0 n) (hJ n) hn.1 h1
      rwa [flat_ising _ (1 / (L n : ℝ)), ← uU _ (1 / (L n : ℝ))] at this
  have g : ∀ᶠ n in atTop, 0 < 1 / (L n : ℝ) ∧ 1 / (L n : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ 0 < J n ∧ WP (J n) (isU (J n) 0 (1 / (L n : ℝ))) (1 / (L n : ℝ)) ≠ ∞ := by
    filter_upwards [w1, w.eventually (gt_mem_nhds one_pos)] with n hn hw
    refine ⟨hn.1, hn.2, le_rfl, J0 n, fun e => ?_⟩
    rw [e, ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top (SP_fin hn.1 hn.2 le_rfl))] at hw
    exact absurd hw (by simp)
  refine ⟨g, ?_⟩
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_pow, Sr]

lemma ising_low {J : ℝ≥0} (J0 : 0 < J) (hJ : J ≤ Jc (ising 1)) {μ : ProbabilityMeasure Conf} (hμ : IsState J 0 1 μ) {L : ℕ} (hL : 8 ≤ L) :
    1 / (4500000000000 * cSl) * Sr J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * isSig μ L := by
  have e : isSig μ L = ∑ x ∈ zb L, ∑ y ∈ zb L, GJ (ising 1) J (x - y) := by
    have i : ∀ x y : Z4, Integrable (fun σ : Conf => (σ x : ℝ) * σ y) (μ : Measure Conf) := fun x y =>
      (by fun_prop : Continuous fun σ : Conf => (σ x : ℝ) * σ y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold isSig
    simp only [sq, sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => i x y]
    refine sum_congr rfl fun y _ => ?_
    have p : 0 ≤ GJ (ising 1) J (x - y) := ENNReal.toReal_nonneg
    rw [state_two le_rfl hμ, ← flat_ising J 1, flat, ENNReal.toReal_ofReal p]
  have h := box_low (J := J) (fun v => ENNReal.toReal_pos (ising_pos J0 v).ne' (fin_ising _ _)) (fun v w h => ENNReal.toReal_mono (fin_ising _ _) (S_four (ising_law 1) h))
    (slide_le (ising_law 1) lieb_ising fin_ising bdd_ising hJ) hL
  rw [e]
  unfold Sr
  rw [← flat_ising J (1 / (L : ℝ))]
  exact h

/-- **Every scaling limit of Ising models on `ℤ⁴` with couplings `0 < J_n ≤ J_c` is Gaussian.** -/
theorem ising_near_gaussian (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (ising 1)) {μ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (J n) 0 1 (μ n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have cp := cSl_pos
  exact gauss_of hL (ising_near_triv hL J0 hJ) J0 (by positivity) (fun n hn => ising_low (J0 n) (hJ n) (hμ n) hn) hμ hc hs hn lim c

/-- **Scaling limits of Ising models with couplings `0 < J_n ≤ J_c` exist** along subsequences. -/
theorem ising_near_limits (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (ising 1)) {μ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (J n) 0 1 (μ n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Conf)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  have cp := cSl_pos
  exact limits_of hL (ising_near_triv hL J0 hJ) J0 (by positivity) (fun n hn => ising_low (J0 n) (hJ n) (hμ n) hn) hμ hc hs hn

/-! ### The `φ⁴` models -/

variable {l mu : ℝ}

lemma GJ_phi (l mu : ℝ) (J : ℝ≥0) : GJ (nphi l mu) J = Phi4.phG0 l mu J := by ext x; unfold GJ Phi4.phG0; rw [phG_SS]

lemma flat_phi (hl : 0 < l) (J : ℝ≥0) (a : ℝ) : flat (GJ (nphi l mu) J) = Phi4.phG l mu J 0 a := by
  ext x y; rw [GJ_phi, Phi4.flat_is hl, ← Phi4.phG_zero a]

/-- **`W/S² → 0`** for the `φ⁴` models, for all couplings at most `J_c`; the parameters `l_n > 0`, `μ_n` may change with `n`. -/
theorem phi_near_triv_seq {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi (l n) (mu n))) :
    Phi4.Triv l mu (fun n => 1 / (L n : ℝ)) (fun _ => 0) J := by
  have ha := inv_lim hL
  have w1 : ∀ᶠ n in atTop, 0 < 1 / (L n : ℝ) ∧ 1 / (L n : ℝ) ≤ 1 := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have l : (1 : ℝ) ≤ L n := by exact_mod_cast hn
    exact ⟨by positivity, div_le_one_of_le₀ l (by positivity)⟩
  have uU : ∀ (l mu : ℝ) (J : ℝ≥0) (a : ℝ), Phi4.phU l mu J 0 a = Phi4.phU l mu J 0 1 := fun l mu J a => by
    have e : GS.cp J 0 a = GS.cp J 0 1 := by ext x y; exact Phi4.bond_zero a x y
    ext x y z w; unfold Phi4.phU; simp only [Phi4.phG_zero a, e]
  refine Phi4.triv_of ha (w1.mono fun n hn => ⟨hl n, hn.1, le_rfl, J0 n⟩) (lim_of ?_ fun ε hε => ?_)
  · filter_upwards [w1] with n hn
    exact ⟨fun e => (Phi4.S_pos (mu := mu n) (t := 0) (hl n) hn.1 hn.2 le_rfl (J0 n)).ne' (by unfold Phi4.Sr; rw [e]; rfl), Phi4.SP_fin (hl n) hn.1 hn.2 le_rfl⟩
  · obtain ⟨a₀, a00, h⟩ := w_all hε
    filter_upwards [w1, ha.eventually_lt_const a00] with n hn h1
    have := h (nphi_law (mu := mu n) (hl n)) (lieb_phi (hl n) _) (fin_phi (hl n) _) (bdd_phi (hl n) _) (fun J h x => phi_pos (hl n) _ h x) (U := fun J => Phi4.phU (l n) (mu n) J 0 1)
      (fun J => by rw [flat_phi (hl n) J 1]; exact Phi4.phi_approx (hl n) le_rfl (by norm_num)) (fun J a x y hxy => by rw [flat_phi (hl n) J a]; exact Phi4.bond_mono (hl n) le_rfl x y hxy)
      (J0 n) (hJ n) hn.1 h1
    rwa [flat_phi (hl n) _ (1 / (L n : ℝ)), ← uU _ _ _ (1 / (L n : ℝ))] at this

/-- The case of fixed parameters. -/
theorem phi_near_triv (hl : 0 < l) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi l mu)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) (fun n => 1 / (L n : ℝ)) (fun _ => 0) J := phi_near_triv_seq (fun _ => hl) hL J0 hJ

lemma phi_low (hl : 0 < l) {J : ℝ≥0} (J0 : 0 < J) (hJ : J ≤ Jc (nphi l mu)) {μ : ProbabilityMeasure Phi4.Cfg} (hμ : Phi4.IsState l mu J 0 1 μ) {L : ℕ} (hL : 8 ≤ L) :
    1 / (4500000000000 * cSl) * Phi4.Sr l mu J 0 (1 / L) ≤ ((1 / (L : ℝ)) ^ 3 * √J) ^ 2 * phSig μ L := by
  have e : phSig μ L = ∑ x ∈ zb L, ∑ y ∈ zb L, GJ (nphi l mu) J (x - y) := by
    have i : ∀ x y : Z4, Integrable (fun σ : Phi4.Cfg => σ x * σ y) (μ : Measure Phi4.Cfg) := fun x y => by
      obtain ⟨_, m, _, k⟩ := Phi4.state_lim hμ le_rfl
      exact (k (((Phi4.loc_coord x).mono (u := {x, y}) (by simp)).mul ((Phi4.loc_coord y).mono (by simp)))).1
    unfold phSig
    simp only [sq, sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => i x y]
    refine sum_congr rfl fun y _ => ?_
    have p : 0 ≤ GJ (nphi l mu) J (x - y) := ENNReal.toReal_nonneg
    rw [Phi4.state_two le_rfl hμ, ← flat_phi hl J 1, flat, ENNReal.toReal_ofReal p]
  have h := box_low (J := J) (fun v => ENNReal.toReal_pos (phi_pos hl mu J0 v).ne' (fin_phi hl mu _ _))
    (fun v w h => ENNReal.toReal_mono (fin_phi hl mu _ _) (S_four (nphi_law (mu := mu) hl) h)) (slide_le (nphi_law (mu := mu) hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) hJ) hL
  rw [e]
  unfold Phi4.Sr
  rw [← flat_phi hl J (1 / (L : ℝ))]
  exact h

/-- **Every scaling limit of `φ⁴` models on `ℤ⁴` with couplings `0 < J_n ≤ J_c` is Gaussian**, at every strength `l > 0` of the interaction. -/
theorem phi_near_gaussian (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi l mu)) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (J n) 0 1 (μ n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have cp := cSl_pos
  exact phi_gauss_of hL (fun _ => hl) (phi_near_triv hl hL J0 hJ) J0 (by positivity) (fun n hn => phi_low hl (J0 n) (hJ n) (hμ n) hn) hμ hc hs hn lim c

/-- **Scaling limits of `φ⁴` models with couplings `0 < J_n ≤ J_c` exist** along subsequences. -/
theorem phi_near_limits (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi l mu)) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (J n) 0 1 (μ n)) {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Phi4.Cfg)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  have cp := cSl_pos
  exact phi_limits_of hL (fun _ => hl) (phi_near_triv hl hL J0 hJ) J0 (by positivity) (fun n hn => phi_low hl (J0 n) (hJ n) (hμ n) hn) hμ hc hs hn

end DSTriviality.Flat
