module

public import DSTriviality.WallBox
public import DSTriviality.SphCov

/-!
# The criterion for the half-space limit

Proof of `FlatTriviality.WallLimit` and `FlatTriviality.WallLimitPhi`: the limit is the free field with `Δ = 2` if and only if the corrections in the exact formulas vanish.

* `smear_sum`, `smear_lim`: smearing is a finite sum.
* `cov_near`: a smeared covariance changes little if a test function changes little; with it the shift by one layer between `x₃ ↦ 1 - x₃` and `x₃ ↦ -x₃` does not matter.
* `diag_small`: the terms with `x = y` vanish.
* `two_iff`: convergence of the laws is the convergence of the covariances for test functions `≥ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.S4 (ct ct_ap cut_nonneg cut_one cut_zero cut_le)
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm Mono4 chiB)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

/-! ### Smearing -/

lemma wt_ww (f : (Fin 4 → ℝ) → ℝ) (L : ℕ) (x : Site) : ((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * (x 3 / L : ℝ) = ww f (Flat.pt L x) := by
  change _ = ((x 3 / L : ℝ) ^ 3)⁻¹ * f (fun i => x i / L)
  by_cases k : (x 3 / L : ℝ) = 0
  · simp [k]
  · field_simp

section smear
variable {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h)
include hf hh

/-- One cube for two functions. -/
lemma box2 : ∃ R : ℕ, 1 ≤ R ∧ (∀ y, WW hf y ≠ 0 → ∀ i, |y i| ≤ R) ∧ ∀ y, WW hh y ≠ 0 → ∀ i, |y i| ≤ R := by
  obtain ⟨R1, h1⟩ := test_box (WW hf)
  obtain ⟨R2, h2⟩ := test_box (WW hh)
  exact ⟨max 1 (max R1 R2), le_max_left _ _, fun y hy i => (h1 y hy i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)),
    fun y hy i => (h2 y hy i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))⟩

lemma smear_sum {R L : ℕ} (h1 : ∀ y, WW hf y ≠ 0 → ∀ i, |y i| ≤ R) (h2 : ∀ y, WW hh y ≠ 0 → ∀ i, |y i| ≤ R) (hL : 0 < L) (S : ℝ) (P : Site → Site → ℝ) :
    smear S L f h P = (∑ x ∈ zb (R * L), ∑ y ∈ zb (R * L), WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * P x y) / S := by
  have o1 := pt_out h1 hL
  have o2 := pt_out h2 hL
  have e : ∀ x y : Site, (((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * (x 3 / L : ℝ)) * (((y 3 / L : ℝ) ^ 4)⁻¹ * h (fun i => y i / L) * (y 3 / L : ℝ)) * P x y
      = WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * P x y := fun x y => by rw [wt_ww f, wt_ww h]; rfl
  unfold smear
  simp only [e]
  rw [tsum_eq_sum (s := zb (R * L)) fun x hx => by simp [o1 x hx]]
  congr 1
  exact Finset.sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by rw [o2 y hy, mul_zero, zero_mul]

/-- The sums are over the half-space. -/
lemma smear_congr {L : ℕ} (hL : 0 < L) (S : ℝ) {P Q : Site → Site → ℝ} (e : ∀ x y, HS x → HS y → P x y = Q x y) : smear S L f h P = smear S L f h Q := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  rw [smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases a : WW hf (Flat.pt L x) = 0
  · simp [a]
  by_cases b : WW hh (Flat.pt L y) = 0
  · simp [b]
  rw [e x y (ww_dom hf hL x a) (ww_dom hh hL y b)]

lemma smear_add {L : ℕ} (hL : 0 < L) (S : ℝ) (P Q : Site → Site → ℝ) : smear S L f h (fun x y => P x y + Q x y) = smear S L f h P + smear S L f h Q := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  rw [smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL, ← add_div]
  simp only [mul_add, Finset.sum_add_distrib]

lemma smear_sub {L : ℕ} (hL : 0 < L) (S : ℝ) (P Q : Site → Site → ℝ) : smear S L f h (fun x y => P x y - Q x y) = smear S L f h P - smear S L f h Q := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  rw [smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL, ← sub_div]
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma smear_lim {L : ℕ} (hL : 0 < L) (S : ℝ) {P : ℕ → Site → Site → ℝ} {Q : Site → Site → ℝ} (l : ∀ x y, HS x → HS y → Tendsto (fun m => P m x y) atTop (𝓝 (Q x y))) :
    Tendsto (fun m => smear S L f h (P m)) atTop (𝓝 (smear S L f h Q)) := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  simp only [smear_sum hf hh h1 h2 hL]
  refine (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_).div_const S
  by_cases a : WW hf (Flat.pt L x) = 0
  · simp [a]
  by_cases b : WW hh (Flat.pt L y) = 0
  · simp [b]
  exact (l x y (ww_dom hf hL x a) (ww_dom hh hL y b)).const_mul _

/-- Eventually all sites are in the box. -/
lemma smear_ev {L : ℕ} (hL : 0 < L) (S : ℝ) {P Q : ℕ → Site → Site → ℝ} (e : ∀ m, ∀ x ∈ half m, ∀ y ∈ half m, P m x y = Q m x y) :
    ∀ᶠ m in atTop, smear S L f h (P m) = smear S L f h (Q m) := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  filter_upwards [eventually_ge_atTop (R * L)] with m hm
  rw [smear_sum hf hh h1 h2 hL, smear_sum hf hh h1 h2 hL]
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  by_cases a : WW hf (Flat.pt L x) = 0
  · simp [a]
  by_cases b : WW hh (Flat.pt L y) = 0
  · simp [b]
  rw [e m x (half_mem.2 ⟨(mem_zb.1 hx).trans hm, ww_dom hf hL x a⟩) y (half_mem.2 ⟨(mem_zb.1 hy).trans hm, ww_dom hh hL y b⟩)]

omit hf hh in
lemma WW_nonneg {u : (Fin 4 → ℝ) → ℝ} (hu : Inside u) (u0 : ∀ y, 0 ≤ u y) (y : Fin 4 → ℝ) : 0 ≤ WW hu y := by
  change 0 ≤ ww u y
  by_cases k : u y = 0
  · simp [ww, k]
  · have : 0 < y 3 := hu.2.2 (subset_tsupport u k)
    unfold ww; have := u0 y; positivity

lemma smear_nonneg {L : ℕ} (hL : 0 < L) {S : ℝ} (S0 : 0 ≤ S) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) {P : Site → Site → ℝ} (p : ∀ x y, 0 ≤ P x y) : 0 ≤ smear S L f h P := by
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  rw [smear_sum hf hh h1 h2 hL]
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (WW_nonneg hf f0 _) (WW_nonneg hh h0 _)) (p x y)) S0

end smear

/-! ### Covariances of the flat model -/

section cv
variable {S : Z4 → ℝ} (S0 : ∀ x, 0 ≤ S x)
include S0

lemma cov_near {L : ℕ} (hL : 0 < L) {f f' g b c : Test} {η M : ℝ} (η0 : 0 ≤ η) (hd : ∀ y, |f y - f' y| ≤ η * b y) (hg : ∀ y, |g y| ≤ M * c y) :
    |cov S L f g - cov S L f' g| ≤ η * M * cov S L b c := by
  have s0 : 0 ≤ sg S L := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => S0 _
  choose R hR using fun f : Test => test_box f
  set N := R f + R f' + R g + R b + R c with hN
  have o : ∀ (u : Test), R u ≤ N → ∀ x ∉ zb (N * L), u (Flat.pt L x) = 0 := fun u hu => pt_out (F := u) (fun y hy i => (hR u y hy i).trans (by exact_mod_cast hu)) hL
  have a1 := o f (by omega); have a2 := o f' (by omega); have a3 := o g (by omega); have a4 := o b (by omega); have a5 := o c (by omega)
  rw [cov_sum a1 a3, cov_sum a2 a3, cov_sum a4 a5, ← sub_div, abs_div, abs_of_nonneg s0, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ s0
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (S0 _)]
  calc _ ≤ (η * b (Flat.pt L x)) * (M * c (Flat.pt L y)) * S (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hd _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hd _))) (S0 _)
    _ = _ := by ring

end cv

/-- The unit vector in the direction 3. -/
def e3 : Z4 := Function.update 0 3 1

lemma mirr_flp (y : Site) : mirr y = flp y + e3 := by
  ext i
  by_cases h : i = 3
  · subst h; simp [mirr_app, flp, e3]; ring
  · simp [mirr_app, flp, e3, h]

lemma tsum_two {a b : Site → Site → ℝ} (e E : Site ≃ Site) (h : ∀ x y, a (e x) y = b x (E y)) : ∑' x, ∑' y, a x y = ∑' x, ∑' y, b x y := by
  rw [← e.tsum_eq fun x => ∑' y, a x y]
  refine tsum_congr fun x => ?_
  rw [← E.tsum_eq (b x)]
  exact tsum_congr fun y => h x y

/-- Smearing the two-point function at a mirror point: the shift by one layer goes into the test function. -/
lemma smear_mirr {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) {L : ℕ} (S : Z4 → ℝ) :
    smear (sg S L) L f h (fun x y => S (x - mirr y)) = cov S L (shift (Flat.pt L (-e3)) (WW hf)) ((WW hh).comp th) := by
  have e : ∀ x y : Site, (((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * (x 3 / L : ℝ)) * (((y 3 / L : ℝ) ^ 4)⁻¹ * h (fun i => y i / L) * (y 3 / L : ℝ)) * S (x - mirr y)
      = WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * S (x - mirr y) := fun x y => by rw [wt_ww f, wt_ww h]; rfl
  unfold smear cov
  simp only [e]
  refine congrArg (· / sg S L) ?_
  refine tsum_two (a := fun x y => WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * S (x - mirr y))
    (b := fun x y => shift (Flat.pt L (-e3)) (WW hf) (Flat.pt L x) * ((WW hh).comp th) (Flat.pt L y) * S (x - y)) (Equiv.addRight e3) ⟨flp, flp, flp_flp, flp_flp⟩ fun x y => ?_
  have a1 : shift (Flat.pt L (-e3)) (WW hf) (Flat.pt L x) = WW hf (Flat.pt L (x + e3)) := by
    change WW hf (Flat.pt L x - Flat.pt L (-e3)) = _
    congr 1; ext i; simp only [Flat.pt, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; push_cast; ring
  have a2 : ((WW hh).comp th) (Flat.pt L (flp y)) = WW hh (Flat.pt L y) := by
    change WW hh (th (Flat.pt L (flp y))) = _; rw [th_pt, flp_flp]
  change WW hf (Flat.pt L (x + e3)) * WW hh (Flat.pt L y) * S (x + e3 - mirr y) = shift (Flat.pt L (-e3)) (WW hf) (Flat.pt L x) * ((WW hh).comp th) (Flat.pt L (flp y)) * S (x - flp y)
  rw [a1, a2]
  rw [mirr_flp]; congr 2; abel

/-- Bounded by a multiple of a cutoff. -/
lemma test_ct (f : Test) : ∃ (R : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ r, R ≤ r → ∀ y, |f y| ≤ M * ct r y := by
  obtain ⟨R, hR⟩ := test_box f
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨R, M, M0, fun r hr y => ?_⟩
  by_cases k : f y = 0
  · rw [k, abs_zero, ct_ap]; exact mul_nonneg M0 (cut_nonneg _ _)
  · rw [ct_ap, cut_one ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).2 fun i => (hR y k i).trans (by exact_mod_cast hr)), mul_one]
    exact hM y

/-- The support stays away from the boundary. -/
lemma low_height {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : ∃ c : ℝ, 0 < c ∧ ∀ y, WW hf y ≠ 0 → c ≤ y 3 := by
  rcases (tsupport f).eq_empty_or_nonempty with e | ne
  · refine ⟨1, one_pos, fun y hy => absurd (ww_ts f (subset_tsupport _ hy)) ?_⟩
    rw [e]; exact Set.notMem_empty y
  · obtain ⟨p, hp, m⟩ := hf.2.1.exists_isMinOn ne (continuous_apply (3 : Fin 4)).continuousOn
    exact ⟨p 3, hf.2.2 hp, fun y hy => m (ww_ts f (subset_tsupport _ hy))⟩

section lim
variable {S : Z4 → ℝ} (S0 : ∀ x, 0 ≤ S x) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (C : ∀ f g : Test, Tendsto (fun n => cov S (L n) f g) atTop (𝓝 (freeCov f g)))
include S0 hL C

/-- The shift by one layer does not matter. -/
lemma cov_shift (f g : Test) : Tendsto (fun n => cov S (L n) (shift (Flat.pt (L n) (-e3)) f) g) atTop (𝓝 (freeCov f g)) := by
  obtain ⟨R, hR⟩ := test_box f
  obtain ⟨R', M, M0, hM⟩ := test_ct g
  set r := R + 1 + R' with hr
  set A := freeCov (ct r) (ct r) with hA
  have B := (C (ct r) (ct r)).eventually_le_const (show A < A + 1 by linarith)
  have uc := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  have small : Tendsto (fun n => ‖Flat.pt (L n) (-e3)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_one_div_atTop_nhds_zero_nat.comp hL)
    refine (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))).2 fun i => ?_
    simp only [Function.comp_apply, Flat.pt, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases h : i = 3
    · subst h; simp [e3]
    · simp [e3, h]
  suffices D : Tendsto (fun n => cov S (L n) (shift (Flat.pt (L n) (-e3)) f) g - cov S (L n) f g) atTop (𝓝 0) by
    have := D.add (C f g)
    simpa using this
  refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
  have A0 : 0 ≤ A := free_euclid.nonneg _
  set η := ε / (2 * (M + 1) * (A + 1)) with hη
  have η0 : 0 < η := div_pos ε0 (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 uc η η0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (B.and ((small.eventually_lt_const (lt_min δ0 one_pos)).and (hL.eventually_gt_atTop 0)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hn₀ n hn.le
  have b4 := b2.trans_le (min_le_right _ _)
  have b5 := b2.trans_le (min_le_left _ _)
  rw [dist_zero_right, Real.norm_eq_abs]
  have key := cov_near (S := S) S0 b3 (f := shift (Flat.pt (L n) (-e3)) f) (f' := f) (g := g) (b := ct r) (c := ct r) η0.le (fun y => ?_) (hM r (by omega))
  · refine key.trans_lt ?_
    have c0 : 0 ≤ cov S (L n) (ct r) (ct r) := by
      obtain ⟨V, hV⟩ := supp (by omega : 1 ≤ L n) (ct r)
      rw [cov_sum hV hV]
      exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)) (S0 _)) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => S0 _)
    calc η * M * cov S (L n) (ct r) (ct r) ≤ η * (M + 1) * (A + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hη]; field_simp
      _ < ε := by linarith
  · change |f (y - Flat.pt (L n) (-e3)) - f y| ≤ _
    by_cases k : ‖y‖ ≤ r
    · rw [ct_ap, cut_one k, mul_one, ← Real.dist_eq]
      refine (hδ ?_).le
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact b5
    · have z : ∀ u, (R : ℝ) < ‖u‖ → f u = 0 := fun u hu => by
        by_contra q
        exact not_le.2 hu ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 (hR u q))
      have rr : (R : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : R + 1 ≤ r)
      rw [z y (by linarith), z (y - Flat.pt (L n) (-e3)) (by linarith [norm_sub_norm_le y (Flat.pt (L n) (-e3))]), sub_self, abs_zero, ct_ap]
      exact mul_nonneg η0.le (cut_nonneg _ _)

/-- The terms on the diagonal, if they are at most `S` at the mirror point. -/
lemma diag_small (m4 : Mono4 S) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : Site → ℝ, (∀ x, HS x → |P x| ≤ S (x - mirr x)) → |smear (sg S (L n)) (L n) f h (fun x y => if x = y then P x else 0)| ≤ ε := by
  obtain ⟨R0, -, h1, h2⟩ := box2 hf hh
  obtain ⟨R1, M1, m1, b1⟩ := test_ct (WW hf)
  obtain ⟨R2, M2, m2, b2⟩ := test_ct (WW hh)
  obtain ⟨c, c0, hc⟩ := low_height hf
  set r := R0 + 1 + R1 + R2 with hr
  set A := freeCov (ct r) (ct r) with hA
  have A0 : 0 ≤ A := free_euclid.nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt (M1 * M2 * (A + 1) / ε)
  have LR : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  filter_upwards [(C (ct r) (ct r)).eventually_le_const (show A < A + 1 by linarith), hL.eventually_ge_atTop (k + 1), LR.eventually_ge_atTop ((2 * k + 1) / c)] with n e1 e2 e3' P hP
  have L0 : 0 < L n := by omega
  have l0 : (0 : ℝ) < L n := by exact_mod_cast L0
  rw [div_le_iff₀ c0] at e3'
  have s0 : 0 ≤ sg S (L n) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => S0 _
  have K0 : (0 : ℝ) < (2 * k + 1) ^ 4 := by positivity
  rw [smear_sum hf hh h1 h2 L0, abs_div, abs_of_nonneg s0]
  have ctz : ∀ x ∉ zb ((r + 1) * L n), ct r (Flat.pt (L n) x) = 0 := pt_out (F := ct r) (fun y hy i => by
    by_contra q
    refine hy ?_
    rw [ct_ap]
    exact cut_zero ((by push_cast at q; exact not_le.1 q : (r : ℝ) + 1 < |y i|).trans_le (norm_le_pi_norm y i))) L0
  have ct1 : ∀ x ∈ zb (r * L n), ct r (Flat.pt (L n) x) = 1 := fun x hx => by
    rw [ct_ap]
    refine cut_one ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).2 fun i => ?_)
    rw [Flat.pt, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ l0]
    have := nrm_le.1 (mem_zb.1 hx) i
    have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast this
  have cv := cov_sum (S := S) (L := L n) ctz ctz
  set V := zb ((r + 1) * L n) with hV
  have n0 : ∀ x y, 0 ≤ ct r (Flat.pt (L n) x) * ct r (Flat.pt (L n) y) * S (x - y) := fun x y => mul_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)) (S0 _)
  have sub : zb (R0 * L n) ⊆ V := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans (Nat.mul_le_mul_right _ (by omega)))
  have row : ∀ x ∈ zb (R0 * L n), |∑ y ∈ zb (R0 * L n), WW hf (Flat.pt (L n) x) * WW hh (Flat.pt (L n) y) * (if x = y then P x else 0)|
      ≤ M1 * M2 / (2 * k + 1) ^ 4 * ∑ y ∈ V, ct r (Flat.pt (L n) x) * ct r (Flat.pt (L n) y) * S (x - y) := fun x hx => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hx, if_true]
    have R : 0 ≤ M1 * M2 / (2 * k + 1) ^ 4 * ∑ y ∈ V, ct r (Flat.pt (L n) x) * ct r (Flat.pt (L n) y) * S (x - y) := mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => n0 x y)
    by_cases a : WW hf (Flat.pt (L n) x) = 0
    · rw [a, zero_mul, zero_mul, abs_zero]; exact R
    have x3 := hc _ a
    have hx3 : HS x := ww_dom hf L0 x a
    change c ≤ (x 3 : ℝ) / L n at x3
    rw [le_div_iff₀ l0] at x3
    have x3' : (2 * k + 1 : ℤ) ≤ x 3 := by exact_mod_cast (show (2 * k + 1 : ℝ) ≤ x 3 by nlinarith)
    have far : 4 * k ≤ nrm (x - mirr x) := by
      refine le_trans ?_ (le_nrm (x - mirr x) 3)
      simp only [Pi.sub_apply, mirr_app, ite_true]; omega
    have g := chi_ge m4 far
    have g2 : chiB S k ≤ ∑ y ∈ V, ct r (Flat.pt (L n) x) * ct r (Flat.pt (L n) y) * S (x - y) := by
      calc chiB S k = ∑ y ∈ (zb k).image fun z => x - z, S (x - y) := by
            rw [Finset.sum_image fun a _ b _ h => by simpa using h]
            exact Finset.sum_congr rfl fun z _ => by rw [sub_sub_cancel]
        _ = ∑ y ∈ (zb k).image fun z => x - z, ct r (Flat.pt (L n) x) * ct r (Flat.pt (L n) y) * S (x - y) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
            have q1 := mem_zb.1 hx
            have q2 := mem_zb.1 hz
            have q3 := Current.nrm_sub_le x z
            have q4 : R0 * L n + L n ≤ r * L n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rw [ct1 x (mem_zb.2 (by omega)), ct1 _ (mem_zb.2 (by omega)), one_mul, one_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
            have q1 := mem_zb.1 hx
            have q2 := mem_zb.1 hz
            have q3 := Current.nrm_sub_le x z
            have q4 : R0 * L n + L n ≤ (r + 1) * L n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            exact mem_zb.2 (by omega)) fun y _ _ => n0 x y
    have f1 : |WW hf (Flat.pt (L n) x)| ≤ M1 := (b1 r (by omega) _).trans (mul_le_of_le_one_right m1 (cut_le _ _))
    have f2 : |WW hh (Flat.pt (L n) x)| ≤ M2 := (b2 r (by omega) _).trans (mul_le_of_le_one_right m2 (cut_le _ _))
    rw [abs_mul, abs_mul]
    calc _ ≤ M1 * M2 * S (x - mirr x) := mul_le_mul (mul_le_mul f1 f2 (abs_nonneg _) m1) (hP x hx3) (abs_nonneg _) (by positivity)
      _ = M1 * M2 / (2 * k + 1) ^ 4 * ((2 * k + 1) ^ 4 * S (x - mirr x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (g.trans g2) (by positivity)
  have all := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum row)
  rw [← Finset.mul_sum] at all
  have all2 := all.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => Finset.sum_nonneg fun y _ => n0 x y) (by positivity : 0 ≤ M1 * M2 / (2 * k + 1 : ℝ) ^ 4))
  refine (div_le_div_of_nonneg_right all2 s0).trans ?_
  rw [mul_div_assoc, ← cv]
  have k1 : (k : ℝ) ≤ (2 * k + 1) ^ 4 := by
    have : (1 : ℝ) ≤ 2 * k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) ≤ 2 * k + 1).trans (le_self_pow₀ this (by norm_num))
  rw [div_lt_iff₀ ε0] at hk
  calc _ ≤ M1 * M2 / (2 * k + 1) ^ 4 * (A + 1) := mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = M1 * M2 * (A + 1) / (2 * k + 1) ^ 4 := by ring
    _ ≤ ε := by rw [div_le_iff₀ K0]; nlinarith

end lim

/-! ### Combinations of test functions -/

lemma inside_comb {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (c : ℝ) : Inside fun y => f y + c * h y := by
  refine ⟨hf.1.add (continuous_const.mul hh.1), hf.2.1.add hh.2.1.mul_left, ?_⟩
  refine (tsupport_add f fun y => c * h y).trans (Set.union_subset hf.2.2 ((closure_mono fun y hy => ?_).trans hh.2.2))
  exact right_ne_zero_of_mul hy

lemma inside_parts {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : Inside (fun y => max (f y) 0) ∧ Inside (fun y => max (-f y) 0) ∧ (∀ y, 0 ≤ max (f y) 0) ∧ (∀ y, 0 ≤ max (-f y) 0) ∧
    f = fun y => max (f y) 0 + -1 * max (-f y) 0 := by
  have s : ∀ u : (Fin 4 → ℝ) → ℝ, Continuous u → (∀ y, f y = 0 → u y = 0) → Inside u := fun u hu z =>
    have t : tsupport u ⊆ tsupport f := closure_mono fun y hy k => hy (z y k)
    ⟨hu, hf.2.1.mono' ((subset_tsupport _).trans t), t.trans hf.2.2⟩
  refine ⟨s _ (hf.1.max continuous_const) fun y h => by simp [h], s _ (hf.1.neg.max continuous_const) fun y h => by simp [h], fun _ => le_max_right _ _, fun _ => le_max_right _ _, funext fun y => ?_⟩
  rcases le_total 0 (f y) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The covariance with `Δ = 2` is bilinear. -/
lemma green_comb {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (c : ℝ) :
    covH green2 (fun y => f y + c * h y) (fun y => f y + c * h y) = covH green2 f f + 2 * c * covH green2 f h + c ^ 2 * covH green2 h h := by
  have E := free_euclid
  have r : ∀ {u v : (Fin 4 → ℝ) → ℝ} (hu : Inside u) (hv : Inside v), covH green2 u v = freeCov (WW hu) (WW hv) - freeCov (WW hu) ((WW hv).comp FlatTriviality.th) := fun hu hv => by
    obtain ⟨-, a, b, c⟩ := fc_image hu hv
    rw [a, b, c]; ring
  have w : WW (inside_comb hf hh c) = WW hf + c • WW hh := by
    ext y; change ww (fun y => f y + c * h y) y = ww f y + c * ww h y; unfold ww; ring
  have wt : (WW hf + c • WW hh).comp FlatTriviality.th = (WW hf).comp FlatTriviality.th + c • (WW hh).comp FlatTriviality.th := rfl
  have ar : ∀ f g h, freeCov f (g + h) = freeCov f g + freeCov f h := fun f g h => by rw [E.symm, E.add, E.symm g, E.symm h]
  have sr : ∀ (c : ℝ) f g, freeCov f (c • g) = c * freeCov f g := fun c f g => by rw [E.symm, E.smul, E.symm g]
  have cu : ∀ f g : Test, freeCov (f.comp FlatTriviality.th) (g.comp FlatTriviality.th) = freeCov f g := fun f g => E.cube 1 _ f g
  have cc : ∀ f : Test, (f.comp FlatTriviality.th).comp FlatTriviality.th = f := fun f => by ext y; change f (FlatTriviality.th (FlatTriviality.th y)) = f y; rw [th_th']
  have cv : freeCov (WW hh) ((WW hf).comp FlatTriviality.th) = freeCov (WW hf) ((WW hh).comp FlatTriviality.th) := by rw [← cu, cc, E.symm]
  rw [r (inside_comb hf hh c) (inside_comb hf hh c), r hf hf, r hf hh, r hh hh, w, wt]
  simp only [E.add, ar, E.smul, sr, cv, E.symm (WW hh) (WW hf)]
  ring

/-! ### The `φ⁴` measure and its normalisation -/

lemma law_phi_spin {l : ℝ} (hl : 0 < l) (b : ℝ) : Spin.Law (phiSpin l b) := by
  obtain ⟨c, c0, c1, e⟩ := nphi_eq hl b
  have L := GS.nphi_law (mu := 2 * b) hl
  have e' : phiSpin l b = c⁻¹ • GS.nphi l (2 * b) := by rw [e, smul_smul, ENNReal.inv_mul_cancel c0 c1, one_smul]
  have ci : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 c0
  have := L.fin
  have hne : c⁻¹ • GS.nphi l (2 * b) ≠ 0 := fun h => L.ne (by rw [e, e', h, smul_zero])
  rw [e']
  exact ⟨Measure.smul_finite _ ci, hne, L.even.smul_measure _, fun k => (L.gauss k).smul_measure ci⟩

lemma boxD_phi {l : ℝ} (hl : 0 < l) (b J : ℝ) (m : ℕ) (x y : Site) : boxD (GS.nphi l (2 * b)) J m x y = boxD (phiSpin l b) J m x y := by
  obtain ⟨c, c0, c1, e⟩ := nphi_eq hl b
  have := (GS.nphi_law (mu := 2 * b) hl).fin
  rw [e] at this
  have := (law_phi_spin hl b).fin
  have q : ∀ V x y, Spin.gV (GS.nphi l (2 * b)) (fl J.toNNReal) V x y = Spin.gV (phiSpin l b) (fl J.toNNReal) V x y := fun V x y => by
    unfold Spin.gV Spin.G Spin.ev
    rw [e]
    unfold Spin.free
    rw [pi_smul' (phiSpin l b)]
    simp only [integral_smul_measure, smul_eq_mul]
    simp only [mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.2 ⟨pow_ne_zero (Fintype.card V) c0, ENNReal.pow_ne_top c1⟩)]
  unfold boxD
  rw [q, q, q]

/-! ### The model on the half-space -/

/-- The infinite-volume two-point function of the half-space with the flat couplings. -/
noncomputable def Gh (ρ : Measure ℝ) (J : ℝ≥0) (x y : Site) : ℝ := ⨆ m, Spin.gV ρ (fl J) (half m) x y

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)
include g g2

lemma half_lim (J : ℝ≥0) (x y : Site) : Tendsto (fun m => Spin.gV ρ' (fl J) (half m) x y) atTop (𝓝 (Gh ρ' J x y)) := by
  have N := g.nice
  refine tendsto_atTop_ciSup (fun m n h => Spin.gV_mono N.law fl_nonneg (fun z hz => half_mem.2 ⟨(half_mem.1 hz).1.trans h, (half_mem.1 hz).2⟩) x y) ⟨GJ ρ' J (x - y), ?_⟩
  rintro _ ⟨m, rfl⟩
  exact gV_le_lim N.law (g2.fin J) _ x y

lemma sym_lim (J : ℝ≥0) (x y : Site) : Tendsto (fun m => Spin.gV ρ' (fl J) (sym m) x y) atTop (𝓝 (GJ ρ' J (x - y))) :=
  (tendsto_add_atTop_iff_nat 1).1 (gV_lim g.nice.law (g2.fin J) (V := fun m => sym (m + 1)) (fun m => zb_sym le_rfl) x y)

/-- The limit of the difference as the box grows. -/
lemma boxD_lim (J : ℝ) (x y : Site) : Tendsto (fun m => boxD ρ' J m x y) atTop (𝓝 (Gh ρ' J.toNNReal x y - (GJ ρ' J.toNNReal (x - y) - GJ ρ' J.toNNReal (x - mirr y)))) :=
  (half_lim g g2 _ x y).sub ((sym_lim g g2 _ x y).sub (sym_lim g g2 _ x (mirr y)))

lemma sig_sg {J : ℝ} (hJ : AtMostCritical ρ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (L : ℕ) : Sig μ L = sg (GJ ρ' J.toNNReal) L := by
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  have lμ : IsLim N.law (fl J.toNNReal) (fun _ => True) μ := by
    obtain ⟨m, hm, st⟩ := hμ
    refine ⟨_, exh_cube hm, (lim_iff N g.same).2 fun F => ?_⟩
    simpa only [flat_K ρ hJ.1.le] using st F
  have := flat_two2 N (g2.fin _) hM lμ (zb L) (fun _ => 1) fun _ => 1
  simp only [one_mul] at this
  rw [sg, ← this]
  unfold Sig lin
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [one_mul, sq]; rfl

include hK

/-- Second moments of the smeared fields. -/
lemma half_cov {J : ℝ} (hJ : AtMostCritical ρ J) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) {L : ℕ} (hL : 0 < L) {S : ℝ} (S0 : 0 ≤ S)
    {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) :
    Integrable (fun φ => TA S L f φ * TA S L h φ) (σ : Measure (Site → ℝ)) ∧
    ∫ φ, TA S L f φ * TA S L h φ ∂(σ : Measure (Site → ℝ)) = smear S L f h (Gh ρ' J.toNNReal) := by
  classical
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  have hk : ∀ x y, HS x → HS y → K J (-2) x y = fl J.toNNReal x y := fun x y => hK J x y hJ.1.le
  have H : Below J.toNNReal (K J (-2)) HS := ⟨fun x y hx hy _ => by rw [hk x y hx hy]; exact fl_nonneg _ _, fun x y hx hy => (hk x y hx hy).le, fun x y hx hy => by rw [hk x y hx hy, hk y x hy hx]; exact fl_symm _ _⟩
  obtain ⟨m, hm, st⟩ := hσ
  have hV := exh_half hm
  have l := (lim_iff N g.same).2 st
  obtain ⟨R, -, h1, h2⟩ := box2 hf hh
  set s : Finset Z4 := {x ∈ zb (R * L) | HS x} with hs
  have l1 := TT_lin h1 hL (ww_dom hf hL) S
  have l2 := TT_lin h2 hL (ww_dom hh hL) S
  have e : (fun φ : Site → ℝ => TA S L f φ * TA S L h φ) = fun φ => lin s (fun x => 1 / √S * ww f fun i => x i / L) φ * lin s (fun x => 1 / √S * ww h fun i => x i / L) φ := by
    ext φ
    rw [TA_TT hf, TA_TT hh]
    exact congrArg₂ (· * ·) (congrFun l1 φ) (congrFun l2 φ)
  obtain ⟨i, t⟩ := lim_loc N H hM hV l ((lin_loc s fun x => 1 / √S * ww f fun i => x i / L).mul (lin_loc s fun x => 1 / √S * ww h fun i => x i / L))
  rw [e]
  refine ⟨i, tendsto_nhds_unique t ?_⟩
  have a := (smear_lim hf hh hL S fun x y _ _ => half_lim g g2 J.toNNReal x y).comp hm
  refine a.congr' ?_
  filter_upwards [hV.sub (s := s) fun x hx => (Finset.mem_filter.1 hx).2] with i hi
  rw [law_two2 N.law _ _ hi, Function.comp_apply, smear_sum hf hh h1 h2 hL, Finset.sum_div, hs, Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have ek : Spin.gV ρ' (K J (-2)) (half (m i)) x y = Spin.gV ρ' (fl J.toNNReal) (half (m i)) x y := by
        unfold Spin.gV
        have : (fun a b : half (m i) => K J (-2) a b) = fun a b : half (m i) => fl J.toNNReal a b := by ext a b; exact hk _ _ (hV.1 i a a.2) (hV.1 i b b.2)
        rw [this]
      rw [ek]
      have : ∀ p q r : ℝ, 1 / √S * p * (1 / √S * q) * r = p * q * r / S := fun p q r => by
        have : 1 / √S * p * (1 / √S * q) * r = p * q * r / (√S * √S) := by ring
        rw [this, Real.mul_self_sqrt S0]
      rw [this]; rfl
    · intro y _ hy
      exact ww_dom hh hL y (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
  · intro x _ hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ww_dom hf hL x (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))

/-- The covariances converge to those of the field with `Δ = 2` if and only if the difference in the exact formulas vanishes. -/
lemma cov_iff {J : ℝ} (hJ : AtMostCritical ρ J) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (C : ∀ f g : Test, Tendsto (fun n => cov (GJ ρ' J.toNNReal) (L n) f g) atTop (𝓝 (freeCov f g)))
    {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ J (μ n)) (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n)) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covH green2 f h)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ m in atTop, |smear (Sig (μ n) (L n)) (L n) f h (boxD ρ' J m)| ≤ ε := by
  set S := GJ ρ' J.toNNReal with hS
  have S0 : ∀ x, 0 ≤ S x := fun _ => ENNReal.toReal_nonneg
  have sn : ∀ L, 0 ≤ sg S L := fun L => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => S0 _
  simp only [fun n => sig_sg g g2 hJ (hμ n) (L n)]
  have a := C (WW hf) (WW hh)
  have b := cov_shift S0 hL C (WW hf) ((WW hh).comp th)
  obtain ⟨-, e1, e2, e3⟩ := fc_image hf hh
  have c := a.sub b
  rw [e1, e2, e3, show (covH green1 f h + covH green2 f h) / 2 - (covH green1 f h - covH green2 f h) / 2 = covH green2 f h by ring] at c
  -- the limit in the box
  set d : ℕ → ℝ := fun n => smear (sg S (L n)) (L n) f h (fun x y => Gh ρ' J.toNNReal x y - (S (x - y) - S (x - mirr y))) with hd
  have lm : ∀ᶠ n in atTop, Tendsto (fun m => smear (sg S (L n)) (L n) f h (boxD ρ' J m)) atTop (𝓝 (d n)) :=
    (hL.eventually_gt_atTop 0).mono fun n hn => smear_lim hf hh hn _ fun x y _ _ => boxD_lim g g2 J x y
  have de : ∀ᶠ n in atTop, ∫ φ, TA (sg S (L n)) (L n) f φ * TA (sg S (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ))
      = d n + (cov S (L n) (WW hf) (WW hh) - cov S (L n) (shift (Flat.pt (L n) (-FlatTriviality.e3)) (WW hf)) ((WW hh).comp th)) := (hL.eventually_gt_atTop 0).mono fun n hn => by
    rw [(half_cov g g2 hK hJ (hσ n) hn (sn _) hf hh).2, hd]
    simp only []
    rw [smear_sub hf hh hn, smear_sub hf hh hn, smear_mirr hf hh S]
    have : smear (sg S (L n)) (L n) f h (fun x y => S (x - y)) = cov S (L n) (WW hf) (WW hh) := by
      obtain ⟨R, -, h1, h2⟩ := box2 hf hh
      rw [smear_sum hf hh h1 h2 hn, cov_sum (pt_out h1 hn) (pt_out h2 hn)]
    rw [this]; ring
  have main : Tendsto (fun n => ∫ φ, TA (sg S (L n)) (L n) f φ * TA (sg S (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covH green2 f h)) ↔ Tendsto d atTop (𝓝 0) := by
    constructor
    · intro t
      have := t.sub c
      rw [sub_self] at this
      exact this.congr' (de.mono fun n hn => by rw [hn]; ring)
    · intro t
      have := t.add c
      rw [zero_add] at this
      exact this.congr' (de.mono fun n hn => hn.symm)
  rw [main]
  constructor
  · intro t ε ε0
    have t' := t.abs
    rw [abs_zero] at t'
    filter_upwards [t'.eventually_lt_const ε0, lm] with n h1 h2
    exact (h2.abs.eventually_lt_const h1).mono fun m hm => hm.le
  · intro H
    refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
    obtain ⟨n₀, h0⟩ := eventually_atTop.1 ((H (ε / 2) (half_pos ε0)).and lm)
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := h0 n hn.le
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (le_of_tendsto h2.abs h1).trans_lt (half_lt_self ε0)

/-- The convergence of the laws is the convergence of the covariances for test functions `≥ 0`. -/
lemma two_iff {J : ℝ} (hJ : AtMostCritical ρ J) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (near : AdsNear ρ K)
    {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ J (μ n)) (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n)) :
    LimitTwo μ σ L ↔ ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) →
      Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covH green2 f h)) := by
  have Sn : ∀ n, 0 ≤ Sig (μ n) (L n) := fun n => integral_nonneg fun _ => sq_nonneg _
  set B : ℕ → ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ) → ℝ := fun n f h => ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ)) with hB
  have sB : Seq ρ K (fun _ => J) (fun _ => -2) L μ σ := ⟨fun _ => hJ, fun _ => le_rfl, hL, hμ, hσ⟩
  -- one test function
  have one : ∀ f, Inside f → (Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green2 f f) / 2))) ↔
      Tendsto (fun n => B n f f) atTop (𝓝 (covH green2 f f))) := fun f hf => by
    have k := (near _ _ _ _ _ sB f hf).2
    have q : ∀ n, ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) = B n f f := fun n => by simp only [hB, sq]
    simp only [q] at k
    constructor
    · intro t
      have a := t.sub k
      simp only [sub_sub_cancel, sub_zero] at a
      have b := (Complex.continuous_re.tendsto _).comp a
      simp only [Function.comp_def, Complex.ofReal_re] at b
      have c := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp b
      simp only [Function.comp_def, Real.log_exp] at c
      have d := c.const_mul (-2)
      refine (d.congr fun n => by ring).trans (le_of_eq ?_)
      congr 1; ring
    · intro t
      have a : Tendsto (fun n => ((Real.exp (-(B n f f) / 2) : ℝ) : ℂ)) atTop (𝓝 ((Real.exp (-(covH green2 f f) / 2) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((t.neg).div_const 2))
      have := k.add a
      simpa using this
  -- bilinear in the test functions
  have expB : ∀ c : ℝ, ∀ f h, Inside f → Inside h → ∀ᶠ n in atTop, B n (fun y => f y + c * h y) (fun y => f y + c * h y) = B n f f + 2 * c * B n f h + c ^ 2 * B n h h := fun c f h hf hh => by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have i1 := (half_cov g g2 hK hJ (hσ n) hn (Sn n) hf hf).1
    have i2 := (half_cov g g2 hK hJ (hσ n) hn (Sn n) hf hh).1
    have i3 := (half_cov g g2 hK hJ (hσ n) hn (Sn n) hh hh).1
    have ad : ∀ φ, TA (Sig (μ n) (L n)) (L n) (fun y => f y + c * h y) φ = TA (Sig (μ n) (L n)) (L n) f φ + c * TA (Sig (μ n) (L n)) (L n) h φ := fun φ => by
      have t := TT_sum (F := ![ww f, ww h]) (by intro i; fin_cases i; exacts [ww_supp hf, ww_supp hh]) hn (Sig (μ n) (L n)) ![1, c] φ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at t
      rw [TA_TT hf, TA_TT hh, ← t, TA_TT (inside_comb hf hh c)]
      congr 1; ext y; unfold ww; ring
    simp only [hB, ad]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine Eq.trans ?_ (integral_add (i1.add (i2.const_mul (2 * c))) (i3.const_mul (c ^ 2)))
    exact integral_congr_ae (ae_of_all _ fun φ => by simp only [Pi.add_apply]; ring)
  have expG := fun (c : ℝ) f h (hf : Inside f) (hh : Inside h) => green_comb hf hh c
  have pol : ∀ c : ℝ, ∀ f h, Inside f → Inside h → Tendsto (fun n => B n f f) atTop (𝓝 (covH green2 f f)) → Tendsto (fun n => B n h h) atTop (𝓝 (covH green2 h h)) →
      Tendsto (fun n => B n f h) atTop (𝓝 (covH green2 f h)) → Tendsto (fun n => B n (fun y => f y + c * h y) (fun y => f y + c * h y)) atTop (𝓝 (covH green2 (fun y => f y + c * h y) fun y => f y + c * h y)) :=
    fun c f h hf hh a b d => by
      rw [expG c f h hf hh]
      exact ((a.add (d.const_mul (2 * c))).add (b.const_mul (c ^ 2))).congr' ((expB c f h hf hh).mono fun n hn => hn.symm)
  constructor
  · intro H f h hf hh _ _
    have a := (one f hf).1 (H f hf)
    have b := (one h hh).1 (H h hh)
    have c := (one _ (inside_comb hf hh 1)).1 (H _ (inside_comb hf hh 1))
    rw [expG 1 f h hf hh] at c
    have d := ((c.sub a).sub b).const_mul (1 / 2)
    rw [show 1 / 2 * (covH green2 f f + 2 * 1 * covH green2 f h + 1 ^ 2 * covH green2 h h - covH green2 f f - covH green2 h h) = covH green2 f h by ring] at d
    exact d.congr' ((expB 1 f h hf hh).mono fun n hn => by rw [hn]; ring)
  · intro H f hf
    obtain ⟨hp, hq, p0, q0, e⟩ := inside_parts hf
    rw [one f hf]
    have := pol (-1) _ _ hp hq (H _ _ hp hp p0 p0) (H _ _ hq hq q0 q0) (H _ _ hp hq p0 q0)
    rw [e]; exact this

end main

/-! ### The two theorems -/

theorem limit_iff {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y) (near : AdsNear ρ K)
    {J : ℝ} (hJ : AtMostCritical ρ J) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (C : ∀ f g : Test, Tendsto (fun n => cov (GJ ρ' J.toNNReal) (L n) f g) atTop (𝓝 (freeCov f g)))
    {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ J (μ n)) (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n)) :
    LimitTwo μ σ L ↔ Small μ L (boxD ρ' J) := by
  rw [two_iff g g2 hK hJ hL near hμ hσ]
  unfold Small
  exact forall_congr' fun f => forall_congr' fun h => forall_congr' fun hf => forall_congr' fun hh => forall_congr' fun _ => forall_congr' fun _ => cov_iff g g2 hK hJ hL C hμ hσ hf hh

lemma small_congr {μ : ℕ → ProbabilityMeasure (Site → ℝ)} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {P Q : ℕ → Site → Site → ℝ} (e : ∀ m, ∀ x ∈ half m, ∀ y ∈ half m, P m x y = Q m x y) :
    Small μ L P ↔ Small μ L Q := by
  have one : ∀ {P Q : ℕ → Site → Site → ℝ}, (∀ m, ∀ x ∈ half m, ∀ y ∈ half m, P m x y = Q m x y) → Small μ L P → Small μ L Q := fun {P Q} e H f h hf hh f0 h0 ε ε0 => by
    filter_upwards [H f h hf hh f0 h0 ε ε0, hL.eventually_gt_atTop 0] with n h1 h2
    filter_upwards [h1, smear_ev hf hh h2 (Sig (μ n) (L n)) e] with m k1 k2
    rw [← k2]; exact k1
  exact ⟨one e, one fun m x hx y hy => (e m x hx y hy).symm⟩

/-- **The criterion for Ising spins.** -/
theorem wall_limit : WallLimit := by
  obtain ⟨E, d, C⟩ := cov_ising
  refine ⟨E, d, fun J hJ L hL hE μ σ hμ hσ nx hn => ?_⟩
  have C := C J hJ L hL hE
  have J0 : 0 ≤ J := hJ.1.1.le
  rw [limit_iff good_ising good2_ising flat_isingK ads_ising.2.1 hJ.1 hL C hμ hσ]
  set S := GJ (Spin.ising 1) J.toNNReal with hS
  have S0 : ∀ x, 0 ≤ S x := fun _ => ENNReal.toReal_nonneg
  obtain ⟨_, _, _, low⟩ := good2_ising.low
  have m4 := (low J hJ.1).four
  have Sn : ∀ n, 0 ≤ Sig (μ n) (L n) := fun n => integral_nonneg fun _ => sq_nonneg _
  have AB := fun m x y => boxAB_nonneg (J := J) hn m x y
  -- the terms on the diagonal
  have dg : ∀ m x, HS x → |if x ∈ half m then boxD (Spin.ising 1) J m x x else 0| ≤ S (x - mirr x) := fun m x _ => by
    split_ifs with h
    · have e : boxD (Spin.ising 1) J m x x = Spin.gV (Spin.ising 1) (fl J.toNNReal) (sym m) x (mirr x) := by
        unfold boxD; rw [ising_one _ _ h, ising_one (sym m) _ (Finset.mem_union_left _ h)]; ring
      rw [e, abs_of_nonneg (Spin.gV_nonneg (Spin.ising_law 1) fl_nonneg _ _ _)]
      exact gV_le_lim (Spin.ising_law 1) (good2_ising.fin _) _ _ _
    · rw [abs_zero]; exact S0 _
  -- the decomposition
  have dec : ∀ f h, Inside f → Inside h → ∀ n, 0 < L n → ∀ᶠ m in atTop, smear (Sig (μ n) (L n)) (L n) f h (boxD (Spin.ising 1) J m)
      = smear (Sig (μ n) (L n)) (L n) f h (boxA nx J m) + smear (Sig (μ n) (L n)) (L n) f h (boxB nx J m)
        + smear (Sig (μ n) (L n)) (L n) f h (fun x y => if x = y then (if x ∈ half m then boxD (Spin.ising 1) J m x x else 0) else 0) := fun f h hf hh n Ln => by
    refine (smear_ev hf hh Ln (Sig (μ n) (L n)) (P := boxD (Spin.ising 1) J)
      (Q := fun m x y => (boxA nx J m x y + boxB nx J m x y) + if x = y then (if x ∈ half m then boxD (Spin.ising 1) J m x x else 0) else 0) fun m x hx y hy => ?_).mono fun m hm => ?_
    · by_cases e : x = y
      · subst e
        have : boxA nx J m x x = 0 ∧ boxB nx J m x x = 0 := by constructor <;> simp [boxA, boxB]
        simp only [this.1, this.2, if_true, hx, add_zero, zero_add]
      · simp only [e, if_false, add_zero]
        exact (boxAB J0 hn hx hy e).symm
    · rw [hm, smear_add hf hh Ln _ (fun x y => boxA nx J m x y + boxB nx J m x y), smear_add hf hh Ln]
  have ds : ∀ f h, Inside f → Inside h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m, |smear (Sig (μ n) (L n)) (L n) f h (fun x y => if x = y then (if x ∈ half m then boxD (Spin.ising 1) J m x x else 0) else 0)| ≤ ε :=
    fun f h hf hh ε ε0 => (diag_small S0 hL C m4 hf hh ε0).mono fun n hn m => by
      rw [sig_sg good_ising good2_ising hJ.1 (hμ n)]
      exact hn _ (dg m)
  constructor
  · intro H
    have both : ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ m in atTop,
        |smear (Sig (μ n) (L n)) (L n) f h (boxA nx J m)| ≤ ε ∧ |smear (Sig (μ n) (L n)) (L n) f h (boxB nx J m)| ≤ ε := fun f h hf hh f0 h0 ε ε0 => by
      filter_upwards [H f h hf hh f0 h0 (ε / 2) (half_pos ε0), ds f h hf hh (ε / 2) (half_pos ε0), hL.eventually_gt_atTop 0] with n h1 h2 h3
      filter_upwards [h1, dec f h hf hh n h3] with m k1 k2
      have a := smear_nonneg hf hh h3 (Sn n) f0 h0 fun x y => (AB m x y).1
      have b := smear_nonneg hf hh h3 (Sn n) f0 h0 fun x y => (AB m x y).2
      have c := (abs_le.1 (h2 m)).1
      have d := (abs_le.1 k1).2
      rw [abs_of_nonneg a, abs_of_nonneg b]
      constructor <;> linarith
    exact ⟨fun f h hf hh f0 h0 ε ε0 => (both f h hf hh f0 h0 ε ε0).mono fun n hn => hn.mono fun m hm => hm.1,
      fun f h hf hh f0 h0 ε ε0 => (both f h hf hh f0 h0 ε ε0).mono fun n hn => hn.mono fun m hm => hm.2⟩
  · rintro ⟨HA, HB⟩ f h hf hh f0 h0 ε ε0
    filter_upwards [HA f h hf hh f0 h0 (ε / 3) (by positivity), HB f h hf hh f0 h0 (ε / 3) (by positivity), ds f h hf hh (ε / 3) (by positivity), hL.eventually_gt_atTop 0] with n h1 h2 h3 h4
    filter_upwards [h1, h2, dec f h hf hh n h4] with m k1 k2 k3
    rw [k3]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (h3 m)).trans ?_)
    linarith

/-- **The criterion for `φ⁴` spins.** -/
theorem wall_limit_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : WallLimitPhi l b := by
  obtain ⟨E, d, C⟩ := cov_phi hl b
  refine ⟨E, d, fun J hJ L hL hE μ σ hμ hσ => ?_⟩
  have J0 : 0 ≤ J := hJ.1.1.le
  rw [limit_iff (good_phi hl b) (good2_phi hl b) flat_phiK (ads_phi hl b).2.1 hJ.1 hL (C J hJ L hL hE) hμ hσ]
  exact small_congr hL fun m x hx y hy => (boxD_phi hl b J m x y).trans (boxW_eq (law_phi_spin hl b) J0 hx hy).symm

end FlatTriviality
