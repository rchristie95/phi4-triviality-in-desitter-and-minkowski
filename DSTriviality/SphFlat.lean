module

public import DSTriviality.StatementSphere2
public import DSTriviality.SphTail
public import DSTriviality.BridgeSphere
public import DSTriviality.BridgeAdS2

/-!
# The critical flat model with the weight of the sphere

`GoodS`: for weights `0 ≤ w ≤ A conf³` the variance of `∑ w φ` is at most `A² S` and `3⟨T²⟩² - ⟨T⁴⟩` is `o(A⁴ S²)`, where `S` is the variance of the average over the sphere;
and `S a⁶ m² ≤ C ∑_{|v| ≤ m} G(v)` for `m a ≤ 1`.  `goodS_phi`, `goodS_ising`.

`est_shift`: the estimate `est` of `LowEst.lean` for a plane anywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb zb_mono nrm nrm_le le_nrm Conf chiB zb_card)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

lemma cf_Om (a : ℝ) (x : Site) : cf a x = Spin.Om a x := (S4.Om_W a x).symm

lemma cf_pos (a : ℝ) (x : Site) : 0 < cf a x := by rw [cf_Om]; exact Spin.Om_pos a x

/-- The variance of the average over the sphere. -/
noncomputable def NS (μ : ProbabilityMeasure (Site → ℝ)) (a : ℝ) : ℝ := ∫ ψ, sphField a 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ))

/-- What is needed from the critical flat model. -/
structure GoodS (ρ ρ' : Measure ℝ) : Prop where
  flat : ∀ (J : ℝ) (a : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), Critical ρ J → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, State ρ J (μ n)) → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∀ (w : Z4 → ℝ) (A : ℝ) (m : ℕ), 0 ≤ A → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ A * cf (a n) x ^ 3) →
      ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) ≤ A ^ 2 * NS (μ n) (a n) ∧
      3 * (∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) ≤ A ^ 4 * (e n * NS (μ n) (a n) ^ 2)
  up : ∃ C : ℝ, 0 < C ∧ ∀ J a μ, Critical ρ J → 0 < a → a ≤ 1 → State ρ J μ → 0 < NS μ a ∧
    ∀ m : ℕ, 1 ≤ m → m * a ≤ 1 → NS μ a * a ^ 6 * (m : ℝ) ^ 2 ≤ C * chiB (GJ ρ' J.toNNReal) m

lemma num2 {r V Q v q S N A W : ℝ} (r0 : 0 < r) (hV : V = r ^ 2 * v) (hQ : Q = r ^ 4 * q) (hS : S = r ^ 2 * N) (S0 : 0 < S) (h1 : V ≤ A ^ 2 * S) (h2 : 3 * V ^ 2 - Q ≤ A ^ 4 * W) :
    v ≤ A ^ 2 * N ∧ 3 * v ^ 2 - q ≤ A ^ 4 * (W / S ^ 2 * N ^ 2) := by
  have r2 := pow_pos r0 2
  have r4 := pow_pos r0 4
  constructor
  · refine le_of_mul_le_mul_left ?_ r2
    calc r ^ 2 * v = V := hV.symm
      _ ≤ _ := h1
      _ = _ := by rw [hS]; ring
  · refine le_of_mul_le_mul_left ?_ r4
    have N0 : N ≠ 0 := by rintro rfl; simp [hS] at S0
    calc r ^ 4 * (3 * v ^ 2 - q) = 3 * V ^ 2 - Q := by rw [hV, hQ]; ring
      _ ≤ _ := h2
      _ = _ := by rw [hS]; field_simp

open Classical in
/-- The test function that gives the weight `w` in a cube. -/
noncomputable def cutw (a : ℝ) (w : Z4 → ℝ) (m : ℕ) (x : Z4) : ℝ := if x ∈ zb m then w x / Spin.Om a x ^ 3 else 0

lemma cutw_nonneg {a : ℝ} {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (m : ℕ) (x : Z4) : 0 ≤ cutw a w m x := by
  unfold cutw; split_ifs
  · have := Spin.Om_pos a x; have := w0 x; positivity
  · exact le_rfl

lemma cutw_le {a A : ℝ} {w : Z4 → ℝ} (A0 : 0 ≤ A) (wA : ∀ x, w x ≤ A * cf a x ^ 3) (m : ℕ) (x : Z4) : cutw a w m x ≤ A := by
  unfold cutw; split_ifs
  · rw [div_le_iff₀ (pow_pos (Spin.Om_pos a x) 3), ← cf_Om]; exact wA x
  · exact A0

lemma cutw_sum (J : ℝ≥0) (a : ℝ) (w : Z4 → ℝ) (m : ℕ) (φ : Z4 → ℝ) : ∑' x, Current.ww J a (cutw a w m) x * φ x = a ^ 3 * √J * lin (zb m) w φ := by
  rw [tsum_eq_sum (s := zb m) fun x hx => by unfold Current.ww cutw; rw [ite_eq_right hx, mul_zero, zero_mul]]
  unfold lin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := (Spin.Om_pos a x).ne'
  unfold Current.ww cutw
  rw [ite_eq_left hx]
  field_simp

lemma up_of {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {J : ℝ≥0} (hJ : J ≤ Jc ρ) (pos : ∀ v, 0 < GJ ρ J v) {a N : ℝ} (ha : 0 < a) (h1 : a ≤ 1)
    (e : (Current.SP J (Current.flat (GJ ρ J)) a).toReal = (a ^ 3 * √J) ^ 2 * N) (J0 : 0 < J) {m : ℕ} (hm : 1 ≤ m) (h2 : m * a ≤ 1) :
    N * a ^ 6 * (m : ℝ) ^ 2 ≤ 500000000000 * cSl * chiB (GJ ρ J) m := by
  have cp := cSl_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have j0 : (0 : ℝ) < J := J0
  have χ0 : 0 ≤ chiB (GJ ρ J) m := Finset.sum_nonneg fun v _ => (pos v).le
  have u := ENNReal.toReal_le_of_le_ofReal (by positivity) (Current.S0_le_chi (J := J) ha h1 pos cp.le (fun v w h => ENNReal.toReal_mono (fin _ _) (S_four hρ h)) (slide_le hρ hL fin bd hJ) hm h2)
  rw [e, mul_pow, Real.sq_sqrt j0.le] at u
  refine le_of_mul_le_mul_left ?_ (div_pos j0 (pow_pos m0 2))
  calc _ = (a ^ 3) ^ 2 * J * N := by field_simp
    _ ≤ _ := u
    _ = _ := by field_simp

lemma phi_st {l : ℝ} (hl : 0 < l) (b : ℝ) {μ : ProbabilityMeasure (Site → ℝ)} (h : State (phiSpin l b) (Jc (GS.nphi l (2 * b))) μ) : Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) 0 1 μ := by
  have := state_phi hl b (J := Jc (GS.nphi l (2 * b))) (Jc_pos (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)) h
  rwa [Real.toNNReal_coe] at this

lemma phi_nor {l : ℝ} (hl : 0 < l) (b : ℝ) {a : ℝ} {μ : ProbabilityMeasure (Site → ℝ)} (a0 : 0 < a) (a1 : a ≤ 1) (h : State (phiSpin l b) (Jc (GS.nphi l (2 * b))) μ) :
    Phi4.Sr l (2 * b) (Jc (GS.nphi l (2 * b))) 0 a = (a ^ 3 * √(Jc (GS.nphi l (2 * b)))) ^ 2 * NS μ a := by
  rw [← Phi4.S_eq a0 a1 le_rfl (ph_state a (phi_st hl b h)), NS, ← integral_const_mul]
  refine integral_congr_ae ((S4.phi_field (2 * b) a0 a1 (phi_st hl b h) 1).mono fun σ h => ?_)
  rw [S4.lat_one] at h
  simp only [h]; ring

/-- The first part of `GoodS` for `φ⁴`, for parameters that may change with `n`, from `W/S² → 0`. -/
lemma flat_phi_seq {l b a : ℕ → ℝ} (hl : ∀ n, 0 < l n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (hμ : ∀ n, State (phiSpin (l n) (b n)) (Jc (GS.nphi (l n) (2 * b n))) (μ n))
    (T : Phi4.Triv l (fun n => 2 * b n) a (fun _ => 0) fun n => Jc (GS.nphi (l n) (2 * b n))) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∀ (w : Z4 → ℝ) (A : ℝ) (m : ℕ), 0 ≤ A → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ A * cf (a n) x ^ 3) →
      ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) ≤ A ^ 2 * NS (μ n) (a n) ∧
      3 * (∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) ≤ A ^ 4 * (e n * NS (μ n) (a n) ^ 2) := by
  set J : ℕ → ℝ≥0 := fun n => Jc (GS.nphi (l n) (2 * b n)) with hJ
  have J0 : ∀ n, 0 < J n := fun n => Jc_pos (GS.nphi_law (hl n)) (GS.lieb_phi (hl n) _) (fin_phi (hl n) _) (Flat.bdd_phi (hl n) _)
  have st : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n) → Phi4.IsState (l n) (2 * b n) (J n) 0 1 (μ n) := fun n h => phi_st (hl n) (b n) h
  refine ⟨_, T.lim, ?_⟩
  filter_upwards [T.ev] with n ⟨_, a1, _, _, hW⟩ w A m A0 w0 wA
  have s := ph_state (a n) (st n (hμ n))
  have S0 := Phi4.S_pos (mu := 2 * b n) (t := 0) (hl n) (a0 n) a1 le_rfl (J0 n)
  have r0 : 0 < a n ^ 3 * √(J n : ℝ) := mul_pos (pow_pos (a0 n) 3) (Real.sqrt_pos.2 (J0 n))
  have ae : ∀ᵐ σ ∂(μ n : Measure Cfg), Phi4.Phi (J n) (a n) (cutw (a n) w m) σ = a n ^ 3 * √(J n : ℝ) * lin (zb m) w σ := by
    filter_upwards [Phi4.good_ae (a0 n) a1 le_rfl s] with σ gd
    unfold Phi4.Phi
    rw [ite_eq_left gd]; exact cutw_sum (J n) (a n) w m σ
  have e2 : ∫ σ, Phi4.Phi (J n) (a n) (cutw (a n) w m) σ ^ 2 ∂(μ n : Measure Cfg) = (a n ^ 3 * √(J n : ℝ)) ^ 2 * ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae.mono fun σ h => by simp only [h, mul_pow])
  have e4 : ∫ σ, Phi4.Phi (J n) (a n) (cutw (a n) w m) σ ^ 4 ∂(μ n : Measure Cfg) = (a n ^ 3 * √(J n : ℝ)) ^ 4 * ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae.mono fun σ h => by simp only [h, mul_pow])
  exact num2 r0 e2 e4 (phi_nor (hl n) (b n) (a0 n) a1 (hμ n)) S0
    (Phi4.var_le (a0 n) a1 le_rfl s fun x => by rw [abs_of_nonneg (cutw_nonneg w0 m x)]; exact cutw_le A0 wA m x)
    (Phi4.cum_le (a0 n) a1 le_rfl s (cutw_nonneg w0 m) (cutw_le A0 wA m) hW)

/-- The second part of `GoodS` for `φ⁴`; the constant is common to all models. -/
lemma up_phi {l : ℝ} (hl : 0 < l) (b : ℝ) {a : ℝ} {μ : ProbabilityMeasure (Site → ℝ)} (a0 : 0 < a) (a1 : a ≤ 1) (hμ : State (phiSpin l b) (Jc (GS.nphi l (2 * b))) μ) : 0 < NS μ a ∧
    ∀ m : ℕ, 1 ≤ m → m * a ≤ 1 → NS μ a * a ^ 6 * (m : ℝ) ^ 2 ≤ 500000000000 * cSl * chiB (GJ (GS.nphi l (2 * b)) (Jc (GS.nphi l (2 * b)))) m := by
  set J := Jc (GS.nphi l (2 * b)) with hJ
  have J0 : 0 < J := Jc_pos (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)
  have S0 := Phi4.S_pos (mu := 2 * b) (t := 0) hl a0 a1 le_rfl J0
  have e := phi_nor hl b a0 a1 hμ
  have r0 : 0 < (a ^ 3 * √(J : ℝ)) ^ 2 := pow_pos (mul_pos (pow_pos a0 3) (Real.sqrt_pos.2 J0)) 2
  refine ⟨pos_of_mul_pos_right (by rw [← e]; exact S0) r0.le, fun m hm h2 => ?_⟩
  refine up_of (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _) le_rfl (fun v => ENNReal.toReal_pos (phi_pos hl _ J0 v).ne' (fin_phi hl _ _ _)) a0 a1 ?_ J0 hm h2
  rw [← e, Phi4.Sr, flat_phi hl J a]

lemma crit_nphi {l : ℝ} (hl : 0 < l) (b J : ℝ) : Critical (phiSpin l b) J ↔ J = Jc (GS.nphi l (2 * b)) := by
  rw [← crit_iff (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)]
  unfold Critical AtMostCritical Subcrit
  simp only [gibbs_phi hl b]

theorem goodS_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : GoodS (phiSpin l b) (GS.nphi l (2 * b)) := by
  refine ⟨fun J' a μ hJ' a0 ha hμ => ?_, 500000000000 * cSl, mul_pos (by norm_num) cSl_pos, fun J' a μ hJ' a0 a1 hμ => ?_⟩
  · obtain rfl := (crit_nphi hl b J').1 hJ'
    obtain ⟨t₀, p, Sg, Tr⟩ := phi_small hl (2 * b)
    exact flat_phi_seq (l := fun _ => l) (b := fun _ => b) (fun _ => hl) a0 hμ (Tr ha (Eventually.of_forall fun n => ⟨a0 n, le_rfl, by simpa using p.le⟩)).2
  · obtain rfl := (crit_nphi hl b J').1 hJ'
    rw [Real.toNNReal_coe]
    exact up_phi hl b a0 a1 hμ

theorem goodS_ising : GoodS isingSpin (Spin.ising 1) := by
  have cc := crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising
  set J := Jc (Spin.ising 1) with hJ
  have J0 : 0 < J := Jc_pos (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising
  have nor : ∀ {a : ℝ} {μ : ProbabilityMeasure (Site → ℝ)} {μ' : ProbabilityMeasure Conf}, 0 < a → a ≤ 1 → Current.IsState J 0 1 μ' → (μ : Measure (Site → ℝ)) = (μ' : Measure Conf).map inc →
      Current.Sr J 0 a = (a ^ 3 * √J) ^ 2 * NS μ a := fun {a μ μ'} a0 a1 h em => by
    rw [← Current.S_eq a0 a1 le_rfl (is_state a h), NS, em, inc_emb.measurableEmbedding.integral_map, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have := S4.ising_field (J := J) (a := a) 1 σ
    rw [S4.lat_one] at this
    simp only [this]; ring
  refine ⟨fun J' a μ hJ' a0 ha hμ => ?_, 500000000000 * cSl, mul_pos (by norm_num) cSl_pos, fun J' a μ hJ' a0 a1 hμ => ?_⟩
  · obtain rfl := (cc J').1 hJ'
    choose μ' st em using fun n => ising_state (J := J) (μ := μ n) (hμ n)
    obtain ⟨t₀, p, Sg, Tr⟩ := ising_small
    have T : Current.Triv a (fun _ => 0) fun _ => J := (Tr ha (Eventually.of_forall fun n => ⟨a0 n, le_rfl, p.le⟩)).2
    refine ⟨_, T.lim, ?_⟩
    filter_upwards [T.ev] with n ⟨_, a1, _, _, hW⟩ w A m A0 w0 wA
    have s := is_state (a n) (st n)
    have S0 := Current.S_pos (t := 0) (a0 n) a1 le_rfl J0
    have r0 : 0 < a n ^ 3 * √(J : ℝ) := mul_pos (pow_pos (a0 n) 3) (Real.sqrt_pos.2 J0)
    have ae : ∀ σ : Conf, Current.Phi J (a n) (cutw (a n) w m) σ = a n ^ 3 * √(J : ℝ) * lin (zb m) w (inc σ) := fun σ => cutw_sum J (a n) w m (inc σ)
    have e2 : ∫ σ, Current.Phi J (a n) (cutw (a n) w m) σ ^ 2 ∂(μ' n : Measure Conf) = (a n ^ 3 * √(J : ℝ)) ^ 2 * ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) := by
      rw [em n, inc_emb.measurableEmbedding.integral_map, ← integral_const_mul]; simp only [ae, mul_pow]
    have e4 : ∫ σ, Current.Phi J (a n) (cutw (a n) w m) σ ^ 4 ∂(μ' n : Measure Conf) = (a n ^ 3 * √(J : ℝ)) ^ 4 * ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) := by
      rw [em n, inc_emb.measurableEmbedding.integral_map, ← integral_const_mul]; simp only [ae, mul_pow]
    exact num2 r0 e2 e4 (nor (a0 n) a1 (st n) (em n)) S0
      (Current.var_le (a0 n) a1 le_rfl s fun x => by rw [abs_of_nonneg (cutw_nonneg w0 m x)]; exact cutw_le A0 wA m x)
      (Current.cum_le (a0 n) a1 le_rfl s (cutw_nonneg w0 m) (cutw_le A0 wA m) hW)
  · obtain rfl := (cc J').1 hJ'
    obtain ⟨μ', st, em⟩ := ising_state (J := J) (μ := μ) hμ
    have S0 := Current.S_pos (t := 0) a0 a1 le_rfl J0
    have e := nor a0 a1 st em
    have r0 : 0 < (a ^ 3 * √(J : ℝ)) ^ 2 := pow_pos (mul_pos (pow_pos a0 3) (Real.sqrt_pos.2 J0)) 2
    refine ⟨pos_of_mul_pos_right (by rw [← e]; exact S0) r0.le, fun m hm h2 => ?_⟩
    rw [Real.toNNReal_coe]
    refine up_of (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising le_rfl (fun v => ENNReal.toReal_pos (ising_pos J0 v).ne' (fin_ising _ _)) a0 a1 ?_ J0 hm h2
    rw [← e, Current.Sr, flat_ising J a]

/-! ### The estimate for a plane anywhere -/

/-- The vector `(0, 0, 0, s)`. -/
def up3 (s : ℤ) : Z4 := Pi.single 3 s

lemma up3_3 (s : ℤ) (x : Z4) : (x + up3 s) 3 = x 3 + s := by simp [up3]

lemma up3_rth (h s : ℤ) (y : Z4) : rth (-h) (3, false) (y + up3 s) = rth (s - h) (3, false) y + up3 s := by
  ext i
  unfold rth sgq Spin.refl up3
  by_cases e : i = 3
  · subst e; simp; ring
  · simp [Function.update_of_ne e, Pi.single_eq_of_ne e]

lemma QQ_up (q e : Z4) (m : ℕ) : QQ (q + e) m = (QQ q m).image fun x => x + e := by
  ext x
  rw [Finset.mem_image, mem_QQ]
  constructor
  · intro h; exact ⟨x - e, mem_QQ.2 (by rwa [sub_sub, add_comm e q]), sub_add_cancel _ _⟩
  · rintro ⟨y, hy, rfl⟩; rw [add_sub_add_right_eq_sub]; exact mem_QQ.1 hy

theorem est_shift {c C : ℝ} (c1 : 1 ≤ c) {T : ℝ} (hT : 0 ≤ T) : ∃ K : ℕ, 8 ≤ K ∧ ∀ {S : Z4 → ℝ} {J : ℝ}, Low S J c C → ∀ {m h : ℕ}, 1 ≤ m → K * m ≤ h → ∀ {q : Z4} {s : ℤ}, 2 * (h : ℤ) ≤ q 3 + s →
    16 * (m : ℝ) ^ 4 * chiB S m ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - y) ∧
    ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - rth (s - h) (3, false) y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m ∧
    ∀ {D : Z4 → Z4 → ℝ} {W : Finset Z4}, (∀ u ∈ W, (h : ℤ) < u 3 + s) → (∀ u ∈ W, ∀ v ∈ W, D u v ≤ if nrm (u - v) ≤ 1 then J * T / (((u 3 + s : ℤ) : ℝ) * ((v 3 + s : ℤ) : ℝ)) else 0) →
      ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, ∑ u ∈ W, ∑ v ∈ W, S (x - u) * D u v * S (v - y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m := by
  classical
  obtain ⟨K, K8, h⟩ := est (C := C) c1 hT
  refine ⟨K, K8, fun {S J} H {m h'} hm hK {q s} hq => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h H hm hK (q := q + up3 s) (by rw [up3_3]; exact hq)
  have inj : Function.Injective fun x : Z4 => x + up3 s := add_left_injective _
  have sq : ∀ F : Z4 → ℝ, ∑ x ∈ QQ (q + up3 s) m, F x = ∑ x ∈ QQ q m, F (x + up3 s) := fun F => by rw [QQ_up, Finset.sum_image fun _ _ _ _ k => inj k]
  simp only [sq, add_sub_add_right_eq_sub, up3_rth] at a1 a2 a3
  refine ⟨a1, a2, fun {D W} hW hD => ?_⟩
  have sW : ∀ F : Z4 → ℝ, ∑ x ∈ W.image (fun x => x + up3 s), F x = ∑ x ∈ W, F (x + up3 s) := fun F => Finset.sum_image fun _ _ _ _ k => inj k
  have := a3 (D := fun u v => D (u - up3 s) (v - up3 s)) (W := W.image fun x => x + up3 s) (fun u hu => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    rw [up3_3]; exact hW x hx) (fun u hu v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    rw [up3_3, up3_3, add_sub_cancel_right, add_sub_cancel_right, add_sub_add_right_eq_sub]; exact hD x hx y hy)
  simpa only [sW, add_sub_add_right_eq_sub, add_sub_cancel_right] using this

end FlatTriviality
