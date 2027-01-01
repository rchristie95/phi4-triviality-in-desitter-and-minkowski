import RealTime.ScaleWeak
import DSTriviality.BridgeLog
import DSTriviality.BridgeLogInf
import DSTriviality.SphLight

/-!
# The bare masses of light fields tend to zero

In `StatementSphereLog.lean` the bare masses `M²_n` of the light fields are `2 - A_n/ζ_n`, with `A_n → 2` and a constant `ζ_n` of the critical two-point function at the scale `1/a_n`, of which only bounds were known.
`WeakCoupling` says that the critical two-point functions have the field strength one in the limit, if the bare coupling tends to zero.  So `ζ_n → 1` (`zeta_one`) and `M²_n → 0`.
`log_core2` and `light_log_zero_of` repeat the proofs of `BridgeLog.lean` with this additional information.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open GS (nphi nphi_law lieb_phi)
open FlatTriviality

namespace RealTime.Scale

/-- The double sum of the propagator over large cubes is the variance of the average over the sphere. -/
lemma full_sum {l mu : ℝ} (hl : 0 < l) {J : ℝ≥0} (C3 : DSTriviality.Current.Mono4 (GJ (nphi l mu) J)) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) :
    Tendsto (fun N : ℕ => ∑ x ∈ zb N, ms a x * ∑ y ∈ zb N, ms a y * Gs l mu J a (zb N) x y) atTop (𝓝 (a ^ 6 * J * S4.qa (GJ (nphi l mu) J) a 1)) := by
  classical
  set G := GJ (nphi l mu) J with hG
  have law := nphi_law (mu := mu) hl
  have G0 : ∀ v, 0 ≤ G v := fun v => ENNReal.toReal_nonneg
  have sum := S4.qa_sum (B := G 0) (H := 1) a0 a1 G0 (S4.mono_top C3) (h := 1) fun x => by simp
  set F : ℕ → Z4 × Z4 → ℝ := fun N q => if q ∈ zb N ×ˢ zb N then Spin.Om a q.1 ^ 3 * Spin.Om a q.2 ^ 3 * Spin.gV (nphi l mu) (fl J) (zb N) q.1 q.2 else 0 with hF
  have O0 : ∀ x, 0 < Spin.Om a x := fun x => by rw [S4.Om_W]; exact W_pos _
  have T : Tendsto (fun N => ∑' q, F N q) atTop (𝓝 (S4.qa G a 1)) := by
    refine tendsto_tsum_of_dominated_convergence sum (fun q => ?_) (Eventually.of_forall fun N q => ?_)
    · have k := (gV_lim law (fin_phi hl mu J) (V := zb) (fun _ => subset_rfl) q.1 q.2).const_mul (Spin.Om a q.1 ^ 3 * Spin.Om a q.2 ^ 3)
      have e : (1 : Z4 → ℝ) q.1 * (1 : Z4 → ℝ) q.2 * S4.ph G a q = Spin.Om a q.1 ^ 3 * Spin.Om a q.2 ^ 3 * (SS (nphi l mu) J (q.1 - q.2)).toReal := by
        simp only [Pi.one_apply, one_mul]; rfl
      rw [e]
      refine k.congr' ?_
      filter_upwards [eventually_ge_atTop (nrm q.1), eventually_ge_atTop (nrm q.2)] with N h1 h2
      simp only [hF]
      rw [ite_eq_left (Finset.mem_product.2 ⟨mem_zb.2 h1, mem_zb.2 h2⟩)]
    · have p := O0 q.1; have p' := O0 q.2
      have e : (1 : Z4 → ℝ) q.1 * (1 : Z4 → ℝ) q.2 * S4.ph G a q = Spin.Om a q.1 ^ 3 * Spin.Om a q.2 ^ 3 * G (q.1 - q.2) := by
        simp only [Pi.one_apply, one_mul]; rfl
      rw [e]
      simp only [hF]
      have g0 := G0 (q.1 - q.2)
      split_ifs
      · have v0 := Spin.gV_nonneg law (fl_nonneg (J := J)) (zb N) q.1 q.2
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (gV_le_lim law (fin_phi hl mu J) _ _ _) (by positivity)
      · rw [norm_zero]; positivity
  refine (T.const_mul (a ^ 6 * J)).congr fun N => ?_
  rw [tsum_eq_sum (s := zb N ×ˢ zb N) fun q hq => ite_eq_right hq, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only
  rw [ite_eq_left (Finset.mem_product.2 ⟨hx, hy⟩)]
  unfold ms Gs gg
  have w1 : Spin.Om a x = W (pt a x) := S4.Om_W a x
  have w2 : Spin.Om a y = W (pt a y) := S4.Om_W a y
  rw [w1, w2]
  have := (W_pos (pt a x)).ne'; have := (W_pos (pt a y)).ne'; have := a0.ne'
  field_simp

/-- **The constants `ζ` tend to one** if the variance of the average over the sphere tends to that of the free field. -/
theorem zeta_one {B κ : ℝ} {l mu a ζ e : ℕ → ℝ} {J : ℕ → ℝ≥0} (hl : ∀ n, 0 < l n) (hJ : ∀ n, J n = Jc (nphi (l n) (mu n))) (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (ζ0 : ∀ᶠ n in atTop, 0 < ζ n)
    (e0 : Tendsto e atTop (𝓝 0))
    (H : ∀ᶠ n in atTop, ∃ K : ℝ, ∀ V : Finset Z4, (∀ x : Z4, a n * nrm x ≤ K → x ∈ V) → ∃ ρ : V → ℝ, OkZ B κ (I4 / 2) (I4 + 1) (l n) (mu n) (J n) (a n) V (e n) (ζ n) ρ)
    (Q : Tendsto (fun n => a n ^ 6 * J n * S4.qa (GJ (nphi (l n) (mu n)) (J n)) (a n) 1) atTop (𝓝 (I4 / 2))) : Tendsto ζ atTop (𝓝 1) := by
  have I0 := I4_pos
  set q : ℕ → ℝ := fun n => a n ^ 6 * J n * S4.qa (GJ (nphi (l n) (mu n)) (J n)) (a n) 1 with hq
  have T : Tendsto (fun n => 2 * q n / ζ n) atTop (𝓝 I4) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    obtain ⟨R, a₀, R0, a₀0, a₀1, hv⟩ := vol_ev (show 0 < ε / 4 by positivity)
    filter_upwards [ha.eventually_le_const a₀0, e0.eventually_le_const (show 0 < ε / (4 * (I4 + ε)) by positivity), ζ0, H] with n h1 h2 z hK
    have an := a0 n
    obtain ⟨K, hK⟩ := hK
    have C3 : DSTriviality.Current.Mono4 (GJ (nphi (l n) (mu n)) (J n)) := by rw [hJ]; exact mono_crit (nphi_law (hl n)) (lieb_phi (hl n) _) (fin_phi (hl n) _) (bdd_phi (hl n) _)
    have L := (((full_sum (hl n) C3 an (h1.trans a₀1)).const_mul 2).div_const (ζ n)).sub_const I4 |>.abs
    have big : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ zb N := fun r => by
      filter_upwards [eventually_ge_atTop ⌈r / a n⌉₊] with N hN x hx
      have : (nrm x : ℝ) ≤ r / a n := by rw [le_div_iff₀ an]; linarith
      exact mem_zb.2 (le_trans (by exact_mod_cast this.trans (Nat.le_ceil _)) hN)
    rw [Real.dist_eq]
    refine (le_of_tendsto L ?_).trans_lt (by linarith : ε / 2 < ε)
    filter_upwards [big K, big R] with N b1 b2
    obtain ⟨ρ, ok⟩ := hK (zb N) b1
    obtain ⟨v1, v2⟩ := hv (a n) an h1 (zb N)
    have v2 := v2 b2
    set v := ∑ x ∈ zb N, ms (a n) x with hvd
    have v3 : ∑ x : zb N, ms (a n) x.1 = v := Finset.sum_coe_sort (zb N) fun x => ms (a n) x
    set X := ∑ x ∈ zb N, ms (a n) x * ∑ y ∈ zb N, ms (a n) y * Gs (l n) (mu n) (J n) (a n) (zb N) x y with hX
    have e1 : 2 * X / ζ n - v = ∑ x : zb N, ms (a n) x.1 * (2 * ∑ y : zb N, ms (a n) y.1 * Gz (ζ n) (l n) (mu n) (J n) (a n) (zb N) x y - 1) := by
      have i1 : ∀ x : zb N, ∑ y : zb N, ms (a n) y.1 * Gz (ζ n) (l n) (mu n) (J n) (a n) (zb N) x y = (∑ y ∈ zb N, ms (a n) y * Gs (l n) (mu n) (J n) (a n) (zb N) x y) / ζ n := fun x => by
        rw [Finset.sum_div, ← Finset.sum_coe_sort (zb N) fun y => ms (a n) y * Gs (l n) (mu n) (J n) (a n) (zb N) x y / ζ n]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold Gz; ring
      simp only [i1]
      rw [Finset.sum_coe_sort (zb N) fun x => ms (a n) x * (2 * ((∑ y ∈ zb N, ms (a n) y * Gs (l n) (mu n) (J n) (a n) (zb N) x y) / ζ n) - 1), hvd, hX, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have e2 : |2 * X / ζ n - v| ≤ e n * v := by
      rw [e1, ← v3]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_) ok.small)
      have m := ms_pos an x.1
      rw [abs_mul, abs_of_pos m]
      exact mul_le_mul_of_nonneg_left (ok.row x) m.le
    have e3 : e n * v ≤ ε / 4 := by
      calc e n * v ≤ ε / (4 * (I4 + ε)) * (I4 + ε) := mul_le_mul h2 (by linarith) (Finset.sum_nonneg fun x _ => (ms_pos an x).le) (by positivity)
        _ = ε / 4 := by field_simp
    have e4 := abs_le.1 (e2.trans e3)
    rw [abs_le]; constructor <;> linarith
  have := (Q.const_mul 2).div T I0.ne'
  rw [show 2 * (I4 / 2) / I4 = 1 by field_simp] at this
  refine this.congr' ?_
  filter_upwards [T.eventually_ne I0.ne', ζ0] with n hn z
  have z := z.ne'
  have q0 : q n ≠ 0 := fun h => hn (by rw [h, mul_zero, zero_div])
  change 2 * q n / (2 * q n / ζ n) = ζ n
  field_simp

/-- The variance of the average over the sphere in the limit of weak coupling. -/
lemma unit_half (RG : RGProf) {l b J a : ℕ → ℝ} (s : SeqLog l b J a) :
    Tendsto (fun n => a n ^ 6 * ((J n).toNNReal : ℝ≥0) * S4.qa (GJ (nphi (l n) (2 * b n)) (J n).toNNReal) (a n) 1) atTop (𝓝 (I4 / 2)) := by
  have s' : CritSeq l b J := ⟨s.quartic, s.crit⟩
  have q0 : Tendsto (fun n => l n / J n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (seq_l s' n).le) (fun n => ?_) s.small
    refine le_mul_of_one_le_right (seq_l s' n).le (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right ?_)))
    have := s.pos n; positivity
  have q := S4.qa_Z (S := G1 l b J) (seq_two s') (seq_mono s') one_pos s.lim s.pos (fun m hm k => seq_blocks s' q0 tendsto_id (S4.fl_top s.lim s.pos) RG hm k) 1
  have g : greenCov 1 1 = I4 / 2 := by rw [green_area, Rg.bx_area, vol_val]; rfl
  rw [one_mul, g] at q
  refine q.congr fun n => ?_
  have j := seq_pos s' n
  have e : (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := by rw [seq_J s' n, Real.toNNReal_coe]
  have e2 : ((J n).toNNReal : ℝ) = J n := Real.coe_toNNReal _ j.le
  rw [e2, e, seq_G s' n, qa_smul]
  have := j.ne'
  change a n ^ 6 * S4.qa (G1 l b J n) (a n) 1 = _
  field_simp

set_option maxHeartbeats 4000000 in
/-- `FlatTriviality.log_core` with two more conclusions, `z → 1` and `M² → 0`; the proof is the same, and keeps the limit of the constants `ζ`. -/
theorem log_core2 (RG : RGProf) {l b J a : ℕ → ℝ} (s : SeqLog l b J a) {N : ℕ → ℕ} {Λ : ℕ → Finset Site} (N1 : ∀ n, 1 ≤ N n) (LN : ∀ n, Λ n ⊆ zb (N n)) (grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n)
    (qN : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 2 * N n))) atTop (𝓝 0)) :
    ∃ (D S : ℝ) (z : ℕ → ℝ), 1 ≤ D ∧ 0 ≤ S ∧ Tendsto z atTop (𝓝 1) ∧ (∀ᶠ n in atTop, 0 < z n ∧ z n ≤ D ∧ ∀ (V : Finset Z4) (x : Z4), ∑ y ∈ V, ms (a n) y * √(Gs (l n) (2 * b n) (J n).toNNReal (a n) V x y / z n) ^ 3 ≤ S) ∧
      ∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
        (∀ θ : ℝ, ∀ᶠ n in atTop, 0 ≤ 2 - (M2 n + θ * √(lamL (l n) (J n))) ∧ z n * (2 - (M2 n + θ * √(lamL (l n) (J n)))) ≤ 3) ∧
        ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
          Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f)) := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, D, S, B0, k0, e00, D1, S0', hok⟩ := ok_evZ I
  have ηk : ∀ k : ℕ, 0 < e₀ / ((k : ℝ) + 1) ∧ e₀ / ((k : ℝ) + 1) ≤ e₀ := fun k => ⟨by positivity, div_le_self e00.le (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  choose K κ0 a₀ κ00 a₀0 hT using fun k : ℕ => hok _ (ηk k).1 (ηk k).2
  have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  -- the errors
  obtain ⟨k, kt, ev⟩ := diagN (P := fun n k => ∃ (ζ : ℝ) (ρ : Λ n → ℝ), ζ ≤ D ∧ (∀ (V : Finset Z4) (x : Z4), ∑ y ∈ V, ms (a n) y * √(Gs (l n) (2 * b n) (J n).toNNReal (a n) V x y / ζ) ^ 3 ≤ S) ∧
      OkZ B κ₁ (I4 / 2) (I4 + 1) (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) (2 * (e₀ / ((k : ℝ) + 1))) ζ ρ ∧
      ∀ V : Finset Z4, (∀ x : Z4, a n * nrm x ≤ K k → x ∈ V) → ∃ ρ : V → ℝ, OkZ B κ₁ (I4 / 2) (I4 + 1) (l n) (2 * b n) (J n).toNNReal (a n) V (2 * (e₀ / ((k : ℝ) + 1))) ζ ρ) fun k => by
    filter_upwards [grow (K k), s.small.eventually_le_const (κ00 k), s.lim.eventually_le_const (a₀0 k)] with n g1 h1 h2
    obtain ⟨ζ, -, h3, h4, h5⟩ := hT k (mu := 2 * b n) (s.quartic n) (s.pos n) h2 (by rw [← c1]; exact h1)
    obtain ⟨ρ, h6⟩ := h5 (Λ n) g1
    rw [c2]; exact ⟨ζ, ρ, h3, h4, h6, h5⟩
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (ev.and (s.lim.eventually_le_const one_pos))
  have E : ∀ m, _ := fun m => (hn0 (m + n0) (by omega)).1
  choose ζ ρ ζD pw hρ hV2 using E
  set R : ℕ → Ref.{0} B κ₁ (I4 / 2) (I4 + 1) := fun m => mkZ (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hρ m) with hR
  have sh : Tendsto (fun m : ℕ => m + n0) atTop atTop := tendsto_add_atTop_nat n0
  have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
  have ζ0 : ∀ m, 0 < ζ m := fun m => (hρ m).z0
  have lSe : ∀ n, lS (l n) (J n).toNNReal = 4 * (l n / J n ^ 2) := fun n => by unfold lS; rw [JJ, mul_div_assoc]
  have Rl : ∀ m, (R m).lam = 4 * (l (m + n0) / J (m + n0) ^ 2) * ζ m ^ 2 := fun m => by
    change lS _ _ * _ = _; rw [lSe]
  have Rl' : ∀ m, √(R m).lam = ζ m * √(lamL (l (m + n0)) (J (m + n0))) := fun m => by
    have p := q0 (m + n0)
    rw [Rl, Real.sqrt_mul (by positivity), Real.sqrt_sq (ζ0 m).le, mul_comm]
    unfold lamL; rw [mul_div_assoc]
  -- the products with the logarithm
  set g : ℕ → ℝ := fun m => l (m + n0) / J (m + n0) ^ 2 * X (m + n0) with hg
  have g0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (q0 _).le (by linarith [X1 (m + n0)])
  have gt : Tendsto g atTop (𝓝 0) := qN.comp sh
  have qg : ∀ m, l (m + n0) / J (m + n0) ^ 2 ≤ g m := fun m => le_mul_of_one_le_right (q0 _).le (X1 _)
  have h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 4 * D ^ 2 * g m) (fun m => (R m).hl.le) (fun m => ?_) (by simpa using gt.const_mul (4 * D ^ 2))
    rw [Rl]
    have p := q0 (m + n0)
    calc _ ≤ 4 * g m * D ^ 2 := by have := qg m; have := ζD m; have := (ζ0 m).le; have := g0 m; gcongr
      _ = _ := by ring
  have Qb : ∀ m, _ := fun m => Qq_leZ (s.quartic (m + n0)) (J0' (m + n0)) (s.pos (m + n0)) (hn0 (m + n0) (by omega)).2 (hρ m) (by rw [c2]; exact I (s.quartic _) _) (N1 (m + n0)) (LN _)
  set D' := (I4 + 1) * (2 ^ 25 * C ^ 2) with hD
  have h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 4 * D' * g m) (fun m => mul_nonneg (R m).hl.le (Qb m).1) (fun m => ?_) (by simpa using gt.const_mul (4 * D'))
    refine (Qb m).2.1.trans (le_of_eq ?_)
    rw [lSe]; simp only [hD, hg, hX]; ring
  have h4 : Tendsto (fun n => (R n).lam ^ 2 * Q2 (R n).m (R n).G0) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m => 16 * ((I4 + 1) * (2 ^ 25 * C ^ 2) ^ 2) * g m ^ 2) (fun m => mul_nonneg (sq_nonneg _) (Qb m).2.2.1) (fun m => ?_) (by simpa using (gt.pow 2).const_mul (16 * ((I4 + 1) * (2 ^ 25 * C ^ 2) ^ 2)))
    refine (Qb m).2.2.2.trans (le_of_eq ?_)
    rw [lSe]; simp only [hg, hX]; ring
  have h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (kt.comp sh)).const_mul (2 * e₀))
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    change 2 * e₀ * (1 / ((k (m + n0) : ℝ) + 1)) = 2 * (e₀ / ((k (m + n0) : ℝ) + 1)); ring
  have hV : Tendsto (fun n => (R n).V) atTop (𝓝 I4) := by
    have Ve : ∀ m, (R m).V = ∑ x ∈ Λ (m + n0), ms (a (m + n0)) x := fun m => Finset.sum_coe_sort (Λ (m + n0)) fun x => ms (a (m + n0)) x
    simp only [Ve]
    refine Metric.tendsto_nhds.2 fun η η0 => ?_
    obtain ⟨r, a₀, r0, a₀0, -, hv⟩ := vol_ev (half_pos η0)
    filter_upwards [sh.eventually (grow r), sh.eventually (s.lim.eventually_le_const a₀0)] with m g1 g2
    have := hv _ (s.pos (m + n0)) g2 (Λ (m + n0))
    have k1 := this.1; have k2 := this.2 g1
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have ζ1 : Tendsto ζ atTop (𝓝 1) := zeta_one (l := fun m => l (m + n0)) (mu := fun m => 2 * b (m + n0)) (J := fun m => (J (m + n0)).toNNReal) (fun m => s.quartic _) (fun m => c2 _) (s.lim.comp sh) (fun m => s.pos _) (.of_forall ζ0) h3
    (.of_forall fun m => ⟨K (k (m + n0)), hV2 m⟩) ((unit_half RG s).comp sh)
  -- the masses
  refine ⟨D, S, fun n => ζ (n - n0), D1, S0', ζ1.comp (tendsto_sub_atTop_nat n0), ?_, fun κ => ?_⟩
  · refine eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    exact ⟨ζ0 m, ζD m, pw m⟩
  have S0 : 0 < meanL κ fun y => y ^ 2 := by rw [meanL_eq]; exact qav_pos I0 _
  obtain ⟨A, k', hk, At, As, law⟩ := light_ref B0 k0 R h1 h2 h3 h4 hV S0
  rw [meanL_eq, meanL_eq] at hk
  obtain rfl : k' = κ := mul_right_cancel₀ I0.ne' (qav_inj I0 hk)
  have br : ∀ m A f, gibbsK (phiSpin (l (m + n0)) (b (m + n0))) (siteK (J (m + n0)) (a (m + n0)) (2 - A)) (Λ (m + n0)) (fun φ => f (avgL (l (m + n0)) (J (m + n0)) (a (m + n0)) (Λ (m + n0)) φ)) = (R m).evY (ζ m * A) f := fun m A f =>
    avg_lightZ (s.quartic _) (J0 _) (s.pos _) (J0' _) (hρ m) A f
  refine ⟨fun n => 2 - A (n - n0) / ζ (n - n0), by simpa using ((At.div ζ1 one_ne_zero).comp (tendsto_sub_atTop_nat n0)).const_sub 2, ?_, fun θ => ?_, fun θ f cf ⟨C', c', hf⟩ => ?_⟩
  · obtain ⟨m0, hm0⟩ := eventually_atTop.1 As
    refine eventually_atTop.2 ⟨m0 + n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    refine (br m (A m / ζ m) fun y => y ^ 2).trans ?_
    rw [mul_div_cancel₀ _ (ζ0 m).ne']
    exact hm0 m (by omega)
  · have rl : Tendsto (fun m => √(R m).lam) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp h1; rw [Real.sqrt_zero] at h; exact h
    have t : Tendsto (fun m => A m - θ * √(R m).lam) atTop (𝓝 2) := by simpa using At.sub (rl.const_mul θ)
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 ((t.eventually_const_le (by norm_num : (0:ℝ) < 2)).and (t.eventually_le_const (by norm_num : (2:ℝ) < 3)))
    refine eventually_atTop.2 ⟨m0 + n0, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
    dsimp only
    rw [Nat.add_sub_cancel]
    obtain ⟨k1, k2⟩ := hm0 m (by omega)
    have z := ζ0 m
    have e : ζ m * (2 - (2 - A m / ζ m + θ * √(lamL (l (m + n0)) (J (m + n0))))) = A m - θ * √(R m).lam := by rw [Rl']; field_simp; ring
    refine ⟨?_, by rw [e]; exact k2⟩
    by_contra hc
    have := mul_neg_of_pos_of_neg z (not_le.1 hc)
    linarith
  · refine (tendsto_add_atTop_iff_nat n0).1 ?_
    simp only [Nat.add_sub_cancel]
    have C0 : 0 ≤ C' := by have := (abs_nonneg _).trans (hf 0); simpa using this
    refine (law θ f cf C' |c'| ⟨C0, abs_nonneg _, fun y => (hf y).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩).congr fun m => ?_
    · have k1 : c' * |y| ≤ |c'| * |y| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at k1 ⊢
        exact (Real.exp_le_exp.2 k1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [h] at k1 ⊢
        exact (Real.exp_le_exp.2 (k1.trans (le_of_eq (by ring)))).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · have z := (ζ0 m).ne'
      have e : A m - θ * √(R m).lam = ζ m * (A m / ζ m - θ * √(lamL (l (m + n0)) (J (m + n0)))) := by rw [Rl']; field_simp
      rw [e, ← br m]
      congr 2; ring

/-- The masses are determined by the second moment, up to `√λ`. -/
lemma mass_unique {l b J a : ℕ → ℝ} (s : SeqLog l b J a) {Λ : ℕ → Finset Site} {κ : ℝ} {M2 m : ℕ → ℝ} (h0 : Tendsto M2 atTop (𝓝 0))
    (h3 : ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f)))
    (le : ∀ᶠ n in atTop, m n ≤ 2) (hm : Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (Λ n) fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) atTop (𝓝 (meanL κ fun y => y ^ 2))) :
    Tendsto m atTop (𝓝 0) := by
  have I0 := I4_pos
  have anti : ∀ {κ κ' : ℝ}, κ < κ' → (meanL κ' fun y => y ^ 2) < meanL κ fun y => y ^ 2 := fun h => by
    rw [meanL_eq, meanL_eq]; exact qav_anti I0 (mul_lt_mul_of_pos_right h I0)
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (lg_lam s)
    rwa [Real.sqrt_zero] at this
  have mono : ∀ n, ∀ M M' : ℝ, M ≤ M' → M' ≤ 2 → sqL (l n) (b n) (J n) (a n) M' (Λ n) ≤ sqL (l n) (b n) (J n) (a n) M (Λ n) := fun n M M' h h2 => by
    have e1 := sqL_SV (l n) (b n) (J n) (a n) (2 - M) (s.quartic n) (s.crit n).1.1 (s.pos n) (Λ n)
    have e2 := sqL_SV (l n) (b n) (J n) (a n) (2 - M') (s.quartic n) (s.crit n).1.1 (s.pos n) (Λ n)
    rw [sub_sub_cancel] at e1 e2
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (SV_mass (s.quartic n) (s.crit n).1.1 (s.pos n) (by linarith) (by linarith) _) (by positivity)
  have u := h3 1 (fun y => y ^ 2) (by fun_prop) sq_growth
  have v := h3 (-1) (fun y => y ^ 2) (by fun_prop) sq_growth
  have t : ∀ θ : ℝ, Tendsto (fun n => M2 n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using h0.add (rt.const_mul θ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (t (-1)) (t 1) ?_ ?_
  · filter_upwards [hm.eventually_lt v (anti (by linarith : κ + -1 < κ)), (t (-1)).eventually_le_const two_pos] with n h1 h2
    by_contra h
    exact absurd h1 (not_lt.2 (mono n _ _ (not_le.1 h).le h2))
  · filter_upwards [u.eventually_lt hm (anti (by linarith : κ < κ + 1)), le] with n h1 h2
    by_contra h
    exact absurd h1 (not_lt.2 (mono n _ _ (not_le.1 h).le h2))

/-- **The law of the average of a light field on the sphere, with one logarithm, and with bare masses that tend to zero**: as `FlatTriviality.light_log`. -/
theorem light_log_zero_of (RG : RGProf) : LightLogZero := by
  intro l b J a s
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  set u : ℕ → ℝ := fun n => l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n)) with hu
  have ut : Tendsto u atTop (𝓝 0) := s.small
  have Lt : ∀ t : ℕ, 0 ≤ Real.log (5 + 2 * (t : ℝ)) := fun t => Real.log_nonneg (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  -- the radii
  obtain ⟨T, Tt, hTn⟩ := diagN (P := fun n t => u n * (1 + Real.log (5 + 2 * (t : ℝ))) ≤ 1 / ((t : ℝ) + 1)) fun t => by
    have : Tendsto (fun n => u n * (1 + Real.log (5 + 2 * (t : ℝ)))) atTop (𝓝 0) := by simpa using ut.mul_const (1 + Real.log (5 + 2 * (t : ℝ)))
    exact this.eventually_le_const (by positivity)
  refine ⟨fun n => T n, tendsto_natCast_atTop_atTop.comp Tt, fun Λ inside grow' κ => ?_⟩
  have ab : ∀ n, ∀ x : Z4, ∀ i, |a n * (x i : ℝ)| ≤ a n * nrm x := fun n x i => by
    rw [abs_mul, abs_of_pos (s.pos n)]
    have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    exact mul_le_mul_of_nonneg_left h (s.pos n).le
  have grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n := fun r => (grow' r).mono fun n h x hx => h x fun i => (ab n x i).trans hx
  have ins : ∀ n, ∀ x ∈ Λ n, a n * nrm x ≤ T n := fun n x hx => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i).natAbs
    change nrm x = _ at hi
    have h := inside n x hx i
    rw [abs_mul, abs_of_pos (s.pos n)] at h
    rw [hi, Nat.cast_natAbs, Int.cast_abs]; exact h
  set N : ℕ → ℕ := fun n => ⌈(T n : ℝ) / a n⌉₊ + 1 with hN
  have LN : ∀ n, Λ n ⊆ zb (N n) := fun n x hx => mem_zb.2 (by
    have h : (nrm x : ℝ) ≤ T n / a n := by rw [le_div_iff₀ (s.pos n)]; have := ins n x hx; linarith
    have : (nrm x : ℝ) ≤ ⌈(T n : ℝ) / a n⌉₊ := h.trans (Nat.le_ceil _)
    have : nrm x ≤ ⌈(T n : ℝ) / a n⌉₊ := by exact_mod_cast this
    simp only [hN]; omega)
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have XL : ∀ n, X n ≤ (1 + Real.log (1 + 1 / a n)) * (1 + Real.log (5 + 2 * (T n : ℝ))) := fun n => by
    have ap := s.pos n
    have T0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have i0 : 0 < 1 / a n := by positivity
    have N1 : (N n : ℝ) ≤ T n * (1 / a n) + 2 := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (T n : ℝ) / a n)).le
      simp only [hN]; push_cast; rw [mul_one_div]; linarith
    have L1 : Real.log (1 + 2 * N n) ≤ Real.log (1 + 1 / a n) + Real.log (5 + 2 * (T n : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [mul_nonneg i0.le T0]
    have L2 : 0 ≤ Real.log (1 + 1 / a n) := Real.log_nonneg (by linarith)
    have := Lt (T n)
    simp only [hX]; nlinarith
  have qN : Tendsto (fun n => l n / J n ^ 2 * X n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (q0 n).le (by linarith [X1 n])) (hTn.mono fun n h => le_trans ?_ h) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Tt)
    calc _ ≤ l n / J n ^ 2 * ((1 + Real.log (1 + 1 / a n)) * (1 + Real.log (5 + 2 * (T n : ℝ)))) := mul_le_mul_of_nonneg_left (XL n) (q0 n).le
      _ = _ := by simp only [hu]; ring
  obtain ⟨_, _, _, _, _, _, _, h⟩ := log_core2 RG s (N := N) (fun n => Nat.le_add_left 1 _) LN grow qN
  obtain ⟨M2, h0, h1, -, h3⟩ := h κ
  exact ⟨⟨M2, h0, h1, h3⟩, fun m le hm => mass_unique s h0 h3 le hm⟩

end RealTime.Scale
