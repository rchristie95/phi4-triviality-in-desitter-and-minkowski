module

public import DSTriviality.ResSmall

/-!
# The covariance of the limit at small coupling

`cov_small`: the smeared two-point functions of the models with bare mass² `-2 - s_n`, `s_n → α(1-α)`, at small coupling converge to the free covariance with `Δ = α + 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF DSTriviality.Exit
open Light
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

lemma sP_pt (L : ℕ) (x : Z4) : pt (1 / (L : ℝ)) x = sP L x := by ext i; unfold pt sP; ring

variable {v : E4 → ℝ} {ρ δ M : ℝ}

/-- The support is in the region. -/
lemma tst_V (T : Tst v ρ δ M) {L : ℕ} (L0 : 0 < L) {V : Finset Z4} (reg : ∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ (ρ + 1 / δ) * L) → (L : ℝ) ≤ (ρ + 1 / δ) * x 3 → x ∈ V) {x : Z4} (hx : v (sP L x) ≠ 0) : x ∈ V := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  have d0 := T.δ0
  have r0 := T.ρ0
  have f := T.far _ hx
  have lo := T.low _ hx
  change δ ≤ (x 3 : ℝ) / L at lo
  rw [le_div_iff₀ l0] at lo
  have x3 : (0 : ℝ) < x 3 := lt_of_lt_of_le (by positivity) lo
  refine reg x (fun i => ?_) ?_
  · have := (norm_le_pi_norm (sP L x) i).trans f
    rw [Real.norm_eq_abs, sP, abs_div, abs_of_pos l0, div_le_iff₀ l0] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by have : 0 < 1 / δ := by positivity
                                                      linarith) l0.le)
  · have : (L : ℝ) ≤ 1 / δ * x 3 := by rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
    nlinarith

lemma tst_sum (T : Tst v ρ δ M) {L : ℕ} (L0 : 0 < L) (V : Finset Z4) : ∑ x : V, |v (sP L x)| ≤ M * (2 * ρ + 3) ^ 4 * (L : ℝ) ^ 4 := by
  have l1 : (1 : ℝ) ≤ L := by exact_mod_cast L0
  have l0 : (0 : ℝ) < L := by linarith
  have h := l1_bd T (a := 1 / (L : ℝ)) (by positivity) ((div_le_one l0).2 l1) V
  rw [Finset.sum_coe_sort V fun x => |v (sP L x)|]
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L : ℝ) ^ 3)
  rw [Finset.mul_sum] at h'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h'.trans (le_of_eq (by field_simp)))
  unfold la
  rw [sP_pt, abs_mul, abs_of_pos (by positivity : 0 < (1 / (L : ℝ)) ^ 3)]; field_simp

lemma tst_Fc (q : ℝ) (T : Tst v ρ δ M) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y, 0 < y 3 → |v y| ≤ c * Fc q y := by
  have cs : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) ρ) fun y hy => mem_closedBall_zero_iff.2 (T.far y hy)
  have ts : tsupport v ⊆ {y | 0 < y 3} := (closure_minimal (t := {y : E4 | δ ≤ y 3}) (fun y hy => T.low y hy) (isClosed_le continuous_const (by fun_prop))).trans fun y (hy : δ ≤ y 3) => T.δ0.trans_le hy
  have ta : tsupport (fun y => |v y|) ⊆ tsupport v := closure_mono fun y hy => fun k : v y = 0 => hy (by simp only [k, abs_zero])
  exact le_Fc q (g := fun y => |v y|) T.cont.abs (cs.comp_left (g := fun t : ℝ => |t|) abs_zero) (ta.trans ts)

lemma pc_low {q : ℝ} (q0 : 0 ≤ q) {d : ℝ} (d0 : 0 < d) {y : E4} (h : d ≤ y 3) : pc q y ≤ 1 / d := by
  have y0 := d0.trans_le h
  rw [pc_om, one_div]
  exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (DSTriviality.BF.om_pos y0).le DSTriviality.BF.om_le q0)).trans (inv_anti₀ d0 h)

/-- Models at vanishing coupling, as in `SeqSmall`. -/
structure VSeq (C q : ℝ) (l mu s : ℕ → ℝ) (L H : ℕ → ℕ) (V : ℕ → Finset Z4) (β : ℝ) : Prop where
  quartic : ∀ n, 0 < l n
  scale : Tendsto L atTop atTop
  slab : ∀ n, ∀ x ∈ V n, 0 < x 3 ∧ x 3 ≤ H n
  grow : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ r * L n) → (L n : ℝ) ≤ r * x 3 → x ∈ V n
  small : Tendsto (fun n => l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2 * (1 + Real.log (1 + H n)) ^ 2) atTop (𝓝 0)
  s0 : ∀ n, 0 ≤ s n
  lim : Tendsto s atTop (𝓝 β)
  half : ∀ᶠ n in atTop, Kq C q * s n ≤ 1 / 2

section seq
variable {C α q q' : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (a1 : 1 / 2 < α) (a2 : α ≤ 1) (q1 : 1 < q) (qq : q < q') (q2 : q' < 2) (qa : q' ≤ 1 + α)
  {l mu s : ℕ → ℝ} {L H : ℕ → ℕ} {V : ℕ → Finset Z4} (Q : VSeq C q l mu s L H V (α * (1 - α)))
include I a1 a2 q1 qq q2 qa Q

/-- **The smeared resolvent against the smeared covariance `Gc`.** -/
lemma res_lt {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) {η : ℝ} (η0 : 0 < η) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n in atTop,
    |∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * (1 / (L n : ℝ) ^ 8 * Gc α ε (sP (L n) x) (sP (L n) y))
      - 4 * Real.pi ^ 2 * L1 α * ∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * ((Jc (nphi (l n) (mu n)) : ℝ) / (L n : ℝ) ^ 6 * RR (l n) (mu n) (s n) (V n) x y)| ≤ η := by
  classical
  have hα : -(1 / 2) < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos (by linarith : -1 < α)
  have q22 : q < 2 := qq.trans q2
  have C1 := (I one_pos 0).one
  have K0 := Kq_pos (C := C) q1 q22
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  have d1 := T1.δ0
  have d2 := T.δ0
  have Tχ := cut_tst T.ρ0 T.δ0
  set χ := cut ρ δ with hχ
  obtain ⟨cf, cf0, hcf⟩ := tst_Fc q T1
  set c0 := 4 * Real.pi ^ 2 * L1 α with hc0
  have c00 : 0 < c0 := by positivity
  set A1 := M1 * (2 * ρ1 + 3) ^ 4 with hA1
  set A2 := M * (2 * ρ + 3) ^ 4 with hA2
  have A10 : 0 ≤ A1 := by have := T1.M0; have := T1.ρ0; positivity
  have A20 : 0 ≤ A2 := by have := T.M0; have := T.ρ0; positivity
  -- the far part
  set r := min (δ / 2) 1 with hr
  have r0 : 0 < r := lt_min (by positivity) one_pos
  obtain ⟨c, c1, hc⟩ := dq_low r0 T.ρ0
  obtain ⟨Cs, Cs0, hS⟩ := Sc_Fc hα (R := ρ) (half_pos c1) d2
  set P := A1 * A2 * (2 * Cs * Kq C q * (1 / δ1)) + 1 with hP
  have P0 : 0 < P := by positivity
  set k := 2 * (cf * Kq C q) * (1 / (δ / 4)) + 1 with hk
  have k0 : 0 < k := by positivity
  have J0 := (src0 hα T Tχ).eventually_le_const (by positivity : 0 < η / (8 * k))
  obtain ⟨ε1, e10, hε1⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0:ℝ))).1 J0
  have e10 : 0 < ε1 := e10
  refine ⟨min ε1 (√(η / (4 * P))), lt_min e10 (by positivity), fun ε εp εe => ?_⟩
  have J1 := hε1 ⟨εp, εe.trans (min_le_left _ _)⟩
  have e2 : ε ^ 2 * P ≤ η / 4 := by
    have := pow_le_pow_left₀ εp.le (εe.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at this
    calc _ ≤ η / (4 * P) * P := mul_le_mul_of_nonneg_right this P0.le
      _ = _ := by field_simp
  -- the comparison
  set η1 := η / (4 * (A1 * A2 * (1 / δ1) + 1)) with hη1
  have η10 : 0 < η1 := by positivity
  obtain ⟨r', κ0, L0, τ, r'0, k00, τ0, cmp⟩ := RR_cov I a1 a2 q1 qq q2 qa εp d2 T.ρ0 η10
  -- the Riemann sum
  set a : ℕ → ℝ := fun n => 1 / ((max (L n) 1 : ℕ) : ℝ) with ha
  have a0 : ∀ n, 0 < a n := fun n => by have : 0 < max (L n) 1 := by omega
                                        have : (0 : ℝ) < ((max (L n) 1 : ℕ) : ℝ) := by exact_mod_cast this
                                        simp only [ha]; positivity
  have at0 : Tendsto a atTop (𝓝 0) := by
    simp only [ha, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => le_max_left (L n) 1) Q.scale))
  set F : E4 × E4 → ℝ := fun z => χ z.1 * ww h z.2 * Sc α ε z.1 z.2 with hF
  obtain ⟨Hc, CH, CH0, Hb⟩ := prod_ok Tχ T (Sc_cont hα εp)
  have RO := riemO (H := F) Hc (C := max CH (c0 * M)) (R := ρ + 2) (u := fun X => c0 * (χ X * ww h X)) (le_max_of_le_left CH0) (by have := T.ρ0; linarith) (fun z => (Hb z).trans (le_max_left _ _))
    (fun z hz => ⟨Tχ.far _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)), (T.far _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (by linarith)⟩)
    (continuous_const.mul (Tχ.cont.mul T.cont)) (fun X => le_max_of_le_right (by
      rw [abs_mul c0, abs_mul (χ X), abs_of_pos c00]
      refine mul_le_mul_of_nonneg_left ?_ c00.le
      calc _ ≤ 1 * M := mul_le_mul (Tχ.bd _) (T.bd _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _)) (fun X hX => Tχ.far _ (left_ne_zero_of_mul (right_ne_zero_of_mul hX))) a0 at0
  have J2 := RO.eventually_le_const (u := η / (4 * k)) (lt_of_le_of_lt J1 (div_lt_div_of_pos_left η0 (by positivity) (by linarith)))
  have LR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp Q.scale
  have gρ := T.ρ0
  filter_upwards [J2, Q.scale.eventually_gt_atTop 0, LR.eventually_ge_atTop L0, LR.eventually_ge_atTop (Kq C q), Q.small.eventually_le_const k00, Q.small.eventually_le_const (cq_pos (C := C) q1 q22 C1), Q.half,
    Q.lim.eventually (Metric.closedBall_mem_nhds _ τ0), Q.grow r' r'0, Q.grow (ρ + 1 / δ) (by positivity), Q.grow (ρ + 2 + 1 / (δ / 4)) (by positivity)] with n j2 Ln L1n L2n sm1 sm2 hs hτ g1 g2 g3
  have hl := Q.quartic n
  have hV := Q.slab n
  have s0 := Q.s0 n
  have lp : (0 : ℝ) < L n := by exact_mod_cast Ln
  have an : a n = 1 / (L n : ℝ) := by simp only [ha]; rw [max_eq_left (by omega)]
  rw [an] at j2
  simp only [sP_pt] at j2
  have j0 := Jp (mu := mu n) hl
  set J : ℝ := (Jc (nphi (l n) (mu n)) : ℝ) with hJ
  set Rn := RR (l n) (mu n) (s n) (V n) with hRn
  have Rnn : ∀ x y, 0 ≤ Rn x y := RR_nn hl I q1 q22 sm2 L2n hV s0 hs
  have Rsy : ∀ x y, Rn x y = Rn y x := RR_sy hl I q1 q22 sm2 L2n hV s0 hs
  have row := fun {g : V n → ℝ} {c : ℝ} => RR_row hl I q1 q22 sm2 L2n hV s0 hs (g := g) (c := c)
  have cm := cmp hl sm1 L1n hV g1 s0 hs (by rw [← Real.dist_eq]; exact hτ)
  have L1' := tst_sum T1 Ln (V n)
  have L2' := tst_sum T Ln (V n)
  have p3 : ∀ x : V n, 0 < sP (L n) x 3 := sP3 hl hV lp
  set S : V n → V n → ℝ := fun v y => 1 / (L n : ℝ) ^ 4 * Sc α ε (sP (L n) v) (sP (L n) y) with hSd
  have χ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1 := fun X => ⟨le_max_left _ _, (le_abs_self _).trans (Tχ.bd X)⟩
  have far1 : ∀ v : V n, (1 - χ (sP (L n) v)) * ww h (sP (L n) v) = 0 := fun v => by
    by_contra q
    have u0 := right_ne_zero_of_mul q
    have x1 : χ (sP (L n) v) ≠ 1 := fun k' => (left_ne_zero_of_mul q) (by rw [k', sub_self])
    rcases cut_one T.δ0 x1 with k' | k'
    · linarith [T.low _ u0]
    · linarith [T.far _ u0]
  have SP := split_id (fun x : V n => ww f (sP (L n) x)) (fun y : V n => ww h (sP (L n) y)) (fun v : V n => χ (sP (L n) v)) (fun x y => J / (L n : ℝ) ^ 6 * Rn x y) (fun x y => 1 / (L n : ℝ) ^ 8 * Gc α ε (sP (L n) x) (sP (L n) y)) S (fun _ _ => 0) c0
    (fun x y => mul_nonneg (by positivity) (Rnn x y)) far1
  refine SP.trans ?_
  have Z2 : ∑ x : V n, ∑ y : V n, |ww f (sP (L n) x)| * |ww h (sP (L n) y)| * |(0 : ℝ)| = 0 := by simp
  rw [Z2, add_zero]
  -- the first term
  have P1 : ∑ x : V n, ∑ y : V n, |ww f (sP (L n) x)| * |ww h (sP (L n) y)| * |1 / (L n : ℝ) ^ 8 * Gc α ε (sP (L n) x) (sP (L n) y) - (∑ v, J / (L n : ℝ) ^ 6 * Rn x v * S v y + 0)| ≤ η / 4 := by
    refine (dbl_bd (m := 1 / (L n : ℝ) ^ 8 * (η1 * (1 / δ1))) (by positivity) (fun x y hx hy => ?_) L1' L2').trans (le_trans (le_of_eq (?_ : _ = η1 * (A1 * A2 * (1 / δ1)))) ?_)
    · have c := cm (sP (L n) y) (T.low _ hy) (T.far _ hy) x
      have e : 1 / (L n : ℝ) ^ 8 * Gc α ε (sP (L n) x) (sP (L n) y) - (∑ v, J / (L n : ℝ) ^ 6 * Rn x v * S v y + 0) = -(1 / (L n : ℝ) ^ 8 * (∑ v, Rn x v * (J / (L n : ℝ) ^ 2 * Sc α ε (sP (L n) v) (sP (L n) y)) - Gc α ε (sP (L n) x) (sP (L n) y))) := by
        rw [mul_sub, Finset.mul_sum, add_zero, neg_sub]
        congr 1
        exact Finset.sum_congr rfl fun v _ => by rw [hSd]; field_simp
      rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / (L n : ℝ) ^ 8)]
      exact mul_le_mul_of_nonneg_left (c.trans (mul_le_mul_of_nonneg_left (pc_low (by linarith) d1 (T1.low _ hx)) η10.le)) (by positivity)
    · rw [hA1, hA2]; field_simp
    · rw [hη1]
      calc _ = η / 4 * (A1 * A2 * (1 / δ1) / (A1 * A2 * (1 / δ1) + 1)) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  -- the source near the support
  have P3 : ∑ v : V n, (∑ x : V n, |ww f (sP (L n) x)| * (J / (L n : ℝ) ^ 6 * Rn x v)) * |χ (sP (L n) v) * (∑ y : V n, ww h (sP (L n) y) * S v y - c0 * ww h (sP (L n) v))| ≤ η / 4 := by
    have s1 : ∀ v : V n, χ (sP (L n) v) * (∑ y : V n, ww h (sP (L n) y) * S v y - c0 * ww h (sP (L n) v)) = (1 / (L n : ℝ)) ^ 4 * ∑' q : Z4, F (sP (L n) v, sP (L n) q) - c0 * (χ (sP (L n) v) * ww h (sP (L n) v)) := fun v => by
      rw [tsum_eq_sum (s := V n) fun q hq => ?_]
      · rw [← Finset.sum_coe_sort (V n), mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [hSd, hF]; dsimp only; ring
        · ring
      · by_contra k'
        exact hq (tst_V T Ln g2 (right_ne_zero_of_mul (left_ne_zero_of_mul k')))
    have s2 : ∀ v : V n, (∑ x : V n, |ww f (sP (L n) x)| * (J / (L n : ℝ) ^ 6 * Rn x v)) * |χ (sP (L n) v) * (∑ y : V n, ww h (sP (L n) y) * S v y - c0 * ww h (sP (L n) v))|
        ≤ k * (1 / (L n : ℝ)) ^ 4 * |(1 / (L n : ℝ)) ^ 4 * ∑' q : Z4, F (sP (L n) v, sP (L n) q) - c0 * (χ (sP (L n) v) * ww h (sP (L n) v))| := fun v => by
      rw [s1]
      by_cases qχ : χ (sP (L n) v) = 0
      · have : (1 / (L n : ℝ)) ^ 4 * ∑' q : Z4, F (sP (L n) v, sP (L n) q) - c0 * (χ (sP (L n) v) * ww h (sP (L n) v)) = 0 := by simp only [hF, qχ]; simp
        rw [this]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have r1 := (le_abs_self _).trans (row (g := fun x => |ww f (sP (L n) x)|) cf0 (fun x => by rw [abs_abs]; exact hcf _ (p3 x)) v)
        have r2 := mul_le_mul_of_nonneg_left (r1.trans (mul_le_mul_of_nonneg_left (pc_low (by linarith) (by positivity : 0 < δ / 4) (Tχ.low _ qχ)) (by positivity))) (by positivity : 0 ≤ J / (L n : ℝ) ^ 6)
        rw [Finset.mul_sum] at r2
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by rw [Rsy x v]; ring)) (r2.trans ?_)
        calc _ = 2 * (cf * Kq C q) * (1 / (δ / 4)) * (1 / (L n : ℝ)) ^ 4 := by rw [← hJ]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine (Finset.sum_le_sum fun v _ => s2 v).trans ?_
    have s3 : ∑' v : Z4, |(1 / (L n : ℝ)) ^ 4 * ∑' q : Z4, F (sP (L n) v, sP (L n) q) - c0 * (χ (sP (L n) v) * ww h (sP (L n) v))| = ∑ v : V n, |(1 / (L n : ℝ)) ^ 4 * ∑' q : Z4, F (sP (L n) v, sP (L n) q) - c0 * (χ (sP (L n) v) * ww h (sP (L n) v))| := by
      rw [tsum_eq_sum (s := V n) fun v hv => ?_, ← Finset.sum_coe_sort (V n)]
      have qχ : χ (sP (L n) v) = 0 := by by_contra k'; exact hv (tst_V Tχ Ln g3 k')
      simp only [hF, qχ]; simp
    rw [s3] at j2
    rw [← Finset.mul_sum, mul_assoc]
    calc _ ≤ k * (η / (4 * k)) := mul_le_mul_of_nonneg_left j2 k0.le
      _ = _ := by field_simp
  -- the source far from the support
  have P4 : ∑ x : V n, ∑ y : V n, |ww f (sP (L n) x)| * |ww h (sP (L n) y)| * ∑ v : V n, J / (L n : ℝ) ^ 6 * Rn x v * |(1 - χ (sP (L n) v)) * S v y| ≤ η / 4 := by
    refine (dbl_bd (m := 1 / (L n : ℝ) ^ 8 * (ε ^ 2 * (2 * Cs * Kq C q * (1 / δ1)))) (by positivity) (fun x y hx hy => ?_) L1' L2').trans (le_trans (le_of_eq (?_ : _ = ε ^ 2 * (A1 * A2 * (2 * Cs * Kq C q * (1 / δ1))))) (le_trans ?_ e2))
    · have t : ∀ v : V n, |(1 - χ (sP (L n) v)) * Sc α ε (sP (L n) v) (sP (L n) y)| ≤ Cs * ε ^ 2 * Fc q (sP (L n) v) := fun v => by
        have F0 := (Fc_pos (q := q) (p3 v)).le
        by_cases qχ : χ (sP (L n) v) = 1
        · rw [qχ, sub_self, zero_mul, abs_zero]; positivity
        · have x01 := χ01 (sP (L n) v)
          have dist : r ≤ ‖sP (L n) v - sP (L n) y‖ := by
            rcases cut_one T.δ0 qχ with k' | k'
            · refine (min_le_left _ _).trans ?_
              refine le_trans ?_ (norm_le_pi_norm _ 3)
              rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
              refine le_trans ?_ (le_abs_self _)
              linarith [T.low _ hy]
            · refine (min_le_right _ _).trans ?_
              have := norm_sub_norm_le (sP (L n) v) (sP (L n) y)
              linarith [T.far _ hy]
          have sep : r ^ 2 ≤ dq (sP (L n) v) (sP (L n) y) := (pow_le_pow_left₀ r0.le dist 2).trans (S4.sq_sum_ge _)
          have cc := hc (sP (L n) v) (sP (L n) y) (T.far _ hy)
          have S0 := Sc_nn hα εp (p3 v) (d2.trans_le (T.low _ hy))
          have B := hS ε (sP (L n) v) (sP (L n) y) εp (p3 v) (T.low _ hy) ((le_abs_self _).trans ((norm_le_pi_norm (sP (L n) y) 3).trans (T.far _ hy))) (by nlinarith [sq_nonneg ε])
          rw [abs_mul, abs_of_nonneg S0, abs_of_nonneg (by linarith)]
          exact (mul_le_of_le_one_left S0 (by linarith)).trans (B.trans (mul_le_mul_of_nonneg_left (pc_anti (qq.le.trans qa) (p3 v)).2 (by positivity)))
      have r1 := (le_abs_self _).trans (row (c := Cs * ε ^ 2) (g := fun v => |(1 - χ (sP (L n) v)) * Sc α ε (sP (L n) v) (sP (L n) y)|) (by positivity) (fun v => by rw [abs_abs]; exact t v) x)
      have r2 := mul_le_mul_of_nonneg_left (r1.trans (mul_le_mul_of_nonneg_left (pc_low (by linarith) d1 (T1.low _ hx)) (by positivity))) (by positivity : 0 ≤ J / (L n : ℝ) ^ 6 * (1 / (L n : ℝ) ^ 4))
      rw [Finset.mul_sum] at r2
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (r2.trans (le_of_eq (by rw [← hJ]; field_simp)))
      rw [hSd]; dsimp only
      rw [mul_left_comm, abs_mul (1 / (L n : ℝ) ^ 4), abs_of_pos (by positivity : 0 < 1 / (L n : ℝ) ^ 4)]; ring
    · rw [hA1, hA2]; field_simp
    · exact mul_le_mul_of_nonneg_left (by rw [hP]; linarith) (by positivity)
  linarith

/-- **The covariances converge.** -/
theorem cov_small (q3 : 3 / 2 < q) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun n => ∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * ((Jc (nphi (l n) (mu n)) : ℝ) / (L n : ℝ) ^ 6 * Spin.G (nphi (l n) (mu n)) (res (phiK (Jc (nphi (l n) (mu n))) (-2 - s n)) (V n)) x y))
      atTop (𝓝 (∫ z, dens (greenA α) f h z)) := by
  have hα : -(1 / 2) < α := by linarith
  have pi0 := Real.pi_pos
  have l0 := L1_pos (by linarith : -1 < α)
  have q22 : q < 2 := qq.trans q2
  have C1 := (I one_pos 0).one
  have K0 := Kq_pos (C := C) q1 q22
  obtain ⟨ρ1, δ1, M1, T1⟩ := tst_ww hf
  obtain ⟨ρ, δ, M, T⟩ := tst_ww hh
  have d1 := T1.δ0
  have d2 := T.δ0
  have r1 := T1.ρ0
  have r2 := T.ρ0
  set c0 := 4 * Real.pi ^ 2 * L1 α with hc0
  have p0 : 0 < c0 := by positivity
  have LR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp Q.scale
  -- the resolvents
  have HR : Tendsto (fun n => ∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * ((Jc (nphi (l n) (mu n)) : ℝ) / (L n : ℝ) ^ 6 * RR (l n) (mu n) (s n) (V n) x y)) atTop (𝓝 (∫ z, dens (greenA α) f h z)) := by
    suffices H : Tendsto (fun n => c0 * ∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * ((Jc (nphi (l n) (mu n)) : ℝ) / (L n : ℝ) ^ 6 * RR (l n) (mu n) (s n) (V n) x y)) atTop (𝓝 (c0 * ∫ z, dens (greenA α) f h z)) by
      have := H.const_mul c0⁻¹
      simpa only [inv_mul_cancel_left₀ p0.ne'] using this
    refine Metric.tendsto_nhds.2 fun η η0 => ?_
    obtain ⟨ε0, e0, H⟩ := res_lt I a1 a2 q1 qq q2 qa Q hf hh (by positivity : 0 < η / 4)
    have l0 := Metric.tendsto_nhds.1 (expl0 hα hf hh) (η / 4) (by positivity)
    have l00 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc 0 ε0 := Ioc_mem_nhdsGT e0
    obtain ⟨ε, h1, h2, h3⟩ := (l0.and l00).exists
    -- the Riemann sum at fixed `ε`
    set a : ℕ → ℝ := fun n => 1 / ((max (L n) 1 : ℕ) : ℝ) with ha
    have a0 : ∀ n, 0 < a n := fun n => by have : 0 < max (L n) 1 := by omega
                                          have : (0 : ℝ) < ((max (L n) 1 : ℕ) : ℝ) := by exact_mod_cast this
                                          simp only [ha]; positivity
    have at0 : Tendsto a atTop (𝓝 0) := by
      simp only [ha, one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => le_max_left (L n) 1) Q.scale))
    obtain ⟨Hc, CH, CH0, Hb⟩ := prod_ok T1 T (Gc_cont hα h2)
    have RH := riemH Hc CH0 (R := max ρ1 ρ) Hb (fun z hz => ⟨(T1.far _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (le_max_left _ _), (T.far _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))).trans (le_max_right _ _)⟩) a0 at0
    have RD : Tendsto (fun n => ∑ x : V n, ∑ y : V n, ww f (sP (L n) x) * ww h (sP (L n) y) * (1 / (L n : ℝ) ^ 8 * Gc α ε (sP (L n) x) (sP (L n) y))) atTop (𝓝 (∫ z : E4 × E4, ww f z.1 * ww h z.2 * Gc α ε z.1 z.2)) := by
      refine RH.congr' ?_
      filter_upwards [Q.scale.eventually_gt_atTop 0, Q.grow (ρ1 + 1 / δ1) (by positivity), Q.grow (ρ + 1 / δ) (by positivity)] with n Ln g1 g2
      have an : a n = 1 / (L n : ℝ) := by simp only [ha]; rw [max_eq_left (by omega)]
      rw [an]
      simp only [sP_pt]
      rw [tsum_eq_sum (s := V n ×ˢ V n) fun q hq => ?_, Finset.sum_product, Finset.mul_sum, ← Finset.sum_coe_sort (V n)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (V n)]
        exact Finset.sum_congr rfl fun y _ => by ring
      · by_contra k
        exact hq (Finset.mem_product.2 ⟨tst_V T1 Ln g1 (left_ne_zero_of_mul (left_ne_zero_of_mul k)), tst_V T Ln g2 (right_ne_zero_of_mul (left_ne_zero_of_mul k))⟩)
    filter_upwards [H ε h2 h3, Metric.tendsto_nhds.1 RD (η / 4) (by positivity)] with n k1 k2
    rw [Real.dist_eq] at h1 k2 ⊢
    rw [abs_lt] at h1 k2 ⊢
    rw [abs_le] at k1
    constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, k2.1, k2.2]
  -- the two-point functions
  obtain ⟨cf, cf0, hcf⟩ := tst_Fc q T1
  obtain ⟨ch, ch0, hch⟩ := tst_Fc q T
  obtain ⟨Mt, Mt0, hMt⟩ := hs_sum q3
  have D : Tendsto (fun n => 2 ^ 27 * cf * ch * Kq C q ^ 2 * C ^ 2 * s n * Mt * (l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2 * (1 + Real.log (1 + H n)) ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := 2 ^ 27 * cf * ch * Kq C q ^ 2 * C ^ 2)).mul Q.lim).mul (tendsto_const_nhds (x := Mt))).mul Q.small
    rwa [mul_zero] at this
  refine (tendsto_iff_of_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ D)).1 HR
  filter_upwards [Q.scale.eventually_gt_atTop 0, LR.eventually_ge_atTop (Kq C q), Q.small.eventually_le_const (cq_pos (C := C) q1 q22 C1), Q.half] with n Ln L2n sm2 hs
  have hl := Q.quartic n
  have hV := Q.slab n
  have lp : (0 : ℝ) < L n := by exact_mod_cast Ln
  have p3 : ∀ x : V n, 0 < sP (L n) x 3 := sP3 hl hV lp
  have s0 := Q.s0 n
  rw [dist_comm, Real.dist_eq]
  refine (RR_two hl I q1 q22 sm2 L2n hV s0 hs cf0 ch0 (fun x => hcf _ (p3 x)) (fun x => hch _ (p3 x)) (hMt _ Ln _ fun x hx => (hV x hx).1)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have X1 : 1 ≤ 1 + Real.log (1 + H n) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  nlinarith
end seq

end FlatTriviality
