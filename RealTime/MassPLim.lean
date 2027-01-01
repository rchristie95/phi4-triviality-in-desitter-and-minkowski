import RealTime.MassPLaw
import RealTime.MassQF
/-!
# Large masses, part 3: the average over the sphere for `t ≤ 0`

`up_lim`: `t_n / Zs(a_n) → τ`, `-3/2 < τ`, gives the second moment of a free field of mass `M² = 2(1-τ)`.  `up_conv`: the converse.  `up_gauss`: all averages are asymptotically Gaussian, for every sequence `t_n ≤ 0`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The variance of an average is at most `‖h‖²` times the one of the constant function, `t ≤ 0`. -/
lemma var_le {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : t ≤ 0) (hσ : bx_IsSt l b a t σ) (h : C(S4, ℝ)) :
    ∫ φ, (bx_latSys a σ).fld h φ ^ 2 ∂(σ : Measure (Site → ℝ)) ≤ ‖h‖ ^ 2 * (bx_latSys a σ).S := by
  obtain ⟨μ, hμ⟩ := ex_st hl hb a 0
  refine le_of_tendsto_of_tendsto' (sec_neg hl a0 a1 t0 hσ h) ((c2s_neg hl a0 a1 t0 hσ).const_mul (‖h‖ ^ 2)) fun N => ?_
  unfold c2s
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have k : ∀ x : Z4, |bxS_w a x * h (stereo fun i => a * x i)| ≤ ‖h‖ * bxS_w a x := fun x => by
    rw [abs_mul, abs_of_nonneg (bxS_w_nn a0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (bxS_w_nn a0 x)
  have p := mul_le_mul (k x) (k y) (abs_nonneg _) ((abs_nonneg _).trans (k x))
  rw [← abs_mul] at p
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans p) (c2_up hl t0 hσ hμ x y).1).trans (le_of_eq (by ring))

section
variable {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) {T : bx_Fam} {q : ℕ} (G : sh_Geo T q) (hq : 12 ≤ q) (L : TorLim T l b r)
include hl hl4 hb r0 G hq L

omit r0 in
/-- **The second moment for `t ≤ 0`.** -/
theorem up_tau {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {τ : ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (τ0 : -(3 / 2) < τ) (τ1 : τ < 1) (hτ : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := by
  have := (L.lim a t τ a0 ha (Or.inr ⟨t0, τ0, τ1⟩) hτ).add (up_near hl hl4 hb G hq L a0 ha t0 hσ)
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- **The converse**, `M² < 5`. -/
theorem up_conv {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {M2 : ℝ} (M0 : 0 < M2) (M5 : M2 < 5) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (S : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / M2))) : 2 ≤ M2 ∧ Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 (1 - M2 / 2)) := by
  have v := bx_vv_pos
  have p := L.pos r0 a0 ha
  have ST : Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 (r * bx_vv / M2)) := by
    have := S.sub (up_near hl hl4 hb G hq L a0 ha t0 hσ)
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  -- the comparison sequence
  have cmp : ∀ τ', -(3 / 2) < τ' → τ' ≤ 0 → ∃ s : ℕ → ℝ, (∀ᶠ n in atTop, T.tau (a n) (s n) = τ') ∧ Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (s n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ')))) := fun τ' h0 h1 => by
    have e : ∀ᶠ n in atTop, T.tau (a n) (min 0 (2 * T.zs (a n) / T.ra (a n) * τ')) = τ' := by
      filter_upwards [p] with n ⟨z0, h⟩
      have r1 : 0 < T.ra (a n) := by linarith
      have : 0 < 2 * T.zs (a n) / T.ra (a n) := by positivity
      rw [min_eq_right (by nlinarith)]
      unfold bx_Fam.tau; field_simp
    exact ⟨_, e, L.lim a _ τ' a0 ha (Or.inr ⟨fun n => min_le_left _ _, h0, by linarith⟩) (tendsto_const_nhds.congr' (e.mono fun n h => h.symm))⟩
  have tm : ∀ {n : ℕ} {s s' : ℝ}, 0 < T.zs (a n) ∧ r / 2 < T.ra (a n) → T.tau (a n) s ≤ T.tau (a n) s' → s ≤ s' := fun {n s s'} ⟨z0, h⟩ k => by
    have r1 : 0 < T.ra (a n) := by linarith
    unfold bx_Fam.tau at k
    rw [div_le_div_iff_of_pos_right (by positivity)] at k
    exact le_of_mul_le_mul_left k r1
  have tn : ∀ᶠ n in atTop, T.tau (a n) (t n) ≤ 0 := by
    filter_upwards [p] with n ⟨z0, h⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (t0 n)) (by linarith)
  have M1 : 2 ≤ M2 := by
    have l0 := L.lim a (fun _ => 0) 0 a0 ha (Or.inl ⟨fun _ => le_rfl, one_pos⟩) (by simp [bx_Fam.tau])
    have := le_of_tendsto_of_tendsto' ST l0 fun n => L.mono (a n) (t0 n)
    rw [sub_zero, mul_one, div_le_div_iff₀ M0 two_pos] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨M1, tendsto_order.2 ⟨fun τ' h => ?_, fun τ' h => ?_⟩⟩
  · have h2 : -(3 / 2) < max τ' ((-(3 / 2) + (1 - M2 / 2)) / 2) := lt_max_of_lt_right (by linarith)
    have h3 : max τ' ((-(3 / 2) + (1 - M2 / 2)) / 2) < 1 - M2 / 2 := max_lt h (by linarith)
    set τ1 := max τ' ((-(3 / 2) + (1 - M2 / 2)) / 2) with hτ1
    obtain ⟨s, e, Ls⟩ := cmp τ1 h2 (by linarith)
    have lt : r * bx_vv / (2 * (1 - τ1)) < r * bx_vv / M2 := div_lt_div_of_pos_left (by positivity) M0 (by linarith)
    filter_upwards [e, p, Ls.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), ST.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e3 e4 e5
    have le1 : τ' ≤ τ1 := le_max_left _ _
    refine le1.trans_lt (not_le.1 fun k => ?_)
    rw [← e1] at k
    have : (T.sys l (2 * b - 8) (a n) (t n)).S ≤ (T.sys l (2 * b - 8) (a n) (s n)).S := L.mono (a n) (tm e3 k)
    linarith
  · rcases lt_or_ge 0 τ' with h1 | h1
    · exact tn.mono fun n h => h.trans_lt h1
    · obtain ⟨s, e, Ls⟩ := cmp τ' (by linarith) h1
      have lt : r * bx_vv / M2 < r * bx_vv / (2 * (1 - τ')) := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      filter_upwards [e, p, ST.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), Ls.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e3 e4 e5
      refine not_le.1 fun k => ?_
      rw [← e1] at k
      have : (T.sys l (2 * b - 8) (a n) (s n)).S ≤ (T.sys l (2 * b - 8) (a n) (t n)).S := L.mono (a n) (tm e3 k)
      linarith

/-- The second moment at the conformal point. -/
lemma zero_lim {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (hμ : ∀ n, bx_IsSt l b (a n) 0 (μ n)) : Tendsto (fun n => (bx_latSys (a n) (μ n)).S) atTop (𝓝 (r * bx_vv / 2)) := by
  have := up_tau hl hl4 hb G hq L (τ := 0) a0 ha (fun _ => le_rfl) hμ (by norm_num) one_pos (by simp [bx_Fam.tau])
  rwa [sub_zero, mul_one] at this

/-- **A Gaussian limit for `t ≤ 0`**, if the variance converges. -/
theorem up_chf {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (h : C(S4, ℝ)) {v : ℝ}
    (V : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have hl4' : 0 < l / 4 := by positivity
  obtain ⟨⟨μ, hμ⟩, -⟩ := (heavy_phi_site hl4' b).1.2.2.1 1 1 2 hb le_rfl
  have v := bx_vv_pos
  exact gaussN hl hb a0 ha t0 hσ hμ (by positivity) (zero_lim hl hl4 hb r0 G hq L a0 ha fun n => state0 hl hμ (a n)) h V

/-- **The free field for `-3/2 < τ ≤ 0`**: the average against every smooth `h = -ΔG + 2(1-τ) G` has the limit of `√r` times the free field of mass `M² = 2(1-τ)`. -/
theorem up_free {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {τ : ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (τ0 : -(3 / 2) < τ) (hτ : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) (h : C(S4, ℝ)) {J H : R5 → ℝ} (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (eh : ∀ p : S4, h p = H p) (e : ∀ p : S4, H p = -sphLap J p + 2 * (1 - τ) * J p) :
    Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ p : S4, J p * h p ∂area)) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * ∫ p : S4, J p * h p ∂area) / 2))) := by
  have V : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ p : S4, J p * h p ∂area)) := by
    obtain ⟨Λ, hΛ⟩ := L.S0
    have k := L.two h J H a t τ hJ hH eh e a0 ha t0 τ0 hτ
    have d : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) - ∫ φ, (T.sys l (2 * b - 8) (a n) (t n)).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) (a n) (t n)).P) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε e0 => ?_
      have e1 : 0 < ε / (1 + ‖h‖ ^ 2) := by positivity
      filter_upwards [(ev_of a0 ha).eventually (lat_near_h hl hl4 hb G.tobx_Geo L.u hq hΛ e1)] with n hn
      rw [Real.dist_eq, sub_zero]
      refine (hn _ _ (t0 n) (hσ n) h).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖h‖]
    have := d.add k
    rw [zero_add] at this
    exact this.congr fun n => by ring
  exact ⟨V, up_chf hl hl4 hb r0 G hq L a0 ha t0 hσ h V⟩

/-- **All averages are asymptotically Gaussian**, for every sequence `t_n ≤ 0`. -/
theorem up_gauss {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ)) -
      (Real.exp (-(∫ φ, (a n ^ 3 * sphField (a n) h φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2) : ℂ)) atTop (𝓝 0) := by
  have v := bx_vv_pos
  choose μ hμ using fun n => ex_st hl hb (a n) 0
  have Z := zero_lim hl hl4 hb r0 G hq L a0 ha hμ
  have bd : ∀ᶠ n in atTop, ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ∈ Set.Icc 0 (‖h‖ ^ 2 * (r * bx_vv / 2 + 1)) := by
    filter_upwards [Z.eventually (gt_mem_nhds (lt_add_one _)), ha.eventually (ge_mem_nhds one_pos)] with n h1 h2
    refine ⟨integral_nonneg fun _ => sq_nonneg _, (var_le hl hb (a0 n) h2 (t0 n) (hσ n) h).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
    refine le_trans ?_ h1.le
    refine le_of_tendsto_of_tendsto' (c2s_neg hl (a0 n) h2 (t0 n) (hσ n)) (c2s_neg hl (a0 n) h2 le_rfl (hμ n)) fun M => ?_
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (c2_up hl (t0 n) (hσ n) (hμ n) x y).2 (mul_nonneg (bxS_w_nn (a0 n) x) (bxS_w_nn (a0 n) y))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨w, -, ms, hms, lw⟩ := isCompact_Icc.tendsto_subseq' ((hns.eventually bd).frequently)
  refine ⟨ms, ?_⟩
  have hu := hns.comp hms.tendsto_atTop
  have C := up_chf hl hl4 hb r0 G hq L (a := fun n => a (ns (ms n))) (t := fun n => t (ns (ms n))) (σ := fun n => σ (ns (ms n))) (fun _ => a0 _) (ha.comp hu) (fun _ => t0 _) (fun _ => hσ _) h lw
  have E : Tendsto (fun n => (Real.exp (-(∫ φ, (bx_latSys (a (ns (ms n))) (σ (ns (ms n)))).fld h φ ^ 2 ∂(σ (ns (ms n)) : Measure (Site → ℝ))) / 2) : ℂ)) atTop (𝓝 (Real.exp (-w / 2))) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((lw.neg).div_const 2))
  have := C.sub E
  rw [sub_self] at this
  exact this
end
end RealTime.Mass
