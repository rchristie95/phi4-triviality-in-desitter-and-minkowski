import FixedCoupling.RgSmcA8
/-!
# The other modes, part C56: Riemann sums on the torus: `a⁴ ∑ Ω⁴ Φ∘st → ∫ Φ`
-/
open MeasureTheory Finset Filter Topology FlatTriviality
open DSTriviality DSTriviality.Current DSTriviality.Weak4
open DSTriviality.S4 (W W_pos W_cont W_den W_two area_chart area_int st_0 sp sp_cont st)
set_option linter.unusedVariables false
namespace Rg

theorem smc_riem {Φ : R5 → ℝ} (hΦ : Continuous Φ) {n : ℕ → ℕ} [∀ m, NeZero (n m)] {a : ℕ → ℝ} (a0 : ∀ m, 0 < a m) (ha : Tendsto a atTop (𝓝 0)) (hn : Tendsto (fun m => a m * n m) atTop atTop) :
    Tendsto (fun m => a m ^ 4 * ∑ y : norm_Site 4 (n m), smc_O (a m) y ^ 4 * Φ (stereo (bx_torY (a m) y))) atTop (𝓝 (∫ p : S4, Φ p ∂area)) := by
  classical
  have sc : Continuous fun y => Φ (sp y : R5) := hΦ.comp (continuous_subtype_val.comp sp_cont)
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : S4, |Φ p| ≤ M := by
    have c : Continuous fun p : S4 => |Φ p| := (hΦ.comp continuous_subtype_val).abs
    obtain ⟨M, hM⟩ := (isCompact_range c).bddAbove
    exact ⟨|M|, abs_nonneg _, fun p => (hM ⟨p, rfl⟩).trans (le_abs_self M)⟩
  obtain ⟨C, C0, hC⟩ := smc_Wp 4
  have m0 : Measurable fun p : S4 => Φ p := (hΦ.comp continuous_subtype_val).measurable
  rw [area_chart m0]
  set g : (Fin 4 → ℝ) → ℝ := fun x => W x ^ 4 * Φ (sp x : R5) with hg
  have gc : Continuous g := (W_cont.pow 4).mul sc
  set T : ℕ → Finset Z4 := fun m => (univ : Finset (norm_Site 4 (n m))).image smc_v with hT
  have inj : ∀ m, Function.Injective (smc_v (n := n m)) := fun m y z h => funext fun i => ZMod.injective_valMinAbs (congrFun h i)
  set Fm : ℕ → Z4 → ℝ := fun m k => if k ∈ T m then g (pt (a m) k) else 0 with hF
  have bd : ∀ x, |g x| ≤ M * W x ^ 4 := fun x => by
    rw [hg]; dsimp only; rw [abs_mul, abs_of_pos (pow_pos (W_pos x) 4), mul_comm]; exact mul_le_mul_of_nonneg_right (hM _) (pow_pos (W_pos x) 4).le
  have dom : ∀ m, a m ≤ 1 → ∀ x, ‖Fm m (fl (a m) x)‖ ≤ M * (1 + C) * W x ^ 4 := fun m a1 x => by
    have w4 := pow_pos (W_pos x) 4
    have h1 := hC (a m) (a0 m) a1 x
    have h2 : W (pt (a m) (fl (a m) x)) ^ 4 ≤ (1 + C) * W x ^ 4 := by
      have := (abs_le.1 h1).2
      have h3 : C * a m * W x ^ 4 ≤ C * 1 * W x ^ 4 := by gcongr
      linarith
    rw [hF]; dsimp only; rw [Real.norm_eq_abs]
    split_ifs
    · exact (bd _).trans (by calc _ ≤ M * ((1 + C) * W x ^ 4) := mul_le_mul_of_nonneg_left h2 M0
                              _ = _ := by ring)
    · rw [abs_zero]; positivity
  have ms : ∀ m, AEStronglyMeasurable (fun x => Fm m (fl (a m) x)) volume := fun m => ((measurable_of_countable (Fm m)).comp (fl_meas (a m))).aestronglyMeasurable
  have ib : Integrable fun x : Fin 4 → ℝ => M * (1 + C) * W x ^ 4 := (smc_Wint (by norm_num)).const_mul _
  have e : ∀ m, a m ≤ 1 → ∫ x, Fm m (fl (a m) x) = a m ^ 4 * ∑ y : norm_Site 4 (n m), smc_O (a m) y ^ 4 * Φ (stereo (bx_torY (a m) y)) := fun m a1 => by
    rw [int_fib (F := Fm m) (fl_meas (a m)) (pow_pos (a0 m) 4).le (fl_vol (a0 m)) (ib.mono' (ms m) (ae_of_all _ (dom m a1)))]
    congr 1
    rw [tsum_eq_sum (s := T m) fun k hk => by rw [hF]; exact ite_eq_right hk, hT, sum_image fun y _ z _ h => inj m h]
    refine sum_congr rfl fun y _ => ?_
    rw [hF]; dsimp only
    rw [ite_eq_left (mem_image_of_mem _ (mem_univ y))]; rfl
  have a1 : ∀ᶠ m in atTop, a m ≤ 1 := (ha.eventually (Iio_mem_nhds zero_lt_one)).mono fun m h => le_of_lt h
  have lim : Tendsto (fun m => ∫ x, Fm m (fl (a m) x)) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M * (1 + C) * W x ^ 4) (Eventually.of_forall ms) (a1.mono fun m h => ae_of_all _ (dom m h)) ib (ae_of_all _ fun x => ?_)
    have pc : Tendsto (fun m => pt (a m) (fl (a m) x)) atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => fl_near (a0 m) x) ha
    have in1 : ∀ᶠ m in atTop, fl (a m) x ∈ T m := by
      filter_upwards [a1, hn.eventually_ge_atTop (8 * (‖x‖ + 1))] with m h1 h2
      have kb : ∀ i, 8 * |(fl (a m) x) i| ≤ (n m : ℤ) := fun i => by
        have h3 : |pt (a m) (fl (a m) x) i| ≤ ‖x‖ + 1 := by
          have h4 := norm_le_pi_norm (pt (a m) (fl (a m) x)) i
          have h5 := fl_near (a0 m) x
          have h6 : ‖pt (a m) (fl (a m) x)‖ ≤ ‖x‖ + ‖pt (a m) (fl (a m) x) - x‖ := by
            have := norm_add_le x (pt (a m) (fl (a m) x) - x); rwa [add_sub_cancel] at this
          rw [Real.norm_eq_abs] at h4; linarith
        have h7 : |a m * ((fl (a m) x) i : ℝ)| ≤ ‖x‖ + 1 := h3
        rw [abs_mul, abs_of_pos (a0 m)] at h7
        have : 8 * |((fl (a m) x) i : ℝ)| ≤ n m := by refine le_of_mul_le_mul_left ?_ (a0 m); linarith
        exact_mod_cast this
      have n0 := NeZero.pos (n m)
      have ev : smc_v (fun i => (((fl (a m) x) i : ℤ) : ZMod (n m))) = fl (a m) x := funext fun i => (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := abs_le.1 (show |(fl (a m) x) i| ≤ (n m : ℤ) / 8 by have := kb i; omega); omega, by have := abs_le.1 (show |(fl (a m) x) i| ≤ (n m : ℤ) / 8 by have := kb i; omega); omega⟩
      exact mem_image.2 ⟨_, mem_univ _, ev⟩
    refine ((gc.tendsto x).comp pc).congr' (in1.mono fun m h => ?_)
    rw [hF]; dsimp only [Function.comp]; rw [ite_eq_left h]
  exact lim.congr' (a1.mono fun m h => e m h)
end Rg
