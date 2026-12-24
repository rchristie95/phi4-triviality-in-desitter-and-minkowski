module

public import DSTriviality.FlatKer
public import DSTriviality.SphGreen
public import DSTriviality.StatementWeak

/-!
# Lattice sums and integrals

`riem1`, `riem2`: a lattice sum on `ℤ⁴`, or a double sum, is an integral over `ℝ⁴`, or `ℝ⁴ × ℝ⁴`, and dominated convergence applies.  `mass_lim`: the sum of `Sb b` over a large cube tends to `4π²`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality.Current (Z4)
open FlatTriviality (Site cube pt)

namespace DSTriviality.Weak4

section fib
variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K] {μ : Measure X}

/-- An integral over fibres of equal measure. -/
lemma int_fib {p : X → K} (hp : Measurable p) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ k, μ (p ⁻¹' {k}) = ENNReal.ofReal c) {F : K → ℝ} (hF : Integrable (fun x => F (p x)) μ) :
    ∫ x, F (p x) ∂μ = c * ∑' k, F k := by
  have m : AEStronglyMeasurable F (μ.map p) := (measurable_of_countable F).aestronglyMeasurable
  rw [← integral_map hp.aemeasurable m, integral_countable ((integrable_map_measure m hp.aemeasurable).2 hF), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Measure.real, Measure.map_apply hp (measurableSet_singleton k), h, ENNReal.toReal_ofReal c0, smul_eq_mul]

/-- Dominated convergence for sums over fibres. -/
lemma riem_gen {p : ℕ → X → K} (hp : ∀ n, Measurable (p n)) {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) (h : ∀ n k, μ (p n ⁻¹' {k}) = ENNReal.ofReal (c n)) {F : ℕ → K → ℝ} {D g : X → ℝ} (hD : Integrable D μ)
    (b : ∀ᶠ n in atTop, ∀ x, |F n (p n x)| ≤ D x) (l : ∀ᵐ x ∂μ, Tendsto (fun n => F n (p n x)) atTop (𝓝 (g x))) : Tendsto (fun n => c n * ∑' k, F n k) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have ms : ∀ n, AEStronglyMeasurable (fun x => F n (p n x)) μ := fun n => ((measurable_of_countable (F n)).comp (hp n)).aestronglyMeasurable
  refine (tendsto_integral_filter_of_dominated_convergence D (.of_forall ms) (b.mono fun n hn => ae_of_all _ hn) hD l).congr' ?_
  filter_upwards [b] with n hn
  exact int_fib (hp n) (c0 n) (h n) (hD.mono' (ms n) (ae_of_all _ hn))
end fib

/-- The lattice point below `x`. -/
noncomputable def fl (a : ℝ) (x : Fin 4 → ℝ) : Z4 := fun i => ⌊x i / a⌋

lemma fl_meas (a : ℝ) : Measurable (fl a) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun x : Fin 4 → ℝ => x i / a := by fun_prop
  exact Int.measurable_floor.comp h

lemma fl_near {a : ℝ} (a0 : 0 < a) (x : Fin 4 → ℝ) : ‖pt a (fl a x) - x‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg a0.le).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold pt fl
  have h1 := Int.floor_le (x i / a)
  have h2 := Int.lt_floor_add_one (x i / a)
  rw [le_div_iff₀ a0] at h1
  rw [div_lt_iff₀ a0] at h2
  rw [abs_le]; constructor <;> nlinarith

lemma fl_lim {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (x : Fin 4 → ℝ) : Tendsto (fun n => pt (a n) (fl (a n) x)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => fl_near (a0 n) x) ha)

lemma fl_vol {a : ℝ} (a0 : 0 < a) (k : Z4) : volume (fl a ⁻¹' {k}) = ENNReal.ofReal (a ^ 4) := by
  have e : fl a ⁻¹' {k} = Set.univ.pi fun i => Set.Ico (a * k i) (a * (k i + 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_Ico, funext_iff, fl]
    refine forall_congr' fun i => ?_
    rw [Int.floor_eq_iff, le_div_iff₀ a0, div_lt_iff₀ a0, mul_comm a, mul_comm a]
  rw [e, volume_pi_pi]
  simp only [Real.volume_Ico]
  have : ∀ i : Fin 4, a * ((k i : ℝ) + 1) - a * k i = a := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow a0.le]

lemma riem1 {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) {F : ℕ → Z4 → ℝ} {D g : (Fin 4 → ℝ) → ℝ} (hD : Integrable D)
    (b : ∀ᶠ n in atTop, ∀ x, |F n (fl (a n) x)| ≤ D x) (l : ∀ᵐ x, Tendsto (fun n => F n (fl (a n) x)) atTop (𝓝 (g x))) : Tendsto (fun n => a n ^ 4 * ∑' k, F n k) atTop (𝓝 (∫ x, g x)) :=
  riem_gen (fun n => fl_meas (a n)) (fun n => (pow_pos (a0 n) 4).le) (fun n => fl_vol (a0 n)) hD b l

lemma riem2 {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) {F : ℕ → Z4 × Z4 → ℝ} {D g : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hD : Integrable D)
    (b : ∀ᶠ n in atTop, ∀ x, |F n (fl (a n) x.1, fl (a n) x.2)| ≤ D x) (l : ∀ᵐ x, Tendsto (fun n => F n (fl (a n) x.1, fl (a n) x.2)) atTop (𝓝 (g x))) :
    Tendsto (fun n => a n ^ 8 * ∑' k, F n k) atTop (𝓝 (∫ x, g x)) := by
  have ms : ∀ n, Measurable fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (fl (a n) x.1, fl (a n) x.2) := fun n => ((fl_meas (a n)).comp measurable_fst).prodMk ((fl_meas (a n)).comp measurable_snd)
  have v : ∀ n (k : Z4 × Z4), (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) ((fun x => (fl (a n) x.1, fl (a n) x.2)) ⁻¹' {k}) = ENNReal.ofReal (a n ^ 8) := fun n k => by
    have : (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (fl (a n) x.1, fl (a n) x.2)) ⁻¹' {k} = (fl (a n) ⁻¹' {k.1}) ×ˢ (fl (a n) ⁻¹' {k.2}) := by
      ext x; simp [Prod.ext_iff]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, fl_vol (a0 n), fl_vol (a0 n), ← ENNReal.ofReal_mul (pow_pos (a0 n) 4).le]
    congr 1; ring
  exact riem_gen (μ := (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ)))) (p := fun n x => (fl (a n) x.1, fl (a n) x.2)) (c := fun n => a n ^ 8) (F := F) ms (fun n => (pow_pos (a0 n) 8).le) v hD b l

lemma ps_scale {a : ℝ} (a0 : 0 < a) (k : Z4) : ps (1 / a ^ 2) k = a ^ 2 / 2 * S4.W (pt a k) := by
  unfold ps S4.W sqv pt
  have : 0 ≤ ∑ i, (k i : ℝ) ^ 2 := sqv_nn k
  have e : ∑ i, (a * (k i : ℝ)) ^ 2 = a ^ 2 * ∑ i, (k i : ℝ) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]; field_simp; ring

/-- **The total mass of `Sb`.** -/
lemma mass_lim {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {m : ℕ → ℕ} (hm : Tendsto (fun n => a n * m n) atTop atTop) :
    Tendsto (fun n => ∑ k ∈ cube (m n), Sb (1 / a n ^ 2) k) atTop (𝓝 (4 * Real.pi ^ 2)) := by
  classical
  have ev : ∀ᶠ n in atTop, a n ≤ 1 / 8 := ha.eventually_le_const (by norm_num)
  have b64 : ∀ n, a n ≤ 1 / 8 → 64 ≤ 1 / a n ^ 2 := fun n h => by
    rw [le_div_iff₀ (pow_pos (a0 n) 2)]; nlinarith [a0 n]
  set F : ℕ → Z4 → ℝ := fun n k => if k ∈ cube (m n) then (a n ^ 4)⁻¹ * Sb (1 / a n ^ 2) k else 0 with hF
  have bd : ∀ n, a n ≤ 1 / 8 → ∀ k, |(a n ^ 4)⁻¹ * Sb (1 / a n ^ 2) k| ≤ 2 * S4.W (pt (a n) k) ^ 3 ∧ |(a n ^ 4)⁻¹ * Sb (1 / a n ^ 2) k - S4.W (pt (a n) k) ^ 3| ≤ 224 * a n ^ 2 := fun n h k => by
    obtain ⟨h1, h2, h3⟩ := Sb_bd (b64 n h) k
    have p := a0 n
    have w := S4.W_pos (pt (a n) k)
    have w2 : S4.W (pt (a n) k) ≤ 2 := by unfold S4.W; exact div_le_self (by norm_num) (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (pt (a n) k i)])
    rw [ps_scale p] at h1 h2 h3
    set w' := S4.W (pt (a n) k)
    set A := a n
    have i0 : 0 < (A ^ 4)⁻¹ := by positivity
    constructor
    · rw [abs_of_nonneg (mul_nonneg i0.le (le_trans (by positivity) h1))]
      refine (mul_le_mul_of_nonneg_left h2 i0.le).trans ?_
      have : (A ^ 4)⁻¹ * (12 * (1 / A ^ 2) * (A ^ 2 / 2 * w') ^ 3) = 3 / 2 * w' ^ 3 := by field_simp; ring
      rw [this]; have := pow_pos w 3; linarith
    · have e : (A ^ 4)⁻¹ * Sb (1 / A ^ 2) k - w' ^ 3 = (A ^ 4)⁻¹ * (Sb (1 / A ^ 2) k - 8 * (1 / A ^ 2) * (A ^ 2 / 2 * w') ^ 3) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos i0]
      refine (mul_le_mul_of_nonneg_left h3 i0.le).trans ?_
      have : (A ^ 4)⁻¹ * (224 * (A ^ 2 / 2 * w') ^ 3) = 224 * A ^ 2 * (w' / 2) ^ 3 := by field_simp
      rw [this]
      have : (w' / 2) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      exact mul_le_of_le_one_right (by positivity) this
  have R := riem1 a0 (F := F) (D := fun x => 2 * (4096 * (1 + ‖x‖) ^ (-(6:ℝ)))) (g := fun x => S4.W x ^ 3)
    (((integrable_one_add_norm (E := Fin 4 → ℝ) (μ := volume) (r := 6) (by simp; norm_num)).const_mul 4096).const_mul 2)
    (ev.mono fun n hn x => by
      have nr := fl_near (a0 n) x
      set y := pt (a n) (fl (a n) x) with hy
      have w3 : S4.W y ^ 3 ≤ 4096 * (1 + ‖x‖) ^ (-(6:ℝ)) := by
        have h1 : (1 + ‖x‖) / 2 ≤ 1 + ‖y‖ := by
          have : ‖x‖ ≤ ‖y‖ + 1 := by
            have := norm_sub_norm_le x y
            rw [norm_sub_rev] at nr; linarith
          linarith [norm_nonneg y]
        have h2 : S4.W y ≤ 16 / (1 + ‖x‖) ^ 2 := (S4.W_dec y).trans (by
          have : 0 < 1 + ‖x‖ := by positivity
          calc _ ≤ 4 / ((1 + ‖x‖) / 2) ^ 2 := by gcongr
            _ = _ := by field_simp; norm_num)
        refine (pow_le_pow_left₀ (S4.W_pos y).le h2 3).trans (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp; norm_num
      simp only [hF]
      split_ifs
      · exact (bd n hn _).1.trans (by linarith)
      · rw [abs_zero]; positivity)
    (ae_of_all _ fun x => by
      have L := ((S4.W_cont.tendsto x).comp (fl_lim a0 ha x)).pow 3
      have E : Tendsto (fun n => 224 * a n ^ 2) atTop (𝓝 0) := by have := (ha.pow 2).const_mul 224; simpa using this
      have d : Tendsto (fun n => F n (fl (a n) x) - S4.W (pt (a n) (fl (a n) x)) ^ 3) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ E
        filter_upwards [ev, hm.eventually_ge_atTop (‖x‖ + 1)] with n h1 h2
        have p := a0 n
        have inn : fl (a n) x ∈ cube (m n) := by
          refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
          have t : ‖pt (a n) (fl (a n) x)‖ ≤ a n * m n := by
            have := norm_le_norm_add_norm_sub' (pt (a n) (fl (a n) x)) x
            linarith [fl_near p x]
          have t := (norm_le_pi_norm _ i).trans t
          rw [Real.norm_eq_abs] at t
          unfold pt at t
          rw [abs_mul, abs_of_pos p] at t
          have := le_of_mul_le_mul_left t p
          exact_mod_cast this
        simp only [hF]
        rw [ite_eq_left inn]
        exact (bd n h1 _).2
      have := d.add L
      simpa using this)
  rw [S4.W3_val] at R
  refine R.congr fun n => ?_
  rw [tsum_eq_sum (s := cube (m n)) fun k hk => by simp only [hF]; rw [ite_eq_right hk], Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hF]
  have := a0 n
  rw [ite_eq_left hk]; field_simp

end DSTriviality.Weak4
