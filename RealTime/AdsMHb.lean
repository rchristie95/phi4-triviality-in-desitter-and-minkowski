import RealTime.AdsMHa
import RealTime.AdsMGc
import RealTime.SoftLc
/-!
# The source identity of the Green function
-/
open Filter Topology MeasureTheory FlatTriviality
open DSTriviality.Current (Z4)
open DSTriviality.Weak4 (nbs up)
open Light (greenA)
namespace RealTime.AdsM
open RealTime.Soft

/-- The covariance of the free field on anti-de Sitter space, for the field `φ = Φ/y₃`. -/
noncomputable def KA (α : ℝ) (y w : E4) : ℝ := greenA α (coshD y w) / (y 3 * w 3)

/-- `∬ f(y) h(w) KA(y,w)`. -/
noncomputable def TG (α : ℝ) (f h : E4 → ℝ) : ℝ := ∫ z : E4 × E4, f z.1 * h z.2 * KA α z.1 z.2

lemma tst_in {f : E4 → ℝ} (hf : Inside f) : ∃ ρ δ M, Tst f ρ δ M := by
  obtain ⟨fc, fs, fi⟩ := hf
  obtain ⟨M, hM⟩ := fs.exists_bound_of_continuous fc
  obtain ⟨R, hR⟩ := fs.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport f, δ ≤ y 3 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨y, hy, h⟩ := fs.isCompact.exists_isMinOn h (continuous_apply (3 : Fin 4)).continuousOn
      exact ⟨y 3, fi hy, fun z hz => h hz⟩
  exact ⟨|R|, δ, M, fc, abs_nonneg _, δ0, (norm_nonneg _).trans (hM 0), fun y hy => (hR y (subset_tsupport _ hy)).trans (le_abs_self _), fun y hy => hδ y (subset_tsupport _ hy), hM⟩

/-- `f y₃³` inside. -/
lemma cube_in {f : E4 → ℝ} (hf : Inside f) : Inside fun y => f y * y 3 ^ 3 :=
  ⟨hf.1.mul (by fun_prop), hf.2.1.mul_right, (tsupport_mul_subset_left).trans hf.2.2⟩

lemma dens_TG {α : ℝ} {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) (z : E4 × E4) : dens (greenA α) (fun y => f y * y 3 ^ 3) (fun y => h y * y 3 ^ 3) z = f z.1 * h z.2 * KA α z.1 z.2 := by
  unfold dens KA
  by_cases k : f z.1 = 0 ∨ h z.2 = 0
  · rcases k with k | k <;> simp [k]
  obtain ⟨k1, k2⟩ := not_or.1 k
  have x0 : 0 < z.1 3 := hf.2.2 (subset_tsupport _ k1)
  have y0 : 0 < z.2 3 := hh.2.2 (subset_tsupport _ k2)
  field_simp

lemma ws_cube {f : E4 → ℝ} (hf : Inside f) {a : ℝ} (a0 : 0 < a) (x : Site) : ws a (fun y => f y * y 3 ^ 3) x = a ^ 3 * f (pt a x) := by
  unfold ws
  by_cases h : f (pt a x) = 0
  · dsimp only; rw [h, zero_mul, mul_zero, zero_mul, mul_zero]
  · have : 0 < pt a x 3 := hf.2.2 (subset_tsupport _ h)
    field_simp

/-- The lattice sums converge. -/
lemma TG_lim {α : ℝ} (hα : -(1 / 2) < α) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), a n ^ 3 * f (pt (a n) x) * (a n ^ 3 * h (pt (a n) y)) * greenC α (N n) x y) atTop (𝓝 (TG α f h)) := by
  have := (green_limit_all hα).2 a N B _ _ (cube_in hf) (cube_in hh)
  rw [show ∫ z, dens (greenA α) (fun y => f y * y 3 ^ 3) (fun y => h y * y 3 ^ 3) z = TG α f h from integral_congr_ae (ae_of_all _ fun z => dens_TG hf hh z)] at this
  refine this.congr fun n => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e1 := ws_cube hf (B.1 n) x
  have e2 := ws_cube hh (B.1 n) y
  unfold ws at e1 e2
  rw [e1, e2]

/-- Riemann sums. -/
lemma riem_in {f : E4 → ℝ} (hf : Inside f) {a : ℕ → ℝ} {N : ℕ → ℕ} (B : Boxes a N) : Tendsto (fun n => a n ^ 4 * ∑ x : half (N n), f (pt (a n) x)) atTop (𝓝 (∫ y, f y)) := by
  obtain ⟨ρ, δ, M, T⟩ := tst_in hf
  have c : ∃ C, ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
    have gc : Continuous fun x => |f x| * (1 + ‖x‖) ^ (5 : ℝ) := hf.1.abs.mul ((continuous_const.add continuous_norm).rpow_const fun x => Or.inr (by norm_num))
    have gs : HasCompactSupport fun x => |f x| * (1 + ‖x‖) ^ (5 : ℝ) := hf.2.1.abs.mul_right
    obtain ⟨C, hC⟩ := gs.exists_bound_of_continuous gc
    refine ⟨C, fun x => ?_⟩
    have p : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg p.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos p _)]
    exact (le_abs_self _).trans (hC x)
  obtain ⟨C, hC⟩ := c
  refine ((riemG hf.1 (by norm_num) hC).comp (tendsto_nhdsWithin_iff.2 ⟨B.2.1, Eventually.of_forall B.1⟩)).congr' ?_
  filter_upwards [B.2.2.eventually_ge_atTop ρ] with n hn
  simp only [Function.comp_apply]
  rw [tsum_eq_sum (s := half (N n)) fun x hx => by by_contra k; exact hx (supp_half T (B.1 n) hn k), ← Finset.sum_coe_sort (half (N n))]

lemma sm_in {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (hF : Inside F) : Inside (lap F) := ⟨(lap_smooth sF).continuous, lap_cpt hF.2.1, (lap_tsupp F).trans hF.2.2⟩

/-- The operator `-Δ + m/y₃²`. -/
noncomputable def Lo (m : ℝ) (F : E4 → ℝ) (y : E4) : ℝ := -lap F y + m / y 3 ^ 2 * F y

lemma pot_smooth {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (hF : tsupport F ⊆ {y | 0 < y 3}) (m : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun y => m / y 3 ^ 2 * F y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases h : 0 < y 3
  · exact ((contDiffAt_const.div (by fun_prop) (by positivity))).mul sF.contDiffAt
  · have : (fun y : E4 => m / y 3 ^ 2 * F y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds fun k => h (hF k)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma Lo_in {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (hF : Inside F) (m : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Lo m F) ∧ Inside (Lo m F) := by
  have s : ContDiff ℝ (⊤ : ℕ∞) (Lo m F) := (lap_smooth sF).neg.add (pot_smooth sF hF.2.2 m)
  refine ⟨s, s.continuous, (sm_in sF hF).2.1.neg.add hF.2.1.mul_left, ?_⟩
  refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport F)).trans hF.2.2
  by_contra k
  refine hy ?_
  show -lap F y + _ = 0
  rw [image_eq_zero_of_notMem_tsupport k, image_eq_zero_of_notMem_tsupport fun q => k (lap_tsupp F q)]; simp

/-- A smooth function that is `1` for `y₃ ≥ δ/2`, `|y|² ≤ R` and vanishes for `y₃ ≤ δ/4` or `|y|² ≥ R + 1`. -/
noncomputable def chI (δ R : ℝ) (y : E4) : ℝ := Real.smoothTransition (4 / δ * y 3 - 1) * bump R 1 y

lemma chI_smooth (δ R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chI δ R) := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (bump_smooth R 1)
lemma chI_nn (δ R : ℝ) (y : E4) : 0 ≤ chI δ R y := mul_nonneg (Real.smoothTransition.nonneg _) (bump_nn _ one_pos.le _)
lemma chI_le (δ R : ℝ) (y : E4) : chI δ R y ≤ 1 := by
  unfold chI bump; rw [one_mul]; exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
lemma chI_in {δ : ℝ} (δ0 : 0 < δ) (R : ℝ) : Inside (chI δ R) := by
  refine ⟨(chI_smooth δ R).continuous, (bump_cpt R 1).mul_left, ?_⟩
  refine (closure_minimal (t := {y : E4 | δ / 4 ≤ y 3}) (fun y hy => ?_) (isClosed_le continuous_const (continuous_apply 3))).trans fun y hy => lt_of_lt_of_le (by positivity) (Set.mem_ofPred_eq ▸ hy)
  by_contra k
  have k : y 3 < δ / 4 := not_le.1 k
  refine hy ?_
  show chI δ R y = 0
  unfold chI
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  have : 4 / δ * y 3 ≤ 4 / δ * (δ / 4) := by gcongr
  have e : 4 / δ * (δ / 4) = 1 := by field_simp
  linarith
lemma chI_one {δ : ℝ} (δ0 : 0 < δ) {R : ℝ} {y : E4} (h : δ / 2 ≤ y 3) (h' : ∑ i, y i ^ 2 ≤ R) : chI δ R y = 1 := by
  unfold chI
  rw [bump_eq h', mul_one, Real.smoothTransition.one_of_one_le]
  have : 4 / δ * (δ / 2) ≤ 4 / δ * y 3 := by gcongr
  have e : 4 / δ * (δ / 2) = 2 := by field_simp; norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- **`KA` is the Green function of `-Δ + α(α-1)/y₃²`**, in the weak sense. -/
theorem src_A {α : ℝ} (α1 : 1 ≤ α) {F h : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (hF : Inside F) (hh : Inside h) : TG α (Lo (α * (α - 1)) F) h = ∫ y, F y * h y := by
  classical
  set m := α * (α - 1) with hm
  have hα : -(1 / 2) < α := by linarith
  -- spacings and boxes
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ha
  set N : ℕ → ℕ := fun n => (n + 1) ^ 2 with hN
  have a0 : ∀ n, 0 < a n := fun n => by simp only [ha]; positivity
  have al : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have B : Boxes a N := ⟨a0, al, by
    have : (fun n : ℕ => a n * N n) = fun n : ℕ => (n : ℝ) + 1 := by
      ext n; simp only [ha, hN]; push_cast; field_simp
    rw [this]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop⟩
  obtain ⟨ρ, δ, M, T⟩ := tst_in hF
  have ρ0 := T.ρ0
  have δ0 := T.δ0
  have M0 := T.M0
  have hL := (Lo_in sF hF m).2
  set χ := chI δ (4 * (ρ + 1) ^ 2) with hχ
  have χi : Inside χ := chI_in δ0 _
  have hH : Inside fun y => |h y| := ⟨hh.1.abs, hh.2.1.abs, by rw [tsupport, show Function.support (fun y => |h y|) = Function.support h by ext; simp]; exact hh.2.2⟩
  have L1 := TG_lim hα B hL hh
  have L2 := TG_lim hα B χi hH
  have L3 := riem_in (f := fun y => F y * h y) ⟨hF.1.mul hh.1, hF.2.1.mul_right, (tsupport_mul_subset_left).trans hF.2.2⟩ B
  set c := M / δ ^ 2 + 1 with hc
  have c0 : 0 < c := by positivity
  -- the estimate for every `η`
  have key : ∀ η : ℝ, 0 < η → |TG α (Lo m F) h - ∫ y, F y * h y| ≤ η * c * TG α χ fun y => |h y| := fun η η0 => by
    refine le_of_tendsto_of_tendsto (L1.sub L3).abs (L2.const_mul (η * c)) ?_
    obtain ⟨t0, t0p, t01, hs⟩ := site_far α1 η0
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨al, Eventually.of_forall a0⟩).eventually (lat_lap sF hF.2.1 η0), al.eventually (gt_mem_nhds (show 0 < min (t0 * δ) (min (δ / 2) 1) by positivity)), B.2.2.eventually_ge_atTop ρ] with n ll an Nn
    obtain ⟨an1, an2⟩ := lt_min_iff.1 an
    obtain ⟨an2, an3⟩ := lt_min_iff.1 an2
    have ap := a0 n
    set A := a n
    set H := half (N n)
    set C := greenC α (N n)
    have out : ∀ v : Site, v ∉ H → F (pt A v) = 0 := fun v hv => by by_contra k; exact hv (supp_half T ap Nn k)
    -- the lattice operator
    have op : ∀ x : H, ∑ w : H, formK α (N n) x w * F (pt A w) = siteW α x * F (pt A x) - nbs (fun v => F (pt A v)) x := fun x => by
      have e : ∑ v : H, formK α (N n) x v * F (pt A v) = siteW α x * F (pt A x) - ∑ v : H, adj (N n) x v * F (pt A v) := by
        rw [form_eq]
        simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have o : exo (N n) (fun v => F (pt A v)) x = 0 := by
        unfold exo nbs
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ∀ v : Site, (if v ∉ half (N n) ∧ 1 ≤ v 3 then F (pt A v) else 0) = 0 := fun v => by
          split_ifs with q
          · exact out v q.1
          · rfl
        exact (congrArg₂ (· + ·) (this _) (this _)).trans (add_zero _)
      rw [e, adj_sum x (fun v => F (pt A v)), o]
      have w : (if (x : Site) 3 = 1 then F (pt A (DSTriviality.Weak4.up x 3 (-1))) else 0) = 0 := by
        split_ifs with q
        · by_contra k
          have := T.δ0.trans_le (T.low _ k)
          unfold pt DSTriviality.Weak4.up at this
          rw [Function.update_self, q] at this
          norm_num at this
        · rfl
      rw [w]; ring
    have ex : A ^ 4 * ∑ y : H, F (pt A y) * h (pt A y) = ∑ x : H, ∑ y : H, A ^ 3 * ((A ^ 2)⁻¹ * ∑ w : H, formK α (N n) x w * F (pt A w)) * (A ^ 3 * h (pt A y)) * C x y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← green_app α (fun v : H => F (pt A v)) y, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show greenC α (N n) y x = C x y from AdsT.green_symm α (N n) y x]
      generalize ∑ w : H, formK α (N n) x w * F (pt A w) = q
      field_simp
    -- the error at one site
    have er : ∀ x : H, |Lo m F (pt A x) - (A ^ 2)⁻¹ * ∑ w : H, formK α (N n) x w * F (pt A w)| ≤ η * c * χ (pt A x) := fun x => by
      rw [op]
      set y := pt A (x : Site) with hy
      have x3 : (1 : ℝ) ≤ (x : Site) 3 := by exact_mod_cast (mem_hf.1 x.2).2
      have y3 : y 3 = A * (x : Site) 3 := rfl
      have y0 : 0 < y 3 := by rw [y3]; positivity
      by_cases near : δ / 2 ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ 4 * (ρ + 1) ^ 2
      · rw [hχ, chI_one δ0 near.1 near.2, mul_one]
        have l := ll x
        have e : Lo m F y - (A ^ 2)⁻¹ * (siteW α x * F y - nbs (fun v => F (pt A v)) x) = (A ^ 2)⁻¹ * (nbs (fun v => F (pt A v)) x - 8 * F y - A ^ 2 * lap F y) - (A ^ 2)⁻¹ * ((siteW α x - 8 - m / ((x : Site) 3 : ℝ) ^ 2) * F y) := by
          unfold Lo; rw [y3]; field_simp; ring
        rw [e]
        have p1 : |(A ^ 2)⁻¹ * (nbs (fun v => F (pt A v)) x - 8 * F y - A ^ 2 * lap F y)| ≤ η := by
          rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm (A ^ 2) η]; exact l
        have p2 : |(A ^ 2)⁻¹ * ((siteW α x - 8 - m / ((x : Site) 3 : ℝ) ^ 2) * F y)| ≤ η * (M / δ ^ 2) := by
          by_cases z : F y = 0
          · rw [z, mul_zero, mul_zero, abs_zero]; positivity
          · have d := T.low _ z
            have s := hs x (by
              have : t0 * δ ≤ t0 * y 3 := by gcongr
              rw [y3] at this
              by_contra k; push Not at k
              have : A * (t0 * (x : Site) 3) < A * 1 := by gcongr
              linarith)
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (A ^ 2)⁻¹)]
            calc _ ≤ (A ^ 2)⁻¹ * (η / ((x : Site) 3 : ℝ) ^ 2 * M) := by gcongr; exact T.bd _
              _ = η * (M / y 3 ^ 2) := by rw [y3]; field_simp
              _ ≤ _ := by gcongr
        refine (abs_sub _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
        rw [hc]; ring
      · have far : ∀ v : Site, (∀ i, |pt A v i - y i| ≤ A) → F (pt A v) = 0 := fun v hv => by
          by_contra k
          refine near ⟨?_, ?_⟩
          · have := T.low _ k; have := (abs_le.1 (hv 3)).2; linarith
          · have b : ∀ i, |y i| ≤ ρ + 1 := fun i => by
              have h1 := (norm_le_pi_norm (pt A v) i).trans (T.far _ k)
              rw [Real.norm_eq_abs] at h1
              have h1 := abs_le.1 h1; have h2 := abs_le.1 (hv i)
              exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            calc _ ≤ ∑ _i : Fin 4, (ρ + 1) ^ 2 := Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b i) 2
              _ = _ := by simp
        have f0 : F y = 0 := far x fun i => by simp [hy, ap.le]
        have n0 : nbs (fun v => F (pt A v)) x = 0 := by
          have : ∀ (i : Fin 4) (e : ℤ), |(e : ℝ)| ≤ 1 → F (pt A (DSTriviality.Weak4.up x i e)) = 0 := fun i e he => far _ fun j => by
            unfold DSTriviality.Weak4.up; by_cases q : j = i
            · subst q; simp only [hy, pt, Function.update_self]; push_cast
              rw [show A * (((x : Site) j : ℝ) + e) - A * (x : Site) j = A * e by ring, abs_mul, abs_of_pos ap]
              exact mul_le_of_le_one_right ap.le he
            · simp [hy, pt, Function.update_of_ne q, ap.le]
          unfold nbs
          exact Finset.sum_eq_zero fun i _ => (congrArg₂ (· + ·) (this i 1 (by simp)) (this i (-1) (by simp))).trans (add_zero _)
        have l0 : lap F y = 0 := by
          by_contra k
          have : y ∈ tsupport F := lap_tsupp F (subset_tsupport _ k)
          refine near ⟨?_, ?_⟩
          · have : y ∈ {z : E4 | δ ≤ z 3} := closure_minimal (fun z hz => T.low z hz) (isClosed_le continuous_const (continuous_apply 3)) this
            have : δ ≤ y 3 := this; linarith
          · have n1 : y ∈ {z : E4 | ‖z‖ ≤ ρ} := closure_minimal (fun z hz => T.far z hz) (isClosed_le continuous_norm continuous_const) this
            have n1 : ‖y‖ ≤ ρ := n1
            have b : ∀ i, |y i| ≤ ρ + 1 := fun i => by have := (norm_le_pi_norm y i).trans n1; rw [Real.norm_eq_abs] at this; linarith
            calc _ ≤ ∑ _i : Fin 4, (ρ + 1) ^ 2 := Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b i) 2
              _ = _ := by simp
        have : Lo m F y - (A ^ 2)⁻¹ * (siteW α x * F y - nbs (fun v => F (pt A v)) x) = 0 := by unfold Lo; rw [f0, n0, l0]; simp
        rw [this, abs_zero]
        have := chI_nn δ (4 * (ρ + 1) ^ 2) y
        positivity
    show |_ - A ^ 4 * ∑ y : H, F (pt A y) * h (pt A y)| ≤ _
    rw [ex, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum Finset.univ (fun y : H => A ^ 3 * χ (pt A x) * (A ^ 3 * |h (pt A y)|) * C x y) (η * c)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have cn : 0 ≤ C x y := green_nn α x y
    have e : A ^ 3 * Lo m F (pt A x) * (A ^ 3 * h (pt A y)) * C x y - A ^ 3 * ((A ^ 2)⁻¹ * ∑ w : H, formK α (N n) x w * F (pt A w)) * (A ^ 3 * h (pt A y)) * C x y = A ^ 6 * C x y * ((Lo m F (pt A x) - (A ^ 2)⁻¹ * ∑ w : H, formK α (N n) x w * F (pt A w)) * h (pt A y)) := by ring
    show |A ^ 3 * Lo m F (pt A x) * (A ^ 3 * h (pt A y)) * C x y - A ^ 3 * ((A ^ 2)⁻¹ * ∑ w : H, formK α (N n) x w * F (pt A w)) * (A ^ 3 * h (pt A y)) * C x y| ≤ _
    rw [e, abs_mul (A ^ 6 * C x y), abs_of_nonneg (by positivity : 0 ≤ A ^ 6 * C x y), abs_mul]
    calc _ ≤ A ^ 6 * C x y * (η * c * χ (pt A x) * |h (pt A y)|) := by gcongr; exact er x
      _ = _ := by ring
  by_contra k
  have p : 0 < |TG α (Lo m F) h - ∫ y, F y * h y| := abs_pos.2 (sub_ne_zero.2 k)
  set X := |TG α (Lo m F) h - ∫ y, F y * h y|
  set Y := TG α χ fun y => |h y|
  have := key (X / (2 * c * (|Y| + 1))) (by positivity)
  have q : X / (2 * c * (|Y| + 1)) * c * Y ≤ X / (2 * c * (|Y| + 1)) * c * (|Y| + 1) := by gcongr; linarith [le_abs_self Y]
  have q' : X / (2 * c * (|Y| + 1)) * c * (|Y| + 1) = X / 2 := by field_simp
  linarith

end RealTime.AdsM
