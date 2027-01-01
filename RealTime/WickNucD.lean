import RealTime.WickNucC

/-!
# The expansion of a Schwartz function in wave packets

`expand`: every Schwartz function `F` on `ℝ^ι` is the sum of a series `∑ cc a F • aa a`, in the topology of Schwartz space.  Here `a = (m, k)` are two integer vectors, `aa a` is a plane wave of momentum `k` in a
window at `m / 2`, and the coefficients decrease fast (`cc_sum`).  The windows are products of functions of one coordinate.
-/

open Filter Topology MeasureTheory FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace ContDiff

namespace RealTime.Wick

/-! ### Windows in one dimension -/

/-- A smooth step from `0` at `1/8` to `1` at `3/8`. -/
noncomputable def stp (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1 / 2)

/-- A window in `[1/8, 7/8]`, whose translations by multiples of `1/2` have the sum one. -/
noncomputable def wi (t : ℝ) : ℝ := stp t - stp (t - 1 / 2)

/-- A window in `[1/16, 15/16]` that is one on the support of `wi`. -/
noncomputable def wo (t : ℝ) : ℝ := Real.smoothTransition (16 * t - 1) * Real.smoothTransition (15 - 16 * t)

lemma stp_zero {t : ℝ} (h : t ≤ 1 / 8) : stp t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma stp_one {t : ℝ} (h : 3 / 8 ≤ t) : stp t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma wi_supp {t : ℝ} (h : wi t ≠ 0) : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
  constructor
  · by_contra k
    push Not at k
    exact h (by rw [wi, stp_zero k.le, stp_zero (by linarith), sub_zero])
  · by_contra k
    push Not at k
    exact h (by rw [wi, stp_one (by linarith), stp_one (by linarith), sub_self])

lemma wo_supp {t : ℝ} (h : wo t ≠ 0) : t ∈ Set.Icc (1 / 16 : ℝ) (15 / 16) := by
  constructor
  · by_contra k
    push Not at k
    exact h (by rw [wo, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · by_contra k
    push Not at k
    exact h (by rw [wo, Real.smoothTransition.zero_of_nonpos (x := 15 - 16 * t) (by linarith), mul_zero])

lemma wo_one {t : ℝ} (h : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) : wo t = 1 := by
  rw [wo, Real.smoothTransition.one_of_one_le (by linarith [h.1]), Real.smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

lemma wi_smooth : ContDiff ℝ ∞ wi := by
  have a : ContDiff ℝ ∞ stp := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact a.sub (a.comp (by fun_prop))

lemma wo_smooth : ContDiff ℝ ∞ wo := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- **Partition of unity.** -/
lemma wi_sum (t : ℝ) : ∃ s : Finset ℤ, (∀ m ∉ s, wi (t - m / 2) = 0) ∧ ∑ m ∈ s, wi (t - m / 2) = 1 := by
  have h1 := Int.floor_le (2 * t)
  have h2 := Int.lt_floor_add_one (2 * t)
  refine ⟨{⌊2 * t⌋, ⌊2 * t⌋ - 1}, fun m hm => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    by_contra k
    have := wi_supp k
    rcases lt_or_gt_of_ne hm.1 with l | l
    · have l' : m ≤ ⌊2 * t⌋ - 2 := by omega
      have l'' : (m : ℝ) ≤ ⌊2 * t⌋ - 2 := by exact_mod_cast l'
      linarith [this.2]
    · have l' : ⌊2 * t⌋ + 1 ≤ m := by omega
      have l'' : (⌊2 * t⌋ : ℝ) + 1 ≤ m := by exact_mod_cast l'
      linarith [this.1]
  · rw [Finset.sum_pair (by omega)]
    push_cast
    rw [wi, wi, stp_zero (t := t - ⌊2 * t⌋ / 2 - 1 / 2) (by linarith), stp_one (t := t - (⌊2 * t⌋ - 1) / 2) (by linarith),
      show t - ((⌊2 * t⌋ : ℝ) - 1) / 2 - 1 / 2 = t - ⌊2 * t⌋ / 2 by ring]
    ring

/-! ### Summable weights -/

lemma prod_sum {ι : Type*} [Fintype ι] {g : ℤ → ℝ} (g0 : ∀ m, 0 ≤ g m) (s : Summable g) : Summable fun m : ι → ℤ => ∏ j, g (m j) := by
  classical
  refine summable_of_sum_le (c := (∑' m, g m) ^ Fintype.card ι) (fun m => Finset.prod_nonneg fun j _ => g0 _) fun u => ?_
  have sub : u ⊆ Fintype.piFinset fun j => u.image fun m => m j := fun m hm => Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem (fun m : ι → ℤ => m j) hm
  calc _ ≤ ∑ m ∈ Fintype.piFinset (fun j => u.image fun m => m j), ∏ j, g (m j) := Finset.sum_le_sum_of_subset_of_nonneg sub fun m _ _ => Finset.prod_nonneg fun j _ => g0 _
    _ = ∏ j, ∑ m ∈ u.image (fun m => m j), g m := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _j : ι, ∑' m, g m := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => g0 _) fun j _ => s.sum_le_tsum _ fun _ _ => g0 _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

section
variable {ι : Type*} [Fintype ι]

/-- The vector `k`. -/
noncomputable def mom (k : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => (k j : ℝ)

/-- The vector `m / 2`. -/
noncomputable def lat (m : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => (m j : ℝ) / 2

lemma lat_sum : Summable fun m : ι → ℤ => ((1 + ‖lat m‖) ^ (2 * Fintype.card ι))⁻¹ := by
  have a : Summable fun m : ℤ => ((1 + |(m : ℝ)| / 2) ^ 2)⁻¹ := by
    have h1 : Summable fun m : ℤ => 4 * (1 / (m : ℝ) ^ 2) + if m = 0 then 1 else 0 :=
      ((Real.summable_one_div_int_pow.2 (by norm_num)).mul_left 4).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
    rcases eq_or_ne m 0 with rfl | h
    · simp
    · have : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast h)
      rw [ite_eq_right h, add_zero, ← sq_abs (m : ℝ), mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (prod_sum (ι := ι) (fun m => by positivity) a)
  rw [Finset.prod_inv_distrib, pow_mul]
  gcongr
  calc ∏ j, (1 + |(m j : ℝ)| / 2) ^ 2 ≤ ∏ _j : ι, (1 + ‖lat m‖) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        have := PiLp.norm_apply_le (lat m) j
        rw [lat, Real.norm_eq_abs, abs_div, abs_two] at this
        rw [← lat] at this
        gcongr
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

lemma mom_sum : Summable fun m : ι → ℤ => ((1 + ‖mom m‖) ^ (2 * Fintype.card ι))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (lat_sum (ι := ι))
  have : ‖lat m‖ ≤ ‖mom m‖ := by
    have e : lat m = (1 / 2 : ℝ) • mom m := by ext j; simp [lat, mom]; ring
    rw [e, norm_smul]; norm_num
    linarith [norm_nonneg (mom m)]
  gcongr

/-! ### The expansion -/

lemma cs_prod {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g) (h : ∀ t, g t ≠ 0 → t ∈ Set.Icc (0 : ℝ) 1) :
    HasCompactSupport (fun x : EuclideanSpace ℝ ι => ((∏ j, g (x j) : ℝ) : ℂ)) ∧ ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => ((∏ j, g (x j) : ℝ) : ℂ) := by
  constructor
  · refine HasCompactSupport.intro (K := (WithLp.toLp 2) '' (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1)) ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)) fun x hx => ?_
    have : ∃ j, g (x j) = 0 := by
      by_contra k
      push Not at k
      exact hx ⟨WithLp.ofLp x, fun j _ => h _ (k j), rfl⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, Complex.ofReal_zero]
  · refine Complex.ofRealCLM.contDiff.comp (contDiff_prod fun j _ => sg.comp ?_)
    exact contDiff_euclidean.1 contDiff_id j

lemma wi_cs : HasCompactSupport (fun x : EuclideanSpace ℝ ι => ((∏ j, wi (x j) : ℝ) : ℂ)) ∧ ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => ((∏ j, wi (x j) : ℝ) : ℂ) :=
  cs_prod wi_smooth fun _ h => ⟨by linarith [(wi_supp h).1], by linarith [(wi_supp h).2]⟩
lemma wo_cs : HasCompactSupport (fun x : EuclideanSpace ℝ ι => ((∏ j, wo (x j) : ℝ) : ℂ)) ∧ ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => ((∏ j, wo (x j) : ℝ) : ℂ) :=
  cs_prod wo_smooth fun _ h => ⟨by linarith [(wo_supp h).1], by linarith [(wo_supp h).2]⟩

variable (ι) in
/-- The inner window. -/
noncomputable def win : 𝓢(EuclideanSpace ℝ ι, ℂ) := wi_cs.1.toSchwartzMap wi_cs.2
variable (ι) in
/-- The outer window. -/
noncomputable def wou : 𝓢(EuclideanSpace ℝ ι, ℂ) := wo_cs.1.toSchwartzMap wo_cs.2

lemma win_app (x : EuclideanSpace ℝ ι) : win ι x = ((∏ j, wi (x j) : ℝ) : ℂ) := rfl
lemma wou_app (x : EuclideanSpace ℝ ι) : wou ι x = ((∏ j, wo (x j) : ℝ) : ℂ) := rfl

/-- The coefficients of `F`. -/
noncomputable def cc (a : (ι → ℤ) × (ι → ℤ)) (F : 𝓢(EuclideanSpace ℝ ι, ℂ)) : ℂ := coe (win ι) (lat a.1) (mom a.2) F
/-- The wave packets. -/
noncomputable def aa (a : (ι → ℤ) × (ι → ℤ)) : 𝓢(EuclideanSpace ℝ ι, ℂ) := atm (wou ι) (lat a.1) (mom a.2)

/-- The weights that bound the coefficients. -/
noncomputable def wgt (a : (ι → ℤ) × (ι → ℤ)) : ℝ := ((1 + ‖lat a.1‖) ^ (2 * Fintype.card ι))⁻¹ * ((1 + ‖mom a.2‖) ^ (2 * Fintype.card ι))⁻¹

omit [Fintype ι] in
lemma mul_sum {α β : Type*} {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hg : Summable g) (h1 : ∀ a, 0 ≤ f a) (h2 : ∀ b, 0 ≤ g b) : Summable fun a : α × β => f a.1 * g a.2 :=
  hf.mul_of_nonneg hg h1 h2

lemma wgt_sum : Summable (wgt (ι := ι)) := by
  have p1 : ∀ m : ι → ℤ, 0 ≤ ((1 + ‖lat m‖) ^ (2 * Fintype.card ι))⁻¹ := fun m => by positivity
  have p2 : ∀ m : ι → ℤ, 0 ≤ ((1 + ‖mom m‖) ^ (2 * Fintype.card ι))⁻¹ := fun m => by positivity
  exact mul_sum (f := fun m : ι → ℤ => ((1 + ‖lat m‖) ^ (2 * Fintype.card ι))⁻¹) (g := fun m : ι → ℤ => ((1 + ‖mom m‖) ^ (2 * Fintype.card ι))⁻¹) lat_sum mom_sum p1 p2

/-- **The coefficients decrease fast.** -/
lemma cc_le (p : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a (F : 𝓢(EuclideanSpace ℝ ι, ℂ)), ‖cc a F‖ * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p) ≤ C * nn N F * wgt a := by
  obtain ⟨N, C, C0, h⟩ := coe_le (win ι) (p + 2 * Fintype.card ι)
  refine ⟨N, C, C0, fun a F => ?_⟩
  have := h (lat a.1) (mom a.2) F
  rw [wgt, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) this
  rw [cc, pow_add, pow_add]; ring

/-- The seminorms of the wave packets increase at most like a power. -/
lemma aa_le (N : ℕ) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : (ι → ℤ) × (ι → ℤ), nn N (aa a) ≤ C * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p) := by
  obtain ⟨p, C, C0, h⟩ := atm_le (wou ι) N
  exact ⟨p, C, C0, fun a => h _ _⟩

lemma ca_sum (F : 𝓢(EuclideanSpace ℝ ι, ℂ)) (N : ℕ) : Summable fun a => nn N (cc a F • aa a) := by
  obtain ⟨p, C, C0, h⟩ := aa_le (ι := ι) N
  obtain ⟨N', C', C0', h'⟩ := cc_le (ι := ι) p
  refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) (fun a => ?_) ((wgt_sum (ι := ι)).mul_left (C * (C' * nn N' F)))
  rw [map_smul_eq_mul]
  calc _ ≤ ‖cc a F‖ * (C * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p)) := by gcongr; exact h a
    _ = C * (‖cc a F‖ * ((1 + ‖lat a.1‖) ^ p * (1 + ‖mom a.2‖) ^ p)) := by ring
    _ ≤ C * (C' * nn N' F * wgt a) := mul_le_mul_of_nonneg_left (h' a F) C0
    _ = _ := by ring

lemma win_part (x : EuclideanSpace ℝ ι) : HasSum (fun m : ι → ℤ => win ι (x - lat m)) 1 := by
  classical
  choose s h1 h2 using fun j => wi_sum (x j)
  have e : ∀ m : ι → ℤ, win ι (x - lat m) = ((∏ j, wi (x j - m j / 2) : ℝ) : ℂ) := fun m => win_app _
  have : ∑ m ∈ Fintype.piFinset s, win ι (x - lat m) = 1 := by
    simp only [e]
    rw [← Complex.ofReal_sum, ← Finset.prod_univ_sum s fun j (m : ℤ) => wi (x j - m / 2)]
    simp [h2]
  rw [← this]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Fintype.mem_piFinset] at hm
  push Not at hm
  obtain ⟨j, hj⟩ := hm
  rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (h1 j _ hj), Complex.ofReal_zero]

omit [Fintype ι] in
lemma pwv_eq [Fintype ι] (k : ι → ℤ) (x : EuclideanSpace ℝ ι) : Complex.exp (2 * π * Complex.I * (⟪mom k, x⟫ : ℝ)) = pwv k (WithLp.ofLp x) := by
  rw [pwv, PiLp.inner_apply]
  congr 2
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mom, mul_comm]

lemma cc_eq (a : (ι → ℤ) × (ι → ℤ)) (F : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    cc a F = ∫ y : ι → ℝ, pwv (-a.2) y * (win ι (WithLp.toLp 2 y - lat a.1) * F (WithLp.toLp 2 y)) := by
  rw [cc, coe_eq, ← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have : mom (-a.2) = -mom a.2 := by ext j; simp [mom]
  change Complex.exp (2 * π * Complex.I * (-⟪mom a.2, WithLp.toLp 2 y⟫ : ℝ)) * _ = pwv (-a.2) y * _
  rw [← inner_neg_left, ← this, pwv_eq]

/-- The Fourier series in one window. -/
lemma win_series (F : 𝓢(EuclideanSpace ℝ ι, ℂ)) (m : ι → ℤ) (x : EuclideanSpace ℝ ι) : HasSum (fun k : ι → ℤ => (cc (m, k) F • aa (m, k)) x) (win ι (x - lat m) * F x) := by
  have e : ∀ k, (cc (m, k) F • aa (m, k)) x = (cc (m, k) F * pwv k (WithLp.ofLp x)) * wou ι (x - lat m) := fun k => by
    change cc (m, k) F * aa (m, k) x = _
    rw [aa, atm_app, pwv_eq, mul_assoc]
  simp only [e]
  have wc : ∀ y : EuclideanSpace ℝ ι, win ι (y - lat m) ≠ 0 → ∀ j, y j - m j / 2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := fun y hy j => by
    refine wi_supp fun k => hy ?_
    rw [win_app, Finset.prod_eq_zero (Finset.mem_univ j) k, Complex.ofReal_zero]
  by_cases h : ∀ j, x j - m j / 2 ∈ Set.Ioo (0 : ℝ) 1
  · have b := box_series (ι := ι) (f := fun y => win ι (WithLp.toLp 2 y - lat m) * F (WithLp.toLp 2 y)) ?_ (b := fun j => (m j : ℝ) / 2) (δ := 1 / 8) (by norm_num) ?_ ?_
      (x := WithLp.ofLp x) fun j => ⟨by linarith [(h j).1], by linarith [(h j).2]⟩
    · have b' := b.mul_right (wou ι (x - lat m))
      have e1 : win ι (x - lat m) * F x = win ι (WithLp.toLp 2 (WithLp.ofLp x) - lat m) * F (WithLp.toLp 2 (WithLp.ofLp x)) * wou ι (x - lat m) := by
        change _ = win ι (x - lat m) * F x * wou ι (x - lat m)
        by_cases z : win ι (x - lat m) = 0
        · rw [z]; ring
        · have : wou ι (x - lat m) = 1 := by
            rw [wou_app, Finset.prod_eq_one, Complex.ofReal_one]
            exact fun j _ => wo_one (wc x z j)
          rw [this, mul_one]
      rw [e1]
      refine b'.congr_fun fun k => ?_
      rw [cc_eq]
    · have c1 : Continuous fun y : ι → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ ι) := PiLp.continuous_toLp 2 _
      exact ((win ι).continuous.comp (c1.sub continuous_const)).mul (F.continuous.comp c1)
    · intro y hy j
      have := wc _ (left_ne_zero_of_mul hy) j
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have : Summable fun k : ι → ℤ => cc (m, k) F := by
        obtain ⟨N, C, C0, h⟩ := cc_le (ι := ι) 0
        have s := (wgt_sum (ι := ι)).comp_injective (i := fun k : ι → ℤ => (m, k)) fun _ _ h => (Prod.ext_iff.1 h).2
        refine Summable.of_norm_bounded (s.mul_left (C * nn N F)) fun k => ?_
        simpa using h (m, k) F
      exact this.congr fun k => cc_eq (m, k) F
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have z1 : win ι (x - lat m) = 0 := by
      by_contra k
      have := wc x k j
      exact hj ⟨by linarith [this.1], by linarith [this.2]⟩
    have z2 : wou ι (x - lat m) = 0 := by
      rw [wou_app, Finset.prod_eq_zero (Finset.mem_univ j), Complex.ofReal_zero]
      by_contra k
      have := wo_supp k
      have e : (x - lat m) j = x j - m j / 2 := rfl
      rw [e] at this
      exact hj ⟨by linarith [this.1], by linarith [this.2]⟩
    simp [z1, z2]

/-- **The expansion of a Schwartz function in wave packets**, in the topology of Schwartz space. -/
theorem expand (F : 𝓢(EuclideanSpace ℝ ι, ℂ)) : HasSum (fun a => cc a F • aa a) F := by
  refine nn_hasSum (fun x => ?_) (ca_sum F)
  have s : Summable fun a => (cc a F • aa a) x := by
    refine Summable.of_norm_bounded (ca_sum F 0) fun a => ?_
    have := nn_weight (N := 0) (k := 0) (n := 0) le_rfl le_rfl (cc a F • aa a) x
    simpa using this
  have h := s.hasSum.prod_fiberwise fun m => win_series F m x
  have h' : HasSum (fun m : ι → ℤ => win ι (x - lat m) * F x) (F x) := by simpa using (win_part x).mul_right (F x)
  rw [h'.unique h]; exact s.hasSum

end

end RealTime.Wick
