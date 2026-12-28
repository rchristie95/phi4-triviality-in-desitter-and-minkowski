import FixedCoupling.RgSob5

/-!
Tools for the counterexample to Lemma 7 of `notes/t2_t4_norms.md` with `b^□` in the regulators (`RgSob7`).

* `sob_T_clm`, `sob_T_osc`, `sob_T_osc0`, `sob_T_gauss`: Taylor norms of a linear functional `Λ`, of `e^Λ - 1` for imaginary `Λ`
  (also at zero field, where it is at most `e^θ - 1`), and of `exp(-c ∑_b ‖φ/h‖²_(L²(b)))`.
* `sob_walk`: the polymer, 64 blocks: from `b = (0,0,0,0)` up to `(0,16,0,0)`, across to `(31,16,0,0)` and down to
  `c = (31,0,0,0)`. (The note: "a row that leaves `b` upwards, crosses, and comes down to `c`".)
* `sob_field`: a function `θ` with `θ(y) = 1`, `θ(y') = 0` for the neighbouring sites `y ∈ b^□`, `y' ∈ c^□`, whose norm on every
  `d^□`, `d` in the polymer, is bounded independently of the side of the blocks.
-/

open scoped NNReal ENNReal ContDiff
open Finset

namespace Rg

/-! ### Taylor norms -/

section taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sob_T_clm (p : Seminorm ℝ E) (Λ : E →L[ℝ] ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ f, ‖Λ f‖ ≤ θ * p f) (φ : E) :
    norm_T p Λ φ ≤ ENNReal.ofReal (‖Λ φ‖ + θ) := by
  have hfd : fderiv ℝ Λ = fun _ => Λ := funext fun φ => Λ.fderiv
  have h2 : ∀ ψ, iteratedFDeriv ℝ 2 Λ ψ = 0 := fun ψ => by
    ext m; rw [iteratedFDeriv_two_apply, hfd]; simp
  rw [norm_T_eq_add, tsum_eq_single 0, ENNReal.ofReal_add (norm_nonneg _) hθ, ofReal_norm]
  · gcongr
    rw [norm_A, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    refine norm_D_le fun f hf => ?_
    rw [iteratedFDeriv_one_apply, hfd, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((h _).trans ?_)
    exact mul_le_of_le_one_right hθ (hf 0)
  · intro n hn
    have : norm_D p Λ (n + 1) φ ≤ 0 := norm_D_le fun f _ => by
      rw [norm_deriv_zero h2 (n + 1) (by omega) φ]; simp
    rw [norm_A, le_antisymm this zero_le, mul_zero]

theorem sob_T_expi (p : Seminorm ℝ E) (Λ : E →L[ℝ] ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ f, ‖Λ f‖ ≤ θ * p f)
    (hre : ∀ f, (Λ f).re = 0) (φ : E) : norm_T p (fun y => Complex.exp (Λ y)) φ ≤ ENNReal.ofReal (Real.exp θ) := by
  have h1 := sob_T_clm p Λ hθ h φ
  refine (norm_T_exp p Λ.contDiff φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  rw [hre]; linarith

theorem sob_T_osc (p : Seminorm ℝ E) (Λ : E →L[ℝ] ℂ) (h : ∀ f, ‖Λ f‖ ≤ p f)
    (hre : ∀ f, (Λ f).re = 0) (φ : E) : norm_T p (fun y => Complex.exp (Λ y) + (-1)) φ ≤ 4 := by
  have h1 := sob_T_expi p Λ zero_le_one (fun f => by simpa using h f) hre φ
  refine (norm_T_add_le p Λ.contDiff.cexp contDiff_const φ).trans ?_
  rw [norm_T_const]
  have h2 : ENNReal.ofReal (Real.exp 1) ≤ 3 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by have := Real.exp_one_lt_d9; linarith)
  calc _ ≤ (3 : ℝ≥0∞) + 1 := by
        gcongr
        · exact h1.trans h2
        · simp
    _ = 4 := by norm_num

theorem sob_T_osc0 (p : Seminorm ℝ E) (Λ : E →L[ℝ] ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ∀ f, ‖Λ f‖ ≤ θ * p f)
    (hre : ∀ f, (Λ f).re = 0) : norm_T p (fun y => Complex.exp (Λ y) + (-1)) 0 ≤ ENNReal.ofReal (2 * θ) := by
  have h1 := sob_T_expi p Λ hθ h hre 0
  rw [norm_T_eq_add] at h1 ⊢
  have h2 : ∀ n, norm_A p (fun y => Complex.exp (Λ y) + (-1)) (n + 1) 0 = norm_A p (fun y => Complex.exp (Λ y)) (n + 1) 0 := by
    intro n
    have : iteratedFDeriv ℝ (n + 1) (fun y => Complex.exp (Λ y) + (-1)) = iteratedFDeriv ℝ (n + 1) fun y => Complex.exp (Λ y) := by
      have e : fderiv ℝ (fun y => Complex.exp (Λ y) + (-1)) = fderiv ℝ fun y => Complex.exp (Λ y) :=
        funext fun y => fderiv_add_const _
      funext z
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, e]
    rw [norm_A, norm_A, norm_D, norm_D, this]
  simp only [h2]
  simp only [map_zero, Complex.exp_zero, add_neg_cancel, eNorm_zero, zero_add] at h1 ⊢
  have h3 : (‖(1 : ℂ)‖ₑ) = ENNReal.ofReal 1 := by simp
  rw [h3] at h1
  have h4 := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h1
  rw [← ENNReal.ofReal_sub _ zero_le_one] at h4
  refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
  have h5 := Real.abs_exp_sub_one_le (x := θ) (by rwa [abs_of_nonneg hθ])
  rw [abs_of_nonneg hθ] at h5
  exact (le_abs_self _).trans h5

theorem sob_T_pow (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (φ : E) (n : ℕ) :
    norm_T p (fun y => F y ^ n) φ ≤ norm_T p F φ ^ n := by
  have := norm_T_prod_le p (range n) (F := fun _ => F) (fun _ _ => hF) φ
  simpa using this

theorem sob_T_sum {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι) {F : ι → E → ℂ} (h : ∀ i, ContDiff ℝ ∞ (F i)) (φ : E) :
    norm_T p (fun y => ∑ i ∈ s, F i y) φ ≤ ∑ i ∈ s, norm_T p (F i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (norm_T_add_le p (h a) (ContDiff.sum fun i _ => h i) φ).trans ?_
    gcongr

end taylor

section gauss
variable {d M : ℕ} [NeZero M] {β : Type*}

/-- The value of the field at a site, divided by `h`, with values in `ℂ`. -/
noncomputable def sob_ev (h : ℝ≥0) (x : norm_Site d M) : (norm_Site d M → ℝ) →L[ℝ] ℂ :=
  (h : ℝ)⁻¹ • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)

omit [NeZero M] in
theorem sob_ev_apply (h : ℝ≥0) (x : norm_Site d M) (φ : norm_Site d M → ℝ) : sob_ev h x φ = ((φ x / h : ℝ) : ℂ) := by
  simp [sob_ev, div_eq_inv_mul]

/-- `exp(-c ∑_b ‖φ/h‖²_(L²(b)))`. -/
noncomputable def sob_gau (c : ℝ) (h : ℝ≥0) (bl : β → Finset (norm_Site d M)) (X : Finset β) (φ : norm_Site d M → ℝ) : ℂ :=
  Complex.exp (-((c * ∑ b ∈ X, norm_avg (bl b) h φ : ℝ) : ℂ))

omit [NeZero M] in
theorem sob_quad_eq (c : ℝ) (h : ℝ≥0) (bl : β → Finset (norm_Site d M)) (X : Finset β) (φ : norm_Site d M → ℝ) :
    ((c * ∑ b ∈ X, norm_avg (bl b) h φ : ℝ) : ℂ)
      = ∑ b ∈ X, ∑ x ∈ bl b, ((c / (bl b).card : ℝ) : ℂ) * (sob_ev h x φ * sob_ev h x φ) := by
  simp only [sob_ev_apply]
  rw [Finset.mul_sum]
  push_cast [norm_avg]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem sob_quad_smooth (c : ℝ) (h : ℝ≥0) (bl : β → Finset (norm_Site d M)) (X : Finset β) :
    ContDiff ℝ ∞ fun φ : norm_Site d M → ℝ => ((c * ∑ b ∈ X, norm_avg (bl b) h φ : ℝ) : ℂ) := by
  simp only [sob_quad_eq]
  exact ContDiff.sum fun b _ => ContDiff.sum fun x _ =>
    contDiff_const.mul ((sob_ev h x).contDiff.mul (sob_ev h x).contDiff)

theorem sob_gau_smooth (c : ℝ) (h : ℝ≥0) (bl : β → Finset (norm_Site d M)) (X : Finset β) :
    ContDiff ℝ ∞ (sob_gau c h bl X) := (sob_quad_smooth c h bl X).neg.cexp

/-- The Gaussian factor in the norm at `h`. -/
theorem sob_T_gauss {c : ℝ} (hc : 0 ≤ c) {h : ℝ≥0} (hh : h ≠ 0) (R : ℝ≥0) (P : ℕ) (bl : β → Finset (norm_Site d M))
    (hbl : ∀ b, (bl b).Nonempty) (X : Finset β) (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h R P) (sob_gau c h bl X) φ
      ≤ ENNReal.ofReal (Real.exp (3 * c * X.card - c / 2 * ∑ b ∈ X, norm_avg (bl b) h φ)) := by
  have hh' : (0 : ℝ) < h := by positivity
  set p : Seminorm ℝ (norm_Site d M → ℝ) := norm_Phi h R P with hp
  set Q : (norm_Site d M → ℝ) → ℂ := fun φ => ((c * ∑ b ∈ X, norm_avg (bl b) h φ : ℝ) : ℂ) with hQ
  have hev : ∀ x, norm_T p (sob_ev h x) φ ≤ ENNReal.ofReal (|φ x / h| + 1) := by
    intro x
    have h1 := sob_T_clm p (sob_ev h x) zero_le_one (fun f => by
      rw [sob_ev_apply, Complex.norm_real, one_mul, Real.norm_eq_abs, abs_div, abs_of_pos hh', div_le_iff₀' hh']
      exact norm_abs_le_Phi hh P f x) φ
    rwa [sob_ev_apply, Complex.norm_real, Real.norm_eq_abs] at h1
  have hT : norm_T p Q φ ≤ ENNReal.ofReal (∑ b ∈ X, ∑ x ∈ bl b, c / (bl b).card * (|φ x / h| + 1) ^ 2) := by
    have e : Q = fun φ => ∑ b ∈ X, ∑ x ∈ bl b, ((c / (bl b).card : ℝ) : ℂ) * (sob_ev h x φ * sob_ev h x φ) :=
      funext fun φ => sob_quad_eq c h bl X φ
    have hs : ∀ (r : ℂ) x, ContDiff ℝ ∞ fun φ : norm_Site d M → ℝ => r * (sob_ev h x φ * sob_ev h x φ) := fun r x =>
      contDiff_const.mul ((sob_ev h x).contDiff.mul (sob_ev h x).contDiff)
    rw [e, ENNReal.ofReal_sum_of_nonneg fun b _ => Finset.sum_nonneg fun x _ => by positivity]
    refine (sob_T_sum p X (fun b => ContDiff.sum fun x _ => hs _ x) φ).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
    refine (sob_T_sum p (bl b) (fun x => hs _ x) φ).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_T_mul_le p contDiff_const ((sob_ev h x).contDiff.mul (sob_ev h x).contDiff) φ).trans ?_
    rw [norm_T_const, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), pow_two]
    gcongr
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · exact (norm_T_mul_le p (sob_ev h x).contDiff (sob_ev h x).contDiff φ).trans (mul_le_mul' (hev x) (hev x))
  have h1 := norm_T_exp_neg p (sob_quad_smooth c h bl X) φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT)
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ => by positivity)] at h2
  rw [Complex.ofReal_re]
  refine (add_le_add_right h2 _).trans ?_
  have h3 : ∀ b ∈ X, ∑ x ∈ bl b, c / (bl b).card * (|φ x / h| + 1) ^ 2 ≤ 3 * c + 3 / 2 * c * norm_avg (bl b) h φ := by
    intro b _
    have hcard : (0 : ℝ) < (bl b).card := by exact_mod_cast (hbl b).card_pos
    calc ∑ x ∈ bl b, c / (bl b).card * (|φ x / h| + 1) ^ 2
        ≤ ∑ x ∈ bl b, c / (bl b).card * (3 + 3 / 2 * (φ x / h) ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          gcongr
          rw [← sq_abs (φ x / h)]
          nlinarith [sq_nonneg (|φ x / h| - 2)]
      _ = _ := by
          rw [norm_avg, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h4
  linarith

end gauss

/-! ### The polymer and the field -/

theorem sob_Phi_side {d M : ℕ} [NeZero M] {h R R₀ : ℝ≥0} (hh : h ≠ 0) {c : ℝ} (hc : 1 ≤ c) (hR : (R : ℝ) ≤ c * R₀) (P : ℕ)
    (f : norm_Site d M → ℝ) : norm_Phi h R P f ≤ c ^ P * norm_Phi h R₀ P f := by
  have h0 : 0 ≤ norm_Phi h R₀ P f := apply_nonneg _ _
  refine (norm_Phi_le_iff hh f (by positivity)).2 fun q hq w x => ?_
  have h1 := (norm_Phi_le_iff hh f h0).1 le_rfl q hq w x
  calc (R : ℝ) ^ q * |norm_diffs w f x| ≤ (c * R₀) ^ q * |norm_diffs w f x| := by gcongr
    _ = c ^ q * ((R₀ : ℝ) ^ q * |norm_diffs w f x|) := by ring
    _ ≤ c ^ P * (norm_Phi h R₀ P f * h) := by gcongr
    _ = _ := by ring

theorem sob_pi_inj {d M : ℕ} {n n' : Fin d → ℤ} (h : sob_pi M n = sob_pi M n') (hn : ∀ i, |n i - n' i| < M) : n = n' := by
  obtain ⟨k, hk⟩ := sob_pi_eq_iff.1 h
  funext i
  have h1 := congrFun hk i
  have h2 := hn i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h3 : n i - n' i = M * k i := by linarith
  have hM : (0 : ℤ) < M := (abs_nonneg _).trans_lt h2
  rw [h3, abs_mul, abs_of_pos hM] at h2
  have h4 : |k i| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h5 : k i = 0 := Int.abs_lt_one_iff.1 h4
  rw [h5, mul_zero] at h3; linarith

section poly
variable {L N j : ℕ}

/-- The walk: up, across, down. -/
def sob_walk (hm : 64 ≤ L ^ (N - j)) (s : ℕ) : sob_Blk 4 L N j := fun i =>
  ⟨if i = 0 then min (s - 16) 31 else if i = 1 then min (min s 16) (63 - s) else 0, by
    split_ifs <;> omega⟩

/-- The polymer. -/
def sob_X (hm : 64 ≤ L ^ (N - j)) : Finset (sob_Blk 4 L N j) := (range 64).image (sob_walk hm)

theorem sob_X_card (hm : 64 ≤ L ^ (N - j)) : (sob_X hm).card ≤ 64 := by
  simpa [sob_X] using Finset.card_image_le (s := range 64) (f := sob_walk hm)

/-- Connected: any two blocks are joined by blocks of `X`, consecutive ones at distance at most 1. -/
def sob_conn {d : ℕ} (X : Finset (sob_Blk d L N j)) : Prop := ∀ b ∈ X, ∀ b' ∈ X,
  Relation.ReflTransGen (fun u v : sob_Blk d L N j => u ∈ X ∧ v ∈ X ∧ ∀ i, |((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)| ≤ 1) b b'

theorem sob_X_conn (hm : 64 ≤ L ^ (N - j)) : sob_conn (sob_X hm) := by
  set r := fun u v : sob_Blk 4 L N j => u ∈ sob_X hm ∧ v ∈ sob_X hm ∧ ∀ i, |((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)| ≤ 1 with hr
  have hsym : ∀ u v, r u v → r v u := fun u v h => ⟨h.2.1, h.1, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩
  have h0 : ∀ s, s < 64 → Relation.ReflTransGen r (sob_walk hm 0) (sob_walk hm s) := by
    intro s
    induction s with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ s ih =>
      intro hs
      refine (ih (by omega)).tail ⟨Finset.mem_image_of_mem _ (mem_range.2 (by omega)),
        Finset.mem_image_of_mem _ (mem_range.2 hs), fun i => ?_⟩
      simp only [sob_walk]
      rw [abs_le]
      split_ifs <;> constructor <;> omega
  intro b hb b' hb'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hb'
  have hS : Std.Symm r := ⟨hsym⟩
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (h0 s (mem_range.1 hs))).trans (h0 s' (mem_range.1 hs'))

/-- Integer coordinates of the site `y`: the last site in direction 0 before the plane of the face. -/
def sob_yv (R : ℕ) (e : ℤ) : Fin 4 → ℤ := fun i => if i = 0 then 16 * R - 1 + e else (R / 4 : ℕ)

/-- **The field** of the counterexample, up to a factor. -/
theorem sob_field (P : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L N j : ℕ) [NeZero L] (hm : 64 ≤ L ^ (N - j)), j ≤ N → 8 ≤ L ^ j →
    ∃ θ : norm_Site 4 (L ^ N) → ℝ, θ (sob_pi (L ^ N) (sob_yv (L ^ j) 0)) = 1 ∧ θ (sob_pi (L ^ N) (sob_yv (L ^ j) 1)) = 0 ∧
      (∀ x, |θ x| ≤ C) ∧ ∀ l : ℝ≥0, l ≠ 0 → ∀ b ∈ sob_X hm, norm_PhiY l (L ^ j : ℕ) P (sob_nbd 15 b) θ ≤ C / l := by
  have hC0 := sob_C_pos P
  refine ⟨8 ^ P * sob_C P, by positivity, ?_⟩
  intro L N j _ hm hj hR
  obtain ⟨R, hRdef⟩ : ∃ R, R = L ^ j := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = L ^ N := ⟨_, rfl⟩
  have hM : 64 * R ≤ M := by
    have : L ^ j * L ^ (N - j) = L ^ N := by rw [← pow_add]; congr 1; omega
    rw [hRdef, hMdef, ← this, mul_comm]; exact Nat.mul_le_mul_left _ hm
  have hNZ : NeZero (L ^ N) := inferInstance
  rw [← hRdef] at hR
  set r := R / 4 with hr
  have hr0 : 0 < r := by omega
  have hr1 : 2 * r + 2 ≤ R := by omega
  have hr2 : R ≤ 8 * r := by omega
  set a : Fin 4 → ℤ := sob_yv R 0 with ha
  obtain ⟨χ, h1, h2, h3⟩ := sob_ext_supp (M := L ^ N) hr0 P a 2 (by rw [← hMdef]; omega) (fun _ => 1) (γ := 1) zero_le_one
    (fun v _ x _ => by
      match v with
      | [] => simp [sob_D]
      | e :: l => rw [sob_D_const]; simp only [abs_zero]; positivity)
  have hΦ : ∀ l : ℝ≥0, l ≠ 0 → norm_Phi l (L ^ j : ℕ) P χ ≤ 8 ^ P * sob_C P / l := by
    intro l hl
    have h4 := sob_Phi_side (R := (L ^ j : ℕ)) (R₀ := (r : ℕ)) hl (c := 8) (by norm_num)
      (by rw [← hRdef]; push_cast; exact_mod_cast hr2) P χ
    refine h4.trans ?_
    rw [mul_div_assoc]
    gcongr
    simpa using h2 l hl
  have hv : ∀ n : Fin 4 → ℤ, 0 ≤ n 0 → n 0 < 64 * R → (((sob_pi (L ^ N) n) 0).val : ℤ) = n 0 := by
    intro n h0 h4
    rw [sob_pi, ZMod.val_intCast]
    refine Int.emod_eq_of_lt h0 ?_
    rw [← hMdef]
    have : ((64 * R : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
    push_cast at this; linarith
  have hR8 : (8 : ℤ) ≤ R := by exact_mod_cast hR
  set θ : norm_Site 4 (L ^ N) → ℝ := fun x => if (x 0).val < 16 * R then χ x else 0 with hθ
  have ha0 : a 0 = 16 * R - 1 := by simp [ha, sob_yv]
  have hai : ∀ i, i ≠ 0 → a i = r := fun i hi => by simp [ha, sob_yv, hi, hr]
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have h5 : (((sob_pi (L ^ N) (sob_yv (L ^ j) 0)) 0).val : ℤ) = 16 * R - 1 := by
      rw [← hRdef, hv _ (by rw [← ha, ha0]; omega) (by rw [← ha, ha0]; omega), ← ha, ha0]
    simp only [hθ]
    rw [ite_eq_left (by omega), ← hRdef]
    exact h1 a fun i => by constructor <;> push_cast <;> omega
  · have h5 : (((sob_pi (L ^ N) (sob_yv (L ^ j) 1)) 0).val : ℤ) = 16 * R := by
      rw [← hRdef, hv _ (by simp [sob_yv]) (by simp [sob_yv]; omega)]; simp [sob_yv]
    simp only [hθ]
    rw [ite_eq_right (by omega)]
  · intro x
    have h5 := norm_abs_le_Phi (h := 1) (R := (L ^ j : ℕ)) one_ne_zero P χ x
    have h6 := hΦ 1 one_ne_zero
    simp only [NNReal.coe_one, one_mul, div_one] at h5 h6
    simp only [hθ]
    split_ifs
    · exact h5.trans h6
    · rw [abs_zero]; positivity
  · intro l hl b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hb
    have hs' := mem_range.1 hs
    -- coordinates of the sites in the neighbourhood at which `χ ≠ 0`
    have key : ∀ x ∈ sob_nbd 15 (sob_walk hm s), χ x ≠ 0 → ∃ n : Fin 4 → ℤ, sob_pi (L ^ N) n = x ∧
        (∀ i, R * ((sob_walk hm s i : ℕ) : ℤ) - 15 * R ≤ n i ∧ n i < R * ((sob_walk hm s i : ℕ) : ℤ) + 16 * R) ∧
        ∀ i, a i - r ≤ n i ∧ n i < a i + 2 + r := by
      rintro x ⟨n, hn, rfl⟩ hx
      obtain ⟨n', hn', he⟩ := h3 _ hx
      have hn1 : ∀ i, R * ((sob_walk hm s i : ℕ) : ℤ) - 15 * R ≤ n i ∧ n i < R * ((sob_walk hm s i : ℕ) : ℤ) + 16 * R := by
        intro i
        have h5 := hn i
        simp only [sob_sh, sob_co, ← hRdef] at h5
        push_cast at h5
        constructor <;> linarith [h5.1, h5.2]
      have hn2 : ∀ i, a i - r ≤ n' i ∧ n' i < a i + 2 + r := fun i => by
        have h5 := hn' i
        push_cast at h5
        constructor <;> linarith [h5.1, h5.2]
      have hnn : n' = n := by
        refine sob_pi_inj he fun i => ?_
        have h5 := hn1 i; have h6 := hn2 i
        have h7 : ((sob_walk hm s i : ℕ) : ℤ) ≤ 31 := by
          simp only [sob_walk]; split_ifs <;> push_cast <;> omega
        have h8 : (0 : ℤ) ≤ ((sob_walk hm s i : ℕ) : ℤ) := by positivity
        have h9 : ((64 * R : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
        push_cast at h9
        have h10 : (R : ℤ) * ((sob_walk hm s i : ℕ) : ℤ) ≤ R * 31 := by gcongr
        have h11 : (0 : ℤ) ≤ (R : ℤ) * ((sob_walk hm s i : ℕ) : ℤ) := by positivity
        rw [← hMdef, abs_lt]
        by_cases hi : i = 0
        · subst hi; rw [ha0] at h6; constructor <;> omega
        · rw [hai i hi] at h6; constructor <;> omega
      exact ⟨n, rfl, hn1, hnn ▸ hn2⟩
    by_cases hcase : s < 16
    · -- `d^□` does not meet the other side
      have hmem : (χ - θ : norm_Site 4 (L ^ N) → ℝ) ∈ norm_van (sob_nbd 15 (sob_walk hm s)) := by
        intro x hx
        rw [Pi.sub_apply]
        by_cases h0 : χ x = 0
        · simp [hθ, h0]
        obtain ⟨n, rfl, h5, h6⟩ := key x hx h0
        have h7 := h5 0; have h8 := h6 0
        have h9 : ((sob_walk hm s 0 : ℕ) : ℤ) = 0 := by simp [sob_walk]; omega
        rw [h9] at h7; rw [ha0] at h8
        have h10 := hv n (by omega) (by omega)
        simp only [hθ]
        rw [ite_eq_left (by omega), sub_self]
      have h5 := norm_inf_le_add (norm_Phi l (L ^ j : ℕ) P) _ θ hmem
      rw [add_sub_cancel] at h5
      exact h5.trans (hΦ l hl)
    · have hmem : (-θ : norm_Site 4 (L ^ N) → ℝ) ∈ norm_van (sob_nbd 15 (sob_walk hm s)) := by
        intro x hx
        rw [Pi.neg_apply, neg_eq_zero]
        by_cases h0 : χ x = 0
        · simp [hθ, h0]
        obtain ⟨n, rfl, h5, h6⟩ := key x hx h0
        simp only [hθ]
        by_cases hc2 : s ≤ 47
        · -- the row across
          exfalso
          have h7 := h5 1; have h8 := h6 1
          have h9 : ((sob_walk hm s 1 : ℕ) : ℤ) = 16 := by simp [sob_walk]; omega
          rw [h9] at h7; rw [hai 1 (by decide)] at h8
          omega
        · -- the other side
          have h7 := h5 0; have h8 := h6 0
          have h9 : ((sob_walk hm s 0 : ℕ) : ℤ) = 31 := by simp [sob_walk]; omega
          rw [h9] at h7; rw [ha0] at h8
          have h10 := hv n (by omega) (by omega)
          rw [ite_eq_right (by omega)]
      have h5 := norm_inf_le_add (norm_Phi l (L ^ j : ℕ) P) _ θ hmem
      rw [add_neg_cancel, map_zero] at h5
      exact h5.trans (by positivity)

end poly

end Rg
