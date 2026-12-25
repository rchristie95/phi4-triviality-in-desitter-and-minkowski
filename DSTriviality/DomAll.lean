module

public import DSTriviality.DomGauss
public import DSTriviality.BFFin
public import DSTriviality.TreeBound

/-!
# Gaussian limits in arbitrary regions

In `DomGauss.lean` the test function vanishes outside the region `D`.  Here it is arbitrary, and the smeared field is the sum over the sites of `D` (`TD`).  The new step is that for sums with nonnegative weights
the variance and `3⟨S²⟩² - ⟨S⁴⟩` in the flat model increase with the weights, because `-U₄ ≥ 0` (`Pos4`, Lebowitz' inequality).

* `flat_mono`: this step.
* `dom_all`: `⟨exp(i u T)⟩ - exp(-½ u² ⟨T²⟩) → 0`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Flat
open Current (Z4 zb nrm mem_zb ur rc cr cr_top dl)
open Phi4 (Cfg SubG Loc loc_lin loc_lexp ext)
open Spin (Law G ev)

/-- `-U₄ ≥ 0` for nonnegative couplings. -/
def Pos4 (ρ : Measure ℝ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}, (∀ x y, 0 ≤ A x y) → (∀ x y, A x y = A y x) → ∀ x y z t, 0 ≤ U4 ρ A x y z t

lemma pos_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Pos4 (GS.nphi l mu) := fun h0 _ => U4_nonneg hl h0

lemma pos_ising : Pos4 (Spin.ising 1) := fun {ι} _ _ A h0 hs x y z t => by
  rw [U4_ur h0 hs]
  set K := edg A hs
  have h : cr K (dl x + dl y + (dl z + dl t)) ≤ cr K (dl x + dl y) * cr K (dl z + dl t) + cr K (dl x + dl z) * cr K (dl y + dl t) + cr K (dl x + dl t) * cr K (dl y + dl z) := by
    rw [← Current.u4_add]; exact le_self_add
  have T := cr_top K
  have m := fun A B => ENNReal.mul_ne_top (T A) (T B)
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨m _ _, m _ _⟩, m _ _⟩) h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨m _ _, m _ _⟩) (m _ _), ENNReal.toReal_add (m _ _) (m _ _), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at r
  unfold ur rc
  linarith

variable {ρ : Measure ℝ}

/-- **Larger weights**, in the flat model. -/
lemma flat_mono (N : Nice ρ) (P : Pos4 ρ) {J : ℝ≥0} {M : ℝ} (hM : Bdd ρ J M) {μ : ProbabilityMeasure Cfg} (hμ : IsLim N.law (fl J) (fun _ => True) μ) (s : Finset Z4) {w w' : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (h : ∀ x, w x ≤ w' x) :
    ∫ σ, lin s w σ ^ 2 ∂(μ : Measure Cfg) ≤ ∫ σ, lin s w' σ ^ 2 ∂(μ : Measure Cfg) ∧
    3 * (∫ σ, lin s w σ ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, lin s w σ ^ 4 ∂(μ : Measure Cfg) ≤ 3 * (∫ σ, lin s w' σ ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, lin s w' σ ^ 4 ∂(μ : Measure Cfg) := by
  obtain ⟨V, hV, l⟩ := hμ
  have a := fun {F : Cfg → ℝ} (hF : Loc s F) => (lim_loc N (below_fl J) hM hV l hF).2
  have p := fun (w : Z4 → ℝ) (n : ℕ) => a ((lin_loc s w).pow n)
  have t : ∀ (w : Z4 → ℝ) (n : ℕ) i, ∫ σ, lin s w σ ^ n ∂(law N.law (fl J) (V i) : Measure Cfg) = ev ρ (res (fl J) (V i)) fun φ => (∑ x : V i, (if (x : Z4) ∈ s then w x else 0) * φ x) ^ n := fun w n i => by
    rw [law_ev N.law (V i) (F := fun σ => lin s w σ ^ n) (((lin_loc s w).pow n).1.measurable)]
    unfold lin
    simp only [lin_ext]
  have c0 : ∀ i (x : V i), 0 ≤ if (x : Z4) ∈ s then w x else 0 := fun i x => by split_ifs <;> [exact w0 _; exact le_rfl]
  have cc : ∀ i (x : V i), (if (x : Z4) ∈ s then w x else 0) ≤ if (x : Z4) ∈ s then w' x else 0 := fun i x => by split_ifs <;> [exact h _; exact le_rfl]
  constructor
  · refine le_of_tendsto_of_tendsto' (p w 2) (p w' 2) fun i => ?_
    rw [t, t, ev_two N.law, ev_two N.law]
    exact qd_mono (M := fun x y => G ρ (res (fl J) (V i)) x y) (fun x y => Spin.G_nonneg N.law (fun _ _ => fl_nonneg _ _) x y) (c0 i) (c0 i) (cc i) (cc i)
  · refine le_of_tendsto_of_tendsto' ((((p w 2).pow 2).const_mul 3).sub (p w 4)) ((((p w' 2).pow 2).const_mul 3).sub (p w' 4)) fun i => ?_
    rw [t, t, t, t, cum_sum N.law, cum_sum N.law]
    exact q4_mono (W := fun x y z t => U4 ρ (res (fl J) (V i)) x y z t) (fun x y z t => P (fun _ _ => fl_nonneg _ _) (fun _ _ => fl_symm _ _) x y z t) (c0 i) (cc i)

/-! ### Smeared fields in a region -/

open Classical in
/-- The field in `D` smeared with `f`, on the scale `L`, divided by `√S`. -/
noncomputable def TD (S : ℝ) (L : ℕ) (D : Set Z4) (f : (Fin 4 → ℝ) → ℝ) (φ : Cfg) : ℝ := (∑' x : Z4, if x ∈ D then f (fun i => x i / L) * φ x else 0) / √S

/-- The box that contains the support. -/
lemma box_mem {f : (Fin 4 → ℝ) → ℝ} {R L : ℕ} (hR : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) (hL : 0 < L) {x : Z4} (hx : x ∉ zb (R * L)) : f (fun i => x i / L) = 0 := by
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra n
  refine hx (Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_)
  have := hR _ n i
  rw [abs_div, abs_of_pos l, div_le_iff₀ l] at this
  have : |x i| ≤ ((R * L : ℕ) : ℤ) := by exact_mod_cast this
  exact abs_le.1 this

open Classical in
lemma TD_lin {f : (Fin 4 → ℝ) → ℝ} {R L : ℕ} (hR : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) (hL : 0 < L) (D : Set Z4) (S : ℝ) :
    TD S L D f = lin {x ∈ zb (R * L) | x ∈ D} fun x => 1 / √S * f fun i => x i / L := by
  ext σ
  unfold TD lin
  rw [tsum_eq_sum (s := zb (R * L)) fun x hx => by rw [box_mem hR hL hx, zero_mul, ite_self], sum_filter, sum_div]
  exact sum_congr rfl fun x _ => by split_ifs <;> ring

open Classical in
/-- The sum over `D`, with the weights cut off. -/
lemma lin_cut (t : Finset Z4) (D : Set Z4) (w : Z4 → ℝ) : lin {x ∈ t | x ∈ D} w = lin t fun x => if x ∈ D then w x else 0 := by
  ext σ
  unfold lin
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ D <;> simp [h]

lemma TT_box {f : (Fin 4 → ℝ) → ℝ} {R L : ℕ} (hR : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) (hL : 0 < L) (S : ℝ) : TT S L f = lin (zb (R * L)) fun x => 1 / √S * f fun i => x i / L := by
  ext σ
  unfold TT lin
  rw [tsum_eq_sum (s := zb (R * L)) fun x hx => by rw [box_mem hR hL hx, zero_mul], sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- **Gaussian limits in arbitrary regions `D n`**, for laws that may change with `n`. -/
theorem dom_all {J : ℕ → ℝ≥0} {k : ℕ → Z4 → Z4 → ℝ} {D : ℕ → Set Z4} {M : ℕ → ℝ} {ν μ : ℕ → ProbabilityMeasure Cfg} {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (P : ∀ n, Pos4 (ρ n))
    (H : ∀ n, Below (J n) (k n) (· ∈ D n)) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (· ∈ D n) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {S : ℕ → ℝ} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (FI : FlatIn μ S L) {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    (∃ K, ∀ᶠ n in atTop, ∫ σ, TD (S n) (L n) (D n) f σ ^ 2 ∂(ν n : Measure Cfg) ≤ K) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * TD (S n) (L n) (D n) f σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, TD (S n) (L n) (D n) f σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ := supp_cube hs
  -- positive and negative parts
  set g : ℝ → ℝ → (Fin 4 → ℝ) → ℝ := fun p q y => p * max (f y) 0 + q * max (-f y) 0 with hg
  have gc : ∀ p q, Continuous (g p q) := fun p q => by simp only [hg]; fun_prop
  have g1 : ∀ {p q y}, g p q y ≠ 0 → f y ≠ 0 := fun {p q y} h k => h (by simp [hg, k])
  have gs : ∀ p q, HasCompactSupport (g p q) := fun p q => hs.mono fun y hy => g1 hy
  have g0 : ∀ {p q}, 0 ≤ p → 0 ≤ q → ∀ y, 0 ≤ g p q y := fun hp hq y => add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))
  have fg : f = g 1 (-1) := by
    ext y; simp only [hg]
    rcases le_total 0 (f y) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring
  obtain ⟨⟨K₁, h1⟩, -⟩ := FI _ (gc 1 0) (gs 1 0) (g0 zero_le_one le_rfl)
  obtain ⟨⟨K₂, h2⟩, -⟩ := FI _ (gc 0 1) (gs 0 1) (g0 le_rfl zero_le_one)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hL.eventually_gt_atTop 0).and (h1.and h2))
  have K := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set s : ℕ → Finset Z4 := fun n => {x ∈ zb (R * L (n + n₀)) | x ∈ D (n + n₀)} with hsn
  set w : ℕ → Z4 → ℝ := fun n x => 1 / √(S (n + n₀)) * g 1 0 fun i => x i / L (n + n₀) with hw
  set v : ℕ → Z4 → ℝ := fun n x => 1 / √(S (n + n₀)) * g 0 1 fun i => x i / L (n + n₀) with hv
  have we : ∀ n p q, (fun x : Z4 => 1 / √(S (n + n₀)) * g p q fun i => x i / L (n + n₀)) = fun x => p * w n x + q * v n x := fun n p q => by
    ext x; simp only [hw, hv, hg]; ring
  have T : ∀ n p q, TT (S (n + n₀)) (L (n + n₀)) (g p q) = lin (zb (R * L (n + n₀))) fun x => p * w n x + q * v n x := fun n p q => by
    rw [TT_box (fun y hy => hR y (g1 hy)) (K n).1, we]
  have Tf : ∀ n, TD (S (n + n₀)) (L (n + n₀)) (D (n + n₀)) f = lin (s n) fun x => w n x - v n x := fun n => by
    rw [TD_lin hR (K n).1]
    congr 1; ext x
    conv_lhs => rw [fg]
    have := congrFun (we n 1 (-1)) x
    rw [this]; ring
  have hsD : ∀ n, ∀ x ∈ s n, x ∈ D (n + n₀) := fun n x hx => (mem_filter.1 hx).2
  have w0 : ∀ n x, 0 ≤ w n x := fun n x => mul_nonneg (by positivity) (g0 zero_le_one le_rfl _)
  have v0 : ∀ n x, 0 ≤ v n x := fun n x => mul_nonneg (by positivity) (g0 le_rfl zero_le_one _)
  -- the flat model with the weights cut off
  have cut : ∀ n {p q : ℝ}, 0 ≤ p → 0 ≤ q →
      ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ≤ ∫ σ, TT (S (n + n₀)) (L (n + n₀)) (g p q) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ∧
      0 ≤ 3 * (∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg)) ^ 2 - ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 4 ∂(μ (n + n₀) : Measure Cfg) ∧
      3 * (∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg)) ^ 2 - ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 4 ∂(μ (n + n₀) : Measure Cfg)
        ≤ 3 * (∫ σ, TT (S (n + n₀)) (L (n + n₀)) (g p q) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg)) ^ 2 - ∫ σ, TT (S (n + n₀)) (L (n + n₀)) (g p q) σ ^ 4 ∂(μ (n + n₀) : Measure Cfg) := fun n p q hp hq => by
    have p0 : ∀ x, 0 ≤ p * w n x + q * v n x := fun x => add_nonneg (mul_nonneg hp (w0 n x)) (mul_nonneg hq (v0 n x))
    have c0 : ∀ x : Z4, 0 ≤ if x ∈ D (n + n₀) then p * w n x + q * v n x else 0 := fun x => by split_ifs <;> [exact p0 x; exact le_rfl]
    have c1 : ∀ x : Z4, (if x ∈ D (n + n₀) then p * w n x + q * v n x else 0) ≤ p * w n x + q * v n x := fun x => by split_ifs <;> [exact le_rfl; exact p0 x]
    have a := flat_mono (N _) (P _) (hM _) (hμ (n + n₀)) (zb (R * L (n + n₀))) c0 c1
    have b := (flat_mono (N _) (P _) (hM _) (hμ (n + n₀)) (zb (R * L (n + n₀))) (w := fun _ => 0) (fun _ => le_rfl) c0).2
    have z : ∀ σ, lin (zb (R * L (n + n₀))) (fun _ => 0) σ = 0 := fun σ => by simp [lin]
    simp only [z] at b
    rw [T, hsn]
    simp only [lin_cut]
    exact ⟨a.1, by simpa using b, a.2⟩
  have hw2 : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
    have := (cut n zero_le_one le_rfl).1.trans (K n).2.1
    simp only [one_mul, zero_mul, add_zero] at this
    exact this.trans (le_max_left _ _)
  have hv2 : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
    have := (cut n le_rfl zero_le_one).1.trans (K n).2.2
    simp only [one_mul, zero_mul, zero_add] at this
    exact this.trans (le_max_right _ _)
  constructor
  · refine ⟨2 * max K₁ K₂ + 2 * max K₁ K₂, ?_⟩
    rw [eventually_atTop]
    refine ⟨n₀, fun m hm => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Tf]
    have I : ∀ {F : Cfg → ℝ}, Loc (s n) F → Integrable F (ν (n + n₀) : Measure Cfg) := fun hF => lim_int (N _) (H _) (hM _) (hν _) hF
    have i1 := (I ((lin_loc (s n) (w n)).pow 2)).const_mul 2
    have i2 := (I ((lin_loc (s n) (v n)).pow 2)).const_mul 2
    have a1 := (cmp (N _) (H _) (hM _) (hν (n + n₀)) (hμ _) (hsD n) (w0 n)).1.trans (hw2 n)
    have a2 := (cmp (N _) (H _) (hM _) (hν (n + n₀)) (hμ _) (hsD n) (v0 n)).1.trans (hv2 n)
    refine (integral_mono (I ((lin_loc _ _).pow 2)) (i1.add i2) fun σ => ?_).trans ?_
    · have := lin_comb (s n) (w n) (v n) 1 (-1) σ
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
      simp only [Pi.add_apply, this]
      nlinarith [sq_nonneg (lin (s n) (w n) σ + lin (s n) (v n) σ)]
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 zero_le_two) (mul_le_mul_of_nonneg_left a2 zero_le_two)
  · intro u
    rw [← tendsto_add_atTop_iff_nat n₀]
    have := dom_core_seq (ρ := fun n => ρ (n + n₀)) (J := fun n => J (n + n₀)) (k := fun n => k (n + n₀)) (D := fun n => (· ∈ D (n + n₀))) (M := fun n => M (n + n₀)) (ν := fun n => ν (n + n₀)) (μ := fun n => μ (n + n₀)) (fun n => N _) (fun n => H _)
      (fun n => hM _) (fun n => hν _) (fun n => hμ _) hsD w0 v0 hw2 hv2 (fun p q hp hq => ?_) u
    · refine this.congr fun n => ?_
      rw [Tf]
    · exact squeeze_zero (fun n => (cut n hp hq).2.1) (fun n => (cut n hp hq).2.2) (((FI _ (gc p q) (gs p q) (g0 hp hq)).2).comp (tendsto_add_atTop_nat n₀))

end DSTriviality.Dom
