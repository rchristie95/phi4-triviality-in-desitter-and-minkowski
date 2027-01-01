import RealTime.AdsTTest

/-!
# Limits of covariances on the half-space

`half_lim`: bilinear forms `A n` that are positive in every sense of `HalfCov`, invariant under translations by multiples of `1 / L n`, and bounded for every fixed test function, converge along
a subsequence, and the limit satisfies `HalfCov`; in particular it is invariant under all real translations.
-/

open Filter Topology
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-- The properties of the covariance of a lattice field on the half-space with lattice spacing `1 / L`. -/
structure LatCov (L : ℕ) (A : HTest → HTest → ℝ) : Prop where
  symm : ∀ f g, A f g = A g f
  add : ∀ f g h, A (f + g) h = A f h + A g h
  smul : ∀ (c : ℝ) f g, A (c • f) g = c * A f g
  nonneg : ∀ f, 0 ≤ A f f
  transl : ∀ (k : Fin 3 → ℤ) f g, A (slide (fun i => k i / L) f) (slide (fun i => k i / L) g) = A f g
  cube : ∀ σ s hσ hs f g, A (csym σ s hσ hs f) (csym σ s hσ hs g) = A f g
  refl_pos : ∀ f, PosT f → 0 ≤ A (trefl f) f
  pos : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → 0 ≤ A f g

/-! ### A cutoff -/

/-- A test function with values in `[0, 1]` that is `1` for `‖y‖ ≤ r`, `y₃ ≥ 1/r`. -/
lemma exists_chi {r : ℝ} (r0 : 0 < r) : ∃ χ : HTest, (∀ y, 0 ≤ χ.1 y ∧ χ.1 y ≤ 1) ∧ ∀ y, ‖y‖ ≤ r → 1 / r ≤ y 3 → χ.1 y = 1 := by
  set F : (Fin 4 → ℝ) → ℝ := fun y => max 0 (min 1 (min (r + 1 - ‖y‖) (2 * r * y 3 - 1))) with hF
  have Fc : Continuous F := by fun_prop
  have sp : ∀ y, F y ≠ 0 → ‖y‖ ≤ r + 1 ∧ 1 / (2 * r) ≤ y 3 := fun y hy => by
    by_contra k
    refine hy (max_eq_left ((min_le_right _ _).trans ?_))
    rcases not_and_or.1 k with k | k
    · exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ?_
      rw [not_le, lt_div_iff₀ (by positivity)] at k; linarith
  have cl : IsClosed {y : Fin 4 → ℝ | 1 / (2 * r) ≤ y 3} := isClosed_le continuous_const (continuous_apply _)
  have ts : tsupport F ⊆ {y | 1 / (2 * r) ≤ y 3} := closure_minimal (fun y hy => (sp y hy).2) cl
  have cs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 4 → ℝ) (r + 1)) fun y hy => by simpa using (sp y hy).1
  have bd : ∀ y, 0 ≤ F y ∧ F y ≤ 1 := fun y => ⟨le_max_left (0 : ℝ) _, max_le (zero_le_one' ℝ) (min_le_left (1 : ℝ) _)⟩
  refine ⟨⟨⟨⟨F, Fc⟩, cs⟩, fun y hy => lt_of_lt_of_le (show 0 < 1 / (2 * r) by positivity) (ts hy)⟩, bd, fun y h1 h2 => ?_⟩
  have : 1 ≤ 2 * r * y 3 - 1 := by rw [div_le_iff₀ r0] at h2; linarith
  change max 0 (min 1 (min (r + 1 - ‖y‖) (2 * r * y 3 - 1))) = 1
  rw [min_eq_left (le_min (by linarith) this), max_eq_right zero_le_one]

section form
variable {A : HTest → HTest → ℝ} (symm : ∀ f g, A f g = A g f) (add : ∀ f g h, A (f + g) h = A f h + A g h) (smul : ∀ (c : ℝ) f g, A (c • f) g = c * A f g)
  (pos : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → 0 ≤ A f g)
include symm add smul pos

/-- A positive bilinear form is bounded by its value on a cutoff. -/
lemma pos_bound {r : ℝ} {χ : HTest} (h0 : ∀ y, 0 ≤ χ.1 y) (h1 : ∀ y, ‖y‖ ≤ r → 1 / r ≤ y 3 → χ.1 y = 1) {f g : HTest} (hf : Sup r f) (hg : Sup r g) {M N : ℝ}
    (hM : ∀ y, |f.1 y| ≤ M) (hN : ∀ y, |g.1 y| ≤ N) : |A f g| ≤ A χ χ * M * N := by
  have key : ∀ {f : HTest} {M : ℝ}, Sup r f → (∀ y, |f.1 y| ≤ M) → ∀ s : ℝ, |s| = 1 → ∀ y, 0 ≤ (M • χ + s • f).1 y := fun {f M} hf hM s hs y => by
    rw [add_val, smul_val, smul_val]
    by_cases k : f.1 y = 0
    · rw [k, mul_zero, add_zero]; exact mul_nonneg ((abs_nonneg _).trans (hM y)) (h0 y)
    · rw [h1 y (hf y k).1 (hf y k).2, mul_one]
      have : |s * f.1 y| ≤ M := by rw [abs_mul, hs, one_mul]; exact hM y
      linarith [(abs_le.1 this).1]
  have ex : ∀ a b : ℝ, A (M • χ + a • f) (N • χ + b • g) = M * N * A χ χ + M * b * A χ g + a * N * A f χ + a * b * A f g := fun a b => by
    have r : ∀ k, A k (N • χ + b • g) = N * A k χ + b * A k g := fun k => by rw [symm, add, smul, smul, symm χ, symm g]
    rw [add, smul, smul, r, r]; ring
  have p1 := pos _ _ (key hf hM 1 (by simp)) (key hg hN 1 (by simp))
  have p2 := pos _ _ (key hf hM (-1) (by simp)) (key hg hN (-1) (by simp))
  have p3 := pos _ _ (key hf hM 1 (by simp)) (key hg hN (-1) (by simp))
  have p4 := pos _ _ (key hf hM (-1) (by simp)) (key hg hN 1 (by simp))
  rw [ex] at p1 p2 p3 p4
  rw [abs_le]; constructor <;> linarith

end form

/-! ### Forms with a common bound -/

/-- Bilinear forms with a common bound. -/
structure Pre (B : ℝ → ℝ) (c : HTest → HTest → ℝ) : Prop where
  symm : ∀ f g, c f g = c g f
  add : ∀ f g h, c (f + g) h = c f h + c g h
  bound : ∀ (r : ℝ), 0 < r → ∀ f g : HTest, Sup r f → Sup r g → ∀ M N : ℝ, (∀ y, |f.1 y| ≤ M) → (∀ y, |g.1 y| ≤ N) → |c f g| ≤ B r * M * N

lemma Pre.sub {B : ℝ → ℝ} {c : HTest → HTest → ℝ} (h : Pre B c) (f g k : HTest) : c (f - g) k = c f k - c g k := by
  have := h.add (f - g) g k
  rw [show f - g + g = f from ext_val fun y => by simp] at this; linarith

/-- The change of the form when both functions change by at most `δ`. -/
lemma Pre.diff {B : ℝ → ℝ} {c : HTest → HTest → ℝ} (h : Pre B c) {r : ℝ} (r0 : 0 < r) {f g f' g' : HTest} (hf : Sup r f) (hg : Sup r g)
    (hf' : Sup r f') (hg' : Sup r g') {M N δ : ℝ} (hM : ∀ y, |f'.1 y| ≤ M) (hN : ∀ y, |g.1 y| ≤ N)
    (df : ∀ y, |f.1 y - f'.1 y| ≤ δ) (dg : ∀ y, |g.1 y - g'.1 y| ≤ δ) : |c f g - c f' g'| ≤ B r * (M + N) * δ := by
  have e : c f g - c f' g' = c (f - f') g + c (g - g') f' := by rw [h.sub, h.sub, h.symm g f', h.symm g' f']; ring
  have a := h.bound r r0 (f - f') g (sup_sub hf hf') hg δ N df hN
  have b := h.bound r r0 (g - g') f' (sup_sub hg hg') hf' δ M dg hM
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

/-- A countable set of test functions, dense for uniform convergence with supports in `‖y‖ ≤ m`, `y₃ ≥ 1/m`. -/
lemma dense_sup (m : ℕ) : ∃ D : Set HTest, D.Countable ∧ (∀ f ∈ D, Sup m f) ∧ ∀ f : HTest, Sup m f → ∀ δ > 0, ∃ d ∈ D, ∀ y, |f.1 y - d.1 y| ≤ δ := by
  let X := Metric.closedBall (0 : Fin 4 → ℝ) m
  let A : Set HTest := {f | Sup m f}
  let q : HTest → C(X, ℝ) := fun f => f.1.toContinuousMap.restrict X
  obtain ⟨t, tA, tc, td⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (q '' A)).exists_countable_dense_subset
  have tB : ∀ u : C(X, ℝ), u ∈ t → ∃ f : HTest, Sup m f ∧ q f = u := fun u hu => tA hu
  choose! l lA lq using tB
  refine ⟨l '' t, tc.image l, ?_, fun f hf δ hδ => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact lA u hu
  · obtain ⟨u, hu, du⟩ := Metric.mem_closure_iff.1 (td ⟨f, hf, rfl⟩) δ hδ
    refine ⟨l u, ⟨u, hu, rfl⟩, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ m
    · have := (ContinuousMap.dist_apply_le_dist (f := q f) (g := u) ⟨y, by simpa [X] using hy⟩).trans du.le
      rw [← lq u hu, Real.dist_eq] at this
      exact this
    · rw [by_contra fun k => hy (hf y k).1, by_contra fun k => hy (lA u hu y k).1]; simpa using hδ.le

lemma small {A ε : ℝ} (A0 : 0 ≤ A) (e0 : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ A * δ ≤ ε := by
  refine ⟨min 1 (ε / (A + 1)), by positivity, min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) A0).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

/-- Compactness: forms with a common bound converge along a subsequence. -/
theorem sub_conv {B : ℝ → ℝ} (B0 : ∀ r, 0 < r → 0 ≤ B r) {c : ℕ → HTest → HTest → ℝ} (h : ∀ n, Pre B (c n)) :
    ∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ ∀ f g, Tendsto (fun n => c (ns n) f g) atTop (𝓝 (C f g)) := by
  choose D Dc Ds Dd using dense_sup
  let U : Set HTest := ⋃ m, D m
  have Uc : Countable U := (Set.countable_iUnion Dc).to_subtype
  have two : ∀ f g : HTest, ∃ m : ℕ, 0 < (m : ℝ) ∧ Sup m f ∧ Sup m g := fun f g => by
    obtain ⟨r1, r10, h1⟩ := exists_sup f
    obtain ⟨r2, r20, h2⟩ := exists_sup g
    obtain ⟨m, hm⟩ := exists_nat_ge (max r1 r2)
    exact ⟨m, r10.trans_le ((le_max_left _ _).trans hm), h1.mono r10 ((le_max_left _ _).trans hm), h2.mono r20 ((le_max_right _ _).trans hm)⟩
  have bd : ∀ f g : HTest, ∃ b : ℝ, ∀ n, c n f g ∈ Set.Icc (-b) b := fun f g => by
    obtain ⟨m, m0, h1, h2⟩ := two f g
    obtain ⟨M, -, hM⟩ := bdd_abs f.1
    obtain ⟨N, -, hN⟩ := bdd_abs g.1
    exact ⟨_, fun n => abs_le.1 ((h n).bound m m0 f g h1 h2 M N hM hN)⟩
  choose b hb using bd
  have K : IsCompact (Set.univ.pi fun p : U × U => Set.Icc (-b p.1 p.2) (b p.1 p.2)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, ns, mono, lim⟩ := K.tendsto_subseq (x := fun n (p : U × U) => c n p.1 p.2) fun n p _ => hb _ _ n
  have lim' : ∀ (d : HTest) (hd : d ∈ U) (e : HTest) (he : e ∈ U), Tendsto (fun n => c (ns n) d e) atTop (𝓝 (a (⟨d, hd⟩, ⟨e, he⟩))) := fun d hd e he =>
    (tendsto_pi_nhds.1 lim) (⟨d, hd⟩, ⟨e, he⟩)
  have all : ∀ f g : HTest, ∃ x, Tendsto (fun n => c (ns n) f g) atTop (𝓝 x) := fun f g => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨m, m0, h1', h2'⟩ := two f g
    obtain ⟨M, M0, hM⟩ := bdd_abs f.1
    obtain ⟨N, N0, hN⟩ := bdd_abs g.1
    obtain ⟨δ, δ0, δ1, δ2⟩ := small (A := B m * (M + 1 + N)) (ε := ε / 4) (mul_nonneg (B0 _ m0) (by linarith)) (by linarith)
    obtain ⟨d, hd, dd⟩ := Dd m f h1' δ δ0
    obtain ⟨e, he, de⟩ := Dd m g h2' δ δ0
    have near : ∀ n, |c n f g - c n d e| ≤ ε / 4 := fun n => by
      refine ((h n).diff m0 h1' h2' (Ds m d hd) (Ds m e he) (M := M + 1) (fun y => ?_) hN dd de).trans δ2
      have := abs_sub_abs_le_abs_sub (d.1 y) (f.1 y)
      rw [abs_sub_comm] at this
      linarith [dd y, hM y]
    obtain ⟨n0, hn⟩ := Metric.cauchySeq_iff'.1 (lim' d (Set.mem_iUnion.2 ⟨m, hd⟩) e (Set.mem_iUnion.2 ⟨m, he⟩)).cauchySeq (ε / 4) (by linarith)
    refine ⟨n0, fun n k => ?_⟩
    have x := hn n k
    rw [Real.dist_eq, abs_lt] at x ⊢
    have y := abs_le.1 (near (ns n))
    have z := abs_le.1 (near (ns n0))
    constructor <;> linarith [x.1, x.2, y.1, y.2, z.1, z.2]
  choose C hC using all
  exact ⟨ns, C, mono, hC⟩

/-- Lattice points close to `a`. -/
lemma near_pt (a : Fin 3 → ℝ) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) : Tendsto (fun n => (fun i => ((⌊a i * L n⌋ : ℤ) : ℝ) / L n : Fin 3 → ℝ)) atTop (𝓝 a) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have z : Tendsto (fun n => (1 : ℝ) / L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ z
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have L0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have e : ((⌊a i * L n⌋ : ℤ) : ℝ) / L n - a i = (⌊a i * L n⌋ - a i * L n) / L n := by field_simp
  rw [e, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) L0.le <;> linarith [Int.floor_le (a i * L n), Int.lt_floor_add_one (a i * L n)]

/-- Convergence of the forms and of the functions together. -/
lemma Pre.joint {B : ℝ → ℝ} (B0 : ∀ r, 0 < r → 0 ≤ B r) {c : ℕ → HTest → HTest → ℝ} (h : ∀ n, Pre B (c n)) {f g : HTest} {x r : ℝ} (r0 : 0 < r) (lim : Tendsto (fun n => c n f g) atTop (𝓝 x))
    {F G : ℕ → HTest} (F1 : ∀ᶠ n in atTop, Sup r (F n)) (G1 : ∀ᶠ n in atTop, Sup r (G n)) (F2 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ y, |(F n).1 y - f.1 y| ≤ δ)
    (G2 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ y, |(G n).1 y - g.1 y| ≤ δ) : Tendsto (fun n => c n (F n) (G n)) atTop (𝓝 x) := by
  obtain ⟨r1, r10, h1⟩ := exists_sup f
  obtain ⟨r2, r20, h2⟩ := exists_sup g
  obtain ⟨M, M0, hM⟩ := bdd_abs f.1
  obtain ⟨N, N0, hN⟩ := bdd_abs g.1
  set R := max r (max r1 r2)
  have R0 : 0 < R := r0.trans_le (le_max_left _ _)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, δ0, δ1, δ2⟩ := small (A := B R * (M + (N + 1))) (ε := ε / 2) (mul_nonneg (B0 _ R0) (by linarith)) (by linarith)
  filter_upwards [F1, G1, F2 δ δ0, G2 δ δ0, Metric.tendsto_nhds.1 lim (ε / 2) (by linarith)] with n f1 g1 f2 g2 l
  have k := (h n).diff R0 (f1.mono r0 (le_max_left _ _)) (g1.mono r0 (le_max_left _ _)) (h1.mono r10 ((le_max_left _ _).trans (le_max_right _ _))) (h2.mono r20 ((le_max_right _ _).trans (le_max_right _ _)))
    (M := M) (N := N + 1) hM (fun y => by
      have := abs_sub_abs_le_abs_sub ((G n).1 y) (g.1 y)
      linarith [g2 y, hN y]) f2 g2
  rw [Real.dist_eq] at l ⊢
  calc _ ≤ |c n (F n) (G n) - c n f g| + |c n f g - x| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Compactness of the covariances on the half-space.** -/
theorem half_lim {L : ℕ → ℕ} (Li : Tendsto L atTop atTop) {A : ℕ → HTest → HTest → ℝ} (h : ∀ n, LatCov (L n) (A n)) (bd : ∀ f, ∃ b, ∀ᶠ n in atTop, A n f f ≤ b) :
    ∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ HalfCov C ∧ ∀ f g, Tendsto (fun n => A (ns n) f g) atTop (𝓝 (C f g)) := by
  have bd' : ∀ f, ∃ b, ∀ n, A n f f ≤ b := fun f => by
    obtain ⟨b, hb⟩ := bd f
    obtain ⟨m, hm⟩ := eventually_atTop.1 hb
    refine ⟨max b (∑ n ∈ Finset.range m, A n f f), fun n => ?_⟩
    by_cases k : m ≤ n
    · exact (hm n k).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun n => A n f f) (fun n _ => (h n).nonneg f) (Finset.mem_range.2 (not_le.1 k))).trans (le_max_right _ _)
  choose b hb using bd'
  choose! χ χ0 χ1 using fun r (r0 : 0 < r) => exists_chi r0
  set B : ℝ → ℝ := fun r => b (χ r)
  have B0 : ∀ r, 0 < r → 0 ≤ B r := fun r _ => ((h 0).nonneg _).trans (hb (χ r) 0)
  have P : ∀ n, Pre B (A n) := fun n => ⟨(h n).symm, (h n).add, fun r r0 f g hf hg M N hM hN => by
    refine (pos_bound (h n).symm (h n).add (h n).smul (h n).pos (fun y => (χ0 r r0 y).1) (χ1 r r0) hf hg hM hN).trans ?_
    have M0 := (abs_nonneg _).trans (hM 0)
    have N0 := (abs_nonneg _).trans (hN 0)
    have := hb (χ r) n
    gcongr⟩
  obtain ⟨ns, C, mono, lim⟩ := sub_conv B0 P
  refine ⟨ns, C, mono, ⟨fun f g => ?_, fun f g k => ?_, fun r f g => ?_, fun f => ?_, fun r => ?_, fun a f g => ?_, fun σ s hσ hs f g => ?_, fun f hf => ?_, fun f g hf hg => ?_⟩, lim⟩
  · exact tendsto_nhds_unique (lim f g) ((lim g f).congr fun n => (P _).symm g f)
  · exact tendsto_nhds_unique (lim _ k) (((lim f k).add (lim g k)).congr fun n => ((P _).add f g k).symm)
  · exact tendsto_nhds_unique (lim _ g) (((lim f g).const_mul r).congr fun n => ((h _).smul r f g).symm)
  · exact ge_of_tendsto' (lim f f) fun n => (h _).nonneg f
  · by_cases r0 : 0 < r
    · exact ⟨B r, fun f g hf hg M N hM hN => le_of_tendsto' (lim f g).abs fun n => (P _).bound r r0 f g hf hg M N hM hN⟩
    · refine ⟨0, fun f g hf _ M N _ _ => ?_⟩
      have z : f = (0 : ℝ) • f := ext_val fun y => by
        by_contra k
        have f0 : f.1 y ≠ 0 := fun e => k (by rw [smul_val, e, mul_zero])
        have y3 : 0 < y 3 := f.2 (subset_tsupport _ f0)
        have := (hf y f0).1
        have y0 : y = 0 := norm_le_zero_iff.1 (this.trans (not_lt.1 r0))
        rw [y0] at y3; exact lt_irrefl _ y3
      have : C f g = 0 := by
        rw [z]
        exact tendsto_nhds_unique (lim _ g) (tendsto_const_nhds.congr fun n => by rw [(h _).smul, zero_mul])
      rw [this]; simp
  · set an : ℕ → Fin 3 → ℝ := fun n i => ((⌊a i * L (ns n)⌋ : ℤ) : ℝ) / L (ns n)
    have ha : Tendsto (fun n => an n - a) atTop (𝓝 0) := by
      have := (near_pt a (Li.comp mono.tendsto_atTop)).sub_const a
      rwa [sub_self] at this
    obtain ⟨r1, r10, s1, u1⟩ := slide_near (slide a f)
    obtain ⟨r2, r20, s2, u2⟩ := slide_near (slide a g)
    have e : ∀ n (k : HTest), slide (an n - a) (slide a k) = slide (an n) k := fun n k => by rw [slide_slide, sub_add_cancel]
    have J := Pre.joint B0 (fun n => P (ns n)) (r := max r1 r2) (lt_max_of_lt_left r10) (lim (slide a f) (slide a g)) (F := fun n => slide (an n - a) (slide a f)) (G := fun n => slide (an n - a) (slide a g))
      ((ha.eventually s1).mono fun n k => k.mono r10 (le_max_left _ _)) ((ha.eventually s2).mono fun n k => k.mono r20 (le_max_right _ _)) (fun δ d0 => ha.eventually (u1 δ d0)) fun δ d0 => ha.eventually (u2 δ d0)
    refine tendsto_nhds_unique J ((lim f g).congr fun n => ?_)
    rw [e, e]; exact ((h (ns n)).transl (fun i => ⌊a i * L (ns n)⌋) f g).symm
  · exact tendsto_nhds_unique (lim _ _) ((lim f g).congr fun n => ((h _).cube σ s hσ hs f g).symm)
  · exact ge_of_tendsto' (lim _ f) fun n => (h _).refl_pos f hf
  · exact ge_of_tendsto' (lim f g) fun n => (h _).pos f g hf hg

end RealTime.AdsT
