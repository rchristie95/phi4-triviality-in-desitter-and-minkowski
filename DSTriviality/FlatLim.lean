module

public import DSTriviality.FlatCov

/-!
# Convergence of the covariances along a subsequence

`cov_lim`: the covariances of the smeared fields converge along a subsequence for all test functions at once, and the limit satisfies `FlatTriviality.EuclidCov`.
The proof takes a countable set of test functions that is dense for uniform convergence with supports in a fixed ball, a diagonal subsequence, and the
bound of `cov_bound`, which does not depend on `n`.
-/

@[expose] public section

open Finset Filter Topology
open scoped CompactlySupported

namespace DSTriviality.Flat

open Current FlatTriviality OS

/-- Bilinear forms with a common bound. -/
structure Pre (B : ℝ → ℝ) (c : Test → Test → ℝ) : Prop where
  symm : ∀ f g, c f g = c g f
  add : ∀ f g h, c (f + g) h = c f h + c g h
  bound : ∀ (r : ℝ) (f g : Test), (∀ y, f y ≠ 0 → ‖y‖ ≤ r) → (∀ y, g y ≠ 0 → ‖y‖ ≤ r) → ∀ M N : ℝ, (∀ y, |f y| ≤ M) → (∀ y, |g y| ≤ N) → |c f g| ≤ B r * M * N

lemma Pre.sub {B : ℝ → ℝ} {c : Test → Test → ℝ} (h : Pre B c) (f g k : Test) : c (f - g) k = c f k - c g k := by
  have := h.add (f - g) g k
  rw [sub_add_cancel] at this; linarith

lemma sub_supp {f g : Test} {r : ℝ} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) (hg : ∀ y, g y ≠ 0 → ‖y‖ ≤ r) : ∀ y, (f - g) y ≠ 0 → ‖y‖ ≤ r := fun y h => by
  by_cases k : f y = 0
  · refine hg y fun e => h ?_; rw [CompactlySupportedContinuousMap.sub_apply, k, e, sub_zero]
  · exact hf y k

/-- The change of the form when both functions change by at most `δ`. -/
lemma Pre.diff {B : ℝ → ℝ} {c : Test → Test → ℝ} (h : Pre B c) {r : ℝ} {f g f' g' : Test} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) (hg : ∀ y, g y ≠ 0 → ‖y‖ ≤ r)
    (hf' : ∀ y, f' y ≠ 0 → ‖y‖ ≤ r) (hg' : ∀ y, g' y ≠ 0 → ‖y‖ ≤ r) {M N δ : ℝ} (hM : ∀ y, |f' y| ≤ M) (hN : ∀ y, |g y| ≤ N)
    (df : ∀ y, |f y - f' y| ≤ δ) (dg : ∀ y, |g y - g' y| ≤ δ) : |c f g - c f' g'| ≤ B r * (M + N) * δ := by
  have e : c f g - c f' g' = c (f - f') g + c (g - g') f' := by rw [h.sub, h.sub, h.symm g f', h.symm g' f']; ring
  have a := h.bound r (f - f') g (sub_supp hf hf') hg δ N df hN
  have b := h.bound r (g - g') f' (sub_supp hg hg') hf' δ M dg hM
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

/-- A countable set of test functions, dense for uniform convergence with supports in the ball of radius `m`. -/
lemma dense_ball (m : ℕ) : ∃ D : Set Test, D.Countable ∧ (∀ f ∈ D, ∀ y, f y ≠ 0 → ‖y‖ ≤ m) ∧
    ∀ f : Test, (∀ y, f y ≠ 0 → ‖y‖ ≤ m) → ∀ δ > 0, ∃ d ∈ D, ∀ y, |f y - d y| ≤ δ := by
  let X := Metric.closedBall (0 : Fin 4 → ℝ) m
  let A : Set Test := {f | ∀ y, f y ≠ 0 → ‖y‖ ≤ m}
  let q : Test → C(X, ℝ) := fun f => f.toContinuousMap.restrict X
  obtain ⟨t, tA, tc, td⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (q '' A)).exists_countable_dense_subset
  have tB : ∀ u : C(X, ℝ), u ∈ t → ∃ f : Test, (∀ y, f y ≠ 0 → ‖y‖ ≤ m) ∧ q f = u := fun u hu => tA hu
  choose! l lA lq using tB
  refine ⟨l '' t, tc.image l, ?_, fun f hf δ hδ => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact lA u hu
  · obtain ⟨u, hu, du⟩ := Metric.mem_closure_iff.1 (td ⟨f, hf, rfl⟩) δ hδ
    refine ⟨l u, ⟨u, hu, rfl⟩, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ m
    · have := (ContinuousMap.dist_apply_le_dist (f := q f) (g := u) ⟨y, by simpa [X] using hy⟩).trans du.le
      rw [← lq u hu, Real.dist_eq] at this
      exact this
    · rw [by_contra fun k => hy (hf y k), by_contra fun k => hy (lA u hu y k)]; simpa using hδ.le

/-- Compactness: forms with a common bound converge along a subsequence. -/
theorem sub_conv {B : ℝ → ℝ} (B0 : ∀ r, 0 ≤ B r) {c : ℕ → Test → Test → ℝ} (h : ∀ n, Pre B (c n)) :
    ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ ∀ f g, Tendsto (fun n => c (ns n) f g) atTop (𝓝 (C f g)) := by
  choose D Dc Ds Dd using dense_ball
  let U : Set Test := ⋃ m, D m
  have Uc : Countable U := (Set.countable_iUnion Dc).to_subtype
  have bd : ∀ f g : Test, ∃ b : ℝ, ∀ n, c n f g ∈ Set.Icc (-b) b := fun f g => by
    obtain ⟨r1, -, h1⟩ := supp_ball f
    obtain ⟨r2, -, h2⟩ := supp_ball g
    obtain ⟨M, -, hM⟩ := bdd_abs f
    obtain ⟨N, -, hN⟩ := bdd_abs g
    exact ⟨_, fun n => abs_le.1 ((h n).bound (max r1 r2) f g (fun y k => (h1 y k).trans (le_max_left _ _)) (fun y k => (h2 y k).trans (le_max_right _ _)) M N hM hN)⟩
  choose b hb using bd
  have K : IsCompact (Set.univ.pi fun p : U × U => Set.Icc (-b p.1 p.2) (b p.1 p.2)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, ns, mono, lim⟩ := K.tendsto_subseq (x := fun n (p : U × U) => c n p.1 p.2) fun n p _ => hb _ _ n
  have lim' : ∀ (d : Test) (hd : d ∈ U) (e : Test) (he : e ∈ U), Tendsto (fun n => c (ns n) d e) atTop (𝓝 (a (⟨d, hd⟩, ⟨e, he⟩))) := fun d hd e he =>
    (tendsto_pi_nhds.1 lim) (⟨d, hd⟩, ⟨e, he⟩)
  have all : ∀ f g : Test, ∃ x, Tendsto (fun n => c (ns n) f g) atTop (𝓝 x) := fun f g => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨r1, -, h1⟩ := supp_ball f
    obtain ⟨r2, -, h2⟩ := supp_ball g
    obtain ⟨M, M0, hM⟩ := bdd_abs f
    obtain ⟨N, N0, hN⟩ := bdd_abs g
    obtain ⟨m, hm⟩ := exists_nat_ge (max r1 r2)
    have h1' : ∀ y, f y ≠ 0 → ‖y‖ ≤ m := fun y k => (h1 y k).trans ((le_max_left _ _).trans hm)
    have h2' : ∀ y, g y ≠ 0 → ‖y‖ ≤ m := fun y k => (h2 y k).trans ((le_max_right _ _).trans hm)
    set A := B m * (M + 1 + N) with hA
    have A0 : 0 ≤ A := mul_nonneg (B0 _) (by linarith)
    obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ 1 ∧ A * δ ≤ ε / 4 := by
      refine ⟨min 1 (ε / 4 / (A + 1)), by positivity, min_le_left _ _, ?_⟩
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) A0).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    obtain ⟨d, hd, dd⟩ := Dd m f h1' δ δ0
    obtain ⟨e, he, de⟩ := Dd m g h2' δ δ0
    have near : ∀ n, |c n f g - c n d e| ≤ ε / 4 := fun n => by
      refine ((h n).diff h1' h2' (Ds m d hd) (Ds m e he) (M := M + 1) (fun y => ?_) hN dd de).trans δ2
      have := abs_sub_abs_le_abs_sub (d y) (f y)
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

/-- The bound for the covariances. -/
noncomputable def Bd (r : ℝ) : ℝ := 2916 * (max 1 ⌈r⌉₊ : ℕ) ^ 6 * cSl

lemma Bd_nonneg (r : ℝ) : 0 ≤ Bd r := by have := cSl_pos; unfold Bd; positivity

lemma cov_pre {S : Z4 → ℝ} (T : Two S) {L : ℕ} (hL : 2 ≤ L) : Pre Bd (cov S L) where
  symm f g := cov_symm T f g (by omega)
  add f g k := cov_add f g k (by omega)
  bound r f g hf hg M N hM hN := by
    have hr : r ≤ (max 1 ⌈r⌉₊ : ℕ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right _ _)
    exact cov_bound T hL (le_max_left _ _) (fun y k => (hf y k).trans hr) (fun y k => (hg y k).trans hr) hM hN

/-- Lattice points close to `a`. -/
lemma near_pt (a : Fin 4 → ℝ) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) : Tendsto (fun n => pt (L n) fun i => ⌊a i * L n⌋) atTop (𝓝 a) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have z : Tendsto (fun n => (1 : ℝ) / L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ z
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have L0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have e : pt (L n) (fun i => ⌊a i * L n⌋) i - a i = (⌊a i * L n⌋ - a i * L n) / L n := by unfold pt; field_simp
  rw [e, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) L0.le <;> linarith [Int.floor_le (a i * L n), Int.lt_floor_add_one (a i * L n)]

/-- **The covariances converge along a subsequence**, and the limit is reflection positive and invariant under all translations. -/
theorem cov_lim {S : ℕ → Z4 → ℝ} (T : ∀ n, Two (S n)) {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) (Li : Tendsto L atTop atTop) :
    ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧ (∀ f g, Tendsto (fun n => cov (S (ns n)) (L (ns n)) f g) atTop (𝓝 (C f g))) ∧
      ∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f := by
  have P : ∀ n, Pre Bd (cov (S n) (L n)) := fun n => cov_pre (T n) (hL n)
  have L1 : ∀ n, 1 ≤ L n := fun n => by have := hL n; omega
  obtain ⟨ns, C, mono, lim⟩ := sub_conv Bd_nonneg P
  refine ⟨ns, C, mono, ⟨fun f g => ?_, fun f g k => ?_, fun r f g => ?_, fun f => ?_, fun r => ⟨Bd r, fun f g hf hg M N hM hN => ?_⟩, fun a f g => ?_, fun σ s f g => ?_, fun f hf => ?_⟩, lim, fun f h0 h1 => ?_⟩
  · exact tendsto_nhds_unique (lim f g) ((lim g f).congr fun n => (P _).symm g f)
  · exact tendsto_nhds_unique (lim _ k) (((lim f k).add (lim g k)).congr fun n => ((P _).add f g k).symm)
  · exact tendsto_nhds_unique (lim _ g) (((lim f g).const_mul r).congr fun n => (cov_smul r f g).symm)
  · exact ge_of_tendsto' (lim f f) fun n => cov_nonneg (T _) f (L1 _)
  · exact le_of_tendsto' (lim f g).abs fun n => (P _).bound r f g hf hg M N hM hN
  · -- real translations
    refine tendsto_nhds_unique (lim _ _) ?_
    set an : ℕ → Fin 4 → ℝ := fun n => pt (L (ns n)) fun i => ⌊a i * L (ns n)⌋ with han
    have ha : Tendsto an atTop (𝓝 a) := near_pt a (Li.comp mono.tendsto_atTop)
    obtain ⟨r1, r10, h1⟩ := supp_ball f
    obtain ⟨r2, r20, h2⟩ := supp_ball g
    obtain ⟨M, M0, hM⟩ := bdd_abs f
    obtain ⟨N, N0, hN⟩ := bdd_abs g
    set r := max r1 r2 + ‖a‖ + 1 with hr
    have sp : ∀ (k : Test) (s : ℝ), (∀ y, k y ≠ 0 → ‖y‖ ≤ s) → s ≤ max r1 r2 → ∀ b, ‖b - a‖ ≤ 1 → ∀ y, shift b k y ≠ 0 → ‖y‖ ≤ r := fun k s hk hs b hb y hy => by
      have q := hk _ hy
      have q1 : ‖y‖ ≤ ‖y - b‖ + ‖b‖ := norm_le_norm_sub_add y b
      have q2 : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := norm_le_norm_sub_add b a
      have q3 : ‖y - b‖ ≤ s := q
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have uf := Metric.uniformContinuous_iff.1 (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)
    have ug := Metric.uniformContinuous_iff.1 (g.hasCompactSupport.uniformContinuous_of_continuous g.continuous)
    set A := Bd r * (M + N) with hA
    have A0 : 0 ≤ A := mul_nonneg (Bd_nonneg _) (by linarith)
    obtain ⟨δ, δ0, δ2⟩ : ∃ δ > 0, A * δ ≤ ε / 4 := by
      refine ⟨ε / 4 / (A + 1), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    obtain ⟨η1, η10, u1⟩ := uf δ δ0
    obtain ⟨η2, η20, u2⟩ := ug δ δ0
    obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.1 ha (min 1 (min η1 η2)) (by positivity)
    obtain ⟨n2, hn2⟩ := Metric.tendsto_atTop.1 (lim f g) (ε / 4) (by linarith)
    refine ⟨max n1 n2, fun n hn => ?_⟩
    have d1 := hn1 n ((le_max_left _ _).trans hn)
    have d2 := hn2 n ((le_max_right _ _).trans hn)
    have cl : ‖an n - a‖ ≤ 1 := by rw [← dist_eq_norm]; exact d1.le.trans (min_le_left _ _)
    have dy : ∀ y : Fin 4 → ℝ, dist (y - a) (y - an n) = dist (an n) a := fun y => by rw [dist_sub_left, dist_comm]
    have key := (P (ns n)).diff (sp f r1 h1 (le_max_left _ _) a (by simp)) (sp g r2 h2 (le_max_right _ _) a (by simp))
      (sp f r1 h1 (le_max_left _ _) (an n) cl) (sp g r2 h2 (le_max_right _ _) (an n) cl) (M := M) (N := N) (δ := δ) (fun y => hM _) (fun y => hN _)
      (fun y => (u1 (a := y - a) (b := y - an n) (by rw [dy]; exact d1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
      (fun y => (u2 (a := y - a) (b := y - an n) (by rw [dy]; exact d1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le)
    rw [han, cov_transl (T _)] at key
    rw [Real.dist_eq] at d2 ⊢
    have x := abs_le.1 (key.trans δ2)
    have y := abs_lt.1 d2
    rw [abs_lt]
    constructor <;> linarith [x.1, x.2, y.1, y.2]
  · exact tendsto_nhds_unique (lim _ _) ((lim f g).congr fun n => (cov_cube (T _) σ s f g).symm)
  · exact ge_of_tendsto' (lim _ f) fun n => cov_rp (T _) (L1 _) hf
  · exact ge_of_tendsto' (lim f f) fun n => cov_low (T _) (L1 _) h0 h1

end DSTriviality.Flat
