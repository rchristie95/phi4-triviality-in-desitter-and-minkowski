import DSTriviality.OSSemigroup
import RealTime.LatStatement

/-!
# Powers of a positive contraction, and convergence of vectors in varying Hilbert spaces

`Evo T E`: `E z`, `Re z ≥ 0`, is a semigroup of contractions with `E n = T ^ n`, for a positive contraction `T`: `E z = exp(-zH)` with `H = -log T`.
`Evo.eq_pw`: for `Re z > 0` it is the power `T ^ z`; so it is determined by `T`.

`Conv`: convergence of vectors `x n` in Hilbert spaces `H n` to a vector `x` in `H`, relative to vectors `V n f`, `V f` that span dense subspaces and whose inner products converge.
`conv_evo`: if `T n ^ k n → S` strongly and `k n a n → 1` then `E n (i s / a n) → S ^ (i s)` strongly for every real `s`: convergence in Euclidean time at one time implies convergence in real time.
-/

open Filter Topology Complex
open scoped ComplexOrder

namespace RealTime.Lat

open DSTriviality.OS

section one
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {T : H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}

omit [CompleteSpace H] in
lemma Evo.one (h : Evo T E) : E 1 = T := by simpa using h.pow 1

lemma Evo.sa (h : Evo T E) {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (E t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have := h.adj t (by simpa using ht) x y
  rwa [show star (t : ℂ) = t from Complex.conj_ofReal t] at this

lemma Evo.nonneg (h : Evo T E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E t := by
  have e : E t = E (t / 2 : ℝ) * E (t / 2 : ℝ) := by
    rw [← h.add _ _ (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith), ← ofReal_add, add_halves]
  rw [e]; exact (h.sa (by linarith)).mul_self_nonneg

lemma Evo.pos (h : Evo T E) : 0 ≤ T := by
  have := h.nonneg zero_le_one; rwa [ofReal_one, h.one] at this

omit [CompleteSpace H] in
lemma Evo.nrm (h : Evo T E) : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by
  have := h.contr 1 (by simp) x
  rwa [h.one, ← one_mul ‖x‖] at this

lemma Evo.dyad (h : Evo T E) (n : ℕ) : E (1 / 2 ^ n : ℝ) = pw T ((1 / 2 ^ n : ℝ) : ℂ) := by
  have A0 := h.pos
  induction n with
  | zero => simp [pw_one A0, h.one]
  | succ n ih =>
    have p : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have h2 : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; norm_num
    have q : ∀ u : ℝ, IsSelfAdjoint (pw T u) := fun u => by
      unfold IsSelfAdjoint; rw [pw_star A0]; congr 1
    have pn : 0 ≤ pw T ((1 / 2 ^ (n + 1) : ℝ) : ℂ) := by
      have e : ((1 / 2 ^ (n + 1) : ℝ) : ℂ) = ((1 / 2 ^ (n + 1) / 2 : ℝ) : ℂ) + ((1 / 2 ^ (n + 1) / 2 : ℝ) : ℂ) := by rw [← ofReal_add, add_halves]
      rw [e, pw_add A0 (by rw [ofReal_re]; positivity) (by rw [ofReal_re]; positivity)]
      exact (q _).mul_self_nonneg
    refine (CFC.mul_self_eq_mul_self_iff _ _ (h.nonneg p.le) pn).1 ?_
    rw [← h.add _ _ (by rw [ofReal_re]; exact p.le) (by rw [ofReal_re]; exact p.le), ← ofReal_add, ← h2, ih, h2, ofReal_add, pw_add A0 (by rw [ofReal_re]; exact p) (by rw [ofReal_re]; exact p)]

/-- **Uniqueness**: for `Re z > 0` the operator `E z` is the power `T ^ z`. -/
theorem Evo.eq_pw (h : Evo T E) {z : ℂ} (hz : 0 < z.re) : E z = pw T z := by
  have A0 := h.pos
  have A1 := h.nrm
  have o : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have c : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have a1 : AnalyticOnNhd ℂ E {z | 0 < z.re} := h.holo.analyticOnNhd o
  have a2 : AnalyticOnNhd ℂ (pw T) {z | 0 < z.re} := DifferentiableOn.analyticOnNhd (fun w hw => (pw_diff A0 A1 hw).differentiableWithinAt) o
  refine a1.eqOn_of_preconnected_of_frequently_eq a2 c (z₀ := 1) (by simp) ?_ hz
  have t : Tendsto (fun n : ℕ => ((1 + 1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => (1 + 1 / 2 ^ n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_add 1
      have := (continuous_ofReal.tendsto (1 : ℝ)).comp this
      rwa [ofReal_one] at this
    · have : (0 : ℝ) < 1 / 2 ^ n := by positivity
      intro e
      have e : ((1 + 1 / 2 ^ n : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [ofReal_one]; exact e
      have := Complex.ofReal_injective e
      linarith
  refine t.frequently (Frequently.of_forall fun n => ?_)
  have p : (0 : ℝ) < 1 / 2 ^ n := by positivity
  rw [ofReal_add, ofReal_one, h.add _ _ (by simp) (by rw [ofReal_re]; exact p.le), h.dyad, h.one, pw_add A0 (by simp) (by rw [ofReal_re]; exact p), pw_one A0]

end one

/-! ### Vectors in varying Hilbert spaces -/

section vary
variable {ι : Type*} {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Finite linear combinations. -/
noncomputable abbrev lc {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : ι → K) (c : ι →₀ ℂ) : K := Finsupp.linearCombination ℂ v c

/-- **Convergence of `x n ∈ H n` to `x ∈ G`**: for every `ε` there is one linear combination `∑ c_f V_f` that is `ε`-close to `x`, and `∑ c_f V n f` is `ε`-close to `x n` for large `n`. -/
def Conv (V : ∀ n, ι → H n) (W : ι → G) (x : ∀ n, H n) (y : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ι →₀ ℂ, ‖y - lc W c‖ < ε ∧ ∀ᶠ n in atTop, ‖x n - lc (V n) c‖ < ε

/-- The inner products converge, and the limits span a dense subspace. -/
structure Frame (V : ∀ n, ι → H n) (W : ι → G) : Prop where
  gram : ∀ f g, Tendsto (fun n => inner ℂ (V n f) (V n g)) atTop (𝓝 (inner ℂ (W f) (W g)))
  dense : DenseRange (lc W)

variable {V : ∀ n, ι → H n} {W : ι → G} (F : Frame V W)

lemma conv_lc (c : ι →₀ ℂ) : Conv V W (fun n => lc (V n) c) (lc W c) := fun ε ε0 => ⟨c, by simpa using ε0, Eventually.of_forall fun n => by simpa using ε0⟩

lemma conv_v (f : ι) : Conv V W (fun n => V n f) (W f) := by
  have := conv_lc (V := V) (W := W) (Finsupp.single f 1)
  simpa using this

include F in
lemma lc_gram (c d : ι →₀ ℂ) : Tendsto (fun n => inner ℂ (lc (V n) c) (lc (V n) d)) atTop (𝓝 (inner ℂ (lc W c) (lc W d))) := by
  simp only [lc, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact tendsto_finsetSum _ fun f _ => (tendsto_finsetSum _ fun g _ => (F.gram _ _).const_mul _).const_mul _

include F in
lemma lc_norm (c : ι →₀ ℂ) : Tendsto (fun n => ‖lc (V n) c‖) atTop (𝓝 ‖lc W c‖) := by
  have := ((continuous_re.tendsto _).comp (lc_gram F c c)).sqrt
  refine (this.congr fun n => ?_).trans_eq ?_
  · exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (lc (V n) c)).symm
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (lc W c)]; rfl

lemma Conv.smul {x : ∀ n, H n} {y : G} (h : Conv V W x y) (r : ℂ) : Conv V W (fun n => r • x n) (r • y) := fun ε ε0 => by
  obtain ⟨c, h1, h2⟩ := h (ε / (‖r‖ + 1)) (by positivity)
  have p : 0 < ‖r‖ + 1 := by positivity
  have k : ∀ t : ℝ, 0 ≤ t → t < ε / (‖r‖ + 1) → ‖r‖ * t < ε := fun t t0 ht => by
    rw [lt_div_iff₀ p] at ht; nlinarith [norm_nonneg r]
  refine ⟨r • c, ?_, h2.mono fun n hn => ?_⟩
  · rw [lc, map_smul, ← smul_sub, norm_smul]; exact k _ (norm_nonneg _) h1
  · rw [lc, map_smul, ← smul_sub, norm_smul]; exact k _ (norm_nonneg _) hn

lemma Conv.add {x x' : ∀ n, H n} {y y' : G} (h : Conv V W x y) (h' : Conv V W x' y') : Conv V W (fun n => x n + x' n) (y + y') := fun ε ε0 => by
  obtain ⟨c, h1, h2⟩ := h (ε / 2) (by linarith)
  obtain ⟨d, k1, k2⟩ := h' (ε / 2) (by linarith)
  refine ⟨c + d, ?_, ?_⟩
  · rw [lc, map_add, add_sub_add_comm]; exact (norm_add_le _ _).trans_lt (by linarith)
  · filter_upwards [h2, k2] with n a b
    rw [lc, map_add, add_sub_add_comm]; exact (norm_add_le _ _).trans_lt (by linarith)

/-- Vectors close to converging ones. -/
lemma Conv.of_near {x : ∀ n, H n} {y : G} (h : ∀ ε : ℝ, 0 < ε → ∃ (x' : ∀ n, H n) (y' : G), Conv V W x' y' ∧ ‖y - y'‖ < ε ∧ ∀ᶠ n in atTop, ‖x n - x' n‖ < ε) : Conv V W x y := fun ε ε0 => by
  obtain ⟨x', y', c, h1, h2⟩ := h (ε / 2) (by linarith)
  obtain ⟨d, k1, k2⟩ := c (ε / 2) (by linarith)
  refine ⟨d, ?_, ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub y y' (lc W d); linarith
  · filter_upwards [h2, k2] with n a b
    have := norm_sub_le_norm_sub_add_norm_sub (x n) (x' n) (lc (V n) d); linarith

include F in
lemma Conv.norm {x : ∀ n, H n} {y : G} (h : Conv V W x y) : Tendsto (fun n => ‖x n‖) atTop (𝓝 ‖y‖) := by
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨c, h1, h2⟩ := h (ε / 3) (by linarith)
  filter_upwards [h2, Metric.tendsto_nhds.1 (lc_norm F c) (ε / 3) (by linarith)] with n a b
  rw [Real.dist_eq] at b ⊢
  have e1 := abs_norm_sub_norm_le (x n) (lc (V n) c)
  have e2 := abs_norm_sub_norm_le y (lc W c)
  rw [abs_lt] at b ⊢
  rw [abs_le] at e1 e2
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, b.1, b.2]

lemma polar {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (a b : K) : inner ℂ a b =
    ((‖a + b‖ : ℂ) ^ 2 - (‖a + (-1 : ℂ) • b‖ : ℂ) ^ 2 + ((‖a + (-I) • b‖ : ℂ) ^ 2 - (‖a + I • b‖ : ℂ) ^ 2) * I) / 4 := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) a b]
  simp only [RCLike.I_to_complex, neg_smul, one_smul, ← sub_eq_add_neg]
  rfl

lemma sq_sub {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (a b : K) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ b a : ℂ).re + ‖b‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm b a, RCLike.re_to_complex, conj_re]

include F in
/-- Inner products converge. -/
theorem Conv.ip {x x' : ∀ n, H n} {y y' : G} (h : Conv V W x y) (h' : Conv V W x' y') : Tendsto (fun n => inner ℂ (x n) (x' n)) atTop (𝓝 (inner ℂ y y')) := by
  have t : ∀ {a : ∀ n, H n} {b : G}, Conv V W a b → Tendsto (fun n => (‖a n‖ : ℂ) ^ 2) atTop (𝓝 ((‖b‖ : ℂ) ^ 2)) := fun k => ((continuous_ofReal.tendsto _).comp (k.norm F)).pow 2
  rw [polar y]
  simp only [fun n => polar (x n) (x' n)]
  exact (((t (h.add h')).sub (t (h.add (h'.smul _)))).add (((t (h.add (h'.smul _))).sub (t (h.add (h'.smul _)))).mul_const _)).div_const _

include F in
/-- Weak convergence with convergence of norms. -/
theorem Conv.of_weak {x : ∀ n, H n} {y : G} (w : ∀ f, Tendsto (fun n => inner ℂ (V n f) (x n)) atTop (𝓝 (inner ℂ (W f) y))) (nn : Tendsto (fun n => ‖x n‖) atTop (𝓝 ‖y‖)) : Conv V W x y := fun ε ε0 => by
  obtain ⟨c, hc⟩ := F.dense.exists_dist_lt y (show 0 < ε by linarith)
  rw [dist_eq_norm] at hc
  refine ⟨c, hc, ?_⟩
  have wc : Tendsto (fun n => inner ℂ (lc (V n) c) (x n)) atTop (𝓝 (inner ℂ (lc W c) y)) := by
    simp only [lc, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
    exact tendsto_finsetSum _ fun f _ => (w f).const_mul _
  have l : Tendsto (fun n => ‖x n - lc (V n) c‖ ^ 2) atTop (𝓝 (‖y - lc W c‖ ^ 2)) := by
    have e' := fun n => sq_sub (x n) (lc (V n) c)
    rw [sq_sub]; simp only [e']
    exact ((nn.pow 2).sub (((continuous_re.tendsto _).comp wc).const_mul 2)).add ((lc_norm F c).pow 2)
  filter_upwards [l.eventually_lt_const (pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero)] with n hn
  exact lt_of_pow_lt_pow_left₀ 2 ε0.le hn

/-- **Strong convergence of operators.** -/
def OConv (V : ∀ n, ι → H n) (W : ι → G) (A : ∀ n, H n →L[ℂ] H n) (B : G →L[ℂ] G) : Prop := ∀ x y, Conv V W x y → Conv V W (fun n => A n (x n)) (B y)

lemma OConv.mul {A A' : ∀ n, H n →L[ℂ] H n} {B B' : G →L[ℂ] G} (h : OConv V W A B) (h' : OConv V W A' B') : OConv V W (fun n => A n * A' n) (B * B') :=
  fun _ _ c => h _ _ (h' _ _ c)

lemma OConv.one : OConv V W (fun _ => 1) 1 := fun _ _ c => c

lemma OConv.add {A A' : ∀ n, H n →L[ℂ] H n} {B B' : G →L[ℂ] G} (h : OConv V W A B) (h' : OConv V W A' B') : OConv V W (fun n => A n + A' n) (B + B') :=
  fun _ _ c => (h _ _ c).add (h' _ _ c)

lemma OConv.smul {A : ∀ n, H n →L[ℂ] H n} {B : G →L[ℂ] G} (h : OConv V W A B) (r : ℂ) : OConv V W (fun n => r • A n) (r • B) := fun _ _ c => (h _ _ c).smul r

lemma OConv.pow {A : ∀ n, H n →L[ℂ] H n} {B : G →L[ℂ] G} (h : OConv V W A B) (k : ℕ) : OConv V W (fun n => A n ^ k) (B ^ k) := by
  induction k with
  | zero => simpa using OConv.one
  | succ k ih => simpa only [pow_succ] using ih.mul h

lemma OConv.prod {κ : Type*} (l : List κ) {A : κ → ∀ n, H n →L[ℂ] H n} {B : κ → G →L[ℂ] G} (h : ∀ i ∈ l, OConv V W (A i) (B i)) :
    OConv V W (fun n => (l.map fun i => A i n).prod) (l.map B).prod := by
  induction l with
  | nil => simpa using OConv.one
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

/-- Contractions that converge on the vectors `V f` converge strongly. -/
theorem OConv.of_v {A : ∀ n, H n →L[ℂ] H n} {B : G →L[ℂ] G} (cA : ∀ᶠ n in atTop, ∀ x, ‖A n x‖ ≤ ‖x‖) (cB : ∀ x, ‖B x‖ ≤ ‖x‖) (h : ∀ f, Conv V W (fun n => A n (V n f)) (B (W f))) : OConv V W A B := by
  have L : ∀ c : ι →₀ ℂ, Conv V W (fun n => A n (lc (V n) c)) (B (lc W c)) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simpa using conv_lc (V := V) (W := W) 0
    | add c d hc hd => simpa only [lc, map_add] using hc.add hd
    | single f r => simpa only [lc, Finsupp.linearCombination_single, map_smul] using (h f).smul r
  intro x y c
  refine Conv.of_near fun ε ε0 => ?_
  obtain ⟨d, h1, h2⟩ := c ε ε0
  refine ⟨_, _, L d, ?_, ?_⟩
  · rw [← map_sub]; exact (cB _).trans_lt h1
  · filter_upwards [h2, cA] with n a b
    rw [← map_sub]; exact (b _).trans_lt a

/-- Operators close in norm. -/
lemma OConv.of_near {A : ∀ n, H n →L[ℂ] H n} {B : G →L[ℂ] G} (h : ∀ ε : ℝ, 0 < ε → ∃ (A' : ∀ n, H n →L[ℂ] H n) (B' : G →L[ℂ] G), OConv V W A' B' ∧ ‖B - B'‖ ≤ ε ∧ ∀ᶠ n in atTop, ‖A n - A' n‖ ≤ ε)
    (F : Frame V W) : OConv V W A B := fun x y c => by
  refine Conv.of_near fun ε ε0 => ?_
  have N := c.norm F
  set r := ‖y‖ + 1 with hr
  have r0 : 0 < r := by positivity
  have e : ε / (2 * r) * r < ε := by field_simp; linarith
  obtain ⟨A', B', h1, h2, h3⟩ := h (ε / (2 * r)) (by positivity)
  refine ⟨_, _, h1 x y c, ?_, ?_⟩
  · refine ((B - B').le_opNorm y).trans_lt ((mul_le_mul h2 (show ‖y‖ ≤ r by rw [hr]; linarith) (norm_nonneg _) (by positivity)).trans_lt e)
  · filter_upwards [h3, N.eventually_le_const (show ‖y‖ < r by rw [hr]; linarith)] with n a b
    exact ((A n - A' n).le_opNorm (x n)).trans_lt ((mul_le_mul a b (norm_nonneg _) (by positivity)).trans_lt e)

/-! ### From Euclidean time to real time -/

lemma unif_pow {w : ℂ} (hw : 0 < w.re) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℂ, ‖h‖ < δ → 0 < (w + h).re ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(r : ℂ) ^ (w + h) - (r : ℂ) ^ w‖ ≤ ε := by
  set C := 16 / w.re ^ 2 + 1 / w.re with hC
  have C0 : 0 < C := by positivity
  refine ⟨min (min (w.re / 2) 1) (ε / C), by positivity, fun h hh => ?_⟩
  have h1 : ‖h‖ < w.re / 2 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖h‖ < 1 := hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖h‖ < ε / C := hh.trans_le (min_le_right _ _)
  have wh : 0 < (w + h).re := by
    have := (abs_le.1 (abs_re_le_norm h)).1
    rw [add_re]; linarith
  refine ⟨wh, fun r r0 r1 => ?_⟩
  rcases r0.eq_or_lt with q | q
  · have w0 : ∀ {u : ℂ}, 0 < u.re → u ≠ 0 := fun h e => by rw [e] at h; simp at h
    rw [← q, ofReal_zero, zero_cpow (w0 wh), zero_cpow (w0 hw)]; simpa using ε0.le
  · have a := der_bound q r1 h1.le hw
    have b : ‖h * ((r : ℂ) ^ w * Complex.log r)‖ ≤ ‖h‖ * (1 / w.re) := by
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos q, ← ofReal_log q.le, norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := (Real.abs_log_mul_self_rpow_lt r w.re q r1 hw).le
      rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos q _), mul_comm] at this
    have c : ‖(r : ℂ) ^ (w + h) - (r : ℂ) ^ w‖ ≤ 16 / w.re ^ 2 * ‖h‖ ^ 2 + ‖h‖ * (1 / w.re) := by
      have := norm_add_le ((r : ℂ) ^ (w + h) - (r : ℂ) ^ w - h * ((r : ℂ) ^ w * Complex.log r)) (h * ((r : ℂ) ^ w * Complex.log r))
      rw [sub_add_cancel] at this; linarith
    have d : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
    have e : 16 / w.re ^ 2 * ‖h‖ ^ 2 ≤ 16 / w.re ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_left d (by positivity)
    have f : ‖h‖ * C ≤ ε := by rw [lt_div_iff₀ C0] at h3; exact h3.le
    rw [hC] at f; linarith

/-- Weierstrass' theorem for `r ^ w` on `[0, 1]`. -/
lemma poly_pow {w : ℂ} (hw : 0 < w.re) {ε : ℝ} (ε0 : 0 < ε) : ∃ (N : ℕ) (c : ℕ → ℂ), ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(r : ℂ) ^ w - ∑ j ∈ Finset.range N, c j * (r : ℂ) ^ j‖ ≤ ε := by
  have co : ContinuousOn (fun r : ℝ => (r : ℂ) ^ w) (Set.Icc 0 1) := fun r hr =>
    ((continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hr.1)) hw).comp continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun r : ℝ => ((r : ℂ) ^ w).re) (continuous_re.comp_continuousOn co) (ε / 2) (by linarith)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun r : ℝ => ((r : ℂ) ^ w).im) (continuous_im.comp_continuousOn co) (ε / 2) (by linarith)
  refine ⟨max (p.natDegree + 1) (q.natDegree + 1), fun j => p.coeff j + q.coeff j * I, fun r r0 r1 => ?_⟩
  have e : ∑ j ∈ Finset.range (max (p.natDegree + 1) (q.natDegree + 1)), ((p.coeff j : ℂ) + q.coeff j * I) * (r : ℂ) ^ j = (p.eval r : ℝ) + (q.eval r : ℝ) * I := by
    rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) (q.natDegree + 1)) (by omega), Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) (q.natDegree + 1)) (by omega)]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have a := hp r ⟨r0, r1⟩
  have b := hq r ⟨r0, r1⟩
  rw [abs_sub_comm] at a b
  have := norm_le_abs_re_add_abs_im ((r : ℂ) ^ w - ((p.eval r : ℝ) + (q.eval r : ℝ) * I))
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add] at this
  linarith

section evo
variable [∀ n, CompleteSpace (H n)] [CompleteSpace G]

lemma pw_poly {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : K →L[ℂ] K} (A0 : 0 ≤ A) (A1 : ‖A‖ ≤ 1) {k : ℕ} (k1 : 1 ≤ k) {w : ℂ} (hw : 0 < w.re) {ε : ℝ} (ε0 : 0 ≤ ε)
    {N : ℕ} {c : ℕ → ℂ} (h : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(r : ℂ) ^ w - ∑ j ∈ Finset.range N, c j * (r : ℂ) ^ j‖ ≤ ε) : ‖pw A (k * w) - ∑ j ∈ Finset.range N, c j • (A ^ k) ^ j‖ ≤ ε := by
  have sa : IsStarNormal A := (IsSelfAdjoint.of_nonneg A0).isStarNormal
  have kp : (0 : ℝ) < k := by exact_mod_cast k1
  have kw : 0 < ((k : ℂ) * w).re := by
    rw [← ofReal_natCast, re_ofReal_mul]; positivity
  set P : ℂ → ℂ := fun s => ∑ j ∈ Finset.range N, c j * (s ^ k) ^ j with hP
  have e : ∑ j ∈ Finset.range N, c j • (A ^ k) ^ j = cfc P A := by
    have : P = ∑ j ∈ Finset.range N, fun s : ℂ => c j * (s ^ k) ^ j := by ext s; simp [hP]
    rw [this, cfc_sum (fun j (s : ℂ) => c j * (s ^ k) ^ j) A (Finset.range N) fun j _ => by fun_prop]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cfc_const_mul (c j) (fun s : ℂ => (s ^ k) ^ j) A (by fun_prop)]
    congr 1
    simp only [← pow_mul]
    exact (cfc_pow_id (R := ℂ) A (k * j) sa).symm
  have co := pw_co A0 kw
  have cq : ContinuousOn P (spectrum ℂ A) := (continuous_finsetSum _ fun j _ => ((continuous_pow k).pow j).const_mul (c j)).continuousOn
  have d : pw A (k * w) - cfc P A = cfc (fun s : ℂ => s ^ ((k : ℂ) * w) - P s) A := (cfc_sub _ _ A co cq).symm
  rw [e, d]
  refine norm_cfc_le ε0 fun s hs => ?_
  obtain ⟨r, r0, r1, rfl⟩ := spec A0 A1 hs
  have := h (r ^ k) (by positivity) (pow_le_one₀ r0 r1)
  rw [ofReal_pow] at this
  have q : (r : ℂ) ^ ((k : ℂ) * w) = ((r : ℂ) ^ k) ^ w := by
    have a := arg_ofReal_of_nonneg r0
    exact cpow_nat_mul' (by rw [a, mul_zero]; linarith [Real.pi_pos]) (by rw [a, mul_zero]; exact Real.pi_pos.le) w
  rw [q]; exact this

variable {T : ∀ n, H n →L[ℂ] H n} {E : ∀ n, ℂ → H n →L[ℂ] H n} (h : ∀ n, Evo (T n) (E n)) {S : G →L[ℂ] G} {EE : ℂ → G →L[ℂ] G} (g : Evo S EE)
include F h g

/-- Powers with exponents that converge. -/
lemma conv_pw {k : ℕ → ℕ} (k1 : ∀ᶠ n in atTop, 1 ≤ k n) (c : OConv V W (fun n => T n ^ k n) S) {w : ℂ} (hw : 0 < w.re) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    OConv V W (fun n => pw (T n) (k n * u n)) (pw S w) := by
  refine OConv.of_near (fun ε ε0 => ?_) F
  obtain ⟨N, d, hd⟩ := poly_pow hw (ε := ε / 2) (by linarith)
  obtain ⟨δ, δ0, hδ⟩ := unif_pow hw (ε := ε / 2) (by linarith)
  refine ⟨fun n => ∑ j ∈ Finset.range N, d j • (T n ^ k n) ^ j, ∑ j ∈ Finset.range N, d j • S ^ j, ?_, ?_, ?_⟩
  · clear hd
    induction N with
    | zero => intro x y c; simpa using conv_lc (V := V) (W := W) 0
    | succ N ih => simpa only [Finset.sum_range_succ] using ih.add ((c.pow N).smul (d N))
  · have := pw_poly g.pos g.nrm le_rfl hw (by linarith) hd
    simp only [Nat.cast_one, one_mul, pow_one] at this
    linarith
  · filter_upwards [k1, Metric.tendsto_nhds.1 hu δ δ0] with n a b
    rw [dist_eq_norm] at b
    obtain ⟨b1, b2⟩ := hδ _ b
    rw [add_sub_cancel] at b1 b2
    refine pw_poly (h n).pos (h n).nrm a b1 ε0.le fun r r0 r1 => ?_
    have := norm_sub_le_norm_sub_add_norm_sub ((r : ℂ) ^ u n) ((r : ℂ) ^ w) (∑ j ∈ Finset.range N, d j * (r : ℂ) ^ j)
    linarith [b2 r r0 r1, hd r r0 r1]

/-- **Convergence in Euclidean time at one time implies convergence for all complex times `Re z ≥ 0`**, in particular in real time `z = i s`: if `T n ^ k n → S` and `a n k n → 1` then `E n (z / a n) → EE z`, strongly. -/
theorem conv_evo (dS : DenseRange S) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) {k : ℕ → ℕ} (k1 : ∀ᶠ n in atTop, 1 ≤ k n) (ka : Tendsto (fun n => a n * k n) atTop (𝓝 1)) (c : OConv V W (fun n => T n ^ k n) S) {z : ℂ} (hz : 0 ≤ z.re) :
    OConv V W (fun n => E n (z / a n)) (EE z) := by
  have hz' : ∀ n, 0 ≤ (z / a n).re := fun n => by rw [div_ofReal_re]; exact div_nonneg hz (ap n).le
  -- the product with `T n ^ k n`
  have P : OConv V W (fun n => E n (z / a n) * T n ^ k n) (EE z * S) := by
    have r1 : 0 < (1 + z).re := by rw [add_re, one_re]; linarith
    have hu : Tendsto (fun n => 1 + z / ((a n * k n : ℝ) : ℂ)) atTop (𝓝 (1 + z)) := by
      have := (tendsto_const_nhds (x := z)).div ((continuous_ofReal.tendsto (1 : ℝ)).comp ka) (by simp)
      have := this.const_add 1
      simpa using this
    have q := conv_pw F h g k1 c r1 hu
    have e : pw S (1 + z) = EE z * S := by rw [← g.eq_pw r1, add_comm, g.add _ _ hz (by simp), g.one]
    rw [e] at q
    intro x y hx
    have := q x y hx
    intro ε ε0
    obtain ⟨d, d1, d2⟩ := this ε ε0
    refine ⟨d, d1, ?_⟩
    filter_upwards [d2, k1] with n hn k1
    have kp : (0 : ℝ) < k n := by exact_mod_cast k1
    have e : E n (z / a n) * T n ^ k n = pw (T n) (k n * (1 + z / ((a n * k n : ℝ) : ℂ))) := by
      have ka : ((k n : ℕ) : ℂ) * (1 + z / ((a n * k n : ℝ) : ℂ)) = z / a n + k n := by
        have h1 : (a n : ℂ) ≠ 0 := by exact_mod_cast (ap n).ne'
        have h2 : (k n : ℂ) ≠ 0 := by exact_mod_cast kp.ne'
        push_cast; field_simp; ring
      rw [ka, ← (h n).eq_pw (by rw [add_re, natCast_re]; exact add_pos_of_nonneg_of_pos (hz' n) kp), (h n).add _ _ (hz' n) (by simp), (h n).pow]
    rw [e]; exact hn
  refine OConv.of_v (Eventually.of_forall fun n => (h n).contr _ (hz' n)) (g.contr z hz) fun f => ?_
  refine Conv.of_near fun ε ε0 => ?_
  obtain ⟨y, hy⟩ := dS.exists_dist_lt (W f) ε0
  rw [dist_eq_norm] at hy
  -- a combination close to `y`
  have m : 0 < ε - ‖W f - S y‖ := by linarith
  obtain ⟨d, hd⟩ := F.dense.exists_dist_lt y m
  rw [dist_eq_norm] at hd
  refine ⟨_, _, P _ _ (conv_lc d), ?_, ?_⟩
  · change ‖EE z (W f) - EE z (S _)‖ < ε
    rw [← map_sub]
    refine (g.contr z hz _).trans_lt ?_
    have n1 : ‖S (y - lc W d)‖ ≤ ‖y - lc W d‖ := by have := g.contr 1 (by simp) (y - lc W d); rwa [g.one] at this
    rw [map_sub] at n1
    have := norm_sub_le_norm_sub_add_norm_sub (W f) (S y) (S (lc W d))
    linarith
  · have n1 : ‖S (y - lc W d)‖ ≤ ‖y - lc W d‖ := by have := g.contr 1 (by simp) (y - lc W d); rwa [g.one] at this
    rw [map_sub] at n1
    have n2 : ‖W f - S (lc W d)‖ < ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (W f) (S y) (S (lc W d)); linarith
    have cc : Conv V W (fun n => V n f + (-1 : ℂ) • (T n ^ k n) (lc (V n) d)) (W f + (-1 : ℂ) • S (lc W d)) := (conv_v f).add ((c _ _ (conv_lc d)).smul _)
    have nn := cc.norm F
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at nn
    filter_upwards [nn.eventually_lt_const n2] with n hn
    change ‖E n (z / a n) (V n f) - E n (z / a n) _‖ < ε
    rw [← map_sub]
    exact ((h n).contr _ (hz' n) _).trans_lt hn

end evo

end vary

end RealTime.Lat
