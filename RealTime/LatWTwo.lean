import RealTime.LatMain

/-!
# The field itself on the vacuum, and its two-point function at real times

`IsFieldVec`: `x = φ(u) Ω` for the unbounded field at time zero.  `field_vec`: this vector exists, and `(exp(i t φ(u)) Ω - Ω)/(i t)` converges to it with an error at most `3 |t| (∫ φ(u)⁴)^(1/2)`.  `two_conv`: hence convergence for the operators `exp(i t φ(u))` and a
uniform bound for the fourth moments give convergence of the two-point function at real times.
-/

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate
open FlatTriviality

namespace RealTime.Lat

/-- **The vector `φ(u) Ω`**, for the unbounded operator `φ(u)` that generates the unitary group `t ↦ exp(i t φ(u)) = W (t u)`: `x` is the derivative of `W (t u) Ω` at `t = 0`, divided by `i`. -/
def IsFieldVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ω : H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (u : (Fin 3 → ℤ) →₀ ℝ) (x : H) : Prop :=
  Tendsto (fun t : ℝ => (Complex.I * t)⁻¹ • (W (t • u) Ω - Ω)) (𝓝[≠] 0) (𝓝 x)

/-- Taylor's formula. -/
lemma ex2 (y : ℝ) : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ 3 * y ^ 2 := by
  have n : ‖(y * Complex.I : ℂ)‖ = |y| := by simp
  rcases le_total |y| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := y * Complex.I) (by rw [n]; exact h)
    rw [n, sq_abs] at this; nlinarith [sq_nonneg y]
  · have a : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ 1 + 1 + |y| := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) n.le)
      rw [Complex.norm_exp_ofReal_mul_I]; simp
    have : |y| ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

section one
variable {μ : ProbabilityMeasure (Site → ℝ)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H} (Q : Theory μ v T W E)
include Q

lemma W_nul (h : (Fin 3 → ℤ) →₀ ℝ) : W h (v nul) = v (plus h nul) := Q.W_v h nul _ rfl

lemma vv_ip (u : (Fin 3 → ℤ) →₀ ℝ) (r s : ℝ) : inner ℂ (W (r • u) (v nul)) (W (s • u) (v nul)) = ∫ φ, Complex.exp ((((s - r) * pr (atZero u) φ : ℝ) : ℂ) * Complex.I) ∂(μ : Measure (Site → ℝ)) := by
  rw [W_nul Q, W_nul Q, Q.ip, chr]
  have e : (plus (s • u) nul).1 - mv th (plus (r • u) nul).1 = (s - r) • atZero u := by
    change atZero (s • u) + 0 - mv th (atZero (r • u) + 0) = _
    rw [add_zero, add_zero, atZero_th, atZero, atZero, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, sub_smul]; rfl
  simp only [e, pr_smul]

/-- Norms of combinations of the vectors `exp(i r φ(u)) Ω`. -/
lemma comb_sq (u : (Fin 3 → ℤ) →₀ ℝ) (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) : ‖∑ j, c j • W (r j • u) (v nul)‖ ^ 2 = ∫ φ, ‖∑ j, c j * Complex.exp (((r j * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 ∂(μ : Measure (Site → ℝ)) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • W (r j • u) (v nul))
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal]
  refine Eq.trans (by push_cast; exact h.symm) ?_
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, vv_ip Q]
  have I : ∀ s : ℝ, Integrable (fun φ : Site → ℝ => Complex.exp (((s * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)) (μ : Measure (Site → ℝ)) := fun s =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by have := pr_cont (atZero u); fun_prop)) 1 (ae_of_all _ fun φ => (Complex.norm_exp_ofReal_mul_I _).le)
  simp only [← integral_const_mul]
  have e : ∀ φ : Site → ℝ, ((‖∑ j, c j * Complex.exp (((r j * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, c i * (conj (c j) * Complex.exp ((((r i - r j) * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)) := fun φ => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : Complex.exp ((((r i - r j) * pr (atZero u) φ : ℝ) : ℂ) * Complex.I) = Complex.exp (((r i * pr (atZero u) φ : ℝ) : ℂ) * Complex.I) * conj (Complex.exp (((r j * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [this, map_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((I _).const_mul _).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((I _).const_mul _).const_mul _]
  simp only [integral_const_mul, mul_sum]

/-- The difference quotient. -/
noncomputable def dq (v : Fut → H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (u : (Fin 3 → ℤ) →₀ ℝ) (t : ℝ) : H := (Complex.I * t)⁻¹ • (W (t • u) (v nul) - v nul)

omit Q in
lemma dq_pt {t : ℝ} (ht : t ≠ 0) (X : ℝ) : ‖(Complex.I * t)⁻¹ * (Complex.exp (((t * X : ℝ) : ℂ) * Complex.I) - 1) - X‖ ≤ 3 * |t| * X ^ 2 := by
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have e : (Complex.I * t)⁻¹ * (Complex.exp (((t * X : ℝ) : ℂ) * Complex.I) - 1) - X = (Complex.I * t)⁻¹ * (Complex.exp (((t * X : ℝ) : ℂ) * Complex.I) - 1 - ((t * X : ℝ) : ℂ) * Complex.I) := by
    have := Complex.I_ne_zero
    push_cast; field_simp
  rw [e, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have a := abs_pos.2 ht
  rw [inv_mul_le_iff₀ a]
  refine (ex2 _).trans_eq ?_
  rw [mul_pow, ← sq_abs t]; ring

lemma dq_near {u : (Fin 3 → ℤ) →₀ ℝ} {B : ℝ} (B0 : 0 ≤ B) (i4 : Integrable (fun φ : Site → ℝ => pr (atZero u) φ ^ 4) (μ : Measure (Site → ℝ))) (hB : ∫ φ, pr (atZero u) φ ^ 4 ∂(μ : Measure (Site → ℝ)) ≤ B ^ 2)
    {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) : ‖dq v W u t - dq v W u s‖ ≤ 3 * (|t| + |s|) * B := by
  have W0 : W ((0 : ℝ) • u) (v nul) = v nul := by
    rw [W_nul Q]; congr 1; refine Subtype.ext ?_
    change atZero ((0 : ℝ) • u) + 0 = 0
    rw [zero_smul, add_zero]; exact Finsupp.mapDomain_zero
  have e : dq v W u t - dq v W u s = ∑ j, (![(Complex.I * t)⁻¹, -(Complex.I * s)⁻¹, (Complex.I * s)⁻¹ - (Complex.I * t)⁻¹] : Fin 3 → ℂ) j • W ((![t, s, 0] : Fin 3 → ℝ) j • u) (v nul) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val, W0, dq]
    module
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [e, comb_sq Q]
  have b : ∀ φ : Site → ℝ, ‖∑ j, (![(Complex.I * t)⁻¹, -(Complex.I * s)⁻¹, (Complex.I * s)⁻¹ - (Complex.I * t)⁻¹] : Fin 3 → ℂ) j * Complex.exp ((((![t, s, 0] : Fin 3 → ℝ) j * pr (atZero u) φ : ℝ) : ℂ) * Complex.I)‖ ^ 2
      ≤ (3 * (|t| + |s|)) ^ 2 * pr (atZero u) φ ^ 4 := fun φ => by
    set X := pr (atZero u) φ
    have a := dq_pt ht X
    have b := dq_pt hs X
    have e : ∑ j, (![(Complex.I * t)⁻¹, -(Complex.I * s)⁻¹, (Complex.I * s)⁻¹ - (Complex.I * t)⁻¹] : Fin 3 → ℂ) j * Complex.exp ((((![t, s, 0] : Fin 3 → ℝ) j * X : ℝ) : ℂ) * Complex.I)
        = ((Complex.I * t)⁻¹ * (Complex.exp (((t * X : ℝ) : ℂ) * Complex.I) - 1) - X) - ((Complex.I * s)⁻¹ * (Complex.exp (((s * X : ℝ) : ℂ) * Complex.I) - 1) - X) := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
      ring
    rw [e]
    calc _ ≤ (3 * |t| * X ^ 2 + 3 * |s| * X ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add a b)) 2
      _ = _ := by ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun φ => by positivity) (i4.const_mul _) (ae_of_all _ b)).trans ?_
  rw [integral_const_mul, mul_pow _ B]
  gcongr

/-- **The vector `φ(u) Ω` exists** if the fourth moment is finite, and the difference quotients converge to it at a uniform rate. -/
theorem field_vec [CompleteSpace H] {u : (Fin 3 → ℤ) →₀ ℝ} {B : ℝ} (B0 : 0 ≤ B) (i4 : Integrable (fun φ : Site → ℝ => pr (atZero u) φ ^ 4) (μ : Measure (Site → ℝ))) (hB : ∫ φ, pr (atZero u) φ ^ 4 ∂(μ : Measure (Site → ℝ)) ≤ B ^ 2) :
    ∃ x, IsFieldVec (v nul) W u x := by
  have nr := fun {t s : ℝ} => dq_near Q (v := v) (W := W) (u := u) B0 i4 hB (t := t) (s := s)
  have pn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have cs : CauchySeq fun n : ℕ => dq v W u (1 / (n + 1)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 6 * B * (1 / ((N : ℝ) + 1))) (fun n m N hn hm => ?_) (by simpa using lim.const_mul (6 * B))
    rw [dist_eq_norm]
    refine (nr (pn n).ne' (pn m).ne').trans ?_
    rw [abs_of_pos (pn n), abs_of_pos (pn m)]
    have a := one_div_le_one_div_of_le (by positivity) (show (N : ℝ) + 1 ≤ n + 1 by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                                                    linarith)
    have b := one_div_le_one_div_of_le (by positivity) (show (N : ℝ) + 1 ≤ m + 1 by have : (N : ℝ) ≤ m := by exact_mod_cast hm
                                                                                    linarith)
    nlinarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨x, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have b : ∀ t : ℝ, t ≠ 0 → ‖dq v W u t - x‖ ≤ 3 * |t| * B := fun t ht => by
    have l1 := (tendsto_const_nhds (x := dq v W u t)).sub hx
    have l2 : Tendsto (fun n : ℕ => 3 * (|t| + |1 / ((n : ℝ) + 1)|) * B) atTop (𝓝 (3 * (|t| + |0|) * B)) := ((lim.abs.const_add _).const_mul 3).mul_const B
    rw [abs_zero, add_zero] at l2
    exact le_of_tendsto_of_tendsto' l1.norm l2 fun n => nr ht (pn n).ne'
  have l : Tendsto (fun t : ℝ => 3 * |t| * B) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 3 * |t| * B) (𝓝 0) (𝓝 (3 * |0| * B)) := (by fun_prop : Continuous fun t : ℝ => 3 * |t| * B).tendsto 0
    simp only [abs_zero, mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with t ht using b t ht

lemma field_near {u : (Fin 3 → ℤ) →₀ ℝ} {B : ℝ} (B0 : 0 ≤ B) (i4 : Integrable (fun φ : Site → ℝ => pr (atZero u) φ ^ 4) (μ : Measure (Site → ℝ))) (hB : ∫ φ, pr (atZero u) φ ^ 4 ∂(μ : Measure (Site → ℝ)) ≤ B ^ 2)
    {x : H} (hx : IsFieldVec (v nul) W u x) {t : ℝ} (ht : t ≠ 0) : ‖dq v W u t - x‖ ≤ 3 * |t| * B := by
  have l1 := (tendsto_const_nhds (x := dq v W u t)).sub hx
  have l2 : Tendsto (fun s : ℝ => 3 * (|t| + |s|) * B) (𝓝[≠] 0) (𝓝 (3 * |t| * B)) := by
    have : Tendsto (fun s : ℝ => 3 * (|t| + |s|) * B) (𝓝 0) (𝓝 (3 * (|t| + |0|) * B)) := (by fun_prop : Continuous fun s : ℝ => 3 * (|t| + |s|) * B).tendsto 0
    rw [abs_zero, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto l1.norm l2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using dq_near Q B0 i4 hB ht hs

lemma vac_one : ‖v nul‖ = 1 := by
  have := Q.ip nul nul
  have z : nul.1 - mv th nul.1 = 0 := by ext x; simp [nul]
  rw [z, inner_self_eq_norm_sq_to_K] at this
  have c : chr μ 0 = 1 := by unfold chr; simp [pr_zero]
  rw [c] at this
  have : ‖v nul‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact this)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- Inner products of two vectors as a word. -/
lemma ip_word (z : ℂ) (u u' : (Fin 3 → ℤ) →₀ ℝ) : inner ℂ (W u (v nul)) (E z (W u' (v nul))) = inner ℂ (v nul) (word W E [(z, -u), (0, u')] (v nul)) := by
  have E0 : E 0 = 1 := by have := Q.evo.pow 0; rwa [Nat.cast_zero, pow_zero] at this
  have W0 : ∀ x, W 0 x = x := fun x => by
    refine congrFun (Q.dense.equalizer (W 0).continuous continuous_id (funext fun c => ?_)) x
    simp only [Function.comp_apply, id, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine sum_congr rfl fun f _ => ?_
    rw [Q.W_v 0 f f (by change f.1 = Finsupp.mapDomain _ 0 + f.1; rw [Finsupp.mapDomain_zero, zero_add])]
  have W2 : ∀ x, W u (W (-u) x) = x := fun x => by
    refine congrFun (Q.dense.equalizer ((W u).continuous.comp (W (-u)).continuous) continuous_id (funext fun c => ?_)) x
    simp only [Function.comp_apply, id, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine sum_congr rfl fun f _ => ?_
    rw [Q.W_v (-u) f (plus (-u) f) rfl, Q.W_v u _ f ?_]
    change f.1 = atZero u + (atZero (-u) + f.1)
    have : atZero (-u) = -atZero u := by
      have := Finsupp.mapDomain_smul (f := now) (-1 : ℝ) u
      rwa [neg_one_smul, neg_one_smul] at this
    rw [this]; abel
  have iso : ∀ x y, inner ℂ (W u x) (W u y) = inner ℂ x y := fun x y =>
    (LinearIsometry.mk (W u).toLinearMap fun x => Q.W_iso u x).inner_map_map x y
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, E0, mul_one]
  change _ = inner ℂ (v nul) (W (-u) (E z (W u' (v nul))))
  rw [← iso (v nul), W2]

end one

/-! ### Convergence -/

/-- **Convergence of the two-point function**: for contractions `E n`, uniform bounds `B` for the fourth moments and Gaussian limits for the vectors `exp(i t φ(u)) Ω`. -/
theorem two_conv {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] {Ω : ∀ n, H n} {p r : ∀ n, ℝ → H n} {E : ∀ n, H n →L[ℂ] H n} (cE : ∀ n x, ‖E n x‖ ≤ ‖x‖) {x y : ∀ n, H n} {B : ℝ} (B0 : 0 < B)
    (p1 : ∀ n t, ‖p n t‖ = 1) (r1 : ∀ n t, ‖r n t‖ = 1) (p0 : ∀ n, p n 0 = Ω n) (r0 : ∀ n, r n 0 = Ω n)
    (hx : ∀ᶠ n in atTop, ∀ t : ℝ, t ≠ 0 → ‖(Complex.I * t)⁻¹ • (p n t - Ω n) - x n‖ ≤ 3 * |t| * B) (hy : ∀ᶠ n in atTop, ∀ t : ℝ, t ≠ 0 → ‖(Complex.I * t)⁻¹ • (r n t - Ω n) - y n‖ ≤ 3 * |t| * B)
    {a b c : ℂ} (L : ∀ t s : ℝ, Tendsto (fun n => inner ℂ (p n t) (E n (r n s))) atTop (𝓝 (Complex.exp (-(t ^ 2 * a + s ^ 2 * b) / 2 + t * s * c)))) :
    Tendsto (fun n => inner ℂ (x n) (E n (y n))) atTop (𝓝 c) := by
  set M := 2 + 3 * B with hM
  have O1 : ∀ n, ‖Ω n‖ = 1 := fun n => by rw [← p0, p1]
  have nx : ∀ᶠ n in atTop, ‖x n‖ ≤ M ∧ ‖y n‖ ≤ M := by
    filter_upwards [hx, hy] with n h1 h2
    have a1 := h1 1 one_ne_zero
    have a2 := h2 1 one_ne_zero
    have q : ∀ z : H n, ‖z‖ = 1 → ‖(Complex.I * ((1 : ℝ) : ℂ))⁻¹ • (z - Ω n)‖ ≤ 2 := fun z hz => by
      rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, Complex.ofReal_one, norm_one, one_mul, inv_one, one_mul]
      refine (norm_sub_le _ _).trans ?_; rw [hz, O1]; norm_num
    have b1 := q _ (p1 n 1)
    have b2 := q _ (r1 n 1)
    have c1 := norm_sub_norm_le (x n) ((Complex.I * ((1 : ℝ) : ℂ))⁻¹ • (p n 1 - Ω n))
    have c2 := norm_sub_norm_le (y n) ((Complex.I * ((1 : ℝ) : ℂ))⁻¹ • (r n 1 - Ω n))
    rw [norm_sub_rev] at c1 c2
    rw [abs_one] at a1 a2
    constructor <;> linarith
  -- the limit of the difference quotients
  let G : ℝ → ℂ := fun t => ((t : ℂ) ^ 2)⁻¹ * (Complex.exp ((t : ℂ) ^ 2 * (c - (a + b) / 2)) - Complex.exp ((t : ℂ) ^ 2 * (-a / 2)) - Complex.exp ((t : ℂ) ^ 2 * (-b / 2)) + 1)
  have LG : ∀ t : ℝ, t ≠ 0 → Tendsto (fun n => inner ℂ ((Complex.I * t)⁻¹ • (p n t - Ω n)) (E n ((Complex.I * t)⁻¹ • (r n t - Ω n)))) atTop (𝓝 (G t)) := fun t ht => by
    have h := ((((L t t).sub (L t 0)).sub (L 0 t)).add (L 0 0)).const_mul (((t : ℂ) ^ 2)⁻¹)
    refine (h.congr fun n => ?_).trans (le_of_eq ?_)
    · rw [map_smul, inner_smul_left, inner_smul_right, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, p0, r0, ← mul_assoc]
      have : conj ((Complex.I * (t : ℂ))⁻¹) * (Complex.I * (t : ℂ))⁻¹ = ((t : ℂ) ^ 2)⁻¹ := by
        rw [map_inv₀, map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_inv]; congr 1; linear_combination (-(t : ℂ) ^ 2) * Complex.I_sq
      rw [this]; ring
    · simp only [G]
      rw [Complex.ofReal_zero, show -((t : ℂ) ^ 2 * a + (t : ℂ) ^ 2 * b) / 2 + t * t * c = (t : ℂ) ^ 2 * (c - (a + b) / 2) by ring, show -((t : ℂ) ^ 2 * a + 0 ^ 2 * b) / 2 + t * 0 * c = (t : ℂ) ^ 2 * (-a / 2) by ring,
        show -((0 : ℂ) ^ 2 * a + (t : ℂ) ^ 2 * b) / 2 + 0 * t * c = (t : ℂ) ^ 2 * (-b / 2) by ring, show -((0 : ℂ) ^ 2 * a + 0 ^ 2 * b) / 2 + 0 * 0 * c = 0 by ring, Complex.exp_zero]
  have G0 : Tendsto G (𝓝[≠] 0) (𝓝 c) := by
    let F : ℂ → ℂ := fun τ => Complex.exp (τ * (c - (a + b) / 2)) - Complex.exp (τ * (-a / 2)) - Complex.exp (τ * (-b / 2)) + 1
    have d : HasDerivAt F c 0 := by
      have e : ∀ w : ℂ, HasDerivAt (fun τ : ℂ => Complex.exp (τ * w)) w 0 := fun w => by
        have := ((hasDerivAt_id (0 : ℂ)).mul_const w).cexp
        simpa using this
      have := (((e (c - (a + b) / 2)).sub (e (-a / 2))).sub (e (-b / 2))).add_const 1
      convert this using 1; ring
    have s := d.tendsto_slope
    have m : Tendsto (fun t : ℝ => (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => (t : ℂ) ^ 2) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) ^ 2)) := (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ 2).tendsto 0
        rw [Complex.ofReal_zero, zero_pow two_ne_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_ne_zero 2 (by exact_mod_cast ht)
    refine (s.comp m).congr fun t => ?_
    have F0 : F 0 = 0 := by simp [F]
    simp only [Function.comp_apply, slope, F0, vsub_eq_sub, sub_zero, smul_eq_mul, G, F]
  have M0 : 0 < M := by positivity
  rw [Metric.tendsto_nhds]
  intro ε ε0
  have small : Tendsto (fun t : ℝ => 3 * |t| * B * M + (M + 3 * |t| * B) * (3 * |t| * B)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 3 * |t| * B * M + (M + 3 * |t| * B) * (3 * |t| * B)) (𝓝 0) (𝓝 (3 * |0| * B * M + (M + 3 * |0| * B) * (3 * |0| * B))) := (by fun_prop : Continuous fun t : ℝ => 3 * |t| * B * M + (M + 3 * |t| * B) * (3 * |t| * B)).tendsto 0
    simp only [abs_zero, mul_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ne : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
  obtain ⟨t, h1, h2, ht⟩ := ((small.eventually_lt_const (show 0 < ε / 3 by positivity)).and (((Metric.tendsto_nhds.1 G0) (ε / 3) (by positivity)).and self_mem_nhdsWithin)).exists
  have ht : t ≠ 0 := ht
  filter_upwards [hx, hy, nx, (Metric.tendsto_nhds.1 (LG t ht)) (ε / 3) (by positivity)] with n a1 a2 a3 a4
  have a1 := a1 t ht
  have a2 := a2 t ht
  set X := (Complex.I * (t : ℂ))⁻¹ • (p n t - Ω n)
  set Y := (Complex.I * (t : ℂ))⁻¹ • (r n t - Ω n)
  have k : ‖inner ℂ (x n) (E n (y n)) - inner ℂ X (E n Y)‖ ≤ 3 * |t| * B * M + (M + 3 * |t| * B) * (3 * |t| * B) := by
    have e : (inner ℂ (x n) (E n (y n)) : ℂ) - inner ℂ X (E n Y) = inner ℂ (x n - X) (E n (y n)) + inner ℂ X (E n (y n - Y)) := by rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    have X1 : ‖X‖ ≤ M + 3 * |t| * B := by have := norm_sub_norm_le X (x n); linarith [a3.1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul (by rw [norm_sub_rev]; exact a1) ((cE n _).trans a3.2) (norm_nonneg _) (by positivity))
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul X1 ((cE n _).trans (by rw [norm_sub_rev]; exact a2)) (norm_nonneg _) (by positivity))
  rw [dist_eq_norm] at h2 a4 ⊢
  calc ‖inner ℂ (x n) (E n (y n)) - c‖ = ‖(inner ℂ (x n) (E n (y n)) - inner ℂ X (E n Y)) + (inner ℂ X (E n Y) - G t) + (G t - c)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

end RealTime.Lat
