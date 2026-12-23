module

public import DSTriviality.UrsellCur

/-!
# Monotonicity of the four-point Ursell function in the couplings

`ursell_mono`: for the Ising model on a finite graph with couplings `0 ≤ K' ≤ K`, and any four spins, equal or not,
`-U₄(K') ≤ -U₄(K)`.  This is Theorem 1 of Camia, Jiang and Newman (arXiv:2207.12247; corrected proof arXiv:2611.09151) for the four-point function.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The correlation as a real number. -/
noncomputable def rc (K : Sym2 S → ℝ≥0) (A : S → ZMod 2) : ℝ := (cr K A).toReal

/-- `-U₄`. -/
noncomputable def ur (K : Sym2 S → ℝ≥0) (a b c d : S) : ℝ :=
  rc K (dl a + dl b) * rc K (dl c + dl d) + rc K (dl a + dl c) * rc K (dl b + dl d) + rc K (dl a + dl d) * rc K (dl b + dl c) - rc K (dl a + dl b + (dl c + dl d))

lemma rc_zero (K : Sym2 S → ℝ≥0) : rc K 0 = 1 := by unfold rc; rw [cr_zero, ENNReal.toReal_one]

lemma ep_real (K : Sym2 S → ℝ≥0) (A C : S → ZMod 2) : (ep K A C fun _ _ => 1).toReal = rc K A * rc K C := by rw [ep_one, ENNReal.toReal_mul]; rfl

lemma av_real (K : Sym2 S → ℝ≥0) (u w a b : S) : 2 * (av K u w a b).toReal = rc K (dl u + dl w) * rc K (dl a + dl b) + rc K (dl u + dl w + (dl a + dl b))
    - rc K (dl w + dl b) * rc K (dl u + dl a) - rc K (dl w + dl a) * rc K (dl u + dl b) := by
  have h := congrArg ENNReal.toReal (av_eq K u w a b)
  have t := fun A => cr_top K A
  have m := fun A B => ENNReal.mul_ne_top (t A) (t B)
  have f : av K u w a b ≠ ∞ := ep_top K fun _ _ => by split_ifs <;> simp
  rw [ENNReal.toReal_add (m _ _) (t _), ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨m _ _, m _ _⟩) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top f), ENNReal.toReal_add (m _ _) (m _ _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  unfold rc
  linarith

/-- `six_le` for real numbers. -/
lemma six_real (K : Sym2 S → ℝ≥0) (u w a b c d : S) :
    rc K (dl u + dl w) * rc K (dl a + dl b + (dl c + dl d)) + rc K (dl u + dl w + (dl a + dl b)) * rc K (dl c + dl d) + rc K (dl u + dl w + (dl a + dl c)) * rc K (dl b + dl d)
        + rc K (dl u + dl w + (dl a + dl d)) * rc K (dl b + dl c) + rc K (dl u + dl w + (dl b + dl c)) * rc K (dl a + dl d) + rc K (dl u + dl w + (dl b + dl d)) * rc K (dl a + dl c)
        + rc K (dl u + dl w + (dl c + dl d)) * rc K (dl a + dl b) + rc K (dl u + dl w + (dl a + dl b + (dl c + dl d)))
      ≤ rc K (dl u + dl a) * rc K (dl w + dl b + (dl c + dl d)) + rc K (dl u + dl b) * rc K (dl w + dl a + (dl c + dl d)) + rc K (dl u + dl c) * rc K (dl w + dl a + (dl b + dl d))
        + rc K (dl u + dl d) * rc K (dl w + dl a + (dl b + dl c)) + rc K (dl u + dl b + (dl c + dl d)) * rc K (dl w + dl a) + rc K (dl u + dl a + (dl c + dl d)) * rc K (dl w + dl b)
        + rc K (dl u + dl a + (dl b + dl d)) * rc K (dl w + dl c) + rc K (dl u + dl a + (dl b + dl c)) * rc K (dl w + dl d)
        + 4 * ((av K u w a b).toReal * rc K (dl c + dl d) + (av K u w a c).toReal * rc K (dl b + dl d) + (av K u w a d).toReal * rc K (dl b + dl c)) := by
  have f : ∀ a b, av K u w a b ≠ ∞ := fun a b => ep_top K fun _ _ => by split_ifs <;> simp
  obtain ⟨q, hq⟩ : ∃ q : (S → ZMod 2) → ℝ≥0, ∀ A, cr K A = q A := ⟨fun A => (cr K A).toNNReal, fun A => (ENNReal.coe_toNNReal (cr_top K A)).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : S → ℝ≥0, ∀ x, av K u w a x = p x := ⟨fun x => (av K u w a x).toNNReal, fun x => (ENNReal.coe_toNNReal (f a x)).symm⟩
  have q0 : q 0 = 1 := by have := hq 0; rw [cr_zero] at this; exact_mod_cast this.symm
  have h := six_le K u w a b c d
  unfold PP QQ at h
  simp only [ep_one, hq, hp, q0, ENNReal.coe_one, mul_one] at h
  unfold rc
  simp only [hq, hp, ENNReal.coe_toReal]
  exact_mod_cast h

/-! ### The derivative in the couplings -/

/-- `∑_σ σ_A exp(∑ k_e σ_e)` for real couplings. -/
noncomputable def Ir (k : Sym2 S → ℝ) (A : S → ZMod 2) : ℝ := ∑ s : S → ZMod 2, chi A s * Real.exp (∑ e, k e * chi (inc e) s)

lemma Ir_pos (k : Sym2 S → ℝ) : 0 < Ir k 0 := by
  unfold Ir
  refine sum_pos (fun s _ => ?_) univ_nonempty
  have : chi (0 : S → ZMod 2) s = 1 := by simp [chi, sg]
  rw [this, one_mul]; exact Real.exp_pos _

lemma rc_Ir (K : Sym2 S → ℝ≥0) (A : S → ZMod 2) : rc K A = Ir (fun e => K e) A / Ir (fun e => K e) 0 := by
  have e : ∀ A, Ir (fun e => (K e : ℝ)) A = isum inc K ∅ A := fun A => by
    unfold Ir isum
    refine sum_congr rfl fun s _ => ?_
    rw [Real.exp_sum, compl_empty]
  have p := Ir_pos fun e => (K e : ℝ)
  rw [e] at p
  unfold rc cr
  rw [(ising_eq inc K ∅ A).2, (ising_eq inc K ∅ 0).2, ENNReal.toReal_div, ENNReal.toReal_ofReal (div_nonneg (ising_eq inc K ∅ A).1 (by positivity)), ENNReal.toReal_ofReal (div_nonneg p.le (by positivity)), e, e,
    div_div_div_cancel_right₀ (by positivity)]

lemma Ir_deriv (k d : Sym2 S → ℝ) (A : S → ZMod 2) (t : ℝ) : HasDerivAt (fun t => Ir (fun e => k e + t * d e) A) (∑ e, d e * Ir (fun e => k e + t * d e) (A + inc e)) t := by
  have h : ∀ s : S → ZMod 2, HasDerivAt (fun t => chi A s * Real.exp (∑ e, (k e + t * d e) * chi (inc e) s))
      (chi A s * (Real.exp (∑ e, (k e + t * d e) * chi (inc e) s) * ∑ e, d e * chi (inc e) s)) t := fun s => by
    refine (HasDerivAt.exp ?_).const_mul _
    refine HasDerivAt.fun_sum fun e _ => ?_
    have := (((hasDerivAt_id t).mul_const (d e)).const_add (k e)).mul_const (chi (inc e) s)
    simpa using this
  have := HasDerivAt.fun_sum (u := univ) fun s (_ : s ∈ univ) => h s
  refine HasDerivAt.congr_deriv (f := fun t => Ir (fun e => k e + t * d e) A) this ?_
  unfold Ir
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun e _ => ?_
  rw [chi_add]; ring

/-- The correlation for real couplings, and its derivative. -/
lemma cor_deriv (k d : Sym2 S → ℝ) (A : S → ZMod 2) (t : ℝ) : HasDerivAt (fun t => Ir (fun e => k e + t * d e) A / Ir (fun e => k e + t * d e) 0)
    (∑ e, d e * (Ir (fun e => k e + t * d e) (A + inc e) / Ir (fun e => k e + t * d e) 0
      - Ir (fun e => k e + t * d e) A / Ir (fun e => k e + t * d e) 0 * (Ir (fun e => k e + t * d e) (inc e) / Ir (fun e => k e + t * d e) 0))) t := by
  have p := (Ir_pos fun e => k e + t * d e).ne'
  convert (Ir_deriv k d A t).div (Ir_deriv k d 0 t) p using 1
  simp only [zero_add]
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun e _ => ?_
  field_simp

/-- The derivative of `-U₄` in the coupling of `u` and `v` is not negative. -/
lemma six_nonneg (K : Sym2 S → ℝ≥0) (u v w b c d : S) :
    0 ≤ (rc K (dl w + dl b + (dl u + dl v)) - rc K (dl w + dl b) * rc K (dl u + dl v)) * rc K (dl c + dl d) + rc K (dl w + dl b) * (rc K (dl c + dl d + (dl u + dl v)) - rc K (dl c + dl d) * rc K (dl u + dl v))
      + ((rc K (dl w + dl c + (dl u + dl v)) - rc K (dl w + dl c) * rc K (dl u + dl v)) * rc K (dl b + dl d) + rc K (dl w + dl c) * (rc K (dl b + dl d + (dl u + dl v)) - rc K (dl b + dl d) * rc K (dl u + dl v)))
      + ((rc K (dl w + dl d + (dl u + dl v)) - rc K (dl w + dl d) * rc K (dl u + dl v)) * rc K (dl b + dl c) + rc K (dl w + dl d) * (rc K (dl b + dl c + (dl u + dl v)) - rc K (dl b + dl c) * rc K (dl u + dl v)))
      - (rc K (dl w + dl b + (dl c + dl d) + (dl u + dl v)) - rc K (dl w + dl b + (dl c + dl d)) * rc K (dl u + dl v)) := by
  have h1 := six_real K u w v b c d
  have h2 := six_real K v w u b c d
  have a1 := av_real K u w v b
  have a2 := av_real K u w v c
  have a3 := av_real K u w v d
  have b1 := av_real K v w u b
  have b2 := av_real K v w u c
  have b3 := av_real K v w u d
  -- one normal form for all sources
  rw [show (dl v + dl u : S → ZMod 2) = dl u + dl v from add_comm _ _] at h2 b1 b2 b3
  rw [show (dl w + dl b + (dl u + dl v) : S → ZMod 2) = dl u + dl w + (dl v + dl b) by srcs u w v b c d, show (dl w + dl c + (dl u + dl v) : S → ZMod 2) = dl u + dl w + (dl v + dl c) by srcs u w v b c d,
    show (dl w + dl d + (dl u + dl v) : S → ZMod 2) = dl u + dl w + (dl v + dl d) by srcs u w v b c d, show (dl c + dl d + (dl u + dl v) : S → ZMod 2) = dl u + dl v + (dl c + dl d) by srcs u w v b c d,
    show (dl b + dl d + (dl u + dl v) : S → ZMod 2) = dl u + dl v + (dl b + dl d) by srcs u w v b c d, show (dl b + dl c + (dl u + dl v) : S → ZMod 2) = dl u + dl v + (dl b + dl c) by srcs u w v b c d,
    show (dl w + dl b + (dl c + dl d) + (dl u + dl v) : S → ZMod 2) = dl u + dl w + (dl v + dl b + (dl c + dl d)) by srcs u w v b c d]
  rw [show (dl v + dl w + (dl u + dl b + (dl c + dl d)) : S → ZMod 2) = dl u + dl w + (dl v + dl b + (dl c + dl d)) by srcs u w v b c d,
    show (dl v + dl w + (dl u + dl b) : S → ZMod 2) = dl u + dl w + (dl v + dl b) by srcs u w v b c d, show (dl v + dl w + (dl u + dl c) : S → ZMod 2) = dl u + dl w + (dl v + dl c) by srcs u w v b c d,
    show (dl v + dl w + (dl u + dl d) : S → ZMod 2) = dl u + dl w + (dl v + dl d) by srcs u w v b c d] at h2
  rw [show (dl v + dl w + (dl u + dl b) : S → ZMod 2) = dl u + dl w + (dl v + dl b) by srcs u w v b c d] at b1
  rw [show (dl v + dl w + (dl u + dl c) : S → ZMod 2) = dl u + dl w + (dl v + dl c) by srcs u w v b c d] at b2
  rw [show (dl v + dl w + (dl u + dl d) : S → ZMod 2) = dl u + dl w + (dl v + dl d) by srcs u w v b c d] at b3
  simp only [show (dl v + dl w : S → ZMod 2) = dl w + dl v from add_comm _ _, show (dl u + dl w : S → ZMod 2) = dl w + dl u from add_comm _ _] at *
  have c1 := congrArg (· * rc K (dl c + dl d)) a1
  have c2 := congrArg (· * rc K (dl b + dl d)) a2
  have c3 := congrArg (· * rc K (dl b + dl c)) a3
  have d1 := congrArg (· * rc K (dl c + dl d)) b1
  have d2 := congrArg (· * rc K (dl b + dl d)) b2
  have d3 := congrArg (· * rc K (dl b + dl c)) b3
  linarith

/-- **Monotonicity of `-U₄` in the couplings** (Camia, Jiang and Newman), for any four spins, equal or not. -/
theorem ursell_mono {K' K : Sym2 S → ℝ≥0} (h : ∀ e, K' e ≤ K e) (a b c d : S) : ur K' a b c d ≤ ur K a b c d := by
  set k : Sym2 S → ℝ := fun e => K' e
  set δ : Sym2 S → ℝ := fun e => K e - K' e
  have δ0 : ∀ e, 0 ≤ δ e := fun e => sub_nonneg.2 (NNReal.coe_le_coe.2 (h e))
  set co : (S → ZMod 2) → ℝ → ℝ := fun A t => Ir (fun e => k e + t * δ e) A / Ir (fun e => k e + t * δ e) 0 with hco
  have D := fun A t => cor_deriv k δ A t
  set F : ℝ → ℝ := fun t => co (dl a + dl b) t * co (dl c + dl d) t + co (dl a + dl c) t * co (dl b + dl d) t + co (dl a + dl d) t * co (dl b + dl c) t - co (dl a + dl b + (dl c + dl d)) t with hF
  have m : MonotoneOn F (Set.Icc 0 1) := by
    have DF := fun t => ((((D (dl a + dl b) t).mul (D (dl c + dl d) t)).add ((D (dl a + dl c) t).mul (D (dl b + dl d) t))).add ((D (dl a + dl d) t).mul (D (dl b + dl c) t))).sub (D (dl a + dl b + (dl c + dl d)) t)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => (DF t).continuousAt.continuousWithinAt) (fun t _ => (DF t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have e := (DF t).deriv
    change deriv F t = _ at e
    rw [e]
    set Kt : Sym2 S → ℝ≥0 := fun e => ⟨k e + t * δ e, add_nonneg (NNReal.coe_nonneg _) (mul_nonneg ht.1.le (δ0 e))⟩ with hKt
    have r : ∀ A, Ir (fun e => k e + t * δ e) A / Ir (fun e => k e + t * δ e) 0 = rc Kt A := fun A => (rc_Ir Kt A).symm
    simp only [r]
    rw [sum_mul, mul_sum, sum_mul, mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_nonneg fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have q := mul_nonneg (δ0 s(u, v)) (six_nonneg Kt u v a b c d)
      rw [inc_mk]
      refine q.trans (le_of_eq ?_)
      ring
  have z : ∀ A, co A 0 = rc K' A := fun A => by simp only [hco, rc_Ir, zero_mul, add_zero, k]
  have o : ∀ A, co A 1 = rc K A := fun A => by simp only [hco, rc_Ir, one_mul, k, δ, add_sub_cancel]
  have := m (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hF, z, o] at this
  exact this

end DSTriviality.Current
