import FixedCoupling.RgSob4

/-!
Counterexample to Lemma 1 of `notes/t2_t4_norms.md` (submultiplicativity) for the norm (2.10) of [P] = arXiv 2511.03495 as
it is quoted in the note: the test functions are functions `f(x₁, …, xₙ)` of `n` sites, and the *total* number of
differences is at most `p`.

* `sob_Ball h R p n f` says `‖f‖ ≤ 1`: `R^q |D^m f| ≤ hⁿ` for all products `D^m` of `q ≤ p` differences, in any variables.
* `sob_TP` is the norm of `F`: `∑ₙ (1/n!) sup_f |⟨DⁿF(φ), f⟩|`, where `⟨DⁿF(φ), f⟩` is the sum over the sites of the
  partial derivatives times `f`. (The dual norm with one family `(fₙ)` of test functions gives the same sum.)
* `sob_total_false`: on every torus of side `M > 2p + 1`, for `R ≥ 1`, `p ≥ 1`, there are linear `F₁`, `F₂` of norm at most 1 at
  zero field with `‖F₁F₂‖ ≥ R^p / 2^(p-1)`. For `p = 1` this is the bound `R` of the note. For `R ≥ 2` it is larger than 1, so
  the norm is not submultiplicative (`sob_total_not_mul`), and no constant independent of `R` repairs this.

Difference: any `p ≥ 1` and any dimension; the note writes `p = 1` out. The definition (2.10) was taken from the note; [P]
itself was not consulted.
-/

open scoped NNReal ENNReal ContDiff
open Finset
local notation:10000 n "!" => Nat.factorial n

namespace Rg

variable {d M : ℕ}

/-- The step `± eᵢ` on the torus. -/
def sob_stT (M : ℕ) (e : Fin d × Bool) : norm_Site d M := Pi.single e.1 (if e.2 then 1 else -1)

/-- A difference in the variable `s.1` of a function of `n` sites. -/
def sob_dv {n : ℕ} (s : Fin n × (Fin d × Bool)) (f : (Fin n → norm_Site d M) → ℝ) : (Fin n → norm_Site d M) → ℝ :=
  fun x => f (Function.update x s.1 (x s.1 + sob_stT M s.2)) - f x

/-- A product of differences. -/
def sob_DV {n : ℕ} : List (Fin n × (Fin d × Bool)) → ((Fin n → norm_Site d M) → ℝ) → (Fin n → norm_Site d M) → ℝ
  | [], f => f
  | s :: l, f => sob_dv s (sob_DV l f)

/-- The unit ball of the test functions, total number of differences at most `p`. -/
def sob_Ball (h R : ℝ) (p : ℕ) {n : ℕ} (f : (Fin n → norm_Site d M) → ℝ) : Prop :=
  ∀ l : List (Fin n × (Fin d × Bool)), l.length ≤ p → ∀ x, R ^ l.length * |sob_DV l f x| ≤ h ^ n

variable [NeZero M]

/-- The pairing `⟨DⁿF(φ), f⟩`. -/
noncomputable def sob_pair (F : (norm_Site d M → ℝ) → ℝ) (φ : norm_Site d M → ℝ) {n : ℕ} (f : (Fin n → norm_Site d M) → ℝ) : ℝ := by
  classical exact ∑ x, f x * iteratedFDeriv ℝ n F φ fun i => Pi.single (x i) 1

/-- The norm with test functions of `n` variables. -/
noncomputable def sob_TP (h R : ℝ) (p : ℕ) (F : (norm_Site d M → ℝ) → ℝ) (φ : norm_Site d M → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (n ! : ℝ≥0∞)⁻¹ * ⨆ f : (Fin n → norm_Site d M) → ℝ, ⨆ _ : sob_Ball h R p f, ‖sob_pair F φ f‖ₑ

omit [NeZero M] in
theorem sob_DV_range {n : ℕ} {f : (Fin n → norm_Site d M) → ℝ} {c : ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ c)
    (l : List (Fin n × (Fin d × Bool))) (x : Fin n → norm_Site d M) : |sob_DV l f x| ≤ 2 ^ (l.length - 1) * c := by
  match l with
  | [] => simpa [sob_DV, abs_of_nonneg (h0 x)] using h1 x
  | [s] =>
    simp only [sob_DV, sob_dv, List.length_singleton, Nat.sub_self, pow_zero, one_mul]
    rw [abs_le]
    constructor <;> linarith [h0 x, h1 x, h0 (Function.update x s.1 (x s.1 + sob_stT M s.2)),
      h1 (Function.update x s.1 (x s.1 + sob_stT M s.2))]
  | s :: s' :: l =>
    have h2 := sob_DV_range h0 h1 (s' :: l)
    rw [sob_DV, sob_dv]
    refine (abs_sub _ _).trans ((add_le_add (h2 _) (h2 _)).trans (le_of_eq ?_))
    simp only [List.length_cons, Nat.add_sub_cancel]; ring

/-- The `q`-th forward difference in direction `i`. -/
noncomputable def sob_fw (i : Fin d) (q : ℕ) : (norm_Site d M → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ) :=
  (norm_diff (i, true) : Module.End ℝ (norm_Site d M → ℝ)) ^ q

omit [NeZero M] in
theorem sob_fw_succ (i : Fin d) (q : ℕ) (g : norm_Site d M → ℝ) :
    sob_fw i (q + 1) g = sob_fw i q (norm_diff (i, true) g) := by
  rw [sob_fw, pow_succ]; rfl

omit [NeZero M] in
theorem sob_fw_succ' (i : Fin d) (q : ℕ) (g : norm_Site d M → ℝ) :
    sob_fw i (q + 1) g = norm_diff (i, true) (sob_fw i q g) := by
  rw [sob_fw, pow_succ']; rfl

/-- If `g` vanishes at `x, …, x + (q-1) e`, the `q`-th difference at `x` is `g(x + q e)`. -/
theorem sob_fw_top (i : Fin d) (q : ℕ) (x : norm_Site d M) : ∀ g : norm_Site d M → ℝ,
    (∀ k < q, g (x + Pi.single i (k : ZMod M)) = 0) → sob_fw i q g x = g (x + Pi.single i (q : ZMod M)) := by
  induction q with
  | zero => intro g _; simp [sob_fw]
  | succ q ih =>
    intro g hg
    have e : ∀ k : ℕ, norm_diff (i, true) g (x + Pi.single i (k : ZMod M))
        = g (x + Pi.single i ((k + 1 : ℕ) : ZMod M)) - g (x + Pi.single i (k : ZMod M)) := fun k => by
      rw [sob_diff_ap, add_assoc, ← Pi.single_add]; push_cast; rfl
    rw [sob_fw_succ, ih _ fun k hk => by rw [e, hg _ (by omega), hg _ (by omega), sub_zero], e,
      hg q (by omega), sub_zero]

/-- `φ ↦ c D^p φ(x)`. -/
noncomputable def sob_lam (c : ℝ) (i : Fin d) (p : ℕ) (x : norm_Site d M) : (norm_Site d M → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (c • (LinearMap.proj x ∘ₗ sob_fw i p))

theorem sob_lam_apply (c : ℝ) (i : Fin d) (p : ℕ) (x : norm_Site d M) (φ : norm_Site d M → ℝ) :
    sob_lam c i p x φ = c * sob_fw i p φ x := rfl

theorem sob_DV_one (i : Fin d) (q : ℕ) (f : (Fin 1 → norm_Site d M) → ℝ) (u : norm_Site d M) :
    sob_DV (List.replicate q (0, (i, true))) f (fun _ => u) = sob_fw i q (fun v => f fun _ => v) u := by
  induction q generalizing u with
  | zero => simp [sob_DV, sob_fw]
  | succ q ih =>
    rw [List.replicate_succ, sob_DV, sob_dv, sob_fw_succ', sob_diff_ap, ← ih, ← ih]
    congr 2
    funext k
    rw [Subsingleton.elim k 0]; simp [sob_stT]

/-- A linear functional has norm at most 1 at zero field if its pairing is bounded. -/
theorem sob_TP_lam {h R : ℝ} (hh : 0 < h) (hR : 0 < R) {p : ℕ} (i : Fin d) (x : norm_Site d M) :
    sob_TP h R p (sob_lam (h⁻¹ * R ^ p) i p x) 0 ≤ 1 := by
  classical
  set Λ := sob_lam (h⁻¹ * R ^ p) i p x with hΛ
  have hfd : fderiv ℝ Λ = fun _ => Λ := funext fun φ => Λ.fderiv
  have h2 : ∀ ψ, iteratedFDeriv ℝ 2 Λ ψ = 0 := fun ψ => by
    ext m; rw [iteratedFDeriv_two_apply, hfd]; simp
  rw [sob_TP, tsum_eq_single 1]
  · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    refine iSup₂_le fun f hf => ?_
    have h3 : sob_pair Λ 0 f = Λ fun v => f fun _ => v := by
      rw [sob_pair]
      simp only [iteratedFDeriv_one_apply, hfd]
      rw [← (Equiv.funUnique (Fin 1) (norm_Site d M)).symm.sum_comp]
      have e : (fun v => f fun _ => v) = ∑ v : norm_Site d M, (f fun _ => v) • (Pi.single v 1 : norm_Site d M → ℝ) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    have h4 := hf (List.replicate p (0, (i, true))) (by simp) (fun _ => x)
    rw [List.length_replicate, sob_DV_one, pow_one] at h4
    rw [h3, hΛ, sob_lam_apply, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (by positivity : 0 < h⁻¹ * R ^ p),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, inv_mul_le_iff₀ hh, mul_one]; exact h4
  · intro n hn
    have h0 : ∀ f : (Fin n → norm_Site d M) → ℝ, sob_pair Λ 0 f = 0 := by
      intro f
      rw [sob_pair]
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 0 := by omega
        subst this; simp
      · rw [norm_deriv_zero h2 n h 0]; simp
    simp [h0]

/-- **Counterexample to Lemma 1** for the norm with a bound on the total number of differences. -/
theorem sob_total_false {p : ℕ} (hp : 1 ≤ p) (hM : 2 * p + 1 < M) {h R : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (i : Fin d) :
    ∃ F₁ F₂ : (norm_Site d M → ℝ) →L[ℝ] ℝ, sob_TP h R p F₁ 0 ≤ 1 ∧ sob_TP h R p F₂ 0 ≤ 1 ∧
      ENNReal.ofReal (R ^ p / 2 ^ (p - 1)) ≤ sob_TP h R p (fun φ => F₁ φ * F₂ φ) 0 := by
  classical
  have hR0 : 0 < R := by linarith
  set x : norm_Site d M := 0 with hx
  set y : norm_Site d M := Pi.single i ((p + 1 : ℕ) : ZMod M) with hy
  set x' : norm_Site d M := x + Pi.single i (p : ZMod M) with hx'
  set y' : norm_Site d M := y + Pi.single i (p : ZMod M) with hy'
  set c := h⁻¹ * R ^ p with hc
  set F₁ := sob_lam c i p x with hF1
  set F₂ := sob_lam c i p y with hF2
  refine ⟨F₁, F₂, sob_TP_lam hh hR0 i x, sob_TP_lam hh hR0 i y, ?_⟩
  -- the sites are different
  have hne : ∀ a b : ℕ, a < M → b < M → a ≠ b → (Pi.single i (a : ZMod M) : norm_Site d M) ≠ Pi.single i (b : ZMod M) := by
    intro a b ha hb hab h
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_same] at this
    have h2 := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    exact hab h2
  have hyk : ∀ k : ℕ, y + Pi.single i (k : ZMod M) = Pi.single i ((p + 1 + k : ℕ) : ZMod M) := fun k => by
    rw [hy, ← Pi.single_add]; push_cast; rfl
  have hxk : ∀ k : ℕ, x + Pi.single i (k : ZMod M) = Pi.single i (k : ZMod M) := fun k => zero_add _
  have hxy : x' ≠ y' := by
    rw [hx', hy', hxk, hyk]; exact hne _ _ (by omega) (by omega) (by omega)
  have a11 : F₁ (Pi.single x' 1) = c := by
    rw [hF1, sob_lam_apply, sob_fw_top i p x _ fun k hk => ?_, ← hx', Pi.single_eq_same, mul_one]
    rw [Pi.single_eq_of_ne]
    rw [hx', hxk, hxk]; exact hne _ _ (by omega) (by omega) (by omega)
  have a22 : F₂ (Pi.single y' 1) = c := by
    rw [hF2, sob_lam_apply, sob_fw_top i p y _ fun k hk => ?_, ← hy', Pi.single_eq_same, mul_one]
    rw [Pi.single_eq_of_ne]
    rw [hy', hyk, hyk]; exact hne _ _ (by omega) (by omega) (by omega)
  have a12 : F₁ (Pi.single y' 1) = 0 := by
    rw [hF1, sob_lam_apply, sob_fw_top i p x _ fun k hk => ?_, ← hx', Pi.single_eq_of_ne hxy, mul_zero]
    rw [Pi.single_eq_of_ne]
    rw [hy', hxk, hyk]; exact hne _ _ (by omega) (by omega) (by omega)
  have a21 : F₂ (Pi.single x' 1) = 0 := by
    rw [hF2, sob_lam_apply, sob_fw_top i p y _ fun k hk => ?_, ← hy', Pi.single_eq_of_ne hxy.symm, mul_zero]
    rw [Pi.single_eq_of_ne]
    rw [hx', hxk, hyk]; exact hne _ _ (by omega) (by omega) (by omega)
  -- the second derivative
  have hd1 : fderiv ℝ (fun φ => F₁ φ * F₂ φ) = fun φ => F₁ φ • F₂ + F₂ φ • F₁ := funext fun φ =>
    (F₁.hasFDerivAt.mul F₂.hasFDerivAt).fderiv
  have hd2 : ∀ m : Fin 2 → norm_Site d M → ℝ, iteratedFDeriv ℝ 2 (fun φ => F₁ φ * F₂ φ) 0 m
      = F₁ (m 0) * F₂ (m 1) + F₂ (m 0) * F₁ (m 1) := by
    intro m
    rw [iteratedFDeriv_two_apply, hd1]
    have h1 : HasFDerivAt (fun φ => F₁ φ • F₂ + F₂ φ • F₁) (F₁.smulRight F₂ + F₂.smulRight F₁) 0 :=
      (F₁.hasFDerivAt.smul_const F₂).add (F₂.hasFDerivAt.smul_const F₁)
    rw [h1.fderiv]; simp
  -- the test function
  set c₂ := h ^ 2 * (R ^ p)⁻¹ * (2 ^ (p - 1))⁻¹ with hc2
  have hc20 : 0 ≤ c₂ := by positivity
  set zx : Fin 2 → norm_Site d M := ![x', y'] with hzx
  set zy : Fin 2 → norm_Site d M := ![y', x'] with hzy
  have hz : zx ≠ zy := fun h => hxy (by simpa [hzx, hzy] using congrFun h 0)
  set f : (Fin 2 → norm_Site d M) → ℝ := fun z => if z = zx ∨ z = zy then c₂ else 0 with hf
  have hball : sob_Ball h R p f := by
    intro l hl z
    have h1 := sob_DV_range (f := f) (c := c₂) (fun x => by simp only [hf]; split_ifs <;> [exact hc20; exact le_rfl])
      (fun x => by simp only [hf]; split_ifs <;> [exact le_rfl; exact hc20]) l z
    calc R ^ l.length * |sob_DV l f z| ≤ R ^ l.length * (2 ^ (l.length - 1) * c₂) := by gcongr
      _ ≤ R ^ p * (2 ^ (p - 1) * c₂) := by
          gcongr
          norm_num
      _ = h ^ 2 := by rw [hc2]; field_simp
  have hpair : sob_pair (fun φ => F₁ φ * F₂ φ) 0 f = 2 * (c₂ * c ^ 2) := by
    rw [sob_pair]
    simp only [hd2]
    have e1 : ∀ z, f z * (F₁ (Pi.single (z 0) 1) * F₂ (Pi.single (z 1) 1) + F₂ (Pi.single (z 0) 1) * F₁ (Pi.single (z 1) 1))
        = (if z = zx then c₂ * c ^ 2 else 0) + if z = zy then c₂ * c ^ 2 else 0 := by
      intro z
      by_cases h1 : z = zx
      · have h2 : z ≠ zy := fun h => hz (h1.symm.trans h)
        simp only [hf, h1, true_or, ite_true, hz, ite_false, add_zero]
        simp only [hzx, Matrix.cons_val_zero, Matrix.cons_val_one, a11, a22, a12, a21]; ring
      · by_cases h2 : z = zy
        · simp only [hf, h2, or_true, ite_true, hz.symm, ite_false, zero_add]
          simp only [hzy, Matrix.cons_val_zero, Matrix.cons_val_one, a11, a22, a12, a21]; ring
        · simp [hf, h1, h2]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  refine le_trans ?_ (le_tsum (α := ℝ≥0∞) _ 2)
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le f hball le_rfl) _)
  rw [hpair, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
  have h2 : ((2 ! : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal 2 = 1 := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [h2, one_mul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hc2, hc]; field_simp

/-- The norm is not submultiplicative if the side of the blocks is at least 2. -/
theorem sob_total_not_mul {p : ℕ} (hp : 1 ≤ p) (hM : 2 * p + 1 < M) {h R : ℝ} (hh : 0 < h) (hR : 2 ≤ R) (i : Fin d) :
    ¬ ∀ F₁ F₂ : (norm_Site d M → ℝ) → ℝ, ContDiff ℝ ∞ F₁ → ContDiff ℝ ∞ F₂ →
      sob_TP h R p (fun φ => F₁ φ * F₂ φ) 0 ≤ sob_TP h R p F₁ 0 * sob_TP h R p F₂ 0 := by
  intro H
  obtain ⟨F₁, F₂, h1, h2, h3⟩ := sob_total_false hp hM hh (by linarith : 1 ≤ R) i
  have h4 := (h3.trans (H F₁ F₂ F₁.contDiff F₂.contDiff)).trans (mul_le_mul' h1 h2)
  rw [mul_one, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, div_le_one (by positivity)] at h4
  have h5 : (2 : ℝ) ^ p ≤ R ^ p := by gcongr
  have h6 : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have h7 : (0 : ℝ) < 2 ^ (p - 1) := by positivity
  linarith

end Rg
