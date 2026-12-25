module

public import DSTriviality.UrsStar

/-!
# Power series with nonnegative coefficients

Preparations: let `L J v = -∂_v log Ph J`, a power series in `z` with polynomials in the source variables as coefficients.  Its coefficients are the numbers `(-1)^(k-1) U_{2k}`, up to positive factors.
In `UrsMono` we show that they are not negative (Shlosman), and that they increase with the couplings (Camia, Jiang, Newman).  Here is the algebra.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

local notation "Rr" => PowerSeries (MvPolynomial V ℂ)

/-! ### Nonnegative coefficients -/

/-- All coefficients of the polynomial are nonnegative real numbers. -/
def Nn0 (p : MvPolynomial V ℂ) : Prop := ∀ m, 0 ≤ p.coeff m

/-- The coefficients up to the degree `n` are not negative. -/
def Tn (n : ℕ) (f : Rr) : Prop := ∀ k ≤ n, Nn0 (PowerSeries.coeff k f)

lemma Nn0.zero : Nn0 (0 : MvPolynomial V ℂ) := fun m => by simp
lemma Nn0.add {p q : MvPolynomial V ℂ} (hp : Nn0 p) (hq : Nn0 q) : Nn0 (p + q) := fun m => by rw [MvPolynomial.coeff_add]; exact add_nonneg (hp m) (hq m)
lemma Nn0.mul {p q : MvPolynomial V ℂ} (hp : Nn0 p) (hq : Nn0 q) : Nn0 (p * q) := fun m => by rw [MvPolynomial.coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
lemma Nn0.sum {α : Type*} (t : Finset α) {p : α → MvPolynomial V ℂ} (h : ∀ a ∈ t, Nn0 (p a)) : Nn0 (∑ a ∈ t, p a) := fun m => by rw [MvPolynomial.coeff_sum]; exact sum_nonneg fun a ha => h a ha m
lemma Nn0.C {a : ℝ} (h : 0 ≤ a) : Nn0 (MvPolynomial.C (a : ℂ) : MvPolynomial V ℂ) := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> [exact Complex.zero_le_real.2 h; exact le_rfl]
lemma Nn0.pd {p : MvPolynomial V ℂ} (h : Nn0 p) (v : V) : Nn0 (MvPolynomial.pderiv v p) := fun m => by
  rw [MvPolynomial.coeff_pderiv]
  refine mul_nonneg (h _) ?_
  have : (0 : ℂ) ≤ ((m v + 1 : ℕ) : ℂ) := Nat.cast_nonneg _
  simpa using this

/-- From the derivatives to the polynomial. -/
lemma Nn0.of_pd {p : MvPolynomial V ℂ} (h0 : 0 ≤ MvPolynomial.constantCoeff p) (h : ∀ v, Nn0 (MvPolynomial.pderiv v p)) : Nn0 p := fun m => by
  by_cases hm : m = 0
  · subst hm; exact h0
  · obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by by_contra k; push Not at k; exact hm (Finsupp.ext k)
    have k := h v (m - Finsupp.single v 1)
    rw [MvPolynomial.coeff_pderiv] at k
    have e : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext x; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hx : v = x
      · subst hx; simp; omega
      · simp [Finsupp.single_eq_of_ne (Ne.symm hx)]
    rw [e] at k
    generalize (m - Finsupp.single v 1 : V →₀ ℕ) v = j at k
    have q : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have q' : ((j : ℂ) + 1) = ((((j + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [q'] at k
    have := mul_nonneg k (Complex.zero_le_real.2 (inv_nonneg.2 q.le))
    rwa [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ q.ne', Complex.ofReal_one, mul_one] at this

lemma Tn.mono {n k : ℕ} (h : k ≤ n) {f : Rr} (hf : Tn n f) : Tn k f := fun j hj => hf j (hj.trans h)
lemma Tn.zero (n : ℕ) : Tn n (0 : Rr) := fun k _ => by rw [map_zero]; exact .zero
lemma Tn.add {n : ℕ} {f g : Rr} (hf : Tn n f) (hg : Tn n g) : Tn n (f + g) := fun k hk => by rw [map_add]; exact (hf k hk).add (hg k hk)
lemma Tn.mul {n : ℕ} {f g : Rr} (hf : Tn n f) (hg : Tn n g) : Tn n (f * g) := fun k hk => by
  rw [PowerSeries.coeff_mul]
  exact .sum _ fun x hx => by have := mem_antidiagonal.1 hx; exact (hf _ (by omega)).mul (hg _ (by omega))
lemma Tn.sum {n : ℕ} {α : Type*} (t : Finset α) {f : α → Rr} (h : ∀ a ∈ t, Tn n (f a)) : Tn n (∑ a ∈ t, f a) := fun k hk => by
  rw [map_sum]; exact .sum _ fun a ha => h a ha k hk

lemma coeff_kk (a : ℂ) (f : Rr) (n : ℕ) : PowerSeries.coeff n (kk a * f) = MvPolynomial.C a * PowerSeries.coeff n f := PowerSeries.coeff_C_mul _ _ _

lemma Tn.kk {n : ℕ} {f : Rr} (hf : Tn n f) {a : ℝ} (h : 0 ≤ a) : Tn n (kk (a : ℂ) * f) := fun k hk => by rw [coeff_kk]; exact (Nn0.C h).mul (hf k hk)

/-- A factor that begins with the second power gains two degrees. -/
lemma Tn.gain {n : ℕ} {f g : Rr} (hf : Tn n f) (hg : Tn (n + 2) g) (g0 : PowerSeries.coeff 0 g = 0) (g1 : PowerSeries.coeff 1 g = 0) : Tn (n + 2) (f * g) := fun k hk => by
  rw [PowerSeries.coeff_mul]
  refine .sum _ fun x hx => ?_
  have hx := mem_antidiagonal.1 hx
  by_cases h : x.2 < 2
  · have : PowerSeries.coeff x.2 g = 0 := by interval_cases x.2 <;> assumption
    rw [this, mul_zero]; exact .zero
  · exact (hf _ (by omega)).mul (hg _ (by omega))

/-! ### Derivatives in the source variables -/

/-- The derivative in the variable `X v`. -/
noncomputable def Dl0 (v : V) : Rr →ₗ[ℂ] Rr :=
  { toFun := fun f => PowerSeries.mk fun n => MvPolynomial.pderiv v (PowerSeries.coeff n f)
    map_add' := fun f g => by ext1 n; simp [PowerSeries.coeff_mk]
    map_smul' := fun a f => by
      ext1 n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, RingHom.id_apply, PowerSeries.coeff_smul, PowerSeries.coeff_mk, Derivation.map_smul] }

lemma coeff_Dl0 (v : V) (f : Rr) (n : ℕ) : PowerSeries.coeff n (Dl0 v f) = MvPolynomial.pderiv v (PowerSeries.coeff n f) := PowerSeries.coeff_mk n fun n => MvPolynomial.pderiv v (PowerSeries.coeff n f)

/-- The derivative in the variable `X v`. -/
noncomputable def Dv (v : V) : Derivation ℂ Rr Rr := Derivation.mk' (Dl0 v) fun f g => by
  ext1 n
  rw [smul_eq_mul, smul_eq_mul, coeff_Dl0, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, ← Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun x => PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 (Dl0 v f)), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_Dl0, Prod.fst_swap, Prod.snd_swap, coeff_Dl0, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma coeff_Dv (v : V) (f : Rr) (n : ℕ) : PowerSeries.coeff n (Dv v f) = MvPolynomial.pderiv v (PowerSeries.coeff n f) := coeff_Dl0 v f n

lemma Dv_kk (v : V) (a : ℂ) : Dv v (kk a : Rr) = 0 := by
  ext1 n
  rw [coeff_Dv]
  change MvPolynomial.pderiv v (PowerSeries.coeff n (PowerSeries.C (MvPolynomial.C a))) = _
  rw [PowerSeries.coeff_C]; split_ifs <;> simp

lemma Dv_mul (v : V) (f g : Rr) : Dv v (f * g) = f * Dv v g + g * Dv v f := (Dv v).leibniz f g

lemma Tn.Dv {n : ℕ} {f : Rr} (hf : Tn n f) (v : V) : Tn n (Dv v f) := fun k hk => by rw [coeff_Dv]; exact (hf k hk).pd v

/-- The value at `X = 0`. -/
noncomputable def ep : Rr →+* PowerSeries ℂ := PowerSeries.map MvPolynomial.constantCoeff

lemma coeff_ep (f : Rr) (n : ℕ) : PowerSeries.coeff n (ep f) = MvPolynomial.constantCoeff (PowerSeries.coeff n f) := PowerSeries.coeff_map _ _ _

lemma Tn.of_Dv {n : ℕ} {f : Rr} (h0 : ep f = 0) (h : ∀ v, Tn n (Urs.Dv v f)) : Tn n f := fun k hk => by
  refine .of_pd ?_ fun v => by have := h v k hk; rwa [coeff_Dv] at this
  rw [← coeff_ep, h0, map_zero]

/-- `D R = R g` with `g ≥ 0`. -/
lemma Tn.of_log {n : ℕ} {R : Rr} {g : V → Rr} (hR : ∀ v, Urs.Dv v R = R * g v) (hg : ∀ v, Tn n (g v)) (g0 : ∀ v, PowerSeries.coeff 0 (g v) = 0) (h0 : ∀ k, 0 ≤ PowerSeries.coeff k (ep R)) : Tn n R := fun k => by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  refine .of_pd (by rw [← coeff_ep]; exact h0 k) fun v => ?_
  rw [← coeff_Dv, hR, PowerSeries.coeff_mul]
  refine .sum _ fun x hx => ?_
  have hx := mem_antidiagonal.1 hx
  by_cases h : x.2 = 0
  · rw [h, g0, mul_zero]; exact .zero
  · exact (ih _ (by omega) (by omega)).mul (hg v _ (by omega))

/-- `Y = a + b H Y` with `H ≥ 0`. -/
lemma Tn.of_inv {n : ℕ} {Y H : Rr} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e : Y = Urs.kk (a : ℂ) + Urs.kk (b : ℂ) * (Y * H)) (hH : Tn n H) (H0 : PowerSeries.coeff 0 H = 0) : Tn n Y := fun k => by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rw [e, map_add, coeff_kk, PowerSeries.coeff_mul]
  refine .add ?_ ((Nn0.C b0).mul (.sum _ fun x hx => ?_))
  · change Nn0 (PowerSeries.coeff k (PowerSeries.C (MvPolynomial.C (a : ℂ))))
    rw [PowerSeries.coeff_C]; split_ifs <;> [exact .C a0; exact .zero]
  · have hx := mem_antidiagonal.1 hx
    by_cases h : x.2 = 0
    · rw [h, H0, mul_zero]; exact .zero
    · exact (ih _ (by omega) (by omega)).mul (hH _ (by omega))

/-! ### The generating functions -/

/-- `i z`. -/
noncomputable def iz : Rr := kk Complex.I * PowerSeries.X

lemma iz_sq : (iz : Rr) * iz = -(PowerSeries.X ^ 2) := by
  unfold iz
  have : (kk Complex.I : Rr) * kk Complex.I = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination (PowerSeries.X ^ 2) * this

lemma Dv_Ex (v : V) (p : MvPolynomial V ℂ) {a : ℂ} (h : MvPolynomial.pderiv v p = MvPolynomial.C a) : Dv v (Ex p) = kk a * (PowerSeries.X * Ex p) := by
  ext1 n
  rw [coeff_Dv, coeff_kk]
  unfold Ex
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Derivation.leibniz, Derivation.leibniz_pow, h]
    have e1 : ∀ q : ℚ, algebraMap ℚ (MvPolynomial V ℂ) q = MvPolynomial.C (q : ℂ) := fun q => by
      rw [IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial V ℂ)]; rfl
    rw [e1, e1, MvPolynomial.pderiv_C]
    simp only [smul_zero, zero_add, Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul]
    have e2 : (MvPolynomial.C ((1 / ((n + 1).factorial : ℚ) : ℚ) : ℂ) : MvPolynomial V ℂ) * ((n + 1 : ℕ) : MvPolynomial V ℂ) = MvPolynomial.C ((1 / (n.factorial : ℚ) : ℚ) : ℂ) := by
      rw [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ), ← map_mul]
      congr 1
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      field_simp
    rw [← e2]; ring

lemma pd_src (W : Finset V) (s : V → ZMod 2) (v : V) : MvPolynomial.pderiv v (src W s) = MvPolynomial.C (if v ∈ W then Complex.I * (sg (s v) : ℂ) else 0) := by
  unfold src
  rw [map_sum]
  simp only [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, mul_zero, add_zero, MvPolynomial.pderiv_X, smul_eq_mul]
  have : ∀ x, MvPolynomial.C (Complex.I * (sg (s x) : ℂ)) * (Pi.single v 1 : V → MvPolynomial V ℂ) x = if v = x then MvPolynomial.C (Complex.I * (sg (s x) : ℂ)) else 0 := fun x => by
    by_cases h : v = x
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  rw [sum_congr rfl fun x _ => this x, sum_ite_eq]
  split_ifs <;> simp

lemma Dv_br (J : V → V → ℝ) (W : Finset V) (f : (V → ZMod 2) → ℝ) (v : V) : Dv v (br J W f) = if v ∈ W then iz * br J W (fun s => f s * sg (s v)) else 0 := by
  unfold br
  rw [map_sum]
  have e : ∀ s, Dv v (kk ((f s * wt J W s : ℝ) : ℂ) * Ex (src W s)) = if v ∈ W then iz * (kk ((f s * sg (s v) * wt J W s : ℝ) : ℂ) * Ex (src W s)) else 0 := fun s => by
    rw [Dv_mul, Dv_kk, mul_zero, add_zero, Dv_Ex v _ (pd_src W s v)]
    split_ifs
    · unfold iz; simp only [Complex.ofReal_mul, map_mul]; ring
    · rw [map_zero, zero_mul, mul_zero]
  simp only [e]
  split_ifs
  · rw [mul_sum]
  · exact sum_const_zero

/-- Sums without source. -/
noncomputable def br0 (J : V → V → ℝ) (W : Finset V) (f : (V → ZMod 2) → ℝ) : ℝ := ∑ s, f s * wt J W s

lemma ep_kk (a : ℂ) : ep (kk a : Rr) = PowerSeries.C a := by
  change PowerSeries.map _ (PowerSeries.C (MvPolynomial.C a)) = _
  rw [PowerSeries.map_C, MvPolynomial.constantCoeff_C]

lemma ep_Ex (p : MvPolynomial V ℂ) (h : MvPolynomial.constantCoeff p = 0) : ep (Ex p) = 1 := by
  ext1 n
  rw [coeff_ep]; unfold Ex
  rw [PowerSeries.coeff_rescale, map_mul, map_pow, h, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · rw [zero_pow hn, zero_mul]

lemma ep_br (J : V → V → ℝ) (W : Finset V) (f : (V → ZMod 2) → ℝ) : ep (br J W f) = PowerSeries.C ((br0 J W f : ℝ) : ℂ) := by
  unfold br br0
  rw [map_sum, Complex.ofReal_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, ep_kk, ep_Ex, mul_one]
  unfold src; simp

lemma c0_br (J : V → V → ℝ) (W : Finset V) (f : (V → ZMod 2) → ℝ) : PowerSeries.coeff 0 (br J W f) = MvPolynomial.C ((br0 J W f : ℝ) : ℂ) := by
  unfold br br0
  rw [map_sum, Complex.ofReal_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [coeff_kk]; unfold Ex
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; simp

lemma br0_pos (J : V → V → ℝ) (W : Finset V) : 0 < br0 J W fun _ => 1 := by
  unfold br0; simp only [one_mul]; exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma flp_bij_univ : Function.Bijective (flp (univ : Finset V)) := by
  refine Function.Involutive.bijective fun s => funext fun x => ?_
  have z : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  simp [flp, z]

/-- Odd functions have the sum zero. -/
lemma br0_odd (J : V → V → ℝ) (W : Finset V) (v : V) : br0 J W (fun s => sg (s v)) = 0 := by
  have h : br0 J W (fun s => sg (s v)) = -br0 J W fun s => sg (s v) := by
    unfold br0
    conv_lhs => rw [← (flp_bij_univ).sum_comp]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    have w : wt J W (flp univ s) = wt J W s := by
      unfold wt; congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [sg_flp, sg_flp]; simp
    dsimp only; rw [w, sg_flp]; simp
  linarith

end DSTriviality.Urs
