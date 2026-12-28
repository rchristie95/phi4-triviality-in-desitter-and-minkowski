import FixedCoupling.RgNw3
/-!
# Newman's n-point inequality for `φ⁴` models with site-dependent single-site laws

`nw_mu lam b J` is the law with density proportional to `exp(-∑ (lam_x/4 φ_x⁴ + b_x/2 φ_x²) + ½ ∑ J_xy φ_x φ_y)`, i.e. the averages `PhiFour.avg lam b J`.
* `nw_newman`: `nw_New (nw_mu lam b J)` for `lam_x > 0`, any `b_x`, `J_xy = J_yx ≥ 0` for `x ≠ y`. The diagonal of `J` is arbitrary.
* `newman_n`: the inequality in the notation of `route.md`, package N, for `exp(-lam_x φ⁴ + b_x φ²)`.

Proof: `φ_x = s_x ψ_x` with `lam_x s_x⁴ = 1` makes the quartic terms equal; the differences of the masses go to the diagonal of the couplings, which may be positive in `nw_phi`.
-/
open Finset MeasureTheory Filter Topology
namespace Rg
open DSTriviality DSTriviality.GS
open DSTriviality.Spin (Tm ev)
open DSTriviality.PhiFour (pair nsq avg weight site Tame)

variable {V : Type*} [Fintype V] [DecidableEq V] {lam b : V → ℝ}

omit [DecidableEq V] in
lemma nw_weight_meas (lam b : V → ℝ) (J : Matrix V V ℝ) : Measurable (weight lam b J) := by
  unfold PhiFour.weight PhiFour.site PhiFour.pair; fun_prop

/-- The Gibbs law with the densities `exp(-lam_x φ⁴/4 - b_x φ²/2)`. -/
noncomputable def nw_mu (lam b : V → ℝ) (J : Matrix V V ℝ) : Measure (V → ℝ) :=
  volume.withDensity fun φ => ENNReal.ofReal (weight lam b J φ / ∫ φ, weight lam b J φ)

omit [DecidableEq V] in
lemma nw_mu_avg (hl : ∀ x, 0 < lam x) (J : Matrix V V ℝ) (f : (V → ℝ) → ℝ) : ∫ φ, f φ ∂nw_mu lam b J = avg lam b J f := by
  have p := PhiFour.part_pos (b := b) hl J
  have m := nw_weight_meas lam b J
  unfold nw_mu
  rw [integral_withDensity_eq_integral_toReal_smul (m.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold PhiFour.avg
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  have w : 0 ≤ weight lam b J φ := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal (div_nonneg w p.le), smul_eq_mul]; ring

omit [DecidableEq V] in
lemma nw_mu_int (hl : ∀ x, 0 < lam x) (J : Matrix V V ℝ) {f : (V → ℝ) → ℝ} (h : Tame f) : Integrable f (nw_mu lam b J) := by
  have p := PhiFour.part_pos (b := b) hl J
  have m := nw_weight_meas lam b J
  unfold nw_mu
  rw [integrable_withDensity_iff_integrable_smul' (m.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((PhiFour.tame_int (b := b) hl J h).div_const (∫ φ, weight lam b J φ)).congr (ae_of_all _ fun φ => ?_)
  dsimp only
  have w : 0 ≤ weight lam b J φ := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal (div_nonneg w p.le), smul_eq_mul]; ring

omit [DecidableEq V] in
lemma nw_mu_prob (hl : ∀ x, 0 < lam x) (J : Matrix V V ℝ) : IsProbabilityMeasure (nw_mu lam b J) := ⟨by
  have p := PhiFour.part_pos (b := b) hl J
  unfold nw_mu
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((PhiFour.weight_int hl J).div_const _)
    (ae_of_all _ fun s => div_nonneg (Real.exp_pos _).le p.le), integral_div, div_self p.ne', ENNReal.ofReal_one]⟩

omit [Fintype V] [DecidableEq V] in
lemma nw_tame [Fintype V] {n : ℕ} (I : Finset (Fin n)) (p : Fin n → V) : Tame fun φ : V → ℝ => ∏ i ∈ I, φ (p i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Tame.const (ι := V) 1
  | insert a I ha ih => simp only [prod_insert ha]; exact (Tame.coord _).mul ih

/-! ### The change of variables -/

/-- Integrals after `φ_x = s_x ψ_x`. -/
lemma nw_scale {s : V → ℝ} (hs : ∀ x, 0 < s x) {F : (V → ℝ) → ℝ} (hF : Measurable F) : ∫ φ, F φ = (∏ x, s x) * ∫ ψ : V → ℝ, F fun x => s x * ψ x := by
  have p : 0 < ∏ x, s x := prod_pos fun x _ => hs x
  have d : Matrix.det (Matrix.diagonal s) = ∏ x, s x := Matrix.det_diagonal
  have h := Real.smul_map_diagonal_volume_pi (D := s) (by rw [d]; exact p.ne')
  have e : ∀ ψ : V → ℝ, (Matrix.diagonal s).mulVecLin ψ = fun x => s x * ψ x := fun ψ => by ext x; simp [Matrix.mulVec_diagonal]
  have m : Measurable (Matrix.diagonal s).mulVecLin := by
    have : ((Matrix.diagonal s).mulVecLin : (V → ℝ) → V → ℝ) = fun ψ x => s x * ψ x := funext e
    rw [this]; fun_prop
  conv_lhs => rw [← h]
  rw [integral_smul_measure, integral_map m.aemeasurable hF.aestronglyMeasurable, d, abs_of_pos p, ENNReal.toReal_ofReal p.le, smul_eq_mul]
  simp only [e]

/-- The scales, `lam_x s_x⁴ = 1`. -/
noncomputable def nw_s (lam : V → ℝ) (x : V) : ℝ := (√√(lam x))⁻¹

omit [Fintype V] [DecidableEq V] in
lemma nw_s_pos (hl : ∀ x, 0 < lam x) (x : V) : 0 < nw_s lam x := inv_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (hl x)))

omit [Fintype V] [DecidableEq V] in
lemma nw_s_four (hl : ∀ x, 0 < lam x) (x : V) : lam x * nw_s lam x ^ 4 = 1 := by
  unfold nw_s
  rw [inv_pow, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hl x).le, mul_inv_cancel₀ (hl x).ne']

/-- The couplings after the change of variables, with the masses on the diagonal. -/
noncomputable def nw_A (lam b : V → ℝ) (J : Matrix V V ℝ) (mu : ℝ) : Matrix V V ℝ := fun x y => nw_s lam x * J x y * nw_s lam y + if x = y then mu - b x * nw_s lam x ^ 2 else 0

lemma nw_weight (hl : ∀ x, 0 < lam x) (J : Matrix V V ℝ) (mu : ℝ) (ψ : V → ℝ) :
    weight lam b J (fun x => nw_s lam x * ψ x) = weight (fun _ => 4 * (1 / 4)) (fun _ => mu) (nw_A lam b J mu) ψ := by
  unfold PhiFour.weight
  congr 1
  unfold PhiFour.site PhiFour.pair nw_A
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have e1 : ∑ x, ∑ y, nw_s lam x * J x y * nw_s lam y * ψ x * ψ y = ∑ x, ∑ y, J x y * (nw_s lam x * ψ x) * (nw_s lam y * ψ y) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, lam x / 4 * (nw_s lam x * ψ x) ^ 4 = ∑ x, 4 * (1 / 4) / 4 * ψ x ^ 4 :=
    sum_congr rfl fun x _ => by linear_combination (ψ x ^ 4 / 4) * nw_s_four hl x
  have e3 : ∑ x, b x / 2 * (nw_s lam x * ψ x) ^ 2 = ∑ x, mu / 2 * ψ x ^ 2 - 1 / 2 * ∑ x, (mu - b x * nw_s lam x ^ 2) * ψ x * ψ x := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e1, e2, e3]; ring

lemma nw_avg_scale (hl : ∀ x, 0 < lam x) (J : Matrix V V ℝ) (mu : ℝ) {f : (V → ℝ) → ℝ} (hf : Measurable f) :
    avg lam b J f = ev (nphi (1 / 4) mu) (nw_A lam b J mu) fun ψ => f fun x => nw_s lam x * ψ x := by
  have p : 0 < ∏ x, nw_s lam x := prod_pos fun x _ => nw_s_pos hl x
  have m := nw_weight_meas lam b J
  rw [ev_avg (by norm_num)]
  unfold PhiFour.avg
  rw [nw_scale (nw_s_pos hl) m, nw_scale (nw_s_pos hl) (F := fun φ => f φ * weight lam b J φ) (hf.mul m), mul_div_mul_left _ _ p.ne']
  simp only [nw_weight (b := b) hl J mu]

/-- **Newman's n-point inequality for finite ferromagnetic `φ⁴` models**, with site-dependent single-site laws. -/
theorem nw_newman (hl : ∀ x, 0 < lam x) (b : V → ℝ) {J : Matrix V V ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ J x y) (sJ : ∀ x y, J x y = J y x) :
    nw_New (nw_mu lam b J) fun (x : V) φ => φ x := by
  set mu : ℝ := ∑ x, |b x * nw_s lam x ^ 2 - nw_s lam x * J x x * nw_s lam x| with hmu
  have A0 : ∀ x y, 0 ≤ nw_A lam b J mu x y := fun x y => by
    unfold nw_A
    have s1 := nw_s_pos hl x; have s2 := nw_s_pos hl y
    by_cases h : x = y
    · subst h
      have := single_le_sum (f := fun x => |b x * nw_s lam x ^ 2 - nw_s lam x * J x x * nw_s lam x|) (fun _ _ => abs_nonneg _) (mem_univ x)
      rw [ite_eq_left rfl]
      have k := le_abs_self (b x * nw_s lam x ^ 2 - nw_s lam x * J x x * nw_s lam x)
      linarith
    · have := h0 x y h
      rw [ite_eq_right h]; positivity
  have As : ∀ x y, nw_A lam b J mu x y = nw_A lam b J mu y x := fun x y => by
    unfold nw_A
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sJ x y]; ring
  have L := nphi_law (l := 1 / 4) (mu := mu) (by norm_num)
  have N := (nw_phi (l := 1 / 4) (mu := mu) (by norm_num) A0 As).lin (s := fun x : V => {x}) (w := fun x _ => nw_s lam x) fun x _ _ => (nw_s_pos hl x).le
  have s : nw_Y (fun (x : V) (φ : V → ℝ) => φ x) (fun x : V => {x}) (fun x _ => nw_s lam x) = fun x φ => nw_s lam x * φ x := by
    ext x φ; simp [nw_Y]
  rw [s] at N
  refine ⟨nw_mu_prob hl J, fun n p => nw_mu_int hl J (nw_tame univ p), fun n p => ?_, fun n x p => ?_⟩
  · have := N.pos n p
    rw [nw_gb_ev L] at this
    rw [nw_mu_avg hl, nw_avg_scale hl J mu (by fun_prop)]; exact this
  · have := N.le n x p
    simp only [nw_gb_ev L] at this
    have e1 := nw_avg_scale (b := b) hl J mu (f := fun φ => φ x * ∏ i, φ (p i)) (by fun_prop)
    have e2 := fun i => nw_avg_scale (b := b) hl J mu (f := fun φ => φ x * φ (p i)) (by fun_prop)
    have e3 := fun i => nw_avg_scale (b := b) hl J mu (f := fun φ => ∏ j ∈ univ.erase i, φ (p j)) (by fun_prop)
    simp only [nw_mu_avg hl]
    rw [e1]; simp only [e2, e3]; exact this

/-- The same for the averages `PhiFour.avg`, over any finite set. -/
theorem nw_avg {ι : Type*} [DecidableEq ι] (hl : ∀ x, 0 < lam x) (b : V → ℝ) {J : Matrix V V ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ J x y) (sJ : ∀ x y, J x y = J y x)
    (x : V) (I : Finset ι) (p : ι → V) :
    avg lam b J (fun φ => φ x * ∏ i ∈ I, φ (p i)) ≤ ∑ i ∈ I, avg lam b J (fun φ => φ x * φ (p i)) * avg lam b J fun φ => ∏ j ∈ I.erase i, φ (p j) := by
  have := (nw_newman hl b h0 sJ).fin x I p
  simpa only [nw_mu_avg hl] using this

/-- **Package N of `route.md`**: the single-site laws are `exp(-lam_x φ⁴ + b_x φ²)`. The parity of `I` does not matter (for even `|I|` both sides vanish by symmetry). -/
theorem newman_n {ι : Type*} [DecidableEq ι] (hl : ∀ x, 0 < lam x) (b : V → ℝ) {J : Matrix V V ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ J x y) (sJ : ∀ x y, J x y = J y x)
    (E : ((V → ℝ) → ℝ) → ℝ)
    (hE : ∀ f, E f = (∫ φ : V → ℝ, f φ * Real.exp (∑ x, (-lam x * φ x ^ 4 + b x * φ x ^ 2) + 1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y)) /
      ∫ φ : V → ℝ, Real.exp (∑ x, (-lam x * φ x ^ 4 + b x * φ x ^ 2) + 1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y))
    (x : V) (I : Finset ι) (p : ι → V) :
    E (fun φ => φ x * ∏ i ∈ I, φ (p i)) ≤ ∑ i ∈ I, E (fun φ => φ x * φ (p i)) * E fun φ => ∏ j ∈ I.erase i, φ (p j) := by
  have e : E = avg (fun x => 4 * lam x) (fun x => -2 * b x) J := funext fun f => by
    rw [hE]; unfold PhiFour.avg PhiFour.weight PhiFour.site PhiFour.pair
    have : ∀ φ : V → ℝ, ∑ x, (-lam x * φ x ^ 4 + b x * φ x ^ 2) = -∑ x, (4 * lam x / 4 * φ x ^ 4 + -2 * b x / 2 * φ x ^ 2) := fun φ => by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring
    simp only [this]
  rw [e]
  exact nw_avg (fun x => by have := hl x; positivity) _ h0 sJ x I p

end Rg
