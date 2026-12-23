import DSTriviality.BlockPhi

/-!
# Finite `φ⁴` systems are limits of Ising systems with blocks of spins

`ev_lim`: in a finite system, averages with the block law converge to averages with the `φ⁴` law.  `ev_block`: averages with the block law
are averages in an Ising system on `V × Fin b`.  `phi_block`: the statement `BlockLim` for the couplings `cp` and the law
`nphi l mu`, for every `l > 0` and every real `mu`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace DSTriviality.GS

open Current
open PhiFour (nsq pair)
open Spin (Tm G G4 gV g4V ising ising_law)

variable {l mu : ℝ}

/-- `α`, with `l α⁴ = 1/12`. -/
noncomputable def al (l : ℝ) : ℝ := √√(1 / (12 * l))

lemma al_pos (hl : 0 < l) : 0 < al l := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))

lemma al_four (hl : 0 < l) : l * al l ^ 4 = 1 / 12 := by
  unfold al
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  field_simp

/-- The block law for the parameters `l`, `mu`. -/
noncomputable def bl (l mu : ℝ) (b : ℕ) : Measure ℝ := blk (th (mu * al l ^ 2) b) (al l / be b ^ 3) b

instance (b : ℕ) : IsProbabilityMeasure (bl l mu b) := by unfold bl; infer_instance

/-- The block law and the `φ⁴` law as elements of the space of laws. -/
noncomputable def blP (l mu : ℝ) (b : ℕ) : ProbabilityMeasure ℝ := ⟨bl l mu b, inferInstance⟩

noncomputable def phP (mu : ℝ) (hl : 0 < l) : ProbabilityMeasure ℝ := ⟨nphi l mu, nphi_prob hl⟩

lemma bl_law (hl : 0 < l) : Tendsto (blP l mu) atTop (𝓝 (phP mu hl)) := by
  have L := nphi_law (mu := mu) hl
  have := L.fin
  have ii : ∀ h, Integrable (fun x : ℝ => Real.exp (h * x)) (nphi l mu) := fun h => by
    refine ((L.gauss 1).const_mul (Real.exp (h ^ 2))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (h - x), sq_nonneg (h + x)])
  refine law_of_mgf (fun n h => blk_int _ _ _ (by fun_prop)) ii fun h => ?_
  change Tendsto (fun b => ∫ x, Real.exp (h * x) ∂bl l mu b) atTop (𝓝 (∫ x, Real.exp (h * x) ∂nphi l mu))
  rw [nphi_mgf (al_pos hl) (al_four hl)]
  refine (mgf_lim (mu * al l ^ 2) (h * al l)).congr fun b => ?_
  unfold bl
  rw [blk_integral _ _ _ (f := fun x => Real.exp (h * x)) (by fun_prop)]
  congr 1
  unfold ZZ
  refine sum_congr rfl fun s _ => ?_
  rw [← Real.exp_add]; congr 1; ring

lemma bl_sq (l mu : ℝ) {c : ℝ} (hc : 0 ≤ c) : ∃ A : ℝ, ∀ᶠ b : ℕ in atTop, ∫ x, Real.exp (c * x ^ 2) ∂bl l mu b ≤ A := by
  obtain ⟨A, hA⟩ := sq_bound (mu * al l ^ 2) (by positivity : 0 ≤ c * al l ^ 2)
  refine ⟨A, hA.mono fun b hb => ?_⟩
  unfold bl
  rw [blk_integral _ _ _ (f := fun x => Real.exp (c * x ^ 2)) (by fun_prop)]
  refine le_of_eq_of_le ?_ hb
  refine congrArg (· / _) (sum_congr rfl fun s _ => ?_)
  have e : c * (al l / be b ^ 3 * Su s) ^ 2 = c * al l ^ 2 * (Su s / be b ^ 3) ^ 2 := by ring
  rw [e]

section fin
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nsq_cont : Continuous (nsq : (V → ℝ) → ℝ) := by unfold PhiFour.nsq; fun_prop

lemma pair_cont (J : Matrix V V ℝ) : Continuous (pair J) := by unfold PhiFour.pair; fun_prop

/-- Everything is integrable for the block law. -/
lemma bl_fin (b : ℕ) {f : (V → ℝ) → ℝ} (hf : Tm nsq f) : Integrable f (Measure.pi fun _ : V => bl l mu b) :=
  Tm.int (fun c => by
    have := Integrable.fintype_prod (μ := fun _ : V => bl l mu b) (f := fun _ (x : ℝ) => Real.exp (c * x ^ 2)) fun _ => blk_int _ _ _ (by fun_prop)
    refine this.congr (ae_of_all _ fun φ => ?_)
    simp only [nsq, ← Real.exp_sum, Finset.mul_sum]) hf

lemma int_lim0 (hl : 0 < l) {f : (V → ℝ) → ℝ} (fc : Continuous f) (f0 : ∀ φ, 0 ≤ f φ) (hf : Tm nsq f) :
    Tendsto (fun b => ∫ φ, f φ ∂Measure.pi fun _ : V => bl l mu b) atTop (𝓝 (∫ φ, f φ ∂Measure.pi fun _ : V => nphi l mu)) := by
  obtain ⟨C, c, C0, c0, h⟩ := hf.2
  obtain ⟨A, hA⟩ := bl_sq l mu (by positivity : 0 ≤ 2 * c)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  rw [← tendsto_add_atTop_iff_nat N]
  have := nphi_prob (mu := mu) hl
  let P : ℕ → ProbabilityMeasure (V → ℝ) := fun b => ⟨Measure.pi fun _ : V => bl l mu b, inferInstance⟩
  let P0 : ProbabilityMeasure (V → ℝ) := ⟨Measure.pi fun _ : V => nphi l mu, inferInstance⟩
  have L : Tendsto P atTop (𝓝 P0) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => pi_law (bl_law (mu := mu) hl) F
  have i2 : ∀ b, Integrable (fun φ => f φ ^ 2) (P b : Measure (V → ℝ)) := fun b => bl_fin b (hf.pow 2)
  have ie : ∀ b, Integrable (fun φ => C ^ 2 * Real.exp (2 * c * nsq φ)) (P b : Measure (V → ℝ)) := fun b =>
    bl_fin b ⟨(by have := nsq_cont (V := V); fun_prop), C ^ 2, 2 * c, by positivity, by positivity, fun φ => by rw [abs_of_nonneg (by positivity)]⟩
  refine (GaussLimit.tendsto_int (L.comp (tendsto_add_atTop_nat N)) fc f0 (K := C ^ 2 * A ^ Fintype.card V) (fun n => i2 _) fun n => ?_).2
  refine (integral_mono (i2 _) (ie _) fun φ => ?_).trans ?_
  · dsimp only
    have := pow_le_pow_left₀ (abs_nonneg _) (h φ) 2
    rw [sq_abs, mul_pow, ← Real.exp_natCast_mul] at this
    refine this.trans_eq ?_
    congr 2; push_cast; ring
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : ∀ φ : V → ℝ, Real.exp (2 * c * nsq φ) = ∏ x, Real.exp (2 * c * φ x ^ 2) := fun φ => by
      unfold PhiFour.nsq; rw [mul_sum, Real.exp_sum]
    simp only [e]
    change ∫ φ : V → ℝ, ∏ x, Real.exp (2 * c * φ x ^ 2) ∂(Measure.pi fun _ : V => bl l mu (n + N)) ≤ _
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (2 * c * x ^ 2))]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (hN _ (by omega)) _

lemma int_lim (hl : 0 < l) {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) :
    Tendsto (fun b => ∫ φ, f φ ∂Measure.pi fun _ : V => bl l mu b) atTop (𝓝 (∫ φ, f φ ∂Measure.pi fun _ : V => nphi l mu)) := by
  obtain ⟨C, c, C0, c0, h⟩ := hf.2
  have nc := nsq_cont (V := V)
  have gc : Continuous fun φ : V → ℝ => C * Real.exp (c * nsq φ) := by fun_prop
  have tg : Tm (nsq (ι := V)) fun φ => C * Real.exp (c * nsq φ) := ⟨gc.measurable, C, c, C0, c0, fun φ => by rw [abs_of_nonneg (by positivity)]⟩
  have ts : Tm (nsq (ι := V)) fun φ => f φ + C * Real.exp (c * nsq φ) := Tm.add PhiFour.nsq_nonneg hf tg
  have a := (int_lim0 (mu := mu) hl (f := fun φ => f φ + C * Real.exp (c * nsq φ)) (fc.add gc) (fun φ => by linarith [(abs_le.1 (h φ)).1]) ts).sub (int_lim0 (mu := mu) hl gc (fun φ => by positivity) tg)
  have I : ∀ {g : (V → ℝ) → ℝ}, Tm nsq g → Integrable g (Measure.pi fun _ : V => nphi l mu) := fun hg => Tm.int (Spin.nsq_int (nphi_law hl)) hg
  rw [← integral_sub (I ts) (I tg)] at a
  simp only [add_sub_cancel_right] at a
  refine a.congr fun b => ?_
  rw [← integral_sub (bl_fin b ts) (bl_fin b tg)]
  simp only [add_sub_cancel_right]

/-- **Averages in a finite system converge.** -/
theorem ev_lim (hl : 0 < l) (J : Matrix V V ℝ) {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) :
    Tendsto (fun b => Spin.ev (bl l mu b) J f) atTop (𝓝 (Spin.ev (nphi l mu) J f)) := by
  have pc := pair_cont J
  exact (int_lim hl (fc.mul (Real.continuous_exp.comp pc)) (hf.mul (Spin.tm_exp J))).div
    (int_lim hl (Real.continuous_exp.comp pc) (Spin.tm_exp J)) (Spin.Z_pos (nphi_law hl) J).ne'

/-! ### The Ising system -/

/-- The couplings: `θ` inside a block, `Q² J` between blocks. -/
noncomputable def KB (th : ℝ≥0) (Q : ℝ≥0) (J : V → V → ℝ≥0) (sJ : ∀ x y, J x y = J y x) (b : ℕ) : Sym2 (V × Fin b) → ℝ≥0 :=
  Sym2.lift ⟨fun p q => if p.1 = q.1 ∧ p.2 = q.2 then 0 else (if p.1 = q.1 then th else 0) + J p.1 q.1 * Q ^ 2, fun p q => by simp only [eq_comm (a := q.1), eq_comm (a := q.2), sJ q.1 p.1]⟩

variable {θ Q : ℝ≥0} {J : V → V → ℝ≥0} {sJ : ∀ x y, J x y = J y x} {b : ℕ}

lemma KB_mk (p q : V × Fin b) : KB θ Q J sJ b s(p, q) = if p.1 = q.1 ∧ p.2 = q.2 then 0 else (if p.1 = q.1 then θ else 0) + J p.1 q.1 * Q ^ 2 := rfl

lemma KB_diag (p : V × Fin b) : KB θ Q J sJ b s(p, p) = 0 := by simp [KB_mk]

lemma pair_KB (s : V → Fin b → ZMod 2) :
    pair (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) (fun p => sg (s p.1 p.2))
      = ∑ x, (θ : ℝ) * Su (s x) ^ 2 / 2 + pair (fun x y => (J x y : ℝ)) (fun x => Q * Su (s x)) - ∑ x, (θ + J x x * Q ^ 2 : ℝ) * b / 2 := by
  have sq1 : ∀ a : ZMod 2, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
  have inner : ∀ x y : V, ∑ i : Fin b, ∑ j : Fin b, (KB θ Q J sJ b s((x, i), (y, j)) : ℝ) * sg (s x i) * sg (s y j)
      = (if x = y then (θ : ℝ) * Su (s x) ^ 2 - (θ + J x x * Q ^ 2) * b else 0) + J x y * (Q * Su (s x)) * (Q * Su (s y)) := fun x y => by
    by_cases h : x = y
    · subst h
      simp only [KB_mk, ite_true, true_and]
      have e : ∀ i j : Fin b, (((if i = j then 0 else θ + J x x * Q ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) * sg (s x i) * sg (s x j)
          = (θ + J x x * Q ^ 2) * (sg (s x i) * sg (s x j)) - if i = j then (θ + J x x * Q ^ 2 : ℝ) else 0 := fun i j => by
        by_cases k : i = j
        · subst k; simp [sq1]
        · simp only [k, ite_false]; push_cast; ring
      simp only [e, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Su; ring
    · simp only [KB_mk, h, false_and, ite_false, zero_add]
      unfold Su
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      push_cast; ring
  unfold PhiFour.pair
  rw [Fintype.sum_prod_type]
  have r : ∀ x : V, ∑ i : Fin b, ∑ q : V × Fin b, (KB θ Q J sJ b s((x, i), q) : ℝ) * sg (s x i) * sg (s q.1 q.2)
      = ∑ y, ∑ i : Fin b, ∑ j : Fin b, (KB θ Q J sJ b s((x, i), (y, j)) : ℝ) * sg (s x i) * sg (s y j) := fun x => by
    simp only [Fintype.sum_prod_type]; rw [sum_comm]
  simp only [r, inner, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_sub_distrib, ← sum_div, mul_add, mul_sub]
  ring

/-- **Averages with the block law are Ising averages.** -/
theorem ev_block {f : (V → ℝ) → ℝ} (hf : Measurable f) :
    Spin.ev (ising 1) (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) (fun φ => f fun x => Q * ∑ i, φ (x, i))
      = Spin.ev (blk θ Q b) (fun x y => (J x y : ℝ)) f := by
  have key : ∀ g : (V → ℝ) → ℝ, Measurable g →
      ∫ φ, g (fun x => Q * ∑ i, φ (x, i)) * Real.exp (pair (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) φ) ∂Spin.free (V × Fin b) (ising 1)
        = Real.exp (-∑ x, (θ + J x x * Q ^ 2 : ℝ) * b / 2) * ZZ b θ 0 ^ Fintype.card V * ∫ φ, g φ * Real.exp (pair (fun x y => (J x y : ℝ)) φ) ∂Spin.free V (blk θ Q b) := fun g hg => by
    have mg : Measurable fun φ : V × Fin b → ℝ => g fun x => Q * ∑ i, φ (x, i) := hg.comp (by fun_prop)
    refine (free_ising (f := fun φ => g (fun x => Q * ∑ i, φ (x, i)) * Real.exp (pair (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) φ))
      (mg.mul (PhiFour.measurable_pair _).exp)).trans ?_
    have fb := free_blk (V := V) (θ : ℝ) (Q : ℝ) b (f := fun φ => g φ * Real.exp (pair (fun x y => (J x y : ℝ)) φ)) (hg.mul (PhiFour.measurable_pair _).exp)
    unfold Spin.free
    rw [fb, mul_assoc, mul_div_cancel₀ _ (pow_pos (ZZ_pos b θ 0) _).ne', mul_sum, ← Equiv.sum_comp (Equiv.curry V (Fin b) (ZMod 2)).symm]
    refine sum_congr rfl fun s _ => ?_
    have := pair_KB (θ := θ) (Q := Q) (sJ := sJ) s
    change g (fun x => Q * Su (s x)) * Real.exp (pair (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) (fun p => sg (s p.1 p.2))) = _
    rw [this, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_sum]; ring
  have k1 := key (fun _ => 1) measurable_const
  simp only [one_mul] at k1
  unfold Spin.ev
  rw [key f hf, k1, mul_div_mul_left _ _ (mul_pos (Real.exp_pos _) (pow_pos (ZZ_pos b θ 0) _)).ne']

/-! ### Two- and four-point functions -/

/-- The couplings as a matrix. -/
def KM (K : Sym2 (V × Fin b) → ℝ≥0) : Matrix (V × Fin b) (V × Fin b) ℝ := fun p q => K s(p, q)

lemma KM_nonneg (K : Sym2 (V × Fin b) → ℝ≥0) (p q : V × Fin b) : 0 ≤ KM K p q := NNReal.coe_nonneg _

lemma GG_ev (K : Sym2 (V × Fin b) → ℝ≥0) (hK : ∀ p, K s(p, p) = 0) (Q : ℝ≥0) (x y : V) :
    GG K Q x y = ENNReal.ofReal (Spin.ev (ising 1) (KM K) fun φ => (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i))) := by
  have L := ising_law 1
  have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) = ∑ i, ∑ j, (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun φ => by
    rw [show ∀ q A B : ℝ, q * A * (q * B) = q ^ 2 * (A * B) from fun q A B => by ring, sum_mul_sum]
    simp only [mul_sum]
  have t : ∀ i j, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun i j => (Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
  have p : ∀ i j, 0 ≤ Spin.ev (ising 1) (KM K) fun φ => φ (x, i) * φ (y, j) := fun i j => Spin.G_nonneg L (KM_nonneg K) _ _
  simp only [e]
  rw [Spin.ev_sum L _ _ fun i => Tm.sum PhiFour.nsq_nonneg _ fun j => t i j]
  simp only [Spin.ev_sum L _ _ fun j => t _ j, Spin.ev_mul]
  unfold GG
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by positivity) (p i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (p i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    cr_ising K hK _ (f := fun φ => φ (x, i) * φ (y, j)) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]]
  rfl

/-- `⟨φ_x φ_y φ_z φ_t⟩` for the block spins. -/
noncomputable def F4 (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (x y z t : V) : ℝ≥0∞ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * cr K (dl (x, i) + dl (y, j) + (dl (z, k) + dl (t, l)))

lemma F4_ev (K : Sym2 (V × Fin b) → ℝ≥0) (hK : ∀ p, K s(p, p) = 0) (Q : ℝ≥0) (x y z t : V) :
    F4 K Q x y z t = ENNReal.ofReal (Spin.ev (ising 1) (KM K) fun φ =>
      (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) * ((Q * ∑ i, φ (z, i)) * (Q * ∑ i, φ (t, i)))) := by
  have L := ising_law 1
  have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) * ((Q * ∑ i, φ (z, i)) * (Q * ∑ i, φ (t, i)))
      = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ) ^ 4 * (φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l))) := fun φ => by
    rw [show ∀ q A B C D : ℝ, q * A * (q * B) * (q * C * (q * D)) = q ^ 4 * ((A * B) * (C * D)) from fun q A B C D => by ring, sum_mul_sum, sum_mul_sum]
    simp only [sum_mul]
    simp only [mul_sum]
  have tm : ∀ i j k l, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 4 * (φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l))) := fun i j k l => (Tm.const _).mul (Spin.tm4 _ _ _ _)
  have p : ∀ i j k l, 0 ≤ (Q : ℝ) ^ 4 * Spin.ev (ising 1) (KM K) fun φ => φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l)) := fun i j k l =>
    mul_nonneg (by positivity) (Spin.G4_nonneg L (KM_nonneg K) _ _ _ _)
  have N := PhiFour.nsq_nonneg (ι := V × Fin b)
  simp only [e]
  rw [Spin.ev_sum L _ _ fun i => Tm.sum N _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm i j k l]
  simp only [Spin.ev_sum L _ _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm _ j k l, Spin.ev_sum L _ _ fun k => Tm.sum N _ fun l => tm _ _ k l,
    Spin.ev_sum L _ _ fun l => tm _ _ _ l, Spin.ev_mul]
  unfold F4
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => p i j k l]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => p i j k l]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sum_nonneg fun l _ => p i j k l]
  refine sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => p i j k l]
  refine sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    cr_ising K hK _ (f := fun φ => φ (x, i) * φ (y, j) * (φ (z, k) * φ (t, l))) (by fun_prop) fun s => by
      rw [chi_add, chi_add, chi_add, chi_dl, chi_dl, chi_dl, chi_dl]]
  rfl

/-- `|U₄|` of the block spins and the four-point function add up to the three products (Lebowitz' inequality is contained in this). -/
lemma U4B_add (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (x y z t : V) :
    U4B K Q x y z t + F4 K Q x y z t = GG K Q x y * GG K Q z t + GG K Q x z * GG K Q y t + GG K Q x t * GG K Q y z := by
  classical
  have q1 : GG K Q x y * GG K Q z t = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (y, j)) * cr K (dl (z, k) + dl (t, l))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q2 : GG K Q x z * GG K Q y t = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (z, k)) * cr K (dl (y, j) + dl (t, l))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q3 : GG K Q x t * GG K Q y z = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (t, l)) * cr K (dl (y, j) + dl (z, k))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [q1, q2, q3]
  unfold U4B F4
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  unfold u4
  refine tsub_add_cancel_of_le ?_
  rw [u4_eq]; exact le_self_add

end fin

/-! ### The two models on the sphere -/

/-- The couplings of the `φ⁴` models, with an offset `t = (t₁, t₂)`: `J (1 + (t₁/8) a² Ω(x) Ω(y))` between neighbours, and `t₂ J a² Ω(x)²` on the diagonal, that is the
site term `½ t₂ J a² Ω(x)² φ_x²` in the exponent.  The bond model is `t₂ = 0`, the site model is `t₁ = 0`. -/
noncomputable def cp (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : Z4 → Z4 → ℝ :=
  Spin.cpl J (t.1 * a ^ 2 / 8) (Spin.Om a) fun x => t.2 * J * a ^ 2 * (Spin.Om a x * Spin.Om a x)

section cp
variable {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ}

lemma cp_nonneg (ht : 0 ≤ t) (x y : Z4) : 0 ≤ cp J t a x y := by
  have h1 : 0 ≤ t.1 := ht.1
  have h2 : 0 ≤ t.2 := ht.2
  have := Spin.Om_pos a x
  have := Spin.Om_pos a y
  unfold cp Spin.cpl
  split_ifs <;> positivity

lemma cp_symm (x y : Z4) : cp J t a x y = cp J t a y x := Spin.cpl_symm x y

/-- Off the diagonal only the bond part of the offset enters. -/
lemma cp_off {x y : Z4} (h : x ≠ y) : cp J t a x y = bond J t.1 a x y := by unfold cp bond Spin.cpl; rw [ite_eq_right h]; simp

lemma cp_diag (x : Z4) : cp J t a x x = t.2 * J * a ^ 2 * (Spin.Om a x * Spin.Om a x) := by simp [cp, Spin.cpl, Spin.nn_ne]

/-- The bond model of `IsingBond.lean`. -/
lemma cp_bond (s : ℝ) : cp J (s, 0) a = bond J s a := by ext x y; simp [cp, bond]

end cp


/-- `-U₄` of a general single-site law in the finite set `V`. -/
noncomputable def UV (ρ : Measure ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) (V : Finset Z4) (x y z w : Z4) : ℝ≥0∞ :=
  ENNReal.ofReal (gV ρ (cp J t a) V x y) * ENNReal.ofReal (gV ρ (cp J t a) V z w)
    + ENNReal.ofReal (gV ρ (cp J t a) V x z) * ENNReal.ofReal (gV ρ (cp J t a) V y w)
    + ENNReal.ofReal (gV ρ (cp J t a) V x w) * ENNReal.ofReal (gV ρ (cp J t a) V y z)
    - ENNReal.ofReal (g4V ρ (cp J t a) V x y z w)

/-- What the block spins of a finite system converge to. -/
theorem phi_lim (hl : 0 < l) {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} (ht : 0 ≤ t) (V : Finset Z4) : ∃ (b : ℕ → ℕ) (K : ∀ k, Sym2 (V × Fin (b k)) → ℝ≥0) (Q : ℕ → ℝ≥0),
    (∀ k, Exch (K k)) ∧ (∀ k (x y : V) i j, x ≠ y → (K k s((x, i), (y, j)) : ℝ) = cp J t a x y * Q k ^ 2) ∧
    (∀ x y : V, Tendsto (fun k => GG (K k) (Q k) x y) atTop (𝓝 (ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x y)))) ∧
    (∀ x y z w : V, Tendsto (fun k => F4 (K k) (Q k) x y z w) atTop (𝓝 (ENNReal.ofReal (g4V (nphi l mu) (cp J t a) V x y z w)))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos (mu * al l ^ 2))
  have hp := fun k => hN (k + N) (Nat.le_add_left _ _)
  set θ : ℕ → ℝ≥0 := fun k => ⟨th (mu * al l ^ 2) (k + N), one_div_nonneg.2 (hp k).2.le⟩ with hθ
  set Q : ℕ → ℝ≥0 := fun k => ⟨al l / be (k + N) ^ 3, div_nonneg (al_pos hl).le (pow_pos (hp k).1 _).le⟩ with hQ
  set Jc : V → V → ℝ≥0 := fun x y => ⟨cp J t a x y, cp_nonneg ht _ _⟩ with hJc
  have sJ : ∀ x y, Jc x y = Jc y x := fun x y => NNReal.eq (cp_symm _ _)
  have E : ∀ k {f : (V → ℝ) → ℝ}, Measurable f → Spin.ev (ising 1) (fun p q : V × Fin (k + N) => (KB (θ k) (Q k) Jc sJ (k + N) s(p, q) : ℝ)) (fun φ => f fun x => Q k * ∑ i, φ (x, i))
      = Spin.ev (bl l mu (k + N)) (fun x y : V => cp J t a x y) f := fun k f hf => ev_block hf
  refine ⟨fun k => k + N, fun k => KB (θ k) (Q k) Jc sJ (k + N), Q, fun k π x i y j => ?_, fun k x y i j h => ?_, fun x y => ?_, fun x y z w => ?_⟩
  · simp only [KB_mk]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  · simp only [KB_mk, h, false_and, ite_false, zero_add]; push_cast; rfl
  · have L := (ev_lim (mu := mu) hl (fun x y : V => cp J t a x y) (f := fun φ => φ x * φ y) (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))).comp (tendsto_add_atTop_nat N)
    have e : gV (nphi l mu) (cp J t a) V x y = Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) fun φ => φ x * φ y := by
      unfold gV; rw [dite_eq_left ⟨x.2, y.2⟩]; rfl
    rw [e]
    refine (ENNReal.tendsto_ofReal L).congr fun k => ?_
    rw [GG_ev _ (fun p => KB_diag p)]
    exact congrArg ENNReal.ofReal (E k (f := fun φ => φ x * φ y) (by fun_prop)).symm
  · have L := (ev_lim (mu := mu) hl (fun x y : V => cp J t a x y) (f := fun φ => φ x * φ y * (φ z * φ w)) (by fun_prop) (Spin.tm4 _ _ _ _)).comp (tendsto_add_atTop_nat N)
    have e : g4V (nphi l mu) (cp J t a) V x y z w = Spin.ev (nphi l mu) (fun x y : V => cp J t a x y) fun φ => φ x * φ y * (φ z * φ w) := by
      unfold g4V; rw [dite_eq_left ⟨⟨x.2, y.2⟩, z.2, w.2⟩]; rfl
    rw [e]
    refine (ENNReal.tendsto_ofReal L).congr fun k => ?_
    rw [F4_ev _ (fun p => KB_diag p)]
    exact congrArg ENNReal.ofReal (E k (f := fun φ => φ x * φ y * (φ z * φ w)) (by fun_prop)).symm

/-- **Lebowitz' inequality** for `φ⁴`, in finite volume. -/
theorem lebowitz (hl : 0 < l) {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} (ht : 0 ≤ t) (V : Finset Z4) (x y z w : V) :
    ENNReal.ofReal (g4V (nphi l mu) (cp J t a) V x y z w) ≤
      ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x y) * ENNReal.ofReal (gV (nphi l mu) (cp J t a) V z w)
        + ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x z) * ENNReal.ofReal (gV (nphi l mu) (cp J t a) V y w)
        + ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x w) * ENNReal.ofReal (gV (nphi l mu) (cp J t a) V y z) := by
  obtain ⟨b, K, Q, -, -, h2, h4⟩ := phi_lim (mu := mu) (J := J) (a := a) hl ht V
  have m := fun x y z w => ENNReal.Tendsto.mul (h2 x y) (Or.inr ENNReal.ofReal_ne_top) (h2 z w) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' (h4 x y z w) (((m x y z w).add (m x z y w)).add (m x w y z)) fun k => by rw [← U4B_add]; exact le_add_self

/-- **Griffiths and Simon**: a finite `φ⁴` system is a limit of Ising systems with blocks of spins. -/
theorem phi_block (hl : 0 < l) {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} (ht : 0 ≤ t) (ht2 : t.1 * a ^ 2 ≤ 2) (V : Finset Z4) :
    BlockLim V J (fun x y => ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x y)) (UV (nphi l mu) J t a V) := by
  obtain ⟨b, K, Q, h0, h1, h2, h4⟩ := phi_lim (mu := mu) (J := J) (a := a) hl ht V
  refine ⟨b, K, Q, h0, fun k x y i j h => ⟨fun _ => ?_, fun n => ?_⟩, h2, fun x y z w => ?_⟩
  · rw [← NNReal.coe_le_coe, h1 k x y i j h, cp_off (Subtype.coe_injective.ne h)]
    push_cast
    exact mul_le_mul_of_nonneg_right (bond_le ht.1 ht2 _ _) (by positivity)
  · refine NNReal.eq ?_
    rw [h1 k x y i j h, cp_off (Subtype.coe_injective.ne h), bond_far n]; simp
  · have m := fun x y z w => ENNReal.Tendsto.mul (h2 x y) (Or.inr ENNReal.ofReal_ne_top) (h2 z w) (Or.inr ENNReal.ofReal_ne_top)
    refine (ENNReal.Tendsto.sub (((m x y z w).add (m x z y w)).add (m x w y z)) (h4 x y z w) (Or.inl (by finiteness))).congr fun k => ?_
    rw [← U4B_add]
    refine ENNReal.add_sub_cancel_right ?_
    unfold F4
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun k' _ => ENNReal.sum_ne_top.2 fun l _ =>
      ENNReal.mul_ne_top (by finiteness) (cr_ne_top _ _)

end DSTriviality.GS
