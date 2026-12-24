module

public import DSTriviality.CritFin
public import DSTriviality.WallPhi
public import DSTriviality.HalfStep

/-!
# Free energies and independent blocks

`free_up`, `free_low`: `⟨½ ∑ D φ φ⟩_M ≤ log Z(M + D) - log Z(M) ≤ ⟨½ ∑ D φ φ⟩_{M + D}`.  `G_block`: spins without couplings to the rest are independent of it.
`diag_row`: a bound for `⟨φ_x²⟩` in `φ⁴` models with any couplings.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.GS

open PhiFour Spin
open Current (Z4)

variable {l mu : ℝ}

/-- `⟨φ_x²⟩` is bounded in terms of the sums of the couplings of one site. -/
lemma diag_row (hl : 0 < l) {V : Type} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} (K0 : ∀ x y, 0 ≤ K x y) (Ks : ∀ x y, K x y = K y x) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ x, ∑ y, K x y ≤ B) (x : V) :
    G (nphi l mu) K x x ≤ (1 + |mu| + B) * (16 / (15 * l)) + 1 := by
  have L := nphi_law (mu := mu) hl
  have N := PhiFour.nsq_nonneg (ι := V)
  -- the largest value
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun x => G (nphi l mu) K x x) ⟨x, mem_univ x⟩
  refine (hm x (mem_univ x)).trans ?_
  set M := G (nphi l mu) K m m with hM
  have ev_mono : ∀ {f g : (V → ℝ) → ℝ}, Tm nsq f → Tm nsq g → (∀ φ, f φ ≤ g φ) → Spin.ev (nphi l mu) K f ≤ Spin.ev (nphi l mu) K g := fun hf hg h => by
    refine div_le_div_of_nonneg_right (integral_mono (Spin.ev_int L K hf) (Spin.ev_int L K hg) fun φ => mul_le_mul_of_nonneg_right (h φ) (Real.exp_pos _).le) (Spin.Z_pos L K).le
  have ev_add : ∀ {f g : (V → ℝ) → ℝ}, Tm nsq f → Tm nsq g → Spin.ev (nphi l mu) K (fun φ => f φ + g φ) = Spin.ev (nphi l mu) K f + Spin.ev (nphi l mu) K g := fun hf hg => by
    unfold Spin.ev
    simp only [add_mul]
    rw [integral_add (Spin.ev_int L K hf) (Spin.ev_int L K hg), add_div]
  have ev_one : Spin.ev (nphi l mu) K (fun _ => 1) = 1 := by
    unfold Spin.ev; simp only [one_mul]; exact div_self (Spin.Z_pos L K).ne'
  have co := fun x : V => Spin.tm_coord (ι := V) x
  have M0 : 0 ≤ M := Spin.G_nonneg L K0 _ _
  have off : ∀ y, G (nphi l mu) K m y ≤ M := fun y => by
    have h := ev_mono ((co m).mul (co y)) (Tm.add N ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y)))) fun φ => by
      nlinarith [sq_nonneg (φ m - φ y)]
    rw [ev_add ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y))), Spin.ev_mul, Spin.ev_mul] at h
    have h2 : Spin.ev (nphi l mu) K (fun φ => φ y * φ y) ≤ M := hm y (mem_univ y)
    have h3 : Spin.ev (nphi l mu) K (fun φ => φ m * φ m) = M := rfl
    have h4 : G (nphi l mu) K m y = Spin.ev (nphi l mu) K (fun φ => φ m * φ y) := rfl
    rw [h4]; linarith
  -- the fourth moment
  set F := Spin.ev (nphi l mu) K fun φ => φ m ^ 4 with hF
  have four : 2 * M * M - M ^ 2 ≤ F := by
    have t1 : Tm (nsq (ι := V)) fun φ => 2 * M * (φ m * φ m) := (Tm.const (2 * M)).mul ((co m).mul (co m))
    have h := ev_mono t1 (Tm.add N ((co m).pow 4) (Tm.const (M ^ 2))) fun φ => by nlinarith [sq_nonneg (φ m ^ 2 - M)]
    have c : Spin.ev (nphi l mu) K (fun _ => M ^ 2) = M ^ 2 := by
      have := Spin.ev_mul (ρ := nphi l mu) K (M ^ 2) fun _ => 1
      rw [ev_one] at this; simpa using this
    rw [Spin.ev_mul, ev_add ((co m).pow 4) (Tm.const (M ^ 2)), c] at h
    have h3 : Spin.ev (nphi l mu) K (fun φ => φ m * φ m) = M := rfl
    rw [h3] at h; linarith
  -- the scaling inequality
  have S := scale_ineq (mu := mu) hl (J := K) Ks m
  have E : Spin.ev (nphi l mu) K (Dl l mu K m) = 15 / 16 * l * F + 3 / 8 * mu * M - 1 / 2 * ∑ y, K m y * G (nphi l mu) K m y + 1 / 8 * K m m * M := by
    have ts : Tm (nsq (ι := V)) fun φ => ∑ y, K m y * (φ m * φ y) := Tm.sum N _ fun y => (Tm.const _).mul ((co m).mul (co y))
    have tm := (co m).mul (co m)
    have e : Dl l mu K m = fun φ => ((15 / 16 * l * φ m ^ 4 + 3 / 8 * mu * (φ m * φ m)) + -(1 / 2) * ∑ y, K m y * (φ m * φ y)) + 1 / 8 * K m m * (φ m * φ m) := by
      ext φ; unfold Dl; ring
    rw [e, ev_add (Tm.add N (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts)) ((Tm.const _).mul tm),
      ev_add (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts),
      ev_add ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm), Spin.ev_mul, Spin.ev_mul, Spin.ev_mul, Spin.ev_mul,
      Spin.ev_sum L K _ fun y => (Tm.const _).mul ((co m).mul (co y))]
    simp only [Spin.ev_mul]
    change 15 / 16 * l * F + 3 / 8 * mu * M + -(1 / 2) * ∑ y, K m y * G (nphi l mu) K m y + 1 / 8 * K m m * M = _
    ring
  rw [E] at S
  have sm : ∑ y, K m y * G (nphi l mu) K m y ≤ B * M := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (off y) (K0 m y)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hB m) M0
  have mm : -(mu * M) ≤ |mu| * M := by have := mul_le_mul_of_nonneg_right (neg_le_abs mu) M0; linarith
  have D0 : 0 ≤ 1 / 8 * K m m * M := by have := K0 m m; positivity
  rcases le_total M 1 with k | k
  · exact k.trans (le_add_of_nonneg_left (by positivity))
  · have q : 15 / 16 * l * M ^ 2 ≤ (1 + |mu| + B) * M := by
      have := mul_le_mul_of_nonneg_left (show M ^ 2 ≤ F by linarith) (by positivity : 0 ≤ 15 / 16 * l)
      have := mul_nonneg (abs_nonneg mu) M0
      have := mul_nonneg B0 M0
      linarith
    have q2 : 15 / 16 * l * M ≤ 1 + |mu| + B := le_of_mul_le_mul_right (by linarith) (by linarith : 0 < M)
    have q3 : M ≤ (1 + |mu| + B) * (16 / (15 * l)) := by
      have := mul_le_mul_of_nonneg_right q2 (by positivity : 0 ≤ 16 / (15 * l))
      calc M = 15 / 16 * l * M * (16 / (15 * l)) := by field_simp
        _ ≤ _ := this
    linarith

/-- The same bound off the diagonal. -/
lemma off_row (hl : 0 < l) {V : Type} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} (K0 : ∀ x y, 0 ≤ K x y) (Ks : ∀ x y, K x y = K y x) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ x, ∑ y, K x y ≤ B) (x y : V) :
    G (nphi l mu) K x y ≤ (1 + |mu| + B) * (16 / (15 * l)) + 1 := by
  have L := nphi_law (mu := mu) hl
  have b1 := diag_row (mu := mu) hl K0 Ks B0 hB x
  have b2 := diag_row (mu := mu) hl K0 Ks B0 hB y
  have N := PhiFour.nsq_nonneg (ι := V)
  have co := fun x : V => Spin.tm_coord (ι := V) x
  have t1 := Tm.add N ((Tm.const (1 / 2)).mul ((co x).mul (co x))) ((Tm.const (1 / 2)).mul ((co y).mul (co y)))
  have h : Spin.ev (nphi l mu) K (fun φ => φ x * φ y) ≤ Spin.ev (nphi l mu) K fun φ => 1 / 2 * (φ x * φ x) + 1 / 2 * (φ y * φ y) :=
    div_le_div_of_nonneg_right (integral_mono (Spin.ev_int L K ((co x).mul (co y))) (Spin.ev_int L K t1) fun φ =>
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (φ x - φ y)]) (Real.exp_pos _).le) (Spin.Z_pos L K).le
  have e : Spin.ev (nphi l mu) K (fun φ => 1 / 2 * (φ x * φ x) + 1 / 2 * (φ y * φ y)) = 1 / 2 * G (nphi l mu) K x x + 1 / 2 * G (nphi l mu) K y y := by
    unfold G
    rw [← Spin.ev_mul, ← Spin.ev_mul]
    unfold Spin.ev
    simp only [add_mul]
    rw [integral_add (Spin.ev_int L K ((Tm.const (1 / 2)).mul ((co x).mul (co x)))) (Spin.ev_int L K ((Tm.const (1 / 2)).mul ((co y).mul (co y)))), add_div]
  rw [e] at h
  change Spin.ev (nphi l mu) K (fun φ => φ x * φ y) ≤ _
  linarith

end DSTriviality.GS

namespace DSTriviality.Tile

open PhiFour Spin
open Current (Z4)

variable {ρ : Measure ℝ}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the partition function. -/
noncomputable def LZ (ρ : Measure ℝ) (M : Matrix ι ι ℝ) : ℝ := Real.log (∫ φ, Real.exp (pair M φ) ∂free ι ρ)

lemma tm_pair (D : Matrix ι ι ℝ) : Tm (nsq (ι := ι)) (pair D) := by
  have N := nsq_nonneg (ι := ι)
  have := (Tm.const (N := nsq (ι := ι)) (1 / 2)).mul (Tm.sum N univ fun x => Tm.sum N univ fun y => (Tm.const (D x y)).mul ((tm_coord x).mul (tm_coord y)))
  refine (congrArg (Tm (nsq (ι := ι))) (funext fun φ => ?_)).mp this
  unfold pair; simp only [mul_assoc]

/-- The energy in terms of the two-point function. -/
lemma ev_pair (hρ : Law ρ) (M D : Matrix ι ι ℝ) : ev ρ M (pair D) = 1 / 2 * ∑ x, ∑ y, D x y * G ρ M x y := by
  have N := nsq_nonneg (ι := ι)
  have e : pair D = fun φ : ι → ℝ => 1 / 2 * ∑ x, ∑ y, D x y * (φ x * φ y) := by ext φ; unfold pair; simp only [mul_assoc]
  rw [e, ev_mul, ev_sum hρ _ _ fun x => Tm.sum N univ fun y => (Tm.const (D x y)).mul ((tm_coord x).mul (tm_coord y))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [ev_sum hρ _ _ fun y => (Tm.const (D x y)).mul ((tm_coord x).mul (tm_coord y))]
  exact sum_congr rfl fun y _ => ev_mul _ _ _

/-- **Convexity of the free energy**, from below. -/
theorem free_low (hρ : Law ρ) (M D : Matrix ι ι ℝ) : ev ρ M (pair D) ≤ LZ ρ (M + D) - LZ ρ M := by
  have Z := Z_pos (ι := ι) hρ M
  have Z' := Z_pos (ι := ι) hρ (M + D)
  set a := ev ρ M (pair D) with ha
  have pa : ∀ φ : ι → ℝ, pair (M + D) φ = pair M φ + pair D φ := fun φ => by
    have := pair_add_smul M D 1 φ; rwa [one_smul, one_mul] at this
  have i1 : Integrable (fun φ : ι → ℝ => pair D φ * Real.exp (pair M φ)) (free ι ρ) := ev_int hρ M (tm_pair D)
  have i0 : Integrable (fun φ : ι → ℝ => Real.exp (pair M φ)) (free ι ρ) := by simpa using ev_int hρ M (Tm.const 1)
  have i2 : Integrable (fun φ : ι → ℝ => Real.exp (pair (M + D) φ)) (free ι ρ) := by simpa using ev_int hρ (M + D) (Tm.const 1)
  have aZ : ∫ φ, pair D φ * Real.exp (pair M φ) ∂free ι ρ = a * ∫ φ, Real.exp (pair M φ) ∂free ι ρ := by rw [ha]; unfold ev; rw [div_mul_cancel₀ _ Z.ne']
  have key : Real.exp a * ∫ φ, Real.exp (pair M φ) ∂free ι ρ ≤ ∫ φ, Real.exp (pair (M + D) φ) ∂free ι ρ := by
    have : ∫ φ, (Real.exp a * (1 - a) * Real.exp (pair M φ) + Real.exp a * (pair D φ * Real.exp (pair M φ))) ∂free ι ρ ≤ ∫ φ, Real.exp (pair (M + D) φ) ∂free ι ρ := by
      refine integral_mono ((i0.const_mul _).add (i1.const_mul _)) i2 fun φ => ?_
      dsimp only
      rw [pa, Real.exp_add]
      have h := Real.add_one_le_exp (pair D φ - a)
      have h2 : Real.exp (pair D φ) = Real.exp a * Real.exp (pair D φ - a) := by rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      have := mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos a).le (Real.exp_pos (pair M φ)).le)
      linarith
    rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, aZ] at this
    linarith
  unfold LZ
  rw [le_sub_iff_add_le, Real.le_log_iff_exp_le Z', Real.exp_add, Real.exp_log Z]
  exact key

/-- **Convexity of the free energy**, from above. -/
theorem free_up (hρ : Law ρ) (M D : Matrix ι ι ℝ) : LZ ρ (M + D) - LZ ρ M ≤ ev ρ (M + D) (pair D) := by
  have h := free_low hρ (M + D) (-D)
  rw [add_neg_cancel_right] at h
  have e : ev ρ (M + D) (pair (-D)) = -ev ρ (M + D) (pair D) := by
    rw [ev_pair hρ, ev_pair hρ]; simp only [Matrix.neg_apply, neg_mul, sum_neg_distrib, mul_neg]
  linarith

end

section block
variable {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

lemma pair_sum {M : Matrix (A ⊕ C) (A ⊕ C) ℝ} (h1 : ∀ a c, M (.inl a) (.inr c) = 0) (h2 : ∀ a c, M (.inr c) (.inl a) = 0) (φ : A ⊕ C → ℝ) :
    pair M φ = pair (fun a b => M (.inl a) (.inl b)) (fun u => φ (.inl u)) + pair (fun a b => M (.inr a) (.inr b)) fun u => φ (.inr u) := by
  unfold pair
  simp only [Fintype.sum_sum_type, h1, h2, zero_mul, sum_const_zero, add_zero, zero_add]
  ring

lemma G_sum (hρ : Law ρ) {M : Matrix (A ⊕ C) (A ⊕ C) ℝ} (h1 : ∀ a c, M (.inl a) (.inr c) = 0) (h2 : ∀ a c, M (.inr c) (.inl a) = 0) (x y : A) :
    G ρ M (.inl x) (.inl y) = G ρ (fun a b => M (.inl a) (.inl b)) x y := by
  have := hρ.fin
  set K : Matrix A A ℝ := fun a b => M (.inl a) (.inl b)
  set L : Matrix C C ℝ := fun a b => M (.inr a) (.inr b)
  have I : ∀ f : (A → ℝ) → ℝ, ∫ φ, f (fun u => φ (.inl u)) * Real.exp (pair M φ) ∂free (A ⊕ C) ρ
      = (∫ φ, f φ * Real.exp (pair K φ) ∂free A ρ) * ∫ φ, Real.exp (pair L φ) ∂free C ρ := fun f => by
    rw [← integral_prod_mul, ← (measurePreserving_sumPiEquivProdPi (X := fun _ : A ⊕ C => ℝ) fun _ => ρ).integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [pair_sum h1 h2, Real.exp_add, ← mul_assoc]
    rfl
  have Z := I fun _ => 1
  simp only [one_mul] at Z
  have N := I fun φ => φ x * φ y
  unfold G ev
  rw [N, Z, mul_div_mul_right _ _ (Z_pos hρ L).ne']
end block

/-- **Spins without couplings to the rest.** -/
theorem gV_block (hρ : Law ρ) {K : Z4 → Z4 → ℝ} {U V : Finset Z4} (UV : U ⊆ V) (h1 : ∀ a ∈ U, ∀ c ∈ V, c ∉ U → K a c = 0) (h2 : ∀ a ∈ U, ∀ c ∈ V, c ∉ U → K c a = 0) {x y : Z4}
    (hx : x ∈ U) (hy : y ∈ U) : gV ρ K V x y = gV ρ K U x y := by
  classical
  let e : U ⊕ (V \ U : Finset Z4) ≃ V :=
    ⟨Sum.elim (fun a => ⟨a, UV a.2⟩) fun c => ⟨c, (mem_sdiff.1 c.2).1⟩, fun b => if h : b.1 ∈ U then .inl ⟨b, h⟩ else .inr ⟨b, mem_sdiff.2 ⟨b.2, h⟩⟩,
      by
        rintro (a | c)
        · simp
        · have := (mem_sdiff.1 c.2).2; simp [this],
      fun b => by by_cases h : b.1 ∈ U <;> simp [h]⟩
  unfold gV
  rw [dite_eq_left ⟨UV hx, UV hy⟩, dite_eq_left ⟨hx, hy⟩]
  have q := ev_equiv hρ e (fun a b => K a b) fun φ => φ (.inl ⟨x, hx⟩) * φ (.inl ⟨y, hy⟩)
  refine q.trans ?_
  exact G_sum hρ (M := fun a b => K (e a) (e b)) (fun a c => h1 _ a.2 _ (mem_sdiff.1 c.2).1 (mem_sdiff.1 c.2).2) (fun a c => h2 _ a.2 _ (mem_sdiff.1 c.2).1 (mem_sdiff.1 c.2).2) ⟨x, hx⟩ ⟨y, hy⟩

end DSTriviality.Tile
