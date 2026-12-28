import DSTriviality.PhiMoments
import DSTriviality.RegionStep
/-!
# Package B-b, part 1: parts that are not coupled; a crude bound of the two-point function

`bxS_embed`: averages of functions of the fields on a part that is not coupled to the rest are those of the part.
`bxS_S2_le`: `⟨φ_x φ_y⟩ ≤ M` where `M` depends on `l`, a lower bound of the site mass, and the sum of the couplings of one site only.
-/
open MeasureTheory Finset
namespace Rg
open DSTriviality DSTriviality.PhiFour

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Fubini for the part `range e` and the rest. -/
lemma bxS_fub (e : κ ↪ ι) (f : (κ → ℝ) → ℝ) (g : ({i // i ∉ Set.range e} → ℝ) → ℝ) :
    ∫ φ : ι → ℝ, f (fun x => φ (e x)) * g (fun x => φ x.1) = (∫ ψ, f ψ) * ∫ χ, g χ := by
  classical
  let σ : κ ⊕ {i // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : ∀ x, σ (Sum.inl x) = e x := fun x => rfl
  have h2 : ∀ x : {i // i ∉ Set.range e}, σ (Sum.inr x) = x.1 := fun x => rfl
  have m1 := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ
  have m2 := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : κ ⊕ {i // i ∉ Set.range e} => ℝ
  rw [← m1.integral_comp', ← m2.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have k1 : ∀ (p : (κ → ℝ) × ({i // i ∉ Set.range e} → ℝ)) (x : κ),
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ) ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ {i // i ∉ Set.range e} => ℝ).symm p) (e x) = p.1 x := fun p x => by
    rw [← h1 x]; exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) σ _ (Sum.inl x)
  have k2 : ∀ (p : (κ → ℝ) × ({i // i ∉ Set.range e} → ℝ)) (x : {i // i ∉ Set.range e}),
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ) ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ {i // i ∉ Set.range e} => ℝ).symm p) x.1 = p.2 x := fun p x => by
    rw [← h2 x]; exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) σ _ (Sum.inr x)
  simp only [k1, k2]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul f g

lemma bxS_sum (e : κ ↪ ι) (g : ι → ℝ) : ∑ i, g i = ∑ x, g (e x) + ∑ i : {i // i ∉ Set.range e}, g i.1 := by
  classical
  let σ : κ ⊕ {i // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  rw [← Equiv.sum_comp σ g, Fintype.sum_sum_type]
  rfl

/-- **Averages over a part that is not coupled to the rest.** -/
theorem bxS_embed (e : κ ↪ ι) {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : ∀ x i, i ∉ Set.range e → K (e x) i = 0 ∧ K i (e x) = 0) (f : (κ → ℝ) → ℝ) :
    avg lam b K (fun φ => f fun x => φ (e x)) = avg (fun x => lam (e x)) (fun x => b (e x)) (Matrix.of fun x y => K (e x) (e y)) f := by
  classical
  set R := {i // i ∉ Set.range e}
  have w : ∀ φ : ι → ℝ, weight lam b K φ = weight (fun x => lam (e x)) (fun x => b (e x)) (Matrix.of fun x y => K (e x) (e y)) (fun x => φ (e x))
      * weight (fun i : R => lam i.1) (fun i : R => b i.1) (Matrix.of fun x y : R => K x.1 y.1) (fun x => φ x.1) := fun φ => by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    unfold site pair
    rw [bxS_sum e fun i => lam i / 4 * φ i ^ 4 + b i / 2 * φ i ^ 2, bxS_sum e fun i => ∑ j, K i j * φ i * φ j]
    have a1 : ∀ x, ∑ j, K (e x) j * φ (e x) * φ j = ∑ y, K (e x) (e y) * φ (e x) * φ (e y) := fun x => by
      rw [bxS_sum e]
      rw [Finset.sum_eq_zero (s := univ) (f := fun i : R => K (e x) i.1 * φ (e x) * φ i.1) fun i _ => by rw [(hK x i.1 i.2).1]; ring, add_zero]
    have a2 : ∀ i : R, ∑ j, K i.1 j * φ i.1 * φ j = ∑ j : R, K i.1 j.1 * φ i.1 * φ j.1 := fun i => by
      rw [bxS_sum e]
      rw [Finset.sum_eq_zero (s := univ) (f := fun y => K i.1 (e y) * φ i.1 * φ (e y)) fun y _ => by rw [(hK y i.1 i.2).2]; ring, zero_add]
    simp only [a1, a2, Matrix.of_apply]
    ring
  have q := part_pos (lam := fun i : R => lam i.1) (b := fun i : R => b i.1) (fun i => hl _) (Matrix.of fun x y : R => K x.1 y.1)
  have F : ∀ f : (κ → ℝ) → ℝ, ∫ φ : ι → ℝ, f (fun x => φ (e x)) * weight lam b K φ = (∫ ψ, f ψ * weight (fun x => lam (e x)) (fun x => b (e x)) (Matrix.of fun x y => K (e x) (e y)) ψ)
      * ∫ χ, weight (fun i : R => lam i.1) (fun i : R => b i.1) (Matrix.of fun x y : R => K x.1 y.1) χ := fun f => by
    rw [← bxS_fub e]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [w]; ring)
  have F1 := F fun _ => 1
  simp only [one_mul] at F1
  unfold avg
  rw [F, F1, mul_div_mul_right _ _ q.ne']

/-- The two-point function of a part that is not coupled to the rest. -/
theorem bxS_S2_embed (e : κ ↪ ι) {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : ∀ x i, i ∉ Set.range e → K (e x) i = 0 ∧ K i (e x) = 0) (x y : κ) :
    S2 lam b K (e x) (e y) = S2 (fun x => lam (e x)) (fun x => b (e x)) (Matrix.of fun x y => K (e x) (e y)) x y :=
  bxS_embed e hl hK fun ψ => ψ x * ψ y

/-- The site term as a mass. -/
lemma bxS_S2_diag (lam b w : ι → ℝ) (M : Matrix ι ι ℝ) (x y : ι) : S2 lam b (M + Matrix.diagonal w) x y = S2 lam (fun i => b i - w i) M x y := by
  unfold S2 avg; rw [weight_diagonal]

lemma bxS_avg_diag (lam b w : ι → ℝ) (M : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : avg lam b (M + Matrix.diagonal w) f = avg lam (fun i => b i - w i) M f := by
  unfold avg; rw [weight_diagonal]

/-- The two-point function falls when the site mass grows. -/
theorem bxS_S2_anti {lam b b' : ι → ℝ} (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (h : ∀ i, b i ≤ b' i) (x y : ι) : S2 lam b' K x y ≤ S2 lam b K x y := by
  have e : S2 lam b K x y = S2 lam b' (K + Matrix.diagonal fun i => b' i - b i) x y := by
    rw [bxS_S2_diag]; congr 1; ext i; ring
  rw [e]
  exact S2_mono hl hK (fun x y => by
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    have := h x
    split_ifs <;> linarith) x y
end

section
open Phi4 GS
open Spin (Tm)
variable {V : Type} [Fintype V] [DecidableEq V] {l mu : ℝ}

/-- The bound of the two-point function. -/
noncomputable def bxS_M (l mu B : ℝ) : ℝ := (1 + |mu| + B) * (16 / (15 * l)) + 1

/-- The proof is that of `diag_bound`, for general couplings. -/
lemma bxS_diag (hl : 0 < l) {K : Matrix V V ℝ} (K0 : EntryNonneg K) (sK : K.IsSymm) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ x, ∑ y, K x y ≤ B) (x : V) :
    Spin.G (nphi l mu) K x x ≤ bxS_M l mu B := by
  have L := nphi_law (mu := mu) hl
  have N := PhiFour.nsq_nonneg (ι := V)
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun x => Spin.G (nphi l mu) K x x) ⟨x, mem_univ x⟩
  refine (hm x (mem_univ x)).trans ?_
  set M := Spin.G (nphi l mu) K m m with hM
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
  have off : ∀ y, Spin.G (nphi l mu) K m y ≤ M := fun y => by
    have h := ev_mono ((co m).mul (co y)) (Tm.add N ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y)))) fun φ => by
      nlinarith [sq_nonneg (φ m - φ y)]
    rw [ev_add ((Tm.const (1 / 2)).mul ((co m).mul (co m))) ((Tm.const (1 / 2)).mul ((co y).mul (co y))), Spin.ev_mul, Spin.ev_mul] at h
    have h2 : Spin.ev (nphi l mu) K (fun φ => φ y * φ y) ≤ M := hm y (mem_univ y)
    have h3 : Spin.ev (nphi l mu) K (fun φ => φ m * φ m) = M := rfl
    have h4 : Spin.G (nphi l mu) K m y = Spin.ev (nphi l mu) K (fun φ => φ m * φ y) := rfl
    rw [h4]; linarith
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
  have S := scale_ineq (mu := mu) hl (J := K) (fun x y => sK.apply y x) m
  have E : Spin.ev (nphi l mu) K (Dl l mu K m) = 15 / 16 * l * F + 3 / 8 * mu * M - 1 / 2 * ∑ y, K m y * Spin.G (nphi l mu) K m y + 1 / 8 * K m m * M := by
    have ts : Tm (nsq (ι := V)) fun φ => ∑ y, K m y * (φ m * φ y) := Tm.sum N _ fun y => (Tm.const _).mul ((co m).mul (co y))
    have tm := (co m).mul (co m)
    have e : Dl l mu K m = fun φ => ((15 / 16 * l * φ m ^ 4 + 3 / 8 * mu * (φ m * φ m)) + -(1 / 2) * ∑ y, K m y * (φ m * φ y)) + 1 / 8 * K m m * (φ m * φ m) := by
      ext φ; unfold Dl; ring
    rw [e, ev_add (Tm.add N (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts)) ((Tm.const _).mul tm),
      ev_add (Tm.add N ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm)) ((Tm.const _).mul ts),
      ev_add ((Tm.const _).mul ((co m).pow 4)) ((Tm.const _).mul tm), Spin.ev_mul, Spin.ev_mul, Spin.ev_mul, Spin.ev_mul,
      Spin.ev_sum L K _ fun y => (Tm.const _).mul ((co m).mul (co y))]
    simp only [Spin.ev_mul]
    change 15 / 16 * l * F + 3 / 8 * mu * M + -(1 / 2) * ∑ y, K m y * Spin.G (nphi l mu) K m y + 1 / 8 * K m m * M = _
    ring
  rw [E] at S
  have sm : ∑ y, K m y * Spin.G (nphi l mu) K m y ≤ B * M := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (off y) (K0 m y)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hB m) M0
  have mm : -(mu * M) ≤ |mu| * M := by have := mul_le_mul_of_nonneg_right (neg_le_abs mu) M0; linarith
  have D0 : 0 ≤ 1 / 8 * K m m * M := by have := K0 m m; positivity
  have M1 : 1 ≤ bxS_M l mu B := by unfold bxS_M; linarith [show 0 ≤ (1 + |mu| + B) * (16 / (15 * l)) by positivity]
  rcases le_total M 1 with k | k
  · exact k.trans M1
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
    unfold bxS_M; linarith

/-- **The crude bound.** -/
theorem bxS_S2_le (hl : 0 < l) {b : V → ℝ} (hb : ∀ x, mu ≤ b x) {K : Matrix V V ℝ} (K0 : EntryNonneg K) (sK : K.IsSymm) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ x, ∑ y, K x y ≤ B) (x y : V) :
    S2 (fun _ => l) b K x y ≤ bxS_M (l / 4) mu B := by
  have hl4 : 0 < l / 4 := by positivity
  have h1 := bxS_S2_anti (lam := fun _ : V => l) (fun _ => hl) K0 hb
  have d : ∀ x, S2 (fun _ => l) (fun _ => mu) K x x ≤ bxS_M (l / 4) mu B := fun x => by
    have := bxS_diag (mu := mu) hl4 K0 sK B0 hB x
    unfold Spin.G at this
    rw [ev_avg hl4, show 4 * (l / 4) = l by ring] at this
    exact this
  refine (h1 x y).trans ?_
  have t : ∀ x y : V, Tame fun φ : V → ℝ => φ x * φ y := fun x y => (Tame.coord x).mul (.coord y)
  have q : 0 ≤ avg (fun _ => l) (fun _ => mu) K fun φ => (φ x - φ y) ^ 2 := avg_nonneg' (fun _ => hl) _ fun _ => sq_nonneg _
  have e : (avg (fun _ => l) (fun _ => mu) K fun φ => (φ x - φ y) ^ 2) = S2 (fun _ => l) (fun _ => mu) K x x + S2 (fun _ => l) (fun _ => mu) K y y - 2 * S2 (fun _ => l) (fun _ => mu) K x y := by
    have : (fun φ : V → ℝ => (φ x - φ y) ^ 2) = fun φ => (φ x * φ x + φ y * φ y) + (-2) * (φ x * φ y) := by ext φ; ring
    rw [this, avg_add' (fun _ => hl) _ ((t x x).add (t y y)) ((Tame.const (-2)).mul (t x y)), avg_add' (fun _ => hl) _ (t x x) (t y y), avg_smul']
    unfold S2; ring
  rw [e] at q
  linarith [d x, d y]
end
end Rg
