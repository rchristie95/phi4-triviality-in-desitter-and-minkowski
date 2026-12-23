import DSTriviality.SphereFold

/-!
# Griffiths' second inequality for the four-point function

The same argument as in `Spin.lean` and `SphereFold.lean`, for the product of four spins, and the limit of infinite volume (`g4V_mono`).
Symmetries of the couplings are symmetries of the correlations in infinite volume (`gInf_equiv`).
-/

open Real MeasureTheory Filter
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section
variable {ρ ν : Measure ℝ} (hρ : Law ρ) (hν : Law ν)
include hρ hν

/-- Comparison of the expectations of `f`, if `f(φ) - f(φ')` is a polynomial with non-negative coefficients in the sums and differences. -/
theorem compare_gen (h : ∀ m n : ℕ, 0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod ν)
    {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) {f : (ι → ℝ) → ℝ} (hf : Tm (nsq (ι := ι)) f)
    {q : (ι × Fin 2 → ℝ) → ℝ} (hq : Pos q) (qe : ∀ e : (ι → ℝ) × (ι → ℝ), q (fun k => sd k e) = f e.1 - f e.2) :
    ev ν J' f ≤ ev ρ J f := by
  have := hρ.fin
  have := hν.fin
  set m : Measure ((ι → ℝ) × (ι → ℝ)) := (free ι ρ).prod (free ι ν)
  set N : (ι → ℝ) × (ι → ℝ) → ℝ := fun e => nsq e.1 + nsq e.2
  have hN : ∀ e, 0 ≤ N e := fun e => add_nonneg (nsq_nonneg _) (nsq_nonneg _)
  have hm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) m := fun c =>
    ((nsq_int hρ c).mul_prod (nsq_int hν c)).congr (ae_of_all _ fun e => by simp only [N, mul_add, exp_add])
  have t1 : ∀ x, Tm N (fun e => e.1 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.1 x).trans (le_add_of_nonneg_right (nsq_nonneg _))
  have t2 : ∀ x, Tm N (fun e => e.2 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.2 x).trans (le_add_of_nonneg_left (nsq_nonneg _))
  have hX : ∀ k, Tm N (sd (ι := ι) k) := by
    rintro ⟨x, i⟩
    unfold sd
    split_ifs
    · exact Tm.add hN (t1 x) (t2 x)
    · simpa [sub_eq_add_neg] using Tm.add hN (t1 x) ((Tm.const (-1)).mul (t2 x))
  -- moments
  have mom : ∀ a : ι × Fin 2 → ℕ, 0 ≤ ∫ e, ∏ k, sd k e ^ a k ∂m := fun a => by
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ρ) (fun _ => ν)
    rw [← mp.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)]
    have e1 : ∀ g : ι → ℝ × ℝ, ∏ k, sd k (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) ^ a k
        = ∏ i, (((g i).1 + (g i).2) ^ a (i, 0) * ((g i).1 - (g i).2) ^ a (i, 1)) := fun g => by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      rfl
    simp only [e1]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (f := fun i (e : ℝ × ℝ) => (e.1 + e.2) ^ a (i, 0) * (e.1 - e.2) ^ a (i, 1))]
    exact Finset.prod_nonneg fun i _ => h _ _
  -- the exponent and the observable
  set p : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, ((J x y + J' x y) * (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1))
      + (J x y - J' x y) * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0)))
  have hp : Pos p := (Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y =>
    ((Pos.const (add_nonneg ((h0 x y).trans (hJ x y)) (h0 x y))).mul
        (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (sub_nonneg.2 (hJ x y))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))
  have pe : ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = pair J e.1 + pair J' e.2 := fun e => (pair_sd J J' e).symm
  set A := ∑ i, ∑ j, |J i j|
  set A' := ∑ i, ∑ j, |J' i j|
  have A0 : 0 ≤ A := by positivity
  have A0' : 0 ≤ A' := by positivity
  have key := moments_exp_nonneg hN hm hX mom hq hp (add_nonneg A0 A0') fun e => by
    rw [pe]
    refine (abs_add_le _ _).trans ((add_le_add (pair_bound J e.1) (pair_bound J' e.2)).trans ?_)
    nlinarith [mul_nonneg A0 (nsq_nonneg e.2), mul_nonneg A0' (nsq_nonneg e.1)]
  simp only [pe, qe, exp_add] at key
  -- back to the two models
  have i1 := ev_int hρ J hf
  have i2 := ev_int hν J' hf
  have z1 := Tm.int (nsq_int hρ) (tm_exp J)
  have z2 := Tm.int (nsq_int hν) (tm_exp J')
  have s : (fun e : (ι → ℝ) × (ι → ℝ) => (f e.1 - f e.2) * (exp (pair J e.1) * exp (pair J' e.2)))
      = fun e => (f e.1 * exp (pair J e.1)) * exp (pair J' e.2)
        - exp (pair J e.1) * (f e.2 * exp (pair J' e.2)) := by ext e; ring
  rw [s, integral_sub (i1.mul_prod z2) (z1.mul_prod i2),
    integral_prod_mul (fun φ : ι → ℝ => f φ * exp (pair J φ)) (fun φ => exp (pair J' φ)),
    integral_prod_mul (fun φ : ι → ℝ => exp (pair J φ)) (fun φ => f φ * exp (pair J' φ))] at key
  rw [ev, ev, div_le_div_iff₀ (Z_pos hν J') (Z_pos hρ J)]
  linarith

end

section
variable {ρ : Measure ℝ}

/-- The four-point function. -/
noncomputable def G4 (ρ : Measure ℝ) (J : Matrix ι ι ℝ) (x y z t : ι) : ℝ := ev ρ J fun φ => φ x * φ y * (φ z * φ t)

lemma tm4 (x y z t : ι) : Tm (nsq (ι := ι)) fun φ => φ x * φ y * (φ z * φ t) :=
  ((tm_coord x).mul (tm_coord y)).mul ((tm_coord z).mul (tm_coord t))

theorem griffiths4 (hρ : Law ρ) {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) (x y z t : ι) :
    G4 ρ J' x y z t ≤ G4 ρ J x y z t := by
  have c := fun k : ι × Fin 2 => Pos.coord k
  refine compare_gen hρ hρ (same_moments hρ) h0 hJ (tm4 x y z t)
    (q := fun X => 1 / 8 * ((X (x, 1) * X (y, 0) + X (x, 0) * X (y, 1)) * (X (z, 0) * X (t, 0) + X (z, 1) * X (t, 1))
      + (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1)) * (X (z, 1) * X (t, 0) + X (z, 0) * X (t, 1))))
    ((Pos.const (by norm_num)).mul (.add (.mul (.add (.mul (c _) (c _)) (.mul (c _) (c _))) (.add (.mul (c _) (c _)) (.mul (c _) (c _))))
      (.mul (.add (.mul (c _) (c _)) (.mul (c _) (c _))) (.add (.mul (c _) (c _)) (.mul (c _) (c _)))))) fun e => ?_
  simp only [sd, ite_true, one_ne_zero, ite_false]; ring

theorem G4_nonneg (hρ : Law ρ) {J : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J x y) (x y z t : ι) : 0 ≤ G4 ρ J x y z t := by
  have := hρ.fin
  refine div_nonneg ?_ (Z_pos hρ J).le
  have hN := nsq_nonneg (ι := ι)
  refine moments_exp_nonneg hN (nsq_int hρ) tm_coord (fun a => ?_) (q := fun X => X x * X y * (X z * X t)) (p := pair J)
    (((Pos.coord x).mul (.coord y)).mul ((Pos.coord z).mul (.coord t))) (pos_pair h0) (c := ∑ i, ∑ j, |J i j|) (by positivity) (pair_bound J)
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => ρ) (f := fun i (e : ℝ) => e ^ a i)
  rw [h]
  refine Finset.prod_nonneg fun i _ => ?_
  rcases Nat.even_or_odd (a i) with k | k
  · exact integral_nonneg fun e => k.pow_nonneg _
  · have m := hρ.even.integral_comp' (f := MeasurableEquiv.neg ℝ) (fun e : ℝ => e ^ a i)
    change ∫ e : ℝ, (-e) ^ a i ∂ρ = _ at m
    simp only [k.neg_pow, integral_neg] at m
    linarith

lemma ev_ext0 (hρ : Law ρ) (e : ι ↪ κ) (K : Matrix κ κ ℝ) (f : (ι → ℝ) → ℝ) :
    ev ρ (ext0 e K) (fun φ => f fun x => φ (e x)) = ev ρ (fun x y => K (e x) (e y)) f := by
  have := hρ.fin
  obtain ⟨c, c0, hc⟩ := integral_embed (ρ := ρ) e
  simp only [ev, pair_ext0]
  rw [hc fun φ => f φ * exp (pair (fun x y => K (e x) (e y)) φ),
    hc fun φ => exp (pair (fun x y => K (e x) (e y)) φ), mul_div_mul_left _ _ (c0 hρ.ne)]

/-- Renaming the sites. -/
lemma ev_equiv (hρ : Law ρ) (e : ι ≃ κ) (K : Matrix κ κ ℝ) (f : (ι → ℝ) → ℝ) :
    ev ρ K (fun φ => f fun x => φ (e x)) = ev ρ (fun x y => K (e x) (e y)) f := by
  have h := ev_ext0 hρ e.toEmbedding K f
  have k : ext0 e.toEmbedding K = K := by
    ext a b
    have m : ∀ a : κ, a ∈ Finset.univ.map e.toEmbedding := fun a => Finset.mem_map.2 ⟨e.symm a, Finset.mem_univ _, by simp⟩
    unfold ext0
    rw [ite_eq_left ⟨m a, m b⟩]
  rw [k] at h
  exact h

theorem G4_embed (hρ : Law ρ) (e : ι ↪ κ) {K : Matrix κ κ ℝ} (h0 : ∀ x y, 0 ≤ K x y) (x y z t : ι) :
    G4 ρ (fun x y => K (e x) (e y)) x y z t ≤ G4 ρ K (e x) (e y) (e z) (e t) := by
  have h : G4 ρ (ext0 e K) (e x) (e y) (e z) (e t) = G4 ρ (fun x y => K (e x) (e y)) x y z t := ev_ext0 hρ e K fun φ => φ x * φ y * (φ z * φ t)
  rw [← h]
  refine griffiths4 hρ (fun a b => ?_) (fun a b => ?_) _ _ _ _ <;> unfold ext0 <;> split_ifs
  · exact h0 _ _
  · exact le_rfl
  · exact le_rfl
  · exact h0 _ _

end

/-! ## Finite and infinite volume -/

variable {d : ℕ} {ρ : Measure ℝ} {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}

/-- The four-point function in the finite set `V` with free boundary, zero outside. -/
noncomputable def g4V (ρ : Measure ℝ) (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (V : Finset (Fin d → ℤ)) (x y z t : Fin d → ℤ) : ℝ :=
  if h : (x ∈ V ∧ y ∈ V) ∧ z ∈ V ∧ t ∈ V then G4 (ι := V) ρ (fun a b => K a b) ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ ⟨z, h.2.1⟩ ⟨t, h.2.2⟩ else 0

/-- The four-point function in infinite volume. -/
noncomputable def g4Inf (ρ : Measure ℝ) (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x y z t : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ V, ENNReal.ofReal (g4V ρ K V x y z t)

theorem g4V_mono (hρ : Law ρ) (h0 : ∀ x y, 0 ≤ K x y) {V W : Finset (Fin d → ℤ)} (h : V ⊆ W) (x y z t : Fin d → ℤ) :
    g4V ρ K V x y z t ≤ g4V ρ K W x y z t := by
  by_cases hx : (x ∈ V ∧ y ∈ V) ∧ z ∈ V ∧ t ∈ V
  · have hw : (x ∈ W ∧ y ∈ W) ∧ z ∈ W ∧ t ∈ W := ⟨⟨h hx.1.1, h hx.1.2⟩, h hx.2.1, h hx.2.2⟩
    unfold g4V
    rw [dite_eq_left hx, dite_eq_left hw]
    exact G4_embed hρ (Function.Embedding.mk (fun a : V => (⟨a, h a.2⟩ : W)) fun a b e => Subtype.ext (by simpa using e))
      (K := fun a b : W => K a b) (fun _ _ => h0 _ _) ⟨x, hx.1.1⟩ ⟨y, hx.1.2⟩ ⟨z, hx.2.1⟩ ⟨t, hx.2.2⟩
  · conv_lhs => rw [g4V, dite_eq_right hx]
    unfold g4V
    split_ifs
    · exact G4_nonneg hρ (fun _ _ => h0 _ _) _ _ _ _
    · exact le_rfl

/-- The two-point function increases with the couplings, in infinite volume. -/
theorem gInf_le (hρ : Law ρ) {K' : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (h0 : ∀ x y, 0 ≤ K' x y) (h : ∀ x y, K' x y ≤ K x y) (x y : Fin d → ℤ) :
    gInf ρ K' x y ≤ gInf ρ K x y := by
  refine iSup_mono fun V => ENNReal.ofReal_le_ofReal ?_
  unfold gV
  split_ifs
  · exact griffiths2 hρ (fun _ _ => h0 _ _) (fun _ _ => h _ _) _ _
  · exact le_rfl

/-- A symmetry of the couplings is one of the two-point function. -/
theorem gInf_equiv (hρ : Law ρ) (σ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (h : ∀ x y, K (σ x) (σ y) = K x y) (x y : Fin d → ℤ) :
    gInf ρ K (σ x) (σ y) = gInf ρ K x y := by
  have one : ∀ V : Finset (Fin d → ℤ), gV ρ K (V.map σ.toEmbedding) (σ x) (σ y) = gV ρ K V x y := fun V => by
    have m : ∀ x, σ x ∈ V.map σ.toEmbedding ↔ x ∈ V := fun x => by simp
    unfold gV
    by_cases hx : x ∈ V ∧ y ∈ V
    · have hw : σ x ∈ V.map σ.toEmbedding ∧ σ y ∈ V.map σ.toEmbedding := ⟨(m x).2 hx.1, (m y).2 hx.2⟩
      rw [dite_eq_left hx, dite_eq_left hw]
      let e : V ≃ (V.map σ.toEmbedding : Finset (Fin d → ℤ)) :=
        ⟨fun a => ⟨σ a, (m a).2 a.2⟩, fun b => ⟨σ.symm b, (m _).1 (by rw [σ.apply_symm_apply]; exact b.2)⟩,
          fun a => Subtype.ext (σ.symm_apply_apply _), fun b => Subtype.ext (σ.apply_symm_apply _)⟩
      have := ev_equiv hρ e (fun a b => K a b) fun φ => φ ⟨x, hx.1⟩ * φ ⟨y, hx.2⟩
      refine this.trans ?_
      unfold G
      congr 1
      ext a b
      exact h a b
    · rw [dite_eq_right hx, dite_eq_right fun k => hx ⟨(m x).1 k.1, (m y).1 k.2⟩]
  unfold gInf
  refine le_antisymm (iSup_le fun V => ?_) (iSup_le fun V => ?_)
  · have e : (V.map σ.symm.toEmbedding).map σ.toEmbedding = V := by ext a; simp
    rw [← e, one]
    exact le_iSup (fun V => ENNReal.ofReal (gV ρ K V x y)) _
  · rw [← one]
    exact le_iSup (fun V => ENNReal.ofReal (gV ρ K V (σ x) (σ y))) _

end DSTriviality.Spin
