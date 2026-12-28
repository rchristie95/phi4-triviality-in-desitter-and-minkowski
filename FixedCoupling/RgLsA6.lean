import FixedCoupling.RgLsA2
/-!
Package S4b (first half), part 6: **Lemma 6**, the algebra. If every block factor is `≤ e^{-θQ_b}(1+a)(1+a e^{D_b})` and every polymer
`≤ e^{-Q(X)} α_X (s Q(X) + a e^{D(X)})`, `Q(X) = ∑_X Q_b`, then `Q` drops out of the sum over all families.
-/
open Finset
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {β : Type*} [DecidableEq β] {g : SimpleGraph β}

lemma lsA_ext_mono {K K' : Finset β → ℝ≥0∞} {X : Finset β} (h : ∀ Y ⊆ X, Conn g Y → K Y ≤ K' Y) : ext g K X ≤ ext g K' X :=
  prod_le_prod fun Y hY => h Y (alg_mem_comps.1 hY).1 (alg_mem_comps.1 hY).2.1
lemma lsA_circ_mono {I I' : β → ℝ≥0∞} {K K' : Finset β → ℝ≥0∞} {B : Finset β} (hI : ∀ b ∈ B, I b ≤ I' b) (h : ∀ Y ⊆ B, Conn g Y → K Y ≤ K' Y) :
    circ g I K B ≤ circ g I' K' B :=
  sum_le_sum fun X hX => mul_le_mul' (prod_le_prod fun b hb => hI b (mem_sdiff.1 hb).1) (lsA_ext_mono fun Y hY => h Y (hY.trans (mem_powerset.1 hX)))

lemma lsA_circ_ofReal {i : β → ℝ} {k : Finset β → ℝ} (hi : ∀ b, 0 ≤ i b) (hk : ∀ Y, 0 ≤ k Y) (B : Finset β) :
    circ g (fun b => ENNReal.ofReal (i b)) (fun Y => ENNReal.ofReal (k Y)) B = ENNReal.ofReal (circ g i k B) := by
  unfold circ ext
  rw [ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (prod_nonneg fun b _ => hi b) (prod_nonneg fun Y _ => hk Y)]
  refine sum_congr rfl fun X _ => ?_
  rw [ENNReal.ofReal_mul (prod_nonneg fun b _ => hi b), ENNReal.ofReal_prod_of_nonneg fun b _ => hi b, ENNReal.ofReal_prod_of_nonneg fun Y _ => hk Y]

/-- Splitting the components in two groups. -/
lemma lsA_ext_split {u y : Finset β → ℝ} (hu : ∀ Y, 0 ≤ u Y) (hy : ∀ Y, 0 ≤ y Y) (B : Finset β) :
    ∑ X ∈ B.powerset, ext g (fun Y => u Y + y Y) X ≤ (∑ S ∈ (open Classical in B.powerset.filter (Conn g)).powerset, ∏ Y ∈ S, u Y) * ∑ X ∈ B.powerset, ext g y X := by
  classical
  have h1 : ∀ X ∈ B.powerset, ext g (fun Y => u Y + y Y) X = ∑ S ∈ (comps g X).powerset, (∏ Y ∈ S, u Y) * ∏ Y ∈ comps g X \ S, y Y := fun X _ => by
    rw [ext, prod_add]
  rw [sum_congr rfl h1, sum_sigma', sum_mul_sum, ← sum_product']
  -- the map `(X, S) ↦ (S, union of the other components)`
  have hc : ∀ X S, S ⊆ comps g X → comps g ((comps g X \ S).sup id) = comps g X \ S := fun X S hS =>
    alg_comps_sup (fun Y hY => (alg_mem_comps.1 (mem_sdiff.1 hY).1).2.1) fun Y hY Y' hY' h => alg_comps_far (mem_sdiff.1 hY).1 (mem_sdiff.1 hY').1 h
  have hinj : Set.InjOn (fun p : (_ : Finset β) × Finset (Finset β) => (p.2, (comps g p.1 \ p.2).sup id)) (B.powerset.sigma fun X => (comps g X).powerset : Finset _) := by
    rintro ⟨X, S⟩ h ⟨X', S'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powerset] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have e3 : comps g X \ S = comps g X' \ S := by rw [← hc X S h.2, ← hc X' S h'.2, e2]
    have e4 : comps g X = comps g X' := by rw [← sdiff_union_of_subset h.2, ← sdiff_union_of_subset h'.2, e3]
    have e5 : X = X' := by rw [← alg_sup_comps (G := g) X, ← alg_sup_comps (G := g) X', e4]
    subst e5; rfl
  have hsub : (B.powerset.sigma fun X => (comps g X).powerset).image (fun p : (_ : Finset β) × Finset (Finset β) => (p.2, (comps g p.1 \ p.2).sup id)) ⊆
      (B.powerset.filter (Conn g)).powerset ×ˢ B.powerset := by
    intro q hq
    obtain ⟨⟨X, S⟩, hp, rfl⟩ := mem_image.1 hq
    simp only [mem_sigma, mem_powerset, mem_product] at hp ⊢
    refine ⟨fun Y hY => mem_filter.2 ⟨mem_powerset.2 ((alg_mem_comps.1 (hp.2 hY)).1.trans hp.1), (alg_mem_comps.1 (hp.2 hY)).2.1⟩, ?_⟩
    exact Finset.sup_le fun Y hY => (alg_mem_comps.1 (mem_sdiff.1 hY).1).1.trans hp.1
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image hinj]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_sigma, mem_powerset] at hp
    simp only; rw [ext, hc _ _ hp.2]
  · intro p _ _
    exact mul_nonneg (prod_nonneg fun Y _ => hu Y) (prod_nonneg fun Y _ => hy Y)

lemma lsA_sum_ext_le {y : Finset β → ℝ} (hy : ∀ Y, 0 ≤ y Y) (B : Finset β) :
    ∑ X ∈ B.powerset, ext g y X ≤ Real.exp (∑ Y ∈ (open Classical in B.powerset.filter (Conn g)), y Y) := by
  classical
  have h := lsA_ext_split (g := g) (u := y) (y := 0) hy (fun _ => le_rfl) B
  have h1 : ∑ X ∈ B.powerset, ext g (0 : Finset β → ℝ) X = 1 := by
    rw [sum_eq_single ∅]
    · exact alg_ext_empty _
    · intro X _ hX
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hX
      obtain ⟨Y, hY, -⟩ := alg_exists_comp (G := g) hx
      exact prod_eq_zero hY rfl
    · intro h; exact absurd (mem_powerset.2 (empty_subset _)) h
  rw [h1, mul_one, ← prod_one_add] at h
  rw [Real.exp_sum]
  simp only [Pi.zero_apply, add_zero] at h
  exact h.trans (prod_le_prod₀ (fun Y _ => by linarith [hy Y]) fun Y _ => by linarith [Real.add_one_le_exp (y Y)])

theorem lsA_stab {θ a s A : ℝ} {Q D : β → ℝ} {α : Finset β → ℝ} (hθ : θ ≤ 1) (ha : 0 ≤ a) (hs : 0 ≤ s) (hQ : ∀ b, 0 ≤ Q b) (hα : ∀ Y, 0 ≤ α Y)
    {B : Finset β} (hA : ∀ b ∈ B, ∑ Y ∈ (open Classical in B.powerset.filter fun Y => Conn g Y ∧ b ∈ Y), α Y ≤ A) (hsA : s * A ≤ θ) :
    circ g (fun b => Real.exp (-θ * Q b) * ((1 + a) * (1 + a * Real.exp (D b))))
      (fun Y => Real.exp (-∑ b ∈ Y, Q b) * (α Y * (s * ∑ b ∈ Y, Q b + a * Real.exp (∑ b ∈ Y, D b)))) B ≤
      (1 + a) ^ B.card * ((∏ b ∈ B, (1 + a * Real.exp (D b))) * ∑ X ∈ B.powerset, ext g (fun Y => a * α Y * Real.exp (∑ b ∈ Y, D b)) X) := by
  classical
  set u : Finset β → ℝ := fun Y => α Y * (s * ∑ b ∈ Y, Q b) with hu
  set y : Finset β → ℝ := fun Y => a * α Y * Real.exp (∑ b ∈ Y, D b) with hy
  have hQX : ∀ X : Finset β, 0 ≤ ∑ b ∈ X, Q b := fun X => sum_nonneg fun b _ => hQ b
  have u0 : ∀ Y, 0 ≤ u Y := fun Y => mul_nonneg (hα Y) (mul_nonneg hs (hQX Y))
  have y0 : ∀ Y, 0 ≤ y Y := fun Y => by have := hα Y; positivity
  have f1 : ∀ b, 1 ≤ 1 + a * Real.exp (D b) := fun b => by have := Real.exp_pos (D b); nlinarith [mul_nonneg ha this.le]
  have h1 : ∀ X ∈ B.powerset, (∏ b ∈ B \ X, Real.exp (-θ * Q b) * ((1 + a) * (1 + a * Real.exp (D b)))) *
      ext g (fun Y => Real.exp (-∑ b ∈ Y, Q b) * (α Y * (s * ∑ b ∈ Y, Q b + a * Real.exp (∑ b ∈ Y, D b)))) X ≤
      Real.exp (-θ * ∑ b ∈ B, Q b) * ((1 + a) ^ B.card * ∏ b ∈ B, (1 + a * Real.exp (D b))) * ext g (fun Y => u Y + y Y) X := by
    intro X hX
    rw [mem_powerset] at hX
    have e1 : ext g (fun Y => Real.exp (-∑ b ∈ Y, Q b) * (α Y * (s * ∑ b ∈ Y, Q b + a * Real.exp (∑ b ∈ Y, D b)))) X =
        Real.exp (-∑ b ∈ X, Q b) * ext g (fun Y => u Y + y Y) X := by
      have q1 : ∑ Y ∈ comps g X, ∑ b ∈ Y, Q b = ∑ b ∈ X, Q b := by
        conv_rhs => rw [← alg_sup_comps (G := g) X, sup_eq_biUnion]
        exact (sum_biUnion (t := id) fun Y hY Y' hY' h => (alg_comps_far hY hY' h).disjoint).symm
      rw [ext, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ext, q1]
      exact congrArg _ (prod_congr rfl fun Y _ => by simp only [hu, hy]; ring)
    have e2 : ∏ b ∈ B \ X, Real.exp (-θ * Q b) * ((1 + a) * (1 + a * Real.exp (D b))) =
        Real.exp (-θ * ∑ b ∈ B \ X, Q b) * ((1 + a) ^ (B \ X).card * ∏ b ∈ B \ X, (1 + a * Real.exp (D b))) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← Real.exp_sum, mul_sum]
    have e3 : (1 + a) ^ (B \ X).card ≤ (1 + a) ^ B.card := pow_le_pow_right₀ (by linarith) (card_le_card sdiff_subset)
    have e4 : ∏ b ∈ B \ X, (1 + a * Real.exp (D b)) ≤ ∏ b ∈ B, (1 + a * Real.exp (D b)) :=
      prod_le_prod_of_subset_of_one_le₀ sdiff_subset (fun b _ => zero_le_one.trans (f1 b)) fun b _ _ => f1 b
    have e5 : Real.exp (-θ * ∑ b ∈ B \ X, Q b) * Real.exp (-∑ b ∈ X, Q b) ≤ Real.exp (-θ * ∑ b ∈ B, Q b) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have := sum_sdiff (f := Q) hX
      rw [← this]; nlinarith [hQX X]
    have p0 : 0 ≤ ext g (fun Y => u Y + y Y) X := prod_nonneg fun Y _ => add_nonneg (u0 Y) (y0 Y)
    have p1 : 0 ≤ ∏ b ∈ B \ X, (1 + a * Real.exp (D b)) := prod_nonneg fun b _ => zero_le_one.trans (f1 b)
    rw [e1, e2]
    calc _ = (Real.exp (-θ * ∑ b ∈ B \ X, Q b) * Real.exp (-∑ b ∈ X, Q b)) * ((1 + a) ^ (B \ X).card * ∏ b ∈ B \ X, (1 + a * Real.exp (D b))) *
          ext g (fun Y => u Y + y Y) X := by ring
      _ ≤ _ := by gcongr
  have h2 : ∑ Y ∈ B.powerset.filter (Conn g), u Y ≤ θ * ∑ b ∈ B, Q b := by
    have e1 : ∀ Y ∈ B.powerset.filter (Conn g), u Y = ∑ b ∈ B, if b ∈ Y then α Y * (s * Q b) else 0 := fun Y hY => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 (mem_filter.1 hY).1), ← mul_sum, ← mul_sum]
    rw [sum_congr rfl e1, sum_comm, mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [← sum_filter, filter_filter, ← sum_mul]
    calc _ ≤ A * (s * Q b) := mul_le_mul_of_nonneg_right (hA b hb) (mul_nonneg hs (hQ b))
      _ = s * A * Q b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsA (hQ b)
  have h3 : ∑ S ∈ (B.powerset.filter (Conn g)).powerset, ∏ Y ∈ S, u Y ≤ Real.exp (θ * ∑ b ∈ B, Q b) := by
    rw [← prod_one_add]
    refine le_trans ?_ (Real.exp_le_exp.2 h2)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun Y _ => by linarith [u0 Y]) fun Y _ => by linarith [Real.add_one_le_exp (u Y)]
  have s0 : 0 ≤ ∑ X ∈ B.powerset, ext g y X := sum_nonneg fun X _ => prod_nonneg fun Y _ => y0 Y
  have p1 : 0 ≤ ∏ b ∈ B, (1 + a * Real.exp (D b)) := prod_nonneg fun b _ => zero_le_one.trans (f1 b)
  rw [circ]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  calc _ ≤ Real.exp (-θ * ∑ b ∈ B, Q b) * ((1 + a) ^ B.card * ∏ b ∈ B, (1 + a * Real.exp (D b))) *
        (Real.exp (θ * ∑ b ∈ B, Q b) * ∑ X ∈ B.powerset, ext g y X) := by
        gcongr
        refine (lsA_ext_split u0 y0 B).trans (mul_le_mul_of_nonneg_right ?_ s0)
        convert h3
    _ = (Real.exp (-θ * ∑ b ∈ B, Q b) * Real.exp (θ * ∑ b ∈ B, Q b)) * ((1 + a) ^ B.card * ((∏ b ∈ B, (1 + a * Real.exp (D b))) * ∑ X ∈ B.powerset, ext g y X)) := by ring
    _ = _ := by rw [← Real.exp_add, show -θ * ∑ b ∈ B, Q b + θ * ∑ b ∈ B, Q b = 0 by ring, Real.exp_zero, one_mul]
end Rg
