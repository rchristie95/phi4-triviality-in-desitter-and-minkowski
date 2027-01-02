import RealTime.LatWTwo
import RealTime.LatWLim

/-!
# Fourth moments of the field at a sharp time

`Four`: the inequality of Lebowitz for the states, `∫ φ(f)⁴ ≤ 3 (∫ φ(f)²)²` for `f ≥ 0`.  `four_bdd`: the fourth moments of the field at time zero, smeared with any test function on space, are bounded uniformly in the spacing if the second moments are.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Phi4 (Cfg)
open DSTriviality.Current (Z4)

/-- What is used about the fourth moments of a state on the sites `D`. -/
structure Four (D : Site → Prop) (σ : ProbabilityMeasure (Site → ℝ)) : Prop where
  int : ∀ f : Site →₀ ℝ, Integrable (fun φ => pr f φ ^ 4) (σ : Measure (Site → ℝ))
  le : ∀ f : Site →₀ ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≠ 0 → D x) → ∫ φ, pr f φ ^ 4 ∂(σ : Measure (Site → ℝ)) ≤ 3 * (∫ φ, pr f φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2

lemma four_lim {ρ : Measure ℝ} (N : Dom.Nice ρ) {J : NNReal} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {ν μ : ProbabilityMeasure Cfg} (hν : IsLim N.law k D ν) (hμ : IsLim N.law (fl J) (fun _ => True) μ) : Four D ν := by
  refine ⟨fun f => sub_loc (lim_sub N H hM hν) hM.1 ((loc_pr f).pow 4), fun f f0 fD => ?_⟩
  have c := (cmp N H hM hν hμ (s := f.support) (fun x hx => fD x (Finsupp.mem_support_iff.1 hx)) f0).2.2
  have c := c.1.trans c.2
  have e : ∀ n : ℕ, ∫ φ, pr f φ ^ n ∂(ν : Measure Cfg) = ∫ φ : Cfg, (∑ x ∈ f.support, f x * φ x) ^ n ∂(ν : Measure Cfg) := fun n => rfl
  rw [e, e]; linarith

/-- The positive part. -/
def pp (h : Test3) : Test3 := ⟨⟨fun y => max (h y) 0, by have := h.continuous; fun_prop⟩, h.hasCompactSupport.comp_left (g := fun t : ℝ => max t 0) (max_self 0)⟩

lemma pp_apply (h : Test3) (y) : pp h y = max (h y) 0 := rfl

lemma sharp_pp {a : ℝ} (ap : 0 < a) (J z : ℝ) (h : Test3) : sharp J z a h = sharp J z a (pp h) - sharp J z a (pp (-h)) := by
  ext y
  rw [_root_.sub_apply, sharp_apply ap, sharp_apply ap, sharp_apply ap, pp_apply, pp_apply, ← mul_sub]
  congr 1
  rw [show (-h) (fun i => a * (y i : ℝ)) = -h fun i => a * (y i : ℝ) from rfl]
  rcases le_total 0 (h fun i => a * (y i : ℝ)) with k | k
  · rw [max_eq_left k, max_eq_right (by linarith)]; ring
  · rw [max_eq_right k, max_eq_left (by linarith)]; ring

lemma sharp_smul {a : ℝ} (ap : 0 < a) (J z c : ℝ) (h : Test3) : sharp J z a (c • h) = c • sharp J z a h := by
  ext y
  rw [_root_.smul_apply, sharp_apply ap, sharp_apply ap, CompactlySupportedContinuousMap.smul_apply]; simp only [smul_eq_mul]; ring

lemma atZero_sub (u w : (Fin 3 → ℤ) →₀ ℝ) : atZero (u - w) = atZero u - atZero w := (Finsupp.mapDomain.addMonoidHom now).map_sub u w
lemma atZero_smul (c : ℝ) (u : (Fin 3 → ℤ) →₀ ℝ) : atZero (c • u) = c • atZero u := Finsupp.mapDomain_smul c u
lemma now_inj : Function.Injective now := fun p q h => by
  have := congrArg Fin.tail h; simpa [now] using this
lemma atZero_now (u : (Fin 3 → ℤ) →₀ ℝ) (p : Fin 3 → ℤ) : atZero u (now p) = u p := Finsupp.mapDomain_apply_of_injective now_inj u p
lemma atZero_ne {u : (Fin 3 → ℤ) →₀ ℝ} {x : Site} (h : atZero u x ≠ 0) : ∃ p, now p = x ∧ u p ≠ 0 := by
  have := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h)
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 this
  exact ⟨p, e, Finsupp.mem_support_iff.1 hp⟩

/-- **Uniform fourth moments at a sharp time.** -/
theorem four_bdd {D : Site → Prop} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (F : ∀ n, Four D (σ n)) (l2 : ∀ n, HasL2 (σ n)) {a z : ℕ → ℝ} (ap : ∀ n, 0 < a n) {J : ℕ → ℝ} {h : Test3}
    (hD : ∀ n p, h (fun i => a n * (p i : ℝ)) ≠ 0 → D (now p))
    (b1 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖fld (l2 n) (atZero (sharp (J n) (z n) (a n) (pp h)))‖ ≤ C) (b2 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖fld (l2 n) (atZero (sharp (J n) (z n) (a n) (pp (-h))))‖ ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∫ φ, pr (atZero (sharp (J n) (z n) (a n) h)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ B ^ 2 := by
  obtain ⟨C₁, c1, B1⟩ := b1
  obtain ⟨C₂, c2, B2⟩ := b2
  refine ⟨5 * (C₁ ^ 2 + C₂ ^ 2), by positivity, ?_⟩
  filter_upwards [B1, B2] with n h1 h2
  have one : ∀ g : Test3, (∀ y, 0 ≤ g y) → (∀ y, g y ≠ 0 → h y ≠ 0) → ∀ C : ℝ, ‖fld (l2 n) (atZero (sharp (J n) (z n) (a n) g))‖ ≤ C →
      ∫ φ, pr (atZero (sharp (J n) (z n) (a n) g)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ 3 * C ^ 4 := fun g g0 gh C hC => by
    have a1 := (F n).le (atZero (sharp (J n) (z n) (a n) g)) (fun x => ?_) fun x hx => ?_
    · refine a1.trans ?_
      have e : ∫ φ, pr (atZero (sharp (J n) (z n) (a n) g)) φ ^ 2 ∂(σ n : Measure (Site → ℝ)) = ‖fld (l2 n) (atZero (sharp (J n) (z n) (a n) g))‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, fld_ip]; simp only [sq]
      rw [e, ← pow_mul, show 2 * 2 = 4 from rfl]
      have := pow_le_pow_left₀ (norm_nonneg _) hC 4
      linarith
    · by_contra k
      obtain ⟨p, rfl, -⟩ := atZero_ne (fun e => k (by rw [e]))
      rw [atZero_now, sharp_apply (ap n)] at k
      exact k (mul_nonneg (by positivity) (g0 _))
    · obtain ⟨p, rfl, hp⟩ := atZero_ne hx
      rw [sharp_apply (ap n)] at hp
      exact hD n p (gh _ (right_ne_zero_of_mul hp))
  have p1 := one (pp h) (fun y => le_max_right _ _) (fun y hy e => hy (by rw [pp_apply, e, max_self])) C₁ h1
  have p2 := one (pp (-h)) (fun y => le_max_right _ _) (fun y hy e => hy (by rw [pp_apply, show (-h) y = -h y from rfl, e, neg_zero, max_self])) C₂ h2
  have i1 := (F n).int (atZero (sharp (J n) (z n) (a n) (pp h)))
  have i2 := (F n).int (atZero (sharp (J n) (z n) (a n) (pp (-h))))
  have m : ∫ φ, pr (atZero (sharp (J n) (z n) (a n) h)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ ∫ φ, (8 * pr (atZero (sharp (J n) (z n) (a n) (pp h))) φ ^ 4 + 8 * pr (atZero (sharp (J n) (z n) (a n) (pp (-h)))) φ ^ 4) ∂(σ n : Measure (Site → ℝ)) := by
    refine integral_mono ((F n).int _) ((i1.const_mul 8).add (i2.const_mul 8)) fun φ => ?_
    dsimp only
    rw [sharp_pp (ap n), atZero_sub, pr_sub]
    generalize pr (atZero (sharp (J n) (z n) (a n) (pp h))) φ = x
    generalize pr (atZero (sharp (J n) (z n) (a n) (pp (-h)))) φ = y
    nlinarith [sq_nonneg (x + y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x - y), sq_nonneg ((x + y) ^ 2), mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y)), sq_nonneg (x * y)]
  rw [integral_add (i1.const_mul 8) (i2.const_mul 8), integral_const_mul, integral_const_mul] at m
  nlinarith [sq_nonneg (C₁ ^ 2), sq_nonneg (C₂ ^ 2), mul_nonneg (sq_nonneg C₁) (sq_nonneg C₂)]

/-- The vectors `φ(u) Ω` exist in every state with finite fourth moments, and are unique. -/
theorem field_ex {D : Site → Prop} {σ : ProbabilityMeasure (Site → ℝ)} (F : Four D σ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}
    (Q : Theory σ v T W E) (u : (Fin 3 → ℤ) →₀ ℝ) : ∃! x, IsFieldVec (v nul) W u x := by
  have i0 : 0 ≤ ∫ φ, pr (atZero u) φ ^ 4 ∂(σ : Measure (Site → ℝ)) := integral_nonneg fun φ => by positivity
  obtain ⟨x, hx⟩ := field_vec Q (Real.sqrt_nonneg _) (F.int (atZero u)) (Real.sq_sqrt i0).ge
  exact ⟨x, hx, fun y hy => tendsto_nhds_unique hy hx⟩

/-- **The two-point function from the words.** -/
theorem two_of_words {D : Site → Prop} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (F : ∀ n, Four D (σ n)) {H : ℕ → Type} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] {v : ∀ n, Fut → H n} {T : ∀ n, H n →L[ℂ] H n}
    {W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n} {E : ∀ n, ℂ → H n →L[ℂ] H n} (Q : ∀ n, Theory (σ n) (v n) (T n) (W n) (E n)) {u u' : ℕ → (Fin 3 → ℤ) →₀ ℝ} {ζ : ℕ → ℂ} (hζ : ∀ n, 0 ≤ (ζ n).re)
    (b1 : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∫ φ, pr (atZero (u n)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ B ^ 2) (b2 : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∫ φ, pr (atZero (u' n)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ B ^ 2)
    {x x' : ∀ n, H n} (hx : ∀ n, IsFieldVec (v n nul) (W n) (u n) (x n)) (hx' : ∀ n, IsFieldVec (v n nul) (W n) (u' n) (x' n)) {a b c : ℂ}
    (L : ∀ t s : ℝ, Tendsto (fun n => inner ℂ (v n nul) (word (W n) (E n) [(ζ n, (-t) • u n), (0, s • u' n)] (v n nul))) atTop (𝓝 (Complex.exp (-(t ^ 2 * a + s ^ 2 * b) / 2 + t * s * c)))) :
    Tendsto (fun n => inner ℂ (x n) (E n (ζ n) (x' n))) atTop (𝓝 c) := by
  obtain ⟨B₁, p1, h1⟩ := b1
  obtain ⟨B₂, p2, h2⟩ := b2
  have W0 : ∀ n (u : (Fin 3 → ℤ) →₀ ℝ), W n ((0 : ℝ) • u) (v n nul) = v n nul := fun n u => by
    rw [W_nul (Q n)]; congr 1; refine Subtype.ext ?_
    change atZero ((0 : ℝ) • u) + 0 = 0
    rw [zero_smul, add_zero]; exact Finsupp.mapDomain_zero
  have up : ∀ n u, ‖W n u (v n nul)‖ = 1 := fun n u => by rw [(Q n).W_iso, vac_one (Q n)]
  refine two_conv (Ω := fun n => v n nul) (p := fun n t => W n (t • u n) (v n nul)) (r := fun n t => W n (t • u' n) (v n nul)) (E := fun n => E n (ζ n)) (fun n => (Q n).evo.contr _ (hζ n)) (B := max B₁ B₂) (lt_max_of_lt_left p1)
    (fun n t => up n _) (fun n t => up n _) (fun n => W0 n _) (fun n => W0 n _) ?_ ?_ (a := a) (b := b) fun t s => ?_
  · filter_upwards [h1] with n h t ht
    exact field_near (Q n) (le_max_of_le_left p1.le) ((F n).int _) (h.trans (pow_le_pow_left₀ p1.le (le_max_left _ _) 2)) (hx n) ht
  · filter_upwards [h2] with n h t ht
    exact field_near (Q n) (le_max_of_le_left p1.le) ((F n).int _) (h.trans (pow_le_pow_left₀ p2.le (le_max_right _ _) 2)) (hx' n) ht
  · refine (L t s).congr fun n => ?_
    rw [ip_word (Q n), neg_smul]

end RealTime.Lat
