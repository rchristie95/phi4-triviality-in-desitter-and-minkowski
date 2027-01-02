import RealTime.AdsMCa
import RealTime.AdsTFree
import RealTime.SoftStatement
/-!
# The Green function of anti-de Sitter space solves its equation in the weak sense

With `KA α y w = greenA α (cosh d(y,w))/(y₃ w₃)` and `α ≥ 1`: `∬ (-ΔF + α(α-1)/y₃² F)(y) KA(y,w) h(w) = ∫ F h` for smooth `F` with compact support in the half-space (`src_A`).
The proof uses the lattice: the identity holds for the lattice Green function, which converges (`green_limit_all`).
-/
open Filter Topology MeasureTheory FlatTriviality Finset
open DSTriviality.Weak4 (nbs up)
open DSTriviality.Current (Z4)
namespace RealTime.AdsM
open RealTime.Soft

/-- The second difference. -/
lemma sd2 {φ φ' φ'' : ℝ → ℝ} {a η : ℝ} (a0 : 0 < a) (h1 : ∀ s, |s| ≤ a → HasDerivAt φ (φ' s) s) (h2 : ∀ s, |s| ≤ a → HasDerivAt φ' (φ'' s) s) (b : ∀ s, |s| ≤ a → |φ'' s - φ'' 0| ≤ η) :
    |φ a + φ (-a) - 2 * φ 0 - a ^ 2 * φ'' 0| ≤ 2 * η * a ^ 2 := by
  have m : ∀ s, 0 ≤ s → s ≤ a → |φ' s - φ' (-s) - 2 * s * φ'' 0| ≤ 2 * η * a := fun s s0 sa => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => φ' t - t * φ'' 0) (f' := fun t => φ'' t - 1 * φ'' 0) (C := η) (s := Set.Icc (-s) s) (x := -s) (y := s)
      (fun t ht => ((h2 t ((abs_le.2 ht).trans sa)).sub ((hasDerivAt_id t).mul_const _)).hasDerivWithinAt) (fun t ht => by rw [Real.norm_eq_abs, one_mul]; exact b t ((abs_le.2 ht).trans sa)) (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith : 0 ≤ s + s)] at this
    have e0 : 0 ≤ η := (abs_nonneg _).trans (b 0 (by simpa using a0.le))
    rw [show φ' s - φ' (-s) - 2 * s * φ'' 0 = φ' s - s * φ'' 0 - (φ' (-s) - -s * φ'' 0) by ring]
    refine this.trans ?_
    nlinarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => φ t + φ (-t) - t ^ 2 * φ'' 0) (f' := fun t => φ' t + φ' (-t) * (-1) - (2 * t) * φ'' 0) (C := 2 * η * a) (s := Set.Icc 0 a) (x := 0) (y := a)
    (fun t ht => by
      have ta : |t| ≤ a := by rw [abs_of_nonneg ht.1]; exact ht.2
      have d1 := h1 t ta
      have d2 : HasDerivAt (fun t => φ (-t)) (φ' (-t) * (-1)) t := HasDerivAt.comp t (h1 (-t) (by rwa [abs_neg])) (hasDerivAt_neg t)
      have d3 : HasDerivAt (fun t : ℝ => t ^ 2 * φ'' 0) (2 * t * φ'' 0) t := by simpa using (hasDerivAt_pow 2 t).mul_const (φ'' 0)
      exact ((d1.add d2).sub d3).hasDerivWithinAt) (fun t ht => by
        have := m t ht.1 ht.2
        rw [Real.norm_eq_abs, show φ' t + φ' (-t) * -1 - 2 * t * φ'' 0 = φ' t - φ' (-t) - 2 * t * φ'' 0 by ring]; exact this) (convex_Icc _ _) ⟨le_rfl, a0.le⟩ ⟨a0.le, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos a0, neg_zero] at this
  rw [show φ a + φ (-a) - 2 * φ 0 - a ^ 2 * φ'' 0 = φ a + φ (-a) - a ^ 2 * φ'' 0 - (φ 0 + φ 0 - 0 ^ 2 * φ'' 0) by ring]
  refine this.trans (le_of_eq (by ring))

/-- The lattice Laplacian. -/
lemma lat_lap {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (kF : HasCompactSupport F) {η : ℝ} (η0 : 0 < η) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x : Site, |nbs (fun v => F (pt a v)) x - 8 * F (pt a x) - a ^ 2 * lap F (pt a x)| ≤ η * a ^ 2 := by
  have ex : ∀ i : Fin 4, ∃ δ : ℝ, 0 < δ ∧ ∀ y z : E4, dist y z < δ → |pd i (pd i F) y - pd i (pd i F) z| < η / 8 := fun i => by
    have k : HasCompactSupport (pd i (pd i F)) := ((kF.fderiv_apply ℝ (Pi.single i 1)).fderiv_apply ℝ (Pi.single i 1))
    obtain ⟨δ, δ0, h⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous (pd_smooth (pd_smooth sF i) i).continuous) (η / 8) (by positivity)
    exact ⟨δ, δ0, fun y z hy => h hy⟩
  choose δ δ0 hδ using ex
  have : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, a < δ i := eventually_all.2 fun i => nhdsWithin_le_nhds (gt_mem_nhds (δ0 i))
  filter_upwards [this, self_mem_nhdsWithin] with a ha a0
  have a0 : 0 < a := a0
  intro x
  set y := pt a x with hy
  have e1 : ∀ (i : Fin 4) (e : ℤ), pt a (up x i e) = Function.update y i (y i + a * e) := fun i e => by
    ext j; unfold up; by_cases h : j = i
    · subst h; simp only [hy, pt, Function.update_self]; push_cast; ring
    · simp only [hy, pt, Function.update_of_ne h]
  have e2 : nbs (fun v => F (pt a v)) x - 8 * F y - a ^ 2 * lap F y = ∑ i, (F (Function.update y i (y i + a)) + F (Function.update y i (y i + -a)) - 2 * F y - a ^ 2 * pd i (pd i F) y) := by
    unfold nbs
    rw [lap_pd sF, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [e1]; push_cast; simp only [mul_one, mul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [e2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin 4)), |F (Function.update y i (y i + a)) + F (Function.update y i (y i + -a)) - 2 * F y - a ^ 2 * pd i (pd i F) y| ≤ 2 * (η / 8) * a ^ 2 := fun i _ => by
    have l1 : ∀ s, HasDerivAt (fun s : ℝ => y i + s) 1 s := fun s => by simpa using (hasDerivAt_id s).const_add (y i)
    have := sd2 (φ := fun s => F (Function.update y i (y i + s))) (φ' := fun s => pd i F (Function.update y i (y i + s))) (φ'' := fun s => pd i (pd i F) (Function.update y i (y i + s))) (η := η / 8) a0
      (fun s _ => (HasDerivAt.comp s (pd_line (sm_diff sF) y i (y i + s)) (l1 s)).congr_deriv (mul_one _)) (fun s _ => (HasDerivAt.comp s (pd_line (sm_diff (pd_smooth sF i)) y i (y i + s)) (l1 s)).congr_deriv (mul_one _)) (fun s hs => by
        refine (hδ i _ _ ?_).le
        refine lt_of_le_of_lt ((dist_pi_le_iff a0.le).2 fun j => ?_) (ha i)
        by_cases h : j = i
        · subst h; rw [Function.update_self, Function.update_self, Real.dist_eq]; simpa using hs
        · rw [Function.update_of_ne h, Function.update_of_ne h, dist_self]; exact a0.le)
    simpa only [add_zero, Function.update_eq_self] using this
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; nlinarith [sq_nonneg a]

/-- The site term far from the wall. -/
lemma site_far {α : ℝ} (α1 : 1 ≤ α) {η : ℝ} (η0 : 0 < η) : ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1 ∧ ∀ x : Site, 1 ≤ t0 * x 3 → |siteW α x - 8 - α * (α - 1) / (x 3 : ℝ) ^ 2| ≤ η / (x 3 : ℝ) ^ 2 := by
  have c : ContinuousAt (fun s : ℝ => α * ((α - 1) * (1 + s) ^ (α - 1 - 1))) 0 := by
    have : ContinuousAt (fun s : ℝ => (1 + s) ^ (α - 1 - 1)) 0 := ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    exact (this.const_mul _).const_mul _
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 c (η / 2) (by positivity)
  refine ⟨min (δ / 2) (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun x hx => ?_⟩
  have x0 : (0 : ℝ) < x 3 := by
    by_contra k; push Not at k
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ min (δ / 2) (1 / 2)) k
    linarith
  set t : ℝ := 1 / (x 3 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have tm : t ≤ min (δ / 2) (1 / 2) := by rw [ht, div_le_iff₀ x0]; exact hx
  have t1 : t ≤ 1 / 2 := tm.trans (min_le_right _ _)
  have t2 : t ≤ δ / 2 := tm.trans (min_le_left _ _)
  have x2 : (2 : ℝ) ≤ x 3 := by
    have : 1 ≤ 1 / 2 * (x 3 : ℝ) := hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) x0.le)
    linarith
  have x2' : 2 ≤ x 3 := by exact_mod_cast x2
  have q : ∀ s, |s| ≤ t → 0 < 1 + s := fun s hs => by linarith [(abs_le.1 hs).1]
  have d0 : ∀ s, |s| ≤ t → HasDerivAt (fun s : ℝ => 1 + s) 1 s := fun s _ => by simpa using (hasDerivAt_id s).const_add (1 : ℝ)
  have S := sd2 (φ := fun s => (1 + s) ^ α) (φ' := fun s => α * (1 + s) ^ (α - 1)) (φ'' := fun s => α * ((α - 1) * (1 + s) ^ (α - 1 - 1))) (η := η / 2) t0
    (fun s hs => by simpa [mul_comm] using (d0 s hs).rpow_const (p := α) (Or.inl (q s hs).ne')) (fun s hs => by simpa [mul_comm] using ((d0 s hs).rpow_const (p := α - 1) (Or.inl (q s hs).ne')).const_mul α) fun s hs => by
      have := hδ (x := s) (by rw [Real.dist_eq, sub_zero]; linarith)
      rw [Real.dist_eq] at this; exact this.le
  simp only [add_zero, Real.one_rpow, mul_one] at S
  have e : siteW α x - 8 = (1 + t) ^ α + (1 + -t) ^ α - 2 := by
    unfold siteW hgt
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    push_cast
    rw [show (x 3 : ℝ) + 1 = (x 3 : ℝ) * (1 + t) by rw [ht]; field_simp, show (x 3 : ℝ) - 1 = (x 3 : ℝ) * (1 + -t) by rw [ht]; field_simp; ring, Real.mul_rpow x0.le (by linarith), Real.mul_rpow x0.le (by linarith), ← mul_add, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos x0 α).ne']
    ring
  have e2 : t ^ 2 = 1 / (x 3 : ℝ) ^ 2 := by rw [ht, div_pow, one_pow]
  rw [e, show α * (α - 1) / (x 3 : ℝ) ^ 2 = t ^ 2 * (α * (α - 1)) by rw [e2]; ring, show η / (x 3 : ℝ) ^ 2 = 2 * (η / 2) * t ^ 2 by rw [e2]; ring]
  exact S

end RealTime.AdsM
