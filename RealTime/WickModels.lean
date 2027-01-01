import RealTime.WickMom

/-!
# The `n`-point functions on the three spaces

`flat_moments`, `sphere_moments`, `half_moments`, `parts_moments`: all `n`-point functions of the critical lattice fields, smeared with test functions on `ℝ⁴`, on the sphere and on the half-space, converge to
those of the Gaussian fields.
-/

open Filter Topology MeasureTheory FlatTriviality Finset

namespace RealTime.Wick

/-- The states satisfy Newman's inequalities. -/
def LatOK (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J → ∀ μ, State ρ J μ → Lat μ

lemma ok_ising : LatOK isingSpin := fun _ hJ _ h => lat_ising hJ.1.1 h
lemma ok_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : LatOK (phiSpin l b) := fun _ hJ _ h => lat_phi hl b hJ.1.1 h

/-- A positive summable function on the lattice. -/
noncomputable def gg (a : ℝ) (x : Site) : ℝ := DSTriviality.Spin.Om a x ^ 3

lemma gg_pos (a : ℝ) (x : Site) : 0 < gg a x := pow_pos (DSTriviality.Spin.Om_pos a x) 3

lemma gg_sum {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : Summable (gg a) := DSTriviality.Current.Om_summable ha h1

section flat
variable {ρ : Measure ℝ} {J : ℝ} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)}

lemma free_form : Form freeCov := by
  have h := DSTriviality.Flat.free_euclid
  exact ⟨h.symm, h.add, h.smul, h.nonneg⟩

/-- **Minkowski space**: the fields on `ℝ⁴`. -/
theorem flat_moments (ok : LatOK ρ) (hJ : Critical ρ J) (hL : Tendsto L atTop atTop) (hμ : ∀ n, State ρ J (μ n))
    (ch : ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2)))) :
    MomentsTo Set.univ μ (fun n (f : Test) => T (μ n) (L n) f) freeCov := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  refine lat_moments (V := Test) free_form (P := {f | ∀ y, 0 ≤ f y}) (fun f => ⟨f ⊔ 0, fun y => le_max_right _ _, (-f) ⊔ 0, fun y => le_max_right _ _, ?_⟩) (fun n => ok J hJ _ (hμ n))
    (W := fun n f x => f (fun i => x i / L n) / √(Sig (μ n) (L n))) N (g := fun _ => gg 1) (fun _ => gg_pos 1) (fun _ _ => gg_sum one_pos le_rfl) (fun n h s a x => ?_) (fun n hn f => ?_)
    (fun n _ p hp x => div_nonneg (hp _) (Real.sqrt_nonneg _)) (fun n _ f φ => ?_) ch
  · ext y
    change f y = max (f y) 0 - max (-f y) 0
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · change (h _ + s * a _) / _ = _; ring
  · obtain ⟨V, hV⟩ := DSTriviality.Flat.supp (hN n hn) f
    exact fin_dom (gg_pos 1) (V := V) fun x hx => by have := hV x hx; unfold DSTriviality.Flat.pt at this; rw [this, zero_div]
  · unfold T; rw [← tsum_div_const]; exact tsum_congr fun x => by ring

end flat

section sphere
variable {ρ : Measure ℝ} {J : ℝ} {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)}

lemma sph_form : Form sphCov := by
  refine ⟨DSTriviality.S4.sphCov_symm, fun f g h => ?_, fun c f g => ?_, DSTriviality.S4.cov_nn⟩
  · unfold sphCov
    rw [← add_div, ← integral_add (DSTriviality.Mink.sphCov_int f h) (DSTriviality.Mink.sphCov_int g h)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [_root_.add_apply]; ring)
  · unfold sphCov
    rw [mul_div_assoc', ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_apply, smul_eq_mul]; ring)

/-- **De Sitter space**: the fields on the sphere. -/
theorem sphere_moments (ok : LatOK ρ) (hJ : Critical ρ J) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (hμ : ∀ n, State ρ J (μ n))
    (ch : ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))) :
    MomentsTo Set.univ μ (fun n => sphT (μ n) (a n)) sphCov := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (ge_mem_nhds one_pos))
  have om : ∀ n x, conf (fun i => a n * x i) ^ 3 = gg (a n) x := fun n x => by unfold gg; rw [DSTriviality.S4.Om_W]; rfl
  refine lat_moments (V := C(S4, ℝ)) sph_form (P := {f | ∀ y, 0 ≤ f y}) (fun f => ⟨f ⊔ 0, fun y => le_max_right _ _, (-f) ⊔ 0, fun y => le_max_right _ _, ?_⟩) (fun n => ok J hJ _ (hμ n))
    (W := fun n f x => gg (a n) x * f (stereo fun i => a n * x i) / √(∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ)))) N (g := fun n => gg (a n)) (fun _ => gg_pos _) (fun n hn => gg_sum (a0 n) (hN n hn))
    (fun n h s a x => ?_) (fun n hn f => ?_) (fun n _ p hp x => div_nonneg (mul_nonneg (gg_pos _ _).le (hp _)) (Real.sqrt_nonneg _)) (fun n _ f φ => ?_) ch
  · ext y
    change f y = max (f y) 0 - max (-f y) 0
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · change _ * (h _ + s * a _) / _ = _; ring
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    set r := √(∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ)))
    refine ⟨M / r, fun x => ?_⟩
    rw [abs_div, abs_mul, abs_of_pos (gg_pos _ _), abs_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM _ trivial) (gg_pos _ _).le) (Real.sqrt_nonneg _)
  · unfold sphT sphField; rw [← tsum_div_const]; exact tsum_congr fun x => by rw [om]; ring

end sphere

section half
variable {ρ : Measure ℝ} {J : ℝ} {L : ℕ → ℕ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)}

lemma in_comb {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (c : ℝ) : Inside fun y => f y + c * h y := by
  refine ⟨hf.1.add (continuous_const.mul hh.1), hf.2.1.add hh.2.1.mul_left, ?_⟩
  refine (tsupport_add f fun y => c * h y).trans (Set.union_subset hf.2.2 ((closure_mono fun y hy => ?_).trans hh.2.2))
  exact right_ne_zero_of_mul hy

lemma in_parts {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : Inside (fun y => max (f y) 0) ∧ Inside (fun y => max (-f y) 0) ∧ (∀ y, 0 ≤ max (f y) 0) ∧ (∀ y, 0 ≤ max (-f y) 0) ∧
    f = fun y => max (f y) 0 + -1 * max (-f y) 0 := by
  have s : ∀ u : (Fin 4 → ℝ) → ℝ, Continuous u → (∀ y, f y = 0 → u y = 0) → Inside u := fun u hu z =>
    have t : tsupport u ⊆ tsupport f := closure_mono fun y hy k => hy (z y k)
    ⟨hu, hf.2.1.mono' ((subset_tsupport _).trans t), t.trans hf.2.2⟩
  refine ⟨s _ (hf.1.max continuous_const) fun y h => by simp [h], s _ (hf.1.neg.max continuous_const) fun y h => by simp [h], fun _ => le_max_right _ _, fun _ => le_max_right _ _, funext fun y => ?_⟩
  rcases le_total 0 (f y) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The space of test functions with support in the half-space `x₃ > 0`. -/
def ins : Submodule ℝ ((Fin 4 → ℝ) → ℝ) where
  carrier := {f | Inside f}
  add_mem' {f h} hf hh := by have := in_comb hf hh 1; simp only [one_mul] at this; exact this
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero, by simp⟩
  smul_mem' c f hf := by
    have z : Inside (0 : (Fin 4 → ℝ) → ℝ) := ⟨continuous_const, HasCompactSupport.zero, by simp⟩
    have := in_comb z hf c
    simp only [Pi.zero_apply, zero_add] at this; exact this

lemma half_form {g : ℝ → ℝ} (I : ∀ f h, Inside f → Inside h → Integrable (FlatTriviality.dens g f h)) (nn : ∀ f, Inside f → 0 ≤ covH g f f) : Form fun f h : ins => covH g f h := by
  refine ⟨fun f h => ?_, fun f h k => ?_, fun c f h => ?_, fun f => nn f f.2⟩
  · unfold covH; congr 1
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [FlatTriviality.dens, Prod.fst_swap, Prod.snd_swap, DSTriviality.Mink.coshD_symm z.2 z.1]; ring
  · unfold covH
    rw [← add_div, ← integral_add (I _ _ f.2 k.2) (I _ _ h.2 k.2)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [FlatTriviality.dens, Submodule.coe_add, Pi.add_apply]; ring)
  · unfold covH
    rw [mul_div_assoc', ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [FlatTriviality.dens, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- The covariance is nonnegative if `exp(-c/2)` is a limit of characteristic functions. -/
lemma nn_of {ν : ℕ → ProbabilityMeasure (Site → ℝ)} {Y : ℕ → (Site → ℝ) → ℝ} {c : ℝ} (h : Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * Y n φ) ∂(ν n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-c / 2)))) : 0 ≤ c := by
  have b : ∀ n, ‖∫ φ, Complex.exp (Complex.I * Y n φ) ∂(ν n : Measure (Site → ℝ))‖ ≤ 1 := fun n => by
    have := norm_integral_le_of_norm_le_const (μ := (ν n : Measure (Site → ℝ))) (f := fun φ => Complex.exp (Complex.I * Y n φ)) (C := 1) (ae_of_all _ fun φ => (Complex.norm_exp_I_mul_ofReal _).le)
    simpa using this
  have l := le_of_tendsto' h.norm b
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff] at l
  linarith

/-- The weights. -/
noncomputable def wt (S : ℝ) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (x : Site) : ℝ := ((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * (x 3 / L : ℝ) / √S

lemma TA_wt (S : ℝ) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : TA S L f φ = ∑' x, wt S L f x * φ x := by
  unfold TA wt; rw [← tsum_div_const]; exact tsum_congr fun x => by ring

lemma wt_lin (S : ℝ) (L : ℕ) (f h : (Fin 4 → ℝ) → ℝ) (s : ℝ) (x : Site) : wt S L (f + s • h) x = wt S L f x + s * wt S L h x := by
  unfold wt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma wt_fin (S : ℝ) {L : ℕ} (hL : 1 ≤ L) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : ∃ V : Finset Site, ∀ x ∉ V, wt S L f x = 0 := by
  obtain ⟨V, hV⟩ := DSTriviality.Flat.pt_fin hf.2.1 hL
  refine ⟨V, fun x hx => ?_⟩
  have := hV x hx; unfold DSTriviality.Flat.pt at this
  unfold wt; rw [this, mul_zero, zero_mul, zero_div]

lemma in_zero {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {y : Fin 4 → ℝ} (hy : y 3 ≤ 0) : f y = 0 := by
  by_contra h
  exact absurd (hf.2.2 (subset_tsupport _ h)) (not_lt.2 hy)

/-- `|h| ≤ f` carries over to the weights. -/
lemma wt_le (S : ℝ) (L : ℕ) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (k : ∀ y, |h y| ≤ f y) (x : Site) : |wt S L h x| ≤ wt S L f x := by
  rcases le_or_gt (x 3 / L : ℝ) 0 with c | c
  · have a := in_zero hf (y := fun i => x i / L) c
    have b := in_zero hh (y := fun i => x i / L) c
    unfold wt; rw [a, b]; simp
  · unfold wt
    rw [abs_div, abs_mul, abs_mul, abs_of_pos c, abs_of_pos (inv_pos.2 (pow_pos c 4)), abs_of_nonneg (Real.sqrt_nonneg _)]
    have := inv_pos.2 (pow_pos c 4)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k _) this.le) c.le) (Real.sqrt_nonneg _)

/-- **Anti-de Sitter space**: the critical fields on the whole lattice `ℤ⁴`, tested in the half-space `x₃ > 0`, and their even and odd parts. -/
theorem half_moments (ok : LatOK ρ) (hJ : Critical ρ J) (hL : Tendsto L atTop atTop) (hμ : ∀ n, State ρ J (μ n))
    (ch : ∀ f, Inside f → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH greenHalf f f) / 2)))) :
    MomentsTo {f | Inside f} μ (fun n => TA (Sig (μ n) (L n)) (L n)) (covH greenHalf) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  have I : ∀ f h, Inside f → Inside h → Integrable (FlatTriviality.dens greenHalf f h) := fun f h hf hh => by
    obtain ⟨a, b⟩ := FlatTriviality.greens.2.2.2 f h hf hh
    refine ((a.add b).div_const 2).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, FlatTriviality.dens, greenHalf]; ring
  have F := half_form I fun f hf => nn_of (ch f hf)
  have key := lat_moments (V := ins) F (P := {f | ∀ y, 0 ≤ f.1 y}) (fun f => ?_) (fun n => ok J hJ _ (hμ n)) (X := fun n f => TA (Sig (μ n) (L n)) (L n) f.1) (W := fun n f => wt (Sig (μ n) (L n)) (L n) f.1) N
    (g := fun _ => gg 1) (fun _ => gg_pos 1) (fun _ _ => gg_sum one_pos le_rfl) (fun n h s a x => wt_lin _ _ _ _ _ _)
    (fun n hn f => by obtain ⟨V, hV⟩ := wt_fin (Sig (μ n) (L n)) (hN n hn) f.2; exact fin_dom (gg_pos 1) hV)
    (fun n _ p hp x => (abs_nonneg _).trans (wt_le _ _ p.2 p.2 (fun y => (abs_of_nonneg (hp y)).le) x)) (fun n _ f φ => TA_wt _ _ _ _) fun f => ch f.1 f.2
  · intro k f hf
    exact key k (fun i => ⟨f i, hf i⟩) fun _ => trivial
  · obtain ⟨a, b, a0, b0, e⟩ := in_parts f.2
    refine ⟨⟨_, a⟩, a0, ⟨_, b⟩, b0, Subtype.ext (e.trans (funext fun y => ?_))⟩
    change _ = max (f.1 y) 0 - max (-f.1 y) 0
    ring

lemma flp_flp (x : Site) : flp (flp x) = x := by unfold flp; simp

/-- The reflection `x₃ ↦ -x₃` as a permutation. -/
def flpE : Site ≃ Site := ⟨flp, flp, flp_flp, flp_flp⟩

lemma TA_parts {S : ℝ} {L : ℕ} (hL : 1 ≤ L) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (φ : Site → ℝ) :
    TA S L f (fun x => (φ x + φ (flp x)) / √2) + TA S L h (fun x => (φ x - φ (flp x)) / √2) =
      ∑' x, ((wt S L f x + wt S L f (flp x)) / √2 + (wt S L h x - wt S L h (flp x)) / √2) * φ x := by
  have sm : ∀ {f : (Fin 4 → ℝ) → ℝ}, Inside f → ∀ ψ : Site → ℝ, Summable fun x => wt S L f x * ψ x := fun hf ψ => by
    obtain ⟨V, hV⟩ := wt_fin S hL hf
    exact summable_of_ne_finset_zero (s := V) fun x hx => by rw [hV x hx, zero_mul]
  have sf : ∀ {f : (Fin 4 → ℝ) → ℝ}, Inside f → HasSum (fun x => wt S L f (flp x) * φ x) (∑' x, wt S L f x * φ (flp x)) := fun {f} hf => by
    have := flpE.hasSum_iff.2 (sm hf fun x => φ (flp x)).hasSum
    refine this.congr_fun ?_ |> fun h => h
    intro x
    change wt S L f (flp x) * φ x = wt S L f (flp x) * φ (flp (flp x))
    rw [flp_flp]
  rw [TA_wt, TA_wt]
  have a1 := (sm hf φ).hasSum; have a2 := (sm hh φ).hasSum
  have e := (((a1.add (sf hf)).add (a2.sub (sf hh))).div_const √2).tsum_eq
  have e1 : ∑' x, wt S L f x * ((φ x + φ (flp x)) / √2) = (∑' x, wt S L f x * φ x + ∑' x, wt S L f x * φ (flp x)) / √2 := by
    rw [← (sm hf φ).tsum_add (sm hf _), ← tsum_div_const]; exact tsum_congr fun x => by ring
  have e2 : ∑' x, wt S L h x * ((φ x - φ (flp x)) / √2) = (∑' x, wt S L h x * φ x - ∑' x, wt S L h x * φ (flp x)) / √2 := by
    rw [← (sm hh φ).tsum_sub (sm hh _), ← tsum_div_const]; exact tsum_congr fun x => by ring
  rw [e1, e2, ← add_div, ← e]
  exact tsum_congr fun x => by ring

/-- **Anti-de Sitter space**: the even and the odd part, all joint `n`-point functions. -/
theorem parts_moments (ok : LatOK ρ) (hJ : Critical ρ J) (hL : Tendsto L atTop atTop) (hμ : ∀ n, State ρ J (μ n))
    (ch : ∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) f (fun x => (φ x + φ (flp x)) / √2)
        + TA (Sig (μ n) (L n)) (L n) h (fun x => (φ x - φ (flp x)) / √2) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green1 f f) / 2) * Real.exp (-(covH green2 h h) / 2)))) :
    MomentsTo {f : ((Fin 4 → ℝ) → ℝ) × ((Fin 4 → ℝ) → ℝ) | Inside f.1 ∧ Inside f.2} μ (fun n f φ => TA (Sig (μ n) (L n)) (L n) f.1 (fun x => (φ x + φ (flp x)) / √2)
      + TA (Sig (μ n) (L n)) (L n) f.2 (fun x => (φ x - φ (flp x)) / √2)) (fun f h => covH green1 f.1 h.1 + covH green2 f.2 h.2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  have ch' : ∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) f (fun x => (φ x + φ (flp x)) / √2)
        + TA (Sig (μ n) (L n)) (L n) h (fun x => (φ x - φ (flp x)) / √2) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green1 f f + covH green2 h h) / 2))) := fun f h hf hh => by
    have := ch f h hf hh
    rwa [← Complex.ofReal_mul, ← Real.exp_add, ← add_div, ← neg_add] at this
  have i0 : Inside (0 : (Fin 4 → ℝ) → ℝ) := ins.zero_mem
  have c0 : ∀ g, covH g 0 0 = 0 := fun g => by simp [covH, FlatTriviality.dens]
  have F1 : Form fun f h : ins => covH green1 f h := half_form (fun f h hf hh => (FlatTriviality.greens.2.2.2 f h hf hh).1) fun f hf => by have := nn_of (ch' f 0 hf i0); rwa [c0, add_zero] at this
  have F2 : Form fun f h : ins => covH green2 f h := half_form (fun f h hf hh => (FlatTriviality.greens.2.2.2 f h hf hh).2) fun f hf => by have := nn_of (ch' 0 f i0 hf); rwa [c0, zero_add] at this
  have F : Form fun f h : ins × ins => covH green1 f.1 h.1 + covH green2 f.2 h.2 :=
    ⟨fun f h => congrArg₂ _ (F1.symm _ _) (F2.symm _ _), fun f h k => (congrArg₂ _ (F1.add f.1 h.1 k.1) (F2.add f.2 h.2 k.2)).trans (by ring), fun c f h => (congrArg₂ _ (F1.smul c f.1 h.1) (F2.smul c f.2 h.2)).trans (by ring),
      fun f => add_nonneg (F1.nonneg _) (F2.nonneg _)⟩
  have key := lat_moments (V := ins × ins) F (P := {f | ∀ y, |f.2.1 y| ≤ f.1.1 y}) (fun f => ?_) (fun n => ok J hJ _ (hμ n))
    (X := fun n f φ => TA (Sig (μ n) (L n)) (L n) f.1.1 (fun x => (φ x + φ (flp x)) / √2) + TA (Sig (μ n) (L n)) (L n) f.2.1 (fun x => (φ x - φ (flp x)) / √2))
    (W := fun n f x => (wt (Sig (μ n) (L n)) (L n) f.1.1 x + wt (Sig (μ n) (L n)) (L n) f.1.1 (flp x)) / √2 + (wt (Sig (μ n) (L n)) (L n) f.2.1 x - wt (Sig (μ n) (L n)) (L n) f.2.1 (flp x)) / √2) N
    (g := fun _ => gg 1) (fun _ => gg_pos 1) (fun _ _ => gg_sum one_pos le_rfl) (fun n h s a x => ?_) (fun n hn f => ?_) (fun n _ p hp x => ?_) (fun n hn f φ => TA_parts (hN n hn) f.1.2 f.2.2 φ) fun f => ch' f.1.1 f.2.1 f.1.2 f.2.2
  · intro k f hf
    exact key k (fun i => (⟨(f i).1, (hf i).1⟩, ⟨(f i).2, (hf i).2⟩)) fun _ => trivial
  · obtain ⟨a, b, a0, b0, e⟩ := in_parts f.1.2
    obtain ⟨a', b', a0', b0', e'⟩ := in_parts f.2.2
    set u : ins := ⟨_, a⟩; set v : ins := ⟨_, b⟩; set u' : ins := ⟨_, a'⟩; set v' : ins := ⟨_, b'⟩
    have ab : ∀ r : ℝ, |r| = max r 0 + max (-r) 0 := fun r => by
      rcases le_total 0 r with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
    refine ⟨(u + (u' + v'), f.2), fun y => ?_, (v + (u' + v'), 0), fun y => ?_, Prod.ext (Subtype.ext (e.trans (funext fun y => ?_))) (by simp)⟩
    · change |f.2.1 y| ≤ max (f.1.1 y) 0 + (max (f.2.1 y) 0 + max (-f.2.1 y) 0)
      rw [ab]; exact le_add_of_nonneg_left (a0 y)
    · change |(0 : ℝ)| ≤ max (-f.1.1 y) 0 + (max (f.2.1 y) 0 + max (-f.2.1 y) 0)
      rw [abs_zero]; exact add_nonneg (b0 y) (add_nonneg (a0' y) (b0' y))
    · change _ = (max (f.1.1 y) 0 + (max (f.2.1 y) 0 + max (-f.2.1 y) 0)) - (max (-f.1.1 y) 0 + (max (f.2.1 y) 0 + max (-f.2.1 y) 0))
      ring
  · change (wt _ _ (h.1.1 + s • a.1.1) x + wt _ _ (h.1.1 + s • a.1.1) (flp x)) / √2 + (wt _ _ (h.2.1 + s • a.2.1) x - wt _ _ (h.2.1 + s • a.2.1) (flp x)) / √2 = _
    simp only [wt_lin]; ring
  · obtain ⟨V, hV⟩ := wt_fin (Sig (μ n) (L n)) (hN n hn) f.1.2
    obtain ⟨V', hV'⟩ := wt_fin (Sig (μ n) (L n)) (hN n hn) f.2.2
    classical
    refine fin_dom (gg_pos 1) (V := (V ∪ V') ∪ (V ∪ V').image flp) fun x hx => ?_
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hx
    obtain ⟨⟨x1, x2⟩, x3⟩ := hx
    have y1 : flp x ∉ V := fun k => x3 _ (Or.inl k) (flp_flp x)
    have y2 : flp x ∉ V' := fun k => x3 _ (Or.inr k) (flp_flp x)
    rw [hV x x1, hV' x x2, hV _ y1, hV' _ y2]; simp
  · have a := abs_le.1 (wt_le (Sig (μ n) (L n)) (L n) p.1.2 p.2.2 hp x)
    have b := abs_le.1 (wt_le (Sig (μ n) (L n)) (L n) p.1.2 p.2.2 hp (flp x))
    rw [← add_div]
    exact div_nonneg (by linarith [a.1, b.2]) (Real.sqrt_nonneg _)

end half

end RealTime.Wick
