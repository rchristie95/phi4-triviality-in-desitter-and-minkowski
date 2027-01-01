import RealTime.WickLat
import RealTime.WickStatement

/-!
# Convergence of the `n`-point functions of the lattice fields

`lat_moments`: for random variables `X_n(f) = ∑ W_n(f, x) φ_x` with weights that are linear in `f`, and nonnegative on a set of test functions whose differences are all test functions, convergence of the
characteristic functions implies convergence of all `n`-point functions.  Connected functions exist and are unique (`connected_exists`, `connected_unique`).
-/

open Filter Topology MeasureTheory FlatTriviality Finset

namespace RealTime.Wick

section conn
variable {ι : Type*} [DecidableEq ι]

lemma part_lt {s : Finset ι} {π : Finpartition s} (h : π.parts ≠ {s}) {b : Finset ι} (hb : b ∈ π.parts) : b ⊂ s := by
  refine (π.subset hb).ssubset_of_ne ?_
  rintro rfl
  refine h (Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun d hd => ?_⟩)
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hd
  exact π.eq_of_mem_parts hd hb hx (π.subset hd hx)

/-- The connected functions. -/
noncomputable def conn (W : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  W s - ∑ π : Finpartition s, if h : π.parts = {s} then 0 else ∏ b : π.parts, have := Finset.card_lt_card (part_lt h b.2); conn W b
termination_by s.card

/-- **Connected functions exist.** -/
theorem connected_exists {W : Finset ι → ℂ} (h : W ∅ = 1) : Connected W (conn W) := fun s => by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have u : Unique (Finpartition (∅ : Finset ι)) := inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
    have e : ∀ π : Finpartition (∅ : Finset ι), π.parts = ∅ := fun π => Finpartition.parts_eq_empty_iff.2 rfl
    rw [h, Fintype.sum_unique, e, prod_empty]
  · let top : Finpartition s := Finpartition.indiscrete hs.ne_empty
    have tp : top.parts = {s} := rfl
    have e := conn.eq_1 W s
    have k : ∑ π : Finpartition s, (if h : π.parts = {s} then 0 else ∏ b : π.parts, conn W b) = ∑ π ∈ univ.erase top, ∏ b ∈ π.parts, conn W b := by
      rw [← add_sum_erase _ _ (mem_univ top), dite_eq_left tp, zero_add]
      refine sum_congr rfl fun π hπ => ?_
      rw [dite_eq_right fun h => ne_of_mem_erase hπ (Finpartition.ext (h.trans tp.symm))]
      exact prod_coe_sort π.parts (conn W)
    rw [← add_sum_erase _ _ (mem_univ top), tp, prod_singleton, ← k]
    linear_combination -e

/-- **Connected functions are unique**, on nonempty sets. -/
theorem connected_unique {W T T' : Finset ι → ℂ} (h : Connected W T) (h' : Connected W T') (s : Finset ι) (hs : s.Nonempty) : T s = T' s :=
  tendsto_nhds_unique (connected_lim (W := fun _ => W) (T := fun _ => T) (fun _ => h) h' (fun _ => tendsto_const_nhds) s hs) tendsto_const_nhds |>.symm

end conn

/-- A function with finite support is bounded by any positive function. -/
lemma fin_dom {w g : Site → ℝ} (g0 : ∀ x, 0 < g x) {V : Finset Site} (hV : ∀ x ∉ V, w x = 0) : ∃ M : ℝ, ∀ x, |w x| ≤ M * g x := by
  have p : ∀ x ∈ V, 0 ≤ |w x| / g x := fun x _ => div_nonneg (abs_nonneg _) (g0 x).le
  refine ⟨∑ x ∈ V, |w x| / g x, fun x => ?_⟩
  by_cases hx : x ∈ V
  · rw [← div_le_iff₀ (g0 x)]; exact single_le_sum p hx
  · rw [hV x hx, abs_zero]; exact mul_nonneg (sum_nonneg p) (g0 x).le

open Classical in
/-- **Convergence of all `n`-point functions of the lattice fields.** -/
theorem lat_moments {V : Type} [AddCommGroup V] [Module ℝ V] {C : V → V → ℝ} (hC : Form C) {P : Set V} (hP : ∀ f, ∃ p ∈ P, ∃ q ∈ P, f = p - q) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hL : ∀ n, Lat (μ n))
    {X : ℕ → V → (Site → ℝ) → ℝ} {W : ℕ → V → Site → ℝ} (N : ℕ) {g : ℕ → Site → ℝ} (g0 : ∀ n x, 0 < g n x) (gs : ∀ n, N ≤ n → Summable (g n)) (Wl : ∀ n h (s : ℝ) a x, W n (h + s • a) x = W n h x + s * W n a x)
    (Wb : ∀ n, N ≤ n → ∀ f, ∃ M : ℝ, ∀ x, |W n f x| ≤ M * g n x) (WP : ∀ n, N ≤ n → ∀ p ∈ P, ∀ x, 0 ≤ W n p x) (hX : ∀ n, N ≤ n → ∀ f φ, X n f φ = ∑' x, W n f x * φ x)
    (ch : ∀ f, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * X n f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) : MomentsTo Set.univ μ X C := by
  have W' : ∀ n, N ≤ n → ∀ f, Summable (W n f) := fun n hn f => by
    obtain ⟨M, hM⟩ := Wb n hn f
    exact Summable.of_norm_bounded ((gs n hn).mul_left M) hM
  set Y : ℕ → V → (Site → ℝ) → ℝ := fun n f φ => if Summable (fun x => g n x * |φ x|) then ∑' x, W n f x * φ x else 0 with hY
  have su : ∀ n, N ≤ n → ∀ φ : Site → ℝ, Summable (fun x => g n x * |φ x|) → ∀ f, Summable fun x => W n f x * φ x := fun n hn φ s f => by
    obtain ⟨M, hM⟩ := Wb n hn f
    refine Summable.of_norm_bounded (s.mul_left M) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have ae1 : ∀ n, N ≤ n → ∀ᵐ φ ∂(μ n : Measure (Site → ℝ)), Summable fun x => g n x * |φ x| := fun n hn => (hL n).summable (fun x => (g0 n x).le) (gs n hn)
  have XY : ∀ n, N ≤ n → ∀ᵐ φ ∂(μ n : Measure (Site → ℝ)), ∀ f, Y n f φ = X n f φ := fun n hn => (ae1 n hn).mono fun φ s f => by rw [hX n hn]; exact ite_eq_left s
  have ms : ∀ n, N ≤ n → ∀ f, AEStronglyMeasurable (Y n f) (μ n : Measure (Site → ℝ)) := fun n hn f => by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun M => (cont_lin (DSTriviality.Current.zb M) (W n f)).aestronglyMeasurable) ((ae1 n hn).mono fun φ s => ?_)
    have : Y n f φ = ∑' x, W n f x * φ x := ite_eq_left s
    rw [this]
    exact (su n hn φ s f).hasSum.comp DSTriviality.Current.zb_top
  have lin : ∀ n, N ≤ n → ∀ h (s : ℝ) a φ, Y n (h + s • a) φ = Y n h φ + s * Y n a φ := fun n hn h s a φ => by
    simp only [hY]
    split_ifs with k
    · rw [← tsum_mul_left, ← (su n hn φ k h).tsum_add ((su n hn φ k a).mul_left s)]
      exact tsum_congr fun x => by rw [Wl]; ring
    · simp
  have ni : ∀ n, N ≤ n → ∀ p ∈ P, Nice (μ n : Measure (Site → ℝ)) (Y n p) := fun n hn p hp => by
    have Z := (hL n).nice (WP n hn p hp) (W' n hn p)
    have e : Y n p =ᵐ[(μ n : Measure (Site → ℝ))] fun φ => ∑' x, W n p x * φ x := (ae1 n hn).mono fun φ s => ite_eq_left s
    have i : ∀ F : ℝ → ℝ, ∫ φ, F (Y n p φ) ∂(μ n : Measure (Site → ℝ)) = ∫ φ, F (∑' x, W n p x * φ x) ∂(μ n : Measure (Site → ℝ)) := fun F => integral_congr_ae (e.mono fun φ s => congrArg F s)
    refine ⟨Z.meas.congr e.symm, fun c => ⟨(Z.exp c).1.congr (e.symm.mono fun φ s => congrArg (fun y => Real.exp (c * y)) s), ?_⟩, ?_⟩
    · rw [i fun y => Real.exp (c * y), i fun y => y ^ 2]; exact (Z.exp c).2
    · rw [i fun y => y ^ 4, i fun y => y ^ 2]; exact Z.four
  have sh : ∀ n, N ≤ n + N := fun n => Nat.le_add_left _ _
  have key := fun (k : ℕ) (f : Fin k → V) (s : Finset (Fin k)) => nice_moments hC (μ := fun n => (μ (n + N) : Measure (Site → ℝ))) (X := fun n => Y (n + N)) hP (fun n => ms _ (sh n)) (fun n => lin _ (sh n)) (fun n => ni _ (sh n))
    (fun f => ((ch f).comp (tendsto_add_atTop_nat N)).congr fun n => integral_congr_ae ((XY _ (sh n)).mono fun φ h => by dsimp only; rw [h])) f s
  have pe : ∀ n, N ≤ n → ∀ (k : ℕ) (f : Fin k → V) (s : Finset (Fin k)), (fun φ => ∏ i ∈ s, Y n (f i) φ) =ᵐ[(μ n : Measure (Site → ℝ))] fun φ => ∏ i ∈ s, X n (f i) φ := fun n hn k f s =>
    (XY n hn).mono fun φ h => prod_congr rfl fun i _ => h _
  intro k f _
  have lim : ∀ s : Finset (Fin k), Tendsto (fun n => ((∫ φ, ∏ i ∈ s, X n (f i) φ ∂(μ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (pairSum (fun i j => (C (f i) (f j) : ℂ)) s)) := fun s => by
    refine (tendsto_add_atTop_iff_nat N).1 ((key k f s).2.congr fun n => ?_)
    rw [integral_congr_ae (pe _ (sh n) k f s)]
  refine ⟨eventually_atTop.2 ⟨N, fun n hn s => ?_⟩, lim, fun n => conn _, fun n => connected_exists (by simp), fun s hs => ?_⟩
  · have := (key k f s).1 (n - N)
    simp only [Nat.sub_add_cancel hn] at this
    exact this.congr (pe n hn k f s)
  · exact connected_lim (fun n => connected_exists (by simp)) ((connected_pairSum (c := fun i j => (C (f i) (f j) : ℂ)) fun s => if s.card = 2 then pairVal (fun i j => (C (f i) (f j) : ℂ)) s else 0).2 fun s _ => rfl) lim s hs

end RealTime.Wick
