import FixedCoupling.RgCrX8
import DSTriviality.BFFin
import DSTriviality.Strict
/-!
# The susceptibility of the torus as a function of the mass

`crC_leb`: `X(s') ≤ X(s) (1 + (s - s') X(s'))` for `s' < s` (Lebowitz' inequality, integrated). `crC_low`: tori of side `≥ C s^(-1/2) (1+|log s|)` have susceptibility at least
`1/(3s)` at the mass `s` above the critical one.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS
open DSTriviality.Spin (G G4 gV Law)
variable {l : ℝ}

lemma crC_pos {V : Type} [Fintype V] [DecidableEq V] (hl : 0 < l) (mu : ℝ) (M : Matrix V V ℝ) (x : V) : 0 < G (nphi l mu) M x x := by
  have L := nphi_law (mu := mu) hl
  have := nphi_prob (mu := mu) hl
  unfold Spin.G Spin.ev
  refine div_pos ?_ (Spin.Z_pos L _)
  have i := Spin.ev_int L M ((Spin.tm_coord x).mul (Spin.tm_coord x))
  rw [integral_pos_iff_support_of_nonneg (fun φ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) i]
  have n0 : nphi l mu {0} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ))
  have z : Spin.free V (nphi l mu) (Function.eval x ⁻¹' {0}) = 0 := Measure.pi_eval_preimage_null _ n0
  have u : Spin.free V (nphi l mu) Set.univ = 1 := by unfold Spin.free; exact measure_univ
  have s : (Set.univ : Set (V → ℝ)) ⊆ (Function.support fun φ : V → ℝ => φ x * φ x * Real.exp (PhiFour.pair M φ)) ∪ Function.eval x ⁻¹' {0} := fun φ _ => by
    by_cases h : φ x = 0
    · exact Or.inr h
    · exact Or.inl (mul_ne_zero (mul_ne_zero h h) (Real.exp_pos _).ne')
  have b := (measure_mono s).trans (measure_union_le (μ := Spin.free V (nphi l mu)) _ _)
  rw [z, u, add_zero] at b
  exact lt_of_lt_of_le one_pos b

variable {n : ℕ} [NeZero n]

lemma crC_Xpos (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) : 0 < ∑ y, gT (nphi l mu) J n 0 y :=
  sum_pos' (fun y _ => gT_nonneg (nphi_law hl) _ _ _) ⟨0, mem_univ _, crC_pos hl mu _ _⟩

/-- `0 ≤ - dX/ds ≤ X²`. -/
lemma crC_XD (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) (s : ℝ) : 0 ≤ XD (nphi l mu) (mJ (tJ (n := n) J)) 1 0 s ∧
    XD (nphi l mu) (mJ (tJ (n := n) J)) 1 0 s ≤ (∑ y, gT (nphi l (mu + s)) J n 0 y) ^ 2 := by
  have I : ∀ m, Law (nphi l m) := fun m => nphi_law hl
  have H := hom_one (n := n) J s
  constructor
  · have g := phi_grow (o := (0 : To n)) hl mu (tJ_symm J) H s
    have b : 0 ≤ ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 s) 0 y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans g) (by positivity)
  · set g := gT (nphi l (mu + s)) J n with hg
    have c : ∀ y u, c4 (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 s) 0 y u u ≤ 2 * (g 0 u * g u y) := fun y u => by
      have U := Dom.U4_nonneg (mu := mu + s) hl (A := mJ (tJ (n := n) J)) (fun _ _ => NNReal.coe_nonneg _) 0 y u u
      have e4 : G4 (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 s) 0 y u u = G4 (nphi l (mu + s)) (mJ (tJ (n := n) J)) 0 y u u := ev_Ks hl mu _ s _
      unfold c4
      rw [e4, gT_mass hl, gT_mass hl]
      unfold Dom.U4 at U
      rw [Spin.G_symm _ _ y u] at U
      simp only [hg, gT]
      linarith
    unfold XD
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    calc _ ≤ 1 / 2 * ∑ u, ∑ y, 2 * (g 0 u * g u y) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun y _ => c y u) (by norm_num)
      _ = ∑ u, g 0 u * ∑ y, g u y := by simp only [← mul_sum]; ring
      _ = _ := by simp only [hg, gT_sum (I (mu + s)) J]; rw [← sum_mul, sq]

/-- The susceptibility decreases in the mass, and `1/X` is Lipschitz with constant one. -/
theorem crC_leb (hl : 0 < l) (J : ℝ≥0) {a b : ℝ} (hab : a ≤ b) : ∑ y, gT (nphi l b) J n 0 y ≤ ∑ y, gT (nphi l a) J n 0 y ∧
    ∑ y, gT (nphi l a) J n 0 y ≤ (∑ y, gT (nphi l b) J n 0 y) * (1 + (b - a) * ∑ y, gT (nphi l a) J n 0 y) := by
  set W : ℝ → ℝ := fun s => ∑ y, gT (nphi l s) J n 0 y with hW
  have p : ∀ s, 0 < W s := fun s => crC_Xpos hl s J
  have d : ∀ s, HasDerivAt W (-XD (nphi l 0) (mJ (tJ (n := n) J)) 1 0 s) s := fun s => by
    have := X_ds (nphi_law (mu := 0) hl) (mJ (tJ (n := n) J)) 1 0 s
    simp only [gT_mass hl, zero_add] at this
    exact this
  have D := fun s => crC_XD (n := n) hl 0 J s
  simp only [zero_add] at D
  have an : Antitone W := antitone_of_deriv_nonpos (fun s => (d s).differentiableAt) fun s => by rw [(d s).deriv]; linarith [(D s).1]
  refine ⟨an hab, ?_⟩
  have d2 : ∀ s, HasDerivAt (fun s => s - (W s)⁻¹) (1 - -(-XD (nphi l 0) (mJ (tJ (n := n) J)) 1 0 s) / W s ^ 2) s := fun s => (hasDerivAt_id' s).sub ((d s).fun_inv (p s).ne')
  have mo : Monotone fun s => s - (W s)⁻¹ := monotone_of_deriv_nonneg (fun s => (d2 s).differentiableAt) fun s => by
    rw [(d2 s).deriv, neg_neg, sub_nonneg, div_le_one (pow_pos (p s) 2)]; exact (D s).2
  have m := mo hab
  simp only at m
  change W a ≤ W b * (1 + (b - a) * W a)
  have pa := p a
  have pb := p b
  have k : (W b)⁻¹ ≤ (W a)⁻¹ + (b - a) := by linarith
  calc W a = W a * W b * (W b)⁻¹ := by field_simp
    _ ≤ W a * W b * ((W a)⁻¹ + (b - a)) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by field_simp

omit [NeZero n] in
/-- At the critical mass the susceptibility of large tori is large. -/
lemma crC_div (hl : 0 < l) {mu : ℝ} (hJ : Jc (nphi l mu) = 1) (X : ℝ) (n₀ : ℕ) : ∃ N : ℕ, n₀ ≤ N ∧ ∃ _ : NeZero N, X ≤ ∑ y, gT (nphi l mu) 1 N 0 y := by
  have I : Law (nphi l mu) := nphi_law hl
  have inf := Jc_inf I (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  rw [hJ] at inf
  obtain ⟨r, hr⟩ : ∃ r, |X| < ∑ x ∈ zb r, gV (nphi l mu) (fl 1) (zb r) 0 x := by
    by_contra h
    push Not at h
    exact (Xi_box I (abs_nonneg X) h).1 inf
  have : NeZero (2 * r + 2 + n₀) := ⟨by omega⟩
  refine ⟨2 * r + 2 + n₀, by omega, this, (le_abs_self X).trans (hr.le.trans ?_)⟩
  have hn : 2 * r + 1 < 2 * r + 2 + n₀ := by omega
  have z : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  refine (sum_le_sum fun x hx => box_torus I 1 hn z hx).trans ?_
  rw [pr_zero, ← sum_image (f := fun y => gT (nphi l mu) 1 _ 0 y) fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h]
  exact sum_le_univ_sum_of_nonneg fun y => gT_nonneg I _ _ _

/-- **Lower bound above the critical mass**, on tori that need not be large compared with a power of the logarithm. -/
theorem crC_low : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → l ≤ 1 → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (n : ℕ) [NeZero n], C / s * (1 + |Real.log s|) ^ 2 ≤ (n : ℝ) ^ 2 → 1 / (3 * s) ≤ ∑ y, gT (nphi l (mu + s)) 1 n 0 y := by
  obtain ⟨C, C0, hC⟩ := crX_set
  refine ⟨16 * C, by positivity, fun {l} hl l1 mu hJ s hs n _ hn => ?_⟩
  have s0 := hs.1
  obtain ⟨r, r1, r2, S, W, S0, Sr, SW, Y⟩ := hC hl l1 mu hJ s hs
  have I : Law (nphi l (mu + s)) := nphi_law hl
  have r4 : (4 * r : ℝ) ≤ n := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ hn
    calc (4 * r : ℝ) ^ 2 = 16 * (r : ℝ) ^ 2 := by ring
      _ ≤ 16 * (C / s * (1 + |Real.log s|) ^ 2) := by linarith
      _ = _ := by ring
  have r5 : 4 * r ≤ n := by exact_mod_cast r4
  have hn' : 2 * r + 1 < n := by omega
  -- the set in the torus of side `n`
  have up : ∑ x ∈ S, gV (nphi l (mu + s)) (fl 1) S 0 x ≤ ∑ y, gT (nphi l (mu + s)) 1 n 0 y := by
    refine (sum_le_sum fun x hx => (Spin.gV_mono I fl_nonneg Sr 0 x).trans (box_torus I 1 hn' (Sr S0) (Sr hx))).trans ?_
    rw [pr_zero, ← sum_image (f := fun y => gT (nphi l (mu + s)) 1 n 0 y) (crX_inj hn' Sr)]
    exact sum_le_univ_sum_of_nonneg fun y => gT_nonneg I _ _ _
  refine le_trans ?_ up
  -- a very large torus
  obtain ⟨N, hN, _, X⟩ := crC_div hl hJ (2 / s) n
  have t := crX_torus I (add_law_phi hl _) (lieb_phi hl _) 1 (n := N) (by omega) Sr S0 SW
  have L := (crC_leb (n := N) hl 1 (show mu ≤ mu + s by linarith)).2
  have p := crC_Xpos (n := N) hl (mu + s) 1
  rw [add_sub_cancel_left] at L
  generalize ∑ y, gT (nphi l mu) 1 N 0 y = A at L X
  generalize ∑ y, gT (nphi l (mu + s)) 1 N 0 y = B at L t p
  have A0 : 2 ≤ s * A := by rw [div_le_iff₀ s0] at X; linarith
  have B2 : 2 / (3 * s) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 < 1 + s * A := by linarith
    refine le_of_mul_le_mul_right ?_ h1
    have := mul_le_mul_of_nonneg_left L s0.le
    nlinarith
  have : 1 / (3 * s) = 1 / 2 * (2 / (3 * s)) := by ring
  rw [this]
  nlinarith

end Rg
