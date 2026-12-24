module

public import DSTriviality.SrcPath

/-!
# Identity (3.2) and Theorem 2 of `notes/transport_notes.md`

`transport_id`: along the flow (3.1) the logarithm of the generating function changes by `½ ∑ Q_uv [(m^F_u - m_u)(m^F_v - m_v) + G^F_uv - G_uv]`.
`transport_two`: Theorem 2 for one system, with explicit error terms.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Metric

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the generating function `⟨exp(∑ F_x φ_x)⟩`. -/
noncomputable def lg (ν : Measure (ι → ℝ)) (F : ι → ℝ) : ℝ := log (∫ φ, exp (lin F φ) ∂ν)

/-- The right side of (3.2). -/
noncomputable def rhs (Q : Matrix ι ι ℝ) (ν νF : Measure (ι → ℝ)) : ℝ :=
  1 / 2 * ∑ x, ∑ y, Q x y * ((mn νF x - mn ν x) * (mn νF y - mn ν y) + cv νF x y - cv ν x y)

variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

lemma lg_eq (N : Matrix ι ι ℝ) (H F : ι → ℝ) : lg (st ρ N H) F = log (∫ φ, exp (PhiFour.pair N φ + lin (H + F) φ) ∂free ι ρ) - log (∫ φ, exp (PhiFour.pair N φ + lin H φ) ∂free ι ρ) := by
  have e : ∀ φ : ι → ℝ, exp (lin F φ) * exp (PhiFour.pair N φ + lin H φ) = exp (PhiFour.pair N φ + lin (H + F) φ) := fun φ => by
    rw [← exp_add, lin_add]; congr 1; ring
  unfold lg
  rw [st_val]
  simp only [e]
  exact log_div (zz_pos hρ N (H + F)).ne' (zz_pos hρ N H).ne'

lemma lg_cont (M Q : Matrix ι ι ℝ) (F : ι → ℝ) {θ : ℝ → ℝ} (hθ : Continuous θ) {H : ℝ → ι → ℝ} (hH : Continuous H) : Continuous fun s => lg (st ρ (M + θ s • Q) (H s)) F := by
  have a := num_cont hρ M Q (Tm.const 1) hθ hH
  have b := num_cont hρ M Q (Tm.const 1) hθ (hH.add continuous_const : Continuous fun s => H s + F)
  simp only [one_mul] at a b
  simp only [lg_eq hρ]
  exact (b.log fun s => (zz_pos hρ (M + θ s • Q) (H s + F)).ne').sub (a.log fun s => (zz_pos hρ (M + θ s • Q) (H s)).ne')

variable {M Q : Matrix ι ι ℝ} {τ : ℝ} {H : ℝ → ι → ℝ}

/-- **The transport identity (3.2).** -/
theorem transport_id (Qs : ∀ x y, Q x y = Q y x) (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) (Q0 : ∀ x y, 0 ≤ Q x y) (Hc : ContinuousOn H (Set.Icc 0 τ)) (H0 : ∀ s ∈ Set.Icc 0 τ, ∀ x, 0 ≤ H s x)
    (Hd : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt H (fun u => -∑ v, Q u v * mn (st ρ (M + s • Q) (H s)) v) s) (F : ι → ℝ) {s : ℝ} (hs : s ∈ Set.Ioo 0 τ) :
    HasDerivAt (fun s => lg (st ρ (M + s • Q) (H s)) F) (rhs Q (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F))) s := by
  -- bounds for the source and its derivative
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn Hc
  have B10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 s (Set.Ioo_subset_Icc_self hs))
  have mb : ∀ t ∈ Set.Ioo 0 τ, ∀ v, |mn (st ρ (M + t • Q) (H t)) v| ≤ mn (st ρ (M + τ • Q) fun _ => B1) v := fun t ht v => by
    have ht' := Set.Ioo_subset_Icc_self ht
    rw [abs_of_nonneg (mn_nonneg hρ (off_nonneg h0 Q0 ht.1.le) (H0 t ht') v)]
    refine mn_mono hρ (off_nonneg h0 Q0 ht.1.le) (fun x y => ?_) (H0 t ht') (fun x => (le_abs_self _).trans ((norm_le_pi_norm (H t) x).trans (hB1 t ht'))) v
    have := mul_le_mul_of_nonneg_right ht.2.le (Q0 x y)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
  set B2 := ∑ u, ∑ v, Q u v * mn (st ρ (M + τ • Q) fun _ => B1) v with hB2
  have mnn : ∀ v, 0 ≤ mn (st ρ (M + τ • Q) fun _ => B1) v := fun v => (abs_nonneg _).trans (mb s hs v)
  have in0 : ∀ u, 0 ≤ ∑ v, Q u v * mn (st ρ (M + τ • Q) fun _ => B1) v := fun u => Finset.sum_nonneg fun v _ => mul_nonneg (Q0 u v) (mnn v)
  have db : ∀ t ∈ Set.Ioo 0 τ, ‖(fun u => -∑ v, Q u v * mn (st ρ (M + t • Q) (H t)) v : ι → ℝ)‖ ≤ B2 := fun t ht => by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun u _ => in0 u)).2 fun u => ?_
    rw [norm_neg]
    refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)) (Finset.single_le_sum (f := fun u => ∑ v, Q u v * mn (st ρ (M + τ • Q) fun _ => B1) v) (fun u _ => in0 u) (Finset.mem_univ u))
    rw [abs_mul, abs_of_nonneg (Q0 u v)]; exact mul_le_mul_of_nonneg_left (mb t ht v) (Q0 u v)
  have B20 : 0 ≤ B2 := Finset.sum_nonneg fun u _ => in0 u
  set B := τ + (B1 + ‖F‖) + B2
  have t0 : 0 < τ := hs.1.trans hs.2
  have F0 := norm_nonneg F
  have b1 : ∀ t ∈ Set.Ioo 0 τ, |t| ≤ B := fun t ht => by rw [abs_of_pos ht.1]; simp only [B]; linarith [ht.2]
  have b2 : ∀ t ∈ Set.Ioo 0 τ, ‖H t‖ ≤ B := fun t ht => by have := hB1 t (Set.Ioo_subset_Icc_self ht); simp only [B]; linarith
  have b2' : ∀ t ∈ Set.Ioo 0 τ, ‖H t + F‖ ≤ B := fun t ht => by have := hB1 t (Set.Ioo_subset_Icc_self ht); have := norm_add_le (H t) F; simp only [B]; linarith
  have b3 : ∀ t ∈ Set.Ioo 0 τ, ‖(fun u => -∑ v, Q u v * mn (st ρ (M + t • Q) (H t)) v : ι → ℝ)‖ ≤ B := fun t ht => by have := db t ht; simp only [B]; linarith
  have a := num_path hρ M Q (Tm.const 1) Hd b1 b2 b3 hs
  have b := num_path hρ M Q (Tm.const 1) (H := fun t => H t + F) (fun t ht => (Hd t ht).add_const F) b1 b2' b3 hs
  simp only [one_mul] at a b
  simp only [lg_eq hρ]
  refine ((b.log (zz_pos hρ (M + s • Q) (H s + F)).ne').sub (a.log (zz_pos hρ (M + s • Q) (H s)).ne')).congr_deriv ?_
  have val : ∀ K : ι → ℝ, (∫ φ, (PhiFour.pair Q φ + lin (fun u => -∑ v, Q u v * mn (st ρ (M + s • Q) (H s)) v) φ) * exp (ex M Q s K φ) ∂free ι ρ) / ∫ φ, exp (PhiFour.pair (M + s • Q) φ + lin K φ) ∂free ι ρ
      = 1 / 2 * ∑ x, ∑ y, Q x y * (cv (st ρ (M + s • Q) K) x y + mn (st ρ (M + s • Q) K) x * mn (st ρ (M + s • Q) K) y)
        - ∑ x, ∑ y, Q x y * (mn (st ρ (M + s • Q) (H s)) y * mn (st ρ (M + s • Q) K) x) := fun K => by
    have h1 := st_val (ρ := ρ) (M + s • Q) K fun φ => PhiFour.pair Q φ + lin (fun u => -∑ v, Q u v * mn (st ρ (M + s • Q) (H s)) v) φ
    refine h1.symm.trans ?_
    have tQ : Tm nsq (PhiFour.pair Q : (ι → ℝ) → ℝ) := by
      have : (PhiFour.pair Q : (ι → ℝ) → ℝ) = fun φ => 1 / 2 * ∑ x, ∑ y, Q x y * (φ x * φ y) := by
        ext φ; unfold PhiFour.pair; congr 1
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      exact (Tm.const _).mul (Tm.sum nsq_nonneg _ fun x => Tm.sum nsq_nonneg _ fun y => (Tm.const _).mul ((tm_coord x).mul (tm_coord y)))
    rw [integral_add (st_int hρ _ _ tQ) (st_int hρ _ _ (tm_lin _)), ev_pair hρ, ev_lin hρ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [neg_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  refine (congrArg₂ (· - ·) (val (H s + F)) (val (H s))).trans ?_
  unfold rhs
  set ν := st ρ (M + s • Q) (H s)
  set ν' := st ρ (M + s • Q) (H s + F)
  -- the symmetric form
  have sy : ∀ a b : ι → ℝ, ∑ x, ∑ y, Q x y * (a y * b x) = 1 / 2 * ∑ x, ∑ y, Q x y * (a y * b x + a x * b y) := fun a b => by
    have : ∑ x, ∑ y, Q x y * (a x * b y) = ∑ x, ∑ y, Q x y * (a y * b x) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [Qs]
    simp only [mul_add, Finset.sum_add_distrib, this]; ring
  simp only [sy, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end DSTriviality.Src
