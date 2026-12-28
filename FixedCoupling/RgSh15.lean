import FixedCoupling.RgBxLim
import FixedCoupling.RgNw9

/-!
# Package S1, part 5: `sh1_jlim`: Wick's rule in the limit gives `bx_JLim`

Hypotheses: the moments of `d_n X` converge to those of `π`; `⟨(∫ hφ)²⟩` converges to `r (h, (-∇²+M²)⁻¹ h)` for linear combinations `h` of the `h_i`;
the mixed moments satisfy Wick's rule for the `∫ h_i φ`, with a matrix `C`, up to `o(1)`.
Then `C` is a covariance matrix, and the limit is `π` times the centred Gaussian law with covariance `C`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

theorem sh1_jlim {s : ℕ → bx_Sys} {d : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (im : ∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P)
    (lin : ∀ n (v : Fin k → ℝ) o, (s n).fld (∑ i, v i • h i) o = ∑ i, v i * (s n).fld (h i) o) (C : Matrix (Fin k) (Fin k) ℝ)
    (C0 : ∀ e : ℕ, Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e ∂(s n).P) atTop (𝓝 (∫ y, y ^ e ∂π)))
    (Q : ∀ v : Fin k → ℝ, Tendsto (fun n => ∫ o, (s n).fld (∑ i, v i • h i) o ^ 2 ∂(s n).P) atTop (𝓝 (r * bx_sobo M2 fun p => (∑ i, v i • h i : C(S4, ℝ)) p)))
    (H : ∀ (e m : ℕ) (i : Fin k) (p : Fin m → Fin k), Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e * ((s n).fld (h i) o * ∏ j, (s n).fld (h (p j)) o) ∂(s n).P
      - ∑ j, C i (p j) * ∫ o, (d n * (s n).fld 1 o) ^ e * ∏ l ∈ Finset.univ.erase j, (s n).fld (h (p l)) o ∂(s n).P) atTop (𝓝 0)) : bx_JLim s d π r M2 h := by
  have am : ∀ n g, bx_Am (s n).P ((s n).fld g) := fun n g => ⟨mf n g, im n g⟩
  have cov : ∀ i j, Tendsto (fun n => ∫ o, (s n).fld (h i) o * (s n).fld (h j) o ∂(s n).P) atTop (𝓝 (C i j)) := fun i j => by
    have := (H 0 1 i fun _ => j).add_const (C i j)
    simp only [pow_zero, one_mul, Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_add_cancel, zero_add] at this
    exact this
  have quad : ∀ v : Fin k → ℝ, Tendsto (fun n => ∫ o, (s n).fld (∑ i, v i • h i) o ^ 2 ∂(s n).P) atTop (𝓝 (v ⬝ᵥ C.mulVec v)) := fun v => by
    have t : Tendsto (fun n => ∑ i, ∑ j, v i * (v j * ∫ o, (s n).fld (h i) o * (s n).fld (h j) o ∂(s n).P)) atTop (𝓝 (∑ i, ∑ j, v i * (v j * C i j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((cov i j).const_mul _).const_mul _
    refine (t.congr fun n => ?_).trans (le_of_eq ?_)
    · have ii : ∀ i j, Integrable (fun o => v i * (v j * ((s n).fld (h i) o * (s n).fld (h j) o))) (s n).P := fun i j => (((am n (h i)).mul (am n (h j))).int.const_mul _).const_mul _
      simp only [← integral_const_mul]
      rw [show (∑ i, ∑ j, ∫ o, v i * (v j * ((s n).fld (h i) o * (s n).fld (h j) o)) ∂(s n).P) = ∫ o, ∑ i, ∑ j, v i * (v j * ((s n).fld (h i) o * (s n).fld (h j) o)) ∂(s n).P by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => ii i j).symm]
      refine integral_congr_ae (ae_of_all _ fun o => ?_)
      dsimp only
      rw [lin, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have qe : ∀ v : Fin k → ℝ, v ⬝ᵥ C.mulVec v = r * bx_sobo M2 fun p => ∑ i, v i * h i p := fun v => by
    have := tendsto_nhds_unique (quad v) (Q v)
    rw [this]; congr 2; ext p
    rw [sum_apply]; simp only [smul_apply, smul_eq_mul]
  have sy : C.IsSymm := Matrix.IsSymm.ext fun i j => tendsto_nhds_unique (cov j i) ((cov i j).congr fun n => integral_congr_ae (ae_of_all _ fun o => mul_comm _ _))
  have ps : C.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact sy) fun v => by
    rw [star_trivial]
    exact ge_of_tendsto' (quad v) fun n => integral_nonneg fun o => sq_nonneg _
  set G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) C with hG
  have mo : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) := by fun_prop
  let ν : ProbabilityMeasure (Fin k → ℝ) := ⟨G.map WithLp.ofLp, (Measure.isProbabilityMeasure_map_iff mo.aemeasurable).2 inferInstance⟩
  have W := nw_wick_gauss C
  -- the mixed moments
  have mom : ∀ e : ℕ, ∀ m : ℕ, ∀ p : Fin m → Fin k, Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e * ∏ j, (s n).fld (h (p j)) o ∂(s n).P) atTop (𝓝 ((∫ y, y ^ e ∂π) * ∫ x, ∏ j, x (p j) ∂G)) := fun e m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p
      rcases m with _ | m
      · simpa using C0 e
      · have fs : ∀ j : Fin m, Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e * ∏ l ∈ Finset.univ.erase j, (s n).fld (h (p l.succ)) o ∂(s n).P) atTop
            (𝓝 ((∫ y, y ^ e ∂π) * ∫ x, ∏ l ∈ Finset.univ.erase j, x (p l.succ) ∂G)) := fun j => by
          have := ih (Finset.univ.erase j : Finset (Fin m)).card (by have := Finset.card_le_univ (Finset.univ.erase j : Finset (Fin m)); rw [Fintype.card_fin] at this; omega)
            fun l => p (((Finset.univ.erase j).equivFin.symm l : Fin m)).succ
          simp only [nw_re (Finset.univ.erase j)]; exact this
        have t := (H e m (p 0) fun j => p j.succ).add (tendsto_finsetSum Finset.univ fun j _ => (fs j).const_mul (C (p 0) (p j.succ)))
        simp only [sub_add_cancel, zero_add] at t
        simp only [Fin.prod_univ_succ]
        refine t.trans (le_of_eq ?_)
        congr 1
        rw [W.eq m (p 0) fun j => p j.succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [nw_cov_gauss ps]; ring
  refine bx_jlim_core hπ eπ Ps mf im ν (fun e => ?_) fun m e p => ?_
  · have h1 := (measurePreserving_inner_multivariateGaussian (μ := 0) ps (WithLp.toLp 2 e)).map_eq
    change (G.map WithLp.ofLp).map _ = _
    rw [Measure.map_map (by fun_prop) mo, ← qe e]
    have e1 : (fun x : EuclideanSpace ℝ (Fin k) => inner ℝ (WithLp.toLp 2 e) x) = (fun x : Fin k → ℝ => ∑ i, e i * x i) ∘ WithLp.ofLp := by
      ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Function.comp_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← e1, h1, inner_zero_right]
  · refine (mom e m p).trans (le_of_eq ?_)
    congr 1
    have := integral_prod_mul (μ := π) (ν := (ν : Measure (Fin k → ℝ))) (fun y : ℝ => y ^ e) fun x : Fin k → ℝ => ∏ j, x (p j)
    rw [this]
    congr 1
    exact (integral_map (μ := G) mo.aemeasurable (f := fun x : Fin k → ℝ => ∏ j, x (p j)) (Continuous.aestronglyMeasurable (by fun_prop))).symm
end Rg
