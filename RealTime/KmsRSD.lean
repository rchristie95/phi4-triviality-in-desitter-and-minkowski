import RealTime.KmsRS
import RealTime.KmsCyc
import RealTime.KmsConc

/-!
# The Reeh–Schlieder property of the static patch

`patch_rs`: the vectors `φ(f)Ω`, `f` supported in a static patch, are total.  `patch_apart`: the fields of the opposite patch commute.  `patch_time`: the time translations of the observer.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix ContDiff

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

lemma near_pt : ∃ r : ℝ, 0 < r ∧ ∀ x : Fin 4 → ℝ, ‖x - ![-1, 0, 0, 0]‖ < r → ‖x‖ ≤ 2 ∧ 1 / 2 ≤ |rel .dS x| ∧ rhc .dS x ∈ Metric.closedBall (![0, 0, 0, 0, 1] : Fin 5 → ℝ) (1 / 8) := by
  have e : rhc .dS ![-1, 0, 0, 0] = ![0, 0, 0, 0, 1] := by funext i; fin_cases i <;> simp [rhc]
  have c : ContinuousAt (rhc .dS) ![-1, 0, 0, 0] := (rhc_smooth (by simp [rel])).continuousAt
  obtain ⟨r, r0, h⟩ := Metric.eventually_nhds_iff.1 (c.eventually (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8)))
  rw [e] at h
  refine ⟨min r (1 / 2), lt_min r0 (by norm_num), fun x hx => ⟨?_, ?_, h (by rw [dist_eq_norm]; exact hx.trans_le (min_le_left _ _))⟩⟩
  · have n : ‖(![-1, 0, 0, 0] : Fin 4 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => by fin_cases i <;> simp
    have := norm_sub_norm_le x ![-1, 0, 0, 0]
    linarith [hx.trans_le (min_le_right r (1 / 2))]
  · have := abs_le.1 (((norm_le_pi_norm (x - ![-1, 0, 0, 0]) 0)).trans (hx.trans_le (min_le_right r (1 / 2))).le)
    simp at this
    change 1 / 2 ≤ |-x 0|
    rw [le_abs]; left; linarith [this.2]

/-- The standard patch and the standard realisation. -/
theorem patch_rs0 {ψ : OneP} (h : ∀ f ∈ patch 1, inner ℂ (wS NS .dS f) ψ = 0) : ψ = 0 := by
  have hN := NS_pos
  obtain ⟨r, r0, hr⟩ := near_pt
  let χ : ContDiffBump (![0, 0, 0, 0, 1] : Fin 5 → ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine rs_ball ![-1, 0, 0, 0] r0 fun g hg => ?_
  obtain ⟨f, hf, e⟩ := exists_inCh .dS g (r := 1 / 2) (B := 2) (by norm_num) fun x hx => ⟨(hr x (hg x hx)).1, (hr x (hg x hx)).2.1⟩
  have t : (fun X => χ X * f X) ∈ TestFn := ⟨χ.contDiff.mul hf.1.1, hf.1.2.mul_left⟩
  have c : InCh .dS fun X => χ X * f X := ⟨t, fun X hX => hf.2 X (closure_mono (fun Y hY => right_ne_zero_of_mul hY) hX)⟩
  have e' : ∀ x, cr g x = hch .dS (fun X => χ X * f X) x := fun x => by
    have k := e x
    unfold hch at k ⊢
    change _ = χ (rhc .dS x) * f (rhc .dS x) * _
    by_cases q : cr g x = 0
    · rw [q] at k ⊢
      rw [mul_assoc, ← k, mul_zero]
    · rw [χ.one_of_mem_closedBall (hr x (hg x q)).2.2, one_mul]; exact k
  have m : (⟨_, t⟩ : TestFn) ∈ patch 1 := fun X hX _ => by
    have hX : X ∈ tsupport χ := closure_mono (fun Y hY => left_ne_zero_of_mul hY) hX
    rw [χ.tsupport_eq] at hX
    have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 (mem_closedBall_iff_norm.1 hX)
    have h0 := abs_le.1 (h 0)
    have h4 := abs_le.1 (h 4)
    simp at h0 h4
    refine ⟨X, by rw [Matrix.one_mulVec], ?_⟩
    rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, h4.1, h4.2]
  have k := h _ m
  rw [wS_eq (S := .dS) hN (f := ⟨_, t⟩) (v := (cn NS : ℂ) • (wf_mem g).toLp (wf g)) fun Z hZ => wS_chart hN c e' hZ, inner_smul_left] at k
  have c0' : conj (cn NS : ℂ) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast (cn_pos hN).ne')
  rw [← inner_conj_symm, map_eq_zero]
  unfold wv
  rw [inner_smul_left, (mul_eq_zero.1 k).resolve_left c0', mul_zero]

/-- Isometries carry test functions. -/
lemma push {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (f : TestFn) : ∃ f' : TestFn, Carried .dS Λ f f' ∧ ∀ X ∈ tsupport f'.1, ∃ Y ∈ tsupport f.1, X = Λ *ᵥ Y := by
  obtain ⟨M, m, a, b⟩ := isom_inv l
  obtain ⟨t1, t2⟩ := test_comp M b a f.2
  refine ⟨⟨_, t1⟩, fun X _ => ?_, fun X hX => ⟨M *ᵥ X, t2 X hX, by rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]⟩⟩
  change f.1 (M *ᵥ (Λ *ᵥ X)) = f.1 X
  rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]

lemma pt_back {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {Y : Fin 5 → ℝ} (h : Pt .dS (Λ *ᵥ Y)) : Pt .dS Y := by
  unfold Pt at *; rwa [iso_form l] at h

lemma patch_time {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) {f : TestFn} (hf : f ∈ patch Λ) : ∃ f' ∈ patch Λ, Carried .dS (time Λ s) f f' := by
  obtain ⟨f', c, h⟩ := push (time_isom l s) f
  refine ⟨f', fun X hX p => ?_, c⟩
  obtain ⟨Y, hY, rfl⟩ := h X hX
  exact inPatch_time l Y s (hf Y hY (pt_back (time_isom l s) p))

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}

/-- **The Reeh–Schlieder property of a static patch**, for one particle. -/
theorem patch_rs [CompleteSpace K] (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {ψ : K} (h : ∀ f ∈ patch Λ, inner ℂ (w f) ψ = 0) : ψ = 0 := by
  obtain ⟨J, L⟩ := exists_lift P
  obtain ⟨m, a, b⟩ := inv_isom l
  have inv : U Λ (U Λ⁻¹ ψ) = ψ := by
    have := (P.U_mul _ _ l m).2
    rw [a, P.U_one] at this
    exact congrArg (fun A : K →L[ℂ] K => A ψ) this
  have z : J (U Λ⁻¹ ψ) = 0 := patch_rs0 fun f hf => by
    obtain ⟨f', c, hf'⟩ := push l f
    have mem : f' ∈ patch Λ := fun X hX p => by
      obtain ⟨Y, hY, rfl⟩ := hf' X hX
      obtain ⟨Y', e, hY'⟩ := hf Y hY (pt_back l p)
      rw [Matrix.one_mulVec] at e
      exact ⟨Y, rfl, by rw [e]; exact hY'⟩
    rw [← L.test, L.iso, ← P.U_unitary Λ l, inv, P.cov Λ f f' l c]
    exact h f' mem
  have n := L.iso (U Λ⁻¹ ψ) (U Λ⁻¹ ψ)
  rw [z, inner_zero_left] at n
  rw [← inv, inner_self_eq_zero.1 n.symm, map_zero]

/-- The vectors of a patch form a real subspace. -/
lemma patch_space (P : Particle .dS wDS 0 sphereE k w U q) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : ∃ R : Submodule ℝ K, (R : Set K) = w '' patch Λ :=
  ⟨{ carrier := w '' patch Λ
     add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, (patch Λ).add_mem hf hg, P.w_add f g⟩
     zero_mem' := ⟨0, (patch Λ).zero_mem, by have := P.w_smul 0 0; simpa using this⟩
     smul_mem' := by
       rintro c _ ⟨f, hf, rfl⟩
       refine ⟨c • f, fun X hX p => hf X (closure_mono (fun Y hY => ?_) hX) p, by rw [P.w_smul]; exact Complex.coe_smul c (w f)⟩
       exact fun z => hY (by change c * f.1 Y = 0; rw [z, mul_zero]) }, rfl⟩
end

/-! ### The opposite patch -/

/-- The rotation by the angle `π` that carries the static patch to the opposite one. -/
def opp : Matrix (Fin 5) (Fin 5) ℝ := !![1, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, -1]

lemma opp_isom : Isom .dS opp := by
  refine ⟨?_, by simp [opp]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [opp, gm, Space.sgn, Matrix.mul_apply, Fin.sum_univ_five]

lemma opp_sep {y : Fin 5 → ℝ} {z : Fin 5 → ℝ} (h1 : |y 0| < y 4) (h2 : |z 0| < -z 4) : 0 < form .dS (y - z) (y - z) := by
  simp only [form, Space.sgn, Pi.sub_apply, one_mul]
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  have p1 : 0 < (y 4 - y 0) * (-z 4 - z 0) := mul_pos (by linarith [a1.2]) (by linarith [a2.2])
  have p2 : 0 < (y 4 + y 0) * (-z 4 + z 0) := mul_pos (by linarith [a1.1]) (by linarith [a2.1])
  have p3 : 0 < (y 4 - y 0) * (y 4 + y 0) := mul_pos (by linarith [a1.2]) (by linarith [a1.1])
  have p4 : 0 < (-z 4 - z 0) * (-z 4 + z 0) := mul_pos (by linarith [a2.2]) (by linarith [a2.1])
  nlinarith [sq_nonneg (y 1 - z 1), sq_nonneg (y 2 - z 2), sq_nonneg (y 3 - z 3)]

/-- The fields of a static patch and of the opposite one are spacelike to each other. -/
lemma patch_apart {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch (Λ * opp)) : Apart .dS f g := by
  intro X hX Y hY pX pY
  obtain ⟨x, rfl, hx⟩ := hf X hX pX
  obtain ⟨y, e, hy⟩ := hg Y hY pY
  rw [← Matrix.mulVec_mulVec] at e
  rw [e] at pY ⊢
  rw [← Matrix.mulVec_sub, iso_form l]
  have o0 : (opp *ᵥ y) 0 = y 0 := by simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have o4 : (opp *ᵥ y) 4 = -y 4 := by simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  exact opp_sep hx (by rw [o0, o4, neg_neg]; exact hy)

end RealTime.Kms
