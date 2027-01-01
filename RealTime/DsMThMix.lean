import RealTime.DsMThFock
import Mathlib.Analysis.Complex.AbsMax

/-!
# Return to equilibrium, and the temperature is unique

If the matrix elements `⟨φ, V s ψ⟩` of one particle tend to zero (`Mixing`), then in the Fock space the expectation of an observable in any state tends to its expectation in the vacuum
(`Weyl.relax`), and the vacuum is a KMS state at no more than one temperature (`Weyl.unique`).

This general file has the same content as `RealTime/KmsMix.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

lemma tendsto_approx {F : Filter ℝ} {f : ℝ → ℂ} {L : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ (f' : ℝ → ℂ) (L' : ℂ), Tendsto f' F (𝓝 L') ∧ (∀ s, ‖f s - f' s‖ ≤ ε) ∧ ‖L - L'‖ ≤ ε) : Tendsto f F (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨f', L', t, a, b⟩ := h (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 t (ε / 4) (by positivity)] with s hs
  rw [dist_eq_norm] at *
  calc ‖f s - L‖ = ‖(f s - f' s) + (f' s - L') - (L - L')‖ := by congr 1; ring
    _ ≤ ‖f s - f' s‖ + ‖f' s - L'‖ + ‖L - L'‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith [a s]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Limits of matrix elements of bounded families follow from a total set. -/
lemma matrix_lim {F : Filter ℝ} {T : ℝ → E →L[ℂ] E} {C : ℝ} (hT : ∀ s x, ‖T s x‖ ≤ C * ‖x‖) {c : ℂ} {A : Set E} (d : Dense (Submodule.span ℂ A : Set E))
    (h : ∀ a ∈ A, ∀ b ∈ A, Tendsto (fun s => inner ℂ a (T s b)) F (𝓝 (c * inner ℂ a b))) (x y : E) : Tendsto (fun s => inner ℂ x (T s y)) F (𝓝 (c * inner ℂ x y)) := by
  have sp : ∀ a ∈ Submodule.span ℂ A, ∀ b ∈ Submodule.span ℂ A, Tendsto (fun s => inner ℂ a (T s b)) F (𝓝 (c * inner ℂ a b)) := fun a ha b hb => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact h a ha b hb
      | zero => simpa using tendsto_const_nhds
      | add b b' _ _ h1 h2 => simpa only [map_add, inner_add_right, mul_add] using h1.add h2
      | smul r b _ h1 => simpa only [map_smul, inner_smul_right, mul_left_comm c] using h1.const_mul r
    | zero => simpa using tendsto_const_nhds
    | add a a' _ _ h1 h2 => simpa only [inner_add_left, mul_add] using h1.add h2
    | smul r a _ h1 => simpa only [inner_smul_left, mul_left_comm c] using h1.const_mul (conj r)
  have C0 : 0 ≤ |C| := abs_nonneg C
  have hT' : ∀ s x, ‖T s x‖ ≤ |C| * ‖x‖ := fun s x => (hT s x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg x))
  refine tendsto_approx fun ε e0 => ?_
  set M := (|C| + ‖c‖ + 1) * (‖x‖ + ‖y‖ + 2) with hM
  have M0 : 0 < M := by positivity
  set δ := min 1 (ε / M) with hδ
  have d0 : 0 < δ := lt_min one_pos (by positivity)
  have dM : M * δ ≤ ε := by
    have := min_le_right 1 (ε / M)
    calc M * δ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left this M0.le
      _ = ε := by field_simp
  obtain ⟨a, ha, xa⟩ := Metric.mem_closure_iff.1 (d x) δ d0
  obtain ⟨b, hb, yb⟩ := Metric.mem_closure_iff.1 (d y) δ d0
  rw [dist_eq_norm] at xa yb
  have na : ‖a‖ ≤ ‖x‖ + 1 := by
    have := norm_sub_norm_le a x; rw [norm_sub_rev] at this; linarith [min_le_left 1 (ε / M)]
  have key : ∀ S : E → E, (∀ u v, S (u - v) = S u - S v) → ∀ D : ℝ, 0 ≤ D → D ≤ |C| + ‖c‖ + 1 → (∀ u, ‖S u‖ ≤ D * ‖u‖) → ‖inner ℂ x (S y) - inner ℂ a (S b)‖ ≤ ε := fun S hS D D0 hD hb => by
    have e : inner ℂ x (S y) - inner ℂ a (S b) = inner ℂ (x - a) (S y) + inner ℂ a (S (y - b)) := by rw [hS, inner_sub_left, inner_sub_right]; ring
    rw [e]
    calc ‖inner ℂ (x - a) (S y) + inner ℂ a (S (y - b))‖ ≤ ‖x - a‖ * ‖S y‖ + ‖a‖ * ‖S (y - b)‖ := (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ δ * (D * ‖y‖) + (‖x‖ + 1) * (D * δ) := by
        have h1 := hb y
        have h2 := (hb (y - b)).trans (mul_le_mul_of_nonneg_left yb.le D0)
        gcongr
      _ = D * (‖x‖ + ‖y‖ + 1) * δ := by ring
      _ ≤ M * δ := by
        refine mul_le_mul_of_nonneg_right ?_ d0.le
        rw [hM]; gcongr; linarith
      _ ≤ ε := dM
  refine ⟨_, _, sp a ha b hb, fun s => key (T s) (fun u v => map_sub _ _ _) |C| C0 (by linarith [norm_nonneg c]) (hT' s), ?_⟩
  have := key (fun u => c • u) (fun u v => smul_sub _ _ _) ‖c‖ (norm_nonneg c) (by linarith) fun u => (norm_smul c u).le
  simpa only [inner_smul_right] using this

/-- **Mixing**: the matrix elements tend to zero. -/
def Mixing (V : ℝ → E →L[ℂ] E) : Prop := ∀ φ ψ, Tendsto (fun s => inner ℂ φ (V s ψ)) atTop (𝓝 0) ∧ Tendsto (fun s => inner ℂ φ (V s ψ)) atBot (𝓝 0)

lemma mixing_of {V : ℝ → E →L[ℂ] E} (hV : UGroup V) {A : Set E} (d : Dense (Submodule.span ℂ A : Set E)) (h : ∀ a ∈ A, ∀ b ∈ A, Tendsto (fun s => inner ℂ a (V s b)) atTop (𝓝 0)) : Mixing V := by
  have k : ∀ φ ψ, Tendsto (fun s => inner ℂ φ (V s ψ)) atTop (𝓝 0) := fun φ ψ => by
    have := matrix_lim (c := 0) (C := 1) (T := V) (F := atTop) (fun s x => by rw [hV.norm, one_mul]) d (fun a ha b hb => by simpa using h a ha b hb) φ ψ
    simpa using this
  refine fun φ ψ => ⟨k φ ψ, ?_⟩
  have t := (Complex.continuous_conj.tendsto 0).comp ((k ψ φ).comp tendsto_neg_atBot_atTop)
  rw [map_zero] at t
  refine t.congr fun s => ?_
  simp only [Function.comp, inner_conj_symm]
  exact hV.adj s φ ψ

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
variable {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

lemma Weyl.Φ_norm (f : T) (x : H) : ‖Φ f x‖ = ‖x‖ := by
  have := F.Φ_unitary f x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)

/-- **Return to equilibrium.** -/
theorem Weyl.relax (m : Mixing V) (de : Dense (Submodule.span ℂ (Set.range e) : Set H)) {B : H →L[ℂ] H} (hB : B ∈ closure (Submodule.span ℂ (Set.range Φ) : Set (H →L[ℂ] H))) (x y : H)
    {𝓛 : Filter ℝ} (h𝓛 : 𝓛 = atTop ∨ 𝓛 = atBot) : Tendsto (fun s => inner ℂ x (Γ s (B (Γ (-s) y)))) 𝓛 (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0)))) := by
  have m1 : ∀ φ ψ, Tendsto (fun s => inner ℂ φ (V s ψ)) 𝓛 (𝓝 0) := fun φ ψ => by rcases h𝓛 with rfl | rfl; exacts [(m φ ψ).1, (m φ ψ).2]
  have n0 : ‖e 0‖ = 1 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (e 0)
    rw [F.e_inner 0 0, inner_zero_left, Complex.exp_zero, RCLike.one_re] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this.symm
  have one : ∀ (f : T) x y, Tendsto (fun s => inner ℂ x (Γ s (Φ f (Γ (-s) y)))) 𝓛 (𝓝 (inner ℂ x y * inner ℂ (e 0) (Φ f (e 0)))) := fun f x y => by
    have L := matrix_lim (F := 𝓛) (T := fun s => (Γ s).comp ((Φ f).comp (Γ (-s)))) (C := 1) (c := inner ℂ (e 0) (Φ f (e 0))) (fun s x => by
      change ‖Γ s (Φ f (Γ (-s) x))‖ ≤ _
      rw [F.Γ_grp.norm, F.Φ_norm, F.Γ_grp.norm, one_mul]) de ?_ x y
    · rw [mul_comm]; exact L
    · rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
      have t : Tendsto (fun s => Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2 - conj (Complex.I) * conj (inner ℂ ψ (V s (w f))) + (inner ℂ φ ψ + Complex.I * inner ℂ φ (V s (w f))))) 𝓛
          (𝓝 (Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2 - conj (Complex.I) * conj (0 : ℂ) + (inner ℂ φ ψ + Complex.I * 0)))) :=
        (Complex.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub (((Complex.continuous_conj.tendsto _).comp (m1 ψ (w f))).const_mul _)).add (tendsto_const_nhds.add ((m1 φ (w f)).const_mul _)))
      have v : inner ℂ (e 0) (Φ f (e 0)) * inner ℂ (e φ) (e ψ) = Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2 - conj (Complex.I) * conj (0 : ℂ) + (inner ℂ φ ψ + Complex.I * 0)) := by
        rw [F.vac, inner_smul_right, F.e_inner, F.e_inner, inner_zero_left, Complex.exp_zero, mul_one, ← Complex.exp_add]; simp
      rw [v]
      refine t.congr fun s => ?_
      change _ = inner ℂ (e φ) (Γ s (Φ f (Γ (-s) (e ψ))))
      rw [F.Γ_e, F.Φ_e, map_smul, F.Γ_e, inner_smul_right, F.e_inner, ← Complex.exp_add, map_add, F.V_grp.cancel, map_smul, inner_add_right, inner_smul_right, inner_smul_left,
        ← F.V_grp.adj (-s) (w f) ψ, neg_neg, inner_conj_symm]
  have sp : ∀ B ∈ Submodule.span ℂ (Set.range Φ), Tendsto (fun s => inner ℂ x (Γ s (B (Γ (-s) y)))) 𝓛 (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0)))) := fun B hB => by
    induction hB using Submodule.span_induction with
    | mem B hB => obtain ⟨f, rfl⟩ := hB; exact one f x y
    | zero => simpa using tendsto_const_nhds
    | add B C _ _ h1 h2 => simpa only [show ∀ v, (B + C) v = B v + C v from fun _ => rfl, map_add, inner_add_right, mul_add] using h1.add h2
    | smul c B _ h => simpa only [show ∀ v, (c • B) v = c • B v from fun _ => rfl, map_smul, inner_smul_right, mul_left_comm _ c] using h.const_mul c
  refine tendsto_approx fun ε e0 => ?_
  have q0 : 0 < ‖x‖ * ‖y‖ + 1 := by positivity
  obtain ⟨B', hB', dB⟩ := Metric.mem_closure_iff.1 hB (ε / (‖x‖ * ‖y‖ + 1)) (by positivity)
  rw [dist_eq_norm] at dB
  have bd : ‖B - B'‖ * (‖x‖ * ‖y‖) ≤ ε := by
    have h1 : ‖B - B'‖ * (‖x‖ * ‖y‖ + 1) ≤ ε := ((le_div_iff₀ q0).1 dB.le)
    nlinarith [norm_nonneg (B - B')]
  refine ⟨_, _, sp B' hB', fun s => ?_, ?_⟩
  · rw [← inner_sub_right, ← map_sub, ← show ∀ v, (B - B') v = B v - B' v from fun _ => rfl]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [F.Γ_grp.norm]
    calc ‖x‖ * ‖(B - B') (Γ (-s) y)‖ ≤ ‖x‖ * (‖B - B'‖ * ‖Γ (-s) y‖) := mul_le_mul_of_nonneg_left ((B - B').le_opNorm _) (norm_nonneg x)
      _ = ‖B - B'‖ * (‖x‖ * ‖y‖) := by rw [F.Γ_grp.norm]; ring
      _ ≤ ε := bd
  · rw [← mul_sub, ← inner_sub_right, ← show ∀ v, (B - B') v = B v - B' v from fun _ => rfl, norm_mul]
    have h1 : ‖inner ℂ (e 0) ((B - B') (e 0))‖ ≤ ‖B - B'‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (B - B').le_opNorm (e 0)
      rw [n0, mul_one] at this
      rw [n0, one_mul]; exact this
    calc ‖inner ℂ x y‖ * ‖inner ℂ (e 0) ((B - B') (e 0))‖ ≤ (‖x‖ * ‖y‖) * ‖B - B'‖ := mul_le_mul (norm_inner_le_norm _ _) h1 (norm_nonneg _) (by positivity)
      _ ≤ ε := by rw [mul_comm]; exact bd

end

end RealTime.DsM.Th
