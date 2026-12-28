import FixedCoupling.RgFlA2
/-!
# Package STEPOK, part 3: the clause `fl_QuadV`, at level 3

`V₊ = l(V̂) - b(V̂,V̂)` up to the constant part and `γ N`, with `l = E₊θ`, `b = P`, `V̂ = V - Q(V,K)`. With `R = V̂ - V̂₀ - DV̂` and `Δ = V̂ - V̂₀` the clause is
the bound of `l(R) - b(R,V̂₀) - b(V̂₀,R) - b(Δ,Δ)`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx
variable {E : st_Env}

/-- `E₊θ` as a linear map. -/
noncomputable def flA_l (h1g : Spec1g) (h2a : Spec2a) (hE : E.Ok) : E.Pot →ₗ[ℂ] E.Pot :=
  IsLinearMap.mk' (st_EV E.Γ) (by
    obtain ⟨p1, p2, -⟩ := h2a E hE
    have L := fun (a : ℂ) (A B : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B 0).2.2.2.2
    have z : st_EV E.Γ (0 : E.Pot) = 0 := by have := L (-1) 0 0; simpa using this
    exact ⟨fun A B => by have := L 1 A B; simpa using this, fun a A => by have := L a A 0; simpa [z] using this⟩)
/-- `P` as a bilinear map. -/
noncomputable def flA_b (h1g : Spec1g) (h2a : Spec2a) (hE : E.Ok) : E.Pot →ₗ[ℂ] E.Pot →ₗ[ℂ] E.Pot :=
  LinearMap.mk₂ ℂ (st_PPb E.w E.Γ)
    (fun A B C => by
      obtain ⟨p1, p2, -⟩ := h2a E hE
      have := (h1g E hE E.w E.Γ p2 p1 1 A B C).2.2.1; simpa using this)
    (fun a A C => by
      obtain ⟨p1, p2, -⟩ := h2a E hE
      have L := fun (a : ℂ) (A B : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B C).2.2.1
      have z : st_PPb E.w E.Γ 0 C = 0 := by have := L (-1) 0 0; simpa using this
      have := L a A 0; simpa [z] using this)
    (fun C A B => by
      obtain ⟨p1, p2, -⟩ := h2a E hE
      have := (h1g E hE E.w E.Γ p2 p1 1 A B C).2.2.2.1; simpa using this)
    (fun a C A => by
      obtain ⟨p1, p2, -⟩ := h2a E hE
      have L := fun (a : ℂ) (A B : E.Pot) => (h1g E hE E.w E.Γ p2 p1 a A B C).2.2.2.1
      have z : st_PPb E.w E.Γ C 0 = 0 := by have := L (-1) 0 0; simpa using this
      have := L a A 0; simpa [z] using this)

/-- `V₊` away from the constant part. -/
theorem flA_oV {L N j : ℕ} [NeZero L] (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (x) {S : sY_Idx 4} (hS : S ≠ one) :
    st_oV w Γ γ V K x S = (st_EV Γ (st_Vh w V (st_K0 K)) - st_PPb w Γ (st_Vh w V (st_K0 K)) (st_Vh w V (st_K0 K))) x S - st_gN γ x S := by
  simp [st_oV, st_Vp, st_U, st_PP, st_cst, hS]

theorem flA_K0_line {L N j : ℕ} [NeZero L] (K k : st_Act L N j) (t : ℂ) : st_K0 (K + t • k) = t • st_K0 k + st_K0 K := by
  unfold st_K0; split_ifs
  · simp
  · rw [add_comm]

/-- The identity: the quadratic remainder of `V₊`, without its constant part. -/
theorem flA_id (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {V₀ v : E.Pot} {K₀ k : E.Act} (hK₀ : st_Adm K₀) (γ : ℂ)
    (hlin : ∀ t : ℂ, st_Q E.w V₀ (t • st_K0 k + st_K0 K₀) = t • st_Q E.w V₀ (st_K0 k) + st_Q E.w V₀ (st_K0 K₀)) (A : E.Pot) (x) {S : sY_Idx 4} (hS : S ≠ one) :
    let l := flA_l h1g h2a hE
    let b := flA_b h1g h2a hE
    let A₀ := st_Vh E.w V₀ (st_K0 K₀)
    let R := A - A₀ - ((v - flA_dQ E V₀ v (st_K0 K₀)) + -st_Q E.w V₀ (st_K0 k))
    ((l A - b A A) x S - st_gN γ x S) - st_oV E.w E.Γ γ V₀ K₀ x S -
      (st_der (m := 1) (n := 0) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => v) (fun _ => 0) +
        st_der (m := 0) (n := 1) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => 0) (fun _ => k)) =
      (l R - (b R A₀ + b A₀ R + b (A - A₀) (A - A₀))) x S := by
  intro l b A₀ R
  have o : ∀ (V : E.Pot) (K : E.Act), st_oV E.w E.Γ γ V K x S =
      (l (st_Vh E.w V (st_K0 K)) - b (st_Vh E.w V (st_K0 K)) (st_Vh E.w V (st_K0 K))) x S - st_gN γ x S := fun V K => flA_oV _ _ _ _ _ x hS
  set d₁ : E.Pot := v - flA_dQ E V₀ v (st_K0 K₀) with hd₁
  set d₂ : E.Pot := -st_Q E.w V₀ (st_K0 k) with hd₂
  have h1 : st_der (m := 1) (n := 0) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => v) (fun _ => 0) = (l d₁ - (b A₀ d₁ + b d₁ A₀)) x S := by
    refine flA_der10 ?_
    have e : ∀ x S, HasDerivAt (fun t : ℂ => st_Vh E.w (V₀ + t • v) (st_K0 K₀) x S) (d₁ x S) 0 := fun x S => by
      have a := (flA_Qan h1g h2a h2e hE V₀ v (st_K0_adm hK₀) x S 0).hasDerivAt
      have c : HasDerivAt (fun t : ℂ => (V₀ + t • v) x S) (v x S) 0 := by
        have := ((hasDerivAt_id (0 : ℂ)).mul_const (v x S)).const_add (V₀ x S)
        simpa using this
      exact c.sub a
    have f := flA_hasDeriv l b e x S
    simp only [zero_smul, add_zero] at f
    simp only [o]
    exact f.sub_const _
  have h2 : st_der (m := 0) (n := 1) (fun V K => st_oV E.w E.Γ γ V K x S) V₀ K₀ (fun _ => 0) (fun _ => k) = (l d₂ - (b A₀ d₂ + b d₂ A₀)) x S := by
    refine flA_der01 ?_
    have e0 : ∀ t : ℂ, st_Vh E.w V₀ (st_K0 (K₀ + t • k)) = A₀ + t • d₂ := fun t => by
      rw [flA_K0_line, st_Vh, hlin]; simp only [A₀, d₂, st_Vh]; module
    have e : ∀ x S, HasDerivAt (fun t : ℂ => (A₀ + t • d₂) x S) (d₂ x S) 0 := fun x S => by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (d₂ x S)).const_add (A₀ x S)
      simpa using this
    have f := flA_hasDeriv l b e x S
    simp only [zero_smul, add_zero] at f
    simp only [o, e0]
    exact f.sub_const _
  rw [h1, h2, o V₀ K₀]
  have := congrFun (congrFun (flA_alg l b A A₀ d₁ d₂) x) S
  simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
  linear_combination this
end Rg
