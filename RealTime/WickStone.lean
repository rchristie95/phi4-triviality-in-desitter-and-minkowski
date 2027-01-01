import Mathlib

/-!
# Generators of strongly continuous unitary groups

For a strongly continuous unitary group `V` on a Hilbert space, `gen V` is the operator `x ↦ -i d/dt V(t)x` at `t = 0`, on the domain where the derivative exists.
`gen_selfAdjoint`: it is self-adjoint (the easy half of Stone's theorem).  `core`: if `D` is dense and consists of vectors `x` for which `V(t)x` can be approximated
in the graph of the generator by vectors of `D`, then the generator is the closure of its restriction to `D`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Wick

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma one_ap (x : H) : (1 : H →L[ℂ] H) x = x := rfl

/-- A strongly continuous one-parameter group of isometries. -/
structure UGroup (V : ℝ → H →L[ℂ] H) : Prop where
  zero : V 0 = 1
  add : ∀ s t, V (s + t) = V s * V t
  iso : ∀ t x y, inner ℂ (V t x) (V t y) = inner ℂ x y
  cont : ∀ x, Continuous fun t => V t x

/-- The generator `A` of `V(t) = exp(i t A)`: `A x = -i d/dt V(t) x` at `t = 0`, for all `x` for which this derivative exists. -/
noncomputable def gen (V : ℝ → H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | DifferentiableAt ℝ (fun t => V t x) 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at *; exact hx.add hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact differentiableAt_const _
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, map_smul] at *; exact hx.const_smul c }
  toFun :=
    { toFun := fun x => -Complex.I • deriv (fun t => V t (x : H)) 0
      map_add' := fun x y => by
        have hx : DifferentiableAt ℝ (fun t => V t (x : H)) 0 := x.2
        have hy : DifferentiableAt ℝ (fun t => V t (y : H)) 0 := y.2
        simp only [Submodule.coe_add, map_add]
        rw [← smul_add, ← deriv_fun_add hx hy]
      map_smul' := fun c x => by
        have hx : DifferentiableAt ℝ (fun t => V t (x : H)) 0 := x.2
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]
        rw [deriv_fun_const_smul c hx, smul_comm] }

lemma mem_gen {V : ℝ → H →L[ℂ] H} {x : H} : x ∈ (gen V).domain ↔ DifferentiableAt ℝ (fun t => V t x) 0 := Iff.rfl

/-- `(x, y)` is in the graph of the generator if and only if `d/dt V(t)x = i y` at `t = 0`. -/
lemma gen_graph {V : ℝ → H →L[ℂ] H} {x y : H} : (x, y) ∈ (gen V).graph ↔ HasDerivAt (fun t => V t x) (Complex.I • y) 0 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, hz⟩
    have hx : DifferentiableAt ℝ (fun t => V t (z : H)) 0 := z.2
    have : y = -Complex.I • deriv (fun t => V t (z : H)) 0 := hz.symm
    rw [this, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact hx.hasDerivAt
  · intro h
    refine ⟨⟨x, h.differentiableAt⟩, rfl, ?_⟩
    change -Complex.I • deriv (fun t => V t x) 0 = y
    rw [h.deriv, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

variable {V : ℝ → H →L[ℂ] H} (G : UGroup V)
include G

lemma UGroup.neg (t : ℝ) (x : H) : V t (V (-t) x) = x := by
  have := G.add t (-t)
  rw [add_neg_cancel, G.zero] at this
  exact (congrArg (fun T : H →L[ℂ] H => T x) this).symm

lemma UGroup.adj (t : ℝ) (x y : H) : inner ℂ (V t x) y = inner ℂ x (V (-t) y) := by
  conv_lhs => rw [← G.neg t y]
  exact G.iso _ _ _

/-- The derivative at any time. -/
lemma UGroup.deriv_at {x x' : H} (h : HasDerivAt (fun t => V t x) x' 0) (s : ℝ) : HasDerivAt (fun t => V t x) (V s x') s := by
  have a : HasDerivAt (fun t => V s (V t x)) (V s x') 0 := (((V s).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h
  have b : HasDerivAt (fun t => V s (V (t - s) x)) (V s x') s := by
    have := HasDerivAt.comp_sub_const (x := s) (a := s) (f := fun t => V s (V t x)) (f' := V s x') (by simpa using a)
    simpa using this
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have := congrArg (fun T : H →L[ℂ] H => T x) (G.add s (t - s))
  simpa using this

/-- The generator is symmetric. -/
lemma UGroup.symm {x y x' y' : H} (hx : HasDerivAt (fun t => V t x) (Complex.I • x') 0) (hy : HasDerivAt (fun t => V t y) (Complex.I • y') 0) :
    inner ℂ x' y = inner ℂ x y' := by
  have a := hx.inner ℂ hy
  simp only [G.iso, G.zero, one_ap] at a
  have b := a.unique (hasDerivAt_const (0 : ℝ) (inner ℂ x y))
  rw [inner_smul_left, inner_smul_right, Complex.conj_I] at b
  have : Complex.I * (inner ℂ x y' - inner ℂ x' y) = 0 := by linear_combination b
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left Complex.I_ne_zero)).symm

variable [CompleteSpace H]

/-- If `⟨z, V(t)x⟩ = -i d/dt ⟨y, V(t)x⟩` for all `x` in a dense set, then `y` is in the domain of the generator, which maps it to `z`. -/
theorem UGroup.weak {D : Set H} (hD : Dense D) {y z : H} (h : ∀ x ∈ D, ∀ t, HasDerivAt (fun s => inner ℂ y (V s x)) (Complex.I * inner ℂ z (V t x)) t) :
    HasDerivAt (fun t => V t y) (Complex.I • z) 0 := by
  have c : Continuous fun s => V s (Complex.I • z) := G.cont _
  have key : ∀ t, V t y = y + ∫ s in (0 : ℝ)..t, V s (Complex.I • z) := fun t => by
    refine hD.eq_of_inner_left ℂ fun x hx => ?_
    have d : ∀ r, HasDerivAt (fun r => inner ℂ (V r y) x - inner ℂ (∫ s in (0 : ℝ)..r, V s (Complex.I • z)) x) 0 r := fun r => by
      have d1 : HasDerivAt (fun r => inner ℂ (V r y) x) (-(Complex.I * inner ℂ z (V (-r) x))) r := by
        simp only [G.adj _ y]
        have := (h x hx (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this
      have d2 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, V s (Complex.I • z)) (V r (Complex.I • z)) r :=
        intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
      have d3 := d2.inner ℂ (hasDerivAt_const r x)
      have := d1.sub d3
      refine this.congr_deriv ?_
      rw [inner_zero_right, zero_add, G.adj, inner_smul_left, Complex.conj_I]; ring
    have k := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) t 0
    simp only [intervalIntegral.integral_same, G.zero, inner_zero_left, sub_zero, one_ap] at k
    rw [inner_add_left, ← k]; ring
  have d : HasDerivAt (fun t => y + ∫ s in (0 : ℝ)..t, V s (Complex.I • z)) (V 0 (Complex.I • z)) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add y
  rw [G.zero] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall key)

/-- **Stone's theorem**, the direction used here: the generator of a strongly continuous unitary group is self-adjoint (if its domain is dense). -/
theorem gen_selfAdjoint (hD : Dense ((gen V).domain : Set H)) : IsSelfAdjoint (gen V) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have sy : (gen V).IsFormalAdjoint (gen V) := fun x y => G.symm (gen_graph.1 (LinearPMap.mem_graph _ x)) (gen_graph.1 (LinearPMap.mem_graph _ y))
  refine le_antisymm ?_ (sy.le_adjoint hD)
  refine LinearPMap.le_of_le_graph ?_
  rintro ⟨y, z⟩ hyz
  rw [LinearPMap.mem_graph_iff] at hyz
  obtain ⟨w, rfl, rfl⟩ := hyz
  refine gen_graph.2 (G.weak hD fun x hx t => ?_)
  have hx' := (gen_graph.1 (LinearPMap.mem_graph (gen V) ⟨x, hx⟩))
  have d := G.deriv_at hx' t
  have tx : HasDerivAt (fun s => V s (V t x)) (Complex.I • V t (gen V ⟨x, hx⟩)) 0 := by
    have := HasDerivAt.comp_add_const (x := 0) (a := t) (f := fun t => V t x) (f' := V t (Complex.I • gen V ⟨x, hx⟩)) (by simpa using d)
    simp only [map_smul] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (congrArg (fun T : H →L[ℂ] H => T x) (G.add s t)).symm
  have m : V t x ∈ (gen V).domain := tx.differentiableAt
  have q : gen V ⟨V t x, m⟩ = V t (gen V ⟨x, hx⟩) := by
    have := (gen_graph.1 (LinearPMap.mem_graph (gen V) ⟨V t x, m⟩)).unique tx
    exact smul_right_injective H Complex.I_ne_zero this
  have a := LinearPMap.adjoint_isFormalAdjoint hD w ⟨V t x, m⟩
  rw [q] at a
  have a : inner ℂ ((gen V).adjoint w) (V t x) = inner ℂ (w : H) (V t (gen V ⟨x, hx⟩)) := a
  rw [a]
  have := (hasDerivAt_const t (w : H)).inner ℂ d
  refine this.congr_deriv ?_
  rw [map_smul, inner_smul_right, inner_zero_left, add_zero]

/-- **A core for the generator.**  Let `D` be dense, and for `x ∈ D` and all `t` let `(V(t)x, A V(t)x)` be in the closure of the graph of `A` on `D`.  Then the graph of the generator `A` is the closure
of its graph over `D`. -/
theorem UGroup.core {D : Submodule ℂ H} (hD : Dense (D : Set H)) {A : D → H} (hA : ∀ x : D, HasDerivAt (fun t => V t (x : H)) (Complex.I • A x) 0)
    (hc : ∀ (x : D) t, (V t (x : H), V t (A x)) ∈ closure (Set.range fun u : D => ((u : H), A u))) {x y : H} :
    HasDerivAt (fun t => V t x) (Complex.I • y) 0 ↔ (x, y) ∈ closure (Set.range fun u : D => ((u : H), A u)) := by
  have hk : ∀ x : D, (x : H) ∈ (gen V).domain := fun x => (hA x).differentiableAt
  have sa := gen_selfAdjoint G (hD.mono (fun x hx => hk ⟨x, hx⟩))
  have cl : IsClosed ((gen V).graph : Set (H × H)) := sa.isClosed
  have sub : (Set.range fun u : D => ((u : H), A u)) ⊆ (gen V).graph := by rintro _ ⟨u, rfl⟩; exact gen_graph.2 (hA u)
  refine ⟨fun h => ?_, fun h => gen_graph.1 (closure_minimal sub cl h)⟩
  let Gr : Submodule ℂ (WithLp 2 (H × H)) := (Submodule.span ℂ (Set.range fun u : D => ((u : H), A u))).map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap
  -- `A` is linear
  have Au : ∀ (x : D) z, HasDerivAt (fun t => V t (x : H)) (Complex.I • z) 0 → A x = z := fun x z hz => smul_right_injective H Complex.I_ne_zero ((hA x).unique hz)
  have A0 : A 0 = 0 := Au 0 0 (by simpa using hasDerivAt_const (0 : ℝ) (0 : H))
  have Aa : ∀ u v, A (u + v) = A u + A v := fun u v => Au _ _ (by simpa [smul_add] using (hA u).fun_add (hA v))
  have As : ∀ (c : ℂ) u, A (c • u) = c • A u := fun c u => Au _ _ (by rw [smul_comm]; simpa using (hA u).fun_const_smul c)
  have sp : (Submodule.span ℂ (Set.range fun u : D => ((u : H), A u)) : Set (H × H)) = Set.range fun u : D => ((u : H), A u) := by
    refine Set.Subset.antisymm (fun p hp => ?_) Submodule.subset_span
    induction hp using Submodule.span_induction with
    | mem p hp => exact hp
    | zero => exact ⟨0, by simp [A0]⟩
    | add p q _ _ a b => obtain ⟨u, rfl⟩ := a; obtain ⟨v, rfl⟩ := b; exact ⟨u + v, by simp [Aa]⟩
    | smul c p _ a => obtain ⟨u, rfl⟩ := a; exact ⟨c • u, by simp [As]⟩
  have mG : ∀ u : D, WithLp.toLp 2 ((u : H), A u) ∈ Gr := fun u => ⟨_, Submodule.subset_span ⟨u, rfl⟩, rfl⟩
  have main : WithLp.toLp 2 (x, y) ∈ Gr.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro p hp
    rw [Submodule.mem_orthogonal] at hp
    have o : ∀ u : D, inner ℂ (u : H) p.fst + inner ℂ (A u) p.snd = 0 := fun u => by
      have := hp _ (mG u)
      rwa [WithLp.prod_inner_apply] at this
    -- `p.snd` is in the domain, with image `-p.fst`
    have o' : ∀ a b, (a, b) ∈ closure (Set.range fun u : D => ((u : H), A u)) → inner ℂ a p.fst + inner ℂ b p.snd = 0 := fun a b h => by
      have cl : IsClosed {q : H × H | inner ℂ q.1 p.fst + inner ℂ q.2 p.snd = 0} := isClosed_eq (by fun_prop) continuous_const
      exact closure_minimal (by rintro _ ⟨u, rfl⟩; exact o u) cl h
    have d : HasDerivAt (fun t => V t p.snd) (Complex.I • -p.fst) 0 := by
      refine G.weak hD fun u hu t => ?_
      have d := G.deriv_at (hA ⟨u, hu⟩) t
      have := (hasDerivAt_const t p.snd).inner ℂ d
      refine this.congr_deriv ?_
      have k := o' _ _ (hc ⟨u, hu⟩ t)
      have k := congrArg (starRingEnd ℂ) k
      rw [map_add, inner_conj_symm, inner_conj_symm, map_zero] at k
      rw [map_smul, inner_smul_right, inner_zero_left, add_zero, inner_neg_left]
      have : inner ℂ p.snd (V t (A ⟨u, hu⟩)) = - inner ℂ p.fst (V t u) := by linear_combination k
      rw [this]
    have s := G.symm d h
    rw [WithLp.prod_inner_apply]
    change inner ℂ p.fst x + inner ℂ p.snd y = 0
    rw [← s, inner_neg_left, add_neg_cancel]
  have ho : Continuous (WithLp.ofLp : WithLp 2 (H × H) → H × H) := WithLp.prod_continuous_ofLp 2 H H
  have := map_mem_closure ho (show WithLp.toLp 2 (x, y) ∈ closure (Gr : Set (WithLp 2 (H × H))) from main) (t := Set.range fun u : D => ((u : H), A u)) (by
    rintro _ ⟨q, hq, rfl⟩
    rw [← sp]; exact hq)
  exact this

end RealTime.Wick
