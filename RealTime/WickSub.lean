import RealTime.WickAnal
import RealTime.WickFields

/-!
# The field operators for a space of test functions

`field_ops`: a Fock space over `K`, a real linear map `w` from test functions to `K`, and cyclicity of the vacuum for the operators `W(i w(h))` give field operators with all properties in `FieldOps`.
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Real ComplexOrder

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)
  {T : Type*} (w : T → K)

/-- Polynomials in the fields applied to the vacuum. -/
noncomputable def dom : Submodule ℂ H := Submodule.span ℂ (Set.range fun l : List T => (prK F (l.map w) (vac e) : H))

lemma dom_le : dom F w ≤ fin e := Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact (prK F _ (vac e)).2)

/-- An element of the domain as a finite-particle vector. -/
noncomputable def inc (x : dom F w) : fin e := ⟨x, dom_le F w x.2⟩

lemma ph_dom (h : T) (x : dom F w) : (ph F (w h) (inc F w x) : H) ∈ dom F w := by
  obtain ⟨x, hx⟩ := x
  unfold inc
  have : ∀ y (_ : y ∈ dom F w) (hy' : y ∈ fin e), (ph F (w h) ⟨y, hy'⟩ : H) ∈ dom F w := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      intro _
      exact Submodule.subset_span ⟨h :: l, by simp [prK]⟩
    | zero => intro _; rw [show (⟨0, _⟩ : fin e) = 0 from rfl, map_zero]; exact zero_mem _
    | add a b ha hb iha ihb =>
      intro _
      have := add_mem (iha (dom_le F w ha)) (ihb (dom_le F w hb))
      rw [← Submodule.coe_add, ← map_add] at this; exact this
    | smul c a ha iha =>
      intro _
      have := Submodule.smul_mem _ c (iha (dom_le F w ha))
      rw [← Submodule.coe_smul, ← map_smul] at this; exact this
  exact this x hx _

/-- The field operator on `dom`. -/
noncomputable def fld (h : T) : dom F w →ₗ[ℂ] dom F w where
  toFun x := ⟨ph F (w h) (inc F w x), ph_dom F w h x⟩
  map_add' x y := Subtype.ext (by have := congrArg Subtype.val (map_add (ph F (w h)) (inc F w x) (inc F w y)); exact this)
  map_smul' c x := Subtype.ext (by have := congrArg Subtype.val (map_smul (ph F (w h)) c (inc F w x)); exact this)

/-- The vacuum. -/
noncomputable def vcD : dom F w := ⟨e 0, Submodule.subset_span ⟨[], rfl⟩⟩

lemma inc_fld (h : T) (x : dom F w) : inc F w (fld F w h x) = ph F (w h) (inc F w x) := rfl

lemma inc_prod (l : List T) (x : dom F w) : inc F w ((l.map (fld F w)).prod x) = prK F (l.map w) (inc F w x) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    have a : ((h :: l).map (fld F w)).prod x = fld F w h ((l.map (fld F w)).prod x) := by simp
    have b : prK F ((h :: l).map w) (inc F w x) = ph F (w h) (prK F (l.map w) (inc F w x)) := by simp [prK]
    rw [a, b, inc_fld, ih]

lemma dom_span : dom F w = Submodule.span ℂ (Set.range fun l : List T => ((l.map (fld F w)).prod (vcD F w) : H)) := by
  unfold dom
  congr 1
  refine congrArg _ (funext fun l => ?_)
  exact (congrArg Subtype.val (inc_prod F w l (vcD F w))).symm

lemma wm_eq (l : List T) : wightman (fld F w) (vcD F w) l = inner ℂ (vac e : H) (prK F (l.map w) (vac e) : H) := by
  unfold wightman
  exact congrArg (inner ℂ (e 0)) (congrArg Subtype.val (inc_prod F w l (vcD F w)))

lemma dom_fast (ψ : K) (x : dom F w) : Fast F ψ (inc F w x) := by
  obtain ⟨x, hx⟩ := x
  unfold inc
  have : ∀ y (_ : y ∈ dom F w) (hy' : y ∈ fin e), Fast F ψ ⟨y, hy'⟩ := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨l, rfl⟩ := hy; intro _; exact prK_fast F ψ _
    | zero => intro _ r _; rw [show (⟨0, _⟩ : fin e) = 0 from rfl]; simp
    | add a b ha hb iha ihb => intro _; exact (iha (dom_le F w ha)).add F (ihb (dom_le F w hb))
    | smul c a ha iha => intro _; exact (iha (dom_le F w ha)).smul F c
  exact this x hx _

lemma ES_dom (h : T) (N : ℕ) (t : ℝ) (x : dom F w) : ∃ y : dom F w, inc F w y = ES F (w h) N t (inc F w x) := by
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ N ih =>
    obtain ⟨y, hy⟩ := ih
    have p : ∃ z : dom F w, inc F w z = (ph F (w h) ^ N) (inc F w x) := ⟨((List.replicate N h).map (fld F w)).prod x, by rw [inc_prod]; simp [prK]⟩
    obtain ⟨z, hz⟩ := p
    exact ⟨y + ((Complex.I * t) ^ N / N.factorial : ℂ) • z, by rw [ES, ← hy, ← hz]; rfl⟩

/-- The domain is dense if the vacuum is cyclic for the Weyl operators. -/
lemma dom_dense (cyc : Dense (Submodule.span ℂ (Set.range fun h => Wey e (Complex.I • w h) (e 0)) : Set H)) : Dense (dom F w : Set H) := by
  refine (Submodule.dense_iff_topologicalClosure_eq_top).2 (top_le_iff.1 ?_)
  rw [← (Submodule.dense_iff_topologicalClosure_eq_top).1 cyc]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨h, rfl⟩
  have l := exp_lim F (dom_fast F w (w h) (vcD F w)) 1
  have q : WG e (w h) 1 (e 0) = Wey e (Complex.I • w h) (e 0) := by unfold WG; rw [Complex.ofReal_one, one_smul]
  change Tendsto _ _ (𝓝 (WG e (w h) 1 (e 0))) at l
  rw [q] at l
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto l (Eventually.of_forall fun N => Submodule.le_topologicalClosure _ ?_)
  obtain ⟨y, hy⟩ := ES_dom F w h N 1 (vcD F w)
  rw [← hy]; exact y.2

variable [AddCommGroup T] [Module ℝ T] in
/-- **The abstract theorem on field operators.** -/
theorem field_ops (wa : ∀ f g, w (f + g) = w f + w g) (ws : ∀ (c : ℝ) f, w (c • f) = (c : ℂ) • w f) {Φ : T → H →L[ℂ] H} (hΦ : ∀ h, Φ h = Wey e (Complex.I • w h))
    (cyc : Dense (Submodule.span ℂ (Set.range fun h => Φ h (e 0)) : Set H)) : FieldOps Φ (fun f g => inner ℂ (w f) (w g)) (e 0) (dom F w) (fld F w) (vcD F w) := by
  have gp : ∀ h (t : ℝ), Φ (t • h) = WG e (w h) t := fun h t => by rw [hΦ, ws, WG, smul_comm]
  have D : Dense (dom F w : Set H) := dom_dense F w (by simpa only [hΦ] using cyc)
  have G : ∀ h (x : dom F w), HasDerivAt (fun t : ℝ => Φ (t • h) (x : H)) (Complex.I • (fld F w h x : H)) 0 := fun h x => by
    simp only [gp]; exact ph_deriv F (w h) (inc F w x)
  have co : ∀ h x y, HasDerivAt (fun t : ℝ => Φ (t • h) x) (Complex.I • y) 0 ↔ (x, y) ∈ closure (Set.range fun u : dom F w => ((u : H), (fld F w h u : H))) := fun h x y => by
    simp only [gp]
    refine (WG_group F (w h)).core D (A := fun u => (fld F w h u : H)) (fun u => ph_deriv F (w h) (inc F w u)) (fun u t => ?_)
    have l1 := exp_lim F (dom_fast F w (w h) u) t
    have l2 := exp_lim F ((dom_fast F w (w h) u).ph F) t
    refine mem_closure_of_tendsto (l1.prodMk_nhds l2) (Eventually.of_forall fun N => ?_)
    obtain ⟨y, hy⟩ := ES_dom F w h N t u
    exact ⟨y, by rw [← ES_ph, ← hy]; rfl⟩
  have wk : ∀ (n : ℕ) (h : Fin n → T) (s : Finset (Fin n)), wightmanOn (fld F w) (vcD F w) h s = pairSum (fun i j => inner ℂ (w (h i)) (w (h j))) s := fun n h s => by
    rw [← wick F (fun i => w (h i)) s]
    unfold wightmanOn
    rw [wm_eq]
    unfold vev pr prK
    rw [List.map_map, List.map_map]; rfl
  have un : ∀ (n : ℕ) (h : Fin n → T), wightman (fld F w) (vcD F w) (List.ofFn h) = wightmanOn (fld F w) (vcD F w) h Finset.univ := fun n h => by
    unfold wightmanOn; congr 1
    have : (Finset.univ : Finset (Fin n)).sort = List.finRange n := by
      refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm) (Finset.pairwise_sort _ _) ((List.pairwise_lt_finRange n).imp le_of_lt) ?_
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange n)).2 fun a => ?_
      simp
    rw [this, List.ofFn_eq_map]
  have ga : ∀ l l' : List T, wightman (fld F w) (vcD F w) (l.reverse ++ l') = inner ℂ (prK F (l.map w) (vac e) : H) (prK F (l'.map w) (vac e) : H) := fun l l' => by
    rw [wm_eq, prK_symm, List.map_append, List.map_reverse]; simp [prK]
  exact {
    vac := rfl
    span := dom_span F w
    dense := D
    gen := G
    symm := fun h x y => ph_symm F (w h) (inc F w x) (inc F w y)
    selfAdjoint := fun h => by
      have U : UGroup fun t : ℝ => Φ (t • h) := by
        have := WG_group F (w h)
        rwa [show WG e (w h) = fun t : ℝ => Φ (t • h) from funext fun t => (gp h t).symm] at this
      refine ⟨gen fun t : ℝ => Φ (t • h), gen_selfAdjoint U (D.mono fun x hx => ?_), ?_, fun x y => gen_graph⟩
      · exact (G h ⟨x, hx⟩).differentiableAt
      · ext ⟨x, y⟩
        rw [← co h x y]; exact gen_graph
    add := fun h g => LinearMap.ext fun x => Subtype.ext (by
      change (ph F (w (h + g)) (inc F w x) : H) = _
      rw [wa, ph_add]; rfl)
    smul := fun c h => LinearMap.ext fun x => Subtype.ext (by
      change (ph F (w (c • h)) (inc F w x) : H) = _
      rw [ws, ph_smul]; rfl)
    comm := fun h g => LinearMap.ext fun x => Subtype.ext (by
      have := congrArg (fun L : Module.End ℂ (fin e) => (L (inc F w x) : H)) (ph_comm F (w h) (w g))
      exact this)
    wick := fun n h => by rw [un, wk]
    odd := fun l hl => by
      have := un l.length l.get
      rw [List.ofFn_get, wk, pairSum_odd (by simpa using hl)] at this
      exact this
    connected := fun n h C => by
      rw [show wightmanOn (fld F w) (vcD F w) h = pairSum (fun i j => inner ℂ (w (h i)) (w (h j))) from funext fun s => wk n h s]
      exact connected_pairSum C
    hermitian := fun l => by
      rw [wm_eq, wm_eq, inner_conj_symm, prK_symm, List.map_reverse]
    positive := fun m c l => by
      simp only [ga]
      have : ∑ i, ∑ j, conj (c i) * c j * inner ℂ (prK F ((l i).map w) (vac e) : H) (prK F ((l j).map w) (vac e) : H)
          = inner ℂ (∑ i, c i • (prK F ((l i).map w) (vac e) : H)) (∑ i, c i • (prK F ((l i).map w) (vac e) : H)) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_smul_right]; ring
      rw [this, inner_self_eq_norm_sq_to_K]
      have := Complex.zero_le_real.2 (sq_nonneg ‖∑ i, c i • (prK F ((l i).map w) (vac e) : H)‖)
      rw [Complex.ofReal_pow] at this
      exact this }

end RealTime.Wick
