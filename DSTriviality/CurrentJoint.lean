import DSTriviality.CurrentCount

/-!
# Several pairs of currents: Step 1 of the mixing proposition

A family of independent currents, indexed by `C`, is one current on `C` disjoint copies of the graph.  So the switching lemma of
`Currents.lean` applies to all pairs at once, with events `E` and `F` that depend on all currents jointly.

* `joint_key`: for given sources, switching with `E`, `F`, and the error from the complement of the event `𝒢`.
* `step_one_le`, `step_one_ge`: Step 1 in the proof of `prop:one` of `sphere_paper.tex`: with averaged far sources,
  `E[N 1_E 1_F] = ∑_u δ(u) (P^{x,u}[E] P^{u,h}[F] + err)`, `|err| ≤ P^{x,u} ⊗ P^{u,h}[𝒢ᶜ]`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Copies of the graph -/

section
variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] (K : Sym2 S → ℝ≥0)

/-- The ends of an edge in one of the copies. -/
def jinc (p : C × Sym2 S) (q : C × S) : ZMod 2 := if q.1 = p.1 then inc p.2 q.2 else 0

/-- The sources of a family, as one vector. -/
def jA (A : C → S → ZMod 2) (q : C × S) : ZMod 2 := A q.1 q.2

/-- The currents of a family. -/
def cu (n : C × Sym2 S → ℕ) (c : C) : Sym2 S → ℕ := fun e => n (c, e)

lemma src_j (n : C × Sym2 S → ℕ) (c : C) (x : S) : src jinc n (c, x) = src inc (cu n c) x := by
  rw [src_apply]
  simp only [src, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, jinc]
  rw [sum_eq_single c]
  · simp [cu]
  · intro c' _ h
    exact sum_eq_zero fun e _ => by rw [ite_eq_right (Ne.symm h), smul_zero]
  · simp

lemma src_j_iff (n : C × Sym2 S → ℕ) (A : C → S → ZMod 2) : src jinc n = jA A ↔ ∀ c, src inc (cu n c) = A c := by
  constructor
  · intro h c; ext x; rw [← src_j, h]; rfl
  · intro h; ext ⟨c, x⟩; rw [src_j, h]; rfl

lemma w_j (n : C × Sym2 S → ℕ) : w (fun p : C × Sym2 S => K p.2) n = ∏ c, w K (cu n c) := by
  unfold w
  rw [Fintype.prod_prod_type]
  exact map_prod ENNReal.ofNNRealHom _ _

open Classical in
/-- Sum over families of currents with sources `A c`, with the product weight. -/
noncomputable def M (A : C → S → ZMod 2) (Φ : (C → Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : C → Sym2 S → ℕ, (∏ c, w K (n c)) * ((if ∀ c, src inc (n c) = A c then 1 else 0) * Φ n)

open Classical in
/-- The same for families of pairs. -/
noncomputable def M2 (A B : C → S → ZMod 2) (Ψ : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : (C → Sym2 S → ℕ) × (C → Sym2 S → ℕ), (∏ c, w K (p.1 c)) * (∏ c, w K (p.2 c))
    * ((if (∀ c, src inc (p.1 c) = A c) ∧ ∀ c, src inc (p.2 c) = B c then 1 else 0) * Ψ p.1 p.2)

lemma M2_pr (A B : C → S → ZMod 2) (Ψ : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A B Ψ = pr jinc (fun p : C × Sym2 S => K p.2) (jA A) (jA B) fun n n' => Ψ (cu n) (cu n') := by
  classical
  unfold M2 pr
  rw [← ((Equiv.curry C (Sym2 S) ℕ).prodCongr (Equiv.curry C (Sym2 S) ℕ)).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [src_j_iff, w_j]
  rfl

lemma M2_mono {A B : C → S → ZMod 2} {Ψ Ψ' : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞}
    (h : ∀ n n', (∀ c, src inc (n c) = A c) → (∀ c, src inc (n' c) = B c) → Ψ n n' ≤ Ψ' n n') :
    M2 K A B Ψ ≤ M2 K A B Ψ' := by
  classical
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  by_cases k : (∀ c, src inc (p.1 c) = A c) ∧ ∀ c, src inc (p.2 c) = B c
  · exact mul_le_mul_right (h _ _ k.1 k.2) _
  · rw [ite_eq_right k, zero_mul, zero_mul]

lemma M2_add (A B : C → S → ZMod 2) (Ψ Ψ' : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A B (fun n n' => Ψ n n' + Ψ' n n') = M2 K A B Ψ + M2 K A B Ψ' := by
  unfold M2
  rw [← tsum_add]
  exact tsum_congr fun p => by ring

lemma M2_sum {α : Type*} (s : Finset α) (r : α → ℝ≥0∞) (A B : C → S → ZMod 2)
    (Ψ : α → (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A B (fun n n' => ∑ k ∈ s, r k * Ψ k n n') = ∑ k ∈ s, r k * M2 K A B (Ψ k) := by
  unfold M2
  simp only [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun p => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma M2_mul (A B : C → S → ZMod 2) (E F : (C → Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A B (fun n n' => E n * F n') = M K A E * M K B F := by
  classical
  unfold M2 M
  rw [tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n' => ?_
  by_cases h1 : ∀ c, src inc (n c) = A c <;> by_cases h2 : ∀ c, src inc (n' c) = B c <;> simp [h1, h2]
  ring

/-- `φ` depends only on the currents on the edges `P`, in all copies. -/
def JOn (P : Finset (Sym2 S)) (φ : (C → Sym2 S → ℕ) → ℝ≥0∞) : Prop :=
  ∀ n k : C → Sym2 S → ℕ, (∀ c, ∀ e ∈ P, n c e = k c e) → φ n = φ k

/-- The surgery is possible in each pair. -/
def JCut (P₁ P₂ : Finset (Sym2 S)) (B : C → S → ZMod 2) (m : C → Sym2 S → ℕ) : Prop := ∀ c, Cut inc P₁ P₂ (B c) (m c)

lemma jcut (P₁ P₂ : Finset (Sym2 S)) (B : C → S → ZMod 2) (m : C × Sym2 S → ℕ) :
    Cut jinc (univ ×ˢ P₁) (univ ×ˢ P₂) (jA B) m ↔ JCut P₁ P₂ B (cu m) := by
  constructor
  · rintro ⟨k, k1, k2, k3, k4⟩ c
    exact ⟨cu k c, fun e => k1 _, (src_j_iff k B).1 k2 c, fun e he => k3 _ (mem_product.2 ⟨mem_univ _, he⟩),
      fun e he => k4 _ (mem_product.2 ⟨mem_univ _, he⟩)⟩
  · intro h
    choose k k1 k2 k3 k4 using h
    exact ⟨fun p => k p.1 p.2, fun p => k1 _ _, (src_j_iff _ B).2 k2, fun p hp => k3 _ _ (mem_product.1 hp).2,
      fun p hp => k4 _ _ (mem_product.1 hp).2⟩

open Classical in
/-- **Switching all pairs at once.** -/
theorem jswitch (P₁ P₂ : Finset (Sym2 S)) (A B D : C → S → ZMod 2) {E F : (C → Sym2 S → ℕ) → ℝ≥0∞} (hE : JOn P₁ E)
    (hF : JOn P₂ F) (h : (C → Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A D (fun n n' => E n * F n * h (n + n') * if JCut P₁ P₂ B (n + n') then 1 else 0)
      = M2 K (A + B) (D + B) (fun n n' => E n * F n' * h (n + n') * if JCut P₁ P₂ B (n + n') then 1 else 0) := by
  have s := switch jinc (fun p : C × Sym2 S => K p.2) (univ ×ˢ P₁) (univ ×ˢ P₂) (jA A) (jA D) (jA B)
    (f := fun n => E (cu n)) (g := fun n => F (cu n))
    (fun n k hk => hE _ _ fun c e he => hk _ (mem_product.2 ⟨mem_univ _, he⟩))
    (fun n k hk => hF _ _ fun c e he => hk _ (mem_product.2 ⟨mem_univ _, he⟩)) fun m => h (cu m)
  simp only [jcut] at s
  rw [M2_pr, M2_pr]
  exact s

/-! ## Laws -/

/-- The law of independent currents with sources `A c`: expectation of `Φ`. -/
noncomputable def P1 (A : C → S → ZMod 2) (Φ : (C → Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ := M K A Φ / ∏ c, Z inc K ∅ (A c)

/-- The law of independent pairs with sources `A c`, `B c`: expectation of `Ψ`. -/
noncomputable def PJ (A B : C → S → ZMod 2) (Ψ : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  M2 K A B Ψ / ((∏ c, Z inc K ∅ (A c)) * ∏ c, Z inc K ∅ (B c))

lemma w_zero {A : C → S → ZMod 2} (h : ∏ c, Z inc K ∅ (A c) = 0) {n : C → Sym2 S → ℕ} (hn : ∀ c, src inc (n c) = A c) :
    ∏ c, w K (n c) = 0 := by
  obtain ⟨c, _, hc⟩ := prod_eq_zero_iff.1 h
  refine prod_eq_zero (mem_univ c) ?_
  have := tsum_eq_zero_iff.1 hc (n c)
  simpa [hn c] using this

lemma prod_cr (A : C → S → ZMod 2) : ∏ c, cr K (A c) = (∏ c, Z inc K ∅ (A c)) * (Z inc K ∅ 0 ^ Fintype.card C)⁻¹ := by
  simp only [cr, div_eq_mul_inv]
  rw [prod_mul_distrib, prod_const, card_univ, ENNReal.inv_pow]

lemma cancel {p m r : ℝ≥0∞} (hp : p ≠ ∞) (h : p = 0 → m = 0) : p * r * (m / p) = m * r := by
  by_cases h0 : p = 0
  · rw [h h0, h0]; simp
  · rw [div_eq_mul_inv]
    calc _ = m * r * (p * p⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 hp, mul_one]

lemma prod_Z_ne_top (A : C → S → ZMod 2) : ∏ c, Z inc K ∅ (A c) ≠ ∞ := ENNReal.prod_ne_top fun c _ => Z_ne_top inc K ∅ _

lemma cr_P1 (A : C → S → ZMod 2) (Φ : (C → Sym2 S → ℕ) → ℝ≥0∞) :
    (∏ c, cr K (A c)) * P1 K A Φ = M K A Φ * (Z inc K ∅ 0 ^ Fintype.card C)⁻¹ := by
  classical
  rw [prod_cr, P1]
  refine cancel (prod_Z_ne_top K A) fun h => tsum_eq_zero_iff.2 fun n => ?_
  by_cases k : ∀ c, src inc (n c) = A c
  · rw [w_zero K h k, zero_mul]
  · rw [ite_eq_right k, zero_mul, mul_zero]

lemma cr_PJ (A B : C → S → ZMod 2) (Ψ : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    (∏ c, cr K (A c)) * (∏ c, cr K (B c)) * PJ K A B Ψ
      = M2 K A B Ψ * ((Z inc K ∅ 0 ^ Fintype.card C)⁻¹ * (Z inc K ∅ 0 ^ Fintype.card C)⁻¹) := by
  classical
  rw [prod_cr, prod_cr, PJ, mul_mul_mul_comm]
  refine cancel (ENNReal.mul_ne_top (prod_Z_ne_top K A) (prod_Z_ne_top K B)) fun h => tsum_eq_zero_iff.2 fun p => ?_
  by_cases k : (∀ c, src inc (p.1 c) = A c) ∧ ∀ c, src inc (p.2 c) = B c
  · rcases mul_eq_zero.1 h with h | h
    · rw [w_zero K h k.1, zero_mul, zero_mul]
    · rw [w_zero K h k.2, mul_zero, zero_mul]
  · rw [ite_eq_right k, zero_mul, mul_zero]

lemma tsum_fin_prod {α : Type*} : ∀ (m : ℕ) (f : Fin m → α → ℝ≥0∞), ∑' n : Fin m → α, ∏ c, f c (n c) = ∏ c, ∑' a, f c a
  | 0, f => by simp [tsum_eq_single (default : Fin 0 → α) fun b hb => absurd (Subsingleton.elim _ _) hb]
  | m + 1, f => by
    rw [← (Fin.consEquiv fun _ => α).tsum_eq, tsum_prod', Fin.prod_univ_succ, ← tsum_fin_prod m, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by simp [Fin.prod_univ_succ, Fin.consEquiv]

lemma tsum_prod_family {α : Type*} (f : C → α → ℝ≥0∞) : ∑' n : C → α, ∏ c, f c (n c) = ∏ c, ∑' a, f c a := by
  let e := Fintype.equivFin C
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl α)).tsum_eq, ← Equiv.prod_comp e.symm, ← tsum_fin_prod]
  refine tsum_congr fun n => ?_
  rw [← Equiv.prod_comp e.symm]
  exact prod_congr rfl fun c _ => by simp [Equiv.arrowCongr]

/-- The total weight of a family is the product: so `P1` and `PJ` are the laws of independent currents. -/
theorem M_one (A : C → S → ZMod 2) : M K A (fun _ => 1) = ∏ c, Z inc K ∅ (A c) := by
  classical
  unfold M Z
  rw [← tsum_prod_family]
  refine tsum_congr fun n => ?_
  by_cases h : ∀ c, src inc (n c) = A c
  · rw [ite_eq_left h, mul_one, mul_one]
    exact prod_congr rfl fun c _ => by simp [h c]
  · rw [ite_eq_right h, zero_mul, mul_zero]
    push Not at h
    obtain ⟨c, hc⟩ := h
    exact (prod_eq_zero (mem_univ c) (by simp [hc])).symm

/-- Permuting the spins, differently in each copy. -/
lemma M_pe (e : C → Equiv.Perm S) (hK : ∀ c f, K (pe (e c) f) = K f) {A A' : C → S → ZMod 2}
    (hA : ∀ c x, A' c x = A c (e c x)) {Φ : (C → Sym2 S → ℕ) → ℝ≥0∞}
    (hΦ : ∀ n n' : C → Sym2 S → ℕ, (∀ c f, n' c (pe (e c) f) = n c f) → Φ n' = Φ n) : M K A Φ = M K A' Φ := by
  classical
  unfold M
  rw [← (Equiv.piCongrRight fun c => Equiv.arrowCongr (pe (e c)) (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun n => ?_
  set n' := (Equiv.piCongrRight fun c => Equiv.arrowCongr (pe (e c)) (Equiv.refl ℕ)) n
  have h : ∀ c f, n' c (pe (e c) f) = n c f := fun c f => by simp [n', Equiv.arrowCongr]
  have hw : ∀ c, w K (n' c) = w K (n c) := fun c => by
    unfold w
    congr 1
    rw [← Equiv.prod_comp (pe (e c))]
    exact prod_congr rfl fun f _ => by rw [h, hK]
  have hs : ∀ c x, src inc (n' c) (e c x) = src inc (n c) x := fun c x => by
    rw [src_apply, src_apply, ← Equiv.sum_comp (pe (e c))]
    exact sum_congr rfl fun f _ => by rw [h, inc_pe]
  have : (∀ c, src inc (n' c) = A c) ↔ ∀ c, src inc (n c) = A' c := by
    refine forall_congr' fun c => ⟨fun k => ?_, fun k => ?_⟩
    · ext x; rw [← hs, k, hA]
    · ext x
      obtain ⟨y, rfl⟩ := (e c).surjective x
      rw [hs, k, hA]
  simp only [this, hw, hΦ n n' h]

end

/-! ## Switching with the events `E` and `F` -/

section
variable {S ι κ : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (K : Sym2 S → ℝ≥0)

/-- Sources `{X_i, Y_i}` for `i ∈ ι`, and none for the indices in `κ`. -/
def srcs (κ : Type*) (X Y : ι → S) : ι ⊕ κ → S → ZMod 2 := Sum.elim (fun i => dl (X i) + dl (Y i)) fun _ => 0

lemma srcs_add (X U Y : ι → S) : srcs κ X Y + srcs κ U Y = srcs κ X U := by
  funext c
  rcases c with i | k
  · exact add_mid (X i) (U i) (Y i)
  · exact add_zero 0

lemma prod_cr_srcs (X Y : ι → S) : ∏ c, cr K (srcs κ X Y c) = ∏ i, cr K (dl (X i) + dl (Y i)) := by
  rw [Fintype.prod_sum_type]
  simp [srcs, cr_zero]

open Classical in
/-- `U_i` is connected to `X_i` in the `i`-th pair, for all `i ∈ ι`. -/
noncomputable def cons (U X : ι → S) (n n' : ι ⊕ κ → Sym2 S → ℕ) : ℝ≥0∞ :=
  ∏ i, if con (pos univ (n (Sum.inl i) + n' (Sum.inl i))) (U i) (X i) then 1 else 0

open Classical in
/-- The indicator that the surgery fails for some pair: the complement of `𝒢`. -/
noncomputable def bad (I O : Finset S) (U Y : ι → S) (n n' : ι ⊕ κ → Sym2 S → ℕ) : ℝ≥0∞ :=
  if JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n') then 0 else 1

/-- **Switching with `E` and `F`, for given sources.** -/
theorem joint_key (I O : Finset S) (X U Y : ι → S) {E F : (ι ⊕ κ → Sym2 S → ℕ) → ℝ≥0∞} (hE : JOn (within I) E)
    (hF : JOn (within Oᶜ) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    M2 K (srcs κ X Y) 0 (fun n n' => E n * F n * cons U X n n')
        ≤ M K (srcs κ X U) E * M K (srcs κ U Y) F + M2 K (srcs κ X U) (srcs κ U Y) (bad I O U Y) ∧
      M K (srcs κ X U) E * M K (srcs κ U Y) F
        ≤ M2 K (srcs κ X Y) 0 (fun n n' => E n * F n * cons U X n n')
          + M2 K (srcs κ X U) (srcs κ U Y) (bad I O U Y) := by
  classical
  have hE' : JOn (touch I) E := fun n k h => hE n k fun c e he => h c e (within_touch _ he)
  have hF' : JOn (touch Oᶜ) F := fun n k h => hF n k fun c e he => h c e (within_touch _ he)
  have s1 := jswitch K (touch I) (touch Oᶜ) (srcs κ X Y) (srcs κ U Y) 0 hE' hF' fun _ => 1
  have s2 := jswitch K ∅ ∅ (srcs κ X Y) (srcs κ U Y) 0 (E := fun _ => 1) (F := fun _ => 1) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) fun m => if JCut (touch I) (touch Oᶜ) (srcs κ U Y) m then 0 else 1
  simp only [srcs_add, zero_add, mul_one, one_mul] at s1 s2
  -- the connections hold on `𝒢`
  have c1 : ∀ n n' : ι ⊕ κ → Sym2 S → ℕ, (∀ c, src inc (n c) = srcs κ X Y c) →
      JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n') → cons U X n n' = 1 := fun n n' hn h => by
    refine prod_eq_one fun i _ => ite_eq_left ?_
    obtain ⟨k, k1, k2, -, -⟩ := h (Sum.inl i)
    exact (cut_con k1 k2).trans (con_symm (src_con (hn (Sum.inl i))))
  -- and a connection allows to switch without a surgery
  have c2 : ∀ n n' : ι ⊕ κ → Sym2 S → ℕ, (∀ c, src inc (n c) = srcs κ X Y c) →
      cons U X n n' ≤ if JCut ∅ ∅ (srcs κ U Y) (n + n') then 1 else 0 := fun n n' hn => by
    by_cases h : ∀ i : ι, con (pos univ (n (Sum.inl i) + n' (Sum.inl i))) (U i) (X i)
    · rw [ite_eq_left]
      · exact (prod_eq_one fun i _ => ite_eq_left (h i)).le
      · rintro (i | k)
        · exact con_cut (H := univ) (by simp) ((h i).trans (src_con (hn (Sum.inl i))))
        · exact ⟨0, fun e => Nat.zero_le _, by simp [src, srcs], by simp, by simp⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).le.trans zero_le
  have c3 : ∀ n n' : ι ⊕ κ → Sym2 S → ℕ, cons U X n n' ≤ 1 := fun n n' =>
    prod_le_one fun i _ => by split_ifs <;> simp
  rw [← M2_mul]
  constructor
  · calc _ ≤ M2 K (srcs κ X Y) 0 (fun n n' => (E n * F n * if JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n') then 1 else 0)
          + (if JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n') then 0 else 1)
            * if JCut ∅ ∅ (srcs κ U Y) (n + n') then 1 else 0) := by
          refine M2_mono K fun n n' hn _ => ?_
          by_cases h : JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n')
          · simp only [ite_eq_left h, zero_mul, add_zero]
            exact mul_le_mul_right (c3 n n') _
          · simp only [ite_eq_right h, mul_zero, zero_add, one_mul]
            exact (mul_le_mul' (mul_le_one (E1 n) (F1 n)) (c2 n n' hn)).trans_eq (one_mul _)
      _ = _ := by rw [M2_add, s1, s2]
      _ ≤ _ := by
          refine add_le_add (M2_mono K fun n n' _ _ => ?_) (M2_mono K fun n n' _ _ => ?_)
          · exact (mul_le_mul_right (by split_ifs <;> simp) _).trans_eq (mul_one _)
          · exact (mul_le_mul_right (by split_ifs <;> simp) _).trans_eq (mul_one _)
  · calc _ ≤ M2 K (srcs κ X U) (srcs κ U Y) (fun n n' => (E n * F n' *
            if JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n') then 1 else 0) + bad I O U Y n n') := by
          refine M2_mono K fun n n' _ _ => ?_
          unfold bad
          by_cases h : JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n')
          · simp only [ite_eq_left h, mul_one, add_zero, le_refl]
          · simp only [ite_eq_right h, mul_zero, zero_add]
            exact mul_le_one (E1 n) (F1 n')
      _ = _ := by rw [M2_add, ← s1]
      _ ≤ _ := by
          refine add_le_add (M2_mono K fun n n' hn _ => ?_) le_rfl
          by_cases h : JCut (touch I) (touch Oᶜ) (srcs κ U Y) (n + n')
          · rw [ite_eq_left h, c1 n n' hn h]
          · rw [ite_eq_right h, mul_zero]; exact zero_le

end

/-! ## Averaged far sources -/

section
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
  (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (wt : ι → V → ℝ≥0)

/-- The spins `(x_i, a_i)`. -/
abbrev sp (x : ι → V) (a : ι → Fin b) : ι → V × Fin b := fun i => (x i, a i)

/-- `G(x, u)` weight of the pair of spins `X, U`. -/
noncomputable def g2 (X U : V × Fin b) : ℝ≥0∞ := (Q : ℝ≥0∞) ^ 2 * cr K (dl X + dl U)

/-- The function `h_i(x) = ∑_y G(x,y) w_i(y)`. The set `D` of the paper is the support of `w_i`. -/
noncomputable abbrev hi (i : ι) (x : V) : ℝ≥0∞ := hh K Q univ (wt i) x

/-- The joint law `P^{x,h}` of the currents `n_c` (averaged far sources for `i ∈ ι`, no sources for `c ∈ κ`), together with
independent sourceless currents `n'_c`. The function may depend on the source spins in the blocks of the `x_i`. -/
noncomputable def EJ (x : ι → V)
    (Ψ : (ι → Fin b) → (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b,
    (∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i)) * PJ K (srcs κ (sp x a) Y) 0 (Ψ a)

/-- The joint law `P^{x,u}`: sources in the blocks of `x_i` and `u_i`. -/
noncomputable def Pxu (κ : Type*) [Fintype κ] [DecidableEq κ] (x u : ι → V)
    (E : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : ι → Fin b, ∑ a : ι → Fin b, (∏ i, g2 K Q (x i, a i) (u i, j i) / GG K Q (x i) (u i)) * P1 K (srcs κ (sp x a) (sp u j)) E

/-- The joint law `P^{u,h}`. -/
noncomputable def Puh (κ : Type*) [Fintype κ] [DecidableEq κ] (u : ι → V)
    (F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : ι → Fin b, ∑ Y : ι → V × Fin b,
    (∏ i, g2 K Q (u i, j i) (Y i) * wt i (Y i).1 / hi K Q wt i (u i)) * P1 K (srcs κ (sp u j) Y) F

/-- The probability of `𝒢ᶜ` under `P^{x,u} ⊗ P^{u,h}`, where the two currents of a pair share the spin in the block of `u_i`. -/
noncomputable def Err (κ : Type*) [Fintype κ] [DecidableEq κ] (I O : Finset V) (x u : ι → V) : ℝ≥0∞ :=
  ∑ j : ι → Fin b, ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b,
    (∏ i, b * (g2 K Q (x i, a i) (u i, j i) / GG K Q (x i) (u i))
      * (g2 K Q (u i, j i) (Y i) * wt i (Y i).1 / hi K Q wt i (u i)))
    * PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (bad (bk b I) (bk b O) (sp u j) Y)

/-- The weights `δ(u) = ∏ c_i(u_i) a_i(u_i)`, `a_i(u) = G(x_i,u) h_i(u) / h_i(x_i)`. -/
noncomputable def del (c : ι → V → ℝ≥0∞) (x u : ι → V) : ℝ≥0∞ :=
  ∏ i, c i (u i) * (GG K Q (x i) (u i) * hi K Q wt i (u i) / hi K Q wt i (x i))

/-- `N = ∏_i ∑_u c_i(u) I_u`, with `I_u` for the `i`-th pair. -/
noncomputable def NN (c : ι → V → ℝ≥0∞) (x : ι → V) (a : ι → Fin b) (n n' : ι ⊕ κ → Sym2 (V × Fin b) → ℕ) : ℝ≥0∞ :=
  ∏ i, ∑ u, c i u * II Q (x i) u (a i) (n (Sum.inl i)) (n' (Sum.inl i))

/-- The common weight of all terms. -/
noncomputable def W (κ : Type*) [Fintype κ] (c : ι → V → ℝ≥0∞) (x u : ι → V) (Y : ι → V × Fin b) : ℝ≥0∞ :=
  (∏ i, c i (u i) * (b * Q ^ 2) * (Q ^ 2 * wt i (Y i).1 / hi K Q wt i (x i)))
    * ((Z inc K ∅ 0 ^ Fintype.card (ι ⊕ κ))⁻¹ * (Z inc K ∅ 0 ^ Fintype.card (ι ⊕ κ))⁻¹)

lemma cr_ne_top (A : V × Fin b → ZMod 2) : cr K A ≠ ∞ := ENNReal.div_ne_top (Z_ne_top inc K ∅ A) (Z_pos inc K ∅)

lemma GG_ne_top (x y : V) : GG K Q x y ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (cr_ne_top K _)

lemma hi_ne_top (i : ι) (x : V) : hi K Q wt i x ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top (GG_ne_top K Q x y) ENNReal.coe_ne_top

lemma g2_le (x u : V) (a j : Fin b) : g2 K Q (x, a) (u, j) ≤ GG K Q x u :=
  (single_le_sum (f := fun j => g2 K Q (x, a) (u, j)) (fun _ _ => zero_le) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ j, g2 K Q (x, a) (u, j)) (fun _ _ => zero_le) (mem_univ a))

lemma can1 (x u : V) (a j : Fin b) : GG K Q x u * (g2 K Q (x, a) (u, j) / GG K Q x u) = g2 K Q (x, a) (u, j) := by
  have := cancel (p := GG K Q x u) (m := g2 K Q (x, a) (u, j)) (r := 1) (GG_ne_top K Q x u)
    fun h => nonpos_iff_eq_zero.1 (h ▸ g2_le K Q x u a j)
  simpa using this

lemma can2 (i : ι) (u : V) (j : Fin b) (Y : V × Fin b) :
    hi K Q wt i u * (g2 K Q (u, j) Y * wt i Y.1 / hi K Q wt i u) = g2 K Q (u, j) Y * wt i Y.1 := by
  have := cancel (p := hi K Q wt i u) (m := g2 K Q (u, j) Y * wt i Y.1) (r := 1) (hi_ne_top K Q wt i u) fun h => by
    refine nonpos_iff_eq_zero.1 (h ▸ ?_)
    exact (mul_le_mul_left (g2_le K Q u Y.1 j Y.2) _).trans
      (single_le_sum (f := fun y => GG K Q u y * wt i y) (fun _ _ => zero_le) (mem_univ Y.1))
  simpa using this

/-- Each term of `del * Err`. -/
lemma err_term (c : ι → V → ℝ≥0∞) (I O : Finset V) (x u : ι → V) : del K Q wt c x u * Err K Q wt κ I O x u
    = ∑ j : ι → Fin b, ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b, W K Q wt κ c x u Y
      * M2 K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (bad (bk b I) (bk b O) (sp u j) Y) := by
  unfold Err
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun Y _ => ?_
  have h := cr_PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (bad (bk b I) (bk b O) (sp u j) Y)
  rw [prod_cr_srcs, prod_cr_srcs] at h
  rw [W, mul_assoc, mul_comm (_ * _) (M2 _ _ _ _), ← h, del, ← mul_assoc, ← prod_mul_distrib, ← mul_assoc,
    ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  calc _ = c i (u i) * b * (GG K Q (x i) (u i) * (g2 K Q (x i, a i) (u i, j i) / GG K Q (x i) (u i)))
        * (hi K Q wt i (u i) * (g2 K Q (u i, j i) (Y i) * wt i (Y i).1 / hi K Q wt i (u i))) * (hi K Q wt i (x i))⁻¹ := by
        simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [can1, can2]; unfold g2; simp only [div_eq_mul_inv]; ring

/-- The left side, expanded. -/
lemma lhs_term (c : ι → V → ℝ≥0∞) (x : ι → V) (E F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    EJ K Q wt x (fun a n n' => NN Q c x a n n' * (E n * F n))
      = ∑ u : ι → V, ∑ j : ι → Fin b, ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b, W K Q wt κ c x u Y
        * M2 K (srcs κ (sp x a) Y) 0 (fun n n' => E n * F n * cons (sp u j) (sp x a) n n') := by
  classical
  have e : ∀ (a : ι → Fin b) (n n' : ι ⊕ κ → Sym2 (V × Fin b) → ℕ), NN Q c x a n n' * (E n * F n)
      = ∑ k : (ι → V) × (ι → Fin b), (∏ i, c i (k.1 i) * (b * Q ^ 2)) * (E n * F n * cons (sp k.1 k.2) (sp x a) n n') :=
    fun a n n' => by
      unfold NN II cons
      rw [prod_univ_sum, Fintype.piFinset_univ, Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [prod_mul_distrib, prod_univ_sum, Fintype.piFinset_univ, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [prod_mul_distrib]
      ring
  have t : ∀ (a : ι → Fin b) (Y : ι → V × Fin b),
      (∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i))
        * PJ K (srcs κ (sp x a) Y) 0 (fun n n' => NN Q c x a n n' * (E n * F n))
      = ∑ k : (ι → V) × (ι → Fin b), W K Q wt κ c x k.1 Y
        * M2 K (srcs κ (sp x a) Y) 0 (fun n n' => E n * F n * cons (sp k.1 k.2) (sp x a) n n') := fun a Y => by
    have h := cr_PJ K (srcs κ (sp x a) Y) 0 (fun n n' => NN Q c x a n n' * (E n * F n))
    have h0 : ∏ c : ι ⊕ κ, cr K ((0 : ι ⊕ κ → V × Fin b → ZMod 2) c) = 1 := prod_eq_one fun _ _ => cr_zero K
    rw [prod_cr_srcs, h0, mul_one] at h
    have p : ∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i)
        = (∏ i, (Q ^ 2 * wt i (Y i).1 / hi K Q wt i (x i))) * ∏ i, cr K (dl (sp x a i) + dl (Y i)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      unfold g2; simp only [div_eq_mul_inv]; ring
    rw [p, mul_assoc, h]
    simp only [e a]
    rw [M2_sum K univ fun k : (ι → V) × (ι → Fin b) => ∏ i, c i (k.1 i) * (b * Q ^ 2), sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [W, prod_mul_distrib (f := fun i => c i (k.1 i) * (b * Q ^ 2 : ℝ≥0∞))]
    ring
  unfold EJ
  simp only [t]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm, Fintype.sum_prod_type]

variable {K Q wt}

/-- Swap the spins `j` and `j'` in the block of `u`. -/
def sw (u : V) (j j' : Fin b) : Equiv.Perm (V × Fin b) := bp (Function.update (fun _ => Equiv.refl _) u (Equiv.swap j j'))

lemma sw_other {u y : V} (h : y ≠ u) (j j' i : Fin b) : sw u j j' (y, i) = (y, i) := by
  simp [sw, bp, Function.update_of_ne h]

lemma sw_self (u : V) (j j' : Fin b) : sw u j j' (u, j) = (u, j') := by
  simp [sw, bp]

lemma sw_K (hK : Exch K) (u : V) (j j' : Fin b) (f : Sym2 (V × Fin b)) : K (pe (sw u j j') f) = K f := by
  induction f using Sym2.ind with
  | _ p q => exact hK _ p.1 p.2 q.1 q.2

lemma dl_pull (e : Equiv.Perm (V × Fin b)) (p q : V × Fin b) : dl (e p) (e q) = dl p q := by
  simp [dl, Pi.single_apply]

/-- A function of the currents within `T` does not see a permutation of blocks outside `T`. -/
lemma jon_sw {T : Finset V} {E : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞} (hE : JOn (within (bk b T)) E)
    {e : ι ⊕ κ → Equiv.Perm (V × Fin b)} (he : ∀ c, ∀ p ∈ bk b T, e c p = p)
    (n n' : ι ⊕ κ → Sym2 (V × Fin b) → ℕ) (h : ∀ c f, n' c (pe (e c) f) = n c f) : E n' = E n := by
  refine hE _ _ fun c f hf => ?_
  rw [← h c f]
  congr 1
  have hf' := (mem_filter.1 hf).2
  induction f using Sym2.ind with
  | _ p q =>
    change _ = s(e c p, e c q)
    rw [he c p (hf' p (Sym2.mem_mk_left _ _)), he c q (hf' q (Sym2.mem_mk_right _ _))]

/-- The permutations used below: swap in the block of `u_i` in copy `i`. -/
def sws (κ : Type*) (u : ι → V) (j j' : ι → Fin b) : ι ⊕ κ → Equiv.Perm (V × Fin b) :=
  Sum.elim (fun i => sw (u i) (j i) (j' i)) fun _ => Equiv.refl _

lemma sws_K (hK : Exch K) (u : ι → V) (j j' : ι → Fin b) (c : ι ⊕ κ) (f : Sym2 (V × Fin b)) :
    K (pe (sws κ u j j' c) f) = K f := by
  rcases c with i | k
  · exact sw_K hK _ _ _ f
  · change K (Sym2.map _ f) = K f
    simp [sws]

lemma sws_fix {T : Finset V} {u : ι → V} (hu : ∀ i, u i ∉ T) (j j' : ι → Fin b) (c : ι ⊕ κ) :
    ∀ p ∈ bk b T, sws κ u j j' c p = p := by
  rintro ⟨y, i⟩ hp
  rcases c with k | k
  · exact sw_other (fun h : y = u k => hu k (h ▸ (mem_product.1 hp).1)) _ _ _
  · rfl

/-- The law of `E` does not depend on the choice of the spin in the block of `u_i`. -/
lemma indep_E (hK : Exch K) {I : Finset V} {E : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞} (hE : JOn (within (bk b I)) E)
    {x u : ι → V} (hx : ∀ i, x i ∈ I) (hu : ∀ i, u i ∉ I) (a j j' : ι → Fin b) :
    M K (srcs κ (sp x a) (sp u j')) E = M K (srcs κ (sp x a) (sp u j)) E := by
  refine M_pe K (sws κ u j j') (sws_K hK u j j') (fun c p => ?_) (jon_sw hE (sws_fix hu j j'))
  rcases c with i | k
  · have h1 : sw (u i) (j i) (j' i) (x i, a i) = (x i, a i) := sw_other (fun h : x i = u i => hu i (h ▸ hx i)) _ _ _
    have h2 := sw_self (u i) (j i) (j' i)
    change dl (x i, a i) p + dl (u i, j i) p
      = dl (x i, a i) (sw (u i) (j i) (j' i) p) + dl (u i, j' i) (sw (u i) (j i) (j' i) p)
    rw [← dl_pull (sw (u i) (j i) (j' i)) (x i, a i), ← dl_pull (sw (u i) (j i) (j' i)) (u i, j i), h1, h2]
  · rfl

/-- The same for `F` and the far current. -/
lemma indep_F (hK : Exch K) {O : Finset V} {F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞} (hF : JOn (within (bk b Oᶜ)) F)
    {u : ι → V} {Y : ι → V × Fin b} (hY : ∀ i, (Y i).1 ∉ O) (hu : ∀ i, u i ∈ O) (j j' : ι → Fin b) :
    M K (srcs κ (sp u j') Y) F = M K (srcs κ (sp u j) Y) F := by
  refine M_pe K (sws κ u j j') (sws_K hK u j j') (fun c p => ?_)
    (jon_sw hF (sws_fix (fun i => by simpa using hu i) j j'))
  rcases c with i | k
  · have h1 : sw (u i) (j i) (j' i) (Y i) = Y i := sw_other (fun h : (Y i).1 = u i => hY i (h ▸ hu i)) _ _ _
    have h2 := sw_self (u i) (j i) (j' i)
    change dl (u i, j i) p + dl (Y i) p = dl (u i, j' i) (sw (u i) (j i) (j' i) p) + dl (Y i) (sw (u i) (j i) (j' i) p)
    rw [← dl_pull (sw (u i) (j i) (j' i)) (Y i), ← dl_pull (sw (u i) (j i) (j' i)) (u i, j i), h1, h2]
  · rfl

/-- The main term, expanded. -/
lemma main_term (hK : Exch K) {I O : Finset V} {E F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞}
    (hE : JOn (within (bk b I)) E) (hF : JOn (within (bk b Oᶜ)) F) {c : ι → V → ℝ≥0∞} {x : ι → V} (hx : ∀ i, x i ∈ I)
    (hc : ∀ i u, c i u ≠ 0 → u ∈ O ∧ u ∉ I) (hw : ∀ i y, wt i y ≠ 0 → y ∉ O) (u : ι → V) :
    del K Q wt c x u * (Pxu K Q κ x u E * Puh K Q wt κ u F)
      = ∑ j : ι → Fin b, ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b, W K Q wt κ c x u Y
        * (M K (srcs κ (sp x a) (sp u j)) E * M K (srcs κ (sp u j) Y) F) := by
  by_cases h0 : ∃ i, c i (u i) = 0
  · obtain ⟨i, hi0⟩ := h0
    have d0 : del K Q wt c x u = 0 := prod_eq_zero (mem_univ i) (by rw [hi0, zero_mul])
    rw [d0, zero_mul]
    refine (sum_eq_zero fun j _ => sum_eq_zero fun a _ => sum_eq_zero fun Y _ => ?_).symm
    rw [W, prod_eq_zero (mem_univ i) (by rw [hi0]; simp), zero_mul, zero_mul]
  push Not at h0
  have hu : ∀ i, u i ∈ O ∧ u i ∉ I := fun i => hc i _ (h0 i)
  set z := (Z inc K ∅ 0 ^ Fintype.card (ι ⊕ κ))⁻¹
  let f : (ι → Fin b) → ℝ≥0∞ := fun j => ∑ a : ι → Fin b, M K (srcs κ (sp x a) (sp u j)) E
  let g : (ι → Fin b) → ℝ≥0∞ := fun j => ∑ Y : ι → V × Fin b, (∏ i, (wt i (Y i).1 : ℝ≥0∞)) * M K (srcs κ (sp u j) Y) F
  have fc : ∀ j j', f j' = f j := fun j j' => sum_congr rfl fun a _ => indep_E hK hE hx (fun i => (hu i).2) a j j'
  have gc : ∀ j j', g j' = g j := fun j j' => sum_congr rfl fun Y _ => by
    by_cases hY : ∃ i, wt i (Y i).1 = 0
    · obtain ⟨i, hi0⟩ := hY
      rw [prod_eq_zero (mem_univ i) (by rw [hi0]; rfl), zero_mul, zero_mul]
    · push Not at hY
      rw [indep_F hK hF (fun i => hw i _ (hY i)) (fun i => (hu i).1) j j']
  -- the two laws
  have pE : (∏ i, GG K Q (x i) (u i)) * Pxu K Q κ x u E = (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * z * ∑ j, f j := by
    unfold Pxu
    simp only [f, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    have h := cr_P1 K (srcs κ (sp x a) (sp u j)) E
    rw [prod_cr_srcs] at h
    rw [← mul_assoc, ← prod_mul_distrib, prod_congr rfl fun i _ => can1 K Q (x i) (u i) (a i) (j i)]
    unfold g2
    rw [prod_mul_distrib, mul_assoc, h]
    ring
  have pF : (∏ i, hi K Q wt i (u i)) * Puh K Q wt κ u F = (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * z * ∑ j, g j := by
    unfold Puh
    simp only [g, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun Y _ => ?_
    have h := cr_P1 K (srcs κ (sp u j) Y) F
    rw [prod_cr_srcs] at h
    rw [← mul_assoc, ← prod_mul_distrib, prod_congr rfl fun i _ => can2 K Q wt i (u i) (j i) (Y i)]
    unfold g2
    rw [prod_mul_distrib, prod_mul_distrib]
    calc _ = (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ i, (wt i (Y i).1 : ℝ≥0∞))
          * ((∏ i, cr K (dl (sp u j i) + dl (Y i))) * P1 K (srcs κ (sp u j) Y) F) := by ring
      _ = _ := by rw [h]; ring
  -- the sum over the shared spin
  have share : (∑ j, f j) * ∑ j, g j = (∏ _i : ι, (b : ℝ≥0∞)) * ∑ j, f j * g j := by
    rcases isEmpty_or_nonempty (ι → Fin b) with hem | ⟨⟨j0⟩⟩
    · simp
    · rw [sum_congr rfl fun j _ => fc j0 j, sum_congr rfl fun j _ => gc j0 j,
        sum_congr rfl fun j _ => congrArg₂ (· * ·) (fc j0 j) (gc j0 j)]
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, nsmul_eq_mul, Nat.cast_pow]
      ring
  have dd : del K Q wt c x u = (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹) * (∏ i, GG K Q (x i) (u i))
      * ∏ i, hi K Q wt i (u i) := by
    unfold del
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp only [div_eq_mul_inv]; ring
  have ww : ∀ Y : ι → V × Fin b, W K Q wt κ c x u Y = (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹)
      * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ _i : ι, (b : ℝ≥0∞)) * (z * z)
      * ∏ i, (wt i (Y i).1 : ℝ≥0∞) := fun Y => by
    have : ∏ i, c i (u i) * (b * Q ^ 2) * (Q ^ 2 * wt i (Y i).1 / hi K Q wt i (x i))
        = (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2)
          * (∏ _i : ι, (b : ℝ≥0∞)) * ∏ i, (wt i (Y i).1 : ℝ≥0∞) := by
      simp only [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by simp only [div_eq_mul_inv]; ring
    rw [W, this]
    ring
  calc _ = (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹) * ((∏ i, GG K Q (x i) (u i)) * Pxu K Q κ x u E)
        * ((∏ i, hi K Q wt i (u i)) * Puh K Q wt κ u F) := by rw [dd]; ring
    _ = (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2)
        * (z * z) * ((∑ j, f j) * ∑ j, g j) := by rw [pE, pF]; ring
    _ = ∑ j, (∏ i, c i (u i)) * (∏ i, (hi K Q wt i (x i))⁻¹) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2) * (∏ _i : ι, (Q : ℝ≥0∞) ^ 2)
        * (∏ _i : ι, (b : ℝ≥0∞)) * (z * z) * (f j * g j) := by rw [share, ← mul_sum]; ring
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        simp only [f, g]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun Y _ => by rw [ww]; ring

/-- **Step 1 of the mixing proposition**, one direction. `I` is the inner box `Λ_n`, `O` the outer box `Λ_N`. -/
theorem step_one_le (hK : Exch K) {I O : Finset V} {E F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞}
    (hE : JOn (within (bk b I)) E) (hF : JOn (within (bk b Oᶜ)) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1)
    {c : ι → V → ℝ≥0∞} {x : ι → V} (hx : ∀ i, x i ∈ I) (hc : ∀ i u, c i u ≠ 0 → u ∈ O ∧ u ∉ I)
    (hw : ∀ i y, wt i y ≠ 0 → y ∉ O) :
    EJ K Q wt x (fun a n n' => NN Q c x a n n' * (E n * F n))
      ≤ ∑ u : ι → V, del K Q wt c x u * (Pxu K Q κ x u E * Puh K Q wt κ u F + Err K Q wt κ I O x u) := by
  rw [lhs_term]
  refine sum_le_sum fun u _ => ?_
  rw [mul_add, main_term hK hE hF hx hc hw, err_term, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (joint_key K (bk b I) (bk b O) _ _ _ hE (by rw [compl_bk]; exact hF) E1 F1).1 _

/-- **Step 1 of the mixing proposition**, the other direction. -/
theorem step_one_ge (hK : Exch K) {I O : Finset V} {E F : (ι ⊕ κ → Sym2 (V × Fin b) → ℕ) → ℝ≥0∞}
    (hE : JOn (within (bk b I)) E) (hF : JOn (within (bk b Oᶜ)) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1)
    {c : ι → V → ℝ≥0∞} {x : ι → V} (hx : ∀ i, x i ∈ I) (hc : ∀ i u, c i u ≠ 0 → u ∈ O ∧ u ∉ I)
    (hw : ∀ i y, wt i y ≠ 0 → y ∉ O) :
    ∑ u : ι → V, del K Q wt c x u * (Pxu K Q κ x u E * Puh K Q wt κ u F)
      ≤ EJ K Q wt x (fun a n n' => NN Q c x a n n' * (E n * F n))
        + ∑ u : ι → V, del K Q wt c x u * Err K Q wt κ I O x u := by
  rw [lhs_term, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [main_term hK hE hF hx hc hw, err_term, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (joint_key K (bk b I) (bk b O) _ _ _ hE (by rw [compl_bk]; exact hF) E1 F1).2 _

lemma hh_eq (i : ι) (u : V) : ∑ j : Fin b, ∑ Y : V × Fin b, g2 K Q (u, j) Y * wt i Y.1 = hi K Q wt i u := by
  unfold g2 hi hh GG
  simp only [Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]

/-- The joint law with averaged sources is normalised. -/
theorem EJ_one {x : ι → V} (h0 : ∀ i, hi K Q wt i (x i) ≠ 0) : EJ K Q wt (κ := κ) x (fun _ _ _ => 1) = 1 := by
  have t : ∀ (a : ι → Fin b) (Y : ι → V × Fin b), (∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i))
      * PJ K (srcs κ (sp x a) Y) 0 (fun _ _ => 1) = ∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i) :=
    fun a Y => by
      have e : M2 K (srcs κ (sp x a) Y) 0 (fun _ _ => 1)
          = (∏ c, Z inc K ∅ (srcs κ (sp x a) Y c)) * ∏ c : ι ⊕ κ, Z inc K ∅ ((0 : ι ⊕ κ → V × Fin b → ZMod 2) c) := by
        rw [← M_one, ← M_one, ← M2_mul]; simp only [mul_one]
      by_cases hz : ∏ c, Z inc K ∅ (srcs κ (sp x a) Y c) = 0
      · have hc : ∏ i, cr K (dl (sp x a i) + dl (Y i)) = 0 := by rw [← prod_cr_srcs K (κ := κ), prod_cr, hz, zero_mul]
        obtain ⟨i, _, hi0⟩ := prod_eq_zero_iff.1 hc
        have : ∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i) = 0 :=
          prod_eq_zero (mem_univ i) (by unfold g2; rw [show cr K (dl (x i, a i) + dl (Y i)) = 0 from hi0]; simp)
        rw [this, zero_mul]
      · rw [PJ, e, ENNReal.div_self, mul_one]
        · exact mul_ne_zero hz (prod_ne_zero_iff.2 fun _ _ => Z_pos inc K ∅)
        · exact ENNReal.mul_ne_top (prod_Z_ne_top K _) (prod_Z_ne_top K _)
  unfold EJ
  simp only [t]
  have s1 : ∀ a : ι → Fin b, ∑ Y : ι → V × Fin b, ∏ i, g2 K Q (x i, a i) (Y i) * wt i (Y i).1 / hi K Q wt i (x i)
      = ∏ i, ∑ Y : V × Fin b, g2 K Q (x i, a i) Y * wt i Y.1 / hi K Q wt i (x i) := fun a => by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [s1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i (j : Fin b) =>
    ∑ Y : V × Fin b, g2 K Q (x i, j) Y * wt i Y.1 / hi K Q wt i (x i)]
  refine prod_eq_one fun i _ => ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [hh_eq, ENNReal.mul_inv_cancel (h0 i) (hi_ne_top K Q wt i _)]

/-- The weights `δ(u)` have sum 1 if each `∑_u c_i(u) a_i(u)` is 1. -/
theorem del_sum {c : ι → V → ℝ≥0∞} {x : ι → V}
    (h : ∀ i, ∑ u, c i u * (GG K Q (x i) u * hi K Q wt i u / hi K Q wt i (x i)) = 1) :
    ∑ u : ι → V, del K Q wt c x u = 1 := by
  unfold del
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i u =>
    c i u * (GG K Q (x i) u * hi K Q wt i u / hi K Q wt i (x i))]
  exact prod_eq_one fun i _ => h i

end

end DSTriviality.Current
