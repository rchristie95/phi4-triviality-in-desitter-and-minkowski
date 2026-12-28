import FixedCoupling.RgSY5

/-!
**Lemma 2 (b)** of `t1_t7_localisation.md`: if `F` pairs to zero with all test polynomials, so does
`F G`, and `Loc_X (∑ F_i G_i) = 0`.

The proof uses the Leibniz rule for iterated directional derivatives (`sY_leibniz`) and the
characterisation `sY_null_iff` by coordinate monomials.

DIFFERENCE FROM THE TEXT. `sY_null_mul` needs no evenness. The coefficients in front of the terms of a
sum are absorbed in the `G_i`.
-/

open Finset

namespace Rg
open sY_Idx

section Leibniz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated directional derivative along a list of directions. -/
noncomputable def sY_dl : List E → (E → ℝ) → E → ℝ
  | [], F => F
  | v :: l, F => fun z => fderiv ℝ (sY_dl l F) z v

lemma sY_dl_contDiff (l : List E) {F : E → ℝ} {m : ℕ} (h : ContDiff ℝ (m + l.length : ℕ) F) :
    ContDiff ℝ m (sY_dl l F) := by
  induction l generalizing m with
  | nil => exact h.of_le (by simp)
  | cons v l ih =>
    have := ih (m := m + 1) (h.of_le (by simp only [List.length_cons]; norm_cast; omega))
    exact (this.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const

lemma sY_dl_ofFn {n : ℕ} {F : E → ℝ} (h : ContDiff ℝ n F) (z : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n F z v = sY_dl (List.ofFn v) F z := by
  induction n generalizing z with
  | zero => simp [sY_dl]
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) z :=
      (h.differentiable_iteratedFDeriv (by norm_cast; omega)) z
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    simp only [sY_dl]
    congr 2
    ext z
    exact ih (h.of_le (by norm_cast; omega)) z _

/-- All ways to split a list in two sublists. -/
def sY_sp {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | a :: l => (sY_sp l).flatMap fun p => [(a :: p.1, p.2), (p.1, a :: p.2)]

/-- An additive weight is distributed over the two parts. -/
lemma sY_sp_wt {ι : Type*} (w : ι → ℕ) (l : List ι) : ∀ p ∈ sY_sp l,
    ((p.1.map w).sum + p.1.length) + ((p.2.map w).sum + p.2.length) = (l.map w).sum + l.length := by
  induction l with
  | nil => simp [sY_sp]
  | cons a l ih =>
    intro p hp
    simp only [sY_sp, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    have := ih q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl | rfl := hp <;> simp <;> omega

/-- **Leibniz rule** for iterated directional derivatives. -/
theorem sY_leibniz {ι : Type*} (ρ : ι → E) (l : List ι) {F G : E → ℝ}
    (hF : ContDiff ℝ l.length F) (hG : ContDiff ℝ l.length G) (z : E) :
    sY_dl (l.map ρ) (F * G) z =
      ((sY_sp l).map fun p => sY_dl (p.1.map ρ) F z * sY_dl (p.2.map ρ) G z).sum := by
  induction l generalizing z with
  | nil => simp [sY_dl, sY_sp]
  | cons a l ih =>
    have ih' := fun z => ih (hF.of_le (by simp)) (hG.of_le (by simp)) z
    simp only [List.map_cons, sY_dl, sY_sp]
    rw [funext ih']
    have key : ∀ L : List (List ι × List ι), (∀ p ∈ L, p.1.length ≤ l.length ∧ p.2.length ≤ l.length) →
        HasFDerivAt (fun z => (L.map fun p => sY_dl (p.1.map ρ) F z * sY_dl (p.2.map ρ) G z).sum)
          (L.map fun p => sY_dl (p.1.map ρ) F z • fderiv ℝ (sY_dl (p.2.map ρ) G) z +
            sY_dl (p.2.map ρ) G z • fderiv ℝ (sY_dl (p.1.map ρ) F) z).sum z := by
      intro L hL
      induction L with
      | nil => simpa using hasFDerivAt_const (0 : ℝ) z
      | cons p L iL =>
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨h1, h2⟩ := hL p (by simp)
        have d1 := (sY_dl_contDiff (m := 1) (p.1.map ρ) (hF.of_le (by simp; norm_cast; omega))).differentiable (by norm_num) z
        have d2 := (sY_dl_contDiff (m := 1) (p.2.map ρ) (hG.of_le (by simp; norm_cast; omega))).differentiable (by norm_num) z
        exact (d1.hasFDerivAt.mul d2.hasFDerivAt).add (iL fun q hq => hL q (by simp [hq]))
    rw [(key (sY_sp l) fun p hp => by
      have := sY_sp_wt (fun _ => 0) l p hp; simp at this; omega).fderiv]
    generalize sY_sp l = L
    induction L with
    | nil => simp
    | cons p L iL =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        _root_.add_apply, ← iL, sY_dl]
      simp; ring

end Leibniz

variable {d : ℕ} {Y : Finset (sY_Site d)}

/-- A coordinate monomial, a function of one site. -/
noncomputable def sY_mo (a : Fin d → ℕ) (x : sY_Site d) : ℝ := ∏ μ, (x μ : ℝ) ^ a μ

/-- The pairing of `F` with all test polynomials vanishes. -/
def sY_Null (F : (Y → ℝ) → ℝ) : Prop := ∀ n, ∀ f ∈ sY_Pi d n, sY_pr n F f = 0

/-- `F` pairs to zero with `Π` iff its derivatives at zero along all coordinate monomials of small
total degree vanish. -/
theorem sY_null_iff {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) : sY_Null F ↔
    ∀ l : List (Fin d → ℕ), (l.map fun a => ∑ μ, a μ).sum + l.length < 5 →
      sY_dl (l.map fun a => sY_res Y (sY_mo a)) F 0 = 0 := by
  constructor
  · intro h l hl
    have hc : ContDiff ℝ l.length F := hF.of_le (by norm_cast; omega)
    have h1 := h l.length (fun y => ∏ i, sY_mo (l.get i) (y i)) ?_
    · rw [sY_pr_prod, sY_dl_ofFn hc] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
      rw [← h2]; congr 1
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl
    · let m : Fin l.length × Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => l.get q.1 q.2
      refine ⟨MvPolynomial.monomial m 1, .inr ?_, fun y => ?_⟩
      · have : m.degree = (l.map fun a => ∑ μ, a μ).sum := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
          conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
          rfl
        have := MvPolynomial.totalDegree_monomial_le m (1 : ℝ)
        have e : (m.sum fun _ => id) = m.degree := rfl
        omega
      · rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp),
          Fintype.prod_prod_type]
        rfl
  · rintro h n f ⟨p, hp, hf⟩
    obtain rfl | hp := hp
    · have : f = fun _ => 0 := by ext y; simp [hf]
      simp [this, sY_pr]
    have e : f = fun y => ∑ m ∈ p.support, p.coeff m * ∏ i, sY_mo (fun μ => m (i, μ)) (y i) := by
      ext y; rw [hf, MvPolynomial.eval_eq']
      simp only [sY_mo, Fintype.prod_prod_type]
    have hs : ∀ s : Finset (Fin n × Fin d →₀ ℕ), sY_pr n F (fun y => ∑ m ∈ s, p.coeff m *
        ∏ i, sY_mo (fun μ => m (i, μ)) (y i)) = ∑ m ∈ s, p.coeff m *
          sY_pr n F (fun y => ∏ i, sY_mo (fun μ => m (i, μ)) (y i)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [sY_pr]
      | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [sY_pr_add, sY_pr_smul, ih]
    rw [e, hs]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hd : m.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    rw [sY_pr_prod, sY_dl_ofFn (hF.of_le (by norm_cast; omega))]
    have := h (List.ofFn fun i μ => m (i, μ)) (by
      rw [List.map_ofFn, List.sum_ofFn, List.length_ofFn]
      rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type] at hd
      simp only [Function.comp_apply]; omega)
    rw [List.map_ofFn] at this
    simp only [Function.comp_def] at this
    rw [this]; ring

/-- **Lemma 2 (b)**: if `F` pairs to zero with all test polynomials, so does `F G`. -/
theorem sY_null_mul {F G : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (hG : ContDiff ℝ 4 G)
    (h : sY_Null F) : sY_Null (F * G) := by
  rw [sY_null_iff hF] at h
  rw [sY_null_iff (F := F * G) (hF.mul hG)]
  intro l hl
  rw [sY_leibniz _ l (hF.of_le (by norm_cast; omega)) (hG.of_le (by norm_cast; omega))]
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  have := sY_sp_wt (fun a : Fin d → ℕ => ∑ μ, a μ) l p hp
  rw [h p.1 (by omega), zero_mul]

lemma sY_null_sum {ι : Type*} (s : Finset ι) (F : ι → (Y → ℝ) → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ 4 (F i))
    (h : ∀ i ∈ s, sY_Null (F i)) : sY_Null (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n f _
    simp [sY_pr, show (0 : (Y → ℝ) → ℝ) = fun _ => 0 from rfl]
  | insert a s ha ih =>
    have h1 := hF a (by simp)
    have h2 : ContDiff ℝ 4 (∑ i ∈ s, F i) := by
      have := ContDiff.sum (s := s) (f := F) (n := 4) (𝕜 := ℝ) fun i hi => hF i (by simp [hi])
      convert this using 1; ext; simp
    rw [Finset.sum_insert ha, sY_null_iff (F := F a + ∑ i ∈ s, F i) (h1.add h2)]
    have i1 := (sY_null_iff h1).1 (h a (by simp))
    have i2 := (sY_null_iff h2).1 (ih (fun i hi => hF i (by simp [hi])) fun i hi => h i (by simp [hi]))
    intro l hl
    have e : ∀ {F : (Y → ℝ) → ℝ}, ContDiff ℝ 4 F → sY_dl (l.map fun a => sY_res Y (sY_mo a)) F 0 =
        iteratedFDeriv ℝ (l.map fun a => sY_res Y (sY_mo a)).length F 0
          (l.map fun a => sY_res Y (sY_mo a)).get := fun hF => by
      rw [sY_dl_ofFn (hF.of_le (by simp; norm_cast; omega)), List.ofFn_get]
    have j1 := i1 l hl
    have j2 := i2 l hl
    rw [e h1] at j1; rw [e h2] at j2
    rw [e (F := F a + ∑ i ∈ s, F i) (h1.add h2), iteratedFDeriv_add_apply (h1.of_le (by simp; norm_cast; omega)).contDiffAt
      (h2.of_le (by simp; norm_cast; omega)).contDiffAt]
    simp only [_root_.add_apply, j1, j2, add_zero]

/-- `Loc_X F = 0` if (and only if) `F` pairs to zero with the test polynomials. -/
theorem sY_loc_null {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (eF : ∀ φ, F (-φ) = F φ) :
    sY_loc X F = 0 ↔ sY_Null F := by
  have hz : sY_G Y X (0 : sY_Idx d → ℝ) = fun _ => 0 := by ext; simp [sY_G]
  rw [eq_comm, ← sY_loc_iff hX h0 hF eF, sY_IsLoc, hz]
  simp only [sY_Null]
  have : ∀ n f, sY_pr n (fun _ : Y → ℝ => (0 : ℝ)) f = 0 := fun n f => by
    simp [sY_pr, show (fun _ : Y → ℝ => (0 : ℝ)) = 0 from rfl]
  simp only [this]

/-- **Lemma 2 (b)** in the form used: `Loc_X (∑_i F_i G_i) = 0` if each `F_i` pairs to zero. -/
theorem sY_loc_mul {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {ι : Type*} (s : Finset ι) (F G : ι → (Y → ℝ) → ℝ)
    (hF : ∀ i, ContDiff ℝ 4 (F i)) (hG : ∀ i, ContDiff ℝ 4 (G i))
    (eF : ∀ i φ, F i (-φ) = F i φ) (eG : ∀ i φ, G i (-φ) = G i φ) (h : ∀ i, sY_Null (F i)) :
    sY_loc X (∑ i ∈ s, F i * G i) = 0 := by
  have hc : ContDiff ℝ 4 (∑ i ∈ s, F i * G i) := by
    have := ContDiff.sum (s := s) (f := fun i => F i * G i) (n := 4) (𝕜 := ℝ)
      fun i _ => (hF i).mul (hG i)
    convert this using 1; ext; simp
  refine (sY_loc_null hX h0 hc fun φ => ?_).2
    (sY_null_sum s _ (fun i _ => (hF i).mul (hG i)) fun i _ => sY_null_mul (hF i) (hG i) (h i))
  simp [Finset.sum_apply, eF, eG]

/-- `F - (Loc_X F)(X)` pairs to zero, so it is in the scope of the last theorem. -/
theorem sY_sub_loc_null {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (eF : ∀ φ, F (-φ) = F φ) :
    sY_Null (F - sY_G Y X (sY_loc X F)) := by
  intro n f hf
  have hG := sY_G_contDiff (Y := Y) X (sY_loc X F) (n := 4)
  have h := (sY_loc_iff hX h0 hF eF _).2 rfl n f hf
  by_cases hn : n < 5
  · have : sY_pr n (F - sY_G Y X (sY_loc X F)) f = sY_pr n F f - sY_pr n (sY_G Y X (sY_loc X F)) f := by
      have hn' : (n : WithTop ℕ∞) ≤ 4 := by norm_cast; omega
      simp only [sY_pr, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      rw [iteratedFDeriv_sub_apply (hF.of_le hn').contDiffAt (hG.of_le hn').contDiffAt]; simp
    rw [this, h, sub_self]
  · obtain ⟨p, hp, hf⟩ := hf
    obtain rfl | hp := hp
    · have : f = fun _ => 0 := by ext y; simp [hf]
      simp [this, sY_pr]
    · omega

end Rg
