import FixedCoupling.RgCov6

/-!
notes/t3_covariance.md, Section 2, Lemma 1 (a), for polynomials of `λ = k(-Δ + m²)` as convolution kernels on an
abelian group (`ℤ⁴`, tori). Range (`cov_ker_rng`), symmetry (`cov_ker_iso`), wrapping around a torus without overlap
(`cov_ker_map`, `cov_ker_torus`), and the link with matrices (`cov_aeval_ker`).
Difference: symmetry is stated for translations (the kernel depends on `y - x`) and group automorphisms that permute
the `± eᵢ`. That these are all the lattice isometries is not proved.
-/

open Polynomial Matrix

namespace Rg

section alg
variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]

/-- Kernels of finite support, with convolution. -/
abbrev cov_Alg (G : Type*) := AddMonoidAlgebra ℝ G

/-- The unit mass at `x`. -/
noncomputable def cov_s (x : G) : cov_Alg G := AddMonoidAlgebra.single x 1

lemma cov_s_mul (x y : G) : cov_s x * cov_s y = cov_s (x + y) := by
  simp [cov_s, AddMonoidAlgebra.single_mul_single]

lemma cov_s_zero : cov_s (0 : G) = 1 := rfl

/-- `λ = k(-Δ + m²)` as a convolution kernel on any abelian group, for instance `ℤ⁴`. -/
noncomputable def cov_al (e : ι → G) (k m2 : ℝ) : cov_Alg G :=
  k • (∑ i, ((2:ℝ) • 1 - cov_s (e i) - cov_s (-e i)) + m2 • 1)

/-- The kernel of `p(λ)`. -/
noncomputable def cov_ker (e : ι → G) (k m2 : ℝ) (p : ℝ[X]) (x : G) : ℝ :=
  (aeval (cov_al e k m2) p).coeff x

/-! ### Finite range -/

omit [Fintype ι] in
lemma cov_sup_mul {l : G → ℕ} (hl : ∀ x y, l (x + y) ≤ l x + l y) {r s : ℕ} {a b : cov_Alg G}
    (ha : ∀ x, a.coeff x ≠ 0 → l x ≤ r) (hb : ∀ x, b.coeff x ≠ 0 → l x ≤ s) (x : G)
    (hx : (a * b).coeff x ≠ 0) : l x ≤ r + s := by
  classical
  have h1 := AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.2 hx)
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 h1
  exact (hl y z).trans (add_le_add (ha y (Finsupp.mem_support_iff.1 hy)) (hb z (Finsupp.mem_support_iff.1 hz)))

lemma cov_al_rng {e : ι → G} {l : G → ℕ} (L : cov_Len e l) (k m2 : ℝ) (x : G)
    (hx : (cov_al e k m2).coeff x ≠ 0) : l x ≤ 1 := by
  classical
  by_contra hc
  have h0 : ∀ y : G, l y ≤ 1 → (cov_s y).coeff x = 0 := fun y hy => by
    rw [cov_s, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    rintro rfl; exact hc hy
  have h1 : (1 : cov_Alg G).coeff x = 0 := by
    rw [← cov_s_zero]; exact h0 0 (by rw [L.zero]; exact Nat.zero_le _)
  apply hx
  have h2 : ∀ i, (cov_s (e i)).coeff x = 0 := fun i => h0 _ (L.step i)
  have h3 : ∀ i, (cov_s (-e i)).coeff x = 0 := fun i => h0 _ (by rw [L.neg]; exact L.step i)
  rw [cov_al, AddMonoidAlgebra.coeff_smul, _root_.smul_apply, AddMonoidAlgebra.coeff_add,
    _root_.add_apply, AddMonoidAlgebra.coeff_sum, sum_apply, AddMonoidAlgebra.coeff_smul,
    _root_.smul_apply, h1]
  have h4 : ∀ i, ((2:ℝ) • (1 : cov_Alg G) - cov_s (e i) - cov_s (-e i)).coeff x = 0 := fun i => by
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub, _root_.sub_apply, _root_.sub_apply,
      AddMonoidAlgebra.coeff_smul, _root_.smul_apply, h1, h2, h3]; simp
  rw [Finset.sum_congr rfl fun i _ => h4 i]; simp

/-- The kernel of `p(λ)` vanishes at distance more than the degree of `p`. -/
theorem cov_ker_rng {e : ι → G} {l : G → ℕ} (L : cov_Len e l) (k m2 : ℝ) (p : ℝ[X]) (x : G)
    (hx : p.natDegree < l x) : cov_ker e k m2 p x = 0 := by
  classical
  have hpow : ∀ n x, ((cov_al e k m2) ^ n).coeff x ≠ 0 → l x ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, ← cov_s_zero, cov_s, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hx
      have : (0:G) = x := by by_contra h; exact hx (ite_eq_right fun h' => h h'.symm)
      rw [← this, L.zero]
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      exact cov_sup_mul L.add ih (cov_al_rng L k m2) x hx
  rw [cov_ker, aeval_eq_sum_range, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [AddMonoidAlgebra.coeff_smul, _root_.smul_apply]
  have : ((cov_al e k m2) ^ n).coeff x = 0 := by
    by_contra hc
    have := hpow n x hc
    have := Finset.mem_range.1 hn
    omega
  rw [this, smul_zero]

/-! ### Change of the group -/

variable {G' : Type*} [AddCommGroup G']

lemma cov_al_map (φ : G →+ G') (e : ι → G) (k m2 : ℝ) :
    AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ φ (cov_al e k m2) = cov_al (fun i => φ (e i)) k m2 := by
  have h : ∀ x, AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ φ (cov_s x) = cov_s (φ x) := fun x => by
    simp [cov_s, AddMonoidAlgebra.mapDomainAlgHom]
  simp only [cov_al, map_smul, map_add, map_sum, map_sub, map_one, h, map_neg]

/-- The kernel on `G'` is the kernel on `G`, wrapped around. If `φ` is injective on a set that
contains the support, nothing overlaps. -/
theorem cov_ker_map (φ : G →+ G') (e : ι → G) (k m2 : ℝ) (p : ℝ[X]) (S : Set G) (hφ : Set.InjOn φ S)
    (hS : ∀ x, cov_ker e k m2 p x ≠ 0 → x ∈ S) (x : G) (hx : x ∈ S) :
    cov_ker (fun i => φ (e i)) k m2 p (φ x) = cov_ker e k m2 p x := by
  rw [cov_ker, ← cov_al_map, Polynomial.aeval_algHom_apply]
  exact Finsupp.mapDomain_apply' S _ (fun y hy => hS y (Finsupp.mem_support_iff.1 hy)) hφ hx

/-- The kernel is invariant under every automorphism of the group that permutes the `± eᵢ`. -/
theorem cov_ker_iso (σ : G ≃+ G) (e : ι → G) (π : Equiv.Perm ι)
    (hσ : ∀ i, σ (e i) = e (π i) ∨ σ (e i) = -e (π i)) (k m2 : ℝ) (p : ℝ[X]) (x : G) :
    cov_ker e k m2 p (σ x) = cov_ker e k m2 p x := by
  have h1 := cov_ker_map (σ : G →+ G) e k m2 p Set.univ (fun a _ b _ h => σ.injective h)
    (fun _ _ => Set.mem_univ _) x (Set.mem_univ _)
  rw [← h1]
  have h2 : cov_al (fun i => (σ : G →+ G) (e i)) k m2 = cov_al e k m2 := by
    simp only [cov_al]
    congr 2
    rw [← Equiv.sum_comp π fun i => (2:ℝ) • (1 : cov_Alg G) - cov_s (e i) - cov_s (-e i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hσ i with h | h
    · simp only [AddMonoidHom.coe_ofClass, h]
    · simp only [AddMonoidHom.coe_ofClass, h, neg_neg]; abel
  simp only [cov_ker, h2]; rfl

/-! ### Kernels and matrices -/

variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]

lemma cov_sh_mul_sh (a b : V) : cov_sh a * cov_sh b = cov_sh (a + b) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a)]
  · simp [cov_sh, add_assoc]
  · intro z _ hz; simp [cov_sh, hz]
  · simp

/-- Kernels act as matrices `(x,y) ↦ f(y - x)`. -/
noncomputable def cov_reg : cov_Alg V →ₐ[ℝ] Matrix V V ℝ :=
  AddMonoidAlgebra.lift ℝ (Matrix V V ℝ) V
    { toFun := fun a => cov_sh a.toAdd
      map_one' := by ext x y; simp [cov_sh, Matrix.one_apply, eq_comm]
      map_mul' := fun a b => (cov_sh_mul_sh _ _).symm }

lemma cov_reg_s (a : V) : cov_reg (cov_s a) = cov_sh a := by simp [cov_reg, cov_s]

lemma cov_reg_apply (f : cov_Alg V) (x y : V) : cov_reg f x y = f.coeff (y - x) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a r =>
    have : AddMonoidAlgebra.single a r = r • cov_s a := by simp [cov_s]
    rw [this, map_smul, cov_reg_s, Matrix.smul_apply, AddMonoidAlgebra.coeff_smul, _root_.smul_apply,
      cov_s, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, cov_sh]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h]; abel
    · rw [← h]; abel

lemma cov_reg_al (e : ι → V) (k m2 : ℝ) : cov_reg (cov_al e k m2) = cov_lam e k m2 := by
  have h : ∀ a : V, cov_sh (-a) = (cov_sh a)ᵀ := fun a => by
    ext x y; simp only [cov_sh, Matrix.transpose_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h]; abel
    · rw [h]; abel
  simp only [cov_al, map_smul, map_add, map_sum, map_sub, map_one, cov_reg_s, h, cov_lam, cov_lap]

/-- The matrix of `p(λ)` has the entries `ker(y - x)`. -/
theorem cov_aeval_ker (e : ι → V) (k m2 : ℝ) (p : ℝ[X]) (x y : V) :
    (aeval (cov_lam e k m2) p) x y = cov_ker e k m2 p (y - x) := by
  rw [← cov_reg_al, Polynomial.aeval_algHom_apply, cov_reg_apply, cov_ker]

end alg

/-! ### `ℤ⁴` and the tori -/

/-- The unit vectors of `ℤ⁴`. -/
def cov_unitZ (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1

/-- The graph (`ℓ¹`) length on `ℤ⁴`. -/
def cov_lenZ (x : Fin 4 → ℤ) : ℕ := ∑ i, (x i).natAbs

lemma cov_lenZ_ok : cov_Len cov_unitZ cov_lenZ where
  zero := by simp [cov_lenZ]
  neg x := by simp [cov_lenZ]
  add x y := by
    rw [cov_lenZ, cov_lenZ, cov_lenZ, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
  step i := by
    rw [cov_lenZ, Finset.sum_eq_single i]
    · simp [cov_unitZ]
    · intro j _ hj; simp [cov_unitZ, hj]
    · simp

/-- The projection `ℤ⁴ → (ℤ/n)⁴`. -/
def cov_pr (n : ℕ) : (Fin 4 → ℤ) →+ (Fin 4 → ZMod n) where
  toFun x i := (x i : ZMod n)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- **Independence of the volume.** For a polynomial of degree below `n/2` the kernel of `p(λ)` on
the torus `(ℤ/n)⁴` is that on `ℤ⁴`, at every point with coordinates below `n/2`. -/
theorem cov_ker_torus (n : ℕ) (k m2 : ℝ) (p : ℝ[X]) (hp : 2 * p.natDegree < n) (x : Fin 4 → ℤ)
    (hx : ∀ i, 2 * (x i).natAbs < n) :
    cov_ker (cov_unit n) k m2 p (cov_pr n x) = cov_ker cov_unitZ k m2 p x := by
  have he : cov_unit n = fun i => cov_pr n (cov_unitZ i) := by
    ext i j
    by_cases h : j = i
    · subst h; simp [cov_unit, cov_pr, cov_unitZ]
    · simp [cov_unit, cov_pr, cov_unitZ, h]
  rw [he]
  refine cov_ker_map (cov_pr n) cov_unitZ k m2 p {x | ∀ i, 2 * (x i).natAbs < n} ?_ ?_ x hx
  · intro a ha b hb hab
    ext i
    have h1 : ((a i : ℤ) : ZMod n) = (b i : ZMod n) := congrFun hab i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨c, hc⟩ := h1
    have ha' := ha i
    have hb' := hb i
    have hc0 : c = 0 := by
      by_contra h0
      have h2 : n ≤ (b i - a i).natAbs := by
        rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 h0)
      omega
    subst hc0; omega
  · intro y hy i
    have h1 : cov_lenZ y ≤ p.natDegree := by
      by_contra hc
      exact hy (cov_ker_rng cov_lenZ_ok k m2 p y (not_le.1 hc))
    have h2 : (y i).natAbs ≤ cov_lenZ y :=
      Finset.single_le_sum (f := fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

end Rg
