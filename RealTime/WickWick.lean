import RealTime.WickPh
import RealTime.WickPair

/-!
# Wick's theorem

`pr F h l` is the product of the field operators `φ(h i)` for the indices `i` in the list `l`.  Vacuum expectation values of products satisfy the recursion of sums over pairings
(`wick_rec`), which gives Wick's theorem (`wick`), and the bound `|⟨Ω, φ(h i₁) ⋯ φ(h iₙ) Ω⟩| ≤ √(n!) ∏ ‖h i‖` (`wick_le`).
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)

lemma ph_vac (ψ : K) : (ph F ψ (vac e) : H) = Ev e [ψ] 0 := by
  have : ph F ψ (vac e) = ⟨Ev e [ψ] 0, Ev_fin _⟩ := ph_eq F <| by
    have g : HasDerivAt (fun t : ℝ => Complex.exp (-((t ^ 2 * ‖ψ‖ ^ 2 : ℝ) : ℂ) / 2)) 0 0 := by
      have a : HasDerivAt (fun t : ℝ => t ^ 2 * ‖ψ‖ ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖ψ‖ ^ 2)
      simpa using ((a.ofReal_comp).neg.div_const 2).cexp
    have b := HasDerivAt.scomp_of_eq (0 : ℝ) (Ev_deriv F [] 0 (Complex.I • ψ)) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)
    have c := g.smul b
    have q : Ev e [Complex.I • ψ] 0 = Complex.I • Ev e [ψ] 0 := Fock.total F fun ξ => by
      rw [inner_smul_right, Ev_ip F, Ev_ip F]; simp [mat, inner_smul_right]
    refine (c.congr_deriv (by simp [q])).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [WG, vac, Wey_e F, inner_zero_right, sub_zero, Ev]
    congr 2
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, ← Complex.ofReal_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [this]

/-- The annihilation operator `a(ψ) = (φ(ψ) + i φ(iψ))/2`. -/
noncomputable def an (ψ : K) : Module.End ℂ (fin e) := (1 / 2 : ℂ) • (ph F ψ + Complex.I • ph F (Complex.I • ψ))

lemma ph_vac_I (ψ : K) : ph F (Complex.I • ψ) (vac e) = Complex.I • ph F ψ (vac e) := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, ph_vac, ph_vac]
  refine Fock.total F fun ξ => ?_
  rw [inner_smul_right, Ev_ip F, Ev_ip F]; simp [mat, inner_smul_right]

lemma an_vac (ψ : K) : an F ψ (vac e) = 0 := by
  simp only [an, LinearMap.smul_apply, LinearMap.add_apply, ph_vac_I, smul_smul, Complex.I_mul_I]
  simp

lemma an_comm (ψ χ : K) : an F ψ * ph F χ = ph F χ * an F ψ + inner ℂ ψ χ • 1 := by
  have a := ph_comm F ψ χ
  have b := ph_comm F (Complex.I • ψ) χ
  have k : (inner ℂ (Complex.I • ψ) χ).im = -(inner ℂ ψ χ).re := by rw [inner_smul_left]; simp
  rw [k] at b
  rw [sub_eq_iff_eq_add] at a b
  have z : inner ℂ ψ χ = (1 / 2 : ℂ) * (2 * Complex.I * ((inner ℂ ψ χ).im : ℂ)) + (1 / 2 : ℂ) * (Complex.I * (2 * Complex.I * ((-(inner ℂ ψ χ).re : ℝ) : ℂ))) := by
    conv_lhs => rw [← Complex.re_add_im (inner ℂ ψ χ)]
    push_cast
    linear_combination (((inner ℂ ψ χ).re : ℂ)) * Complex.I_sq
  rw [z]
  simp only [an, smul_mul_assoc, add_mul, a, b, mul_smul_comm, mul_add, smul_add, add_smul, smul_smul, mul_assoc]
  abel

/-- `⟨Ω, φ(ψ) x⟩ = ⟨Ω, a(ψ) x⟩`. -/
lemma vac_an (ψ : K) (x : fin e) : inner ℂ (vac e : H) (ph F ψ x : H) = inner ℂ (vac e : H) (an F ψ x : H) := by
  simp only [an, LinearMap.smul_apply, LinearMap.add_apply, Submodule.coe_smul, Submodule.coe_add, inner_smul_right, inner_add_right, ← ph_symm, ph_vac_I, inner_smul_left, Complex.conj_I]
  linear_combination (1 / 2 : ℂ) * (inner ℂ (ph F ψ (vac e) : H) (x : H)) * Complex.I_sq

variable {ι : Type*} (h : ι → K)

/-- The product of the operators `φ(h i)` for `i` in the list. -/
noncomputable def pr (l : List ι) : Module.End ℂ (fin e) := (l.map fun i => ph F (h i)).prod

@[simp] lemma pr_cons (i : ι) (l : List ι) : pr F h (i :: l) = ph F (h i) * pr F h l := by simp [pr]

@[simp] lemma pr_nil : pr F h ([] : List ι) = 1 := by simp [pr]

variable [DecidableEq ι]

lemma an_pr (ψ : K) (l : List ι) (nd : l.Nodup) : an F ψ * pr F h l = pr F h l * an F ψ + ∑ j ∈ l.toFinset, inner ℂ ψ (h j) • pr F h (l.erase j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := (List.nodup_cons.1 nd).1
    rw [pr_cons, ← mul_assoc, an_comm, add_mul, mul_assoc, ih (List.nodup_cons.1 nd).2, List.toFinset_cons, Finset.sum_insert (by simpa using hi), List.erase_cons_head, mul_add, Finset.mul_sum, smul_mul_assoc, one_mul,
      mul_assoc, add_assoc, add_comm (∑ _ ∈ _, _)]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have ne : ¬ (i == j) = true := by simp only [beq_iff_eq]; rintro rfl; exact hi (by simpa using hj)
    rw [List.erase_cons_tail ne, pr_cons, mul_smul_comm]

/-- Vacuum expectation values. -/
noncomputable def vev (l : List ι) : ℂ := inner ℂ (vac e : H) (pr F h l (vac e) : H)

omit [CompleteSpace H] in
include F in
lemma vac_one : inner ℂ (vac e : H) (vac e : H) = 1 := by
  change inner ℂ (e 0) (e 0) = 1
  rw [F.ip]; simp

/-- **The recursion behind Wick's theorem.** -/
theorem vev_rec (i : ι) (l : List ι) (nd : (i :: l).Nodup) : vev F h (i :: l) = ∑ j ∈ l.toFinset, inner ℂ (h i) (h j) * vev F h (l.erase j) := by
  unfold vev
  rw [pr_cons]
  change inner ℂ (vac e : H) (ph F (h i) (pr F h l (vac e)) : H) = _
  rw [vac_an]
  change inner ℂ (vac e : H) ((an F (h i) * pr F h l) (vac e) : H) = _
  rw [an_pr F h _ l (List.nodup_cons.1 nd).2, LinearMap.add_apply]
  change inner ℂ (vac e : H) ((pr F h l (an F (h i) (vac e)) + _ : fin e) : H) = _
  rw [an_vac, map_zero, zero_add, LinearMap.sum_apply, Submodule.coe_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]

omit [DecidableEq ι] in
lemma vev_nil : vev F h ([] : List ι) = 1 := by unfold vev; rw [pr_nil]; exact vac_one F

lemma prod_erase (l : List ι) {j : ι} (hj : j ∈ l) (f : ι → ℝ) : f j * ((l.erase j).map f).prod = (l.map f).prod := by
  rw [← List.prod_cons, ← List.map_cons]
  exact ((List.perm_cons_erase hj).symm.map f).prod_eq

lemma fac_step (n : ℕ) : (n : ℝ) * √((n - 1).factorial : ℝ) ≤ √((n + 1).factorial : ℝ) := by
  rcases n with _ | n
  · simp
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.add_sub_cancel, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    nlinarith [show (0 : ℝ) < n.factorial from by positivity, show (0 : ℝ) ≤ n * n.factorial from by positivity]

/-- A bound for the vacuum expectation values. -/
theorem vev_le (l : List ι) (nd : l.Nodup) : ‖vev F h l‖ ≤ √(l.length.factorial : ℝ) * (l.map fun i => ‖h i‖).prod := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    rcases l with _ | ⟨i, l⟩
    · rw [vev_nil]; simp
    · have nl := (List.nodup_cons.1 nd).2
      rw [vev_rec F h i l nd]
      have b : ∀ j ∈ l.toFinset, ‖inner ℂ (h i) (h j) * vev F h (l.erase j)‖ ≤ √((l.length - 1).factorial : ℝ) * ((i :: l).map fun i => ‖h i‖).prod := fun j hj => by
        have hj : j ∈ l := by simpa using hj
        have a := ih (l.erase j).length (by rw [List.length_erase_of_mem hj]; simp) (l.erase j) (nl.erase j) rfl
        rw [List.length_erase_of_mem hj] at a
        rw [norm_mul, List.map_cons, List.prod_cons, ← prod_erase l hj]
        calc _ ≤ (‖h i‖ * ‖h j‖) * (√((l.length - 1).factorial : ℝ) * ((l.erase j).map fun i => ‖h i‖).prod) := mul_le_mul (norm_inner_le_norm _ _) a (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine (norm_sum_le_of_le _ b).trans ?_
      have P : 0 ≤ ((i :: l).map fun i => ‖h i‖).prod := List.prod_nonneg (by simp)
      rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup nl, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fac_step _) P

end RealTime.Wick

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)
  {ι : Type*} [LinearOrder ι] (h : ι → K)

/-- **Wick's theorem.**  The vacuum expectation value of the ordered product of the fields `φ(h i)`, `i ∈ s`, is the sum over all pairings of `s` of the products of `⟨h i, h j⟩`, `i < j`. -/
theorem wick (s : Finset ι) : vev F h s.sort = pairSum (fun i j => inner ℂ (h i) (h j)) s := by
  refine eq_pairSum (W := fun s => vev F h s.sort) (by rw [Finset.sort_empty, vev_nil]) (fun s m hm hs => ?_) s
  have ms : m ∉ s.erase m := Finset.notMem_erase _ _
  have e1 : s.sort = m :: (s.erase m).sort := by
    conv_lhs => rw [← Finset.insert_erase hm]
    exact Finset.sort_insert (r := (· ≤ ·)) (fun b hb => hs b (Finset.mem_of_mem_erase hb)) ms
  change vev F h s.sort = _
  rw [e1, vev_rec F h _ _ (by rw [← e1]; exact Finset.sort_nodup _ _), Finset.sort_toFinset]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 2
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm) ((Finset.pairwise_sort _ _).erase _) (Finset.pairwise_sort _ _) ?_
  refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).erase _) (Finset.sort_nodup _ _)).2 fun a => ?_
  rw [(Finset.sort_nodup _ _).mem_erase_iff]; simp

end RealTime.Wick
