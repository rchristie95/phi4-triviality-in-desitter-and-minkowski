module

public import DSTriviality.Lieb

/-!
# Reflected currents

A finite Ising model that is symmetric under a reflection `θ` with fixed points `H` is folded along `H`: `fold` writes its partition functions with sources as sums over
pairs of currents on one half.  In the folded model the set of sites that are not connected to `H` is random; `refl_set` collects the three facts about its law
that Duminil-Copin and Panis use for their lower bound on the critical two-point function (arXiv:2404.05700, Section 2).
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A reflection `θ` that fixes `H` and exchanges `L` with the rest, for couplings without edges from `L` to `θ L`. -/
structure Mir (K : Sym2 S → ℝ≥0) (θ : S → S) (L H : Finset S) : Prop where
  inv : ∀ x, θ (θ x) = x
  fixH : ∀ x ∈ H, θ x = x
  cov : ∀ x, x ∈ L ∨ x ∈ H ∨ θ x ∈ L
  dis : ∀ x ∈ L, θ x ∉ L
  LH : ∀ x ∈ L, x ∉ H
  symm : ∀ a b, K s(θ a, θ b) = K s(a, b)
  cross : ∀ a b, a ∈ L → θ b ∈ L → K s(a, b) = 0

/-- The couplings of one half, without the edges inside `H`. -/
def Kh (K : Sym2 S → ℝ≥0) (L H : Finset S) (e : Sym2 S) : ℝ≥0 := if e ∈ ins (L ∪ H) ∧ e ∉ ins H then K e else 0

/-- The sources outside `H`. -/
def inh (H : Finset S) (e : Sym2 S) (x : S) : ZMod 2 := if x ∈ H then 0 else inc e x

/-- The weight of the currents inside `H`, for given sources. -/
noncomputable def hw (K : Sym2 S → ℝ≥0) (H : Finset S) (D : S → ZMod 2) (m : Sym2 S → ℕ) : ℝ≥0∞ :=
  open Classical in ∑' n : Sym2 S → ℕ, if ∀ x ∈ H, src inc n x = src inc m x + D x then w (Kin K H) n else 0

section basic
variable {K : Sym2 S → ℝ≥0} {θ : S → S} {L H : Finset S}

lemma Mir.RH (M : Mir K θ L H) {x : S} (h : θ x ∈ L) : x ∉ H := fun k => M.LH _ h (by rw [M.fixH x k]; exact k)

lemma Mir.nL (M : Mir K θ L H) {x : S} (h : θ x ∈ L) : x ∉ L := fun k => M.dis _ k h

lemma src_inh (n : Sym2 S → ℕ) (x : S) : src (inh H) n x = if x ∈ H then 0 else src inc n x := by
  simp only [src, Finset.sum_apply, Pi.smul_apply, inh]
  split_ifs <;> simp

/-- The couplings are the sum of the two halves and `H`. -/
lemma Mir.split (M : Mir K θ L H) (e : Sym2 S) : K e = Kh K L H e + Kh K L H (e.map θ) + Kin K H e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Kh, Kin, mem_ins, mem_union]
    have sy := M.symm a b
    have c1 := M.cross a b
    have c2 := M.cross b a
    rw [Sym2.eq_swap (a := b)] at c2
    have ta := M.LH a
    have tb := M.LH b
    rcases M.cov a with ha | ha | ha <;> rcases M.cov b with hb | hb | hb
    · have h1 := M.LH _ ha; have h2 := M.LH _ hb; have h3 := M.dis _ ha
      have h4 : θ a ∉ H := fun k => h1 (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
      simp [ha, hb, h1, h2, h3, h4]
    · have h1 := M.LH _ ha; have h3 := M.dis _ ha
      have h4 : θ a ∉ H := fun k => h1 (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
      simp [ha, hb, h1, h3, h4]
    · rw [c1 ha hb]; have h1 := M.dis _ ha
      have h4 : θ a ∉ H := fun k => M.LH _ ha (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
      simp [M.nL hb, M.RH hb, h1, h4]
    · have h2 := M.LH _ hb; have h3 := M.dis _ hb
      have h4 : θ b ∉ H := fun k => h2 (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
      simp [ha, hb, h2, h3, h4]
    · simp [ha, hb, M.fixH _ ha, M.fixH _ hb]
    · have h1 := M.RH hb; have h2 := M.nL hb
      have h4 : θ b ∉ H := M.LH _ hb
      have h5 : a ∈ H := ha
      rw [M.fixH _ ha] at sy ⊢
      simp [ha, hb, h1, h2, h4, sy]
    · rw [c2 hb ha]; have h1 := M.dis _ hb
      have h4 : θ b ∉ H := fun k => M.LH _ hb (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
      simp [M.nL ha, M.RH ha, h1, h4]
    · have h1 := M.RH ha; have h2 := M.nL ha
      have h4 : θ a ∉ H := M.LH _ ha
      rw [M.fixH _ hb] at sy ⊢
      simp [ha, hb, h1, h2, h4, sy]
    · have h1 := M.RH ha; have h2 := M.nL ha
      have h4 : θ a ∉ H := M.LH _ ha
      simp [ha, hb, h1, h2, h4, sy]

lemma w_sum3 (k₁ k₂ k₃ : Sym2 S → ℝ≥0) (n₁ n₂ n₃ : Sym2 S → ℕ) :
    w (Sum.elim k₁ (Sum.elim k₂ k₃)) (Sum.elim n₁ (Sum.elim n₂ n₃)) = w k₁ n₁ * w k₂ n₂ * w k₃ n₃ := by
  unfold w
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ENNReal.coe_mul, mul_assoc]

/-- A current with nonzero weight has no edge where the coupling vanishes. -/
lemma w_none {k : Sym2 S → ℝ≥0} {n : Sym2 S → ℕ} (h : w k n ≠ 0) {e : Sym2 S} (he : k e = 0) : n e = 0 := by
  by_contra c
  refine h ?_
  unfold w
  rw [ENNReal.coe_eq_zero]
  exact prod_eq_zero (mem_univ e) (by simp [he, c])

lemma src_zero {n : Sym2 S → ℕ} {x : S} (h : ∀ e, x ∈ e → n e = 0) : src inc n x = 0 := by
  rw [src_apply]
  refine sum_eq_zero fun e _ => ?_
  by_cases k : x ∈ e
  · rw [h e k, zero_smul]
  · rw [inc_off k, smul_zero]

lemma inc_map (M : Mir K θ L H) (e : Sym2 S) (x : S) : inc (e.map θ) x = inc e (θ x) := by
  induction e using Sym2.ind with
  | _ a b =>
    have : ∀ c, (dl (θ c) : S → ZMod 2) x = dl c (θ x) := fun c => by
      by_cases h : x = θ c
      · subst h; simp [M.inv]
      · have h' : θ x ≠ c := fun k => h (by rw [← k, M.inv])
        simp [dl, Pi.single_apply, h, h']
    rw [Sym2.map_mk, inc_mk, inc_mk, Pi.add_apply, Pi.add_apply, this, this]

/-- **Folding.**  Partition functions with sources, as sums over pairs of currents on one half. -/
theorem fold (M : Mir K θ L H) (A : S → ZMod 2) :
    Z inc K ∅ A = pr (inh H) (Kh K L H) (fun x => if x ∈ L then A x else 0) (fun x => if x ∈ L then A (θ x) else 0) (fun n n' => hw K H A (n + n')) := by
  classical
  let I3 : Sym2 S ⊕ (Sym2 S ⊕ Sym2 S) → S → ZMod 2 := Sum.elim inc (Sum.elim (fun e => inc (e.map θ)) inc)
  let K3 : Sym2 S ⊕ (Sym2 S ⊕ Sym2 S) → ℝ≥0 := Sum.elim (Kh K L H) (Sum.elim (Kh K L H) (Kin K H))
  have mm : ∀ e : Sym2 S, (e.map θ).map θ = e := fun e => by
    rw [Sym2.map_map, show θ ∘ θ = id from funext M.inv, Sym2.map_id]; rfl
  let t : Sym2 S ≃ Sym2 S := ⟨Sym2.map θ, Sym2.map θ, mm, mm⟩
  have s1 : isum inc K ∅ A = isum I3 K3 ∅ A := by
    unfold isum
    refine sum_congr rfl fun s _ => ?_
    congr 1
    rw [compl_empty, compl_empty, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [I3, K3, Sum.elim_inl, Sum.elim_inr]
    rw [← t.prod_comp fun e => Real.exp (Kh K L H e * chi (inc (e.map θ)) s), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    change _ = _ * (Real.exp (Kh K L H (e.map θ) * chi (inc ((e.map θ).map θ)) s) * _)
    rw [mm, ← Real.exp_add, ← Real.exp_add]
    congr 1
    conv_lhs => rw [M.split e]
    push_cast; ring
  rw [(ising_eq inc K ∅ A).2, s1, ← (ising_eq I3 K3 ∅ A).2]
  -- currents on the three parts
  let E : ((Sym2 S → ℕ) × (Sym2 S → ℕ)) × (Sym2 S → ℕ) ≃ (Sym2 S ⊕ (Sym2 S ⊕ Sym2 S) → ℕ) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  unfold Z
  rw [← E.tsum_eq, ENNReal.tsum_prod']
  unfold pr
  refine tsum_congr fun p => ?_
  obtain ⟨n, n'⟩ := p
  unfold hw
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have eE : E ((n, n'), k) = Sum.elim n (Sum.elim n' k) := by
    ext e; rcases e with e | e | e <;> rfl
  have wE : w K3 (E ((n, n'), k)) = w (Kh K L H) n * w (Kh K L H) n' * w (Kin K H) k := by rw [eE]; exact w_sum3 _ _ _ _ _ _
  have sE : ∀ x, src I3 (E ((n, n'), k)) x = src inc n x + (src inc n' (θ x) + src inc k x) := fun x => by
    rw [eE]
    simp only [src, Fintype.sum_sum_type, I3, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, inc_map M]
  dsimp only
  rw [wE]
  by_cases h0 : w (Kh K L H) n * w (Kh K L H) n' * w (Kin K H) k = 0
  · rcases mul_eq_zero.1 h0 with h | h
    · rw [h0, ite_self, h, zero_mul]
    · rw [h]; simp
  · have wk := right_ne_zero_of_mul h0
    have wn := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
    have wn' := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
    -- where the sources vanish
    have zR : ∀ {n : Sym2 S → ℕ}, w (Kh K L H) n ≠ 0 → ∀ x, θ x ∈ L → src inc n x = 0 := fun hn x hx => src_zero fun e he => w_none hn (by
      unfold Kh
      refine ite_eq_right fun k => ?_
      have := (mem_filter.1 k.1).2 x he
      rcases mem_union.1 this with h | h
      exacts [M.nL hx h, M.RH hx h])
    have zH : ∀ x, x ∉ H → src inc k x = 0 := fun x hx => src_zero fun e he => w_none wk (by
      unfold Kin
      exact ite_eq_right fun k => hx ((mem_filter.1 (show e ∈ ins H from k)).2 x he))
    have key : ((∀ e ∈ (∅ : Finset (Sym2 S ⊕ (Sym2 S ⊕ Sym2 S))), E ((n, n'), k) e = 0) ∧ src I3 (E ((n, n'), k)) = A) ↔
        ((src (inh H) n = (fun x => if x ∈ L then A x else 0) ∧ src (inh H) n' = fun x => if x ∈ L then A (θ x) else 0) ∧ ∀ x ∈ H, src inc k x = src inc (n + n') x + A x) := by
      simp only [notMem_empty, false_implies, implies_true, true_and, funext_iff, sE, src_inh, src_add, Pi.add_apply]
      constructor
      · intro h
        refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x hx => ?_⟩
        · rcases M.cov x with hx | hx | hx
          · have a := h x
            rw [zR wn' (θ x) (by rwa [M.inv]), zH x (M.LH x hx), add_zero, add_zero] at a
            rw [ite_eq_right (M.LH x hx), ite_eq_left hx, a]
          · rw [ite_eq_left hx, ite_eq_right fun k => M.LH x k hx]
          · rw [ite_eq_right (M.RH hx), ite_eq_right (M.nL hx), zR wn x hx]
        · rcases M.cov x with hx | hx | hx
          · have a := h (θ x)
            have q : θ x ∉ H := fun k => M.LH x hx (by have := M.fixH _ k; rw [M.inv] at this; rwa [this])
            rw [zR wn (θ x) (by rwa [M.inv]), zH _ q, add_zero, zero_add, M.inv] at a
            rw [ite_eq_right (M.LH x hx), ite_eq_left hx, a]
          · rw [ite_eq_left hx, ite_eq_right fun k => M.LH x k hx]
          · rw [ite_eq_right (M.RH hx), ite_eq_right (M.nL hx), zR wn' x hx]
        · have a := h x
          rw [M.fixH x hx] at a
          have t : ∀ a b c d : ZMod 2, a + (b + c) = d → c = a + b + d := by decide
          exact t _ _ _ _ a
      · rintro ⟨⟨h1, h2⟩, h3⟩ x
        rcases M.cov x with hx | hx | hx
        · have a := h1 x
          rw [ite_eq_right (M.LH x hx), ite_eq_left hx] at a
          rw [a, zR wn' (θ x) (by rwa [M.inv]), zH x (M.LH x hx), add_zero, add_zero]
        · rw [M.fixH x hx, h3 x hx]
          have t : ∀ a b d : ZMod 2, a + (b + (a + b + d)) = d := by decide
          exact t _ _ _
        · have a := h2 (θ x)
          rw [ite_eq_right (M.LH _ hx), ite_eq_left hx, M.inv] at a
          rw [a, zR wn x hx, zH x (M.RH hx), add_zero, zero_add]
    simp only [key]
    by_cases a : src (inh H) n = (fun x => if x ∈ L then A x else 0) ∧ src (inh H) n' = fun x => if x ∈ L then A (θ x) else 0
    · by_cases b : ∀ x ∈ H, src inc k x = src inc (n + n') x + A x
      · rw [ite_eq_left ⟨a, b⟩, ite_eq_left a, ite_eq_left b, one_mul]
      · rw [ite_eq_right fun k => b k.2, ite_eq_right b]; simp
    · rw [ite_eq_right fun k => a k.1, ite_eq_right a]; simp

end basic

/-! ### Cutting edges -/

section kill
variable (K : Sym2 S → ℝ≥0)

/-- The couplings with the edges in `R` removed. -/
def kl (R : Finset (Sym2 S)) (e : Sym2 S) : ℝ≥0 := if e ∈ R then 0 else K e

lemma w_kl (R : Finset (Sym2 S)) (n : Sym2 S → ℕ) : w (kl K R) n = w K n * off R n := by
  unfold off
  by_cases h : ∀ e ∈ R, n e = 0
  · rw [ite_eq_left h, mul_one]
    unfold w
    congr 1
    refine prod_congr rfl fun e _ => ?_
    by_cases k : e ∈ R
    · simp [kl, k, h e k]
    · simp [kl, k]
  · rw [ite_eq_right h, mul_zero]
    by_contra c
    push Not at h
    obtain ⟨e, he, h⟩ := h
    exact h (w_none c (by simp [kl, he]))

lemma Z_kl (I : Sym2 S → S → ZMod 2) (R : Finset (Sym2 S)) (B : S → ZMod 2) : Z I (kl K R) ∅ B = Z I K R B := by
  unfold Z
  refine tsum_congr fun n => ?_
  rw [w_kl]
  unfold off
  by_cases h : ∀ e ∈ R, n e = 0 <;> by_cases k : src I n = B <;> simp [h, k]

end kill

/-! ### Clusters of `H` -/

/-- `v` is connected to `H`. -/
def cH (H : Finset S) (m : Sym2 S → ℕ) (v : S) : Prop := ∃ h ∈ H, con (pos univ m) v h

lemma mem_pos {m : Sym2 S → ℕ} {e : Sym2 S} : e ∈ pos univ m ↔ m e ≠ 0 := by simp [pos]

section cluster
variable {K : Sym2 S → ℝ≥0} {θ : S → S} {L H : Finset S}

lemma cH_step {m : Sym2 S → ℕ} {a b : S} (h : m s(a, b) ≠ 0) (hb : cH H m b) : cH H m a := by
  obtain ⟨x, hx, c⟩ := hb
  exact ⟨x, hx, Relation.ReflTransGen.head (mem_pos.2 h) c⟩

/-- Connection to `H` as a cut of the folded sources. -/
lemma cut_iff {m : Sym2 S → ℕ} {v : S} (hv : v ∉ H) : Cut (inh H) ∅ ∅ (dl v) m ↔ cH H m v := by
  classical
  constructor
  · rintro ⟨k, h1, h2, -, -⟩
    by_contra c
    have z := src_cl (V := v) (n := k) (m := m) h1 rfl
    have e : ∀ x ∈ cl v m, src inc k x = (dl v : S → ZMod 2) x := fun x hx => by
      have hxH : x ∉ H := fun q => c ⟨x, q, mem_cl.1 hx⟩
      have := congrFun h2 x
      rwa [src_inh, ite_eq_right hxH] at this
    rw [sum_congr rfl e, sum_pi_single', ite_eq_left (cl_self v m)] at z
    exact one_ne_zero z
  · rintro ⟨h, hh, c⟩
    obtain ⟨T, h1, h2⟩ := con_edges c
    refine ⟨fun e => if e ∈ T then 1 else 0, fun e => ?_, ?_, by simp, by simp⟩
    · dsimp only; split_ifs with q
      · have := mem_pos.1 (h1 q); omega
      · exact Nat.zero_le _
    · have e : src inc (fun e => if e ∈ T then 1 else 0) = dl v + dl h := by
        rw [← h2]; unfold src; simp only [ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter]
      ext x
      rw [src_inh, e]
      by_cases hx : x ∈ H
      · have q : x ≠ v := fun q => hv (q ▸ hx)
        simp [hx, dl, q]
      · have q : x ≠ h := fun q => hx (q ▸ hh)
        simp [hx, dl, q]

open Classical in
/-- The indicator. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

lemma ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
lemma ind_t {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_f {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases a : p
  · rw [ind_t a, ind_t (h a)]
  · rw [ind_f a]; exact zero_le
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases a : p <;> by_cases b : q <;> simp [ind, a, b]
lemma ind_sum {α : Type*} (F : Finset α) (a : α) : ∑ b ∈ F, ind (a = b) = ind (a ∈ F) := by
  by_cases h : a ∈ F
  · rw [sum_eq_single_of_mem a h fun b _ q => ind_f q.symm, ind_t rfl, ind_t h]
  · rw [ind_f h]; exact sum_eq_zero fun b hb => ind_f fun q => h (q ▸ hb)

variable (K L H) in
/-- The folded sums with a function of the total current. -/
noncomputable def N (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ := pr (inh H) (Kh K L H) A C fun n n' => hw K H 0 (n + n') * Ψ (n + n')

lemma N_mono (A C : S → ZMod 2) {Ψ Ψ' : (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ m, Ψ m ≤ Ψ' m) : N K L H A C Ψ ≤ N K L H A C Ψ' :=
  pr_mono _ _ _ _ fun _ _ => mul_le_mul_right (h _) _

lemma N_add (A C : S → ZMod 2) (Ψ Ψ' : (Sym2 S → ℕ) → ℝ≥0∞) : N K L H A C Ψ + N K L H A C Ψ' = N K L H A C fun m => Ψ m + Ψ' m := by
  unfold N pr
  rw [← tsum_add]
  exact tsum_congr fun p => by ring

lemma N_sum {ι : Type*} (s : Finset ι) (A C : S → ZMod 2) (Ψ : ι → (Sym2 S → ℕ) → ℝ≥0∞) : ∑ i ∈ s, N K L H A C (Ψ i) = N K L H A C fun m => ∑ i ∈ s, Ψ i m := by
  unfold N pr
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact tsum_congr fun p => by simp only [mul_sum]

/-- Only currents with sources and nonzero weight matter. -/
lemma N_congr {A C : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', src (inh H) n = A → src (inh H) n' = C → w (Kh K L H) n ≠ 0 → w (Kh K L H) n' ≠ 0 → Ψ (n + n') = Ψ' (n + n')) :
    N K L H A C Ψ = N K L H A C Ψ' := by
  classical
  unfold N pr
  refine tsum_congr fun p => ?_
  by_cases a : w (Kh K L H) p.1 = 0
  · simp [a]
  by_cases b : w (Kh K L H) p.2 = 0
  · simp [b]
  by_cases c : src (inh H) p.1 = A ∧ src (inh H) p.2 = C
  · dsimp only; rw [h _ _ c.1 c.2 a b]
  · simp [c]

/-- The switching lemma. -/
lemma N_switch {v : S} (hv : v ∉ H) (A C : S → ZMod 2) : N K L H A C (fun m => ind (cH H m v)) = N K L H (A + dl v) (C + dl v) fun m => ind (cH H m v) := by
  classical
  have h := switch_depleted (inh H) (Kh K L H) ∅ A C (dl v) (hw K H 0)
  have e : ∀ m, (if Cut (inh H) ∅ ∅ (dl v) m then (1 : ℝ≥0∞) else 0) = ind (cH H m v) := fun m => by
    unfold ind; simp only [cut_iff hv]
  have o : ∀ n : Sym2 S → ℕ, off (∅ : Finset (Sym2 S)) n = 1 := fun n => by simp [off]
  simp only [e, o, one_mul] at h
  exact h

lemma cH_of_src {v : S} (hv : v ∉ H) {n n' : Sym2 S → ℕ} (h : src (inh H) n' = dl v) : cH H (n + n') v :=
  (cut_iff hv).1 ⟨n', fun e => Nat.le_add_left _ _, h, by simp, by simp⟩

lemma hw_zero {A : S → ZMod 2} (hA : ∀ x ∈ H, A x = 0) (m : Sym2 S → ℕ) : hw K H A m = hw K H 0 m := by
  unfold hw
  refine tsum_congr fun n => ?_
  congr 1
  exact propext (forall₂_congr fun x hx => by rw [hA x hx]; rfl)

/-- Folded sums for the partition functions that occur. -/
lemma N_fold (M : Mir K θ L H) {A B C : S → ZMod 2} (hB : ∀ x, x ∉ L → B x = 0) (hC : ∀ x, x ∉ L → C x = 0) (hA : ∀ x, A x = B x + C (θ x)) :
    N K L H B C (fun _ => 1) = Z inc K ∅ A := by
  have zH : ∀ x ∈ H, x ∉ L := fun x hx k => M.LH x k hx
  rw [fold M A]
  unfold N
  have e1 : (fun x => if x ∈ L then A x else 0) = B := by
    ext x; split_ifs with h
    · rw [hA, hC _ (M.dis x h), add_zero]
    · rw [hB x h]
  have e2 : (fun x => if x ∈ L then A (θ x) else 0) = C := by
    ext x; split_ifs with h
    · rw [hA, hB _ (M.dis x h), M.inv, zero_add]
    · rw [hC x h]
  rw [e1, e2]
  congr 1
  funext n n'
  refine (mul_one _).trans (hw_zero (fun x hx => ?_) _).symm
  rw [hA, M.fixH x hx, hB x (zH x hx), hC x (zH x hx), add_zero]

lemma dl_off {v : S} (hv : v ∈ L) : ∀ x, x ∉ L → (dl v : S → ZMod 2) x = 0 := fun _ hx => Pi.single_eq_of_ne (fun q => hx (by rw [q]; exact hv)) _

lemma dl_th (M : Mir K θ L H) (v x : S) : (dl v : S → ZMod 2) (θ x) = dl (θ v) x := by
  by_cases h : x = θ v
  · subst h; simp [dl, M.inv]
  · have h' : θ x ≠ v := fun k => h (by rw [← k, M.inv])
    simp [dl, Pi.single_apply, h, h']

/-- The probability that `v` is connected to `H`. -/
lemma N_hit (M : Mir K θ L H) {v : S} (hv : v ∈ L) : N K L H 0 0 (fun m => ind (cH H m v)) = Z inc K ∅ (dl v + dl (θ v)) := by
  have vH := M.LH v hv
  rw [N_switch vH, zero_add, N_congr (Ψ' := fun _ => 1) fun n n' _ h _ _ => ind_t (cH_of_src vH h)]
  exact N_fold M (dl_off hv) (dl_off hv) fun x => by rw [dl_th M]; rfl

/-- The same with sources. -/
lemma N_hit2 (M : Mir K θ L H) {o x : S} (ho : o ∈ L) (hx : x ∈ L) : N K L H (dl o + dl x) 0 (fun m => ind (cH H m x)) = Z inc K ∅ (dl o + dl (θ x)) := by
  have vH := M.LH x hx
  rw [N_switch vH, zero_add, add_assoc, two, add_zero, N_congr (Ψ' := fun _ => 1) fun n n' _ h _ _ => ind_t (cH_of_src vH h)]
  exact N_fold M (dl_off ho) (dl_off hx) fun y => by rw [dl_th M]; rfl

/-! ### Independence of the two sides of a cluster -/

lemma hw_agree {A : S → ZMod 2} {m k : Sym2 S → ℕ} (h : ∀ x ∈ H, ∀ e, x ∈ e → m e = k e) : hw K H A m = hw K H A k := by
  unfold hw
  refine tsum_congr fun n => ?_
  congr 1
  refine propext (forall₂_congr fun x hx => ?_)
  have : src inc m x = src inc k x := by
    rw [src_apply, src_apply]
    refine sum_congr rfl fun e _ => ?_
    by_cases q : x ∈ e
    · rw [h x hx e q]
    · rw [inc_off q, smul_zero, smul_zero]
  rw [this]

/-- Sources with separate supports. -/
lemma sup_iff (T : Finset S) {s t A : S → ZMod 2} (hs : ∀ x, x ∉ T → s x = 0) (ht : ∀ x ∈ T, t x = 0) (hA : ∀ x, x ∉ T → A x = 0) : s + t = A ↔ s = A ∧ t = 0 := by
  constructor
  · intro h
    have g := fun x => congrFun h x
    simp only [Pi.add_apply] at g
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;> by_cases q : x ∈ T
    · rw [← g x, ht x q, add_zero]
    · rw [hs x q, hA x q]
    · exact ht x q
    · have := g x; rwa [hs x q, hA x q, zero_add] at this
  · rintro ⟨rfl, rfl⟩; exact add_zero _

lemma src_inh_zero {n : Sym2 S → ℕ} {x : S} (h : ∀ e, x ∈ e → n e = 0) : src (inh H) n x = 0 := by
  rw [src_inh, src_zero h, ite_self]

lemma mul_tsum2 {α β : Type*} (F : α → ℝ≥0∞) (G : β → ℝ≥0∞) : (∑' p, F p) * ∑' q, G q = ∑' r : α × β, F r.1 * G r.2 := by
  rw [tsum_prod', ← ENNReal.tsum_mul_right]
  exact tsum_congr fun p => ENNReal.tsum_mul_left.symm

lemma ifm (p q : Prop) [Decidable p] [Decidable q] : (if p then (1 : ℝ≥0∞) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases a : p <;> by_cases b : q <;> simp [a, b]

lemma cond1 {a a' b b' n n' m m' r r' : Prop} [Decidable (a ∧ a')] [Decidable (b ∧ b')] [Decidable (n ∧ n')] [Decidable (m ∧ m')]
    (h1 : a ↔ r ∧ m) (h2 : a' ↔ r' ∧ m') (h3 : n ↔ r ∧ b) (h4 : n' ↔ r' ∧ b') :
    (if a ∧ a' then (1 : ℝ≥0∞) else 0) * (if b ∧ b' then 1 else 0) = (if n ∧ n' then 1 else 0) * if m ∧ m' then 1 else 0 := by
  rw [ifm, ifm]
  exact if_congr (by tauto) rfl rfl
lemma cond2 {a n' b n m r : Prop} [Decidable (a ∧ n')] [Decidable b] [Decidable (n ∧ n')] [Decidable m] (h1 : a ↔ m ∧ r) (h3 : n ↔ b ∧ r) :
    (if a ∧ n' then (1 : ℝ≥0∞) else 0) * (if b then 1 else 0) = (if n ∧ n' then 1 else 0) * if m then 1 else 0 := by
  rw [ifm, ifm]
  exact if_congr (by tauto) rfl rfl

lemma alg1 (x1 x2 x3 x4 c1 c2 h1 p h2 o1 o2 : ℝ≥0∞) :
    (x1 * x2 * (c1 * (h1 * (1 * p)))) * ((x3 * o1) * (x4 * o2) * (c2 * h2)) = (x1 * x3) * (x2 * x4) * (c1 * c2) * (h1 * p * o1 * o2 * h2) := by ring
lemma alg2 (x1 x2 x3 x4 c1 c2 h1 p h2 o1 o2 : ℝ≥0∞) :
    (x1 * x2 * (c1 * (h2 * 1))) * ((x3 * o1) * (x4 * o2) * (c2 * (h1 * p))) = (x1 * x3) * (x2 * x4) * (c1 * c2) * (h1 * p * o1 * o2 * h2) := by ring
lemma alg3 (x1 x2 x3 c1 c2 h o : ℝ≥0∞) : (x1 * x2 * (c1 * (h * 1))) * (x3 * (o * c2)) = (x1 * x3) * (c1 * c2) * (x2 * h * o) := by ring

lemma ex_fst (P : Finset (Sym2 S)) (n m : Sym2 S → ℕ) (hm : ∀ e ∈ P, m e = 0) : (ex P (n, m)).1 = res P n + m := by
  ext e
  change (if e ∈ P then n e else m e) = res P n e + m e
  unfold res
  split_ifs with h
  · rw [hm e h, add_zero]
  · rw [zero_add]

lemma ex_split (P : Finset (Sym2 S)) (n m : Sym2 S → ℕ) (hm : ∀ e ∈ P, m e = 0) : n = res P n + (ex P (n, m)).2 := by
  ext e
  change n e = res P n e + if e ∈ P then m e else n e
  unfold res
  split_ifs with h
  · rw [hm e h, add_zero]
  · rw [zero_add]

lemma ex_snd {P : Finset (Sym2 S)} {n m : Sym2 S → ℕ} {e : Sym2 S} (h : e ∈ P) : (ex P (n, m)).2 e = m e := ite_eq_left h
lemma ex_snd' {P : Finset (Sym2 S)} {n m : Sym2 S → ℕ} {e : Sym2 S} (h : e ∉ P) : (ex P (n, m)).2 e = n e := ite_eq_right h
lemma ex_fst1 {P : Finset (Sym2 S)} {n m : Sym2 S → ℕ} {e : Sym2 S} (h : e ∈ P) : (ex P (n, m)).1 e = n e := ite_eq_left h
lemma ex_fst' {P : Finset (Sym2 S)} {n m : Sym2 S → ℕ} {e : Sym2 S} (h : e ∉ P) : (ex P (n, m)).1 e = m e := ite_eq_right h

/-- Given that the cluster of `o` is `T`, the currents off the edges that touch `T` are free. -/
theorem fac_T {o : S} {T : Finset S} (hT : ∀ x ∈ T, x ∉ H) {A : S → ZMod 2} (hA : ∀ x, x ∉ T → A x = 0) {ψ : (Sym2 S → ℕ) → ℝ≥0∞}
    (hψ : ∀ m, cl o m = T → ψ m = ψ (res (touch T)ᶜ m)) :
    N K L H A 0 (fun m => ind (cl o m = T) * ψ m) * pr (inh H) (kl (Kh K L H) (touch T)) 0 0 (fun n n' => hw K H 0 (n + n'))
      = N K L H A 0 (fun m => ind (cl o m = T)) * pr (inh H) (kl (Kh K L H) (touch T)) 0 0 (fun n n' => hw K H 0 (n + n') * ψ (n + n')) := by
  classical
  set P := touch T with hP
  set k := Kh K L H
  let Q := (Sym2 S → ℕ) × (Sym2 S → ℕ)
  let Φ : (Q × Q) ≃ (Q × Q) := (Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.prodCongr (ex P) (ex P)).trans (Equiv.prodProdProdComm _ _ _ _))
  unfold N pr
  rw [mul_tsum2, mul_tsum2, ← Φ.tsum_eq]
  refine tsum_congr fun r => ?_
  obtain ⟨⟨n, n'⟩, ⟨m, m'⟩⟩ := r
  set a := (ex P (n, m)).1 with ha
  set b := (ex P (n, m)).2 with hb
  set a' := (ex P (n', m')).1 with ha'
  set b' := (ex P (n', m')).2 with hb'
  have eΦ : Φ ((n, n'), (m, m')) = ((a, a'), (b, b')) := rfl
  rw [eΦ]
  dsimp only
  simp only [w_kl]
  have o1 : off P b = off P m := off_on P _ _ fun e he => ex_snd he
  have o2 : off P b' = off P m' := off_on P _ _ fun e he => ex_snd he
  rw [o1, o2]
  by_cases hm : ∀ e ∈ P, m e = 0
  swap
  · have : off P m = 0 := by simp only [off, ite_eq_right hm]
    simp [this]
  by_cases hm' : ∀ e ∈ P, m' e = 0
  swap
  · have : off P m' = 0 := by simp only [off, ite_eq_right hm']
    simp [this]
  have w1 := w_ex k P (n, m)
  have w2 := w_ex k P (n', m')
  rw [← ha, ← hb] at w1
  rw [← ha', ← hb'] at w2
  have ag : ∀ e ∈ P, (n + n') e = (a + a') e := fun e he => by simp only [Pi.add_apply, ha, ha', ex_fst1 he]
  by_cases hc : cl o (n + n') = T
  swap
  · have : cl o (a + a') ≠ T := fun h => hc (cl_loc (fun e he => (ag e he).symm) h)
    rw [ind_f hc, ind_f this]; simp
  have hc' : cl o (a + a') = T := cl_loc ag hc
  -- sources
  have rs : ∀ {n₀ : Sym2 S → ℕ}, (∀ e, n₀ e ≤ (n + n') e) → ∀ x, x ∉ T → src (inh H) (res P n₀) x = 0 := fun h x hx => by
    rw [src_inh, src_res h hc, ite_eq_right hx, ite_self]
  have mz : ∀ {m₀ : Sym2 S → ℕ}, (∀ e ∈ P, m₀ e = 0) → ∀ x ∈ T, src (inh H) m₀ x = 0 := fun h x hx => src_inh_zero fun e he => h e (mem_touch.2 ⟨x, hx, he⟩)
  have bz : ∀ e ∈ P, b e = 0 := fun e he => (ex_snd he).trans (hm e he)
  have bz' : ∀ e ∈ P, b' e = 0 := fun e he => (ex_snd he).trans (hm' e he)
  have le1 : ∀ e, n e ≤ (n + n') e := fun e => Nat.le_add_right _ _
  have le2 : ∀ e, n' e ≤ (n + n') e := fun e => Nat.le_add_left _ _
  have z0 : ∀ x, x ∉ T → (0 : S → ZMod 2) x = 0 := fun _ _ => rfl
  have ia : src (inh H) a = A ↔ src (inh H) (res P n) = A ∧ src (inh H) m = 0 := by rw [ha, ex_fst P n m hm, src_add]; exact sup_iff T (rs le1) (mz hm) hA
  have ia' : src (inh H) a' = 0 ↔ src (inh H) (res P n') = 0 ∧ src (inh H) m' = 0 := by rw [ha', ex_fst P n' m' hm', src_add]; exact sup_iff T (rs le2) (mz hm') z0
  have ib : src (inh H) n = A ↔ src (inh H) (res P n) = A ∧ src (inh H) b = 0 := by conv_lhs => rw [ex_split P n m hm, src_add]
                                                                                    exact sup_iff T (rs le1) (mz bz) hA
  have ib' : src (inh H) n' = 0 ↔ src (inh H) (res P n') = 0 ∧ src (inh H) b' = 0 := by conv_lhs => rw [ex_split P n' m' hm', src_add]
                                                                                        exact sup_iff T (rs le2) (mz bz') z0
  -- edges at `H`
  have zH : ∀ x ∈ H, ∀ e, x ∈ e → e ∈ P → (n + n') e = 0 := fun x hx e he hp => by
    obtain ⟨t, ht, hte⟩ := mem_touch.1 hp
    by_contra c
    have ne : t ≠ x := fun h => hT t ht (h ▸ hx)
    have : e = s(t, x) := ((Sym2.mem_and_mem_iff ne).1 ⟨hte, he⟩)
    rw [this] at c
    exact hT x (hc ▸ cl_closed c (hc.symm ▸ ht)) hx
  have h1 : hw K H 0 (a + a') = hw K H 0 (m + m') := hw_agree fun x hx e he => by
    by_cases q : e ∈ P
    · rw [← ag e q, zH x hx e he q, Pi.add_apply, hm e q, hm' e q]
    · simp only [Pi.add_apply, ha, ha', ex_fst' q]
  have h2 : hw K H 0 (b + b') = hw K H 0 (n + n') := hw_agree fun x hx e he => by
    by_cases q : e ∈ P
    · rw [zH x hx e he q, Pi.add_apply, bz e q, bz' e q]
    · simp only [Pi.add_apply, hb, hb', ex_snd' q]
  have h3 : ψ (a + a') = ψ (m + m') := by
    rw [hψ _ hc']
    congr 1
    ext e
    unfold res
    by_cases q : e ∈ P
    · rw [ite_eq_right fun h => mem_compl.1 h q, Pi.add_apply, hm e q, hm' e q]
    · rw [ite_eq_left (mem_compl.2 q)]; simp only [Pi.add_apply, ha, ha', ex_fst' q]
  rw [h1, h2, h3, ind_t hc, ind_t hc']
  have cd : (if src (inh H) a = A ∧ src (inh H) a' = 0 then (1 : ℝ≥0∞) else 0) * (if src (inh H) b = 0 ∧ src (inh H) b' = 0 then 1 else 0)
      = (if src (inh H) n = A ∧ src (inh H) n' = 0 then 1 else 0) * if src (inh H) m = 0 ∧ src (inh H) m' = 0 then 1 else 0 := cond1 ia ia' ib ib'
  refine (alg1 _ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [w1, w2, cd]
  exact (alg2 _ _ _ _ _ _ _ _ _ _ _).symm

/-- The set of vertices that are not connected to `H`. -/
noncomputable def GX (H : Finset S) (m : Sym2 S → ℕ) : Finset S := open Classical in {v | ¬ cH H m v}

lemma mem_GX {m : Sym2 S → ℕ} {v : S} : v ∈ GX H m ↔ ¬ cH H m v := by simp [GX]

lemma GX_cross {m : Sym2 S → ℕ} {a b : S} (ha : a ∈ GX H m) (hb : b ∉ GX H m) : m s(a, b) = 0 := by
  by_contra c
  exact mem_GX.1 ha (cH_step c (not_not.1 (mt mem_GX.2 hb)))

lemma GX_loc {m k : Sym2 S → ℕ} {X : Finset S} (h : ∀ e ∈ (ins X)ᶜ, m e = k e) (hm : GX H m = X) : GX H k = X := by
  have nX : ∀ {a b}, a ∉ X → s(a, b) ∈ (ins X)ᶜ := fun ha => mem_compl.2 fun q => ha ((mem_ins X).1 q).1
  have one : ∀ v, v ∉ X → cH H k v := fun v hv => by
    obtain ⟨y, hy, c⟩ : cH H m v := not_not.1 (mt mem_GX.2 (hm ▸ hv))
    refine ⟨y, hy, ?_⟩
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b e r ih =>
      have ha : a ∉ X := hv
      have hb : b ∉ X := fun q => mem_GX.1 (hm.symm ▸ q) ⟨y, hy, r⟩
      exact Relation.ReflTransGen.head (mem_pos.2 (by rw [← h _ (nX ha)]; exact mem_pos.1 e)) (ih hb)
  have two : ∀ v, cH H k v → v ∉ X := fun v ⟨y, hy, c⟩ => by
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun q => mem_GX.1 (hm.symm ▸ q) ⟨y, hy, Relation.ReflTransGen.refl⟩
    | @head a b e r ih =>
      intro q
      have ihb := ih ⟨y, hy, r⟩
      have eb : s(a, b) ∈ (ins X)ᶜ := by rw [Sym2.eq_swap]; exact nX ihb
      have := GX_cross (H := H) (m := m) (a := a) (b := b) (hm.symm ▸ q) (hm.symm ▸ ihb)
      rw [h _ eb] at this
      exact mem_pos.1 e this
  ext v
  exact ⟨fun q => by_contra fun c => mem_GX.1 q (one v c), fun q => mem_GX.2 fun c => two v c q⟩

/-- Given the set of sites not connected to `H`, the currents inside this set are free. -/
theorem fac_X {X : Finset S} {A : S → ZMod 2} (hA : ∀ x, x ∉ X → A x = 0) :
    N K L H A 0 (fun m => ind (GX H m = X)) * Z (inh H) (Kh K L H) (ins X)ᶜ 0 = N K L H 0 0 (fun m => ind (GX H m = X)) * Z (inh H) (Kh K L H) (ins X)ᶜ A := by
  classical
  set P := (ins X)ᶜ with hP
  set k := Kh K L H
  have Ze : ∀ B : S → ZMod 2, Z (inh H) k P B = ∑' m, w k m * (off P m * if src (inh H) m = B then 1 else 0) := fun B => by
    unfold Z
    refine tsum_congr fun m => ?_
    by_cases h : ∀ e ∈ P, m e = 0 <;> by_cases q : src (inh H) m = B <;> simp [off, h, q]
  let Q := (Sym2 S → ℕ) × (Sym2 S → ℕ)
  let Φ : (Q × (Sym2 S → ℕ)) ≃ (Q × (Sym2 S → ℕ)) :=
    ⟨fun r => (((ex P (r.1.1, r.2)).1, r.1.2), (ex P (r.1.1, r.2)).2), fun r => (((ex P (r.1.1, r.2)).1, r.1.2), (ex P (r.1.1, r.2)).2),
      fun r => by
        have := (ex P).left_inv (r.1.1, r.2)
        change ex P (ex P (r.1.1, r.2)) = _ at this
        simp only [Prod.mk.eta, this], fun r => by
        have := (ex P).left_inv (r.1.1, r.2)
        change ex P (ex P (r.1.1, r.2)) = _ at this
        simp only [Prod.mk.eta, this]⟩
  unfold N pr
  rw [Ze, Ze, mul_tsum2, mul_tsum2, ← Φ.tsum_eq]
  refine tsum_congr fun r => ?_
  obtain ⟨⟨n, n'⟩, m⟩ := r
  set a := (ex P (n, m)).1 with ha
  set b := (ex P (n, m)).2 with hb
  have eΦ : Φ ((n, n'), m) = ((a, n'), b) := rfl
  rw [eΦ]
  dsimp only
  have o1 : off P b = off P m := off_on P _ _ fun e he => ex_snd he
  rw [o1]
  by_cases hm : ∀ e ∈ P, m e = 0
  swap
  · have : off P m = 0 := by simp only [off, ite_eq_right hm]
    simp [this]
  have w1 := w_ex k P (n, m)
  rw [← ha, ← hb] at w1
  have ag : ∀ e ∈ P, (n + n') e = (a + n') e := fun e he => by simp only [Pi.add_apply, ha, ex_fst1 he]
  by_cases hc : GX H (n + n') = X
  swap
  · have : GX H (a + n') ≠ X := fun h => hc (GX_loc (fun e he => (ag e he).symm) h)
    rw [ind_f hc, ind_f this]; simp
  have hc' : GX H (a + n') = X := GX_loc ag hc
  have XH : ∀ x ∈ X, x ∉ H := fun x hx q => mem_GX.1 (hc.symm ▸ hx) ⟨x, q, Relation.ReflTransGen.refl⟩
  -- sources
  have rs : ∀ x ∈ X, src (inh H) (res P n) x = 0 := fun x hx => src_inh_zero fun e he => by
    unfold res
    split_ifs with q
    · induction e using Sym2.ind with
      | _ u v =>
        have cr : ∀ {u v}, u ∈ X → v ∉ X → n s(u, v) = 0 := fun hu hv => by
          have := GX_cross (H := H) (m := n + n') (hc.symm ▸ hu) (hc.symm ▸ hv)
          simp only [Pi.add_apply] at this; omega
        have nn := fun h => mem_compl.1 q ((mem_ins X).2 h)
        rcases Sym2.mem_iff.1 he with rfl | rfl
        · exact cr hx fun hv => nn ⟨hx, hv⟩
        · rw [Sym2.eq_swap]; exact cr hx fun hv => nn ⟨hv, hx⟩
    · rfl
  have mz : ∀ {m₀ : Sym2 S → ℕ}, (∀ e ∈ P, m₀ e = 0) → ∀ x, x ∉ X → src (inh H) m₀ x = 0 := fun h x hx =>
    src_inh_zero fun e he => h e (mem_compl.2 fun q => hx ((mem_filter.1 (show e ∈ ins X from q)).2 x he))
  have bz : ∀ e ∈ P, b e = 0 := fun e he => (ex_snd he).trans (hm e he)
  have z0 : ∀ x, x ∉ X → (0 : S → ZMod 2) x = 0 := fun _ _ => rfl
  have ia : src (inh H) a = A ↔ src (inh H) m = A ∧ src (inh H) (res P n) = 0 := by rw [ha, ex_fst P n m hm, src_add, add_comm]; exact sup_iff X (mz hm) rs hA
  have ib : src (inh H) n = 0 ↔ src (inh H) b = 0 ∧ src (inh H) (res P n) = 0 := by conv_lhs => rw [ex_split P n m hm, src_add, add_comm]
                                                                                    exact sup_iff X (mz bz) rs z0
  have h1 : hw K H 0 (a + n') = hw K H 0 (n + n') := hw_agree fun x hx e he =>
    (ag e (mem_compl.2 fun q => XH x ((mem_filter.1 (show e ∈ ins X from q)).2 x he) hx)).symm
  rw [h1, ind_t hc, ind_t hc']
  have cd : (if src (inh H) a = A ∧ src (inh H) n' = 0 then (1 : ℝ≥0∞) else 0) * (if src (inh H) b = 0 then 1 else 0)
      = (if src (inh H) n = 0 ∧ src (inh H) n' = 0 then 1 else 0) * if src (inh H) m = A then 1 else 0 := cond2 ia ib
  refine (alg3 _ _ _ _ _ _ _).trans ?_
  rw [w1, cd]
  exact (alg3 _ _ _ _ _ _ _).symm

end cluster

/-! ### The law of the set of sites that are not connected to `H` -/

section law
variable {K : Sym2 S → ℝ≥0} {θ : S → S} {L H : Finset S}

lemma cl_LH {o : S} (ho : o ∈ L) {n n' : Sym2 S → ℕ} (h : w (Kh K L H) n ≠ 0) (h' : w (Kh K L H) n' ≠ 0) {v : S} (hv : v ∈ cl o (n + n')) : v ∈ L ∪ H := by
  have c := mem_cl.1 hv
  induction c with
  | refl => exact mem_union_left _ ho
  | @tail a b _ e _ =>
    have k : (n + n') s(a, b) ≠ 0 := mem_pos.1 e
    have kn : Kh K L H s(a, b) ≠ 0 := fun z => k (by rw [Pi.add_apply, w_none h z, w_none h' z])
    unfold Kh at kn
    split_ifs at kn with q
    · exact ((mem_ins _).1 q.1).2
    · exact absurd rfl kn

/-- Sites with the two sources are connected, or both are connected to `H`. -/
lemma src_link {o x : S} (hx : x ∉ H) {n n' : Sym2 S → ℕ} (h : src (inh H) n = dl o + dl x) (hc : ¬ cH H (n + n') o) : x ∈ cl o (n + n') := by
  by_contra c
  have z := src_cl (V := o) (n := n) (m := n + n') (fun e => Nat.le_add_right _ _) rfl
  have e : ∀ v ∈ cl o (n + n'), src inc n v = (dl o : S → ZMod 2) v := fun v hv => by
    have hvH : v ∉ H := fun q => hc ⟨v, q, mem_cl.1 hv⟩
    have := congrFun h v
    rw [src_inh, ite_eq_right hvH] at this
    have ne : v ≠ x := fun q => c (q ▸ hv)
    rw [this]; simp [dl, ne]
  rw [sum_congr rfl e, sum_pi_single', ite_eq_left (cl_self o _)] at z
  exact one_ne_zero z

lemma cH_link {o x : S} (ho : o ∉ H) (hx : x ∉ H) {n n' : Sym2 S → ℕ} (h : src (inh H) n = dl o + dl x) : cH H (n + n') x ↔ cH H (n + n') o := by
  have one : ∀ {o x : S}, x ∉ H → src (inh H) n = dl o + dl x → cH H (n + n') x → cH H (n + n') o := fun hx h ⟨y, hy, c⟩ => by
    by_contra q
    exact q ⟨y, hy, (mem_cl.1 (src_link hx h q)).trans c⟩
  exact ⟨one hx h, one ho (by rw [h, add_comm])⟩

/-- The edges removed together with a cluster and its mirror image. -/
def RT (θ : S → S) (T : Finset S) : Finset (Sym2 S) := {e | e ∈ touch T ∨ e.map θ ∈ touch T}

lemma mem_RT {T : Finset S} {e : Sym2 S} : e ∈ RT θ T ↔ e ∈ touch T ∨ e.map θ ∈ touch T := by simp [RT]

lemma map_map (M : Mir K θ L H) (e : Sym2 S) : (e.map θ).map θ = e := by
  rw [Sym2.map_map, show θ ∘ θ = id from funext M.inv, Sym2.map_id]; rfl

lemma Mir.kill (M : Mir K θ L H) (T : Finset S) : Mir (kl K (RT θ T)) θ L H where
  inv := M.inv
  fixH := M.fixH
  cov := M.cov
  dis := M.dis
  LH := M.LH
  symm a b := by
    have e : s(θ a, θ b) = (s(a, b)).map θ := rfl
    have : (s(θ a, θ b) ∈ RT θ T) = (s(a, b) ∈ RT θ T) := by rw [e, mem_RT, mem_RT, map_map M]; exact propext or_comm
    simp only [kl, this, M.symm]
  cross a b ha hb := by simp [kl, M.cross a b ha hb]

lemma Kh_kill (M : Mir K θ L H) {T : Finset S} (hT : T ⊆ L) : Kh (kl K (RT θ T)) L H = kl (Kh K L H) (touch T) := by
  ext1 e
  unfold Kh kl
  by_cases h : e ∈ ins (L ∪ H) ∧ e ∉ ins H
  · have : e ∈ RT θ T ↔ e ∈ touch T := by
      rw [mem_RT]
      refine or_iff_left fun q => ?_
      obtain ⟨v, hv, he⟩ := mem_touch.1 q
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 he
      have := hT hv
      rcases mem_union.1 ((mem_filter.1 h.1).2 u hu) with k | k
      · exact M.dis u k this
      · exact M.RH this k
    simp only [h, this]; simp
  · simp [h]

lemma Kin_kill (M : Mir K θ L H) {T : Finset S} (hT : T ⊆ L) : Kin (kl K (RT θ T)) H = Kin K H := by
  ext1 e
  unfold Kin kl
  by_cases h : e ∈ ins H
  · have hH : ∀ u ∈ e, u ∈ H := (mem_filter.1 (show e ∈ ins H from h)).2
    have : e ∉ RT θ T := fun q => by
      rcases mem_RT.1 q with q | q
      · obtain ⟨v, hv, he⟩ := mem_touch.1 q
        exact M.LH v (hT hv) (hH v he)
      · obtain ⟨v, hv, he⟩ := mem_touch.1 q
        obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 he
        exact M.RH (hT hv) (hH u hu)
    simp [this]
  · simp [h]

lemma N_kill (M : Mir K θ L H) {T : Finset S} (hT : T ⊆ L) (ψ : (Sym2 S → ℕ) → ℝ≥0∞) :
    pr (inh H) (kl (Kh K L H) (touch T)) 0 0 (fun n n' => hw K H 0 (n + n') * ψ (n + n')) = N (kl K (RT θ T)) L H 0 0 ψ := by
  unfold N hw
  rw [Kh_kill M hT, Kin_kill M hT]

lemma cH_res {o y : S} {T : Finset S} (hT : ∀ x ∈ T, x ∉ H) (hy : y ∉ T) {m : Sym2 S → ℕ} (hm : cl o m = T) : cH H m y ↔ cH H (res (touch T)ᶜ m) y := by
  constructor
  · rintro ⟨h, hh, c⟩
    refine ⟨h, hh, ?_⟩
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b e r ih =>
      have k := mem_pos.1 e
      have hb : b ∉ T := fun q => hy (by rw [Sym2.eq_swap] at k; rw [← hm] at q ⊢; exact cl_closed k q)
      refine Relation.ReflTransGen.head (mem_pos.2 ?_) (ih hb)
      have : s(a, b) ∈ (touch T)ᶜ := mem_compl.2 fun q => by
        obtain ⟨v, hv, he⟩ := mem_touch.1 q
        rcases Sym2.mem_iff.1 he with rfl | rfl
        exacts [hy hv, hb hv]
      simpa [res, this] using k
  · rintro ⟨h, hh, c⟩
    exact ⟨h, hh, con_mono (fun e he => mem_pos.2 (by have := mem_pos.1 he; unfold res at this; split_ifs at this with q; exacts [this, absurd rfl this])) c⟩

/-- A path from `v ∈ B` to a site outside `B` has a last edge out of `B`. -/
lemma exit_last {U : Finset (Sym2 S)} {B : Finset S} {v h : S} (hv : v ∈ B) (hh : h ∉ B) (c : con U v h) :
    ∃ a ∈ B, ∃ b ∉ B, s(a, b) ∈ U ∧ con (U ∩ (touch B)ᶜ) b h := by
  have P : ∀ a, con U a h → (a ∉ B → con (U ∩ (touch B)ᶜ) a h ∨ ∃ a ∈ B, ∃ b ∉ B, s(a, b) ∈ U ∧ con (U ∩ (touch B)ᶜ) b h) ∧
      (a ∈ B → ∃ a ∈ B, ∃ b ∉ B, s(a, b) ∈ U ∧ con (U ∩ (touch B)ᶜ) b h) := fun a c => by
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨fun _ => Or.inl Relation.ReflTransGen.refl, fun q => absurd q hh⟩
    | @head a b e r ih =>
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · by_cases hb : b ∈ B
        · exact Or.inr (ih.2 hb)
        · refine (ih.1 hb).imp (fun k => Relation.ReflTransGen.head (mem_inter.2 ⟨e, mem_compl.2 fun q => ?_⟩) k) id
          obtain ⟨u, hu, he⟩ := mem_touch.1 q
          rcases Sym2.mem_iff.1 he with rfl | rfl
          exacts [ha hu, hb hu]
      · by_cases hb : b ∈ B
        · exact ih.2 hb
        · exact (ih.1 hb).elim (fun k => ⟨a, ha, b, hb, e, k⟩) id
  exact (P v c).2 hv

variable (K θ L) in
/-- The bound for the probability that `B` is connected to `H`. -/
noncomputable def Eh (B : Finset S) : ℝ≥0∞ := 2 * ∑ v ∈ B, ∑ u ∈ L \ B, K s(v, u) * cr K (dl v + dl (θ u))

lemma Kh_le (e : Sym2 S) : Kh K L H e ≤ K e := by unfold Kh; split_ifs; exacts [le_rfl, zero_le]

lemma N_swap (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → ℝ≥0∞) : N K L H A C Ψ = N K L H C A Ψ := by
  unfold N pr
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, and_comm (a := src (inh H) p.2 = A), mul_comm (w (Kh K L H) p.2)]

/-- Removing one unit from an edge that does not touch `H`. -/
lemma N_rm {v u : S} (hv : v ∉ H) (hu : u ∉ H) {ψ : (Sym2 S → ℕ) → ℝ≥0∞} (hψ : ∀ m, ψ (m + un s(v, u)) = ψ m) :
    N K L H 0 0 (fun m => ind (m s(v, u) ≠ 0) * ψ m) ≤ 2 * (K s(v, u) * N K L H (dl v + dl u) 0 ψ) := by
  classical
  set e := s(v, u) with he
  set k := Kh K L H
  have ie : inh H e = dl v + dl u := by
    ext x
    unfold inh
    split_ifs with q
    · have a : x ≠ v := fun h => hv (h ▸ q)
      have b : x ≠ u := fun h => hu (h ▸ q)
      simp [dl, a, b]
    · rw [he, inc_mk]
  have hwe : ∀ m : Sym2 S → ℕ, hw K H 0 (m + un e) = hw K H 0 m := fun m => hw_agree fun x hx f hf => by
    have : f ≠ e := fun h => by
      rw [h, he] at hf
      rcases Sym2.mem_iff.1 hf with rfl | rfl
      exacts [hv hx, hu hx]
    simp [this]
  have key := rm_fst k e fun n n' => (if src (inh H) n = 0 ∧ src (inh H) n' = 0 then 1 else 0) * (hw K H 0 (n + n') * ψ (n + n'))
  have sng : ∀ n : Sym2 S → ℕ, src (inh H) (n + un e) = src (inh H) n + inh H e := fun n => by
    unfold src
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    congr 1
    rw [sum_eq_single e (fun b _ hb => by simp [hb]) fun h => absurd (mem_univ _) h]; simp
  have r1 : N K L H 0 0 (fun m => ind (m e ≠ 0) * ψ m) ≤ 2 * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), (if p.1 e ≠ 0 then w k p.1 * w k p.2 *
      ((if src (inh H) p.1 = 0 ∧ src (inh H) p.2 = 0 then 1 else 0) * (hw K H 0 (p.1 + p.2) * ψ (p.1 + p.2))) else 0) := by
    set F : (Sym2 S → ℕ) × (Sym2 S → ℕ) → ℝ≥0∞ := fun p => (if p.1 e ≠ 0 then w k p.1 * w k p.2 *
      ((if src (inh H) p.1 = 0 ∧ src (inh H) p.2 = 0 then 1 else 0) * (hw K H 0 (p.1 + p.2) * ψ (p.1 + p.2))) else 0) with hF
    have sw : ∑' p, F p = ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), F p.swap := ((Equiv.prodComm _ _).tsum_eq F).symm
    rw [two_mul]
    nth_rewrite 2 [sw]
    rw [← tsum_add]
    unfold N pr
    refine tsum_le_tsum fun p => ?_
    simp only [hF, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, and_comm (a := src (inh H) p.2 = 0), mul_comm (w k p.2)]
    by_cases a : p.1 e = 0
    · by_cases b : p.2 e = 0
      · simp [a, b, ind]
      · simp [a, b, ind]; exact le_rfl
    · by_cases b : p.2 e = 0
      · simp [a, b, ind]; exact le_rfl
      · simp [a, b, ind]; exact le_self_add
  refine r1.trans (mul_le_mul_right (key.trans (mul_le_mul' (by exact_mod_cast Kh_le e) (le_of_eq ?_))) _)
  unfold N pr
  refine tsum_congr fun p => ?_
  have : src (inh H) (p.1 + un e) = 0 ↔ src (inh H) p.1 = dl v + dl u := by rw [sng, ie, mv, zero_add]
  simp only [this, add_right_comm p.1 (un e) p.2, hwe, hψ]
  rfl

/-- The probability that a set `B` without edges to `H` is connected to `H`. -/
lemma N_hitB (M : Mir K θ L H) {B : Finset S} (hB : B ⊆ L) (hK : ∀ v ∈ B, ∀ h ∈ H, K s(v, h) = 0) :
    N K L H 0 0 (fun m => ind (∃ v ∈ B, cH H m v)) ≤ 2 * ∑ v ∈ B, ∑ u ∈ L \ B, K s(v, u) * Z inc K ∅ (dl v + dl (θ u)) := by
  classical
  let q : S → (Sym2 S → ℕ) → Prop := fun u m => ∃ h ∈ H, con (pos univ m ∩ (touch B)ᶜ) u h
  have cov : N K L H 0 0 (fun m => ind (∃ v ∈ B, cH H m v)) ≤ N K L H 0 0 fun m => ∑ v ∈ B, ∑ u ∈ L \ B, ind (m s(v, u) ≠ 0) * ind (q u m) := by
    unfold N pr
    refine tsum_le_tsum fun p => ?_
    by_cases a : w (Kh K L H) p.1 = 0
    · simp [a]
    by_cases b : w (Kh K L H) p.2 = 0
    · simp [b]
    refine mul_le_mul_right (mul_le_mul_right (mul_le_mul_right ?_ _) _) _
    dsimp only
    by_cases c : ∃ v ∈ B, cH H (p.1 + p.2) v
    · obtain ⟨v, hv, h, hh, c'⟩ := c
      obtain ⟨x, hx, y, hy, e, r⟩ := exit_last hv (fun k => M.LH h (hB k) hh) c'
      have k0 := mem_pos.1 e
      have kn : Kh K L H s(x, y) ≠ 0 := fun z => k0 (by rw [Pi.add_apply, w_none a z, w_none b z])
      have k1 : K s(x, y) ≠ 0 := fun z => kn (by unfold Kh; split_ifs; exacts [z, rfl])
      have yLH : y ∈ L ∪ H := by
        unfold Kh at kn
        split_ifs at kn with q
        · exact ((mem_ins _).1 q.1).2
        · exact absurd rfl kn
      have yL : y ∈ L \ B := mem_sdiff.2 ⟨(mem_union.1 yLH).resolve_right fun k => k1 (hK x hx y k), hy⟩
      refine (ind_le _).trans ?_
      refine le_trans ?_ (single_le_sum (f := fun v => ∑ u ∈ L \ B, ind ((p.1 + p.2) s(v, u) ≠ 0) * ind (q u (p.1 + p.2))) (fun _ _ => zero_le) hx)
      refine le_trans ?_ (single_le_sum (f := fun u => ind ((p.1 + p.2) s(x, u) ≠ 0) * ind (q u (p.1 + p.2))) (fun _ _ => zero_le) yL)
      rw [ind_t k0, ind_t (⟨h, hh, r⟩ : q y _), one_mul]
    · rw [ind_f c]; exact zero_le
  refine cov.trans ?_
  rw [← N_sum, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← N_sum, mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨uL, uB⟩ := mem_sdiff.1 hu
  refine (N_rm (M.LH v (hB hv)) (M.LH u uL) fun m => ?_).trans ?_
  · have : pos univ (m + un s(v, u)) ∩ (touch B)ᶜ = pos univ m ∩ (touch B)ᶜ := by
      ext f
      simp only [mem_inter, mem_pos, mem_compl, and_congr_left_iff]
      intro hf
      have : f ≠ s(v, u) := fun h => hf (mem_touch.2 ⟨v, hv, h ▸ Sym2.mem_mk_left _ _⟩)
      simp [this]
    simp only [q, this]
  · refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    rw [← N_hit2 M (hB hv) uL]
    exact N_mono _ _ fun m => ind_mono fun ⟨h, hh, c⟩ => ⟨h, hh, con_mono inter_subset_left c⟩

/-- A set `B` is connected to `H` with at most the bound that it has without conditioning on the cluster of `o`. -/
lemma N_cond (M : Mir K θ L H) {o x : S} (ho : o ∈ L) (hx : x ∈ L) {B : Finset S} (hB : B ⊆ L) (hK : ∀ v ∈ B, ∀ h ∈ H, K s(v, h) = 0) :
    N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o ∧ ∃ y ∈ B, cH H m y)) ≤ N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) * Eh K θ L B := by
  classical
  let F : Finset (Finset S) := {T | ∀ x ∈ T, x ∉ H}
  have dF : ∀ m : Sym2 S → ℕ, cl o m ∈ F ↔ ¬ cH H m o := fun m => by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨fun h ⟨y, hy, c⟩ => h y (mem_cl.2 c) hy, fun h y hy q => h ⟨y, q, mem_cl.1 hy⟩⟩
  have e0 : ∀ m : Sym2 S → ℕ, ind (¬ cH H m o) = ∑ T ∈ F, ind (cl o m = T) := fun m => by
    rw [ind_sum, dF]
  have e1 : ∀ m : Sym2 S → ℕ, ind (¬ cH H m o ∧ ∃ y ∈ B, cH H m y) = ∑ T ∈ F, ind (cl o m = T) * ind (∃ y ∈ B, cH H m y) := fun m => by
    rw [← sum_mul, ← e0, ind_and]
  simp only [e0, e1, ← N_sum]
  rw [sum_mul]
  refine sum_le_sum fun T hT => ?_
  have hT : ∀ x ∈ T, x ∉ H := (mem_filter.1 hT).2
  have nz : ∀ {Ψ : (Sym2 S → ℕ) → ℝ≥0∞}, N K L H (dl o + dl x) 0 (fun m => ind (cl o m = T) * Ψ m) ≠ 0 →
      ∃ n n', src (inh H) n = dl o + dl x ∧ w (Kh K L H) n ≠ 0 ∧ w (Kh K L H) n' ≠ 0 ∧ cl o (n + n') = T ∧ Ψ (n + n') ≠ 0 := fun h => by
    by_contra c
    push Not at c
    refine h ((N_congr (Ψ' := fun _ => 0) fun n n' h1 _ h3 h4 => ?_).trans (by unfold N pr; simp))
    by_cases q : cl o (n + n') = T
    · rw [c n n' h1 h3 h4 q, mul_zero]
    · rw [ind_f q, zero_mul]
  by_cases hz : N K L H (dl o + dl x) 0 (fun m => ind (cl o m = T) * ind (∃ y ∈ B, cH H m y)) = 0
  · rw [hz]; exact zero_le
  obtain ⟨n, n', h1, h2, h3, h4, -⟩ := nz hz
  have nco : ¬ cH H (n + n') o := (dF _).1 (by rw [h4]; exact mem_filter.2 ⟨mem_univ _, hT⟩)
  have oT : o ∈ T := h4 ▸ cl_self o _
  have xT : x ∈ T := h4 ▸ src_link (M.LH x hx) h1 nco
  have TL : T ⊆ L := fun v hv => (mem_union.1 (cl_LH ho h2 h3 (h4.symm ▸ hv))).resolve_right (hT v hv)
  have res_iff : ∀ m, cl o m = T → ∀ y ∈ B, (cH H m y ↔ cH H (res (touch T)ᶜ m) y) := fun m hm y hy => by
    by_cases yT : y ∈ T
    · refine iff_of_false (fun ⟨h, hh, c⟩ => hT h (hm ▸ mem_cl.2 ((mem_cl.1 (hm.symm ▸ yT)).trans c)) hh) fun ⟨h, hh, c⟩ => ?_
      rcases Relation.ReflTransGen.cases_head c with q | ⟨z, e, -⟩
      · exact hT y yT (q ▸ hh)
      · refine mem_pos.1 e ?_
        have : s(y, z) ∉ (touch T)ᶜ := fun q => mem_compl.1 q (mem_touch.2 ⟨y, yT, Sym2.mem_mk_left _ _⟩)
        simp [res, this]
    · exact cH_res hT yT hm
  have f := fac_T (K := K) (L := L) (o := o) hT (A := dl o + dl x) (fun v hv => by
    have a : v ≠ o := fun q => hv (q ▸ oT)
    have b : v ≠ x := fun q => hv (q ▸ xT)
    simp [dl, a, b]) (ψ := fun m => ind (∃ y ∈ B, cH H m y)) fun m hm => by
      congr 1
      exact propext (exists_congr fun y => and_congr_right fun hy => res_iff m hm y hy)
  have k1 := N_kill M TL fun _ => 1
  simp only [mul_one] at k1
  have k2 := N_kill M TL fun m => ind (∃ y ∈ B, cH H m y)
  rw [k1, k2] at f
  have M' := M.kill T
  rw [N_fold M' (A := 0) (B := 0) (C := 0) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => by simp, Z_kl] at f
  have p := Z_pos inc K (RT θ T)
  have t := Z_ne_top inc K (RT θ T) 0
  refine (ENNReal.mul_le_mul_iff_left p t).1 ?_
  rw [f, mul_assoc, mul_comm (Eh K θ L B)]
  refine mul_le_mul_right ((N_hitB M' hB fun v hv h hh => by simp [kl, hK v hv h hh]).trans ?_) _
  unfold Eh
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [Z_kl, mul_left_comm]
  refine mul_le_mul' ?_ (Z_le_cr K _ _)
  unfold kl
  split_ifs <;> simp

lemma ZX {X : Finset S} (hX : ∀ x ∈ X, x ∉ H) (B : S → ZMod 2) (hB : ∀ x ∈ H, B x = 0) :
    Z (inh H) (Kh K L H) (ins X)ᶜ B = Z inc (Kin K (X ∩ L)) ∅ B := by
  rw [← Z_kl]
  have e : kl (Kh K L H) (ins X)ᶜ = Kin K (X ∩ L) := by
    ext1 e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [kl, Kh, Kin, mem_compl, mem_ins, mem_inter, mem_union]
      by_cases a1 : a ∈ X <;> by_cases b1 : b ∈ X
      · simp [a1, b1, hX a a1, hX b b1]
      all_goals simp [a1, b1]
  rw [e]
  unfold Z
  refine tsum_congr fun n => ?_
  by_cases h : w (Kin K (X ∩ L)) n = 0
  · simp [h]
  have z : ∀ x ∈ H, src inc n x = 0 := fun x hx => src_zero fun e he => w_none h (by
    unfold Kin
    exact ite_eq_right fun k => hX x (mem_inter.1 ((mem_filter.1 (show e ∈ ins (X ∩ L) from k)).2 x he)).1 hx)
  have : src (inh H) n = src inc n := by
    ext x; rw [src_inh]; split_ifs with q
    · exact (z x q).symm
    · rfl
  rw [this]

/-- **The random set.**  A probability on sets `X` of sites such that no site of `H` is in `X`, the correlations inside `X`, summed over the sets that contain
`o` and `x`, are at most `⟨σ_o σ_x⟩ - ⟨σ_o σ_θx⟩`, and the additional condition that `X` does not contain a given set `B` gives a factor `Eh B`. -/
theorem refl_set (M : Mir K θ L H) : ∃ p : Finset S → ℝ≥0∞, ∑ X, p X = 1 ∧ (∀ X, p X ≠ 0 → ∀ v ∈ H, v ∉ X) ∧
    (∀ B ⊆ L, (∀ v ∈ B, ∀ h ∈ H, K s(v, h) = 0) → ∑ X with ¬ B ⊆ X, p X ≤ Eh K θ L B) ∧
    (∀ o ∈ L, ∀ x ∈ L, ∑ X with o ∈ X ∧ x ∈ X, p X * cr (Kin K (X ∩ L)) (dl o + dl x) + cr K (dl o + dl (θ x)) ≤ cr K (dl o + dl x)) ∧
    ∀ o ∈ L, ∀ x ∈ L, ∀ B ⊆ L, (∀ v ∈ B, ∀ h ∈ H, K s(v, h) = 0) →
      ∑ X with o ∈ X ∧ x ∈ X ∧ ¬ B ⊆ X, p X * cr (Kin K (X ∩ L)) (dl o + dl x) + cr K (dl o + dl (θ x)) * Eh K θ L B ≤ cr K (dl o + dl x) * Eh K θ L B := by
  classical
  set z := Z inc K ∅ 0 with hz
  have z0 : z ≠ 0 := Z_pos inc K ∅
  have zt : z ≠ ∞ := Z_ne_top inc K ∅ 0
  have N1 : N K L H 0 0 (fun _ => 1) = z := N_fold M (fun _ _ => rfl) (fun _ _ => rfl) fun _ => by simp
  have GH : ∀ {X : Finset S} {A C : S → ZMod 2}, N K L H A C (fun m => ind (GX H m = X)) ≠ 0 → ∀ v ∈ H, v ∉ X := fun {X A C} h v hv q => by
    refine h ?_
    have : (fun m => ind (GX H m = X)) = fun _ => 0 := funext fun m => ind_f fun e => mem_GX.1 (e.symm ▸ q) ⟨v, hv, Relation.ReflTransGen.refl⟩
    rw [this]; unfold N pr; simp
  have sm : ∀ (P : Finset S → Prop) [DecidablePred P] (m : Sym2 S → ℕ), ∑ X with P X, ind (GX H m = X) = ind (P (GX H m)) := fun P _ m => by
    rw [ind_sum]; simp
  have nsub : ∀ (B : Finset S) (m : Sym2 S → ℕ), ¬ B ⊆ GX H m ↔ ∃ y ∈ B, cH H m y := fun B m => by simp [not_subset, mem_GX]
  have one : ∀ o ∈ L, ∀ x ∈ L, ∀ X, o ∈ X → x ∈ X → N K L H 0 0 (fun m => ind (GX H m = X)) / z * cr (Kin K (X ∩ L)) (dl o + dl x)
      = N K L H (dl o + dl x) 0 (fun m => ind (GX H m = X)) * z⁻¹   := fun o ho x hx X h1 h2 => by
    have oH := M.LH o ho
    set A : S → ZMod 2 := dl o + dl x with hA
    have xH := M.LH x hx
    have sA : ∀ v, v ∉ X → A v = 0 := fun v hv => by
      have a : v ≠ o := fun q => hv (q ▸ h1)
      have b : v ≠ x := fun q => hv (q ▸ h2)
      simp [hA, dl, a, b]
    have f := fac_X (K := K) (L := L) (H := H) sA
    by_cases q : ∀ v ∈ X, v ∉ H
    · rw [ZX q 0 fun _ _ => rfl, ZX q A fun v hv => by
        have a : v ≠ o := fun q => oH (q ▸ hv)
        have b : v ≠ x := fun q => xH (q ▸ hv)
        simp [hA, dl, a, b]] at f
      have p := Z_pos inc (Kin K (X ∩ L)) ∅
      have t := Z_ne_top inc (Kin K (X ∩ L)) ∅ 0
      unfold cr
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc _ = (N K L H 0 0 (fun m => ind (GX H m = X)) * Z inc (Kin K (X ∩ L)) ∅ A) * (Z inc (Kin K (X ∩ L)) ∅ 0)⁻¹ * z⁻¹ := by ring
        _ = _ := by rw [← f, mul_assoc (N K L H A 0 _), ENNReal.mul_inv_cancel p t, mul_one]
    · push Not at q
      obtain ⟨v, hv, hH⟩ := q
      have a : ∀ A C, N K L H A C (fun m => ind (GX H m = X)) = 0 := fun A C => by_contra fun q => GH q v hH hv
      rw [a, a]; simp
  have sp : ∀ o ∈ L, ∀ x ∈ L, N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) + Z inc K ∅ (dl o + dl (θ x)) = Z inc K ∅ (dl o + dl x) := fun o ho x hx => by
    have oH := M.LH o ho
    rw [← N_hit2 M ho hx, N_congr (Ψ := fun m => ind (cH H m x)) (Ψ' := fun m => ind (cH H m o)) fun n n' h _ _ _ => by simp only [cH_link oH (M.LH x hx) h], N_add]
    have : (fun m : Sym2 S → ℕ => ind (¬ cH H m o) + ind (cH H m o)) = fun _ => 1 := funext fun m => by
      by_cases q : cH H m o <;> simp [ind, q]
    rw [this]
    refine N_fold M (fun v hv => ?_) (fun _ _ => rfl) fun _ => by simp
    rw [Pi.add_apply, dl_off ho v hv, dl_off hx v hv, add_zero]
  refine ⟨fun X => N K L H 0 0 (fun m => ind (GX H m = X)) / z, ?_, fun X h => GH (A := 0) (C := 0) fun q => h (by beta_reduce; rw [q, ENNReal.zero_div]),
    fun B hB hK => ?_, fun o ho x hx => ?_, fun o ho x hx B hB hK => ?_⟩
  · simp only [div_eq_mul_inv]
    rw [← sum_mul, N_sum]
    have : (fun m : Sym2 S → ℕ => ∑ X, ind (GX H m = X)) = fun _ => 1 := funext fun m => by beta_reduce; rw [ind_sum, ind_t (mem_univ _)]
    rw [this, N1, ENNReal.mul_inv_cancel z0 zt]
  · simp only [div_eq_mul_inv]
    rw [← sum_mul, N_sum]
    simp only [sm, nsub]
    refine (mul_le_mul_left (N_hitB M hB hK) _).trans (le_of_eq ?_)
    unfold Eh cr
    simp only [div_eq_mul_inv, mul_assoc, sum_mul, ← hz]
  · rw [sum_congr rfl fun X hX => one o ho x hx X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2, ← sum_mul, N_sum]
    simp only [sm, mem_GX]
    calc _ ≤ N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) * z⁻¹ + cr K (dl o + dl (θ x)) := by
          gcongr; exact N_mono _ _ fun m => ind_mono fun a => a.1
      _ = (N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) + Z inc K ∅ (dl o + dl (θ x))) * z⁻¹ := by unfold cr; rw [div_eq_mul_inv]; ring
      _ = _ := by rw [sp o ho x hx]; unfold cr; rw [div_eq_mul_inv]
  · rw [sum_congr rfl fun X hX => one o ho x hx X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2.1, ← sum_mul, N_sum]
    simp only [sm, mem_GX, nsub]
    set c := Eh K θ L B with hc
    have core := (N_mono (K := K) (L := L) (H := H) (dl o + dl x) 0 fun m => ind_mono fun (a : ¬ cH H m o ∧ ¬ cH H m x ∧ ∃ y ∈ B, cH H m y) => ⟨a.1, a.2.2⟩).trans (N_cond M ho hx hB hK)
    calc _ ≤ (N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) * c) * z⁻¹ + cr K (dl o + dl (θ x)) * c := by gcongr
      _ = (N K L H (dl o + dl x) 0 (fun m => ind (¬ cH H m o)) + Z inc K ∅ (dl o + dl (θ x))) * z⁻¹ * c := by unfold cr; rw [div_eq_mul_inv]; ring
      _ = _ := by rw [sp o ho x hx]; unfold cr; rw [div_eq_mul_inv]

end law

end DSTriviality.Current
