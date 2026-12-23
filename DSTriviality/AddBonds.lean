module

public import DSTriviality.PhiBond
public import DSTriviality.Lieb

/-!
# The inequality of Simon and Lieb for added bonds

Add couplings `J₂ ≥ 0` to couplings `J₁ ≥ 0`.  Then `⟨φ_x φ_y⟩_{J₁+J₂} ≤ ⟨φ_x φ_y⟩_{J₁} + ∑_{u,v} ⟨φ_x φ_u⟩_{J₁} J₂(u,v) ⟨φ_v φ_y⟩_{J₁+J₂}`.
The old and the new couplings are carried by separate edges `(e, false)` and `(e, true)`.  In a pair of currents, the first on old edges only, either `x` and `y` are
connected by old edges, and the sources can be switched, or a new edge leaves the cluster of `x` in the old edges.
`add_cur` is the statement for currents, `add_ising` for Ising spins, `add_phi` for `φ⁴` (the diagonal of `J₂` is a site term), and `add_inf` for infinite volume.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

section cur
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The ends of a doubled edge. -/
def inb (e : Sym2 S × Bool) : S → ZMod 2 := inc e.1

/-- The couplings on the doubled edges. -/
def K2 (K₁ K₂ : Sym2 S → ℝ≥0) (e : Sym2 S × Bool) : ℝ≥0 := if e.2 then K₂ e.1 else K₁ e.1

/-- The new edges. -/
def nw : Finset (Sym2 S × Bool) := {e | e.2 = true}

lemma mem_nw {e : Sym2 S × Bool} : e ∈ nw ↔ e.2 = true := by simp [nw]

/-- The old edges with a positive number. -/
def olds (m : Sym2 S × Bool → ℕ) : Finset (Sym2 S) := {e | m (e, false) ≠ 0}

lemma mem_olds {m : Sym2 S × Bool → ℕ} {e : Sym2 S} : e ∈ olds m ↔ m (e, false) ≠ 0 := by simp [olds]

variable (K₁ K₂ : Sym2 S → ℝ≥0)

lemma K2_old (e : Sym2 S) : K2 K₁ K₂ (e, false) = K₁ e := by simp [K2]
lemma K2_new (e : Sym2 S) : K2 K₁ K₂ (e, true) = K₂ e := by simp [K2]

lemma isum_all (A : S → ZMod 2) : isum inb (K2 K₁ K₂) ∅ A = isum inc (fun e => K₁ e + K₂ e) ∅ A := by
  unfold isum
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [compl_empty, compl_empty, Fintype.prod_prod_type]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool, K2_old, K2_new, ← Real.exp_add]
  congr 1
  simp only [inb]; push_cast; ring

lemma isum_old (A : S → ZMod 2) : isum inb (K2 K₁ K₂) nw A = isum inc K₁ ∅ A := by
  unfold isum
  refine sum_congr rfl fun s _ => ?_
  congr 1
  have : (nw : Finset (Sym2 S × Bool))ᶜ = (univ : Finset (Sym2 S)).map ⟨fun e => (e, false), fun a b h => (Prod.ext_iff.1 h).1⟩ := by
    ext ⟨e, b⟩
    rw [mem_compl, mem_nw, Finset.mem_map]
    cases b
    · exact ⟨fun _ => ⟨e, mem_univ _, rfl⟩, fun _ h => Bool.noConfusion h⟩
    · exact ⟨fun h => absurd rfl h, fun ⟨a, _, h⟩ => Bool.noConfusion (Prod.ext_iff.1 h).2⟩
  rw [this, prod_map, compl_empty]
  rfl

lemma Zb_all (A : S → ZMod 2) : Z inb (K2 K₁ K₂) ∅ A = Z inc (fun e => K₁ e + K₂ e) ∅ A := by
  rw [(ising_eq _ _ _ _).2, (ising_eq _ _ _ _).2, isum_all]

lemma Zb_old (A : S → ZMod 2) : Z inb (K2 K₁ K₂) nw A = Z inc K₁ ∅ A := by
  rw [(ising_eq _ _ _ _).2, (ising_eq _ _ _ _).2, isum_old]

/-- A connection by old edges gives a subcurrent of old edges. -/
lemma old_cut {m : Sym2 S × Bool → ℕ} {x y : S} (h : con (olds m) x y) : Cut inb nw ∅ (dl x + dl y) m := by
  obtain ⟨T, h1, h2⟩ := con_edges h
  refine ⟨fun e => if e.2 = false ∧ e.1 ∈ T then 1 else 0, fun e => ?_, ?_, fun e he => ?_, by simp⟩
  · dsimp only
    split_ifs with k
    · obtain ⟨e, b⟩ := e
      obtain ⟨rfl, k⟩ := k
      exact Nat.one_le_iff_ne_zero.2 (mem_olds.1 (h1 k))
    · exact Nat.zero_le _
  · rw [← h2]
    unfold src
    rw [Fintype.sum_prod_type]
    simp [inb, ite_smul]
  · have := mem_nw.1 he
    simp [this]

/-- Two sources are connected. -/
lemma all_con {k : Sym2 S × Bool → ℕ} {x y : S} (h : src inb k = dl x + dl y) : con (pos univ fun e => k (e, false) + k (e, true)) x y := by
  refine cut_con (k := fun e => k (e, false) + k (e, true)) (fun _ => le_rfl) ?_
  rw [← h]
  unfold src
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_smul, add_comm]; rfl

/-- A new edge leaves the cluster of `x`. -/
lemma new_edge {m k : Sym2 S × Bool → ℕ} (hk : ∀ e, k e ≤ m e) {x y : S} (h : src inb k = dl x + dl y) (hn : ¬ con (olds m) x y) :
    ∃ u v, con (olds m) x u ∧ k (s(u, v), true) ≠ 0 := by
  by_contra hc
  push Not at hc
  have P : ∀ v, con (pos univ fun e => k (e, false) + k (e, true)) x v → con (olds m) x v := fun v hv => by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ e ih =>
      have q := (mem_filter.1 e).2
      have z := hc b c ih
      refine ih.tail (mem_olds.2 ?_)
      have := hk (s(b, c), false)
      dsimp only at q
      omega
  exact hn (P y (all_con h))

/-- Removing one unit. -/
lemma rmb (K : Sym2 S × Bool → ℝ≥0) (e : Sym2 S × Bool) (φ : (Sym2 S × Bool → ℕ) → ℝ≥0∞) :
    ∑' n, (if n e ≠ 0 then w K n * φ n else 0) ≤ K e * ∑' n, w K n * φ (n + Pi.single e 1) := by
  have inj : Function.Injective fun n : Sym2 S × Bool → ℕ => n + Pi.single e 1 := add_left_injective _
  rw [← inj.tsum_eq fun n hn => ?_, ← ENNReal.tsum_mul_left]
  · refine tsum_le_tsum fun n => ?_
    refine (ite_le_sup _ _ _).trans (sup_le ?_ zero_le)
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    unfold w
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← mul_prod_erase univ _ (mem_univ e),
      ← mul_prod_erase univ (fun e => K e ^ n e / (n e).factorial) (mem_univ e), ← mul_assoc]
    refine mul_le_mul' ?_ (prod_congr rfl fun f hf => ?_).le
    · simp only [Pi.add_apply, Pi.single_eq_same]
      rw [← mul_div_assoc, ← pow_succ']
      gcongr
      exact (n e).le_succ
    · simp [ne_of_mem_erase hf]
  · have h : n e ≠ 0 := by by_contra h; simp [h] at hn
    refine ⟨n - Pi.single e 1, ?_⟩
    ext f
    by_cases hf : f = e
    · subst hf; simp; omega
    · simp [hf]

lemma rmb_snd (K : Sym2 S × Bool → ℝ≥0) (e : Sym2 S × Bool) (Ψ : (Sym2 S × Bool → ℕ) → (Sym2 S × Bool → ℕ) → ℝ≥0∞) :
    ∑' p : (Sym2 S × Bool → ℕ) × (Sym2 S × Bool → ℕ), (if p.2 e ≠ 0 then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0)
      ≤ K e * ∑' p : (Sym2 S × Bool → ℕ) × (Sym2 S × Bool → ℕ), w K p.1 * w K p.2 * Ψ p.1 (p.2 + Pi.single e 1) := by
  rw [tsum_prod', tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have := rmb K e fun n' => w K n * Ψ n n'
  simpa only [mul_assoc, mul_left_comm (w K n)] using this

/-- **Added bonds, for currents.** -/
theorem add_cur (x y : S) :
    Z inc K₁ ∅ 0 * Z inc (fun e => K₁ e + K₂ e) ∅ (dl x + dl y)
      ≤ Z inc K₁ ∅ (dl x + dl y) * Z inc (fun e => K₁ e + K₂ e) ∅ 0
        + ∑ u, ∑ v, K₂ s(u, v) * (Z inc K₁ ∅ (dl x + dl u) * Z inc (fun e => K₁ e + K₂ e) ∅ (dl v + dl y)) := by
  classical
  simp only [← Zb_all K₁ K₂, ← Zb_old K₁ K₂]
  set K := K2 K₁ K₂ with hK
  set R := (nw : Finset (Sym2 S × Bool)) with hR
  set c : (Sym2 S × Bool → ℕ) → S → ℝ≥0∞ := fun m u => if con (olds m) x u then 1 else 0 with hc
  have cover : pr inb K 0 (dl x + dl y) (fun n _ => off R n)
      ≤ pr inb K 0 (dl x + dl y) (fun n n' => off R n * c (n + n') y)
        + ∑ u, ∑ v, pr inb K 0 (dl x + dl y) (fun n n' => (if n' (s(u, v), true) ≠ 0 then 1 else 0) * (off R n * c (n + n') u)) := by
    unfold pr
    simp only [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← mul_sum, ← tsum_add, ← mul_add]
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    by_cases hs : src inb p.1 = 0 ∧ src inb p.2 = dl x + dl y
    · rw [ite_eq_left hs]
      refine mul_le_mul_right ?_ _
      by_cases h : con (olds (p.1 + p.2)) x y
      · refine le_trans ?_ le_self_add
        simp [hc, h]
      · obtain ⟨u, v, h1, h2⟩ := new_edge (m := p.1 + p.2) (k := p.2) (fun e => Nat.le_add_left _ _) hs.2 h
        have one : off R p.1 = (if p.2 (s(u, v), true) ≠ 0 then 1 else 0) * (off R p.1 * c (p.1 + p.2) u) := by simp [hc, h1, h2]
        refine le_trans (one.le.trans ?_) le_add_self
        exact (single_le_sum (f := fun v => (if p.2 (s(u, v), true) ≠ 0 then (1 : ℝ≥0∞) else 0) * (off R p.1 * c (p.1 + p.2) u)) (fun _ _ => zero_le) (mem_univ v)).trans
          (single_le_sum (f := fun u => ∑ v, (if p.2 (s(u, v), true) ≠ 0 then (1 : ℝ≥0∞) else 0) * (off R p.1 * c (p.1 + p.2) u)) (fun _ _ => zero_le) (mem_univ u))
    · simp [hs]
  -- switching on the old edges
  have sw : ∀ (C : S → ZMod 2) (u : S), pr inb K 0 C (fun n n' => off R n * c (n + n') u) ≤ Z inb K R (dl x + dl u) * Z inb K ∅ (C + (dl x + dl u)) := fun C u => by
    have s := switch_depleted inb K R 0 C (dl x + dl u) fun _ => 1
    simp only [mul_one, zero_add] at s
    calc _ ≤ pr inb K 0 C (fun n n' => off R n * if Cut inb R ∅ (dl x + dl u) (n + n') then 1 else 0) := by
          refine pr_mono inb K _ _ fun n n' => mul_le_mul_right ?_ _
          simp only [hc]
          by_cases h : con (olds (n + n')) x u
          · rw [ite_eq_left h, ite_eq_left (old_cut h)]
          · rw [ite_eq_right h]; exact zero_le
      _ = _ := s
      _ ≤ pr inb K (dl x + dl u) (C + (dl x + dl u)) (fun n _ => off R n) := pr_mono inb K _ _ fun n n' => by split_ifs <;> simp
      _ = _ := pr_off inb K R _ _
  rw [← pr_off]
  refine cover.trans (add_le_add ((sw _ y).trans_eq (by rw [two])) (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_))
  -- remove one unit from the new edge `uv`
  set e : Sym2 S × Bool := (s(u, v), true) with he
  have r := rmb_snd K e fun n n' => (if src inb n = 0 ∧ src inb n' = dl x + dl y then 1 else 0) * (off R n * c (n + n') u)
  have e1 : pr inb K 0 (dl x + dl y) (fun n n' => (if n' e ≠ 0 then 1 else 0) * (off R n * c (n + n') u))
      = ∑' p : (Sym2 S × Bool → ℕ) × (Sym2 S × Bool → ℕ), (if p.2 e ≠ 0 then w K p.1 * w K p.2 * ((if src inb p.1 = 0 ∧ src inb p.2 = dl x + dl y then 1 else 0) * (off R p.1 * c (p.1 + p.2) u)) else 0) := by
    unfold pr
    refine tsum_congr fun p => ?_
    dsimp only
    by_cases h : p.2 e ≠ 0
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero, mul_zero]
  rw [e1]
  have Ke : K e = K₂ s(u, v) := K2_new K₁ K₂ _
  rw [Ke] at r
  refine r.trans (mul_le_mul_right ?_ _)
  have pe : ∀ m : Sym2 S × Bool → ℕ, c (m + Pi.single e 1) u = c m u := fun m => by
    have : olds (m + Pi.single e 1) = olds m := by
      ext f
      have : ((f, false) : Sym2 S × Bool) ≠ e := by simp [he]
      simp [mem_olds, this]
    simp only [hc, this]
  have ss : ∀ n : Sym2 S × Bool → ℕ, src inb (n + Pi.single e 1) = src inb n + (dl u + dl v) := fun n => by
    rw [src_add]
    congr 1
    unfold src
    rw [sum_eq_single e (fun f _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]
    rfl
  have e2 : ∑' p : (Sym2 S × Bool → ℕ) × (Sym2 S × Bool → ℕ), w K p.1 * w K p.2 * ((if src inb p.1 = 0 ∧ src inb (p.2 + Pi.single e 1) = dl x + dl y then 1 else 0) * (off R p.1 * c (p.1 + (p.2 + Pi.single e 1)) u))
      = pr inb K 0 (dl x + dl y + (dl u + dl v)) (fun n n' => off R n * c (n + n') u) := by
    unfold pr
    refine tsum_congr fun p => ?_
    have i : src inb (p.2 + Pi.single e 1) = dl x + dl y ↔ src inb p.2 = dl x + dl y + (dl u + dl v) := by rw [ss, mv]
    simp only [i, ← add_assoc p.1, pe]
  rw [e2]
  have a1 : (dl x + dl y + (dl u + dl v) + (dl x + dl u) : S → ZMod 2) = dl v + dl y := by
    have : (dl x + dl y + (dl u + dl v) + (dl x + dl u) : S → ZMod 2) = (dl x + dl x) + (dl u + dl u) + (dl v + dl y) := by abel
    rw [this, two, two, zero_add, zero_add]
  exact (sw _ u).trans_eq (by rw [a1])

/-- The same for correlations. -/
theorem add_cr (x y : S) :
    cr (fun e => K₁ e + K₂ e) (dl x + dl y)
      ≤ cr K₁ (dl x + dl y) + ∑ u, ∑ v, K₂ s(u, v) * (cr K₁ (dl x + dl u) * cr (fun e => K₁ e + K₂ e) (dl v + dl y)) := by
  have h := add_cur K₁ K₂ x y
  set K := fun e => K₁ e + K₂ e
  have p := Z_pos inc K₁ ∅
  have t := Z_ne_top inc K₁ ∅ 0
  have p' := Z_pos inc K ∅
  have t' := Z_ne_top inc K ∅ 0
  have c := ENNReal.mul_inv_cancel p t
  have c' := ENNReal.mul_inv_cancel p' t'
  have m := mul_le_mul_left h ((Z inc K₁ ∅ 0)⁻¹ * (Z inc K ∅ 0)⁻¹)
  unfold cr
  simp only [div_eq_mul_inv]
  calc _ = (Z inc K₁ ∅ 0 * (Z inc K₁ ∅ 0)⁻¹) * (Z inc K ∅ (dl x + dl y) * (Z inc K ∅ 0)⁻¹) := by rw [c, one_mul]
    _ = Z inc K₁ ∅ 0 * Z inc K ∅ (dl x + dl y) * ((Z inc K₁ ∅ 0)⁻¹ * (Z inc K ∅ 0)⁻¹) := by ring
    _ ≤ _ := m
    _ = Z inc K₁ ∅ (dl x + dl y) * (Z inc K₁ ∅ 0)⁻¹ * (Z inc K ∅ 0 * (Z inc K ∅ 0)⁻¹) + _ := by rw [add_mul]; congr 1; ring
    _ = _ := by
      rw [c', mul_one, sum_mul]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun v _ => by ring

end cur

end DSTriviality.Current

namespace DSTriviality.GS

open Current
open Spin (Law ising ising_law Tm)
open PhiFour (nsq pair)

/-- **Added bonds, for Ising spins.** -/
theorem add_ising {S : Type*} [Fintype S] [DecidableEq S] (K₁ K₂ : Sym2 S → ℝ≥0) (h₁ : ∀ p, K₁ s(p, p) = 0) (h₂ : ∀ p, K₂ s(p, p) = 0) (x y : S) :
    Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) x y
      ≤ Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x y
        + ∑ u, ∑ v, Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x u * K₂ s(u, v) * Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) v y := by
  have L := ising_law 1
  have e : ∀ (K : Sym2 S → ℝ≥0), (∀ p, K s(p, p) = 0) → ∀ a b, cr K (dl a + dl b) = ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) a b) := fun K hK a b =>
    cr_ising K hK _ (f := fun φ => φ a * φ b) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]
  have g1 : ∀ a b, 0 ≤ Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) a b := fun a b => Spin.G_nonneg L (fun _ _ => NNReal.coe_nonneg _) a b
  have g2 : ∀ a b, 0 ≤ Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) a b := fun a b => Spin.G_nonneg L (fun _ _ => by positivity) a b
  have k := add_cr K₁ K₂ x y
  rw [e _ (fun p => by simp [h₁, h₂])] at k
  simp only [e K₁ h₁, e (fun e => K₁ e + K₂ e) (fun p => by simp [h₁, h₂]), NNReal.coe_add] at k
  have q : ∀ u v, (K₂ s(u, v) : ℝ≥0∞) * (ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x u) * ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) v y))
      = ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x u * K₂ s(u, v) * Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) v y) := fun u v => by
    rw [ENNReal.ofReal_mul (mul_nonneg (g1 _ _) (NNReal.coe_nonneg _)), ENNReal.ofReal_mul (g1 _ _), ENNReal.ofReal_coe_nnreal]; ring
  have p : ∀ u v, 0 ≤ Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x u * K₂ s(u, v) * Spin.G (ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) v y := fun u v =>
    mul_nonneg (mul_nonneg (g1 _ _) (NNReal.coe_nonneg _)) (g2 _ _)
  simp only [q] at k
  rw [sum_congr rfl fun u _ => (ENNReal.ofReal_sum_of_nonneg fun v _ => p u v).symm, ← ENNReal.ofReal_sum_of_nonneg fun u _ => sum_nonneg fun v _ => p u v,
    ← ENNReal.ofReal_add (g1 _ _) (sum_nonneg fun u _ => sum_nonneg fun v _ => p u v),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (g1 _ _) (sum_nonneg fun u _ => sum_nonneg fun v _ => p u v))] at k
  exact k

variable {V : Type} [Fintype V] [DecidableEq V]

theorem add_blk (θ Q : ℝ≥0) (b : ℕ) (J₁ J₂ : V → V → ℝ≥0) (s₁ : ∀ u v, J₁ u v = J₁ v u) (s₂ : ∀ u v, J₂ u v = J₂ v u) (x y : V) :
    Spin.G (blk θ Q b) (fun u v => ((J₁ u v + J₂ u v : ℝ≥0) : ℝ)) x y
      ≤ Spin.G (blk θ Q b) (fun u v => (J₁ u v : ℝ)) x y
        + ∑ u, ∑ v, Spin.G (blk θ Q b) (fun u v => (J₁ u v : ℝ)) x u * J₂ u v * Spin.G (blk θ Q b) (fun u v => ((J₁ u v + J₂ u v : ℝ≥0) : ℝ)) v y := by
  have L := ising_law 1
  have s : ∀ u v, J₁ u v + J₂ u v = J₁ v u + J₂ v u := fun u v => by rw [s₁, s₂]
  have eK : ∀ p q, (KB θ Q (fun u v => J₁ u v + J₂ u v) s b s(p, q) : ℝ) = KB θ Q J₁ s₁ b s(p, q) + KB 0 Q J₂ s₂ b s(p, q) := fun p q => by
    rw [KB_mk, KB_mk, KB_mk]
    by_cases h : p.1 = q.1 ∧ p.2 = q.2
    · simp [h]
    · simp only [h, ite_false]; split_ifs <;> push_cast <;> ring
  have one := fun i j => add_ising (KB θ Q J₁ s₁ b) (KB 0 Q J₂ s₂ b) KB_diag KB_diag (x, i) (y, j)
  simp only [G_blk s₁, G_blk (J := fun u v => J₁ u v + J₂ u v) s, eK]
  set F := Spin.G (ising 1) (fun p q : V × Fin b => (KB θ Q J₁ s₁ b s(p, q) : ℝ)) with hF
  set H := Spin.G (ising 1) (fun p q : V × Fin b => (KB θ Q J₁ s₁ b s(p, q) : ℝ) + KB 0 Q J₂ s₂ b s(p, q)) with hH
  have F0 : ∀ p q, 0 ≤ F p q := fun p q => Spin.G_nonneg L (fun _ _ => NNReal.coe_nonneg _) p q
  have H0 : ∀ p q, 0 ≤ H p q := fun p q => Spin.G_nonneg L (fun _ _ => by positivity) p q
  have kj : ∀ p q, (KB 0 Q J₂ s₂ b s(p, q) : ℝ) ≤ J₂ p.1 q.1 * Q ^ 2 := fun p q => by
    rw [KB_mk]; split_ifs <;> push_cast <;> first | positivity | (rw [zero_add])
  have two : ∀ i j, H (x, i) (y, j) ≤ F (x, i) (y, j) + ∑ u, ∑ v, (J₂ u v * (Q : ℝ) ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)) := fun i j => by
    refine (one i j).trans (add_le_add le_rfl ?_)
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun u _ => ?_
    calc _ ≤ ∑ k, ∑ q : V × Fin b, F (x, i) (u, k) * (J₂ u q.1 * (Q : ℝ) ^ 2) * H q (y, j) :=
          sum_le_sum fun k _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kj _ _) (F0 _ _)) (H0 _ _)
      _ = _ := by
          simp only [Fintype.sum_prod_type]
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun l _ => by ring
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (two i j) (by positivity)).trans_eq ?_
  simp only [mul_add, sum_add_distrib]
  congr 1
  simp only [mul_sum (s := (univ : Finset V))]
  simp only [sum_comm (s := (univ : Finset (Fin b))) (t := (univ : Finset V))]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have f1 : ∑ i, ∑ k, (Q : ℝ) ^ 2 * F (x, i) (u, k) = Q ^ 2 * ∑ i, ∑ k, F (x, i) (u, k) := by simp only [mul_sum]
  have f2 : ∑ l, ∑ j, (Q : ℝ) ^ 2 * H (v, l) (y, j) = Q ^ 2 * ∑ j, ∑ l, H (v, l) (y, j) := by rw [sum_comm]; simp only [mul_sum]
  rw [f1, f2]
  have : ∀ i j, (Q : ℝ) ^ 2 * (((J₂ u v : ℝ) * Q ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)))
      = ((Q : ℝ) ^ 2 * J₂ u v * Q ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)) := fun i j => by ring
  simp only [this, ← mul_sum, ← sum_mul]
  ring

/-- **Added bonds, for `φ⁴`.**  The diagonal of `J₂` is a site term. -/
theorem add_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) (J₁ J₂ : V → V → ℝ≥0) (s₁ : ∀ u v, J₁ u v = J₁ v u) (s₂ : ∀ u v, J₂ u v = J₂ v u) (x y : V) :
    Spin.G (nphi l mu) (fun u v => ((J₁ u v + J₂ u v : ℝ≥0) : ℝ)) x y
      ≤ Spin.G (nphi l mu) (fun u v => (J₁ u v : ℝ)) x y
        + ∑ u, ∑ v, Spin.G (nphi l mu) (fun u v => (J₁ u v : ℝ)) x u * J₂ u v * Spin.G (nphi l mu) (fun u v => ((J₁ u v + J₂ u v : ℝ≥0) : ℝ)) v y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos (mu * al l ^ 2))
  have lim : ∀ (J : V → V → ℝ≥0) a b, Tendsto (fun k => Spin.G (bl l mu k) (fun u v => (J u v : ℝ)) a b) atTop (𝓝 (Spin.G (nphi l mu) (fun u v => (J u v : ℝ)) a b)) := fun J a b =>
    ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
  refine le_of_tendsto_of_tendsto (lim (fun u v => J₁ u v + J₂ u v) x y)
    ((lim J₁ x y).add (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ((lim J₁ x u).mul_const _).mul (lim (fun u v => J₁ u v + J₂ u v) v y))) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hp := hN k hk
  exact add_blk ⟨th (mu * al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨al l / be k ^ 3, div_nonneg (al_pos hl).le (pow_pos hp.1 _).le⟩ k J₁ J₂ s₁ s₂ x y

/-! ### Infinite volume -/

open Spin (gInf gV)

/-- The inequality in every finite set gives it in infinite volume. -/
theorem add_inf {ρ : Measure ℝ} (L : Law ρ) {K₀ K : Z4 → Z4 → ℝ} (h0 : ∀ x y, 0 ≤ K₀ x y) (h : ∀ x y, K₀ x y ≤ K x y)
    (fin : ∀ (V : Finset Z4) (x y : V), Spin.G ρ (fun u v : V => K u v) x y
      ≤ Spin.G ρ (fun u v : V => K₀ u v) x y + ∑ u : V, ∑ v : V, Spin.G ρ (fun u v : V => K₀ u v) x u * (K u v - K₀ u v) * Spin.G ρ (fun u v : V => K u v) v y)
    (x y : Z4) : gInf ρ K x y ≤ gInf ρ K₀ x y + ∑' u, ∑' v, gInf ρ K₀ x u * ENNReal.ofReal (K u v - K₀ u v) * gInf ρ K v y := by
  have hK : ∀ x y, 0 ≤ K x y := fun x y => (h0 x y).trans (h x y)
  refine iSup_le fun V => ?_
  by_cases hx : x ∈ V ∧ y ∈ V
  · have up : ∀ (K : Z4 → Z4 → ℝ) (u v : V), ENNReal.ofReal (Spin.G ρ (fun u v : V => K u v) u v) ≤ gInf ρ K u v := fun K u v => by
      refine le_trans (le_of_eq ?_) (le_iSup (fun V => ENNReal.ofReal (gV ρ K V u v)) V)
      unfold gV
      rw [dite_eq_left ⟨u.2, v.2⟩]
    have g0 : ∀ u v : V, 0 ≤ Spin.G ρ (fun u v : V => K₀ u v) u v := fun u v => Spin.G_nonneg L (fun _ _ => h0 _ _) _ _
    have g1 : ∀ u v : V, 0 ≤ Spin.G ρ (fun u v : V => K u v) u v := fun u v => Spin.G_nonneg L (fun _ _ => hK _ _) _ _
    have p : ∀ u v : V, 0 ≤ Spin.G ρ (fun u v : V => K₀ u v) ⟨x, hx.1⟩ u * (K u v - K₀ u v) * Spin.G ρ (fun u v : V => K u v) v ⟨y, hx.2⟩ := fun u v =>
      mul_nonneg (mul_nonneg (g0 _ _) (sub_nonneg.2 (h _ _))) (g1 _ _)
    unfold gV
    rw [dite_eq_left hx]
    refine (ENNReal.ofReal_le_ofReal (fin V ⟨x, hx.1⟩ ⟨y, hx.2⟩)).trans ?_
    rw [ENNReal.ofReal_add (g0 _ _) (sum_nonneg fun u _ => sum_nonneg fun v _ => p u v)]
    refine add_le_add (up K₀ _ _) ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => sum_nonneg fun v _ => p u v]
    refine le_trans (sum_le_sum fun u _ => ?_) ((sum_coe_sort V fun u => ∑' v, gInf ρ K₀ x u * ENNReal.ofReal (K u v - K₀ u v) * gInf ρ K v y).trans_le (_root_.sum_le_tsum V))
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => p u v]
    refine le_trans (sum_le_sum fun v _ => ?_) ((sum_coe_sort V fun v => gInf ρ K₀ x u * ENNReal.ofReal (K u v - K₀ u v) * gInf ρ K v y).trans_le (_root_.sum_le_tsum V))
    rw [ENNReal.ofReal_mul (mul_nonneg (g0 _ _) (sub_nonneg.2 (h _ _))), ENNReal.ofReal_mul (g0 _ _)]
    exact mul_le_mul' (mul_le_mul' (up K₀ _ _) le_rfl) (up K _ _)
  · unfold gV; rw [dite_eq_right hx]; simp

end DSTriviality.GS
