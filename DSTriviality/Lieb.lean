import DSTriviality.PhiBlock

/-!
# The inequality of Simon and Lieb

For `x ∈ A`, `y ∉ A`: `⟨φ_x φ_y⟩ ≤ ∑_{u ∈ A, v ∉ A} ⟨φ_x φ_u⟩_A J_uv ⟨φ_v φ_y⟩`, where `⟨·⟩_A` is the model with the couplings inside `A` only
(Aizenman and Duminil-Copin, Lemma 5.7, in the form of Lieb).  `lieb_cur` is the statement for currents, `lieb_ising` for Ising spins and
`lieb_phi` for `φ⁴`, by the construction of Griffiths and Simon.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

section cur
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0) (A : Finset S)

/-- The edges inside `A`. -/
def ins (A : Finset S) : Finset (Sym2 S) := {e | ∀ v ∈ e, v ∈ A}

lemma mem_ins {u v : S} : s(u, v) ∈ ins A ↔ u ∈ A ∧ v ∈ A := by simp [ins]

/-- A path out of `A` has a first edge out of `A`. -/
lemma exit_edge {U : Finset (Sym2 S)} {x y : S} (hx : x ∈ A) (hy : y ∉ A) (h : con U x y) :
    ∃ u ∈ A, ∃ v ∉ A, s(u, v) ∈ U ∧ con (U ∩ ins A) x u := by
  by_contra hn
  have P : ∀ v, con U x v → v ∈ A ∧ con (U ∩ ins A) x v := by
    intro v hv
    induction hv with
    | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
    | @tail b c _ e ih =>
      by_cases k : c ∈ A
      · exact ⟨k, ih.2.tail (mem_inter.2 ⟨e, (mem_ins A).2 ⟨ih.1, k⟩⟩)⟩
      · exact absurd ⟨b, ih.1, c, k, e, ih.2⟩ hn
  exact hy (P y h).1

/-- **The inequality of Simon and Lieb for currents.** -/
theorem lieb_cur {x y : S} (hx : x ∈ A) (hy : y ∉ A) :
    Z inc K (ins A)ᶜ 0 * Z inc K ∅ (dl x + dl y)
      ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, K s(u, v) * (Z inc K (ins A)ᶜ (dl x + dl u) * Z inc K ∅ (dl v + dl y)) := by
  classical
  set R := (ins A)ᶜ with hR
  have hRH : ∀ e ∈ R, e ∉ ins A := fun e he => mem_compl.1 he
  set c : (Sym2 S → ℕ) → S → ℝ≥0∞ := fun m u => if con (pos (ins A) m) x u then 1 else 0 with hc
  -- the event that the edge `uv` is used
  have cover : pr inc K 0 (dl x + dl y) (fun n _ => off R n)
      ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, pr inc K 0 (dl x + dl y) (fun n n' => (if n' s(u, v) ≠ 0 then 1 else 0) * (off R n * c (n + n') u)) := by
    unfold pr
    simp only [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← mul_sum]
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    by_cases hs : src inc p.1 = 0 ∧ src inc p.2 = dl x + dl y
    · rw [ite_eq_left hs]
      refine mul_le_mul_right ?_ _
      by_cases ho : ∀ e ∈ R, p.1 e = 0
      · have cn : con (pos univ p.2) x y := cut_con (k := p.2) (fun _ => le_rfl) hs.2
        obtain ⟨u, hu, v, hv, he, hcon⟩ := exit_edge A hx hy cn
        have h1 : p.2 s(u, v) ≠ 0 := (mem_filter.1 he).2
        have h2 : con (pos (ins A) (p.1 + p.2)) x u := con_mono (fun e he => by
          obtain ⟨a, b⟩ := mem_inter.1 he
          exact mem_filter.2 ⟨b, by have := (mem_filter.1 a).2; simp only [Pi.add_apply]; omega⟩) hcon
        have one : off R p.1 = (if p.2 s(u, v) ≠ 0 then 1 else 0) * (off R p.1 * c (p.1 + p.2) u) := by simp [hc, h1, h2]
        refine one.le.trans ?_
        exact (single_le_sum (f := fun v => (if p.2 s(u, v) ≠ 0 then (1 : ℝ≥0∞) else 0) * (off R p.1 * c (p.1 + p.2) u)) (fun _ _ => zero_le) (mem_compl.2 hv)).trans
          (single_le_sum (f := fun u => ∑ v ∈ Aᶜ, (if p.2 s(u, v) ≠ 0 then (1 : ℝ≥0∞) else 0) * (off R p.1 * c (p.1 + p.2) u)) (fun _ _ => zero_le) hu)
      · simp [off, ho]
    · simp [hs]
  rw [mul_comm, mul_comm (Z inc K ∅ _), ← pr_off]
  refine cover.trans (sum_le_sum fun u hu => sum_le_sum fun v hv => ?_)
  have hv' := mem_compl.1 hv
  have ne : s(u, v) ∉ ins A := fun h => hv' ((mem_ins A).1 h).2
  -- remove one unit from `uv`
  have r := rm_snd K s(u, v) fun n n' => (if src inc n = 0 ∧ src inc n' = dl x + dl y then 1 else 0) * (off R n * c (n + n') u)
  have e1 : pr inc K 0 (dl x + dl y) (fun n n' => (if n' s(u, v) ≠ 0 then 1 else 0) * (off R n * c (n + n') u))
      = ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), (if p.2 s(u, v) ≠ 0 then w K p.1 * w K p.2 * ((if src inc p.1 = 0 ∧ src inc p.2 = dl x + dl y then 1 else 0) * (off R p.1 * c (p.1 + p.2) u)) else 0) := by
    unfold pr
    refine tsum_congr fun p => ?_
    dsimp only
    by_cases h : p.2 s(u, v) ≠ 0
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero, mul_zero]
  rw [e1]
  refine r.trans (mul_le_mul_right ?_ _)
  have pe : ∀ m : Sym2 S → ℕ, c (m + un s(u, v)) u = c m u := fun m => by
    have : pos (ins A) (m + un s(u, v)) = pos (ins A) m := by
      ext f
      simp only [pos, mem_filter, and_congr_right_iff]
      intro hf
      have : f ≠ s(u, v) := fun h => ne (h ▸ hf)
      simp [this]
    simp only [hc, this]
  have e2 : ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * ((if src inc p.1 = 0 ∧ src inc (p.2 + un s(u, v)) = dl x + dl y then 1 else 0) * (off R p.1 * c (p.1 + (p.2 + un s(u, v))) u))
      = pr inc K 0 (dl x + dl y + (dl u + dl v)) (fun n n' => off R n * c (n + n') u) := by
    unfold pr
    refine tsum_congr fun p => ?_
    have i : src inc (p.2 + un s(u, v)) = dl x + dl y ↔ src inc p.2 = dl x + dl y + (dl u + dl v) := by rw [src_single, inc_mk, mv]
    simp only [i, ← add_assoc p.1, pe]
  rw [e2]
  have sw := switch_depleted inc K R 0 (dl x + dl y + (dl u + dl v)) (dl x + dl u) fun _ => 1
  have a1 : (dl x + dl y + (dl u + dl v) + (dl x + dl u) : S → ZMod 2) = dl v + dl y := by
    have : (dl x + dl y + (dl u + dl v) + (dl x + dl u) : S → ZMod 2) = (dl x + dl x) + (dl u + dl u) + (dl v + dl y) := by abel
    rw [this, two, two, zero_add, zero_add]
  rw [a1, zero_add] at sw
  simp only [mul_one] at sw
  calc _ ≤ pr inc K 0 (dl x + dl y + (dl u + dl v)) (fun n n' => off R n * if Cut inc R ∅ (dl x + dl u) (n + n') then 1 else 0) := by
        refine pr_mono inc K _ _ fun n n' => mul_le_mul_right ?_ _
        simp only [hc]
        by_cases h : con (pos (ins A) (n + n')) x u
        · rw [ite_eq_left h, ite_eq_left (con_cut hRH h)]
        · rw [ite_eq_right h]; exact zero_le
    _ = _ := sw
    _ ≤ pr inc K (dl x + dl u) (dl v + dl y) (fun n _ => off R n) := pr_mono inc K _ _ fun n n' => by split_ifs <;> simp
    _ = _ := pr_off inc K R _ _

/-- The couplings inside `A`. -/
def Kin (e : Sym2 S) : ℝ≥0 := if e ∈ ins A then K e else 0

lemma Z_kin (B : S → ZMod 2) : Z inc K (ins A)ᶜ B = Z inc (Kin K A) ∅ B := by
  unfold Z
  refine tsum_congr fun n => ?_
  by_cases hB : src inc n = B
  · by_cases h : ∀ e ∈ (ins A)ᶜ, n e = 0
    · have : w K n = w (Kin K A) n := by
        unfold w
        congr 1
        refine prod_congr rfl fun e _ => ?_
        by_cases k : e ∈ ins A
        · simp [Kin, k]
        · simp [Kin, k, h e (mem_compl.2 k)]
      rw [ite_eq_left ⟨h, hB⟩, ite_eq_left ⟨by simp, hB⟩, this]
    · have : w (Kin K A) n = 0 := by
        push Not at h
        obtain ⟨e, he, h⟩ := h
        unfold w
        rw [ENNReal.coe_eq_zero]
        exact prod_eq_zero (mem_univ e) (by simp [Kin, mem_compl.1 he, h])
      rw [ite_eq_right fun k => h k.1, this, ite_self]
  · simp [hB]

/-- The same for correlations. -/
theorem lieb_cr {x y : S} (hx : x ∈ A) (hy : y ∉ A) :
    cr K (dl x + dl y) ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, K s(u, v) * (cr (Kin K A) (dl x + dl u) * cr K (dl v + dl y)) := by
  have h := lieb_cur K A hx hy
  have p := Z_pos inc (Kin K A) ∅
  have t := Z_ne_top inc (Kin K A) ∅ 0
  simp only [Z_kin] at h
  unfold cr
  refine ENNReal.div_le_of_le_mul ?_
  refine (ENNReal.mul_le_mul_iff_right p t).1 (h.trans (le_of_eq ?_))
  have p' := Z_pos inc K ∅
  have t' := Z_ne_top inc K ∅ 0
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  calc _ = (K s(u, v) : ℝ≥0∞) * (Z inc (Kin K A) ∅ (dl x + dl u) * (Z inc (Kin K A) ∅ 0 * (Z inc (Kin K A) ∅ 0)⁻¹)) * (Z inc K ∅ (dl v + dl y) * (Z inc K ∅ 0 * (Z inc K ∅ 0)⁻¹)) := by
        rw [ENNReal.mul_inv_cancel p t, ENNReal.mul_inv_cancel p' t', mul_one, mul_one, mul_assoc]
    _ = _ := by simp only [div_eq_mul_inv]; ring

end cur

end DSTriviality.Current

namespace DSTriviality.GS

open Current
open Spin (Law ising ising_law Tm)
open PhiFour (nsq pair)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The couplings inside `A`. -/
def Jin (J : V → V → ℝ≥0) (A : Finset V) (u v : V) : ℝ≥0 := if u ∈ A ∧ v ∈ A then J u v else 0

/-- The inequality of Simon and Lieb for the single-site law `ρ`. -/
def LiebLaw (ρ : Measure ℝ) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ≥0) (_ : ∀ u v, J u v = J v u) (_ : ∀ u, J u u = 0) (A : Finset V) {x y : V}
  (_ : x ∈ A) (_ : y ∉ A), Spin.G ρ (fun u v => (J u v : ℝ)) x y
    ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, Spin.G ρ (fun u v => (Jin J A u v : ℝ)) x u * J u v * Spin.G ρ (fun u v => (J u v : ℝ)) v y

/-- For Ising spins, with couplings `K'` that are at least those inside `A`. -/
lemma lieb_K {S : Type*} [Fintype S] [DecidableEq S] (K K' : Sym2 S → ℝ≥0) (hK : ∀ p, K s(p, p) = 0) (A : Finset S) (h : ∀ u ∈ A, ∀ v ∈ A, K s(u, v) ≤ K' s(u, v))
    {x y : S} (hx : x ∈ A) (hy : y ∉ A) :
    Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) x y
      ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, (K s(u, v) : ℝ) * (Spin.G (ising 1) (fun p q => (K' s(p, q) : ℝ)) x u * Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) v y) := by
  have L := ising_law 1
  have e : ∀ (K : Sym2 S → ℝ≥0), (∀ p, K s(p, p) = 0) → ∀ a b, cr K (dl a + dl b) = ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) a b) := fun K hK a b =>
    cr_ising K hK _ (f := fun φ => φ a * φ b) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]
  have kd : ∀ p, Kin K A s(p, p) = 0 := fun p => by unfold Kin; split_ifs; exacts [hK p, rfl]
  have g0 : ∀ (K : Sym2 S → ℝ≥0) a b, 0 ≤ Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) a b := fun K a b => Spin.G_nonneg L (fun _ _ => NNReal.coe_nonneg _) a b
  have k := lieb_cr K A hx hy
  simp only [e K hK, e (Kin K A) kd] at k
  have r : ∀ u ∈ A, ∀ v ∈ Aᶜ, (K s(u, v) : ℝ≥0∞) * (ENNReal.ofReal (Spin.G (ising 1) (fun p q => (Kin K A s(p, q) : ℝ)) x u) * ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) v y))
      = ENNReal.ofReal ((K s(u, v) : ℝ) * (Spin.G (ising 1) (fun p q => (Kin K A s(p, q) : ℝ)) x u * Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) v y)) := fun u _ v _ => by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_mul (g0 _ _ _), ENNReal.ofReal_coe_nnreal]
  have p : ∀ u v, 0 ≤ (K s(u, v) : ℝ) * (Spin.G (ising 1) (fun p q => (Kin K A s(p, q) : ℝ)) x u * Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) v y) := fun u v =>
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (g0 _ _ _) (g0 _ _ _))
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => r u hu v hv] at k
  rw [sum_congr rfl fun u _ => (ENNReal.ofReal_sum_of_nonneg fun v _ => p u v).symm, ← ENNReal.ofReal_sum_of_nonneg fun u _ => sum_nonneg fun v _ => p u v,
    ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun u _ => sum_nonneg fun v _ => p u v)] at k
  refine k.trans (sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (g0 _ _ _)) (NNReal.coe_nonneg _))
  refine Spin.griffiths2 L (fun _ _ => NNReal.coe_nonneg _) (fun a b => ?_) x u
  unfold Kin
  split_ifs with q
  · obtain ⟨q1, q2⟩ := (mem_ins A).1 q
    exact_mod_cast h a q1 b q2
  · simp

/-- **The inequality of Simon and Lieb for Ising spins.** -/
theorem lieb_ising : LiebLaw (ising 1) := fun {V} _ _ J sJ dJ A x y hx hy => by
  let K : Sym2 V → ℝ≥0 := Sym2.lift ⟨J, sJ⟩
  have s' : ∀ u v, Jin J A u v = Jin J A v u := fun u v => by unfold Jin; rw [sJ u v]; simp only [and_comm]
  let K' : Sym2 V → ℝ≥0 := Sym2.lift ⟨Jin J A, s'⟩
  have := lieb_K K K' dJ A (fun u hu v hv => by change J u v ≤ Jin J A u v; simp [Jin, hu, hv]) hx hy
  refine this.trans_eq (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  change (J u v : ℝ) * (Spin.G (ising 1) (fun p q => (Jin J A p q : ℝ)) x u * Spin.G (ising 1) (fun p q => (J p q : ℝ)) v y) = _
  ring

/-- The two-point function of the block spins. -/
lemma G_blk {θ Q : ℝ≥0} {J : V → V → ℝ≥0} (sJ : ∀ x y, J x y = J y x) {b : ℕ} (x y : V) :
    Spin.G (blk θ Q b) (fun u v => (J u v : ℝ)) x y
      = ∑ i, ∑ j, (Q : ℝ) ^ 2 * Spin.G (ising 1) (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ)) (x, i) (y, j) := by
  have L := ising_law 1
  have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (x, i)) * (Q * ∑ i, φ (y, i)) = ∑ i, ∑ j, (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun φ => by
    rw [show ∀ q A B : ℝ, q * A * (q * B) = q ^ 2 * (A * B) from fun q A B => by ring, sum_mul_sum]
    simp only [mul_sum]
  have t : ∀ i j, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 2 * (φ (x, i) * φ (y, j)) := fun i j => (Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
  have k := ev_block (θ := θ) (Q := Q) (sJ := sJ) (b := b) (f := fun φ : V → ℝ => φ x * φ y) (by fun_prop)
  unfold Spin.G
  rw [← k]
  change Spin.ev (ising 1) (KM (KB θ Q J sJ b)) _ = ∑ i, ∑ j, (Q : ℝ) ^ 2 * Spin.ev (ising 1) (KM (KB θ Q J sJ b)) _
  simp only [e]
  rw [Spin.ev_sum L _ _ fun i => Tm.sum PhiFour.nsq_nonneg _ fun j => t i j]
  simp only [Spin.ev_sum L _ _ fun j => t _ j, Spin.ev_mul]

theorem lieb_blk (θ Q : ℝ≥0) (b : ℕ) : LiebLaw (blk θ Q b) := fun {V} _ _ J sJ dJ A x y hx hy => by
  have s' : ∀ u v, Jin J A u v = Jin J A v u := fun u v => by unfold Jin; rw [sJ u v]; simp only [and_comm]
  have one : ∀ i j, _ := fun i j => lieb_K (KB θ Q J sJ b) (KB θ Q (Jin J A) s' b) KB_diag (A ×ˢ univ) (fun u hu v hv => by
    have h1 := (mem_product.1 hu).1
    have h2 := (mem_product.1 hv).1
    simp [KB_mk, Jin, h1, h2]) (x := (x, i)) (y := (y, j)) (by simp [hx]) (by simp [hy])
  have co : (A ×ˢ (univ : Finset (Fin b)))ᶜ = Aᶜ ×ˢ univ := by ext p; simp
  simp only [G_blk sJ, G_blk s']
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one i j) (by positivity)).trans_eq ?_
  rw [co]
  set F := Spin.G (ising 1) (fun p q : V × Fin b => (KB θ Q (Jin J A) s' b s(p, q) : ℝ))
  set H := Spin.G (ising 1) (fun p q : V × Fin b => (KB θ Q J sJ b s(p, q) : ℝ))
  have kj : ∀ u ∈ A, ∀ v ∈ Aᶜ, ∀ k l, (KB θ Q J sJ b s((u, k), (v, l)) : ℝ) = J u v * Q ^ 2 := fun u hu v hv k l => by
    have : u ≠ v := fun h => mem_compl.1 hv (h ▸ hu)
    simp [KB_mk, this]
  simp only [sum_product]
  have l1 : ∀ i j, ∑ u ∈ A, ∑ k : Fin b, ∑ v ∈ Aᶜ, ∑ l : Fin b, (KB θ Q J sJ b s((u, k), (v, l)) : ℝ) * (F (x, i) (u, k) * H (v, l) (y, j))
      = ∑ u ∈ A, ∑ v ∈ Aᶜ, ((J u v : ℝ) * Q ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)) := fun i j => by
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by rw [kj u hu v hv]
  simp only [l1]
  simp only [mul_sum (s := A), mul_sum (s := Aᶜ)]
  simp only [sum_comm (s := (univ : Finset (Fin b))) (t := A), sum_comm (s := (univ : Finset (Fin b))) (t := Aᶜ)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have f1 : ∑ i, ∑ k, (Q : ℝ) ^ 2 * F (x, i) (u, k) = Q ^ 2 * ∑ i, ∑ k, F (x, i) (u, k) := by simp only [mul_sum]
  have f2 : ∑ l, ∑ j, (Q : ℝ) ^ 2 * H (v, l) (y, j) = Q ^ 2 * ∑ j, ∑ l, H (v, l) (y, j) := by rw [sum_comm]; simp only [mul_sum]
  rw [f1, f2]
  have : ∀ i j, (Q : ℝ) ^ 2 * (((J u v : ℝ) * Q ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)))
      = ((Q : ℝ) ^ 2 * J u v * Q ^ 2) * ((∑ k, F (x, i) (u, k)) * ∑ l, H (v, l) (y, j)) := fun i j => by ring
  simp only [this, ← mul_sum, ← sum_mul]
  ring

/-- **The inequality of Simon and Lieb for `φ⁴`.** -/
theorem lieb_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : LiebLaw (nphi l mu) := fun {V} _ _ J sJ dJ A x y hx hy => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos (mu * al l ^ 2))
  have lim : ∀ (J : V → V → ℝ≥0) a b, Tendsto (fun k => Spin.G (bl l mu k) (fun u v => (J u v : ℝ)) a b) atTop (𝓝 (Spin.G (nphi l mu) (fun u v => (J u v : ℝ)) a b)) := fun J a b =>
    ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
  refine le_of_tendsto_of_tendsto (lim J x y) (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ((lim (Jin J A) x u).mul_const _).mul (lim J v y)) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hp := hN k hk
  exact lieb_blk ⟨th (mu * al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨al l / be k ^ 3, div_nonneg (al_pos hl).le (pow_pos hp.1 _).le⟩ k J sJ dJ A hx hy

end DSTriviality.GS
