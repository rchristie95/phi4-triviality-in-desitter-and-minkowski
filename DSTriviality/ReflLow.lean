module

public import DSTriviality.DCPSet
public import DSTriviality.UrsellPhi

/-!
# The reflection inequality

A finite model that is symmetric under the reflection in a lattice plane, with free boundary, satisfies
`⟨φ_x φ_y⟩_V ≤ ⟨φ_x φ_y⟩_{V₊} + ⟨φ_x φ_{θy}⟩_V` for `x, y` in the part `V₊` on one side of the plane.  For the free field this is the method of images, with equality.
The argument is that of Duminil-Copin and Panis (arXiv:2404.05700, Section 2.2): in the folded model `⟨σ_x σ_y⟩ - ⟨σ_x σ_{θy}⟩` is the average of `⟨σ_x σ_y⟩` in the random set
of sites that are not connected to the plane, and this is at most the correlation in `V₊` by Griffiths' inequality.

* `refl_low`: for Ising models on finite graphs.
* `ReflLaw`, `refl_phi`, `refl_ising`: for `φ⁴` and Ising spins on the lattice.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Sym2 S → ℝ≥0} {θ : S → S} {L H : Finset S}

/-- **The reflection inequality for Ising models**, in the form of currents. -/
theorem refl_low (M : Mir K θ L H) (Kd : ∀ p, K s(p, p) = 0) {o x : S} (ho : o ∈ L) (hx : x ∈ L) :
    cr K (dl o + dl x) ≤ cr (Kin K L) (dl o + dl x) + cr K (dl o + dl (θ x)) := by
  classical
  set z := Z inc K ∅ 0 with hz
  have z0 : z ≠ 0 := Z_pos inc K ∅
  have zt : z ≠ ∞ := Z_ne_top inc K ∅ 0
  have oH := M.LH o ho
  have xH := M.LH x hx
  set A : S → ZMod 2 := dl o + dl x with hA
  have N1 : N K L H 0 0 (fun _ => 1) = z := N_fold M (fun _ _ => rfl) (fun _ _ => rfl) fun _ => by simp
  have Id : ∀ (B : Finset S) p, Kin K B s(p, p) = 0 := fun B p => by unfold Kin; split_ifs; exacts [Kd p, rfl]
  -- Griffiths
  have gr : ∀ X : Finset S, cr (Kin K (X ∩ L)) A ≤ cr (Kin K L) A := fun X => by
    rw [Flat.cr_G _ (Id _), Flat.cr_G _ (Id _)]
    refine ENNReal.ofReal_le_ofReal (Spin.griffiths2 (Spin.ising_law 1) (fun _ _ => NNReal.coe_nonneg _) (fun p q => ?_) o x)
    unfold Kin
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((mem_ins _).2 ⟨(mem_inter.1 ((mem_ins _).1 h1).1).2, (mem_inter.1 ((mem_ins _).1 h1).2).2⟩) h2
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  -- one set
  have one : ∀ X, o ∈ X → x ∈ X → N K L H A 0 (fun m => ind (GX H m = X)) = N K L H 0 0 (fun m => ind (GX H m = X)) * cr (Kin K (X ∩ L)) A := fun X h1 h2 => by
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
      rw [← mul_div_assoc, ← f, ENNReal.mul_div_cancel_right p t]
    · push Not at q
      obtain ⟨v, hv, hH⟩ := q
      have a : ∀ A C, N K L H A C (fun m => ind (GX H m = X)) = 0 := fun A C => by
        have : (fun m => ind (GX H m = X)) = fun _ => 0 := funext fun m => ind_f fun e => mem_GX.1 (e.symm ▸ hv) ⟨v, hH, Relation.ReflTransGen.refl⟩
        rw [this]; unfold N pr; simp
      rw [a, a, zero_mul]
  -- all sets
  have sm : (fun m : Sym2 S → ℕ => ∑ X with o ∈ X ∧ x ∈ X, ind (GX H m = X)) = fun m => ind (¬ cH H m o ∧ ¬ cH H m x) := funext fun m => by
    rw [ind_sum]; simp [mem_GX]
  have al : N K L H A 0 (fun m => ind (¬ cH H m o)) ≤ z * cr (Kin K L) A := by
    have e : N K L H A 0 (fun m => ind (¬ cH H m o)) = N K L H A 0 fun m => ind (¬ cH H m o ∧ ¬ cH H m x) :=
      N_congr fun n n' h _ _ _ => by simp only [cH_link oH xH h, and_self]
    rw [e, ← sm, ← N_sum, sum_congr rfl fun X hX => one X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2]
    calc _ ≤ ∑ X with o ∈ X ∧ x ∈ X, N K L H 0 0 (fun m => ind (GX H m = X)) * cr (Kin K L) A := sum_le_sum fun X _ => mul_le_mul_right (gr X) _
      _ ≤ _ := by
        rw [← sum_mul, N_sum, sm, ← N1]
        exact mul_le_mul_left (N_mono _ _ fun m => ind_le _) _
  have sp : N K L H A 0 (fun m => ind (¬ cH H m o)) + Z inc K ∅ (dl o + dl (θ x)) = Z inc K ∅ A := by
    rw [← N_hit2 M ho hx, N_congr (Ψ := fun m => ind (cH H m x)) (Ψ' := fun m => ind (cH H m o)) fun n n' h _ _ _ => by simp only [cH_link oH xH h], N_add]
    have : (fun m : Sym2 S → ℕ => ind (¬ cH H m o) + ind (cH H m o)) = fun _ => 1 := funext fun m => by
      by_cases q : cH H m o <;> simp [ind, q]
    rw [this]
    refine N_fold M (fun v hv => ?_) (fun _ _ => rfl) fun _ => by simp
    rw [hA, Pi.add_apply, dl_off ho v hv, dl_off hx v hv, add_zero]
  calc cr K A = (N K L H A 0 (fun m => ind (¬ cH H m o)) + Z inc K ∅ (dl o + dl (θ x))) / z := by rw [sp]; rfl
    _ ≤ (z * cr (Kin K L) A + Z inc K ∅ (dl o + dl (θ x))) / z := by gcongr
    _ = _ := by rw [ENNReal.add_div, mul_comm, ENNReal.mul_div_cancel_right z0 zt]; rfl

end DSTriviality.Current

namespace DSTriviality.Flat

open Current
open Spin (Law gV ising ising_law)
open GS (blk KB KB_mk KB_diag G_blk)

variable {n : ℤ} {q : Fin 4 × Bool}

/-- The part of `V` on one side of the plane. -/
def side (n : ℤ) (q : Fin 4 × Bool) (V : Finset Z4) : Finset Z4 := V.filter fun x => 0 < ht n q x

/-- **The reflection inequality** for the single-spin law `ρ`. -/
def ReflLaw (ρ : Measure ℝ) : Prop := ∀ (n : ℤ) (q : Fin 4 × Bool) (J : ℝ≥0) (V : Finset Z4), (∀ x ∈ V, rth n q x ∈ V) → ∀ x ∈ side n q V, ∀ y ∈ side n q V,
  gV ρ (fl J) V x y ≤ gV ρ (fl J) (side n q V) x y + gV ρ (fl J) V x (rth n q y)

theorem refl_blk (t Q : ℝ≥0) (b : ℕ) : ReflLaw (blk t Q b) := by
  classical
  intro n q J V hV x hx y hy
  obtain ⟨xV, x0⟩ := mem_filter.1 hx
  obtain ⟨yV, y0⟩ := mem_filter.1 hy
  have M := mir_blk (t := t) (Q := Q) (J := J) (b := b) hV
  rw [gV_blk t Q b J V xV yV, gV_blk t Q b J V xV (hV _ yV), gV_blk t Q b J _ hx hy, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set K := KB t Q (jn J V) (jn_symm J V) b with hK
  have Kd : ∀ p, K s(p, p) = 0 := KB_diag
  set L : Finset (V × Fin b) := {p | 0 < ht n q p.1} with hL
  have Id : ∀ p, Kin K L s(p, p) = 0 := fun p => by unfold Kin; split_ifs; exacts [Kd p, rfl]
  have key := refl_low M Kd (o := ((⟨x, xV⟩ : V), i)) (x := ((⟨y, yV⟩ : V), j)) (mem_filter.2 ⟨mem_univ _, x0⟩) (mem_filter.2 ⟨mem_univ _, y0⟩)
  rw [cr_G K Kd, cr_G _ Id, cr_G K Kd, ← ENNReal.ofReal_add (GI_nonneg _ _ _) (GI_nonneg _ _ _), ENNReal.ofReal_le_ofReal_iff (add_nonneg (GI_nonneg _ _ _) (GI_nonneg _ _ _))] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  -- the couplings on one side
  let e : (side n q V) × Fin b ↪ V × Fin b := ⟨fun r => (⟨r.1, (mem_filter.1 r.1.2).1⟩, r.2), fun r s h => by
    have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
    exact Prod.ext (Subtype.ext (by simpa using h1)) h2⟩
  have im : ∀ p, p ∈ univ.map e ↔ p ∈ L := fun p => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨r, -, rfl⟩; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 r.1.2).2⟩
    · intro h; exact ⟨(⟨p.1, mem_filter.2 ⟨p.1.2, (mem_filter.1 h).2⟩⟩, p.2), mem_univ _, rfl⟩
  have k1 : (fun p q : V × Fin b => (Kin K L s(p, q) : ℝ)) = Spin.ext0 e fun p q : V × Fin b => (K s(p, q) : ℝ) := by
    ext p r
    unfold Spin.ext0 Kin
    simp only [im, mem_ins]
    split_ifs <;> simp
  rw [k1]
  refine (Spin.G_ext0 (ising_law 1) e (fun p q : V × Fin b => (K s(p, q) : ℝ)) (⟨x, hx⟩, i) (⟨y, hy⟩, j)).trans ?_
  congr 1
  ext r s
  have q1 : ((e r).1 = (e s).1) = (r.1 = s.1) := propext
    ⟨fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k, fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k⟩
  have q2 : ((e r).2 = (e s).2) = (r.2 = s.2) := rfl
  have q3 : jn J V (e r).1 (e s).1 = jn J (side n q V) r.1 s.1 := rfl
  rw [hK, KB_mk, KB_mk]
  simp only [q1, q2, q3]

/-- The inequality passes to limits of laws. -/
lemma refl_lim {ρ : ℕ → Measure ℝ} {ν : Measure ℝ} (h : ∀ᶠ k in atTop, ReflLaw (ρ k))
    (l : ∀ (J : ℝ≥0) (V : Finset Z4) x y, Tendsto (fun k => gV (ρ k) (fl J) V x y) atTop (𝓝 (gV ν (fl J) V x y))) : ReflLaw ν := fun n q J V hV x hx y hy =>
  le_of_tendsto_of_tendsto (l _ _ _ _) ((l _ _ _ _).add (l _ _ _ _)) (h.mono fun _ h => h n q J V hV x hx y hy)

/-- **The reflection inequality for `φ⁴`.** -/
theorem refl_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : ReflLaw (GS.nphi l mu) := by
  refine refl_lim (ρ := GS.bl l mu) ?_ fun J V x y => ?_
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (GS.den_pos (mu * GS.al l ^ 2))
    filter_upwards [eventually_ge_atTop N] with k hk
    have hp := hN k hk
    exact refl_blk ⟨GS.th (mu * GS.al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨GS.al l / GS.be k ^ 3, div_nonneg (GS.al_pos hl).le (pow_pos hp.1 _).le⟩ k
  · unfold gV
    split_ifs
    · exact GS.ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
    · exact tendsto_const_nhds

/-- Ising spins as blocks of one spin. -/
lemma gV_one (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : gV (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fl J) V x y = gV (ising 1) (fl J) V x y := by
  by_cases k : x ∈ V ∧ y ∈ V
  · rw [gV_blk 0 1 1 J V k.1 k.2]
    simp only [univ_unique, sum_singleton, NNReal.coe_one, one_pow, one_mul]
    unfold gV
    rw [dite_eq_left k]
    have := Spin.ev_equiv (ising_law 1) (Equiv.prodUnique V (Fin 1)) (fun a b : V => fl J a b) fun φ => φ (⟨x, k.1⟩, default) * φ (⟨y, k.2⟩, default)
    refine Eq.trans ?_ this.symm
    unfold Spin.G
    congr 1
    ext r s
    have e : r.2 = s.2 := Subsingleton.elim _ _
    have j := congrFun (congrFun (jn_fl J V) r.1) s.1
    rw [KB_mk]
    simp only [e, and_true]
    split_ifs with d
    · have : jn J V r.1 s.1 = 0 := by rw [d]; exact ite_eq_right Spin.nn_ne
      rw [this] at j; exact j
    · simp only [zero_add, one_pow, mul_one]; exact j
  · unfold gV; rw [dite_eq_right k, dite_eq_right k]

/-- **The reflection inequality for Ising spins.** -/
theorem refl_ising : ReflLaw (ising 1) := by
  refine refl_lim (ρ := fun _ => blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (Eventually.of_forall fun _ => refl_blk 0 1 1) fun J V x y => ?_
  simp only [gV_one]; exact tendsto_const_nhds

end DSTriviality.Flat
