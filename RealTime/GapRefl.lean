import DSTriviality.ReflLow
import DSTriviality.Lieb

/-!
# The reflection inequality on finite graphs, for one single-spin law

`refl_ising`, `refl_phi` of `ReflLow.lean` are for finite subsets of `ℤ⁴` with nearest-neighbour couplings.  Here the same argument is done for a general finite set, with general couplings `J ≥ 0` (the diagonal is a mass term).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Current
open DSTriviality.Spin (Law ising ising_law)
open DSTriviality.GS (blk KB KB_mk KB_diag G_blk)
open DSTriviality.Flat (cr_G GI_nonneg)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A reflection of the finite set `V`, which exchanges `U` with the rest and fixes `P`, for the couplings `J`. -/
structure Mi (θ : V → V) (U P : Finset V) (J : V → V → ℝ≥0) : Prop where
  inv : ∀ x, θ (θ x) = x
  fixP : ∀ x ∈ P, θ x = x
  cov : ∀ x, x ∈ U ∨ x ∈ P ∨ θ x ∈ U
  dis : ∀ x ∈ U, θ x ∉ U
  UP : ∀ x ∈ U, x ∉ P
  sy : ∀ x y, J x y = J y x
  ref : ∀ x y, J (θ x) (θ y) = J x y
  cross : ∀ x ∈ U, ∀ y, θ y ∈ U → J x y = 0

variable {θ : V → V} {U P : Finset V} {J : V → V → ℝ≥0}

lemma Mi.blk (M : Mi θ U P J) {t Q : ℝ≥0} {b : ℕ} : Mir (KB t Q J M.sy b) (fun p : V × Fin b => (θ p.1, p.2)) {p | p.1 ∈ U} {p | p.1 ∈ P} where
  inv p := by ext1; exacts [M.inv _, rfl]
  fixH p hp := by ext1; exacts [M.fixP _ (mem_filter.1 hp).2, rfl]
  cov p := by simp only [mem_filter, mem_univ, true_and]; exact M.cov _
  dis p hp := by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact M.dis _ hp
  LH p hp := by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact M.UP _ hp
  symm a c := by
    have e : θ a.1 = θ c.1 ↔ a.1 = c.1 := ⟨fun h => by have := congrArg θ h; rwa [M.inv, M.inv] at this, fun h => by rw [h]⟩
    simp only [KB_mk, e, M.ref]
  cross a c ha hc := by
    simp only [mem_filter, mem_univ, true_and] at ha hc
    have h1 : a.1 ≠ c.1 := fun h => M.dis _ ha (h ▸ hc)
    simp [KB_mk, h1, M.cross _ ha _ hc]

/-- The reflection inequality for the law `ρ`, on all finite sets. -/
def RefG (ρ : Measure ℝ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (θ : V → V) (U P : Finset V) (J : V → V → ℝ≥0), Mi θ U P J → ∀ x y : U,
  Spin.G ρ (fun a b : V => (J a b : ℝ)) x y ≤ Spin.G ρ (fun a b : U => (J a b : ℝ)) x y + Spin.G ρ (fun a b : V => (J a b : ℝ)) x (θ y)

theorem refG_blk (t Q : ℝ≥0) (b : ℕ) : RefG (blk t Q b) := by
  classical
  intro V _ _ θ U P J m x y
  have M := m.blk (t := t) (Q := Q) (b := b)
  have sU : ∀ a c : U, J a c = J c a := fun a c => m.sy a c
  rw [G_blk m.sy, G_blk m.sy, G_blk sU, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set K := KB t Q J m.sy b with hK
  have Kd : ∀ p, K s(p, p) = 0 := KB_diag
  set L : Finset (V × Fin b) := {p | p.1 ∈ U} with hL
  have Id : ∀ p, Kin K L s(p, p) = 0 := fun p => by unfold Kin; split_ifs; exacts [Kd p, rfl]
  have key := refl_low M Kd (o := ((x : V), i)) (x := ((y : V), j)) (mem_filter.2 ⟨mem_univ _, x.2⟩) (mem_filter.2 ⟨mem_univ _, y.2⟩)
  rw [cr_G K Kd, cr_G _ Id, cr_G K Kd, ← ENNReal.ofReal_add (GI_nonneg _ _ _) (GI_nonneg _ _ _), ENNReal.ofReal_le_ofReal_iff (add_nonneg (GI_nonneg _ _ _) (GI_nonneg _ _ _))] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  let e : U × Fin b ↪ V × Fin b := ⟨fun r => (r.1, r.2), fun r s h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2⟩
  have im : ∀ p, p ∈ univ.map e ↔ p ∈ L := fun p => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨r, -, rfl⟩; exact mem_filter.2 ⟨mem_univ _, r.1.2⟩
    · intro h; exact ⟨(⟨p.1, (mem_filter.1 h).2⟩, p.2), mem_univ _, rfl⟩
  have k1 : (fun p q : V × Fin b => (Kin K L s(p, q) : ℝ)) = Spin.ext0 e fun p q : V × Fin b => (K s(p, q) : ℝ) := by
    ext p r
    unfold Spin.ext0 Kin
    simp only [im, mem_ins]
    split_ifs <;> simp
  rw [k1]
  refine (Spin.G_ext0 (ising_law 1) e (fun p q : V × Fin b => (K s(p, q) : ℝ)) (x, i) (y, j)).trans ?_
  congr 1
  ext r s
  have q1 : ((e r).1 = (e s).1) = (r.1 = s.1) := propext ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have q2 : ((e r).2 = (e s).2) = (r.2 = s.2) := rfl
  rw [hK, KB_mk, KB_mk]
  simp only [q1, q2]
  rfl

theorem refG_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : RefG (GS.nphi l mu) := fun V _ _ θ U P J m x y => by
  have L : ∀ {W : Type} [Fintype W] [DecidableEq W] (K : W → W → ℝ) (x y : W), Tendsto (fun k => Spin.G (GS.bl l mu k) K x y) atTop (𝓝 (Spin.G (GS.nphi l mu) K x y)) := fun K x y =>
    GS.ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
  refine le_of_tendsto_of_tendsto (L _ _ _) ((L _ _ _).add (L _ _ _)) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (GS.den_pos (mu * GS.al l ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hp := hN k hk
  exact refG_blk ⟨GS.th (mu * GS.al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨GS.al l / GS.be k ^ 3, div_nonneg (GS.al_pos hl).le (pow_pos hp.1 _).le⟩ k V θ U P J m x y

/-- Ising spins as blocks of one spin. -/
lemma G_one {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ≥0) (sJ : ∀ x y, J x y = J y x) (x y : V) : Spin.G (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fun a b : V => (J a b : ℝ)) x y = Spin.G (ising 1) (fun a b : V => if a = b then 0 else (J a b : ℝ)) x y := by
  have := G_blk (θ := 0) (Q := 1) sJ (b := 1) x y
  rw [this]
  simp only [univ_unique, sum_singleton, NNReal.coe_one, one_pow, one_mul]
  have := Spin.ev_equiv (ising_law 1) (Equiv.prodUnique V (Fin 1)) (fun a b : V => if a = b then 0 else (J a b : ℝ)) fun φ => φ (x, default) * φ (y, default)
  refine Eq.trans ?_ this.symm
  unfold Spin.G
  congr 1
  ext r s
  have e : r.2 = s.2 := Subsingleton.elim _ _
  rw [KB_mk]
  simp only [e, and_true]
  by_cases d : r.1 = s.1
  · simp [d]
  · simp [d]

theorem refG_ising {V : Type} [Fintype V] [DecidableEq V] {θ : V → V} {U P : Finset V} {J : V → V → ℝ≥0} (m : Mi θ U P J) (d : ∀ x, J x x = 0) (x y : U) :
    Spin.G (ising 1) (fun a b : V => (J a b : ℝ)) x y ≤ Spin.G (ising 1) (fun a b : U => (J a b : ℝ)) x y + Spin.G (ising 1) (fun a b : V => (J a b : ℝ)) x (θ y) := by
  have h := refG_blk 0 1 1 V θ U P J m x y
  have e1 : (fun a b : V => if a = b then 0 else (J a b : ℝ)) = fun a b : V => (J a b : ℝ) := by
    ext a b; split_ifs with h
    · rw [h, d]; rfl
    · rfl
  have e2 : (fun a b : U => if a = b then 0 else (J a b : ℝ)) = fun a b : U => (J a b : ℝ) := by
    ext a b; split_ifs with h
    · rw [h, d]; rfl
    · rfl
  rwa [G_one J m.sy, G_one J m.sy, G_one (fun a b : U => J a b) (fun a b => m.sy a b), e1, e2] at h

end RealTime.Gap
