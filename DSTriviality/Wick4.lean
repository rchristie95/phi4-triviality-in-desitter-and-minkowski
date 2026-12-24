module

public import DSTriviality.Growth

/-!
# A lower bound for the four-point function

`⟨φ_u φ_a⟩⟨φ_w φ_b⟩ + ⟨φ_u φ_b⟩⟨φ_w φ_a⟩ ≤ ⟨φ_u φ_w φ_a φ_b⟩ + ⟨φ_u φ_w⟩⟨φ_a φ_b⟩`, that is `U₄ ≥ -2 ⟨φ_u φ_w⟩⟨φ_a φ_b⟩`.  For Ising spins this follows from the
switching lemma (`av_eq`).  It is linear in each of the four spins, so it holds for blocks, and in the limit of large blocks for `φ⁴`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)

lemma wick_GG (u w a c : V) : GG K Q w c * GG K Q u a + GG K Q w a * GG K Q u c ≤ GG K Q u w * GG K Q a c + GS.F4 K Q u w a c := by
  classical
  have q1 : GG K Q u w * GG K Q a c = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (u, i) + dl (w, j)) * cr K (dl (a, k) + dl (c, l))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q2 : GG K Q w c * GG K Q u a = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (w, j) + dl (c, l)) * cr K (dl (u, i) + dl (a, k))) := by
    unfold GG
    rw [← sum_pq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q3 : GG K Q w a * GG K Q u c = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (w, j) + dl (a, k)) * cr K (dl (u, i) + dl (c, l))) := by
    unfold GG
    rw [← sum_pr]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [q1, q2, q3]
  unfold GS.F4
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_right ?_ _
  rw [av_eq]
  exact le_self_add

end DSTriviality.Current

namespace DSTriviality.GS

open Current
open Spin (Law ising ising_law Tm G G4)
open PhiFour (nsq)

/-- **The lower bound for the four-point function**, as a property of the single-spin law. -/
def WickLaw (ρ : Measure ℝ) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ≥0) (_ : ∀ x y, J x y = J y x) (_ : ∀ x, J x x = 0) (u w a c : V),
  G ρ (fun x y => (J x y : ℝ)) w c * G ρ (fun x y => (J x y : ℝ)) u a + G ρ (fun x y => (J x y : ℝ)) w a * G ρ (fun x y => (J x y : ℝ)) u c
    ≤ G ρ (fun x y => (J x y : ℝ)) u w * G ρ (fun x y => (J x y : ℝ)) a c + G4 ρ (fun x y => (J x y : ℝ)) u w a c

theorem wick_blk (θ Q : ℝ≥0) (b : ℕ) : WickLaw (blk θ Q b) := by
  intro V _ _ J sJ dJ u w a c
  set K := KB θ Q J sJ b with hK
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → Spin.ev (ising 1) (KM K) (fun φ => f fun x => Q * ∑ i, φ (x, i)) = Spin.ev (blk θ Q b) (fun u v => (J u v : ℝ)) f :=
    fun hf => ev_block (θ := θ) (Q := Q) (J := J) (sJ := sJ) (b := b) hf
  have g0 : ∀ x y, 0 ≤ G (blk θ Q b) (fun u v => (J u v : ℝ)) x y := fun x y => by
    rw [G_blk sJ]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by positivity) (Spin.G_nonneg (ising_law 1) (fun _ _ => NNReal.coe_nonneg _) _ _)
  have eg : ∀ x y, GG K Q x y = ENNReal.ofReal (G (blk θ Q b) (fun u v => (J u v : ℝ)) x y) := fun x y => by
    rw [GG_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ x * φ y) (by fun_prop))
  have e4 : F4 K Q u w a c = ENNReal.ofReal (G4 (blk θ Q b) (fun u v => (J u v : ℝ)) u w a c) := by
    rw [F4_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ u * φ w * (φ a * φ c)) (by fun_prop))
  have m := wick_GG K Q u w a c
  simp only [eg, e4] at m
  rw [← ENNReal.ofReal_mul (g0 _ _), ← ENNReal.ofReal_mul (g0 _ _), ← ENNReal.ofReal_mul (g0 _ _), ← ENNReal.ofReal_add (mul_nonneg (g0 _ _) (g0 _ _)) (mul_nonneg (g0 _ _) (g0 _ _))] at m
  by_cases h : 0 ≤ G4 (blk θ Q b) (fun u v => (J u v : ℝ)) u w a c
  · rw [← ENNReal.ofReal_add (mul_nonneg (g0 _ _) (g0 _ _)) h] at m
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (g0 _ _) (g0 _ _)) h)).1 m
  · exfalso
    apply h
    have := E (f := fun φ => φ u * φ w * (φ a * φ c)) (by fun_prop)
    unfold G4
    rw [← this]
    have L := ising_law 1
    have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (u, i)) * (Q * ∑ i, φ (w, i)) * ((Q * ∑ i, φ (a, i)) * (Q * ∑ i, φ (c, i)))
        = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ) ^ 4 * (φ (u, i) * φ (w, j) * (φ (a, k) * φ (c, l))) := fun φ => by
      rw [show ∀ q A B C D : ℝ, q * A * (q * B) * (q * C * (q * D)) = q ^ 4 * ((A * B) * (C * D)) from fun q A B C D => by ring, sum_mul_sum, sum_mul_sum]
      simp only [sum_mul]
      simp only [mul_sum]
    have tm : ∀ i j k l, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 4 * (φ (u, i) * φ (w, j) * (φ (a, k) * φ (c, l))) := fun i j k l => (Tm.const _).mul (Spin.tm4 _ _ _ _)
    have N := PhiFour.nsq_nonneg (ι := V × Fin b)
    simp only [e]
    rw [Spin.ev_sum L _ _ fun i => Tm.sum N _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm i j k l]
    simp only [Spin.ev_sum L _ _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm _ j k l, Spin.ev_sum L _ _ fun k => Tm.sum N _ fun l => tm _ _ k l,
      Spin.ev_sum L _ _ fun l => tm _ _ _ l, Spin.ev_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (Spin.G4_nonneg L (KM_nonneg K) _ _ _ _)

/-- **For `φ⁴`.** -/
theorem wick_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : WickLaw (nphi l mu) := by
  intro V _ _ J sJ dJ u w a c
  have lg : ∀ a b, Tendsto (fun k => G (bl l mu k) (fun u v => (J u v : ℝ)) a b) atTop (𝓝 (G (nphi l mu) (fun u v => (J u v : ℝ)) a b)) :=
    fun a b => ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
  have l4 : Tendsto (fun k => G4 (bl l mu k) (fun u v => (J u v : ℝ)) u w a c) atTop (𝓝 (G4 (nphi l mu) (fun u v => (J u v : ℝ)) u w a c)) :=
    ev_lim hl _ (f := fun φ => φ u * φ w * (φ a * φ c)) (by fun_prop) (Spin.tm4 _ _ _ _)
  refine le_of_tendsto_of_tendsto (((lg w c).mul (lg u a)).add ((lg w a).mul (lg u c))) (((lg u w).mul (lg a c)).add l4) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos (mu * al l ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hp := hN k hk
  exact wick_blk ⟨th (mu * al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨al l / be k ^ 3, div_nonneg (al_pos hl).le (pow_pos hp.1 _).le⟩ k J sJ dJ u w a c

/-- **For Ising spins**, as blocks of one spin. -/
theorem wick_ising : WickLaw (ising 1) := by
  intro V _ _ J sJ dJ u w a c
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → Spin.ev (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fun u v => (J u v : ℝ)) f = Spin.ev (ising 1) (fun u v => (J u v : ℝ)) f := fun {f} hf => by
    rw [← ev_block (θ := 0) (Q := 1) (J := J) (sJ := sJ) (b := 1) hf]
    have q := Spin.ev_equiv (ising_law 1) (Equiv.prodUnique V (Fin 1)).symm (fun p r : V × Fin 1 => (KB 0 1 J sJ 1 s(p, r) : ℝ)) f
    refine Eq.trans ?_ (q.trans ?_)
    · simp only [univ_unique, sum_singleton, NNReal.coe_one, one_mul]; rfl
    · congr 1
      ext r s
      rw [KB_mk]
      simp only [Equiv.prodUnique_symm_apply, and_true]
      split_ifs with d
      · rw [d, dJ]
      · simp [d]
  have g : ∀ x y, G (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fun u v => (J u v : ℝ)) x y = G (ising 1) (fun u v => (J u v : ℝ)) x y := fun x y => E (by fun_prop)
  have g4 : G4 (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fun u v => (J u v : ℝ)) u w a c = G4 (ising 1) (fun u v => (J u v : ℝ)) u w a c := E (by fun_prop)
  have := wick_blk 0 1 1 J sJ dJ u w a c
  simpa only [g, g4] using this

end DSTriviality.GS
