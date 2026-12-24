module

public import DSTriviality.BlockField

/-!
# The curvature of the magnetization in homogeneous systems

`ising_hom`: for Ising spins, an upper bound for `χ' + 2 δ κ χ² D` on a finite homogeneous system, of order `δ² B X² M² / h`.
`blk_hom`: the same for blocks of Ising spins, and `phi_hom`: the limit of large blocks, for `φ⁴`.
Here `D` is the derivative in the coupling for Ising spins and in the mass for `φ⁴`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.GS

open Current Src
open PhiFour (nsq pair)
open Spin (Tm G G4 ising ising_law Law)

/-! ### Two sums -/

section sums
variable {S : Type*} [Fintype S]

/-- The sum of the error term. -/
def Eq4 (L g : S → S → ℝ) : ℝ := ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * ((g v k + g v l + g u k + g u l) * g u k)

/-- The error term for couplings with bounded rows. -/
lemma eq4_row {L g : S → S → ℝ} (L0 : ∀ u v, 0 ≤ L u v) (Ls : ∀ u v, L u v = L v u) {r : ℝ} (Lr : ∀ u, ∑ v, L u v ≤ r) (r0 : 0 ≤ r) :
    Eq4 L g ≤ 4 * r ^ 2 * ∑ u, ∑ k, g u k ^ 2 := by
  set T := ∑ u, ∑ k, g u k ^ 2
  have R0 : ∀ u, 0 ≤ ∑ v, L u v := fun u => Finset.sum_nonneg fun v _ => L0 u v
  have B : ∀ (w : S → S → ℝ), (∀ a b, 0 ≤ w a b) → ∑ a, ∑ b, (∑ v, L a v) * (∑ l, L b l) * w a b ≤ r ^ 2 * ∑ a, ∑ b, w a b := fun w w0 => by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (w0 _ _)
    rw [sq]; exact mul_le_mul (Lr a) (Lr b) (R0 b) r0
  have g2 := B (fun a b => g a b ^ 2) fun a b => sq_nonneg _
  have e1 : ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g u k ^ 2 = ∑ a, ∑ b, (∑ v, L a v) * (∑ l, L b l) * g a b ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun v _ => by rw [sum_mul]
  have e2 : ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g v k ^ 2 = ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g u k ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Ls]
  have e3 : ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g u l ^ 2 = ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g u k ^ 2 :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [Ls l k]
  have e4 : ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g v l ^ 2 = ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * g u k ^ 2 := by
    rw [← e3, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Ls]
  have p : Eq4 L g ≤ ∑ u, ∑ v, ∑ k, ∑ l, (1 / 2 * (L u v * L k l * g v k ^ 2) + 1 / 2 * (L u v * L k l * g v l ^ 2) + 1 / 2 * (L u v * L k l * g u l ^ 2) + 5 / 2 * (L u v * L k l * g u k ^ 2)) := by
    unfold Eq4
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    have a : (g v k + g v l + g u k + g u l) * g u k ≤ 1 / 2 * g v k ^ 2 + 1 / 2 * g v l ^ 2 + 1 / 2 * g u l ^ 2 + 5 / 2 * g u k ^ 2 := by
      nlinarith [sq_nonneg (g v k - g u k), sq_nonneg (g v l - g u k), sq_nonneg (g u l - g u k)]
    refine (mul_le_mul_of_nonneg_left a (mul_nonneg (L0 u v) (L0 k l))).trans_eq ?_
    ring
  simp only [sum_add_distrib, ← mul_sum] at p
  rw [e2, e3, e4, e1] at p
  linarith

/-- The error term for blocks. -/
lemma eq4_blk {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (t0 : 0 ≤ θ) {L g : V × Fin b → V × Fin b → ℝ} (L0 : ∀ u v, 0 ≤ L u v)
    (Lt : ∀ u v, L u v ≤ if u.1 = v.1 then θ else 0) (g0 : ∀ u v, 0 ≤ g u v) {t : V → V → ℝ} (r1 : ∀ a c p, ∑ i, g (a, i) (c, p) = t a c) (r2 : ∀ a i c, ∑ p, g (a, i) (c, p) = t a c)
    (g1 : ∀ u, g u u = 1) (gn : ∀ u k, u ≠ k → (b - 1 : ℝ) * g u k ≤ t u.1 k.1) :
    Eq4 L g ≤ θ ^ 2 * (7 * b ^ 2 * ∑ a, ∑ c, t a c ^ 2 + Fintype.card V * b ^ 3) := by
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have t1 : ∀ a c, 0 ≤ t a c := fun a c => by rw [← r1 a c ⟨0, by omega⟩]; exact sum_nonneg fun i _ => g0 _ _
  -- the sum over the blocks
  have s1 : Eq4 L g ≤ ∑ a, ∑ i, ∑ j, ∑ c, ∑ p, ∑ r, θ ^ 2 * ((g (a, j) (c, p) + g (a, j) (c, r) + g (a, i) (c, p) + g (a, i) (c, r)) * g (a, i) (c, p)) := by
    have n : ∀ u v k l, 0 ≤ (g v k + g v l + g u k + g u l) * g u k := fun u v k l => mul_nonneg (by linarith [g0 v k, g0 v l, g0 u k, g0 u l]) (g0 _ _)
    have h1 : Eq4 L g ≤ ∑ u, ∑ v, ∑ k, ∑ l, (if u.1 = v.1 then θ else 0) * (if k.1 = l.1 then θ else 0) * ((g v k + g v l + g u k + g u l) * g u k) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (n u v k l)
      exact mul_le_mul (Lt u v) (Lt k l) (L0 _ _) (by split_ifs; exacts [t0, le_rfl])
    refine h1.trans (le_of_eq ?_)
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    rw [sum_eq_single a (fun c _ h => by simp [Ne.symm h]) (by simp)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
    rw [sum_eq_single c (fun d _ h => by simp [Ne.symm h]) (by simp)]
    exact sum_congr rfl fun r _ => by simp only [ite_true]; ring
  have s2 : ∀ a c, ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, (g (a, j) (c, p) + g (a, j) (c, r) + g (a, i) (c, p) + g (a, i) (c, r)) * g (a, i) (c, p)
      ≤ 7 * b ^ 2 * t a c ^ 2 + if a = c then (b : ℝ) ^ 3 else 0 := fun a c => by
    have a1 : ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, g (a, j) (c, p) * g (a, i) (c, p) = b ^ 2 * t a c ^ 2 := by
      have : ∀ i j p, ∑ r : Fin b, g (a, j) (c, p) * g (a, i) (c, p) = b * (g (a, i) (c, p) * g (a, j) (c, p)) := fun i j p => by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      simp only [this, ← mul_sum]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      simp only [← mul_sum, r1, ← sum_mul]
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have a2 : ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, g (a, j) (c, r) * g (a, i) (c, p) = b ^ 2 * t a c ^ 2 := by
      simp only [← sum_mul, r2, ← mul_sum]
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have a4 : ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, g (a, i) (c, r) * g (a, i) (c, p) = b ^ 2 * t a c ^ 2 := by
      simp only [← sum_mul, r2, ← mul_sum]
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have a3 : ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, g (a, i) (c, p) * g (a, i) (c, p) ≤ 4 * (b ^ 2 * t a c ^ 2) + if a = c then (b : ℝ) ^ 3 else 0 := by
      have one : ∀ i p : Fin b, g (a, i) (c, p) * g (a, i) (c, p) ≤ 4 * t a c ^ 2 / b ^ 2 + if a = c then (if i = p then 1 else 0) else 0 := fun i p => by
        have k0 : 0 ≤ 4 * t a c ^ 2 / (b : ℝ) ^ 2 := by positivity
        by_cases e : a = c ∧ i = p
        · obtain ⟨rfl, rfl⟩ := e
          simp only [ite_true, g1]; linarith
        · have ne : ((a, i) : V × Fin b) ≠ (c, p) := fun h => e ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          have h := gn _ _ ne
          have h' : g (a, i) (c, p) ≤ 2 * t a c / b := by
            rw [le_div_iff₀ (by linarith)]
            have := g0 (a, i) (c, p)
            simp only at h
            nlinarith
          have z : (0 : ℝ) ≤ if a = c then (if i = p then 1 else 0) else 0 := by split_ifs <;> norm_num
          have := mul_le_mul h' h' (g0 _ _) (by have := t1 a c; positivity)
          have e : 2 * t a c / b * (2 * t a c / b) = 4 * t a c ^ 2 / (b : ℝ) ^ 2 := by ring
          linarith
      calc _ ≤ ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, (4 * t a c ^ 2 / b ^ 2 + if a = c then (if i = p then 1 else 0) else 0 : ℝ) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun p _ => sum_le_sum fun r _ => one i p
        _ = _ := by
            simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, ← mul_sum]
            by_cases e : a = c
            · simp only [e, ite_true, sum_ite_eq, mem_univ, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
            · simp only [e, ite_false, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    simp only [add_mul, sum_add_distrib]
    rw [a1, a2, a4]; linarith
  refine s1.trans ?_
  have s3 : ∑ a, ∑ i : Fin b, ∑ j : Fin b, ∑ c, ∑ p : Fin b, ∑ r : Fin b, θ ^ 2 * ((g (a, j) (c, p) + g (a, j) (c, r) + g (a, i) (c, p) + g (a, i) (c, r)) * g (a, i) (c, p))
      = θ ^ 2 * ∑ a, ∑ c, ∑ i : Fin b, ∑ j : Fin b, ∑ p : Fin b, ∑ r : Fin b, (g (a, j) (c, p) + g (a, j) (c, r) + g (a, i) (c, p) + g (a, i) (c, r)) * g (a, i) (c, p) := by
    simp only [← mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  rw [s3]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => sum_le_sum fun c _ => s2 a c).trans (le_of_eq ?_)) (sq_nonneg _)
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, Finset.sum_const, card_univ, nsmul_eq_mul]

end sums

/-- `ising_field` when the means and the sums of covariances do not depend on the site. -/
theorem field_const {S : Type*} [Fintype S] [DecidableEq S] {K₀ : Sym2 S → ℝ≥0} (hK : ∀ a, K₀ s(a, a) = 0) {L : S → S → ℝ≥0}
    (hL : ∀ e, (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K₀ e) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (H : ℝ≥0) {m c x : ℝ}
    (hm : ∀ u, mn (st (ising 1) (mt K₀) fun _ => H) u = m) (hc : ∀ u, H * ∑ y, cv (st (ising 1) (mt K₀) fun _ => H) u y = c) (hx : ∀ u, H * ∑ y, G (ising 1) (mt K₀) u y = x) :
    (H : ℝ) ^ 3 * ∑ o, ∑ y, ∑ z, k3 (st (ising 1) (mt K₀) fun _ => H) o y z + 2 * δ * c ^ 2 * (H * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (st (ising 1) (mt K₀) fun _ => H) y u v)
      ≤ 8 * δ ^ 2 * m ^ 2 * x ^ 2 * Eq4 (fun u v => L u v) (G (ising 1) (mt K₀)) := by
  set ν := st (ising 1) (mt K₀) fun _ => (H : ℝ) with hν
  set g := G (ising 1) (mt K₀) with hg
  have key : ∑ o, ∑ x, ∑ y, (H : ℝ) * H * H * k3 ν o x y + 2 * δ * ∑ u, ∑ v, (L u v : ℝ) * (∑ y, (H : ℝ) * ct3 ν y u v) * (∑ x, (H : ℝ) * cv ν x u) ^ 2
      ≤ 2 * δ ^ 2 * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ) * L k l * (4 * (mn ν u * mn ν l * g v k + mn ν u * mn ν k * g v l + mn ν v * mn ν l * g u k + mn ν v * mn ν k * g u l))
        * (g u k * (∑ x, (H : ℝ) * g x u) * (∑ x, (H : ℝ) * g x k)) := ising_field K₀ (fun _ => H) hK hL δ0 δ1
  have ex : ∀ u, ∑ y, (H : ℝ) * g y u = x := fun u => by
    rw [← hx u, mul_sum]; exact sum_congr rfl fun y _ => congrArg _ (Spin.G_symm _ _ _ _)
  have ec : ∀ u, ∑ y, (H : ℝ) * cv ν y u = c := fun u => by
    rw [← hc u, mul_sum]; exact sum_congr rfl fun y _ => congrArg _ (cv_symm _ _ _)
  have l1 : ∑ o, ∑ y, ∑ z, (H : ℝ) * H * H * k3 ν o y z = (H : ℝ) ^ 3 * ∑ o, ∑ y, ∑ z, k3 ν o y z := by
    simp only [← mul_sum]; ring
  have l2 : ∑ u, ∑ v, (L u v : ℝ) * (∑ y, (H : ℝ) * ct3 ν y u v) * (∑ x, (H : ℝ) * cv ν x u) ^ 2 = c ^ 2 * (H * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 ν y u v) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [ec, ← mul_sum]; ring
  have l3 : ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ) * L k l * (4 * (mn ν u * mn ν l * g v k + mn ν u * mn ν k * g v l + mn ν v * mn ν l * g u k + mn ν v * mn ν k * g u l))
      * (g u k * (∑ x, (H : ℝ) * g x u) * (∑ x, (H : ℝ) * g x k)) = 4 * m ^ 2 * x ^ 2 * Eq4 (fun u v => L u v) g := by
    unfold Eq4
    simp only [hm, ex]
    simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [l1, l2, l3] at key
  linarith

/-! ### Homogeneous systems -/

/-- A choice of non-negative weights on ordered pairs. -/
lemma half_le {S : Type*} [Fintype S] [DecidableEq S] {L : S → S → ℝ≥0} {K : Sym2 S → ℝ≥0} (d : ∀ x, L x x = 0) (hh : ∀ x y, x ≠ y → L x y + L y x ≤ K s(x, y)) (e : Sym2 S) :
    (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases xy : x = y
    · subst xy
      have : ∀ u v, (if s(x, x) = s(u, v) then L u v else 0) = 0 := fun u v => by
        split_ifs with h
        · have : x = u ∧ x = v := by
            rcases Sym2.eq_iff.1 h with h | h
            · exact h
            · exact ⟨h.2, h.1⟩
          rw [← this.1, ← this.2, d]
        · rfl
      rw [sum_eq_zero fun u _ => sum_eq_zero fun v _ => this u v]
      exact zero_le
    · have e1 : ∀ u v, (if s(x, y) = s(u, v) then L u v else 0) = (if x = u then (if y = v then L x y else 0) else 0) + if y = u then (if x = v then L y x else 0) else 0 := fun u v => by
        by_cases h1 : x = u
        · subst h1
          by_cases h2 : y = v
          · subst h2; simp [Ne.symm xy]
          · simp [h2, Ne.symm xy, xy]
        · by_cases h2 : y = u
          · subst h2
            by_cases h3 : x = v
            · subst h3; simp [h1, Sym2.eq_swap]
            · simp [h1, h3]
          · simp [h1, h2]
      simp only [e1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
      exact hh x y xy

section hom
variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ} {M Q : Matrix V V ℝ} {o : V} {q S : ℝ}

lemma G_sum_eq (hρ : Law ρ) (H : Hom M Q o q S) (s : ℝ) (u : V) : ∑ y, G ρ (Ks M Q s) u y = mg1 ρ M Q o s 0 := by
  rw [← cv_sum_eq hρ H s 0 u]
  exact sum_congr rfl fun y _ => (cv_zero hρ H s u y).symm

lemma G2_sum_eq (hρ : Law ρ) (H : Hom M Q o q S) (s : ℝ) (u : V) : ∑ y, G ρ (Ks M Q s) u y ^ 2 = ∑ y, G ρ (Ks M Q s) o y ^ 2 := by
  obtain ⟨σ, rfl, p⟩ := H.tr u
  rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun y _ => by rw [← cv_zero hρ H, us_cv hρ p, cv_zero hρ H]

/-- **Ising spins.** -/
theorem ising_hom {A : V → V → ℝ≥0} (dA : ∀ x, A x x = 0) (H : Hom M (mJ A) o q S) (q0 : 0 ≤ q) {s : ℝ} {κ : ℝ≥0} (hκ : Ks M (mJ A) s = (κ : ℝ) • mJ A)
    {h : ℝ} (h0 : 0 < h) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    h * (mg2 (ising 1) M (mJ A) o s h + 2 * δ * κ * (mg1 (ising 1) M (mJ A) o s h ^ 2 * mgD (ising 1) M (mJ A) o s h))
      ≤ 8 * δ ^ 2 * κ ^ 2 * q ^ 2 * (∑ y, G (ising 1) (Ks M (mJ A) s) o y ^ 2) * mg1 (ising 1) M (mJ A) o s 0 ^ 2 * mg (ising 1) M (mJ A) o s h ^ 2 := by
  have I := ising_law 1
  have sA : ∀ x y, A x y = A y x := fun x y => NNReal.eq (H.sy x y)
  let K₀ : Sym2 V → ℝ≥0 := Sym2.lift ⟨fun x y => κ * A x y, fun x y => congrArg _ (sA x y)⟩
  have k0 : ∀ x y, K₀ s(x, y) = κ * A x y := fun _ _ => rfl
  have eK : mt K₀ = Ks M (mJ A) s := by rw [hκ]; ext x y; simp [Current.mt, k0, mJ]
  set L : V → V → ℝ≥0 := fun x y => κ * A x y / 2 with hL
  have hL' := half_le (L := L) (K := K₀) (fun x => by simp [hL, dA]) fun x y _ => by
    rw [k0]; simp only [hL, sA y x, add_halves, le_refl]
  have key := field_const (K₀ := K₀) (fun a => by rw [k0, dA, mul_zero]) hL' δ0 δ1 ⟨h, h0.le⟩ (m := mg (ising 1) M (mJ A) o s h) (c := h * mg1 (ising 1) M (mJ A) o s h)
    (x := h * mg1 (ising 1) M (mJ A) o s 0) (fun u => by rw [eK]; exact mn_eq I H s h u) (fun u => by rw [eK]; exact congrArg _ (cv_sum_eq I H s h u))
    (fun u => by rw [eK]; exact congrArg _ (G_sum_eq I H s u))
  rw [eK] at key
  change h ^ 3 * ∑ o, ∑ y, ∑ z, k3 (us (ising 1) M (mJ A) s h) o y z + 2 * δ * _ ^ 2 * (h * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (us (ising 1) M (mJ A) s h) y u v) ≤ _ at key
  have t1 : ∑ x, ∑ y, ∑ z, k3 (us (ising 1) M (mJ A) s h) x y z = Fintype.card V * mg2 (ising 1) M (mJ A) o s h := by
    rw [sum_congr rfl fun x _ => k3_sum_eq I H s h x, Finset.sum_const, card_univ, nsmul_eq_mul]
  have t2 : ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (us (ising 1) M (mJ A) s h) y u v = Fintype.card V * (κ * mgD (ising 1) M (mJ A) o s h) := by
    have : ∀ y, κ * (1 / 2 * ∑ u, ∑ v, mJ A u v * ct3 (us (ising 1) M (mJ A) s h) y u v) = κ * mgD (ising 1) M (mJ A) o s h := fun y => by rw [ct_sum_eq I H s h y]
    rw [← nsmul_eq_mul, ← card_univ, ← Finset.sum_const, ← sum_congr rfl fun y _ => this y]
    simp only [mul_sum]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [hL, mJ]; push_cast; ring
  have t3 : Eq4 (fun u v => (L u v : ℝ)) (G (ising 1) (Ks M (mJ A) s)) ≤ 4 * (κ * q / 2) ^ 2 * (Fintype.card V * ∑ y, G (ising 1) (Ks M (mJ A) s) o y ^ 2) := by
    refine (eq4_row (fun _ _ => NNReal.coe_nonneg _) (fun u v => by simp only [hL, sA u v]) (r := κ * q / 2) (fun u => ?_) (by positivity)).trans_eq ?_
    · have := mul_le_mul_of_nonneg_left (H.row u) (show (0 : ℝ) ≤ κ / 2 by positivity)
      refine (le_of_eq ?_).trans (this.trans_eq (by ring))
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by simp only [hL, mJ]; push_cast; ring
    · rw [sum_congr rfl fun u _ => G2_sum_eq I H s u, Finset.sum_const, card_univ, nsmul_eq_mul]
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  rw [t1, t2] at key
  have key2 := key.trans (mul_le_mul_of_nonneg_left t3 (by positivity))
  generalize (∑ y, G (ising 1) (Ks M (mJ A) s) o y ^ 2) = B at key2 ⊢
  generalize mg1 (ising 1) M (mJ A) o s h = c at key2 ⊢
  generalize mg1 (ising 1) M (mJ A) o s 0 = x at key2 ⊢
  generalize mg2 (ising 1) M (mJ A) o s h = c' at key2 ⊢
  generalize mgD (ising 1) M (mJ A) o s h = D at key2 ⊢
  generalize mg (ising 1) M (mJ A) o s h = m at key2 ⊢
  have p : 0 < h ^ 2 * Fintype.card V := by positivity
  refine le_of_mul_le_mul_left ?_ p
  linarith

lemma Ks0 (M Q : Matrix V V ℝ) : Ks M Q 0 = M := by unfold Ks; rw [neg_zero, zero_smul, add_zero]

/-- **Blocks of Ising spins.** -/
theorem blk_hom {J : V → V → ℝ≥0} (sJ : ∀ x y, J x y = J y x) (H : Hom (mJ J) 1 o 1 0) {b : ℕ} (hb : 2 ≤ b) (θ q : ℝ≥0) (q0 : 0 < q)
    {h : ℝ} (h0 : 0 < h) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    h * (mg2 (blk θ q b) (mJ J) 1 o 0 h + 2 * δ * (θ / (b ^ 2 * q ^ 4)) * (mg1 (blk θ q b) (mJ J) 1 o 0 h ^ 2 * mgD (blk θ q b) (mJ J) 1 o 0 h))
      ≤ 2 * δ ^ 2 * (7 * (θ / (b ^ 2 * q ^ 4)) ^ 2 * (∑ y, G (blk θ q b) (mJ J) o y ^ 2) + θ ^ 2 / (b * q ^ 4)) * mg1 (blk θ q b) (mJ J) 1 o 0 0 ^ 2 * mg (blk θ q b) (mJ J) 1 o 0 h ^ 2 := by
  have I := blk_law θ q b
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have bq : (0 : ℝ) < b * q := by positivity
  have enb : ∀ h, nb θ q J b h = us (blk θ q b) (mJ J) 1 0 h := fun h => by unfold nb us; rw [Ks0]
  have G0 : ∀ a c, ∫ φ, φ a * φ c ∂nb θ q J b 0 = G (blk θ q b) (mJ J) a c := fun a c => by
    unfold nb
    rw [st_val]
    simp only [lin, zero_mul, sum_const_zero, add_zero]
    rfl
  have g0 : ∀ u k, ∫ φ, φ u * φ k ∂nu θ q J sJ b 0 = G (ising 1) (mt (KB θ q J sJ b)) u k := fun a c => by
    unfold nu
    rw [st_val]
    simp only [lin, zero_mul, sum_const_zero, add_zero]
    rfl
  set L : V × Fin b → V × Fin b → ℝ≥0 := fun u v => if u.1 = v.1 ∧ u.2 ≠ v.2 then θ / 2 else 0 with hL
  have hL' := half_le (L := L) (K := KB θ q J sJ b) (fun x => by simp [hL]) fun x y xy => by
    rw [KB_mk]
    have xy' : ¬(x.1 = y.1 ∧ x.2 = y.2) := fun h => xy (Prod.ext h.1 h.2)
    rw [ite_eq_right xy']
    by_cases c : x.1 = y.1
    · have c2 : x.2 ≠ y.2 := fun h => xy' ⟨c, h⟩
      simp only [hL, c, c2, c2.symm, ne_eq, not_false_eq_true, and_self, ite_true, add_halves]
      exact le_self_add
    · simp only [hL, c, Ne.symm c, false_and, ite_false, add_zero]; exact zero_le
  obtain ⟨H', hH'⟩ : ∃ H' : ℝ≥0, (H' : ℝ) = h * q := ⟨⟨h * q, by positivity⟩, rfl⟩
  set m := mg (blk θ q b) (mJ J) 1 o 0 h with hm
  set c := mg1 (blk θ q b) (mJ J) 1 o 0 h with hc
  set x := mg1 (blk θ q b) (mJ J) 1 o 0 0 with hx
  have key := field_const (K₀ := KB θ q J sJ b) KB_diag hL' δ0 δ1 H' (m := m / (b * q)) (c := h * c / (b * q)) (x := h * x / (b * q))
    (fun u => by
      rw [hH', eq_div_iff bq.ne', mul_comm]
      have := r1 (θ := θ) (q := q) (J := J) (sJ := sJ) h u.1 u.2
      rw [enb, mn_eq I H] at this
      exact this)
    (fun u => by
      rw [hH', eq_div_iff bq.ne']
      have := r2 (θ := θ) (q := q) (J := J) (sJ := sJ) h u.1 u.2
      rw [enb, cv_sum_eq I H] at this
      rw [hc, ← this]; unfold nu; ring)
    (fun u => by
      rw [hH', eq_div_iff bq.ne']
      have := r2 (θ := θ) (q := q) (J := J) (sJ := sJ) 0 u.1 u.2
      rw [enb, cv_sum_eq I H] at this
      have z : ∀ y, cv (nu θ q J sJ b 0) u y = G (ising 1) (mt (KB θ q J sJ b)) u y := fun y => by
        rw [← g0]
        unfold cv
        have := mn_zero (ising_law 1) (mt (KB θ q J sJ b)) u
        unfold mn at this
        have e : nu θ q J sJ b 0 = st (ising 1) (mt (KB θ q J sJ b)) 0 := by unfold nu; simp only [zero_mul]; rfl
        rw [e, this, zero_mul, sub_zero]
      simp only [Prod.mk.eta, z] at this
      rw [hx, ← this]; ring)
  rw [hH'] at key
  change (h * q) ^ 3 * ∑ o, ∑ y, ∑ z, k3 (nu θ q J sJ b h) o y z + 2 * δ * _ ^ 2 * (h * q * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (nu θ q J sJ b h) y u v) ≤ _ at key
  have t1 : (q : ℝ) ^ 3 * ∑ u, ∑ y, ∑ z, k3 (nu θ q J sJ b h) u y z = Fintype.card V * mg2 (blk θ q b) (mJ J) 1 o 0 h := by
    have e : ∀ u : V × Fin b, ∑ y, ∑ z, k3 (nu θ q J sJ b h) u y z = mg2 (blk θ q b) (mJ J) 1 o 0 h / (b * q ^ 3) := fun u => by
      have := r3 (θ := θ) (q := q) (J := J) (sJ := sJ) h u.1 u.2
      rw [enb, k3_sum_eq I H] at this
      rw [← this]; field_simp
    rw [sum_congr rfl fun u _ => e u, Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have t2 : (q : ℝ) * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (nu θ q J sJ b h) y u v = θ / q ^ 2 * (Fintype.card V * mgD (blk θ q b) (mJ J) 1 o 0 h) := by
    have dg : ∀ u y, ct3 (nu θ q J sJ b h) y u u = 0 := fun u y => by
      have := gh_c2 (K₀ := KB θ q J sJ b) (H := fun _ => H') KB_diag y u u
      have e : stI (KB θ q J sJ b) (fun _ => H') = nu θ q J sJ b h := by unfold stI nu; simp only [hH']
      rw [e] at this
      refine Eq.trans ?_ (this.symm.trans ?_)
      · rfl
      · rw [two]; unfold c2 Current.co
        have := (Ir_pos fun e => ((gk (KB θ q J sJ b) (fun _ => H') e : ℝ≥0) : ℝ)).ne'
        rw [add_zero, div_self this, mul_one, sub_self]
    have e1 : ∀ u v, (L u v : ℝ) * ∑ y, ct3 (nu θ q J sJ b h) y u v = if u.1 = v.1 then θ / 2 * ∑ y, ct3 (nu θ q J sJ b h) y u v else 0 := fun u v => by
      by_cases a : u.1 = v.1
      · by_cases a2 : u.2 = v.2
        · have : u = v := Prod.ext a a2
          subst this
          simp [dg]
        · simp [hL, a, a2]
      · simp [hL, a]
    have e2 : ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (nu θ q J sJ b h) y u v = ∑ a, θ / 2 * ∑ i, ∑ j, ∑ y, ct3 (nu θ q J sJ b h) y (a, i) (a, j) := by
      rw [sum_congr rfl fun u _ => sum_congr rfl fun v _ => e1 u v]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, sum_eq_single a (fun c _ h => by simp [Ne.symm h]) (by simp), mul_sum]
      exact sum_congr rfl fun j _ => ite_eq_left rfl
    have e3 : ∀ a, ∑ i, ∑ j, ∑ y, ct3 (nu θ q J sJ b h) y (a, i) (a, j) = (∑ d, ct3 (us (blk θ q b) (mJ J) 1 0 h) d a a) / q ^ 3 := fun a => by
      have := r5 (θ := θ) (q := q) (J := J) (sJ := sJ) (b := b) h a a
      rw [enb] at this
      simp only [← mul_sum] at this
      rw [← this]; field_simp
    have e4 : ∑ a, ∑ d, ct3 (us (blk θ q b) (mJ J) 1 0 h) d a a = 2 * (Fintype.card V * mgD (blk θ q b) (mJ J) 1 o 0 h) := by
      have : ∀ y, 1 / 2 * ∑ u, ∑ v, (1 : Matrix V V ℝ) u v * ct3 (us (blk θ q b) (mJ J) 1 0 h) y u v = mgD (blk θ q b) (mJ J) 1 o 0 h := fun y => ct_sum_eq I H 0 h y
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at this
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← Finset.sum_const, ← sum_congr rfl fun y _ => this y, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [e2, ← mul_sum, sum_congr rfl fun a _ => e3 a, ← sum_div, e4]
    field_simp
  have t3 : Eq4 (fun u v => (L u v : ℝ)) (G (ising 1) (mt (KB θ q J sJ b)))
      ≤ ((θ : ℝ) / 2) ^ 2 * (7 * b ^ 2 * (Fintype.card V * (∑ y, G (blk θ q b) (mJ J) o y ^ 2) / (b * q ^ 2) ^ 2) + Fintype.card V * b ^ 3) := by
    have P0 : ∀ u v, 0 ≤ ∫ φ, φ u * φ v ∂nu θ q J sJ b 0 := fun u v => by
      rw [g0]; exact Spin.G_nonneg (ising_law 1) (fun _ _ => NNReal.coe_nonneg _) _ _
    have bq2 : (0 : ℝ) < b * q ^ 2 := by positivity
    have R1 : ∀ a c p, ∑ i, G (ising 1) (mt (KB θ q J sJ b)) (a, i) (c, p) = G (blk θ q b) (mJ J) a c / (b * q ^ 2) := fun a c p => by
      have := r4 (θ := θ) (q := q) (J := J) (sJ := sJ) (b := b) 0 a c p
      rw [G0] at this
      simp only [g0] at this
      rw [← this]; field_simp
    refine (eq4_blk hb (θ := (θ : ℝ) / 2) (by positivity) (t := fun a c => G (blk θ q b) (mJ J) a c / (b * q ^ 2)) (fun _ _ => NNReal.coe_nonneg _) (fun u v => ?_) (fun u v => ?_) R1 (fun a i c => ?_) (fun u => ?_)
      (fun u k ne => ?_)).trans_eq ?_
    · by_cases a : u.1 = v.1
      · have : (0 : ℝ) ≤ θ / 2 := by positivity
        by_cases a2 : u.2 = v.2 <;> simp [hL, a, a2, this]
      · simp [hL, a]
    · rw [← g0]; exact P0 u v
    · rw [show G (blk θ q b) (mJ J) a c = G (blk θ q b) (mJ J) c a from Spin.G_symm _ _ _ _, ← R1 c a i]
      exact sum_congr rfl fun p _ => Spin.G_symm _ _ _ _
    · have := gh2 (K₀ := KB θ q J sJ b) (H := 0) KB_diag u u
      rw [two, rc_zero] at this
      rw [← g0, this]
      unfold stI nu
      simp
    · rw [le_div_iff₀ bq2]
      have := r6 (θ := θ) (q := q) (J := J) (sJ := sJ) 0 P0 ne
      rw [G0, g0] at this
      linarith
    · have e : ∀ a, ∑ y, G (blk θ q b) (mJ J) a y ^ 2 = ∑ y, G (blk θ q b) (mJ J) o y ^ 2 := fun a => by
        have := G2_sum_eq I H 0 a
        rwa [Ks0] at this
      simp only [div_pow, ← sum_div, e, Finset.sum_const, card_univ, nsmul_eq_mul]
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  have key2 := key.trans (mul_le_mul_of_nonneg_left t3 (by positivity))
  have k1 : (h * q) ^ 3 * ∑ u, ∑ y, ∑ z, k3 (nu θ q J sJ b h) u y z = h ^ 3 * (Fintype.card V * mg2 (blk θ q b) (mJ J) 1 o 0 h) := by rw [← t1]; ring
  have k2 : h * q * ∑ u, ∑ v, (L u v : ℝ) * ∑ y, ct3 (nu θ q J sJ b h) y u v = h * (θ / q ^ 2 * (Fintype.card V * mgD (blk θ q b) (mJ J) 1 o 0 h)) := by rw [← t2]; ring
  rw [k1, k2] at key2
  generalize (∑ y, G (blk θ q b) (mJ J) o y ^ 2) = B at key2 ⊢
  generalize mg2 (blk θ q b) (mJ J) 1 o 0 h = c' at key2 ⊢
  generalize mgD (blk θ q b) (mJ J) 1 o 0 h = D at key2 ⊢
  have p : 0 < h ^ 2 * Fintype.card V := by positivity
  refine le_of_mul_le_mul_left ?_ p
  refine (le_of_eq ?_).trans (key2.trans_eq ?_)
  · field_simp
  · field_simp; ring

end hom

end DSTriviality.GS
