import FixedCoupling.RgCon2

/-!
**The Taylor approximation in Step 1 of Proposition 8 (T2)** of `notes/t2_t4_norms.md`:
`f = P_0 + … + P_D + e`, with `P_k` the terms of Newton's formula of degree `k` at a site `x₀`, and

`‖P_k‖_(h,Φ) ≤ C (h₊/h) L^(-k)`, `‖e‖_(h,Φ) ≤ C (h₊/h) L^(-(D+1))` near `x₀`,

for test functions with `‖f‖_(h₊,Φ₊) ≤ 1`. `con_dec2` is `D = 2` (needs `p ≥ 3` differences in the norm),
`con_dec0` is `D = 0`. With `(h₊/h)^n`, `h₊/h ≤ 2/L`, these give the total gain `L^(-5)` for `n = 2` and
`n = 4`.

DIFFERENCE FROM THE TEXT. Any dimension. `P_2` is written as `½ ∑_(μ,ν) D_μ D_ν f(x₀) (u_μ u_ν - δ_μν u_μ)`,
which is the text's `∑_(|α|=2) binom(x - x₀, α) D^α f(x₀)`. `R ≥ 1` and `L ≥ 1` are real numbers.
-/

open Finset

namespace Rg

variable {d : ℕ}

/-! ### Polynomials in the lattice variable -/

/-- Polynomials of degree at most `k` in the lattice variable. -/
def con_Pol (k : ℕ) (g : sY_Site d → ℝ) : Prop :=
  ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ k ∧ ∀ x, g x = MvPolynomial.eval (fun i => (x i : ℝ)) q

lemma con_Pol_const (k : ℕ) (c : ℝ) : con_Pol (d := d) k fun _ => c :=
  ⟨MvPolynomial.C c, by simp, fun x => by simp⟩

lemma con_Pol_u (z : Fin d → ℝ) (μ : Fin d) : con_Pol 1 (sY_u z μ) :=
  ⟨MvPolynomial.X μ - MvPolynomial.C (z μ),
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X μ).le,
    fun x => by simp [sY_u]⟩

lemma con_Pol_add {k : ℕ} {f g : sY_Site d → ℝ} (hf : con_Pol k f) (hg : con_Pol k g) :
    con_Pol k fun x => f x + g x := by
  obtain ⟨q, h1, h2⟩ := hf
  obtain ⟨q', h1', h2'⟩ := hg
  exact ⟨q + q', (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h1'), fun x => by simp [h2, h2']⟩

lemma con_Pol_mul {k k' : ℕ} {f g : sY_Site d → ℝ} (hf : con_Pol k f) (hg : con_Pol k' g) :
    con_Pol (k + k') fun x => f x * g x := by
  obtain ⟨q, h1, h2⟩ := hf
  obtain ⟨q', h1', h2'⟩ := hg
  exact ⟨q * q', (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h1'),
    fun x => by simp [h2, h2']⟩

lemma con_Pol_mono {k k' : ℕ} {f : sY_Site d → ℝ} (hf : con_Pol k f) (h : k ≤ k') : con_Pol k' f := by
  obtain ⟨q, h1, h2⟩ := hf
  exact ⟨q, h1.trans h, h2⟩

lemma con_Pol_smul {k : ℕ} (c : ℝ) {f : sY_Site d → ℝ} (hf : con_Pol k f) :
    con_Pol k fun x => c * f x := by
  simpa using con_Pol_mul (con_Pol_const 0 c) hf

lemma con_Pol_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → sY_Site d → ℝ}
    (hf : ∀ i, con_Pol k (f i)) : con_Pol k fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using con_Pol_const (d := d) k 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact con_Pol_add (hf a) ih

/-! ### Differences of the coordinate functions -/

lemma con_nab_const {l : List (Bool × Fin d)} (hl : l ≠ []) (c : ℝ) (x : sY_Site d) :
    sY_nab l (fun _ => c) x = 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => simp only [sY_nab, sub_self]; exact con_nab_zero l x

lemma con_u_stp (z : Fin d → ℝ) (μ : Fin d) (b : Bool × Fin d) (x : sY_Site d) :
    sY_u z μ (x + sY_stp b) = sY_u z μ x + sY_stp b μ := by simp [sY_u]; ring

lemma con_nab_u (z : Fin d → ℝ) (μ : Fin d) {l : List (Bool × Fin d)} (hl : 2 ≤ l.length)
    (x : sY_Site d) : sY_nab l (sY_u z μ) x = 0 := by
  match l, hl with
  | b :: b' :: l, _ =>
    have e : (fun x => sY_u z μ (x + sY_stp b) - sY_u z μ x) = fun _ => (sY_stp b μ : ℝ) := by
      ext x; rw [con_u_stp]; ring
    rw [sY_nab, e]; exact con_nab_const (by simp) _ _

/-- `u_μ u_ν - δ_μν u_μ`. -/
noncomputable def con_W (z : Fin d → ℝ) (μ ν : Fin d) (x : sY_Site d) : ℝ :=
  sY_u z μ x * sY_u z ν x - (if μ = ν then 1 else 0) * sY_u z μ x

lemma con_nab_W (z : Fin d → ℝ) (μ ν : Fin d) {l : List (Bool × Fin d)} (hl : 3 ≤ l.length)
    (x : sY_Site d) : sY_nab l (con_W z μ ν) x = 0 := by
  match l, hl with
  | b :: l, hl =>
    have hl : 2 ≤ l.length := by simpa using hl
    have e : (fun x => con_W z μ ν (x + sY_stp b) - con_W z μ ν x) = fun x =>
        ((sY_stp b ν : ℝ) * sY_u z μ x + (sY_stp b μ : ℝ) * sY_u z ν x) +
          ((sY_stp b μ : ℝ) * sY_stp b ν - (if μ = ν then 1 else 0) * sY_stp b μ) := by
      ext x; simp only [con_W, con_u_stp]; ring
    rw [sY_nab, e, con_nab_add, con_nab_add, con_nab_smul, con_nab_smul, con_nab_u z μ hl,
      con_nab_u z ν hl, con_nab_const (by intro h; simp [h] at hl)]
    ring

lemma con_u_e (z : Fin d → ℝ) (μ κ : Fin d) (x : sY_Site d) :
    sY_u z μ (x + sY_e κ) = sY_u z μ x + if κ = μ then 1 else 0 := by
  simp only [sY_u, sY_e, Pi.add_apply, Pi.single_apply, eq_comm (a := μ)]; push_cast; ring

lemma con_u_self (x0 : sY_Site d) (μ : Fin d) : sY_u (fun i => (x0 i : ℝ)) μ x0 = 0 := by simp [sY_u]

lemma con_W_one (z : Fin d → ℝ) (μ ν κ : Fin d) (x : sY_Site d) :
    sY_nab [(true, κ)] (con_W z μ ν) x =
      (if κ = ν then 1 else 0) * sY_u z μ x + (if κ = μ then 1 else 0) * sY_u z ν x := by
  simp only [sY_nab, sY_stp, ite_true, con_W, con_u_e]
  by_cases h1 : κ = μ <;> by_cases h2 : κ = ν <;> by_cases h3 : μ = ν <;> simp_all <;> ring

lemma con_W_two (z : Fin d → ℝ) (μ ν κ l : Fin d) (x : sY_Site d) :
    sY_nab [(true, κ), (true, l)] (con_W z μ ν) x =
      (if κ = ν then 1 else 0) * (if l = μ then 1 else 0) +
        (if κ = μ then 1 else 0) * (if l = ν then 1 else 0) := by
  have : sY_nab [(true, κ), (true, l)] (con_W z μ ν) x =
      sY_nab [(true, κ)] (con_W z μ ν) (x + sY_e l) - sY_nab [(true, κ)] (con_W z μ ν) x := rfl
  rw [this, con_W_one, con_W_one, con_u_e, con_u_e]; ring

lemma con_u_one (z : Fin d → ℝ) (μ κ : Fin d) (x : sY_Site d) :
    sY_nab [(true, κ)] (sY_u z μ) x = if κ = μ then 1 else 0 := by
  simp only [sY_nab, sY_stp, ite_true, con_u_e]; ring

/-! ### Bounds of the coordinate functions near `x₀` -/

lemma con_coord (d p : ℕ) (K : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h R : ℝ), 0 < h → 1 ≤ R →
    ∀ z : Fin d → ℝ, (∀ μ, con_Lc p h R z (K * R) (sY_u z μ) (B * R / h)) ∧
      ∀ μ ν, con_Lc p h R z (K * R) (con_W z μ ν) (2 * (B * R ^ 2 / h)) := by
  obtain ⟨B, hB, hcut⟩ := sY_cut d p (K + p)
  refine ⟨B, hB, fun h R hh hR z => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨c1, c2⟩ := hcut h R hh hR0 z
  have hρ : K * R + p ≤ (K + p) * R := by
    have : (p : ℝ) ≤ p * R := le_mul_of_one_le_right (Nat.cast_nonneg _) hR
    linarith
  have u1 : ∀ μ, con_Lc p h R z (K * R) (sY_u z μ) (B * R / h) := fun μ => by
    obtain ⟨f, hf, e⟩ := c1 μ
    exact con_Lc_of_Nm hf hρ e
  refine ⟨u1, fun μ ν => ?_⟩
  obtain ⟨f, hf, e⟩ := c2 μ ν
  have a := con_Lc_of_Nm (g := fun x => sY_u z μ x * sY_u z ν x) hf hρ e
  intro l hl x hx
  have i1 := a l hl x hx
  have i2 := u1 μ l hl x hx
  unfold con_W
  rw [con_nab_sub, con_nab_smul]
  have hδ : |(if μ = ν then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> simp
  have hle : h * (B * R / h) ≤ h * (B * R ^ 2 / h) := by
    have : R ≤ R ^ 2 := by nlinarith
    gcongr
  calc _ ≤ R ^ l.length * (|sY_nab l (fun x => sY_u z μ x * sY_u z ν x) x| +
        1 * |sY_nab l (sY_u z μ) x|) := by
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]; gcongr
    _ = R ^ l.length * |sY_nab l (fun x => sY_u z μ x * sY_u z ν x) x| +
        R ^ l.length * |sY_nab l (sY_u z μ) x| := by ring
    _ ≤ _ := by linarith

/-- A bound of the differences at `x` from the norm. -/
lemma con_Nm_le {p : ℕ} {h R : ℝ} {f : sY_Site d → ℝ} {A : ℝ} (hR : 0 < R) (hf : sY_Nm p h R f A)
    {l : List (Bool × Fin d)} (hl : l.length ≤ p) (x : sY_Site d) :
    |sY_nab l f x| ≤ h * A / R ^ l.length := by
  rw [le_div_iff₀ (by positivity), mul_comm]; exact hf l hl x

/-- The higher differences gain by the change of the scale. -/
lemma con_high {p m : ℕ} {h h' R L : ℝ} {f : sY_Site d → ℝ} {A : ℝ} (hh : 0 < h) (hh' : 0 < h') (hR : 0 < R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hf : sY_Nm p h' (L * R) f A) {l : List (Bool × Fin d)} (hl : l.length ≤ p)
    (hm : m ≤ l.length) (x : sY_Site d) :
    R ^ l.length * |sY_nab l f x| ≤ h * (h' / h * A / L ^ m) := by
  have hL0 : 0 < L := by linarith
  calc _ ≤ R ^ l.length * (h' * A / (L * R) ^ l.length) := by
        gcongr; exact con_Nm_le (by positivity) hf hl x
    _ = h' * A / L ^ l.length := by rw [mul_pow]; field_simp
    _ ≤ h' * A / L ^ m := by gcongr
    _ = _ := by field_simp

lemma con_const_Lc (p : ℕ) {h R ρ c a : ℝ} (hh : 0 < h) (hR : 0 < R) (z : Fin d → ℝ) (hc : |c| ≤ a) :
    con_Lc p h R z ρ (fun _ => c) (a / h) := by
  have h1 : con_Lc (d := d) p h R z ρ 1 (1 / h) := fun l hl x _ => sY_nm_one p hh l hl x
  have := con_Lc_smul hR.le h1 hc
  simpa [div_eq_mul_inv] using this

/-- **Taylor approximation to order 2** (`n = 2`): the remainder gains `L^(-3)`; `p ≥ 3`. -/
theorem con_dec2 (d : ℕ) {p : ℕ} (hp : 3 ≤ p) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (h h' R L : ℝ), 0 < h → 0 < h' → 1 ≤ R → 1 ≤ L → ∀ (x0 : sY_Site d) (f : sY_Site d → ℝ) (A : ℝ),
      0 ≤ A → sY_Nm p h' (L * R) f A → ∃ g : Fin (2 + 2) → sY_Site d → ℝ, (∀ x, f x = ∑ k, g k x) ∧
        (∀ k, con_Lc p h R (fun i => (x0 i : ℝ)) (K * R) (g k) (C * (h' / h * A / L ^ (k : ℕ)))) ∧
        ∀ k : Fin (2 + 2), (k : ℕ) ≤ 2 → con_Pol k (g k) := by
  obtain ⟨B, hB, hco⟩ := con_coord d p K
  set Q : ℝ := d * (K + 2) + 1 with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; have : 0 ≤ (d : ℝ) * (K + 2) := by positivity
                         linarith
  refine ⟨1 + d * B + d ^ 2 * B + Q ^ 3, by
    have : 0 ≤ d * B + d ^ 2 * B + Q ^ 3 := by positivity
    linarith, ?_⟩
  intro h h' R L hh hh' hR hL x0 f A hA hf
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  set z : Fin d → ℝ := fun i => (x0 i : ℝ) with hz
  obtain ⟨cu, cW⟩ := hco h R hh hR z
  set a : Fin d → ℝ := fun μ => sY_nab [(true, μ)] f x0 with ha
  set b : Fin d → Fin d → ℝ := fun μ ν => sY_nab [(true, μ), (true, ν)] f x0 with hb
  have hsymm : ∀ μ ν, b μ ν = b ν μ := fun μ ν => by
    simp only [hb, sY_nab, sY_stp, ite_true]
    rw [add_right_comm]; ring
  set P1 : sY_Site d → ℝ := fun x => ∑ μ, a μ * sY_u z μ x with hP1
  set P2 : sY_Site d → ℝ := fun x => ∑ μ, ∑ ν, b μ ν / 2 * con_W z μ ν x with hP2
  set e : sY_Site d → ℝ := fun x => f x - ((f x0 + P1 x) + P2 x) with he
  have hne : ∀ l : List (Bool × Fin d), ∀ x, sY_nab l e x = sY_nab l f x -
      ((sY_nab l (fun _ => f x0) x + ∑ μ, a μ * sY_nab l (sY_u z μ) x) +
        ∑ μ, ∑ ν, b μ ν / 2 * sY_nab l (con_W z μ ν) x) := by
    intro l x
    simp only [he, hP1, hP2]
    rw [con_nab_sub, con_nab_add, con_nab_add, con_nab_sum, con_nab_sum]
    simp only [con_nab_sum, con_nab_smul]
  have hC0 : 0 ≤ h' / h * A := by positivity
  have fin : ∀ {k : ℕ} {c : ℝ} {g : sY_Site d → ℝ}, c ≤ 1 + d * B + d ^ 2 * B + Q ^ 3 →
      con_Lc p h R z (K * R) g (c * (h' / h * A / L ^ k)) →
      con_Lc p h R z (K * R) g ((1 + d * B + d ^ 2 * B + Q ^ 3) * (h' / h * A / L ^ k)) :=
    fun hc hg => con_Lc_mono hh.le hg (by gcongr) le_rfl
  have hQ3 : 0 ≤ Q ^ 3 := by positivity
  have hdB : 0 ≤ d * B := by positivity
  have hdB2 : 0 ≤ (d : ℝ) ^ 2 * B := by positivity
  refine ⟨![fun _ => f x0, P1, P2, e], fun x => ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ, he]; ring
  · have g0 : con_Lc p h R z (K * R) (fun _ => f x0) (1 * (h' / h * A / L ^ 0)) := by
      have := con_const_Lc p (ρ := K * R) hh hR0 z (sY_nm_zero hf x0)
      convert this using 1; field_simp
    have g1 : con_Lc p h R z (K * R) P1 (d * B * (h' / h * A / L ^ 1)) := by
      have := con_Lc_sum univ hR0.le fun μ _ => con_Lc_smul hR0.le (cu μ)
        (con_Nm_le (by positivity) hf (l := [(true, μ)]) (by simp; omega) x0)
      refine con_Lc_mono hh.le this (le_of_eq ?_) le_rfl
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons,
        List.length_nil]
      field_simp; ring
    have g2 : con_Lc p h R z (K * R) P2 (d ^ 2 * B * (h' / h * A / L ^ 2)) := by
      have := con_Lc_sum univ hR0.le fun μ _ => con_Lc_sum univ hR0.le fun ν _ =>
        con_Lc_smul hR0.le (cW μ ν) (c := b μ ν / 2) (t := h' * A / (L * R) ^ 2 / 2) (by
          rw [abs_div, abs_two]
          have := con_Nm_le (by positivity) hf (l := [(true, μ), (true, ν)]) (by simp; omega) x0
          gcongr; exact this)
      refine con_Lc_mono hh.le this (le_of_eq ?_) le_rfl
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have g3 : con_Lc p h R z (K * R) e (Q ^ 3 * (h' / h * A / L ^ 3)) := by
      have h3 : ∀ l : List (Bool × Fin d), 3 ≤ l.length → ∀ x, sY_nab l e x = sY_nab l f x := by
        intro l hl x
        rw [hne, con_nab_const (by intro h; simp [h] at hl)]
        simp [con_nab_W z _ _ hl, con_nab_u z _ (by omega : 2 ≤ l.length)]
      set T := h' * A / (L * R) ^ 3 with hT
      have key := con_taylor e x0 (ρ := (K + 2) * R) (T := T) (by positivity) (by positivity)
        (by simp [he, hP1, hP2, con_W, hz, con_u_self])
        (fun κ => by
          rw [hne, con_nab_const (by simp)]
          simp only [con_u_one, con_W_one, hz, con_u_self]
          simp [ha])
        (fun κ l => by
          rw [hne, con_nab_const (by simp)]
          simp only [con_W_two, con_nab_u z _ (l := [(true, κ), (true, l)]) (by simp)]
          have := hsymm κ l
          simp [mul_add, Finset.sum_add_distrib]
          change b κ l - (b l κ / 2 + b κ l / 2) = 0
          rw [this]; ring)
        (fun μ ν κ x => by
          rw [h3 _ (by simp)]
          simpa using con_Nm_le (by positivity) hf (l := [(true, μ), (true, ν), (true, κ)]) (by simpa using hp) x)
      intro l hl x hx
      by_cases hl3 : 3 ≤ l.length
      · rw [h3 l hl3]
        refine (con_high hh hh' hR0 hL hA hf hl hl3 x).trans ?_
        gcongr
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hQ1)
      · obtain ⟨y, hy, ey⟩ := con_fwd l e x
        rw [ey]
        have hyb : ∀ i, |(y i : ℝ) - x0 i| ≤ (K + 2) * R := fun i => by
          have h1 : |(y i : ℝ) - x i| ≤ l.length := by exact_mod_cast hy i
          have h2 : (l.length : ℝ) ≤ 2 := by exact_mod_cast (by omega : l.length ≤ 2)
          calc |(y i : ℝ) - x0 i| = |((y i : ℝ) - x i) + (x i - x0 i)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
            _ ≤ _ := by have := hx i; simp only [hz] at this; nlinarith
        obtain ⟨k0, k1, k2⟩ := key y hyb
        have hQ' : (d : ℝ) * ((K + 2) * R) = (Q - 1) * R := by rw [hQ]; ring
        have q0 : 0 ≤ Q - 1 := by linarith
        have hp1 : ∀ m ≤ 3, (Q - 1) ^ m ≤ Q ^ 3 := fun m hm =>
          (pow_le_pow_left₀ q0 (by linarith) m).trans (pow_le_pow_right₀ hQ1 hm)
        have hTe : R ^ 3 * T = h * (h' / h * A / L ^ 3) := by rw [hT]; field_simp
        have hT0 : 0 ≤ R ^ 3 * T := by positivity
        have goal : ∀ m ≤ 3, (Q - 1) ^ m * (R ^ 3 * T) ≤ h * (Q ^ 3 * (h' / h * A / L ^ 3)) := fun m hm => by
          calc _ ≤ Q ^ 3 * (R ^ 3 * T) := by gcongr; exact hp1 m hm
            _ = _ := by rw [hTe]; ring
        rw [hQ'] at k0 k1 k2
        match l, hl3 with
        | [], _ =>
          refine le_trans ?_ (goal 3 le_rfl)
          simpa [sY_nab, mul_pow, mul_assoc] using k0
        | [(_, μ)], _ =>
          refine le_trans ?_ (goal 2 (by norm_num))
          calc _ ≤ R ^ 1 * (((Q - 1) * R) ^ 2 * T) := mul_le_mul_of_nonneg_left (k1 μ) (by positivity)
            _ = _ := by ring
        | [(_, μ), (_, ν)], _ =>
          refine le_trans ?_ (goal 1 (by norm_num))
          calc _ ≤ R ^ 2 * ((Q - 1) * R * T) := mul_le_mul_of_nonneg_left (k2 μ ν) (by positivity)
            _ = _ := by ring
        | _ :: _ :: _ :: _, hl3 => simp at hl3
    intro k
    fin_cases k
    · exact fin (by linarith) g0
    · exact fin (by linarith) g1
    · exact fin (by linarith) g2
    · exact fin (by linarith) g3
  · intro k hk
    fin_cases k
    · exact con_Pol_const 0 _
    · change con_Pol 1 P1
      exact con_Pol_sum univ fun μ => con_Pol_smul _ (con_Pol_u z μ)
    · change con_Pol 2 P2
      refine con_Pol_sum univ fun μ => con_Pol_sum univ fun ν => con_Pol_smul _ ?_
      have := con_Pol_add (con_Pol_mul (con_Pol_u z μ) (con_Pol_u z ν))
        (con_Pol_mono (con_Pol_smul (-(if μ = ν then 1 else 0)) (con_Pol_u z μ)) (by norm_num : 1 ≤ 1 + 1))
      convert this using 1; ext x; simp only [con_W]; ring
    · simp at hk

/-- **Taylor approximation to order 0** (`n = 4`): the remainder gains `L^(-1)`. -/
theorem con_dec0 (d : ℕ) {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (h h' R L : ℝ), 0 < h → 0 < h' → 1 ≤ R → 1 ≤ L → ∀ (x0 : sY_Site d) (f : sY_Site d → ℝ) (A : ℝ),
      0 ≤ A → sY_Nm p h' (L * R) f A → ∃ g : Fin (0 + 2) → sY_Site d → ℝ, (∀ x, f x = ∑ k, g k x) ∧
        (∀ k, con_Lc p h R (fun i => (x0 i : ℝ)) (K * R) (g k) (C * (h' / h * A / L ^ (k : ℕ)))) ∧
        ∀ k : Fin (0 + 2), (k : ℕ) ≤ 0 → con_Pol k (g k) := by
  have hdK : 0 ≤ (d : ℝ) * K := by positivity
  refine ⟨1 + d * K, by linarith, ?_⟩
  intro h h' R L hh hh' hR hL x0 f A hA hf
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have hC0 : 0 ≤ h' / h * A := by positivity
  refine ⟨![fun _ => f x0, fun x => f x - f x0], fun x => ?_, ?_, ?_⟩
  · simp
  · intro k
    fin_cases k
    · have := con_const_Lc p (ρ := K * R) hh hR0 (fun i => (x0 i : ℝ)) (sY_nm_zero hf x0)
      refine con_Lc_mono hh.le this ?_ le_rfl
      have e : h' * A / h = 1 * (h' / h * A / L ^ 0) := by field_simp
      rw [e]; gcongr; linarith
    · intro l hl x hx
      change R ^ l.length * |sY_nab l (fun x => f x - f x0) x| ≤ h * ((1 + d * K) * (h' / h * A / L ^ 1))
      by_cases hl0 : l = []
      · subst hl0
        have := con_path f x0 (ρ := K * R) (B := h' * A / (L * R)) (by positivity) (fun x _ μ => by
          simpa [sY_nab, sY_stp] using con_Nm_le (by positivity) hf (l := [(true, μ)]) (by simpa using hp) x) x hx
        simp only [sY_nab, List.length_nil, pow_zero, one_mul]
        refine this.trans ?_
        calc _ = h * (d * K * (h' / h * A / L ^ 1)) := by field_simp
          _ ≤ _ := by gcongr; linarith
      · rw [con_nab_sub, con_nab_const hl0, sub_zero]
        refine (con_high hh hh' hR0 hL hA hf hl (m := 1) (List.length_pos_iff.2 hl0) x).trans ?_
        gcongr
        exact le_mul_of_one_le_left (by positivity) (by linarith)
  · intro k hk
    fin_cases k
    · exact con_Pol_const 0 _
    · simp at hk

end Rg
