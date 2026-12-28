import FixedCoupling.RgSY3

/-!
`t1_t7_localisation.md`, Section 2 and proof of Proposition 1: the pairing with all test polynomials
is determined by finitely many numbers.

`sY_Pi d n` is the space of polynomials in `n` lattice variables of total degree less than `5 - n`.
`sY_pair_iff`: two even functions have the same pairings with all test polynomials iff they agree at
zero field and have the same second derivative in the directions `(1,1)`, `(u_μ,1)`, `(u_μ u_ν,1)`,
`(u_μ,u_ν)` and the same fourth derivative in the direction `1`.

DIFFERENCE FROM THE TEXT. The text requires `F` smooth; here four continuous derivatives are enough.
Instead of a basis of symmetric polynomials the proof uses products of coordinate functions.
-/

open Finset

namespace Rg
open sY_Idx

variable {d : ℕ} {Y : Finset (sY_Site d)}

/-- Test polynomials of `n` sites: polynomials of total degree less than `5 - n`. -/
def sY_Pi (d n : ℕ) : Set ((Fin n → sY_Site d) → ℝ) :=
  {f | ∃ p : MvPolynomial (Fin n × Fin d) ℝ, (p = 0 ∨ p.totalDegree + n < 5) ∧
    ∀ y, f y = MvPolynomial.eval (fun q => (y q.1 q.2 : ℝ)) p}

/-- The defining property of `Loc_X F`: the sum over `X` of the monomials with the coefficients `c`
has the same pairings with all test polynomials as `F`. -/
def sY_IsLoc (X : Finset (sY_Site d)) (F : (Y → ℝ) → ℝ) (c : sY_Idx d → ℝ) : Prop :=
  ∀ n, ∀ f ∈ sY_Pi d n, sY_pr n F f = sY_pr n (sY_G Y X c) f

/-- Coordinate `μ` with origin `z`. -/
noncomputable def sY_u (z : Fin d → ℝ) (μ : Fin d) (x : sY_Site d) : ℝ := (x μ : ℝ) - z μ

/-- `F` and `G` have the same data at zero field. -/
structure sY_Same (z : Fin d → ℝ) (F G : (Y → ℝ) → ℝ) : Prop where
  h0 : F 0 = G 0
  h4 : sY_Q F = sY_Q G
  h1 : sY_B F 1 1 = sY_B G 1 1
  hu : ∀ μ, sY_B F (sY_u z μ) 1 = sY_B G (sY_u z μ) 1
  hs : ∀ μ ν, sY_B F (sY_u z μ * sY_u z ν) 1 = sY_B G (sY_u z μ * sY_u z ν) 1
  ht : ∀ μ ν, sY_B F (sY_u z μ) (sY_u z ν) = sY_B G (sY_u z μ) (sY_u z ν)

lemma sY_pr_odd {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (he : ∀ φ, F (-φ) = F φ) {n : ℕ}
    (hn : Odd n) (h4 : n ≤ 4) (f : (Fin n → sY_Site d) → ℝ) : sY_pr n F f = 0 := by
  have h := fun v => sY_homog (n := n) (hF.of_le (by exact_mod_cast h4)) (t := -1) (s := 1)
    (fun φ => by simpa using he φ) (by rw [hn.neg_one_pow]; norm_num) v
  simp [sY_pr, h]

lemma sY_monomial_two {σ : Type*} (m : σ →₀ ℕ) (h : m.degree ≤ 2) :
    m = 0 ∨ (∃ a, m = Finsupp.single a 1) ∨ ∃ a b, m = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  have step : ∀ m : σ →₀ ℕ, m ≠ 0 → ∃ a m', m = Finsupp.single a 1 + m' ∧ m.degree = 1 + m'.degree := by
    intro m hm
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hm
    have e : Finsupp.single a 1 + (m - Finsupp.single a 1) = m :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))
    refine ⟨a, m - Finsupp.single a 1, e.symm, ?_⟩
    conv_lhs => rw [← e, map_add, Finsupp.degree_single]
  by_cases h0 : m = 0
  · exact .inl h0
  obtain ⟨a, m', e, hd⟩ := step m h0
  by_cases h1 : m' = 0
  · exact .inr (.inl ⟨a, by simpa [h1] using e⟩)
  obtain ⟨b, m'', e', hd'⟩ := step m' h1
  have : m'' = 0 := (Finsupp.degree_eq_zero_iff m'').1 (by omega)
  exact .inr (.inr ⟨a, b, by rw [e, e', this, add_zero]⟩)

/-- A linear condition that holds for `1`, `U_a`, `U_a U_b` holds for all polynomials of degree at
most two. -/
lemma sY_deg_two {σ : Type*} [Fintype σ] (T : ((σ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (z : σ → ℝ)
    (h0 : T (fun _ => 1) = 0) (h1 : ∀ a, T (fun y => y a - z a) = 0)
    (h2 : ∀ a b, T (fun y => (y a - z a) * (y b - z b)) = 0)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) : T (fun y => MvPolynomial.eval y p) = 0 := by
  have hl : ∀ a, T (fun y => y a) = 0 := fun a => by
    have : (fun y : σ → ℝ => y a) = (fun y => y a - z a) + z a • fun _ => 1 := by ext y; simp
    rw [this, map_add, map_smul, h1, h0]; simp
  have hq : ∀ a b, T (fun y => y a * y b) = 0 := fun a b => by
    have : (fun y : σ → ℝ => y a * y b) = (fun y => (y a - z a) * (y b - z b)) +
        z a • (fun y => y b) + z b • (fun y => y a) - (z a * z b) • fun _ => 1 := by
      ext y; simp; ring
    rw [this, map_sub, map_add, map_add, map_smul, map_smul, map_smul, h2, hl, hl, h0]; simp
  have e : (fun y => MvPolynomial.eval y p) =
      ∑ m ∈ p.support, p.coeff m • fun y : σ → ℝ => ∏ i, y i ^ m i := by
    ext y; rw [MvPolynomial.eval_eq']; simp
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  classical
  have hd : m.degree ≤ 2 := (MvPolynomial.le_totalDegree hm).trans hp
  rw [map_smul]
  have hs : ∀ a (y : σ → ℝ), ∏ i, y i ^ (Finsupp.single a 1 : σ →₀ ℕ) i = y a := fun a y => by
    rw [Finset.prod_eq_single a] <;> simp +contextual [eq_comm]
  obtain rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ := sY_monomial_two m hd
  · simp [h0]
  · simp only [hs, hl, smul_zero]
  · simp only [_root_.add_apply, pow_add, Finset.prod_mul_distrib, hs, hq, smul_zero]

/-- The pairing in order `n` as a linear map in the test function, for fixed site arguments. -/
noncomputable def sY_prL (n : ℕ) (F : (Y → ℝ) → ℝ) :
    ((Fin n × Fin d → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := sY_pr n F fun y => f fun q => (y q.1 q.2 : ℝ)
  map_add' f g := sY_pr_add n F _ _
  map_smul' c f := sY_pr_smul n F c _

lemma sY_pr_one_two (F : (Y → ℝ) → ℝ) : sY_pr 2 F (fun _ => 1) = sY_B F 1 1 / 2 := by
  simpa using sY_pr_two F 1 1

lemma sY_pr_fst (F : (Y → ℝ) → ℝ) (v : sY_Site d → ℝ) :
    sY_pr 2 F (fun y => v (y 0)) = sY_B F v 1 / 2 := by
  simpa using sY_pr_two F v 1

lemma sY_pr_snd {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (v : sY_Site d → ℝ) :
    sY_pr 2 F (fun y => v (y 1)) = sY_B F v 1 / 2 := by
  rw [sY_B_symm hF]; simpa using sY_pr_two F 1 v

/-- Equality of all pairings with test polynomials is equality of the finitely many data. -/
theorem sY_pair_iff {F G : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (hG : ContDiff ℝ 4 G)
    (eF : ∀ φ, F (-φ) = F φ) (eG : ∀ φ, G (-φ) = G φ) (z : Fin d → ℝ) :
    (∀ n, ∀ f ∈ sY_Pi d n, sY_pr n F f = sY_pr n G f) ↔ sY_Same z F G := by
  constructor
  · intro h
    have c : ∀ n < 5, sY_pr n F (fun _ => 1) = sY_pr n G (fun _ => 1) := fun n hn =>
      h n _ ⟨1, .inr (by simpa using hn), fun y => by simp⟩
    have hX : ∀ (q : Fin 2 × Fin d) (r : ℝ),
        (MvPolynomial.X q - MvPolynomial.C r : MvPolynomial (Fin 2 × Fin d) ℝ).totalDegree ≤ 1 :=
      fun q r => (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X q).le
    have h2 : ∀ q q' : Fin 2 × Fin d, sY_pr 2 F (fun y => sY_u z q.2 (y q.1) * sY_u z q'.2 (y q'.1)) =
        sY_pr 2 G (fun y => sY_u z q.2 (y q.1) * sY_u z q'.2 (y q'.1)) := fun q q' =>
      h 2 _ ⟨(MvPolynomial.X q - MvPolynomial.C (z q.2)) * (MvPolynomial.X q' - MvPolynomial.C (z q'.2)),
        .inr (by have := MvPolynomial.totalDegree_mul
                   (MvPolynomial.X q - MvPolynomial.C (z q.2) : MvPolynomial (Fin 2 × Fin d) ℝ)
                   (MvPolynomial.X q' - MvPolynomial.C (z q'.2))
                 have := hX q (z q.2); have := hX q' (z q'.2); omega),
        fun y => by simp [sY_u]⟩
    have h1 : ∀ μ, sY_pr 2 F (fun y => sY_u z μ (y 0)) = sY_pr 2 G (fun y => sY_u z μ (y 0)) := fun μ =>
      h 2 _ ⟨MvPolynomial.X (0, μ) - MvPolynomial.C (z μ),
        .inr (by have := hX (0, μ) (z μ); omega), fun y => by simp [sY_u]⟩
    refine ⟨?_, ?_, ?_, fun μ => ?_, fun μ ν => ?_, fun μ ν => ?_⟩
    · simpa [sY_pr_zero] using c 0 (by norm_num)
    · have := c 4 (by norm_num); rw [sY_pr_four, sY_pr_four] at this; linarith
    · have := c 2 (by norm_num); rw [sY_pr_one_two, sY_pr_one_two] at this; linarith
    · have := h1 μ; rw [sY_pr_fst, sY_pr_fst] at this; linarith
    · have := h2 (0, μ) (0, ν)
      have e := fun F : (Y → ℝ) → ℝ => sY_pr_fst F (sY_u z μ * sY_u z ν)
      simp only [Pi.mul_apply] at e
      simp only [e] at this; linarith
    · have := h2 (0, μ) (1, ν)
      simp only [sY_pr_two] at this; linarith
  · rintro ⟨h0, h4, h1, hu, hs, ht⟩ n f ⟨p, hp, hf⟩
    obtain rfl | hp := hp
    · have : f = fun _ => 0 := by ext y; simp [hf]
      simp [this, sY_pr]
    have hn : n < 5 := by omega
    interval_cases n
    · rw [sY_pr_zero, sY_pr_zero, h0]
    · rw [sY_pr_odd hF eF (by decide) (by norm_num), sY_pr_odd hG eG (by decide) (by norm_num)]
    · have key := sY_deg_two (sY_prL 2 F - sY_prL 2 G) (fun q => z q.2) ?_ ?_ ?_ p (by omega)
      · rw [LinearMap.sub_apply, sub_eq_zero] at key
        rw [show f = _ from funext hf]; exact key
      · change sY_pr 2 F (fun _ => 1) - sY_pr 2 G (fun _ => 1) = 0
        rw [sY_pr_one_two, sY_pr_one_two, h1, sub_self]
      · rintro ⟨i, μ⟩
        change sY_pr 2 F (fun y => sY_u z μ (y i)) - sY_pr 2 G (fun y => sY_u z μ (y i)) = 0
        fin_cases i
        · exact sub_eq_zero.2 ((sY_pr_fst F _).trans (by rw [hu]; exact (sY_pr_fst G _).symm))
        · exact sub_eq_zero.2 ((sY_pr_snd hF _).trans (by rw [hu]; exact (sY_pr_snd hG _).symm))
      · rintro ⟨i, μ⟩ ⟨j, ν⟩
        change sY_pr 2 F (fun y => sY_u z μ (y i) * sY_u z ν (y j)) -
          sY_pr 2 G (fun y => sY_u z μ (y i) * sY_u z ν (y j)) = 0
        rw [sub_eq_zero]
        fin_cases i <;> fin_cases j
        · exact (sY_pr_fst F (sY_u z μ * sY_u z ν)).trans (by rw [hs]; exact (sY_pr_fst G _).symm)
        · exact (sY_pr_two F _ _).trans (by rw [ht]; exact (sY_pr_two G _ _).symm)
        · have e : ∀ F : (Y → ℝ) → ℝ, sY_pr 2 F (fun y => sY_u z μ (y 1) * sY_u z ν (y 0)) =
              sY_B F (sY_u z ν) (sY_u z μ) / 2 := fun F => by
            rw [← sY_pr_two]; congr 1; ext y; ring
          exact (e F).trans (by rw [ht]; exact (e G).symm)
        · exact (sY_pr_snd hF (sY_u z μ * sY_u z ν)).trans (by rw [hs]; exact (sY_pr_snd hG _).symm)
    · rw [sY_pr_odd hF eF (by decide) (by norm_num), sY_pr_odd hG eG (by decide) (by norm_num)]
    · obtain ⟨c, rfl⟩ : ∃ c, p = MvPolynomial.C c :=
        ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
      have : f = fun _ => c * 1 := by ext y; simp [hf]
      rw [this, sY_pr_smul, sY_pr_smul, sY_pr_four, sY_pr_four, h4]

end Rg
