import FixedCoupling.RgCon
import FixedCoupling.RgCon4

/-!
**Proposition 8 (T2, the contraction)** of `notes/t2_t4_norms.md`, on the torus `(ℤ/M)^d`: `con_T2`.

`Y` is the region `X^□` and `X` the set of the sites of the polymer, both given in the universal cover
`ℤ^d`; `con_pi` projects them to the torus. `F` is a smooth even function of the field on the torus that
depends on the field in `con_pi '' Y` only. `con_Loc Y X F` is `(Loc_X F)(X)` as a function of the field on
the torus: the sum over `x ∈ X` of the monomials `sY_mon` at `x`, with the coefficients `sY_loc` of
Proposition 1 of `t1_t7_localisation.md` (`RgSY5`). No property of `Loc` is assumed: that it is even of
degree at most 4 (`con_Loc_even`, `con_Loc_five`), that `F - Loc_X F` pairs to zero with the test
polynomials (`con_Loc_pair`), and that it is bounded (`con_Loc_bound`) is derived from `RgSY*`.

DIFFERENCE FROM THE TEXT.
* Any dimension `d`; `F` is real (`RgCon6` has complex `F`).
* The hypothesis on `X` is `hgeo`: the sites of `Y` are within `C₀ R` of the barycentre of `X`, and
  `hnear`: `Y` contains the cubes of side 3 around the sites of `X`. This covers a small polymer and a point
  (`RgCon6`). `C` depends on `d`, `P` and `C₀` only.
* "`j + 1 < N`" is used through `(4 C₀ + 10) R ≤ M` only.
* The norm is `norm_Phi`, with products of at most `P ≥ 3` differences; `R ≥ 1`, `L ≥ 2` are real numbers.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {d M : ℕ}

/-! ### Fields on the region in the cover and on the torus -/

/-- A field on `Y`, put on the torus. -/
noncomputable def con_push (M : ℕ) (Y : Finset (sY_Site d)) : (Y → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ) where
  toFun ψ t := ∑ y : Y, if con_pi (M := M) (y : sY_Site d) = t then ψ y else 0
  map_add' ψ ψ' := by
    ext t; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  map_smul' r ψ := by
    ext t; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- A field on the torus, read on `Y`. -/
def con_pull (M : ℕ) (Y : Finset (sY_Site d)) : (norm_Site d M → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun φ := sY_res Y (con_lift φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `F` as a function of the field on `Y ⊆ ℤ^d`. -/
noncomputable def con_FZ (Y : Finset (sY_Site d)) (F : (norm_Site d M → ℝ) → ℝ) : (Y → ℝ) → ℝ :=
  fun ψ => F (con_push M Y ψ)

/-- `(Loc_X F)(X)` as a function of the field on the torus. -/
noncomputable def con_Loc (Y X : Finset (sY_Site d)) (F : (norm_Site d M → ℝ) → ℝ)
    (φ : norm_Site d M → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ S, sY_loc X (con_FZ Y F) S * sY_mon S (con_lift φ) x

section reg
variable {Y X : Finset (sY_Site d)}

lemma con_push_apply (hinj : Set.InjOn (con_pi (M := M)) (Y : Set (sY_Site d))) (f : sY_Site d → ℝ)
    {y : sY_Site d} (hy : y ∈ Y) : con_push M Y (sY_res Y f) (con_pi y) = f y := by
  change ∑ y' : Y, (if con_pi (M := M) (y' : sY_Site d) = con_pi y then f y' else 0) = f y
  rw [Finset.sum_eq_single ⟨y, hy⟩]
  · simp
  · intro y' _ hne
    rw [ite_eq_right]
    intro e; exact hne (Subtype.ext (hinj y'.2 hy e))
  · simp

lemma con_mon_res {x : sY_Site d} (h : sY_Near Y x) (S : sY_Idx d) (f : sY_Site d → ℝ) :
    sY_mon S (sY_ext Y (sY_res Y f)) x = sY_mon S f x := by
  obtain ⟨h0, h1, h2, _⟩ := sY_near_mem h
  cases S <;> simp only [sY_mon, sY_ext_res _ h0, sY_ext_res _ (h1 _), sY_ext_res _ (h2 _),
    sY_D_res h, sY_DD_res h]

lemma con_Loc_eq (hnear : ∀ x ∈ X, sY_Near Y x) (F : (norm_Site d M → ℝ) → ℝ) :
    con_Loc Y X F = fun φ => sY_G Y X (sY_loc X (con_FZ Y F)) (con_pull M Y φ) := by
  funext φ
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun S _ => ?_
  exact congrArg _ (con_mon_res (hnear x hx) S _).symm

variable [NeZero M]

lemma con_FZ_contDiff {F : (norm_Site d M → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (con_FZ Y F) := hF.comp (con_push M Y).toContinuousLinearMap.contDiff

omit [NeZero M] in
lemma con_FZ_even {F : (norm_Site d M → ℝ) → ℝ} (eF : ∀ φ, F (-φ) = F φ) (ψ : Y → ℝ) :
    con_FZ Y F (-ψ) = con_FZ Y F ψ := by simp [con_FZ, eF]

lemma con_FZ_diff {F : (norm_Site d M → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (v : Fin n → Y → ℝ) :
    iteratedFDeriv ℝ n (con_FZ Y F) 0 v = iteratedFDeriv ℝ n F 0 fun i => con_push M Y (v i) := by
  have := congrFun (congrArg DFunLike.coe ((con_push M Y).toContinuousLinearMap.iteratedFDeriv_comp_right
    hF 0 (con_le n))) v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at this
  exact this

lemma con_Loc_contDiff (hnear : ∀ x ∈ X, sY_Near Y x) (F : (norm_Site d M → ℝ) → ℝ) :
    ContDiff ℝ ∞ (con_Loc Y X F) := by
  rw [con_Loc_eq hnear]
  exact (sY_G_contDiff X _).comp (con_pull M Y).toContinuousLinearMap.contDiff

lemma con_Loc_diff (hnear : ∀ x ∈ X, sY_Near Y x) (F : (norm_Site d M → ℝ) → ℝ) (n : ℕ)
    (z : norm_Site d M → ℝ) (v : Fin n → norm_Site d M → ℝ) :
    iteratedFDeriv ℝ n (con_Loc Y X F) z v =
      iteratedFDeriv ℝ n (sY_G Y X (sY_loc X (con_FZ Y F))) (con_pull M Y z)
        fun i => con_pull M Y (v i) := by
  rw [con_Loc_eq hnear]
  have := congrFun (congrArg DFunLike.coe ((con_pull M Y).toContinuousLinearMap.iteratedFDeriv_comp_right
    (sY_G_contDiff X (sY_loc X (con_FZ Y F))) z (con_le n))) v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at this
  exact this

omit [NeZero M] in
/-- `Loc_X F` is even. -/
theorem con_Loc_even (hnear : ∀ x ∈ X, sY_Near Y x) (F : (norm_Site d M → ℝ) → ℝ)
    (φ : norm_Site d M → ℝ) : con_Loc Y X F (-φ) = con_Loc Y X F φ := by
  rw [con_Loc_eq hnear]; simp only [map_neg, sY_G_even]

/-- A smooth homogeneous function of degree `m < n` has no derivatives of order `n`. -/
lemma con_homog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {m n : ℕ}
    (hG : ContDiff ℝ n G) (h : ∀ (t : ℝ) φ, G (t • φ) = t ^ m * G φ) (hmn : m < n) (z : E)
    (v : Fin n → E) : iteratedFDeriv ℝ n G z v = 0 := by
  have key : ∀ t : ℝ, t ≠ 0 → t ^ (n - m) * iteratedFDeriv ℝ n G (t • z) v = iteratedFDeriv ℝ n G z v := by
    intro t ht
    have h1 := congrFun (congrArg DFunLike.coe ((t • ContinuousLinearMap.id ℝ E).iteratedFDeriv_comp_right
      hG z le_rfl)) v
    have h2 : G ∘ (t • ContinuousLinearMap.id ℝ E) = t ^ m • G := by
      ext φ; simpa using h t φ
    rw [h2, iteratedFDeriv_const_smul_apply hG.contDiffAt] at h1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h1
    have h3 : (fun i => (t • ContinuousLinearMap.id ℝ E) (v i)) = fun i => t • v i := by ext i; simp
    rw [h3, ContinuousMultilinearMap.map_smul_univ] at h1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      _root_.smul_apply] at h1
    have h1 : t ^ m * iteratedFDeriv ℝ n G z v = t ^ n * iteratedFDeriv ℝ n G (t • z) v := h1
    have h4 : t ^ n = t ^ m * t ^ (n - m) := by rw [← pow_add]; congr 1; omega
    rw [h4, mul_assoc] at h1
    exact (mul_left_cancel₀ (pow_ne_zero m ht) h1).symm
  have hc : Continuous fun t : ℝ => t ^ (n - m) * iteratedFDeriv ℝ n G (t • z) v := by
    have := hG.continuous_iteratedFDeriv (le_refl (n : WithTop ℕ∞))
    have h2 : Continuous fun t : ℝ => iteratedFDeriv ℝ n G (t • z) v :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ v).continuous.comp
        (this.comp (continuous_id.smul continuous_const))
    exact (continuous_id.pow _).mul h2
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_pow (by omega : n - m ≠ 0), zero_mul] at hl
  have hr : Filter.Tendsto (fun t : ℝ => t ^ (n - m) * iteratedFDeriv ℝ n G (t • z) v)
      (nhdsWithin 0 {0}ᶜ) (nhds (iteratedFDeriv ℝ n G z v)) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => (key t ht).symm)
  exact tendsto_nhds_unique hr hl

/-- `Loc_X F` has degree at most 4 in the field. -/
theorem con_Loc_five (hnear : ∀ x ∈ X, sY_Near Y x) (F : (norm_Site d M → ℝ) → ℝ)
    (ψ : norm_Site d M → ℝ) : iteratedFDeriv ℝ 5 (con_Loc Y X F) ψ = 0 := by
  ext v
  rw [con_Loc_diff hnear, sY_G_diff]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun S _ => ?_
  rw [con_homog (sY_mon_contDiff S x) (fun t φ => sY_mon_homog S x t φ) (by cases S <;> simp [sY_deg]),
    mul_zero]

/-- Directions that agree on the region give the same derivative. -/
lemma con_dir {F : (norm_Site d M → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hdep : norm_Dep F (con_pi '' (Y : Set (sY_Site d)))) {n : ℕ} (g g' : Fin n → norm_Site d M → ℝ)
    (h : ∀ i, ∀ y ∈ Y, g i (con_pi y) = g' i (con_pi y)) :
    iteratedFDeriv ℝ n F 0 g = iteratedFDeriv ℝ n F 0 g' := by
  have := norm_deriv_quot (hF.of_le (con_le n)) (norm_Dep_van hdep) 0 g' (fun i => g i - g' i) (by
    rintro i _ ⟨y, hy, rfl⟩
    simp [h i y hy])
  rw [← this]; congr 1; ext i; simp

/-- Test polynomials on the torus: equal to a polynomial of degree at most `k` on the region. -/
def con_PolT (M : ℕ) (Y : Finset (sY_Site d)) (k : ℕ) : Set (norm_Site d M → ℝ) :=
  {g | ∃ q : sY_Site d → ℝ, con_Pol k q ∧ ∀ y ∈ Y, g (con_pi y) = q y}

/-- **T1**: `F - Loc_X F` pairs to zero with the test polynomials. -/
theorem con_Loc_pair (hnear : ∀ x ∈ X, sY_Near Y x) (h0 : X.Nonempty)
    (hinj : Set.InjOn (con_pi (M := M)) (Y : Set (sY_Site d))) {F : (norm_Site d M → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (eF : ∀ φ, F (-φ) = F φ)
    (hdep : norm_Dep F (con_pi '' (Y : Set (sY_Site d)))) (n : ℕ) (g : Fin n → norm_Site d M → ℝ)
    (r : Fin n → ℕ) (hg : ∀ i, g i ∈ con_PolT M Y (r i)) (hr : ∑ i, r i + n < 5) :
    iteratedFDeriv ℝ n (fun ψ => F ψ - con_Loc Y X F ψ) 0 g = 0 := by
  choose q hq hgq using hg
  choose Q hQd hQ using hq
  have hloc := (sY_loc_iff hnear h0 ((con_FZ_contDiff (Y := Y) hF).of_le (con_le 4)) (con_FZ_even eF)
    (sY_loc X (con_FZ Y F))).2 rfl n (fun y => ∏ i, q i (y i))
    ⟨∏ i, MvPolynomial.rename (fun μ => (i, μ)) (Q i), .inr (by
      have h1 := MvPolynomial.totalDegree_finsetProd univ
        fun i => MvPolynomial.rename (fun μ => (i, μ)) (Q i)
      have h2 : ∑ i, (MvPolynomial.rename (fun μ => (i, μ)) (Q i)).totalDegree ≤ ∑ i, r i :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_rename_le _ _).trans (hQd i)
      omega), fun y => by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [MvPolynomial.eval_rename, hQ]; rfl⟩
  rw [sY_pr_prod, sY_pr_prod] at hloc
  have hloc := mul_left_cancel₀ (by positivity) hloc
  rw [con_FZ_diff hF] at hloc
  rw [show (fun ψ => F ψ - con_Loc Y X F ψ) = F - con_Loc Y X F from rfl,
    iteratedFDeriv_sub_apply (hF.of_le (con_le n)).contDiffAt
      ((con_Loc_contDiff hnear F).of_le (con_le n)).contDiffAt,
    _root_.sub_apply, con_Loc_diff hnear, map_zero, sub_eq_zero]
  rw [con_dir hF hdep g (fun i => con_push M Y (sY_res Y (q i))) fun i y hy => by
    rw [con_push_apply hinj _ hy, hgq i y hy], hloc]
  congr 1; ext i y
  exact (hgq i y y.2).symm
end reg

/-- The projection is injective on the region. -/
lemma con_inj {Y : Finset (sY_Site d)} (z : Fin d → ℝ) {ρ : ℝ} (hY : ∀ y ∈ Y, ∀ i, |(y i : ℝ) - z i| ≤ ρ)
    (hM : 2 * ρ < M) : Set.InjOn (con_pi (M := M)) (Y : Set (sY_Site d)) := by
  intro y hy y' hy' e
  ext i
  have h1 : (M : ℤ) ∣ y' i - y i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e i)
  by_contra hne
  have h2 : (M : ℝ) ≤ |(y' i : ℝ) - y i| := by
    have := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))) ((dvd_abs _ _).2 h1)
    exact_mod_cast this
  have h3 := abs_sub_le (y' i : ℝ) (z i) (y i)
  rw [abs_sub_comm (z i) (y i : ℝ)] at h3
  linarith [hY y hy i, hY y' hy' i]

/-- **T1**, the bound of `Loc` on the torus, order by order. -/
theorem con_Loc_bound (d : ℕ) {P : ℕ} (hP : 2 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0), h ≠ 0 → 1 ≤ R → (4 * C0 + 10) * R ≤ M →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (norm_Site d M → ℝ) → ℝ, ContDiff ℝ ∞ F → norm_Dep F (con_pi '' (Y : Set (sY_Site d))) →
    ∀ n, norm_A (norm_Phi h R P) (con_Loc Y X F) n 0 ≤ C * norm_A (norm_Phi h R P) F n 0 := by
  obtain ⟨C1, hC1, H1⟩ := sY_loc_bound d P C0
  obtain ⟨B, hB, H2⟩ := con_ext d P hC0
  let K : ℝ := Fintype.card (sY_Idx d)
  have hK : 1 ≤ K := by
    have : 0 < Fintype.card (sY_Idx d) := Fintype.card_pos_iff.2 ⟨sY_Idx.one⟩
    change (1 : ℝ) ≤ (Fintype.card (sY_Idx d) : ℝ)
    exact_mod_cast this
  have hC : 1 ≤ K * C1 * B ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hC1) (one_le_pow₀ hB)
  refine ⟨(K * C1 * B ^ 4).toNNReal, Real.one_le_toNNReal.2 hC, ?_⟩
  intro M _ h R hh hR hM Y X hnear h0 hgeo F hF hdep n
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hh0 : (0 : ℝ) < h := by positivity
  have hCR : 0 ≤ C0 * R := by positivity
  have hinj := con_inj (M := M) (sY_bar X) hgeo (by nlinarith)
  by_cases ht : norm_A (norm_Phi h R P) F n 0 = ⊤
  · rw [ht, ENNReal.mul_top]; · exact le_top
    · rw [ENNReal.coe_ne_zero]; exact (Real.toNNReal_pos.2 (by linarith)).ne'
  have hD : norm_D (norm_Phi h R P) F n 0 ≠ ⊤ := by
    rw [norm_D_eq]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ht
  set N := (norm_A (norm_Phi h R P) F n 0).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hDN : (norm_D (norm_Phi h R P) F n 0).toReal = n.factorial * N := by
    rw [norm_D_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  -- the bound for the function on the cover
  have hbd : sY_Bd P h R n (con_FZ Y F) (B ^ n * N) := by
    intro f A hf
    have hA : ∀ i, 0 ≤ A i := fun i => sY_nm_nonneg hh0 (hf i)
    choose g hg eg using fun i => H2 M h R hh hR (by linarith) (sY_bar X) (f i) (A i) (hA i)
      (fun l hl x _ => hf i l hl x)
    rw [con_FZ_diff hF, con_dir hF hdep _ g fun i y hy => by
      rw [con_push_apply hinj _ hy, eg i y (hgeo y hy)]]
    have := norm_apply_le _ F 0 hD g (fun i => B * A i) hg
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hDN,
      Real.norm_eq_abs] at this
    have hf0 : (0 : ℝ) < n.factorial := by positivity
    calc _ ≤ (n.factorial : ℝ)⁻¹ * ((B ^ n * ∏ i, A i) * (n.factorial * N)) := by gcongr
      _ = _ := by field_simp
  -- the coefficients
  have hG := sY_G_bound hP hh0 (by linarith : (0 : ℝ) < R) hnear (sY_loc X (con_FZ Y F)) n
  have hsum : (∑ S, if n = sY_deg S then |sY_loc X (con_FZ Y F) S| * X.card * (h : ℝ) ^ sY_deg S /
      (R : ℝ) ^ sY_dif S else 0) ≤ K * C1 * B ^ 4 * N := by
    have : ∀ S ∈ (Finset.univ : Finset (sY_Idx d)), (if n = sY_deg S then
        |sY_loc X (con_FZ Y F) S| * X.card * (h : ℝ) ^ sY_deg S / (R : ℝ) ^ sY_dif S else 0) ≤
        C1 * (B ^ 4 * N) := fun S _ => by
      split_ifs with hn
      · subst hn
        refine (H1 h R hh0 (by linarith) Y X hnear h0 hgeo _ ((con_FZ_contDiff hF).of_le (con_le 4)) S _
          (by positivity) hbd).trans ?_
        gcongr
        · cases S <;> simp [sY_deg]
      · positivity
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]; ring
  have key : norm_D (norm_Phi h R P) (con_Loc Y X F) n 0 ≤
      ENNReal.ofReal (n.factorial * (K * C1 * B ^ 4 * N)) := by
    refine norm_D_le fun g hg => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG (fun i => con_lift (g i)) (fun _ => 1) fun i => (con_Nm_iff hh _ zero_le_one).1 (hg i)
    rw [con_Loc_diff hnear, map_zero, Real.norm_eq_abs]
    have hf0 : (0 : ℝ) < n.factorial := by positivity
    rw [inv_mul_le_iff₀ hf0, Finset.prod_const_one, mul_one] at h1
    exact h1.trans (by gcongr)
  rw [norm_A]
  refine (mul_le_mul_right key _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (norm_fact_ne n) (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.ofReal_mul (by linarith), hN, ENNReal.ofReal_toReal ht]
  congr 1

/-- The decomposition of a test function on the torus, from the one on the lattice. -/
lemma con_dec_torus {P D : ℕ} {C0 B C : ℝ} (hC : 1 ≤ C)
    (H2 : ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0),
      h ≠ 0 → 1 ≤ R → (2 * (2 * C0) + 10) * R ≤ M → ∀ (z : Fin d → ℝ) (g : sY_Site d → ℝ) (A : ℝ), 0 ≤ A →
      con_Lc P h R z ((2 * C0 + 1 + 2 * P) * R) g A →
      ∃ G : norm_Site d M → ℝ, norm_Phi h R P G ≤ B * A ∧
        ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ 2 * C0 * R) → G (con_pi x) = g x)
    (H : ∀ (h h' R L : ℝ), 0 < h → 0 < h' → 1 ≤ R → 1 ≤ L → ∀ (x0 : sY_Site d) (f : sY_Site d → ℝ) (A : ℝ),
      0 ≤ A → sY_Nm P h' (L * R) f A → ∃ g : Fin (D + 2) → sY_Site d → ℝ, (∀ x, f x = ∑ k, g k x) ∧
        (∀ k, con_Lc P h R (fun i => (x0 i : ℝ)) ((2 * C0 + 1 + 2 * P) * R) (g k)
          (C * (h' / h * A / L ^ (k : ℕ)))) ∧
        ∀ k : Fin (D + 2), (k : ℕ) ≤ D → con_Pol k (g k))
    [NeZero M] {h h' R L : ℝ≥0} (hh : h ≠ 0) (hh' : h' ≠ 0) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hM : (4 * C0 + 10) * R ≤ M) {Y : Finset (sY_Site d)} (x0 : sY_Site d)
    (hY : ∀ y ∈ Y, ∀ i, |(y i : ℝ) - x0 i| ≤ 2 * C0 * R) (f : norm_Site d M → ℝ)
    (hf : norm_PhiY h' (L * R) P (con_pi '' (Y : Set (sY_Site d))) f ≤ 1) :
    ∃ g : Fin (D + 2) → norm_Site d M → ℝ, f = ∑ k, g k ∧
      (∀ k, norm_PhiY h R P (con_pi '' (Y : Set (sY_Site d))) (g k) ≤
        2 * B * C * ((h' / h : ℝ≥0) : ℝ) / (L : ℝ) ^ (k : ℕ)) ∧
      ∀ k : Fin (D + 2), (k : ℕ) ≤ D → g k ∈ con_PolT M Y k := by
  obtain ⟨w, hw, hfw⟩ := norm_inf_lt _ _ f (lt_of_le_of_lt hf one_lt_two)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : sY_Nm P h' (L * R) (con_lift (f + w)) 2 := by
    have := (con_Nm_iff hh' (f + w) zero_le_two).1 hfw.le
    simpa using this
  obtain ⟨g, e, hg, hpol⟩ := H h h' R L (by positivity) (by positivity) hR1 hL1 x0 _ 2 zero_le_two hN
  choose G hG eG using fun k => H2 M h R hh hR (by linarith) _ (g k) _ (by positivity) (hg k)
  set v : norm_Site d M → ℝ := f - ∑ k, G k with hv
  have hvan : v ∈ norm_van (con_pi '' (Y : Set (sY_Site d))) := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := e y
    have h2 : w (con_pi y) = 0 := hw _ ⟨y, hy, rfl⟩
    simp only [con_lift, Pi.add_apply, h2, add_zero] at h1
    simp only [hv, Pi.sub_apply, Finset.sum_apply, h1]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => (eG k y (hY y hy)).symm
  refine ⟨fun k => G k + if k = Fin.last (D + 1) then v else 0, ?_, fun k => ?_, fun k hk => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (Fin.last (D + 1))]; simp [hv]
  · have hmem : (if k = Fin.last (D + 1) then v else 0) ∈ norm_van (con_pi '' (Y : Set (sY_Site d))) := by
      split_ifs; exacts [hvan, Submodule.zero_mem _]
    refine (norm_inf_le_add _ _ _ (Submodule.neg_mem _ hmem)).trans ?_
    rw [add_neg_cancel_right]
    refine (hG k).trans_eq ?_
    push_cast; ring
  · have hne : k ≠ Fin.last (D + 1) := by rintro rfl; simp at hk
    refine ⟨g k, hpol k hk, fun y hy => ?_⟩
    simp only [ite_eq_right hne, add_zero]
    exact eG k y (hY y hy)

/-- **Proposition 8 (T2), the contraction**, on the torus. -/
theorem con_T2 (d : ℕ) {P : ℕ} (hP : 3 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ) [NeZero M] (h h' R L : ℝ≥0), h ≠ 0 → h' ≠ 0 → 1 ≤ R → 2 ≤ L → h' / h ≤ 2 / L →
    (4 * C0 + 10) * R ≤ M →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (norm_Site d M → ℝ) → ℝ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F (con_pi '' (Y : Set (sY_Site d))) → ∀ φ : norm_Site d M → ℝ,
    norm_T (norm_Phi h' (L * R) P) (fun ψ => F ψ - con_Loc Y X F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * R) P (con_pi '' (Y : Set (sY_Site d))) φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h R P) F (t • φ) := by
  obtain ⟨C1, hC1, H1⟩ := con_Loc_bound d (by omega : 2 ≤ P) hC0
  obtain ⟨B, hB, H2⟩ := con_ext d P (by positivity : 0 ≤ 2 * C0)
  obtain ⟨Ca, hCa, Ha⟩ := con_dec2 d hP (by positivity : 0 ≤ 2 * C0 + 1 + 2 * P)
  obtain ⟨Cb, hCb, Hb⟩ := con_dec0 d (by omega : 1 ≤ P) (by positivity : 0 ≤ 2 * C0 + 1 + 2 * P)
  set C := 2 * B * (Ca + Cb) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨(64 * C ^ 2 + 256 * C ^ 4) * (1 + C1) + 32, by positivity, ?_⟩
  intro M _ h h' R L hh hh' hR hL hθL hM Y X hnear h0 hgeo F hF eF hdep φ
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : 1 ≤ L := one_le_two.trans hL
  have hCR : 0 ≤ C0 * R := by positivity
  have hinj := con_inj (M := M) (sY_bar X) hgeo (by nlinarith)
  obtain ⟨x0, hx0⟩ := h0
  have hY : ∀ y ∈ Y, ∀ i, |(y i : ℝ) - x0 i| ≤ 2 * C0 * R := fun y hy i => by
    have h1 := hgeo y hy i
    have h2 := hgeo x0 (sY_near_mem (hnear x0 hx0)).1 i
    have h3 := abs_sub_le (y i : ℝ) (sY_bar X i) (x0 i)
    rw [abs_sub_comm (sY_bar X i)] at h3
    linarith
  set W := con_pi (M := M) '' (Y : Set (sY_Site d)) with hW
  have hQc := con_Loc_contDiff (M := M) hnear F
  have hQdep : norm_Dep (con_Loc Y X F) W := fun φ ψ hφ => by
    rw [con_Loc_eq hnear]
    simp only
    congr 1; ext y
    exact hφ _ ⟨y, y.2, rfl⟩
  have hEdep : norm_Dep (fun ψ => F ψ - con_Loc Y X F ψ) W := fun φ ψ hφ => by
    simp only [hdep φ ψ hφ, hQdep φ ψ hφ]
  have hA : ∀ {G : (norm_Site d M → ℝ) → ℝ}, ContDiff ℝ ∞ G → norm_Dep G W → ∀ n,
      norm_A (norm_PhiY h R P W) G n 0 = norm_A (norm_Phi h R P) G n 0 := fun hG hd n => by
    rw [norm_A, norm_A, norm_PhiY, norm_D_quot _ (hG.of_le (con_le n)) (norm_Dep_van hd)]
  have hmono : ∀ {D : ℕ} {c : ℝ}, 0 ≤ c → c ≤ Ca + Cb → ∀ k : Fin (D + 2),
      2 * B * c * ((h' / h : ℝ≥0) : ℝ) / (L : ℝ) ^ (k : ℕ) ≤ C * ((h' / h : ℝ≥0) : ℝ) / (L : ℝ) ^ (k : ℕ) :=
    fun h0 h1 k => by rw [hC]; gcongr
  have main := con_abs (p := norm_PhiY h R P W) (p' := norm_PhiY h' (L * R) P W) (θ := h' / h)
    (L := L) (C := C) (C₁ := C1) (div_ne_zero hh' hh) hL2 (by exact_mod_cast hθL) hCpos
    (norm_PhiY_le hh hh' (le_mul_of_one_le_left zero_le hL1) P W) hF hQc (con_Loc_five hnear F) eF
    (con_Loc_even hnear F) (con_PolT M Y)
    (fun n g r hg hr => con_Loc_pair hnear ⟨x0, hx0⟩ hinj hF eF hdep n g r hg hr)
    (fun n _ => by
      rw [hA hF hdep, hA hQc hQdep]
      exact H1 M h R hh hR hM Y X hnear ⟨x0, hx0⟩ hgeo F hF hdep n)
    (fun f hf => by
      obtain ⟨g, e, hg, hp⟩ := con_dec_torus hCa H2 Ha hh hh' hR hL1 hM x0 hY f hf
      exact ⟨g, e, fun k => (hg k).trans (hmono (by linarith) (by linarith) k), hp⟩)
    (fun f hf => by
      obtain ⟨g, e, hg, hp⟩ := con_dec_torus hCb H2 Hb hh hh' hR hL1 hM x0 hY f hf
      exact ⟨g, e, fun k => (hg k).trans (hmono (by linarith) (by linarith) k), hp⟩) φ
  rw [norm_PhiY, norm_T_quot _ (hF.sub hQc) (norm_Dep_van hEdep)] at main
  refine main.trans (le_of_eq ?_)
  congr 1
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  rw [norm_PhiY, norm_T_quot _ hF (norm_Dep_van hdep)]

end Rg
