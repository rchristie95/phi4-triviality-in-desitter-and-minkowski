import FixedCoupling.RgStE1
/-!
# Package 5, file 5: 5d (invariance of the noise), 5e (factorisation)
-/
open Finset MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section inv
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- A linear isometry that preserves the covariance preserves every integral (no measurability is needed). -/
theorem stE_inv {S : Matrix V V ℝ} (hS : S.PosSemidef) (e : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ V) (A : Matrix V V ℝ)
    (h : ∀ ζ x, e ζ x = ∑ y, A x y * ζ y) (hA : A * S * Aᵀ = S) (F : EuclideanSpace ℝ V → ℂ) :
    ∫ ζ, F (e ζ) ∂(multivariateGaussian 0 S) = ∫ ζ, F ζ ∂(multivariateGaussian 0 S) := by
  have h1 : (e : EuclideanSpace ℝ V → EuclideanSpace ℝ V) = mom_L A := by
    funext ζ; ext x; rw [h]; rfl
  have h2 : (multivariateGaussian 0 S).map e.toHomeomorph.toMeasurableEquiv = multivariateGaussian 0 S := by
    have := mom_gauss_map hS A
    rw [hA, ← h1] at this
    exact this
  conv_rhs => rw [← h2]
  rw [integral_map_equiv]; rfl
theorem stE_inv_neg {S : Matrix V V ℝ} (hS : S.PosSemidef) (F : (V → ℝ) → ℂ) :
    ∫ ζ, F (-WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) = ∫ ζ, F (WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) :=
  stE_inv hS (LinearIsometryEquiv.neg ℝ) (-1) (fun ζ x => by simp [Matrix.one_apply]) (by simp) fun ζ => F (WithLp.ofLp ζ)
theorem stE_inv_perm {S : Matrix V V ℝ} (hS : S.PosSemidef) (π : Equiv.Perm V) (h : ∀ x y, S (π x) (π y) = S x y) (F : (V → ℝ) → ℂ) :
    ∫ ζ, F (fun x => WithLp.ofLp ζ (π x)) ∂(multivariateGaussian 0 S) = ∫ ζ, F (WithLp.ofLp ζ) ∂(multivariateGaussian 0 S) :=
  stE_inv hS (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm) (Matrix.of fun x y => if π x = y then 1 else 0)
    (fun ζ x => by simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']) (by
      ext x y
      simp [Matrix.mul_apply, h])
    fun ζ => F (WithLp.ofLp ζ)
end inv

section sym
variable {M : ℕ} (T : sY_Sym 4)
theorem stE_eps (i : Fin 4) : (T.ε i : ZMod M) * (T.ε i : ZMod M) = 1 := by
  rcases T.hε i with h | h <;> simp [h]
/-- The linear part of a symmetry. -/
def stE_rho (M : ℕ) (T : sY_Sym 4) : (Fin 4 → ZMod M) ≃+ (Fin 4 → ZMod M) where
  toFun x i := (T.ε i : ZMod M) * x (T.σ.symm i)
  invFun x i := (T.ε (T.σ i) : ZMod M) * x (T.σ i)
  left_inv x := by funext i; simp only [Equiv.symm_apply_apply]; rw [← mul_assoc, stE_eps, one_mul]
  right_inv x := by funext i; simp only [Equiv.apply_symm_apply]; rw [← mul_assoc, stE_eps, one_mul]
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
/-- A symmetry as a permutation of the sites. -/
def stE_perm (M : ℕ) (T : sY_Sym 4) : Equiv.Perm (norm_Site 4 M) := (stE_rho M T).toEquiv.trans (Equiv.addRight fun i => (T.t i : ZMod M))
theorem stE_perm_eq (x : norm_Site 4 M) : stE_perm M T x = st_act T x := rfl
theorem stE_rho_unit (i : Fin 4) : stE_rho M T (cov_unit M i) = cov_unit M (T.σ i) ∨ stE_rho M T (cov_unit M i) = -cov_unit M (T.σ i) := by
  have h : ∀ k, stE_rho M T (cov_unit M i) k = (T.ε (T.σ i) : ZMod M) * cov_unit M (T.σ i) k := fun k => by
    change (T.ε k : ZMod M) * (Pi.single i 1 : Fin 4 → ZMod M) (T.σ.symm k) = _ * (Pi.single (T.σ i) 1 : Fin 4 → ZMod M) k
    by_cases hk : k = T.σ i
    · subst hk; simp
    · have : T.σ.symm k ≠ i := fun h => hk (by rw [← h]; simp)
      simp [hk, this]
  rcases T.hε (T.σ i) with h1 | h1
  · left; funext k; rw [h, h1]; simp
  · right; funext k; rw [h, h1]; simp
end sym

theorem stE_psd {E : st_Env} (hE : E.Ok) : E.Γ.PosSemidef :=
  hE.sc.psd (cov_cut_f0 (by have := hE.hNc; omega)) (by have := hE.hNc; omega) (cov_f0_zero _)
/-- The covariance of the step is invariant under lattice isometries. -/
theorem stE_Gam_inv (E : st_Env) (T : sY_Sym 4) (x y : E.Site) : E.Γ (st_act T x) (st_act T y) = E.Γ x y := by
  have h1 : st_act T y - st_act T x = stE_rho (E.L ^ E.N) T (y - x) := by
    rw [map_sub]; funext i; simp only [Pi.sub_apply, st_act, stE_rho, AddEquiv.coe_mk, Equiv.coe_fn_mk]; ring
  change 1 * cov_Gam _ _ _ _ _ _ _ _ = 1 * cov_Gam _ _ _ _ _ _ _ _
  rw [h1, cov_Gam_iso (stE_rho (E.L ^ E.N) T) _ T.σ (stE_rho_unit T)]

/-- **5d.** -/
theorem st_5d : Spec5d := fun E hE F => ⟨stE_inv_neg (stE_psd hE) F, fun T =>
  stE_inv_perm (stE_psd hE) (stE_perm (E.L ^ E.N) T) (stE_Gam_inv E T) F⟩

section sep
variable {L N j : ℕ} [NeZero L]
/-- Sites in the neighbourhoods of blocks of scale `j` in `B`, `B'`, closer than `L^(j+1)/2`: then `B`, `B'` are equal or touch. -/
theorem stE_near (hL : 64 ≤ L) (hj : j + 1 ≤ N) {b b' : st_Blk L N j} {x y : norm_Site 4 (L ^ N)} (hx : x ∈ st_nb 15 b) (hy : y ∈ st_nb 15 b')
    (h : ∀ i, 2 * (y i - x i).valMinAbs.natAbs < L ^ (j + 1)) : st_up b = st_up b' ∨ (st_G L N (j + 1)).Adj (st_up b) (st_up b') := by
  obtain ⟨n, hn, rfl⟩ := hx
  obtain ⟨n', hn', rfl⟩ := hy
  have key : ∀ i, st_up b i = st_up b' i ∨ st_up b i = st_up b' i + 1 ∨ st_up b' i = st_up b i + 1 := fun i => by
    have c1 := stE_corner hj (rfl : st_up b = st_up b) i
    have c2 := stE_corner hj (rfl : st_up b' = st_up b') i
    have h1 := hn i; have h2 := hn' i; have h3 := h i
    simp only [sob_sh] at h1 h2
    set v : ℤ := (sob_pi (L ^ N) n' i - sob_pi (L ^ N) n i : ZMod (L ^ N)).valMinAbs with hv
    have h4 : ((v : ℤ) : ZMod (L ^ N)) = ((n' i - n i : ℤ) : ZMod (L ^ N)) := by
      rw [hv, ZMod.coe_valMinAbs]; push_cast; rfl
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h4
    have h5 : ((L ^ N : ℕ) : ℤ) = (L ^ (j + 1) : ℕ) * (L ^ (N - (j + 1)) : ℕ) := by
      rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
    have hR : (0 : ℤ) < (L ^ j : ℕ) := by exact_mod_cast pow_pos (NeZero.pos L) j
    have hR' : (64 : ℤ) * (L ^ j : ℕ) ≤ (L ^ (j + 1) : ℕ) := by
      rw [pow_succ, mul_comm (L ^ j)]; exact_mod_cast Nat.mul_le_mul_right _ hL
    have h6 : (2 * |v| : ℤ) < (L ^ (j + 1) : ℕ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h3
    have h7 := abs_lt.1 (show |v| < ((L ^ (j + 1) : ℕ) : ℤ) by have := abs_nonneg v; linarith)
    have h8 := (abs_le.1 (le_refl |v|))
    set B : ℤ := ((st_up b i).val : ℤ) with hB
    set B' : ℤ := ((st_up b' i).val : ℤ) with hB'
    have e1 : st_co (st_up b) i = (L ^ (j + 1) : ℕ) * B := by simp [st_co, hB]
    have e2 : st_co (st_up b') i = (L ^ (j + 1) : ℕ) * B' := by simp [st_co, hB']
    rw [e1] at c1; rw [e2] at c2
    rw [h5] at hm
    push_cast at h1 h2 hm c1 c2 hR hR' h6 h7 ⊢
    set Q : ℤ := (L : ℤ) ^ (j + 1)
    set R : ℤ := (L : ℤ) ^ j
    set D : ℤ := B' - B - (L : ℤ) ^ (N - (j + 1)) * m with hD
    have hQ : 0 < Q := by linarith
    have e3 : Q * D = (n' i - n i) - v - Q * (L : ℤ) ^ (N - (j + 1)) * m + Q * B' - Q * B - (n' i - n i) + v := by rw [hD]; ring
    have h9 : Q * D < Q * 2 := by nlinarith [h1.1, h1.2, h2.1, h2.2, c1.1, c1.2, c2.1, c2.2, h8.1, h8.2]
    have h10 : Q * (-2) < Q * D := by nlinarith [h1.1, h1.2, h2.1, h2.2, c1.1, c1.2, c2.1, c2.2, h8.1, h8.2]
    have h11 := lt_of_mul_lt_mul_left h9 hQ.le
    have h12 := lt_of_mul_lt_mul_left h10 hQ.le
    have h13 : st_up b' i = st_up b i + ((D : ℤ) : ZMod (L ^ (N - (j + 1)))) := by
      have a1 : st_up b' i = ((B' : ℤ) : ZMod (L ^ (N - (j + 1)))) := by rw [hB']; simp
      have a2 : st_up b i = ((B : ℤ) : ZMod (L ^ (N - (j + 1)))) := by rw [hB]; simp
      have a3 : ((L : ZMod (L ^ (N - (j + 1)))) ^ (N - (j + 1))) = 0 := by exact_mod_cast ZMod.natCast_self (L ^ (N - (j + 1)))
      rw [a1, a2, hD]; push_cast; rw [a3]; ring
    have h14 : D = 0 ∨ D = 1 ∨ D = -1 := by omega
    rcases h14 with h0 | h0 | h0 <;> rw [h0] at h13
    · left; simpa using h13.symm
    · right; right; simpa using h13
    · right; left; rw [h13]; push_cast; ring
  by_cases h0 : st_up b = st_up b'
  · exact Or.inl h0
  · exact Or.inr ⟨h0, key⟩
end sep

open Classical in
/-- **5e.** -/
theorem st_5e : Spec5e := fun E hE X F hF => by
  have hj := stE_j hE
  have hL := hE.sc.hL
  let Y : comps E.Gp X → Set E.Site := fun Z => norm_nbU (st_nb 15) (st_pre Z.1)
  let F' : ∀ Z : comps E.Gp X, (Y Z → ℝ) → ℂ := fun Z ψ => F Z.1 fun x => if h : x ∈ Y Z then ψ ⟨x, h⟩ else 0
  have hFF : ∀ (Z : comps E.Gp X) (φ : E.Fld), F Z.1 φ = F' Z fun x => φ x := fun Z φ =>
    (hF Z.1 Z.2).2 _ _ fun x hx => by have : x ∈ Y Z := hx
                                      simp [this]
  have hm : ∀ Z, Measurable (F' Z) := fun Z => (hF Z.1 Z.2).1.comp (Measurable.of_eval fun x => by
    by_cases h : x ∈ Y Z
    · simpa [h] using measurable_pi_apply (⟨x, h⟩ : Y Z)
    · simp [h])
  have hs : ∀ Z Z' : comps E.Gp X, Z ≠ Z' → ∀ x ∈ Y Z, ∀ y ∈ Y Z', E.T ≤ cov_len (y - x) := by
    rintro Z Z' hne x ⟨b, hb, hx⟩ y ⟨b', hb', hy⟩
    by_contra hlt
    push Not at hlt
    have h1 : (2 * cov_len (y - x) : ℕ) < E.L ^ (E.j + 1) := by
      have h2 := hlt.trans_le hE.sc.hT
      have : (2 * cov_len (y - x) : ℝ) < (E.L : ℝ) ^ (E.j + 1) := by linarith
      exact_mod_cast this
    have h3 := stE_near (by omega) hj.le hx hy fun i => lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))) h1
    have hb1 : st_up b ∈ Z.1 := by simpa [st_pre] using hb
    have hb2 : st_up b' ∈ Z'.1 := by simpa [st_pre] using hb'
    have hc := alg_comps_far Z.2 Z'.2 (fun h => hne (Subtype.ext h)) _ hb1 _ hb2
    rcases h3 with h3 | h3
    · exact hc.1 h3
    · exact hc.2 h3
  have h := st_E_prod (cov_cut_f0 (show 2 ≤ E.Nc by have := hE.hNc; omega)) (by have := hE.hNc; omega) (cov_f0_zero _) hE.sc Y hs F' hm
  have e : ∀ ζ : EuclideanSpace ℝ E.Site, ∏ Z ∈ comps E.Gp X, F Z (WithLp.ofLp ζ) = ∏ Z : comps E.Gp X, F Z.1 (WithLp.ofLp ζ) := fun ζ =>
    (prod_coe_sort _ _).symm
  rw [← prod_coe_sort]
  simp only [e, hFF]
  exact h
end Rg
