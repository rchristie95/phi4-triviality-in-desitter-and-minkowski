import FixedCoupling.RgStDef4
/-!
# First theorems about the model map: sums over blocks, `∑ N_x = 0`, and Lemma `lem:repair` for the actual maps
-/
open Finset MeasureTheory
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]

/-- The sites of a polymer, block by block. -/
theorem st_sum_sites {A : Type*} [AddCommMonoid A] (hj : j ≤ N) (X : Finset (st_Blk L N j)) (f : norm_Site 4 (L ^ N) → A) :
    ∑ x ∈ st_sites X, f x = ∑ b ∈ X, ∑ x ∈ st_bl b, f x := by
  refine (sum_fiberwise_of_maps_to (g := fun x => (st_bk j x : st_Blk L N j)) (t := X) (fun x hx => (mem_filter.1 hx).2) f).symm.trans ?_
  refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
  ext x; simp only [st_sites, mem_filter, mem_univ, true_and, st_mem_bl hj]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
theorem st_VX_sites (hj : j ≤ N) (V : st_Pot L N) (X : Finset (st_Blk L N j)) : st_VX V (st_sites X) = ∑ b ∈ X, st_Vb V b :=
  st_sum_sites hj X _
theorem st_sites_univ : st_sites (univ : Finset (st_Blk L N j)) = univ := by ext x; simp [st_sites]
theorem st_VX_univ (hj : j ≤ N) (V : st_Pot L N) : st_VX V univ = ∑ b : st_Blk L N j, st_Vb V b := by
  rw [← st_VX_sites hj, st_sites_univ]

/-! ### Linearity in the potential -/
theorem st_Vx_add (V W : st_Pot L N) (x) : st_Vx (V + W) x = st_Vx V x + st_Vx W x := by
  funext φ; simp only [st_Vx, Pi.add_apply, add_mul, sum_add_distrib]
theorem st_Vx_sub (V W : st_Pot L N) (x) : st_Vx (V - W) x = st_Vx V x - st_Vx W x := by
  funext φ; simp only [st_Vx, Pi.sub_apply, sub_mul, sum_sub_distrib]
theorem st_VX_add (V W : st_Pot L N) (s) : st_VX (V + W) s = st_VX V s + st_VX W s := by
  simp only [st_VX, st_Vx_add, sum_add_distrib]
theorem st_VX_sub (V W : st_Pot L N) (s) : st_VX (V - W) s = st_VX V s - st_VX W s := by
  simp only [st_VX, st_Vx_sub, sum_sub_distrib]
theorem st_Vx_cst (V : st_Pot L N) (x) : st_Vx (st_cst V) x = fun _ => V x one := by
  funext φ; simp only [st_Vx, st_cst, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, st_mon]; simp

/-! ### `∑ N_x = 0` -/
theorem st_sum_pair (f : sY_Pr 4 → ℂ) : ∑ p, (if p.1.1 = p.1.2 then f p else 0) = ∑ μ : Fin 4, f ⟨(μ, μ), le_rfl⟩ := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun μ _ => ⟨(μ, μ), le_rfl⟩) (by simp) (fun a _ b _ h => by simpa using congrArg (fun p => p.1.1) h) ?_ (fun _ _ => rfl)
  rintro ⟨⟨a, b⟩, h⟩ hp
  simp only [mem_filter, mem_univ, true_and] at hp
  exact ⟨a, mem_univ _, by subst hp; rfl⟩

/-- `γ N_x` as a function: `γ/2 ∑_μ Δ_μ(φ²)`. -/
theorem st_Vx_gN (γ : ℂ) (x : norm_Site 4 (L ^ N)) (φ : st_Fld L N) :
    st_Vx (st_gN γ) x φ = γ / 2 * ∑ μ : Fin 4, ((st_L μ (fun y => φ y ^ 2) x : ℝ) : ℂ) := by
  have h : st_Vx (st_gN γ) x φ = ∑ μ : Fin 4, γ * (st_mon (dd ⟨(μ, μ), le_rfl⟩) φ x : ℂ) +
      ∑ μ : Fin 4, γ * (st_mon (gg ⟨(μ, μ), le_rfl⟩) φ x : ℂ) := by
    rw [st_Vx, sY_sum_idx]
    simp only [st_gN, zero_mul, sum_const_zero, zero_add, ite_mul]
    rw [st_sum_pair fun p => γ * (st_mon (dd p) φ x : ℂ), st_sum_pair fun p => γ * (st_mon (gg p) φ x : ℂ)]
  rw [h, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  simp only [st_mon, ite_true, st_L]; push_cast; ring

theorem st_sum_gN (γ : ℂ) : st_VX (st_gN γ : st_Pot L N) univ = 0 := by
  funext φ
  simp only [st_VX, Finset.sum_apply, st_Vx_gN, ← mul_sum, Pi.zero_apply]
  rw [sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun μ _ => ?_)
  have a := Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 (L ^ N))) fun y => ((φ y : ℂ)) ^ 2
  have b := Equiv.sum_comp (Equiv.subRight (Pi.single μ 1 : norm_Site 4 (L ^ N))) fun y => ((φ y : ℂ)) ^ 2
  simp only [Equiv.coe_addRight, Equiv.subRight_apply] at a b
  simp only [st_L]; push_cast
  rw [sum_sub_distrib, sum_add_distrib, a, b, ← mul_sum]; ring

/-- **Lemma `lem:repair` for the actual maps:** `(I⁺ ∘₊ K⁽⁵⁾)(Λ) = e^{-δu(Λ)} (I₊ ∘₊ K₊)(Λ)`. No hypothesis besides `j+1 ≤ N`. -/
theorem st_repair (hj : j + 1 ≤ N) (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (φ : st_Fld L N) :
    circ (st_G L N (j + 1)) (st_I (w + Γ) (st_U w Γ V K)) (st_K5 w Γ V K) univ φ =
      Complex.exp (-∑ x, st_du w Γ V K x) * st_Z (w + Γ) (st_Vp w Γ γ V K) (st_Kp w Γ γ V K) φ := by
  set U := st_U w Γ V K with hU
  let du : st_Blk L N (j + 1) → st_Fn L N := st_Vb (st_cst U)
  let n : st_Blk L N (j + 1) → st_Fn L N := st_Vb (st_gN γ)
  have hn : ∑ B : st_Blk L N (j + 1), n B = 0 := by rw [← st_VX_univ hj]; exact st_sum_gN γ
  have key := st_if_repair (G := st_G L N (j + 1)) univ (st_Vb U) du n hn (st_WB (w + Γ) U)
    (st_WB (w + Γ) (st_Vp w Γ γ V K)) (st_K5 w Γ V K)
  have e1 : alg_Vp (st_Vb U) du n = st_Vb (st_Vp w Γ γ V K) := by
    funext B; simp only [alg_Vp, du, n, st_Vb, st_Vp, st_VX_sub, ← hU]
  have e2 : alg_Kp (st_G L N (j + 1)) st_ifExp (st_Vb U) du n (st_WB (w + Γ) U) (st_WB (w + Γ) (st_Vp w Γ γ V K)) (st_K5 w Γ V K)
      = st_Kp w Γ γ V K := by
    have eD : alg_Dp st_ifExp (st_Vb (st_Vp w Γ γ V K)) (st_WB (w + Γ) U) (st_WB (w + Γ) (st_Vp w Γ γ V K)) = st_DD w Γ γ V K := rfl
    have eK : alg_Kt st_ifExp du n (st_K5 w Γ V K) = st_Kt w Γ γ V K := by
      funext X φ
      have h : ∑ B ∈ X, (du B + n B) = st_VX (st_cst U + st_gN γ) (st_sites X) := by
        rw [st_VX_sites hj]; exact sum_congr rfl fun B _ => (st_VX_add _ _ _).symm
      rw [alg_Kt, h]; rfl
    rw [alg_Kp, e1, eD, eK]; rfl
  have e3 : ∑ B : st_Blk L N (j + 1), du B = fun _ => ∑ x, st_du w Γ V K x := by
    rw [← st_VX_univ hj]; funext φ; simp only [st_VX, st_Vx_cst, Finset.sum_apply]; rfl
  rw [e1, e2, e3] at key
  exact congrFun key φ
end Rg
