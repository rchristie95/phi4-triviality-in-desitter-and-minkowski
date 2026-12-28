import FixedCoupling.RgBnd5
import FixedCoupling.RgAlg3
import FixedCoupling.RgNorm4
import FixedCoupling.RgLat5
/-! Bridges between the interfaces: torus sizes that are only provably equal, the two names for "blocks
inside `X`", and `alg_repair` for complex functions of a REAL field. -/
open Finset
namespace Rg
/-- The block map between two tori whose sizes `n`, `M` are independent variables. -/
def st_ifUp (L : ℕ) {n : ℕ} (M : ℕ) (x : Fin 4 → ZMod n) : Fin 4 → ZMod M := fun i => (((x i).val / L : ℕ) : ZMod M)

theorem st_if_pow {L N j : ℕ} (h : j + 1 < N) :
    L ^ (N - j) = L * L ^ (N - (j + 1)) ∧ L ^ N = L ^ (N - j) * L ^ j ∧ (4 ≤ L → 4 ≤ L ^ (N - (j + 1))) := by
  refine ⟨?_, ?_, fun hL => ?_⟩
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · exact hL.trans (Nat.le_self_pow (by omega) L)

theorem st_if_closure {L M n : ℕ} [NeZero L] [NeZero M] (h : n = L * M) (hM : 4 ≤ M) (hL : 81 ≤ L) :
    bnd_Closure (clos_torus n) (st_ifUp L M) (1 / 625) ∧
    (∀ X, Small (clos_torus n) X → (X.image (st_ifUp L M)).card ≤ 16) ∧
    ∀ X, Conn (clos_torus n) X → Conn (clos_torus M) (X.image (st_ifUp L M)) := by
  subst h
  exact ⟨bnd_closure_torus hM hL, fun X hX => clos_torus1a L M hM (by omega) X hX,
    fun X hX => clos_torus_conn L M hM X hX⟩

/-- `lat_in` of `RgLat5` with all blocks is `bnd_tpre` of `RgBnd5`. -/
theorem st_if_in (L M : ℕ) [NeZero L] [NeZero M] (X : Finset (Fin 4 → ZMod M)) :
    lat_in univ (bnd_tup L M) X = bnd_tpre L M X := by
  ext x
  simp only [lat_in, bnd_tpre, mem_filter, mem_univ, true_and, mem_biUnion, Fintype.mem_piFinset]
  constructor
  · intro h; exact ⟨_, h, fun i => rfl⟩
  · rintro ⟨y, hy, h⟩
    have : bnd_tup L M x = y := funext h
    rw [this]; exact hy

/-- The pointwise exponential. -/
noncomputable def st_ifExp {T : Type*} (F : (T → ℝ) → ℂ) : (T → ℝ) → ℂ := fun φ => Complex.exp (F φ)

/-- `lem:repair` for complex functions of a real field. -/
theorem st_if_repair {T α : Type*} [DecidableEq α] {G : SimpleGraph α} (Λ : Finset α)
    (U du n : α → (T → ℝ) → ℂ) (hn : ∑ B ∈ Λ, n B = 0) (wU wV : α → (T → ℝ) → ℂ)
    (K5 : Finset α → (T → ℝ) → ℂ) :
    circ G (alg_I st_ifExp U wU) K5 Λ = st_ifExp (-∑ B ∈ Λ, du B) *
      circ G (alg_I st_ifExp (alg_Vp U du n) wV) (alg_Kp G st_ifExp U du n wU wV K5) Λ :=
  alg_repair (G := G) (e := st_ifExp)
    (by funext φ; simp [st_ifExp]) (by intro a b; funext φ; simp [st_ifExp, Complex.exp_add]) Λ U du n hn wU wV K5
end Rg
