import RealTime.MassNB
import RealTime.HeavyNA
/-!
# Negative `t` (added bare mass): pairings and the list of sizes

Copies of the statements of `FixedCoupling/RgSmcC4, RgSmcC5, RgSmcC6, RgSmcC7` for `-C_t/4 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

end

section
open MeasureTheory Filter Topology Finset
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

section
variable {β : ℝ} (W : Mass.N.smc_Mm F a t k β)
include W

end
end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- The sizes; `Pl` is the power of the logarithm that is absorbed in one factor `y`. -/
structure smc_Y (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop where
  B : sm_Base F
  A : Mass.N.smb_At F a t k
  Z : smb_Sz F a
  ok : sma_Ok F a
  hD : (F.DD a).PosSemidef
  N : smb_New F a t
  tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y
  sC : (F.C1 a).IsSymm
  K1 : 1 ≤ K0
  kd : ∀ n ≤ F.q.P + 6, ∀ n' ≤ F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ K0 / (smb_s F a : ℝ) ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ K0 / (smb_s F a : ℝ) ^ (2 + n + n')
  qs : a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ K0 * (smb_s F a : ℝ) ^ 6
  al : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ K0 / (smb_s F a : ℝ) ^ 2
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ K0 * (1 + F.S a 0)
  S0 : 0 ≤ F.S a 0
  S1 : 1 + F.S a 0 ≤ K0 * smb_y a ^ 100
  c1 : |F.C1 a 0 0| ≤ K0 / (smb_s F a : ℝ) ^ 2
  W : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K0 * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0
  li : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51
  ls : a * smb_s F a ≤ K0 / smb_y a ^ 51
  hr : 4 * (a * ((k + F.q.P + 6) * smb_s F a)) ≤ 1
  hr' : 200 * (a * smb_s F a) ≤ 1
  a4 : a ≤ 1 / 4
  LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a
  gS : F.g a * smb_s F a ≤ (F.L : ℝ) ^ F.J a
  T0 : 0 ≤ smb_T F a t (4 * √(bx_LL a))
  T : smb_T F a t (4 * √(bx_LL a)) ≤ K0 * smb_y a ^ 168
  sd : bx_LL a ^ (F.pw + 3) ≤ F.side a
  pom : ∀ x, F.p a * F.om a x = F.Ct * a ^ 2 * F.th a x
  tau : -(F.Ct / 2) ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 0
  tl : ∀ y : F.Site a, F.nr a y ≤ bx_LL a → |F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2)| ≤ a ^ 2 * (K0 * (bx_LL a ^ 3 / F.side a ^ 2))
  z1 : 1 ≤ F.zs a
  z2 : F.zs a ≤ K0 * smb_y a ^ 67
  pl : ∀ n ≤ Pl, sm_pl a n ≤ smb_y a
  yb : K0 ≤ smb_y a

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
/-- The second part of the sizes. -/
structure smc_Yy (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop extends smc_Y F K0 k Pl a t where
  P1 : 1 ≤ Pl
  O2 : a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2 ≤ K0 * smb_y a
  O1 : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ bx_LL a then F.Om a x else 0) ≤ K0 * smb_y a ^ 401
  Gl : F.GG a t (fun u => if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (F.O3 a) ≤ K0 * smb_y a ^ 168

end
end RealTime.Heavy.N
