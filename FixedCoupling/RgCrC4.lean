import FixedCoupling.RgCrC1
import FixedCoupling.RgCrC3
/-!
# A site mass whose torus of side `L^N` has susceptibility of order `L^(2N)` is close to the critical one

`crC_core`. The upper bound uses `crX_torus_sus`, the lower bound `crC_low`, `crX_grow_tor` and the sum of squares `crC_sq`.
-/
open Finset MeasureTheory Filter Topology
open scoped NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS

lemma crC_T {L : ℕ} (hL : 1 ≤ L) : (1 + 2 * Real.log L) ^ 2 ≤ 25 * L := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < L))
  rw [Real.log_sqrt (by linarith)] at a
  have q := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ L)
  have l0 := Real.log_nonneg L1
  have s0 := Real.sqrt_nonneg (L : ℝ)
  calc _ ≤ (5 * √(L : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by rw [mul_pow, q]; norm_num

lemma crC_NL {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N) : (N : ℝ) * L ≤ (L : ℝ) ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have : n + 1 ≤ L ^ n := Nat.lt_pow_self (by omega)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg _)

/-- The numbers: `s = K (1 + 2 log L)² N² L^(-2N)`. -/
lemma crC_num {K : ℝ} (K1 : 1 ≤ K) {L N : ℕ} (hL : 2 ≤ L) (hK : 25 * K ≤ L) (hN : 1 ≤ N) :
    let s := K * (1 + 2 * Real.log L) ^ 2 * (N : ℝ) ^ 2 / ((L : ℝ) ^ N) ^ 2
    s ∈ Set.Ioc (0 : ℝ) 1 ∧ (1 + |Real.log s|) ^ 2 / s ≤ ((L : ℝ) ^ N) ^ 2 / K := by
  intro s
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have l0 := Real.log_nonneg L1
  set T := 1 + 2 * Real.log L with hT
  have T1 : 1 ≤ T := by linarith
  set P := (L : ℝ) ^ N with hP
  have P0 : 0 < P := by positivity
  have A1 : 1 ≤ K * T ^ 2 * (N : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ T1)) (one_le_pow₀ N1)
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := by
    rw [div_le_one (by positivity)]
    have a := crC_T (L := L) (by omega)
    have b := pow_le_pow_left₀ (by positivity) (crC_NL hL hN) 2
    calc K * T ^ 2 * (N : ℝ) ^ 2 ≤ K * (25 * L) * (N : ℝ) ^ 2 := by gcongr
      _ = 25 * K * L * (N : ℝ) ^ 2 := by ring
      _ ≤ L * L * (N : ℝ) ^ 2 := by gcongr
      _ = ((N : ℝ) * L) ^ 2 := by ring
      _ ≤ _ := b
  refine ⟨⟨s0, s1⟩, ?_⟩
  have lo : (P ^ 2)⁻¹ ≤ s := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right A1 (by positivity)
  have lg := Real.log_le_log (by positivity) lo
  rw [Real.log_inv, Real.log_pow, hP, Real.log_pow] at lg
  rw [abs_of_nonpos (Real.log_nonpos s0.le s1)]
  have q : 1 + -Real.log s ≤ N * T := by rw [hT]; push_cast at lg; nlinarith
  have q0 : 0 ≤ 1 + -Real.log s := by linarith [Real.log_nonpos s0.le s1]
  rw [div_le_div_iff₀ s0 (by linarith)]
  calc (1 + -Real.log s) ^ 2 * K ≤ (N * T) ^ 2 * K := by gcongr
    _ = P ^ 2 * (K * T ^ 2 * (N : ℝ) ^ 2 / P ^ 2) := by field_simp

/-- **The comparison with the critical point.** -/
theorem crC_core : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 < D ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 →
    ∀ (N : ℕ) (_ : NeZero (L ^ N)), 1 ≤ N → ∀ nu : ℝ, ((L : ℝ) ^ N) ^ 2 / 4 ≤ crit_S (L ^ N) lam nu 0 → crit_S (L ^ N) lam nu 0 ≤ 4 * (L : ℝ) ^ 2 * ((L : ℝ) ^ N) ^ 2 →
      |nu - nc| ≤ D * (N : ℝ) ^ 3 / ((L : ℝ) ^ N) ^ 2 := by
  obtain ⟨C1, C10, h1⟩ := crX_torus_sus
  obtain ⟨C2, C20, h2⟩ := crC_low
  set K := 8 * (C1 + C2) + 1 with hK
  refine ⟨⌈25 * K⌉₊ + 3, fun L hL => ?_⟩
  have K1 : 1 ≤ K := by linarith
  have LK : 25 * K ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈25 * K⌉₊ ≤ L))
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have l0 := Real.log_nonneg L1
  set A := K * (1 + 2 * Real.log L) ^ 2 with hA
  have A0 : 0 < A := by positivity
  set E := 7 + 96 * (L : ℝ) ^ 4 + 6 * Real.log L with hE
  have E1 : 1 ≤ E := by have : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
                        linarith
  refine ⟨3 * A * E, by positivity, fun lam l0' l1 nc hc N _ hN nu lo hi => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hs, hq⟩ := crC_num K1 (by omega : 2 ≤ L) LK hN
  rw [← hA] at hs hq
  set P := (L : ℝ) ^ N with hP
  have P0 : 0 < P := by positivity
  have P1 : 1 ≤ P := one_le_pow₀ L1
  set s := A * (N : ℝ) ^ 2 / P ^ 2 with hs'
  have s0 := hs.1
  have cM : ((L ^ N : ℕ) : ℝ) = P := by push_cast; rfl
  have M3 : 3 ≤ L ^ N := (by omega : 3 ≤ L).trans (Nat.le_self_pow (by omega) L)
  have hl : 0 < lam / 4 := by positivity
  have J := crX_Jc l0' hc
  have side : ∀ C : ℝ, 0 < C → 8 * C ≤ K → C / s * (1 + |Real.log s|) ^ 2 ≤ P ^ 2 / 8 := fun C C0 hC => by
    calc _ = C * ((1 + |Real.log s|) ^ 2 / s) := by ring
      _ ≤ C * (P ^ 2 / K) := mul_le_mul_of_nonneg_left hq C0.le
      _ = C / K * P ^ 2 := by ring
      _ ≤ 1 / 8 * P ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ = _ := by ring
  have P2 : 0 < P ^ 2 := by positivity
  have s8 := side C1 C10 (by linarith)
  have up := h1 hl (by linarith) (8 + nc) J s hs (L ^ N) (by rw [cM]; linarith)
  have dn := h2 hl (by linarith) (8 + nc) J s hs (L ^ N) (by rw [cM]; linarith [side C2 C20 (by linarith)])
  have sq := crC_sq M3 l0' nu
  rw [crC_S0 M3 l0'] at lo hi sq
  rw [cM] at sq
  have DA : A * (N : ℝ) ^ 2 / P ^ 2 ≤ 3 * A * E * (N : ℝ) ^ 3 / P ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ P2.le
    have : 1 ≤ 3 * E * N := by nlinarith
    calc A * (N : ℝ) ^ 2 ≤ A * (N : ℝ) ^ 2 * (3 * E * N) := le_mul_of_one_le_right (by positivity) this
      _ = _ := by ring
  rw [abs_le]
  constructor
  · -- `nc - nu` is small
    rcases le_or_gt nc nu with h | h
    · have : 0 ≤ 3 * A * E * (N : ℝ) ^ 3 / P ^ 2 := by positivity
      linarith
    have g := crX_grow_tor hl (8 + nu) 1 (s' := 0) (s := nc - nu) (by linarith) (L ^ N)
    rw [add_zero, sub_zero, show 8 + nu + (nc - nu) = 8 + nc by ring] at g
    have m := (crC_leb (n := L ^ N) hl 1 (show 8 + nc ≤ 8 + nc + s by linarith)).1
    generalize ∑ y, gT (nphi (lam / 4) (8 + nu)) 1 (L ^ N) 0 y ^ 2 = B at g sq
    generalize ∑ y, gT (nphi (lam / 4) (8 + nu)) 1 (L ^ N) 0 y = X at lo hi sq
    generalize ∑ y, gT (nphi (lam / 4) (8 + nc)) 1 (L ^ N) 0 y = Y at g m
    have X2 : X ^ 2 / P ^ 4 ≤ 16 * (L : ℝ) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc X ^ 2 ≤ (4 * (L : ℝ) ^ 2 * P ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hi 2
        _ = _ := by ring
    have lP : Real.log P = N * Real.log L := by rw [hP, Real.log_pow]
    rw [lP] at sq
    have L4 : 0 ≤ (L : ℝ) ^ 4 := by positivity
    have NE : 1 + 12 * (lam / 4) * B ≤ N * E := by
      have b1 : B ≤ 2 * (16 * (L : ℝ) ^ 4 + (1 + N * Real.log L)) := by linarith
      have b2 : 0 ≤ 2 * (16 * (L : ℝ) ^ 4 + (1 + N * Real.log L)) := by positivity
      have b3 : lam * B ≤ 2 * (16 * (L : ℝ) ^ 4 + (1 + N * Real.log L)) := (mul_le_mul_of_nonneg_left b1 l0'.le).trans (mul_le_of_le_one_left b2 l1)
      rw [hE]
      nlinarith [mul_nonneg (sub_nonneg.2 N1) L4]
    have Yl : 1 / (3 * s) ≤ Y := dn.trans m
    have k : (nc - nu) * (1 / (3 * s)) ≤ N * E := (mul_le_mul_of_nonneg_left Yl (by linarith)).trans (g.trans NE)
    rw [mul_one_div, div_le_iff₀ (by positivity)] at k
    have e : N * E * (3 * s) = 3 * A * E * (N : ℝ) ^ 3 / P ^ 2 := by rw [hs']; ring
    linarith
  · -- `nu - nc` is small
    refine le_trans ?_ DA
    rw [← hs']
    by_contra h
    have m := (crC_leb (n := L ^ N) hl 1 (show 8 + nc + s ≤ 8 + nu by linarith)).1
    have q1 : C1 / s * (1 + |Real.log s|) ≤ C1 / s * (1 + |Real.log s|) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (Real.log s)]) (by positivity)
    linarith

end Rg
