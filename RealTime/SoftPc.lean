import FixedCoupling.RgCrL10
import RealTime.SoftPb
/-!
# Transport of a perturbed step between two tori

The proof of `crT_Trans` for an arbitrary potential and an arbitrary counterterm `γ`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

/-- **One perturbed step on two tori.** -/
theorem tr_step {P Nc L N N' j : ℕ} [NeZero L] {σ aD a T : ℝ} (hP : 3 ≤ P) (hNc : 2 * P + 15 ≤ 2 * Nc) (h : mom_Scale P L N j j σ aD a T 1)
    (h' : mom_Scale P L N' j j σ aD a T 1) {V : st_Pot L N} {V' : st_Pot L N'} (hV : crT_P V V') {K : st_Act L N j} {K' : st_Act L N' j} (aK : st_Adm K)
    (aK' : st_Adm K') {r r' : ℤ} (h0 : 0 ≤ r') (hr : (L : ℤ) * (r' + 10) ≤ r) (hn : r + 40 ≤ (L : ℤ) ^ (N - j)) (hn' : r + 40 ≤ (L : ℤ) ^ (N' - j))
    (hA : ct_Agr L j N N' r K K') :
    let w := fun n => st_wj Nc L n j σ aD a; let Γ := fun n => st_Gam Nc L n j σ aD a T
    crit_gam (w N) (Γ N) V K = crit_gam (w N') (Γ N') V' K' ∧ ∀ γ : ℂ, crT_P (st_oV (w N) (Γ N) γ V K) (st_oV (w N') (Γ N') γ V' K') ∧
      ct_Agr L (j + 1) N N' r' (st_oK (w N) (Γ N) γ V K) (st_oK (w N') (Γ N') γ V' K') := by
  intro w Γ
  have hL := h.hL; have hj := h.hj; have hj' := h'.hj
  have hLz : (81 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have pj : 0 < L ^ j := pow_pos (NeZero.pos L) _
  have em : L ^ (j + 1) = L ^ j * L := pow_succ _ _
  have big : ∀ N, j + 1 < N → 81 * L ^ (j + 1) ≤ L ^ N := fun N hN => by
    calc 81 * L ^ (j + 1) ≤ L * L ^ (j + 1) := Nat.mul_le_mul_right _ hL
      _ = L ^ (j + 2) := by rw [pow_succ' L (j + 1)]
      _ ≤ L ^ N := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have hB : crT_Big L N N' (L ^ (j + 1)) := ⟨by nlinarith, big N hj, big N' hj'⟩
  have hr30 : 30 ≤ r := by nlinarith
  have w0 := crT_CC_w (Nc := Nc) (by omega) h h'
  have Γ0 := crT_CC_Gam (Nc := Nc) (by omega) h h'
  -- the activities
  have Kgen : ∀ {N : ℕ} {K : st_Act L N j}, st_Adm K → ∀ X, Conn (st_G L N j) X → ContDiff ℝ ∞ (st_K0 K X) := fun aK X hX => by
    unfold st_K0; split_ifs
    · exact contDiff_const
    · exact aK.smooth X hX
  have hK : crT_KA j (16 * L ^ j) r (st_K0 K) (st_K0 K') := fun W hW hc D hD φ φ' e => by
    unfold st_K0; split_ifs
    · rfl
    · refine hA W hW (crT_Conn_map _ hc) (crT_Conn_map _ hc) φ φ' ?_
      rintro x ⟨c, hc', hx⟩
      exact e x (hD c hc' (crT_box.2 fun i => by push_cast; exact hx i))
  have n1 : r + 40 ≤ (L ^ (N - j) : ℕ) := by push_cast; exact hn
  have n2 : r + 40 ≤ (L ^ (N' - j) : ℕ) := by push_cast; exact hn'
  have hH : crT_Hp (L ^ (j + 1)) j r (w N) (w N') V V' (st_K0 K) (st_K0 K') :=
    ⟨hB, w0, by omega, by omega, by rw [em, mul_comm]; exact Nat.mul_le_mul_left _ (by omega), by omega, by omega, hV, hK, Kgen aK, Kgen aK', hr30⟩
  have mm : ∀ N, j + 1 < N → r + 40 ≤ (L : ℤ) ^ (N - j) → r' + 4 ≤ (L ^ (N - (j + 1)) : ℕ) := fun N hN hn => by
    have e : (L : ℤ) ^ (N - j) = L * (L : ℤ) ^ (N - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [e] at hn
    have : (L : ℤ) * (r' + 10) < L * (L : ℤ) ^ (N - (j + 1)) := by linarith
    have := lt_of_mul_lt_mul_left this (by omega)
    push_cast; omega
  have Q : crT_Hq r r' (w N) (Γ N) (w N') (Γ N') V V' (st_K0 K) (st_K0 K') :=
    ⟨hH, Γ0, by omega, by omega, hr, by omega, by omega, mm N hj hn, mm N' hj' hn'⟩
  have hU := crT_U hH Γ0
  have hγ : crit_gam (w N) (Γ N) V K = crit_gam (w N') (Γ N') V' K' := congrFun hU.zero _
  refine ⟨hγ, fun γ => ⟨crT_Vp hH Γ0 γ, ?_⟩⟩
  · intro Y hY hc hc' φ φ' e
    let D : Finset (Fin 4 → ℤ) := Y.biUnion fun c => bnd_box (4 * L ^ (j + 1)) (crT_co L (j + 1) c)
    have hD : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D := fun y hy => subset_biUnion_of_mem (fun c => bnd_box (4 * L ^ (j + 1)) (crT_co L (j + 1) c)) hy
    have wd : ∀ N, j + 1 < N → r + 40 ≤ (L : ℤ) ^ (N - j) → (L : ℤ) ^ (j + 1) * r' + 8 * (L : ℤ) ^ (j + 1) + (L ^ (j + 1) : ℕ) ≤ (L ^ N : ℕ) := fun N hN hn => by
      have e : (L : ℤ) ^ N = (L : ℤ) ^ j * (L : ℤ) ^ (N - j) := by rw [← pow_add]; congr 1; omega
      have h1 : (L : ℤ) ^ j * (L * (r' + 10)) ≤ (L : ℤ) ^ j * (L : ℤ) ^ (N - j) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have h2 : (0 : ℤ) ≤ (L : ℤ) ^ (j + 1) := by positivity
      push_cast; rw [e]; rw [pow_succ] at h2 ⊢; nlinarith
    have hW : crT_Wd L N N' (L ^ (j + 1)) D := ⟨⟨(L : ℤ) ^ (j + 1) * r' + 8 * (L : ℤ) ^ (j + 1), fun x hx y hy i => by
      obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
      obtain ⟨c', hc', hy⟩ := mem_biUnion.1 hy
      have a1 := abs_le.1 (crT_box.1 hx i); have a2 := abs_le.1 (crT_box.1 hy i)
      have h2 : (0 : ℤ) ≤ (L : ℤ) ^ (j + 1) := by positivity
      have a3 : |(L : ℤ) ^ (j + 1) * (c i - c' i)| ≤ (L : ℤ) ^ (j + 1) * r' := by
        rw [abs_mul, abs_of_nonneg h2]; exact mul_le_mul_of_nonneg_left (hY c hc c' hc' i) h2
      have a4 := abs_le.1 a3
      rw [mul_sub] at a4
      simp only [crT_co] at a1 a2; push_cast at a1 a2
      exact abs_le.2 ⟨by linarith, by linarith⟩, wd N hj hn, wd N' hj' hn'⟩, by have := hB.m3; omega⟩
    have key := crT_Kp_R Q γ h0 hY hW hD φ φ' fun x hx => by
      obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
      refine e x ⟨c, hc, fun μ => (crT_box.1 hx μ).trans ?_⟩
      push_cast; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact key
end RealTime.Soft.P
