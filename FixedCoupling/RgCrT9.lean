import FixedCoupling.RgCrT8
import FixedCoupling.RgCrDef2
/-!
# Transport between two tori, part 9: Maps 4 and 5, the output, **`ct_Trans`**
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem crT_Cv_compl {L N i : ℕ} [NeZero L] (Γ : st_Cov L N) (V : st_Pot L N) (B : st_Blk L N i) :
    st_Cv Γ (st_Vb V B) (st_VX V (univ \ st_bl B)) = st_Cv Γ (st_Vb V B) (st_VX V univ) - st_Cv Γ (st_Vb V B) (st_Vb V B) := by
  have h : mom_pol 5 (st_Vb V B) := stA_VX_pol V _
  have e := fun s : Finset (norm_Site 4 (L ^ N)) => stF_Cv_sum_right Γ s h (st_Vx V) fun y => stA_Vx_pol V y
  change st_Cv Γ (st_Vb V B) (∑ x ∈ _, st_Vx V x) = st_Cv Γ (st_Vb V B) (∑ x ∈ _, st_Vx V x) - st_Cv Γ (st_Vb V B) (∑ x ∈ st_bl B, st_Vx V x)
  rw [e, e, e, eq_sub_iff_add_eq, sum_sdiff (subset_univ _)]
section
variable {L N N' j : ℕ} [NeZero L] {w Γ : st_Cov L N} {w' Γ' : st_Cov L N'} {V : st_Pot L N} {V' : st_Pot L N'} {K : st_Act L N j} {K' : st_Act L N' j} {r r' : ℤ}
  {D Y : Finset (Fin 4 → ℤ)}
theorem crT_In.mono' {i a : ℕ} {Y Y' : Finset (Fin 4 → ℤ)} (h : crT_In L i a Y D) (hY : Y' ⊆ Y) : crT_In L i a Y' D := fun y hy => h y (hY hy)
theorem crT_VXs (Q : crT_Hq r r' w Γ w' Γ' V V' K K') {A : st_Pot L N} {A' : st_Pot L N'} (hA : crT_P A A') {S : Finset (Fin 4 → ℤ)} (hS : crT_Sp r' S)
    (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) S D) : crT_R D (st_VX A (st_sites (S.image (crT_p _) : Finset (st_Blk L N (j + 1)))))
      (st_VX A' (st_sites (S.image (crT_p _) : Finset (st_Blk L N' (j + 1))))) := by
  have m := Q.m; have m' := Q.m'
  rw [st_VX_sites Q.hj, st_VX_sites Q.hj', sum_image (crT_J_Sp hS (by omega)), sum_image (crT_J_Sp hS (by omega))]
  exact crT_R.sum _ fun c hc => crT_Vb_R Q.H.B Q.hj Q.hj' le_rfl (fun x _ => hA x) ((bnd_box_mono (by omega) _).trans (hD c hc))
theorem crT_ItB_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (h0 : 0 ≤ r') {c : Fin 4 → ℤ} (hD : bnd_box (4 * L ^ (j + 1)) (crT_co L (j + 1) c) ⊆ D) :
    crT_R D (st_ItB w Γ V K (crT_p _ c)) (st_ItB w' Γ' V' K' (crT_p _ c)) := by
  have hr := Q.hr; have n := Q.n; have n' := Q.n'
  have hL : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast NeZero.pos L
  have hs : crT_Sp r' ({c} : Finset (Fin 4 → ℤ)) := fun a ha b hb i => by
    rw [mem_singleton] at ha hb; subst ha; subst hb; simpa using h0
  have hr2 : (L : ℤ) * r' + L ≤ r := by nlinarith
  have hI : crT_In L (j + 1) (4 * L ^ (j + 1)) {c} D := fun y hy => by rw [mem_singleton.1 hy]; exact hD
  have e : ∀ N, ({crT_p (L ^ (N - (j + 1))) c} : Finset (st_Blk L N (j + 1))) = ({c} : Finset (Fin 4 → ℤ)).image (crT_p _) := fun N => (image_singleton _ _).symm
  rw [st_ItB, st_ItB, e N, e N', crT_pre Q.hj, crT_pre Q.hj']
  exact crT_ItR Q (crT_sb_In hI) (crT_J_Sp (crT_sb_Sp hs) (by omega)) (crT_J_Sp (crT_sb_Sp hs) (by omega))
theorem crT_vpi_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (hW : crT_Wd L N N' (L ^ (j + 1)) D) {A : st_Pot L N} {A' : st_Pot L N'} (hA : crT_P A A')
    {W : Finset (Fin 4 → ℤ)} (hS : crT_Sp r' W) (hc : Conn grid W) (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) W D) {c : Fin 4 → ℤ} (hcW : c ∈ W) :
    crT_R D (st_vpi (j := j) Γ A (crT_p _ c) (W.image (crT_p _))) (st_vpi (j := j) Γ' A' (crT_p _ c) (W.image (crT_p _))) := by
  classical
  have m := Q.m; have m' := Q.m'
  have cont : ∀ {N : ℕ} (A : st_Pot L N) (s), Continuous (st_VX A s) := fun A s => (stA_VX_pol A s).1.continuous
  have cg := Q.hΓ.cg hW
  have hVb := crT_Vb_R (D := D) Q.H.B Q.hj Q.hj' le_rfl (fun x _ => hA x) ((bnd_box_mono (by omega) _).trans (hD c hcW))
  have ij : ∀ {n : ℕ}, r' + 1 ≤ n → Set.InjOn (crT_p n) (W : Set _) := fun h => crT_J_Sp hS h
  have s1 : ∀ {n : ℕ}, r' + 1 ≤ n → (W.image (crT_p n) = {crT_p n c} ↔ W = {c}) := fun {n} h => by
    constructor
    · intro e
      exact image_injOn_powerset_of_injOn (ij h) (mem_powerset.2 (Subset.refl _)) (mem_powerset.2 (singleton_subset_iff.2 hcW)) (e.trans (image_singleton _ _).symm)
    · intro e; rw [e]; exact image_singleton _ _
  have er : ∀ {n : ℕ}, r' + 1 ≤ n → (W.image (crT_p n)).erase (crT_p n c) = (W.erase c).image (crT_p n) := fun {n} h => by
    ext y; simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨h1, a, ha, rfl⟩; exact ⟨a, ⟨fun e => h1 (e ▸ rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨h1, ha⟩, rfl⟩; exact ⟨fun e => h1 (ij h ha hcW e), a, ha, rfl⟩
  by_cases h1 : W = {c}
  · rw [st_vpi, st_vpi, ite_eq_left ((s1 (by omega)).2 h1), ite_eq_left ((s1 (by omega)).2 h1), crT_Cv_compl, crT_Cv_compl]
    refine ((crT_R.sub ?_ (crT_Cv hW.i hW.i' cg Q.hΓ.psd Q.hΓ.psd' hVb hVb (cont _ _) (cont _ _))).smul _).neg
    have e : ∀ {N : ℕ} (_ : j + 1 ≤ N) (Γ : st_Cov L N) (A : st_Pot L N) (b : st_Blk L N (j + 1)), st_Cv Γ (st_Vb A b) (st_VX A univ) =
        ∑ x ∈ st_bl b, st_Cv Γ (st_Vx A x) (st_VX A univ) := fun _ Γ A b => stF_Cv_sum_left Γ (st_bl b) (stA_VX_pol A univ) (st_Vx A) fun y => stA_Vx_pol A y
    rw [e Q.hj, e Q.hj', crT_sum_bl Q.H.B Q.hj le_rfl, crT_sum_bl Q.H.B.symm Q.hj' le_rfl]
    exact crT_R.sum _ fun x hx => (crT_Cv_R Q.H.B Q.hΓ hA hA x).mono (((crT_box_sub (crT_cu_box c hx)).trans (bnd_box_mono (by omega) _)).trans (hD c hcW))
  · rw [st_vpi, st_vpi, ite_eq_right fun h => h1 ((s1 (by omega)).1 h), ite_eq_right fun h => h1 ((s1 (by omega)).1 h)]
    have c1 : (W.image (crT_p (L ^ (N - (j + 1))))).card = W.card := card_image_of_injOn (ij (by omega))
    have c2 : (W.image (crT_p (L ^ (N' - (j + 1))))).card = W.card := card_image_of_injOn (ij (by omega))
    by_cases h2 : W.card = 2
    · rw [ite_eq_left ⟨crT_Conn_map _ hc, c1.trans h2, mem_image_of_mem _ hcW⟩, ite_eq_left ⟨crT_Conn_map _ hc, c2.trans h2, mem_image_of_mem _ hcW⟩, er (by omega), er (by omega)]
      exact (crT_Cv hW.i hW.i' cg Q.hΓ.psd Q.hΓ.psd' hVb (crT_VXs Q hA (hS.mono (erase_subset _ _) le_rfl) (hD.mono' (erase_subset _ _))) (cont _ _) (cont _ _)).smul _
    · rw [ite_eq_right fun h => h2 (c1.symm.trans h.2.1), ite_eq_right fun h => h2 (c2.symm.trans h.2.1)]; exact crT_R.zero
theorem crT_K4_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (h0 : 0 ≤ r') (hY : crT_Sp r' Y) (hW : crT_Wd L N N' (L ^ (j + 1)) D) (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D) :
    crT_R D (st_K4 w Γ V K (Y.image (crT_p _))) (st_K4 w' Γ' V' K' (Y.image (crT_p _))) :=
  crT_Rp_mem (crT_Rs L N N' D) hY Q.m Q.m' (fun c hc => crT_ItB_R Q h0 (hD c hc)) (fun W hW' _ => crT_K3_R Q (hY.mono hW' le_rfl) hW (hD.mono' hW'))
    fun W hW' hs c hc => crT_vpi_R Q hW (crT_Vh Q.H) (hY.mono hW' le_rfl) hs.1 (hD.mono' hW') hc
theorem crT_K5_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (h0 : 0 ≤ r') (hY : crT_Sp r' Y) (hW : crT_Wd L N N' (L ^ (j + 1)) D) (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D) :
    crT_R D (st_K5 w Γ V K (Y.image (crT_p _))) (st_K5 w' Γ' V' K' (Y.image (crT_p _))) := by
  have m := Q.m; have m' := Q.m'
  exact crT_circ_mem (crT_Rs L N N' D) hY (by omega) (by omega) (fun c hc => (crT_ItB_R Q h0 (hD c hc)).sub
      (crT_I_R Q.H.B (Q.H.hw.add Q.hΓ) Q.hj Q.hj' le_rfl (crT_U Q.H Q.hΓ) ((bnd_box_mono (by omega) _).trans (hD c hc))))
    fun W hW' _ => crT_K4_R Q h0 (hY.mono hW' le_rfl) hW (hD.mono' hW')
theorem crT_Kp_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (γ : ℂ) (h0 : 0 ≤ r') (hY : crT_Sp r' Y) (hW : crT_Wd L N N' (L ^ (j + 1)) D)
    (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D) : crT_R D (st_Kp w Γ γ V K (Y.image (crT_p _))) (st_Kp w' Γ' γ V' K' (Y.image (crT_p _))) := by
  have m := Q.m; have m' := Q.m'
  have hU := crT_U Q.H Q.hΓ
  have hV := crT_Vp Q.H Q.hΓ γ
  have hw := Q.H.hw.add Q.hΓ
  refine crT_circ_mem (crT_Rs L N N' D) hY (by omega) (by omega) (fun c hc φ φ' e => ?_) fun W hW' _ φ φ' e => ?_
  · have h : bnd_box (3 * L ^ (j + 1)) (crT_co L (j + 1) c) ⊆ D := (bnd_box_mono (by omega) _).trans (hD c hc)
    have e1 := crT_Vb_R Q.H.B Q.hj Q.hj' le_rfl (fun x _ => hV x) h φ φ' e
    have e2 := crT_WB_R Q.H.B hw Q.hj Q.hj' le_rfl hU h φ φ' e
    have e3 := crT_WB_R Q.H.B hw Q.hj Q.hj' le_rfl hV h φ φ' e
    exact congrArg₂ (· * ·) (congrArg (fun t => Complex.exp (-t)) e1) (congrArg₂ (· - ·) e2 e3)
  · have hA : crT_P (st_cst (st_U w Γ V K) + st_gN γ) (st_cst (st_U w' Γ' V' K') + st_gN γ) := fun x => by
      rw [Pi.add_apply, Pi.add_apply, crT_cst hU x]; rfl
    exact congrArg₂ (· * ·) (congrArg Complex.exp (crT_VXs Q hA (hY.mono hW' le_rfl) (hD.mono' hW') φ φ' e)) (crT_K5_R Q h0 (hY.mono hW' le_rfl) hW (hD.mono' hW') φ φ' e)
end

/-- **Transport of one step between two tori.** -/
theorem crT_Trans : ct_Trans := by
  intro P Nc L N N' j _ σ aD a T hP hNc h h' v K K' aK aK' r r' h0 hr hn hn' hA w Γ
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
  have hH : crT_Hp (L ^ (j + 1)) j r (w N) (w N') (crit_V v) (crit_V v) (st_K0 K) (st_K0 K') :=
    ⟨hB, w0, by omega, by omega, by rw [em, mul_comm]; exact Nat.mul_le_mul_left _ (by omega), by omega, by omega, fun _ => rfl, hK, Kgen aK, Kgen aK', hr30⟩
  have mm : ∀ N, j + 1 < N → r + 40 ≤ (L : ℤ) ^ (N - j) → r' + 4 ≤ (L ^ (N - (j + 1)) : ℕ) := fun N hN hn => by
    have e : (L : ℤ) ^ (N - j) = L * (L : ℤ) ^ (N - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [e] at hn
    have : (L : ℤ) * (r' + 10) < L * (L : ℤ) ^ (N - (j + 1)) := by linarith
    have := lt_of_mul_lt_mul_left this (by omega)
    push_cast; omega
  have Q : crT_Hq r r' (w N) (Γ N) (w N') (Γ N') (crit_V v) (crit_V v) (st_K0 K) (st_K0 K') :=
    ⟨hH, Γ0, by omega, by omega, hr, by omega, by omega, mm N hj hn, mm N' hj' hn'⟩
  have hU := crT_U hH Γ0
  have hγ : crit_gam (w N) (Γ N) (crit_V v) K = crit_gam (w N') (Γ N') (crit_V v) K' := congrFun hU.zero _
  refine ⟨?_, ?_⟩
  · have e : ct_V (w N) (Γ N) (crit_V v) K 0 = ct_V (w N') (Γ N') (crit_V v) K' 0 := by
      unfold ct_V st_oV; rw [hγ]; exact (crT_Vp hH Γ0 _).zero
    unfold ct_crd; rw [e]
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
    have key := crT_Kp_R Q (crit_gam (w N') (Γ N') (crit_V v) K') h0 hY hW hD φ φ' fun x hx => by
      obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
      refine e x ⟨c, hc, fun μ => (crT_box.1 hx μ).trans ?_⟩
      push_cast; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    unfold ct_K st_oK
    rw [hγ]; exact key
end Rg
