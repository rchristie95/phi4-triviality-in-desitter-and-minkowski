import FixedCoupling.RgCrT5
/-!
# Transport between two tori, part 6: `I`, the localisation of small polymers, `Q`, `V̂`, `U`
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The corner of a block of `ℤ⁴`. -/
def crT_co (L i : ℕ) (c : Fin 4 → ℤ) : Fin 4 → ℤ := fun k => (L : ℤ) ^ i * c k
section
variable {L N N' m i : ℕ} [NeZero L] {w : st_Cov L N} {w' : st_Cov L N'} {V : st_Pot L N} {V' : st_Pot L N'}
theorem crT_co_box {a : ℕ} {c y : Fin 4 → ℤ} (h : y ∈ bnd_box a c) : crT_co L i y ∈ bnd_box (a * L ^ i) (crT_co L i c) := crT_box.2 fun k => by
  have := crT_box.1 h k
  rw [crT_co, crT_co, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (by positivity)
theorem crT_sum_bl (hB : crT_Big L N N' m) (hi : i ≤ N) (hm : L ^ i ≤ m) {A : Type*} [AddCommMonoid A] (c : Fin 4 → ℤ) (f : norm_Site 4 (L ^ N) → A) :
    ∑ x ∈ st_bl (crT_p (L ^ (N - i)) c : st_Blk L N i), f x = ∑ x ∈ crT_cu L i c, f (crT_p _ x) := by
  rw [crT_bl hi, sum_image]
  exact ((hB.Wd (k := L ^ i) (by omega) _).i).mono (crT_cu_box c)
theorem crT_Big.symm (h : crT_Big L N N' m) : crT_Big L N' N m := ⟨h.m3, h.n', h.n⟩
theorem crT_Vb_R (hB : crT_Big L N N' m) (hi : i ≤ N) (hi' : i ≤ N') (hm : L ^ i ≤ m) {c : Fin 4 → ℤ} (hV : ∀ x ∈ crT_cu L i c, V (crT_p _ x) = V' (crT_p _ x))
    {D : Finset (Fin 4 → ℤ)} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) :
    crT_R D (st_Vb V (crT_p (L ^ (N - i)) c : st_Blk L N i)) (st_Vb V' (crT_p (L ^ (N' - i)) c : st_Blk L N' i)) := by
  have h3 := hB.m3
  rw [st_Vb, st_Vb, st_VX, st_VX, crT_sum_bl hB hi hm, crT_sum_bl hB.symm hi' hm]
  exact crT_R.sum _ fun x hx => crT_Vx (hV x hx) (((crT_box_sub (crT_cu_box c hx)).trans (bnd_box_mono (by omega) _)).trans hD)
theorem crT_WB_R (hB : crT_Big L N N' m) (hw : crT_CC m w w') (hi : i ≤ N) (hi' : i ≤ N') (hm : L ^ i ≤ m) (hV : crT_P V V') {c : Fin 4 → ℤ}
    {D : Finset (Fin 4 → ℤ)} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) :
    crT_R D (st_WB w V (crT_p (L ^ (N - i)) c : st_Blk L N i)) (st_WB w' V' (crT_p (L ^ (N' - i)) c : st_Blk L N' i)) := by
  rw [st_WB, st_WB, crT_sum_bl hB hi hm, crT_sum_bl hB.symm hi' hm]
  exact crT_R.sum _ fun x hx => (crT_Wb_R hB hw hV hV x).mono (((crT_box_sub (crT_cu_box c hx)).trans (bnd_box_mono (by omega) _)).trans hD)
theorem crT_I_R (hB : crT_Big L N N' m) (hw : crT_CC m w w') (hi : i ≤ N) (hi' : i ≤ N') (hm : L ^ i ≤ m) (hV : crT_P V V') {c : Fin 4 → ℤ}
    {D : Finset (Fin 4 → ℤ)} (hD : bnd_box (3 * m) (crT_co L i c) ⊆ D) :
    crT_R D (st_I w V (crT_p (L ^ (N - i)) c : st_Blk L N i)) (st_I w' V' (crT_p (L ^ (N' - i)) c : st_Blk L N' i)) := fun φ φ' e => by
  simp only [st_I]
  rw [crT_Vb_R hB hi hi' hm (fun x _ => hV x) hD φ φ' e, crT_WB_R hB hw hi hi' hm hV hD φ φ' e]
theorem crT_Vb_smooth (V : st_Pot L N) (b : st_Blk L N i) : ContDiff ℝ ∞ (st_Vb V b) := (stA_VX_pol V _).1
theorem crT_WB_smooth (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N i) : ContDiff ℝ ∞ (st_WB w V b) := by
  have : st_WB w V b = fun φ => ∑ x ∈ st_bl b, st_W w V x φ := by funext φ; simp [st_WB]
  rw [this]; exact ContDiff.sum fun x _ => (stA_Wb_pol x w V V).1
theorem crT_I_smooth (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N i) : ContDiff ℝ ∞ (st_I w V b) :=
  (crT_Vb_smooth V b).neg.cexp.mul (contDiff_const.add (crT_WB_smooth w V b))

/-- Two activities agree, for fields that agree on a neighbourhood of radius `ρ` of the polymer. -/
def crT_KA (i ρ : ℕ) (r : ℤ) (K : st_Act L N i) (K' : st_Act L N' i) : Prop := ∀ W, crT_Sp r W → Conn grid W → ∀ D : Finset (Fin 4 → ℤ),
  (∀ y ∈ W, bnd_box ρ (crT_co L i y) ⊆ D) → crT_R D (K (W.image (crT_p _))) (K' (W.image (crT_p _)))
theorem crT_KI_at {K : st_Act L N i} {X : Finset (st_Blk L N i)} (hK : ContDiff ℝ ∞ (K X)) : ContDiffAt ℝ ∞ (st_KI w V K X) 0 := by
  have hP : ContDiff ℝ ∞ fun φ => ∏ b ∈ X, st_I w V b φ := contDiff_prod fun b _ => crT_I_smooth w V b
  have h0 : (∏ b ∈ X, st_I w V b 0) ≠ 0 := prod_ne_zero_iff.2 fun b _ => stF_I_ne w V b
  have e : st_KI w V K X = fun φ => K X φ * (∏ b ∈ X, st_I w V b φ)⁻¹ := funext fun φ => div_eq_mul_inv _ _
  rw [e]
  exact hK.contDiffAt.mul (hP.contDiffAt.inv h0)

variable {K : st_Act L N i} {K' : st_Act L N' i} {r : ℤ}
/-- The standing assumptions at scale `i`. -/
structure crT_Hp (m i : ℕ) (r : ℤ) (w : st_Cov L N) (w' : st_Cov L N') (V : st_Pot L N) (V' : st_Pot L N') (K : st_Act L N i) (K' : st_Act L N' i) : Prop where
  B : crT_Big L N N' m
  hw : crT_CC m w w'
  hi : i ≤ N
  hi' : i ≤ N'
  hm : 31 * L ^ i ≤ m
  n : 32 ≤ L ^ (N - i)
  n' : 32 ≤ L ^ (N' - i)
  hV : crT_P V V'
  hK : crT_KA i (16 * L ^ i) r K K'
  sK : ∀ X, Conn (st_G L N i) X → ContDiff ℝ ∞ (K X)
  sK' : ∀ X, Conn (st_G L N' i) X → ContDiff ℝ ∞ (K' X)
  hr : 30 ≤ r
theorem crT_Sp15 (c : Fin 4 → ℤ) : crT_Sp 30 (bnd_box 15 c) := (crT_Sp_box 15 c).mono (Subset.refl _) (by norm_num)
theorem crT_inj_blk {c : Fin 4 → ℤ} {n : ℕ} (hn : 32 ≤ n) {W : Finset (Fin 4 → ℤ)} (hW : W ⊆ bnd_box 15 c) : Set.InjOn (crT_p n) (W : Set (Fin 4 → ℤ)) :=
  (crT_J_Sp (crT_Sp15 c) (by omega)).mono hW
theorem crT_KI_R (H : crT_Hp m i r w w' V V' K K') {c : Fin 4 → ℤ} {W : Finset (Fin 4 → ℤ)} (hW : W ⊆ bnd_box 15 c) (hc : Conn grid W) :
    crT_R (bnd_box (4 * m) (crT_co L i c)) (st_KI w V K (W.image (crT_p _))) (st_KI w' V' K' (W.image (crT_p _))) := fun φ φ' e => by
  have hm := H.hm
  have k : ∀ y ∈ W, ∀ a, a + 15 * L ^ i ≤ 4 * m → bnd_box a (crT_co L i y) ⊆ bnd_box (4 * m) (crT_co L i c) := fun y hy a ha =>
    (crT_box_sub (crT_co_box (hW hy))).trans (bnd_box_mono (by omega) _)
  have e1 := H.hK W ((crT_Sp15 c).mono hW H.hr) hc _ (fun y hy => k y hy _ (by omega)) φ φ' e
  have e2 : ∏ b ∈ W.image (crT_p (L ^ (N - i))), st_I w V (b : st_Blk L N i) φ = ∏ b ∈ W.image (crT_p (L ^ (N' - i))), st_I w' V' (b : st_Blk L N' i) φ' := by
    rw [prod_image (crT_inj_blk H.n hW), prod_image (crT_inj_blk H.n' hW)]
    exact prod_congr rfl fun y hy => crT_I_R H.B H.hw H.hi H.hi' (by omega) H.hV (k y hy _ (by omega)) φ φ' e
  exact congrArg₂ (· / ·) e1 e2
theorem crT_sites (hi : i ≤ N) (W : Finset (Fin 4 → ℤ)) :
    st_sites (W.image (crT_p (L ^ (N - i))) : Finset (st_Blk L N i)) = (W.biUnion (crT_cu L i)).image (crT_p (L ^ N)) := by
  ext x
  simp only [st_sites, mem_filter, mem_univ, true_and, mem_image, mem_biUnion]
  constructor
  · rintro ⟨c, hc, e⟩
    have := (st_mem_bl hi).2 e.symm
    rw [crT_bl hi] at this
    obtain ⟨y, hy, e'⟩ := mem_image.1 this
    exact ⟨y, ⟨c, hc, hy⟩, e'⟩
  · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
    exact ⟨c, hc, ((st_mem_bl hi).1 (by rw [crT_bl hi]; exact mem_image_of_mem _ hy)).symm⟩
theorem crT_cu_ne (c : Fin 4 → ℤ) : crT_co L i c ∈ crT_cu L i c := crT_mem_cu.2 fun k => by
  have h : (0 : ℤ) < (L : ℤ) ^ i := pow_pos (by exact_mod_cast NeZero.pos L) _
  rw [crT_co, Int.mul_ediv_cancel_left _ h.ne']
/-- `Loc_X (K/I)` on two tori. -/
theorem crT_LX (H : crT_Hp m i r w w' V V' K K') {c : Fin 4 → ℤ} {W : Finset (Fin 4 → ℤ)} (hW : W ⊆ bnd_box 15 c) (hc : Conn grid W) {y x : Fin 4 → ℤ}
    (hy : y ∈ W) (hx : x ∈ crT_cu L i y) : st_LocX (j := i) (W.image (crT_p _)) (st_KI w V K (W.image (crT_p _))) (crT_p _ x) =
      st_LocX (j := i) (W.image (crT_p _)) (st_KI w' V' K' (W.image (crT_p _))) (crT_p _ x) := by
  have hm := H.hm; have h3 := H.B.m3; have h1 := H.B.n; have h2 := H.B.n'
  have mem : ∀ N, i ≤ N → (st_bk i (crT_p (L ^ N) x) : st_Blk L N i) ∈ W.image (crT_p _) := fun N hi => by
    rw [crT_bk hi]; exact mem_image.2 ⟨y, hy, congrArg _ (funext fun k => (crT_mem_cu.1 hx k).symm)⟩
  have sub : W.biUnion (crT_cu L i) ⊆ bnd_box (4 * m) (crT_co L i c) := biUnion_subset.2 fun z hz =>
    ((crT_cu_box z).trans (crT_box_sub (crT_co_box (hW hz)))).trans (bnd_box_mono (by omega) _)
  have ne : (W.biUnion (crT_cu L i)).Nonempty := ⟨x, mem_biUnion.2 ⟨y, hy, hx⟩⟩
  have base : ∀ N, i ≤ N → ∃ z ∈ W.biUnion (crT_cu L i), st_base (W.image (crT_p _) : Finset (st_Blk L N i)) = crT_p (L ^ N) z := fun N hi => by
    have hs : (st_sites (W.image (crT_p _) : Finset (st_Blk L N i))).Nonempty := by rw [crT_sites hi]; exact ne.image _
    have : st_base (W.image (crT_p _) : Finset (st_Blk L N i)) ∈ st_sites (W.image (crT_p _) : Finset (st_Blk L N i)) := by
      rw [st_base, dite_eq_left hs]; exact hs.choose_spec
    rw [crT_sites hi] at this
    obtain ⟨z, hz, e⟩ := mem_image.1 this; exact ⟨z, hz, e.symm⟩
  obtain ⟨z, hz, ez⟩ := base N H.hi
  obtain ⟨z', hz', ez'⟩ := base N' H.hi'
  funext S
  rw [st_LocX, st_LocX, ite_eq_left (mem N H.hi), ite_eq_left (mem N' H.hi'), ez, ez', crT_sites H.hi, crT_sites H.hi']
  exact congrFun (crT_loc (crT_Sp_box (4 * m) (crT_co L i c)) (by push_cast; zify at *; omega) (by push_cast; zify at *; omega) sub ne (sub hz) (sub hz')
    (crT_KI_R H hW hc) (crT_KI_at (H.sK _ (crT_Conn_map _ hc))) (crT_KI_at (H.sK' _ (crT_Conn_map _ hc)))) S
theorem crT_Q (H : crT_Hp m i r w w' V V' K K') : crT_P (st_Q w V K) (st_Q w' V' K') := fun x => by
  classical
  let c : Fin 4 → ℤ := fun k => x k / (L : ℤ) ^ i
  have hx : x ∈ crT_cu L i c := crT_mem_cu.2 fun _ => rfl
  have e : ∀ (N : ℕ) (_ : i ≤ N) (_ : 32 ≤ L ^ (N - i)) (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N i), st_Q w V K (crT_p _ x) =
      ∑ W ∈ (bnd_box 15 c).powerset.filter (fun W => Small grid W ∧ c ∈ W), st_LocX (j := i) (W.image (crT_p _)) (st_KI w V K (W.image (crT_p _))) (crT_p _ x) :=
    fun N hi hn w V K => by
      rw [st_Q, Finset.sum_apply, ← crT_sum_small hn c (fun X => st_LocX X (st_KI w V K X) (crT_p _ x))]
      symm
      refine sum_subset (fun X hX => ?_) fun X hX hX' => ?_
      · rw [mem_filter] at hX ⊢; exact ⟨mem_univ _, hX.2.1⟩
      · funext S
        rw [st_LocX, ite_eq_right fun h => hX' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2, ?_⟩)]; · rfl
        rwa [crT_bk hi] at h
  rw [e N H.hi H.n, e N' H.hi' H.n']
  refine sum_congr rfl fun W hW => ?_
  rw [mem_filter] at hW
  exact crT_LX H (mem_powerset.1 hW.1) hW.2.1.1 hW.2.2 hx
theorem crT_P.sub {A B : st_Pot L N} {A' B' : st_Pot L N'} (h : crT_P A A') (h' : crT_P B B') : crT_P (A - B) (A' - B') := fun x => by
  rw [Pi.sub_apply, Pi.sub_apply, h x, h' x]
theorem crT_Vh (H : crT_Hp m i r w w' V V' K K') : crT_P (st_Vh w V K) (st_Vh w' V' K') := H.hV.sub (crT_Q H)
theorem crT_U (H : crT_Hp m i r w w' V V' K K') {Γ : st_Cov L N} {Γ' : st_Cov L N'} (hΓ : crT_CC m Γ Γ') : crT_P (st_U w Γ V K) (st_U w' Γ' V' K') :=
  (crT_EV H.B hΓ (crT_Vh H)).sub (crT_PP H.B H.hw hΓ (crT_Vh H))
theorem crT_cst {U : st_Pot L N} {U' : st_Pot L N'} (h : crT_P U U') : crT_P (st_cst U) (st_cst U') := fun x => by funext S; simp only [st_cst, h x]
theorem crT_Vp (H : crT_Hp m i r w w' V V' K K') {Γ : st_Cov L N} {Γ' : st_Cov L N'} (hΓ : crT_CC m Γ Γ') (γ : ℂ) :
    crT_P (st_Vp w Γ γ V K) (st_Vp w' Γ' γ V' K') := ((crT_U H hΓ).sub (crT_cst (crT_U H hΓ))).sub fun _ => rfl
theorem crT_zero_p (M : ℕ) : crT_p M 0 = 0 := by funext i; simp [crT_p]
theorem crT_P.zero {A : st_Pot L N} {A' : st_Pot L N'} (h : crT_P A A') : A 0 = A' 0 := by simpa only [crT_zero_p] using h 0
end
end Rg
