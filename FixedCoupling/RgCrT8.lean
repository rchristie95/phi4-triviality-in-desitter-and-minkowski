import FixedCoupling.RgCrT7
/-!
# Transport between two tori, part 8: the next scale; Map 3
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable {L N j : ℕ} [NeZero L]
/-- The block of the next scale, on `ℤ⁴`. -/
def crT_up (L : ℕ) (a : Fin 4 → ℤ) : Fin 4 → ℤ := fun k => a k / (L : ℤ)
/-- The blocks of scale `j` in a polymer of the next scale. -/
noncomputable def crT_sb (L : ℕ) (Y : Finset (Fin 4 → ℤ)) : Finset (Fin 4 → ℤ) := Y.biUnion (crT_cu L 1)
theorem crT_mem_sb {Y : Finset (Fin 4 → ℤ)} {a : Fin 4 → ℤ} : a ∈ crT_sb L Y ↔ crT_up L a ∈ Y := by
  simp only [crT_sb, mem_biUnion, crT_mem_cu, pow_one]
  exact ⟨fun ⟨c, hc, h⟩ => by rwa [show crT_up L a = c from funext h], fun h => ⟨_, h, fun _ => rfl⟩⟩
theorem crT_up_p (hj : j + 1 ≤ N) (a : Fin 4 → ℤ) : st_up (crT_p (L ^ (N - j)) a : st_Blk L N j) = crT_p (L ^ (N - (j + 1))) (crT_up L a) := by
  have h : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) _
  have e : (crT_p (L ^ (N - j)) a : st_Blk L N j) = st_bk j (crT_p (L ^ N) (crT_co L j a)) := by
    rw [crT_bk (by omega)]; exact congrArg _ (funext fun k => (crT_mem_cu.1 (crT_cu_ne a) k).symm)
  rw [e, st_up_bk hj, crT_bk hj]
  exact congrArg _ (funext fun k => by rw [crT_co, pow_succ, Int.mul_ediv_mul_of_pos _ _ h]; rfl)
theorem crT_pre (hj : j + 1 ≤ N) (Y : Finset (Fin 4 → ℤ)) :
    (st_pre (Y.image (crT_p (L ^ (N - (j + 1)))) : Finset (st_Blk L N (j + 1))) : Finset (st_Blk L N j)) = (crT_sb L Y).image (crT_p (L ^ (N - j))) := by
  have hL : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
  ext b
  rw [stF_mem_pre, mem_image, mem_image]
  constructor
  · rintro ⟨c, hc, e⟩
    have hb : b = crT_p (L ^ (N - j)) fun i => ((b i).val : ℤ) := by funext i; simp [crT_p]
    rw [hb, crT_up_p hj] at e
    have h2 : ∀ i, ∃ t : ℤ, ((b i).val : ℤ) / (L : ℤ) - c i = (L ^ (N - (j + 1)) : ℕ) * t := fun i => by
      have := congrFun e i
      simp only [crT_p, crT_up] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, ← this, sub_self])
    choose t ht using h2
    have eL : (L : ℤ) ^ (N - j) = (L : ℤ) * (L : ℤ) ^ (N - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    refine ⟨fun i => (b i).val - (L : ℤ) ^ (N - j) * t i, crT_mem_sb.2 ?_, ?_⟩
    · convert hc using 1
      funext i
      rw [crT_up, eL, mul_assoc, Int.sub_mul_ediv_left _ _ hL.ne']
      have := ht i; push_cast at this; linarith
    · funext i
      have : ((L : ZMod (L ^ (N - j))) ^ (N - j)) = 0 := by exact_mod_cast ZMod.natCast_self (L ^ (N - j))
      simp only [crT_p]; push_cast; rw [this, ZMod.natCast_zmod_val]; ring
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, crT_mem_sb.1 ha, (crT_up_p hj a).symm⟩
theorem crT_sb_Sp {r' : ℤ} {Y : Finset (Fin 4 → ℤ)} (h : crT_Sp r' Y) : crT_Sp ((L : ℤ) * r' + L) (crT_sb L Y) := fun a ha b hb i => by
  have hL : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
  have h1 := h _ (crT_mem_sb.1 ha) _ (crT_mem_sb.1 hb) i
  simp only [crT_up] at h1
  have e1 := Int.mul_ediv_add_emod (a i) L; have e2 := Int.mul_ediv_add_emod (b i) L
  have p1 := Int.emod_nonneg (a i) hL.ne'; have p2 := Int.emod_nonneg (b i) hL.ne'
  have q1 := Int.emod_lt_of_pos (a i) hL; have q2 := Int.emod_lt_of_pos (b i) hL
  have h3 : |(L : ℤ) * (a i / L - b i / L)| ≤ L * r' := by rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left h1 hL.le
  have h4 := abs_le.1 h3
  rw [mul_sub] at h4
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem crT_sb_In {Y D : Finset (Fin 4 → ℤ)} (h : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D) : crT_In L j (3 * L ^ (j + 1)) (crT_sb L Y) D := fun a ha => by
  have hL : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
  refine subset_trans ?_ (h _ (crT_mem_sb.1 ha))
  have : crT_co L j a ∈ bnd_box (L ^ (j + 1)) (crT_co L (j + 1) (crT_up L a)) := crT_box.2 fun i => by
    have e1 := Int.mul_ediv_add_emod (a i) L
    have p1 := Int.emod_nonneg (a i) hL.ne'; have q1 := Int.emod_lt_of_pos (a i) hL
    have e : crT_co L j a i - crT_co L (j + 1) (crT_up L a) i = (L : ℤ) ^ j * (a i % L) := by
      simp only [crT_co, crT_up]; rw [pow_succ]; linear_combination (L : ℤ) ^ j * (-e1)
    rw [e, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg p1]
    push_cast; rw [pow_succ]; exact mul_le_mul_of_nonneg_left q1.le (by positivity)
  exact (crT_box_sub this).trans (bnd_box_mono (by omega) _)
open Classical in
theorem crT_sum_M3 (hj : j + 1 ≤ N) {r' : ℤ} {Y : Finset (Fin 4 → ℤ)} (hY : crT_Sp r' Y) (hr' : r' + 1 ≤ (L ^ (N - (j + 1)) : ℕ))
    (hr : (L : ℤ) * r' + L + 1 ≤ (L ^ (N - j) : ℕ)) {A : Type*} [AddCommMonoid A] (f : Finset (st_Blk L N j) → A) :
    ∑ Z ∈ univ.filter (fun Z : Finset (st_Blk L N j) => Z.image st_up = Y.image (crT_p (L ^ (N - (j + 1))))), f Z =
      ∑ T ∈ (crT_sb L Y).powerset.filter (fun T => T.image (crT_up L) = Y), f (T.image (crT_p _)) := by
  have iY : Set.InjOn (crT_p (L ^ (N - (j + 1)))) (Y : Set _) := crT_J_Sp hY hr'
  have iS : Set.InjOn (crT_p (L ^ (N - j))) (crT_sb L Y : Set _) := crT_J_Sp (crT_sb_Sp hY) hr
  have up : ∀ T : Finset (Fin 4 → ℤ), (T.image (crT_p (L ^ (N - j)))).image (st_up (L := L) (N := N) (j := j)) = (T.image (crT_up L)).image (crT_p _) := fun T => by
    rw [image_image, image_image]; exact image_congr fun a _ => crT_up_p hj a
  rw [← sum_image (g := fun T => T.image (crT_p (L ^ (N - j)))) (f := f) fun T hT T' hT' e => image_injOn_powerset_of_injOn iS (mem_filter.1 hT).1 (mem_filter.1 hT').1 e]
  refine sum_congr ?_ fun _ _ => rfl
  ext Z
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    have hZ := stF_sub_pre h.subset
    rw [crT_pre hj] at hZ
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hZ
    have hT' : T ⊆ crT_sb L Y := by exact_mod_cast hT
    rw [up] at h
    refine ⟨T, ⟨mem_powerset.2 hT', ?_⟩, rfl⟩
    exact image_injOn_powerset_of_injOn iY (mem_powerset.2 fun c hc => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hc; exact crT_mem_sb.1 (hT' ha)) (mem_powerset.2 (Subset.refl _)) h
  · rintro ⟨T, ⟨_, h⟩, rfl⟩
    rw [up, h]
end
section
variable {L N N' j : ℕ} [NeZero L] {w Γ : st_Cov L N} {w' Γ' : st_Cov L N'} {V : st_Pot L N} {V' : st_Pot L N'} {K : st_Act L N j} {K' : st_Act L N' j} {r r' : ℤ}
  {D Y : Finset (Fin 4 → ℤ)}
/-- The assumptions for the step. -/
structure crT_Hq (r r' : ℤ) (w Γ : st_Cov L N) (w' Γ' : st_Cov L N') (V : st_Pot L N) (V' : st_Pot L N') (K : st_Act L N j) (K' : st_Act L N' j) : Prop where
  H : crT_Hp (L ^ (j + 1)) j r w w' V V' K K'
  hΓ : crT_CC (L ^ (j + 1)) Γ Γ'
  hj : j + 1 ≤ N
  hj' : j + 1 ≤ N'
  hr : (L : ℤ) * (r' + 10) ≤ r
  n : r + 4 ≤ (L ^ (N - j) : ℕ)
  n' : r + 4 ≤ (L ^ (N' - j) : ℕ)
  m : r' + 4 ≤ (L ^ (N - (j + 1)) : ℕ)
  m' : r' + 4 ≤ (L ^ (N' - (j + 1)) : ℕ)
theorem crT_It_mem (Q : crT_Hq r r' w Γ w' Γ' V V' K K') {a : Fin 4 → ℤ} (hD : bnd_box (3 * L ^ (j + 1)) (crT_co L j a) ⊆ D) :
    (st_It w Γ V K (crT_p _ a), st_It w' Γ' V' K' (crT_p _ a)) ∈ crT_Cs L N N' D :=
  crT_I_mem Q.H (crT_U Q.H Q.hΓ) (Q.H.hw.add Q.hΓ) hD
theorem crT_ItR (Q : crT_Hq r r' w Γ w' Γ' V V' K K') {T : Finset (Fin 4 → ℤ)} (hT : crT_In L j (3 * L ^ (j + 1)) T D) (h1 : crT_J (L ^ (N - j)) T) (h2 : crT_J (L ^ (N' - j)) T) :
    crT_R D (∏ b ∈ T.image (crT_p (L ^ (N - j))), st_It w Γ V K b) (∏ b ∈ T.image (crT_p (L ^ (N' - j))), st_It w' Γ' V' K' b) := by
  rw [prod_image h1, prod_image h2]
  exact crT_R.prod _ fun a ha => (crT_It_mem Q (hT a ha)).2.2
theorem crT_K3_R (Q : crT_Hq r r' w Γ w' Γ' V V' K K') (hY : crT_Sp r' Y) (hW : crT_Wd L N N' (L ^ (j + 1)) D)
    (hD : crT_In L (j + 1) (4 * L ^ (j + 1)) Y D) :
    crT_R D (st_K3 w Γ V K (Y.image (crT_p _))) (st_K3 w' Γ' V' K' (Y.image (crT_p _))) := by
  classical
  intro φ φ' e
  have hL : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast NeZero.pos L
  have hr := Q.hr; have n := Q.n; have n' := Q.n'; have m := Q.m; have m' := Q.m'
  have sS := crT_sb_Sp (L := L) hY
  have hr2 : (L : ℤ) * r' + L ≤ r := by nlinarith
  have sI := crT_sb_In (j := j) hD
  have i1 : crT_J (L ^ (N - j)) (crT_sb L Y) := crT_J_Sp sS (by omega)
  have i2 : crT_J (L ^ (N' - j)) (crT_sb L Y) := crT_J_Sp sS (by omega)
  simp only [st_K3, st_M3]
  rw [crT_sum_M3 Q.hj hY (by omega) (by omega), crT_sum_M3 Q.hj' hY (by omega) (by omega)]
  refine sum_congr rfl fun T hT => ?_
  have hT' : T ⊆ crT_sb L Y := mem_powerset.1 (mem_filter.1 hT).1
  congr 1
  · rw [crT_pre Q.hj, crT_pre Q.hj', ← image_sdiff_of_injOn i1 hT', ← image_sdiff_of_injOn i2 hT']
    have := crT_ItR Q (T := crT_sb L Y \ T) (D := D) (fun a ha => sI a (mem_sdiff.1 ha).1) (i1.mono (by exact_mod_cast sdiff_subset)) (i2.mono (by exact_mod_cast sdiff_subset)) φ φ' e
    simpa only [Finset.prod_apply] using this
  · have key : ∀ {N : ℕ} (F : st_Blk L N j → st_Fn L N) (G : st_Act L N j) (c : st_Blk L N j → ℂ) (φ : st_Fld L N) Z (ζ : st_Fld L N),
        circ (st_G L N j) (fun b => F b (φ + ζ) - c b) (fun Z => G Z (φ + ζ)) Z =
          circ (st_G L N j) (fun b ζ => F b (φ + ζ) - c b) (fun Z ζ => G Z (φ + ζ)) Z ζ := fun F G c φ Z ζ =>
      st_circ_map (Pi.evalRingHom (fun _ => ℂ) ζ) (fun b ζ => F b (φ + ζ) - c b) (fun Z ζ => G Z (φ + ζ)) Z
    simp only [key]
    have mem : (circ (st_G L N j) (fun b ζ => st_I w (st_Vh w V K) b (φ + ζ) - st_It w Γ V K b φ) (fun Z ζ => st_K2 w V K Z (φ + ζ)) (T.image (crT_p _)),
        circ (st_G L N' j) (fun b ζ => st_I w' (st_Vh w' V' K') b (φ' + ζ) - st_It w' Γ' V' K' b φ') (fun Z ζ => st_K2 w' V' K' Z (φ' + ζ)) (T.image (crT_p _))) ∈
          crT_Cs L N N' D := by
      have sh : ∀ {F : st_Fn L N} {F' : st_Fn L N'}, (F, F') ∈ crT_Cs L N N' D → ((fun ζ => F (φ + ζ)), (fun ζ => F' (φ' + ζ))) ∈ crT_Cs L N N' D := fun h =>
        ⟨h.1.comp (contDiff_const.add contDiff_id), h.2.1.comp (contDiff_const.add contDiff_id), fun ζ ζ' e' => h.2.2 _ _ fun x hx => by
          simp only [Pi.add_apply]; rw [e x hx, e' x hx]⟩
      refine crT_circ_mem (crT_Cs L N N' D) (sS.mono hT' hr2) (by omega) (by omega) (fun a ha => ?_) fun W hW' _ => ?_
      · have hc : ((fun _ => st_It w Γ V K (crT_p _ a) φ : st_Fn L N), (fun _ => st_It w' Γ' V' K' (crT_p _ a) φ' : st_Fn L N')) ∈ crT_Cs L N N' D :=
          ⟨contDiff_const, contDiff_const, fun _ _ _ => (crT_It_mem Q (sI a (hT' ha))).2.2 φ φ' e⟩
        exact (crT_Cs L N N' D).sub_mem (sh (crT_I_mem Q.H (crT_Vh Q.H) Q.H.hw (sI a (hT' ha)))) hc
      · exact sh (crT_K2_mem Q.H (sS.mono (hW'.trans hT') hr2) n n' fun a ha => sI a (hT' (hW' ha)))
    exact crT_int hW.i hW.i' (Q.hΓ.cg hW) Q.hΓ.psd Q.hΓ.psd' mem.2.2 mem.1.continuous
end
end Rg
