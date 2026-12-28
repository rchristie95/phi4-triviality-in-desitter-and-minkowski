import FixedCoupling.RgStC4
/-!
# Package 3, part 5: covariance of `Loc_X` under the lattice symmetries; Spec 3i (from 6s)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

theorem stC_act_pi {M : ℕ} (T : sY_Sym 4) (x : sY_Site 4) : st_act T (con_pi x : norm_Site 4 M) = con_pi (T.act x) := by
  funext i; simp [st_act, con_pi, sY_Sym.act]
theorem stC_act_inj {M : ℕ} (T : sY_Sym 4) : Function.Injective (st_act (M := M) T) := by
  intro x y h
  funext i
  have := congrFun h (T.σ i)
  simp only [st_act, Equiv.symm_apply_apply, add_left_inj] at this
  rcases T.hε (T.σ i) with e | e <;> rw [e] at this
  · simpa using this
  · simpa using this

section
variable {L N : ℕ} [NeZero L]
/-- `φ ↦ φ ∘ T`. -/
noncomputable def stC_P (T : sY_Sym 4) : st_Fld L N →L[ℝ] st_Fld L N := ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (st_act T x)
theorem stC_P_apply (T : sY_Sym 4) (φ : st_Fld L N) (x) : stC_P T φ x = φ (st_act T x) := rfl
theorem stC_P_cd (T : sY_Sym 4) : ContDiff ℝ ∞ (stC_P T : st_Fld L N → st_Fld L N) := (stC_P T : st_Fld L N →L[ℝ] st_Fld L N).contDiff

theorem stC_FZ_tr {Y : Finset (sY_Site 4)} (T : sY_Sym 4) (h1 : Set.InjOn (con_pi (M := L ^ N)) (Y : Set (sY_Site 4)))
    (h2 : Set.InjOn (con_pi (M := L ^ N)) ((Y.image T.act : Finset (sY_Site 4)) : Set (sY_Site 4))) {F : st_Fld L N → ℝ}
    (hF : norm_Dep F (con_pi '' (Y : Set (sY_Site 4)))) :
    con_FZ (Y.image T.act) (fun φ => F (stC_P T φ)) = T.tr (Y.image T.act) (con_FZ Y F) := by
  funext ψ
  refine hF _ _ ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : T.act y ∈ Y.image T.act := mem_image_of_mem _ hy
  rw [stC_P_apply, stC_act_pi]
  have e1 : ψ = sY_res (Y.image T.act) (sY_ext (Y.image T.act) ψ) := by
    funext y; exact (dite_eq_left (c := (y : sY_Site 4) ∈ Y.image T.act) (t := fun h => ψ ⟨y, h⟩) (e := fun _ => (0 : ℝ)) y.2).symm
  have e2 : T.pull Y (Y.image T.act) ψ = sY_res Y (sY_ext Y (T.pull Y (Y.image T.act) ψ)) := by funext y; simp [sY_res, sY_ext]
  rw [e2, con_push_apply h1 _ hy]
  conv_lhs => rw [e1]
  rw [con_push_apply h2 _ hy']
  have : sY_ext Y (T.pull Y (Y.image T.act) ψ) y = T.pull Y (Y.image T.act) ψ ⟨y, hy⟩ := by simp only [sY_ext]; exact dite_eq_left hy
  rw [this, T.pull_apply]
end

theorem st_3i (h6s : Spec6s) : Spec3i := by
  intro E hE T hT X hX F F' hF hFF
  obtain ⟨hj, hn, h81⟩ := stC_ok hE
  obtain ⟨τ, t1, t2, t3, t4⟩ := (h6s E hE T).1 E.j (by omega) hT
  have hS : Small E.G (st_actX T X) := by rw [t3]; exact (st_Small_image τ t2 X).2 hX
  have hsq : ∀ x, st_act T x ∈ st_sq (st_actX T X) ↔ x ∈ st_sq X := fun x => by
    rw [t3]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      exact ⟨a, ha, (t4 15 (by norm_num) a x).1 h⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨τ a, mem_image_of_mem _ ha, (t4 15 (by norm_num) a x).2 h⟩
  have hF'e : F' = fun φ => F (stC_P T φ) := funext hFF
  have hP0 : stC_P T (0 : E.Fld) = 0 := map_zero _
  have hG : st_Germ F' (st_sq (st_actX T X)) := by
    refine ⟨?_, fun φ => ?_, fun φ ψ h => ?_⟩
    · have hc : Filter.Tendsto (stC_P T : E.Fld → E.Fld) (𝓝 0) (𝓝 0) := by
        have := (stC_P T : E.Fld →L[ℝ] E.Fld).continuous.tendsto 0; rwa [hP0] at this
      filter_upwards [hc.eventually hF.smooth] with φ h
      rw [hF'e]; exact h.comp φ (stC_P_cd T).contDiffAt
    · rw [hF'e]; simp only [map_neg]; exact hF.even _
    · rw [hF'e]; exact hF.dep _ _ fun x hx => h _ ((hsq x).2 hx)
  refine ⟨hS, hG, fun x S => ?_⟩
  have hxm : st_bk E.j (st_act T x) ∈ st_actX T X ↔ (st_bk E.j x : E.Bk) ∈ X := by
    rw [t1, t3]; simp
  unfold st_LocX
  by_cases hx : (st_bk E.j x : E.Bk) ∈ X
  swap; · rw [ite_eq_right hx, ite_eq_right (mt hxm.1 hx), mul_zero]
  rw [ite_eq_left hx, ite_eq_left (hxm.2 hx)]
  have hsite : ∀ y, st_act T y ∈ st_sites (st_actX T X) ↔ y ∈ st_sites X := fun y => by
    simp only [st_sites, mem_filter, mem_univ, true_and]
    rw [t1, t3]; simp
  have hx' : x ∈ st_sites X := by simp [st_sites, hx]
  obtain ⟨Fr, hFr, e⟩ := st_Germ_ext hF
  obtain ⟨Y, X1, g⟩ := stC_geo hj hX
  have e' : (fun φ => Fr (stC_P T φ)) =ᶠ[𝓝 0] F' := by
    have hc : Filter.Tendsto (stC_P T : E.Fld → E.Fld) (𝓝 0) (𝓝 0) := by
      have := (stC_P T : E.Fld →L[ℝ] E.Fld).continuous.tendsto 0; rwa [hP0] at this
    rw [hF'e]; exact hc.eventually e
  rw [← g.hY] at hFr
  have hx1 : x ∈ con_pi '' (X1 : Set (sY_Site 4)) := by rw [g.hX]; exact hx'
  obtain ⟨x1, hx1, rfl⟩ := hx1
  have hr0 : (0 : ℝ) < (E.L ^ E.j : ℕ) := by exact_mod_cast pow_pos (NeZero.pos E.L) E.j
  have hbig := stC_big hj hn
  have c1 := g.ch hj hn hx'
  have c2 : stC_Ch (E.L ^ E.N) (Y.image T.act) (X1.image T.act) (con_pi (T.act x1)) := by
    refine stC_ch_mk (ρ := 46 * (E.L ^ E.j : ℕ)) (fun a ha => ?_) (fun y hy a ha i => ?_) (by linarith) (mem_image_of_mem _ hx1)
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact sY_near_map T (fun y hy => mem_image_of_mem _ hy) (g.near b hb)
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy1, rfl⟩ := mem_image.1 hy
      have := g.dist y hy1 b hb (T.σ.symm i)
      simp only [sY_Sym.act]
      rcases T.hε i with h | h <;> rw [h] <;> push_cast at this ⊢ <;> rw [abs_le] at this ⊢ <;> constructor <;> linarith
  have him : stC_im (E.L ^ E.N) (X1.image T.act) = st_sites (st_actX T X) := by
    classical
    ext t
    simp only [stC_im, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← stC_act_pi, hsite, ← mem_coe, ← g.hX]; exact ⟨a, ha, rfl⟩
    · intro ht
      obtain ⟨t, rfl⟩ := Finite.surjective_of_injective (stC_act_inj (M := E.L ^ E.N) T) t
      rw [hsite, ← mem_coe, ← g.hX] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact ⟨a, ha, (stC_act_pi T a).symm⟩
  have hFr' : st_Reg (fun φ => Fr (stC_P T φ)) (con_pi '' ((Y.image T.act : Finset (sY_Site 4)) : Set (sY_Site 4))) := by
    refine ⟨hFr.smooth.comp (stC_P_cd T), fun φ => ?_, fun φ ψ h => hFr.dep _ _ ?_⟩
    · simp only [map_neg]; exact hFr.even _
    · rintro _ ⟨y, hy, rfl⟩
      rw [stC_P_apply, stC_P_apply, stC_act_pi]
      exact h _ ⟨_, by exact_mod_cast mem_image_of_mem _ hy, rfl⟩
  have hzz : st_act T (con_pi x1 : E.Site) ∈ st_sites (st_actX T X) := (hsite _).2 hx'
  rw [stC_loc_chart hj hn hS (stC_base_mem ⟨_, hzz⟩) hzz hG, stC_loc_chart hj hn hX (stC_base_mem ⟨_, hx'⟩) hx' hF, ← stC_loc_germ e', ← stC_loc_germ e,
    ← g.im, ← him, stC_act_pi, stC_loc_cplx c2 hFr', stC_loc_cplx c1 hFr]
  obtain ⟨a1, a2, a3⟩ := stC_re_reg hFr
  obtain ⟨b1, b2, b3⟩ := stC_im_reg hFr
  obtain ⟨a4, a5⟩ := stC_FZ_reg ⟨a1, a2, a3⟩
  obtain ⟨b4, b5⟩ := stC_FZ_reg ⟨b1, b2, b3⟩
  have r1 : con_FZ (Y.image T.act) (stC_re fun φ : E.Fld => Fr (stC_P T φ)) = T.tr (Y.image T.act) (con_FZ Y (stC_re Fr)) := stC_FZ_tr T c1.inj c2.inj a3
  have r2 : con_FZ (Y.image T.act) (stC_imp fun φ : E.Fld => Fr (stC_P T φ)) = T.tr (Y.image T.act) (con_FZ Y (stC_imp Fr)) := stC_FZ_tr T c1.inj c2.inj b3
  rw [r1, r2, sY_loc_tr T (fun y hy => mem_image_of_mem _ hy) c1.near c1.ne a4 a5, sY_loc_tr T (fun y hy => mem_image_of_mem _ hy) c1.near c1.ne b4 b5,
    T.coe_lab, T.coe_lab]
  push_cast; ring
end Rg
