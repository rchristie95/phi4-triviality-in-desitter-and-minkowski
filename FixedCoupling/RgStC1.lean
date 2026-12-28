import FixedCoupling.RgStSpec9
/-!
# Package 3, part 1: `Loc` on the torus is `sY_loc` of the lift (real and imaginary part)
* `stC_Ch Y X z`: `Y`, `X` in `ℤ⁴` are a chart: `X` near `Y`, projection injective, coordinates around `z` are those of `ℤ⁴` up to a constant.
* `stC_loc_real`, `stC_loc_cplx`: **the device**: `st_loc z (π X) F = sY_loc X (Re F)~ + i sY_loc X (Im F)~`.
* `stC_FZ_VX`: the lift of a potential is `sY_G`.
* `stC_loc_germ`, `stC_loc_lin`: `st_loc` depends on the germ and is linear.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false
variable {L N : ℕ} [NeZero L]

/-! ### Linearity and germs, no geometry -/
theorem stC_pr_germ {F G : st_Fn L N} (h : F =ᶠ[𝓝 0] G) (n : ℕ) (f) : st_pr n F f = st_pr n G f := by
  unfold st_pr; rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
theorem stC_loc_germ {F G : st_Fn L N} (h : F =ᶠ[𝓝 0] G) (z X) : st_loc z X F = st_loc z X G := by
  funext S; cases S <;> simp only [st_loc, stC_pr_germ h, h.eq_of_nhds]
theorem stC_pr_lin {F G : st_Fn L N} (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) (n : ℕ) (f) :
    st_pr n (a • F + G) f = a * st_pr n F f + st_pr n G f := by
  have h : ∀ v, iteratedFDeriv ℝ n (a • F + G) 0 v = a * iteratedFDeriv ℝ n F 0 v + iteratedFDeriv ℝ n G 0 v := fun v => by
    have hF' := hF.of_le (con_le n)
    have hG' := hG.of_le (con_le n)
    have h1 : iteratedFDeriv ℝ n (a • F) 0 = a • iteratedFDeriv ℝ n F 0 := iteratedFDeriv_const_smul_apply hF'
    rw [iteratedFDeriv_add_apply (f := a • F) (hF'.const_smul a) hG', h1]; rfl
  unfold st_pr
  simp only [h, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun y _ => by ring
theorem stC_loc_lin {F G : st_Fn L N} (a : ℂ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) (z X) :
    st_loc z X (a • F + G) = a • st_loc z X F + st_loc z X G := by
  funext S
  cases S <;> simp only [st_loc, stC_pr_lin a hF hG, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem stC_mon_contDiff {M : ℕ} [NeZero M] (S : sY_Idx 4) (x : norm_Site 4 M) : ContDiff ℝ ∞ fun φ : norm_Site 4 M → ℝ => st_mon S φ x := by
  have h : ∀ y : norm_Site 4 M, ContDiff ℝ ∞ fun φ : norm_Site 4 M → ℝ => φ y := fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : norm_Site 4 M => ℝ) y).contDiff
  cases S <;> simp only [st_mon, st_D, st_L] <;> (try split_ifs) <;> fun_prop
theorem stC_Vx_contDiff (V : st_Pot L N) (x) : ContDiff ℝ ∞ (st_Vx V x) :=
  ContDiff.sum fun S _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (stC_mon_contDiff S x))
theorem stC_VX_contDiff (V : st_Pot L N) (s) : ContDiff ℝ ∞ (st_VX V s) := by
  have : st_VX V s = fun φ => ∑ x ∈ s, st_Vx V x φ := by funext φ; simp [st_VX]
  rw [this]; exact ContDiff.sum fun x _ => stC_Vx_contDiff V x

/-! ### Charts -/
/-- `Y`, `X` in `ℤ⁴` are a chart of the torus around `z`. -/
structure stC_Ch (M : ℕ) (Y X : Finset (sY_Site 4)) (z : norm_Site 4 M) : Prop where
  near : ∀ x ∈ X, sY_Near Y x
  ne : X.Nonempty
  inj : Set.InjOn (con_pi (M := M)) (Y : Set (sY_Site 4))
  ctr : ∃ c : Fin 4 → ℝ, ∀ y ∈ Y, ∀ i, st_ctr z (con_pi y) i = y i - c i

section
variable {Y X : Finset (sY_Site 4)} {z : norm_Site 4 (L ^ N)}
open Classical in
/-- The projection of `X`. -/
noncomputable def stC_im (M : ℕ) (X : Finset (sY_Site 4)) : Finset (norm_Site 4 M) := X.image con_pi

theorem stC_Ch.sub {M : ℕ} {z : norm_Site 4 M} (h : stC_Ch M Y X z) : X ⊆ Y := fun x hx => (sY_near_mem (h.near x hx)).1
theorem stC_Ch.sum {M : ℕ} {z : norm_Site 4 M} (h : stC_Ch M Y X z) {A : Type*} [AddCommMonoid A] (f : norm_Site 4 M → A) :
    ∑ t ∈ stC_im M X, f t = ∑ x ∈ X, f (con_pi x) := by
  classical
  unfold stC_im
  exact sum_image fun a ha b hb e => h.inj (h.sub ha) (h.sub hb) e
theorem stC_Ch.card {M : ℕ} {z : norm_Site 4 M} (h : stC_Ch M Y X z) : (stC_im M X).card = X.card := by
  have := h.sum fun _ => 1
  simpa using this
theorem stC_Ch.u (h : stC_Ch (L ^ N) Y X z) (μ : Fin 4) {y : sY_Site 4} (hy : y ∈ Y) :
    st_u z (stC_im _ X) μ (con_pi y) = sY_u (sY_bar X) μ y := by
  obtain ⟨c, hc⟩ := h.ctr
  have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast h.ne.card_pos.ne'
  have e : ∑ x ∈ X, st_ctr z (con_pi x) μ = ∑ x ∈ X, ((x μ : ℝ) - c μ) := sum_congr rfl fun x hx => hc x (h.sub hx) μ
  rw [st_u, h.sum, h.card, e, hc y hy, sum_sub_distrib, sum_const, nsmul_eq_mul, sY_u, sY_bar]
  field_simp; ring
theorem stC_Ch.M (h : stC_Ch (L ^ N) Y X z) (μ ν : Fin 4) : st_M z (stC_im _ X) μ ν = sY_M X μ ν := by
  rw [st_M, h.sum, h.card, sY_M]
  congr 1
  exact sum_congr rfl fun x hx => by rw [h.u μ (h.sub hx), h.u ν (h.sub hx)]

/-- The pairing of a real function that depends on `π Y`. -/
theorem stC_pr_real (h : stC_Ch (L ^ N) Y X z) {G : st_Fld L N → ℝ} (hG : ContDiff ℝ ∞ G)
    (hd : norm_Dep G (con_pi '' (Y : Set (sY_Site 4)))) (n : ℕ) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) :
    st_pr n (fun φ => (G φ : ℂ)) f = (sY_pr n (con_FZ Y G) (fun y => f fun i => con_pi (y i)) : ℝ) := by
  classical
  have e1 : ∀ v, iteratedFDeriv ℝ n (fun φ => (G φ : ℂ)) 0 v = (iteratedFDeriv ℝ n G 0 v : ℂ) := fun v =>
    congrFun (congrArg DFunLike.coe (Complex.ofRealCLM.iteratedFDeriv_comp_left (hG.contDiffAt (x := 0)) (con_le n))) v
  have e2 : ∀ y : Fin n → Y, iteratedFDeriv ℝ n (con_FZ Y G) 0 (fun i => Pi.single (y i) 1) =
      iteratedFDeriv ℝ n G 0 fun i => Pi.single (con_pi (y i : sY_Site 4)) 1 := fun y => by
    rw [con_FZ_diff hG]
    refine con_dir hG hd _ _ fun i t ht => ?_
    have hs : (Pi.single (y i) 1 : Y → ℝ) = sY_res Y fun a => if a = y i then 1 else 0 := by
      funext a; rw [Pi.single_apply]; exact ite_congr (propext Subtype.ext_iff) (fun _ => rfl) (fun _ => rfl)
    rw [hs, con_push_apply h.inj _ ht, Pi.single_apply]
    exact ite_congr (propext ⟨fun e => by rw [e], fun e => h.inj ht (y i).2 e⟩) (fun _ => rfl) (fun _ => rfl)
  have e3 : ∀ t : Fin n → norm_Site 4 (L ^ N), (¬ ∃ y : Fin n → Y, (fun i => con_pi (y i : sY_Site 4)) = t) →
      iteratedFDeriv ℝ n G 0 (fun i => Pi.single (t i) 1) = 0 := fun t ht => by
    obtain ⟨i, hi⟩ : ∃ i, ∀ y ∈ Y, con_pi y ≠ t i := by
      by_contra hc
      push Not at hc
      choose y hy hyt using hc
      exact ht ⟨fun i => ⟨y i, hy i⟩, funext hyt⟩
    rw [con_dir hG hd _ (Function.update (fun i => Pi.single (t i) 1) i 0) fun k y hy => ?_]
    · exact ContinuousMultilinearMap.map_coord_zero _ i (by simp)
    · by_cases hk : k = i
      · subst hk; simp [hi y hy]
      · simp [Function.update_of_ne hk]
  unfold st_pr sY_pr
  simp only [e1, e2]
  push_cast
  congr 1
  symm
  refine sum_of_injOn (fun y : Fin n → Y => fun i => con_pi (y i : sY_Site 4)) ?_ (by simp) ?_ (fun _ _ => rfl)
  · intro y _ y' _ e
    funext i; exact Subtype.ext (h.inj (y i).2 (y' i).2 (congrFun e i))
  · intro t _ ht
    rw [e3 t fun ⟨y, hy⟩ => ht ⟨y, by simp, hy⟩]; simp

theorem stC_pr_congr {n : ℕ} {F : (Y → ℝ) → ℝ} {f g : (Fin n → sY_Site 4) → ℝ} (h : ∀ y : Fin n → Y, f (fun i => y i) = g fun i => y i) :
    sY_pr n F f = sY_pr n F g := by
  unfold sY_pr; congr 1; exact sum_congr rfl fun y _ => by rw [h]

/-- **`Loc` of a real function on the torus is `sY_loc` of its lift.** -/
theorem stC_loc_real (h : stC_Ch (L ^ N) Y X z) {G : st_Fld L N → ℝ} (hG : ContDiff ℝ ∞ G)
    (hd : norm_Dep G (con_pi '' (Y : Set (sY_Site 4)))) (S : sY_Idx 4) :
    st_loc z (stC_im _ X) (fun φ => (G φ : ℂ)) S = (sY_loc X (con_FZ Y G) S : ℝ) := by
  have h0 : con_FZ Y G 0 = G 0 := by simp [con_FZ]
  cases S with
  | one => simp only [st_loc, sY_loc, h.card, h0]; push_cast; rfl
  | two => simp only [st_loc, sY_loc, h.card, stC_pr_real h hG hd]; push_cast; rfl
  | four => simp only [st_loc, sY_loc, h.card, stC_pr_real h hG hd]; push_cast; rfl
  | d1 μ =>
    simp only [st_loc, sY_loc, h.card, stC_pr_real h hG hd]
    rw [stC_pr_congr (Y := Y) (g := fun y => sY_u (sY_bar X) μ (y 0) + sY_u (sY_bar X) μ (y 1))
      fun y => by simp only [h.u _ (y _).2]]
    push_cast; rfl
  | dd p =>
    simp only [st_loc, sY_loc, h.card, stC_pr_real h hG hd, h.M]
    rw [stC_pr_congr (Y := Y) (g := fun y => sY_u (sY_bar X) p.1.1 (y 0) * sY_u (sY_bar X) p.1.2 (y 0) +
      sY_u (sY_bar X) p.1.1 (y 1) * sY_u (sY_bar X) p.1.2 (y 1)) fun y => by simp only [h.u _ (y _).2]]
    push_cast; rfl
  | gg p =>
    simp only [st_loc, sY_loc, h.card, stC_pr_real h hG hd, h.M]
    rw [stC_pr_congr (Y := Y) (g := fun y => sY_u (sY_bar X) p.1.1 (y 0) * sY_u (sY_bar X) p.1.2 (y 1) +
      sY_u (sY_bar X) p.1.2 (y 0) * sY_u (sY_bar X) p.1.1 (y 1)) fun y => by simp only [h.u _ (y _).2]]
    push_cast; rfl

/-- Real and imaginary part of a function. -/
abbrev stC_re (F : st_Fn L N) : st_Fld L N → ℝ := fun φ => (F φ).re
abbrev stC_imp (F : st_Fn L N) : st_Fld L N → ℝ := fun φ => (F φ).im
theorem stC_re_reg {F : st_Fn L N} {W} (hF : st_Reg F W) : ContDiff ℝ ∞ (stC_re F) ∧ (∀ φ, stC_re F (-φ) = stC_re F φ) ∧ norm_Dep (stC_re F) W :=
  ⟨Complex.reCLM.contDiff.comp hF.smooth, fun φ => congrArg Complex.re (hF.even φ), fun φ ψ h => congrArg Complex.re (hF.dep φ ψ h)⟩
theorem stC_im_reg {F : st_Fn L N} {W} (hF : st_Reg F W) : ContDiff ℝ ∞ (stC_imp F) ∧ (∀ φ, stC_imp F (-φ) = stC_imp F φ) ∧ norm_Dep (stC_imp F) W :=
  ⟨Complex.imCLM.contDiff.comp hF.smooth, fun φ => congrArg Complex.im (hF.even φ), fun φ ψ h => congrArg Complex.im (hF.dep φ ψ h)⟩

/-- **The same for complex functions.** -/
theorem stC_loc_cplx (h : stC_Ch (L ^ N) Y X z) {F : st_Fn L N} (hF : st_Reg F (con_pi '' (Y : Set (sY_Site 4)))) (S : sY_Idx 4) :
    st_loc z (stC_im _ X) F S = (sY_loc X (con_FZ Y (stC_re F)) S : ℝ) + (sY_loc X (con_FZ Y (stC_imp F)) S : ℝ) * Complex.I := by
  obtain ⟨a1, -, a3⟩ := stC_re_reg hF
  obtain ⟨b1, -, b3⟩ := stC_im_reg hF
  have e : F = Complex.I • (fun φ => ((stC_imp F φ : ℝ) : ℂ)) + fun φ => ((stC_re F φ : ℝ) : ℂ) := by
    funext φ; apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [stC_loc_lin (F := fun φ => ((stC_imp F φ : ℝ) : ℂ)) (G := fun φ => ((stC_re F φ : ℝ) : ℂ)) _ (Complex.ofRealCLM.contDiff.comp b1).contDiffAt (Complex.ofRealCLM.contDiff.comp a1).contDiffAt]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [stC_loc_real h a1 a3, stC_loc_real h b1 b3]; ring

/-- `V(X)` for constant coefficients, in the chart. -/
theorem stC_VX_lift {M : ℕ} {z : norm_Site 4 M} (h : stC_Ch M Y X z) (c : sY_Idx 4 → ℂ) (φ : norm_Site 4 M → ℝ) :
    ∑ t ∈ stC_im M X, ∑ S, c S * (st_mon S φ t : ℂ) = ∑ x ∈ X, ∑ S, c S * (sY_mon S (con_lift φ) x : ℂ) := by
  rw [h.sum]; simp only [st_mon_lift]

theorem stC_pull_push (h : stC_Ch (L ^ N) Y X z) (ψ : Y → ℝ) : con_pull (L ^ N) Y (con_push (L ^ N) Y ψ) = ψ := by
  have e : ψ = sY_res Y (sY_ext Y ψ) := by funext y; simp [sY_res, sY_ext]
  funext y
  conv_lhs => rw [e]
  change con_push (L ^ N) Y (sY_res Y (sY_ext Y ψ)) (con_pi y) = _
  rw [con_push_apply h.inj _ y.2]; simp [sY_ext]

/-- The lift of a real potential with constant coefficients is `sY_G`. -/
theorem stC_FZ_G (h : stC_Ch (L ^ N) Y X z) (c : sY_Idx 4 → ℝ) :
    con_FZ Y (fun φ : st_Fld L N => ∑ x ∈ X, ∑ S, c S * sY_mon S (con_lift φ) x) = sY_G Y X c := by
  funext ψ
  have : ∑ x ∈ X, ∑ S, c S * sY_mon S (con_lift (con_push (L ^ N) Y ψ)) x = sY_G Y X c (con_pull (L ^ N) Y (con_push (L ^ N) Y ψ)) :=
    sum_congr rfl fun x hx => sum_congr rfl fun S _ => congrArg _ (con_mon_res (h.near x hx) S _).symm
  exact this.trans (by rw [stC_pull_push h])

/-- `V(X)` with constant coefficients is regular on `π Y`. -/
theorem stC_VX_reg (h : stC_Ch (L ^ N) Y X z) (V : st_Pot L N) : st_Reg (st_VX V (stC_im _ X)) (con_pi '' (Y : Set (sY_Site 4))) := by
  have e : ∀ φ, st_VX V (stC_im _ X) φ = ∑ x ∈ X, ∑ S, V (con_pi x) S * (sY_mon S (con_lift φ) x : ℂ) := fun φ => by
    simp only [st_VX, Finset.sum_apply, h.sum, st_Vx, st_mon_lift]
  refine ⟨stC_VX_contDiff _ _, fun φ => ?_, fun φ ψ hφ => ?_⟩
  · rw [e, e]
    refine sum_congr rfl fun x _ => sum_congr rfl fun S _ => ?_
    congr 2
    have : con_lift (-φ) = -con_lift φ := rfl
    rw [this]
    cases S <;> simp only [sY_mon, sY_D, sY_DD, sY_L, Pi.neg_apply] <;> (try split_ifs) <;> ring
  · rw [e, e]
    refine sum_congr rfl fun x hx => sum_congr rfl fun S _ => ?_
    rw [sY_mon_near (h.near x hx) (f := con_lift φ) (g := con_lift ψ) (fun y hy => hφ _ ⟨y, hy, rfl⟩)]

/-- **`Loc_X` is the identity on potentials with coefficients constant on `X`.** -/
theorem stC_loc_proj (h : stC_Ch (L ^ N) Y X z) (c : sY_Idx 4 → ℂ) :
    st_loc z (stC_im _ X) (st_VX (fun _ => c) (stC_im _ X)) = c := by
  funext S
  rw [stC_loc_cplx h (stC_VX_reg h _)]
  have e : ∀ φ, st_VX (fun _ => c) (stC_im _ X) φ = ∑ x ∈ X, ∑ S, c S * (sY_mon S (con_lift φ) x : ℂ) := fun φ => by
    simp only [st_VX, Finset.sum_apply, st_Vx]; exact stC_VX_lift h c φ
  have e1 : stC_re (st_VX (fun _ => c) (stC_im (L ^ N) X)) = fun φ => ∑ x ∈ X, ∑ S, (c S).re * sY_mon S (con_lift φ) x := by
    funext φ; simp only [stC_re, e, Complex.re_sum, Complex.re_mul_ofReal]
  have e2 : stC_imp (st_VX (fun _ => c) (stC_im (L ^ N) X)) = fun φ => ∑ x ∈ X, ∑ S, (c S).im * sY_mon S (con_lift φ) x := by
    funext φ; simp only [stC_imp, e, Complex.im_sum, Complex.im_mul_ofReal]
  rw [e1, e2, stC_FZ_G h fun S => (c S).re, stC_FZ_G h fun S => (c S).im, sY_loc_proj h.near h.ne, sY_loc_proj h.near h.ne]
  exact Complex.re_add_im _
end
end Rg
