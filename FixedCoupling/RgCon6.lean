import FixedCoupling.RgCon5
import FixedCoupling.RgBnd3

/-!
**Proposition 8 (T2, the contraction)** of `notes/t2_t4_norms.md` for the objects of the text:

* `con_T2_small`: `X` a small polymer of the torus `(ℤ/n r)^4` with blocks of side `r`: a set of at most
  16 blocks, connected for touching (`Small (clos_torus n)`), and `X^□ = ⋃_(b ∈ X) b^□` (`con_sq`), `b^□`
  the blocks at distance at most 15. The geometric hypotheses of `con_T2` are proved, with `C₀ = 46`.
* `con_T2_point`: `X = {x}` and `F` depends on the field within distance `C₀ R` of `x`.
* `con_T2_complex`, `con_T2_small_complex`: complex `F`, with `Loc` applied to the real and to the
  imaginary part (`con_LocC`).
* `con_Loc_norm`: **T1**, `‖(Loc_X F)(X)‖_(h,T(0)) ≤ C ‖F‖_(h,T(0))` on the torus.

DIFFERENCE FROM THE TEXT. "`j + 1 < N`" is replaced by the weaker `194 ≤ n`, `n = L^(N-j) ≥ 81²` the
number of blocks in a direction. `L ≥ 2` is a real number. `Loc_X` is computed in the universal cover, in the
chart around a block `b₀` of `X` (any block, the theorem holds for each): `con_covT b₀ 15 X` are the sites of
`X` in this chart, and `con_covT_image` says that they project onto the sites of `X`; the projection is
injective there (`con_covT_inj`). That the result does not depend on `b₀` is not proved separately (it is
the translation covariance of `Loc`, `sY_loc_tr`).
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

/-! ### T1 on the torus -/

/-- **T1**: the bound of `Loc_X` in the Taylor norm at zero field, on the torus. -/
theorem con_Loc_norm (d : ℕ) {P : ℕ} (hP : 2 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0), h ≠ 0 → 1 ≤ R → (4 * C0 + 10) * R ≤ M →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (norm_Site d M → ℝ) → ℝ, ContDiff ℝ ∞ F → norm_Dep F (con_pi '' (Y : Set (sY_Site d))) →
    norm_T (norm_Phi h R P) (con_Loc Y X F) 0 ≤ C * norm_T (norm_Phi h R P) F 0 := by
  obtain ⟨C, hC, H⟩ := con_Loc_bound d hP hC0
  refine ⟨C, hC, fun M _ h R hh hR hM Y X hnear h0 hgeo F hF hdep => ?_⟩
  rw [norm_T, norm_T, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => H M h R hh hR hM Y X hnear h0 hgeo F hF hdep n

/-! ### Complex activities -/

section cplx
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma con_T_clm (p : Seminorm ℝ E) (T : A →L[ℝ] B) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) {F : E → A}
    (hF : ContDiff ℝ ∞ F) (φ : E) : norm_T p (fun ψ => T (F ψ)) φ ≤ norm_T p F φ := by
  refine tsum_le_tsum fun n => ?_
  rw [norm_A, norm_A]
  gcongr
  refine norm_D_le fun f hf => ?_
  have := congrFun (congrArg DFunLike.coe
    (T.iteratedFDeriv_comp_left (hF.contDiffAt (x := φ)) (con_le n))) f
  refine le_trans ?_ (norm_le_D p F φ f hf)
  rw [show (fun ψ => T (F ψ)) = T ∘ F from rfl, this, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hT _)

/-- A bound for the real and the imaginary part gives one for the sum. -/
lemma con_cplx (p' p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) {Q₁ Q₂ : E → ℝ}
    (h₁ : ContDiff ℝ ∞ Q₁) (h₂ : ContDiff ℝ ∞ Q₂) (φ : E) (K : ℝ≥0∞)
    (b₁ : norm_T p' (fun ψ => (F ψ).re - Q₁ ψ) φ ≤
      K * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p (fun ψ => (F ψ).re) (t • φ))
    (b₂ : norm_T p' (fun ψ => (F ψ).im - Q₂ ψ) φ ≤
      K * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p (fun ψ => (F ψ).im) (t • φ)) :
    norm_T p' (fun ψ => F ψ - (Q₁ ψ + Q₂ ψ * Complex.I)) φ ≤
      2 * K * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) := by
  have r : ContDiff ℝ ∞ fun ψ => (F ψ).re := Complex.reCLM.contDiff.comp hF
  have i : ContDiff ℝ ∞ fun ψ => (F ψ).im := Complex.imCLM.contDiff.comp hF
  have e : (fun ψ => F ψ - (Q₁ ψ + Q₂ ψ * Complex.I)) = fun ψ =>
      Complex.ofRealCLM ((F ψ).re - Q₁ ψ) + (Complex.I • Complex.ofRealCLM) ((F ψ).im - Q₂ ψ) := by
    ext1 ψ
    apply Complex.ext <;> simp
  have c1 : ContDiff ℝ ∞ fun ψ => Complex.ofRealCLM ((F ψ).re - Q₁ ψ) :=
    Complex.ofRealCLM.contDiff.comp (r.sub h₁)
  have c2 : ContDiff ℝ ∞ fun ψ => (Complex.I • Complex.ofRealCLM) ((F ψ).im - Q₂ ψ) :=
    (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp (i.sub h₂)
  rw [e]
  refine (norm_T_add_le p' c1 c2 φ).trans ?_
  have s1 : (⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p (fun ψ => (F ψ).re) (t • φ)) ≤
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) := iSup₂_mono fun t _ =>
    con_T_clm p Complex.reCLM (fun a => by simpa using Complex.abs_re_le_norm a) hF _
  have s2 : (⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p (fun ψ => (F ψ).im) (t • φ)) ≤
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ) := iSup₂_mono fun t _ =>
    con_T_clm p Complex.imCLM (fun a => by simpa using Complex.abs_im_le_norm a) hF _
  have t1 := (con_T_clm p' Complex.ofRealCLM (fun a => by simp) (r.sub h₁) φ).trans
    (b₁.trans (mul_le_mul_right s1 K))
  have t2 := (con_T_clm p' (Complex.I • Complex.ofRealCLM) (fun a => by simp) (i.sub h₂) φ).trans
    (b₂.trans (mul_le_mul_right s2 K))
  exact (add_le_add t1 t2).trans (le_of_eq (by ring))
end cplx

/-- `(Loc_X F)(X)` for complex `F`. -/
noncomputable def con_LocC {d M : ℕ} (Y X : Finset (sY_Site d)) (F : (norm_Site d M → ℝ) → ℂ)
    (φ : norm_Site d M → ℝ) : ℂ :=
  con_Loc Y X (fun ψ => (F ψ).re) φ + con_Loc Y X (fun ψ => (F ψ).im) φ * Complex.I

/-- **Proposition 8 (T2)** for complex `F`. -/
theorem con_T2_complex (d : ℕ) {P : ℕ} (hP : 3 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ) [NeZero M] (h h' R L : ℝ≥0), h ≠ 0 → h' ≠ 0 → 1 ≤ R → 2 ≤ L → h' / h ≤ 2 / L →
    (4 * C0 + 10) * R ≤ M →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (norm_Site d M → ℝ) → ℂ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F (con_pi '' (Y : Set (sY_Site d))) → ∀ φ : norm_Site d M → ℝ,
    norm_T (norm_Phi h' (L * R) P) (fun ψ => F ψ - con_LocC Y X F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * R) P (con_pi '' (Y : Set (sY_Site d))) φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h R P) F (t • φ) := by
  obtain ⟨C, hC, H⟩ := con_T2 d hP hC0
  refine ⟨2 * C, by positivity, ?_⟩
  intro M _ h h' R L hh hh' hR hL hθL hM Y X hnear h0 hgeo F hF eF hdep φ
  have r : ContDiff ℝ ∞ fun ψ => (F ψ).re := Complex.reCLM.contDiff.comp hF
  have i : ContDiff ℝ ∞ fun ψ => (F ψ).im := Complex.imCLM.contDiff.comp hF
  refine (con_cplx _ _ hF (con_Loc_contDiff hnear _) (con_Loc_contDiff hnear _) φ _
    (H M h h' R L hh hh' hR hL hθL hM Y X hnear h0 hgeo _ r (fun φ => by rw [eF])
      (fun φ ψ hφ => congrArg Complex.re (hdep φ ψ hφ)) φ)
    (H M h h' R L hh hh' hR hL hθL hM Y X hnear h0 hgeo _ i (fun φ => by rw [eF])
      (fun φ ψ hφ => congrArg Complex.im (hdep φ ψ hφ)) φ)).trans (le_of_eq ?_)
  congr 1
  rw [← mul_assoc, mul_assoc 2 C, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-! ### A point -/

/-- **Proposition 8 (T2) for a point** `X = {x}`: `F` depends on the field in `Y`, whose sites are within
`C₀ R` of `x`. -/
theorem con_T2_point (d : ℕ) {P : ℕ} (hP : 3 ≤ P) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ) [NeZero M] (h h' R L : ℝ≥0), h ≠ 0 → h' ≠ 0 → 1 ≤ R → 2 ≤ L → h' / h ≤ 2 / L →
    (4 * C0 + 10) * R ≤ M →
    ∀ (Y : Finset (sY_Site d)) (x : sY_Site d), sY_Near Y x → (∀ y ∈ Y, ∀ i, |(y i : ℝ) - x i| ≤ C0 * R) →
    ∀ F : (norm_Site d M → ℝ) → ℂ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F (con_pi '' (Y : Set (sY_Site d))) → ∀ φ : norm_Site d M → ℝ,
    norm_T (norm_Phi h' (L * R) P) (fun ψ => F ψ - con_LocC Y {x} F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * R) P (con_pi '' (Y : Set (sY_Site d))) φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h R P) F (t • φ) := by
  obtain ⟨C, hC, H⟩ := con_T2_complex d hP hC0
  refine ⟨C, hC, fun M _ h h' R L hh hh' hR hL hθL hM Y x hx hY => H M h h' R L hh hh' hR hL hθL hM Y {x}
    (fun y hy => by rwa [Finset.mem_singleton.1 hy]) (by simp) (by simpa [sY_bar] using hY)⟩

/-! ### Small polymers on the torus -/

/-- The block of a site of the torus with `n` blocks of side `r` in every direction. -/
def con_blk {n r : ℕ} (t : norm_Site 4 (n * r)) : Fin 4 → ZMod n := fun i => (((t i).val / r : ℕ) : ZMod n)

/-- `X^□`, as a set of blocks. -/
def con_sq {n : ℕ} (X : Finset (Fin 4 → ZMod n)) : Finset (Fin 4 → ZMod n) := X.biUnion (bnd_box 15)

lemma con_mem_sq {n : ℕ} {X : Finset (Fin 4 → ZMod n)} {b : Fin 4 → ZMod n} :
    b ∈ con_sq X ↔ ∃ c ∈ X, ∃ z : Fin 4 → ℤ, (∀ i, |z i| ≤ ((15 : ℕ) : ℤ)) ∧ ∀ i, b i = c i + (z i : ZMod n) := by
  unfold con_sq; simp only [Finset.mem_biUnion, bnd_mem_box]

lemma con_sq_sub {n m : ℕ} {X : Finset (Fin 4 → ZMod n)} {b0 : Fin 4 → ZMod n} (h : X ⊆ bnd_box m b0) :
    con_sq X ⊆ bnd_box (m + 15) b0 := by
  intro b hb
  obtain ⟨b1, h1, z, hz, e⟩ := con_mem_sq.1 hb
  obtain ⟨z', hz', e'⟩ := bnd_mem_box.1 (h h1)
  refine bnd_mem_box.2 ⟨fun i => z' i + z i, fun i => ?_, fun i => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    have a1 := hz i; have a2 := hz' i; push_cast at a1 a2 ⊢; linarith
  · rw [e i, e' i]; push_cast; ring

/-- The sites, in the universal cover, of the blocks of `S` at distance at most `m` of `b₀`. -/
def con_covT {n : ℕ} (r : ℕ) (b0 : Fin 4 → ZMod n) (m : ℕ) (S : Finset (Fin 4 → ZMod n)) :
    Finset (sY_Site 4) :=
  (Fintype.piFinset fun i => Ico ((r : ℤ) * (((b0 i).val : ℤ) - m)) (r * ((b0 i).val + m + 1))).filter
    fun x => (fun i => ((x i / (r : ℤ) : ℤ) : ZMod n)) ∈ S

section small
variable {n r : ℕ}

lemma con_mem_covT (hr : 0 < r) (b0 : Fin 4 → ZMod n) (m : ℕ) (S : Finset (Fin 4 → ZMod n))
    (x : sY_Site 4) : x ∈ con_covT r b0 m S ↔
      (∀ i, |x i / (r : ℤ) - (b0 i).val| ≤ m) ∧ (fun i => ((x i / (r : ℤ) : ℤ) : ZMod n)) ∈ S := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  simp only [con_covT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  rw [abs_le, mul_comm (r : ℤ), mul_comm (r : ℤ), ← Int.le_ediv_iff_mul_le hr',
    ← Int.ediv_lt_iff_lt_mul hr']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

variable [NeZero n] [NeZero (n * r)]

omit [NeZero n] in
lemma con_blk_pi (hr : 0 < r) (x : sY_Site 4) :
    con_blk (con_pi x : norm_Site 4 (n * r)) = fun i => ((x i / (r : ℤ) : ℤ) : ZMod n) := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  ext i
  unfold con_blk con_pi
  have h1 : (((x i : ZMod (n * r)).val : ℕ) : ℤ) = x i % ((n * r : ℕ) : ℤ) := ZMod.val_intCast _
  have h2 : ((((x i : ZMod (n * r)).val / r : ℕ) : ℤ) : ZMod n) = ((x i / (r : ℤ) : ℤ) : ZMod n) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_div, h1]
    have h3 := Int.emod_add_mul_ediv (x i) ((n * r : ℕ) : ℤ)
    have h4 : x i = x i % ((n * r : ℕ) : ℤ) + r * (n * (x i / ((n * r : ℕ) : ℤ))) := by
      conv_lhs => rw [← h3]
      push_cast; ring
    have h5 := Int.add_mul_ediv_left (x i % ((n * r : ℕ) : ℤ)) (n * (x i / ((n * r : ℕ) : ℤ))) hr'
    rw [← h4] at h5
    exact ⟨x i / ((n * r : ℕ) : ℤ), by rw [h5]; ring⟩
  rw [← h2]; exact (Int.cast_natCast _).symm

/-- The chart covers exactly the sites of the blocks of `S`. -/
theorem con_covT_image (hr : 0 < r) {b0 : Fin 4 → ZMod n} {m : ℕ} {S : Finset (Fin 4 → ZMod n)}
    (hS : S ⊆ bnd_box m b0) :
    con_pi '' (con_covT r b0 m S : Set (sY_Site 4)) = {t : norm_Site 4 (n * r) | con_blk t ∈ S} := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := ((con_mem_covT hr b0 m S x).1 hx).2
    change con_blk _ ∈ S
    rwa [con_blk_pi hr]
  · intro ht
    obtain ⟨z, hz, e⟩ := bnd_mem_box.1 (hS ht)
    have hdiv : ∀ i, ((r : ℤ) * ((b0 i).val + z i) + ((t i).val % r : ℕ)) / (r : ℤ) = (b0 i).val + z i := by
      intro i
      rw [add_comm, Int.add_mul_ediv_left _ _ hr', ← Int.natCast_div, Nat.div_eq_of_lt (Nat.mod_lt _ hr)]
      simp
    have hc : ∀ i, (((b0 i).val + z i : ℤ) : ZMod n) = con_blk t i := by
      intro i; rw [e i]; push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨fun i => (r : ℤ) * ((b0 i).val + z i) + ((t i).val % r : ℕ), ?_, ?_⟩
    · refine (con_mem_covT hr b0 m S _).2 ⟨fun i => ?_, ?_⟩
      · rw [hdiv]; simpa using hz i
      · have : (fun i => ((((r : ℤ) * ((b0 i).val + z i) + ((t i).val % r : ℕ)) / (r : ℤ) : ℤ) : ZMod n)) =
            con_blk t := by ext i; rw [hdiv, hc]
        rw [this]; exact ht
    · ext i
      have h1 : t i = (((t i).val : ℤ) : ZMod (n * r)) := by simp
      conv_rhs => rw [h1]
      unfold con_pi
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h2 : ((n : ℕ) : ℤ) ∣ (((t i).val / r : ℕ) : ℤ) - ((b0 i).val + z i) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hc i]
        unfold con_blk; exact (Int.cast_natCast _).symm
      obtain ⟨c, hc'⟩ := h2
      refine ⟨c, ?_⟩
      have h3 : (((t i).val : ℕ) : ℤ) = r * (((t i).val / r : ℕ) : ℤ) + ((t i).val % r : ℕ) := by
        exact_mod_cast (Nat.div_add_mod (t i).val r).symm
      push_cast at h3 hc' ⊢
      linear_combination h3 + (r : ℤ) * hc'

omit [NeZero n] [NeZero (n * r)] in
lemma con_covT_bd {b0 : Fin 4 → ZMod n} {m : ℕ} {S : Finset (Fin 4 → ZMod n)}
    {x : sY_Site 4} (hx : x ∈ con_covT r b0 m S) (i : Fin 4) :
    (r : ℝ) * ((b0 i).val - m) ≤ x i ∧ (x i : ℝ) ≤ r * ((b0 i).val + m + 1) := by
  have h := (Finset.mem_filter.1 hx).1
  have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 h i)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.le⟩

omit [NeZero n] [NeZero (n * r)] in
/-- The chart is injective. -/
theorem con_covT_inj (hr : 0 < r) (b0 : Fin 4 → ZMod n) {m : ℕ} (hm : 2 * m + 1 < n)
    (S : Finset (Fin 4 → ZMod n)) :
    Set.InjOn (con_pi (M := n * r)) (con_covT r b0 m S : Set (sY_Site 4)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine con_inj (fun i => (r : ℝ) * ((b0 i).val + 1 / 2)) (ρ := r * (m + 1 / 2)) (fun y hy i => ?_) ?_
  · obtain ⟨h1, h2⟩ := con_covT_bd hy i
    rw [abs_le]; constructor <;> linarith
  · have : (2 * m + 1 : ℝ) < n := by exact_mod_cast hm
    push_cast
    nlinarith

omit [NeZero (n * r)] in
lemma con_small_geo (hr : 0 < r) {X : Finset (Fin 4 → ZMod n)} (hX : Small (clos_torus n) X)
    {b0 : Fin 4 → ZMod n} (hb : b0 ∈ X) :
    X ⊆ bnd_box 15 b0 ∧ con_sq X ⊆ bnd_box 30 b0 ∧
    (∀ x ∈ con_covT r b0 15 X, sY_Near (con_covT r b0 30 (con_sq X)) x) ∧
    (con_covT r b0 15 X).Nonempty ∧
    ∀ y ∈ con_covT r b0 30 (con_sq X), ∀ i, |(y i : ℝ) - sY_bar (con_covT r b0 15 X) i| ≤ 46 * r := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have h15 : X ⊆ bnd_box 15 b0 := (bnd_conn_box (bnd_step_torus n) hX.1 hb).trans
    (bnd_box_mono (by have := hX.2; omega) b0)
  have hne : (con_covT r b0 15 X).Nonempty := by
    refine ⟨fun i => r * (b0 i).val, (con_mem_covT hr b0 15 X _).2 ⟨fun i => ?_, ?_⟩⟩
    · simp [Int.mul_ediv_cancel_left _ hr'.ne']
    · simpa [Int.mul_ediv_cancel_left _ hr'.ne'] using hb
  refine ⟨h15, (con_sq_sub h15).trans (bnd_box_mono (by omega) b0), ?_, hne, ?_⟩
  · intro x hx a ha
    obtain ⟨h1, h2⟩ := (con_mem_covT hr b0 15 X x).1 hx
    have hadd : ∀ k : ℤ, (k + r) / (r : ℤ) = k / (r : ℤ) + 1 := fun k => by
      simpa using Int.add_mul_ediv_left k 1 hr'.ne'
    have h3 : ∀ i, |a i / (r : ℤ) - x i / (r : ℤ)| ≤ 1 := fun i => by
      have h := abs_le.1 (ha i)
      have a1 : a i / (r : ℤ) ≤ x i / (r : ℤ) + 1 := by
        rw [← hadd]; exact Int.ediv_le_ediv hr' (by linarith)
      have a2 : x i / (r : ℤ) ≤ a i / (r : ℤ) + 1 := by
        rw [← hadd]; exact Int.ediv_le_ediv hr' (by linarith)
      rw [abs_le]; constructor <;> linarith
    refine (con_mem_covT hr b0 30 _ a).2 ⟨fun i => ?_, ?_⟩
    · refine (abs_sub_le _ (x i / (r : ℤ)) _).trans ?_
      have a1 := h1 i; have a2 := h3 i; push_cast at a1 a2 ⊢; linarith
    · refine con_mem_sq.2 ⟨_, h2, fun i => a i / (r : ℤ) - x i / (r : ℤ),
        fun i => (h3 i).trans (by norm_num), fun i => ?_⟩
      push_cast; ring
  · intro y hy i
    have hc : (0 : ℝ) < (con_covT r b0 15 X).card := by exact_mod_cast hne.card_pos
    obtain ⟨y1, y2⟩ := con_covT_bd hy i
    have b1 : (r : ℝ) * ((b0 i).val - 15) ≤ sY_bar (con_covT r b0 15 X) i := by
      rw [sY_bar, le_div_iff₀ hc]
      have := Finset.card_nsmul_le_sum (con_covT r b0 15 X) (fun x => (x i : ℝ)) _
        fun x hx => (con_covT_bd hx i).1
      rw [nsmul_eq_mul] at this; push_cast at this; linarith
    have b2 : sY_bar (con_covT r b0 15 X) i ≤ (r : ℝ) * ((b0 i).val + 15 + 1) := by
      rw [sY_bar, div_le_iff₀ hc]
      have := Finset.sum_le_card_nsmul (con_covT r b0 15 X) (fun x => (x i : ℝ)) _
        fun x hx => (con_covT_bd hx i).2
      rw [nsmul_eq_mul] at this; push_cast at this; linarith
    push_cast at y1 y2
    rw [abs_le]; constructor <;> linarith
end small

/-- **Proposition 8 (T2), the contraction, for small polymers** of the torus `(ℤ/n r)^4` with blocks of
side `r`. `h₊ = h'`, `R₊ = L r`; `F` depends on the field in `X^□`. Complex `F`. -/
theorem con_T2_small_complex {P : ℕ} (hP : 3 ≤ P) : ∃ C : ℝ, 0 < C ∧
    ∀ (n r : ℕ) [NeZero n] [NeZero (n * r)] (h h' L : ℝ≥0), 194 ≤ n → h ≠ 0 → h' ≠ 0 → 2 ≤ L →
    h' / h ≤ 2 / L →
    ∀ X : Finset (Fin 4 → ZMod n), Small (clos_torus n) X → ∀ b0 ∈ X,
    ∀ F : (norm_Site 4 (n * r) → ℝ) → ℂ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F {t | con_blk t ∈ con_sq X} → ∀ φ : norm_Site 4 (n * r) → ℝ,
    norm_T (norm_Phi h' (L * r) P)
        (fun ψ => F ψ - con_LocC (con_covT r b0 30 (con_sq X)) (con_covT r b0 15 X) F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * r) P {t | con_blk t ∈ con_sq X} φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h r P) F (t • φ) := by
  obtain ⟨C, hC, H⟩ := con_T2_complex 4 hP (by norm_num : (0 : ℝ) ≤ 46)
  refine ⟨C, hC, ?_⟩
  intro n r _ inst h h' L hn hh hh' hL hθ X hX b0 hb F hF eF hdep φ
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exact absurd (by simp [h0]) inst.out
    · exact h0
  obtain ⟨_, g2, g3, g4, g5⟩ := con_small_geo hr hX hb
  have hW := con_covT_image hr g2
  rw [← hW] at hdep ⊢
  refine H (n * r) h h' r L hh hh' (by exact_mod_cast hr) hL hθ ?_ _ _ g3 g4 (by simpa using g5) F hF eF hdep φ
  have : (194 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]

/-- The same for real `F`. -/
theorem con_T2_small {P : ℕ} (hP : 3 ≤ P) : ∃ C : ℝ, 0 < C ∧
    ∀ (n r : ℕ) [NeZero n] [NeZero (n * r)] (h h' L : ℝ≥0), 194 ≤ n → h ≠ 0 → h' ≠ 0 → 2 ≤ L →
    h' / h ≤ 2 / L →
    ∀ X : Finset (Fin 4 → ZMod n), Small (clos_torus n) X → ∀ b0 ∈ X,
    ∀ F : (norm_Site 4 (n * r) → ℝ) → ℝ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F {t | con_blk t ∈ con_sq X} → ∀ φ : norm_Site 4 (n * r) → ℝ,
    norm_T (norm_Phi h' (L * r) P)
        (fun ψ => F ψ - con_Loc (con_covT r b0 30 (con_sq X)) (con_covT r b0 15 X) F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * r) P {t | con_blk t ∈ con_sq X} φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h r P) F (t • φ) := by
  obtain ⟨C, hC, H⟩ := con_T2 4 hP (by norm_num : (0 : ℝ) ≤ 46)
  refine ⟨C, hC, ?_⟩
  intro n r _ inst h h' L hn hh hh' hL hθ X hX b0 hb F hF eF hdep φ
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exact absurd (by simp [h0]) inst.out
    · exact h0
  obtain ⟨_, g2, g3, g4, g5⟩ := con_small_geo hr hX hb
  have hW := con_covT_image hr g2
  rw [← hW] at hdep ⊢
  refine H (n * r) h h' r L hh hh' (by exact_mod_cast hr) hL hθ ?_ _ _ g3 g4 (by simpa using g5) F hF eF hdep φ
  have : (194 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]

end Rg
