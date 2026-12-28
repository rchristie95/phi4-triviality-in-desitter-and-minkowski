import FixedCoupling.RgCrT1
import FixedCoupling.RgCrT3
/-!
# Transport between two tori, part 4: monomials, localisation, pairs of covariances of finite range
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem crT_J_Sp {M : ℕ} {r : ℤ} {D : Finset (Fin 4 → ℤ)} (h : crT_Sp r D) (hr : r + 1 ≤ M) : crT_J M D := fun a ha b hb e => crT_inj hr (h a ha b hb) e
theorem crT_box_trans {A : Type*} [CommRing A] [DecidableEq A] {a b : ℕ} {x y z : Fin 4 → A} (h : y ∈ bnd_box a x) (h' : z ∈ bnd_box b y) :
    z ∈ bnd_box (a + b) x := by
  obtain ⟨u, hu, e⟩ := bnd_mem_box.1 h
  obtain ⟨v, hv, e'⟩ := bnd_mem_box.1 h'
  refine bnd_mem_box.2 ⟨u + v, fun i => (abs_add_le _ _).trans ?_, fun i => by rw [e' i, e i]; push_cast [Pi.add_apply]; ring⟩
  push_cast; exact add_le_add (hu i) (hv i)
theorem crT_box_symm {A : Type*} [CommRing A] [DecidableEq A] {a : ℕ} {x y : Fin 4 → A} (h : y ∈ bnd_box a x) : x ∈ bnd_box a y := by
  obtain ⟨u, hu, e⟩ := bnd_mem_box.1 h
  exact bnd_mem_box.2 ⟨-u, fun i => by simpa using hu i, fun i => by rw [e i]; simp⟩
theorem crT_box_sub {a b : ℕ} {x y : Fin 4 → ℤ} (h : y ∈ bnd_box a x) : bnd_box b y ⊆ bnd_box (a + b) x := fun _ hz => crT_box_trans h hz
/-- A sum over the torus of terms that vanish off a box. -/
theorem crT_sum_far {M k : ℕ} [NeZero M] {A : Type*} [AddCommMonoid A] {x : Fin 4 → ℤ} (hM : 2 * k + 1 ≤ M) (f : norm_Site 4 M → A)
    (h : ∀ z, z ∉ bnd_box k (crT_p M x) → f z = 0) : ∑ z, f z = ∑ v ∈ bnd_box k x, f (crT_p M v) := by
  symm
  refine sum_of_injOn (crT_p M) (crT_J_Sp (crT_Sp_box k x) (by exact_mod_cast hM)) (fun _ _ => mem_univ _) (fun z _ hz => h z fun hz' => hz ?_) fun _ _ => rfl
  rw [crT_box_p] at hz'; obtain ⟨y, hy, e⟩ := mem_image.1 hz'; exact ⟨y, hy, e⟩

section mon
variable {M M' : ℕ}
theorem crT_single_p (M : ℕ) (μ : Fin 4) : (Pi.single μ 1 : norm_Site 4 M) = crT_p M (Pi.single μ 1) := by
  funext i; by_cases h : i = μ
  · subst h; simp [crT_p]
  · simp [crT_p, h]
theorem crT_mon {φ : norm_Site 4 M → ℝ} {φ' : norm_Site 4 M' → ℝ} {x : Fin 4 → ℤ} (h : crT_Ag (bnd_box 1 x) φ φ') (S : sY_Idx 4) :
    st_mon S φ (crT_p M x) = st_mon S φ' (crT_p M' x) := by
  have k : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → φ (crT_p M (x + v)) = φ' (crT_p M' (x + v)) := fun v hv => h _ (crT_box.2 fun i => by simpa using hv i)
  have s : ∀ μ : Fin 4, ∀ i, |(Pi.single μ 1 : Fin 4 → ℤ) i| ≤ 1 := fun μ i => by by_cases h : i = μ <;> simp [Pi.single_apply, h]
  have a0 := k 0 (by simp)
  have ap := fun μ => k (Pi.single μ 1) (s μ)
  have am := fun μ => k (-Pi.single μ 1) (fun i => by simpa using s μ i)
  have a2 : ∀ μ ν : Fin 4, μ ≠ ν → ∀ e e' : ℤ, |e| ≤ 1 → |e'| ≤ 1 → φ (crT_p M (x + (Pi.single μ e + Pi.single ν e'))) =
      φ' (crT_p M' (x + (Pi.single μ e + Pi.single ν e'))) := fun μ ν hμ e e' he he' => k _ fun i => by
    by_cases h1 : i = μ
    · subst h1; simpa [hμ] using he
    · by_cases h2 : i = ν
      · subst h2; simpa [h1] using he'
      · simp [h1, h2]
  have neg : ∀ (M : ℕ) (μ : Fin 4), crT_p M x - Pi.single μ 1 = crT_p M (x + -Pi.single μ 1) := fun M μ => by rw [crT_single_p, ← crT_p_sub, sub_eq_add_neg]
  have pos : ∀ (M : ℕ) (μ : Fin 4), crT_p M x + Pi.single μ 1 = crT_p M (x + Pi.single μ 1) := fun M μ => by rw [crT_single_p, ← crT_p_add]
  have sn : ∀ μ : Fin 4, (-Pi.single μ 1 : Fin 4 → ℤ) = Pi.single μ (-1) := fun μ => by rw [Pi.single_neg]
  have pp : ∀ (M : ℕ) (μ ν : Fin 4) (e e' : ℤ), (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → crT_p M x + crT_p M (Pi.single μ e) + crT_p M (Pi.single ν e') =
      crT_p M (x + (Pi.single μ e + Pi.single ν e')) := fun M μ ν e e' _ _ => by rw [crT_p_add, crT_p_add]; abel
  have sp : ∀ (M : ℕ) (μ : Fin 4), (Pi.single μ 1 : norm_Site 4 M) = crT_p M (Pi.single μ 1) := crT_single_p
  have sm : ∀ (M : ℕ) (μ : Fin 4) (z : norm_Site 4 M), z - Pi.single μ 1 = z + crT_p M (Pi.single μ (-1)) := fun M μ z => by
    rw [crT_single_p, sub_eq_add_neg, ← sn]; congr 1; funext i; simp [crT_p]
  have a0' : φ (crT_p M x) = φ' (crT_p M' x) := by simpa using a0
  have hD : ∀ μ, st_D μ φ (crT_p M x) = st_D μ φ' (crT_p M' x) := fun μ => by simp only [st_D, neg, pos, ap, am]
  cases S with
  | one => rfl
  | two => simp only [st_mon, a0']
  | four => simp only [st_mon, a0']
  | d1 μ => simp only [st_mon, a0', hD]
  | dd p =>
    simp only [st_mon, a0']
    split_ifs with hp
    · simp only [st_L, neg, pos, ap, am, a0']
    · have key : ∀ e e' : ℤ, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → φ (crT_p M x + crT_p M (Pi.single p.1.1 e) + crT_p M (Pi.single p.1.2 e')) =
          φ' (crT_p M' x + crT_p M' (Pi.single p.1.1 e) + crT_p M' (Pi.single p.1.2 e')) := fun e e' he he' => by
        rw [pp M _ _ e e' he he', pp M' _ _ e e' he he']
        exact a2 _ _ hp _ _ (by rcases he with rfl | rfl <;> simp) (by rcases he' with rfl | rfl <;> simp)
      simp only [st_D]; simp only [sm]; simp only [sp]
      rw [key 1 1 (by simp) (by simp), key 1 (-1) (by simp) (by simp), key (-1) 1 (by simp) (by simp), key (-1) (-1) (by simp) (by simp)]
  | gg p =>
    simp only [st_mon]
    split_ifs
    · simp only [neg, pos, ap, am, a0']
    · simp only [hD]
end mon

section loc
variable {L N N' : ℕ} [NeZero L] {D : Finset (Fin 4 → ℤ)}
theorem crT_Vx {V : st_Pot L N} {V' : st_Pot L N'} {x : Fin 4 → ℤ} (h : V (crT_p _ x) = V' (crT_p _ x)) (hD : bnd_box 1 x ⊆ D) :
    crT_R D (st_Vx V (crT_p _ x)) (st_Vx V' (crT_p _ x)) := fun φ φ' e => by
  simp only [st_Vx]
  exact sum_congr rfl fun S _ => by rw [h, crT_mon (fun y hy => e y (hD hy)) S]
theorem crT_ctr {M : ℕ} {z y : Fin 4 → ℤ} (h : ∀ i, 2 * |y i - z i| < M) (i : Fin 4) : st_ctr (crT_p M z) (crT_p M y) i = y i - z i := by
  have hM : NeZero M := ⟨fun e => by have := h i; have := abs_nonneg (y i - z i); subst e; push_cast at *; omega⟩
  have h1 := h i
  have : ((crT_p M y i - crT_p M z i : ZMod M)).valMinAbs = y i - z i := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp [crT_p], ?_⟩
    have := abs_lt.1 (show |y i - z i| < (M + 1) / 2 by omega)
    constructor <;> omega
  rw [st_ctr, this]; push_cast; ring
/-- The coordinate relative to the barycentre. -/
noncomputable def crT_uZ (S : Finset (Fin 4 → ℤ)) (μ : Fin 4) (y : Fin 4 → ℤ) : ℝ := y μ - (∑ s ∈ S, (s μ : ℝ)) / S.card
theorem crT_u {r : ℤ} (hD : crT_Sp r D) (hr : 2 * r < (L ^ N : ℕ)) {S : Finset (Fin 4 → ℤ)} (hS : S ⊆ D) (hS0 : S.Nonempty) {z y : Fin 4 → ℤ} (hz : z ∈ D)
    (hy : y ∈ D) (μ : Fin 4) : st_u (L := L) (N := N) (crT_p _ z) (S.image (crT_p _)) μ (crT_p _ y) = crT_uZ S μ y := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans (hD z hz z hz 0)
  have i : Set.InjOn (crT_p (L ^ N)) (S : Set _) := (crT_J_Sp hD (by omega)).mono hS
  have k : ∀ y ∈ D, ∀ i, 2 * |y i - z i| < (L ^ N : ℕ) := fun y hy i => by have := hD y hy z hz i; omega
  have c0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS0.card_pos.ne'
  rw [st_u, crT_ctr (k y hy), sum_image i, card_image_of_injOn i, sum_congr rfl fun s hs => crT_ctr (k s (hS hs)) μ, sum_sub_distrib, sum_const, nsmul_eq_mul, crT_uZ]
  field_simp; ring
/-- **`Loc` on two tori**, with any base points. -/
theorem crT_loc {r : ℤ} (hD : crT_Sp r D) (hr : 2 * r < (L ^ N : ℕ)) (hr' : 2 * r < (L ^ N' : ℕ)) {S : Finset (Fin 4 → ℤ)} (hS : S ⊆ D) (hS0 : S.Nonempty)
    {z z' : Fin 4 → ℤ} (hz : z ∈ D) (hz' : z' ∈ D) {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R D F F') (hF : ContDiffAt ℝ ∞ F 0) (hF' : ContDiffAt ℝ ∞ F' 0) :
    st_loc (crT_p _ z) (S.image (crT_p _)) F = st_loc (crT_p _ z') (S.image (crT_p _)) F' := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans (hD z hz z hz 0)
  have i := crT_J_Sp (M := L ^ N) hD (by omega)
  have i' := crT_J_Sp (M := L ^ N') hD (by omega)
  have q : ∀ {N : ℕ} {F : st_Fn L N}, ContDiffAt ℝ ∞ F 0 → ∀ n : ℕ, ContDiffAt ℝ n F 0 := fun h n => contDiffAt_infty.1 h n
  have u := fun {y} hy μ => crT_u (y := y) hD hr hS hS0 hz hy μ
  have u' := fun {y} hy μ => crT_u (y := y) hD hr' hS hS0 hz' hy μ
  have p := fun n {f f'} hf => crT_pr (f := f) (f' := f') i i' h n (q hF n) (q hF' n) hf
  have c : (S.image (crT_p (L ^ N))).card = (S.image (crT_p (L ^ N'))).card := by rw [card_image_of_injOn (i.mono hS), card_image_of_injOn (i'.mono hS)]
  have eM : ∀ μ ν, st_M (crT_p (L ^ N) z) (S.image (crT_p _)) μ ν = st_M (crT_p (L ^ N') z') (S.image (crT_p _)) μ ν := fun μ ν => by
    rw [st_M, st_M, c, sum_image (i.mono hS), sum_image (i'.mono hS)]
    congr 1; exact sum_congr rfl fun s hs => by rw [u (hS hs), u (hS hs), u' (hS hs), u' (hS hs)]
  have p2 : st_pr 2 F (fun _ => 1) = st_pr 2 F' (fun _ => 1) := p 2 fun _ _ => rfl
  have e1 : ∀ μ, st_pr 2 F (fun y => st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 0) + st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 1)) =
      st_pr 2 F' (fun y => st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 0) + st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 1)) := fun μ => p 2 fun y hy => by simp only [u (hy 0), u (hy 1), u' (hy 0), u' (hy 1)]
  have e2 : ∀ μ ν, st_pr 2 F (fun y => st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 0) * st_u (crT_p (L ^ N) z) (S.image (crT_p _)) ν (y 0) + st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 1) * st_u (crT_p (L ^ N) z) (S.image (crT_p _)) ν (y 1)) =
      st_pr 2 F' (fun y => st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 0) * st_u (crT_p (L ^ N') z') (S.image (crT_p _)) ν (y 0) + st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 1) * st_u (crT_p (L ^ N') z') (S.image (crT_p _)) ν (y 1)) := fun μ ν => p 2 fun y hy => by simp only [u (hy 0), u (hy 1), u' (hy 0), u' (hy 1)]
  have e3 : ∀ μ ν, st_pr 2 F (fun y => st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 0) * st_u (crT_p (L ^ N) z) (S.image (crT_p _)) ν (y 1) + st_u (crT_p (L ^ N) z) (S.image (crT_p _)) ν (y 0) * st_u (crT_p (L ^ N) z) (S.image (crT_p _)) μ (y 1)) =
      st_pr 2 F' (fun y => st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 0) * st_u (crT_p (L ^ N') z') (S.image (crT_p _)) ν (y 1) + st_u (crT_p (L ^ N') z') (S.image (crT_p _)) ν (y 0) * st_u (crT_p (L ^ N') z') (S.image (crT_p _)) μ (y 1)) := fun μ ν => p 2 fun y hy => by simp only [u (hy 0), u (hy 1), u' (hy 0), u' (hy 1)]
  funext T
  cases T with
  | one => simp only [st_loc, c]; rw [h 0 0 fun _ _ => rfl]
  | two => simp only [st_loc, c, p2]
  | four => simp only [st_loc, c]; rw [p 4 (f := fun _ => 1) (f' := fun _ => 1) fun _ _ => rfl]
  | d1 μ => simp only [st_loc, c]; rw [e1]
  | dd p' => simp only [st_loc, c, eM, p2]; rw [e2]
  | gg p' => simp only [st_loc, c, eM, p2]; rw [e3]
theorem crT_locx {r : ℤ} (hD : crT_Sp r D) (hr : 2 * r < (L ^ N : ℕ)) (hr' : 2 * r < (L ^ N' : ℕ)) {x : Fin 4 → ℤ} (hx : x ∈ D) {F : st_Fn L N} {F' : st_Fn L N'}
    (h : crT_R D F F') (hF : ContDiffAt ℝ ∞ F 0) (hF' : ContDiffAt ℝ ∞ F' 0) : st_locx (crT_p _ x) F = st_locx (crT_p _ x) F' := by
  have := crT_loc hD hr hr' (singleton_subset_iff.2 hx) (singleton_nonempty x) hx hx h hF hF'
  rwa [image_singleton, image_singleton] at this
end loc

/-! ### Pairs of covariances -/
section cov
variable {L N N' : ℕ} [NeZero L] {D : Finset (Fin 4 → ℤ)} {m : ℕ}
/-- Positive, of range `m`, and equal at distances below `L^N - m`, `L^N' - m`. -/
structure crT_CC (m : ℕ) (C : st_Cov L N) (C' : st_Cov L N') : Prop where
  psd : C.PosSemidef
  psd' : C'.PosSemidef
  rng : ∀ x y, y ∉ bnd_box m x → C x y = 0
  rng' : ∀ x y, y ∉ bnd_box m x → C' x y = 0
  agr : ∀ x y : Fin 4 → ℤ, (∀ i, |y i - x i| + m ≤ (L ^ N : ℕ)) → (∀ i, |y i - x i| + m ≤ (L ^ N' : ℕ)) → C (crT_p _ x) (crT_p _ y) = C' (crT_p _ x) (crT_p _ y)
theorem crT_CC.add {C C₁ : st_Cov L N} {C' C₁' : st_Cov L N'} (h : crT_CC m C C') (h₁ : crT_CC m C₁ C₁') : crT_CC m (C + C₁) (C' + C₁') where
  psd := h.psd.add h₁.psd
  psd' := h.psd'.add h₁.psd'
  rng x y hy := by rw [Matrix.add_apply, h.rng x y hy, h₁.rng x y hy, add_zero]
  rng' x y hy := by rw [Matrix.add_apply, h.rng' x y hy, h₁.rng' x y hy, add_zero]
  agr x y hy hy' := by rw [Matrix.add_apply, Matrix.add_apply, h.agr x y hy hy', h₁.agr x y hy hy']
/-- A window: embedded in both tori, with room for the range. -/
structure crT_Wd (L N N' m : ℕ) (D : Finset (Fin 4 → ℤ)) : Prop where
  r : ∃ r : ℤ, crT_Sp r D ∧ r + m ≤ (L ^ N : ℕ) ∧ r + m ≤ (L ^ N' : ℕ)
  m1 : 1 ≤ m
theorem crT_Wd.i (h : crT_Wd L N N' m D) : crT_J (L ^ N) D := by
  obtain ⟨r, h1, h2, _⟩ := h.r; exact crT_J_Sp h1 (by have := h.m1; omega)
theorem crT_Wd.i' (h : crT_Wd L N N' m D) : crT_J (L ^ N') D := by
  obtain ⟨r, h1, _, h2⟩ := h.r; exact crT_J_Sp h1 (by have := h.m1; omega)
theorem crT_CC.cg {C : st_Cov L N} {C' : st_Cov L N'} (h : crT_CC m C C') (hD : crT_Wd L N N' m D) : crT_Cg D C C' := by
  obtain ⟨r, h1, h2, h3⟩ := hD.r
  exact fun x hx y hy => h.agr x y (fun i => by have := h1 y hy x hx i; omega) fun i => by have := h1 y hy x hx i; omega

variable {C : st_Cov L N}
theorem crT_FC_Cv (hC : C.PosSemidef) {A A' : st_Fn L N} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') :
    st_FC C A A' = st_Cv C (st_heat (-(1 / 2)) C A) (st_heat (-(1 / 2)) C A') := by
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have h1 := stA_heat_deg (-(1 / 2)) C (by omega) hA
  have h2 := stA_heat_deg (-(1 / 2)) C (by omega) hA'
  have i := fun {F : st_Fn L N} (hF : mom_pol 20 F) => stA_heat_inv (1 / 2) C hF
  rw [st_Cv, st_E_heat hC (stA_mul (a := 4) (b := 4) (by omega) h1 h2), st_E_heat hC (m h1), st_E_heat hC (m h2), i (m hA), i (m hA')]; rfl
theorem crT_Vx_dep (V : st_Pot L N) (x : norm_Site 4 (L ^ N)) : norm_Dep (st_Vx V x) (bnd_box 1 x : Finset (norm_Site 4 (L ^ N))) := by
  refine stF_dep_mono (stA_Vx_reg V x).dep fun y hy => ?_
  refine bnd_mem_box.2 ⟨fun i => (y i - x i).valMinAbs, fun i => ?_, fun i => by rw [ZMod.coe_valMinAbs]; ring⟩
  have := hy i; rw [st_ctr] at this; exact_mod_cast this
theorem crT_far (h : ∀ x y, y ∉ bnd_box m x → C x y = 0) {x y : norm_Site 4 (L ^ N)} (hy : y ∉ bnd_box (m + 2) x) :
    ∀ a ∈ ((bnd_box 1 x : Finset (norm_Site 4 (L ^ N))) : Set _), ∀ b ∈ ((bnd_box 1 y : Finset (norm_Site 4 (L ^ N))) : Set _), C a b = 0 := fun a ha b hb =>
  h a b fun hab => hy (by
    have := crT_box_trans (crT_box_trans ha hab) (crT_box_symm hb)
    rwa [show 1 + m + 1 = m + 2 by omega] at this)
theorem crT_FC_far (hC : C.PosSemidef) (h : ∀ x y, y ∉ bnd_box m x → C x y = 0) (V V' : st_Pot L N) {x y : norm_Site 4 (L ^ N)} (hy : y ∉ bnd_box (m + 2) x) :
    st_FC C (st_Vx V x) (st_Vx V' y) = 0 := by
  have p := stA_heat_deg (-(1 / 2)) C (by omega) (stA_Vx_pol V x)
  have p' := stA_heat_deg (-(1 / 2)) C (by omega) (stA_Vx_pol V' y)
  rw [crT_FC_Cv hC (stA_Vx_pol V x) (stA_Vx_pol V' y)]
  exact stF_Cv_zero hC p.1.continuous p'.1.continuous (stB_heat_dep (crT_Vx_dep V x) _ _) (stB_heat_dep (crT_Vx_dep V' y) _ _) (crT_far h hy)
theorem crT_FC_sum (hC : C.PosSemidef) {A : st_Fn L N} (hA : mom_pol 5 A) (V : st_Pot L N) (s) : st_FC C A (st_VX V s) = ∑ y ∈ s, st_FC C A (st_Vx V y) := by
  have q := fun y => stA_heat_deg (-(1 / 2)) C (by omega) (stA_Vx_pol V y)
  have e : st_heat (-(1 / 2)) C (st_VX V s) = ∑ y ∈ s, st_heat (-(1 / 2)) C (st_Vx V y) := by
    unfold st_VX
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; simpa using stA_heat_lin (-(1 / 2)) C (-1) (F := 0) (G := 0) (stA_pol_z _) (stA_pol_z _)
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, ← ih]
      have := stA_heat_lin (-(1 / 2)) C 1 (stA_pol_mono (by omega) (stA_Vx_pol V a)) (stA_pol_mono (by omega) (stA_VX_pol V s))
      rw [one_smul, one_smul] at this; exact this
  rw [crT_FC_Cv hC hA (stA_VX_pol V s), e, stF_Cv_sum_right C s (stA_heat_deg (-(1 / 2)) C (by omega) hA) _ q]
  exact sum_congr rfl fun y _ => (crT_FC_Cv hC hA (stA_Vx_pol V y)).symm
end cov
end Rg
