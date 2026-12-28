import FixedCoupling.RgSmaC2
import FixedCoupling.RgSmbA7
/-!
# P3, part 3: the first-step inequality on the torus of the family and its form for weights

`sma_ch F a C f z = a² C ∑_x |f x| / |x-z|²`. `sma_cfs`: `GG(f,f') ≤ 4 a⁴ ∑ h |f'| + √(GG(g,g) GG(f',f'))` for `g ≥ 12 z_* Ω² h`; `f` lives in `|x| ≤ n/3`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- The two-point function of the spins. -/
noncomputable def sma_cg (F : sm_Fam) (a t : ℝ) (x y : F.Site a) : ℝ := smb_G (n := F.L ^ F.N a) F.l ((F.T 0).mass F.νc a t) x y

lemma sma_cG2 (F : sm_Fam) (a t : ℝ) (x y : F.Site a) : F.G2 a t x y = sma_cg F a t x y / (F.ra a * a ^ 2) := rfl

/-- The part `d` of the site mass in the couplings. -/
lemma sma_cg_S2 (F : sm_Fam) (a t : ℝ) (d : F.Site a → ℝ) (x y : F.Site a) :
    sma_cg F a t x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => (F.T 0).mass F.νc a t z + 8 + d z) (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y :=
  bx_tor_avg F.l ((F.T 0).mass F.νc a t) d fun φ => φ x * φ y

/-- **The first-step inequality.** -/
theorem sma_cfirst (B : sm_Base F) (t0 : 0 ≤ t) (x y : F.Site a) :
    sma_cg F a t x y ≤ sma_cg F a 0 x y + ∑ z, sma_cg F a 0 x z * (t * a ^ 2 * F.Om a z ^ 2) * sma_cg F a t z y := by
  set d : F.Site a → ℝ := fun z => t * a ^ 2 * F.Om a z ^ 2 with hd
  have d0 : ∀ z, 0 ≤ d z := fun z => by rw [hd]; positivity
  have D0 : EntryNonneg (Matrix.diagonal d) := fun u v => by
    rw [Matrix.diagonal_apply]; split_ifs; exacts [d0 _, le_rfl]
  have em : (fun z : Tor (F.L ^ F.N a) => (F.T 0).mass F.νc a t z + 8 + d z) = fun z => (F.T 0).mass F.νc a 0 z + 8 := by
    funext z
    show F.νc - t * a ^ 2 * conf (bx_torY a z) ^ 2 * 1 + a ^ 2 * F.w a z + 8 + t * a ^ 2 * conf (bx_torY a z) ^ 2 = F.νc - 0 * a ^ 2 * conf (bx_torY a z) ^ 2 * 1 + a ^ 2 * F.w a z + 8
    ring
  have e1 : ∀ u v, sma_cg F a t u v = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => (F.T 0).mass F.νc a 0 z + 8) (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) u v := fun u v => by
    exact (sma_cg_S2 F a t d u v).trans (congrArg (fun e => S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) e (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) u v) em)
  have e2 : ∀ u v, sma_cg F a 0 u v = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => (F.T 0).mass F.νc a 0 z + 8) (bx_tK (F.L ^ F.N a)) u v := fun u v => by
    rw [sma_cg_S2 F a 0 0]
    congr 1
    · funext z; exact add_zero _
    · exact (congrArg _ Matrix.diagonal_zero).trans (add_zero _)
  have w := walk_SL (lam := fun _ : Tor (F.L ^ F.N a) => F.l) (fun _ => B.l0) bx_tK_nn bx_tK_symm D0 (Matrix.isSymm_diagonal d) (fun z => (F.T 0).mass F.νc a 0 z + 8) x y
  simp only [e1, e2]
  refine w.trans (add_le_add le_rfl (le_of_eq (sum_congr rfl fun z _ => ?_)))
  rw [sum_eq_single z (fun z' _ q => by rw [Matrix.diagonal_apply_ne _ q.symm, mul_zero, zero_mul]) (by simp), Matrix.diagonal_apply_eq]

/-- The potential of a weight. -/
noncomputable def sma_ch (F : sm_Fam) (a C : ℝ) (f : F.Site a → ℝ) (z : F.Site a) : ℝ := a ^ 2 * ∑ x, |f x| * (C / (mx (bxS_c (x - z)) : ℝ) ^ 2)

lemma sma_ch_nn {C : ℝ} (C0 : 0 ≤ C) (f : F.Site a → ℝ) (z : F.Site a) : 0 ≤ sma_ch F a C f z := by unfold sma_ch; positivity

lemma sma_cGG_nn (B : sm_Base F) (O : smb_Ok F a t) (f f' : F.Site a → ℝ) : 0 ≤ F.GG a t f f' := by
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  unfold sm_Fam.GG
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn B r0 x y)) (abs_nonneg _))

lemma sma_cGG_mono (B : sm_Base F) (O : smb_Ok F a t) {f f₁ f' f₁' : F.Site a → ℝ} (h : ∀ x, |f x| ≤ |f₁ x|) (h' : ∀ x, |f' x| ≤ |f₁' x|) : F.GG a t f f' ≤ F.GG a t f₁ f₁' := by
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  unfold sm_Fam.GG
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h x) (sm_G2_nn B r0 x y)) (h' y) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (sm_G2_nn B r0 x y))

/-- Cauchy and Schwarz. -/
lemma sma_cGG_cs (B : sm_Base F) (O : smb_Ok F a t) (f f' : F.Site a → ℝ) : F.GG a t f f' ≤ √(F.GG a t f f) * √(F.GG a t f' f') := by
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  have sG : ∀ x y, F.G2 a t x y = F.G2 a t y x := fun x y => by unfold sm_Fam.G2; simp only [mul_comm]
  have sy : F.GG a t f' f = F.GG a t f f' := by
    unfold sm_Fam.GG; congr 1; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sG]; ring
  have q : ∀ s : ℝ, 0 ≤ F.GG a t f f * (s * s) + (-2 * F.GG a t f f') * s + F.GG a t f' f' := fun s => by
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ a ^ 8) (smb_psd B (t := t) r0 fun x => s * |f x| - |f' x|)
    refine h.trans (le_of_eq ?_)
    have : a ^ 8 * ∑ x, ∑ y, (s * |f x| - |f' x|) * F.G2 a t x y * (s * |f y| - |f' y|) = s * s * F.GG a t f f - s * F.GG a t f f' - s * F.GG a t f' f + F.GG a t f' f' := by
      unfold sm_Fam.GG
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, sy]; ring
  have d := discrim_le_zero q
  unfold discrim at d
  rw [← Real.sqrt_mul (sma_cGG_nn B O f f)]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma sma_ctr {t z O S h : ℝ} (ht : t ≤ 12 * z) (z0 : 0 ≤ z) (S0 : 0 ≤ S) (h1 : S ≤ h) : t * O ^ 2 * S ≤ 12 * z * O ^ 2 * h :=
  mul_le_mul (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) h1 S0 (by positivity)

lemma sma_calg {V : Type*} [Fintype V] (f f' : V → ℝ) (G₀ G : V → V → ℝ) (O : V → ℝ) {a r : ℝ} (a0 : a ≠ 0) (r0 : r ≠ 0) (t : ℝ) :
    a ^ 8 * ∑ x, ∑ y, f x * ((G₀ x y + ∑ z, G₀ x z * (t * a ^ 2 * O z ^ 2) * G z y) / (r * a ^ 2)) * f' y
      = r⁻¹ * (a ^ 4 * ∑ y, (a ^ 2 * ∑ x, f x * G₀ x y) * f' y) + a ^ 8 * ∑ z, ∑ y, (t * O z ^ 2 * (a ^ 2 * ∑ x, f x * G₀ x z)) * (G z y / (r * a ^ 2)) * f' y := by
  have e : ∀ x y, f x * ((G₀ x y + ∑ z, G₀ x z * (t * a ^ 2 * O z ^ 2) * G z y) / (r * a ^ 2)) * f' y
      = f x * (G₀ x y / (r * a ^ 2)) * f' y + ∑ z, f x * (G₀ x z * (t * a ^ 2 * O z ^ 2) * (G z y / (r * a ^ 2))) * f' y := fun x y => by
    rw [add_div, mul_add, add_mul, sum_div, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun z _ => by ring
  have e1 : ∑ x, ∑ y, ∑ z, f x * (G₀ x z * (t * a ^ 2 * O z ^ 2) * (G z y / (r * a ^ 2))) * f' y = ∑ z, ∑ y, ∑ x, f x * (G₀ x z * (t * a ^ 2 * O z ^ 2) * (G z y / (r * a ^ 2))) * f' y := by
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_comm
  simp only [e, sum_add_distrib]
  rw [e1, sum_comm, mul_add]
  congr 1
  · simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by field_simp
  · congr 1
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => by ring

/-- **The first-step inequality for weights.** -/
theorem sma_cfs (B : sm_Base F) (O : smb_Ok F a t) (ht : t ≤ 12 * F.zs a) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ x z : F.Site a, 3 * nrm (bxS_c x) ≤ F.L ^ F.N a → sma_cg F a 0 x z ≤ C / (mx (bxS_c (x - z)) : ℝ) ^ 2)
    {f f' g : F.Site a → ℝ} (hf : ∀ x, f x ≠ 0 → 3 * nrm (bxS_c x) ≤ F.L ^ F.N a) (hg : ∀ z, 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z ≤ g z) :
    F.GG a t f f' ≤ 4 * (a ^ 4 * ∑ y, sma_ch F a C f y * |f' y|) + √(F.GG a t g g) * √(F.GG a t f' f') := by
  have a0 := O.a0
  have ra0 : 0 < F.ra a := by linarith [O.r1]
  have gn : ∀ t (x y : F.Site a), 0 ≤ sma_cg F a t x y := fun t x y => (sm_mu_new B a t).two x y
  have k0 : ∀ x z, |f x| * sma_cg F a 0 x z ≤ |f x| * (C / (mx (bxS_c (x - z)) : ℝ) ^ 2) := fun x z => by
    by_cases h : f x = 0
    · rw [h, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hC x z (hf x h)) (abs_nonneg _)
  have k1 : ∀ z, a ^ 2 * ∑ x, |f x| * sma_cg F a 0 x z ≤ sma_ch F a C f z := fun z => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => k0 x z) (sq_nonneg _)
  have g0 : ∀ z, 0 ≤ g z := fun z => le_trans (mul_nonneg (mul_nonneg (by have := O.z0; positivity) (sq_nonneg _)) (sma_ch_nn C0 f z)) (hg z)
  refine le_trans ?_ (add_le_add le_rfl (sma_cGG_cs B O g f'))
  have e1 : F.GG a t f f' ≤ (F.ra a)⁻¹ * (a ^ 4 * ∑ y, (a ^ 2 * ∑ x, |f x| * sma_cg F a 0 x y) * |f' y|) + a ^ 8 * ∑ z, ∑ y, (t * F.Om a z ^ 2 * (a ^ 2 * ∑ x, |f x| * sma_cg F a 0 x z)) * F.G2 a t z y * |f' y| := by
    unfold sm_Fam.GG
    calc _ ≤ a ^ 8 * ∑ x, ∑ y, |f x| * ((sma_cg F a 0 x y + ∑ z, sma_cg F a 0 x z * (t * a ^ 2 * F.Om a z ^ 2) * sma_cg F a t z y) / (F.ra a * a ^ 2)) * |f' y| := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
          rw [sma_cG2]
          exact div_le_div_of_nonneg_right (sma_cfirst B O.t0 x y) (by positivity)
      _ = _ := sma_calg (fun x => |f x|) (fun x => |f' x|) (sma_cg F a 0) (sma_cg F a t) (F.Om a) a0.ne' ra0.ne' t
  refine e1.trans (add_le_add ?_ ?_)
  · refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (k1 y) (abs_nonneg _)) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (gn 0 x y))) (abs_nonneg _))) (by norm_num)
    rw [inv_le_comm₀ ra0 (by norm_num)]; linarith [O.r1]
  · unfold sm_Fam.GG
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun y _ => ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sm_G2_nn B ra0.le z y)) (abs_nonneg _)
    rw [abs_of_nonneg (g0 z)]
    refine le_trans ?_ (hg z)
    have i0 : 0 ≤ a ^ 2 * ∑ x, |f x| * sma_cg F a 0 x z := mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (gn 0 x z))
    exact sma_ctr ht O.z0.le i0 (k1 z)

/-- With `f' = f`. -/
theorem sma_cfs2 (B : sm_Base F) (O : smb_Ok F a t) (ht : t ≤ 12 * F.zs a) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ x z : F.Site a, 3 * nrm (bxS_c x) ≤ F.L ^ F.N a → sma_cg F a 0 x z ≤ C / (mx (bxS_c (x - z)) : ℝ) ^ 2)
    {f g : F.Site a → ℝ} (hf : ∀ x, f x ≠ 0 → 3 * nrm (bxS_c x) ≤ F.L ^ F.N a) (hg : ∀ z, 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z ≤ g z) :
    F.GG a t f f ≤ 8 * (a ^ 4 * ∑ y, sma_ch F a C f y * |f y|) + F.GG a t g g := by
  have h := sma_cfs B O ht C0 hC (f' := f) hf hg
  have h1 := Real.sq_sqrt (sma_cGG_nn B O g g)
  have h2 := Real.sq_sqrt (sma_cGG_nn B O f f)
  nlinarith [sq_nonneg (√(F.GG a t g g) - √(F.GG a t f f))]
end Rg
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
/-- The infrared bound with the distance of the torus. -/
theorem sma_cir' {F : sm_Fam} (B : sm_Base F) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x z : F.Site a, 3 * nrm (bxS_c x) ≤ F.L ^ F.N a →
    sma_cg F a 0 x z ≤ C / (mx (bxS_c (x - z)) : ℝ) ^ 2 := by
  obtain ⟨C, C0, h⟩ := sma_cir B
  refine ⟨C, C0, h.mono fun a h x z hx => (h x z hx).trans ?_⟩
  have e : bxS_c (x - z) = bxS_c (Flat.pr (F.L ^ F.N a) (bxS_c x - bxS_c z)) := by
    congr 1
    funext i
    show x i - z i = (((x i).valMinAbs - (z i).valMinAbs : ℤ) : ZMod _)
    push_cast
    rfl
  have k : nrm (bxS_c (x - z)) ≤ nrm (bxS_c x - bxS_c z) := by rw [e]; exact bxS_c_pr_le _
  have k2 : (mx (bxS_c (x - z)) : ℝ) ≤ mx (bxS_c x - bxS_c z) := by exact_mod_cast max_le_max le_rfl k
  have m1 : (1 : ℝ) ≤ mx (bxS_c (x - z)) := mx1 _
  exact div_le_div_of_nonneg_left C0.le (by positivity) (pow_le_pow_left₀ (by positivity) k2 2)
end Rg
