import RealTime.MassNLump
import FixedCoupling.RgSmaC3
import FixedCoupling.RgSmbA9
/-!
# Negative `t`, part 2: everything about second moments of the spins for `t ≤ 0` is at most its value at `t = 0`

`G2_le`, `GG_le`, `S_le`, `GGk_le` (Griffiths). `sm_DN`, `sm_decN`: Prop. D and the decay for `t ≤ 0`, in terms of `S` at `t = 0`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false

/-- **The path for negative `t`**: `-3/2 ≤ τ ≤ 0`, and `S ≤ K 𝖫^{1/2}` at `t = 0`. -/
def Rg.sm_Fam.PathN (F : Rg.sm_Fam) (K a t : ℝ) : Prop := F.RngN a t ∧ F.S a 0 ≤ K * √(Rg.bx_LL a)

namespace RealTime.Mass.N
open Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

lemma cg_le (B : sm_Base F) (t0 : t ≤ 0) (x y : F.Site a) : sma_cg F a t x y ≤ sma_cg F a 0 x y := by
  set d : F.Site a → ℝ := fun z => -t * a ^ 2 * F.Om a z ^ 2 with hd
  have d0 : ∀ z, 0 ≤ d z := fun z => by rw [hd]; have : 0 ≤ -t := by linarith
                                        positivity
  have em : (fun z : Tor (F.L ^ F.N a) => (F.T 0).mass F.νc a 0 z + 8 + d z) = fun z => (F.T 0).mass F.νc a t z + 8 := by
    funext z
    show F.νc - 0 * a ^ 2 * conf (bx_torY a z) ^ 2 * 1 + a ^ 2 * F.w a z + 8 + -t * a ^ 2 * conf (bx_torY a z) ^ 2 = F.νc - t * a ^ 2 * conf (bx_torY a z) ^ 2 * 1 + a ^ 2 * F.w a z + 8
    ring
  have e1 : sma_cg F a 0 x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => (F.T 0).mass F.νc a t z + 8) (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y :=
    (sma_cg_S2 F a 0 d x y).trans (congrArg (fun e => S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) e (bx_tK (F.L ^ F.N a) + Matrix.diagonal d) x y) em)
  have e2 : sma_cg F a t x y = S2 (ι := Tor (F.L ^ F.N a)) (fun _ => F.l) (fun z => (F.T 0).mass F.νc a t z + 8) (bx_tK (F.L ^ F.N a)) x y := by
    rw [sma_cg_S2 F a t 0]
    congr 1
    · funext z; exact add_zero _
    · exact (congrArg _ Matrix.diagonal_zero).trans (add_zero _)
  rw [e1, e2]
  refine S2_mono (fun _ => B.l0) bx_tK_nn (fun u v => ?_) x y
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  exact le_add_of_nonneg_right (by split_ifs; exacts [d0 _, le_rfl])

lemma G2_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (x y : F.Site a) : F.G2 a t x y ≤ F.G2 a 0 x y := by
  rw [sma_cG2, sma_cG2]; exact div_le_div_of_nonneg_right (cg_le B t0 x y) (by positivity)

/-- Bilinear forms with nonnegative weights. -/
lemma form_le {V : Type*} [Fintype V] {G G' : V → V → ℝ} (h : ∀ x y, G x y ≤ G' x y) {f g : V → ℝ} (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) : ∑ x, ∑ y, f x * G x y * g y ≤ ∑ x, ∑ y, f x * G' x y * g y :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x y) (f0 x)) (g0 y)

lemma GG_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (f g : F.Site a → ℝ) : F.GG a t f g ≤ F.GG a 0 f g := by
  unfold sm_Fam.GG
  exact mul_le_mul_of_nonneg_left (form_le (G2_le B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)

lemma GGk_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (f g : F.Site a → ℝ) : F.GGk a t f g ≤ F.GGk a 0 f g := by
  unfold sm_Fam.GGk
  exact add_le_add (mul_le_mul_of_nonneg_left (form_le (G2_le B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)) le_rfl

lemma S_le (B : sm_Base F) (t0 : t ≤ 0) : F.S a t ≤ F.S a 0 := sm_S_mono B a t0

lemma Q_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (r : ℕ) : smb_Q F a t r ≤ smb_Q F a 0 r :=
  sum_le_sum fun u _ => sum_le_sum fun v _ => G2_le B r0 t0 u v

lemma path0 {K : ℝ} (r0 : 0 ≤ F.zs a) (h : F.PathN K a t) : F.Path K a 0 := ⟨⟨le_rfl, by rw [mul_zero]; positivity⟩, h.2⟩

/-- Prop. D for `t ≤ 0`. -/
def sm_D (F : sm_Fam) (K : ℝ) : Prop := ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.PathN K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ),
  (∀ y, |f y| ≤ F.Lam a ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ F.Li a)) → F.GG a t f f ≤ C * F.Lam a ^ 2
/-- The decay for `t ≤ 0`. -/
def sm_dec (F : sm_Fam) (K : ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.PathN K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 →
  (∀ y, |f y| ≤ 1 ∧ (f y ≠ 0 → F.dst a x y ≤ 1)) → F.GG a t f (F.O3 a) ≤ C * sm_pl a k * min (1 + F.S a 0) ((1 + F.zs a * F.S a 0) / (1 + F.nr a x ^ 2))

lemma sm_DN {K : ℝ} (B : sm_Base F) (H : Rg.sm_D F K) : sm_D F K := by
  obtain ⟨C, h⟩ := H
  refine ⟨C, ?_⟩
  filter_upwards [h, sm_ev B] with a h e t ht x f hf
  exact (GG_le B (by linarith [e.2.2.1]) ht.1.1 f f).trans (h 0 (path0 e.2.2.2.2.1.le ht) x f hf)

lemma sm_decN {K : ℝ} (B : sm_Base F) (H : Rg.sm_dec F K) : sm_dec F K := by
  obtain ⟨C, k, h⟩ := H
  refine ⟨C, k, ?_⟩
  filter_upwards [h, sm_ev B] with a h e t ht x f hx hf
  exact (GG_le B (by linarith [e.2.2.1]) ht.1.1 f _).trans (h 0 (path0 e.2.2.2.2.1.le ht) x f hx hf)
end RealTime.Mass.N
