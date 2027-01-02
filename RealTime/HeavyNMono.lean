import RealTime.MassNMono
import RealTime.HeavyNLaw
/-!
# Negative `t`, part 2: everything about second moments of the spins for `t ≤ 0` is at most its value at `t = 0`

`G2_le`, `GG_le`, `S_le`, `GGk_le` (Griffiths). `sm_DN`, `sm_decN`: Prop. D and the decay for `t ≤ 0`, in terms of `S` at `t = 0`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false

/-- **The path for negative `t`**: `-C_t/4 ≤ τ ≤ 0`, and `S ≤ K 𝖫^{1/2}` at `t = 0`. -/
def RealTime.Heavy.N.PathH (F : Rg.sm_Fam) (K a t : ℝ) : Prop := RngH F a t ∧ F.S a 0 ≤ K * √(Rg.bx_LL a)

namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

lemma path0 {K : ℝ} (r0 : 0 ≤ F.zs a) (h : PathH F K a t) : F.Path K a 0 := ⟨⟨le_rfl, by rw [mul_zero]; positivity⟩, h.2⟩

/-- Prop. D for `t ≤ 0`. -/
def sm_D (F : sm_Fam) (K : ℝ) : Prop := ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, PathH F K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ),
  (∀ y, |f y| ≤ F.Lam a ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ F.Li a)) → F.GG a t f f ≤ C * F.Lam a ^ 2
/-- The decay for `t ≤ 0`. -/
def sm_dec (F : sm_Fam) (K : ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, PathH F K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 →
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
end RealTime.Heavy.N
