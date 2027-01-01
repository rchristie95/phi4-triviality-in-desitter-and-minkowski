import RealTime.GapStatement
import RealTime.GapPF
import FixedCoupling.BridgeSphereLaw

/-!
# Theorem `thm:light` with the lowest mode
-/

open MeasureTheory Filter Topology

namespace RealTime.Gap

open FlatTriviality

theorem low_unique : LowUnique := fun _ _ _ _ hl J0 a0 _ _ _ _ hu hw => lowInf_unique hl J0 a0 hu hw

lemma lawAll_congr {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {u w : ℕ → Site → ℝ} (e : ∀ᶠ n in atTop, u n = w n) {m : ℕ → ℝ} {κ : ℝ} (h : LawAll l b J a N u m κ) : LawAll l b J a N w m κ := fun f hf s => by
  obtain ⟨h1, L, h2, h3⟩ := h f hf s
  refine ⟨fun ε ε0 => ?_, L, ?_, h3⟩
  · filter_upwards [e, h1 ε ε0] with n hn h
    rw [← hn]; exact h
  · filter_upwards [e, h2] with n hn h
    rw [← hn]; exact h

lemma lawVec_congr {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {u w : ℕ → Site → ℝ} (e : ∀ᶠ n in atTop, u n = w n) {m : ℕ → ℝ} {κ : ℝ} (h : LawVec l b J a N u m κ) : LawVec l b J a N w m κ := fun k f hf => by
  obtain ⟨h0, h1, ν, h2, h3⟩ := h k f hf
  refine ⟨h0, fun G ε ε0 => ?_, ν, ?_, h3⟩
  · filter_upwards [e, h1 G ε ε0] with n hn h
    rw [← hn]; exact h
  · filter_upwards [e, h2] with n hn h
    rw [← hn]; exact h

theorem light_one : LightOne := fun l b J a s => by
  obtain ⟨N, u, τ, h1, h2, h3, h4, h5, h6, h7, c, h8, h9⟩ := light_all l b J a s
  choose M2 m1 m2 m3 m4 using h7
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have uni : ∀ (w : ℕ → Site → ℝ) (σ : ℕ → ℝ), (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (w n) (σ n)) → ∀ᶠ n in atTop, u n = w n ∧ τ n = σ n := fun w σ hw => by
    filter_upwards [h2, hw] with n a1 a2 using low_unique _ _ _ _ (s.quartic n) (J0 n) (s.pos n) _ _ _ _ a1 a2
  refine ⟨N, M2, c, h1, m1, h8, ?_, fun w σ hw => ?_⟩
  · filter_upwards [h2] with n a1
    refine ⟨(u n, τ n), a1, fun p hp => ?_⟩
    obtain ⟨e1, e2⟩ := low_unique _ _ _ _ (s.quartic n) (J0 n) (s.pos n) _ _ _ _ hp a1
    exact Prod.ext e1 e2
  · have e := uni w σ hw
    have e1 := e.mono fun n h => h.1
    refine ⟨h3.congr' (e.mono fun n h => h.2), h5.congr' (e1.mono fun n h => by rw [h]), fun r ε ε0 => ?_, fun κ => ⟨?_, lawAll_congr e1 (m3 κ), lawVec_congr e1 (m4 κ), lawAll_congr e1 (h9 κ).1, lawVec_congr e1 (h9 κ).2⟩⟩
    · filter_upwards [e1, h6 r ε ε0] with n hn h
      rw [← hn]; exact h
    · filter_upwards [e1, m2 κ] with n hn h
      rw [← hn]; exact h

end RealTime.Gap
