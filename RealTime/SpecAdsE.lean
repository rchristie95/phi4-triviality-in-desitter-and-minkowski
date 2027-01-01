import RealTime.SpecClock
import DSTriviality.AdSGreen

/-! # The energy on the Fock space in anti-de Sitter space: proof of `AdSEnergy` -/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

lemma unit_pos : 0 < FlatTriviality.unit := greens.2.2.1

/-- The spectral decomposition of a representation of the circle, and of its second quantisation. -/
theorem has_energy {W : ℂ → ℂ} {Δ : ℕ} {E : Euclid} (hΔ : 0 < Δ) {α β : ℝ} (hW : ∀ b, W b = α * w1 b + β * w2 b) (ha : ∀ n, Δ ≤ n → acof α β n ≠ 0) : HasEnergy W Δ E := by
  intro K _ _ _ k w U q P H _ _ _ e Γ Φ T
  have F : Fock e := ⟨T.e_inner, T.e_dense⟩
  have C := part_circ P
  have g := part_ge P
  have eq : (fun t => Γ (clock t)) = fun t => Gam e (U (clock t)) := funext fun t => F.ext fun φ => by rw [T.Γ_e _ (part_isom P t), Gam_e F (C.iso t)]
  have G : Circ fun t => Γ (clock t) := by rw [eq]; exact fock_circ F C
  have ga : ∀ n : ℤ, n ≠ 0 → n < Δ → Pr (fun t => Γ (clock t)) n = 0 := fun n n0 hn => by
    ext x; rw [eq]; exact fock_gap F C g n0 hn x
  have va : ∀ x, Pr (fun t => Γ (clock t)) 0 x = inner ℂ (e 0) x • e 0 := fun x => by rw [eq]; exact fock_vac F C g hΔ x
  have cont : ∀ x y (n : ℤ), ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-(Complex.I * n * t)) * inner ℂ x (Γ (clock t) y) = 2 * Real.pi * inner ℂ x (Pr (fun t => Γ (clock t)) n y) := fun x y n => by
    have e : ∀ t : ℝ, ex (-n) t = Complex.exp (-(Complex.I * n * t)) := fun t => by unfold ex; congr 1; push_cast; ring
    have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [G.inner_Pr]; simp only [e]; push_cast; field_simp
  refine ⟨Pr fun t => Γ (clock t), En fun t => Γ (clock t), ⟨fun n x => ⟨fun h t => ?_, fun h => ?_⟩, G.Pr_symm, G.Pr_Pr, G.hasSum, G.V_hs, cont, va, ga, fun n hn => ?_, G.En_sa, G.En_deriv, fun x d h => G.En_dom h, fun n x h => ?_, fun x h => ?_⟩⟩
  · have := G.V_Pr n t x; rw [h] at this; exact this
  · rw [G.Pr_eig (n := n) h, ite_eq_left rfl]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg Δ).trans hn)
    have hm : Δ ≤ m := by exact_mod_cast hn
    have h := hit P unit_pos hW (ha m hm)
    have := fock_hit F C (n := m) (hΔ.trans_le hm) (fun t => C.V_Pr m t (k z0)) h
    rw [eq]; intro z; apply this; rw [z]; rfl
  · refine ⟨h ▸ G.Pr_mem n x, ?_⟩
    have := G.En_eig n x
    simp only [h] at this; exact this
  · refine G.En_ge (Δ := Δ) x fun n hn => ?_
    by_cases n0 : n = 0
    · rw [n0, va, h, zero_smul]
    · rw [ga n n0 (by exact_mod_cast hn)]; rfl

/-- **The energy in anti-de Sitter space.** -/
theorem ads_energy : AdSEnergy := by
  refine ⟨has_energy one_pos (α := 1 / 2) (β := 1 / 2) (fun b => by unfold wHalf; push_cast; ring) ?_, has_energy one_pos (α := 1) (β := 0) (fun b => by push_cast; ring) ?_,
    has_energy two_pos (α := 0) (β := 1) (fun b => by push_cast; ring) ?_⟩
  · rintro (_ | _ | n) h
    · omega
    · norm_num [acof]
    · simp only [acof]; positivity
  · rintro (_ | _ | n) h
    · omega
    · norm_num [acof]
    · simp only [acof]; positivity
  · rintro (_ | _ | n) h
    · omega
    · omega
    · simp only [acof]; positivity

end RealTime.Spec
