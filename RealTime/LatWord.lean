import RealTime.LatLim
import RealTime.LatScale

/-!
# Words of fields and evolutions

`created_word`: a word of Weyl operators and real-time evolutions acts on the vacuum of the free field by Wick's theorem.  `lattice_limit`: the statement `LatticeLimit` for critical models under the two conditions on the scales.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat DSTriviality.OS

/-- The data of the statements give those used in the proofs. -/
lemma flim {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart} (O : OneParticle k w U E₁)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {e : OnePart → G} {EE : ℂ → G →L[ℂ] G} {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → G →L[ℂ] G} {Φ : Schw → G →L[ℂ] G}
    (F : FreeField k w U e EE Γ Φ) : (∀ f, PosTime f → k f = kn f) ∧ FLim e EE := by
  have h : ∀ f, PosTime f → k f = kn f := fun f hf => by
    refine Lp.ext ?_
    filter_upwards [O.k_eq f hf, kn_ae hf] with p h1 h2
    rw [h1, h2]
  refine ⟨h, ⟨F.e_inner, F.e_dense, fun f g hf hg => ?_, ⟨?_, fun t t0 f hf => ?_, F.rec_evol.zero, F.rec_evol.add, F.rec_evol.contr, F.rec_evol.adj, F.rec_evol.holo, F.rec_evol.cont, F.rec_evol.unitary⟩⟩⟩
  · rw [← h f hf, ← h g hg]; exact F.rec_inner f g hf hg
  · refine F.rec_evol.dense.mono (Submodule.span_mono ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf, congrArg (fun u => (Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • u)) (h f hf).symm⟩
  · have hs : PosTime (shift (timeVec t) f) := (shT t t0 ⟨f, hf⟩).2
    have := F.rec_evol.euclid t t0 f hf
    rwa [h f hf, h _ hs] at this

/-- The evolution in real time on coherent vectors. -/
lemma evo_e {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart} (O : OneParticle k w U E₁)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {e : OnePart → G} {EE : ℂ → G →L[ℂ] G} {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → G →L[ℂ] G} {Φ : Schw → G →L[ℂ] G}
    (F : FreeField k w U e EE Γ Φ) (s : ℝ) (φ : OnePart) : EE (Complex.I * s) (e φ) = e (E₁ (Complex.I * s) φ) := by
  have l : Lorentz 1 := ⟨by simp, by simp⟩
  rw [← F.Γ_time, F.Γ_e _ _ l, O.U_time]

/-- **Wick's theorem.** -/
theorem created_word {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart} (O : OneParticle k w U E₁)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {e : OnePart → G} {EE : ℂ → G →L[ℂ] G} {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → G →L[ℂ] G} {Φ : Schw → G →L[ℂ] G}
    (F : FreeField k w U e EE Γ Φ) {ψ : Test3 → OnePart} {A : Test3 → G →L[ℂ] G} (hA : ∀ h, IsWeyl e (ψ h) (A h)) (l : List (ℝ × Test3)) :
    word A EE (l.map fun p => (Complex.I * p.1, p.2)) (e 0) = Complex.exp (-wick E₁ ψ l) • e (Complex.I • created E₁ ψ l) := by
  induction l with
  | nil => simp [word, wick, created]
  | cons p l ih =>
    have h : word A EE ((p :: l).map fun p => (Complex.I * p.1, p.2)) (e 0) = A p.2 (EE (Complex.I * p.1) (word A EE (l.map fun p => (Complex.I * p.1, p.2)) (e 0))) := rfl
    rw [h, ih, map_smul, evo_e O F, map_smul, hA, smul_smul, ← Complex.exp_add, map_smul]
    have i : inner ℂ (Complex.I • ψ p.2) (Complex.I • E₁ (Complex.I * p.1) (created E₁ ψ l)) = inner ℂ (ψ p.2) (E₁ (Complex.I * p.1) (created E₁ ψ l)) := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [i, ← smul_add, add_comm (E₁ _ _)]
    congr 2
    have w : wick E₁ ψ (p :: l) = (‖ψ p.2‖ : ℂ) ^ 2 / 2 + inner ℂ (ψ p.2) (E₁ (Complex.I * p.1) (created E₁ ψ l)) + wick E₁ ψ l := rfl
    rw [w]; ring

/-- **Convergence of the real-time correlation functions.** -/
theorem lattice_limit {ρ ρ' : Measure ℝ} (Gd : Good ρ ρ') (M : Gap.Mod ρ ρ') {J : ℝ} (hJ : Critical ρ J) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Gap.Slow ρ J a) (tm : Tame ρ J a) :
    LatticeLimit ρ J a := by
  obtain rfl := (M.crit J).1 hJ
  intro μ hμ H _ _ _ v T W E Q k w U E₁ O G _ _ _ e EE Γ Φ F ψ A hψ hA
  have L := lseq Gd M ap a0 cr tm hμ
  obtain ⟨kk, Fl⟩ := flim O F
  have Fr := frame L Q Fl
  have main : ∀ (f g : PT) (F F' : ℕ → Fut), (∀ n, (F n).1 = smear (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) f.1) → (∀ n, (F' n).1 = smear (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) g.1) →
      ∀ l : List (ℂ × Test3), (∀ p ∈ l, 0 ≤ p.1.re) →
      Tendsto (fun n => inner ℂ (v n (F n)) (word (fun h => W n (sharp (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) h)) (fun z => E n (z / a n)) l (v n (F' n)))) atTop (𝓝 (inner ℂ (RR e f) (word A EE l (RR e g)))) := by
    intro f g F F' hF hF' l hl
    have e1 : ∀ n, v n (F n) = VV L.c.ap (Jc ρ') (Gap.zeta ρ (Jc ρ')) v n f := fun n => congrArg (v n) (Subtype.ext (hF n))
    have e2 : ∀ n, v n (F' n) = VV L.c.ap (Jc ρ') (Gap.zeta ρ (Jc ρ')) v n g := fun n => congrArg (v n) (Subtype.ext (hF' n))
    simp only [e1, e2]
    have c := OConv.prod (V := VV L.c.ap (Jc ρ') (Gap.zeta ρ (Jc ρ')) v) (W := RR e) l (A := fun p n => W n (sharp (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) p.2) * E n (p.1 / a n)) (B := fun p => A p.2 * EE p.1)
      fun p hp => (weyl_lim L Q Fl (hψ p.2) (hA p.2)).mul (evo_lim L Q Fl (hl p hp))
    exact (conv_v f).ip Fr (c _ _ (conv_v g))
  have lv : ∀ f : PT, limVec k e f.1 = RR e f := fun f => by
    unfold limVec RR kp; rw [kk _ (kp_ps _ f.2)]
  refine ⟨fun f g hf hg F F' hF hF' l hl => ?_, fun l => ?_⟩
  · have := main ⟨f, hf⟩ ⟨g, hg⟩ F F' hF hF' l hl
    rwa [← lv, ← lv] at this
  · have z : ∀ n, nul.1 = smear (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) 0 := fun n => by
      have := sm_sub (q := √(Jc ρ' / Gap.zeta ρ (Jc ρ') (a n))) (ap n) 0 0
      rw [sub_self, sub_self] at this; exact this.symm
    have t := main ⟨0, fun _ h => (h rfl).elim⟩ ⟨0, fun _ h => (h rfl).elim⟩ (fun _ => nul) (fun _ => nul) z z (l.map fun p => (Complex.I * p.1, p.2)) fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; simp
    rw [RR_zero, created_word O F hA, inner_smul_right, F.e_inner, inner_zero_left, Complex.exp_zero, mul_one] at t
    exact t

end RealTime.Lat
