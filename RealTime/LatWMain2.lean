import RealTime.LatWMain
import RealTime.LatWStatement2

/-!
# The limits in the free theory on anti-de Sitter space: theorems

`poincare_all : PoincareAll`, `words_free : WordsFree`.
-/

open Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open RealTime.AdsT (HTest PosT HalfCov tvec)

theorem poincare_time {W : ℂ → ℂ} {Δ : ℤ} {g : ℝ → ℝ} (hc : Continues .adS W Δ (halfE g)) (hC : HalfCov fun f h => covH g f.1 h.1) : PoincareTime W Δ g := by
  refine ⟨hc, fun K _ _ _ k w U q P H _ _ _ e Γ Φ F => ?_⟩
  obtain ⟨kk, E₁, v, E, X, Co, hk, ev, is⟩ := conc_time P hC hc.1 F
  exact ⟨kk, E₁, v, E, X, Co, hk, ev, is, fun h ψ hψ V hV => sharp_ip hc.1 P X.dyn_one hk hψ hV⟩

theorem poincare_all : PoincareAll :=
  ⟨para_isom, para_add, poincare_time anti_de_sitter_free.1 AdsT.field_half.h, poincare_time anti_de_sitter_free.2.1 AdsT.field_one.h, poincare_time anti_de_sitter_free.2.2 AdsT.field_two.h⟩

lemma word_real {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : X → H →L[ℂ] H) {E E' : ℂ → H →L[ℂ] H} {l : List (ℂ × X)} (h : ∀ p ∈ l, E p.1 = E' p.1) : word A E l = word A E' l := by
  unfold word
  rw [List.map_congr_left fun p hp => by rw [h p hp]]

lemma smearA_zero (q a : ℝ) : smearA q a 0 = 0 := by
  have e : ∀ a : ℝ, (fun x : Site => q * a ^ 3 * (((a * x 3) ^ 3)⁻¹ * (0 : HTest).1 fun i => a * x i)) = fun _ => 0 := fun a => funext fun x => by
    change q * a ^ 3 * (((a * x 3) ^ 3)⁻¹ * 0) = 0; rw [mul_zero, mul_zero]
  have h : smearA q a 0 = smearA q 1 0 := by unfold smearA; rw [e, e]
  have := smearA_sub (q := q) one_pos 0 0
  rw [sub_self] at this
  rw [h, ← sub_self (0 : HTest), this]

theorem free_of_words {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (h : AdsWords a q σ Wall.two) (o : AdsObjects a q σ Wall.two) : AdsFree a q σ := by
  intro Hn _ _ _ v T Wn E Q K _ _ _ k w U qq P H _ _ _ e Γ Φ F
  have hC : HalfCov Wall.two := AdsT.field_two.h
  obtain ⟨kk, E₁, v', E', X, Co, hk, ev, is, sh⟩ := poincare_all.2.2.2.2.2 K k w U qq P H e Γ Φ F
  obtain ⟨-, -, ψ, -, hψ, -⟩ := o.2.2.2 H K v' E' _ kk E₁ _ X
  choose A hA using fun h => weylOp_exists Co (ψ h)
  obtain ⟨t1, t2⟩ := (h Hn v T Wn E Q H K v' E' _ kk E₁ _ X).2 e Co ψ A hψ hA
  have im : ∀ l : List (ℝ × SpaceTest), ∀ p ∈ realWord l, 0 ≤ p.1.re ∧ E' p.1 = Γ (para (tvec (-p.1.im))) := fun l p hp => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨by simp, by rw [(is p.1).2]; simp⟩
  refine ⟨ψ, A, fun h V hV => sh h (ψ h) (hψ h) V hV, hA, fun l => ?_, fun f g hf hg F F' hF hF' l => ?_⟩
  · have n0 : ∀ n, nul.1 = smearA (q n) (a n) 0 := fun n => (smearA_zero _ _).symm
    have v0 : v' 0 = e 0 := by
      have k0 : kk 0 = 0 := by
        have := k_smul X hC 0 AdsT.posT_zero; rwa [zero_smul, Complex.ofReal_zero, zero_smul] at this
      have c0 : Wall.two 0 0 = 0 := by have := hC.smul 0 0 0; rwa [zero_smul, zero_mul] at this
      have := Co.vec 0 AdsT.posT_zero
      rw [this, k0]; change (Real.exp (-(Wall.two 0 0) / 2) : ℂ) • _ = _; rw [c0]; simp
    have := t1 0 0 AdsT.posT_zero AdsT.posT_zero (fun _ => nul) (fun _ => nul) n0 n0 _ fun p hp => (im l p hp).1
    rw [word_real (E' := fun z => Γ (para (tvec (-z.im)))) A fun p hp => (im l p hp).2, v0] at this
    exact this
  · have := t1 f g hf.posT hg.posT F F' hF hF' _ fun p hp => (im l p hp).1
    rw [word_real (E' := fun z => Γ (para (tvec (-z.im)))) A fun p hp => (im l p hp).2, Co.vec f hf.posT, Co.vec g hg.posT, hk f hf, hk g hg] at this
    exact this

theorem words_free : WordsFree := by
  obtain ⟨l₀, l0, h⟩ := words_small
  refine ⟨l₀, l0, fun l lp ll => ⟨(h l lp ll).1, fun b hb => ?_⟩⟩
  obtain ⟨-, ⟨r, r0, r1, z, H⟩, H2⟩ := (h l lp ll).2 b hb
  exact ⟨⟨r, r0, r1, z, fun a ap a0 σ hσ => free_of_words (H a ap a0 σ hσ).1 (H a ap a0 σ hσ).2⟩, fun L μ σ s => free_of_words (H2 L μ σ s).1 (H2 L μ σ s).2⟩

end RealTime.Lat
