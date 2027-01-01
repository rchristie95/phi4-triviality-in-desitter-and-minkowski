import RealTime.ScaleDecay
import DSTriviality.SmallCov
import DSTriviality.BridgeSmallCoupling

/-!
# The constant in the decay, from the average over the sphere

`id_Z`: if the variance of the average of the critical `φ⁴` field over the sphere converges to `s > 0` as `a → 0`, then the constant `Z` of `profile` is positive and `Z ∬ green = s`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat DSTriviality.S4
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.GS (nphi nphi_law lieb_phi)
open FlatTriviality (sq2 greenCov masslessCov Test)

/-- What is used of a critical two-point function with the constant `Z > 0`. -/
structure Prof (G : Z4 → ℝ) (Z : ℝ) : Prop where
  pos : 0 < Z
  two : Two G
  mono : DSTriviality.Current.Mono4 G
  dec : Tendsto (fun x => G x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 Z)
  blk : ∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB G (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))

/-- `∬ green` over the sphere is half of its area. -/
lemma green_area : greenCov 1 1 = (_root_.FlatTriviality.area.real Set.univ) / 2 := by
  have e : greenCov 1 1 = ∫ z : _root_.FlatTriviality.S4 × _root_.FlatTriviality.S4, _root_.FlatTriviality.green z.1 z.2 ∂_root_.FlatTriviality.area.prod _root_.FlatTriviality.area := by
    unfold greenCov; simp
  rw [e, integral_prod _ green_int]
  have : ∀ p, ∫ q, _root_.FlatTriviality.green p q ∂_root_.FlatTriviality.area = 1 / 2 := fun p => by simp only [green_symm p]; exact (green_one p).2
  simp only [this]
  rw [integral_const, smul_eq_mul]; ring

section phi
variable {l : ℝ} (hl : 0 < l) (mu : ℝ)
include hl

/-- **The constant.** -/
theorem id_Z {s : ℝ} (s0 : 0 < s) (h : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => a n ^ 6 * qa (GJ (nphi l mu) (Jc (nphi l mu))) (a n) 1) atTop (𝓝 s)) :
    ∃ Z, Prof (GJ (nphi l mu) (Jc (nphi l mu))) Z ∧ Jc (nphi l mu) * Z ≤ 1 ∧ Z * greenCov 1 1 = s := by
  have hρ := nphi_law (mu := mu) hl
  have hL : DSTriviality.GS.LiebLaw (nphi l mu) := lieb_phi hl mu
  have fin := fin_phi hl mu
  have bd := bdd_phi hl mu
  have hD := dcp_phi hl mu
  have J0 := Jc_pos hρ hL fin bd
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l) (mu := mu) (J := Jc (nphi l mu)) (t := 0) (a := 1) hl le_rfl
  have Tw := phi_two hl J0 le_rfl hμ
  have C3 := mono_crit hρ hL fin bd
  obtain ⟨Z, Z0, JZ, dec, blk, nul⟩ := profile hρ hL fin bd hD
  have Zp : 0 < Z := by
    rcases Z0.eq_or_lt with z | z
    · exfalso
      obtain ⟨E, thin, H⟩ := crit_free hρ hL fin bd hD
      choose i hi hE using fun N => thin_out thin (N + 1)
      set a : ℕ → ℝ := fun n => ((2 ^ i n : ℕ) : ℝ)⁻¹ with ha
      have fl : ∀ n, ⌊1 / a n⌋₊ = 2 ^ i n := fun n => by rw [ha, one_div, inv_inv, Nat.floor_natCast]
      have Lt : Tendsto (fun n => 2 ^ i n) atTop atTop := tendsto_atTop_mono (fun n => (by have := hi n; omega : n ≤ i n).trans Nat.lt_two_pow_self.le) tendsto_id
      have at0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Lt)
      have a0 : ∀ n, 0 < a n := fun n => by positivity
      have HH : ∀ f g : Test, Tendsto (fun n => cov (GJ (nphi l mu) (Jc (nphi l mu))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g)) := fun f g => by
        simp only [fl]
        exact H _ Lt (fun n => by rw [Nat.log_pow one_lt_two]; exact hE n) f g
      have q := qa_limS (G := fun _ => GJ (nphi l mu) (Jc (nphi l mu))) (fun _ => Tw) (fun _ => C3) (fun _ => mono_top C3) at0 a0 HH (h := 1) continuous_const (M := 1) fun y => by simp
      have k := q.mul ((nul z.symm).comp Lt)
      rw [mul_zero] at k
      have k2 := tendsto_nhds_unique (h a a0 at0) (k.congr fun n => ?_)
      · exact s0.ne' k2
      · dsimp only [Function.comp]
        rw [fl]
        have p := (sg_pos Tw (L := 2 ^ i n)).ne'
        have e : a n ^ 6 = (((2 ^ i n : ℕ) : ℝ) ^ 6)⁻¹ := by rw [ha]; exact inv_pow _ _
        have p2 : ((2 ^ i n : ℕ) : ℝ) ≠ 0 := by positivity
        rw [e]
        have e1 : (fun x : Z4 => (1 : (Fin 4 → ℝ) → ℝ) (pa (a n) x)) = 1 := rfl
        rw [e1]
        field_simp
    · exact z
  refine ⟨Z, ⟨Zp, Tw, C3, dec, blk Zp⟩, JZ, ?_⟩
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ha
  have a0 : ∀ n, 0 < a n := fun n => by positivity
  have at0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have q := qa_Z (S := fun _ => GJ (nphi l mu) (Jc (nphi l mu))) (fun _ => Tw) (fun _ => C3) Zp at0 a0 (fun m hm k => blk Zp _ (fl_top at0 a0) m hm k) 1
  exact tendsto_nhds_unique q (h a a0 at0)

end phi

end RealTime.Scale
