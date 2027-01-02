import RealTime.SoftVj
import RealTime.SoftBd
/-!
# States on `ℤ⁴` with a potential against the torus; the limit for continuous test functions

`lat_near_pot`: the smeared two-point function of a state with the kernel `potK` and the one of the torus agree up to `o(1)`.  `tor_cont`: the limit on the torus for continuous functions on the sphere, in terms of a continuous solution of
`G = (−Δ+2)⁻¹(J − v G)`.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Soft.V
open Rg RealTime.Mass DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma pot_kV (Pv : Prof) {a t m : ℝ} {V : (Fin 4 → ℝ) → ℝ} (hv : ∀ y, m * V y = -t * (conf y ^ 2 * Pv.f (stereo y))) (x y : Z4) : potK a m V x y = kV Pv a t x y := by
  have e : γV Pv a t x = a ^ 2 * (m * V fun i => a * x i) := by rw [hv]; unfold γV; show -(t * a ^ 2 * (cf a x ^ 2 * _)) = a ^ 2 * (-t * (cf a x ^ 2 * _)); ring
  have f0 : ∀ z : Z4, fl 1 z z = 0 := fun z => by exact ite_eq_right Spin.nn_ne
  unfold potK kV
  by_cases h : x = y
  · subst h
    have n : ¬ nbr x x := fun k => Spin.nn_ne ((nbr_iff x x).1 k)
    rw [if_neg n, if_pos rfl, if_pos rfl, f0, e]; ring
  · rw [if_neg h, if_neg h, add_zero]
    unfold fl
    by_cases k : nbr x y
    · rw [if_pos k, if_pos ((nbr_iff x y).1 k)]; simp
    · rw [if_neg k, if_neg fun q => k ((nbr_iff x y).2 q)]

/-- **The lattice and the torus with a potential.** -/
theorem lat_near_pot {F : sm_Fam} (B : sm_Base F) (Pv : Prof) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t ≤ 0, ∀ (m : ℝ) (V : (Fin 4 → ℝ) → ℝ), (∀ y, m * V y = -t * (conf y ^ 2 * Pv.f (stereo y))) → ∀ σ, StateK (phiSpin (F.l / 4) b) (potK a m V) σ →
      ∀ (A A' : R5 → ℝ) (M : ℝ), (∀ p : S4, |A p| ≤ M) → (∀ p : S4, |A' p| ≤ M) → ∀ f h : (Fin 4 → ℝ) → ℝ, HasCompactSupport f → HasCompactSupport h →
        (∀ y, f y = conf y ^ 3 * A (stereo y)) → (∀ y, h y = conf y ^ 3 * A' (stereo y)) →
        Integrable (fun φ => aver a f φ * aver a h φ) (σ : Measure (Site → ℝ)) ∧
        |∫ φ, aver a f φ * aver a h φ ∂(σ : Measure (Site → ℝ)) - ∫ ω, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω ∂muV F Pv a t| ≤ ε * M ^ 2 := by
  classical
  have hl := B.l0
  have hl4 : 0 < F.l / 4 := by positivity
  filter_upwards [box_near B Pv hb eν hq e0, self_mem_nhdsWithin] with a hB an t t0 m V hv σ hσ A A' M hA hA' f h sf sh ef eh
  have an : 0 < a := an
  obtain ⟨s1, h1⟩ := scale_fin an sf
  obtain ⟨s2, h2⟩ := scale_fin an sh
  set s := s1 ∪ s2 with hs
  have o1 : ∀ x ∉ s, f (fun i => a * x i) = 0 := fun x hx => h1 x fun q => hx (Finset.mem_union_left _ q)
  have o2 : ∀ x ∉ s, h (fun i => a * x i) = 0 := fun x hx => h2 x fun q => hx (Finset.mem_union_right _ q)
  have c : ∀ {q : (Fin 4 → ℝ) → ℝ}, (∀ x ∉ s, q (fun i => a * x i) = 0) → aver a q = Dom.lin s fun x => a ^ 3 * q fun i => a * x i := fun {q} o => by
    ext φ
    unfold aver Dom.lin
    rw [tsum_eq_sum (s := s) fun x hx => by rw [o x hx, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [c o1, c o2]
  have N := (good_phi hl4 b).nice
  obtain ⟨MM, hMM⟩ := (good_phi hl4 b).bdd 1
  have ek : potK a m V = kV Pv a t := by ext x y; exact pot_kV Pv hv x y
  rw [ek] at hσ
  obtain ⟨mm, hm, st⟩ := hσ
  have hV := exh_cube hm
  have l : Tendsto (fun i => Dom.law N.law (kV Pv a t) (cube (mm i))) atTop (𝓝 σ) := (lim_iff N (good_phi hl4 b).same).2 st
  obtain ⟨ii, ll⟩ := Dom.lim_loc N (kV_below Pv t0) hMM hV l ((Dom.lin_loc s fun x => a ^ 3 * f fun i => a * x i).mul (Dom.lin_loc s fun x => a ^ 3 * h fun i => a * x i))
  refine ⟨ii, le_of_tendsto (ll.sub_const _).abs ?_⟩
  filter_upwards [hV.sub (s := s) fun x _ => trivial, hm.eventually_ge_atTop (F.L ^ F.N a)] with i hi hn
  rw [law_two2 N.law _ _ hi]
  set u : Z4 → ℝ := fun x => A (stereo fun i => a * x i) with hu
  set u' : Z4 → ℝ := fun x => A' (stereo fun i => a * x i) with hu'
  have T := hB t t0 (mm i) hn u u' M (fun x => hA _) fun x => hA' _
  have ts : ∑ z : F.Site a, ∑ z' : F.Site a, u (bxS_c z) * u' (bxS_c z') * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z') = _ := tor_sum B Pv a t A A'
  rw [ts] at T
  have w1 : ∀ x : Z4, a ^ 3 * f (fun i => a * x i) = u x * bxS_w a x := fun x => by
    rw [ef]; show a ^ 3 * (cf a x ^ 3 * u x) = u x * (a ^ 3 * cf a x ^ 3); ring
  have w2 : ∀ x : Z4, a ^ 3 * h (fun i => a * x i) = u' x * bxS_w a x := fun x => by
    rw [eh]; show a ^ 3 * (cf a x ^ 3 * u' x) = u' x * (a ^ 3 * cf a x ^ 3); ring
  have sub : s ⊆ zb (mm i) := hi
  have k : ∑ x ∈ s, ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h (fun i => a * y i)) * Spin.gV (GS.nphi (F.l / 4) (2 * b)) (kV Pv a t) (cube (mm i)) x y
      = ∑ x ∈ zb (mm i), ∑ y ∈ zb (mm i), u x * u' y * (bxS_w a x * bxS_w a y * boxS F.l b Pv a t (mm i) x y) := by
    rw [Finset.sum_subset sub fun x _ hx => Finset.sum_eq_zero fun y _ => by rw [o1 x hx]; ring]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_subset sub fun y _ hy => by rw [o2 y hy]; ring]
    refine Finset.sum_congr rfl fun y hy => ?_
    have : Spin.gV (GS.nphi (F.l / 4) (2 * b)) (kV Pv a t) (cube (mm i)) x y = boxS F.l b Pv a t (mm i) x y := gV_box hl Pv a t hx hy
    rw [w1, w2, this]; ring
  have k' : ∑ x ∈ s, ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h (fun i => a * y i)) * Spin.gV (GS.nphi (F.l / 4) (2 * b)) (kV Pv a t) (cube (mm i)) x y = _ := k
  rw [k']; exact T

/-- Uniform bound for the torus. -/
theorem tor_bound {F : sm_Fam} (B : sm_Base F) (Pv : Prof) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t ≤ 0, ∀ (A A' : R5 → ℝ) (M M' : ℝ), (∀ p : S4, |A p| ≤ M) → (∀ p : S4, |A' p| ≤ M') →
    |∫ ω, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω ∂muV F Pv a t| ≤ K * (M * M') := by
  obtain ⟨K', hS⟩ := smb_S0 B
  refine ⟨max K' 1, by positivity, ?_⟩
  filter_upwards [hS, self_mem_nhdsWithin] with a hS an t t0 A A' M M' hA hA'
  have an : 0 < a := an
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hA (stereo 0))
  have M0' : 0 ≤ M' := (abs_nonneg _).trans (hA' (stereo 0))
  rw [← tor_sum B Pv a t A A']
  have one : ∑ z : F.Site a, ∑ z' : F.Site a, (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a 0 z z') = F.S a 0 := by
    have := tor_sum B Pv a 0 (fun _ => 1) fun _ => 1
    simp only [one_mul] at this
    rw [this]
    have m : muV F Pv a 0 = F.mu a 0 := by
      have : massV F Pv a 0 = (F.T 0).mass F.νc a 0 := by
        ext x; show F.νc - 0 * a ^ 2 * Wq F Pv a x + a ^ 2 * F.w a x = F.νc - 0 * a ^ 2 * F.Om a x ^ 2 * 1 + a ^ 2 * F.w a x; ring
      unfold muV; rw [this]; rfl
    rw [m]
    exact smc_int (F := F) _ _ fun ω => by
      rw [smc_fld F a 0 1 (H := fun _ => 1) (fun _ => rfl) ω, sq]
  have c0 : ∀ z z' : F.Site a, 0 ≤ sma_cg F Pv a t z z' ∧ sma_cg F Pv a t z z' ≤ sma_cg F Pv a 0 z z' := fun z z' => by
    have c1 : Rg.sma_cg F a 0 z z' = sma_cg F Pv a 0 z z' := by
      unfold Rg.sma_cg sma_cg smb_G
      have : (F.T 0).mass F.νc a 0 = massV F Pv a 0 := by ext x; show F.νc - 0 * a ^ 2 * F.Om a x ^ 2 * 1 + a ^ 2 * F.w a x = F.νc - 0 * a ^ 2 * Wq F Pv a x + a ^ 2 * F.w a x; ring
      rw [this]
    refine ⟨?_, by rw [← c1]; exact cg_le B t0 z z'⟩
    have := sma_cg_S2 F Pv a t (fun _ => 0) z z'
    rw [this, show (Matrix.diagonal fun _ : F.Site a => (0 : ℝ)) = 0 from Matrix.diagonal_zero, add_zero]
    exact S2_nonneg (fun _ => B.l0) bx_tK_nn _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ z : F.Site a, ∑ z' : F.Site a, M * M' * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a 0 z z') := by
        refine Finset.sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
        have w := mul_nonneg (bxS_w_nn an (bxS_c z)) (bxS_w_nn an (bxS_c z'))
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg w (c0 z z').1)]
        exact mul_le_mul (mul_le_mul (hA _) (hA' _) (abs_nonneg _) M0) (mul_le_mul_of_nonneg_left (c0 z z').2 w) (mul_nonneg w (c0 z z').1) (mul_nonneg M0 M0')
    _ = M * M' * F.S a 0 := by rw [← one, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    _ ≤ M * M' * max K' 1 := mul_le_mul_of_nonneg_left (hS.trans (le_max_left _ _)) (mul_nonneg M0 M0')
    _ = _ := by ring
end RealTime.Soft.V
