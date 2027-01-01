import FixedCoupling.RgBxS11
import FixedCoupling.RgBxS12
import DSTriviality.SmallSph
/-!
# Masses above the conformal one, part T1: the lattice against the torus from below

`torN_low`: for more site mass the second moment in a cube of `ℤ⁴` is not much smaller than on the torus, if the error at the faces of the torus is small for a smaller site mass.
`torN_state`: the same for a state on `ℤ⁴`, `t ≤ 0`.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b b' : ι → ℝ}

lemma mf_anti (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (h : ∀ i, b i ≤ b' i) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) (z : ι) : mf lam b' K g z ≤ mf lam b K g z :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (bxS_S2_anti hl hK h z x) (g0 x)

lemma sq_anti (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (h : ∀ i, b i ≤ b' i) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    avg lam b' K (fun φ => lin g φ ^ 2) ≤ avg lam b K fun φ => lin g φ ^ 2 := by
  rw [bxS_sq hl, bxS_sq hl]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mf_anti hl hK h g0 x) (g0 x)

lemma sq_monoK (hl : ∀ i, 0 < lam i) {K K' : Matrix ι ι ℝ} (hK : EntryNonneg K') (h : ∀ x y, K' x y ≤ K x y) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    avg lam b K' (fun φ => lin g φ ^ 2) ≤ avg lam b K fun φ => lin g φ ^ 2 := by
  rw [bxS_sq hl, bxS_sq hl]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (PhiFour.mf_mono hl hK h g0 (fun _ => le_rfl) x) (g0 x)
end gen

section
variable {l b a : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT bT0 : Tor n → ℝ} {β' : Z4 → ℝ} {R : ℕ} {η : ℝ}

/-- **The cube against the torus**, from below. -/
theorem torN_low (H : bxS_Set l b a 0 n V bT β') (bb : ∀ x, bT0 x ≤ bT x) (Rn : 2 * R < n)
    (GT : PhiFour.BB (fun _ => l) bT0 (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) ≤ η ^ 2) {bV : V → ℝ} (hV : ∀ x, bV x ≤ 2 * b + β' x) :
    1 / (1 + avg (fun _ => l) bV (bxS_nK V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) - η ^ 2
      ≤ 1 / (1 + avg (fun _ => l) bT (bx_tK n) fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) := by
  have hl : ∀ _ : V, 0 < l := fun _ => H.l0
  have hl' : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have w0 : ∀ x : V, 0 ≤ bxS_wn a R x := fun x => bxS_wn_nn H.a0 R x
  have w0' : ∀ x : Tor n, 0 ≤ bxS_wn a R (bxS_c x) := fun x => bxS_wn_nn H.a0 R _
  have B0 : EntryNonneg (bx_tK n - bxS_tC n) := fun x y => by rw [Matrix.sub_apply]; linarith [bxS_tC_le x y]
  have h1 : avg (fun _ => l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ avg (fun _ => l) bV (bxS_nK V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2 := by
    rw [← bxS_avD H]
    have e : (fun φ : V → ℝ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) (fun x => φ (bxS_e H.emb x)) ^ 2) = fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2 :=
      funext fun φ => congrArg (· ^ 2) (bxS_lin_e H.emb Rn (bxS_w a) φ).symm
    rw [e]
    refine (sq_monoK hl bxS_KD_nn bxS_KD_le w0).trans (sq_anti hl bxS_nK_nn (fun x => ?_) w0)
    have := hV x
    unfold bxS_bM
    linarith
  have n1 := avg_nonneg' hl' (b := bT) (bxS_tC n) (p := fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) fun _ => sq_nonneg _
  have key := sq_grow (lam := fun _ : Tor n => l) (b := bT) hl' (K := bxS_tC n) (B := bx_tK n - bxS_tC n) bxS_tC_nn B0 w0' (δ := η ^ 2) fun s s0 s1 => by
    have k1 : PhiFour.BB (fun _ => l) bT (bxS_tC n + s • (bx_tK n - bxS_tC n)) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) ≤
        PhiFour.BB (fun _ => l) bT (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) :=
      BB_mono hl' (line_nn hl' bxS_tC_nn B0 s0) (fun x y => (line_le hl' B0 s1 x y).trans (le_of_eq (by rw [add_sub_cancel]))) B0 w0'
    have k2 : PhiFour.BB (fun _ => l) bT (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) ≤
        PhiFour.BB (fun _ => l) bT0 (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) := by
      have m := mf_anti (lam := fun _ : Tor n => l) hl' bx_tK_nn bb w0'
      have p := fun z => mf_nn (lam := fun _ : Tor n => l) (b := bT) hl' (bx_tK_nn (n := n)) w0' z
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (mul_le_mul (m z) (m z') (p z') ((p z).trans (m z))) (B0 z z')
    refine (k1.trans (k2.trans GT)).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ?_))
    have := avg_nonneg' hl' (b := bT) (bxS_tC n + s • (bx_tK n - bxS_tC n)) (p := fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) fun _ => sq_nonneg _
    linarith
  rw [add_sub_cancel] at key
  refine le_trans (sub_le_sub_right ?_ _) key
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The weighted sum of the two-point function over a cube. -/
noncomputable def c2s (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) (R : ℕ) : ℝ := ∑ x ∈ zb R, ∑ y ∈ zb R, bxS_w a x * bxS_w a y * Small.c2 σ x y

/-- The second moment of the near part in a cube. -/
lemma near_gV (hl : 0 < l) {t : ℝ} {N : ℕ} (h : R ≤ N) :
    avg (fun _ => l) (fun x : zb N => 2 * b - t * a ^ 2 * cf a x ^ 2) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_wn a R x) φ ^ 2)
      = ∑ x ∈ zb R, ∑ y ∈ zb R, bxS_w a x * bxS_w a y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb N) x y := by
  have e1 : avg (fun _ => l) (fun x : zb N => 2 * b - t * a ^ 2 * cf a x ^ 2) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_wn a R x) φ ^ 2)
      = avg (fun _ => l) (fun _ : zb N => 2 * b) (bx_KL a t (zb N)) (fun φ => lin (fun x : zb N => bxS_wn a R x) φ ^ 2) := by rw [bxS_KL, bxS_avg_diag]
  rw [e1, bxS_sq fun _ => hl]
  have e2 : ∀ x : zb N, bxS_wn a R x * mf (fun _ => l) (fun _ : zb N => 2 * b) (bx_KL a t (zb N)) (fun x : zb N => bxS_wn a R x) x
      = (fun x : Z4 => ∑ y ∈ zb N, bxS_wn a R x * bxS_wn a R y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb N) x y) x := fun x => by
    dsimp only
    rw [← Finset.sum_coe_sort (zb N) fun y : Z4 => bxS_wn a R x * bxS_wn a R y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb N) x y]
    unfold mf
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [bxS_gV hl]; ring
  rw [Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_coe_sort (zb N) fun x : Z4 => ∑ y ∈ zb N, bxS_wn a R x * bxS_wn a R y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb N) x y]
  have sub : zb R ⊆ zb N := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans h)
  have z : ∀ x, x ∉ zb R → bxS_wn a R x = 0 := fun x hx => by unfold bxS_wn; exact ite_eq_left (by rw [mem_zb] at hx; omega)
  have i : ∀ x ∈ zb R, bxS_wn a R x = bxS_w a x := fun x hx => by unfold bxS_wn; exact ite_eq_right (not_lt.2 (mem_zb.1 hx))
  rw [← Finset.sum_subset sub fun x _ hx => Finset.sum_eq_zero fun y _ => by rw [z x hx]; ring]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_subset sub fun y _ hy => by rw [z y hy]; ring]
  exact Finset.sum_congr rfl fun y hy => by rw [i x hx, i y hy]

/-- **A state on `ℤ⁴` against the torus**, from below, `t ≤ 0`. -/
theorem torN_state (hl : 0 < l) {t : ℝ} (t0 : t ≤ 0) {σ : ProbabilityMeasure (Site → ℝ)} (h : bx_IsSt l b a t σ) {N₀ : ℕ} (H : ∀ N, N₀ ≤ N → bxS_Set l b a 0 n (zb N) bT β') (bb : ∀ x, bT0 x ≤ bT x)
    (Rn : 2 * R < n) (GT : PhiFour.BB (fun _ => l) bT0 (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) ≤ η ^ 2) (hV : ∀ x, -(t * a ^ 2 * cf a x ^ 2) ≤ β' x) :
    avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2)
      - η ^ 2 * (1 + avg (fun _ => l) bT (bx_tK n) fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ^ 2 ≤ c2s a σ R := by
  have hl4 : 0 < l / 4 := by positivity
  obtain ⟨m, hm, L⟩ := Small.c2_neg hl4 t0 h
  set X := avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) with hX
  have X0 : 0 ≤ X := avg_nonneg' (fun _ => hl) _ fun _ => sq_nonneg _
  have lim : Tendsto (fun k => ∑ x ∈ zb R, ∑ y ∈ zb R, bxS_w a x * bxS_w a y * Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb (m k)) x y) atTop (𝓝 (c2s a σ R)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (L x y).2.const_mul _
  refine ge_of_tendsto lim ?_
  filter_upwards [hm.eventually_ge_atTop N₀, hm.eventually_ge_atTop R] with k h1 h2
  rw [← near_gV hl h2]
  have key := torN_low (H _ h1) bb Rn GT (bV := fun x : zb (m k) => 2 * b - t * a ^ 2 * cf a x ^ 2) fun x => by linarith [hV x]
  rw [← hX] at key
  set Y := avg (fun _ => l) (fun x : zb (m k) => 2 * b - t * a ^ 2 * cf a x ^ 2) (bxS_nK (zb (m k))) (fun φ => lin (fun x : zb (m k) => bxS_wn a R x) φ ^ 2) with hY
  have Y0 : 0 ≤ Y := avg_nonneg' (fun _ => hl) _ fun _ => sq_nonneg _
  -- `1 ≤ (1 + Y)(1/(1+X) + η²)`
  have e : (1 + Y) * (1 / (1 + Y)) = 1 := by field_simp
  have e' : (1 + X) * (1 / (1 + X)) = 1 := by field_simp
  rcases le_total X Y with k | k
  · have : 0 ≤ η ^ 2 * (1 + X) ^ 2 := by positivity
    linarith
  · have k1 : 1 + X ≤ (1 + Y) * (1 + η ^ 2 * (1 + X)) := by
      have := mul_le_mul_of_nonneg_left key (show 0 ≤ (1 + Y) * (1 + X) by positivity)
      have a1 : (1 + Y) * (1 + X) * (1 / (1 + Y) - η ^ 2) = (1 + X) - (1 + Y) * (1 + X) * η ^ 2 := by field_simp
      have a2 : (1 + Y) * (1 + X) * (1 / (1 + X)) = 1 + Y := by field_simp
      rw [a1, a2] at this
      linarith
    have k2 : (1 + Y) * (η ^ 2 * (1 + X)) ≤ (1 + X) * (η ^ 2 * (1 + X)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
end
end RealTime.Mass
