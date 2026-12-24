module

public import DSTriviality.LightAsy
public import DSTriviality.HalfLim

/-!
# The free lattice model for every `α > -1/2`: the comparison on the lattice

`core`: the covariance applied to the source `4 b FL α (3 + α)` is `FL α (1 + α)` up to a factor `1 + O(b^(-τ))` and a term from the outer boundary.  `edge_lt`: that term.  `resp_lt`: the covariance applied to a test function.
-/

@[expose] public section

open MeasureTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)
open Light

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The comparison function in the coordinates of the lattice. -/
noncomputable def gF (α r b ρ : ℝ) (k : ℤ) : ℝ := FL α (1 + α) (Sz ρ k r b) (k * r)


/-- The variable in the comparison function at the site `v`. -/
noncomputable def Sv (Y : Fin 4 → ℝ) (r b : ℝ) (v : Site) : ℝ := Sz (rh Y v) (v 3) r b

lemma core {α : ℝ} (hα : -(1 / 2) < α) : ∃ τ K b0 : ℝ, 0 < τ ∧ 0 < K ∧ 2 ≤ b0 ∧ ∀ (Y : Fin 4 → ℝ) (r b : ℝ), 0 ≤ r → b0 ≤ b → ∀ N, ∀ x : half N,
    |lft α Y (gF α r b) x - (∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * (4 * b * FL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r))) + ∑ v : half N, greenC α N x v * exo N (lft α Y (gF α r b)) v)| ≤ K * b ^ (-τ) * lft α Y (gF α r b) x ∧
    ∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * (b * EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r))) ≤ K * lft α Y (gF α r b) x := by
  classical
  obtain ⟨β, τ, K, A, b0, C, c, τ0, τ1, K0, b2, C0, c0, H⟩ := barrier hα
  have hα1 : -1 < α := by linarith
  refine ⟨τ, (C + 1) / c * K, b0, τ0, by positivity, b2, fun Y r b r0 hb N x => ?_⟩
  have bb2 : 2 ≤ b := b2.trans hb
  have b00 : 0 < b := by linarith
  have q2 := Real.rpow_pos_of_pos b00 (-τ)
  have q1 : 1 ≤ b ^ (1 - τ) := Real.one_le_rpow (by linarith) (by linarith)
  have H := fun a k (hk : 1 ≤ k) => H b a k r hb hk r0
  have rhe : ∀ v : Site, ∑ i, dsp Y v i ^ 2 = rh Y v := fun v => rfl
  set F := lft α Y (gF α r b) x with hF
  have hx := hgt_nn α ((x : Site) 3)
  have T : ∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3)) ≤ K * b ^ (-τ) * F := by
    refine (max_pr (α := α) (Y := Y) (g := UU α β τ K A b r) (fun v hv => ?_) (fun v => le_rfl) x).trans ?_
    · have := (H (dsp Y v) (v 3) hv).2.2.1; rwa [rhe] at this
    · have := (H (dsp Y x) _ (mem_hf.1 x.2).2).2.2.2
      rw [rhe] at this
      calc _ ≤ hgt α ((x : Site) 3) * (K * b ^ (-τ) * gF α r b (rh Y x) ((x : Site) 3)) := mul_le_mul_of_nonneg_left this hx
        _ = _ := by rw [hF]; unfold lft; ring
  have pos : ∀ v : half N, 0 ≤ EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r) ∧ 0 ≤ (((v : Site) 3 : ℝ) ^ 2)⁻¹ * Sv Y r b v ^ (-(2 + α)) ∧ 0 ≤ Sv Y r b v ^ (-(2 + α + τ)) := fun v => by
    have S0 : 0 < Sv Y r b v := by have := (Sz_ge (z := ((v : Site) 3 : ℝ)) (r := r) (b := b) (rh_nn Y v)).1; unfold Sv; linarith
    exact ⟨EL_nn hα1 (rh_nn Y v) bb2 _, by positivity, by positivity⟩
  have FF0 : 0 ≤ F := by
    have a := (FL_EL (z := ((x : Site) 3 : ℝ)) (r := r) hα (rh_nn Y x) bb2 (by linarith : 0 < 1 + α)).1
    refine mul_nonneg hx (le_trans (mul_nonneg ?_ (EL_nn hα1 (rh_nn Y x) bb2 _)) a)
    exact (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le
  constructor
  · have g := green_app α (fun v : half N => lft α Y (gF α r b) v) x
    simp only [form_lft] at g
    rw [hF, ← g, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v : half N, (C / c) * (greenC α N x v * (hgt α ((v : Site) 3) * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3))) := Finset.sum_le_sum fun v _ => by
          have h := H (dsp Y v) _ (mem_hf.1 v.2).2
          rw [rhe] at h
          obtain ⟨h1, h2, -, -⟩ := h
          obtain ⟨p1, p2, p3⟩ := pos v
          have G := green_nn α x v
          have hv := hgt_nn α ((v : Site) 3)
          have e : greenC α N x v * (hgt α ((v : Site) 3) * -opr α (gF α r b) (dsp Y v) ((v : Site) 3) + exo N (lft α Y (gF α r b)) v) - (greenC α N x v * (hgt α ((v : Site) 3) * (4 * b * FL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r))) + greenC α N x v * exo N (lft α Y (gF α r b)) v)
              = -(greenC α N x v * hgt α ((v : Site) 3) * (opr α (gF α r b) (dsp Y v) ((v : Site) 3) + 4 * b * FL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r))) := by ring
          rw [e, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg G hv)]
          have m : EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r) + (((v : Site) 3 : ℝ) ^ 2)⁻¹ * Sv Y r b v ^ (-(2 + α)) ≤ c⁻¹ * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3) := by
            rw [← div_eq_inv_mul (a := -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3)), le_div_iff₀' c0]
            refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) h2
            have := mul_le_mul_of_nonneg_right q1 p1
            unfold Sv at this p1 p2 p3 ⊢
            linarith
          have m2 := h1.trans (mul_le_mul_of_nonneg_left m C0)
          calc _ ≤ greenC α N x v * hgt α ((v : Site) 3) * (C * (c⁻¹ * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3))) := mul_le_mul_of_nonneg_left m2 (mul_nonneg G hv)
            _ = _ := by ring
      _ = C / c * ∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3)) := by rw [Finset.mul_sum]
      _ ≤ C / c * (K * b ^ (-τ) * F) := mul_le_mul_of_nonneg_left T (by positivity)
      _ ≤ (C + 1) / c * (K * b ^ (-τ) * F) := mul_le_mul_of_nonneg_right (by gcongr; linarith) (by positivity)
      _ = _ := by rw [g]; ring
  · calc _ ≤ ∑ v : half N, (b ^ τ / c) * (greenC α N x v * (hgt α ((v : Site) 3) * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3))) := Finset.sum_le_sum fun v _ => by
          have h := H (dsp Y v) _ (mem_hf.1 v.2).2
          rw [rhe] at h
          obtain ⟨-, h2, -, -⟩ := h
          obtain ⟨p1, p2, p3⟩ := pos v
          have G := green_nn α x v
          have hv := hgt_nn α ((v : Site) 3)
          have q3 := Real.rpow_pos_of_pos b00 τ
          have e : b = b ^ τ * b ^ (1 - τ) := by rw [← Real.rpow_add b00]; simp
          have m : b * EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r) ≤ b ^ τ / c * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3) := by
            nth_rw 1 [e]
            rw [div_mul_eq_mul_div, le_div_iff₀ c0, mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ q3.le
            refine le_trans ?_ h2
            rw [mul_comm]
            refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (a := c) (b := b ^ (1 - τ) * EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r)) ?_ c0.le)
            unfold Sv at p1 p2 p3 ⊢
            linarith
          calc _ = greenC α N x v * hgt α ((v : Site) 3) * (b * EL α (3 + α) (Sv Y r b v) ((v : Site) 3 * r)) := by ring
            _ ≤ greenC α N x v * hgt α ((v : Site) 3) * (b ^ τ / c * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3)) := mul_le_mul_of_nonneg_left m (mul_nonneg G hv)
            _ = _ := by ring
      _ = b ^ τ / c * ∑ v : half N, greenC α N x v * (hgt α ((v : Site) 3) * -opr α (UU α β τ K A b r) (dsp Y v) ((v : Site) 3)) := by rw [Finset.mul_sum]
      _ ≤ b ^ τ / c * (K * b ^ (-τ) * F) := mul_le_mul_of_nonneg_left T (by positivity)
      _ = 1 / c * K * F := by
          have : b ^ τ * b ^ (-τ) = 1 := by rw [← Real.rpow_add b00]; simp
          linear_combination (K * F / c) * this
      _ ≤ _ := by gcongr; linarith

/-- The comparison function for `S ≥ 6 r²`. -/
lemma FL_out {α : ℝ} (hα : -(1 / 2) < α) : ∃ C : ℝ, 0 < C ∧ ∀ ρ z r b : ℝ, 0 ≤ ρ → 2 ≤ b → 0 ≤ z → 0 ≤ r → 6 * r ^ 2 ≤ Sz ρ z r b → 0 ≤ FL α (1 + α) (Sz ρ z r b) (z * r) ∧ FL α (1 + α) (Sz ρ z r b) (z * r) ≤ C * Sz ρ z r b ^ (-(1 + α)) := by
  have α1 : -1 < α := by linarith
  set M := Ap α (1 + α) + Bp (1 + α)
  have M0 : 0 < M := add_pos (Ap_nn hα (by linarith)) (Bp_nn (by linarith))
  have t0 := tw_pos α1
  have q4 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) (1 + α)
  refine ⟨M * (5 * 4 ^ (1 + α) * tw α), by positivity, fun ρ z r b ρ0 hb z0 r0 h => ?_⟩
  have f := FL_EL (z := z) (r := r) hα ρ0 hb (by linarith : 0 < 1 + α)
  have E0 := EL_nn (z := z) (r := r) α1 ρ0 hb (1 + α)
  refine ⟨le_trans (mul_nonneg (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le E0) f.1, f.2.trans ?_⟩
  rw [mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ M0.le
  set S := Sz ρ z r b with hS
  have eS : S = ρ + z ^ 2 + r ^ 2 + b := rfl
  have S0 : 0 < S := by rw [eS]; positivity
  have w0 : 0 ≤ z * r := mul_nonneg z0 r0
  have w1 : z * r ≤ S / 2 := by rw [eS]; nlinarith [sq_nonneg (z - r)]
  have Q : ∀ s ∈ Set.Icc (-1:ℝ) 1, S / 4 ≤ S - 2 * (z * r) * s := fun s hs => by
    have a : 2 * (z * r) * s ≤ 2 * (z * r) := by nlinarith [hs.2]
    have b : 2 * (z * r) ≤ z ^ 2 / 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (z - 2 * r)]
    have c : z ^ 2 ≤ S - r ^ 2 := by rw [eS]; linarith
    linarith
  have m := avs_mono α1 (EL_cont (z := z) (r := r) ρ0 hb (1 + α)) (h := fun _ => 5 * 4 ^ (1 + α) * S ^ (-(1 + α))) continuousOn_const fun s hs => by
    have q := Q s hs
    have p : 0 < S / 4 := by positivity
    have e : ∀ q', qp S (z * r) q' s = (S - 2 * (z * r) * s) ^ (-q') := fun _ => rfl
    have h1 : qp S (z * r) (1 + α) s ≤ (S / 4) ^ (-(1 + α)) := Real.rpow_le_rpow_of_nonpos p q (by linarith)
    have h2 : qp S (z * r) (1 + α + 2) s ≤ (S / 4) ^ (-(1 + α + 2)) := Real.rpow_le_rpow_of_nonpos p q (by linarith)
    have h3 : (S / 4) ^ (-(1 + α)) = (S / 4) ^ 2 * (S / 4) ^ (-(1 + α + 2)) := by rw [← Real.rpow_two, ← Real.rpow_add p]; congr 1; ring
    have h4 : (S / 4) ^ (-(1 + α)) = 4 ^ (1 + α) * S ^ (-(1 + α)) := by
      rw [Real.div_rpow S0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
    have s1 := one_sub_nn hs
    have s2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have w2 : (z * r) ^ 2 * (1 - s ^ 2) ≤ 4 * (S / 4) ^ 2 := by
      calc _ ≤ (S / 2) ^ 2 * 1 := by gcongr
        _ = _ := by ring
    have n2 : 0 ≤ qp S (z * r) (1 + α + 2) s := Real.rpow_nonneg (by linarith) _
    have n3 := Real.rpow_nonneg p.le (-(1 + α + 2))
    have := mul_le_mul w2 h2 n2 (by positivity)
    rw [mul_assoc 4, ← h3] at this
    rw [show 5 * 4 ^ (1 + α) * S ^ (-(1 + α)) = 5 * (4 ^ (1 + α) * S ^ (-(1 + α))) by ring, ← h4, mul_assoc]; linarith
  rw [avs_const] at m
  exact m.trans (le_of_eq (by ring))

/-- **The outer boundary.** -/
lemma edge_lt {α : ℝ} (hα : -(1 / 2) < α) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ b, 2 ≤ b → ∀ y : Site, (∀ i, 5 * |(y i : ℝ)| ≤ N) → 1 ≤ y 3 → ∀ x : half N,
    0 ≤ ∑ v : half N, greenC α N x v * exo N (lft α (fun i => (y i : ℝ)) (gF α (y 3) b)) v ∧
    ∑ v : half N, greenC α N x v * exo N (lft α (fun i => (y i : ℝ)) (gF α (y 3) b)) v ≤ hgt α ((x : Site) 3) * (C * ((N : ℝ) ^ 2) ^ (-(1 + α))) := by
  classical
  obtain ⟨C, C0, h⟩ := FL_out hα
  have q4 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) (1 + α)
  refine ⟨C * 4 ^ (1 + α), by positivity, fun N hN b hb y hy y3 x => ?_⟩
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < N := by linarith
  set Y : Fin 4 → ℝ := fun i => (y i : ℝ) with hY
  set m := C * 4 ^ (1 + α) * ((N : ℝ) ^ 2) ^ (-(1 + α)) with hm
  have r0 : (0:ℝ) ≤ y 3 := by have : (1:ℝ) ≤ y 3 := by exact_mod_cast y3
                              linarith
  have nn : ∀ w : Site, 1 ≤ w 3 → 0 ≤ lft α Y (gF α (y 3) b) w := fun w w3 => by
    have w0 : (0:ℝ) ≤ w 3 := by have : (1:ℝ) ≤ w 3 := by exact_mod_cast w3
                                linarith
    have a := (FL_EL (z := (w 3 : ℝ)) (r := y 3) hα (rh_nn Y w) hb (by linarith : 0 < 1 + α)).1
    refine mul_nonneg (hgt_nn _ _) (le_trans (mul_nonneg ?_ (EL_nn (by linarith) (rh_nn Y w) hb _)) a)
    exact (lt_min (Ap_nn hα (by linarith)) (Bp_nn (by linarith))).le
  have out : ∀ w : Site, w ∉ half N → 1 ≤ w 3 → lft α Y (gF α (y 3) b) w ≤ lft α Y (fun _ _ => m) w := fun w hw w3 => by
    refine mul_le_mul_of_nonneg_left ?_ (hgt_nn _ _)
    have w0 : (0:ℝ) ≤ w 3 := by have : (1:ℝ) ≤ w 3 := by exact_mod_cast w3
                                linarith
    obtain ⟨i, hi⟩ : ∃ i, (N : ℤ) < |w i| := by
      by_contra k; push Not at k; exact hw (mem_hf.2 ⟨k, w3⟩)
    have h1 : (N : ℝ) < |(w i : ℝ)| := by exact_mod_cast hi
    have ρ0 := rh_nn Y w
    have S1 : (N : ℝ) ^ 2 / 4 ≤ Sz (rh Y w) (w 3) (y 3) b := by
      have big : ∀ t : ℝ, (N : ℝ) / 2 ≤ |t| → (N : ℝ) ^ 2 / 4 ≤ t ^ 2 := fun t ht => by rw [← sq_abs t]; nlinarith
      unfold Sz
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have := big ((w j.castSucc : ℝ) - y j.castSucc) (by
          have := abs_sub_abs_le_abs_sub (w j.castSucc : ℝ) (y j.castSucc)
          linarith [hy j.castSucc])
        have l : ((w j.castSucc : ℝ) - y j.castSucc) ^ 2 ≤ rh Y w := Finset.single_le_sum (f := fun j : Fin 3 => ((w j.castSucc : ℝ) - Y j.castSucc) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (w 3 : ℝ), sq_nonneg (y 3 : ℝ)]
      · have := big (w 3 : ℝ) (by change (N : ℝ) / 2 ≤ |(w (Fin.last 3) : ℝ)|; linarith)
        nlinarith [sq_nonneg (y 3 : ℝ)]
    have S2 : 6 * (y 3 : ℝ) ^ 2 ≤ Sz (rh Y w) (w 3) (y 3) b := by
      have := hy 3
      rw [abs_of_nonneg r0] at this
      nlinarith
    refine (h _ _ _ _ ρ0 hb w0 r0 S2).2.trans ?_
    rw [hm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0.le
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) S1 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  refine ⟨Finset.sum_nonneg fun v _ => mul_nonneg (green_nn α x v) (exo_nn nn v), ?_⟩
  have o : ∀ (a : Fin 3 → ℝ) k, opr α (fun _ _ => m) a k = 0 := fun a k => by unfold opr; simp; ring
  calc _ ≤ ∑ v : half N, greenC α N x v * exo N (lft α Y (fun _ _ => m)) v := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (exo_mono out v) (green_nn α x v)
    _ = ∑ v : half N, greenC α N x v * ∑ w : half N, formK α N v w * lft α Y (fun _ _ => m) w := Finset.sum_congr rfl fun v _ => by rw [form_lft, o, neg_zero, mul_zero, zero_add]
    _ = _ := by rw [green_app α (fun v : half N => lft α Y (fun _ _ => m) v) x]; rfl

/-- **The covariance applied to a test function**, at the points of the bulk. -/
lemma resp_lt {α : ℝ} (hα : -(1 / 2) < α) {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {δ : ℝ} (δ0 : 0 < δ) (R : ℝ) : ∃ k : ℝ, 0 < k ∧ ∀ a, 0 < a → a ≤ 1 → ∀ N, ∀ y : half N, δ ≤ pt a y 3 → ‖pt a y‖ ≤ R →
    ∑ x : half N, |ws a f x| * greenC α N x y ≤ k * a := by
  classical
  obtain ⟨c, hc⟩ := green_bound_all hα
  obtain ⟨K, M, K1, M0, h⟩ := supp_bulk hf
  obtain ⟨d, d0, hd⟩ := src_sum (α := α) K1
  set R' := max R 0
  set W := δ ^ α + (R' + 1) ^ α
  have W0 : 0 < W := by have := le_max_right R 0; positivity
  refine ⟨M * (|c| + 1) * (d * (2 ^ |α| * W)) + 1, by positivity, fun a a0 a1 N y yl yR => ?_⟩
  obtain ⟨L1, L2, L3⟩ := sc_le a0 a1
  set L := sc a
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  set X := (half N).filter fun x => f (pt a x) ≠ 0
  have y3 := (mem_hf.1 y.2).2
  have B : Bulk X L K := ⟨fun x hx => (h _ a0 a1 x (Finset.mem_filter.1 hx).2).1, fun x hx => (h _ a0 a1 x (Finset.mem_filter.1 hx).2).2.1⟩
  have w1 : ∀ x : half N, |ws a f x| ≤ if (x : Site) ∈ X then M * ((L : ℝ) ^ 3)⁻¹ else 0 := fun x => by
    by_cases q : f (pt a x) = 0
    · have : ws a f x = 0 := by unfold ws; rw [q]; ring
      rw [this, abs_zero]; split_ifs <;> positivity
    · rw [ite_eq_left (Finset.mem_filter.2 ⟨x.2, q⟩)]; exact (h _ a0 a1 x q).2.2
  have O0 : ∀ x ∈ half N, 0 ≤ Om α x y := fun x hx => (Om_pos α (by have := (mem_hf.1 hx).2; unfold zz; exact_mod_cast this) (by unfold zz; exact_mod_cast y3)).le
  have g1 : ∀ x : half N, greenC α N x y ≤ (|c| + 1) * Om α x y := fun x => by
    have := O0 x x.2
    calc _ ≤ c * Om α x y := hc N x y
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) this
  have S := hd L L1 X (fun x hx => (mem_hf.1 (Finset.mem_filter.1 hx).1).2) B y y3
  have Y0 : (0:ℝ) < y.1 3 := by have : (1:ℝ) ≤ y.1 3 := by exact_mod_cast y3
                                linarith
  have zα : zz (y : Site) ^ α ≤ a ^ (-α) * W := by
    have e : zz (y : Site) = a⁻¹ * pt a y 3 := by unfold zz pt; field_simp
    have p : 0 < pt a (y : Site) 3 := δ0.trans_le yl
    have u : pt a (y : Site) 3 ≤ R' + 1 := by
      have := (norm_le_pi_norm (pt a (y : Site)) 3).trans yR
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (pt a (y : Site) 3), le_max_left R 0]
    rw [e, Real.mul_rpow (by positivity) p.le, Real.inv_rpow a0.le, ← Real.rpow_neg a0.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have r1 := Real.rpow_pos_of_pos δ0 α
    have r2 : 0 < (R' + 1) ^ α := Real.rpow_pos_of_pos (by linarith) α
    rcases le_total 0 α with q | q
    · linarith [Real.rpow_le_rpow p.le u q]
    · linarith [Real.rpow_le_rpow_of_nonpos δ0 yl q]
  have Lα : a ^ (-α) ≤ 2 ^ |α| * (L : ℝ) ^ α := by
    have := rpow_cmp (X := a⁻¹) (Y := (L : ℝ)) (c := 2) (by positivity) L0 (by norm_num) (by rw [← one_div]; linarith) (by rw [← div_eq_mul_inv]; exact L3) α
    rwa [Real.inv_rpow a0.le, ← Real.rpow_neg a0.le] at this
  have S' : ∑ x ∈ X, Om α x y ≤ d * (2 ^ |α| * W) * (L : ℝ) ^ 2 := by
    refine S.trans ?_
    have rL : (L : ℝ) ≤ rr L y := le_max_left _ _
    have r2 : rr L (y : Site) ^ (-2 - 2 * α) ≤ (L : ℝ) ^ (-2 - 2 * α) := Real.rpow_le_rpow_of_nonpos L0 rL (by linarith)
    have e : (L : ℝ) ^ (4 + α) * (L : ℝ) ^ α * (L : ℝ) ^ (-2 - 2 * α) = (L : ℝ) ^ 2 := by rw [← Real.rpow_add L0, ← Real.rpow_add L0, ← Real.rpow_two]; congr 1; ring
    have z0 : 0 ≤ zz (y : Site) ^ α := Real.rpow_nonneg Y0.le _
    calc _ ≤ d * ((L : ℝ) ^ (4 + α) * (2 ^ |α| * (L : ℝ) ^ α * W) * (L : ℝ) ^ (-2 - 2 * α)) := by
          gcongr
          · exact Real.rpow_nonneg (L0.le.trans rL) _
          · exact zα.trans (mul_le_mul_of_nonneg_right Lα W0.le)
      _ = d * (2 ^ |α| * W) * ((L : ℝ) ^ (4 + α) * (L : ℝ) ^ α * (L : ℝ) ^ (-2 - 2 * α)) := by ring
      _ = _ := by rw [e]
  have Li : (L : ℝ)⁻¹ ≤ a := by rw [inv_le_comm₀ L0 a0, ← one_div]; exact L2
  calc _ ≤ ∑ x : half N, |ws a f x| * ((|c| + 1) * Om α x y) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (g1 x) (abs_nonneg _)
    _ ≤ M * ((L : ℝ) ^ 3)⁻¹ * ∑ x ∈ X, (|c| + 1) * Om α x y := sup_sum (Finset.filter_subset _ _) w1 (g := fun x => (|c| + 1) * Om α x y) fun x hx => mul_nonneg (by positivity) (O0 x hx)
    _ = M * ((L : ℝ) ^ 3)⁻¹ * (|c| + 1) * ∑ x ∈ X, Om α x y := by rw [← Finset.mul_sum]; ring
    _ ≤ M * ((L : ℝ) ^ 3)⁻¹ * (|c| + 1) * (d * (2 ^ |α| * W) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left S' (by positivity)
    _ = M * (|c| + 1) * (d * (2 ^ |α| * W)) * (L : ℝ)⁻¹ := by field_simp
    _ ≤ M * (|c| + 1) * (d * (2 ^ |α| * W)) * a := mul_le_mul_of_nonneg_left Li (by positivity)
    _ ≤ _ := by nlinarith

end FlatTriviality
