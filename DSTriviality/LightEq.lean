module

public import DSTriviality.LightOp

/-!
# The equation of the comparison function on the lattice, integrated
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Light

variable {α : ℝ}

lemma avs_list (hα : -1 < α) (L : List (ℝ × (ℝ → ℝ))) (h : ∀ p ∈ L, ContinuousOn p.2 (Set.Icc (-1) 1)) :
    avs α (fun s => (L.map fun p => p.1 * p.2 s).sum) = (L.map fun p => p.1 * avs α p.2).sum ∧ ContinuousOn (fun s => (L.map fun p => p.1 * p.2 s).sum) (Set.Icc (-1) 1) := by
  induction L with
  | nil => exact ⟨by simp [avs], by simpa using continuousOn_const⟩
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨?_, (continuousOn_const.mul ha).add i2⟩
    have e := avs_add hα (g := fun s => a.1 * a.2 s) (continuousOn_const.mul ha) i2
    rw [e, avs_mul, i1]

/-- `avs` of `Q^(-q)`, and with the additional term. -/
noncomputable def PL (α q S w : ℝ) : ℝ := avs α (qp S w q)
noncomputable def EL (α q S w : ℝ) : ℝ := avs α (fun s => qp S w q s + w ^ 2 * (1 - s ^ 2) * qp S w (q + 2) s)

lemma I0_cont {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) : ContinuousOn (fun s => I0 α w q s (qp S w q s) (qp S w (q + 1) s)) (Set.Icc (-1) 1) := by
  have a := qp_cont h q
  have b := qp_cont h (q + 1)
  unfold I0
  exact (continuousOn_id.mul a).sub (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun s : ℝ => 1 - s ^ 2) _).mul b))

lemma I1_cont {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) : ContinuousOn (fun s => I1 α w q s (qp S w q s) (qp S w (q + 1) s)) (Set.Icc (-1) 1) := by
  have a := qp_cont h q
  have b := qp_cont h (q + 1)
  unfold I1
  exact ((by fun_prop : ContinuousOn (fun s : ℝ => s * (1 - s ^ 2)) _).mul a).sub (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun s : ℝ => (1 - s ^ 2) ^ 2) _).mul b))

lemma I0_zero (hα : -1 < α) {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) : avs α (fun s => I0 α w q s (qp S w q s) (qp S w (q + 1) s)) = 0 := by
  have i := avs_ibp hα h q 0
  have a := qp_cont h q
  have b := qp_cont h (q + 1)
  have l := (avs_list hα [(1, fun s => s * qp S w q s), (-(w * q / (α + 1)), fun s => (1 - s ^ 2) * qp S w (q + 1) s)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨continuousOn_id.mul a, (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s ^ 2) _).mul b⟩)).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at l
  simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_zero, add_zero] at i
  rw [i] at l
  refine Eq.trans (avs_congr fun s _ => ?_) (l.trans ?_)
  · unfold I0; ring
  · ring

lemma I1_zero (hα : -1 < α) {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) : avs α (fun s => I1 α w q s (qp S w q s) (qp S w (q + 1) s)) = 0 := by
  have i := avs_ibp hα h q 1
  have a := qp_cont h q
  have b := qp_cont h (q + 1)
  have l := (avs_list hα [(1, fun s => s * (1 - s ^ 2) * qp S w q s), (-(w * q / (α + 2)), fun s => (1 - s ^ 2) ^ 2 * qp S w (q + 1) s)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(by fun_prop : ContinuousOn (fun s : ℝ => s * (1 - s ^ 2)) _).mul a, (by fun_prop : ContinuousOn (fun s : ℝ => (1 - s ^ 2) ^ 2) _).mul b⟩)).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at l
  simp only [pow_one, Nat.cast_one, one_add_one_eq_two, show α + 1 + 1 = α + 2 by ring] at i
  rw [i] at l
  refine Eq.trans (avs_congr fun s _ => ?_) (l.trans ?_)
  · unfold I1; ring
  · ring

/-- **The equation on the lattice.** -/
lemma FL_op {p κ : ℝ} (hα : -(1 / 2) < α) (hp : 0 < p) (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ) (a : Fin 3 → ℝ) (z r rp rm : ℝ), 2 ≤ b → 1 ≤ z → 0 ≤ r → Rat α κ rp rm z →
    |dop (FL α p) rp rm b a z r - (4 * (p - 1 - α) * FL α (p + 1) (Sz (∑ i, a i ^ 2) z r b) (z * r) - 4 * b * FL α (p + 2) (Sz (∑ i, a i ^ 2) z r b) (z * r))|
      ≤ C * (EL α (p + 2) (Sz (∑ i, a i ^ 2) z r b) (z * r) + (z ^ 2)⁻¹ * PL α (p + 1) (Sz (∑ i, a i ^ 2) z r b) (z * r)) := by
  have α1 : -1 < α := by linarith
  obtain ⟨C, C0, hC⟩ := op_pt hα hp hκ
  refine ⟨C, C0, fun b a z r rp rm hb hz hr hR => ?_⟩
  set ρ := ∑ i, a i ^ 2 with hρ
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b0 : 0 < b := by linarith
  set S := Sz ρ z r b with hS
  set w := z * r with hw
  have h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s := fun s hs => Sz_pos ρ0 b0 hs
  have cz : ∀ (z' : ℝ) q, ContinuousOn (jd α q (Sz ρ z' r b) (z' * r)) (Set.Icc (-1) 1) := fun z' q => jd_cont fun s hs => Sz_pos ρ0 b0 hs
  have cp : ∀ i, ContinuousOn (jd α p (Sz (ρ + 2 * a i + 1) z r b) w) (Set.Icc (-1) 1) := fun i => jd_cont fun s hs => Sz_pos (by nlinarith [rho_nn a i, sq_nonneg (a i + 1)]) b0 hs
  have cm : ∀ i, ContinuousOn (jd α p (Sz (ρ - 2 * a i + 1) z r b) w) (Set.Icc (-1) 1) := fun i => jd_cont fun s hs => Sz_pos (by nlinarith [rho_nn a i, sq_nonneg (a i - 1)]) b0 hs
  have q0 := I0_cont (α := α) h
  have q1 := I1_cont (α := α) h
  have i1 := I0_zero α1 h (p + 1)
  have i2 := I0_zero α1 h (p + 2)
  have i3 := I0_zero α1 h (p + 3)
  have i4 := I1_zero α1 h (p + 3)
  have q01 := q0 (p + 1); have q02 := q0 (p + 2); have q03 := q0 (p + 3); have q13 := q1 (p + 3)
  rw [show p + 1 + 1 = p + 2 by ring] at i1 q01
  rw [show p + 2 + 1 = p + 3 by ring] at i2 q02
  rw [show p + 3 + 1 = p + 4 by ring] at i3 i4 q03 q13
  have l := avs_list α1 [(rp, jd α p (Sz ρ (z + 1) r b) ((z + 1) * r)), (rm, jd α p (Sz ρ (z - 1) r b) ((z - 1) * r)), (-(rp + rm + 6), jd α p S w),
    (1, jd α p (Sz (ρ + 2 * a 0 + 1) z r b) w), (1, jd α p (Sz (ρ + 2 * a 1 + 1) z r b) w), (1, jd α p (Sz (ρ + 2 * a 2 + 1) z r b) w),
    (1, jd α p (Sz (ρ - 2 * a 0 + 1) z r b) w), (1, jd α p (Sz (ρ - 2 * a 1 + 1) z r b) w), (1, jd α p (Sz (ρ - 2 * a 2 + 1) z r b) w),
    (-(2 * p * Ap α p * r * (rp - rm)), fun s => I0 α w (p + 1) s (qp S w (p + 1) s) (qp S w (p + 2) s)),
    ((rp - rm) / 6 * (Ap α p * p * (p + 1) * (12 - 8 * (p + 2)) * r), fun s => I0 α w (p + 2) s (qp S w (p + 2) s) (qp S w (p + 3) s)),
    ((rp - rm) / 6 * (8 * Ap α p * p * (p + 1) * (p + 2) * r * (ρ + b)), fun s => I0 α w (p + 3) s (qp S w (p + 3) s) (qp S w (p + 4) s)),
    (-(4 * (α + 2) * (p + 2) * z * r ^ 3 * Bp p) + (rp - rm) / 6 * ((8 * Ap α p * p * (p + 1) * (p + 2) - 12 * (p + 2) * Bp p) * r ^ 3), fun s => I1 α w (p + 3) s (qp S w (p + 3) s) (qp S w (p + 4) s)),
    (-(4 * (p - 1 - α)), jd α (p + 1) S w), (4 * b, jd α (p + 2) S w)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨cz _ _, cz _ _, cz _ _, cp 0, cp 1, cp 2, cm 0, cm 1, cm 2, q01, q02, q03, q13, cz _ _, cz _ _⟩)
  have cq1 := qp_cont h (p + 1)
  have cq2 := qp_cont h (p + 2)
  have cq4 := qp_cont h (p + 4)
  have cE : ContinuousOn (fun s => qp S w (p + 2) s + w ^ 2 * (1 - s ^ 2) * qp S w (p + 4) s) (Set.Icc (-1) 1) := cq2.add ((by fun_prop : ContinuousOn (fun s : ℝ => w ^ 2 * (1 - s ^ 2)) _).mul cq4)
  have maj : C * (EL α (p + 2) S w + (z ^ 2)⁻¹ * PL α (p + 1) S w) = avs α (fun s => C * (qp S w (p + 2) s + w ^ 2 * (1 - s ^ 2) * qp S w (p + 4) s + (z ^ 2)⁻¹ * qp S w (p + 1) s)) := by
    have e := avs_add α1 (h := fun s => (z ^ 2)⁻¹ * qp S w (p + 1) s) cE (continuousOn_const.mul cq1)
    rw [avs_mul, e, avs_mul]; unfold EL PL; rw [show p + 2 + 2 = p + 4 by ring]
  rw [maj]
  have lhs : dop (FL α p) rp rm b a z r - (4 * (p - 1 - α) * FL α (p + 1) S w - 4 * b * FL α (p + 2) S w)
      = avs α (fun s => dop (fun S w => jd α p S w s) rp rm b a z r + uu α p rp rm b ρ z r S w s - (4 * (p - 1 - α) * jd α (p + 1) S w s - 4 * b * jd α (p + 2) S w s)) := by
    have l1 := l.1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at l1
    rw [i1, i2, i3, i4] at l1
    refine Eq.trans ?_ (Eq.trans l1.symm (avs_congr fun s _ => ?_))
    · unfold dop FL
      rw [← hρ, Fin.sum_univ_three]; ring
    · unfold dop uu
      rw [← hρ, Fin.sum_univ_three]; ring
  rw [lhs]
  refine avs_abs α1 (l.2.congr fun s _ => ?_) (continuousOn_const.mul (cE.add (continuousOn_const.mul cq1))) fun s hs => hC b a z r rp rm s hb hz hr hR hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold dop uu
  rw [← hρ, Fin.sum_univ_three]; ring

end Light
