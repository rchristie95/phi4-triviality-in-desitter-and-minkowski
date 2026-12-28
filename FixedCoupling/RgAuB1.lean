import FixedCoupling.RgBxS12
/-! Audit, part 1: box expectations of products of linear functionals converge along ALL cubes to the integral
in every state of the project.  In particular the states of the project are the limit of boxes. -/
open MeasureTheory Filter Topology FlatTriviality
namespace RgAu
open Rg DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

section dom
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- `X ± x` have non-negative coefficients. -/
def Dom (X x : (ι → ℝ) → ℝ) : Prop := Pos (fun φ => X φ + x φ) ∧ Pos fun φ => X φ - x φ

lemma Dom.add {X x Y y : (ι → ℝ) → ℝ} (h : Dom X x) (k : Dom Y y) : Dom (fun φ => X φ + Y φ) fun φ => x φ + y φ := by
  constructor
  · convert h.1.add k.1 using 2; ring
  · convert h.2.add k.2 using 2; ring

lemma Dom.mul {X x Y y : (ι → ℝ) → ℝ} (h : Dom X x) (k : Dom Y y) : Dom (fun φ => X φ * Y φ) fun φ => x φ * y φ := by
  have c : (0 : ℝ) ≤ 1 / 2 := by norm_num
  constructor
  · convert (Pos.const c).mul ((h.1.mul k.1).add (h.2.mul k.2)) using 2; ring
  · convert (Pos.const c).mul ((h.1.mul k.2).add (h.2.mul k.1)) using 2; ring

lemma dom_lin {H h : ι → ℝ} (k : ∀ x, |h x| ≤ H x) : Dom (fun φ => lin H φ) (fun φ => lin h φ) := by
  have := pos_pm k 1
  simpa only [pow_one, Dom] using this

lemma tame_sub {X x : (ι → ℝ) → ℝ} (tX : Tame X) (tx : Tame x) : Tame fun φ => X φ - x φ := by
  simpa only [sub_eq_add_neg, neg_one_mul] using tX.add ((Tame.const (-1)).mul tx)

variable {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i)
include hl
lemma Dom.avg_le {J J' : Matrix ι ι ℝ} (h0 : EntryNonneg J') (hJ : ∀ x y, J' x y ≤ J x y) {X x : (ι → ℝ) → ℝ} (h : Dom X x) (tX : Tame X) (tx : Tame x) :
    |avg lam b J x - avg lam b J' x| ≤ avg lam b J X - avg lam b J' X := by
  have a := gks_mono (b := b) hl h0 hJ h.1 (tX.add tx)
  have c := gks_mono (b := b) hl h0 hJ h.2 (tame_sub tX tx)
  rw [avg_add' hl _ tX tx, avg_add' hl _ tX tx] at a
  rw [avg_sub' hl _ tX tx, avg_sub' hl _ tX tx] at c
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma Dom.avg_abs {J : Matrix ι ι ℝ} (h0 : EntryNonneg J) {X x : (ι → ℝ) → ℝ} (h : Dom X x) (tX : Tame X) (tx : Tame x) :
    |avg lam b J x| ≤ avg lam b J X := by
  have a := griffiths (b := b) hl h0 h.1 (tX.add tx)
  have c := griffiths (b := b) hl h0 h.2 (tame_sub tX tx)
  rw [avg_add' hl _ tX tx] at a
  rw [avg_sub' hl _ tX tx] at c
  exact abs_le.2 ⟨by linarith, by linarith⟩
omit hl

lemma dom_prod {α : Type*} (s : Finset α) {H : ι → ℝ} {h : α → ι → ℝ} (k : ∀ i x, |h i x| ≤ H x) : Dom (fun φ => ∏ _i ∈ s, lin H φ) fun φ => ∏ i ∈ s, lin (h i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨.const (by norm_num), .const (by norm_num)⟩
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (dom_lin (k a)).mul ih

lemma lin_sub (h k φ : ι → ℝ) : lin (fun x => h x - k x) φ = lin h φ - lin k φ := by
  unfold lin; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Telescoping. -/
lemma dom_tel {α : Type*} (s : Finset α) {H H' : ι → ℝ} {h h' : α → ι → ℝ} (k' : ∀ i x, |h' i x| ≤ H' x) (k : ∀ i x, |h i x| ≤ H x) (d : ∀ i x, |h' i x - h i x| ≤ H' x - H x) :
    Dom (fun φ => ∏ _i ∈ s, lin H' φ - ∏ _i ∈ s, lin H φ) fun φ => ∏ i ∈ s, lin (h' i) φ - ∏ i ∈ s, lin (h i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact ⟨by simpa using Pos.const le_rfl, by simpa using Pos.const le_rfl⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have q := ((dom_lin (k' a)).mul ih).add ((dom_lin (d a)).mul (dom_prod s k))
    simp only [lin_sub] at q
    unfold Dom at q ⊢
    refine ⟨?_, ?_⟩
    · convert q.1 using 2; ring
    · convert q.2 using 2; ring
end dom

section vol
variable {l b a t : ℝ}
/-- The box average. -/
noncomputable def bE (l b a t : ℝ) (n : ℕ) (p : (zb n → ℝ) → ℝ) : ℝ := avg (fun _ => l) (fun _ => 2 * b) (bx_KL a t (zb n)) p
noncomputable def bF (l b a t : ℝ) (n R : ℕ) {m : ℕ} (g : Fin m → Z4 → ℝ) : ℝ := bE l b a t n fun φ => ∏ i, lin (fun x : zb n => bxS_tr R (g i) x) φ

open Classical in
noncomputable def cutc (n R : ℕ) (f : Z4 → ℝ) (x : Z4) : ℝ := if x ∈ zb n then bxS_tr R f x else 0
lemma cut_lin {n n2 : ℕ} (R : ℕ) (f : Z4 → ℝ) (e : zb n ↪ zb n2) (he : ∀ x, (e x : Z4) = x) (re : ∀ i : zb n2, i ∈ Set.range e ↔ (i : Z4) ∈ zb n) (φ : zb n2 → ℝ) :
    lin (fun x : zb n => bxS_tr R f x) (fun x => φ (e x)) = lin (fun x : zb n2 => cutc n R f x) φ := by
  classical
  unfold lin
  rw [bxS_sum e fun x : zb n2 => cutc n R f x * φ x]
  have z : ∑ i : {i // i ∉ Set.range e}, cutc n R f (i.1 : Z4) * φ i.1 = 0 := Finset.sum_eq_zero fun i _ => by
    have := (re i.1).not.1 i.2
    unfold cutc; rw [ite_eq_right this, zero_mul]
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun x _ => by unfold cutc; rw [he, ite_eq_left x.2]
set_option maxHeartbeats 1000000 in
/-- **Change of the box and of the cut-off**: dominated by the change for the majorant. -/
theorem vol (hl : 0 < l) (t0 : 0 ≤ t) {n n' R R' : ℕ} (hn : n ≤ n') (hR : R ≤ R') {m : ℕ} {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) {g : Fin m → Z4 → ℝ} (hg : ∀ i x, |g i x| ≤ w x) :
    |bF l b a t n' R' g - bF l b a t n R g| ≤ bF l b a t n' R' (fun _ : Fin m => w) - bF l b a t n R fun _ : Fin m => w := by
  classical
  have sub : zb n ⊆ zb n' := fun x hx => mem_zb.2 ((mem_zb.1 hx).trans hn)
  let e : zb n ↪ zb n' := ⟨fun x => ⟨x, sub x.2⟩, fun x y h => Subtype.ext (by simpa using h)⟩
  have re : ∀ i : zb n', i ∈ Set.range e ↔ (i : Z4) ∈ zb n := fun i => ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact x.2, fun h => ⟨⟨i, h⟩, rfl⟩⟩
  set K := bx_KL a t (zb n') with hK
  have K0 : EntryNonneg K := bxS_KL_nn t0
  set J : Matrix (zb n') (zb n') ℝ := Matrix.of fun x y => if (x : Z4) ∈ zb n ∧ (y : Z4) ∈ zb n then K x y else 0 with hJ
  have J0 : EntryNonneg J := fun x y => by rw [hJ, Matrix.of_apply]; split_ifs; exacts [K0 x y, le_rfl]
  have JK : ∀ x y, J x y ≤ K x y := fun x y => by rw [hJ, Matrix.of_apply]; split_ifs; exacts [le_rfl, K0 x y]
  -- the cut functions on the large box
  let c : (Z4 → ℝ) → zb n' → ℝ := fun f x => cutc n R f x
  have em : ∀ f : Fin m → Z4 → ℝ, bF l b a t n R f = avg (fun _ => l) (fun _ => 2 * b) J fun φ => ∏ i, lin (c (f i)) φ := fun f => by
    have q := bxS_embed e (lam := fun _ : zb n' => l) (b := fun _ => 2 * b) (fun _ => hl) (K := J) (fun x i hi => by
      have := (re i).not.1 hi
      simp [hJ, this]) fun ψ => ∏ i, lin (fun x : zb n => bxS_tr R (f i) x) ψ
    unfold bF bE
    refine Eq.trans ?_ (q.symm.trans ?_)
    · congr 1; ext x y
      rw [Matrix.of_apply, hJ, Matrix.of_apply, ite_eq_left ⟨x.2, y.2⟩]; rfl
    · congr 1; ext φ
      exact Finset.prod_congr rfl fun i _ => cut_lin R (f i) e (fun _ => rfl) re φ
  rw [em g, em fun _ => w]
  have L : ∀ _ : zb n', 0 < l := fun _ => hl
  have k' : ∀ i (x : zb n'), |bxS_tr R' (g i) x| ≤ bxS_tr R' w x := fun i x => by unfold bxS_tr; split_ifs; exacts [by simp, hg i x]
  have k : ∀ i (x : zb n'), |c (g i) x| ≤ c w x := fun i x => by simp only [c]; unfold cutc bxS_tr; split_ifs; exacts [by simp, hg i x, by simp]
  have d : ∀ i (x : zb n'), |bxS_tr R' (g i) x - c (g i) x| ≤ bxS_tr R' w x - c w x := fun i x => by
    simp only [c]; unfold cutc bxS_tr
    have := hg i x
    split_ifs <;> first | omega | simpa using this | simp
  have T := dom_tel Finset.univ k' k d
  have P := dom_prod (Finset.univ : Finset (Fin m)) k
  have tp : ∀ f : Fin m → zb n' → ℝ, Tame fun φ => ∏ i, lin (f i) φ := fun f => bx_tame_prod _ f
  have a1 := T.avg_abs L (b := fun _ => 2 * b) K0 (tame_sub (tp fun _ => _) (tp fun _ => _)) (tame_sub (tp _) (tp _))
  have a2 := P.avg_le L (b := fun _ => 2 * b) J0 JK (tp fun _ => _) (tp _)
  rw [avg_sub' L _ (tp _) (tp _), avg_sub' L _ (tp fun _ => _) (tp fun _ => _)] at a1
  unfold bF bE
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

variable {σ : ProbabilityMeasure (Site → ℝ)}

lemma bF_self (n R : ℕ) (h : n ≤ R) {m : ℕ} (g : Fin m → Z4 → ℝ) : bF l b a t n R g = bE l b a t n fun φ => ∏ i, lin (fun x : zb n => g i x) φ := by
  unfold bF; congr 1; ext φ
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1; ext x
  unfold bxS_tr
  exact ite_eq_right (not_lt.2 ((mem_zb.1 x.2).trans h))

/-- **Along all cubes** the box expectations converge to the integral in the state. -/
theorem box_lim (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) {m : ℕ} {g : Fin m → Z4 → ℝ} (hg : ∀ i x, |g i x| ≤ bxS_w a x) :
    Tendsto (fun n => bE l b a t n fun φ => ∏ i, lin (fun x : zb n => g i x) φ) atTop (𝓝 (∫ φ : Site → ℝ, ∏ i, ∑' x, g i x * φ x ∂(σ : Measure (Site → ℝ)))) := by
  obtain ⟨M, hM, L⟩ := bxS_loc_lim hl t0 h
  have w0 := bxS_w_nn a0
  set W : Fin m → Z4 → ℝ := fun _ => bxS_w a with hW
  have hWw : ∀ i x, |W i x| ≤ bxS_w a x := fun i x => (abs_of_nonneg (w0 x)).le
  have RW := bxS_R_lim hl a0 a1 t0 h hWw
  have Rg := bxS_R_lim hl a0 a1 t0 h hg
  set I := ∫ φ : Site → ℝ, ∏ i, ∑' x, W i x * φ x ∂(σ : Measure (Site → ℝ))
  set G := ∫ φ : Site → ℝ, ∏ i, ∑' x, g i x * φ x ∂(σ : Measure (Site → ℝ))
  -- monotone
  have mo : ∀ {n n' R R' : ℕ}, n ≤ n' → R ≤ R' → bF l b a t n R W ≤ bF l b a t n' R' W := fun hn hR => by
    have := (abs_nonneg _).trans (vol (b := b) (a := a) hl t0 hn hR w0 hWw)
    linarith
  have lW : ∀ R, Tendsto (fun j => bF l b a t (M j) R W) atTop (𝓝 (∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R, W i x * φ x ∂(σ : Measure (Site → ℝ)))) := fun R => (L m W R).2
  have lg : ∀ R, Tendsto (fun j => bF l b a t (M j) R g) atTop (𝓝 (∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R, g i x * φ x ∂(σ : Measure (Site → ℝ)))) := fun R => (L m g R).2
  have mI : Monotone fun R => ∫ φ : Site → ℝ, ∏ i, ∑ x ∈ zb R, W i x * φ x ∂(σ : Measure (Site → ℝ)) := fun R R' hR =>
    le_of_tendsto_of_tendsto' (lW R) (lW R') fun j => mo le_rfl hR
  have up : ∀ n R, bF l b a t n R W ≤ I := fun n R =>
    (ge_of_tendsto (lW R) ((hM.eventually (eventually_ge_atTop n)).mono fun j hj => mo hj le_rfl)).trans (mI.ge_of_tendsto RW R)
  rw [Metric.tendsto_atTop]
  intro ε e0
  obtain ⟨R, hR1, hR2⟩ := ((RW.eventually (lt_mem_nhds (show I - ε / 4 < I by linarith))).and (Metric.tendsto_nhds.1 Rg (ε / 4) (by positivity))).exists
  obtain ⟨j, hj1, hj2⟩ := (((lW R).eventually (lt_mem_nhds hR1)).and (Metric.tendsto_nhds.1 (lg R) (ε / 4) (by positivity))).exists
  refine ⟨max (M j) R, fun n hn => ?_⟩
  have v := vol (b := b) (a := a) hl t0 ((le_max_left (M j) R).trans hn) ((le_max_right (M j) R).trans hn) w0 hg
  rw [← bF_self n n le_rfl]
  have := up n n
  rw [Real.dist_eq, abs_lt] at hR2 hj2 ⊢
  rw [abs_le] at v
  constructor <;> linarith [v.1, v.2, hR2.1, hR2.2, hj2.1, hj2.2]
end vol
end RgAu
