import FixedCoupling.RgFlB5
import FixedCoupling.RgStH7e
/-!
# Package F2, part 4: truncation and locality

* `flB_locK_line`, `flB_locV_line`: `K₊(X)` and `V₊(x)`, along affine families, depend only on the data in `X^{(4)}`, `B₀^{(4)}`. Hence the same for
  the derivative `flB_D` (`flB_locK_D`, `flB_locV_D`). No condition on the domain: `SpecT_locV`, `SpecT_locK` have none.
* `flB_tV`, `flB_tK`: the data replaced by other data off a set `Y` of sites. `flB_tr_Dat`: the pair stays in the domain, with `B + 1` in the place
  of `B`: the two norms in `‖K‖ = ‖K‖_ℓ + g^{9/4} ‖K‖_𝔥` have their suprema at different polymers, so the norm of the truncated activity is bounded by
  the SUM of the norms, not by their maximum.
* `flB_Bd`, `flB_Sz`: bounds of one function, and of the data in `Y`. `flB_tr_size`: the norm of the truncated data.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section loc
variable {E : st_Env}
theorem flB_locK_line (h9 : SpecT_locK) (hE : E.Ok) (γ : ℂ) {m n : ℕ} {V V' : E.Pot} {K K' : E.Act} {dV dV' : Fin m → E.Pot} {dK dK' : Fin n → E.Act}
    {X : Finset E.Bp} (hX : Conn E.Gp X) (hV : ∀ x ∈ norm_nbU (st_nb 4) X, V x = V' x) (hdV : ∀ i, ∀ x ∈ norm_nbU (st_nb 4) X, dV i x = dV' i x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → K Z = K' Z)
    (hdK : ∀ i, ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → dK i Z = dK' i Z) (φ : E.Fld) :
    st_line (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK = st_line (fun V K => st_oK E.w E.Γ γ V K X φ) V' K' dV' dK' := by
  funext z
  refine congrFun (h9 E hE γ _ _ _ _ X hX (fun x hx => ?_) fun Z hZ hs => ?_) φ
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hV x hx]; congr 1; exact sum_congr rfl fun i _ => by rw [hdV i x hx]
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hK Z hZ hs]; congr 1; exact sum_congr rfl fun i _ => by rw [hdK i Z hZ hs]
theorem flB_locV_line (h8 : SpecT_locV) (hE : E.Ok) (γ : ℂ) {m n : ℕ} {V V' : E.Pot} {K K' : E.Act} {dV dV' : Fin m → E.Pot} {dK dK' : Fin n → E.Act}
    {B₀ : E.Bp} (hV : ∀ x ∈ st_nb 4 B₀, V x = V' x) (hdV : ∀ i, ∀ x ∈ st_nb 4 B₀, dV i x = dV' i x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → K Z = K' Z)
    (hdK : ∀ i, ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → dK i Z = dK' i Z) {x : E.Site} (hx : x ∈ st_bl B₀) (S) :
    st_line (fun V K => st_oV E.w E.Γ γ V K x S) V K dV dK = st_line (fun V K => st_oV E.w E.Γ γ V K x S) V' K' dV' dK' := by
  funext z
  refine congrFun (h8 E hE γ _ _ _ _ B₀ (fun x hx => ?_) (fun Z hZ hs => ?_) x hx).2 S
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hV x hx]; congr 1; exact sum_congr rfl fun i _ => by rw [hdV i x hx]
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hK Z hZ hs]; congr 1; exact sum_congr rfl fun i _ => by rw [hdK i Z hZ hs]

/-- **F2.4 for `D K₊`.** -/
theorem flB_locK_D (h9 : SpecT_locK) (hE : E.Ok) (γ : ℂ) {V V' v v' : E.Pot} {K K' k k' : E.Act}
    {X : Finset E.Bp} (hX : Conn E.Gp X) (hV : ∀ x ∈ norm_nbU (st_nb 4) X, V x = V' x) (hv : ∀ x ∈ norm_nbU (st_nb 4) X, v x = v' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → K Z = K' Z)
    (hk : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → k Z = k' Z) (φ : E.Fld) :
    flB_D (fun V K => st_oK E.w E.Γ γ V K X φ) V K v k = flB_D (fun V K => st_oK E.w E.Γ γ V K X φ) V' K' v' k' := by
  unfold flB_D st_der
  rw [flB_locK_line h9 hE γ (dV := fun _ : Fin 1 => v) (dV' := fun _ => v') (dK := fun _ : Fin 0 => 0) (dK' := fun _ => 0) hX hV (fun _ => hv) hK (fun i => i.elim0) φ,
    flB_locK_line h9 hE γ (dV := fun _ : Fin 0 => 0) (dV' := fun _ => 0) (dK := fun _ : Fin 1 => k) (dK' := fun _ => k') hX hV (fun i => i.elim0) hK (fun _ => hk) φ]
/-- **F2.4 for `D V₊`.** -/
theorem flB_locV_D (h8 : SpecT_locV) (hE : E.Ok) (γ : ℂ) {V V' v v' : E.Pot} {K K' k k' : E.Act}
    {B₀ : E.Bp} (hV : ∀ x ∈ st_nb 4 B₀, V x = V' x) (hv : ∀ x ∈ st_nb 4 B₀, v x = v' x)
    (hK : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → K Z = K' Z)
    (hk : ∀ Z, Conn E.G Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → k Z = k' Z) {x : E.Site} (hx : x ∈ st_bl B₀) (S) :
    flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V K v k = flB_D (fun V K => st_oV E.w E.Γ γ V K x S) V' K' v' k' := by
  unfold flB_D st_der
  rw [flB_locV_line h8 hE γ (dV := fun _ : Fin 1 => v) (dV' := fun _ => v') (dK := fun _ : Fin 0 => 0) (dK' := fun _ => 0) hV (fun _ => hv) hK (fun i => i.elim0) hx S,
    flB_locV_line h8 hE γ (dV := fun _ : Fin 0 => 0) (dV' := fun _ => 0) (dK := fun _ : Fin 1 => k) (dK' := fun _ => k') hV (fun i => i.elim0) hK (fun _ => hk) hx S]
end loc

section trunc
variable {L N j : ℕ} [NeZero L]
open Classical in
/-- `V` on `Y`, `V'` elsewhere. -/
noncomputable def flB_tV (Y : Set (norm_Site 4 (L ^ N))) (V V' : st_Pot L N) : st_Pot L N := fun x => if x ∈ Y then V x else V' x
open Classical in
/-- `K` on the polymers in `Y`, `K'` elsewhere. -/
noncomputable def flB_tK (Y : Set (norm_Site 4 (L ^ N))) (K K' : st_Act L N j) : st_Act L N j :=
  fun Z => if (st_sites Z : Set (norm_Site 4 (L ^ N))) ⊆ Y then K Z else K' Z
variable {Y : Set (norm_Site 4 (L ^ N))}
theorem flB_tV_in (V V' : st_Pot L N) {x} (h : x ∈ Y) : flB_tV Y V V' x = V x := ite_eq_left h
theorem flB_tK_in (K K' : st_Act L N j) {Z} (h : (st_sites Z : Set (norm_Site 4 (L ^ N))) ⊆ Y) : flB_tK Y K K' Z = K Z := ite_eq_left h
theorem flB_tV_sub (V V' : st_Pot L N) : flB_tV Y V V' - V' = flB_tV Y (V - V') 0 := by
  funext x; simp only [flB_tV, Pi.sub_apply]; split_ifs <;> simp
theorem flB_tK_sub (K K' : st_Act L N j) : flB_tK Y K K' - K' = flB_tK Y (K - K') 0 := by
  funext x; simp only [flB_tK, Pi.sub_apply]; split_ifs <;> simp
theorem flB_tK_adm {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') : st_Adm (flB_tK Y K K') := by
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩ <;> unfold flB_tK <;> split_ifs
  · exact h.smooth X hX
  · exact h'.smooth X hX
  · exact h.even X hX
  · exact h'.even X hX
  · exact h.dep X hX
  · exact h'.dep X hX
theorem flB_tV_DB {g B B' Cp : ℝ} {V V' : st_Pot L N} (hB : B' ≤ B) (hg : 0 ≤ g) (hC : 0 ≤ Cp) (h : st_DB j g B Cp V) (h' : st_DB j g B' Cp V') :
    st_DB j g B Cp (flB_tV Y V V') := by
  have h' := stD_DB_mono hB hg hC h'
  refine ⟨fun x S => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x S a b c => ?_⟩ <;> unfold flB_tV <;> split_ifs
  · exact h.real x S
  · exact h'.real x S
  · exact h.u x
  · exact h'.u x
  · exact h.g_lo x
  · exact h'.g_lo x
  · exact h.g_hi x
  · exact h'.g_hi x
  · exact h.ν x
  · exact h'.ν x
  · exact h.grad x S a b c
  · exact h'.grad x S a b c

variable {q : st_Prm}
theorem flB_tK_nK (hρ : 0 < q.ρ) (a g : ℝ) (K K' : st_Act L N j) : st_nK q a g (flB_tK Y K K') ≤ st_nK q a g K + st_nK q a g K' := by
  have h1 : st_nl q a (flB_tK Y K K') ≤ st_nl q a K + st_nl q a K' := stH_nl_le hρ a _ _ fun X hX φ => by
    unfold flB_tK; split_ifs
    · exact (stH_nl_T hρ a K hX φ).trans (mul_le_mul_left le_self_add _)
    · exact (stH_nl_T hρ a K' hX φ).trans (mul_le_mul_left le_add_self _)
  have h2 : st_nh q a g (flB_tK Y K K') ≤ st_nh q a g K + st_nh q a g K' := stH_nh_le hρ a g _ _ fun X hX φ => by
    unfold flB_tK; split_ifs
    · exact (stH_nh_T hρ a g K hX φ).trans (mul_le_mul_left le_self_add _)
    · exact (stH_nh_T hρ a g K' hX φ).trans (mul_le_mul_left le_add_self _)
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans_eq ?_
  unfold st_nK; ring

/-- The bounds of a function by the weight and the regulators of `X`, with the constant `M` of the norm `‖·‖`. -/
def flB_Bd (q : st_Prm) (g M : ℝ) (X : Finset (st_Blk L N j)) (F : st_Fn L N) : Prop := ∀ φ,
  norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ ≤ ENNReal.ofReal (M * (st_A q 1 X * st_RG q X φ)) ∧
  norm_T (st_Ph q N j (st_h q.k₀ L j g)) F φ ≤ ENNReal.ofReal (g ^ (-(9 / 4) : ℝ) * M * (st_A q 1 X * st_RcG q g 1 X φ))
/-- The size of data in the set `Y`. -/
def flB_Sz (q : st_Prm) (g : ℝ) (Y : Set (norm_Site 4 (L ^ N))) (d n : ℝ) (v : st_Pot L N) (k : st_Act L N j) : Prop :=
  (∀ x ∈ Y, ∀ S, st_w L j (mom_l q.l₀ L j) S * ‖v x S‖ ≤ d) ∧
  ∀ Z, Conn (st_G L N j) Z → (st_sites Z : Set (norm_Site 4 (L ^ N))) ⊆ Y → flB_Bd q g n Z (k Z)

theorem flB_Bd_of (hρ : 0 < q.ρ) {g : ℝ} (hg : 0 < g) {K : st_Act L N j} {M : ℝ} (hM : 0 ≤ M) (h : st_nK q 1 g K ≤ ENNReal.ofReal M) {X}
    (hX : Conn (st_G L N j) X) : flB_Bd q g M X (K X) := fun φ => stH_nK_ge hρ hg hM h hX φ
theorem flB_Sz_of (hρ : 0 < q.ρ) {g : ℝ} (hg : 0 < g) {v : st_Pot L N} {K : st_Act L N j} {n : ℝ} (hn : 0 ≤ n) (h : st_nK q 1 g K ≤ ENNReal.ofReal n) (Y) :
    flB_Sz q g Y (st_nV j (mom_l q.l₀ L j) v) n v K :=
  ⟨fun x _ S => stD_coef j (mom_l q.l₀ L j).2 v x S, fun _ hZ _ => flB_Bd_of hρ hg hn h hZ⟩

theorem flB_tr_size (hρ : 0 < q.ρ) {g : ℝ} (hg : 0 < g) {d n : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) {v : st_Pot L N} {k : st_Act L N j} (h : flB_Sz q g Y d n v k) :
    st_nV j (mom_l q.l₀ L j) (flB_tV Y v 0) ≤ d ∧ st_nK q 1 g (flB_tK Y k 0) ≤ ENNReal.ofReal (2 * n) := by
  have z : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
  constructor
  · refine stD_nV_le (mom_l q.l₀ L j).2 hd fun x S => ?_
    unfold flB_tV; split_ifs with hx
    · exact h.1 x hx S
    · simpa using hd
  · rw [two_mul]
    refine stH_nK_le hρ hg hn hn (fun X hX φ => ?_) fun X hX φ => ?_ <;> unfold flB_tK <;> split_ifs with hs
    · exact (h.2 X hX hs φ).1
    · rw [show (0 : st_Act L N j) X = 0 from rfl, z]; exact zero_le
    · exact (h.2 X hX hs φ).2
    · rw [show (0 : st_Act L N j) X = 0 from rfl, z]; exact zero_le
end trunc

section dat
variable {E : st_Env}
/-- **F2.3.** The truncated pair is admissible for `B + 1`. -/
theorem flB_tr_Dat (hE : E.Ok) {γ : ℂ} {Vb V : E.Pot} {Kb K : E.Act} (H : E.Dat γ Vb Kb V K) (Y : Set E.Site) :
    ({ E with B := E.B + 1 } : st_Env).Dat γ Vb Kb (flB_tV Y V Vb) (flB_tK Y K Kb) where
  bg := H.bg
  V := stD_DB_mono (by linarith) hE.g0.le (by linarith [hE.Cp1]) (flB_tV_DB hE.B1 hE.g0.le (by linarith [hE.Cp1]) H.V H.bg.dom)
  adm := flB_tK_adm H.adm H.bg.adm
  bd := by
    have hB := hE.B1
    have hr := hE.r0
    have hg := hE.g0
    refine (flB_tK_nK hE.ρ0 1 E.g K Kb).trans ((add_le_add H.bd H.bg.small).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 + E.B) ^ 3 + 8 ≤ (1 + (E.B + 1)) ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ E.B - 1) (by linarith : 0 ≤ E.B + 1)]
    have h2 : 0 ≤ E.r * E.g ^ 3 := by positivity
    calc _ = ((1 + E.B) ^ 3 + 8) * (E.r * E.g ^ 3) := by ring
      _ ≤ (1 + (E.B + 1)) ^ 3 * (E.r * E.g ^ 3) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
end dat
end Rg
