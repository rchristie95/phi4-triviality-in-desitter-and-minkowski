import FixedCoupling.RgStSpecU
/-!
# Package 6: the maps as identities; regularity, locality, symmetry (Steps 1 and 8)
Proved already: the sixth map, `st_repair` (RgStDef5).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- 6a. Maps 1 and 2 do not change the partition function. -/
def Spec6a : Prop := ∀ E : st_Env, E.Ok → ∀ (V : E.Pot) (K : E.Act), circ E.G (st_I E.w V) K univ = circ E.G (st_I E.w (st_Vh E.w V K)) (st_K2 E.w V K) univ
/-- 6b. **Reblocking identity**: Map 3 for arbitrary `Ĩ`, `Î`, `K`. -/
def Spec6b : Prop := ∀ E : st_Env, E.Ok → ∀ (It Ih : E.Bk → E.Fn) (k : E.Act),
    (∀ b, st_Reg (Ih b) (st_nb 15 b)) → st_Adm k →
    (∀ (φ : E.Fld) (Y W : Finset E.Bk), W ⊆ Y → Integrable (fun ζ =>
      (∏ b ∈ Y \ W, (Ih b (φ + WithLp.ofLp ζ) - It b φ)) * ext E.G k W (φ + WithLp.ofLp ζ)) (st_P E.Γ)) →
    st_E E.Γ (circ E.G Ih k univ) = circ E.Gp (fun B => ∏ b ∈ st_pre {B}, It b) (st_M3 E.Γ It Ih k) univ
/-- 6c. `∑_{X ∋ B small} ϖ_B(X) = 0`, by the finite range. -/
def Spec6c : Prop := ∀ E : st_Env, E.Ok → ∀ (A : E.Pot) (B : E.Bp),
    ∑ X : Finset E.Bp, (open Classical in if Small E.Gp X ∧ B ∈ X then st_vpi E.Γ A B X else 0) = 0
/-- 6d. Maps 4 and 5 do not change the partition function. -/
def Spec6d : Prop := ∀ E : st_Env, E.Ok → ∀ (A : E.Pot) (k : E.Act),
    circ E.Gp (E.fItB A) (E.f3 A k) univ = circ E.Gp (st_I (E.w + E.Γ) (E.fU A)) (E.f5 A k) univ
/-- 6e. `K⁽²⁾` is an activity; `K⁽²⁾ = 0` for `K = 0`. -/
def Spec6e : Prop := ∀ E : st_Env, E.Ok → ∀ (V : E.Pot) (K : E.Act), st_Adm K → st_Adm (st_K2 E.w V K) ∧
    ∀ X, Conn E.G X → st_K2 E.w V (0 : E.Act) X = 0
/-- 6f. `Ĩ`, `I⁺`, `ϖ`, `D`, `δI` are smooth, even and local at scale `j+1`. -/
def Spec6f : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (A : E.Pot) (B : E.Bp), (∀ b ∈ st_pre {B}, st_Reg (E.fIt A b) (st_nb 15 B)) ∧
    st_Reg (E.fItB A B) (st_nb 15 B) ∧ st_Reg (st_I (E.w + E.Γ) (E.fU A) B) (st_nb 15 B) ∧ st_Reg (E.fD γ A B) (st_nb 15 B) ∧
    (∀ X, st_Reg (st_vpi E.Γ A B X) (st_nb 15 B)) ∧ ∀ b : E.Bk, st_Reg (st_I E.w A b) (st_nb 15 b) ∧
    ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => E.dI A b p.1 p.2)
/-- 6g. If the terms of Map 3 are smooth AND their integrals converge, then all outputs are activities. (Without convergence the sum over `W` and
the integral do not commute, and the statement is false.) -/
def Spec6g : Prop := ∀ E : st_Env, E.Ok → ∀ (γ : ℂ) (A : E.Pot) (k : E.Act), st_Adm k →
    (∀ X Y W, Conn E.Gp X → Y.image st_up = X → W ⊆ Y → ContDiff ℝ ∞ (E.m3 A k X Y W) ∧
      ∀ φ, Integrable (fun ζ => (∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ)) (st_P E.Γ)) →
    st_Adm (E.f3 A k) ∧ st_Adm (E.f4 A k) ∧ st_Adm (E.f5 A k) ∧ st_Adm (E.fKt γ A k) ∧ st_Adm (E.fp γ A k)
/-- 6s. **Equivariance**: a symmetry that preserves the blocks of scale `i` acts as an automorphism `τ` of the graph of blocks, compatible with
images of polymers, neighbourhoods and closure. The algebra half (naturality of `comps`, `circ`, `Rp` under `τ` and a ring homomorphism) is PROVED
in RgStShare: `st_circ_equiv`, `st_Rp_equiv`, `st_circ_map`, `st_Rp_map`. For 6h, `SpecT_sym`, `SpecT_bg`. -/
def Spec6s : Prop := ∀ E : st_Env, E.Ok → ∀ T : sY_Sym 4,
    (∀ i ≤ E.j + 1, st_pres E.L E.N i T → ∃ τ : Equiv.Perm (st_Blk E.L E.N i), (∀ x : E.Site, st_bk i (st_act T x) = τ (st_bk i x)) ∧
      (∀ a b, (st_G E.L E.N i).Adj (τ a) (τ b) ↔ (st_G E.L E.N i).Adj a b) ∧ (∀ X : Finset (st_Blk E.L E.N i), st_actX T X = X.image τ) ∧
      ∀ k ≤ 16, ∀ (b : st_Blk E.L E.N i) (x : E.Site), st_act T x ∈ st_nb k (τ b) ↔ x ∈ st_nb k b) ∧
    ∀ (τ : Equiv.Perm E.Bk) (τ' : Equiv.Perm E.Bp), (∀ x : E.Site, st_bk E.j (st_act T x) = τ (st_bk E.j x)) →
      (∀ x : E.Site, st_bk (E.j + 1) (st_act T x) = τ' (st_bk (E.j + 1) x)) → ∀ b, st_up (τ b) = τ' (st_up b)
/-- 6h. Symmetry of the potentials: `W`, `P`, `Q`, `U`, `E₊θV`. -/
def Spec6h : Prop := ∀ E : st_Env, E.Ok → ∀ T : sY_Sym 4, st_pres E.L E.N E.j T → ∀ (V V' : E.Pot) (K K' : E.Act),
    st_Adm K → st_Adm K' → st_SymV T V V' → st_SymK T K K' →
    (∀ x φ, st_W E.w V' (st_act T x) φ = st_W E.w V x (fun y => φ (st_act T y))) ∧
    (∀ x φ, st_W (E.w + E.Γ) V' (st_act T x) φ = st_W (E.w + E.Γ) V x (fun y => φ (st_act T y))) ∧
    st_SymV T (st_PP E.w E.Γ V) (st_PP E.w E.Γ V') ∧ st_SymV T (st_EV E.Γ V) (st_EV E.Γ V') ∧
    st_SymV T (st_Q E.w V K) (st_Q E.w V' K') ∧ st_SymV T (st_gN (1 : ℂ) : E.Pot) (st_gN 1) ∧ st_SymK T (st_K2 E.w V K) (st_K2 E.w V' K')
-- `SpecT_int`, `SpecT_adm`, `SpecT_exact` are PROVED from specs in RgStSpec9.
-- `SpecT_locV`, `SpecT_locK`, `SpecT_sym`, `SpecT_bg` are also proved in this package.
end Rg
