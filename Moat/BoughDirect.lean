module

public import Moat.BoughFees
public import Moat.BoughTraces
public import Moat.BoughRemainder
public import Moat.FourBillResult

/-! # Lifting the lattice auxiliary mass to the symmetric physical quartet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable [NeZero L] {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑺" => Duet.tip L
local notation "𝑻" => SplitLeg.cut 𝑺 𝑯 T
local notation "𝑼" => SplitLeg.first 𝒂 𝑻
local notation "𝑴" => TripleSquare.weight 𝑺 (Tiles.mass 𝒘) T
local notation "𝑩" => FarSplit.limit 𝒓 𝜺 (y^2) U
local notation "𝒃" => (𝒘^3*y^10)
local notation "𝒎" => (𝒘^3*y^20)
local notation "𝒍" => (𝒘^3/y^40)
local notation "𝑱" => (𝒘^3/y^8)

open FourLeg Graft
namespace Room
variable (m : Room s L R β Z)
include m

theorem direct (ht : Pollen.active 𝑺 𝒂 T) (hf : Duet.Full 𝑺 T)
    (hm : 𝑴 ≤ M*𝑬) (hy : M ≤ y)
    (hn : Duet.second T ≤ 6*M/𝒂*(𝒕^2*𝒘)) (hk : Duet.expense 𝑺 f T ≤ y^6*𝑬) :
    ∃ A : Array4 L ℂ, Quartet.symmetric A ∧ ∀ p : Site L,
      cube (A p)/6 ≤ 𝒕^2*(𝒘/y^20) ∧
      cube (stencil A p)/6 ≤ 𝑴 + (2560*M+1)/y*𝑬 ∧
      cube (stencil (stencil A) p)/6 ≤ 𝑬/y ∧
      square (A p p + (2*Duet.tone 𝑺 𝒕 p) • Duet.three 𝑺 T p) ≤ 8*𝒕^2*𝑱 := by
  have ha := (threshold s).pos
  have hu := (high s).pos
  obtain ⟨_,hb,hv⟩ := SplitLeg.budget m.box ha hu (deep s) (distance s)
    (short s) ht hf 𝒘
  have hw : 𝒘^2 * FarSplit.budget 𝑼 ≤ 𝑴 := (FarSplit.scaled ..).le.trans hb
  have hd := raw s hw (hm.trans (mul_le_mul_of_nonneg_right hy (core s).pos.le))
  have hi := sharp s hw hm
  have hq : Duet.second 𝑼 ≤ 𝒎 := by
    linarith only [hv,portion s hn hy,Slice.second_pos 𝑼]
  have hg := remainder s hf hk
  obtain ⟨A,hA,hp⟩ := FourBill.result m.window m.grid (cut_rate s.one)
    (room s m.timing) (minimum s) ((spread s).lt (s.unit.div (s.C 2))) m.box hu
    m.thick (tip s).pos ((tip s).le s.unit) (tip_span s) (lower s)
    (tax s).pos ha (deep s) (distance s) (short s) ht hf 𝒕
  have he : 𝒕^2*𝑱 ≤ 𝑬/y :=
    (((tone s).pow 2).mul ((s.width.pow 3).div (s.log_base.pow 8))).le
      ((core s).div s.log_base)
  refine ⟨A,hA,fun p => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_left (m.size hd hq) (sq_nonneg _)),
    (h₂.trans (mul_le_mul_of_nonneg_left (m.velocity hd hq) (sq_nonneg _))).trans ?_,
    h₃.trans ((mul_le_mul_of_nonneg_left (m.curvature hd hq) (sq_nonneg _)).trans he),
    h₄.trans (mul_le_mul_of_nonneg_left (m.contact hd hq hg) (by positivity))⟩
  rw [mul_add]
  exact (add_le_add hi he).trans_eq (by ring)

end Room

end Bough
end Moat
