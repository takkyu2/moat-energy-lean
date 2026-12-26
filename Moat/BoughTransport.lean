module

public import Moat.BoughApply

/-! # Transferring the complete auxiliary objective to the many-body energy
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
variable {D G H J v k : ℝ}
local notation "𝑨" => (x^1190)
local notation "𝑶" => (Duet.overhead L 𝑨)
local notation "𝑸" => (x^1999)
local notation "𝒆" => (x^2006)
local notation "𝑰" => Contour.phaseI
open Mosaic.Ramp

variable [NeZero L] {T : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑺" => Duet.tip L
local notation "𝑴" => TripleSquare.weight 𝑺 (Tiles.mass 𝒘) T
local notation "𝑭" => Duet.first (Duet.residual 𝒕 f T)
local notation "𝑷" => Duet.expense 𝑺 f T
local notation "𝑯₀" => Duet.expense 𝑺 (Duet.push f) (Duet.lift 𝑺 T)
local notation "𝑿" => Larch.total 𝑺 𝒘 v 𝒕 f T
local notation "𝑸₁" => ((2560*M+1)/y*𝑬)
local notation "𝑸₂" => ((2560*M+2+v)/y*𝑬)
namespace Room
variable (m : Room s L R β Z)
include m

theorem transport (ht : Pollen.active 𝑺 𝒂 T) (hf : Duet.Full 𝑺 T)
    (hm : 𝑴 ≤ M*𝑬) (hy : M ≤ y)
    (hn : Duet.second T ≤ 6*M/𝒂*(𝒕^2*𝒘))
    (he : ∀ p, f (-p) = f p) (hw : ∑ p, f p = 𝒕^2)
    (hp : Duet.first f ≤ y*𝒕^4/(𝒘*𝒂))
    (hv : 0 < v) (hv' : v⁻¹ ≤ y) (hs : 𝑿 ≤ y^6*𝑬) (hh : 𝑯₀ ≤ k*𝑬) :
    reduced (.finite v hv) 𝒏 ≤ 𝑿 + 𝑸₂ ∧
    ∀ c : ℝ, 0 < c → v = 2*(9+c) →
      reduced .hard 𝒏 ≤ 𝑿 + 𝑸₂ + (128*(k+1)+1)/c*𝑬 := by
  obtain ⟨h₁,h₂⟩ := m.apply_trial ht hf hm hy hn he hw hp hv hv' hs hh
  refine ⟨h₁.trans_eq ?_,fun c hc heq => (h₂ c hc).trans_eq ?_⟩
  · rw [Larch.total]
    ring
  rw [Larch.total,heq]
  ring

end Room

end Bough
end Moat
