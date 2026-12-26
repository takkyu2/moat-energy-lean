module

public import Moat.BoughBoundary

/-! # Enough particles survive the number projection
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

namespace Room
variable (m : Room s L R β Z)
include m

theorem count : 𝒏+x^1601 ≤ (𝒕-4*(𝑶*𝑨))^2 := by
  have hx := s.xpos
  have hl := ((s.C 4).mul (m.overhead.mul (s.axis.pow 1190))).le
    ((s.axis.pow 801).div (s.C 2))
  have hm : x^800+x^801/2 ≤ 𝒕-4*(𝑶*𝑨) := by linarith only [hl]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
  linarith only [sq_nonneg (x^801/2)]

theorem mass (hd : D ≤ 𝑸) (hd' : 0 ≤ D) :
    𝒏 + Duet.loss R L 𝒕 𝑨 D ≤ (𝒕-4*(𝑶*𝑨))^2 := by
  have hu := (((s.axis.pow 1999).pow 2).add ((core s).div s.log_base)).le (s.axis.pow 1601)
  have hw := (m.loss hd hd').trans ((add_le_add
    (pow_le_pow_left₀ hd' hd 2) le_rfl).trans hu)
  exact (add_le_add le_rfl hw).trans m.count

end Room

end Bough
end Moat
