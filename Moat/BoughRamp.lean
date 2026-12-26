module

public import Moat.BoughFrame
public import Moat.DuetTrial

/-! # Boundary and number-projection errors are on a smaller power scale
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

theorem extra : Ruler.Range s (400000*(L*𝑨)) 0 330 0 3 :=
  (s.C 400000).mul (m.length.mul (s.axis.pow 1190))
theorem overhead : Ruler.Range s 𝑶 0 0 0 1 := s.unit.add m.extra
theorem twice : 𝑶 ≤ 2 := by
  rw [Duet.overhead]
  linarith only [m.extra.le s.unit]
theorem small_norm : 4*(𝑶*𝑨) ≤ 𝒕 :=
  ((s.C 4).mul (m.overhead.mul (s.axis.pow 1190))).le (tone s)
theorem gap : Ruler.Range s (Mosaic.Ramp.fraction R L) 0 40 (-2) 3 :=
  ((s.C 4).mul m.ramp).div m.length
theorem rate : Ruler.Range s (Mosaic.Ramp.rate R) 0 820 (-3) 1 :=
  s.pi.div ((s.C 2).mul m.ramp)
theorem slope : Ruler.Range s (gradient R (𝑶*𝑨)) 0 2010 (-3) 3 :=
  ((s.C 8).mul m.rate).mul (m.overhead.mul (s.axis.pow 1190))

theorem lift (hd : D ≤ 𝑸) : 𝑶*D + gradient R (𝑶*𝑨) ≤ D+𝒆 := by
  rw [Duet.overhead,add_mul,one_mul,add_assoc]
  exact add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left hd m.extra.pos.le)
    le_rfl).trans (((m.extra.mul (s.axis.pow 1999)).add m.slope).le (s.axis.pow 2006)))

theorem leak (hd : D ≤ 𝑸) : Duet.leakage L 𝒕 𝑨 D ≤ D+𝒆 := by
  rw [Duet.leakage,Duet.overhead,add_mul,one_mul,add_assoc D,add_assoc D]
  have hu := (s.C 400000).mul ((s.axis.pow 1190).pow 2)
  have hv := ((s.C 200000).mul ((tone s).pow 2)).mul
    ((m.length.mul (s.axis.pow 1190)).pow 2)
  exact add_le_add le_rfl ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hd m.extra.pos.le) le_rfl) le_rfl).trans
      ((((m.extra.mul (s.axis.pow 1999)).add hu).add hv).le (s.axis.pow 2006)))

end Room

end Bough
end Moat
