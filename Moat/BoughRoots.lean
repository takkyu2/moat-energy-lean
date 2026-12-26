module

public import Moat.BoughBoundary
public import Moat.LarchEnergy
public import Moat.SliceNorm

/-! # Coarse caps and positivity for the three local error radii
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

variable (s)
include s

theorem contact_radius (hd : J ≤ 2*y*(y^6*𝑬)) : √(J+𝑬/y) ≤ 𝑸 := by
  have hv := ((s.C 2).mul s.log_base).mul ((s.log_base.pow 6).mul (core s))
  exact (Real.sqrt_le_iff).mpr ⟨(s.axis.pow 1999).pos.le,
    (add_le_add hd le_rfl).trans
      ((hv.add ((core s).div s.log_base)).le ((s.axis.pow 1999).pow 2))⟩

theorem energy_radius (hg : J ≤ y^6*𝑬) (hy : M ≤ y) :
    √(J+(2560*M+1)/y*𝑬) ≤ 𝑸 := by
  have hu := (s.log_base.pow 6).mul (core s)
  have hm := ((((s.C 2560).mul s.log_base).add s.unit).div s.log_base).mul (core s)
  have h₀ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2560)) (le_refl 1))
      s.pos.le) (core s).pos.le
  exact (Real.sqrt_le_iff).mpr ⟨(s.axis.pow 1999).pos.le,
    (add_le_add hg h₀).trans ((hu.add hm).le ((s.axis.pow 1999).pow 2))⟩

theorem wall (hh : J ≤ k*𝑬) :
    128*(J+𝑬/y)+𝑬/y ≤ (128*(k+1)+1)*𝑬 := by
  have hr := div_le_self (core s).pos.le s.one
  linarith only [hr,hh]

omit s in
theorem nonnegative [NeZero L] (Q : Site L) (f : Site L → ℝ) (T : Duet.Kernel L) :
    0 ≤ Duet.expense Q f T :=
  add_nonneg (TripleSquare.first_ge _) (div_nonneg (Slice.second_pos _) (by norm_num))

end Bough
end Moat
