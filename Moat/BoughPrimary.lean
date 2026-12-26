module

public import Moat.BoughFactor
public import Moat.FarSplitResult

/-! # Returning the ordered cost to the single trimer mass term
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

variable (s)
include s

theorem nonneg : 0 ≤ 𝑩 := by
  have h := FarSplit.positive U
  have hy := s.pos
  unfold FarSplit.limit
  positivity

theorem raw (hu : 𝒘^2 * FarSplit.budget U ≤ 𝑴) (hm : 𝑴 ≤ y*𝑬) : 𝑩 ≤ 𝒃 := by
  have hh := (le_div_iff₀' (pow_pos s.width.pos 2)).mpr (hu.trans hm)
  have hp := (s.unit.add ((s.C 8).mul ((trim s).pow 2)))
  have hd := ((ratio_bound s).pow 4).mul (s.log_base.pow 2)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hd.pos.le) hp.pos.le).trans
    ((hp.mul (((s.log_base.mul (core s)).div (s.width.pow 2)).div hd)).le
      ((s.width.pow 3).mul (s.log_base.pow 10)))

theorem sharp (hu : 𝒘^2 * FarSplit.budget U ≤ 𝑴) (hm : 𝑴 ≤ M*𝑬) :
    𝒕^2*((1+𝜼)*𝑩) ≤ 𝑴 + 2560*M/y*𝑬 := by
  have hp := s.pos
  have he : 𝒕^2*((1+𝜼)*𝑩) = factor x y*(𝒘^2 * FarSplit.budget U) := by
    unfold factor FarSplit.limit
    have := ratio_pos s.one
    field_simp
  rw [he]
  have hv := mul_nonneg (sq_nonneg 𝒘) (FarSplit.positive U)
  refine (mul_le_mul (rate s) hu hv (by positivity)).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2560/y)).trans_eq (by ring)

end Bough
end Moat
