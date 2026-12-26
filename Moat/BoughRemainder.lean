module

public import Moat.BoughPrimary
public import Moat.SplitLegTail

/-! # Tail energy and remaining norms at finite lattice spacing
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

theorem portion (hn : Duet.second T ≤ 6*M/𝒂*(𝒕^2*𝒘)) (hy : M ≤ y) :
    Duet.second T ≤ 𝒎 := by
  have h := ((tone s).pow 2).mul s.width
  have hv := ((s.C 6).mul s.log_base).div (threshold s)
  exact hn.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 6)) (threshold s).pos.le)
      h.pos.le).trans ((hv.mul h).le ((s.width.pow 3).mul (s.log_base.pow 20))))

theorem remainder (hf : Duet.Full 𝑺 T) (hk : Duet.expense 𝑺 f T ≤ y^6*𝑬) :
    Duet.second (T-𝑻) ≤ 𝒍 := by
  have hl := (SplitLeg.tail (f:=f) (high s).pos hf).trans
    (mul_le_mul_of_nonneg_left hk (by norm_num))
  exact ((le_div_iff₀' (pow_pos (high s).pos 2)).mpr hl).trans
    ((((s.C 6).mul ((s.log_base.pow 6).mul (core s))).div ((high s).pow 2)).le
      ((s.width.pow 3).div (s.log_base.pow 40)))

theorem level (hp : Duet.first f ≤ y*𝒕^4/(𝒘*𝒂)) (hn : Duet.second T ≤ 𝒎) :
    Duet.level f T + 𝒕^2*(𝒘/y^20) ≤ (x^1190)^2 := by
  have h₁ := (s.log_base.mul ((tone s).pow 4)).div (s.width.mul (threshold s))
  have h₂ := ((s.width.pow 3).mul (s.log_base.pow 20)).div (s.C 2)
  have h₃ := ((tone s).pow 2).mul (s.width.div (s.log_base.pow 20))
  exact (add_le_add (add_le_add hp (div_le_div_of_nonneg_right hn
    (by norm_num : (0:ℝ) ≤ 2))) le_rfl).trans
      (((h₁.add h₂).add h₃).le ((s.axis.pow 1190).pow 2))

omit [NeZero L] in
theorem traces : 8*𝒕^2*𝑱/2 + 2*𝒕^2*(6*(𝒕^2*(𝒘/y^20)))/3 ≤ 𝑬/y := by
  have h₁ := (((s.C 8).mul ((tone s).pow 2)).mul ((s.width.pow 3).div
    (s.log_base.pow 8))).div (s.C 2)
  have h₂ := (((s.C 2).mul ((tone s).pow 2)).mul ((s.C 6).mul (((tone s).pow 2).mul
    (s.width.div (s.log_base.pow 20))))).div (s.C 3)
  exact (h₁.add h₂).le ((core s).div s.log_base)

end Bough
end Moat
