module

public import Moat.BoughPrimary
public import Moat.BoughLoss
public import Moat.FourBillJoin

/-! # All secondary kinetic and curvature bills are negligible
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

local notation "𝒃" => (𝒘^3*y^10)
local notation "𝒎" => (𝒘^3*y^20)
local notation "𝒍" => (𝒘^3/y^40)
local notation "𝑱" => (𝒘^3/y^8)

open FourBill
variable {b n d : ℝ}
namespace Room
variable (m : Room s L R β Z)
include m

theorem velocity (hb : b ≤ 𝒃) (hn : n ≤ 𝒎) :
    motion 𝜼 Z 𝑪 𝑯 𝒉 𝒖 b n ≤ (1+𝜼)*b+𝑱 := by
  have hf := m.fee
  have ht := (s.C 1024).mul (tip s)
  have hm := (s.width.pow 3).mul (s.log_base.pow 20)
  have hv := (s.width.pow 3).mul (s.log_base.pow 10)
  have hk := (s.C 96).mul (s.unit.add (s.unit.div (tax s)))
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hn ht.pos.le)
    (mul_le_mul_of_nonneg_left hb hf.pos.le)) hk.pos.le).trans
    ((hk.mul ((ht.mul hm).add (hf.mul hv))).le ((s.width.pow 3).div (s.log_base.pow 8)))

theorem curvature (hb : b ≤ 𝒃) (hn : n ≤ 𝒎) :
    bending 𝜼 Z 𝑪 𝑯 𝒉 𝑫 𝒖 b n ≤ 𝑱 := by
  have hf := m.fee
  have ht := (s.C 1024).mul (tip s)
  have hm := (s.width.pow 3).mul (s.log_base.pow 20)
  have hv := (s.width.pow 3).mul (s.log_base.pow 10)
  have hk := (s.C 96).mul (s.unit.add (s.unit.div (tax s)))
  have hd := (((s.C 17).mul (Bough.slope s)).mul (outer s)).pow 2
  have hw := s.unit.add (tax s)
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hd.pos.le) hw.pos.le
  have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn ht.pos.le)
    (by norm_num : (0:ℝ) ≤ 9)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hf.pos.le)
    (by norm_num : (0:ℝ) ≤ 9)
  exact (add_le_add ha (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hk.pos.le)).trans
    (((hw.mul (hd.mul hv)).add (hk.mul (((s.C 9).mul (ht.mul hm)).add
      ((s.C 9).mul (hf.mul hv))))).le ((s.width.pow 3).div (s.log_base.pow 8)))

end Room

end Bough
end Moat
