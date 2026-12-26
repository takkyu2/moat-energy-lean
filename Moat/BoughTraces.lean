module

public import Moat.BoughPrimary
public import Moat.BoughLoss
public import Moat.FourBillJoin

/-! # Vanishing physical trace and occupation bills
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

theorem contact (hb : b ≤ 𝒃) (hn : n ≤ 𝒎) (hd : d ≤ 𝒍) :
    FourBill.defect Z 𝑪 𝑯 𝝆 𝒉 𝒖 b n d ≤ 𝑱 := by
  have hf := m.trace_rate
  have ht := ((s.C 655360000).mul (high s)).div ((tip s).pow 3)
  have hm := (s.width.pow 3).mul (s.log_base.pow 20)
  have hv := (s.width.pow 3).mul (s.log_base.pow 10)
  have hk := (s.width.pow 3).div (s.log_base.pow 40)
  have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 4)) hf.pos.le
  have h₁ := mul_le_mul_of_nonneg_left hn ht.pos.le
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) hd)
    (by norm_num : (0:ℝ) ≤ 4)).trans (((s.C 4).mul
      (((hf.mul ((s.C 4).mul hv)).add (ht.mul hm)).add hk)).le
        ((s.width.pow 3).div (s.log_base.pow 8)))

theorem size (hb : b ≤ 𝒃) (hn : n ≤ 𝒎) :
    occupation 𝜼 Z 𝑯 𝒉 𝒖 b n ≤ 𝒘/y^20 := by
  have hf := m.shrink
  have hu := (s.C 16).div ((tip s).pow 3)
  have hm := (s.width.pow 3).mul (s.log_base.pow 20)
  have hv := (s.width.pow 3).mul (s.log_base.pow 10)
  have hk := (s.C 96).mul (s.unit.add (s.unit.div (tax s)))
  have hd := (edge s).pow 2
  have hw := s.unit.add (tax s)
  have hp := (s.C 4).pos.le
  have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) hd.pos.le) hp) hw.pos.le
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hu.pos.le) hp
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp) hf.pos.le) hd.pos.le) hp
  have h₃ := (s.C 4).mul (((s.C 4).mul hv).div hd)
  have h₄ := (s.C 4).mul (hu.mul hm)
  have h₅ := (s.C 4).mul ((hf.mul ((s.C 4).mul hv)).div hd)
  exact (add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk.pos.le)).trans
    (((hw.mul h₃).add (hk.mul (h₄.add h₅))).le (s.width.div (s.log_base.pow 20)))

end Room

end Bough
end Moat
