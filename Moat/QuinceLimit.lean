module

public import Moat.QuinceScale
public import Moat.ChestnutLimit

/-! # Limit of the localized contact price in the shrinking spectral window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quince
open Moat.Dilute
variable {b e k ξ H y v w n t z E m p A B K u Z : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒓" => (1+𝒆)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1200000

local notation "𝒛" => Chestnut.amount A B y
local notation "𝓗" => (w/n*v)
local notation "𝓕" => ((1+10*𝒆)/2*v)
local notation "𝒑" => (Chestnut.price A y/w)
local notation "𝛀" => (𝒑*𝓕+𝒆/w*v+𝒓^2*(B*𝓗))

def extra (b ξ : ℝ) := cost b ξ 0 0 0 + ξ

theorem at_zero (b ξ z : ℝ) : cost b ξ 0 0 z = cost b ξ 0 0 0 := by
  simp only [cost,error,zero_mul,mul_zero]

theorem rescale {A B : ℝ} :
    Tendsto (fun y : ℝ => cost b ξ (y^(-8:ℤ)) ((y^(-8:ℤ))*y^2) (Chestnut.amount A B y))
      atTop (𝓝 (cost b ξ 0 0 0)) := by
  let g : ℝ → ℝ := fun s =>
    (1+s^4)^9*(𝑰/2+A*s)*((1+10*s^4)/2) + s^4 + (1+s^4)^2*(B*s)
  let f : ℝ → ℝ := fun s => cost b ξ (s^4) (s^3) (g s)
  have hc : Continuous f := by
    unfold f g cost error Spruce.price
    fun_prop
  have ht : Tendsto (fun y : ℝ => 1/y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hs := (hc.tendsto 0).comp ht
  rw [show f 0 = cost b ξ 0 0 0 by
    simpa only [f, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0)] using at_zero b ξ (g 0)] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  change f (1/y^2) = _
  rw [(Acorn.powers y).1,show (1/y^2)^4*y^2 = (1/y^2)^3 by field_simp]
  simp only [f,g,Chestnut.amount,Chestnut.price,(Acorn.powers y).1,div_eq_mul_inv,one_mul]

theorem eventually_cost (hξ : 0 < ξ) (A B b : ℝ) :
    ∀ᶠ y : ℝ in atTop, cost b ξ (y^(-8:ℤ)) ((y^(-8:ℤ))*y^2) (Chestnut.amount A B y) ≤
      (1+y^(-8:ℤ))^2*extra b ξ := by
  have ht : Tendsto (fun y : ℝ => 1/y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hh : Tendsto (fun y : ℝ => (1+y^(-8:ℤ))^2*extra b ξ) atTop (𝓝 (extra b ξ)) := by
    simp_rw [(Acorn.powers _).1]
    simpa using (((ht.pow 4).const_add 1).pow 2).mul_const (extra b ξ)
  exact ((rescale (A:=A) (B:=B)).eventually_lt hh
    (show cost b ξ 0 0 0 < extra b ξ from lt_add_of_pos_right _ hξ)).mono fun _ h => h.le

end Quince
end Moat
