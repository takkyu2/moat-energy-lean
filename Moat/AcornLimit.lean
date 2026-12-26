module

public import Moat.AcornExpand

/-! # Strict exclusion at all sufficiently large logarithmic scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Moat.Ruler Moat.Dilute
variable {a ξ x y t w K A B I c d m n p v u : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓐" => Lilac.addition a ξ
local notation "𝓑" => (Lupin.limit + ξ)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒓" => (1+𝒆)
set_option exponentiation.threshold 6000

def amount (a ξ y : ℝ) :=
  Lilac.price a ξ y*((1+10*y^(-8:ℤ))/2) + y^(-8:ℤ) +
    (1+y^(-8:ℤ))^2*((Lupin.limit+ξ)*(1/y^2))

def level (a ξ : ℝ) := -4*(Lilac.addition a ξ/2+(Lupin.limit+ξ))/Contour.phaseI^2

theorem powers (y : ℝ) :
    y^(-8:ℤ) = (1/y^2)^4 ∧ y^(-4:ℤ) = (1/y^2)^2 := by
  constructor <;> rw [zpow_neg,one_div,inv_pow,←pow_mul] <;> rfl

theorem limit (hk : K < level a ξ) :
    ∀ᶠ y : ℝ in atTop, 32*y^(-8:ℤ)+y^(-4:ℤ) < 1/2 ∧
      amount a ξ y*(1/𝑰+K/y^2) < (1/2-(32*y^(-8:ℤ)+y^(-4:ℤ)))^2 := by
  have hd := (delta_cont 𝑰 𝓐 𝓑 K).tendsto 0
  have ht : Tendsto (fun y : ℝ => 1/y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hu : Tendsto (fun y : ℝ => 32*(1/y^2)^4+(1/y^2)^2) atTop (𝓝 0) := by
    simpa using ((ht.pow 4).const_mul 32).add (ht.pow 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (hd.comp ht).eventually (gt_mem_nhds (sign Contour.phaseI_pos hk))] with y hy h₁ h₂
  obtain ⟨hf,hg⟩ := powers y
  rw [hf,hg]
  refine ⟨h₁,?_⟩
  have h₀ : amount a ξ y = total 𝑰 𝓐 𝓑 (1/y^2) := by
    rw [amount,Lilac.price,hf];simp only [total,div_eq_mul_inv,one_mul]
  rw [h₀, show K/y^2 = K*(1/y^2) by ring,←sub_neg,identity Contour.phaseI_pos]
  exact mul_neg_of_pos_of_neg (by positivity) h₂

end Acorn
end Moat
