module

public import Moat.QuinceLimit
public import Moat.FloretCanonical

/-! # Letting the reserved particle-loss budget vanish at fixed repulsion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quince

open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

variable {b μ : ℝ}

def coefficient (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (u : Repulsion) :=
  -(LZ.B₁+Transfer.charge φ β)/𝑰^2 - Contour.contactD/2*u.inverse

theorem zero_price (u : Repulsion) :
    extra (u.strength/2) 0 = (Contour.contactD*𝑰^2/16)/(u.strength/2) := by
  have hd := Contour.contactD_pos
  simp only [extra,cost,error,Spruce.price,zero_mul,mul_zero,add_zero,one_pow,one_mul,
    Real.sqrt_zero,Real.sq_sqrt (show 0 ≤ Contour.contactD*𝑰^2/16 by positivity)]

theorem zero_level (u : Repulsion) :
    Chestnut.level (Lilac.addition 0 0)
      (Mallow.limit φ β+0+extra (u.strength/2-0) 0) = coefficient φ β u := by
  have hi := Contour.phaseI_pos
  rw [sub_zero,zero_price]
  unfold Chestnut.level Lilac.addition Mallow.limit coefficient Repulsion.inverse
  rw [div_eq_mul_inv _ (u.strength/2),inv_div,div_eq_mul_inv 2 u.strength]
  field_simp
  ring

theorem pick (hu : 0 < u.strength) (hk : K < coefficient φ β u) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 𝑷⁻¹ ≤ u.strength/2-ξ ∧
      K < Chestnut.level (Lilac.addition ξ ξ)
        (Mallow.limit φ β+ξ+extra (u.strength/2-ξ) ξ) := by
  have hc : ContinuousAt (fun ξ : ℝ => Chestnut.level (Lilac.addition ξ ξ)
      (Mallow.limit φ β+ξ+extra (u.strength/2-ξ) ξ)) 0 := by
    unfold Chestnut.level Lilac.addition extra cost error Spruce.price
    have hb : u.strength/2-0 ≠ 0 := by linarith only [hu]
    fun_prop (disch := first | exact hb | positivity)
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hp : 𝑷⁻¹ = u.strength/4 := by
    rw [Truncated.parameter,Repulsion.inverse,mul_inv_rev,inv_inv,div_eq_mul_inv]
  have he : 0 < min 1 (u.strength/4) := by positivity
  obtain ⟨ξ,hξ,hξ',h⟩ := ((show ∀ᶠ ξ in 𝓵, 0 < ξ from self_mem_nhdsWithin).and
    ((show ∀ᶠ ξ in 𝓵, ξ ≤ min 1 (u.strength/4) from
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he)).and
    (ht.eventually (lt_mem_nhds (by change K < Chestnut.level _ _;rw [zero_level];exact hk))))).exists
  refine ⟨ξ,hξ,(le_min_iff.mp hξ').1,?_,h⟩
  linarith only [hp,(le_min_iff.mp hξ').2]

end Quince
end Moat
