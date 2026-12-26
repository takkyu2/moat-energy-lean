module

public import Moat.LaurelBound

/-! # Vanishing deficit budget as the kinetic denominator tends to the sharp coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel

def error (a D y : ℝ) :=
  (Contour.phaseI/2+Ruler.buffer a/y^2)*((2+11*y^(-8:ℤ))/4) + coefficient*y^(-8:ℤ) -
    D*(1-2*(32*y^(-8:ℤ)+y^(-4:ℤ)))^2/4

theorem limit {ι : Type*} {l : Filter ι} {Y D : ι → ℝ}
    (hy : Tendsto Y l atTop) (hD : Tendsto D l (𝓝 Contour.phaseI)) (a : ℝ) :
    Tendsto (fun i => error a (D i) (Y i)) l (𝓝 0) := by
  have ht := hy.inv_tendsto_atTop
  have h₂ : Tendsto (fun i => Ruler.buffer a/(Y i)^2) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x:=Ruler.buffer a)).mul (ht.pow 2)
  have h₈ : Tendsto (fun i => (Y i)^(-8:ℤ)) l (𝓝 0) := by
    simpa only [zpow_neg,zpow_ofNat,Pi.inv_apply,inv_pow,zero_pow (by decide : 8 ≠ 0)] using ht.pow 8
  have h₄ : Tendsto (fun i => (Y i)^(-4:ℤ)) l (𝓝 0) := by
    simpa only [zpow_neg,zpow_ofNat,Pi.inv_apply,inv_pow,zero_pow (by decide : 4 ≠ 0)] using ht.pow 4
  have h₁ := ((tendsto_const_nhds (x:=Contour.phaseI/2)).add h₂).mul
    (((tendsto_const_nhds (x:=(2:ℝ))).add (h₈.const_mul 11)).div_const 4)
  have h₃ := (tendsto_const_nhds (x:=(1:ℝ))).sub (((h₈.const_mul 32).add h₄).const_mul 2)
  have he := (h₁.add (h₈.const_mul coefficient)).sub ((hD.mul (h₃.pow 2)).div_const 4)
  unfold error
  convert he using 2
  ring

end Laurel
end Moat
