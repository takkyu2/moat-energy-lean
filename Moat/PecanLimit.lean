module

public import Moat.PecanPrice
public import Moat.LupinChoose

/-! # Selecting the angular and radial tails before taking density to zero
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pecan
open LZ
variable {φ : Momentum → ℝ} {D τ p d ε r a ν κ x η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1200000

def first (D τ : ℝ) := 4*τ*Mica.extra + 2*τ*Mint.rate D*(π*Mica.leading 0)

def second (D τ : ℝ) := 4*τ*(32*(32*D))*(2*Hyssop.main D)

theorem rate_zero (D τ : ℝ) :
    Tendsto (fun p => rate D τ p 0) (𝓝[>] (0:ℝ)) (𝓝 (first D τ)) := by
  have hh := (((Loam.vanishes.const_mul (3+2/τ+4*τ)).const_add (4*τ*Mica.extra))).add
    ((Loam.vanishes.const_mul π |>.const_mul (2*(1/τ)*Mint.rate D)).const_add
      (2*τ*Mint.rate D*(π*Mica.leading 0)))
  simpa [first,rate,front,Lupin.rate,Mint.front] using hh

theorem at_zero (φ : Momentum → ℝ) (D τ p d a : ℝ) :
    side φ D τ p d 0 0 0 a 0 0 0 = limit φ + second D τ +
      (Cress.deficit p LZ.first/8 + Sage.defect D 0 0 p φ/8) +
      d*Flax.ceiling p (Balsa.bound p)*(4/p) := by
  rw [side,Lupin.at_zero]
  simp [rest,Mint.side,Hyssop.error,gain,Lupin.signed,second,Sage.gain,limit,Lupin.limit]
  ring

theorem side_zero (hφ : Profile φ) (D τ a : ℝ) :
    Tendsto (fun p => side φ D τ p 0 0 0 0 a 0 0 0) (𝓝[>] (0:ℝ))
      (𝓝 (limit φ + second D τ)) := by
  have hg := Sage.defect_zero (X:=fun _ : ℝ => 0) (E₀:=fun _ => 0)
    (l:=𝓝[>] (0:ℝ)) tendsto_const_nhds tendsto_id tendsto_const_nhds hφ D
  have hh := ((Cress.error_zero.div_const 8).add (hg.div_const 8)).const_add
    (limit φ + second D τ)
  simpa [at_zero] using hh

end Pecan
end Moat
