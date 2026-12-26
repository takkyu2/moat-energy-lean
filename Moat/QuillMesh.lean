module

public import Moat.VaneCut
public import Moat.VaneSignal
public import Moat.FluxJoint

/-! # Scalar widths for the smooth transverse return on a fixed torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

structure Size where
  w : ℝ
  B : ℝ
  α : ℝ
  σ : ℝ
  θ : ℝ
  δ : ℝ
  h₀ : ℝ
  s : ℝ
  p : ℝ
  ε : ℝ
  u : ℝ
  d : ℝ
  t : ℝ
  e : ℝ
  ρ : ℝ

namespace Size

def gapLimit (z : Size) := z.e*z.α/10^9
def totalWidth (z : Size) := z.t+2*(8:ℕ)*z.u
def wide (z : Size) := 2*(z.B*z.w)
def angle (z : Size) := 4*(z.p+16*z.s)+4*(8:ℕ)*z.u

end Size

structure Mesh (L : ℕ) (z : Size) : Prop where
  width : 0 < z.w
  tiny : z.w ≤ 1
  band : 1 ≤ z.B
  angle : 2*z.α ≤ 1
  narrow : 0 < z.σ
  inner : z.σ ≤ z.w
  remote : 10^16*z.wide ≤ z.α^2
  tip : 0 < z.θ
  margin : z.θ ≤ z.gapLimit
  close : z.θ/4+Fringe.factor (2*z.α)*(z.totalWidth+z.σ)+2*(8:ℕ)*z.u ≤ z.θ
  low : 0 ≤ z.t
  concentration : 0 < z.δ
  thin : z.h₀ ≤ z.δ^2
  high : 20*z.δ+2*(8:ℕ)*z.u ≤ z.θ
  core : z.h₀ ≤ z.σ
  eps : 0 ≤ z.ε
  back : 2*(z.p+16*z.s) ≤ z.ε*(2*z.α)
  slope : z.angle+z.gapLimit ≤ z.α
  drift : 4*(8:ℕ)*z.u ≤ z.ε*(2*z.α)
  move : 0 < z.u
  top : z.u ≤ 1/20
  shift : 2*(8:ℕ)*z.u ≤ z.σ
  step : 0 < z.d
  wave : Atlas.step L ≤ z.d
  smooth : 64 ≤ z.d*(z.u*L)
  short : Atlas.step L/z.d ≤ z.σ
  path : 32*(8:ℕ)*Atlas.step L ≤ z.σ
  positive : 0 ≤ z.e
  unit : z.e ≤ 1
  logs : z.e*log (1/z.σ) ≤ 1
  strict : Atlas.step L ≤ z.e*z.σ
  large : 1 ≤ z.σ*L
  grid : Compass.Grid L z.α z.gapLimit (z.totalWidth+4*(8:ℕ)*Atlas.step L) z.ρ z.σ

end Quill
end Moat
