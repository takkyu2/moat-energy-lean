module

public import Moat.JuniperGate
public import Moat.JuniperFace

/-! # Explicit center cost per unit area for an axial read
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Juniper
open Moat.Chords Moat.Across Moat.Spectral Moat.Side Moat.Aperture
variable {L N j : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x r s δ d h t A w ν κ J ξ θ α : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => edges L (16*δ^2) h

variable (p : Size ψ N ν κ)
include p

def center (ν κ ξ J d A h r : ℝ) :=
  24*(100*(leakage ν ξ+32000*radial ν κ d h+
    (32000*radial ν κ A (d^2)+36*(κ/√(A^2))))+
    (16000000*(annulus ν κ J d h/√(r/8))+
     8000000*(36*(κ/√d)+4000*radial ν κ d h)))+
    16*(3*leakage ν ξ+96000*radial ν κ d h+36*(κ/√r))

def cross (ν κ ξ J A h : ℝ) :=
  face ν κ J A h + 36*(κ/√(A^2)) + 4000*radial ν κ A h + 2*contact ν ξ A h

theorem Size.center (hd : 0 < d) (ha : 0 < A) (hh : 0 < h) (hr : 0 < r)
    (hj : (j:ℝ)+1 ≤ J) (hl : escaped ψ N δ h ≤ ξ*𝑉) (hξ : 0 ≤ ξ) :
    Linden.chargeAt ψ N j δ d A h r ≤ Juniper.center ν κ ξ J d A h r*𝑉 := by
  have hu := p.leak hl hξ
  have h₁ := p.toll hh d
  have h₂ := p.toll (sq_pos_of_pos hd) A
  have h₃ := p.cost (sq_pos_of_pos ha)
  have h₄ := div_le_div_of_nonneg_right (p.annulus hd hh hj) (sqrt_nonneg (r/8))
  have h₅ := p.cost hd
  have h₆ := p.cost hr
  rw [Linden.chargeAt,Linden.omitted,Opposite.residualCost,Bridge.shellCost,Juniper.center]
  rw [mul_div_right_comm] at h₄
  linarith only [hu,h₁,h₂,h₃,h₄,h₅,h₆]

theorem Size.cross (ha : 0 < A) (hh : 0 < h) (hj : (j:ℝ)+1 ≤ J)
    (hl : escaped ψ N δ h ≤ ξ*𝑉) (hξ : 0 ≤ ξ) :
    Meadow.crossing ψ N j δ A h ≤ Juniper.cross ν κ ξ J A h*𝑉 := by
  rw [Meadow.crossing,Juniper.cross]
  linarith only [p.face ha hh hj,p.cost (sq_pos_of_pos ha),p.toll hh A,p.contact hl hξ ha hh]

end Juniper
end Moat
