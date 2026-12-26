module

public import Moat.JuniperBill

/-! # Scalar prices for crossing tips and for the tilted annulus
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

def face (ν κ J d h : ℝ) :=
  40000000000000000*√h*(h/d^2+√d*ν/d^2)*ν +
  320000000000000000*(12/d+(4*√d/√h+600000000*J/d)*(ν/d^2))*κ

def annulus (ν κ J d h : ℝ) :=
  (10^50*h+10^50*(ν/√d)*√h)*ν + 8*10^50*(√J*κ) + 8*(10^50*(ν/√d))*κ*(4/√h)

theorem Size.face (hd : 0 < d) (hh : 0 < h) (hj : (j:ℝ)+1 ≤ J) :
    Side.faceCost ψ N j d h ≤ Juniper.face ν κ J d h*𝑉 := by
  have hv := p.pos
  have hk := p.low
  have hl := volume_pos L
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have hn := p.base
  have he := p.root
  unfold Side.faceCost
  refine le_trans (b:=
    40000000000000000*√h*((h/d^2)*√𝑉+√d*(ν*√𝑉)/d^2)*(ν*√𝑉) +
    320000000000000000*((12/d)*√𝑉+
      (4*√d/√h+600000000*J/d)*((ν*√𝑉)/d^2))*(κ*√𝑉)) ?_ ?_
  · gcongr
  refine le_of_eq (Eq.trans ?_ (congrArg (Juniper.face ν κ J d h * ·) (sq_sqrt hl.le)))
  unfold Juniper.face
  ring

theorem Size.annulus (hd : 0 < d) (hh : 0 < h) (hj : (j:ℝ)+1 ≤ J) :
    Opposite.annulusCost ψ N j d h ≤ Juniper.annulus ν κ J d h*𝑉 := by
  have hv := p.pos
  have hk := p.low
  have hl := volume_pos L
  have hn := p.base
  have he := p.root
  have hJ : (j:ℝ) ≤ J := by linarith
  rw [Opposite.annulusCost,seriesCost,sqrt_div (Nat.cast_nonneg _)]
  refine le_trans (b:=
    (10^50*√𝑉*h+10^50*(ν*√𝑉/√d)*√h)*(ν*√𝑉) +
    8*(10^50*√𝑉)*(√J*(κ*√𝑉)) + 8*(10^50*(ν*√𝑉/√d))*(κ*√𝑉)*(4/√h)) ?_ ?_
  · gcongr
  refine le_of_eq (Eq.trans ?_ (congrArg (Juniper.annulus ν κ J d h * ·) (sq_sqrt hl.le)))
  unfold Juniper.annulus
  ring

end Juniper
end Moat
